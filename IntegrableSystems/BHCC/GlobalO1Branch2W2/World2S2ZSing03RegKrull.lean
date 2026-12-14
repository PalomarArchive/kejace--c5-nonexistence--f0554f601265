/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# The regularity cascade: orders at the origin and the Krull end (`World2S2ZSing03RegKrull`)

Generic commutative algebra for Theorem R of `docs/conjectures/o1-sing03-close.md`, section 14.1.
The order of a polynomial at the origin is measured by the powers of
`MvPolynomial.idealOfVars σ K` (the ideal of the variables).

* `mem_pow_iff_hc`: `P ∈ 𝔪 ^ n` iff the homogeneous components of degree `< n` vanish.
* `sub_hc_mem`: `P - P_n ∈ 𝔪 ^ (n + 1)` for `P ∈ 𝔪 ^ n` (`P_n` the component of degree `n`).
* `hc_mul_of_mem`: the lowest component of a product is the product of the lowest components.
* `isHomogeneous_of_mul`: the factors of a nonzero homogeneous polynomial are homogeneous.
* `exists_coprime_homog_factorization`: `H = G H'`, `L = G L'` with `H'`, `L'` coprime and all
  three factors homogeneous.
* `krull_of_cascade` (**the End of Theorem R**, objective 14.6 (1)): if `A`, `B` are coprime,
  `A(0) = 0`, and for every `k` there is a polynomial `t` with `B - t A ∈ 𝔪 ^ k`, then `False`
  (Krull's intersection theorem for the module `K[X] / (A)`).
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.RegCascade

open MvPolynomial

variable {σ : Type*} {K : Type*} [Field K]

/-! ### Orders at the origin -/

theorem mem_pow_iff_hc {P : MvPolynomial σ K} {n : ℕ} :
    P ∈ idealOfVars σ K ^ n ↔ ∀ m < n, homogeneousComponent m P = 0 := by
  rw [mem_pow_idealOfVars_iff']
  constructor
  · intro h m hm
    ext d
    rw [coeff_homogeneousComponent]
    split_ifs with hd
    · rw [h d (hd ▸ hm)]; simp
    · simp
  · intro h x hx
    have h1 := congrArg (fun F : MvPolynomial σ K ↦ F.coeff x) (h _ hx)
    simpa [coeff_homogeneousComponent] using h1

theorem sub_hc_mem {P : MvPolynomial σ K} {n : ℕ} (hP : P ∈ idealOfVars σ K ^ n) :
    P - homogeneousComponent n P ∈ idealOfVars σ K ^ (n + 1) := by
  rw [mem_pow_idealOfVars_iff'] at hP ⊢
  intro x hx
  rw [coeff_sub, coeff_homogeneousComponent]
  split_ifs with h
  · exact sub_self _
  · rw [sub_zero]
    exact hP x (by omega)

theorem isHomogeneous_mem_pow {Φ : MvPolynomial σ K} {k : ℕ} (h : Φ.IsHomogeneous k) :
    Φ ∈ idealOfVars σ K ^ k := by
  rw [mem_pow_idealOfVars_iff']
  intro x hx
  exact h.coeff_eq_zero (by omega)

theorem hc_mul_of_mem {P Q : MvPolynomial σ K} {p q : ℕ} (hP : P ∈ idealOfVars σ K ^ p)
    (hQ : Q ∈ idealOfVars σ K ^ q) :
    homogeneousComponent (p + q) (P * Q) =
      homogeneousComponent p P * homogeneousComponent q Q := by
  have hP0 := homogeneousComponent_isHomogeneous p P
  have hQ0 := homogeneousComponent_isHomogeneous q Q
  have hrest : homogeneousComponent p P * (Q - homogeneousComponent q Q) +
      (P - homogeneousComponent p P) * Q ∈ idealOfVars σ K ^ (p + q + 1) := by
    refine Ideal.add_mem _ ?_ ?_
    · have h1 := Ideal.mul_mem_mul (isHomogeneous_mem_pow hP0) (sub_hc_mem hQ)
      rwa [← pow_add, ← add_assoc] at h1
    · have h1 := Ideal.mul_mem_mul (sub_hc_mem hP) hQ
      rwa [← pow_add, show p + 1 + q = p + q + 1 by omega] at h1
  have hdecomp : P * Q = homogeneousComponent p P * homogeneousComponent q Q +
      (homogeneousComponent p P * (Q - homogeneousComponent q Q) +
        (P - homogeneousComponent p P) * Q) := by ring
  conv_lhs => rw [hdecomp]
  rw [map_add, homogeneousComponent_eq_self (hP0.mul hQ0),
    mem_pow_iff_hc.mp hrest (p + q) (by omega), add_zero]

theorem exists_hc_ne_zero {P : MvPolynomial σ K} (hP : P ≠ 0) :
    ∃ i, homogeneousComponent i P ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  exact hP (by rw [← sum_homogeneousComponent P]; exact Finset.sum_eq_zero fun i _ ↦ h i)

/-- A nonzero polynomial has an exact order `p` at the origin, at most its total degree. -/
theorem exists_order {P : MvPolynomial σ K} (hP : P ≠ 0) :
    ∃ p, P ∈ idealOfVars σ K ^ p ∧ homogeneousComponent p P ≠ 0 ∧ p ≤ P.totalDegree := by
  classical
  have hex := exists_hc_ne_zero hP
  refine ⟨Nat.find hex, mem_pow_iff_hc.mpr fun m hm ↦ ?_, Nat.find_spec hex, ?_⟩
  · by_contra hne
    exact Nat.find_min hex hm hne
  · by_contra hlt
    exact Nat.find_spec hex (homogeneousComponent_eq_zero _ _ (not_le.mp hlt))

theorem hc_eq_self_of_mem {P : MvPolynomial σ K} {p : ℕ} (hmem : P ∈ idealOfVars σ K ^ p)
    (hp : P.totalDegree ≤ p) : homogeneousComponent p P = P := by
  ext s
  rw [coeff_homogeneousComponent]
  split_ifs with h
  · rfl
  · rcases lt_or_gt_of_ne h with h1 | h1
    · exact ((mem_pow_idealOfVars_iff' _ _).mp hmem s h1).symm
    · refine (coeff_eq_zero_of_totalDegree_lt ?_).symm
      rw [← Finsupp.degree_apply]
      exact lt_of_le_of_lt hp h1

/-- The factors of a nonzero homogeneous polynomial are homogeneous. -/
theorem isHomogeneous_of_mul {P Q : MvPolynomial σ K} {d : ℕ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hPQ : (P * Q).IsHomogeneous d) :
    ∃ dP dQ : ℕ, dP + dQ = d ∧ P.IsHomogeneous dP ∧ Q.IsHomogeneous dQ := by
  obtain ⟨p, hPp, hp0, hple⟩ := exists_order hP
  obtain ⟨q, hQq, hq0, hqle⟩ := exists_order hQ
  have hpq : p + q = d := by
    by_contra hne
    have h1 := hc_mul_of_mem hPp hQq
    rw [homogeneousComponent_of_mem hPQ, ite_eq_right hne] at h1
    exact mul_ne_zero hp0 hq0 h1.symm
  have htd : (P * Q).totalDegree = P.totalDegree + Q.totalDegree :=
    totalDegree_mul_of_isDomain hP hQ
  have htd' : (P * Q).totalDegree = d := hPQ.totalDegree (mul_ne_zero hP hQ)
  refine ⟨p, q, hpq, ?_, ?_⟩
  · have h := hc_eq_self_of_mem hPp (by omega)
    rw [← h]
    exact homogeneousComponent_isHomogeneous p P
  · have h := hc_eq_self_of_mem hQq (by omega)
    rw [← h]
    exact homogeneousComponent_isHomogeneous q Q

/-- Two nonzero homogeneous polynomials have a common homogeneous factor with coprime homogeneous
cofactors. -/
theorem exists_coprime_homog_factorization {H L : MvPolynomial σ K} {dH dL : ℕ}
    (hH : H.IsHomogeneous dH) (hL : L.IsHomogeneous dL) (hH_ne : H ≠ 0) (hL_ne : L ≠ 0) :
    ∃ (G H' L' : MvPolynomial σ K),
      G ≠ 0 ∧ H' ≠ 0 ∧ L' ≠ 0 ∧ H = G * H' ∧ L = G * L' ∧ IsRelPrime H' L' ∧
      ∃ dG dH' dL' : ℕ,
        G.IsHomogeneous dG ∧ H'.IsHomogeneous dH' ∧ L'.IsHomogeneous dL' ∧
        dG + dH' = dH ∧ dG + dL' = dL := by
  classical
  let _ : GCDMonoid (MvPolynomial σ K) :=
    UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial σ K)
  set G := gcd H L with hGdef
  obtain ⟨H', hH'⟩ := gcd_dvd_left H L
  obtain ⟨L', hL'⟩ := gcd_dvd_right H L
  have hG_ne : G ≠ 0 := fun h0 ↦ hH_ne (by rw [hH', ← hGdef, h0, zero_mul])
  have hH'_ne : H' ≠ 0 := fun h0 ↦ hH_ne (by rw [hH', h0, mul_zero])
  have hL'_ne : L' ≠ 0 := fun h0 ↦ hL_ne (by rw [hL', h0, mul_zero])
  have hrel : IsRelPrime H' L' := by
    intro D hDH hDL
    have hGD : G * D ∣ G := dvd_gcd (by rw [hH']; exact mul_dvd_mul_left G hDH)
      (by rw [hL']; exact mul_dvd_mul_left G hDL)
    obtain ⟨U, hU⟩ := hGD
    exact isUnit_iff_exists_inv.mpr ⟨U, mul_left_cancel₀ hG_ne (by linear_combination hU.symm)⟩
  obtain ⟨dG, dH', hsumH, hG_hom, hH'_hom⟩ :=
    isHomogeneous_of_mul hG_ne hH'_ne (hH' ▸ hH)
  obtain ⟨dG2, dL', hsumL, hG_hom2, hL'_hom⟩ :=
    isHomogeneous_of_mul hG_ne hL'_ne (hL' ▸ hL)
  have hdG : dG = dG2 := hG_hom.inj_right hG_hom2 hG_ne
  exact ⟨G, H', L', hG_ne, hH'_ne, hL'_ne, hH', hL', hrel, dG, dH', dL',
    hG_hom, hH'_hom, hL'_hom, hsumH, hdG ▸ hsumL⟩

/-! ### The Krull end -/

theorem eval_zero_of_mem_idealOfVars {r : MvPolynomial σ K} (hr : r ∈ idealOfVars σ K) :
    eval (0 : σ → K) r = 0 := by
  have hle : idealOfVars σ K ≤ RingHom.ker (eval (0 : σ → K)) := by
    rw [Ideal.span_le]
    rintro _ ⟨v, rfl⟩
    simp [RingHom.mem_ker]
  exact hle hr

/-- **The Krull end of the cascade.** Coprime `A`, `B` with `A(0) = 0` cannot satisfy
`B ∈ (A) + 𝔪 ^ k` for every `k`. -/
theorem krull_of_cascade [Finite σ] {A B : MvPolynomial σ K} (hcop : IsRelPrime A B)
    (hA0 : eval (0 : σ → K) A = 0)
    (hcas : ∀ k : ℕ, ∃ t : MvPolynomial σ K, B - t * A ∈ idealOfVars σ K ^ k) : False := by
  classical
  set I := idealOfVars σ K with hI
  set J : Ideal (MvPolynomial σ K) := Ideal.span {A} with hJ
  have hsm (r a : MvPolynomial σ K) :
      r • (Ideal.Quotient.mk J a) = Ideal.Quotient.mk J (r * a) := rfl
  have hx : Ideal.Quotient.mk J B ∈
      (⨅ i : ℕ, I ^ i • ⊤ : Submodule (MvPolynomial σ K) (MvPolynomial σ K ⧸ J)) := by
    rw [Submodule.mem_iInf]
    intro i
    obtain ⟨t, ht⟩ := hcas i
    have hxe : Ideal.Quotient.mk J B = (B - t * A) • (Ideal.Quotient.mk J 1) := by
      rw [hsm, mul_one]
      refine Ideal.Quotient.eq.mpr ?_
      have : B - (B - t * A) = t * A := by ring
      rw [this]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
    rw [hxe]
    exact Submodule.smul_mem_smul ht Submodule.mem_top
  obtain ⟨r, hr⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff I (Ideal.Quotient.mk J B)).mp hx
  rw [hsm] at hr
  have hmem : (r : MvPolynomial σ K) * B - B ∈ J := Ideal.Quotient.eq.mp hr
  have hdvd : A ∣ ((r : MvPolynomial σ K) - 1) * B := by
    have := Ideal.mem_span_singleton.mp hmem
    rwa [show (r : MvPolynomial σ K) * B - B = ((r : MvPolynomial σ K) - 1) * B by ring] at this
  obtain ⟨c, hc⟩ := hcop.dvd_of_dvd_mul_right hdvd
  have hev := congrArg (eval (0 : σ → K)) hc
  rw [map_sub, map_one, map_mul, hA0, zero_mul, eval_zero_of_mem_idealOfVars r.2] at hev
  simp at hev

end IntegrableSystems.BHCC.RegCascade
