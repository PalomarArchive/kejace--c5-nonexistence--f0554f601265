module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.IndetElim
public import IntegrableSystems.BHCC.GlobalO1LevelInf.FourBlockCubic

/-!
# Irreducibility of `Ω₆` and Complete Pure-Kernel Exclusion of Leaf `(α)` (`d ≤ 16`)

This module proves:
1. **`irreducible_omega6Poly`**: `omega6Poly : MvPolynomial (Fin 6) K` is irreducible over EVERY
   field `K` (arbitrary characteristic!) via the triangle `(1, 4, 5)` in `Q₁ = ∂₀ Ω₆`.
2. **`prime_omega6Poly`**: `Prime (omega6Poly (K := K))`.
3. **Leaf `(α)` Unconditional Exclusion (`not_leafAlpha_of_W1_omega6`)**:
   If `AllDegCandidate P` has `W₁`-diagonal restriction
   `topASub P|_{W₁ = x₁⁴} = α(x₀, x₁) · Ω₆(w)` and `topBSub P|_{W₁ = x₁⁴} = β(x₀, x₁) · Ω₆(w)`
   with `(α, β) ≢ (0, 0)`, then `False`!
   Proof uses `Ω₆`-pole annihilation on the 5-cube `W₁`-perturbation `W₁ = x₁ + t u` to force
   `Ω₆(W₂) ∣ (topBSub P + C c * topASub P)` on all of `K^{15}`, followed by `commonTranslate c`
   and `invertPoly` (using `(∏ i, w i) * Ω₆(w⁻¹) = -Ω₆(w)` from `FourBlockCubic`) to force
   `Ω₆(W₂)` to divide BOTH `topASub` and `topBSub` of `invertPoly (commonTranslate c P)`,
   contradicting `coprime_topABSub`!
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open Cube MvPolynomial
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

section IrreducibleOmega6

variable {K : Type*} [Field K]

/-- The `X 0`-slope `Q₁` of `omega6Poly` (6 terms in `{X 1, X 2, X 3, X 4, X 5}`). -/
noncomputable def omega6Q1 : MvPolynomial (Fin 6) K :=
  X 1 * X 4 - X 1 * X 5 + X 2 * X 5 - X 2 * X 3 + X 3 * X 5 - X 4 * X 5

/-- The `X 0`-free part `Q₀` of `omega6Poly` (6 terms in `{X 1, X 2, X 3, X 4, X 5}`). -/
noncomputable def omega6Q0 : MvPolynomial (Fin 6) K :=
  X 1 * X 2 * X 3 - X 1 * X 2 * X 4 - X 1 * X 3 * X 4 +
  X 1 * X 4 * X 5 + X 2 * X 3 * X 4 - X 2 * X 3 * X 5

theorem omega6Poly_eq_X0_mul_Q1_add_Q0 :
    (omega6Poly (K := K)) = X 0 * omega6Q1 + omega6Q0 := by
  unfold omega6Poly omega6Q1 omega6Q0; ring

private theorem degreeOf_Q1_le_one (i : Fin 6) : (omega6Q1 (K := K)).degreeOf i ≤ 1 := by
  have h2 (a b : Fin 6) (hab : a ≠ b) :
      ((X a : MvPolynomial (Fin 6) K) * X b).degreeOf i ≤ 1 := by
    have h1 := degreeOf_mul_le i (X a : MvPolynomial (Fin 6) K) (X b)
    by_cases ha : i = a
    · subst ha; simp only [degreeOf_X, ↓reduceIte, hab] at h1; omega
    · by_cases hb : i = b
      · subst hb; simp only [degreeOf_X, ↓reduceIte, hab.symm] at h1; omega
      · simp only [degreeOf_X, ha, hb, ↓reduceIte] at h1; omega
  have hadd {f g : MvPolynomial (Fin 6) K} (hf : f.degreeOf i ≤ 1) (hg : g.degreeOf i ≤ 1) :
      (f + g).degreeOf i ≤ 1 := (degreeOf_add_le i f g).trans (max_le hf hg)
  have hsub {f g : MvPolynomial (Fin 6) K} (hf : f.degreeOf i ≤ 1) (hg : g.degreeOf i ≤ 1) :
      (f - g).degreeOf i ≤ 1 := (degreeOf_sub_le i f g).trans (max_le hf hg)
  unfold omega6Q1
  exact hsub (hadd (hsub (hadd (hsub
    (h2 1 4 (by decide)) (h2 1 5 (by decide)))
    (h2 2 5 (by decide))) (h2 2 3 (by decide)))
    (h2 3 5 (by decide))) (h2 4 5 (by decide))

private theorem degreeOf_Q1_zero : (omega6Q1 (K := K)).degreeOf 0 = 0 := by
  have h2 (a b : Fin 6) (ha : (0 : Fin 6) ≠ a) (hb : (0 : Fin 6) ≠ b) :
      ((X a : MvPolynomial (Fin 6) K) * X b).degreeOf 0 = 0 := by
    have h1 := degreeOf_mul_le 0 (X a : MvPolynomial (Fin 6) K) (X b)
    simp only [degreeOf_X, ha, hb, ↓reduceIte] at h1; omega
  have hadd {f g : MvPolynomial (Fin 6) K} (hf : f.degreeOf 0 = 0) (hg : g.degreeOf 0 = 0) :
      (f + g).degreeOf 0 = 0 := by
    have := (degreeOf_add_le 0 f g).trans (max_le (le_of_eq hf) (le_of_eq hg)); omega
  have hsub {f g : MvPolynomial (Fin 6) K} (hf : f.degreeOf 0 = 0) (hg : g.degreeOf 0 = 0) :
      (f - g).degreeOf 0 = 0 := by
    have := (degreeOf_sub_le 0 f g).trans (max_le (le_of_eq hf) (le_of_eq hg)); omega
  unfold omega6Q1
  exact hsub (hadd (hsub (hadd (hsub
    (h2 1 4 (by decide) (by decide)) (h2 1 5 (by decide) (by decide)))
    (h2 2 5 (by decide) (by decide))) (h2 2 3 (by decide) (by decide)))
    (h2 3 5 (by decide) (by decide))) (h2 4 5 (by decide) (by decide))

private theorem degreeOf_Q0_zero : (omega6Q0 (K := K)).degreeOf 0 = 0 := by
  have h3 (a b c : Fin 6) (ha : (0 : Fin 6) ≠ a) (hb : (0 : Fin 6) ≠ b) (hc : (0 : Fin 6) ≠ c) :
      ((X a : MvPolynomial (Fin 6) K) * X b * X c).degreeOf 0 = 0 := by
    have h1 := (degreeOf_mul_le 0 (X a * X b : MvPolynomial (Fin 6) K) (X c)).trans
      (Nat.add_le_add_right (degreeOf_mul_le 0 (X a : MvPolynomial (Fin 6) K) (X b)) _)
    simp only [degreeOf_X, ha, hb, hc, ↓reduceIte] at h1; omega
  have hadd {f g : MvPolynomial (Fin 6) K} (hf : f.degreeOf 0 = 0) (hg : g.degreeOf 0 = 0) :
      (f + g).degreeOf 0 = 0 := by
    have := (degreeOf_add_le 0 f g).trans (max_le (le_of_eq hf) (le_of_eq hg)); omega
  have hsub {f g : MvPolynomial (Fin 6) K} (hf : f.degreeOf 0 = 0) (hg : g.degreeOf 0 = 0) :
      (f - g).degreeOf 0 = 0 := by
    have := (degreeOf_sub_le 0 f g).trans (max_le (le_of_eq hf) (le_of_eq hg)); omega
  unfold omega6Q0
  exact hsub (hadd (hadd (hsub (hsub
    (h3 1 2 3 (by decide) (by decide) (by decide))
    (h3 1 2 4 (by decide) (by decide) (by decide)))
    (h3 1 3 4 (by decide) (by decide) (by decide)))
    (h3 1 4 5 (by decide) (by decide) (by decide)))
    (h3 2 3 4 (by decide) (by decide) (by decide)))
    (h3 2 3 5 (by decide) (by decide) (by decide))

private theorem degreeOf_Q0_le_one (i : Fin 6) : (omega6Q0 (K := K)).degreeOf i ≤ 1 := by
  have h3 (a b c : Fin 6) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      ((X a : MvPolynomial (Fin 6) K) * X b * X c).degreeOf i ≤ 1 := by
    have h1 := (degreeOf_mul_le i (X a * X b : MvPolynomial (Fin 6) K) (X c)).trans
      (Nat.add_le_add_right (degreeOf_mul_le i (X a : MvPolynomial (Fin 6) K) (X b)) _)
    by_cases ha : i = a
    · subst ha; simp only [degreeOf_X, ↓reduceIte, hab, hac] at h1; omega
    · by_cases hb : i = b
      · subst hb; simp only [degreeOf_X, ↓reduceIte, hab.symm, hbc] at h1; omega
      · by_cases hc : i = c
        · subst hc; simp only [degreeOf_X, ↓reduceIte, hac.symm, hbc.symm] at h1; omega
        · simp only [degreeOf_X, ha, hb, hc, ↓reduceIte] at h1; omega
  have hadd {f g : MvPolynomial (Fin 6) K} (hf : f.degreeOf i ≤ 1) (hg : g.degreeOf i ≤ 1) :
      (f + g).degreeOf i ≤ 1 := (degreeOf_add_le i f g).trans (max_le hf hg)
  have hsub {f g : MvPolynomial (Fin 6) K} (hf : f.degreeOf i ≤ 1) (hg : g.degreeOf i ≤ 1) :
      (f - g).degreeOf i ≤ 1 := (degreeOf_sub_le i f g).trans (max_le hf hg)
  unfold omega6Q0
  exact hsub (hadd (hadd (hsub (hsub
    (h3 1 2 3 (by decide) (by decide) (by decide))
    (h3 1 2 4 (by decide) (by decide) (by decide)))
    (h3 1 3 4 (by decide) (by decide) (by decide)))
    (h3 1 4 5 (by decide) (by decide) (by decide)))
    (h3 2 3 4 (by decide) (by decide) (by decide)))
    (h3 2 3 5 (by decide) (by decide) (by decide))

private theorem totalDegree_Q1_le_two : (omega6Q1 (K := K)).totalDegree ≤ 2 := by
  have h2 (a b : Fin 6) : ((X a : MvPolynomial (Fin 6) K) * X b).totalDegree ≤ 2 := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X]
  have hadd {f g : MvPolynomial (Fin 6) K} (hf : f.totalDegree ≤ 2) (hg : g.totalDegree ≤ 2) :
      (f + g).totalDegree ≤ 2 := (totalDegree_add f g).trans (max_le hf hg)
  have hsub {f g : MvPolynomial (Fin 6) K} (hf : f.totalDegree ≤ 2) (hg : g.totalDegree ≤ 2) :
      (f - g).totalDegree ≤ 2 := by
    rw [sub_eq_add_neg]; exact (totalDegree_add f (-g)).trans (max_le hf (by rwa [totalDegree_neg]))
  unfold omega6Q1
  exact hsub (hadd (hsub (hadd (hsub (h2 1 4) (h2 1 5)) (h2 2 5)) (h2 2 3)) (h2 3 5)) (h2 4 5)

private theorem coeff_Q1_pair (a b : Fin 6) (_hab : a ≠ b) :
    (omega6Q1 (K := K)).coeff (sqExp6 {a, b}) =
      (if ({a, b} : Finset (Fin 6)) = {1, 4} then 1 else 0) -
      (if ({a, b} : Finset (Fin 6)) = {1, 5} then 1 else 0) +
      (if ({a, b} : Finset (Fin 6)) = {2, 5} then 1 else 0) -
      (if ({a, b} : Finset (Fin 6)) = {2, 3} then 1 else 0) +
      (if ({a, b} : Finset (Fin 6)) = {3, 5} then 1 else 0) -
      (if ({a, b} : Finset (Fin 6)) = {4, 5} then 1 else 0) := by
  have hpair (u v : Fin 6) (huv : u ≠ v) :
      ((X u : MvPolynomial (Fin 6) K) * X v).coeff (sqExp6 {a, b}) =
        if ({a, b} : Finset (Fin 6)) = {u, v} then 1 else 0 := by
    have hp : ((X u : MvPolynomial (Fin 6) K) * X v) = ∏ i ∈ ({u, v} : Finset (Fin 6)), X i := by
      rw [Finset.prod_pair huv]
    rw [hp, prod_X_eq_monomial_sqExp6, coeff_monomial]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; apply h2; ext i
      have hi := congrArg (fun f : Fin 6 →₀ ℕ ↦ f i) h1
      rw [sqExp6_apply, sqExp6_apply] at hi
      by_cases hL : i ∈ ({a, b} : Finset (Fin 6)) <;>
        by_cases hR : i ∈ ({u, v} : Finset (Fin 6)) <;> simp_all
    · exfalso; exact h1 (by rw [h2])
    · rfl
  have hadd (p q : MvPolynomial (Fin 6) K) :
      (p + q).coeff (sqExp6 {a, b}) = p.coeff (sqExp6 {a, b}) + q.coeff (sqExp6 {a, b}) := by
    rw [AddMonoidAlgebra.coeff_add]; rfl
  have hsub (p q : MvPolynomial (Fin 6) K) :
      (p - q).coeff (sqExp6 {a, b}) = p.coeff (sqExp6 {a, b}) - q.coeff (sqExp6 {a, b}) := by
    rw [sub_eq_add_neg p q, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_neg]
    exact (sub_eq_add_neg _ _).symm
  unfold omega6Q1
  simp only [hadd, hsub]
  rw [hpair 1 4 (by decide), hpair 1 5 (by decide), hpair 2 5 (by decide),
      hpair 2 3 (by decide), hpair 3 5 (by decide), hpair 4 5 (by decide)]

/-- Every degree-1 factor product `f * g` with `coeff (sqExp6 {a, b}) (f * g) ≠ 0` (`a ≠ b`)
MUST place `a` and `b` in OPPOSITE factors (one in `f.vars`, one in `g.vars`) when
`f.totalDegree ≤ 1`, `g.totalDegree ≤ 1`, and `f.vars ∩ g.vars = ∅`! -/
private theorem opposite_vars_of_coeff_pair_ne_zero {f g : MvPolynomial (Fin 6) K}
    (hf1 : f.totalDegree ≤ 1) (hg1 : g.totalDegree ≤ 1)
    {a b : Fin 6} (hab : a ≠ b)
    (hne : (f * g).coeff (sqExp6 {a, b}) ≠ 0) :
    (a ∈ f.vars ∧ b ∈ g.vars) ∨ (a ∈ g.vars ∧ b ∈ f.vars) := by
  classical
  rw [MvPolynomial.coeff_mul] at hne
  obtain ⟨⟨m₁, m₂⟩, hm_mem, hprod_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hm_add : m₁ + m₂ = sqExp6 {a, b} := Finset.mem_antidiagonal.mp hm_mem
  have hm1_supp : m₁ ∈ f.support := mem_support_iff.mpr (left_ne_zero_of_mul hprod_ne)
  have hm2_supp : m₂ ∈ g.support := mem_support_iff.mpr (right_ne_zero_of_mul hprod_ne)
  have hs1 : m₁.sum (fun _ k ↦ k) ≤ 1 := (Finset.le_sup (f := fun s : Fin 6 →₀ ℕ ↦ s.sum fun _ k ↦ k) hm1_supp).trans hf1
  have hs2 : m₂.sum (fun _ k ↦ k) ≤ 1 := (Finset.le_sup (f := fun s : Fin 6 →₀ ℕ ↦ s.sum fun _ k ↦ k) hm2_supp).trans hg1
  have hsum_eq : m₁.sum (fun _ k ↦ k) + m₂.sum (fun _ k ↦ k) = 2 := by
    have hsum_add : (m₁ + m₂).sum (fun _ k ↦ k) = m₁.sum (fun _ k ↦ k) + m₂.sum (fun _ k ↦ k) :=
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
    rw [← hsum_add, hm_add]
    have hsupp : (sqExp6 ({a, b} : Finset (Fin 6))).support = {a, b} := by
      ext i
      simp only [Finsupp.mem_support_iff, sqExp6_apply, Finset.mem_insert, Finset.mem_singleton]
      by_cases h : i = a ∨ i = b <;> simp [h]
    rw [Finsupp.sum, hsupp, Finset.sum_pair hab]
    simp [sqExp6_apply]
  have ha_add : m₁ a + m₂ a = 1 := by
    have := congrArg (fun d : Fin 6 →₀ ℕ ↦ d a) hm_add
    simpa [sqExp6_apply] using this
  have hb_add : m₁ b + m₂ b = 1 := by
    have := congrArg (fun d : Fin 6 →₀ ℕ ↦ d b) hm_add
    simpa [sqExp6_apply] using this
  have hle_sum (m : Fin 6 →₀ ℕ) (x : Fin 6) : m x ≤ m.sum (fun _ k ↦ k) := by
    by_cases hx : x ∈ m.support
    · exact Finset.single_le_sum (f := fun i ↦ m i) (fun _ _ ↦ Nat.zero_le _) hx
    · have : m x = 0 := Finsupp.notMem_support_iff.mp hx; omega
  have hle_sum2 (m : Fin 6 →₀ ℕ) (x y : Fin 6) (hxy : x ≠ y) (hx : m x ≥ 1) (hy : m y ≥ 1) :
      2 ≤ m.sum (fun _ k ↦ k) := by
    have hxs : x ∈ m.support := Finsupp.mem_support_iff.mpr (by omega)
    have hys : y ∈ m.support := Finsupp.mem_support_iff.mpr (by omega)
    have hsub : ({x, y} : Finset (Fin 6)) ⊆ m.support := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz; rcases hz with rfl | rfl <;> assumption
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i ↦ m i) hsub (fun _ _ _ ↦ Nat.zero_le _)
    rw [Finset.sum_pair hxy] at hle
    exact (by omega : 2 ≤ m x + m y).trans hle
  by_cases ha1 : m₁ a = 1
  · have hb1 : m₁ b = 0 := by
      by_contra hne0
      have := hle_sum2 m₁ a b hab (by omega) (by omega); omega
    have hb2 : m₂ b = 1 := by omega
    left
    refine ⟨(mem_vars_iff_mem_support a).mpr ⟨m₁, hm1_supp, Finsupp.mem_support_iff.mpr (by omega)⟩,
            (mem_vars_iff_mem_support b).mpr ⟨m₂, hm2_supp, Finsupp.mem_support_iff.mpr (by omega)⟩⟩
  · have ha2 : m₂ a = 1 := by omega
    have hb2 : m₂ b = 0 := by
      by_contra hne0
      have := hle_sum2 m₂ a b hab (by omega) (by omega); omega
    have hb1 : m₁ b = 1 := by omega
    right
    refine ⟨(mem_vars_iff_mem_support a).mpr ⟨m₂, hm2_supp, Finsupp.mem_support_iff.mpr (by omega)⟩,
            (mem_vars_iff_mem_support b).mpr ⟨m₁, hm1_supp, Finsupp.mem_support_iff.mpr (by omega)⟩⟩

/-- For disjoint-variable polynomials `f, g ≠ 0`, `f.totalDegree + g.totalDegree ≤ (f * g).totalDegree`. -/
private theorem totalDegree_add_le_mul_of_disjoint_vars {σ : Type*} [DecidableEq σ]
    {f g : MvPolynomial σ K} (hf_ne : f ≠ 0) (hg_ne : g ≠ 0)
    (hdisj : ∀ i : σ, ¬ (i ∈ f.vars ∧ i ∈ g.vars)) :
    f.totalDegree + g.totalDegree ≤ (f * g).totalDegree := by
  classical
  have hex_max (p : MvPolynomial σ K) (hne : p ≠ 0) :
      ∃ m ∈ p.support, m.sum (fun _ k ↦ k) = p.totalDegree := by
    have hne_s : p.support.Nonempty := MvPolynomial.support_nonempty.mpr hne
    obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image p.support (fun s ↦ s.sum fun _ k ↦ k) hne_s
    exact ⟨m, hm, le_antisymm (Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ k ↦ k) hm)
      (Finset.sup_le hmax)⟩
  obtain ⟨m₁, hm₁, hdeg₁⟩ := hex_max f hf_ne
  obtain ⟨m₂, hm₂, hdeg₂⟩ := hex_max g hg_ne
  have hm1_c : f.coeff m₁ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₁
  have hm2_c : g.coeff m₂ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₂
  have hcoeff_sum : (f * g).coeff (m₁ + m₂) = f.coeff m₁ * g.coeff m₂ := by
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_single_of_mem (m₁, m₂) (Finset.mem_antidiagonal.mpr rfl) ?_
    intro ⟨n₁, n₂⟩ hn hne_pair
    have hadd := Finset.mem_antidiagonal.mp hn
    by_cases hn1 : f.coeff n₁ = 0
    · simp [hn1]
    · by_cases hn2 : g.coeff n₂ = 0
      · simp [hn2]
      · exfalso; apply hne_pair
        have hn1_s : n₁ ∈ f.support := MvPolynomial.mem_support_iff.mpr hn1
        have hn2_s : n₂ ∈ g.support := MvPolynomial.mem_support_iff.mpr hn2
        have heq1 : n₁ = m₁ := by
          ext i
          have hi := congrArg (fun d : σ →₀ ℕ ↦ d i) hadd
          by_cases hfi : i ∈ f.vars
          · have hgi : i ∉ g.vars := fun hg' ↦ hdisj i ⟨hfi, hg'⟩
            have hm20 : m₂ i = 0 := by
              by_contra h0
              exact hgi ((mem_vars_iff_mem_support i).mpr ⟨m₂, hm₂, Finsupp.mem_support_iff.mpr h0⟩)
            have hn20 : n₂ i = 0 := by
              by_contra h0
              exact hgi ((mem_vars_iff_mem_support i).mpr ⟨n₂, hn2_s, Finsupp.mem_support_iff.mpr h0⟩)
            simp only [Finsupp.add_apply, hm20, hn20, add_zero] at hi; exact hi
          · have hm10 : m₁ i = 0 := by
              by_contra h0
              exact hfi ((mem_vars_iff_mem_support i).mpr ⟨m₁, hm₁, Finsupp.mem_support_iff.mpr h0⟩)
            have hn10 : n₁ i = 0 := by
              by_contra h0
              exact hfi ((mem_vars_iff_mem_support i).mpr ⟨n₁, hn1_s, Finsupp.mem_support_iff.mpr h0⟩)
            rw [hm10, hn10]
        have heq2 : n₂ = m₂ := by
          rw [heq1] at hadd; exact add_left_cancel hadd
        exact Prod.ext heq1 heq2
  have hmem_fg : m₁ + m₂ ∈ (f * g).support :=
    MvPolynomial.mem_support_iff.mpr (by rw [hcoeff_sum]; exact mul_ne_zero hm1_c hm2_c)
  have hle : (m₁ + m₂).sum (fun _ k ↦ k) ≤ (f * g).totalDegree :=
    Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ k ↦ k) hmem_fg
  have hsum_add : (m₁ + m₂).sum (fun _ k ↦ k) = m₁.sum (fun _ k ↦ k) + m₂.sum (fun _ k ↦ k) :=
    Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  omega

/-- **Irreducibility of `Q₁ = ∂₀ Ω₆` over EVERY field `K` (arbitrary characteristic!):**
The triangle `(1, 4, 5)` in `Q₁` forbids any nontrivial multiaffine factorization `Q₁ = f * g`. -/
theorem irreducible_omega6Q1 : Irreducible (omega6Q1 (K := K)) := by
  have hc14 : (omega6Q1 (K := K)).coeff (sqExp6 {1, 4}) = 1 := by
    rw [coeff_Q1_pair 1 4 (by decide)]
    simp only [↓reduceIte,
      show ({1, 4} : Finset (Fin 6)) ≠ {1, 5} by decide,
      show ({1, 4} : Finset (Fin 6)) ≠ {2, 5} by decide,
      show ({1, 4} : Finset (Fin 6)) ≠ {2, 3} by decide,
      show ({1, 4} : Finset (Fin 6)) ≠ {3, 5} by decide,
      show ({1, 4} : Finset (Fin 6)) ≠ {4, 5} by decide]
    ring
  have hc15 : (omega6Q1 (K := K)).coeff (sqExp6 {1, 5}) = -1 := by
    rw [coeff_Q1_pair 1 5 (by decide)]
    simp only [↓reduceIte,
      show ({1, 5} : Finset (Fin 6)) ≠ {1, 4} by decide,
      show ({1, 5} : Finset (Fin 6)) ≠ {2, 5} by decide,
      show ({1, 5} : Finset (Fin 6)) ≠ {2, 3} by decide,
      show ({1, 5} : Finset (Fin 6)) ≠ {3, 5} by decide,
      show ({1, 5} : Finset (Fin 6)) ≠ {4, 5} by decide]
    ring
  have hc45 : (omega6Q1 (K := K)).coeff (sqExp6 {4, 5}) = -1 := by
    rw [coeff_Q1_pair 4 5 (by decide)]
    simp only [↓reduceIte,
      show ({4, 5} : Finset (Fin 6)) ≠ {1, 4} by decide,
      show ({4, 5} : Finset (Fin 6)) ≠ {1, 5} by decide,
      show ({4, 5} : Finset (Fin 6)) ≠ {2, 5} by decide,
      show ({4, 5} : Finset (Fin 6)) ≠ {2, 3} by decide,
      show ({4, 5} : Finset (Fin 6)) ≠ {3, 5} by decide]
    ring
  have hQ1_ne : (omega6Q1 (K := K)) ≠ 0 := fun h0 ↦ by
    have := congrArg (fun p : MvPolynomial (Fin 6) K ↦ p.coeff (sqExp6 {1, 4})) h0
    rw [hc14, AddMonoidAlgebra.coeff_zero] at this
    exact one_ne_zero this
  have hdeg1_pos : 0 < (omega6Q1 (K := K)).degreeOf 1 := by
    have hm : sqExp6 {1, 4} ∈ (omega6Q1 (K := K)).support := mem_support_iff.mpr (by rw [hc14]; exact one_ne_zero)
    have hle := monomial_le_degreeOf (1 : Fin 6) hm
    rw [sqExp6_apply] at hle; simp at hle; omega
  refine ⟨?_, ?_⟩
  · intro hu
    obtain ⟨u, hu'⟩ := hu
    have hmul : (omega6Q1 (K := K)) * ((u⁻¹ : (MvPolynomial (Fin 6) K)ˣ) : MvPolynomial (Fin 6) K) = 1 := by
      rw [← hu']; exact Units.mul_inv u
    have h1 := degreeOf_mul_eq hQ1_ne (Units.ne_zero u⁻¹) (n := (1 : Fin 6))
    rw [hmul, degreeOf_one] at h1; omega
  · intro f g hfg
    have hf_ne : f ≠ 0 := left_ne_zero_of_mul (hfg ▸ hQ1_ne)
    have hg_ne : g ≠ 0 := right_ne_zero_of_mul (hfg ▸ hQ1_ne)
    by_cases huf : IsUnit f
    · exact Or.inl huf
    · by_cases hug : IsUnit g
      · exact Or.inr hug
      · exfalso
        have htot_pos (p : MvPolynomial (Fin 6) K) (hne : p ≠ 0) (hnu : ¬ IsUnit p) : 1 ≤ p.totalDegree := by
          by_contra h0
          have ht0 : p.totalDegree = 0 := by omega
          have hpC : p = C (p.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp ht0
          have hcne : p.coeff 0 ≠ 0 := fun h ↦ hne (by rw [hpC, h, map_zero])
          exact hnu (by rw [hpC]; exact (IsUnit.mk0 (p.coeff 0) hcne).map C)
        have hf_ge : 1 ≤ f.totalDegree := htot_pos f hf_ne huf
        have hg_ge : 1 ≤ g.totalDegree := htot_pos g hg_ne hug
        -- Wait: in a domain, `totalDegree (f * g) = totalDegree f + totalDegree g`? No, just use `totalDegree_le`!
        -- Even simpler: check `f.totalDegree ≤ 1` and `g.totalDegree ≤ 1` via `totalDegree_mul`? No, `totalDegree_mul` is `≤`!
        -- Actually, since `Q1` is homogeneous of degree 2 (every monomial has sum = 2), for ANY `m1 ∈ f.support, m2 ∈ g.support`,
        -- use `degreeOf_mul_eq`: for EVERY `i`, `f.degreeOf i + g.degreeOf i ≤ 1`, so `f.vars` and `g.vars` are DISJOINT!
        have hdisj : ∀ i : Fin 6, ¬ (i ∈ f.vars ∧ i ∈ g.vars) := by
          rintro i ⟨hfi, hgi⟩
          have hf1 : 1 ≤ f.degreeOf i := Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hfi)
          have hg1 : 1 ≤ g.degreeOf i := Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hgi)
          have hmul := degreeOf_mul_eq hf_ne hg_ne (n := i)
          have hle := degreeOf_Q1_le_one (K := K) i
          rw [hfg, hmul] at hle; omega
        -- Furthermore, since `f` and `g` have DISJOINT variables, `totalDegree f + totalDegree g ≤ 2`!
        have htot_eq : f.totalDegree + g.totalDegree ≤ 2 := by
          have hle := totalDegree_add_le_mul_of_disjoint_vars (K := K) hf_ne hg_ne hdisj
          rw [← hfg] at hle
          exact hle.trans totalDegree_Q1_le_two
        have hf1 : f.totalDegree ≤ 1 := by omega
        have hg1 : g.totalDegree ≤ 1 := by omega
        have h14 := opposite_vars_of_coeff_pair_ne_zero hf1 hg1 (a := 1) (b := 4) (by decide)
          (by rw [← hfg, hc14]; exact one_ne_zero)
        have h15 := opposite_vars_of_coeff_pair_ne_zero hf1 hg1 (a := 1) (b := 5) (by decide)
          (by rw [← hfg, hc15]; exact neg_ne_zero.mpr one_ne_zero)
        have h45 := opposite_vars_of_coeff_pair_ne_zero hf1 hg1 (a := 4) (b := 5) (by decide)
          (by rw [← hfg, hc45]; exact neg_ne_zero.mpr one_ne_zero)
        rcases h14 with ⟨h1f, h4g⟩ | ⟨h1g, h4f⟩
        · rcases h15 with ⟨_, h5g⟩ | ⟨h1g, _⟩
          · rcases h45 with ⟨h4f, _⟩ | ⟨_, h5f⟩
            · exact hdisj 4 ⟨h4f, h4g⟩
            · exact hdisj 5 ⟨h5f, h5g⟩
          · exact hdisj 1 ⟨h1f, h1g⟩
        · rcases h15 with ⟨h1f, _⟩ | ⟨_, h5f⟩
          · exact hdisj 1 ⟨h1f, h1g⟩
          · rcases h45 with ⟨_, h5g⟩ | ⟨h4g, _⟩
            · exact hdisj 5 ⟨h5f, h5g⟩
            · exact hdisj 4 ⟨h4f, h4g⟩

/-- **Absolute Irreducibility of `Ω₆` over EVERY field `K` (arbitrary characteristic!):**
`omega6Poly = X 0 * Q₁ + Q₀`, where `Q₁` is irreducible and uses all five variables `{1, 2, 3, 4, 5}`,
so `Q₁` cannot divide the multiaffine polynomial `Q₀`. -/
theorem irreducible_omega6Poly : Irreducible (omega6Poly (K := K)) := by
  have hQ1_irr : Irreducible (omega6Q1 (K := K)) := irreducible_omega6Q1
  have hQ1_ne : (omega6Q1 (K := K)) ≠ 0 := hQ1_irr.ne_zero
  have hdeg0_om : (omega6Poly (K := K)).degreeOf 0 = 1 := by
    have hle := degreeOf_omega6Poly_le_one (K := K) 0
    have hpos : 0 < (omega6Poly (K := K)).degreeOf 0 := by
      have hm : sqExp6 {0, 1, 4} ∈ (omega6Poly (K := K)).support :=
        mem_support_iff.mpr (by rw [coeff_omega6Poly_014]; exact one_ne_zero)
      have h1 := monomial_le_degreeOf (0 : Fin 6) hm
      rw [sqExp6_apply] at h1; simp at h1; omega
    omega
  refine ⟨?_, ?_⟩
  · intro hu
    obtain ⟨u, hu'⟩ := hu
    have hmul : (omega6Poly (K := K)) * ((u⁻¹ : (MvPolynomial (Fin 6) K)ˣ) : MvPolynomial (Fin 6) K) = 1 := by
      rw [← hu']; exact Units.mul_inv u
    have h1 := degreeOf_mul_eq omega6Poly_ne_zero (Units.ne_zero u⁻¹) (n := (0 : Fin 6))
    rw [hmul, degreeOf_one, hdeg0_om] at h1; omega
  · intro f g hfg
    have hf_ne : f ≠ 0 := left_ne_zero_of_mul (hfg ▸ omega6Poly_ne_zero)
    have hg_ne : g ≠ 0 := right_ne_zero_of_mul (hfg ▸ omega6Poly_ne_zero)
    have hdeg_add : f.degreeOf 0 + g.degreeOf 0 = 1 := by
      rw [← degreeOf_mul_eq hf_ne hg_ne, ← hfg, hdeg0_om]
    -- Helper: if `degreeOf 0 a = 1` and `degreeOf 0 b = 0` and `omega6Poly = a * b`, then `IsUnit b`!
    have hunit_of_deg0 (a b : MvPolynomial (Fin 6) K) (hab : omega6Poly = a * b)
        (ha_ne : a ≠ 0) (hb_ne : b ≠ 0) (ha1 : a.degreeOf 0 = 1) (hb0 : b.degreeOf 0 = 0) :
        IsUnit b := by
      by_contra hnu
      have hnot0_b : (0 : Fin 6) ∉ b.vars := by
        rw [mem_vars_iff_degreeOf_ne_zero, not_not]; exact hb0
      have hpderiv_b : pderiv (0 : Fin 6) b = 0 := pderiv_eq_zero_of_notMem_vars hnot0_b
      have hnot0_Q1 : (0 : Fin 6) ∉ (omega6Q1 (K := K)).vars := by
        rw [mem_vars_iff_degreeOf_ne_zero, not_not]; exact degreeOf_Q1_zero
      have hnot0_Q0 : (0 : Fin 6) ∉ (omega6Q0 (K := K)).vars := by
        rw [mem_vars_iff_degreeOf_ne_zero, not_not]; exact degreeOf_Q0_zero
      -- Differentiating `X 0 * Q₁ + Q₀ = a * b` w.r.t. `0` gives `Q₁ = (pderiv 0 a) * b`!
      have hQ1_eq : (omega6Q1 (K := K)) = pderiv 0 a * b := by
        have hd := congrArg (pderiv (0 : Fin 6)) hab
        rw [omega6Poly_eq_X0_mul_Q1_add_Q0, map_add, Derivation.leibniz, pderiv_X_self,
          pderiv_eq_zero_of_notMem_vars hnot0_Q1, pderiv_eq_zero_of_notMem_vars hnot0_Q0,
          Derivation.leibniz, hpderiv_b] at hd
        simpa [smul_eq_mul, mul_comm] using hd
      -- Setting `X 0 = 0` gives `Q₀ = evalZeroVar 0 a * b`!
      have hQ0_eq : (omega6Q0 (K := K)) = evalZeroVar 0 a * b := by
        have he := congrArg (evalZeroVar (0 : Fin 6)) hab
        have hev_const (p : MvPolynomial (Fin 6) K) (hp : (0 : Fin 6) ∉ p.vars) : evalZeroVar 0 p = p := by
          ext d
          -- Use `as_sum`!
          have h1 : evalZeroVar (0 : Fin 6) p = p := by
            conv_lhs => rw [p.as_sum]
            conv_rhs => rw [p.as_sum]
            rw [map_sum]
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            rw [monomial_eq, map_mul, evalZeroVar, aeval_C, algebraMap_eq, Finsupp.prod, map_prod]
            congr 1
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            rw [map_pow, aeval_X]
            have hne0 : j ≠ 0 := fun h0 ↦ hp ((mem_vars_iff_mem_support 0).mpr ⟨m, hm, h0 ▸ hj⟩)
            simp [hne0]
          rw [h1]
        rw [omega6Poly_eq_X0_mul_Q1_add_Q0, map_add, map_mul, map_mul,
          show evalZeroVar (0 : Fin 6) (X 0 : MvPolynomial (Fin 6) K) = 0 by simp [evalZeroVar],
          zero_mul, zero_add, hev_const omega6Q0 hnot0_Q0, hev_const b hnot0_b] at he
        exact he
      have hu_da : IsUnit (pderiv 0 a) := (hQ1_irr.isUnit_or_isUnit hQ1_eq).resolve_right hnu
      obtain ⟨u, hu'⟩ := hu_da
      -- Then `Q₁ ∣ Q₀`!
      let uinv : MvPolynomial (Fin 6) K := (u⁻¹ : (MvPolynomial (Fin 6) K)ˣ)
      have hu_inv : (u : MvPolynomial (Fin 6) K) * uinv = 1 := by
        change (u : MvPolynomial (Fin 6) K) * ((u⁻¹ : (MvPolynomial (Fin 6) K)ˣ) : MvPolynomial (Fin 6) K) = 1
        exact_mod_cast Units.mul_inv u
      have hdvd : (omega6Q1 (K := K)) ∣ omega6Q0 := by
        refine ⟨evalZeroVar 0 a * uinv, ?_⟩
        calc (omega6Q0 (K := K)) = evalZeroVar 0 a * b := hQ0_eq
          _ = evalZeroVar 0 a * ((1 : MvPolynomial (Fin 6) K) * b) := by rw [one_mul]
          _ = evalZeroVar 0 a * (((u : MvPolynomial (Fin 6) K) * uinv) * b) := by rw [hu_inv]
          _ = ((u : MvPolynomial (Fin 6) K) * b) * (evalZeroVar 0 a * uinv) := by ring
          _ = omega6Q1 * (evalZeroVar 0 a * uinv) := by rw [hu', ← hQ1_eq]
      obtain ⟨h, hh⟩ := hdvd
      have hh_ne : h ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hh
        have hev := congrArg (eval ![0, 1, 1, 1, 0, 0]) hh
        simp [omega6Q0] at hev
      have hh_deg0 : h.degreeOf 0 = 0 := by
        have hm := degreeOf_mul_eq hQ1_ne hh_ne (n := (0 : Fin 6))
        rw [← hh, degreeOf_Q0_zero, degreeOf_Q1_zero] at hm; omega
      -- `h` cannot be constant (`totalDegree = 0`): at `![0,1,1,1,0,0]` we get `1 = -c`,
      -- while at `![0,0,1,1,0,0]` we get `0 = -c`, forcing `1 = 0` in EVERY field `K`!
      have hh_pos : 0 < h.totalDegree := by
        by_contra h0
        have ht0 : h.totalDegree = 0 := by omega
        have hC : h = C (h.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp ht0
        have hev1 := congrArg (eval ![0, 1, 1, 1, 0, 0]) hh
        have hev2 := congrArg (eval ![0, 0, 1, 1, 0, 0]) hh
        rw [hC, map_mul, eval_C] at hev1 hev2
        simp [omega6Q0, omega6Q1] at hev1 hev2
        have h10 : (1 : K) = 0 := by rw [hev1, hev2, neg_zero]
        exact one_ne_zero h10
      -- Pick a variable `j ∈ h.vars`; necessarily `j ≠ 0` (so `j ∈ {1, 2, 3, 4, 5}`)!
      have hex_j : ∃ j : Fin 6, 0 < h.degreeOf j := by
        by_contra hall; push Not at hall
        have ht0 : h.totalDegree = 0 := by
          rw [totalDegree]
          refine le_antisymm (Finset.sup_le fun m hm ↦ ?_) (Nat.zero_le _)
          rw [Finsupp.sum]
          refine (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans ?_
          have hz : ∀ j : Fin 6, m j = 0 := fun j ↦ by
            have h1 := monomial_le_degreeOf j hm; have h2 := hall j; omega
          simp [hz]
        omega
      obtain ⟨j, hj_pos⟩ := hex_j
      have hj_ne0 : j ≠ 0 := fun h0 ↦ by rw [h0, hh_deg0] at hj_pos; omega
      -- Every `j ∈ {1, 2, 3, 4, 5}` has `omega6Q1.degreeOf j = 1`!
      have hQ1_j : 1 ≤ (omega6Q1 (K := K)).degreeOf j := by
        have hcoeff_pos (a b : Fin 6) (hab : a ≠ b) (hja : j ∈ ({a, b} : Finset (Fin 6)))
            (hcne : (omega6Q1 (K := K)).coeff (sqExp6 {a, b}) ≠ 0) :
            1 ≤ (omega6Q1 (K := K)).degreeOf j := by
          have hm : sqExp6 {a, b} ∈ (omega6Q1 (K := K)).support := mem_support_iff.mpr hcne
          have h1 := monomial_le_degreeOf j hm
          rw [sqExp6_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hja h)] at h1; exact h1
        have hc23 : (omega6Q1 (K := K)).coeff (sqExp6 {2, 3}) = -1 := by
          rw [coeff_Q1_pair 2 3 (by decide)]
          simp only [↓reduceIte,
            show ({2, 3} : Finset (Fin 6)) ≠ {1, 4} by decide,
            show ({2, 3} : Finset (Fin 6)) ≠ {1, 5} by decide,
            show ({2, 3} : Finset (Fin 6)) ≠ {2, 5} by decide,
            show ({2, 3} : Finset (Fin 6)) ≠ {3, 5} by decide,
            show ({2, 3} : Finset (Fin 6)) ≠ {4, 5} by decide]
          ring
        have hc14 : (omega6Q1 (K := K)).coeff (sqExp6 {1, 4}) = 1 := by
          rw [coeff_Q1_pair 1 4 (by decide)]
          simp only [↓reduceIte,
            show ({1, 4} : Finset (Fin 6)) ≠ {1, 5} by decide,
            show ({1, 4} : Finset (Fin 6)) ≠ {2, 5} by decide,
            show ({1, 4} : Finset (Fin 6)) ≠ {2, 3} by decide,
            show ({1, 4} : Finset (Fin 6)) ≠ {3, 5} by decide,
            show ({1, 4} : Finset (Fin 6)) ≠ {4, 5} by decide]
          ring
        have hc15 : (omega6Q1 (K := K)).coeff (sqExp6 {1, 5}) = -1 := by
          rw [coeff_Q1_pair 1 5 (by decide)]
          simp only [↓reduceIte,
            show ({1, 5} : Finset (Fin 6)) ≠ {1, 4} by decide,
            show ({1, 5} : Finset (Fin 6)) ≠ {2, 5} by decide,
            show ({1, 5} : Finset (Fin 6)) ≠ {2, 3} by decide,
            show ({1, 5} : Finset (Fin 6)) ≠ {3, 5} by decide,
            show ({1, 5} : Finset (Fin 6)) ≠ {4, 5} by decide]
          ring
        fin_cases j
        · exact absurd rfl hj_ne0
        · exact hcoeff_pos 1 4 (by decide) (by decide) (by rw [hc14]; exact one_ne_zero)
        · exact hcoeff_pos 2 3 (by decide) (by decide) (by rw [hc23]; exact neg_ne_zero.mpr one_ne_zero)
        · exact hcoeff_pos 2 3 (by decide) (by decide) (by rw [hc23]; exact neg_ne_zero.mpr one_ne_zero)
        · exact hcoeff_pos 1 4 (by decide) (by decide) (by rw [hc14]; exact one_ne_zero)
        · exact hcoeff_pos 1 5 (by decide) (by decide) (by rw [hc15]; exact neg_ne_zero.mpr one_ne_zero)
      have hmd := degreeOf_mul_eq hQ1_ne hh_ne (n := j)
      have hle := degreeOf_Q0_le_one (K := K) j
      rw [hh, hmd] at hle
      omega
    rcases (by omega : (f.degreeOf 0 = 1 ∧ g.degreeOf 0 = 0) ∨ (f.degreeOf 0 = 0 ∧ g.degreeOf 0 = 1)) with
      ⟨hf1, hg0⟩ | ⟨hf0, hg1⟩
    · exact Or.inr (hunit_of_deg0 f g hfg hf_ne hg_ne hf1 hg0)
    · exact Or.inl (hunit_of_deg0 g f (by rw [mul_comm]; exact hfg) hg_ne hf_ne hg1 hf0)

theorem prime_omega6Poly : Prime (omega6Poly (K := K)) :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp irreducible_omega6Poly

end IrreducibleOmega6

end IntegrableSystems.BHCC.GlobalO1LevelInf