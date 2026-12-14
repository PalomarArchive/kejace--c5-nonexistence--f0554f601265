module

public import IntegrableSystems.BHCC.Quadric.DiscriminantFirstJet
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# O1 Zero-Endpoint Distinct-Factor Discriminant Reduction (`α = 0`, `Δ = L * M`)

Formalizes `docs/conjectures/o1-zero-endpoint-distinct-discriminant.md`:
when `layerAlpha P = 0` and `layerDisc P = L * M` with two non-associate degree-1
factors `L, M ∈ K[x₁, x₂, x₃]`, there exists a regular consecutive layered pair with
proportional gradients (`HasRegularPropGradPair P`).

Structure following `o1-zero-endpoint-distinct-discriminant.md` §§1–7:
1. Basic `R4 K` / `MvPolynomial` helpers, prime/UFD factorization of degree-2 divisors
   of four degree-1 factors, `pderiv` formulas for `numN` and `numN'`, and equal-constant
   consequences of `exact_upper_mobius` and `exact_lower_mobius`.
2. Four distinct factors (`B, C, B^σ, C^σ` pairwise non-associate) → `False` (§§2–3).
3. Cross association `C ~ B^σ` → `False` (§4).
4. Resonant association `B ~ C^σ` → affine five-step gradient cycle `pullA`, `pullA F = η F`,
   `pullA^[5] H = τ H`, explicit `δ` (§5).
5. Singular Hessian (`t = -r^2`) → `False` via direct degree-2 pullback on `l₀,…,l₃` (§6).
6. Nonsingular Hessian (`t ≠ -r^2`) → 5 distinct eigenvalues of the cyclic coordinate map,
   eigenline zero of `f`, and `HasRegularPropGradPair P` via `hasRegularPropGradPair_of_layer` (§7).
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.Quadric

open Cube MvPolynomial Function

/-! ## 1. Polynomial, UFD, `pderiv`, and Möbius helpers -/

section Helpers

variable {K : Type*} [Field K]

private theorem prime_of_totalDegree_eq_one {σ : Type*} [Finite σ]
    {p : MvPolynomial σ K} (hp : p.totalDegree = 1) : Prime p :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_of_totalDegree_eq_one hp)

private theorem ne_zero_of_totalDegree_eq_one {σ : Type*} {p : MvPolynomial σ K}
    (hp : p.totalDegree = 1) : p ≠ 0 :=
  fun h ↦ by simp [h] at hp

private theorem associated_of_dvd_of_totalDegree_eq_one {σ : Type*}
    {p q : MvPolynomial σ K} (hp : p.totalDegree = 1) (hq : q.totalDegree = 1)
    (hdvd : p ∣ q) : Associated p q := by
  rcases hdvd with ⟨r, hr⟩
  have hp0 : p ≠ 0 := ne_zero_of_totalDegree_eq_one hp
  have hq0 : q ≠ 0 := ne_zero_of_totalDegree_eq_one hq
  have hr0 : r ≠ 0 := fun h ↦ hq0 (by rw [hr, h, mul_zero])
  have hdeg := congrArg MvPolynomial.totalDegree hr
  rw [hq, totalDegree_mul_eq hp0 hr0, hp] at hdeg
  obtain ⟨c, rfl⟩ := totalDegree_eq_zero_iff_exists_C.mp (by omega : r.totalDegree = 0)
  have hc0 : c ≠ 0 := fun h ↦ hr0 (by simp [h])
  exact associated_iff_exists_C_mul.mpr ⟨c, hc0, by rw [hr, mul_comm]⟩

private theorem not_dvd_of_not_associated_deg_one {σ : Type*}
    {p q : MvPolynomial σ K} (hp : p.totalDegree = 1) (hq : q.totalDegree = 1)
    (hna : ¬ Associated p q) : ¬ p ∣ q :=
  fun hdvd ↦ hna (associated_of_dvd_of_totalDegree_eq_one hp hq hdvd)

private theorem associated_rename_iff {σ τ : Type*} {f : σ → τ} (hf : Injective f)
    {p q : MvPolynomial σ K} :
    Associated (rename f p) (rename f q) ↔ Associated p q := by
  simp only [associated_iff_exists_C_mul]
  constructor
  · rintro ⟨c, hc, heq⟩
    refine ⟨c, hc, ?_⟩
    have h1 : rename f q = rename f (C c * p) := by simp [heq]
    exact rename_injective f hf h1
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, hc, by simp⟩

private theorem eq_zero_of_C_mul_eq_C_mul {σ : Type*} {p q : MvPolynomial σ K}
    (hp : p.totalDegree = 1) (hq : q.totalDegree = 1) (hna : ¬ Associated p q)
    {a b : K} (h : C a * p = C b * q) : a = 0 ∧ b = 0 := by
  by_cases ha : a = 0
  · subst ha
    simp only [map_zero, zero_mul] at h
    rcases mul_eq_zero.mp h.symm with hb | hq0
    · exact ⟨rfl, C_eq_zero.mp hb⟩
    · exact absurd hq0 (ne_zero_of_totalDegree_eq_one hq)
  · exfalso
    have hb : b ≠ 0 := by
      intro hb0; subst hb0; simp only [map_zero, zero_mul] at h
      rcases mul_eq_zero.mp h with ha' | hp0
      · exact ha (C_eq_zero.mp ha')
      · exact ne_zero_of_totalDegree_eq_one hp hp0
    apply hna
    refine associated_iff_exists_C_mul.mpr ⟨a * b⁻¹, mul_ne_zero ha (inv_ne_zero hb), ?_⟩
    have h1 := congrArg (C b⁻¹ * ·) h
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hb, map_one, one_mul] at h1
    rw [← h1, mul_comm b⁻¹ a]

private theorem not_dvd_C_mul_iff {σ : Type*} {p q : MvPolynomial σ K}
    {c : K} (hc : c ≠ 0) : p ∣ C c * q ↔ p ∣ q := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨C c⁻¹ * r, ?_⟩
    have h1 := congrArg (C c⁻¹ * ·) hr
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at h1
    rw [h1]; ring
  · rintro ⟨r, rfl⟩
    exact ⟨C c * r, by ring⟩

/-- A prime `p` of degree 1 does not divide a product of degree-1 polynomials non-associate to `p`. -/
private theorem not_dvd_mul_of_deg_one {σ : Type*} [Finite σ]
    {p q r : MvPolynomial σ K} (hp : p.totalDegree = 1)
    (h1 : ¬ p ∣ q) (h2 : ¬ p ∣ r) : ¬ p ∣ q * r := by
  intro hd
  rcases (prime_of_totalDegree_eq_one hp).dvd_or_dvd hd with hq | hr
  · exact h1 hq
  · exact h2 hr

/-- Degree-2 divisor of a product of four degree-1 polynomials is a nonzero constant multiple
of one of the six pairwise products. -/
private theorem dvd_prod_four_deg_one {σ : Type*} [Finite σ]
    {p₁ p₂ p₃ p₄ N : MvPolynomial σ K}
    (h1 : p₁.totalDegree = 1) (h2 : p₂.totalDegree = 1)
    (h3 : p₃.totalDegree = 1) (h4 : p₄.totalDegree = 1)
    (hN : N.totalDegree = 2)
    (hdvd : N ∣ p₁ * p₂ * p₃ * p₄) :
    ∃ c : K, c ≠ 0 ∧
      (N = C c * (p₁ * p₂) ∨ N = C c * (p₁ * p₃) ∨ N = C c * (p₁ * p₄) ∨
       N = C c * (p₂ * p₃) ∨ N = C c * (p₂ * p₄) ∨ N = C c * (p₃ * p₄)) := by
  rcases hdvd with ⟨M, hNM⟩
  have hp1_0 := ne_zero_of_totalDegree_eq_one h1
  have hp2_0 := ne_zero_of_totalDegree_eq_one h2
  have hp3_0 := ne_zero_of_totalDegree_eq_one h3
  have hp4_0 := ne_zero_of_totalDegree_eq_one h4
  have hprod_ne : p₁ * p₂ * p₃ * p₄ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hp1_0 hp2_0) hp3_0) hp4_0
  have hN0 : N ≠ 0 := fun h ↦ by simp [h] at hN
  have hM0 : M ≠ 0 := fun h ↦ hprod_ne (by rw [hNM, h, mul_zero])
  have hprod_deg : (p₁ * p₂ * p₃ * p₄).totalDegree = 4 := by
    rw [totalDegree_mul_eq (mul_ne_zero (mul_ne_zero hp1_0 hp2_0) hp3_0) hp4_0,
      totalDegree_mul_eq (mul_ne_zero hp1_0 hp2_0) hp3_0,
      totalDegree_mul_eq hp1_0 hp2_0, h1, h2, h3, h4]
  have hMdeg : M.totalDegree = 2 := by
    have h := congrArg MvPolynomial.totalDegree hNM
    rw [hprod_deg, totalDegree_mul_eq hN0 hM0, hN] at h; omega
  have hdeg1_dvd_three : ∀ {a b c d : MvPolynomial σ K},
      a.totalDegree = 1 → b.totalDegree = 1 → c.totalDegree = 1 → d.totalDegree = 1 →
      a ∣ b * c * d →
      ∃ u : K, u ≠ 0 ∧ (a = C u * b ∨ a = C u * c ∨ a = C u * d) := by
    intro a b c d ha hb hc hd habcd
    have hpa := prime_of_totalDegree_eq_one ha
    rcases hpa.dvd_or_dvd habcd with hbc | hda
    · rcases hpa.dvd_or_dvd hbc with hab | hac
      · obtain ⟨u, hu, heq⟩ := associated_iff_exists_C_mul.mp
          (associated_of_dvd_of_totalDegree_eq_one ha hb hab).symm
        exact ⟨u, hu, Or.inl heq⟩
      · obtain ⟨u, hu, heq⟩ := associated_iff_exists_C_mul.mp
          (associated_of_dvd_of_totalDegree_eq_one ha hc hac).symm
        exact ⟨u, hu, Or.inr (Or.inl heq)⟩
    · obtain ⟨u, hu, heq⟩ := associated_iff_exists_C_mul.mp
        (associated_of_dvd_of_totalDegree_eq_one ha hd hda).symm
      exact ⟨u, hu, Or.inr (Or.inr heq)⟩
  have hp1_prime := prime_of_totalDegree_eq_one h1
  have hp1_dvd : p₁ ∣ N * M := ⟨p₂ * p₃ * p₄, by rw [← hNM]; ring⟩
  rcases hp1_prime.dvd_or_dvd hp1_dvd with ⟨N1, hN1⟩ | ⟨M1, hM1⟩
  · have hN1_0 : N1 ≠ 0 := fun h ↦ hN0 (by rw [hN1, h, mul_zero])
    have hN1_deg : N1.totalDegree = 1 := by
      have h := congrArg MvPolynomial.totalDegree hN1
      rw [hN, totalDegree_mul_eq hp1_0 hN1_0, h1] at h; omega
    have hN1_dvd : N1 ∣ p₂ * p₃ * p₄ := ⟨M, mul_left_cancel₀ hp1_0 (by
      calc p₁ * (p₂ * p₃ * p₄) = p₁ * p₂ * p₃ * p₄ := by ring
      _ = N * M := hNM
      _ = p₁ * (N1 * M) := by rw [hN1]; ring)⟩
    obtain ⟨u, hu, hcases⟩ := hdeg1_dvd_three hN1_deg h2 h3 h4 hN1_dvd
    refine ⟨u, hu, ?_⟩
    rcases hcases with rfl | rfl | rfl
    · left; rw [hN1]; ring
    · right; left; rw [hN1]; ring
    · right; right; left; rw [hN1]; ring
  · have hM1_0 : M1 ≠ 0 := fun h ↦ hM0 (by rw [hM1, h, mul_zero])
    have hM1_deg : M1.totalDegree = 1 := by
      have h := congrArg MvPolynomial.totalDegree hM1
      rw [hMdeg, totalDegree_mul_eq hp1_0 hM1_0, h1] at h; omega
    have hNM1 : p₂ * p₃ * p₄ = N * M1 := mul_left_cancel₀ hp1_0 (by
      calc p₁ * (p₂ * p₃ * p₄) = p₁ * p₂ * p₃ * p₄ := by ring
      _ = N * M := hNM
      _ = p₁ * (N * M1) := by rw [hM1]; ring)
    have hp2_prime := prime_of_totalDegree_eq_one h2
    have hp2_dvd : p₂ ∣ N * M1 := ⟨p₃ * p₄, by rw [← hNM1]; ring⟩
    rcases hp2_prime.dvd_or_dvd hp2_dvd with ⟨N1, hN1⟩ | ⟨M2, hM2⟩
    · have hN1_0 : N1 ≠ 0 := fun h ↦ hN0 (by rw [hN1, h, mul_zero])
      have hN1_deg : N1.totalDegree = 1 := by
        have h := congrArg MvPolynomial.totalDegree hN1
        rw [hN, totalDegree_mul_eq hp2_0 hN1_0, h2] at h; omega
      have hN1_dvd : N1 ∣ p₃ * p₄ := ⟨M1, mul_left_cancel₀ hp2_0 (by
        calc p₂ * (p₃ * p₄) = p₂ * p₃ * p₄ := by ring
        _ = N * M1 := hNM1
        _ = p₂ * (N1 * M1) := by rw [hN1]; ring)⟩
      rcases (prime_of_totalDegree_eq_one hN1_deg).dvd_or_dvd hN1_dvd with hd3 | hd4
      · obtain ⟨u, hu, heq⟩ := associated_iff_exists_C_mul.mp
          (associated_of_dvd_of_totalDegree_eq_one hN1_deg h3 hd3).symm
        exact ⟨u, hu, Or.inr (Or.inr (Or.inr (Or.inl (by rw [hN1, heq]; ring))))⟩
      · obtain ⟨u, hu, heq⟩ := associated_iff_exists_C_mul.mp
          (associated_of_dvd_of_totalDegree_eq_one hN1_deg h4 hd4).symm
        exact ⟨u, hu, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hN1, heq]; ring)))))⟩
    · have hM2_0 : M2 ≠ 0 := fun h ↦ hM1_0 (by rw [hM2, h, mul_zero])
      have hM2_deg : M2.totalDegree = 0 := by
        have h := congrArg MvPolynomial.totalDegree hM2
        rw [hM1_deg, totalDegree_mul_eq hp2_0 hM2_0, h2] at h; omega
      obtain ⟨c, rfl⟩ := totalDegree_eq_zero_iff_exists_C.mp hM2_deg
      have hc0 : c ≠ 0 := fun h ↦ hM2_0 (by simp [h])
      have h34 : p₃ * p₄ = N * C c := mul_left_cancel₀ hp2_0 (by
        calc p₂ * (p₃ * p₄) = p₂ * p₃ * p₄ := by ring
        _ = N * M1 := hNM1
        _ = p₂ * (N * C c) := by rw [hM2]; ring)
      refine ⟨c⁻¹, inv_ne_zero hc0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))⟩
      have h1 := congrArg (C c⁻¹ * ·) h34
      simp only [mul_comm N (C c), ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul] at h1
      rw [← mul_assoc]; exact h1.symm

private theorem pderiv_comm {σ : Type*} (i j : σ) (p : MvPolynomial σ K) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  ext m
  simp only [coeff_pderiv, Finsupp.add_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [Finsupp.single_eq_of_ne hij, Finsupp.single_eq_of_ne (Ne.symm hij), add_right_comm]
    simp only [add_zero]
    ring

/-! ### `pderiv` and `rename` helpers -/

private theorem pderiv_rename_of_injective {σ τ : Type*} {f : σ → τ} (hf : Injective f)
    (i : σ) (p : MvPolynomial σ K) :
    pderiv (f i) (rename f p) = rename f (pderiv i p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j ih =>
    simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih, map_add]
    congr 1
    by_cases hji : j = i
    · subst hji; simp
    · have hne : f j ≠ f i := fun h ↦ hji (hf h)
      simp [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hne]

private theorem pderiv_rename_of_notMem_range {σ τ : Type*} (f : σ → τ)
    (p : MvPolynomial σ K) {j : τ} (hj : ∀ i, f i ≠ j) :
    pderiv j (rename f p) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hm
  obtain ⟨i, _, hi⟩ := mem_vars_rename f p hm
  exact hj i hi

private theorem pderiv_3_rename_castSucc (q : MvPolynomial (Fin 3) K) :
    pderiv (3 : Fin 4) (rename Fin.castSucc q) = 0 :=
  pderiv_rename_of_notMem_range Fin.castSucc q (fun i ↦ Fin.ne_of_lt i.is_lt)

private theorem pderiv_0_rename_succ (q : MvPolynomial (Fin 3) K) :
    pderiv (0 : Fin 4) (rename Fin.succ q) = 0 :=
  pderiv_rename_of_notMem_range Fin.succ q (fun i ↦ Fin.succ_ne_zero i)

private theorem pderiv_0_rename_castSucc_affine {q : MvPolynomial (Fin 3) K}
    (hq : q.totalDegree ≤ 1) :
    pderiv (0 : Fin 4) (rename Fin.castSucc q) = C (q.coeff (Finsupp.single 0 1)) := by
  have h0 : (0 : Fin 4) = Fin.castSucc (0 : Fin 3) := rfl
  rw [h0, pderiv_rename_of_injective (Fin.castSucc_injective 3),
    pderiv_eq_C_of_totalDegree_le_one hq, rename_C]

private theorem pderiv_3_rename_succ_affine {q : MvPolynomial (Fin 3) K}
    (hq : q.totalDegree ≤ 1) :
    pderiv (3 : Fin 4) (rename Fin.succ q) = C (q.coeff (Finsupp.single 2 1)) := by
  have h3 : (3 : Fin 4) = Fin.succ (2 : Fin 3) := rfl
  rw [h3, pderiv_rename_of_injective (Fin.succ_injective 3),
    pderiv_eq_C_of_totalDegree_le_one hq, rename_C]

private theorem pderiv_3_numN_alpha_zero {P : MvPolynomial (Vertex 4) K}
    (hα : layerAlpha P = 0) {G : MvPolynomial (Fin 5) K} (hG : G.totalDegree ≤ 1) :
    pderiv (3 : Fin 4) (numN P G) =
      C (G.coeff (Finsupp.single 4 1)) * rename Fin.castSucc (layerBeta P) -
        C (G.coeff (Finsupp.single 0 1)) * rename Fin.castSucc (layerGamma P) := by
  rw [numN, centreD, hα, map_zero, zero_mul, zero_add, centrePsiNum]
  have hev : pderiv (3 : Fin 4) (eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K) G) =
      C (G.coeff (Finsupp.single 4 1)) := by
    conv_lhs => rw [eq_affine_of_totalDegree_le_one hG, Fin.sum_univ_five]
    simp only [eval₂_add, eval₂_C, eval₂_mul, eval₂_X, map_add, pderiv_C, Derivation.leibniz,
      smul_eq_mul]
    simp
  simp only [map_add, map_neg, Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul,
    pderiv_3_rename_castSucc, hev]
  simp
  ring

private theorem pderiv_0_numN'_alpha_zero {P : MvPolynomial (Vertex 4) K}
    (hα : layerAlpha P = 0) {G : MvPolynomial (Fin 5) K} (hG : G.totalDegree ≤ 1) :
    pderiv (0 : Fin 4) (numN' P G) =
      C (G.coeff (Finsupp.single 0 1)) * rename Fin.succ (layerGamma P) -
        C (G.coeff (Finsupp.single 4 1)) * rename Fin.succ (layerBeta P) := by
  rw [numN', centreE, hα, map_zero, zero_mul, zero_add, centrePhiNum]
  have hev : pderiv (0 : Fin 4) (eval₂ C (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K) G) =
      C (G.coeff (Finsupp.single 0 1)) := by
    conv_lhs => rw [eq_affine_of_totalDegree_le_one hG, Fin.sum_univ_five]
    simp only [eval₂_add, eval₂_C, eval₂_mul, eval₂_X, map_add, pderiv_C, Derivation.leibniz,
      smul_eq_mul]
    simp
  simp only [map_add, map_neg, Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul,
    pderiv_0_rename_succ, hev]
  simp
  ring

private theorem numN_sum (P : MvPolynomial (Vertex 4) K) {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 5) K) :
    numN P (∑ i ∈ s, f i) = ∑ i ∈ s, numN P (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [numN]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, numN_add, ih]

private theorem numN'_sum (P : MvPolynomial (Vertex 4) K) {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial (Fin 5) K) :
    numN' P (∑ i ∈ s, f i) = ∑ i ∈ s, numN' P (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [numN']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, numN'_add, ih]

private theorem pderiv_layerPoly_weight1 (P : MvPolynomial (Vertex 4) K) :
    pderiv 1 (layerPoly P) = ∑ n : Fin 4, layerGrad P (single4V n) := by
  rw [pderiv_layerPoly P 1]
  have hfilt :
      Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 1) =
        Finset.univ.image single4V := by
    decide
  rw [hfilt, Finset.sum_image]
  intro i _ j _ hij
  by_contra hne
  have := congrFun hij i
  simp [single4V, bot4V, hne] at this

private theorem pderiv_layerPoly_weight3 (P : MvPolynomial (Vertex 4) K) :
    pderiv 3 (layerPoly P) = ∑ n : Fin 4, layerGrad P (lagW3 n) := by
  rw [pderiv_layerPoly P 3]
  have hfilt :
      Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 3) =
        Finset.univ.image lagW3 := by
    decide
  rw [hfilt, Finset.sum_image]
  intro i _ j _ hij
  by_contra hne
  have := congrFun hij i
  simp [lagW3, top4V, hne] at this

private theorem pderiv_layerPoly_weight0 (P : MvPolynomial (Vertex 4) K) :
    pderiv 0 (layerPoly P) = layerGrad P bot4V := by
  rw [pderiv_layerPoly P 0]
  have hfilt : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 0) = {bot4V} := by
    ext v; simp [weightFin5_eq_zero_iff]
  rw [hfilt, Finset.sum_singleton]

private theorem pderiv_layerPoly_weight4 (P : MvPolynomial (Vertex 4) K) :
    pderiv 4 (layerPoly P) = layerGrad P top4V := by
  rw [pderiv_layerPoly P 4]
  have hfilt : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 4) = {top4V} := by
    ext v; simp [weightFin5_eq_four_iff]
  rw [hfilt, Finset.sum_singleton]

private theorem totalDegree_pderiv_layerPoly_le {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (k : Fin 5) : (pderiv k (layerPoly P)).totalDegree ≤ 1 := by
  rw [pderiv_layerPoly P k]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun v _ ↦ totalDegree_layerGrad_le hQ v)

private theorem pderiv_0_pderiv_mid_layerPoly {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    (i : Fin 3) :
    pderiv 0 (pderiv (midToFin5 i) (layerPoly P)) =
      C ((layerBeta P).coeff (Finsupp.single i 1)) := by
  rw [pderiv_comm, pderiv_layerPoly_weight0, layerGrad_bot4V hQ, map_add, Derivation.leibniz,
    pderiv_C, pderiv_X, smul_eq_mul, smul_eq_mul]
  have h4 : midToFin5 i ≠ 4 := by fin_cases i <;> decide
  simp only [Pi.single_eq_of_ne h4.symm, mul_zero, add_zero, zero_add]
  rw [pderiv_rename_of_injective (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [midToFin5]),
    pderiv_eq_C_of_totalDegree_le_one (totalDegree_layerBeta_le hQ), rename_C]

private theorem pderiv_4_pderiv_mid_layerPoly {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    (i : Fin 3) :
    pderiv 4 (pderiv (midToFin5 i) (layerPoly P)) =
      C ((layerGamma P).coeff (Finsupp.single i 1)) := by
  rw [pderiv_comm, pderiv_layerPoly_weight4, layerGrad_top4V hQ, map_add, Derivation.leibniz,
    pderiv_C, pderiv_X, smul_eq_mul, smul_eq_mul]
  have h0 : midToFin5 i ≠ 0 := by fin_cases i <;> decide
  simp only [Pi.single_eq_of_ne h0.symm, mul_zero, add_zero, zero_add]
  rw [pderiv_rename_of_injective (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [midToFin5]),
    pderiv_eq_C_of_totalDegree_le_one (totalDegree_layerGamma_le hQ), rename_C]

private theorem sum_pCoeff_eq_beta0 {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) :
    ∑ i : Fin 4, pCoeff P i = (layerBeta P).coeff (Finsupp.single 0 1) := by
  apply C_injective (σ := Fin 5) (R := K)
  have h1 := pderiv_0_pderiv_mid_layerPoly hQ 0
  change pderiv 0 (pderiv 1 (layerPoly P)) = C ((layerBeta P).coeff (Finsupp.single 0 1)) at h1
  rw [pderiv_layerPoly_weight1, map_sum] at h1
  simp only [pderiv_0_layerGrad_single4V hQ] at h1
  simpa only [map_sum] using h1

private theorem sum_rCoeff_eq_gamma2 {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) :
    ∑ i : Fin 4, rCoeff P i = (layerGamma P).coeff (Finsupp.single 2 1) := by
  apply C_injective (σ := Fin 5) (R := K)
  have h1 := pderiv_4_pderiv_mid_layerPoly hQ 2
  change pderiv 4 (pderiv 3 (layerPoly P)) = C ((layerGamma P).coeff (Finsupp.single 2 1)) at h1
  rw [pderiv_layerPoly_weight3, map_sum] at h1
  simp only [pderiv_4_layerGrad_lagW3 hQ] at h1
  simpa only [map_sum] using h1

private theorem coeff_0_F1 {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) :
    (pderiv 1 (layerPoly P)).coeff (Finsupp.single 0 1) =
      (layerBeta P).coeff (Finsupp.single 0 1) := by
  apply C_injective (σ := Fin 5) (R := K)
  rw [← pderiv_eq_C_of_totalDegree_le_one (totalDegree_pderiv_layerPoly_le hQ 1)]
  exact pderiv_0_pderiv_mid_layerPoly hQ 0

private theorem coeff_4_F1 {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) :
    (pderiv 1 (layerPoly P)).coeff (Finsupp.single 4 1) =
      (layerGamma P).coeff (Finsupp.single 0 1) := by
  apply C_injective (σ := Fin 5) (R := K)
  rw [← pderiv_eq_C_of_totalDegree_le_one (totalDegree_pderiv_layerPoly_le hQ 1)]
  exact pderiv_4_pderiv_mid_layerPoly hQ 0

private theorem coeff_0_F3 {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) :
    (pderiv 3 (layerPoly P)).coeff (Finsupp.single 0 1) =
      (layerBeta P).coeff (Finsupp.single 2 1) := by
  apply C_injective (σ := Fin 5) (R := K)
  rw [← pderiv_eq_C_of_totalDegree_le_one (totalDegree_pderiv_layerPoly_le hQ 3)]
  exact pderiv_0_pderiv_mid_layerPoly hQ 2

private theorem coeff_4_F3 {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) :
    (pderiv 3 (layerPoly P)).coeff (Finsupp.single 4 1) =
      (layerGamma P).coeff (Finsupp.single 2 1) := by
  apply C_injective (σ := Fin 5) (R := K)
  rw [← pderiv_eq_C_of_totalDegree_le_one (totalDegree_pderiv_layerPoly_le hQ 3)]
  exact pderiv_4_pderiv_mid_layerPoly hQ 2

/-! ### Divisibility, injectivity, and Möbius equality under `α = 0` and `¬ Associated β γ` -/

private theorem not_centreD_dvd_centrePsiNum {P : MvPolynomial (Vertex 4) K}
    (hα : layerAlpha P = 0)
    (hβ : (layerBeta P).totalDegree = 1) (hγ : (layerGamma P).totalDegree = 1)
    (hβγ : ¬ Associated (layerBeta P) (layerGamma P)) :
    ¬ centreD P ∣ centrePsiNum P := by
  intro ⟨Q, hQ⟩
  rw [centreD, hα, map_zero, zero_mul, zero_add, centrePsiNum] at hQ
  have hd := congrArg (pderiv (3 : Fin 4)) hQ
  simp only [map_neg, map_add, Derivation.leibniz, pderiv_X, smul_eq_mul,
    pderiv_3_rename_castSucc] at hd
  simp only [Pi.single_eq_same, mul_one, add_zero] at hd
  have hdvd : rename Fin.castSucc (layerBeta P) ∣ rename Fin.castSucc (layerGamma P) :=
    ⟨- pderiv 3 Q, by linear_combination -hd⟩
  have hB0 : (rename (Fin.castSucc : Fin 3 → Fin 4) (layerBeta P)).totalDegree = 1 := by
    rw [totalDegree_rename_of_injective (Fin.castSucc_injective 3), hβ]
  have hC0 : (rename (Fin.castSucc : Fin 3 → Fin 4) (layerGamma P)).totalDegree = 1 := by
    rw [totalDegree_rename_of_injective (Fin.castSucc_injective 3), hγ]
  exact hβγ ((associated_rename_iff (Fin.castSucc_injective 3)).mp
    (associated_of_dvd_of_totalDegree_eq_one hB0 hC0 hdvd))

private theorem not_centreE_dvd_centrePhiNum {P : MvPolynomial (Vertex 4) K}
    (hα : layerAlpha P = 0)
    (hβ : (layerBeta P).totalDegree = 1) (hγ : (layerGamma P).totalDegree = 1)
    (hβγ : ¬ Associated (layerBeta P) (layerGamma P)) :
    ¬ centreE P ∣ centrePhiNum P := by
  intro ⟨Q, hQ⟩
  rw [centreE, hα, map_zero, zero_mul, zero_add, centrePhiNum] at hQ
  have hd := congrArg (pderiv (0 : Fin 4)) hQ
  simp only [map_neg, map_add, Derivation.leibniz, pderiv_X, smul_eq_mul,
    pderiv_0_rename_succ] at hd
  simp only [Pi.single_eq_same, mul_one, add_zero] at hd
  have hdvd : rename Fin.succ (layerGamma P) ∣ rename Fin.succ (layerBeta P) :=
    ⟨- pderiv 0 Q, by linear_combination -hd⟩
  have hBs : (rename (Fin.succ : Fin 3 → Fin 4) (layerBeta P)).totalDegree = 1 := by
    rw [totalDegree_rename_of_injective (Fin.succ_injective 3), hβ]
  have hCs : (rename (Fin.succ : Fin 3 → Fin 4) (layerGamma P)).totalDegree = 1 := by
    rw [totalDegree_rename_of_injective (Fin.succ_injective 3), hγ]
  exact hβγ ((associated_rename_iff (Fin.succ_injective 3)).mp
    (associated_of_dvd_of_totalDegree_eq_one hCs hBs hdvd).symm)

private theorem centreD_dvd_numN_iff {P : MvPolynomial (Vertex 4) K}
    (hnd : ¬ centreD P ∣ centrePsiNum P) (G : MvPolynomial (Fin 5) K) :
    centreD P ∣ numN P G ↔ G.coeff (Finsupp.single 0 1) = 0 := by
  rw [numN]
  constructor
  · intro hd
    have h1 : centreD P ∣ C (G.coeff (Finsupp.single 0 1)) * centrePsiNum P :=
      (dvd_add_right (dvd_mul_right (centreD P) _)).mp hd
    by_contra hm
    exact hnd ((not_dvd_C_mul_iff hm).mp h1)
  · intro hm
    rw [hm, map_zero, zero_mul, add_zero]
    exact dvd_mul_right _ _

private theorem centreE_dvd_numN'_iff {P : MvPolynomial (Vertex 4) K}
    (hnd : ¬ centreE P ∣ centrePhiNum P) (G : MvPolynomial (Fin 5) K) :
    centreE P ∣ numN' P G ↔ G.coeff (Finsupp.single 4 1) = 0 := by
  rw [numN']
  constructor
  · intro hd
    have h1 : centreE P ∣ C (G.coeff (Finsupp.single 4 1)) * centrePhiNum P :=
      (dvd_add_right (dvd_mul_right (centreE P) _)).mp hd
    by_contra hn
    exact hnd ((not_dvd_C_mul_iff hn).mp h1)
  · intro hn
    rw [hn, map_zero, zero_mul, add_zero]
    exact dvd_mul_right _ _

/-- If `pderiv 3 (numN P G) = 0` for affine `G`, then `centreD P ∣ numN P G`. -/
private theorem centreD_dvd_numN_of_pderiv_3_eq_zero {P : MvPolynomial (Vertex 4) K}
    (hα : layerAlpha P = 0)
    (hβ : (layerBeta P).totalDegree = 1) (hγ : (layerGamma P).totalDegree = 1)
    (hβγ : ¬ Associated (layerBeta P) (layerGamma P))
    {G : MvPolynomial (Fin 5) K} (hG : G.totalDegree ≤ 1)
    (h3 : pderiv (3 : Fin 4) (numN P G) = 0) :
    centreD P ∣ numN P G := by
  rw [pderiv_3_numN_alpha_zero hα hG, sub_eq_zero] at h3
  have hB0 : (rename (Fin.castSucc : Fin 3 → Fin 4) (layerBeta P)).totalDegree = 1 := by
    rw [totalDegree_rename_of_injective (Fin.castSucc_injective 3), hβ]
  have hC0 : (rename (Fin.castSucc : Fin 3 → Fin 4) (layerGamma P)).totalDegree = 1 := by
    rw [totalDegree_rename_of_injective (Fin.castSucc_injective 3), hγ]
  have hna : ¬ Associated (rename (Fin.castSucc : Fin 3 → Fin 4) (layerBeta P))
      (rename Fin.castSucc (layerGamma P)) :=
    fun h ↦ hβγ ((associated_rename_iff (Fin.castSucc_injective 3)).mp h)
  have ⟨_, hm0⟩ := eq_zero_of_C_mul_eq_C_mul hB0 hC0 hna h3
  exact (centreD_dvd_numN_iff (not_centreD_dvd_centrePsiNum hα hβ hγ hβγ) G).mpr hm0

private theorem numN_inj_affine {P : MvPolynomial (Vertex 4) K}
    (hΔ : layerDisc P ≠ 0) (hnd : ¬ centreD P ∣ centrePsiNum P)
    {G₁ G₂ : MvPolynomial (Fin 5) K} (h1 : G₁.totalDegree ≤ 1) (h2 : G₂.totalDegree ≤ 1)
    (heq : numN P G₁ = numN P G₂) : G₁ = G₂ := by
  have hdeg : (G₁ - G₂).totalDegree ≤ 1 := (totalDegree_sub _ _).trans (max_le h1 h2)
  have h0 : numN P (G₁ - G₂) = 0 := by rw [numN_sub, heq, sub_self]
  exact sub_eq_zero.mp (numN_eq_zero_imp_zero_of_not_dvd hΔ hnd hdeg h0)

private theorem numN'_inj_affine {P : MvPolynomial (Vertex 4) K}
    (hΔ : layerDisc P ≠ 0) (hnd : ¬ centreD P ∣ centrePsiNum P)
    {G₁ G₂ : MvPolynomial (Fin 5) K} (h1 : G₁.totalDegree ≤ 1) (h2 : G₂.totalDegree ≤ 1)
    (heq : numN' P G₁ = numN' P G₂) : G₁ = G₂ := by
  have hdeg : (G₁ - G₂).totalDegree ≤ 1 := (totalDegree_sub _ _).trans (max_le h1 h2)
  have h0 : numN' P (G₁ - G₂) = 0 := by rw [numN'_sub, heq, sub_self]
  exact sub_eq_zero.mp (numN'_eq_zero_imp_zero_of_not_dvd hΔ hnd hdeg h0)

/-- If all `numN P (G_i) = C (c i) * Q` and `centreD P ∤ Q`, then `exact_lower_mobius` forces
all `c i` equal and `pCoeff P i = pCoeff P 0 ≠ 0`. -/
private theorem all_c_eq_of_not_dvd_D [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hcRev : Consistent5 (polyFn (complementPoly P)))
    (hΔ : layerDisc P ≠ 0) (hnd : ¬ centreD P ∣ centrePsiNum P)
    {Q : R4 K} {c : Fin 4 → K} (hc0 : ∀ i, c i ≠ 0)
    (hN : ∀ i, numN P (layerGrad P (single4V i)) = C (c i) * Q)
    (hDQ : ¬ centreD P ∣ Q) :
    (∀ i, c i = c 0) ∧ pCoeff P 0 ≠ 0 ∧ (∀ i, pCoeff P i = pCoeff P 0) := by
  have hG (i : Fin 4) :
      layerGrad P (single4V i) = C (c i * (c 0)⁻¹) * layerGrad P (single4V 0) := by
    apply numN_inj_affine hΔ hnd (totalDegree_layerGrad_le hQ _)
      ((totalDegree_C_mul_le _ _).trans (totalDegree_layerGrad_le hQ _))
    rw [numN_C_mul_arg, hN i, hN 0, ← mul_assoc, ← map_mul, mul_assoc,
      inv_mul_cancel₀ (hc0 0), mul_one]
  have hp_scale (i : Fin 4) : pCoeff P i = c i * (c 0)⁻¹ * pCoeff P 0 := by
    apply C_injective (σ := Fin 5) (R := K)
    rw [← pderiv_0_layerGrad_single4V hQ i, hG i, pderiv_C_mul, pderiv_0_layerGrad_single4V hQ 0]
    simp only [map_mul]
  have hp0_ne : pCoeff P 0 ≠ 0 := by
    intro hp0
    have hcoeff : (layerGrad P (single4V 0)).coeff (Finsupp.single 0 1) = 0 := by
      apply C_injective (σ := Fin 5) (R := K)
      rw [← pderiv_eq_C_of_totalDegree_le_one (totalDegree_layerGrad_le hQ (single4V 0)),
        pderiv_0_layerGrad_single4V hQ 0, hp0]
    have hd : centreD P ∣ numN P (layerGrad P (single4V 0)) :=
      (centreD_dvd_numN_iff hnd _).mpr hcoeff
    rw [hN 0] at hd
    exact hDQ ((not_dvd_C_mul_iff (hc0 0)).mp hd)
  have hp_eq (i : Fin 4) : pCoeff P i = pCoeff P 0 := by
    have hmob := exact_lower_mobius hQ hcRev hΔ i 0
    rw [hG i, numN'_C_mul_arg, hp_scale i] at hmob
    have hrhs : C (pCoeff P 0) * (C (c i * (c 0)⁻¹) * numN' P (layerGrad P (single4V 0))) -
        C (c i * (c 0)⁻¹ * pCoeff P 0) * numN' P (layerGrad P (single4V 0)) = 0 := by
      simp only [map_mul]; ring
    rw [hrhs] at hmob
    have hDE : centreD P * centreE P ≠ 0 := mul_ne_zero (centreD_ne_zero hΔ) (centreE_ne_zero hΔ)
    have hsub := C_eq_zero.mp ((mul_eq_zero.mp hmob).resolve_left hDE)
    exact sub_eq_zero.mp (by rw [← hp_scale i] at hsub; exact hsub)
  refine ⟨fun i ↦ ?_, hp0_ne, hp_eq⟩
  have h1 := hp_eq i
  rw [hp_scale i] at h1
  have h2 : c i * (c 0)⁻¹ = 1 := mul_right_cancel₀ hp0_ne (by simpa using h1)
  calc c i = c i * (c 0)⁻¹ * c 0 := by field_simp [hc0 0]
  _ = c 0 := by rw [h2, one_mul]

/-- If all `numN P (G_i) = C (c i) * Q` and `centreE P ∤ numN' P (G_{T\0})`, then
`exact_upper_mobius` forces all `c i` equal and `rCoeff P i = rCoeff P 0 ≠ 0`. -/
private theorem all_c_eq_of_not_dvd_E [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P))
    (hΔ : layerDisc P ≠ 0) (hndD : ¬ centreD P ∣ centrePsiNum P)
    (hndE : ¬ centreE P ∣ centrePhiNum P)
    {Q : R4 K} {c : Fin 4 → K} (hc0 : ∀ i, c i ≠ 0)
    (hN : ∀ i, numN P (layerGrad P (single4V i)) = C (c i) * Q)
    (hEQ : ¬ centreE P ∣ numN' P (layerGrad P (lagW3 0))) :
    (∀ i, c i = c 0) ∧ rCoeff P 0 ≠ 0 ∧ (∀ i, rCoeff P i = rCoeff P 0) := by
  have hQ0 : Q ≠ 0 := by
    intro h0; have := hN 0; rw [h0, mul_zero] at this
    exact numN_ne_zero hQ hc hΔ (single4V 0) this
  have hG' (i : Fin 4) :
      layerGrad P (lagW3 i) = C (c 0 * (c i)⁻¹) * layerGrad P (lagW3 0) := by
    apply numN'_inj_affine hΔ hndD (totalDegree_layerGrad_le hQ _)
      ((totalDegree_C_mul_le _ _).trans (totalDegree_layerGrad_le hQ _))
    rw [numN'_C_mul_arg]
    have hcomp_i := numN_complementary hQ hc hΔ i
    have hcomp_0 := numN_complementary hQ hc hΔ 0
    rw [hN i] at hcomp_i; rw [hN 0] at hcomp_0
    have heq : C (c i) * Q * numN' P (layerGrad P (lagW3 i)) =
        C (c 0) * Q * numN' P (layerGrad P (lagW3 0)) := hcomp_i.trans hcomp_0.symm
    have heq' : C (c i) * numN' P (layerGrad P (lagW3 i)) =
        C (c 0) * numN' P (layerGrad P (lagW3 0)) :=
      mul_left_cancel₀ hQ0 (by linear_combination heq)
    have hmul := congrArg (C (c i)⁻¹ * ·) heq'
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hc0 i), map_one, one_mul] at hmul
    rw [hmul, mul_comm (c i)⁻¹ (c 0)]
  have hr_scale (i : Fin 4) : rCoeff P i = c 0 * (c i)⁻¹ * rCoeff P 0 := by
    apply C_injective (σ := Fin 5) (R := K)
    rw [← pderiv_4_layerGrad_lagW3 hQ i, hG' i, pderiv_C_mul, pderiv_4_layerGrad_lagW3 hQ 0]
    simp only [map_mul]
  have hr0_ne : rCoeff P 0 ≠ 0 := by
    intro hr0
    have hcoeff : (layerGrad P (lagW3 0)).coeff (Finsupp.single 4 1) = 0 := by
      apply C_injective (σ := Fin 5) (R := K)
      rw [← pderiv_eq_C_of_totalDegree_le_one (totalDegree_layerGrad_le hQ (lagW3 0)),
        pderiv_4_layerGrad_lagW3 hQ 0, hr0]
    exact hEQ ((centreE_dvd_numN'_iff hndE _).mpr hcoeff)
  have hr_eq (i : Fin 4) : rCoeff P i = rCoeff P 0 := by
    have hmob := exact_upper_mobius hQ hc hΔ i 0
    rw [hG' i, numN_C_mul_arg, hr_scale i] at hmob
    have hrhs : C (rCoeff P 0) * (C (c 0 * (c i)⁻¹) * numN P (layerGrad P (lagW3 0))) -
        C (c 0 * (c i)⁻¹ * rCoeff P 0) * numN P (layerGrad P (lagW3 0)) = 0 := by
      simp only [map_mul]; ring
    rw [hrhs] at hmob
    have hED : centreE P * centreD P ≠ 0 := mul_ne_zero (centreE_ne_zero hΔ) (centreD_ne_zero hΔ)
    have hsub := C_eq_zero.mp ((mul_eq_zero.mp hmob).resolve_left hED)
    exact sub_eq_zero.mp (by rw [← hr_scale i] at hsub; exact hsub)
  refine ⟨fun i ↦ ?_, hr0_ne, hr_eq⟩
  have h1 := hr_eq i
  rw [hr_scale i] at h1
  have h2 : c 0 * (c i)⁻¹ = 1 := mul_right_cancel₀ hr0_ne (by simpa using h1)
  have h3 := congrArg (· * c i) h2
  simp only [mul_assoc, inv_mul_cancel₀ (hc0 i), mul_one, one_mul] at h3
  exact h3.symm

/-- Shift-invariance of a ratio `Q₁ / Q₂` in `FF4 K` when `N_i = c_i Q₁` and `N_j = c_j Q₂`. -/
private theorem shift_ratio_eq_of_singletons [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P)) (hΔ : layerDisc P ≠ 0)
    {i j : Fin 4} {c₁ c₂ : K} (hc1 : c₁ ≠ 0) (hc2 : c₂ ≠ 0) {Q₁ Q₂ : R4 K}
    (h1 : numN P (layerGrad P (single4V i)) = C c₁ * Q₁)
    (h2 : numN P (layerGrad P (single4V j)) = C c₂ * Q₂) :
    shiftPolyHom P Q₁ * toFF4 Q₂ = shiftPolyHom P Q₂ * toFF4 Q₁ := by
  have hinv := layerShift_singleton_ratio hQ hc hΔ i j
  rw [h1, h2] at hinv
  have hQ2_ne : toFF4 Q₂ ≠ 0 := by
    intro h0; apply numN_ne_zero hQ hc hΔ (single4V j)
    rw [h2, (toFF4_eq_zero_iff _).mp h0, mul_zero]
  have hc1' : constFF4 c₁ ≠ 0 := by
    intro h0; exact hc1 (C_eq_zero.mp ((toFF4_eq_zero_iff _).mp h0))
  have hc2' : constFF4 c₂ ≠ 0 := by
    intro h0; exact hc2 (C_eq_zero.mp ((toFF4_eq_zero_iff _).mp h0))
  have hsQ2_ne : shiftPolyHom P Q₂ ≠ 0 := by
    intro h0; exact hQ2_ne (by
      rw [show Q₂ = 0 from shiftPolyHom_injective hΔ (by rw [h0, map_zero]), map_zero])
  simp only [map_mul, map_div₀, layerShift_toFF4] at hinv
  have hsc (a : K) : shiftPolyHom P (C a) = constFF4 a := by
    simp [shiftPolyHom, constFF4]
  change (shiftPolyHom P (C c₁) * shiftPolyHom P Q₁) /
      (shiftPolyHom P (C c₂) * shiftPolyHom P Q₂) =
    (constFF4 c₁ * toFF4 Q₁) / (constFF4 c₂ * toFF4 Q₂) at hinv
  rw [hsc c₁, hsc c₂] at hinv
  have hcancel : shiftPolyHom P Q₁ / shiftPolyHom P Q₂ = toFF4 Q₁ / toFF4 Q₂ := by
    have hmul := congrArg (constFF4 c₂ * (constFF4 c₁)⁻¹ * ·) hinv
    field_simp [hc1', hc2', hQ2_ne, hsQ2_ne] at hmul ⊢
    linear_combination hmul
  field_simp [hQ2_ne, hsQ2_ne] at hcancel
  exact hcancel

/-- Extract a nonzero scalar multiple of a `shiftPolyHom`-image of an affine `rename Fin.succ q`. -/
private theorem shiftPolyHom_rename_succ_affine {P : MvPolynomial (Vertex 4) K}
    (hΔ : layerDisc P ≠ 0) {q : MvPolynomial (Fin 3) K} (hq : q.totalDegree ≤ 1) :
    shiftPolyHom P (rename Fin.succ q) =
      toFF4 (centreE P * (C (q.coeff 0) + C (q.coeff (Finsupp.single 0 1)) * X 2 +
          C (q.coeff (Finsupp.single 1 1)) * X 3) +
        C (q.coeff (Finsupp.single 2 1)) * centrePhiNum P) / toFF4 (centreE P) := by
  have hE : toFF4 (centreE P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreE_ne_zero hΔ)
  conv_lhs => rw [eq_affine_of_totalDegree_le_one hq, Fin.sum_univ_three]
  simp only [map_add, map_mul, rename_C, rename_X, shiftPolyHom, coe_eval₂Hom, eval₂_C, eval₂_X,
    centrePhi, constFF4, RingHom.comp_apply]
  have hs0 : (![toFF4 (X 1), toFF4 (X 2), toFF4 (X 3), toFF4 (centrePhiNum P) / toFF4 (centreE P)] : Fin 4 → FF4 K) (Fin.succ 0) = toFF4 (X 2) := rfl
  have hs1 : (![toFF4 (X 1), toFF4 (X 2), toFF4 (X 3), toFF4 (centrePhiNum P) / toFF4 (centreE P)] : Fin 4 → FF4 K) (Fin.succ 1) = toFF4 (X 3) := rfl
  have hs2 : (![toFF4 (X 1), toFF4 (X 2), toFF4 (X 3), toFF4 (centrePhiNum P) / toFF4 (centreE P)] : Fin 4 → FF4 K) (Fin.succ 2) = toFF4 (centrePhiNum P) / toFF4 (centreE P) := rfl
  rw [hs0, hs1, hs2]
  field_simp [hE]
  ring

private theorem shiftPolyHom_rename_castSucc_eq (P : MvPolynomial (Vertex 4) K)
    (q : MvPolynomial (Fin 3) K) :
    shiftPolyHom P (rename Fin.castSucc q) = toFF4 (rename Fin.succ q) := by
  rw [shiftPolyHom, coe_eval₂Hom, eval₂_rename, rename_eq_eval₂, hom_eval₂]
  congr 1; funext i; fin_cases i <;> rfl

/-- Helper for clearing denominators in `shift_ratio_eq_of_singletons`. -/
private theorem eq_of_toFF4_eq {p q : R4 K} (h : toFF4 p = toFF4 q) : p = q :=
  toFF4_injective h

/-- Embedding `Fin 3 → Fin 5` via `i ↦ i + 2` (i.e. variables `x₂, x₃, x₄`). -/
private def upToFin5 (i : Fin 3) : Fin 5 := i.succ.succ

private theorem upToFin5_injective : Injective upToFin5 := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [upToFin5]

private theorem numN_rename_midToFin5 {P : MvPolynomial (Vertex 4) K}
    (q : MvPolynomial (Fin 3) K) :
    numN P (rename midToFin5 q) = centreD P * rename Fin.castSucc q := by
  rw [numN, coeff_rename_single_of_notMem_range midToFin5 q (fun i ↦ by fin_cases i <;> decide)]
  have hev : eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K) (rename midToFin5 q) =
      rename Fin.castSucc q := by
    rw [eval₂_rename, rename_eq_eval₂]
    congr 1; funext i; fin_cases i <;> rfl
  rw [hev, map_zero, zero_mul, add_zero]

private theorem numN'_rename_midToFin5 {P : MvPolynomial (Vertex 4) K}
    (q : MvPolynomial (Fin 3) K) :
    numN' P (rename midToFin5 q) = centreE P * rename Fin.succ q := by
  rw [numN', coeff_rename_single_of_notMem_range midToFin5 q (fun i ↦ by fin_cases i <;> decide)]
  have hev : eval₂ C (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K) (rename midToFin5 q) =
      rename Fin.succ q := by
    rw [eval₂_rename, rename_eq_eval₂]
    congr 1; funext i; fin_cases i <;> rfl
  rw [hev, map_zero, zero_mul, add_zero]

private theorem numN_rename_upToFin5 {P : MvPolynomial (Vertex 4) K}
    (q : MvPolynomial (Fin 3) K) :
    numN P (rename upToFin5 q) = centreD P * rename Fin.succ q := by
  rw [numN, coeff_rename_single_of_notMem_range upToFin5 q (fun i ↦ by fin_cases i <;> decide)]
  have hev : eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K) (rename upToFin5 q) =
      rename Fin.succ q := by
    rw [eval₂_rename, rename_eq_eval₂]
    congr 1; funext i; fin_cases i <;> rfl
  rw [hev, map_zero, zero_mul, add_zero]

private theorem numN'_rename_upToFin5_affine {P : MvPolynomial (Vertex 4) K}
    {q : MvPolynomial (Fin 3) K} (hq : q.totalDegree ≤ 1) :
    numN' P (rename upToFin5 q) =
      centreE P * (C (q.coeff 0) + C (q.coeff (Finsupp.single 0 1)) * X 2 +
          C (q.coeff (Finsupp.single 1 1)) * X 3) +
        C (q.coeff (Finsupp.single 2 1)) * centrePhiNum P := by
  rw [numN']
  have h4 : (4 : Fin 5) = upToFin5 (2 : Fin 3) := rfl
  rw [h4, coeff_rename_single_of_injective upToFin5_injective]
  congr 2
  conv_lhs => rw [eq_affine_of_totalDegree_le_one hq, Fin.sum_univ_three]
  simp [upToFin5]; ring

end Helpers

/-! ## 2–3. Four distinct factors (`B, C, B^σ, C^σ` pairwise non-associate) → `False` -/

section FourDistinct

variable {K : Type*} [Field K] [CharZero K]

private theorem four_distinct_common_type
    {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P))
    (hα : layerAlpha P = 0)
    (hβ : (layerBeta P).totalDegree = 1) (hγ : (layerGamma P).totalDegree = 1)
    (hβγ : ¬ Associated (layerBeta P) (layerGamma P))
    (hBCs : ¬ Associated (rename Fin.castSucc (layerBeta P)) (rename Fin.succ (layerGamma P)))
    (hCBs : ¬ Associated (rename Fin.castSucc (layerGamma P)) (rename Fin.succ (layerBeta P))) :
    ∃ Q : R4 K,
      (Q = rename Fin.castSucc (layerBeta P) * rename Fin.castSucc (layerGamma P) ∨
       Q = rename Fin.castSucc (layerBeta P) * rename Fin.succ (layerBeta P) ∨
       Q = rename Fin.castSucc (layerBeta P) * rename Fin.succ (layerGamma P) ∨
       Q = rename Fin.castSucc (layerGamma P) * rename Fin.succ (layerBeta P) ∨
       Q = rename Fin.castSucc (layerGamma P) * rename Fin.succ (layerGamma P) ∨
       Q = rename Fin.succ (layerBeta P) * rename Fin.succ (layerGamma P)) ∧
      ∃ c : Fin 4 → K, (∀ i, c i ≠ 0) ∧
        ∀ i, numN P (layerGrad P (single4V i)) = C (c i) * Q := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  set β := layerBeta P
  set γ := layerGamma P
  set B0 : R4 K := rename Fin.castSucc β
  set C0 : R4 K := rename Fin.castSucc γ
  set Bs : R4 K := rename Fin.succ β
  set Cs : R4 K := rename Fin.succ γ
  have hB0_deg : B0.totalDegree = 1 := by
    rw [totalDegree_rename_of_injective (Fin.castSucc_injective 3), hβ]
  have hC0_deg : C0.totalDegree = 1 := by
    rw [totalDegree_rename_of_injective (Fin.castSucc_injective 3), hγ]
  have hBs_deg : Bs.totalDegree = 1 := by
    rw [totalDegree_rename_of_injective (Fin.succ_injective 3), hβ]
  have hCs_deg : Cs.totalDegree = 1 := by
    rw [totalDegree_rename_of_injective (Fin.succ_injective 3), hγ]
  have hB0_0 := ne_zero_of_totalDegree_eq_one hB0_deg
  have hC0_0 := ne_zero_of_totalDegree_eq_one hC0_deg
  have hBs_0 := ne_zero_of_totalDegree_eq_one hBs_deg
  have hCs_0 := ne_zero_of_totalDegree_eq_one hCs_deg
  have hna_B0_C0 : ¬ Associated B0 C0 := fun h ↦ hβγ ((associated_rename_iff (Fin.castSucc_injective 3)).mp h)
  have hna_Bs_Cs : ¬ Associated Bs Cs := fun h ↦ hβγ ((associated_rename_iff (Fin.succ_injective 3)).mp h)
  have hna_B0_Bs : ¬ Associated B0 Bs := not_associated_shift_fin3 hβ
  have hna_C0_Cs : ¬ Associated C0 Cs := not_associated_shift_fin3 hγ
  have hna_B0_Cs : ¬ Associated B0 Cs := hBCs
  have hna_C0_Bs : ¬ Associated C0 Bs := hCBs
  have hΔ_eq : layerDisc P = -(β * γ) := by simp [layerDisc, hα, β, γ]
  have hΔ_ne : layerDisc P ≠ 0 := by
    rw [hΔ_eq]
    exact neg_ne_zero.mpr (mul_ne_zero (ne_zero_of_totalDegree_eq_one hβ)
      (ne_zero_of_totalDegree_eq_one hγ))
  have hD_eq : centreD P = B0 := by simp [centreD, hα, B0, β]
  have hE_eq : centreE P = Cs := by simp [centreE, hα, Cs, γ]
  have hΔ0_eq : centreDelta0 P = -(B0 * C0) := by simp [centreDelta0, hΔ_eq, B0, C0]
  have hΔ1_eq : centreDelta1 P = -(Bs * Cs) := by simp [centreDelta1, hΔ_eq, Bs, Cs]
  have hndD : ¬ centreD P ∣ centrePsiNum P := not_centreD_dvd_centrePsiNum hα hβ hγ hβγ
  have hndE : ¬ centreE P ∣ centrePhiNum P := not_centreE_dvd_centrePhiNum hα hβ hγ hβγ
  -- Coefficients of `β` and `γ`
  set b0 := β.coeff 0
  set b1 := β.coeff (Finsupp.single 0 1)
  set b2 := β.coeff (Finsupp.single 1 1)
  set b3 := β.coeff (Finsupp.single 2 1)
  set c0 := γ.coeff 0
  set c1 := γ.coeff (Finsupp.single 0 1)
  set c2 := γ.coeff (Finsupp.single 1 1)
  set c3 := γ.coeff (Finsupp.single 2 1)
  set UB : R4 K := Cs * (C b0 + C b1 * X 2 + C b2 * X 3) + C b3 * centrePhiNum P
  set UC : R4 K := Cs * (C c0 + C c1 * X 2 + C c2 * X 3) + C c3 * centrePhiNum P
  have hsB0 : shiftPolyHom P B0 = toFF4 Bs := shiftPolyHom_rename_castSucc_eq P β
  have hsC0 : shiftPolyHom P C0 = toFF4 Cs := shiftPolyHom_rename_castSucc_eq P γ
  have hsBs : shiftPolyHom P Bs = toFF4 UB / toFF4 Cs := by
    have h := shiftPolyHom_rename_succ_affine hΔ_ne (le_of_eq hβ)
    rw [hE_eq] at h; exact h
  have hsCs : shiftPolyHom P Cs = toFF4 UC / toFF4 Cs := by
    have h := shiftPolyHom_rename_succ_affine hΔ_ne (le_of_eq hγ)
    rw [hE_eq] at h; exact h
  have hUB_ne : UB ≠ 0 := by
    intro h0
    have h1 : shiftPolyHom P Bs = 0 := by rw [hsBs, h0, map_zero, zero_div]
    exact hBs_0 (shiftPolyHom_injective hΔ_ne (by rw [h1, map_zero]))
  have hUC_ne : UC ≠ 0 := by
    intro h0
    have h1 : shiftPolyHom P Cs = 0 := by rw [hsCs, h0, map_zero, zero_div]
    exact hCs_0 (shiftPolyHom_injective hΔ_ne (by rw [h1, map_zero]))
  have hUB_deg : UB.totalDegree ≤ 2 := by
    rw [show UB = numN' P (rename upToFin5 β) by
      rw [numN'_rename_upToFin5_affine (le_of_eq hβ), hE_eq]]
    exact totalDegree_numN'_le hQ ((totalDegree_rename_le _ _).trans (le_of_eq hβ))
  have hUC_deg : UC.totalDegree ≤ 2 := by
    rw [show UC = numN' P (rename upToFin5 γ) by
      rw [numN'_rename_upToFin5_affine (le_of_eq hγ), hE_eq]]
    exact totalDegree_numN'_le hQ ((totalDegree_rename_le _ _).trans (le_of_eq hγ))
  have hp0_Bs : pderiv (0 : Fin 4) Bs = 0 := pderiv_0_rename_succ β
  have hp0_Cs : pderiv (0 : Fin 4) Cs = 0 := pderiv_0_rename_succ γ
  have hp0_UB : pderiv (0 : Fin 4) UB = - C b3 * Bs := by
    rw [show UB = numN' P (rename upToFin5 β) by
      rw [numN'_rename_upToFin5_affine (le_of_eq hβ), hE_eq],
      pderiv_0_numN'_alpha_zero hα ((totalDegree_rename_le _ _).trans (le_of_eq hβ)),
      coeff_rename_single_of_notMem_range upToFin5 β (fun i ↦ by fin_cases i <;> decide)]
    have h4 : (4 : Fin 5) = upToFin5 (2 : Fin 3) := rfl
    rw [h4, coeff_rename_single_of_injective upToFin5_injective]
    simp [b3, Bs, β]
  have hp0_UC : pderiv (0 : Fin 4) UC = - C c3 * Bs := by
    rw [show UC = numN' P (rename upToFin5 γ) by
      rw [numN'_rename_upToFin5_affine (le_of_eq hγ), hE_eq],
      pderiv_0_numN'_alpha_zero hα ((totalDegree_rename_le _ _).trans (le_of_eq hγ)),
      coeff_rename_single_of_notMem_range upToFin5 γ (fun i ↦ by fin_cases i <;> decide)]
    have h4 : (4 : Fin 5) = upToFin5 (2 : Fin 3) := rfl
    rw [h4, coeff_rename_single_of_injective upToFin5_injective]
    simp [c3, Bs, β, γ]
  -- Every singleton numerator has degree 2 and divides `B0 * C0 * Bs * Cs`
  have hfact (i : Fin 4) : ∃ c : K, c ≠ 0 ∧
      (numN P (layerGrad P (single4V i)) = C c * (B0 * C0) ∨
       numN P (layerGrad P (single4V i)) = C c * (B0 * Bs) ∨
       numN P (layerGrad P (single4V i)) = C c * (B0 * Cs) ∨
       numN P (layerGrad P (single4V i)) = C c * (C0 * Bs) ∨
       numN P (layerGrad P (single4V i)) = C c * (C0 * Cs) ∨
       numN P (layerGrad P (single4V i)) = C c * (Bs * Cs)) := by
    have hcomp := numN_complementary hQ hc hΔ_ne i
    rw [hΔ0_eq, hΔ1_eq] at hcomp
    have hcomp' : numN P (layerGrad P (single4V i)) * numN' P (layerGrad P (lagW3 i)) =
        B0 * C0 * Bs * Cs := by linear_combination hcomp
    have hN_ne := numN_ne_zero hQ hc hΔ_ne (single4V i)
    have hN'_ne := numN'_ne_zero hQ hc hΔ_ne (lagW3 i)
    have hN_le := totalDegree_numN_le hQ (totalDegree_layerGrad_le hQ (single4V i))
    have hN'_le := totalDegree_numN'_le hQ (totalDegree_layerGrad_le hQ (lagW3 i))
    have hdeg_sum : (numN P (layerGrad P (single4V i))).totalDegree +
        (numN' P (layerGrad P (lagW3 i))).totalDegree = 4 := by
      rw [← totalDegree_mul_eq hN_ne hN'_ne, hcomp',
        totalDegree_mul_eq (mul_ne_zero (mul_ne_zero hB0_0 hC0_0) hBs_0) hCs_0,
        totalDegree_mul_eq (mul_ne_zero hB0_0 hC0_0) hBs_0,
        totalDegree_mul_eq hB0_0 hC0_0, hB0_deg, hC0_deg, hBs_deg, hCs_deg]
    have hN_deg : (numN P (layerGrad P (single4V i))).totalDegree = 2 := by omega
    exact dvd_prod_four_deg_one hB0_deg hC0_deg hBs_deg hCs_deg hN_deg
      ⟨numN' P (layerGrad P (lagW3 i)), hcomp'.symm⟩
  -- Section 2: Exclude all non-trivial shift-invariant quotients of the 6 types.
  -- Helper: clear `toFF4 Cs` from `shiftPolyHom Q1 * toFF4 Q2 = shiftPolyHom Q2 * toFF4 Q1`.
  have hCs_ff : toFF4 Cs ≠ 0 := (toFF4_ne_zero_iff _).mpr hCs_0
  have hno_B0_C0 : ¬ (shiftPolyHom P B0 * toFF4 C0 = shiftPolyHom P C0 * toFF4 B0) := by
    intro h; rw [hsB0, hsC0, ← map_mul, ← map_mul] at h
    have heq := toFF4_injective h
    have hd : B0 ∣ Bs * C0 := ⟨Cs, by rw [heq]; ring⟩
    exact not_dvd_mul_of_deg_one hB0_deg
      (not_dvd_of_not_associated_deg_one hB0_deg hBs_deg hna_B0_Bs)
      (not_dvd_of_not_associated_deg_one hB0_deg hC0_deg hna_B0_C0) hd
  have hno_B0_Bs : ¬ (shiftPolyHom P B0 * toFF4 Bs = shiftPolyHom P Bs * toFF4 B0) := by
    intro h; rw [hsB0, hsBs] at h
    field_simp [hCs_ff] at h
    have heq : Cs * Bs * Bs = UB * B0 :=
      toFF4_injective (by simp only [map_mul, sq] at h ⊢; linear_combination h)
    have hd : B0 ∣ Cs * (Bs * Bs) := ⟨UB, by linear_combination heq⟩
    exact not_dvd_mul_of_deg_one hB0_deg
      (not_dvd_of_not_associated_deg_one hB0_deg hCs_deg hna_B0_Cs)
      (not_dvd_mul_of_deg_one hB0_deg
        (not_dvd_of_not_associated_deg_one hB0_deg hBs_deg hna_B0_Bs)
        (not_dvd_of_not_associated_deg_one hB0_deg hBs_deg hna_B0_Bs)) hd
  have hno_C0_Cs : ¬ (shiftPolyHom P C0 * toFF4 Cs = shiftPolyHom P Cs * toFF4 C0) := by
    intro h; rw [hsC0, hsCs] at h
    field_simp [hCs_ff] at h
    have heq : Cs * Cs * Cs = UC * C0 :=
      toFF4_injective (by simp only [map_mul, pow_succ] at h ⊢; linear_combination h)
    have hd : C0 ∣ Cs * (Cs * Cs) := ⟨UC, by linear_combination heq⟩
    exact not_dvd_mul_of_deg_one hC0_deg
      (not_dvd_of_not_associated_deg_one hC0_deg hCs_deg hna_C0_Cs)
      (not_dvd_mul_of_deg_one hC0_deg
        (not_dvd_of_not_associated_deg_one hC0_deg hCs_deg hna_C0_Cs)
        (not_dvd_of_not_associated_deg_one hC0_deg hCs_deg hna_C0_Cs)) hd
  have hno_B0_Cs : ¬ (shiftPolyHom P B0 * toFF4 Cs = shiftPolyHom P Cs * toFF4 B0) := by
    intro h; rw [hsB0, hsCs] at h
    field_simp [hCs_ff] at h
    have heq : Cs * Bs * Cs = UC * B0 :=
      toFF4_injective (by simp only [map_mul, sq] at h ⊢; linear_combination h)
    have hd : B0 ∣ Bs * (Cs * Cs) := ⟨UC, by linear_combination heq⟩
    exact not_dvd_mul_of_deg_one hB0_deg
      (not_dvd_of_not_associated_deg_one hB0_deg hBs_deg hna_B0_Bs)
      (not_dvd_mul_of_deg_one hB0_deg
        (not_dvd_of_not_associated_deg_one hB0_deg hCs_deg hna_B0_Cs)
        (not_dvd_of_not_associated_deg_one hB0_deg hCs_deg hna_B0_Cs)) hd
  have hno_C0_Bs : ¬ (shiftPolyHom P C0 * toFF4 Bs = shiftPolyHom P Bs * toFF4 C0) := by
    intro h; rw [hsC0, hsBs] at h
    field_simp [hCs_ff] at h
    have heq : Cs * Cs * Bs = UB * C0 :=
      toFF4_injective (by simp only [map_mul, sq] at h ⊢; linear_combination h)
    have hd : C0 ∣ Bs * (Cs * Cs) := ⟨UB, by linear_combination heq⟩
    exact not_dvd_mul_of_deg_one hC0_deg
      (not_dvd_of_not_associated_deg_one hC0_deg hBs_deg hna_C0_Bs)
      (not_dvd_mul_of_deg_one hC0_deg
        (not_dvd_of_not_associated_deg_one hC0_deg hCs_deg hna_C0_Cs)
        (not_dvd_of_not_associated_deg_one hC0_deg hCs_deg hna_C0_Cs)) hd
  have hno_Bs_Cs : ¬ (shiftPolyHom P Bs * toFF4 Cs = shiftPolyHom P Cs * toFF4 Bs) := by
    intro h; rw [hsBs, hsCs] at h
    field_simp [hCs_ff] at h
    have heq : UB * Cs = UC * Bs := toFF4_injective (by simpa [map_mul] using h)
    have hd0 := congrArg (pderiv (0 : Fin 4)) heq
    simp only [Derivation.leibniz, smul_eq_mul, hp0_UB, hp0_UC, hp0_Bs, hp0_Cs, mul_zero, zero_add] at hd0
    have hd0' : Bs * (C b3 * Cs) = Bs * (C c3 * Bs) := by linear_combination -hd0
    have hbc3 : C b3 * Cs = C c3 * Bs := mul_left_cancel₀ hBs_0 hd0'
    have ⟨hb3, hc3⟩ := eq_zero_of_C_mul_eq_C_mul hCs_deg hBs_deg (fun h ↦ hna_Bs_Cs h.symm) hbc3
    set Bss_p : R4 K := C b0 + C b1 * X 2 + C b2 * X 3
    set Css_p : R4 K := C c0 + C c1 * X 2 + C c2 * X 3
    have hUB_eq : UB = Cs * Bss_p := by simp [UB, Bss_p, hb3]
    have hUC_eq : UC = Cs * Css_p := by simp [UC, Css_p, hc3]
    rw [hUB_eq, hUC_eq] at heq
    have hcancel : Bss_p * Cs = Css_p * Bs :=
      mul_left_cancel₀ hCs_0 (by linear_combination heq)
    have hd : Bs ∣ Bss_p * Cs := ⟨Css_p, by rw [hcancel]; ring⟩
    have hBs_dvd : Bs ∣ Bss_p :=
      ((prime_of_totalDegree_eq_one hBs_deg).dvd_or_dvd hd).resolve_right
        (not_dvd_of_not_associated_deg_one hBs_deg hCs_deg hna_Bs_Cs)
    -- `Bs = rename Fin.castSucc β_shift` and `Bss_p = rename Fin.succ β_shift`
    set β_sh : MvPolynomial (Fin 3) K := C b0 + C b1 * X 1 + C b2 * X 2
    have hBs_eq : Bs = rename Fin.castSucc β_sh := by
      dsimp only [Bs, β_sh]
      conv_lhs => rw [eq_affine_of_totalDegree_le_one (le_of_eq hβ), Fin.sum_univ_three]
      simp [b0, b1, b2, b3, hb3]; ring
    have hBss_eq : Bss_p = rename Fin.succ β_sh := by
      simp [Bss_p, β_sh]
    have hβsh_deg : β_sh.totalDegree = 1 := by
      have := hBs_deg; rw [hBs_eq, totalDegree_rename_of_injective (Fin.castSucc_injective 3)] at this
      exact this
    have hBss_deg : Bss_p.totalDegree = 1 := by
      rw [hBss_eq, totalDegree_rename_of_injective (Fin.succ_injective 3), hβsh_deg]
    have hassoc := associated_of_dvd_of_totalDegree_eq_one hBs_deg hBss_deg hBs_dvd
    rw [hBs_eq, hBss_eq] at hassoc
    exact not_associated_shift_fin3 hβsh_deg hassoc
  have hno_B0C0_BsCs :
      ¬ (shiftPolyHom P (B0 * C0) * toFF4 (Bs * Cs) =
         shiftPolyHom P (Bs * Cs) * toFF4 (B0 * C0)) := by
    intro h
    simp only [map_mul, hsB0, hsC0, hsBs, hsCs] at h
    field_simp [hCs_ff] at h
    have heq : Cs * Cs * Bs * Cs * Bs * Cs = UB * UC * B0 * C0 :=
      toFF4_injective (by simp only [map_mul, pow_succ] at h ⊢; linear_combination h)
    have hd : B0 ∣ (Bs * Bs) * (Cs * Cs * Cs * Cs) := ⟨UB * UC * C0, by linear_combination heq⟩
    have h1 := not_dvd_of_not_associated_deg_one hB0_deg hBs_deg hna_B0_Bs
    have h2 := not_dvd_of_not_associated_deg_one hB0_deg hCs_deg hna_B0_Cs
    exact not_dvd_mul_of_deg_one hB0_deg
      (not_dvd_mul_of_deg_one hB0_deg h1 h1)
      (not_dvd_mul_of_deg_one hB0_deg (not_dvd_mul_of_deg_one hB0_deg (not_dvd_mul_of_deg_one hB0_deg h2 h2) h2) h2) hd
  have hno_B0Cs_C0Bs :
      ¬ (shiftPolyHom P (B0 * Cs) * toFF4 (C0 * Bs) =
         shiftPolyHom P (C0 * Bs) * toFF4 (B0 * Cs)) := by
    intro h
    simp only [map_mul, hsB0, hsC0, hsBs, hsCs] at h
    field_simp [hCs_ff] at h
    have heq : UB * B0 * Cs ^ 2 = UC * C0 * Bs ^ 2 :=
      toFF4_injective (by
        simp only [map_mul, map_pow]
        linear_combination -h)
    have hBs_p := prime_of_totalDegree_eq_one hBs_deg
    have hCs_p := prime_of_totalDegree_eq_one hCs_deg
    have hBs_dvd1 : Bs ∣ UB := by
      have hd : Bs ∣ UB * (B0 * (Cs * Cs)) := ⟨UC * C0 * Bs, by linear_combination heq⟩
      exact (hBs_p.dvd_or_dvd hd).resolve_right
        (not_dvd_mul_of_deg_one hBs_deg
          (not_dvd_of_not_associated_deg_one hBs_deg hB0_deg (fun h ↦ hna_B0_Bs h.symm))
          (not_dvd_mul_of_deg_one hBs_deg
            (not_dvd_of_not_associated_deg_one hBs_deg hCs_deg hna_Bs_Cs)
            (not_dvd_of_not_associated_deg_one hBs_deg hCs_deg hna_Bs_Cs)))
    rcases hBs_dvd1 with ⟨U1, hU1⟩
    have heq1 : U1 * B0 * Cs ^ 2 = UC * C0 * Bs :=
      mul_left_cancel₀ hBs_0 (by rw [hU1] at heq; linear_combination heq)
    have hBs_dvd2 : Bs ∣ U1 := by
      have hd : Bs ∣ U1 * (B0 * (Cs * Cs)) := ⟨UC * C0, by linear_combination heq1⟩
      exact (hBs_p.dvd_or_dvd hd).resolve_right
        (not_dvd_mul_of_deg_one hBs_deg
          (not_dvd_of_not_associated_deg_one hBs_deg hB0_deg (fun h ↦ hna_B0_Bs h.symm))
          (not_dvd_mul_of_deg_one hBs_deg
            (not_dvd_of_not_associated_deg_one hBs_deg hCs_deg hna_Bs_Cs)
            (not_dvd_of_not_associated_deg_one hBs_deg hCs_deg hna_Bs_Cs)))
    rcases hBs_dvd2 with ⟨U2, hU2⟩
    have hUB_sq : UB = Bs ^ 2 * U2 := by rw [hU1, hU2]; ring
    have hU2_ne : U2 ≠ 0 := fun h ↦ hUB_ne (by rw [hUB_sq, h, mul_zero])
    have hU2_deg : U2.totalDegree = 0 := by
      have hdeg := totalDegree_mul_eq (pow_ne_zero 2 hBs_0) hU2_ne
      rw [← hUB_sq, sq, totalDegree_mul_eq hBs_0 hBs_0, hBs_deg] at hdeg
      omega
    obtain ⟨k, rfl⟩ := totalDegree_eq_zero_iff_exists_C.mp hU2_deg
    have hk_ne : k ≠ 0 := fun h ↦ hU2_ne (by simp [h])
    -- Symmetrically `Cs ^ 2 ∣ UC`
    have hCs_dvd1 : Cs ∣ UC := by
      have hd : Cs ∣ UC * (C0 * (Bs * Bs)) := ⟨UB * B0 * Cs, by linear_combination -heq⟩
      exact (hCs_p.dvd_or_dvd hd).resolve_right
        (not_dvd_mul_of_deg_one hCs_deg
          (not_dvd_of_not_associated_deg_one hCs_deg hC0_deg (fun h ↦ hna_C0_Cs h.symm))
          (not_dvd_mul_of_deg_one hCs_deg
            (not_dvd_of_not_associated_deg_one hCs_deg hBs_deg (fun h ↦ hna_Bs_Cs h.symm))
            (not_dvd_of_not_associated_deg_one hCs_deg hBs_deg (fun h ↦ hna_Bs_Cs h.symm))))
    rcases hCs_dvd1 with ⟨V1, hV1⟩
    have heq2 : UB * B0 * Cs = V1 * C0 * Bs ^ 2 :=
      mul_left_cancel₀ hCs_0 (by rw [hV1] at heq; linear_combination heq)
    have hCs_dvd2 : Cs ∣ V1 := by
      have hd : Cs ∣ V1 * (C0 * (Bs * Bs)) := ⟨UB * B0, by linear_combination -heq2⟩
      exact (hCs_p.dvd_or_dvd hd).resolve_right
        (not_dvd_mul_of_deg_one hCs_deg
          (not_dvd_of_not_associated_deg_one hCs_deg hC0_deg (fun h ↦ hna_C0_Cs h.symm))
          (not_dvd_mul_of_deg_one hCs_deg
            (not_dvd_of_not_associated_deg_one hCs_deg hBs_deg (fun h ↦ hna_Bs_Cs h.symm))
            (not_dvd_of_not_associated_deg_one hCs_deg hBs_deg (fun h ↦ hna_Bs_Cs h.symm))))
    rcases hCs_dvd2 with ⟨V2, hV2⟩
    have hUC_sq : UC = Cs ^ 2 * V2 := by rw [hV1, hV2]; ring
    have hV2_ne : V2 ≠ 0 := fun h ↦ hUC_ne (by rw [hUC_sq, h, mul_zero])
    have hV2_deg : V2.totalDegree = 0 := by
      have hdeg := totalDegree_mul_eq (pow_ne_zero 2 hCs_0) hV2_ne
      rw [← hUC_sq, sq, totalDegree_mul_eq hCs_0 hCs_0, hCs_deg] at hdeg
      omega
    obtain ⟨l, rfl⟩ := totalDegree_eq_zero_iff_exists_C.mp hV2_deg
    rw [hUB_sq, hUC_sq] at heq
    have hkl : C k * B0 = C l * C0 :=
      mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hBs_0) (pow_ne_zero 2 hCs_0)) (by
        linear_combination heq)
    exact hk_ne (eq_zero_of_C_mul_eq_C_mul hB0_deg hC0_deg hna_B0_C0 hkl).1
  have hno_B0Bs_C0Cs :
      ¬ (shiftPolyHom P (B0 * Bs) * toFF4 (C0 * Cs) =
         shiftPolyHom P (C0 * Cs) * toFF4 (B0 * Bs)) := by
    intro h
    simp only [map_mul, hsB0, hsC0, hsBs, hsCs] at h
    field_simp [hCs_ff] at h
    have heq_full : Bs * (UB * C0) = Bs * (UC * B0) :=
      toFF4_injective (by simp only [map_mul]; linear_combination h)
    have heq : UB * C0 = UC * B0 := mul_left_cancel₀ hBs_0 heq_full
    -- Apply `pderiv 0` twice to get `b3 * c1 = c3 * b1`.
    have hp0_B0 : pderiv (0 : Fin 4) B0 = C b1 := pderiv_0_rename_castSucc_affine (le_of_eq hβ)
    have hp0_C0 : pderiv (0 : Fin 4) C0 = C c1 := pderiv_0_rename_castSucc_affine (le_of_eq hγ)
    have hd1 := congrArg (pderiv (0 : Fin 4)) heq
    simp only [Derivation.leibniz, smul_eq_mul, hp0_UB, hp0_UC, hp0_B0, hp0_C0] at hd1
    have hd2 := congrArg (pderiv (0 : Fin 4)) hd1
    simp only [map_add, map_neg, Derivation.leibniz, smul_eq_mul, hp0_UB, hp0_UC, hp0_B0, hp0_C0,
      pderiv_C, hp0_Bs, mul_zero, add_zero, zero_add, neg_zero] at hd2
    have hbc_rel : C (2 * (b3 * c1 - c3 * b1)) * Bs = 0 := by
      simp only [map_mul, map_sub, map_ofNat]
      linear_combination -hd2
    have hb3c1 : b3 * c1 = c3 * b1 := by
      have h0 := C_eq_zero.mp ((mul_eq_zero.mp hbc_rel).resolve_right hBs_0)
      have h2 : (2 : K) ≠ 0 := by norm_num
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left h2)
    by_cases hbc3 : b3 = 0 ∧ c3 = 0
    · rcases hbc3 with ⟨hb3, hc3⟩
      set Bss_p : R4 K := C b0 + C b1 * X 2 + C b2 * X 3
      set Css_p : R4 K := C c0 + C c1 * X 2 + C c2 * X 3
      have hUB_eq : UB = Cs * Bss_p := by simp [UB, Bss_p, hb3]
      have hUC_eq : UC = Cs * Css_p := by simp [UC, Css_p, hc3]
      rw [hUB_eq, hUC_eq] at heq
      have hcancel : Bss_p * C0 = Css_p * B0 :=
        mul_left_cancel₀ hCs_0 (by linear_combination heq)
      -- First compare `pderiv 0`
      have hp0_Bss : pderiv (0 : Fin 4) Bss_p = 0 := by
        simp [Bss_p, Derivation.leibniz, pderiv_X]
      have hp0_Css : pderiv (0 : Fin 4) Css_p = 0 := by
        simp [Css_p, Derivation.leibniz, pderiv_X]
      have hlin0 := congrArg (pderiv (0 : Fin 4)) hcancel
      simp only [Derivation.leibniz, smul_eq_mul, hp0_Bss, hp0_Css, hp0_B0, hp0_C0,
        mul_zero, add_zero] at hlin0
      have hlin0' : C c1 * Bss_p = C b1 * Css_p := by rw [mul_comm (C c1), mul_comm (C b1)]; exact hlin0
      have hcoeff_eq : ∀ u v : K, C u * Bss_p = C v * Css_p → u * b0 = v * c0 ∧ u * b1 = v * c1 ∧ u * b2 = v * c2 := by
        intro u v huv
        have h0 := congrArg (fun p : R4 K ↦ p.coeff 0) huv
        have h2 := congrArg (fun p : R4 K ↦ p.coeff (Finsupp.single 2 1)) huv
        have h3 := congrArg (fun p : R4 K ↦ p.coeff (Finsupp.single 3 1)) huv
        have hs02 : (Finsupp.single (2 : Fin 4) 1 : Fin 4 →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
        have hs03 : (Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
        have hs23 : (Finsupp.single (2 : Fin 4) 1 : Fin 4 →₀ ℕ) ≠ Finsupp.single 3 1 := by
          intro h; have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 2) h; simp at this
        simp only [Bss_p, Css_p, mul_add, ← mul_assoc, ← map_mul, AddMonoidAlgebra.coeff_add,
          Finsupp.add_apply, coeff_C, coeff_C_mul, coeff_X, ite_true, hs02, hs03, hs23,
          Ne.symm hs02, Ne.symm hs03, Ne.symm hs23, ite_false, mul_zero, mul_one,
          add_zero, zero_add] at h0 h2 h3
        exact ⟨h0, h2, h3⟩
      have hno_prop : ∀ u v : K, (u ≠ 0 ∨ v ≠ 0) → C u * Bss_p ≠ C v * Css_p := by
        intro u v huv heq'
        obtain ⟨e0, e1, e2⟩ := hcoeff_eq u v heq'
        have hβγ_eq : C u * β = C v * γ := by
          rw [eq_affine_of_totalDegree_le_one (le_of_eq hβ),
            eq_affine_of_totalDegree_le_one (le_of_eq hγ), Fin.sum_univ_three, Fin.sum_univ_three]
          simp only [mul_add, ← mul_assoc, ← map_mul]
          rw [show β.coeff 0 = b0 from rfl, show γ.coeff 0 = c0 from rfl,
            show β.coeff (Finsupp.single 0 1) = b1 from rfl,
            show γ.coeff (Finsupp.single 0 1) = c1 from rfl,
            show β.coeff (Finsupp.single 1 1) = b2 from rfl,
            show γ.coeff (Finsupp.single 1 1) = c2 from rfl,
            show β.coeff (Finsupp.single 2 1) = b3 from rfl,
            show γ.coeff (Finsupp.single 2 1) = c3 from rfl,
            hb3, hc3, e0, e1, e2]
          simp
        have ⟨hu0, hv0⟩ := eq_zero_of_C_mul_eq_C_mul hβ hγ hβγ hβγ_eq
        rcases huv with hu | hv
        · exact hu hu0
        · exact hv hv0
      have hb1 : b1 = 0 := by
        by_contra hb1'
        exact hno_prop c1 b1 (Or.inr hb1') hlin0'
      have hc1 : c1 = 0 := by
        by_contra hc1'
        exact hno_prop c1 b1 (Or.inl hc1') hlin0'
      -- Now `pderiv 1` on `Bss_p * C0 = Css_p * B0`
      have hp1_B0 : pderiv (1 : Fin 4) B0 = C b2 := by
        have h1 : (1 : Fin 4) = Fin.castSucc (1 : Fin 3) := rfl
        rw [h1, pderiv_rename_of_injective (Fin.castSucc_injective 3),
          pderiv_eq_C_of_totalDegree_le_one (le_of_eq hβ), rename_C]
      have hp1_C0 : pderiv (1 : Fin 4) C0 = C c2 := by
        have h1 : (1 : Fin 4) = Fin.castSucc (1 : Fin 3) := rfl
        rw [h1, pderiv_rename_of_injective (Fin.castSucc_injective 3),
          pderiv_eq_C_of_totalDegree_le_one (le_of_eq hγ), rename_C]
      have hp1_Bss : pderiv (1 : Fin 4) Bss_p = 0 := by
        simp [Bss_p, Derivation.leibniz, pderiv_X]
      have hp1_Css : pderiv (1 : Fin 4) Css_p = 0 := by
        simp [Css_p, Derivation.leibniz, pderiv_X]
      have hlin1 := congrArg (pderiv (1 : Fin 4)) hcancel
      simp only [Derivation.leibniz, smul_eq_mul, hp1_Bss, hp1_Css, hp1_B0, hp1_C0,
        mul_zero, add_zero] at hlin1
      have hlin1' : C c2 * Bss_p = C b2 * Css_p := by rw [mul_comm (C c2), mul_comm (C b2)]; exact hlin1
      have hb2_ne : b2 ≠ 0 := by
        intro hb2
        have hconst : β = C b0 := by
          rw [eq_affine_of_totalDegree_le_one (le_of_eq hβ), Fin.sum_univ_three]
          simp [b0, b1, b2, b3, hb1, hb2, hb3]
        rw [hconst, totalDegree_C] at hβ; exact zero_ne_one hβ
      exact hno_prop c2 b2 (Or.inr hb2_ne) hlin1'
    · -- `b3 ≠ 0 ∨ c3 ≠ 0`
      have hne3 : b3 ≠ 0 ∨ c3 ≠ 0 := not_and_or.mp hbc3
      obtain ⟨k, hbk, hck⟩ : ∃ k : K, b1 = k * b3 ∧ c1 = k * c3 := by
        rcases hne3 with hb3 | hc3
        · refine ⟨b1 * b3⁻¹, by field_simp [hb3], ?_⟩
          have h := congrArg (· * b3⁻¹) hb3c1
          field_simp [hb3] at h ⊢; linear_combination h
        · refine ⟨c1 * c3⁻¹, ?_, by field_simp [hc3]⟩
          have h := congrArg (· * c3⁻¹) hb3c1
          field_simp [hc3] at h ⊢; linear_combination -h
      set j0 : K := c3 * b0 - b3 * c0
      set j2 : K := c3 * b2 - b3 * c2
      set J : R4 K := C c3 * B0 - C b3 * C0
      set Jss : R4 K := C j0 + C j2 * X 3
      have hB0_exp : B0 = C b0 + C b1 * X 0 + C b2 * X 1 + C b3 * X 2 := by
        dsimp only [B0]
        conv_lhs => rw [eq_affine_of_totalDegree_le_one (le_of_eq hβ), Fin.sum_univ_three]
        simp [b0, b1, b2, b3]; ring
      have hC0_exp : C0 = C c0 + C c1 * X 0 + C c2 * X 1 + C c3 * X 2 := by
        dsimp only [C0]
        conv_lhs => rw [eq_affine_of_totalDegree_le_one (le_of_eq hγ), Fin.sum_univ_three]
        simp [c0, c1, c2, c3]; ring
      have hJ_eq : J = C j0 + C j2 * X 1 := by
        dsimp only [J, j0, j2]
        rw [hB0_exp, hC0_exp, hbk, hck]; simp only [map_mul, map_sub]; ring
      have hJ_ne : J ≠ 0 := by
        intro hJ0
        have ⟨hc30, hb30⟩ := eq_zero_of_C_mul_eq_C_mul hB0_deg hC0_deg hna_B0_C0 (sub_eq_zero.mp hJ0)
        rcases hne3 with hb | hc
        · exact hb hb30
        · exact hc hc30
      have hcomb : C c3 * UB - C b3 * UC = Cs * Jss := by
        dsimp only [UB, UC, Jss, j0, j2]
        rw [hbk, hck]; simp only [map_mul, map_sub]; ring
      have hUB_J : UB * J = Cs * Jss * B0 := by
        calc UB * J = C c3 * (UB * B0) - C b3 * (UB * C0) := by dsimp [J]; ring
        _ = C c3 * (UB * B0) - C b3 * (UC * B0) := by rw [heq]
        _ = (C c3 * UB - C b3 * UC) * B0 := by ring
        _ = Cs * Jss * B0 := by rw [hcomb]
      have hUC_J : UC * J = Cs * Jss * C0 := by
        calc UC * J = C c3 * (UC * B0) - C b3 * (UC * C0) := by dsimp [J]; ring
        _ = C c3 * (UB * C0) - C b3 * (UC * C0) := by rw [← heq]
        _ = (C c3 * UB - C b3 * UC) * C0 := by ring
        _ = Cs * Jss * C0 := by rw [hcomb]
      have hp0_J : pderiv (0 : Fin 4) J = 0 := by
        rw [hJ_eq]; simp [Derivation.leibniz, pderiv_X]
      have hp0_Jss : pderiv (0 : Fin 4) Jss = 0 := by
        simp [Jss, Derivation.leibniz, pderiv_X]
      have hp0_Cs : pderiv (0 : Fin 4) Cs = 0 := pderiv_0_rename_succ γ
      have hrel : - (Bs * J) = C k * Cs * Jss := by
        rcases hne3 with hb3 | hc3
        · have hd := congrArg (pderiv (0 : Fin 4)) hUB_J
          simp only [Derivation.leibniz, smul_eq_mul, hp0_UB, hp0_J, hp0_Jss, hp0_B0,
            hp0_Cs, mul_zero, add_zero, zero_add] at hd
          rw [hbk, map_mul] at hd
          have hCb3 : (C b3 : R4 K) ≠ 0 := by simp [hb3]
          exact mul_left_cancel₀ hCb3 (by linear_combination hd)
        · have hd := congrArg (pderiv (0 : Fin 4)) hUC_J
          simp only [Derivation.leibniz, smul_eq_mul, hp0_UC, hp0_J, hp0_Jss, hp0_C0,
            hp0_Cs, mul_zero, add_zero, zero_add] at hd
          rw [hck, map_mul] at hd
          have hCc3 : (C c3 : R4 K) ≠ 0 := by simp [hc3]
          exact mul_left_cancel₀ hCc3 (by linear_combination hd)
      have hk_ne : k ≠ 0 := by
        intro hk0; rw [hk0, map_zero, zero_mul, zero_mul, neg_eq_zero] at hrel
        exact mul_ne_zero hBs_0 hJ_ne hrel
      by_cases hj2 : j2 = 0
      · have hj0_ne : j0 ≠ 0 := by
          intro hj0; apply hJ_ne; rw [hJ_eq, hj0, hj2]; simp
        rw [hJ_eq, hj2] at hrel
        simp only [Jss, hj2, map_zero, zero_mul, add_zero] at hrel
        have hBsCs : C (-1 : K) * Bs = C k * Cs :=
          mul_left_cancel₀ (show (C j0 : R4 K) ≠ 0 by simp [hj0_ne]) (by
            simp only [map_neg, map_one]; linear_combination hrel)
        exact one_ne_zero (neg_eq_zero.mp (eq_zero_of_C_mul_eq_C_mul hBs_deg hCs_deg hna_Bs_Cs hBsCs).1)
      · have hJss_deg : Jss.totalDegree = 1 := by
          apply le_antisymm
          · exact (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_C_mul_le _ _).trans (by simp)))
          · have hmem : Finsupp.single (3 : Fin 4) 1 ∈ Jss.support := by
              rw [mem_support_iff]
              have hs : (0 : Fin 4 →₀ ℕ) ≠ Finsupp.single 3 1 :=
                (Finsupp.single_ne_zero.mpr one_ne_zero).symm
              simp [Jss, coeff_C, coeff_C_mul, coeff_X, hs, hj2]
            simpa using le_totalDegree hmem
        have hd : Bs ∣ C k * (Cs * Jss) := ⟨-J, by linear_combination -hrel⟩
        have hd' : Bs ∣ Cs * Jss := (not_dvd_C_mul_iff hk_ne).mp hd
        have hBs_dvd_Jss : Bs ∣ Jss :=
          ((prime_of_totalDegree_eq_one hBs_deg).dvd_or_dvd hd').resolve_left
            (not_dvd_of_not_associated_deg_one hBs_deg hCs_deg hna_Bs_Cs)
        obtain ⟨u, _, hu_eq⟩ := associated_iff_exists_C_mul.mp
          (associated_of_dvd_of_totalDegree_eq_one hBs_deg hJss_deg hBs_dvd_Jss).symm
        have hBs_exp : Bs = C b0 + C b1 * X 1 + C b2 * X 2 + C b3 * X 3 := by
          dsimp only [Bs]
          conv_lhs => rw [eq_affine_of_totalDegree_le_one (le_of_eq hβ), Fin.sum_univ_three]
          simp [b0, b1, b2, b3]; ring
        have hb1 : b1 = 0 := by
          have hc1' := congrArg (fun p : R4 K ↦ p.coeff (Finsupp.single 1 1)) hu_eq
          rw [hBs_exp] at hc1'
          have h1 : (C b0 + C b1 * X 1 + C b2 * X 2 + C b3 * X 3 : R4 K).coeff (Finsupp.single 1 1) = b1 := by
            have hs0 : (0 : Fin 4 →₀ ℕ) ≠ Finsupp.single 1 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
            have hs2 : (Finsupp.single (2 : Fin 4) 1 : Fin 4 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
              have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 1) h; simp at this
            have hs3 : (Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
              have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 1) h; simp at this
            simp [coeff_C, coeff_C_mul, coeff_X, hs0, hs2, hs3]
          have h2 : (C u * Jss).coeff (Finsupp.single 1 1) = 0 := by
            have hs0 : (0 : Fin 4 →₀ ℕ) ≠ Finsupp.single 1 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
            have hs3 : (Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
              have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 1) h; simp at this
            simp [Jss, coeff_C_mul, coeff_C, coeff_X, hs0, hs3]
          rw [h1, h2] at hc1'; exact hc1'
        have hb2 : b2 = 0 := by
          have hc2' := congrArg (fun p : R4 K ↦ p.coeff (Finsupp.single 2 1)) hu_eq
          rw [hBs_exp] at hc2'
          have h1 : (C b0 + C b1 * X 1 + C b2 * X 2 + C b3 * X 3 : R4 K).coeff (Finsupp.single 2 1) = b2 := by
            have hs0 : (0 : Fin 4 →₀ ℕ) ≠ Finsupp.single 2 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
            have hs1 : (Finsupp.single (1 : Fin 4) 1 : Fin 4 →₀ ℕ) ≠ Finsupp.single 2 1 := fun h ↦ by
              have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 2) h; simp at this
            have hs3 : (Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) ≠ Finsupp.single 2 1 := fun h ↦ by
              have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 2) h; simp at this
            simp [coeff_C, coeff_C_mul, coeff_X, hs0, hs1, hs3]
          have h2 : (C u * Jss).coeff (Finsupp.single 2 1) = 0 := by
            have hs0 : (0 : Fin 4 →₀ ℕ) ≠ Finsupp.single 2 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
            have hs3 : (Finsupp.single (3 : Fin 4) 1 : Fin 4 →₀ ℕ) ≠ Finsupp.single 2 1 := fun h ↦ by
              have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 2) h; simp at this
            simp [Jss, coeff_C_mul, coeff_C, coeff_X, hs0, hs3]
          rw [h1, h2] at hc2'; exact hc2'
        have hb3 : b3 = 0 := (mul_eq_zero.mp (hb1 ▸ hbk).symm).resolve_left hk_ne
        have hconst : β = C b0 := by
          rw [eq_affine_of_totalDegree_le_one (le_of_eq hβ), Fin.sum_univ_three]
          simp [b0, b1, b2, b3, hb1, hb2, hb3]
        rw [hconst, totalDegree_C] at hβ; exact zero_ne_one hβ
  -- Helper: cancelling a common factor from `shiftPolyHom (A * X) * toFF4 (A * Y) = ...`
  have hcancel_shift (A X Y : R4 K) (hA0 : A ≠ 0)
      (h : shiftPolyHom P (A * X) * toFF4 (A * Y) = shiftPolyHom P (A * Y) * toFF4 (A * X)) :
      shiftPolyHom P X * toFF4 Y = shiftPolyHom P Y * toFF4 X := by
    have hsA : shiftPolyHom P A ≠ 0 := fun h0 ↦ hA0 (shiftPolyHom_injective hΔ_ne (by rw [h0, map_zero]))
    have htA : toFF4 A ≠ 0 := (toFF4_ne_zero_iff _).mpr hA0
    simp only [map_mul] at h
    exact mul_left_cancel₀ (mul_ne_zero hsA htA) (by linear_combination h)
  have hcancel_shift_r (A X Y : R4 K) (hA0 : A ≠ 0)
      (h : shiftPolyHom P (X * A) * toFF4 (Y * A) = shiftPolyHom P (Y * A) * toFF4 (X * A)) :
      shiftPolyHom P X * toFF4 Y = shiftPolyHom P Y * toFF4 X := by
    rw [mul_comm X A, mul_comm Y A] at h; exact hcancel_shift A X Y hA0 h
  have hcancel_shift_lr (A X Y : R4 K) (hA0 : A ≠ 0)
      (h : shiftPolyHom P (A * X) * toFF4 (Y * A) = shiftPolyHom P (Y * A) * toFF4 (A * X)) :
      shiftPolyHom P X * toFF4 Y = shiftPolyHom P Y * toFF4 X := by
    rw [mul_comm Y A] at h; exact hcancel_shift A X Y hA0 h
  -- Clean pairwise incompatibility between the 6 types (no backtracking!).
  have hpair_bad (i : Fin 4) (ci c0_val : K) (hci : ci ≠ 0) (hc0_ne : c0_val ≠ 0)
      (Q₁ Q₂ : R4 K)
      (h1 : numN P (layerGrad P (single4V 0)) = C c0_val * Q₁)
      (h2 : numN P (layerGrad P (single4V i)) = C ci * Q₂)
      (hbad : ¬ (shiftPolyHom P Q₁ * toFF4 Q₂ = shiftPolyHom P Q₂ * toFF4 Q₁)) : False :=
    hbad (shift_ratio_eq_of_singletons hQ hc hΔ_ne hc0_ne hci h1 h2)
  have hno_symm {Q₁ Q₂ : R4 K}
      (h : ¬ (shiftPolyHom P Q₁ * toFF4 Q₂ = shiftPolyHom P Q₂ * toFF4 Q₁)) :
      ¬ (shiftPolyHom P Q₂ * toFF4 Q₁ = shiftPolyHom P Q₁ * toFF4 Q₂) :=
    fun h' ↦ h h'.symm
  -- Helper: given a type `Q` for `i = 0`, every `j : Fin 4` must have the SAME type `Q`.
  have hsame_type (Q : R4 K) (hQ_mem : Q = B0 * C0 ∨ Q = B0 * Bs ∨ Q = B0 * Cs ∨
      Q = C0 * Bs ∨ Q = C0 * Cs ∨ Q = Bs * Cs)
      (c0_val : K) (hc0_ne : c0_val ≠ 0) (h0 : numN P (layerGrad P (single4V 0)) = C c0_val * Q) :
      ∃ c : Fin 4 → K, (∀ i, c i ≠ 0) ∧ ∀ i, numN P (layerGrad P (single4V i)) = C (c i) * Q := by
    have hex (i : Fin 4) : ∃ ci : K, ci ≠ 0 ∧ numN P (layerGrad P (single4V i)) = C ci * Q := by
      obtain ⟨ci, hci, hcases⟩ := hfact i
      rcases hQ_mem with rfl | rfl | rfl | rfl | rfl | rfl
      · rcases hcases with hi | hi | hi | hi | hi | hi
        · exact ⟨ci, hci, hi⟩
        · exact False.elim (hpair_bad i ci c0_val hci hc0_ne _ _ h0 hi (fun hr ↦ hno_C0_Bs (hcancel_shift B0 C0 Bs hB0_0 hr)))
        · exact False.elim (hpair_bad i ci c0_val hci hc0_ne _ _ h0 hi (fun hr ↦ hno_C0_Cs (hcancel_shift B0 C0 Cs hB0_0 hr)))
        · exact False.elim (hpair_bad i ci c0_val hci hc0_ne _ _ h0 hi (fun hr ↦ hno_B0_Bs (hcancel_shift_lr C0 B0 Bs hC0_0 (by rw [mul_comm C0 B0, mul_comm Bs C0]; exact hr))))
        · exact False.elim (hpair_bad i ci c0_val hci hc0_ne _ _ h0 hi (fun hr ↦ hno_B0_Cs (hcancel_shift_lr C0 B0 Cs hC0_0 (by rw [mul_comm C0 B0, mul_comm Cs C0]; exact hr))))
        · exact False.elim (hpair_bad i ci c0_val hci hc0_ne _ _ h0 hi hno_B0C0_BsCs)
      · rcases hcases with hi | hi | hi | hi | hi | hi
        · exact False.elim (hpair_bad i ci c0_val hci hc0_ne _ _ h0 hi (fun hr ↦ hno_C0_Bs (hcancel_shift B0 C0 Bs hB0_0 hr.symm)))
        · exact ⟨ci, hci, hi⟩
        · exact False.elim (hpair_bad i ci c0_val hci hc0_ne _ _ h0 hi (fun hr ↦ hno_Bs_Cs (hcancel_shift B0 Bs Cs hB0_0 hr)))
        · exact False.elim (hpair_bad i ci c0_val hci hc0_ne _ _ h0 hi (fun hr ↦ hno_B0_C0 (hcancel_shift_r Bs B0 C0 hBs_0 hr)))
        · exact False.elim (hpair_bad i ci c0_val hci hc0_ne _ _ h0 hi hno_B0Bs_C0Cs)
        · exact False.elim (hpair_bad i ci c0_val hci hc0_ne _ _ h0 hi (fun hr ↦ hno_B0_Cs (hcancel_shift_lr Bs B0 Cs hBs_0 (by rw [mul_comm Bs B0, mul_comm Cs Bs]; exact hr))))
      · rcases hcases with hi | hi | hi | hi | hi | hi
        · exact False.elim (hpair_bad i ci c0_val hci hc0_ne _ _ h0 hi (fun hr ↦ hno_C0_Cs (hcancel_shift B0 C0 Cs hB0_0 hr.symm)))
        · exact False.elim (hpair_bad i ci c0_val hci hc0_ne _ _ h0 hi (fun hr ↦ hno_Bs_Cs (hcancel_shift B0 Bs Cs hB0_0 hr.symm)))
        · exact ⟨ci, hci, hi⟩
        · exact False.elim (hpair_bad i ci c0_val hci hc0_ne _ _ h0 hi hno_B0Cs_C0Bs)
        · exact False.elim (hpair_bad i ci c0_val hci hc0_ne _ _ h0 hi (fun hr ↦ hno_B0_C0 (hcancel_shift_r Cs B0 C0 hCs_0 hr)))
        · exact False.elim (hpair_bad i ci c0_val hci hc0_ne _ _ h0 hi (fun hr ↦ hno_B0_Bs (hcancel_shift_r Cs B0 Bs hCs_0 hr)))
      · rcases hcases with hi | hi | hi | hi | hi | hi
        · exact False.elim (hpair_bad i ci c0_val hci hc0_ne _ _ h0 hi (fun hr ↦ hno_B0_Bs (hcancel_shift_lr C0 B0 Bs hC0_0 (by rw [mul_comm C0 B0, mul_comm Bs C0]; exact hr.symm))))
        · exact False.elim (hpair_bad i ci c0_val hci hc0_ne _ _ h0 hi (fun hr ↦ hno_B0_C0 (hcancel_shift_r Bs B0 C0 hBs_0 hr.symm)))
        · exact False.elim (hpair_bad i ci c0_val hci hc0_ne _ _ h0 hi (hno_symm hno_B0Cs_C0Bs))
        · exact ⟨ci, hci, hi⟩
        · exact False.elim (hpair_bad i ci c0_val hci hc0_ne _ _ h0 hi (fun hr ↦ hno_Bs_Cs (hcancel_shift C0 Bs Cs hC0_0 hr)))
        · exact False.elim (hpair_bad i ci c0_val hci hc0_ne _ _ h0 hi (fun hr ↦ hno_C0_Cs (hcancel_shift_lr Bs C0 Cs hBs_0 (by rw [mul_comm Bs C0, mul_comm Cs Bs]; exact hr))))
      · rcases hcases with hi | hi | hi | hi | hi | hi
        · exact False.elim (hpair_bad i ci c0_val hci hc0_ne _ _ h0 hi (fun hr ↦ hno_B0_Cs (hcancel_shift_lr C0 B0 Cs hC0_0 (by rw [mul_comm C0 B0, mul_comm Cs C0]; exact hr.symm))))
        · exact False.elim (hpair_bad i ci c0_val hci hc0_ne _ _ h0 hi (hno_symm hno_B0Bs_C0Cs))
        · exact False.elim (hpair_bad i ci c0_val hci hc0_ne _ _ h0 hi (fun hr ↦ hno_B0_C0 (hcancel_shift_r Cs B0 C0 hCs_0 hr.symm)))
        · exact False.elim (hpair_bad i ci c0_val hci hc0_ne _ _ h0 hi (fun hr ↦ hno_Bs_Cs (hcancel_shift C0 Bs Cs hC0_0 hr.symm)))
        · exact ⟨ci, hci, hi⟩
        · exact False.elim (hpair_bad i ci c0_val hci hc0_ne _ _ h0 hi (fun hr ↦ hno_C0_Bs (hcancel_shift_r Cs C0 Bs hCs_0 hr)))
      · rcases hcases with hi | hi | hi | hi | hi | hi
        · exact False.elim (hpair_bad i ci c0_val hci hc0_ne _ _ h0 hi (hno_symm hno_B0C0_BsCs))
        · exact False.elim (hpair_bad i ci c0_val hci hc0_ne _ _ h0 hi (fun hr ↦ hno_B0_Cs (hcancel_shift_lr Bs B0 Cs hBs_0 (by rw [mul_comm Bs B0, mul_comm Cs Bs]; exact hr.symm))))
        · exact False.elim (hpair_bad i ci c0_val hci hc0_ne _ _ h0 hi (fun hr ↦ hno_B0_Bs (hcancel_shift_r Cs B0 Bs hCs_0 hr.symm)))
        · exact False.elim (hpair_bad i ci c0_val hci hc0_ne _ _ h0 hi (fun hr ↦ hno_C0_Cs (hcancel_shift_lr Bs C0 Cs hBs_0 (by rw [mul_comm Bs C0, mul_comm Cs Bs]; exact hr.symm))))
        · exact False.elim (hpair_bad i ci c0_val hci hc0_ne _ _ h0 hi (fun hr ↦ hno_C0_Bs (hcancel_shift_r Cs C0 Bs hCs_0 hr.symm)))
        · exact ⟨ci, hci, hi⟩
    exact ⟨fun i ↦ (hex i).choose, fun i ↦ (hex i).choose_spec.1, fun i ↦ (hex i).choose_spec.2⟩
  obtain ⟨c0_v, hc0_ne, h0_cases⟩ := hfact 0
  rcases h0_cases with h0 | h0 | h0 | h0 | h0 | h0
  · exact ⟨B0 * C0, Or.inl rfl, hsame_type _ (Or.inl rfl) c0_v hc0_ne h0⟩
  · exact ⟨B0 * Bs, Or.inr (Or.inl rfl), hsame_type _ (Or.inr (Or.inl rfl)) c0_v hc0_ne h0⟩
  · exact ⟨B0 * Cs, Or.inr (Or.inr (Or.inl rfl)), hsame_type _ (Or.inr (Or.inr (Or.inl rfl))) c0_v hc0_ne h0⟩
  · exact ⟨C0 * Bs, Or.inr (Or.inr (Or.inr (Or.inl rfl))), hsame_type _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) c0_v hc0_ne h0⟩
  · exact ⟨C0 * Cs, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hsame_type _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) c0_v hc0_ne h0⟩
  · exact ⟨Bs * Cs, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))), hsame_type _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) c0_v hc0_ne h0⟩

private theorem false_of_four_distinct
    {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P))
    (hcRev : Consistent5 (polyFn (complementPoly P)))
    (hα : layerAlpha P = 0)
    (hβ : (layerBeta P).totalDegree = 1) (hγ : (layerGamma P).totalDegree = 1)
    (hβγ : ¬ Associated (layerBeta P) (layerGamma P))
    (hBCs : ¬ Associated (rename Fin.castSucc (layerBeta P)) (rename Fin.succ (layerGamma P)))
    (hCBs : ¬ Associated (rename Fin.castSucc (layerGamma P)) (rename Fin.succ (layerBeta P))) :
    False := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  set β := layerBeta P
  set γ := layerGamma P
  set B0 : R4 K := rename Fin.castSucc β
  set C0 : R4 K := rename Fin.castSucc γ
  set Bs : R4 K := rename Fin.succ β
  set Cs : R4 K := rename Fin.succ γ
  have hB0_deg : B0.totalDegree = 1 := by
    rw [totalDegree_rename_of_injective (Fin.castSucc_injective 3), hβ]
  have hC0_deg : C0.totalDegree = 1 := by
    rw [totalDegree_rename_of_injective (Fin.castSucc_injective 3), hγ]
  have hBs_deg : Bs.totalDegree = 1 := by
    rw [totalDegree_rename_of_injective (Fin.succ_injective 3), hβ]
  have hCs_deg : Cs.totalDegree = 1 := by
    rw [totalDegree_rename_of_injective (Fin.succ_injective 3), hγ]
  have hB0_0 := ne_zero_of_totalDegree_eq_one hB0_deg
  have hC0_0 := ne_zero_of_totalDegree_eq_one hC0_deg
  have hBs_0 := ne_zero_of_totalDegree_eq_one hBs_deg
  have hCs_0 := ne_zero_of_totalDegree_eq_one hCs_deg
  have hna_B0_C0 : ¬ Associated B0 C0 := fun h ↦ hβγ ((associated_rename_iff (Fin.castSucc_injective 3)).mp h)
  have hna_Bs_Cs : ¬ Associated Bs Cs := fun h ↦ hβγ ((associated_rename_iff (Fin.succ_injective 3)).mp h)
  have hna_B0_Bs : ¬ Associated B0 Bs := not_associated_shift_fin3 hβ
  have hna_C0_Cs : ¬ Associated C0 Cs := not_associated_shift_fin3 hγ
  have hna_B0_Cs : ¬ Associated B0 Cs := hBCs
  have hna_C0_Bs : ¬ Associated C0 Bs := hCBs
  have hΔ_eq : layerDisc P = -(β * γ) := by simp [layerDisc, hα, β, γ]
  have hΔ_ne : layerDisc P ≠ 0 := by
    rw [hΔ_eq]
    exact neg_ne_zero.mpr (mul_ne_zero (ne_zero_of_totalDegree_eq_one hβ)
      (ne_zero_of_totalDegree_eq_one hγ))
  have hD_eq : centreD P = B0 := by simp [centreD, hα, B0, β]
  have hE_eq : centreE P = Cs := by simp [centreE, hα, Cs, γ]
  have hΔ0_eq : centreDelta0 P = -(B0 * C0) := by simp [centreDelta0, hΔ_eq, B0, C0]
  have hΔ1_eq : centreDelta1 P = -(Bs * Cs) := by simp [centreDelta1, hΔ_eq, Bs, Cs]
  have hndD : ¬ centreD P ∣ centrePsiNum P := not_centreD_dvd_centrePsiNum hα hβ hγ hβγ
  have hndE : ¬ centreE P ∣ centrePhiNum P := not_centreE_dvd_centrePhiNum hα hβ hγ hβγ
  set b0 := β.coeff 0
  set b1 := β.coeff (Finsupp.single 0 1)
  set b2 := β.coeff (Finsupp.single 1 1)
  set b3 := β.coeff (Finsupp.single 2 1)
  set c0 := γ.coeff 0
  set c1 := γ.coeff (Finsupp.single 0 1)
  set c2 := γ.coeff (Finsupp.single 1 1)
  set c3 := γ.coeff (Finsupp.single 2 1)
  set UB : R4 K := Cs * (C b0 + C b1 * X 2 + C b2 * X 3) + C b3 * centrePhiNum P
  have hp0_B0 : pderiv (0 : Fin 4) B0 = C b1 := pderiv_0_rename_castSucc_affine (le_of_eq hβ)
  have hp0_C0 : pderiv (0 : Fin 4) C0 = C c1 := pderiv_0_rename_castSucc_affine (le_of_eq hγ)
  have hp0_Bs : pderiv (0 : Fin 4) Bs = 0 := pderiv_0_rename_succ β
  have hp0_Cs : pderiv (0 : Fin 4) Cs = 0 := pderiv_0_rename_succ γ
  have hp3_B0 : pderiv (3 : Fin 4) B0 = 0 := pderiv_3_rename_castSucc β
  have hp3_C0 : pderiv (3 : Fin 4) C0 = 0 := pderiv_3_rename_castSucc γ
  have hp3_Bs : pderiv (3 : Fin 4) Bs = C b3 := pderiv_3_rename_succ_affine (le_of_eq hβ)
  have hp3_Cs : pderiv (3 : Fin 4) Cs = C c3 := pderiv_3_rename_succ_affine (le_of_eq hγ)
  obtain ⟨Q, hQ_mem, c, hc_ne, hN⟩ := four_distinct_common_type hQ hc hα hβ hγ hβγ hBCs hCBs
  rcases hQ_mem with rfl | rfl | rfl | rfl | rfl | rfl
  · -- Type 1: Q = B0 * C0
    have hG (i : Fin 4) : layerGrad P (single4V i) = C (c i) * rename midToFin5 γ := by
      apply numN_inj_affine hΔ_ne hndD (totalDegree_layerGrad_le hQ _)
        ((totalDegree_C_mul_le _ _).trans ((totalDegree_rename_le _ _).trans (le_of_eq hγ)))
      rw [hN i, numN_C_mul_arg, numN_rename_midToFin5, hD_eq]
    have hjet := numN_first_jet hQ hc hΔ_ne (single4V 0) 1 (by decide)
    rw [hG 0, numN'_C_mul_arg, numN'_rename_midToFin5, hE_eq, hN 1, hΔ1_eq] at hjet
    have hcancel : C (c 0 * c 1) * (Cs * B0 * C0) =
        Bs * numN P (layerGrad P (insert4V 1 (single4V 0))) :=
      mul_left_cancel₀ hCs_0 (by rw [map_mul]; linear_combination hjet)
    have hd : Bs ∣ Cs * (B0 * C0) := (not_dvd_C_mul_iff (mul_ne_zero (hc_ne 0) (hc_ne 1))).mp
      ⟨numN P (layerGrad P (insert4V 1 (single4V 0))), by linear_combination hcancel⟩
    exact not_dvd_mul_of_deg_one hBs_deg
      (not_dvd_of_not_associated_deg_one hBs_deg hCs_deg hna_Bs_Cs)
      (not_dvd_mul_of_deg_one hBs_deg
        (not_dvd_of_not_associated_deg_one hBs_deg hB0_deg (fun h ↦ hna_B0_Bs h.symm))
        (not_dvd_of_not_associated_deg_one hBs_deg hC0_deg (fun h ↦ hna_C0_Bs h.symm))) hd
  · -- Type 2: Q = B0 * Bs
    have hG (i : Fin 4) : layerGrad P (single4V i) = C (c i) * rename upToFin5 β := by
      apply numN_inj_affine hΔ_ne hndD (totalDegree_layerGrad_le hQ _)
        ((totalDegree_C_mul_le _ _).trans ((totalDegree_rename_le _ _).trans (le_of_eq hβ)))
      rw [hN i, numN_C_mul_arg, numN_rename_upToFin5, hD_eq]
    have hjet (i j : Fin 4) (hij : i ≠ j) :
        C (c i * c j) * UB * B0 = Cs * numN P (layerGrad P (insert4V j (single4V i))) := by
      have h := numN_first_jet hQ hc hΔ_ne (single4V i) j (by simp [single4V, bot4V, hij.symm])
      rw [hG i, numN'_C_mul_arg, numN'_rename_upToFin5_affine (le_of_eq hβ), hE_eq, hN j, hΔ1_eq] at h
      exact mul_left_cancel₀ hBs_0 (by rw [map_mul]; linear_combination h)
    have hCs_dvd_UB : Cs ∣ UB := by
      have h01 := hjet 0 1 (by decide)
      have hd : Cs ∣ C (c 0 * c 1) * (UB * B0) :=
        ⟨numN P (layerGrad P (insert4V 1 (single4V 0))), by linear_combination h01⟩
      have hd' := (not_dvd_C_mul_iff (mul_ne_zero (hc_ne 0) (hc_ne 1))).mp hd
      exact ((prime_of_totalDegree_eq_one hCs_deg).dvd_or_dvd hd').resolve_right
        (not_dvd_of_not_associated_deg_one hCs_deg hB0_deg (fun h ↦ hna_B0_Cs h.symm))
    have hb3 : b3 = 0 := by
      have h1 : centreE P ∣ numN' P (rename upToFin5 β) := by
        rw [numN'_rename_upToFin5_affine (le_of_eq hβ), hE_eq]; exact hCs_dvd_UB
      have h2 := (centreE_dvd_numN'_iff hndE _).mp h1
      have h4 : (4 : Fin 5) = upToFin5 (2 : Fin 3) := rfl
      rw [h4, coeff_rename_single_of_injective upToFin5_injective] at h2
      exact h2
    -- `b1 = 0` from singleton chain rule
    have hb1 : b1 = 0 := by
      have hsum := sum_pCoeff_eq_beta0 hQ
      have hp0 (i : Fin 4) : pCoeff P i = 0 := by
        apply C_injective (σ := Fin 5) (R := K)
        rw [← pderiv_0_layerGrad_single4V hQ i, hG i, pderiv_C_mul,
          pderiv_rename_of_notMem_range upToFin5 β (fun k ↦ by fin_cases k <;> decide),
          mul_zero, map_zero]
      simp only [hp0, Finset.sum_const_zero] at hsum
      exact hsum.symm
    -- `b2 = 0` from pair chain rule
    set Bss5 : MvPolynomial (Fin 5) K := C b0 + C b1 * X 3 + C b2 * X 4
    have hBss5_deg : Bss5.totalDegree ≤ 1 := by
      refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le (by simp) ?_)) ?_)
      · exact (totalDegree_C_mul_le _ _).trans (by simp)
      · exact (totalDegree_C_mul_le _ _).trans (by simp)
    have hnumN_Bss5 : numN P Bss5 = B0 * (C b0 + C b1 * X 2 + C b2 * X 3) := by
      rw [numN, hD_eq]
      have h0c : Bss5.coeff (Finsupp.single 0 1) = 0 := by
        have hs0 : (0 : Fin 5 →₀ ℕ) ≠ Finsupp.single 0 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
        have hs3 : (Finsupp.single (3 : Fin 5) 1 : Fin 5 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h ↦ by
          have := congrArg (fun f : Fin 5 →₀ ℕ ↦ f 0) h; simp at this
        have hs4 : (Finsupp.single (4 : Fin 5) 1 : Fin 5 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h ↦ by
          have := congrArg (fun f : Fin 5 →₀ ℕ ↦ f 0) h; simp at this
        simp [Bss5, coeff_C, coeff_C_mul, coeff_X, hs0, hs3, hs4]
      rw [h0c, map_zero, zero_mul, add_zero]
      simp [Bss5]
    have hp0_pair (v : Vertex 4) (hv : weightFin5 v = 2) : pderiv (0 : Fin 5) (layerGrad P v) = 0 := by
      have hw : weight v = 2 := congrArg Fin.val hv
      have hex : ∃ i j : Fin 4, i ≠ j ∧ v = insert4V j (single4V i) := by
        revert v hw; decide
      obtain ⟨i, j, hij, rfl⟩ := hex
      have hUB_s : UB = Cs * (C b0 + C b1 * X 2 + C b2 * X 3) := by simp [UB, hb3]
      have hNij : numN P (layerGrad P (insert4V j (single4V i))) =
          C (c i * c j) * (B0 * (C b0 + C b1 * X 2 + C b2 * X 3)) :=
        mul_left_cancel₀ hCs_0 (by
          have h := hjet i j hij; rw [hUB_s] at h; linear_combination -h)
      have hGv : layerGrad P (insert4V j (single4V i)) = C (c i * c j) * Bss5 := by
        apply numN_inj_affine hΔ_ne hndD (totalDegree_layerGrad_le hQ _)
          ((totalDegree_C_mul_le _ _).trans hBss5_deg)
        rw [hNij, numN_C_mul_arg, hnumN_Bss5]
      rw [hGv, pderiv_C_mul]
      simp [Bss5, Derivation.leibniz, pderiv_X]
    have hb2 : b2 = 0 := by
      apply C_injective (σ := Fin 5) (R := K)
      have h := pderiv_0_pderiv_mid_layerPoly hQ 1
      change pderiv 0 (pderiv 2 (layerPoly P)) = C b2 at h
      rw [pderiv_layerPoly P 2, map_sum] at h
      have hzero : ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 2),
          pderiv 0 (layerGrad P v) = 0 :=
        Finset.sum_eq_zero fun v hv ↦ hp0_pair v (Finset.mem_filter.mp hv).2
      rw [hzero, ← map_zero C] at h; exact h.symm
    have hconst : β = C b0 := by
      rw [eq_affine_of_totalDegree_le_one (le_of_eq hβ), Fin.sum_univ_three]
      simp [b0, b1, b2, b3, hb1, hb2, hb3]
    rw [hconst, totalDegree_C] at hβ; exact zero_ne_one hβ
  · -- Type 3: Q = B0 * Cs
    have hcomp0 : numN' P (layerGrad P (lagW3 0)) = C (c 0)⁻¹ * (C0 * Bs) := by
      have h := numN_complementary hQ hc hΔ_ne 0
      rw [hN 0, hΔ0_eq, hΔ1_eq] at h
      have h1 : C (c 0) * numN' P (layerGrad P (lagW3 0)) = C0 * Bs :=
        mul_left_cancel₀ (mul_ne_zero hB0_0 hCs_0) (by linear_combination h)
      have h2 := congrArg (C (c 0)⁻¹ * ·) h1
      simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hc_ne 0), map_one, one_mul] at h2
      rw [h2, mul_assoc]
    have hnotE : ¬ centreE P ∣ numN' P (layerGrad P (lagW3 0)) := by
      rw [hE_eq, hcomp0, not_dvd_C_mul_iff (inv_ne_zero (hc_ne 0))]
      exact not_dvd_mul_of_deg_one hCs_deg
        (not_dvd_of_not_associated_deg_one hCs_deg hC0_deg (fun h ↦ hna_C0_Cs h.symm))
        (not_dvd_of_not_associated_deg_one hCs_deg hBs_deg (fun h ↦ hna_Bs_Cs h.symm))
    obtain ⟨hc_eq, hr0_ne, hr_eq⟩ := all_c_eq_of_not_dvd_E hQ hc hΔ_ne hndD hndE hc_ne hN hnotE
    set cv := c 0
    have hcv : cv ≠ 0 := hc_ne 0
    have hG (i : Fin 4) : layerGrad P (single4V i) = C cv * rename upToFin5 γ := by
      apply numN_inj_affine hΔ_ne hndD (totalDegree_layerGrad_le hQ _)
        ((totalDegree_C_mul_le _ _).trans ((totalDegree_rename_le _ _).trans (le_of_eq hγ)))
      rw [hN i, hc_eq i, numN_C_mul_arg, numN_rename_upToFin5, hD_eq]
    have hF1 : pderiv 1 (layerPoly P) = C (4 * cv) * rename upToFin5 γ := by
      rw [pderiv_layerPoly_weight1]
      simp only [hG, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, map_mul, map_ofNat]; ring
    have hc1_eq : c1 = 4 * cv * c3 := by
      apply C_injective (σ := Fin 5) (R := K)
      have h := pderiv_4_pderiv_mid_layerPoly hQ 0
      change pderiv 4 (pderiv 1 (layerPoly P)) = C c1 at h
      rw [hF1, pderiv_C_mul] at h
      have h4 : (4 : Fin 5) = upToFin5 (2 : Fin 3) := rfl
      rw [h4, pderiv_rename_of_injective upToFin5_injective,
        pderiv_eq_C_of_totalDegree_le_one (le_of_eq hγ), rename_C, ← map_mul] at h
      exact h.symm
    have hN'_i (i : Fin 4) : numN' P (layerGrad P (lagW3 i)) = C cv⁻¹ * (C0 * Bs) := by
      have h := numN_complementary hQ hc hΔ_ne i
      rw [hN i, hc_eq i, hΔ0_eq, hΔ1_eq] at h
      have h1 : C cv * numN' P (layerGrad P (lagW3 i)) = C0 * Bs :=
        mul_left_cancel₀ (mul_ne_zero hB0_0 hCs_0) (by linear_combination h)
      have h2 := congrArg (C cv⁻¹ * ·) h1
      simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcv, map_one, one_mul] at h2
      rw [h2, mul_assoc]
    have hN'F3 : numN' P (pderiv 3 (layerPoly P)) = C (4 * cv⁻¹) * (C0 * Bs) := by
      rw [pderiv_layerPoly_weight3, numN'_sum]
      simp only [hN'_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, map_mul, map_ofNat]; ring
    have hd0 := congrArg (pderiv (0 : Fin 4)) hN'F3
    rw [pderiv_0_numN'_alpha_zero hα (totalDegree_pderiv_layerPoly_le hQ 3),
      coeff_0_F3 hQ, coeff_4_F3 hQ] at hd0
    simp only [pderiv_C, Derivation.leibniz, smul_eq_mul,
      hp0_C0, hp0_Bs, mul_zero, add_zero, zero_add] at hd0
    have hrel : C b3 * Cs = C (c3 + 4 * cv⁻¹ * c1) * Bs := by
      simp only [map_add, map_mul, map_ofNat] at hd0 ⊢
      linear_combination hd0
    have ⟨_, hc3_eq⟩ := eq_zero_of_C_mul_eq_C_mul hCs_deg hBs_deg (fun h ↦ hna_Bs_Cs h.symm) hrel
    have h17 : (17 : K) * c3 = 0 := by
      rw [hc1_eq] at hc3_eq
      have : c3 + 4 * cv⁻¹ * (4 * cv * c3) = 17 * c3 := by field_simp [hcv]; ring
      rw [← this]; exact hc3_eq
    have hc3_0 : c3 = 0 := (mul_eq_zero.mp h17).resolve_left (by norm_num)
    have hsum := sum_rCoeff_eq_gamma2 hQ
    simp only [hr_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hsum
    have h4r : (4 : K) * rCoeff P 0 = 0 := hsum.trans hc3_0
    exact hr0_ne ((mul_eq_zero.mp h4r).resolve_left (by norm_num))
  · -- Type 4: Q = C0 * Bs
    have hnotD : ¬ centreD P ∣ C0 * Bs := by
      rw [hD_eq]
      exact not_dvd_mul_of_deg_one hB0_deg
        (not_dvd_of_not_associated_deg_one hB0_deg hC0_deg hna_B0_C0)
        (not_dvd_of_not_associated_deg_one hB0_deg hBs_deg hna_B0_Bs)
    obtain ⟨hc_eq, hp0_ne, hp_eq⟩ := all_c_eq_of_not_dvd_D hQ hcRev hΔ_ne hndD hc_ne hN hnotD
    set cv := c 0
    have hcv : cv ≠ 0 := hc_ne 0
    have hNF1 : numN P (pderiv 1 (layerPoly P)) = C (4 * cv) * (C0 * Bs) := by
      rw [pderiv_layerPoly_weight1, numN_sum]
      simp only [hN, hc_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, map_mul, map_ofNat]; ring
    have hd3 := congrArg (pderiv (3 : Fin 4)) hNF1
    rw [pderiv_3_numN_alpha_zero hα (totalDegree_pderiv_layerPoly_le hQ 1),
      coeff_0_F1 hQ, coeff_4_F1 hQ] at hd3
    simp only [pderiv_C, Derivation.leibniz, smul_eq_mul,
      hp3_C0, hp3_Bs] at hd3
    have hrel1 : C c1 * B0 = C (b1 + 4 * cv * b3) * C0 := by
      simp only [map_add, map_mul, map_ofNat] at hd3 ⊢
      linear_combination hd3
    have ⟨_, hb1_rel⟩ := eq_zero_of_C_mul_eq_C_mul hB0_deg hC0_deg hna_B0_C0 hrel1
    have hN'_i (i : Fin 4) : numN' P (layerGrad P (lagW3 i)) = C cv⁻¹ * (B0 * Cs) := by
      have h := numN_complementary hQ hc hΔ_ne i
      rw [hN i, hc_eq i, hΔ0_eq, hΔ1_eq] at h
      have h1 : C cv * numN' P (layerGrad P (lagW3 i)) = B0 * Cs :=
        mul_left_cancel₀ (mul_ne_zero hC0_0 hBs_0) (by linear_combination h)
      have h2 := congrArg (C cv⁻¹ * ·) h1
      simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcv, map_one, one_mul] at h2
      rw [h2, mul_assoc]
    have hN'F3 : numN' P (pderiv 3 (layerPoly P)) = C (4 * cv⁻¹) * (B0 * Cs) := by
      rw [pderiv_layerPoly_weight3, numN'_sum]
      simp only [hN'_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, map_mul, map_ofNat]; ring
    have hd0 := congrArg (pderiv (0 : Fin 4)) hN'F3
    rw [pderiv_0_numN'_alpha_zero hα (totalDegree_pderiv_layerPoly_le hQ 3),
      coeff_0_F3 hQ, coeff_4_F3 hQ] at hd0
    simp only [pderiv_C, Derivation.leibniz, smul_eq_mul,
      hp0_B0, hp0_Cs, mul_zero, add_zero, zero_add] at hd0
    have hrel2 : C (b3 - 4 * cv⁻¹ * b1) * Cs = C c3 * Bs := by
      simp only [map_sub, map_mul, map_ofNat] at hd0 ⊢
      linear_combination hd0
    have ⟨hb3_rel, _⟩ := eq_zero_of_C_mul_eq_C_mul hCs_deg hBs_deg (fun h ↦ hna_Bs_Cs h.symm) hrel2
    have h17 : (17 : K) * b3 = 0 := by
      have hb1_eq : b1 = -4 * cv * b3 := by linear_combination hb1_rel
      rw [hb1_eq] at hb3_rel
      have : b3 - 4 * cv⁻¹ * (-4 * cv * b3) = 17 * b3 := by field_simp [hcv]; ring
      rw [← this]; exact hb3_rel
    have hb3_0 : b3 = 0 := (mul_eq_zero.mp h17).resolve_left (by norm_num)
    have hb1_0 : b1 = 0 := by rw [hb3_0] at hb1_rel; linear_combination hb1_rel
    have hsum := sum_pCoeff_eq_beta0 hQ
    simp only [hp_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hsum
    exact hp0_ne ((mul_eq_zero.mp (hsum.trans hb1_0)).resolve_left (by norm_num))
  · -- Type 5: Q = C0 * Cs
    have hcomp0 : numN' P (layerGrad P (lagW3 0)) = C (c 0)⁻¹ * (B0 * Bs) := by
      have h := numN_complementary hQ hc hΔ_ne 0
      rw [hN 0, hΔ0_eq, hΔ1_eq] at h
      have h1 : C (c 0) * numN' P (layerGrad P (lagW3 0)) = B0 * Bs :=
        mul_left_cancel₀ (mul_ne_zero hC0_0 hCs_0) (by linear_combination h)
      have h2 := congrArg (C (c 0)⁻¹ * ·) h1
      simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hc_ne 0), map_one, one_mul] at h2
      rw [h2, mul_assoc]
    have hnotE : ¬ centreE P ∣ numN' P (layerGrad P (lagW3 0)) := by
      rw [hE_eq, hcomp0, not_dvd_C_mul_iff (inv_ne_zero (hc_ne 0))]
      exact not_dvd_mul_of_deg_one hCs_deg
        (not_dvd_of_not_associated_deg_one hCs_deg hB0_deg (fun h ↦ hna_B0_Cs h.symm))
        (not_dvd_of_not_associated_deg_one hCs_deg hBs_deg (fun h ↦ hna_Bs_Cs h.symm))
    obtain ⟨hc_eq, hr0_ne, hr_eq⟩ := all_c_eq_of_not_dvd_E hQ hc hΔ_ne hndD hndE hc_ne hN hnotE
    set cv := c 0
    have hcv : cv ≠ 0 := hc_ne 0
    have hNF1 : numN P (pderiv 1 (layerPoly P)) = C (4 * cv) * (C0 * Cs) := by
      rw [pderiv_layerPoly_weight1, numN_sum]
      simp only [hN, hc_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, map_mul, map_ofNat]; ring
    have hd3 := congrArg (pderiv (3 : Fin 4)) hNF1
    rw [pderiv_3_numN_alpha_zero hα (totalDegree_pderiv_layerPoly_le hQ 1),
      coeff_0_F1 hQ, coeff_4_F1 hQ] at hd3
    simp only [pderiv_C, Derivation.leibniz, smul_eq_mul,
      hp3_C0, hp3_Cs] at hd3
    have hrel1 : C c1 * B0 = C (b1 + 4 * cv * c3) * C0 := by
      simp only [map_add, map_mul, map_ofNat] at hd3 ⊢
      linear_combination hd3
    have ⟨_, hb1_rel⟩ := eq_zero_of_C_mul_eq_C_mul hB0_deg hC0_deg hna_B0_C0 hrel1
    have hN'_i (i : Fin 4) : numN' P (layerGrad P (lagW3 i)) = C cv⁻¹ * (B0 * Bs) := by
      have h := numN_complementary hQ hc hΔ_ne i
      rw [hN i, hc_eq i, hΔ0_eq, hΔ1_eq] at h
      have h1 : C cv * numN' P (layerGrad P (lagW3 i)) = B0 * Bs :=
        mul_left_cancel₀ (mul_ne_zero hC0_0 hCs_0) (by linear_combination h)
      have h2 := congrArg (C cv⁻¹ * ·) h1
      simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcv, map_one, one_mul] at h2
      rw [h2, mul_assoc]
    have hN'F3 : numN' P (pderiv 3 (layerPoly P)) = C (4 * cv⁻¹) * (B0 * Bs) := by
      rw [pderiv_layerPoly_weight3, numN'_sum]
      simp only [hN'_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, map_mul, map_ofNat]; ring
    have hd0 := congrArg (pderiv (0 : Fin 4)) hN'F3
    rw [pderiv_0_numN'_alpha_zero hα (totalDegree_pderiv_layerPoly_le hQ 3),
      coeff_0_F3 hQ, coeff_4_F3 hQ] at hd0
    simp only [pderiv_C, Derivation.leibniz, smul_eq_mul,
      hp0_B0, hp0_Bs, mul_zero, add_zero, zero_add] at hd0
    have hrel2 : C b3 * Cs = C (c3 + 4 * cv⁻¹ * b1) * Bs := by
      simp only [map_add, map_mul, map_ofNat] at hd0 ⊢
      linear_combination hd0
    have ⟨_, hc3_rel⟩ := eq_zero_of_C_mul_eq_C_mul hCs_deg hBs_deg (fun h ↦ hna_Bs_Cs h.symm) hrel2
    have h15 : (15 : K) * c3 = 0 := by
      have hb1_eq : b1 = -4 * cv * c3 := by linear_combination hb1_rel
      rw [hb1_eq] at hc3_rel
      have : -(c3 + 4 * cv⁻¹ * (-4 * cv * c3)) = 15 * c3 := by field_simp [hcv]; ring
      rw [← this, hc3_rel, neg_zero]
    have hc3_0 : c3 = 0 := (mul_eq_zero.mp h15).resolve_left (by norm_num)
    have hsum := sum_rCoeff_eq_gamma2 hQ
    simp only [hr_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hsum
    exact hr0_ne ((mul_eq_zero.mp (hsum.trans hc3_0)).resolve_left (by norm_num))
  · -- Type 6: Q = Bs * Cs
    have hnotD : ¬ centreD P ∣ Bs * Cs := by
      rw [hD_eq]
      exact not_dvd_mul_of_deg_one hB0_deg
        (not_dvd_of_not_associated_deg_one hB0_deg hBs_deg hna_B0_Bs)
        (not_dvd_of_not_associated_deg_one hB0_deg hCs_deg hna_B0_Cs)
    obtain ⟨hc_eq, hp0_ne, hp_eq⟩ := all_c_eq_of_not_dvd_D hQ hcRev hΔ_ne hndD hc_ne hN hnotD
    set cv := c 0
    have hcv : cv ≠ 0 := hc_ne 0
    have hcomp0 : numN' P (layerGrad P (lagW3 0)) = C cv⁻¹ * (B0 * C0) := by
      have h := numN_complementary hQ hc hΔ_ne 0
      rw [hN 0, hc_eq 0, hΔ0_eq, hΔ1_eq] at h
      have h1 : C cv * numN' P (layerGrad P (lagW3 0)) = B0 * C0 :=
        mul_left_cancel₀ (mul_ne_zero hBs_0 hCs_0) (by linear_combination h)
      have h2 := congrArg (C cv⁻¹ * ·) h1
      simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcv, map_one, one_mul] at h2
      rw [h2, mul_assoc]
    have hnotE : ¬ centreE P ∣ numN' P (layerGrad P (lagW3 0)) := by
      rw [hE_eq, hcomp0, not_dvd_C_mul_iff (inv_ne_zero hcv)]
      exact not_dvd_mul_of_deg_one hCs_deg
        (not_dvd_of_not_associated_deg_one hCs_deg hB0_deg (fun h ↦ hna_B0_Cs h.symm))
        (not_dvd_of_not_associated_deg_one hCs_deg hC0_deg (fun h ↦ hna_C0_Cs h.symm))
    obtain ⟨_, hr0_ne, hr_eq⟩ := all_c_eq_of_not_dvd_E hQ hc hΔ_ne hndD hndE hc_ne hN hnotE
    have hb1_ne : b1 ≠ 0 := by
      have hsum := sum_pCoeff_eq_beta0 hQ
      simp only [hp_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat] at hsum
      rw [show b1 = (layerBeta P).coeff (Finsupp.single 0 1) from rfl, ← hsum]
      exact mul_ne_zero (by norm_num) hp0_ne
    have hc3_ne : c3 ≠ 0 := by
      have hsum := sum_rCoeff_eq_gamma2 hQ
      simp only [hr_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat] at hsum
      rw [show c3 = (layerGamma P).coeff (Finsupp.single 2 1) from rfl, ← hsum]
      exact mul_ne_zero (by norm_num) hr0_ne
    have hNF1 : numN P (pderiv 1 (layerPoly P)) = C (4 * cv) * (Bs * Cs) := by
      rw [pderiv_layerPoly_weight1, numN_sum]
      simp only [hN, hc_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, map_mul, map_ofNat]; ring
    have hd3 := congrArg (pderiv (3 : Fin 4)) hNF1
    rw [pderiv_3_numN_alpha_zero hα (totalDegree_pderiv_layerPoly_le hQ 1),
      coeff_0_F1 hQ, coeff_4_F1 hQ] at hd3
    change C c1 * B0 - C b1 * C0 = _ at hd3
    simp only [pderiv_C, Derivation.leibniz, smul_eq_mul,
      hp3_Bs, hp3_Cs, mul_zero, add_zero] at hd3
    have hd33 := congrArg (pderiv (3 : Fin 4)) hd3
    simp only [map_sub, map_add, Derivation.leibniz, smul_eq_mul,
      hp3_B0, hp3_C0, pderiv_C, hp3_Bs, hp3_Cs,
      mul_zero, add_zero, zero_add, sub_self] at hd33
    have hb3_0 : b3 = 0 := by
      have h8 : C (8 * cv * b3 * c3) = (0 : R4 K) := by
        simp only [map_mul, map_ofNat] at hd33 ⊢; linear_combination -hd33
      have h8' := C_eq_zero.mp h8
      have h8c : 8 * cv * c3 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hcv) hc3_ne
      exact (mul_eq_zero.mp (show (8 * cv * c3) * b3 = 0 by linear_combination h8')).resolve_left h8c
    have hN'_i (i : Fin 4) : numN' P (layerGrad P (lagW3 i)) = C cv⁻¹ * (B0 * C0) := by
      have h := numN_complementary hQ hc hΔ_ne i
      rw [hN i, hc_eq i, hΔ0_eq, hΔ1_eq] at h
      have h1 : C cv * numN' P (layerGrad P (lagW3 i)) = B0 * C0 :=
        mul_left_cancel₀ (mul_ne_zero hBs_0 hCs_0) (by linear_combination h)
      have h2 := congrArg (C cv⁻¹ * ·) h1
      simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcv, map_one, one_mul] at h2
      rw [h2, mul_assoc]
    have hN'F3 : numN' P (pderiv 3 (layerPoly P)) = C (4 * cv⁻¹) * (B0 * C0) := by
      rw [pderiv_layerPoly_weight3, numN'_sum]
      simp only [hN'_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, map_mul, map_ofNat]; ring
    have hd0 := congrArg (pderiv (0 : Fin 4)) hN'F3
    rw [pderiv_0_numN'_alpha_zero hα (totalDegree_pderiv_layerPoly_le hQ 3),
      coeff_0_F3 hQ, coeff_4_F3 hQ] at hd0
    change C b3 * Cs - C c3 * Bs = _ at hd0
    simp only [pderiv_C, Derivation.leibniz, smul_eq_mul,
      hp0_B0, hp0_C0, mul_zero, add_zero] at hd0
    have hd00 := congrArg (pderiv (0 : Fin 4)) hd0
    simp only [map_sub, map_add, Derivation.leibniz, smul_eq_mul,
      hp0_Bs, hp0_Cs, pderiv_C, hp0_B0, hp0_C0,
      mul_zero, add_zero, zero_add, sub_self] at hd00
    have hc1_0 : c1 = 0 := by
      have h8 : C (8 * cv⁻¹ * b1 * c1) = (0 : R4 K) := by
        simp only [map_mul, map_ofNat] at hd00 ⊢; linear_combination -hd00
      have h8' := C_eq_zero.mp h8
      have h8c : 8 * cv⁻¹ * b1 ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (inv_ne_zero hcv)) hb1_ne
      exact (mul_eq_zero.mp (show (8 * cv⁻¹ * b1) * c1 = 0 by linear_combination h8')).resolve_left h8c
    -- Plug `b3 = 0, c1 = 0` back into `hd3`: `-b1 * C0 = 4 * cv * c3 * Bs`
    rw [hb3_0, hc1_0] at hd3
    have hC0Bs : C (-b1) * C0 = C (4 * cv * c3) * Bs := by
      simp only [map_zero, zero_mul, zero_sub, map_neg, map_mul, map_ofNat] at hd3 ⊢
      linear_combination hd3
    exact hb1_ne (neg_eq_zero.mp (eq_zero_of_C_mul_eq_C_mul hC0_deg hBs_deg hna_C0_Bs hC0Bs).1)

end FourDistinct

/-! ## 4. Cross association `C ~ B^σ` → `False` -/

section CrossAssociation

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- Shared degree-1 and pairwise non-association facts for `H0 = h0 + h1 x₁ + h2 x₂`,
`Hs = h0 + h1 x₂ + h2 x₃`, `Hss = h0 + h1 x₃ + h2 x₄` when `(h1, h2) ≠ (0, 0)`. -/
private theorem triple_shift_nonassoc {h0 h1 h2 : K}
    (hh : (C h0 + C h1 * X 0 + C h2 * X 1 : MvPolynomial (Fin 3) K).totalDegree = 1) :
    let H0 : R4 K := C h0 + C h1 * X 0 + C h2 * X 1
    let Hs : R4 K := C h0 + C h1 * X 1 + C h2 * X 2
    let Hss : R4 K := C h0 + C h1 * X 2 + C h2 * X 3
    H0.totalDegree = 1 ∧ Hs.totalDegree = 1 ∧ Hss.totalDegree = 1 ∧
      ¬ Associated H0 Hs ∧ ¬ Associated Hs Hss ∧ ¬ Associated H0 Hss := by
  intro H0 Hs Hss
  set H : MvPolynomial (Fin 3) K := C h0 + C h1 * X 0 + C h2 * X 1
  set Hs3 : MvPolynomial (Fin 3) K := C h0 + C h1 * X 1 + C h2 * X 2
  have hH0_eq : H0 = rename Fin.castSucc H := by simp [H0, H]
  have hHs_eq1 : Hs = rename Fin.succ H := by simp [Hs, H]
  have hHs_eq2 : Hs = rename Fin.castSucc Hs3 := by simp [Hs, Hs3]
  have hHss_eq : Hss = rename Fin.succ Hs3 := by simp [Hss, Hs3]
  have hH0_deg : H0.totalDegree = 1 := by
    rw [hH0_eq, totalDegree_rename_of_injective (Fin.castSucc_injective 3), hh]
  have hHs_deg : Hs.totalDegree = 1 := by
    rw [hHs_eq1, totalDegree_rename_of_injective (Fin.succ_injective 3), hh]
  have hHs3_deg : Hs3.totalDegree = 1 := by
    have := hHs_deg; rw [hHs_eq2, totalDegree_rename_of_injective (Fin.castSucc_injective 3)] at this
    exact this
  have hHss_deg : Hss.totalDegree = 1 := by
    rw [hHss_eq, totalDegree_rename_of_injective (Fin.succ_injective 3), hHs3_deg]
  have hna01 : ¬ Associated H0 Hs := by
    rw [hH0_eq, hHs_eq1]; exact not_associated_shift_fin3 hh
  have hna12 : ¬ Associated Hs Hss := by
    rw [hHs_eq2, hHss_eq]; exact not_associated_shift_fin3 hHs3_deg
  have hna02 : ¬ Associated H0 Hss := by
    intro hass
    obtain ⟨u, hu, heq⟩ := associated_iff_exists_C_mul.mp hass
    have hpd0 := congrArg (pderiv (0 : Fin 4)) heq
    have hpd1 := congrArg (pderiv (1 : Fin 4)) heq
    simp only [Hss, H0, map_add, Derivation.leibniz, pderiv_C, pderiv_X,
      smul_eq_mul] at hpd0 hpd1
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0),
      Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 0),
      Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 0),
      Pi.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1),
      Pi.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 1),
      Pi.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 1),
      mul_zero, mul_one, add_zero, zero_add] at hpd0 hpd1
    have hh1 : h1 = 0 := (mul_eq_zero.mp (C_eq_zero.mp (by rw [map_mul, ← hpd0]))).resolve_left hu
    have hh2 : h2 = 0 := (mul_eq_zero.mp (C_eq_zero.mp (by rw [map_mul, ← hpd1]))).resolve_left hu
    have hconst : H = C h0 := by simp [H, hh1, hh2]
    rw [hconst, totalDegree_C] at hh; exact zero_ne_one hh
  exact ⟨hH0_deg, hHs_deg, hHss_deg, hna01, hna12, hna02⟩

private theorem false_of_cross_C_Bs
    {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P))
    (hcRev : Consistent5 (polyFn (complementPoly P)))
    (hα : layerAlpha P = 0)
    (hβ : (layerBeta P).totalDegree = 1) (hγ : (layerGamma P).totalDegree = 1)
    (hβγ : ¬ Associated (layerBeta P) (layerGamma P))
    (hCBs : Associated (rename Fin.castSucc (layerGamma P)) (rename Fin.succ (layerBeta P))) :
    False := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  set β := layerBeta P
  set γ := layerGamma P
  obtain ⟨lam_inv, hlam_inv, hCBs_eq⟩ := associated_iff_exists_C_mul.mp hCBs.symm
  -- `rename Fin.castSucc γ = C lam * rename Fin.succ β`
  set lam := lam_inv
  have hlam : lam ≠ 0 := hlam_inv
  set h0 := β.coeff 0
  set h1 := β.coeff (Finsupp.single 0 1)
  set h2 := β.coeff (Finsupp.single 1 1)
  have hb3 : β.coeff (Finsupp.single 2 1) = 0 := by
    have hd3 := congrArg (pderiv (3 : Fin 4)) hCBs_eq
    rw [pderiv_3_rename_castSucc, pderiv_C_mul, pderiv_3_rename_succ_affine (le_of_eq hβ),
      ← map_mul] at hd3
    exact (mul_eq_zero.mp (C_eq_zero.mp hd3.symm)).resolve_left hlam
  have hβ_exp : β = C h0 + C h1 * X 0 + C h2 * X 1 := by
    conv_lhs => rw [eq_affine_of_totalDegree_le_one (le_of_eq hβ), Fin.sum_univ_three]
    simp [h0, h1, h2, hb3]; ring
  have hγ_exp : γ = C lam * (C h0 + C h1 * X 1 + C h2 * X 2) := by
    apply rename_injective (Fin.castSucc : Fin 3 → Fin 4) (Fin.castSucc_injective 3)
    rw [hCBs_eq, hβ_exp]
    simp
  have hγ_c0 : γ.coeff (Finsupp.single 0 1) = 0 := by
    apply C_injective (σ := Fin 3) (R := K)
    rw [← pderiv_eq_C_of_totalDegree_le_one (le_of_eq hγ), hγ_exp]
    simp [Derivation.leibniz, pderiv_X]
  have hγ_c2 : γ.coeff (Finsupp.single 2 1) = lam * h2 := by
    apply C_injective (σ := Fin 3) (R := K)
    rw [← pderiv_eq_C_of_totalDegree_le_one (le_of_eq hγ), hγ_exp]
    simp [Derivation.leibniz, pderiv_X]
  set H0 : R4 K := C h0 + C h1 * X 0 + C h2 * X 1
  set Hs : R4 K := C h0 + C h1 * X 1 + C h2 * X 2
  set Hss : R4 K := C h0 + C h1 * X 2 + C h2 * X 3
  have hh_deg : (C h0 + C h1 * X 0 + C h2 * X 1 : MvPolynomial (Fin 3) K).totalDegree = 1 :=
    hβ_exp ▸ hβ
  obtain ⟨hH0_deg, hHs_deg, hHss_deg, hna01, hna12, hna02⟩ := triple_shift_nonassoc hh_deg
  have hH0_0 := ne_zero_of_totalDegree_eq_one hH0_deg
  have hHs_0 := ne_zero_of_totalDegree_eq_one hHs_deg
  have hHss_0 := ne_zero_of_totalDegree_eq_one hHss_deg
  have hB0_eq : rename Fin.castSucc β = H0 := by rw [hβ_exp]; simp [H0]
  have hBs_eq : rename Fin.succ β = Hs := by rw [hβ_exp]; simp [Hs]
  have hC0_eq : rename Fin.castSucc γ = C lam * Hs := by rw [hγ_exp]; simp [Hs]
  have hCs_eq : rename Fin.succ γ = C lam * Hss := by rw [hγ_exp]; simp [Hss]
  have hΔ_eq : layerDisc P = -(β * γ) := by simp [layerDisc, hα, β, γ]
  have hΔ_ne : layerDisc P ≠ 0 := by
    rw [hΔ_eq]
    exact neg_ne_zero.mpr (mul_ne_zero (ne_zero_of_totalDegree_eq_one hβ)
      (ne_zero_of_totalDegree_eq_one hγ))
  have hD_eq : centreD P = H0 := by simp [centreD, hα, β, hB0_eq]
  have hE_eq : centreE P = C lam * Hss := by simp [centreE, hα, γ, hCs_eq]
  have hΔ0_eq : centreDelta0 P = -(C lam * (H0 * Hs)) := by
    simp [centreDelta0, hΔ_eq, hB0_eq, hC0_eq]; ring
  have hΔ1_eq : centreDelta1 P = -(C lam * (Hs * Hss)) := by
    simp [centreDelta1, hΔ_eq, hBs_eq, hCs_eq]; ring
  have hndD : ¬ centreD P ∣ centrePsiNum P := not_centreD_dvd_centrePsiNum hα hβ hγ hβγ
  have hndE : ¬ centreE P ∣ centrePhiNum P := not_centreE_dvd_centrePhiNum hα hβ hγ hβγ
  -- Shift images of `H0, Hs, Hss`
  set UHss : R4 K := C lam * Hss * (C h0 + C h1 * X 3) + C h2 * centrePhiNum P
  have hsH0 : shiftPolyHom P H0 = toFF4 Hs := by
    rw [← hB0_eq, shiftPolyHom_rename_castSucc_eq, hBs_eq]
  have hsHs : shiftPolyHom P Hs = toFF4 Hss := by
    have hHs_r : Hs = rename Fin.castSucc (C h0 + C h1 * X 1 + C h2 * X 2) := by simp [Hs]
    rw [hHs_r, shiftPolyHom_rename_castSucc_eq]; simp [Hss]
  have hE_ff : toFF4 (C lam * Hss) ≠ 0 := (toFF4_ne_zero_iff _).mpr (mul_ne_zero (by simp [hlam]) hHss_0)
  have hsHss : shiftPolyHom P Hss = toFF4 UHss / toFF4 (C lam * Hss) := by
    dsimp only [UHss]
    conv_lhs => dsimp only [Hss]
    simp only [map_add, map_mul, shiftPolyHom, coe_eval₂Hom, eval₂_C, eval₂_X, centrePhi,
      constFF4, RingHom.comp_apply, hE_eq]
    have hv2 : (![toFF4 (X 1), toFF4 (X 2), toFF4 (X 3),
        toFF4 (centrePhiNum P) / (toFF4 (C lam) * toFF4 Hss)] : Fin 4 → FF4 K) 2 = toFF4 (X 3) := rfl
    have hv3 : (![toFF4 (X 1), toFF4 (X 2), toFF4 (X 3),
        toFF4 (centrePhiNum P) / (toFF4 (C lam) * toFF4 Hss)] : Fin 4 → FF4 K) 3 =
        toFF4 (centrePhiNum P) / (toFF4 (C lam) * toFF4 Hss) := rfl
    rw [hv2, hv3]
    have hlam_ff : toFF4 (C lam) ≠ 0 := (toFF4_ne_zero_iff _).mpr (by simp [hlam])
    have hHss_ff : toFF4 Hss ≠ 0 := (toFF4_ne_zero_iff _).mpr hHss_0
    field_simp [hlam_ff, hHss_ff]
  -- Factor every singleton numerator into one of the 4 types: H0*Hs, H0*Hss, Hs*Hs, Hs*Hss
  have hfact (i : Fin 4) : ∃ c : K, c ≠ 0 ∧
      (numN P (layerGrad P (single4V i)) = C c * (H0 * Hs) ∨
       numN P (layerGrad P (single4V i)) = C c * (H0 * Hss) ∨
       numN P (layerGrad P (single4V i)) = C c * (Hs * Hs) ∨
       numN P (layerGrad P (single4V i)) = C c * (Hs * Hss)) := by
    have hcomp := numN_complementary hQ hc hΔ_ne i
    rw [hΔ0_eq, hΔ1_eq] at hcomp
    have hN_ne := numN_ne_zero hQ hc hΔ_ne (single4V i)
    have hN'_ne := numN'_ne_zero hQ hc hΔ_ne (lagW3 i)
    have hN_le := totalDegree_numN_le hQ (totalDegree_layerGrad_le hQ (single4V i))
    have hN'_le := totalDegree_numN'_le hQ (totalDegree_layerGrad_le hQ (lagW3 i))
    have hcomp' : numN P (layerGrad P (single4V i)) *
        (C (lam ^ 2)⁻¹ * numN' P (layerGrad P (lagW3 i))) = H0 * Hs * Hs * Hss := by
      have hlam2 : C (lam ^ 2)⁻¹ * (C lam * C lam) = (1 : R4 K) := by
        rw [← map_mul, ← map_mul, ← sq, inv_mul_cancel₀ (pow_ne_zero 2 hlam), map_one]
      linear_combination C (lam ^ 2)⁻¹ * hcomp + (H0 * Hs * Hs * Hss) * hlam2
    have hdeg_sum : (numN P (layerGrad P (single4V i))).totalDegree +
        (C (lam ^ 2)⁻¹ * numN' P (layerGrad P (lagW3 i))).totalDegree = 4 := by
      rw [← totalDegree_mul_eq hN_ne (mul_ne_zero (by simp [hlam]) hN'_ne), hcomp',
        totalDegree_mul_eq (mul_ne_zero (mul_ne_zero hH0_0 hHs_0) hHs_0) hHss_0,
        totalDegree_mul_eq (mul_ne_zero hH0_0 hHs_0) hHs_0,
        totalDegree_mul_eq hH0_0 hHs_0, hH0_deg, hHs_deg, hHss_deg]
    have hN'_deg_le : (C (lam ^ 2)⁻¹ * numN' P (layerGrad P (lagW3 i))).totalDegree ≤ 2 :=
      (totalDegree_C_mul_le _ _).trans hN'_le
    have hN_deg : (numN P (layerGrad P (single4V i))).totalDegree = 2 := by omega
    obtain ⟨c, hc0, hcases⟩ := dvd_prod_four_deg_one hH0_deg hHs_deg hHs_deg hHss_deg hN_deg
      ⟨C (lam ^ 2)⁻¹ * numN' P (layerGrad P (lagW3 i)), hcomp'.symm⟩
    refine ⟨c, hc0, ?_⟩
    rcases hcases with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inr h))
  -- Exclude all 4 non-trivial quotients
  have hno_01 : ¬ (shiftPolyHom P H0 * toFF4 Hs = shiftPolyHom P Hs * toFF4 H0) := by
    intro h; rw [hsH0, hsHs, ← map_mul, ← map_mul] at h
    have heq := toFF4_injective h
    exact not_dvd_mul_of_deg_one hH0_deg
      (not_dvd_of_not_associated_deg_one hH0_deg hHs_deg hna01)
      (not_dvd_of_not_associated_deg_one hH0_deg hHs_deg hna01) ⟨Hss, by linear_combination heq⟩
  have hno_02 : ¬ (shiftPolyHom P H0 * toFF4 Hss = shiftPolyHom P Hss * toFF4 H0) := by
    intro h; rw [hsH0, hsHss] at h; field_simp [hE_ff] at h
    have heq : C lam * Hss * Hs * Hss = UHss * H0 :=
      toFF4_injective (by simp only [map_mul] at h ⊢; linear_combination h)
    have hd : H0 ∣ C lam * (Hs * (Hss * Hss)) := ⟨UHss, by linear_combination heq⟩
    exact not_dvd_mul_of_deg_one hH0_deg
      (not_dvd_of_not_associated_deg_one hH0_deg hHs_deg hna01)
      (not_dvd_mul_of_deg_one hH0_deg
        (not_dvd_of_not_associated_deg_one hH0_deg hHss_deg hna02)
        (not_dvd_of_not_associated_deg_one hH0_deg hHss_deg hna02))
      ((not_dvd_C_mul_iff hlam).mp hd)
  have hno_12 : ¬ (shiftPolyHom P Hs * toFF4 Hss = shiftPolyHom P Hss * toFF4 Hs) := by
    intro h; rw [hsHs, hsHss] at h; field_simp [hE_ff] at h
    have heq : C lam * Hss * Hss * Hss = UHss * Hs :=
      toFF4_injective (by simp only [map_mul] at h ⊢; linear_combination h)
    have hd : Hs ∣ C lam * (Hss * (Hss * Hss)) := ⟨UHss, by linear_combination heq⟩
    exact not_dvd_mul_of_deg_one hHs_deg
      (not_dvd_of_not_associated_deg_one hHs_deg hHss_deg hna12)
      (not_dvd_mul_of_deg_one hHs_deg
        (not_dvd_of_not_associated_deg_one hHs_deg hHss_deg hna12)
        (not_dvd_of_not_associated_deg_one hHs_deg hHss_deg hna12))
      ((not_dvd_C_mul_iff hlam).mp hd)
  have hno_disj : ¬ (shiftPolyHom P (H0 * Hss) * toFF4 (Hs * Hs) =
      shiftPolyHom P (Hs * Hs) * toFF4 (H0 * Hss)) := by
    intro h; simp only [map_mul, hsH0, hsHs, hsHss] at h
    have hlam_ff : toFF4 (C lam) ≠ 0 := (toFF4_ne_zero_iff _).mpr (by simp [hlam])
    have hHss_ff : toFF4 Hss ≠ 0 := (toFF4_ne_zero_iff _).mpr hHss_0
    field_simp [hlam_ff, hHss_ff] at h
    have heq : Hs * UHss * Hs * Hs = C lam * Hss * Hss * Hss * H0 * Hss :=
      toFF4_injective (by simp only [map_mul]; linear_combination h)
    have hd : Hs ∣ C lam * (H0 * (Hss * (Hss * (Hss * Hss)))) :=
      ⟨UHss * Hs * Hs, by linear_combination -heq⟩
    have h12 := not_dvd_of_not_associated_deg_one hHs_deg hHss_deg hna12
    exact not_dvd_mul_of_deg_one hHs_deg
      (not_dvd_of_not_associated_deg_one hHs_deg hH0_deg (fun h ↦ hna01 h.symm))
      (not_dvd_mul_of_deg_one hHs_deg h12 (not_dvd_mul_of_deg_one hHs_deg h12
        (not_dvd_mul_of_deg_one hHs_deg h12 h12)))
      ((not_dvd_C_mul_iff hlam).mp hd)
  have hcancel_shift (A X Y : R4 K) (hA0 : A ≠ 0)
      (h : shiftPolyHom P (A * X) * toFF4 (A * Y) = shiftPolyHom P (A * Y) * toFF4 (A * X)) :
      shiftPolyHom P X * toFF4 Y = shiftPolyHom P Y * toFF4 X := by
    have hsA : shiftPolyHom P A ≠ 0 := fun h0 ↦ hA0 (shiftPolyHom_injective hΔ_ne (by rw [h0, map_zero]))
    have htA : toFF4 A ≠ 0 := (toFF4_ne_zero_iff _).mpr hA0
    simp only [map_mul] at h
    exact mul_left_cancel₀ (mul_ne_zero hsA htA) (by linear_combination h)
  have hcancel_shift_r (A X Y : R4 K) (hA0 : A ≠ 0)
      (h : shiftPolyHom P (X * A) * toFF4 (Y * A) = shiftPolyHom P (Y * A) * toFF4 (X * A)) :
      shiftPolyHom P X * toFF4 Y = shiftPolyHom P Y * toFF4 X := by
    rw [mul_comm X A, mul_comm Y A] at h; exact hcancel_shift A X Y hA0 h
  have hcancel_shift_lr (A X Y : R4 K) (hA0 : A ≠ 0)
      (h : shiftPolyHom P (A * X) * toFF4 (Y * A) = shiftPolyHom P (Y * A) * toFF4 (A * X)) :
      shiftPolyHom P X * toFF4 Y = shiftPolyHom P Y * toFF4 X := by
    rw [mul_comm Y A] at h; exact hcancel_shift A X Y hA0 h
  have hsame_type (Q : R4 K) (hQ_mem : Q = H0 * Hs ∨ Q = H0 * Hss ∨ Q = Hs * Hs ∨ Q = Hs * Hss)
      (c0_val : K) (hc0_ne : c0_val ≠ 0) (h0 : numN P (layerGrad P (single4V 0)) = C c0_val * Q) :
      ∃ c : Fin 4 → K, (∀ i, c i ≠ 0) ∧ ∀ i, numN P (layerGrad P (single4V i)) = C (c i) * Q := by
    have hex (i : Fin 4) : ∃ ci : K, ci ≠ 0 ∧ numN P (layerGrad P (single4V i)) = C ci * Q := by
      obtain ⟨ci, hci, hcases⟩ := hfact i
      have hcontra (Q' : R4 K) (hQ' : numN P (layerGrad P (single4V i)) = C ci * Q') :
          shiftPolyHom P Q * toFF4 Q' = shiftPolyHom P Q' * toFF4 Q :=
        shift_ratio_eq_of_singletons hQ hc hΔ_ne hc0_ne hci h0 hQ'
      rcases hQ_mem with rfl | rfl | rfl | rfl
      · rcases hcases with hi | hi | hi | hi
        · exact ⟨ci, hci, hi⟩
        · exact False.elim (hno_12 (hcancel_shift H0 Hs Hss hH0_0 (hcontra _ hi)))
        · exact False.elim (hno_01 (hcancel_shift_r Hs H0 Hs hHs_0 (hcontra _ hi)))
        · exact False.elim (hno_02 (hcancel_shift_lr Hs H0 Hss hHs_0 (by rw [mul_comm Hs H0, mul_comm Hss Hs]; exact hcontra _ hi)))
      · rcases hcases with hi | hi | hi | hi
        · exact False.elim (hno_12 (hcancel_shift H0 Hs Hss hH0_0 (hcontra _ hi).symm))
        · exact ⟨ci, hci, hi⟩
        · exact False.elim (hno_disj (hcontra _ hi))
        · exact False.elim (hno_01 (hcancel_shift_r Hss H0 Hs hHss_0 (hcontra _ hi)))
      · rcases hcases with hi | hi | hi | hi
        · exact False.elim (hno_01 (hcancel_shift_r Hs H0 Hs hHs_0 (hcontra _ hi).symm))
        · exact False.elim (hno_disj (hcontra _ hi).symm)
        · exact ⟨ci, hci, hi⟩
        · exact False.elim (hno_12 (hcancel_shift Hs Hs Hss hHs_0 (hcontra _ hi)))
      · rcases hcases with hi | hi | hi | hi
        · exact False.elim (hno_02 (hcancel_shift_lr Hs H0 Hss hHs_0 (by rw [mul_comm Hs H0, mul_comm Hss Hs]; exact (hcontra _ hi).symm)))
        · exact False.elim (hno_01 (hcancel_shift_r Hss H0 Hs hHss_0 (hcontra _ hi).symm))
        · exact False.elim (hno_12 (hcancel_shift Hs Hs Hss hHs_0 (hcontra _ hi).symm))
        · exact ⟨ci, hci, hi⟩
    exact ⟨fun i ↦ (hex i).choose, fun i ↦ (hex i).choose_spec.1, fun i ↦ (hex i).choose_spec.2⟩
  -- Rule out each of the 4 common types
  obtain ⟨c0_v, hc0_ne, h0_cases⟩ := hfact 0
  rcases h0_cases with htype0 | htype0 | htype0 | htype0
  · -- Q = H0 * Hs
    obtain ⟨c, hc_ne, hN⟩ := hsame_type (H0 * Hs) (Or.inl rfl) c0_v hc0_ne htype0
    have hG (i : Fin 4) : layerGrad P (single4V i) = C (c i) * rename upToFin5 β := by
      apply numN_inj_affine hΔ_ne hndD (totalDegree_layerGrad_le hQ _)
        ((totalDegree_C_mul_le _ _).trans ((totalDegree_rename_le _ _).trans (le_of_eq hβ)))
      rw [hN i, numN_C_mul_arg, numN_rename_upToFin5, hD_eq, hBs_eq]
    have hh1 : h1 = 0 := by
      have hsum := sum_pCoeff_eq_beta0 hQ
      have hp0 (i : Fin 4) : pCoeff P i = 0 := by
        apply C_injective (σ := Fin 5) (R := K)
        rw [← pderiv_0_layerGrad_single4V hQ i, hG i, pderiv_C_mul,
          pderiv_rename_of_notMem_range upToFin5 β (fun k ↦ by fin_cases k <;> decide),
          mul_zero, map_zero]
      simp only [hp0, Finset.sum_const_zero] at hsum
      exact hsum.symm
    have hN'_i (i : Fin 4) : numN' P (layerGrad P (lagW3 i)) = C (lam ^ 2 * (c i)⁻¹) * (Hs * Hss) := by
      have h := numN_complementary hQ hc hΔ_ne i
      rw [hN i, hΔ0_eq, hΔ1_eq] at h
      have h1 : C (c i) * numN' P (layerGrad P (lagW3 i)) = C (lam ^ 2) * (Hs * Hss) :=
        mul_left_cancel₀ (mul_ne_zero hH0_0 hHs_0) (by rw [sq, map_mul]; linear_combination h)
      have h2 := congrArg (C (c i)⁻¹ * ·) h1
      simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hc_ne i), map_one, one_mul] at h2
      rw [h2, mul_comm (c i)⁻¹ (lam ^ 2), mul_assoc]
    have hr0 (i : Fin 4) : rCoeff P i = 0 := by
      have hd : centreE P ∣ numN' P (layerGrad P (lagW3 i)) := by
        rw [hE_eq, hN'_i i]
        exact ⟨C (lam * (c i)⁻¹) * Hs, by rw [sq]; simp only [map_mul]; ring⟩
      have hcoeff := (centreE_dvd_numN'_iff hndE _).mp hd
      apply C_injective (σ := Fin 5) (R := K)
      rw [← pderiv_4_layerGrad_lagW3 hQ i,
        pderiv_eq_C_of_totalDegree_le_one (totalDegree_layerGrad_le hQ (lagW3 i)), hcoeff]
    have hh2 : h2 = 0 := by
      have hsum := sum_rCoeff_eq_gamma2 hQ
      simp only [hr0, Finset.sum_const_zero] at hsum
      rw [show (layerGamma P).coeff (Finsupp.single 2 1) = lam * h2 from hγ_c2] at hsum
      exact (mul_eq_zero.mp hsum.symm).resolve_left hlam
    have hconst : β = C h0 := by rw [hβ_exp, hh1, hh2]; simp
    rw [hconst, totalDegree_C] at hβ; exact zero_ne_one hβ
  · -- Q = H0 * Hss
    obtain ⟨c, hc_ne, hN⟩ := hsame_type (H0 * Hss) (Or.inr (Or.inl rfl)) c0_v hc0_ne htype0
    set Hss5 : MvPolynomial (Fin 5) K := C h0 + C h1 * X 3 + C h2 * X 4
    have hHss5_deg : Hss5.totalDegree ≤ 1 := by
      refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le (by simp) ?_)) ?_)
      · exact (totalDegree_C_mul_le _ _).trans (by simp)
      · exact (totalDegree_C_mul_le _ _).trans (by simp)
    have hnumN_Hss5 : numN P Hss5 = H0 * Hss := by
      rw [numN, hD_eq]
      have h0c : Hss5.coeff (Finsupp.single 0 1) = 0 := by
        have hs0 : (0 : Fin 5 →₀ ℕ) ≠ Finsupp.single 0 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
        have hs3 : (Finsupp.single (3 : Fin 5) 1 : Fin 5 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h ↦ by
          have := congrArg (fun f : Fin 5 →₀ ℕ ↦ f 0) h; simp at this
        have hs4 : (Finsupp.single (4 : Fin 5) 1 : Fin 5 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h ↦ by
          have := congrArg (fun f : Fin 5 →₀ ℕ ↦ f 0) h; simp at this
        simp [Hss5, coeff_C, coeff_C_mul, coeff_X, hs0, hs3, hs4]
      rw [h0c, map_zero, zero_mul, add_zero]; simp [Hss5, Hss]
    have hG (i : Fin 4) : layerGrad P (single4V i) = C (c i) * Hss5 := by
      apply numN_inj_affine hΔ_ne hndD (totalDegree_layerGrad_le hQ _)
        ((totalDegree_C_mul_le _ _).trans hHss5_deg)
      rw [hN i, numN_C_mul_arg, hnumN_Hss5]
    have hh1 : h1 = 0 := by
      have hsum := sum_pCoeff_eq_beta0 hQ
      have hp0 (i : Fin 4) : pCoeff P i = 0 := by
        apply C_injective (σ := Fin 5) (R := K)
        rw [← pderiv_0_layerGrad_single4V hQ i, hG i, pderiv_C_mul]
        simp [Hss5, Derivation.leibniz, pderiv_X]
      simp only [hp0, Finset.sum_const_zero] at hsum
      exact hsum.symm
    have hcomp0 : numN' P (layerGrad P (lagW3 0)) = C (lam ^ 2 * (c 0)⁻¹) * (Hs * Hs) := by
      have h := numN_complementary hQ hc hΔ_ne 0
      rw [hN 0, hΔ0_eq, hΔ1_eq] at h
      have h1 : C (c 0) * numN' P (layerGrad P (lagW3 0)) = C (lam ^ 2) * (Hs * Hs) :=
        mul_left_cancel₀ (mul_ne_zero hH0_0 hHss_0) (by rw [sq, map_mul]; linear_combination h)
      have h2 := congrArg (C (c 0)⁻¹ * ·) h1
      simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hc_ne 0), map_one, one_mul] at h2
      rw [h2, mul_comm (c 0)⁻¹ (lam ^ 2), mul_assoc]
    have hnotE : ¬ centreE P ∣ numN' P (layerGrad P (lagW3 0)) := by
      rw [hE_eq, hcomp0]
      intro ⟨Q, hQ'⟩
      have hd : Hss ∣ C (lam ^ 2 * (c 0)⁻¹) * (Hs * Hs) :=
        ⟨C lam * Q, by linear_combination hQ'⟩
      exact not_dvd_mul_of_deg_one hHss_deg
        (not_dvd_of_not_associated_deg_one hHss_deg hHs_deg (fun h ↦ hna12 h.symm))
        (not_dvd_of_not_associated_deg_one hHss_deg hHs_deg (fun h ↦ hna12 h.symm))
        ((not_dvd_C_mul_iff (mul_ne_zero (pow_ne_zero 2 hlam) (inv_ne_zero (hc_ne 0)))).mp hd)
    obtain ⟨hc_eq, _, _⟩ := all_c_eq_of_not_dvd_E hQ hc hΔ_ne hndD hndE hc_ne hN hnotE
    have hF1 : pderiv 1 (layerPoly P) = C (4 * c 0) * Hss5 := by
      rw [pderiv_layerPoly_weight1]
      simp only [hG, hc_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, map_mul, map_ofNat]; ring
    have hh2 : h2 = 0 := by
      have h4 := pderiv_4_pderiv_mid_layerPoly hQ 0
      change pderiv 4 (pderiv 1 (layerPoly P)) = C (γ.coeff (Finsupp.single 0 1)) at h4
      rw [hγ_c0, hF1, pderiv_C_mul] at h4
      simp only [Hss5, map_add, Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul] at h4
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (3 : Fin 5) ≠ 4),
        mul_zero, mul_one, add_zero, zero_add, ← map_mul] at h4
      have h0' := C_injective _ _ h4
      exact (mul_eq_zero.mp h0').resolve_left (mul_ne_zero (by norm_num) (hc_ne 0))
    have hconst : β = C h0 := by rw [hβ_exp, hh1, hh2]; simp
    rw [hconst, totalDegree_C] at hβ; exact zero_ne_one hβ
  · -- Q = Hs * Hs
    have h3 : pderiv (3 : Fin 4) (numN P (layerGrad P (single4V 0))) = 0 := by
      rw [htype0, pderiv_C_mul, Derivation.leibniz, smul_eq_mul]
      have hpd : pderiv (3 : Fin 4) Hs = 0 := by simp [Hs, Derivation.leibniz, pderiv_X]
      simp [hpd]
    have hd := centreD_dvd_numN_of_pderiv_3_eq_zero hα hβ hγ hβγ (totalDegree_layerGrad_le hQ _) h3
    rw [hD_eq, htype0, not_dvd_C_mul_iff hc0_ne] at hd
    exact not_dvd_mul_of_deg_one hH0_deg
      (not_dvd_of_not_associated_deg_one hH0_deg hHs_deg hna01)
      (not_dvd_of_not_associated_deg_one hH0_deg hHs_deg hna01) hd
  · -- Q = Hs * Hss
    obtain ⟨c, hc_ne, hN⟩ := hsame_type (Hs * Hss) (Or.inr (Or.inr (Or.inr rfl))) c0_v hc0_ne htype0
    have hnotD : ¬ centreD P ∣ Hs * Hss := by
      rw [hD_eq]
      exact not_dvd_mul_of_deg_one hH0_deg
        (not_dvd_of_not_associated_deg_one hH0_deg hHs_deg hna01)
        (not_dvd_of_not_associated_deg_one hH0_deg hHss_deg hna02)
    obtain ⟨hc_eq, hp0_ne, hp_eq⟩ := all_c_eq_of_not_dvd_D hQ hcRev hΔ_ne hndD hc_ne hN hnotD
    set cv := c 0
    have hcv : cv ≠ 0 := hc_ne 0
    have hh1_ne : h1 ≠ 0 := by
      have hsum := sum_pCoeff_eq_beta0 hQ
      simp only [hp_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat] at hsum
      rw [show h1 = β.coeff (Finsupp.single 0 1) from rfl, ← hsum]
      exact mul_ne_zero (by norm_num) hp0_ne
    have hNF1 : numN P (pderiv 1 (layerPoly P)) = C (4 * cv) * (Hs * Hss) := by
      rw [pderiv_layerPoly_weight1, numN_sum]
      simp only [hN, hc_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, map_mul, map_ofNat]; ring
    have hd3 := congrArg (pderiv (3 : Fin 4)) hNF1
    rw [pderiv_3_numN_alpha_zero hα (totalDegree_pderiv_layerPoly_le hQ 1),
      coeff_0_F1 hQ, coeff_4_F1 hQ, hγ_c0, hC0_eq] at hd3
    have hp3_Hs : pderiv (3 : Fin 4) Hs = 0 := by simp [Hs, Derivation.leibniz, pderiv_X]
    have hp3_Hss : pderiv (3 : Fin 4) Hss = C h2 := by
      simp [Hss, Derivation.leibniz, pderiv_X]
    simp only [map_zero, zero_mul, zero_sub, pderiv_C, Derivation.leibniz, smul_eq_mul,
      hp3_Hs, hp3_Hss, mul_zero, add_zero] at hd3
    have hrel1 : -(lam * h1) = 4 * cv * h2 := by
      have h := mul_left_cancel₀ hHs_0 (show Hs * C (-(lam * h1)) = Hs * C (4 * cv * h2) by
        simp only [map_neg, map_mul, map_ofNat] at hd3 ⊢; linear_combination hd3)
      exact C_injective _ _ h
    have hN'_i (i : Fin 4) : numN' P (layerGrad P (lagW3 i)) = C (lam ^ 2 * cv⁻¹) * (H0 * Hs) := by
      have h := numN_complementary hQ hc hΔ_ne i
      rw [hN i, hc_eq i, hΔ0_eq, hΔ1_eq] at h
      have h1 : C cv * numN' P (layerGrad P (lagW3 i)) = C (lam ^ 2) * (H0 * Hs) :=
        mul_left_cancel₀ (mul_ne_zero hHs_0 hHss_0) (by rw [sq, map_mul]; linear_combination h)
      have h2 := congrArg (C cv⁻¹ * ·) h1
      simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcv, map_one, one_mul] at h2
      rw [h2, mul_comm cv⁻¹ (lam ^ 2), mul_assoc]
    have hN'F3 : numN' P (pderiv 3 (layerPoly P)) = C (4 * lam ^ 2 * cv⁻¹) * (H0 * Hs) := by
      rw [pderiv_layerPoly_weight3, numN'_sum]
      simp only [hN'_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_ofNat, map_mul, map_ofNat]; ring
    have hd0 := congrArg (pderiv (0 : Fin 4)) hN'F3
    rw [pderiv_0_numN'_alpha_zero hα (totalDegree_pderiv_layerPoly_le hQ 3),
      coeff_0_F3 hQ, coeff_4_F3 hQ, hb3, hγ_c2, hBs_eq] at hd0
    have hp0_H0 : pderiv (0 : Fin 4) H0 = C h1 := by simp [H0, Derivation.leibniz, pderiv_X]
    have hp0_Hs : pderiv (0 : Fin 4) Hs = 0 := by simp [Hs, Derivation.leibniz, pderiv_X]
    simp only [map_zero, zero_mul, zero_sub, pderiv_C, Derivation.leibniz, smul_eq_mul,
      hp0_H0, hp0_Hs, mul_zero, add_zero, zero_add] at hd0
    have hrel2 : -(lam * h2) = 4 * lam ^ 2 * cv⁻¹ * h1 := by
      have h := mul_left_cancel₀ hHs_0 (show Hs * C (-(lam * h2)) = Hs * C (4 * lam ^ 2 * cv⁻¹ * h1) by
        simp only [map_neg, map_mul, map_pow, map_ofNat] at hd0 ⊢; linear_combination hd0)
      exact C_injective _ _ h
    have h15 : (15 : K) * lam ^ 2 * h1 = 0 := by
      have hmul : lam ^ 2 * h1 = 16 * lam ^ 2 * h1 := by
        calc lam ^ 2 * h1 = -lam * (-(lam * h1)) := by ring
        _ = -lam * (4 * cv * h2) := by rw [hrel1]
        _ = 4 * cv * (-(lam * h2)) := by ring
        _ = 4 * cv * (4 * lam ^ 2 * cv⁻¹ * h1) := by rw [hrel2]
        _ = 16 * lam ^ 2 * h1 := by field_simp [hcv]; ring
      linear_combination -hmul
    have hne : (15 : K) * lam ^ 2 * h1 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hlam)) hh1_ne
    exact hne h15

end CrossAssociation

/-! ## 5–7. Resonant association `B ~ C^σ` → `HasRegularPropGradPair P` -/

section ResonantAssociation

variable {K : Type*} [Field K]

/-- Over `CharZero K`, if `pderiv i p = 0`, then every monomial in `p.support` has `d i = 0`. -/
private theorem support_apply_eq_zero_of_pderiv_eq_zero [CharZero K] {σ : Type*}
    {p : MvPolynomial σ K} {i : σ} (h : pderiv i p = 0)
    {d : σ →₀ ℕ} (hd : d ∈ p.support) : d i = 0 := by
  by_contra hne
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
  let d' : σ →₀ ℕ := d - Finsupp.single i 1
  have hd_eq : d' + Finsupp.single i 1 = d := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [d', hk]
    · simp [d', hj]
  have hc := congrArg (fun q : MvPolynomial σ K ↦ q.coeff d') h
  rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, hd_eq] at hc
  have hcast : ((d' i : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d' i)
  exact mem_support_iff.mp hd ((mul_eq_zero.mp hc).resolve_right hcast)

/-- A degree-≤2 polynomial in `Fin 3` with `pderiv 0 = 0` and `pderiv 2 = 0` is a quadratic
polynomial in `X 1` alone. -/
private theorem eq_quad_X1_of_pderiv_0_2_eq_zero [CharZero K]
    {q : MvPolynomial (Fin 3) K} (hq : q.totalDegree ≤ 2)
    (h0 : pderiv 0 q = 0) (h2 : pderiv 2 q = 0) :
    ∃ t l d : K, q = C t * X 1 ^ 2 + C l * X 1 + C d := by
  classical
  refine ⟨q.coeff (Finsupp.single 1 2), q.coeff (Finsupp.single 1 1), q.coeff 0, ?_⟩
  ext m
  have hX1sq : (X 1 ^ 2 : MvPolynomial (Fin 3) K) = monomial (Finsupp.single 1 2) 1 := by
    rw [sq, X, monomial_mul_monomial, mul_one, ← Finsupp.single_add]
  have hs01 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 1 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
  have hs02 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 1 2 := (Finsupp.single_ne_zero.mpr (by decide)).symm
  have hs12 : (Finsupp.single (1 : Fin 3) 1 : Fin 3 →₀ ℕ) ≠ Finsupp.single 1 2 := fun h ↦ by
    have := congrArg (fun f : Fin 3 →₀ ℕ ↦ f 1) h; simp at this
  by_cases hm : m ∈ q.support
  · have hm0 : m 0 = 0 := support_apply_eq_zero_of_pderiv_eq_zero h0 hm
    have hm2 : m 2 = 0 := support_apply_eq_zero_of_pderiv_eq_zero h2 hm
    have hsum : m.sum (fun _ e ↦ e) ≤ 2 := (le_totalDegree hm).trans hq
    have hm1_le : m 1 ≤ 2 := by
      have hle : m 1 ≤ m.sum (fun _ e ↦ e) := by
        by_cases h1 : m 1 = 0
        · omega
        · exact Finset.single_le_sum (f := fun j ↦ m j) (fun _ _ ↦ Nat.zero_le _)
            (Finsupp.mem_support_iff.mpr h1)
      omega
    have hm_eq : m = Finsupp.single 1 (m 1) := by
      ext j; fin_cases j <;> simp [hm0, hm2]
    rcases (by omega : m 1 = 0 ∨ m 1 = 1 ∨ m 1 = 2) with h | h | h
    · have hm0' : m = 0 := by rw [hm_eq, h]; simp
      subst hm0'
      rw [hX1sq]
      simp [coeff_C, coeff_C_mul, coeff_X, coeff_monomial, hs01.symm, hs02.symm]
    · have hm1' : m = Finsupp.single 1 1 := by rw [hm_eq, h]
      subst hm1'
      rw [hX1sq]
      simp [coeff_C, coeff_C_mul, coeff_X, coeff_monomial, hs01, hs12.symm]
    · have hm2' : m = Finsupp.single 1 2 := by rw [hm_eq, h]
      subst hm2'
      rw [hX1sq]
      simp [coeff_C, coeff_C_mul, coeff_X, coeff_monomial, hs02, hs12]
  · have hqm : q.coeff m = 0 := notMem_support_iff.mp hm
    rw [hqm, hX1sq]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_monomial,
      coeff_X, coeff_C]
    have hne0 : (0 : Fin 3 →₀ ℕ) ≠ m ∨ q.coeff 0 = 0 := by
      by_cases h : 0 = m
      · right; rw [h, hqm]
      · left; exact h
    have hne1 : Finsupp.single (1 : Fin 3) 1 ≠ m ∨ q.coeff (Finsupp.single 1 1) = 0 := by
      by_cases h : Finsupp.single (1 : Fin 3) 1 = m
      · right; rw [h, hqm]
      · left; exact h
    have hne2 : Finsupp.single (1 : Fin 3) 2 ≠ m ∨ q.coeff (Finsupp.single 1 2) = 0 := by
      by_cases h : Finsupp.single (1 : Fin 3) 2 = m
      · right; rw [h, hqm]
      · left; exact h
    rcases hne0 with h0' | h0' <;> rcases hne1 with h1' | h1' <;> rcases hne2 with h2' | h2' <;>
      simp [h0', h1', h2']

private theorem isHomogeneous_sum_eq {σ : Type*} {p : MvPolynomial σ K} {d : ℕ}
    (hp : p.IsHomogeneous d) {m : σ →₀ ℕ} (hm : m ∈ p.support) :
    m.sum (fun _ e ↦ e) = d := by
  have h := hp (mem_support_iff.mp hm)
  simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using h

private theorem homogeneousComponent_self_of_isHomogeneous {σ : Type*} {p : MvPolynomial σ K}
    {d : ℕ} (hp : p.IsHomogeneous d) :
    homogeneousComponent d p = p := by
  classical
  ext m
  rw [coeff_homogeneousComponent]
  by_cases hm : m ∈ p.support
  · change (if m.sum (fun _ e ↦ e) = d then p.coeff m else 0) = p.coeff m
    rw [ite_eq_left (isHomogeneous_sum_eq hp hm)]
  · rw [notMem_support_iff.mp hm]; split_ifs <;> rfl

private theorem exists_single_add_single_of_sum_eq_two {σ : Type*}
    {m : σ →₀ ℕ} (hm_deg : m.sum (fun _ e ↦ e) = 2) :
    ∃ i j : σ, m = Finsupp.single i 1 + Finsupp.single j 1 := by
  classical
  have hne : m ≠ 0 := fun h0 ↦ by rw [h0] at hm_deg; simp at hm_deg
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hne
  have hi_pos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
  let m' := m - Finsupp.single i 1
  have hm'_add : m' + Finsupp.single i 1 = m := by
    ext k; by_cases hk : k = i
    · subst hk; simp [m']; omega
    · simp [m', hk]
  have hm'_deg : m'.sum (fun _ e ↦ e) = 1 := by
    have h := congrArg (fun f : σ →₀ ℕ ↦ f.sum fun _ e ↦ e) hm'_add
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, hm_deg] at h; omega
  have hm'_ne : m' ≠ 0 := fun h0 ↦ by rw [h0] at hm'_deg; simp at hm'_deg
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hm'_ne
  have hj_pos : 0 < m' j := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj)
  have hj_le : m' j ≤ m'.sum (fun _ e ↦ e) :=
    Finset.single_le_sum (f := fun k ↦ m' k) (fun _ _ ↦ Nat.zero_le _) hj
  have hm'_eq : m' = Finsupp.single j 1 := by
    ext k
    by_cases hkj : k = j
    · subst hkj; simp; omega
    · simp only [Finsupp.single_eq_of_ne hkj]
      by_contra hk0
      have hpair : m' j + m' k ≤ m'.sum (fun _ e ↦ e) :=
        Finset.add_le_sum (s := m'.support) (f := fun x ↦ m' x)
          (fun _ _ ↦ Nat.zero_le _) hj (Finsupp.mem_support_iff.mpr hk0) (Ne.symm hkj)
      have hk_pos : 0 < m' k := Nat.pos_of_ne_zero hk0
      omega
  exact ⟨i, j, by rw [← hm'_add, hm'_eq, add_comm]⟩

private theorem monomial_single_add_single {σ : Type*} (i j : σ) (a : K) :
    (monomial (Finsupp.single i 1 + Finsupp.single j 1) a : MvPolynomial σ K) =
      C a * X i * X j := by
  rw [X, X, mul_assoc, monomial_mul_monomial, mul_one, C_mul_monomial, mul_one]

private theorem eval_smul_of_isHomogeneous {σ : Type*} {p : MvPolynomial σ K} {d : ℕ}
    (hp : p.IsHomogeneous d) (s : K) (z : σ → K) :
    eval (s • z) p = s ^ d * eval z p := by
  classical
  rw [p.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_deg : m.sum (fun _ e ↦ e) = d := isHomogeneous_sum_eq hp hm
  simp only [eval_monomial, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [Finsupp.prod_mul, Finsupp.prod, Finset.prod_pow_eq_pow_sum]
  have hsum : ∑ i ∈ m.support, m i = d := hm_deg
  rw [hsum]; ring

/-- Pullback of a homogeneous polynomial by a linear substitution is homogeneous of the same degree. -/
private theorem isHomogeneous_eval₂_linear {σ τ : Type*} {f : σ → MvPolynomial τ K}
    (hf : ∀ i, (f i).IsHomogeneous 1) {p : MvPolynomial σ K} {d : ℕ}
    (hp : p.IsHomogeneous d) : (eval₂ C f p).IsHomogeneous d := by
  classical
  rw [p.as_sum, eval₂_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  have hdeg : m.sum (fun _ e ↦ e) = d := isHomogeneous_sum_eq hp hm
  rw [eval₂_monomial]
  have hC : (C (p.coeff m) : MvPolynomial τ K).IsHomogeneous 0 := isHomogeneous_C _ _
  have hprod : (m.prod fun i e ↦ f i ^ e).IsHomogeneous d := by
    rw [← hdeg, Finsupp.prod, Finsupp.sum]
    refine Finset.induction_on m.support ?_ ?_
    · simp [isHomogeneous_one]
    · intro a s ha ih
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hpow : (f a ^ m a).IsHomogeneous (m a) := by
        simpa using (hf a).pow (m a)
      exact hpow.mul ih
  simpa using hC.mul hprod

/-- If `Λ` is affine with linear part `Λ_lin`, then `pullA := eval₂ C ![X 1, X 2, X 3, X 4, Λ]`
and `pullA0 := eval₂ C ![X 1, X 2, X 3, X 4, Λ_lin]` satisfy
`homogeneousComponent 1 (pullA p) = pullA0 (homogeneousComponent 1 p)` for `deg p ≤ 1` and
`homogeneousComponent 2 (pullA p) = pullA0 (homogeneousComponent 2 p)` for `deg p ≤ 2`. -/
private theorem pullA_homog_parts {Λ Λ_lin : MvPolynomial (Fin 5) K} {Λ_c : K}
    (hΛ : Λ = C Λ_c + Λ_lin) (hlin : Λ_lin.IsHomogeneous 1) :
    let pullA : MvPolynomial (Fin 5) K →+* MvPolynomial (Fin 5) K :=
      eval₂Hom C ![X 1, X 2, X 3, X 4, Λ]
    let pullA0 : MvPolynomial (Fin 5) K →+* MvPolynomial (Fin 5) K :=
      eval₂Hom C ![X 1, X 2, X 3, X 4, Λ_lin]
    (∀ p, p.totalDegree ≤ 1 → (pullA p).totalDegree ≤ 1) ∧
    (∀ p, p.totalDegree ≤ 1 →
      homogeneousComponent 1 (pullA p) = pullA0 (homogeneousComponent 1 p)) ∧
    (∀ p, p.totalDegree ≤ 2 →
      homogeneousComponent 2 (pullA p) = pullA0 (homogeneousComponent 2 p)) := by
  intro pullA pullA0
  have hlin_vec (i : Fin 5) :
      ((![X 1, X 2, X 3, X 4, Λ_lin] : Fin 5 → MvPolynomial (Fin 5) K) i).IsHomogeneous 1 := by
    fin_cases i
    · exact isHomogeneous_X K 1
    · exact isHomogeneous_X K 2
    · exact isHomogeneous_X K 3
    · exact isHomogeneous_X K 4
    · exact hlin
  have hΛ_deg : Λ.totalDegree ≤ 1 := by
    rw [hΛ]; exact (totalDegree_add _ _).trans (max_le (by simp) hlin.totalDegree_le)
  have hvec_deg (i : Fin 5) :
      ((![X 1, X 2, X 3, X 4, Λ] : Fin 5 → MvPolynomial (Fin 5) K) i).totalDegree ≤ 1 := by
    fin_cases i <;> simp [hΛ_deg]
  have hdeg1 : ∀ p, p.totalDegree ≤ 1 → (pullA p).totalDegree ≤ 1 := by
    intro p hp
    conv_lhs => rw [eq_affine_of_totalDegree_le_one hp]
    simp only [pullA, coe_eval₂Hom, eval₂_add, eval₂_C, eval₂_sum, eval₂_mul, eval₂_X]
    refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
    exact (totalDegree_C_mul_le _ _).trans (hvec_deg i)
  have hpull_X (i : Fin 5) :
      ∃ c : K, pullA (X i) = C c + pullA0 (X i) := by
    fin_cases i
    · exact ⟨0, by simp [pullA, pullA0]⟩
    · exact ⟨0, by simp [pullA, pullA0]⟩
    · exact ⟨0, by simp [pullA, pullA0]⟩
    · exact ⟨0, by simp [pullA, pullA0]⟩
    · exact ⟨Λ_c, by simp [pullA, pullA0, hΛ]⟩
  have hhc1 : ∀ p, p.totalDegree ≤ 1 →
      homogeneousComponent 1 (pullA p) = pullA0 (homogeneousComponent 1 p) := by
    intro p hp
    conv_lhs => rw [eq_affine_of_totalDegree_le_one hp]
    conv_rhs => rw [eq_affine_of_totalDegree_le_one hp]
    simp only [map_add, map_sum, map_mul, pullA, pullA0, coe_eval₂Hom, eval₂_C]
    have hC0 (a : K) : homogeneousComponent 1 (C a : MvPolynomial (Fin 5) K) = 0 :=
      homogeneousComponent_eq_zero 1 (C a) (by simp)
    simp only [hC0, eval₂_zero, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨ci, hci⟩ := hpull_X i
    change homogeneousComponent 1 (C (p.coeff (Finsupp.single i 1)) * pullA (X i)) =
      pullA0 (homogeneousComponent 1 (C (p.coeff (Finsupp.single i 1)) * X i))
    have h1 : homogeneousComponent 1 (C (p.coeff (Finsupp.single i 1)) * X i) =
        C (p.coeff (Finsupp.single i 1)) * X i :=
      homogeneousComponent_self_of_isHomogeneous (by simpa using (isHomogeneous_C _ _).mul (isHomogeneous_X K i))
    rw [hci, mul_add, map_add, ← map_mul, hC0, zero_add, h1]
    have hhom : (C (p.coeff (Finsupp.single i 1)) * pullA0 (X i)).IsHomogeneous 1 := by
      have hp0X : pullA0 (X i) = ![X 1, X 2, X 3, X 4, Λ_lin] i := by simp [pullA0]
      rw [hp0X]; simpa using (isHomogeneous_C _ _).mul (hlin_vec i)
    rw [homogeneousComponent_self_of_isHomogeneous hhom]
    simp [pullA0]
  have hhc2 : ∀ p, p.totalDegree ≤ 2 →
      homogeneousComponent 2 (pullA p) = pullA0 (homogeneousComponent 2 p) := by
    intro p hp
    classical
    have hsum : p = homogeneousComponent 0 p + homogeneousComponent 1 p + homogeneousComponent 2 p := by
      have h := (sum_homogeneousComponent p).symm
      rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp))] at h
      · simpa [Finset.sum_range_succ, add_assoc] using h
      · intro k _ hk
        rw [Finset.mem_range] at hk
        exact homogeneousComponent_eq_zero k p (by omega)
    conv_lhs => rw [hsum]
    have h0_deg : (homogeneousComponent 0 p).totalDegree ≤ 1 :=
      (homogeneousComponent_isHomogeneous 0 p).totalDegree_le.trans (by omega)
    have h1_deg : (homogeneousComponent 1 p).totalDegree ≤ 1 :=
      (homogeneousComponent_isHomogeneous 1 p).totalDegree_le
    have h0_zero : homogeneousComponent 2 (pullA (homogeneousComponent 0 p)) = 0 :=
      homogeneousComponent_eq_zero 2 _ (Nat.lt_of_le_of_lt (hdeg1 _ h0_deg) (by decide))
    have h1_zero : homogeneousComponent 2 (pullA (homogeneousComponent 1 p)) = 0 :=
      homogeneousComponent_eq_zero 2 _ (Nat.lt_of_le_of_lt (hdeg1 _ h1_deg) (by decide))
    simp only [map_add, h0_zero, h1_zero, zero_add]
    set q := homogeneousComponent 2 p
    have hq_hom : q.IsHomogeneous 2 := homogeneousComponent_isHomogeneous 2 p
    rw [q.as_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_deg : m.sum (fun _ e ↦ e) = 2 := isHomogeneous_sum_eq hq_hom hm
    obtain ⟨i, j, hm_eq⟩ := exists_single_add_single_of_sum_eq_two hm_deg
    have hmon : monomial m (q.coeff m) = C (q.coeff m) * X i * X j := by
      rw [hm_eq, monomial_single_add_single]
    rw [hmon]
    obtain ⟨ci, hci⟩ := hpull_X i
    obtain ⟨cj, hcj⟩ := hpull_X j
    set pi := pullA0 (X i)
    set pj := pullA0 (X j)
    have hpi_deg : pi.totalDegree ≤ 1 := by
      have hp0X : pi = ![X 1, X 2, X 3, X 4, Λ_lin] i := by simp [pi, pullA0]
      rw [hp0X]; exact (hlin_vec i).totalDegree_le
    have hpj_deg : pj.totalDegree ≤ 1 := by
      have hp0X : pj = ![X 1, X 2, X 3, X 4, Λ_lin] j := by simp [pj, pullA0]
      rw [hp0X]; exact (hlin_vec j).totalDegree_le
    have hexp : pullA (C (q.coeff m) * X i * X j) =
        pullA0 (C (q.coeff m) * X i * X j) +
        (C (q.coeff m * ci * cj) + C (q.coeff m * ci) * pj +
          C (q.coeff m * cj) * pi) := by
      have hA : pullA (C (q.coeff m) * X i * X j) = C (q.coeff m) * (C ci + pi) * (C cj + pj) := by
        simp only [map_mul, hci, hcj, pi, pj]; simp [pullA]
      have hA0 : pullA0 (C (q.coeff m) * X i * X j) = C (q.coeff m) * pi * pj := by
        simp only [map_mul, pi, pj]; simp [pullA0]
      rw [hA, hA0]; simp only [map_mul]; ring
    rw [hexp, map_add]
    have hrem_deg : (C (q.coeff m * ci * cj) + C (q.coeff m * ci) * pj +
        C (q.coeff m * cj) * pi).totalDegree ≤ 1 := by
      refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le (by rw [totalDegree_C]; omega) ?_)) ?_)
      · exact (totalDegree_C_mul_le _ _).trans hpj_deg
      · exact (totalDegree_C_mul_le _ _).trans hpi_deg
    rw [homogeneousComponent_eq_zero 2 _ (Nat.lt_of_le_of_lt hrem_deg (by decide)), add_zero]
    have hhom2 : (pullA0 (C (q.coeff m) * X i * X j)).IsHomogeneous 2 := by
      have h1 : (C (q.coeff m) * X i * X j : MvPolynomial (Fin 5) K).IsHomogeneous 2 := by
        simpa using ((isHomogeneous_C _ _).mul (isHomogeneous_X K i)).mul (isHomogeneous_X K j)
      exact isHomogeneous_eval₂_linear hlin_vec h1
    exact homogeneousComponent_self_of_isHomogeneous hhom2
  exact ⟨hdeg1, hhc1, hhc2⟩

/-- Over an algebraically closed field of characteristic zero, the cyclic 5-step invariant
quadratic function `f(z) = f0 + l(z) + q(z)` (with `f(Tz) = η f(z)` and nondegenerate `q`)
admits a nonzero eigenline root `s • v_k` (`s ≠ 0`, `T v_k = ω_k • v_k`). -/
private theorem exists_cyclic5_eigenline_root [IsAlgClosed K] [CharZero K]
    {τ η : K} (hτ : τ ≠ 0)
    (F_Z : MvPolynomial (Fin 5) K) (hFZ_deg : F_Z.totalDegree ≤ 2)
    (hFZ_inv : ∀ z : Fin 5 → K, eval ![z 1, z 2, z 3, z 4, τ * z 0] F_Z = η * eval z F_Z)
    (hQ_nondeg : ∀ u : Fin 5 → K,
      (∀ v : Fin 5 → K,
        eval (u + v) (homogeneousComponent 2 F_Z) -
        eval u (homogeneousComponent 2 F_Z) -
        eval v (homogeneousComponent 2 F_Z) = 0) → u = 0) :
    ∃ (ω s : K), ω ≠ 0 ∧ ω ^ 5 = τ ∧ s ≠ 0 ∧
      eval (s • ![1, ω, ω ^ 2, ω ^ 3, ω ^ 4]) F_Z = 0 := by
  -- 1. Build 5 distinct 5th roots `ω_k = ω₀ * ζ^k` of `τ`.
  let pτ : Polynomial K := Polynomial.X ^ 5 - Polynomial.C τ
  have hpτ_deg : pτ.degree ≠ 0 := by
    have h1 : pτ.degree = 5 := by
      rw [Polynomial.degree_sub_eq_left_of_degree_lt]
      · simp
      · calc (Polynomial.C τ).degree ≤ 0 := Polynomial.degree_C_le
        _ < (Polynomial.X ^ 5 : Polynomial K).degree := by simp
    rw [h1]; decide
  obtain ⟨ω₀, hω₀_root⟩ := IsAlgClosed.exists_root pτ hpτ_deg
  have hω₀_pow : ω₀ ^ 5 = τ := by
    have h := hω₀_root
    simp [Polynomial.IsRoot, pτ] at h
    exact sub_eq_zero.mp h
  have hω₀_ne : ω₀ ≠ 0 := fun h ↦ hτ (by rw [← hω₀_pow, h]; norm_num)
  let p5 : Polynomial K := Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1
  have hp5_deg : p5.degree ≠ 0 := by
    have hlt : (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial K).degree <
        (Polynomial.X ^ 4 : Polynomial K).degree := by
      have hle : (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial K).natDegree ≤ 3 := by
        compute_degree!
      calc (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial K).degree
          ≤ 3 := Polynomial.degree_le_of_natDegree_le hle
        _ < 4 := by decide
        _ = (Polynomial.X ^ 4 : Polynomial K).degree := by simp
    have h4 : p5.degree = 4 := by
      have : p5 = Polynomial.X ^ 4 + (Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) := by
        simp [p5, add_assoc]
      rw [this, Polynomial.degree_add_eq_left_of_degree_lt hlt]; simp
    rw [h4]; decide
  obtain ⟨ζ, hζ_root⟩ := IsAlgClosed.exists_root p5 hp5_deg
  have hζ_sum : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
    simpa [Polynomial.IsRoot, p5] using hζ_root
  have hζ5 : ζ ^ 5 = 1 := by
    have : ζ ^ 5 - 1 = (ζ - 1) * (ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) := by ring
    rw [hζ_sum, mul_zero] at this
    exact sub_eq_zero.mp this
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1; rw [h1] at hζ_sum
    have h5 : (5 : K) = 0 := by linear_combination hζ_sum
    exact (by norm_num : (5 : K) ≠ 0) h5
  have hζ_ne0 : ζ ≠ 0 := fun h ↦ by rw [h] at hζ5; norm_num at hζ5
  have hζ_pow_inj : Injective (fun k : Fin 5 ↦ ζ ^ k.val) := by
    have hne_small : ∀ d : ℕ, 1 ≤ d → d ≤ 4 → ζ ^ d ≠ 1 := by
      intro d hd1 hd4 h1
      interval_cases d
      · exact hζ_ne1 (by simpa using h1)
      · exact hζ_ne1 (by
          have : ζ = ζ ^ 5 := by
            calc ζ = ζ * 1 ^ 2 := by ring
            _ = ζ * (ζ ^ 2) ^ 2 := by rw [h1]
            _ = ζ ^ 5 := by ring
          rw [hζ5] at this; exact this)
      · have h2 : ζ ^ 2 = 1 := by
          have : ζ ^ 5 = ζ ^ 3 * ζ ^ 2 := by ring
          rw [hζ5, h1, one_mul] at this; exact this.symm
        exact hζ_ne1 (by
          have : ζ ^ 3 = ζ ^ 2 * ζ := by ring
          rw [h1, h2, one_mul] at this; exact this.symm)
      · exact hζ_ne1 (by
          have : ζ ^ 5 = ζ ^ 4 * ζ := by ring
          rw [hζ5, h1, one_mul] at this; exact this.symm)
    intro a b hab
    dsimp only at hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hd : ζ ^ (b.val - a.val) = 1 := by
        apply mul_left_cancel₀ (pow_ne_zero a.val hζ_ne0)
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), mul_one, hab]
      exact hne_small (b.val - a.val) (by omega) (by omega) hd
    · have hd : ζ ^ (a.val - b.val) = 1 := by
        apply mul_left_cancel₀ (pow_ne_zero b.val hζ_ne0)
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hgt), mul_one, hab]
      exact hne_small (a.val - b.val) (by omega) (by omega) hd
  let ω : Fin 5 → K := fun k ↦ ω₀ * ζ ^ k.val
  have hω_ne (k : Fin 5) : ω k ≠ 0 := mul_ne_zero hω₀_ne (pow_ne_zero _ hζ_ne0)
  have hω_pow (k : Fin 5) : (ω k) ^ 5 = τ := by
    dsimp only [ω]
    rw [mul_pow, hω₀_pow, ← pow_mul, mul_comm k.val 5, pow_mul, hζ5, one_pow, mul_one]
  have hω_inj : Injective ω := fun a b h ↦ hζ_pow_inj (mul_left_cancel₀ hω₀_ne h)
  -- 2. Decompose `F_Z = C f0 + l_poly + q_poly`
  let f0 : K := F_Z.coeff 0
  let l_poly : MvPolynomial (Fin 5) K := homogeneousComponent 1 F_Z
  let q_poly : MvPolynomial (Fin 5) K := homogeneousComponent 2 F_Z
  have hFZ_split : F_Z = C f0 + l_poly + q_poly := by
    have h := (sum_homogeneousComponent F_Z).symm
    rw [Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hFZ_deg))] at h
    · have h0 : homogeneousComponent 0 F_Z = C f0 := homogeneousComponent_zero F_Z
      simpa [Finset.sum_range_succ, h0, l_poly, q_poly, add_assoc] using h
    · intro k _ hk; rw [Finset.mem_range] at hk
      exact homogeneousComponent_eq_zero k F_Z (by omega)
  let l : (Fin 5 → K) → K := fun z ↦ eval z l_poly
  let q : (Fin 5 → K) → K := fun z ↦ eval z q_poly
  have hl_smul (s : K) (z : Fin 5 → K) : l (s • z) = s * l z := by
    simpa [l, l_poly] using eval_smul_of_isHomogeneous (homogeneousComponent_isHomogeneous 1 F_Z) s z
  have hq_smul (s : K) (z : Fin 5 → K) : q (s • z) = s ^ 2 * q z := by
    simpa [q, q_poly] using eval_smul_of_isHomogeneous (homogeneousComponent_isHomogeneous 2 F_Z) s z
  have hf_smul (s : K) (z : Fin 5 → K) : eval (s • z) F_Z = f0 + s * l z + s ^ 2 * q z := by
    conv_lhs => rw [hFZ_split]
    simp only [map_add, eval_C, ← hl_smul s z, ← hq_smul s z]
    rfl
  let T : (Fin 5 → K) → (Fin 5 → K) := fun z ↦ ![z 1, z 2, z 3, z 4, τ * z 0]
  have hT_smul (s : K) (z : Fin 5 → K) : T (s • z) = s • T z := by
    funext i; fin_cases i <;> simp [T, mul_left_comm]
  have hT_add (u v : Fin 5 → K) : T (u + v) = T u + T v := by
    funext i; fin_cases i <;> simp [T, mul_add]
  have hf0_inv : f0 = η * f0 := by
    have h := hFZ_inv 0
    have hT0 : T 0 = 0 := by funext i; fin_cases i <;> simp [T]
    change eval (T 0) F_Z = η * eval 0 F_Z at h
    rw [hT0] at h
    have hev0 : eval 0 F_Z = f0 := by
      have := hf_smul 0 0; simpa using this
    rw [hev0] at h; exact h
  have hl_inv (z : Fin 5 → K) : l (T z) = η * l z := by
    have h1 := hFZ_inv z
    have hneg := hFZ_inv ((-1 : K) • z)
    change eval (T z) F_Z = η * eval z F_Z at h1
    change eval (T ((-1 : K) • z)) F_Z = η * eval ((-1 : K) • z) F_Z at hneg
    rw [hT_smul] at hneg
    have h1' : f0 + l (T z) + q (T z) = η * (f0 + l z + q z) := by
      have a := hf_smul 1 (T z); have b := hf_smul 1 z
      simp only [one_smul, one_mul, one_pow] at a b
      rw [← a, ← b]; exact h1
    have h2' : f0 - l (T z) + q (T z) = η * (f0 - l z + q z) := by
      have a := hf_smul (-1) (T z); have b := hf_smul (-1) z
      rw [a, b] at hneg; linear_combination hneg
    have h2 : (2 : K) * (l (T z) - η * l z) = 0 := by linear_combination h1' - h2'
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left (by norm_num))
  have hq_inv (z : Fin 5 → K) : q (T z) = η * q z := by
    have h1 := hFZ_inv z
    change eval (T z) F_Z = η * eval z F_Z at h1
    have h1' : f0 + l (T z) + q (T z) = η * (f0 + l z + q z) := by
      have a := hf_smul 1 (T z); have b := hf_smul 1 z
      simp only [one_smul, one_mul, one_pow] at a b
      rw [← a, ← b]; exact h1
    rw [hl_inv z] at h1'
    linear_combination h1' - hf0_inv
  -- 3. Eigenvectors `v k = ![1, ω k, (ω k)^2, (ω k)^3, (ω k)^4]`
  let v : Fin 5 → (Fin 5 → K) := fun k ↦ ![1, ω k, (ω k) ^ 2, (ω k) ^ 3, (ω k) ^ 4]
  have hTv (k : Fin 5) : T (v k) = ω k • v k := by
    funext i; fin_cases i
    · simp [T, v]
    · simp [T, v, sq]
    · simp [T, v]; ring
    · simp [T, v]; ring
    · simp [T, v, ← hω_pow k]; ring
  -- 4. Case split on `f0 = 0`
  by_cases hf0 : f0 = 0
  · classical
    -- At most 1 root has `ω k = η`, at most 2 have `(ω k)^2 = η`; 3 < 5 so one misses both!
    let S1 : Finset (Fin 5) := Finset.univ.filter (fun k ↦ ω k = η)
    let S2 : Finset (Fin 5) := Finset.univ.filter (fun k ↦ (ω k) ^ 2 = η)
    have hS1_le : S1.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
      rw [Finset.mem_filter] at ha hb
      exact hω_inj (ha.2.trans hb.2.symm)
    have hS2_le : S2.card ≤ 2 := by
      by_contra hgt
      have h3 : 3 ≤ S2.card := by omega
      obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < S2.card)
      rw [Finset.mem_filter] at ha hb hc
      have h1 : (ω a - ω b) * (ω a + ω b) = 0 := by linear_combination ha.2 - hb.2
      have h2 : (ω a - ω c) * (ω a + ω c) = 0 := by linear_combination ha.2 - hc.2
      have h3' : (ω b - ω c) * (ω b + ω c) = 0 := by linear_combination hb.2 - hc.2
      have hne_ab : ω a - ω b ≠ 0 := sub_ne_zero.mpr (fun h ↦ hab (hω_inj h))
      have hne_ac : ω a - ω c ≠ 0 := sub_ne_zero.mpr (fun h ↦ hac (hω_inj h))
      have hne_bc : ω b - ω c ≠ 0 := sub_ne_zero.mpr (fun h ↦ hbc (hω_inj h))
      have hab' := (mul_eq_zero.mp h1).resolve_left hne_ab
      have hac' := (mul_eq_zero.mp h2).resolve_left hne_ac
      have hbc' := (mul_eq_zero.mp h3').resolve_left hne_bc
      have h2b : (2 : K) * ω b = 0 := by linear_combination hab' - hac' + hbc'
      exact hω_ne b ((mul_eq_zero.mp h2b).resolve_left (by norm_num))
    have hunion_lt : (S1 ∪ S2).card < (Finset.univ : Finset (Fin 5)).card := by
      have hle := Finset.card_union_le S1 S2
      have h5 : (Finset.univ : Finset (Fin 5)).card = 5 := by decide
      omega
    obtain ⟨k, _, hk_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hunion_lt
    rw [Finset.mem_union, not_or] at hk_not
    have hk1 : ω k ≠ η := fun h ↦ hk_not.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
    have hk2 : (ω k) ^ 2 ≠ η := fun h ↦ hk_not.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
    have hlk : l (v k) = 0 := by
      have h := hl_inv (v k); rw [hTv k, hl_smul] at h
      exact (mul_eq_zero.mp (show (ω k - η) * l (v k) = 0 by linear_combination h)).resolve_left
        (sub_ne_zero.mpr hk1)
    have hqk : q (v k) = 0 := by
      have h := hq_inv (v k); rw [hTv k, hq_smul] at h
      exact (mul_eq_zero.mp (show ((ω k) ^ 2 - η) * q (v k) = 0 by linear_combination h)).resolve_left
        (sub_ne_zero.mpr hk2)
    refine ⟨ω k, 1, hω_ne k, hω_pow k, one_ne_zero, ?_⟩
    rw [hf_smul, hf0, hlk, hqk]; ring
  · -- `f0 ≠ 0` → `η = 1`
    have hη1 : η = 1 := by
      have h : (η - 1) * f0 = 0 := by linear_combination -hf0_inv
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hf0)
    by_contra hno
    push Not at hno
    -- For every `k`, the quadratic `f0 + l(v k) s + q(v k) s^2` has no nonzero root, hence `q(v k) = 0`.
    have hq_zero (k : Fin 5) : q (v k) = 0 := by
      by_contra hqk
      let pk : Polynomial K :=
        Polynomial.C (q (v k)) * Polynomial.X ^ 2 + Polynomial.C (l (v k)) * Polynomial.X + Polynomial.C f0
      have hpk_deg : pk.degree ≠ 0 := by
        have hlt : (Polynomial.C (l (v k)) * Polynomial.X + Polynomial.C f0 : Polynomial K).degree <
            (Polynomial.C (q (v k)) * Polynomial.X ^ 2 : Polynomial K).degree := by
          have hle : (Polynomial.C (l (v k)) * Polynomial.X + Polynomial.C f0 : Polynomial K).natDegree ≤ 1 := by
            compute_degree!
          calc (Polynomial.C (l (v k)) * Polynomial.X + Polynomial.C f0 : Polynomial K).degree
              ≤ 1 := Polynomial.degree_le_of_natDegree_le hle
            _ < 2 := by decide
            _ = (Polynomial.C (q (v k)) * Polynomial.X ^ 2 : Polynomial K).degree := by
              rw [Polynomial.degree_C_mul_X_pow 2 hqk]; rfl
        have h2 : pk.degree = 2 := by
          have : pk = Polynomial.C (q (v k)) * Polynomial.X ^ 2 +
              (Polynomial.C (l (v k)) * Polynomial.X + Polynomial.C f0) := by simp [pk, add_assoc]
          rw [this, Polynomial.degree_add_eq_left_of_degree_lt hlt,
            Polynomial.degree_C_mul_X_pow 2 hqk]; rfl
        rw [h2]; decide
      obtain ⟨s, hs_root⟩ := IsAlgClosed.exists_root pk hpk_deg
      have hev : eval (s • v k) F_Z = 0 := by
        rw [hf_smul]
        have hr : q (v k) * s ^ 2 + l (v k) * s + f0 = 0 := by
          simpa [Polynomial.IsRoot, pk] using hs_root
        linear_combination hr
      have hs_ne : s ≠ 0 := by
        intro hs0; rw [hs0, hf_smul] at hev; simp [hf0] at hev
      exact hno (ω k) s (hω_ne k) (hω_pow k) hs_ne hev
    -- Polar form `B_q u w = q (u + w) - q u - q w`
    let Bq : (Fin 5 → K) → (Fin 5 → K) → K := fun u w ↦ q (u + w) - q u - q w
    have hBq_symm (u w : Fin 5 → K) : Bq u w = Bq w u := by
      simp [Bq, add_comm]; ring
    have hBq_T (u w : Fin 5 → K) : Bq (T u) (T w) = Bq u w := by
      simp only [Bq, ← hT_add, hq_inv, hη1, one_mul]
    -- Show `Bq` is linear in its second argument (since `q_poly` is homogeneous of degree 2)
    have hBq_smul_right (u w : Fin 5 → K) (c : K) : Bq u (c • w) = c * Bq u w := by
      have hmon : ∀ (p : MvPolynomial (Fin 5) K), p.IsHomogeneous 2 →
          eval (u + c • w) p - eval u p - eval (c • w) p =
            c * (eval (u + w) p - eval u p - eval w p) := by
        intro p hp
        classical
        rw [p.as_sum]
        simp only [map_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        obtain ⟨i, j, hm_eq⟩ := exists_single_add_single_of_sum_eq_two (isHomogeneous_sum_eq hp hm)
        rw [hm_eq, monomial_single_add_single]
        simp only [map_mul, eval_C, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      exact hmon q_poly (homogeneousComponent_isHomogeneous 2 F_Z)
    have hBq_add_right (u w₁ w₂ : Fin 5 → K) : Bq u (w₁ + w₂) = Bq u w₁ + Bq u w₂ := by
      have hmon : ∀ (p : MvPolynomial (Fin 5) K), p.IsHomogeneous 2 →
          eval (u + (w₁ + w₂)) p - eval u p - eval (w₁ + w₂) p =
            (eval (u + w₁) p - eval u p - eval w₁ p) + (eval (u + w₂) p - eval u p - eval w₂ p) := by
        intro p hp
        classical
        rw [p.as_sum]
        simp only [map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        obtain ⟨i, j, hm_eq⟩ := exists_single_add_single_of_sum_eq_two (isHomogeneous_sum_eq hp hm)
        rw [hm_eq, monomial_single_add_single]
        simp only [map_mul, eval_C, eval_X, Pi.add_apply]
        ring
      exact hmon q_poly (homogeneousComponent_isHomogeneous 2 F_Z)
    have hBq_sum_right (u : Fin 5 → K) (c : Fin 5 → K) :
        Bq u (∑ j : Fin 5, c j • v j) = ∑ j : Fin 5, c j * Bq u (v j) := by
      have h0 : Bq u 0 = 0 := by
        have := hBq_smul_right u 0 0; simpa using this
      have hstep : ∀ s : Finset (Fin 5),
          Bq u (∑ j ∈ s, c j • v j) = ∑ j ∈ s, c j * Bq u (v j) := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simpa using h0
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, hBq_add_right, hBq_smul_right, ih]
      exact hstep Finset.univ
    -- Show `{v 0, …, v 4}` spans `Fin 5 → K` via Lagrange interpolation!
    let Vmap : (Fin 5 → K) →ₗ[K] (Fin 5 → K) :=
      { toFun := fun c ↦ ∑ i : Fin 5, c i • v i
        map_add' := fun c₁ c₂ ↦ by
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          funext j; simp [add_mul]
        map_smul' := fun r c ↦ by
          simp only [RingHom.id_apply, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          funext j; simp [mul_assoc] }
    have hVmap_inj : Injective Vmap := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      have hpow_zero (j : Fin 5) : ∑ i : Fin 5, c i * (ω i) ^ j.val = 0 := by
        have hj := congrFun hc j
        simp only [Vmap, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, Pi.zero_apply] at hj
        convert hj using 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        fin_cases j <;> simp [v]
      have hpoly_zero : ∀ p : Polynomial K, p.natDegree ≤ 4 → ∑ i : Fin 5, c i * p.eval (ω i) = 0 := by
        intro p hp
        have hpeq : p = ∑ j : Fin 5, Polynomial.C (p.coeff j.val) * Polynomial.X ^ j.val := by
          ext n
          rw [Polynomial.finsetSum_coeff]
          by_cases hn : n < 5
          · rw [Finset.sum_eq_single (⟨n, hn⟩ : Fin 5)]
            · simp
            · intro j _ hj
              have hne : j.val ≠ n := fun h ↦ hj (Fin.ext h)
              simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
            symm; apply Finset.sum_eq_zero; intro j _
            have hne : j.val ≠ n := by omega
            simp [Ne.symm hne]
        conv_lhs => rw [hpeq]
        simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro j _
        have hfac : ∑ i : Fin 5, c i * (p.coeff j.val * (ω i) ^ j.val) =
            p.coeff j.val * ∑ i : Fin 5, c i * (ω i) ^ j.val := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hfac, hpow_zero j, mul_zero]
      funext k
      let lag : Polynomial K := ∏ i ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (ω i))
      have hlag_deg : lag.natDegree ≤ 4 := by
        dsimp only [lag]
        have h1 := Polynomial.natDegree_prod_le (Finset.univ.erase k)
          (fun i ↦ Polynomial.X - Polynomial.C (ω i))
        have h2 : ∑ i ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (ω i)).natDegree = 4 := by
          have hsub : ∀ i ∈ Finset.univ.erase k, (Polynomial.X - Polynomial.C (ω i)).natDegree = 1 :=
            fun _ _ ↦ Polynomial.natDegree_X_sub_C _
          rw [Finset.sum_congr rfl hsub, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k)]
          simp
        omega
      have h0 := hpoly_zero lag hlag_deg
      rw [Finset.sum_eq_single k] at h0
      · have hev_ne : lag.eval (ω k) ≠ 0 := by
          rw [Polynomial.eval_prod]
          refine Finset.prod_ne_zero_iff.mpr fun i hi ↦ ?_
          have hik : k ≠ i := (Finset.mem_erase.mp hi).1.symm
          simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
          exact sub_ne_zero.mpr (fun h ↦ hik (hω_inj h))
        exact (mul_eq_zero.mp h0).resolve_right hev_ne
      · intro i _ hik
        have hev0 : lag.eval (ω i) = 0 := by
          rw [Polynomial.eval_prod]
          refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hik, Finset.mem_univ i⟩) ?_
          simp
        rw [hev0, mul_zero]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hVmap_surj : Surjective Vmap := LinearMap.injective_iff_surjective.mp hVmap_inj
    -- Eigenpair orthogonality: `Bq (v i) (v j) ≠ 0 → ω i * ω j = 1`
    have hBq_orth (i j : Fin 5) (h : Bq (v i) (v j) ≠ 0) : ω i * ω j = 1 := by
      have hT := hBq_T (v i) (v j)
      rw [hTv i, hTv j, hBq_smul_right, hBq_symm (ω i • v i), hBq_smul_right, hBq_symm] at hT
      have h1 : (ω i * ω j - 1) * Bq (v i) (v j) = 0 := by linear_combination hT
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right h)
    -- Since `v 0 ≠ 0` and `Bq` is nondegenerate, `∃ j₀, Bq (v 0) (v j₀) ≠ 0`, so `ω 0 * ω j₀ = 1`!
    have hv0_ne : v 0 ≠ 0 := fun h ↦ (one_ne_zero : (1 : K) ≠ 0) (by simpa [v] using congrFun h 0)
    have hex_j0 : ∃ j₀ : Fin 5, Bq (v 0) (v j₀) ≠ 0 := by
      by_contra hall; push Not at hall
      apply hv0_ne
      apply hQ_nondeg
      intro w
      obtain ⟨c, rfl⟩ := hVmap_surj w
      change Bq (v 0) (∑ j : Fin 5, c j • v j) = 0
      rw [hBq_sum_right]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [hall j, mul_zero]
    obtain ⟨j₀, hj₀⟩ := hex_j0
    have hprod0 : ω 0 * ω j₀ = 1 := hBq_orth 0 j₀ hj₀
    -- Fixed point of inversion: `k = (3 * j₀) % 5` satisfies `ω k * ω k = 1`!
    let k : Fin 5 := ⟨(3 * j₀.val) % 5, Nat.mod_lt _ (by decide)⟩
    have hωk_sq : ω k * ω k = 1 := by
      have hmod : 2 * k.val % 5 = j₀.val % 5 := by
        dsimp only [k]; have hj5 := j₀.isLt; omega
      have hζ_eq : ζ ^ (2 * k.val) = ζ ^ j₀.val := by
        have hdiv (n : ℕ) : ζ ^ n = ζ ^ (n % 5) := by
          conv_lhs => rw [← Nat.div_add_mod n 5]
          rw [pow_add, pow_mul, hζ5, one_pow, one_mul]
        rw [hdiv (2 * k.val), hdiv j₀.val, hmod]
      dsimp only [ω] at hprod0 ⊢
      have h0 : ω₀ * ζ ^ (0 : Fin 5).val = ω₀ := by simp
      rw [h0] at hprod0
      calc (ω₀ * ζ ^ k.val) * (ω₀ * ζ ^ k.val)
          = ω₀ * (ω₀ * ζ ^ (2 * k.val)) := by rw [two_mul, pow_add]; ring
        _ = ω₀ * (ω₀ * ζ ^ j₀.val) := by rw [hζ_eq]
        _ = 1 := hprod0
    -- Now `Bq (v k) (v j) = 0` for EVERY `j : Fin 5`, contradicting nondegeneracy!
    have hBq_k_all (j : Fin 5) : Bq (v k) (v j) = 0 := by
      by_cases hjk : j = k
      · subst hjk
        change q (v k + v k) - q (v k) - q (v k) = 0
        have h2v : v k + v k = (2 : K) • v k := by funext i; simp [two_mul]
        rw [h2v, hq_smul, hq_zero k]; ring
      · by_contra hne
        have hp := hBq_orth k j hne
        have heq : ω j = ω k := mul_left_cancel₀ (hω_ne k) (hp.trans hωk_sq.symm)
        exact hjk (hω_inj heq)
    have hvk_ne : v k ≠ 0 := fun h ↦ (one_ne_zero : (1 : K) ≠ 0) (by simpa [v] using congrFun h 0)
    apply hvk_ne
    apply hQ_nondeg
    intro w
    obtain ⟨c, rfl⟩ := hVmap_surj w
    change Bq (v k) (∑ j : Fin 5, c j • v j) = 0
    rw [hBq_sum_right]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [hBq_k_all j, mul_zero]

/-- Part 1 of §5: in the resonant case `B ~ C^σ`, every singleton numerator has the
common type `N_i = c_i * Hs * Hss`. -/
private theorem resonant_B_Cs_singletons [CharZero K]
    {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P))
    (hα : layerAlpha P = 0)
    (hβ : (layerBeta P).totalDegree = 1) (hγ : (layerGamma P).totalDegree = 1)
    (hβγ : ¬ Associated (layerBeta P) (layerGamma P))
    {κ : K} (hκ : κ ≠ 0)
    (hBCs_eq : rename Fin.castSucc (layerBeta P) = C κ * rename Fin.succ (layerGamma P)) :
    let h0 := (layerGamma P).coeff 0
    let h1 := (layerGamma P).coeff (Finsupp.single 0 1)
    let h2 := (layerGamma P).coeff (Finsupp.single 1 1)
    let Hs : R4 K := C h0 + C h1 * X 1 + C h2 * X 2
    let Hss : R4 K := C h0 + C h1 * X 2 + C h2 * X 3
    ∃ c : Fin 4 → K, (∀ i, c i ≠ 0) ∧
      ∀ i, numN P (layerGrad P (single4V i)) = C (c i) * (Hs * Hss) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  set β := layerBeta P
  set γ := layerGamma P
  set h0 := γ.coeff 0
  set h1 := γ.coeff (Finsupp.single 0 1)
  set h2 := γ.coeff (Finsupp.single 1 1)
  have hc3 : γ.coeff (Finsupp.single 2 1) = 0 := by
    have hd3 := congrArg (pderiv (3 : Fin 4)) hBCs_eq
    rw [pderiv_3_rename_castSucc, pderiv_C_mul, pderiv_3_rename_succ_affine (le_of_eq hγ),
      ← map_mul] at hd3
    exact (mul_eq_zero.mp (C_eq_zero.mp hd3.symm)).resolve_left hκ
  have hγ_exp : γ = C h0 + C h1 * X 0 + C h2 * X 1 := by
    conv_lhs => rw [eq_affine_of_totalDegree_le_one (le_of_eq hγ), Fin.sum_univ_three]
    simp [h0, h1, h2, hc3]; ring
  have hβ_exp : β = C κ * (C h0 + C h1 * X 1 + C h2 * X 2) := by
    apply rename_injective (Fin.castSucc : Fin 3 → Fin 4) (Fin.castSucc_injective 3)
    rw [hBCs_eq, hγ_exp]; simp
  have hβ_c2 : β.coeff (Finsupp.single 2 1) = κ * h2 := by
    apply C_injective (σ := Fin 3) (R := K)
    rw [← pderiv_eq_C_of_totalDegree_le_one (le_of_eq hβ), hβ_exp]
    simp [Derivation.leibniz, pderiv_X]
  set H0 : R4 K := C h0 + C h1 * X 0 + C h2 * X 1
  set Hs : R4 K := C h0 + C h1 * X 1 + C h2 * X 2
  set Hss : R4 K := C h0 + C h1 * X 2 + C h2 * X 3
  have hh_deg : (C h0 + C h1 * X 0 + C h2 * X 1 : MvPolynomial (Fin 3) K).totalDegree = 1 :=
    hγ_exp ▸ hγ
  obtain ⟨hH0_deg, hHs_deg, hHss_deg, hna01, hna12, hna02⟩ := triple_shift_nonassoc hh_deg
  have hH0_0 := ne_zero_of_totalDegree_eq_one hH0_deg
  have hHs_0 := ne_zero_of_totalDegree_eq_one hHs_deg
  have hHss_0 := ne_zero_of_totalDegree_eq_one hHss_deg
  have hC0_eq : rename Fin.castSucc γ = H0 := by rw [hγ_exp]; simp [H0]
  have hCs_eq : rename Fin.succ γ = Hs := by rw [hγ_exp]; simp [Hs]
  have hB0_eq : rename Fin.castSucc β = C κ * Hs := by rw [hβ_exp]; simp [Hs]
  have hBs_eq : rename Fin.succ β = C κ * Hss := by rw [hβ_exp]; simp [Hss]
  have hΔ_eq : layerDisc P = -(β * γ) := by simp [layerDisc, hα, β, γ]
  have hΔ_ne : layerDisc P ≠ 0 := by
    rw [hΔ_eq]
    exact neg_ne_zero.mpr (mul_ne_zero (ne_zero_of_totalDegree_eq_one hβ)
      (ne_zero_of_totalDegree_eq_one hγ))
  have hD_eq : centreD P = C κ * Hs := by simp [centreD, hα, β, hB0_eq]
  have hE_eq : centreE P = Hs := by simp [centreE, hα, γ, hCs_eq]
  have hΔ0_eq : centreDelta0 P = -(C κ * (Hs * H0)) := by
    simp [centreDelta0, hΔ_eq, hB0_eq, hC0_eq]; ring
  have hΔ1_eq : centreDelta1 P = -(C κ * (Hss * Hs)) := by
    simp [centreDelta1, hΔ_eq, hBs_eq, hCs_eq]; ring
  have hndD : ¬ centreD P ∣ centrePsiNum P := not_centreD_dvd_centrePsiNum hα hβ hγ hβγ
  have hndE : ¬ centreE P ∣ centrePhiNum P := not_centreE_dvd_centrePhiNum hα hβ hγ hβγ
  -- Shift images of `H0, Hs, Hss`
  set UHss : R4 K := Hs * (C h0 + C h1 * X 3) + C h2 * centrePhiNum P
  have hsH0 : shiftPolyHom P H0 = toFF4 Hs := by
    rw [← hC0_eq, shiftPolyHom_rename_castSucc_eq, hCs_eq]
  have hsHs : shiftPolyHom P Hs = toFF4 Hss := by
    have hHs_r : Hs = rename Fin.castSucc (C h0 + C h1 * X 1 + C h2 * X 2) := by simp [Hs]
    rw [hHs_r, shiftPolyHom_rename_castSucc_eq]; simp [Hss]
  have hHs_ff : toFF4 Hs ≠ 0 := (toFF4_ne_zero_iff _).mpr hHs_0
  have hsHss : shiftPolyHom P Hss = toFF4 UHss / toFF4 Hs := by
    dsimp only [Hss, UHss]
    simp only [map_add, map_mul, shiftPolyHom, coe_eval₂Hom, eval₂_C, eval₂_X, centrePhi,
      constFF4, RingHom.comp_apply, hE_eq]
    have hv2 : (![toFF4 (X 1), toFF4 (X 2), toFF4 (X 3), toFF4 (centrePhiNum P) / toFF4 Hs] : Fin 4 → FF4 K) 2 = toFF4 (X 3) := rfl
    have hv3 : (![toFF4 (X 1), toFF4 (X 2), toFF4 (X 3), toFF4 (centrePhiNum P) / toFF4 Hs] : Fin 4 → FF4 K) 3 = toFF4 (centrePhiNum P) / toFF4 Hs := rfl
    rw [hv2, hv3]
    field_simp [hHs_ff]
  have hfact (i : Fin 4) : ∃ c : K, c ≠ 0 ∧
      (numN P (layerGrad P (single4V i)) = C c * (H0 * Hs) ∨
       numN P (layerGrad P (single4V i)) = C c * (H0 * Hss) ∨
       numN P (layerGrad P (single4V i)) = C c * (Hs * Hs) ∨
       numN P (layerGrad P (single4V i)) = C c * (Hs * Hss)) := by
    have hcomp := numN_complementary hQ hc hΔ_ne i
    rw [hΔ0_eq, hΔ1_eq] at hcomp
    have hN_ne := numN_ne_zero hQ hc hΔ_ne (single4V i)
    have hN'_ne := numN'_ne_zero hQ hc hΔ_ne (lagW3 i)
    have hN_le := totalDegree_numN_le hQ (totalDegree_layerGrad_le hQ (single4V i))
    have hN'_le := totalDegree_numN'_le hQ (totalDegree_layerGrad_le hQ (lagW3 i))
    have hcomp' : numN P (layerGrad P (single4V i)) *
        (C (κ ^ 2)⁻¹ * numN' P (layerGrad P (lagW3 i))) = H0 * Hs * Hs * Hss := by
      have hκ2 : C (κ ^ 2)⁻¹ * (C κ * C κ) = (1 : R4 K) := by
        rw [← map_mul, ← map_mul, ← sq, inv_mul_cancel₀ (pow_ne_zero 2 hκ), map_one]
      linear_combination C (κ ^ 2)⁻¹ * hcomp + (H0 * Hs * Hs * Hss) * hκ2
    have hdeg_sum : (numN P (layerGrad P (single4V i))).totalDegree +
        (C (κ ^ 2)⁻¹ * numN' P (layerGrad P (lagW3 i))).totalDegree = 4 := by
      rw [← totalDegree_mul_eq hN_ne (mul_ne_zero (by simp [hκ]) hN'_ne), hcomp',
        totalDegree_mul_eq (mul_ne_zero (mul_ne_zero hH0_0 hHs_0) hHs_0) hHss_0,
        totalDegree_mul_eq (mul_ne_zero hH0_0 hHs_0) hHs_0,
        totalDegree_mul_eq hH0_0 hHs_0, hH0_deg, hHs_deg, hHss_deg]
    have hN'_deg_le : (C (κ ^ 2)⁻¹ * numN' P (layerGrad P (lagW3 i))).totalDegree ≤ 2 :=
      (totalDegree_C_mul_le _ _).trans hN'_le
    have hN_deg : (numN P (layerGrad P (single4V i))).totalDegree = 2 := by omega
    obtain ⟨c, hc0, hcases⟩ := dvd_prod_four_deg_one hH0_deg hHs_deg hHs_deg hHss_deg hN_deg
      ⟨C (κ ^ 2)⁻¹ * numN' P (layerGrad P (lagW3 i)), hcomp'.symm⟩
    refine ⟨c, hc0, ?_⟩
    rcases hcases with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inr h))
  have hno_01 : ¬ (shiftPolyHom P H0 * toFF4 Hs = shiftPolyHom P Hs * toFF4 H0) := by
    intro h; rw [hsH0, hsHs, ← map_mul, ← map_mul] at h
    have heq := toFF4_injective h
    exact not_dvd_mul_of_deg_one hH0_deg
      (not_dvd_of_not_associated_deg_one hH0_deg hHs_deg hna01)
      (not_dvd_of_not_associated_deg_one hH0_deg hHs_deg hna01) ⟨Hss, by linear_combination heq⟩
  have hno_02 : ¬ (shiftPolyHom P H0 * toFF4 Hss = shiftPolyHom P Hss * toFF4 H0) := by
    intro h; rw [hsH0, hsHss] at h; field_simp [hHs_ff] at h
    have heq : Hs * Hs * Hss = UHss * H0 :=
      toFF4_injective (by simp only [map_mul]; linear_combination h)
    have hd : H0 ∣ Hs * (Hs * Hss) := ⟨UHss, by linear_combination heq⟩
    exact not_dvd_mul_of_deg_one hH0_deg
      (not_dvd_of_not_associated_deg_one hH0_deg hHs_deg hna01)
      (not_dvd_mul_of_deg_one hH0_deg
        (not_dvd_of_not_associated_deg_one hH0_deg hHs_deg hna01)
        (not_dvd_of_not_associated_deg_one hH0_deg hHss_deg hna02)) hd
  have hno_12 : ¬ (shiftPolyHom P Hs * toFF4 Hss = shiftPolyHom P Hss * toFF4 Hs) := by
    intro h; rw [hsHs, hsHss] at h; field_simp [hHs_ff] at h
    have hsq : Hss * Hss = UHss := toFF4_injective (by simpa [sq, map_mul] using h)
    have hd0 := congrArg (pderiv (0 : Fin 4)) hsq
    have hp0_Hss : pderiv (0 : Fin 4) Hss = 0 := by simp [Hss, Derivation.leibniz, pderiv_X]
    have hp0_UHss : pderiv (0 : Fin 4) UHss = - C (h2 * κ) * Hss := by
      have hp0_Hs : pderiv (0 : Fin 4) Hs = 0 := by simp [Hs, Derivation.leibniz, pderiv_X]
      have hp0_phi : pderiv (0 : Fin 4) (centrePhiNum P) = - (C κ * Hss) := by
        rw [centrePhiNum, map_neg, map_add, Derivation.leibniz, pderiv_X, smul_eq_mul,
          pderiv_0_rename_succ, pderiv_0_rename_succ, hBs_eq]
        simp
      simp only [UHss, map_add, Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul,
        hp0_Hs, hp0_phi]
      simp [map_mul]; ring
    rw [Derivation.leibniz, smul_eq_mul, hp0_Hss, hp0_UHss] at hd0
    simp only [mul_zero, add_zero] at hd0
    have hh2 : h2 = 0 := by
      have h0 := C_eq_zero.mp ((mul_eq_zero.mp (neg_eq_zero.mp (by linear_combination -hd0 : -(C (h2 * κ) * Hss) = 0))).resolve_right hHss_0)
      exact (mul_eq_zero.mp h0).resolve_right hκ
    have hUHss_s : UHss = Hs * (C h0 + C h1 * X 3) := by simp [UHss, hh2]
    rw [hUHss_s] at hsq
    exact not_dvd_mul_of_deg_one hHs_deg
      (not_dvd_of_not_associated_deg_one hHs_deg hHss_deg hna12)
      (not_dvd_of_not_associated_deg_one hHs_deg hHss_deg hna12) ⟨C h0 + C h1 * X 3, hsq⟩
  have hno_disj : ¬ (shiftPolyHom P (H0 * Hss) * toFF4 (Hs * Hs) =
      shiftPolyHom P (Hs * Hs) * toFF4 (H0 * Hss)) := by
    intro h; simp only [map_mul, hsH0, hsHs, hsHss] at h; field_simp [hHs_ff] at h
    have hcancel : UHss * Hs * Hs = H0 * Hss * Hss * Hss :=
      toFF4_injective (by simp only [map_mul, pow_succ] at h ⊢; linear_combination h)
    have hd : Hs ∣ H0 * (Hss * (Hss * Hss)) := ⟨UHss * Hs, by linear_combination -hcancel⟩
    have h12 := not_dvd_of_not_associated_deg_one hHs_deg hHss_deg hna12
    exact not_dvd_mul_of_deg_one hHs_deg
      (not_dvd_of_not_associated_deg_one hHs_deg hH0_deg (fun h ↦ hna01 h.symm))
      (not_dvd_mul_of_deg_one hHs_deg h12 (not_dvd_mul_of_deg_one hHs_deg h12 h12)) hd
  have hcancel_shift (A X Y : R4 K) (hA0 : A ≠ 0)
      (h : shiftPolyHom P (A * X) * toFF4 (A * Y) = shiftPolyHom P (A * Y) * toFF4 (A * X)) :
      shiftPolyHom P X * toFF4 Y = shiftPolyHom P Y * toFF4 X := by
    have hsA : shiftPolyHom P A ≠ 0 := fun h0 ↦ hA0 (shiftPolyHom_injective hΔ_ne (by rw [h0, map_zero]))
    have htA : toFF4 A ≠ 0 := (toFF4_ne_zero_iff _).mpr hA0
    simp only [map_mul] at h
    exact mul_left_cancel₀ (mul_ne_zero hsA htA) (by linear_combination h)
  have hcancel_shift_r (A X Y : R4 K) (hA0 : A ≠ 0)
      (h : shiftPolyHom P (X * A) * toFF4 (Y * A) = shiftPolyHom P (Y * A) * toFF4 (X * A)) :
      shiftPolyHom P X * toFF4 Y = shiftPolyHom P Y * toFF4 X := by
    rw [mul_comm X A, mul_comm Y A] at h; exact hcancel_shift A X Y hA0 h
  have hcancel_shift_lr (A X Y : R4 K) (hA0 : A ≠ 0)
      (h : shiftPolyHom P (A * X) * toFF4 (Y * A) = shiftPolyHom P (Y * A) * toFF4 (A * X)) :
      shiftPolyHom P X * toFF4 Y = shiftPolyHom P Y * toFF4 X := by
    rw [mul_comm Y A] at h; exact hcancel_shift A X Y hA0 h
  have hsame_type (Q : R4 K) (hQ_mem : Q = H0 * Hs ∨ Q = H0 * Hss ∨ Q = Hs * Hs ∨ Q = Hs * Hss)
      (c0_val : K) (hc0_ne : c0_val ≠ 0) (htype0 : numN P (layerGrad P (single4V 0)) = C c0_val * Q) :
      ∃ c : Fin 4 → K, (∀ i, c i ≠ 0) ∧ ∀ i, numN P (layerGrad P (single4V i)) = C (c i) * Q := by
    have hex (i : Fin 4) : ∃ ci : K, ci ≠ 0 ∧ numN P (layerGrad P (single4V i)) = C ci * Q := by
      obtain ⟨ci, hci, hcases⟩ := hfact i
      have hcontra (Q' : R4 K) (hQ' : numN P (layerGrad P (single4V i)) = C ci * Q') :
          shiftPolyHom P Q * toFF4 Q' = shiftPolyHom P Q' * toFF4 Q :=
        shift_ratio_eq_of_singletons hQ hc hΔ_ne hc0_ne hci htype0 hQ'
      rcases hQ_mem with rfl | rfl | rfl | rfl
      · rcases hcases with hi | hi | hi | hi
        · exact ⟨ci, hci, hi⟩
        · exact False.elim (hno_12 (hcancel_shift H0 Hs Hss hH0_0 (hcontra _ hi)))
        · exact False.elim (hno_01 (hcancel_shift_r Hs H0 Hs hHs_0 (hcontra _ hi)))
        · exact False.elim (hno_02 (hcancel_shift_lr Hs H0 Hss hHs_0 (by rw [mul_comm Hs H0, mul_comm Hss Hs]; exact hcontra _ hi)))
      · rcases hcases with hi | hi | hi | hi
        · exact False.elim (hno_12 (hcancel_shift H0 Hs Hss hH0_0 (hcontra _ hi).symm))
        · exact ⟨ci, hci, hi⟩
        · exact False.elim (hno_disj (hcontra _ hi))
        · exact False.elim (hno_01 (hcancel_shift_r Hss H0 Hs hHss_0 (hcontra _ hi)))
      · rcases hcases with hi | hi | hi | hi
        · exact False.elim (hno_01 (hcancel_shift_r Hs H0 Hs hHs_0 (hcontra _ hi).symm))
        · exact False.elim (hno_disj (hcontra _ hi).symm)
        · exact ⟨ci, hci, hi⟩
        · exact False.elim (hno_12 (hcancel_shift Hs Hs Hss hHs_0 (hcontra _ hi)))
      · rcases hcases with hi | hi | hi | hi
        · exact False.elim (hno_02 (hcancel_shift_lr Hs H0 Hss hHs_0 (by rw [mul_comm Hs H0, mul_comm Hss Hs]; exact (hcontra _ hi).symm)))
        · exact False.elim (hno_01 (hcancel_shift_r Hss H0 Hs hHss_0 (hcontra _ hi).symm))
        · exact False.elim (hno_12 (hcancel_shift Hs Hs Hss hHs_0 (hcontra _ hi).symm))
        · exact ⟨ci, hci, hi⟩
    exact ⟨fun i ↦ (hex i).choose, fun i ↦ (hex i).choose_spec.1, fun i ↦ (hex i).choose_spec.2⟩
  obtain ⟨c0_v, hc0_ne, h0_cases⟩ := hfact 0
  rcases h0_cases with htype0 | htype0 | htype0 | htype0
  · -- Rule out `Q = H0 * Hs`
    exfalso
    obtain ⟨c, hc_ne, hN⟩ := hsame_type (H0 * Hs) (Or.inl rfl) c0_v hc0_ne htype0
    have hG (i : Fin 4) : layerGrad P (single4V i) = C (c i * κ⁻¹) * rename midToFin5 γ := by
      apply numN_inj_affine hΔ_ne hndD (totalDegree_layerGrad_le hQ _)
        ((totalDegree_C_mul_le _ _).trans ((totalDegree_rename_le _ _).trans (le_of_eq hγ)))
      rw [hN i, numN_C_mul_arg, numN_rename_midToFin5, hD_eq, hC0_eq]
      have hκinv : C (c i * κ⁻¹) * C κ = (C (c i) : R4 K) := by
        rw [← map_mul, mul_assoc, inv_mul_cancel₀ hκ, mul_one]
      linear_combination (Hs * H0) * hκinv.symm
    have hjet := numN_first_jet hQ hc hΔ_ne (single4V 0) 1 (by decide)
    rw [hG 0, numN'_C_mul_arg, numN'_rename_midToFin5, hE_eq, hCs_eq, hN 1, hΔ1_eq] at hjet
    have hcancel : C (c 0 * κ⁻¹ * c 1) * (Hs * Hs * H0) =
        C κ * Hss * numN P (layerGrad P (insert4V 1 (single4V 0))) :=
      mul_left_cancel₀ hHs_0 (by simp only [map_mul] at hjet ⊢; linear_combination hjet)
    have hd : Hss ∣ C (c 0 * κ⁻¹ * c 1) * (Hs * (Hs * H0)) :=
      ⟨C κ * numN P (layerGrad P (insert4V 1 (single4V 0))), by linear_combination hcancel⟩
    have hc01 : c 0 * κ⁻¹ * c 1 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (hc_ne 0) (inv_ne_zero hκ)) (hc_ne 1)
    exact not_dvd_mul_of_deg_one hHss_deg
      (not_dvd_of_not_associated_deg_one hHss_deg hHs_deg (fun h ↦ hna12 h.symm))
      (not_dvd_mul_of_deg_one hHss_deg
        (not_dvd_of_not_associated_deg_one hHss_deg hHs_deg (fun h ↦ hna12 h.symm))
        (not_dvd_of_not_associated_deg_one hHss_deg hH0_deg (fun h ↦ hna02 h.symm)))
      ((not_dvd_C_mul_iff hc01).mp hd)
  · -- Rule out `Q = H0 * Hss`
    exfalso
    obtain ⟨c, hc_ne, hN⟩ := hsame_type (H0 * Hss) (Or.inr (Or.inl rfl)) c0_v hc0_ne htype0
    have hN'_i (i : Fin 4) : numN' P (layerGrad P (lagW3 i)) = C (κ ^ 2 * (c i)⁻¹) * (Hs * Hs) := by
      have h := numN_complementary hQ hc hΔ_ne i
      rw [hN i, hΔ0_eq, hΔ1_eq] at h
      have h1 : C (c i) * numN' P (layerGrad P (lagW3 i)) = C (κ ^ 2) * (Hs * Hs) :=
        mul_left_cancel₀ (mul_ne_zero hH0_0 hHss_0) (by rw [sq, map_mul]; linear_combination h)
      have h2 := congrArg (C (c i)⁻¹ * ·) h1
      simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hc_ne i), map_one, one_mul] at h2
      rw [h2, mul_comm (c i)⁻¹ (κ ^ 2), mul_assoc]
    have hG' (i : Fin 4) : layerGrad P (lagW3 i) = C (κ ^ 2 * (c i)⁻¹) * rename midToFin5 γ := by
      apply numN'_inj_affine hΔ_ne hndD (totalDegree_layerGrad_le hQ _)
        ((totalDegree_C_mul_le _ _).trans ((totalDegree_rename_le _ _).trans (le_of_eq hγ)))
      rw [hN'_i i, numN'_C_mul_arg, numN'_rename_midToFin5, hE_eq, hCs_eq]
    have hh2 : h2 = 0 := by
      have h3 := pderiv_0_pderiv_mid_layerPoly hQ 2
      change pderiv 0 (pderiv 3 (layerPoly P)) = C (β.coeff (Finsupp.single 2 1)) at h3
      rw [hβ_c2, pderiv_layerPoly_weight3, map_sum] at h3
      have hz : ∑ i : Fin 4, pderiv (0 : Fin 5) (layerGrad P (lagW3 i)) = 0 := by
        apply Finset.sum_eq_zero; intro i _
        rw [hG' i, pderiv_C_mul,
          pderiv_rename_of_notMem_range midToFin5 γ (fun k ↦ by fin_cases k <;> decide), mul_zero]
      rw [hz] at h3
      exact (mul_eq_zero.mp (C_eq_zero.mp h3.symm)).resolve_left hκ
    have h3 : pderiv (3 : Fin 4) (numN P (layerGrad P (single4V 0))) = 0 := by
      rw [htype0, pderiv_C_mul, Derivation.leibniz, smul_eq_mul]
      simp [H0, Hss, hh2, Derivation.leibniz, pderiv_X]
    have hd := centreD_dvd_numN_of_pderiv_3_eq_zero hα hβ hγ hβγ (totalDegree_layerGrad_le hQ _) h3
    rw [hD_eq, htype0] at hd
    rcases hd with ⟨Q, hQ'⟩
    have hd' : Hs ∣ C c0_v * (H0 * Hss) := ⟨C κ * Q, by linear_combination hQ'⟩
    exact not_dvd_mul_of_deg_one hHs_deg
      (not_dvd_of_not_associated_deg_one hHs_deg hH0_deg (fun h ↦ hna01 h.symm))
      (not_dvd_of_not_associated_deg_one hHs_deg hHss_deg hna12)
      ((not_dvd_C_mul_iff hc0_ne).mp hd')
  · -- Rule out `Q = Hs * Hs` via `exact_upper_mobius` + `c3 = 0`!
    exfalso
    obtain ⟨c, hc_ne, hN⟩ := hsame_type (Hs * Hs) (Or.inr (Or.inr (Or.inl rfl))) c0_v hc0_ne htype0
    have hcomp0 : numN' P (layerGrad P (lagW3 0)) = C (κ ^ 2 * (c 0)⁻¹) * (H0 * Hss) := by
      have h := numN_complementary hQ hc hΔ_ne 0
      rw [hN 0, hΔ0_eq, hΔ1_eq] at h
      have h1 : C (c 0) * numN' P (layerGrad P (lagW3 0)) = C (κ ^ 2) * (H0 * Hss) :=
        mul_left_cancel₀ (mul_ne_zero hHs_0 hHs_0) (by rw [sq, map_mul]; linear_combination h)
      have h2 := congrArg (C (c 0)⁻¹ * ·) h1
      simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hc_ne 0), map_one, one_mul] at h2
      rw [h2, mul_comm (c 0)⁻¹ (κ ^ 2), mul_assoc]
    have hnotE : ¬ centreE P ∣ numN' P (layerGrad P (lagW3 0)) := by
      rw [hE_eq, hcomp0, not_dvd_C_mul_iff (mul_ne_zero (pow_ne_zero 2 hκ) (inv_ne_zero (hc_ne 0)))]
      exact not_dvd_mul_of_deg_one hHs_deg
        (not_dvd_of_not_associated_deg_one hHs_deg hH0_deg (fun h ↦ hna01 h.symm))
        (not_dvd_of_not_associated_deg_one hHs_deg hHss_deg hna12)
    obtain ⟨_, hr0_ne, hr_eq⟩ := all_c_eq_of_not_dvd_E hQ hc hΔ_ne hndD hndE hc_ne hN hnotE
    have hsum := sum_rCoeff_eq_gamma2 hQ
    simp only [hr_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at hsum
    rw [show (layerGamma P).coeff (Finsupp.single 2 1) = 0 from hc3] at hsum
    exact hr0_ne ((mul_eq_zero.mp hsum).resolve_left (by norm_num))
  · exact hsame_type (Hs * Hss) (Or.inr (Or.inr (Or.inr rfl))) c0_v hc0_ne htype0

private theorem resonant_B_Cs_cycle_setup [CharZero K]
    {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P))
    (hα : layerAlpha P = 0)
    (hβ : (layerBeta P).totalDegree = 1) (hγ : (layerGamma P).totalDegree = 1)
    (hβγ : ¬ Associated (layerBeta P) (layerGamma P))
    (hBCs : Associated (rename Fin.castSucc (layerBeta P)) (rename Fin.succ (layerGamma P))) :
    ∃ (h r h2 κ τ η : K) (aPow : Vertex 4 → K) (Λ : MvPolynomial (Fin 5) K),
      h2 ≠ 0 ∧ r ≠ 0 ∧ τ ≠ 0 ∧ Λ.totalDegree ≤ 1 ∧
      C h2⁻¹ * layerPoly P =
        C (-(r ^ 3)) * (C h - C r * X 2 + X 3) * X 0 +
          (C h - C r * X 1 + X 2) * X 4 + rename midToFin5 (C h2⁻¹ * layerDelta P) ∧
      pderiv 1 (C h2⁻¹ * layerPoly P) = C (-r) * (C h - C r * X 3 + X 4) ∧
      pderiv 3 (C h2⁻¹ * layerPoly P) = C (r ^ 2) * (C h - C r * X 0 + X 1) ∧
      (∀ v : Vertex 4, layerGrad P v =
        C (κ * aPow v * h2) *
          (eval₂Hom C ![X 1, X 2, X 3, X 4, Λ])^[weight v + 1] (C h - C r * X 1 + X 2)) ∧
      (eval₂Hom C ![X 1, X 2, X 3, X 4, Λ])^[5] (C h - C r * X 1 + X 2) =
        C τ * (C h - C r * X 1 + X 2) ∧
      (eval₂Hom C ![X 1, X 2, X 3, X 4, Λ]) (layerPoly P) = C η * layerPoly P ∧
      layerGrad P top4V = C h2 * (C h - C r * X 1 + X 2) := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  set β := layerBeta P
  set γ := layerGamma P
  obtain ⟨κ, hκ, hBCs_eq⟩ := associated_iff_exists_C_mul.mp hBCs.symm
  -- `rename Fin.castSucc β = C κ * rename Fin.succ γ`
  set h0 := γ.coeff 0
  set h1 := γ.coeff (Finsupp.single 0 1)
  set h2 := γ.coeff (Finsupp.single 1 1)
  have hc3 : γ.coeff (Finsupp.single 2 1) = 0 := by
    have hd3 := congrArg (pderiv (3 : Fin 4)) hBCs_eq
    rw [pderiv_3_rename_castSucc, pderiv_C_mul, pderiv_3_rename_succ_affine (le_of_eq hγ),
      ← map_mul] at hd3
    exact (mul_eq_zero.mp (C_eq_zero.mp hd3.symm)).resolve_left hκ
  have hγ_exp : γ = C h0 + C h1 * X 0 + C h2 * X 1 := by
    conv_lhs => rw [eq_affine_of_totalDegree_le_one (le_of_eq hγ), Fin.sum_univ_three]
    simp [h0, h1, h2, hc3]; ring
  have hβ_exp : β = C κ * (C h0 + C h1 * X 1 + C h2 * X 2) := by
    apply rename_injective (Fin.castSucc : Fin 3 → Fin 4) (Fin.castSucc_injective 3)
    rw [hBCs_eq, hγ_exp]; simp
  have hβ_c2 : β.coeff (Finsupp.single 2 1) = κ * h2 := by
    apply C_injective (σ := Fin 3) (R := K)
    rw [← pderiv_eq_C_of_totalDegree_le_one (le_of_eq hβ), hβ_exp]
    simp [Derivation.leibniz, pderiv_X]
  set H0 : R4 K := C h0 + C h1 * X 0 + C h2 * X 1
  set Hs : R4 K := C h0 + C h1 * X 1 + C h2 * X 2
  set Hss : R4 K := C h0 + C h1 * X 2 + C h2 * X 3
  have hh_deg : (C h0 + C h1 * X 0 + C h2 * X 1 : MvPolynomial (Fin 3) K).totalDegree = 1 :=
    hγ_exp ▸ hγ
  obtain ⟨hH0_deg, hHs_deg, hHss_deg, _, _, _⟩ := triple_shift_nonassoc hh_deg
  have hHs_0 := ne_zero_of_totalDegree_eq_one hHs_deg
  have hHss_0 := ne_zero_of_totalDegree_eq_one hHss_deg
  have hC0_eq : rename Fin.castSucc γ = H0 := by rw [hγ_exp]; simp [H0]
  have hCs_eq : rename Fin.succ γ = Hs := by rw [hγ_exp]; simp [Hs]
  have hB0_eq : rename Fin.castSucc β = C κ * Hs := by rw [hβ_exp]; simp [Hs]
  have hBs_eq : rename Fin.succ β = C κ * Hss := by rw [hβ_exp]; simp [Hss]
  have hΔ_eq : layerDisc P = -(β * γ) := by simp [layerDisc, hα, β, γ]
  have hΔ_ne : layerDisc P ≠ 0 := by
    rw [hΔ_eq]
    exact neg_ne_zero.mpr (mul_ne_zero (ne_zero_of_totalDegree_eq_one hβ)
      (ne_zero_of_totalDegree_eq_one hγ))
  have hD_eq : centreD P = C κ * Hs := by simp [centreD, hα, β, hB0_eq]
  have hE_eq : centreE P = Hs := by simp [centreE, hα, γ, hCs_eq]
  have hΔ0_eq : centreDelta0 P = -(C κ * (Hs * H0)) := by
    simp [centreDelta0, hΔ_eq, hB0_eq, hC0_eq]; ring
  have hΔ1_eq : centreDelta1 P = -(C κ * (Hss * Hs)) := by
    simp [centreDelta1, hΔ_eq, hBs_eq, hCs_eq]; ring
  have hndD : ¬ centreD P ∣ centrePsiNum P := not_centreD_dvd_centrePsiNum hα hβ hγ hβγ
  have hndE : ¬ centreE P ∣ centrePhiNum P := not_centreE_dvd_centrePhiNum hα hβ hγ hβγ
  have hsH0 : shiftPolyHom P H0 = toFF4 Hs := by
    rw [← hC0_eq, shiftPolyHom_rename_castSucc_eq, hCs_eq]
  have hsHs : shiftPolyHom P Hs = toFF4 Hss := by
    have hHs_r : Hs = rename Fin.castSucc (C h0 + C h1 * X 1 + C h2 * X 2) := by simp [Hs]
    rw [hHs_r, shiftPolyHom_rename_castSucc_eq]; simp [Hss]
  have hHs_ff : toFF4 Hs ≠ 0 := (toFF4_ne_zero_iff _).mpr hHs_0
  obtain ⟨c, hc_ne, hN⟩ := resonant_B_Cs_singletons hQ hc hα hβ hγ hβγ hκ hBCs_eq
  -- Explicit affine forms in `Fin 5`
  set Hminus : MvPolynomial (Fin 5) K := C h0 + C h1 * X 0 + C h2 * X 1
  set H_5 : MvPolynomial (Fin 5) K := C h0 + C h1 * X 1 + C h2 * X 2
  set Hs_5 : MvPolynomial (Fin 5) K := C h0 + C h1 * X 2 + C h2 * X 3
  set Hss_5 : MvPolynomial (Fin 5) K := C h0 + C h1 * X 3 + C h2 * X 4
  have hdeg_lin (a b d : K) (i j : Fin 5) :
      (C a + C b * X i + C d * X j : MvPolynomial (Fin 5) K).totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le (by simp) ?_)) ?_)
    · exact (totalDegree_C_mul_le _ _).trans (by simp)
    · exact (totalDegree_C_mul_le _ _).trans (by simp)
  have hH_5_eq : rename midToFin5 γ = H_5 := by rw [hγ_exp]; simp [H_5, midToFin5]
  have hHs_5_eq : rename midToFin5 β = C κ * Hs_5 := by rw [hβ_exp]; simp [Hs_5, midToFin5]
  have hnumN_Hss5 : numN P Hss_5 = C κ * Hs * Hss := by
    rw [numN, hD_eq]
    have h0c : Hss_5.coeff (Finsupp.single 0 1) = 0 := by
      have hs0 : (0 : Fin 5 →₀ ℕ) ≠ Finsupp.single 0 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      have hs3 : (Finsupp.single (3 : Fin 5) 1 : Fin 5 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h ↦ by
        have := congrArg (fun f : Fin 5 →₀ ℕ ↦ f 0) h; simp at this
      have hs4 : (Finsupp.single (4 : Fin 5) 1 : Fin 5 →₀ ℕ) ≠ Finsupp.single 0 1 := fun h ↦ by
        have := congrArg (fun f : Fin 5 →₀ ℕ ↦ f 0) h; simp at this
      simp [Hss_5, coeff_C, coeff_C_mul, coeff_X, hs0, hs3, hs4]
    rw [h0c, map_zero, zero_mul, add_zero]; simp [Hss_5, Hss]
  have hnumN'_Hminus : numN' P Hminus = Hs * H0 := by
    rw [numN', hE_eq]
    have h4c : Hminus.coeff (Finsupp.single 4 1) = 0 := by
      have hs0 : (0 : Fin 5 →₀ ℕ) ≠ Finsupp.single 4 1 := (Finsupp.single_ne_zero.mpr one_ne_zero).symm
      have hs1 : (Finsupp.single (0 : Fin 5) 1 : Fin 5 →₀ ℕ) ≠ Finsupp.single 4 1 := fun h ↦ by
        have := congrArg (fun f : Fin 5 →₀ ℕ ↦ f 4) h; simp at this
      have hs2 : (Finsupp.single (1 : Fin 5) 1 : Fin 5 →₀ ℕ) ≠ Finsupp.single 4 1 := fun h ↦ by
        have := congrArg (fun f : Fin 5 →₀ ℕ ↦ f 4) h; simp at this
      simp [Hminus, coeff_C, coeff_C_mul, coeff_X, hs0, hs1, hs2]
    rw [h4c, map_zero, zero_mul, add_zero]; simp [Hminus, H0]
  have hG_single (i : Fin 4) : layerGrad P (single4V i) = C (c i * κ⁻¹) * Hss_5 := by
    apply numN_inj_affine hΔ_ne hndD (totalDegree_layerGrad_le hQ _)
      ((totalDegree_C_mul_le _ _).trans (hdeg_lin _ _ _ _ _))
    rw [hN i, numN_C_mul_arg, hnumN_Hss5]
    have hκinv : C (c i * κ⁻¹) * C κ = (C (c i) : R4 K) := by
      rw [← map_mul, mul_assoc, inv_mul_cancel₀ hκ, mul_one]
    linear_combination (Hs * Hss) * hκinv.symm
  have hG_lag (i : Fin 4) : layerGrad P (lagW3 i) = C (κ ^ 2 * (c i)⁻¹) * Hminus := by
    apply numN'_inj_affine hΔ_ne hndD (totalDegree_layerGrad_le hQ _)
      ((totalDegree_C_mul_le _ _).trans (hdeg_lin _ _ _ _ _))
    rw [numN'_C_mul_arg, hnumN'_Hminus]
    have h := numN_complementary hQ hc hΔ_ne i
    rw [hN i, hΔ0_eq, hΔ1_eq] at h
    have h1 : C (c i) * numN' P (layerGrad P (lagW3 i)) = C (κ ^ 2) * (Hs * H0) :=
      mul_left_cancel₀ (mul_ne_zero hHs_0 hHss_0) (by rw [sq, map_mul]; linear_combination h)
    have h2 := congrArg (C (c i)⁻¹ * ·) h1
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hc_ne i), map_one, one_mul] at h2
    rw [h2, mul_comm (c i)⁻¹ (κ ^ 2), mul_assoc]
  -- Layer chain rule for `F_1` and `F_3`
  set s1 : K := ∑ i : Fin 4, c i * κ⁻¹
  set s3 : K := ∑ i : Fin 4, κ ^ 2 * (c i)⁻¹
  have hF1 : pderiv 1 (layerPoly P) = C s1 * Hss_5 := by
    rw [pderiv_layerPoly_weight1]
    simp only [hG_single]
    rw [← Finset.sum_mul, ← map_sum]
  have hF3 : pderiv 3 (layerPoly P) = C s3 * Hminus := by
    rw [pderiv_layerPoly_weight3]
    simp only [hG_lag]
    rw [← Finset.sum_mul, ← map_sum]
  have hh1_eq : h1 = s1 * h2 := by
    apply C_injective (σ := Fin 5) (R := K)
    have h := pderiv_4_pderiv_mid_layerPoly hQ 0
    change pderiv 4 (pderiv 1 (layerPoly P)) = C h1 at h
    rw [hF1, pderiv_C_mul] at h
    simp only [Hss_5, map_add, Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul] at h
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (3 : Fin 5) ≠ 4),
      mul_zero, mul_one, add_zero, zero_add, ← map_mul] at h
    exact h.symm
  have hκh2_eq : κ * h2 = s3 * h1 := by
    apply C_injective (σ := Fin 5) (R := K)
    have h := pderiv_0_pderiv_mid_layerPoly hQ 2
    change pderiv 0 (pderiv 3 (layerPoly P)) = C (β.coeff (Finsupp.single 2 1)) at h
    rw [hβ_c2, hF3, pderiv_C_mul] at h
    simp only [Hminus, map_add, Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul] at h
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 5) ≠ 0),
      mul_zero, mul_one, add_zero, zero_add, ← map_mul] at h
    exact h.symm
  have hs1s3_eq : s1 * h1 = s3 * h2 := by
    apply C_injective (σ := Fin 5) (R := K)
    have h := pderiv_comm (3 : Fin 5) 1 (layerPoly P)
    rw [hF1, hF3, pderiv_C_mul, pderiv_C_mul] at h
    simp only [Hss_5, Hminus, map_add, Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul] at h
    simp only [Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (4 : Fin 5) ≠ 3),
      Pi.single_eq_of_ne (by decide : (0 : Fin 5) ≠ 1),
      mul_zero, mul_one, add_zero, zero_add, ← map_mul] at h
    exact h
  have hh2_ne : h2 ≠ 0 := by
    intro hh2
    have hh1 : h1 = 0 := by rw [hh1_eq, hh2, mul_zero]
    have hconst : γ = C h0 := by rw [hγ_exp, hh1, hh2]; simp
    rw [hconst, totalDegree_C] at hγ; exact zero_ne_one hγ
  have hh1_ne : h1 ≠ 0 := by
    intro hh1
    have h0' : κ * h2 = 0 := by rw [hκh2_eq, hh1, mul_zero]
    exact hh2_ne ((mul_eq_zero.mp h0').resolve_left hκ)
  -- Express `h1, s1, κ, s3` in terms of `r := - h1 / h2 ≠ 0`!
  set h : K := h0 / h2
  set r : K := -(h1 / h2)
  have hr_ne : r ≠ 0 := neg_ne_zero.mpr (div_ne_zero hh1_ne hh2_ne)
  have hh1_r : h1 = -(r * h2) := by dsimp [r]; field_simp [hh2_ne]
  have hh0_h : h0 = h * h2 := by dsimp [h]; field_simp [hh2_ne]
  have hs1_r : s1 = -r := mul_right_cancel₀ hh2_ne (by rw [← hh1_eq, hh1_r]; ring)
  have hs3_r : s3 = r ^ 2 := mul_right_cancel₀ hh2_ne (by rw [← hs1s3_eq, hs1_r, hh1_r]; ring)
  have hκ_r : κ = -(r ^ 3) := mul_right_cancel₀ hh2_ne (by rw [hκh2_eq, hs3_r, hh1_r]; ring)
  -- Five-step first-jet cycle in `FF4 K`!
  let a : Fin 4 → K := fun i ↦ c i / κ ^ 2
  have ha_ne (i : Fin 4) : a i ≠ 0 := div_ne_zero (hc_ne i) (pow_ne_zero 2 hκ)
  let aPow : Vertex 4 → K := fun v ↦ ∏ i : Fin 4, if v i = true then a i else 1
  have haPow_ne (v : Vertex 4) : aPow v ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    split_ifs
    · exact ha_ne i
    · exact one_ne_zero
  have haPow_bot : aPow bot4V = 1 := by simp [aPow, bot4V]
  have haPow_insert (v : Vertex 4) (n : Fin 4) (hvn : v n = false) :
      aPow (insert4V n v) = a n * aPow v := by
    dsimp only [aPow]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ n),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ n)]
    have h1 : insert4V n v n = true := by simp [insert4V]
    simp only [h1, hvn, ite_true, Bool.false_eq_true, ite_false, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hin : i ≠ n := (Finset.mem_erase.mp hi).1
    simp [insert4V, hin]
  let gF : Vertex 4 → FF4 K := fun v ↦ eval₂ constFF4 (lowerTuple P) (layerGrad P v)
  let s := layerShift hΔ_ne
  have hgF_step (v : Vertex 4) (n : Fin 4) (hvn : v n = false) :
      gF (insert4V n v) = constFF4 (a n) * s (gF v) := by
    have hjet0 := numN_first_jet hQ hc hΔ_ne v n hvn
    rw [hN n, hΔ1_eq] at hjet0
    have hjet_c : numN' P (layerGrad P v) * C (c n) =
        C κ * numN P (layerGrad P (insert4V n v)) :=
      mul_left_cancel₀ (mul_ne_zero hHs_0 hHss_0) (by linear_combination hjet0)
    have hjet := congrArg (toFF4 (K := K)) hjet_c
    simp only [map_mul] at hjet
    have hκ_ff : toFF4 (C κ) ≠ 0 := (toFF4_ne_zero_iff _).mpr (by simp [hκ])
    dsimp only [gF, s]
    rw [eval_lowerTuple_eq_numN_div hΔ_ne (totalDegree_layerGrad_le hQ (insert4V n v)),
      eval_lowerTuple_eq_numN_div hΔ_ne (totalDegree_layerGrad_le hQ v),
      layerShift_numN_div_D hΔ_ne (totalDegree_layerGrad_le hQ v)]
    have ha_ff : constFF4 (a n) = toFF4 (C (c n)) / (toFF4 (C κ) * toFF4 (C κ)) := by
      simp only [a, sq, constFF4, RingHom.comp_apply, map_div₀, map_mul]
    rw [ha_ff]
    simp only [hD_eq, hE_eq, map_mul]
    field_simp [hκ_ff, hHs_ff]
    linear_combination -hjet
  have hs_H0_1 : s (toFF4 H0) = toFF4 Hs := by
    dsimp only [s]; rw [layerShift_toFF4, hsH0]
  have hs_H0_2 : s (s (toFF4 H0)) = toFF4 Hss := by
    rw [hs_H0_1]; dsimp only [s]; rw [layerShift_toFF4, hsHs]
  have hgF_bot : gF bot4V = constFF4 κ * s (toFF4 H0) := by
    dsimp only [gF]
    rw [eval_lowerTuple_eq_numN_div hΔ_ne (totalDegree_layerGrad_le hQ bot4V),
      numN_bot4V hQ, hD_eq, hs_H0_1]
    have hκHs : toFF4 (C κ * Hs) ≠ 0 := (toFF4_ne_zero_iff _).mpr (mul_ne_zero (by simp [hκ]) hHs_0)
    rw [map_pow, sq, mul_div_cancel_right₀ _ hκHs, map_mul]; rfl
  have hgF_eq (v : Vertex 4) : gF v = constFF4 (κ * aPow v) * s^[weight v + 1] (toFF4 H0) := by
    -- Induction on `weight v`
    suffices ∀ k : ℕ, ∀ w : Vertex 4, weight w = k →
        gF w = constFF4 (κ * aPow w) * s^[k + 1] (toFF4 H0) from this (weight v) v rfl
    intro k
    induction k with
    | zero =>
      intro w hw
      have hw0 : w = bot4V := (weightFin5_eq_zero_iff w).mp (Fin.ext hw)
      subst hw0
      rw [haPow_bot, mul_one]; simpa using hgF_bot
    | succ k ih =>
      intro w hw
      have hpos : 0 < (Finset.univ.filter (fun i : Fin 4 ↦ w i = true)).card := by
        change 0 < weight w; omega
      obtain ⟨n, hn⟩ := Finset.card_pos.mp hpos
      have hwn : w n = true := (Finset.mem_filter.mp hn).2
      let w' : Vertex 4 := update w n false
      have hw'n : w' n = false := by simp [w']
      have hins : insert4V n w' = w := by
        funext i; by_cases hi : i = n
        · subst hi; simp [insert4V, hwn]
        · simp [insert4V, w', hi]
      have hw'_weight : weight w' = k := by
        have hfilt : Finset.univ.filter (fun i : Fin 4 ↦ w i = true) =
            insert n (Finset.univ.filter (fun i : Fin 4 ↦ w' i = true)) := by
          ext i; by_cases hi : i = n
          · subst hi; simp [hwn]
          · simp [w', hi]
        have hnot : n ∉ Finset.univ.filter (fun i : Fin 4 ↦ w' i = true) := by simp [hw'n]
        have hc := congrArg Finset.card hfilt
        rw [Finset.card_insert_of_notMem hnot] at hc
        change weight w = weight w' + 1 at hc; omega
      rw [← hins, hgF_step w' n hw'n, ih w' hw'_weight, map_mul, layerShift_const,
        haPow_insert w' n hw'n]
      simp only [map_mul, Function.iterate_succ_apply']
      ring
  have hgF_top : gF top4V = toFF4 H0 := by
    dsimp only [gF]
    rw [eval_lowerTuple_eq_numN_div hΔ_ne (totalDegree_layerGrad_le hQ top4V),
      numN_top4V hQ, hΔ0_eq, hD_eq]
    have hκ_ff : toFF4 (C κ) ≠ 0 := (toFF4_ne_zero_iff _).mpr (by simp [hκ])
    simp only [neg_neg, map_mul]
    field_simp [hκ_ff, hHs_ff]
  set τ : K := (κ * aPow top4V)⁻¹
  have hτ_ne : τ ≠ 0 := inv_ne_zero (mul_ne_zero hκ (haPow_ne top4V))
  have hs5_H0 : s^[5] (toFF4 H0) = constFF4 τ * toFF4 H0 := by
    have htop := hgF_eq top4V
    have hw4 : weight (top4V : Vertex 4) = 4 := by decide
    rw [hw4, hgF_top] at htop
    have h1 := congrArg (constFF4 τ * ·) htop
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (mul_ne_zero hκ (haPow_ne top4V)),
      map_one, one_mul] at h1
    exact h1.symm
  -- Build the affine forward solve `Λ` from a pair gradient `v2 = insert4V 1 (single4V 0)`!
  let v2 : Vertex 4 := insert4V 1 (single4V 0)
  have hv2_w : weight v2 = 2 := by decide
  let M3 : MvPolynomial (Fin 5) K := C (κ * aPow v2)⁻¹ * layerGrad P v2
  have hM3_deg : M3.totalDegree ≤ 1 := (totalDegree_C_mul_le _ _).trans (totalDegree_layerGrad_le hQ v2)
  have hM3_eval : eval₂ constFF4 (lowerTuple P) M3 = s^[3] (toFF4 H0) := by
    simp only [M3, eval₂_mul, eval₂_C]
    have h := hgF_eq v2
    rw [hv2_w] at h
    change constFF4 (κ * aPow v2)⁻¹ * gF v2 = _
    rw [h, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (mul_ne_zero hκ (haPow_ne v2)), map_one, one_mul]
  have hs3_H0 : s^[3] (toFF4 H0) = constFF4 h0 + constFF4 h1 * toFF4 (X 3) + constFF4 h2 * centrePhi P := by
    change s (s (s (toFF4 H0))) = _
    rw [hs_H0_2]; dsimp only [s]; rw [layerShift_toFF4]
    simp [Hss, shiftPolyHom, constFF4]
  let Λ : MvPolynomial (Fin 5) K := C h2⁻¹ * (M3 - C h0 - C h1 * X 4)
  have hΛ_deg : Λ.totalDegree ≤ 1 := by
    refine (totalDegree_C_mul_le _ _).trans ?_
    refine (totalDegree_sub _ _).trans (max_le ?_ ((totalDegree_C_mul_le _ _).trans (by simp)))
    exact (totalDegree_sub _ _).trans (max_le hM3_deg (by simp))
  have hΛ_eval : eval₂ constFF4 (lowerTuple P) Λ = centrePhi P := by
    simp only [Λ, eval₂_mul, eval₂_sub, eval₂_C, eval₂_X, hM3_eval, hs3_H0]
    have hx4 : lowerTuple P 4 = toFF4 (X 3) := rfl
    rw [hx4]
    have hh2_ff : constFF4 h2 ≠ 0 := by
      intro h0'; exact hh2_ne (C_eq_zero.mp ((toFF4_eq_zero_iff _).mp h0'))
    have hinv : constFF4 h2⁻¹ * constFF4 h2 = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hh2_ne, map_one]
    linear_combination (centrePhi P) * hinv
  -- `Λ₀ ≠ 0` because `centreE P ∤ centrePhiNum P`
  set Λ₀ : K := Λ.coeff (Finsupp.single 0 1)
  have hΛ₀_ne : Λ₀ ≠ 0 := by
    intro h0'
    have hsplit := totalDegree_le_one_eq_add_C_mul_X hΛ_deg
    rw [show Λ.coeff (Finsupp.single 0 1) = 0 from h0', map_zero, zero_mul, add_zero] at hsplit
    set L4 : R4 K := eval₂ C (Fin.cons 0 X) Λ
    have hev : eval₂ constFF4 (lowerTuple P) Λ = toFF4 L4 := by
      conv_lhs => rw [hsplit]
      rw [eval₂_rename]
      have hR : toFF4 L4 = eval₂ constFF4 (toFF4 ∘ X) L4 := by
        conv_lhs => rw [← eval₂_C_X L4]
        exact hom_eval₂ L4 C toFF4 X
      rw [hR]
      congr 1; funext i; fin_cases i <;> rfl
    rw [hev, centrePhi] at hΛ_eval
    have hE_ff : toFF4 (centreE P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreE_ne_zero hΔ_ne)
    have hmul : toFF4 (centreE P * L4) = toFF4 (centrePhiNum P) := by
      rw [map_mul, mul_comm, ← eq_div_iff hE_ff]; exact hΛ_eval
    exact hndE ⟨L4, (toFF4_injective hmul).symm⟩
  -- Define `pullA` and `pullA0`
  let pullA : MvPolynomial (Fin 5) K →+* MvPolynomial (Fin 5) K :=
    eval₂Hom C ![X 1, X 2, X 3, X 4, Λ]
  let Λ_lin : MvPolynomial (Fin 5) K := ∑ i : Fin 5, C (Λ.coeff (Finsupp.single i 1)) * X i
  have hΛ_split : Λ = C (Λ.coeff 0) + Λ_lin := eq_affine_of_totalDegree_le_one hΛ_deg
  have hΛ_lin_hom : Λ_lin.IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ ↦ by simpa using (isHomogeneous_C _ _).mul (isHomogeneous_X K i)
  let pullA0 : MvPolynomial (Fin 5) K →+* MvPolynomial (Fin 5) K :=
    eval₂Hom C ![X 1, X 2, X 3, X 4, Λ_lin]
  obtain ⟨hpullA_deg1, hpullA_hc1, hpullA_hc2⟩ := pullA_homog_parts hΛ_split hΛ_lin_hom
  -- `pullA` intertwines `eval₂ constFF4 (lowerTuple P)` with `s = layerShift hΔ_ne`!
  have hpullA_lower (Q : MvPolynomial (Fin 5) K) :
      eval₂ constFF4 (lowerTuple P) (pullA Q) = s (eval₂ constFF4 (lowerTuple P) Q) := by
    rw [layerShift_eval_lowerTuple]
    dsimp only [pullA]
    rw [coe_eval₂Hom]
    change (eval₂Hom constFF4 (lowerTuple P)) (eval₂ C ![X 1, X 2, X 3, X 4, Λ] Q) = _
    rw [hom_eval₂ Q C (eval₂Hom constFF4 (lowerTuple P)) ![X 1, X 2, X 3, X 4, Λ]]
    congr 1
    · ext a; simp
    · funext i; fin_cases i
      · simp [lowerTuple, upperTuple]
      · simp [lowerTuple, upperTuple]
      · simp [lowerTuple, upperTuple]
      · simp [lowerTuple, upperTuple]
      · simpa [upperTuple] using hΛ_eval
  have hpullA_iter_lower (k : ℕ) (Q : MvPolynomial (Fin 5) K) :
      eval₂ constFF4 (lowerTuple P) (pullA^[k] Q) = s^[k] (eval₂ constFF4 (lowerTuple P) Q) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hpullA_lower, ih]
  have hpullA_iter_deg1 (k : ℕ) {Q : MvPolynomial (Fin 5) K} (hQ1 : Q.totalDegree ≤ 1) :
      (pullA^[k] Q).totalDegree ≤ 1 := by
    induction k with
    | zero => exact hQ1
    | succ k ih => rw [Function.iterate_succ_apply']; exact hpullA_deg1 _ ih
  -- Injectivity of `eval₂ constFF4 (lowerTuple P)` on affine forms
  have hlower_inj {G₁ G₂ : MvPolynomial (Fin 5) K} (h1 : G₁.totalDegree ≤ 1) (h2 : G₂.totalDegree ≤ 1)
      (heq : eval₂ constFF4 (lowerTuple P) G₁ = eval₂ constFF4 (lowerTuple P) G₂) : G₁ = G₂ := by
    rw [eval_lowerTuple_eq_numN_div hΔ_ne h1, eval_lowerTuple_eq_numN_div hΔ_ne h2] at heq
    have hD_ff : toFF4 (centreD P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreD_ne_zero hΔ_ne)
    have hN_eq : numN P G₁ = numN P G₂ :=
      toFF4_injective (by
        have h := congrArg (· * toFF4 (centreD P)) heq
        rwa [div_mul_cancel₀ _ hD_ff, div_mul_cancel₀ _ hD_ff] at h)
    exact numN_inj_affine hΔ_ne hndD h1 h2 hN_eq
  have hH_5_deg : H_5.totalDegree ≤ 1 := hdeg_lin _ _ _ _ _
  have hH_5_lower : eval₂ constFF4 (lowerTuple P) H_5 = toFF4 H0 := by
    simp [H_5, H0, lowerTuple, constFF4]
  -- Exact polynomial identities: `layerGrad P v = C (κ * aPow v) * pullA^[weight v + 1] H_5`
  -- and `pullA^[5] H_5 = C τ * H_5`!
  have hG_cycle (v : Vertex 4) :
      layerGrad P v = C (κ * aPow v) * pullA^[weight v + 1] H_5 := by
    apply hlower_inj (totalDegree_layerGrad_le hQ v)
      ((totalDegree_C_mul_le _ _).trans (hpullA_iter_deg1 _ hH_5_deg))
    rw [eval₂_mul, eval₂_C, hpullA_iter_lower, hH_5_lower]
    exact hgF_eq v
  have hH_cycle : pullA^[5] H_5 = C τ * H_5 := by
    apply hlower_inj (hpullA_iter_deg1 5 hH_5_deg) ((totalDegree_C_mul_le _ _).trans hH_5_deg)
    rw [hpullA_iter_lower, eval₂_mul, eval₂_C, hH_5_lower, hs5_H0]
  -- Equation (8): `pullA (layerPoly P) = C η * layerPoly P`, where `η = Λ₀ / κ ≠ 0`!
  set η : K := Λ₀ / κ
  have hη_ne : η ≠ 0 := div_ne_zero hΛ₀_ne hκ
  have hF_decomp : layerPoly P =
      C κ * Hs_5 * X 0 + H_5 * X 4 + rename midToFin5 (layerDelta P) := by
    rw [layerPoly_eq_decomp hQ, hα, map_zero, zero_mul, zero_mul, zero_add, hHs_5_eq, hH_5_eq]
  have hpullA_F : pullA (layerPoly P) = C η * layerPoly P := by
    -- Show `R := pullA (layerPoly P) - C η * layerPoly P` has `degreeOf 0 = 0`,
    -- hence `R = rename Fin.succ R4`, and evaluate at `lowerTuple P` to get `0`!
    set R : MvPolynomial (Fin 5) K := pullA (layerPoly P) - C η * layerPoly P
    have hΛ_rest_eq : Λ = C Λ₀ * X 0 + rename Fin.succ (eval₂ C (Fin.cons 0 X) Λ) := by
      have h := totalDegree_le_one_eq_add_C_mul_X hΛ_deg
      rw [add_comm (rename Fin.succ _) _] at h; exact h
    set Λr : R4 K := eval₂ C (Fin.cons 0 X) Λ
    have hpull_mid (q : MvPolynomial (Fin 3) K) :
        pullA (rename midToFin5 q) = rename Fin.succ (rename Fin.succ q) := by
      dsimp only [pullA]
      rw [coe_eval₂Hom, eval₂_rename, rename_rename, rename_eq_eval₂]
      congr 1; funext i; fin_cases i <;> rfl
    have hR_succ : ∃ R4p : R4 K, R = rename Fin.succ R4p := by
      refine ⟨rename Fin.succ β * X 0 + rename Fin.succ γ * Λr + rename Fin.succ (layerDelta P) -
        C η * (rename Fin.castSucc γ * X 3 + rename Fin.castSucc (layerDelta P)), ?_⟩
      dsimp only [R]
      rw [layerPoly_eq_decomp hQ, hα, map_zero, zero_mul, zero_mul, zero_add]
      simp only [map_add, map_mul, hpull_mid]
      have hpX0 : pullA (X 0) = X 1 := by simp [pullA]
      have hpX4 : pullA (X 4) = Λ := by simp [pullA]
      rw [hpX0, hpX4, hΛ_rest_eq]
      have hmid_succ (q : MvPolynomial (Fin 3) K) :
          rename midToFin5 q = rename Fin.succ (rename Fin.castSucc q) := by
        rw [rename_rename]; rfl
      have hX0_s : (X 1 : MvPolynomial (Fin 5) K) = rename Fin.succ (X 0) := by simp
      have hX4_s : (X 4 : MvPolynomial (Fin 5) K) = rename Fin.succ (X 3) := by simp
      have hηκ : C η * C κ = (C Λ₀ : MvPolynomial (Fin 5) K) := by
        rw [← map_mul, show η * κ = Λ₀ by dsimp [η]; field_simp [hκ]]
      have hβ_mid : rename midToFin5 β = C κ * rename Fin.succ (rename Fin.succ γ) := by
        rw [hmid_succ, hB0_eq, ← hCs_eq, map_mul, rename_C]
      simp only [map_sub, map_add, map_mul, rename_C, ← hmid_succ, ← hX0_s, ← hX4_s]
      rw [hβ_mid]
      linear_combination (rename Fin.succ (rename Fin.succ γ) * X 0) * hηκ.symm
    obtain ⟨R4p, hR4p⟩ := hR_succ
    have hR_eval : eval₂ constFF4 (lowerTuple P) R = 0 := by
      dsimp only [R]
      rw [eval₂_sub, eval₂_mul, eval₂_C, hpullA_lower, eval_layerPoly_lowerTuple hQ hΔ_ne,
        map_zero, mul_zero, sub_self]
    have hR4p_eval : eval₂ constFF4 (lowerTuple P) (rename Fin.succ R4p) = toFF4 R4p := by
      rw [eval₂_rename]
      have hR : toFF4 R4p = eval₂ constFF4 (toFF4 ∘ X) R4p := by
        conv_lhs => rw [← eval₂_C_X R4p]
        exact hom_eval₂ R4p C toFF4 X
      rw [hR]
      congr 1; funext i; fin_cases i <;> rfl
    rw [hR4p, hR4p_eval] at hR_eval
    have hR4p0 : R4p = 0 := toFF4_injective (by rw [hR_eval, map_zero])
    exact sub_eq_zero.mp (by rw [show pullA (layerPoly P) - C η * layerPoly P = R from rfl,
      hR4p, hR4p0, map_zero])
  -- Package normalized cycle equations for Sections 6–7
  set F_n : MvPolynomial (Fin 5) K := C h2⁻¹ * layerPoly P
  set δ_n : MvPolynomial (Fin 3) K := C h2⁻¹ * layerDelta P
  set H_n5 : MvPolynomial (Fin 5) K := C h - C r * X 1 + X 2
  set H_ns5 : MvPolynomial (Fin 5) K := C h - C r * X 2 + X 3
  set H_nss5 : MvPolynomial (Fin 5) K := C h - C r * X 3 + X 4
  set H_nminus : MvPolynomial (Fin 5) K := C h - C r * X 0 + X 1
  have hH_n5_eq : C h2⁻¹ * H_5 = H_n5 := by
    dsimp only [H_5, H_n5]; rw [hh0_h, hh1_r]
    simp only [map_neg, map_mul]
    have hi : C h2⁻¹ * C h2 = (1 : MvPolynomial (Fin 5) K) := by
      rw [← map_mul, inv_mul_cancel₀ hh2_ne, map_one]
    linear_combination (C h - C r * X 1 + X 2) * hi
  have hH_ns5_eq : C h2⁻¹ * Hs_5 = H_ns5 := by
    dsimp only [Hs_5, H_ns5]; rw [hh0_h, hh1_r]
    simp only [map_neg, map_mul]
    have hi : C h2⁻¹ * C h2 = (1 : MvPolynomial (Fin 5) K) := by
      rw [← map_mul, inv_mul_cancel₀ hh2_ne, map_one]
    linear_combination (C h - C r * X 2 + X 3) * hi
  have hH_nss5_eq : C h2⁻¹ * Hss_5 = H_nss5 := by
    dsimp only [Hss_5, H_nss5]; rw [hh0_h, hh1_r]
    simp only [map_neg, map_mul]
    have hi : C h2⁻¹ * C h2 = (1 : MvPolynomial (Fin 5) K) := by
      rw [← map_mul, inv_mul_cancel₀ hh2_ne, map_one]
    linear_combination (C h - C r * X 3 + X 4) * hi
  have hH_nminus_eq : C h2⁻¹ * Hminus = H_nminus := by
    dsimp only [Hminus, H_nminus]; rw [hh0_h, hh1_r]
    simp only [map_neg, map_mul]
    have hi : C h2⁻¹ * C h2 = (1 : MvPolynomial (Fin 5) K) := by
      rw [← map_mul, inv_mul_cancel₀ hh2_ne, map_one]
    linear_combination (C h - C r * X 0 + X 1) * hi
  have hFn_decomp : F_n = C (-(r ^ 3)) * H_ns5 * X 0 + H_n5 * X 4 + rename midToFin5 δ_n := by
    dsimp only [F_n, δ_n]
    rw [hF_decomp, mul_add, mul_add, map_mul, rename_C, hκ_r]
    linear_combination (C (-(r ^ 3)) * X 0) * hH_ns5_eq + X 4 * hH_n5_eq
  have hFn_p1 : pderiv 1 F_n = C (-r) * H_nss5 := by
    rw [show F_n = C h2⁻¹ * layerPoly P from rfl, pderiv_C_mul, hF1, hs1_r]
    linear_combination C (-r) * hH_nss5_eq
  have hFn_p3 : pderiv 3 F_n = C (r ^ 2) * H_nminus := by
    rw [show F_n = C h2⁻¹ * layerPoly P from rfl, pderiv_C_mul, hF3, hs3_r]
    linear_combination C (r ^ 2) * hH_nminus_eq
  have hiter_C (k : ℕ) (a : K) (q : MvPolynomial (Fin 5) K) :
      pullA^[k] (C a * q) = C a * pullA^[k] q := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_mul,
        show pullA (C a) = C a by simp [pullA]]
  have hH5_from_Hn5 : H_5 = C h2 * H_n5 := by
    rw [← hH_n5_eq, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hh2_ne, map_one, one_mul]
  have hHn_cycle : pullA^[5] H_n5 = C τ * H_n5 := by
    rw [← hH_n5_eq, hiter_C, hH_cycle]; ring
  have hG_cycle_n (v : Vertex 4) :
      layerGrad P v = C (κ * aPow v * h2) * pullA^[weight v + 1] H_n5 := by
    rw [hG_cycle v, hH5_from_Hn5, hiter_C]; simp only [map_mul]; ring
  have hH_top : layerGrad P top4V = C h2 * H_n5 := by
    rw [layerGrad_top4V hQ, hα, map_zero, zero_mul, zero_add, hH_5_eq, hH5_from_Hn5]
  exact ⟨h, r, h2, κ, τ, η, aPow, Λ, hh2_ne, hr_ne, hτ_ne, hΛ_deg,
    hFn_decomp, hFn_p1, hFn_p3, hG_cycle_n, hHn_cycle, hpullA_F, hH_top⟩

private theorem resonant_B_Cs_delta_and_nondeg [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    {h r h2 τ η : K} {Λ : MvPolynomial (Fin 5) K}
    (hr_ne : r ≠ 0) (hΛ_deg : Λ.totalDegree ≤ 1)
    (hFn_decomp : C h2⁻¹ * layerPoly P =
      C (-(r ^ 3)) * (C h - C r * X 2 + X 3) * X 0 +
        (C h - C r * X 1 + X 2) * X 4 + rename midToFin5 (C h2⁻¹ * layerDelta P))
    (hFn_p1 : pderiv 1 (C h2⁻¹ * layerPoly P) = C (-r) * (C h - C r * X 3 + X 4))
    (hFn_p3 : pderiv 3 (C h2⁻¹ * layerPoly P) = C (r ^ 2) * (C h - C r * X 0 + X 1))
    (hHn_cycle : (eval₂Hom C ![X 1, X 2, X 3, X 4, Λ])^[5] (C h - C r * X 1 + X 2) =
      C τ * (C h - C r * X 1 + X 2))
    (hpullA_F : (eval₂Hom C ![X 1, X 2, X 3, X 4, Λ]) (layerPoly P) = C η * layerPoly P) :
    ∃ t ell d_c : K,
      C h2⁻¹ * layerDelta P =
        C (r ^ 2) * X 0 * X 2 - C (r * h) * X 0 + C (r ^ 2 * h) * X 2 +
          C t * X 1 ^ 2 + C ell * X 1 + C d_c ∧
      t + r ^ 2 ≠ 0 := by
  set F_n : MvPolynomial (Fin 5) K := C h2⁻¹ * layerPoly P
  set δ_n : MvPolynomial (Fin 3) K := C h2⁻¹ * layerDelta P
  set H_n5 : MvPolynomial (Fin 5) K := C h - C r * X 1 + X 2
  set H_ns5 : MvPolynomial (Fin 5) K := C h - C r * X 2 + X 3
  set H_nss5 : MvPolynomial (Fin 5) K := C h - C r * X 3 + X 4
  set H_nminus : MvPolynomial (Fin 5) K := C h - C r * X 0 + X 1
  let pullA : MvPolynomial (Fin 5) K →+* MvPolynomial (Fin 5) K :=
    eval₂Hom C ![X 1, X 2, X 3, X 4, Λ]
  let Λ_lin : MvPolynomial (Fin 5) K := ∑ i : Fin 5, C (Λ.coeff (Finsupp.single i 1)) * X i
  have hΛ_split : Λ = C (Λ.coeff 0) + Λ_lin := eq_affine_of_totalDegree_le_one hΛ_deg
  have hΛ_lin_hom : Λ_lin.IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ ↦ by simpa using (isHomogeneous_C _ _).mul (isHomogeneous_X K i)
  let pullA0 : MvPolynomial (Fin 5) K →+* MvPolynomial (Fin 5) K :=
    eval₂Hom C ![X 1, X 2, X 3, X 4, Λ_lin]
  obtain ⟨hpullA_deg1, hpullA_hc1, hpullA_hc2⟩ := pullA_homog_parts hΛ_split hΛ_lin_hom
  have hpullA_iter_deg1 (k : ℕ) {Q : MvPolynomial (Fin 5) K} (hQ1 : Q.totalDegree ≤ 1) :
      (pullA^[k] Q).totalDegree ≤ 1 := by
    induction k with
    | zero => exact hQ1
    | succ k ih => rw [Function.iterate_succ_apply']; exact hpullA_deg1 _ ih
  have hHn5_deg : H_n5.totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le (by simp) ?_)) (by simp))
    exact (totalDegree_C_mul_le _ _).trans (by simp)
  have hmid_inj : Injective midToFin5 := by
    intro a b hab; fin_cases a <;> fin_cases b <;> first | rfl | exact absurd (congrArg Fin.val hab) (by decide)
  have hδn_p0 : pderiv 0 δ_n = C (-(r * h)) + C (r ^ 2) * X 2 := by
    apply rename_injective midToFin5 hmid_inj
    have h1 : pderiv 1 F_n = C (-r) * X 4 + rename midToFin5 (pderiv 0 δ_n) := by
      rw [hFn_decomp, map_add, map_add]
      have h1a : pderiv (1 : Fin 5) (C (-(r ^ 3)) * H_ns5 * X 0) = 0 := by
        simp [H_ns5, Derivation.leibniz, pderiv_X]
      have h1b : pderiv (1 : Fin 5) (H_n5 * X 4) = C (-r) * X 4 := by
        simp [H_n5, Derivation.leibniz, pderiv_X]; ring
      have h1c : pderiv (1 : Fin 5) (rename midToFin5 δ_n) = rename midToFin5 (pderiv 0 δ_n) :=
        pderiv_rename_of_injective hmid_inj 0 δ_n
      rw [h1a, h1b, h1c, zero_add]
    rw [hFn_p1] at h1
    have h1' : rename midToFin5 (pderiv 0 δ_n) = C (-r) * H_nss5 - C (-r) * X 4 := by
      linear_combination -h1
    rw [h1']; dsimp only [H_nss5]
    have h23 : ((Fin.succ (2 : Fin 3)).castSucc : Fin 5) = 3 := rfl
    simp only [map_add, map_mul, map_neg, map_pow, rename_C, rename_X, midToFin5, h23]; ring
  have hδn_p2 : pderiv 2 δ_n = C (r ^ 2 * h) + C (r ^ 2) * X 0 := by
    apply rename_injective midToFin5 hmid_inj
    have h3 : pderiv 3 F_n = C (-(r ^ 3)) * X 0 + rename midToFin5 (pderiv 2 δ_n) := by
      rw [hFn_decomp, map_add, map_add]
      have h3a : pderiv (3 : Fin 5) (C (-(r ^ 3)) * H_ns5 * X 0) = C (-(r ^ 3)) * X 0 := by
        simp [H_ns5, Derivation.leibniz, pderiv_X]; ring
      have h3b : pderiv (3 : Fin 5) (H_n5 * X 4) = 0 := by
        simp [H_n5, Derivation.leibniz, pderiv_X]
      have h3c : pderiv (3 : Fin 5) (rename midToFin5 δ_n) = rename midToFin5 (pderiv 2 δ_n) :=
        pderiv_rename_of_injective hmid_inj 2 δ_n
      rw [h3a, h3b, h3c, add_zero]
    rw [hFn_p3] at h3
    have h3' : rename midToFin5 (pderiv 2 δ_n) = C (r ^ 2) * H_nminus - C (-(r ^ 3)) * X 0 := by
      linear_combination -h3
    rw [h3']; dsimp only [H_nminus]
    have h01 : ((Fin.succ (0 : Fin 3)).castSucc : Fin 5) = 1 := rfl
    simp only [map_add, map_mul, map_neg, map_pow, rename_C, rename_X, midToFin5, h01]; ring
  -- Integrate `δ_n` using `eq_quad_X1_of_pderiv_0_2_eq_zero`!
  set δ_base : MvPolynomial (Fin 3) K :=
    C (r ^ 2) * X 0 * X 2 - C (r * h) * X 0 + C (r ^ 2 * h) * X 2
  have hδrem_deg : (δ_n - δ_base).totalDegree ≤ 2 := by
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_C_mul_le _ _).trans (totalDegree_layerDelta_le hQ)) ?_)
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)
    · exact (totalDegree_mul _ _).trans (by
        have h1 : (C (r ^ 2) * X 0 : MvPolynomial (Fin 3) K).totalDegree ≤ 1 :=
          (totalDegree_C_mul_le _ _).trans (by simp)
        have h2 : (X 2 : MvPolynomial (Fin 3) K).totalDegree ≤ 1 := by simp
        omega)
    · exact (totalDegree_C_mul_le _ _).trans (by simp)
    · exact (totalDegree_C_mul_le _ _).trans (by simp)
  have hδrem_p0 : pderiv 0 (δ_n - δ_base) = 0 := by
    rw [map_sub, hδn_p0]
    simp only [δ_base, map_add, map_sub, Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul]
    simp; ring
  have hδrem_p2 : pderiv 2 (δ_n - δ_base) = 0 := by
    rw [map_sub, hδn_p2]
    simp only [δ_base, map_add, map_sub, Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul]
    simp; ring
  obtain ⟨t, ell, d_c, hδrem_eq⟩ := eq_quad_X1_of_pderiv_0_2_eq_zero hδrem_deg hδrem_p0 hδrem_p2
  have hδn_eq : δ_n = C (r ^ 2) * X 0 * X 2 - C (r * h) * X 0 + C (r ^ 2 * h) * X 2 +
      C t * X 1 ^ 2 + C ell * X 1 + C d_c := by
    linear_combination hδrem_eq
  -- Explicit formula for `F_n` and its degree-2 homogeneous component `Q_F`!
  set Q_F : MvPolynomial (Fin 5) K :=
    C (r ^ 4) * X 0 * X 2 - C (r ^ 3) * X 0 * X 3 - C r * X 1 * X 4 +
      X 2 * X 4 + C (r ^ 2) * X 1 * X 3 + C t * X 2 ^ 2
  have hFn_deg : F_n.totalDegree ≤ 2 :=
    (totalDegree_C_mul_le _ _).trans ((totalDegree_rename_le _ _).trans hQ.2)
  have hFn_full : F_n = Q_F +
      (C (-(r ^ 3 * h)) * X 0 - C (r * h) * X 1 + C ell * X 2 + C (r ^ 2 * h) * X 3 +
        C h * X 4 + C d_c) := by
    have h01 : ((Fin.succ (0 : Fin 3)).castSucc : Fin 5) = 1 := rfl
    have h12 : ((Fin.succ (1 : Fin 3)).castSucc : Fin 5) = 2 := rfl
    have h23 : ((Fin.succ (2 : Fin 3)).castSucc : Fin 5) = 3 := rfl
    rw [hFn_decomp, hδn_eq]
    simp only [H_ns5, H_n5, map_add, map_sub, map_mul, map_pow, map_neg,
      rename_C, rename_X, midToFin5, Q_F, h01, h12, h23]
    ring
  have hQF_hom : Q_F.IsHomogeneous 2 := by
    have hXX (c : K) (i j : Fin 5) : (C c * X i * X j : MvPolynomial (Fin 5) K).IsHomogeneous 2 := by
      simpa using ((isHomogeneous_C _ _).mul (isHomogeneous_X K i)).mul (isHomogeneous_X K j)
    have hX2 (c : K) (i : Fin 5) : (C c * X i ^ 2 : MvPolynomial (Fin 5) K).IsHomogeneous 2 := by
      rw [sq, ← mul_assoc]; exact hXX c i i
    have h24 : (X 2 * X 4 : MvPolynomial (Fin 5) K).IsHomogeneous 2 := by
      simpa using (isHomogeneous_X K (2 : Fin 5)).mul (isHomogeneous_X K 4)
    exact ((((hXX _ 0 2).sub (hXX _ 0 3)).sub (hXX _ 1 4)).add h24 |>.add (hXX _ 1 3)).add (hX2 _ 2)
  have hQF_eq : homogeneousComponent 2 F_n = Q_F := by
    rw [hFn_full, map_add, homogeneousComponent_self_of_isHomogeneous hQF_hom]
    have hrem : (C (-(r ^ 3 * h)) * X 0 - C (r * h) * X 1 + C ell * X 2 + C (r ^ 2 * h) * X 3 +
        C h * X 4 + C d_c : MvPolynomial (Fin 5) K).totalDegree ≤ 1 := by
      refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le
        ((totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le
          ((totalDegree_sub _ _).trans (max_le
            ((totalDegree_C_mul_le _ _).trans (by simp))
            ((totalDegree_C_mul_le _ _).trans (by simp))))
          ((totalDegree_C_mul_le _ _).trans (by simp))))
        ((totalDegree_C_mul_le _ _).trans (by simp))))
      ((totalDegree_C_mul_le _ _).trans (by simp)))) (by simp))
    rw [homogeneousComponent_eq_zero 2 _ (Nat.lt_of_le_of_lt hrem (by decide)), add_zero]
  have hpullA_Fn : pullA F_n = C η * F_n := by
    dsimp only [F_n]; rw [map_mul, show pullA (C h2⁻¹) = C h2⁻¹ by simp [pullA], hpullA_F]; ring
  -- Section 6: Exclude the singular-Hessian case `t + r ^ 2 = 0`!
  have ht_ne : t + r ^ 2 ≠ 0 := by
    intro htr
    have ht_eq : t = -(r ^ 2) := by linear_combination htr
    let l0 : MvPolynomial (Fin 5) K := X 1 - C r * X 0
    let l1 : MvPolynomial (Fin 5) K := X 2 - C r * X 1
    let l2 : MvPolynomial (Fin 5) K := X 3 - C r * X 2
    let l3 : MvPolynomial (Fin 5) K := X 4 - C r * X 3
    have hQF_l : Q_F = l1 * l3 + C r * l1 * l2 + C (r ^ 2) * l0 * l2 := by
      dsimp only [Q_F, l0, l1, l2, l3]
      rw [ht_eq]; simp only [map_neg, map_pow]; ring
    have hpull0_QF : pullA0 Q_F = C η * Q_F := by
      have h := congrArg (homogeneousComponent 2) hpullA_Fn
      rw [hpullA_hc2 F_n hFn_deg, hQF_eq] at h
      have hR : homogeneousComponent 2 (C η * F_n) = C η * Q_F := by
        rw [← hQF_eq, ← smul_eq_C_mul, map_smul, smul_eq_C_mul]
      rw [hR] at h; exact h
    have hp0_l0 : pullA0 l0 = l1 := by simp [pullA0, l0, l1]
    have hp0_l1 : pullA0 l1 = l2 := by simp [pullA0, l1, l2]
    have hp0_l2 : pullA0 l2 = l3 := by simp [pullA0, l2, l3]
    set L3 := pullA0 l3
    rw [hQF_l] at hpull0_QF
    simp only [map_add, map_mul, show ∀ a : K, pullA0 (C a) = C a from fun a ↦ by simp [pullA0],
      hp0_l0, hp0_l1, hp0_l2] at hpull0_QF
    have hrearr : l2 * (L3 + C r * l3 - C (η * r) * l1 - C (η * r ^ 2) * l0) =
        C (η - r ^ 2) * (l1 * l3) := by
      simp only [map_sub, map_mul]; linear_combination hpull0_QF
    -- Show `l1, l2, l3` have degree 1 and `l2` is non-associate to `l1` and `l3`
    have hl_deg (i j : Fin 5) (hij : i ≠ j) : (X i - C r * X j : MvPolynomial (Fin 5) K).totalDegree = 1 := by
      apply le_antisymm
      · exact (totalDegree_sub _ _).trans (max_le (by simp) ((totalDegree_C_mul_le _ _).trans (by simp)))
      · have hmem : Finsupp.single i 1 ∈ (X i - C r * X j : MvPolynomial (Fin 5) K).support := by
          have hne : Finsupp.single j (1 : ℕ) ≠ Finsupp.single i 1 := fun h ↦ by
            have := congrArg (fun f : Fin 5 →₀ ℕ ↦ f i) h; simp [hij] at this
          rw [mem_support_iff]
          simp [coeff_X, coeff_C_mul, hne]
        simpa using le_totalDegree hmem
    have hl1_deg : l1.totalDegree = 1 := hl_deg 2 1 (by decide)
    have hl2_deg : l2.totalDegree = 1 := hl_deg 3 2 (by decide)
    have hl3_deg : l3.totalDegree = 1 := hl_deg 4 3 (by decide)
    have hna21 : ¬ Associated l2 l1 := by
      intro h; obtain ⟨u, _, hu⟩ := associated_iff_exists_C_mul.mp h
      have h3 := congrArg (pderiv (3 : Fin 5)) hu
      simp only [l1, l2, map_sub, Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul] at h3
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 5) ≠ 3),
        Pi.single_eq_of_ne (by decide : (2 : Fin 5) ≠ 3), mul_zero, mul_one,
        sub_zero, sub_self, add_zero] at h3
      have hu0 : u = 0 := C_eq_zero.mp h3.symm
      rw [hu0, map_zero, zero_mul] at hu; exact ne_zero_of_totalDegree_eq_one hl1_deg hu
    have hna23 : ¬ Associated l2 l3 := by
      intro h; obtain ⟨u, _, hu⟩ := associated_iff_exists_C_mul.mp h
      have h4 := congrArg (pderiv (4 : Fin 5)) hu
      simp only [l3, l2, map_sub, Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul] at h4
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (2 : Fin 5) ≠ 4),
        Pi.single_eq_of_ne (by decide : (3 : Fin 5) ≠ 4), mul_zero,
        sub_zero, sub_self, add_zero] at h4
      have h4' : (C (1 : K) : MvPolynomial (Fin 5) K) = 0 := by simpa using h4.symm
      exact one_ne_zero (C_eq_zero.mp h4')
    have hη_r2 : η = r ^ 2 := by
      by_contra hne
      have hne' : η - r ^ 2 ≠ 0 := sub_ne_zero.mpr hne
      have hd : l2 ∣ C (η - r ^ 2) * (l1 * l3) := ⟨_, hrearr.symm⟩
      exact not_dvd_mul_of_deg_one hl2_deg
        (not_dvd_of_not_associated_deg_one hl2_deg hl1_deg hna21)
        (not_dvd_of_not_associated_deg_one hl2_deg hl3_deg hna23)
        ((not_dvd_C_mul_iff hne').mp hd)
    rw [hη_r2, sub_self, map_zero, zero_mul] at hrearr
    have hL3 : L3 = C (r ^ 4) * l0 + C (r ^ 3) * l1 - C r * l3 := by
      have h0 := (mul_eq_zero.mp hrearr).resolve_left (ne_zero_of_totalDegree_eq_one hl2_deg)
      have hpow : r ^ 2 * r = r ^ 3 ∧ r ^ 2 * r ^ 2 = r ^ 4 := by constructor <;> ring
      rw [hpow.1, hpow.2] at h0
      linear_combination h0
    -- Compute `pullA0^[5] l1 = C (r ^ 6) * l0` directly!
    have hp0_C (a : K) : pullA0 (C a) = C a := by simp [pullA0]
    have hp0_3 : pullA0^[3] l1 = C (r ^ 4) * l0 + C (r ^ 3) * l1 - C r * l3 := by
      change pullA0 (pullA0 (pullA0 l1)) = _
      rw [hp0_l1, hp0_l2]; exact hL3
    have hp0_4 : pullA0^[4] l1 = - C (r ^ 5) * l0 + C (r ^ 3) * l2 + C (r ^ 2) * l3 := by
      rw [Function.iterate_succ_apply', hp0_3]
      simp only [map_sub, map_add, map_mul, hp0_C, hp0_l0, hp0_l1, show pullA0 l3 = L3 from rfl, hL3]
      simp only [map_pow]; ring
    have hp0_5 : pullA0^[5] l1 = C (r ^ 6) * l0 := by
      rw [Function.iterate_succ_apply', hp0_4]
      simp only [map_add, map_neg, map_mul, hp0_C, hp0_l0, hp0_l2, show pullA0 l3 = L3 from rfl, hL3]
      simp only [map_pow]; ring
    -- On the other hand, degree-1 homogeneous part of `pullA^[5] H_n5 = C τ * H_n5` is `pullA0^[5] l1 = C τ * l1`!
    have hhc1_iter : ∀ k : ℕ, homogeneousComponent 1 (pullA^[k] H_n5) = pullA0^[k] l1 := by
      intro k
      induction k with
      | zero =>
        have hH_eq : H_n5 = C h + l1 := by dsimp [H_n5, l1]; ring
        change homogeneousComponent 1 H_n5 = l1
        rw [hH_eq, map_add, homogeneousComponent_eq_zero 1 (C h) (by simp), zero_add]
        have hl1_hom : l1.IsHomogeneous 1 :=
          (isHomogeneous_X K 2).sub (by simpa using (isHomogeneous_C _ _).mul (isHomogeneous_X K 1))
        exact homogeneousComponent_self_of_isHomogeneous hl1_hom
      | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          hpullA_hc1 _ (hpullA_iter_deg1 k hHn5_deg), ih]
    have h5_eq := congrArg (homogeneousComponent 1) hHn_cycle
    have hhc_rhs : homogeneousComponent 1 (C τ * H_n5) = C τ * homogeneousComponent 1 H_n5 := by
      rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]
    have hhc0 : homogeneousComponent 1 H_n5 = l1 := hhc1_iter 0
    rw [hhc1_iter 5, hp0_5, hhc_rhs, hhc0] at h5_eq
    -- Compare `pderiv 0`: `- r^7 = 0`!
    have hd0 := congrArg (pderiv (0 : Fin 5)) h5_eq
    simp only [l0, l1, map_sub, Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul] at hd0
    simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 5) ≠ 0),
      Pi.single_eq_of_ne (by decide : (2 : Fin 5) ≠ 0), mul_zero, mul_one,
      zero_sub, sub_self, add_zero] at hd0
    have hr7 : r ^ 7 = 0 := by
      have h0' : C (-(r ^ 7)) = (0 : MvPolynomial (Fin 5) K) := by
        rw [map_neg, show r ^ 7 = r ^ 6 * r by ring, map_mul]; linear_combination hd0
      exact neg_eq_zero.mp (C_eq_zero.mp h0')
    exact pow_ne_zero 7 hr_ne hr7
  exact ⟨t, ell, d_c, hδn_eq, ht_ne⟩

private theorem hasRegularPropGradPair_of_resonant_B_Cs [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P))
    (hα : layerAlpha P = 0)
    (hβ : (layerBeta P).totalDegree = 1) (hγ : (layerGamma P).totalDegree = 1)
    (hβγ : ¬ Associated (layerBeta P) (layerGamma P))
    (hBCs : Associated (rename Fin.castSucc (layerBeta P)) (rename Fin.succ (layerGamma P))) :
    HasRegularPropGradPair P := by
  obtain ⟨h, r, h2, κ, τ, η, aPow, Λ, hh2_ne, hr_ne, hτ_ne, hΛ_deg,
    hFn_decomp, hFn_p1, hFn_p3, hG_cycle, hHn_cycle, hpullA_F, hH_top⟩ :=
    resonant_B_Cs_cycle_setup hQ hc hα hβ hγ hβγ hBCs
  obtain ⟨t, ell, d_c, hδn_eq, ht_ne⟩ :=
    resonant_B_Cs_delta_and_nondeg hQ hr_ne hΛ_deg hFn_decomp hFn_p1 hFn_p3 hHn_cycle hpullA_F
  set F_n : MvPolynomial (Fin 5) K := C h2⁻¹ * layerPoly P
  set H_n5 : MvPolynomial (Fin 5) K := C h - C r * X 1 + X 2
  set H_ns5 : MvPolynomial (Fin 5) K := C h - C r * X 2 + X 3
  let pullA : MvPolynomial (Fin 5) K →+* MvPolynomial (Fin 5) K :=
    eval₂Hom C ![X 1, X 2, X 3, X 4, Λ]
  let Λ_lin : MvPolynomial (Fin 5) K := ∑ i : Fin 5, C (Λ.coeff (Finsupp.single i 1)) * X i
  have hΛ_split : Λ = C (Λ.coeff 0) + Λ_lin := eq_affine_of_totalDegree_le_one hΛ_deg
  have hΛ_lin_hom : Λ_lin.IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun i _ ↦ by simpa using (isHomogeneous_C _ _).mul (isHomogeneous_X K i)
  obtain ⟨hpullA_deg1, _, _⟩ := pullA_homog_parts hΛ_split hΛ_lin_hom
  have hpullA_iter_deg1 (k : ℕ) {Q : MvPolynomial (Fin 5) K} (hQ1 : Q.totalDegree ≤ 1) :
      (pullA^[k] Q).totalDegree ≤ 1 := by
    induction k with
    | zero => exact hQ1
    | succ k ih => rw [Function.iterate_succ_apply']; exact hpullA_deg1 _ ih
  have hHn5_deg : H_n5.totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le (by simp) ?_)) (by simp))
    exact (totalDegree_C_mul_le _ _).trans (by simp)
  have hpullA_Fn : pullA F_n = C η * F_n := by
    dsimp only [F_n]; rw [map_mul, show pullA (C h2⁻¹) = C h2⁻¹ by simp [pullA], hpullA_F]; ring
  set Q_F : MvPolynomial (Fin 5) K :=
    C (r ^ 4) * X 0 * X 2 - C (r ^ 3) * X 0 * X 3 - C r * X 1 * X 4 +
      X 2 * X 4 + C (r ^ 2) * X 1 * X 3 + C t * X 2 ^ 2
  have hFn_full : F_n = Q_F +
      (C (-(r ^ 3 * h)) * X 0 - C (r * h) * X 1 + C ell * X 2 + C (r ^ 2 * h) * X 3 +
        C h * X 4 + C d_c) := by
    have h01 : ((Fin.succ (0 : Fin 3)).castSucc : Fin 5) = 1 := rfl
    have h12 : ((Fin.succ (1 : Fin 3)).castSucc : Fin 5) = 2 := rfl
    have h23 : ((Fin.succ (2 : Fin 3)).castSucc : Fin 5) = 3 := rfl
    rw [hFn_decomp, hδn_eq]
    simp only [H_ns5, H_n5, map_add, map_sub, map_mul, map_pow, map_neg,
      rename_C, rename_X, midToFin5, Q_F, h01, h12, h23]
    ring
  have hQF_hom : Q_F.IsHomogeneous 2 := by
    have hXX (c : K) (i j : Fin 5) : (C c * X i * X j : MvPolynomial (Fin 5) K).IsHomogeneous 2 := by
      simpa using ((isHomogeneous_C _ _).mul (isHomogeneous_X K i)).mul (isHomogeneous_X K j)
    have hX2 (c : K) (i : Fin 5) : (C c * X i ^ 2 : MvPolynomial (Fin 5) K).IsHomogeneous 2 := by
      rw [sq, ← mul_assoc]; exact hXX c i i
    have h24 : (X 2 * X 4 : MvPolynomial (Fin 5) K).IsHomogeneous 2 := by
      simpa using (isHomogeneous_X K (2 : Fin 5)).mul (isHomogeneous_X K 4)
    exact ((((hXX _ 0 2).sub (hXX _ 0 3)).sub (hXX _ 1 4)).add h24 |>.add (hXX _ 1 3)).add (hX2 _ 2)
  -- Section 7: Nonsingular case (`t + r^2 ≠ 0`)!
  -- Define the 5 coordinate affine forms `Z_poly k := pullA^[k.val] H_n5`
  let Z_poly : Fin 5 → MvPolynomial (Fin 5) K := fun k ↦ pullA^[k.val] H_n5
  have hZ_deg (k : Fin 5) : (Z_poly k).totalDegree ≤ 1 :=
    hpullA_iter_deg1 k.val hHn5_deg
  -- Express every `pderiv j F_n` as a nonzero constant multiple of `Z_poly`!
  let μ : Fin 5 → K := fun j ↦ ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = j), κ * aPow v
  have hpderiv_Fn_Z (j : Fin 5) : pderiv j F_n = C (μ j) * pullA^[j.val + 1] H_n5 := by
    dsimp only [F_n, μ]
    rw [pderiv_C_mul, pderiv_layerPoly P j, Finset.mul_sum]
    have hterm (v : Vertex 4) (hv : v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = j)) :
        C h2⁻¹ * layerGrad P v = C (κ * aPow v) * pullA^[j.val + 1] H_n5 := by
      have hw : weight v = j.val := congrArg Fin.val (Finset.mem_filter.mp hv).2
      rw [hG_cycle v, hw, ← mul_assoc, ← map_mul]
      have hhi : h2⁻¹ * (κ * aPow v * h2) = κ * aPow v := by field_simp [hh2_ne]
      rw [hhi]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← map_sum]
  -- Linear part map `L_Z : (Fin 5 → K) →ₗ[K] (Fin 5 → K)` of `Z_poly`
  let L_Z : (Fin 5 → K) →ₗ[K] (Fin 5 → K) :=
    { toFun := fun x k ↦ ∑ i : Fin 5, (Z_poly k).coeff (Finsupp.single i 1) * x i
      map_add' := fun x y ↦ by
        funext k; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        funext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring }
  let b_Z : Fin 5 → K := fun k ↦ (Z_poly k).coeff 0
  have heval_Z (x : Fin 5 → K) (k : Fin 5) : eval x (Z_poly k) = L_Z x k + b_Z k := by
    conv_lhs => rw [eq_affine_of_totalDegree_le_one (hZ_deg k)]
    simp [L_Z, b_Z, add_comm]
  -- Check that `L_Z` is injective (from explicit partial derivatives of `F_n` and `t + r^2 ≠ 0`)!
  have hLZ_inj : Injective L_Z := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have heval_pderiv_lin (j : Fin 5) :
        ∑ i : Fin 5, (pderiv j F_n).coeff (Finsupp.single i 1) * x i = 0 := by
      have hZ_lin (k : Fin 5) : ∑ i : Fin 5, (Z_poly k).coeff (Finsupp.single i 1) * x i = 0 :=
        congrFun hx k
      rw [hpderiv_Fn_Z j]
      by_cases hj4 : j.val < 4
      · let k : Fin 5 := ⟨j.val + 1, by omega⟩
        have hzk : pullA^[j.val + 1] H_n5 = Z_poly k := rfl
        rw [hzk]
        simp only [coeff_C_mul, mul_assoc, ← Finset.mul_sum, hZ_lin k, mul_zero]
      · have hj_eq : j.val + 1 = 5 := by have := j.isLt; omega
        rw [hj_eq, hHn_cycle, ← mul_assoc, ← map_mul]
        have hz0 : H_n5 = Z_poly 0 := rfl
        rw [hz0]
        simp only [coeff_C_mul, mul_assoc, ← Finset.mul_sum, hZ_lin 0, mul_zero]
    -- Compute `∑ i, (pderiv j F_n).coeff (single i 1) * x i` explicitly from `hFn_full`!
    have hpd_lin (j : Fin 5) :
        ∑ i : Fin 5, (pderiv j F_n).coeff (Finsupp.single i 1) * x i =
          eval x (pderiv j Q_F) := by
      rw [hFn_full, map_add]
      have hdeg_lin_part :
          (C (-(r ^ 3 * h)) * X 0 - C (r * h) * X 1 + C ell * X 2 + C (r ^ 2 * h) * X 3 +
            C h * X 4 + C d_c : MvPolynomial (Fin 5) K).totalDegree ≤ 1 := by
        refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le
          ((totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le
            ((totalDegree_sub _ _).trans (max_le
              ((totalDegree_C_mul_le _ _).trans (by simp))
              ((totalDegree_C_mul_le _ _).trans (by simp))))
            ((totalDegree_C_mul_le _ _).trans (by simp))))
          ((totalDegree_C_mul_le _ _).trans (by simp))))
        ((totalDegree_C_mul_le _ _).trans (by simp)))) (by simp))
      rw [pderiv_eq_C_of_totalDegree_le_one hdeg_lin_part j]
      have hpd_XX (c : K) (a b : Fin 5) : (pderiv j (C c * X a * X b : MvPolynomial (Fin 5) K)).IsHomogeneous 1 := by
        simp only [Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul, mul_zero, add_zero]
        have h1 (u v : Fin 5) :
            (C c * ((Pi.single j (1 : MvPolynomial (Fin 5) K) : Fin 5 → MvPolynomial (Fin 5) K) u * X v)).IsHomogeneous 1 := by
          by_cases hju : u = j
          · subst hju; simp only [Pi.single_eq_same, one_mul]
            simpa using (isHomogeneous_C _ _).mul (isHomogeneous_X K v)
          · simp only [Pi.single_eq_of_ne hju, zero_mul, mul_zero]; exact isHomogeneous_zero _ _ _
        have h2 : C c * X a * (Pi.single j (1 : MvPolynomial (Fin 5) K) : Fin 5 → MvPolynomial (Fin 5) K) b +
            X b * (C c * (Pi.single j (1 : MvPolynomial (Fin 5) K) : Fin 5 → MvPolynomial (Fin 5) K) a) =
            C c * ((Pi.single j (1 : MvPolynomial (Fin 5) K) : Fin 5 → MvPolynomial (Fin 5) K) b * X a) +
            C c * ((Pi.single j (1 : MvPolynomial (Fin 5) K) : Fin 5 → MvPolynomial (Fin 5) K) a * X b) := by ring
        rw [h2]; exact (h1 b a).add (h1 a b)
      have hpdQ_hom : (pderiv j Q_F).IsHomogeneous 1 := by
        dsimp only [Q_F]
        simp only [map_add, map_sub, sq, ← mul_assoc]
        have h24 : (pderiv j (X 2 * X 4 : MvPolynomial (Fin 5) K)).IsHomogeneous 1 := by
          simpa using hpd_XX 1 2 4
        exact ((((hpd_XX _ 0 2).sub (hpd_XX _ 0 3)).sub (hpd_XX _ 1 4)).add h24 |>.add
          (hpd_XX _ 1 3)).add (hpd_XX _ 2 2)
      have hpdQ_deg : (pderiv j Q_F).totalDegree ≤ 1 := hpdQ_hom.totalDegree_le
      have hpdQ_c0 : (pderiv j Q_F).coeff 0 = 0 := by
        by_contra hc0
        have := hpdQ_hom hc0
        simp at this
      conv_rhs => rw [eq_affine_of_totalDegree_le_one hpdQ_deg, hpdQ_c0, map_zero, zero_add]
      simp only [map_sum, map_mul, eval_C, eval_X]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C,
        ite_eq_right (Finsupp.single_ne_zero.mpr one_ne_zero).symm, add_zero]
    have h0 := (hpd_lin 0).symm.trans (heval_pderiv_lin 0)
    have h1 := (hpd_lin 1).symm.trans (heval_pderiv_lin 1)
    have h2 := (hpd_lin 2).symm.trans (heval_pderiv_lin 2)
    have h3 := (hpd_lin 3).symm.trans (heval_pderiv_lin 3)
    have h4 := (hpd_lin 4).symm.trans (heval_pderiv_lin 4)
    have e0 : r ^ 4 * x 2 - r ^ 3 * x 3 = 0 := by
      simp only [Q_F, sq, map_add, map_sub, map_mul, Derivation.leibniz, pderiv_C, pderiv_X,
        smul_eq_mul, eval_C, eval_X, Pi.single_apply] at h0
      norm_num at h0; linear_combination h0
    have e1 : -(r * x 4) + r ^ 2 * x 3 = 0 := by
      simp only [Q_F, sq, map_add, map_sub, map_mul, Derivation.leibniz, pderiv_C, pderiv_X,
        smul_eq_mul, eval_C, eval_X, Pi.single_apply] at h1
      norm_num at h1; linear_combination h1
    have e2 : r ^ 4 * x 0 + x 4 + 2 * t * x 2 = 0 := by
      simp only [Q_F, sq, map_add, map_sub, map_mul, Derivation.leibniz, pderiv_C, pderiv_X,
        smul_eq_mul, eval_C, eval_X, Pi.single_apply] at h2
      norm_num at h2; linear_combination h2
    have e3 : -(r ^ 3 * x 0) + r ^ 2 * x 1 = 0 := by
      simp only [Q_F, sq, map_add, map_sub, map_mul, Derivation.leibniz, pderiv_C, pderiv_X,
        smul_eq_mul, eval_C, eval_X, Pi.single_apply] at h3
      norm_num at h3; linear_combination h3
    have e4 : -(r * x 1) + x 2 = 0 := by
      simp only [Q_F, sq, map_add, map_sub, map_mul, Derivation.leibniz, pderiv_C, pderiv_X,
        smul_eq_mul, eval_C, eval_X, Pi.single_apply] at h4
      norm_num at h4; linear_combination h4
    have hx1 : x 1 = r * x 0 :=
      mul_left_cancel₀ (pow_ne_zero 2 hr_ne) (by linear_combination e3)
    have hx2 : x 2 = r ^ 2 * x 0 := by rw [← sub_eq_zero]; linear_combination e4 + r * hx1
    have hx3 : x 3 = r ^ 3 * x 0 :=
      mul_left_cancel₀ (pow_ne_zero 3 hr_ne) (by linear_combination -e0 + r ^ 4 * hx2)
    have hx4 : x 4 = r ^ 4 * x 0 :=
      mul_left_cancel₀ hr_ne (by linear_combination -e1 + r ^ 2 * hx3)
    have hx0_eq : 2 * r ^ 2 * (t + r ^ 2) * x 0 = 0 := by
      linear_combination e2 - hx4 - (2 * t) * hx2
    have hx0 : x 0 = 0 :=
      (mul_eq_zero.mp hx0_eq).resolve_left (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hr_ne)) ht_ne)
    funext i; fin_cases i <;> simp [hx0, hx1, hx2, hx3, hx4]
  -- Invert `L_Z` as a `LinearEquiv`!
  let e_Z : (Fin 5 → K) ≃ₗ[K] (Fin 5 → K) :=
    LinearEquiv.ofBijective L_Z ⟨hLZ_inj, LinearMap.injective_iff_surjective.mp hLZ_inj⟩
  -- Affine coordinate change `Z_inv z = e_Z.symm (z - b_Z)` as a polynomial substitution!
  let Z_inv_fun : (Fin 5 → K) → (Fin 5 → K) := fun z ↦ e_Z.symm (z - b_Z)
  let Z_inv_poly : Fin 5 → MvPolynomial (Fin 5) K := fun i ↦
    (∑ j : Fin 5, C (e_Z.symm (Pi.single j 1) i) * X j) - C (e_Z.symm b_Z i)
  have heval_Zinv (z : Fin 5 → K) (i : Fin 5) : eval z (Z_inv_poly i) = Z_inv_fun z i := by
    dsimp only [Z_inv_poly, Z_inv_fun]
    rw [map_sub, map_sum, eval_C, map_sub]
    simp only [map_mul, eval_C, eval_X]
    have hz : z = ∑ j : Fin 5, z j • Pi.single j (1 : K) := by
      funext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hz, map_sum]
    simp only [Pi.sub_apply, Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  let F_Z : MvPolynomial (Fin 5) K := eval₂ C Z_inv_poly F_n
  have heval_FZ (z : Fin 5 → K) : eval z F_Z = eval (Z_inv_fun z) F_n := by
    dsimp only [F_Z]
    rw [eval_eval₂]
    have hid : (MvPolynomial.eval z).comp C = RingHom.id K := by ext a; simp
    change eval₂ ((MvPolynomial.eval z).comp C) _ F_n = eval₂ (RingHom.id K) _ F_n
    rw [hid]
    congr 1; funext i; exact heval_Zinv z i
  have hZinv_deg (i : Fin 5) : (Z_inv_poly i).totalDegree ≤ 1 := by
    refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦ ?_)
    exact (totalDegree_C_mul_le _ _).trans (by simp)
  have hFZ_deg : F_Z.totalDegree ≤ 2 := by
    dsimp only [F_Z]
    rw [hFn_full, eval₂_add]
    have hdeg_lin (a : K) (i : Fin 5) : (eval₂ C Z_inv_poly (C a * X i)).totalDegree ≤ 1 := by
      rw [eval₂_mul, eval₂_C, eval₂_X]; exact (totalDegree_C_mul_le _ _).trans (hZinv_deg i)
    have hdeg_quad (a : K) (i j : Fin 5) : (eval₂ C Z_inv_poly (C a * X i * X j)).totalDegree ≤ 2 := by
      rw [eval₂_mul, eval₂_mul, eval₂_C, eval₂_X, eval₂_X]
      exact (totalDegree_mul _ _).trans (Nat.add_le_add
        ((totalDegree_C_mul_le _ _).trans (hZinv_deg i)) (hZinv_deg j))
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · dsimp only [Q_F]
      simp only [eval₂_add, eval₂_sub, sq, ← mul_assoc]
      refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le
        ((totalDegree_add _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le
          ((totalDegree_sub _ _).trans (max_le (hdeg_quad _ 0 2) (hdeg_quad _ 0 3)))
          (hdeg_quad _ 1 4)))
        (by rw [eval₂_mul, eval₂_X, eval₂_X]; exact (totalDegree_mul _ _).trans (Nat.add_le_add (hZinv_deg 2) (hZinv_deg 4)))))
      (hdeg_quad _ 1 3))) (hdeg_quad _ 2 2))
    · simp only [eval₂_add, eval₂_sub, eval₂_C]
      refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le
        ((totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le
          ((totalDegree_sub _ _).trans (max_le ((hdeg_lin _ 0).trans (by decide))
            ((hdeg_lin _ 1).trans (by decide))))
          ((hdeg_lin _ 2).trans (by decide))))
        ((hdeg_lin _ 3).trans (by decide))))
      ((hdeg_lin _ 4).trans (by decide)))) (by simp))
  -- Check `Z` coordinates of `Z_inv_fun z` and `A (Z_inv_fun z)`
  let A_fun : (Fin 5 → K) → (Fin 5 → K) := fun x ↦ ![x 1, x 2, x 3, x 4, eval x Λ]
  have heval_pullA (x : Fin 5 → K) (Q : MvPolynomial (Fin 5) K) :
      eval x (pullA Q) = eval (A_fun x) Q := by
    dsimp only [pullA]
    rw [coe_eval₂Hom, eval_eval₂]
    have hid : (MvPolynomial.eval x).comp C = RingHom.id K := by ext a; simp
    change eval₂ ((MvPolynomial.eval x).comp C) _ Q = eval₂ (RingHom.id K) _ Q
    rw [hid]
    congr 1; funext i; fin_cases i <;> simp [A_fun]
  have hZ_Zinv (z : Fin 5 → K) (k : Fin 5) : eval (Z_inv_fun z) (Z_poly k) = z k := by
    rw [heval_Z]
    have h := congrFun (e_Z.apply_symm_apply (z - b_Z)) k
    change L_Z (Z_inv_fun z) k = z k - b_Z k at h
    linear_combination h
  have hA_Zinv (z : Fin 5 → K) :
      A_fun (Z_inv_fun z) = Z_inv_fun ![z 1, z 2, z 3, z 4, τ * z 0] := by
    apply e_Z.injective
    funext k
    have h1 : e_Z (A_fun (Z_inv_fun z)) k = eval (A_fun (Z_inv_fun z)) (Z_poly k) - b_Z k := by
      have := heval_Z (A_fun (Z_inv_fun z)) k; change _ = e_Z _ k + b_Z k at this
      linear_combination -this
    have h2 : e_Z (Z_inv_fun ![z 1, z 2, z 3, z 4, τ * z 0]) k =
        (![z 1, z 2, z 3, z 4, τ * z 0] : Fin 5 → K) k - b_Z k := by
      exact congrFun (e_Z.apply_symm_apply (![z 1, z 2, z 3, z 4, τ * z 0] - b_Z)) k
    rw [h1, h2]
    congr 1
    rw [← heval_pullA]
    fin_cases k
    · exact hZ_Zinv z 1
    · exact hZ_Zinv z 2
    · exact hZ_Zinv z 3
    · exact hZ_Zinv z 4
    · change eval (Z_inv_fun z) (pullA^[5] H_n5) = τ * z 0
      rw [hHn_cycle, map_mul, eval_C]
      exact congrArg (τ * ·) (hZ_Zinv z 0)
  have hFZ_inv (z : Fin 5 → K) : eval ![z 1, z 2, z 3, z 4, τ * z 0] F_Z = η * eval z F_Z := by
    rw [heval_FZ, heval_FZ, ← hA_Zinv z, ← heval_pullA, hpullA_Fn, map_mul, eval_C]
  -- Show nondegeneracy of the polar form of `homogeneousComponent 2 F_Z`!
  have hFZ_hom2_eval (u : Fin 5 → K) :
      eval u (homogeneousComponent 2 F_Z) = eval (e_Z.symm u) Q_F := by
    let Z_inv_lin : Fin 5 → MvPolynomial (Fin 5) K := fun i ↦
      ∑ j : Fin 5, C (e_Z.symm (Pi.single j 1) i) * X j
    have hZlin_hom (i : Fin 5) : (Z_inv_lin i).IsHomogeneous 1 :=
      IsHomogeneous.sum _ _ _ fun j _ ↦ by simpa using (isHomogeneous_C _ _).mul (isHomogeneous_X K j)
    have hZlin_eval (i : Fin 5) : eval u (Z_inv_lin i) = e_Z.symm u i := by
      have hz : u = ∑ j : Fin 5, u j • Pi.single j (1 : K) := by
        funext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hz, map_sum]
      simp only [Z_inv_lin, map_sum, map_mul, eval_C, eval_X, Finset.sum_apply, map_smul,
        Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hhc2_FZ : homogeneousComponent 2 F_Z = eval₂ C Z_inv_lin Q_F := by
      dsimp only [F_Z]
      rw [hFn_full, eval₂_add, map_add]
      have hrem_deg : (eval₂ C Z_inv_poly
          (C (-(r ^ 3 * h)) * X 0 - C (r * h) * X 1 + C ell * X 2 + C (r ^ 2 * h) * X 3 +
            C h * X 4 + C d_c)).totalDegree ≤ 1 := by
        have hlin (a : K) (i : Fin 5) : (eval₂ C Z_inv_poly (C a * X i)).totalDegree ≤ 1 := by
          rw [eval₂_mul, eval₂_C, eval₂_X]; exact (totalDegree_C_mul_le _ _).trans (hZinv_deg i)
        simp only [eval₂_add, eval₂_sub, eval₂_C]
        refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le
          ((totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le
            ((totalDegree_sub _ _).trans (max_le (hlin _ 0) (hlin _ 1))) (hlin _ 2))) (hlin _ 3)))
          (hlin _ 4))) (by simp))
      rw [homogeneousComponent_eq_zero 2 _ (Nat.lt_of_le_of_lt hrem_deg (by decide)), add_zero]
      have hterm_hc2 (a : K) (i j : Fin 5) :
          homogeneousComponent 2 (eval₂ C Z_inv_poly (C a * X i * X j)) =
            eval₂ C Z_inv_lin (C a * X i * X j) := by
        simp only [eval₂_mul, eval₂_C, eval₂_X]
        have hsplit (k : Fin 5) : Z_inv_poly k = Z_inv_lin k - C (e_Z.symm b_Z k) := rfl
        rw [hsplit i, hsplit j]
        have hexp : C a * (Z_inv_lin i - C (e_Z.symm b_Z i)) * (Z_inv_lin j - C (e_Z.symm b_Z j)) =
            C a * Z_inv_lin i * Z_inv_lin j +
              (C (a * e_Z.symm b_Z i * e_Z.symm b_Z j) - C (a * e_Z.symm b_Z i) * Z_inv_lin j -
                C (a * e_Z.symm b_Z j) * Z_inv_lin i) := by
          simp only [map_mul]; ring
        rw [hexp, map_add]
        have hrem1 : (C (a * e_Z.symm b_Z i * e_Z.symm b_Z j) - C (a * e_Z.symm b_Z i) * Z_inv_lin j -
            C (a * e_Z.symm b_Z j) * Z_inv_lin i).totalDegree ≤ 1 := by
          refine (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le
            (by rw [totalDegree_C]; exact Nat.zero_le 1) ?_)) ?_)
          · exact (totalDegree_C_mul_le _ _).trans (hZlin_hom j).totalDegree_le
          · exact (totalDegree_C_mul_le _ _).trans (hZlin_hom i).totalDegree_le
        rw [homogeneousComponent_eq_zero 2 _ (Nat.lt_of_le_of_lt hrem1 (by decide)), add_zero]
        have hhom2 : (C a * Z_inv_lin i * Z_inv_lin j).IsHomogeneous 2 := by
          simpa using ((isHomogeneous_C _ _).mul (hZlin_hom i)).mul (hZlin_hom j)
        exact homogeneousComponent_self_of_isHomogeneous hhom2
      have hterm_24 : homogeneousComponent 2 (eval₂ C Z_inv_poly (X 2 * X 4)) =
          eval₂ C Z_inv_lin (X 2 * X 4) := by
        simpa using hterm_hc2 1 2 4
      dsimp only [Q_F]
      simp only [eval₂_add, eval₂_sub, map_add, map_sub, sq, ← mul_assoc]
      rw [hterm_hc2 _ 0 2, hterm_hc2 _ 0 3, hterm_hc2 _ 1 4, hterm_24, hterm_hc2 _ 1 3, hterm_hc2 _ 2 2]
    rw [hhc2_FZ, eval_eval₂]
    have hid : (MvPolynomial.eval u).comp C = RingHom.id K := by ext a; simp
    change eval₂ ((MvPolynomial.eval u).comp C) _ Q_F = eval₂ (RingHom.id K) _ Q_F
    rw [hid]
    congr 1; funext i; exact hZlin_eval i
  have hQ_nondeg : ∀ u : Fin 5 → K,
      (∀ v : Fin 5 → K,
        eval (u + v) (homogeneousComponent 2 F_Z) -
        eval u (homogeneousComponent 2 F_Z) -
        eval v (homogeneousComponent 2 F_Z) = 0) → u = 0 := by
    intro u hu
    let x := e_Z.symm u
    have hx_orth (y : Fin 5 → K) : eval (x + y) Q_F - eval x Q_F - eval y Q_F = 0 := by
      have h := hu (e_Z y)
      rw [hFZ_hom2_eval, hFZ_hom2_eval, hFZ_hom2_eval, map_add e_Z.symm, e_Z.symm_apply_apply] at h
      exact h
    have hQF_eval (v : Fin 5 → K) : eval v Q_F =
        r ^ 4 * v 0 * v 2 - r ^ 3 * v 0 * v 3 - r * v 1 * v 4 +
          v 2 * v 4 + r ^ 2 * v 1 * v 3 + t * v 2 ^ 2 := by
      simp [Q_F]
    have hpolar (y : Fin 5 → K) :
        eval (x + y) Q_F - eval x Q_F - eval y Q_F =
          (r ^ 4 * x 2 - r ^ 3 * x 3) * y 0 +
          (-(r * x 4) + r ^ 2 * x 3) * y 1 +
          (r ^ 4 * x 0 + x 4 + 2 * t * x 2) * y 2 +
          (-(r ^ 3 * x 0) + r ^ 2 * x 1) * y 3 +
          (-(r * x 1) + x 2) * y 4 := by
      simp only [hQF_eval, Pi.add_apply]; ring
    have e0 : r ^ 4 * x 2 - r ^ 3 * x 3 = 0 := by
      have h := (hpolar (Pi.single 0 1)).symm.trans (hx_orth _); simp at h; exact h
    have e1 : -(r * x 4) + r ^ 2 * x 3 = 0 := by
      have h := (hpolar (Pi.single 1 1)).symm.trans (hx_orth _); simp at h; exact h
    have e2 : r ^ 4 * x 0 + x 4 + 2 * t * x 2 = 0 := by
      have h := (hpolar (Pi.single 2 1)).symm.trans (hx_orth _); simp at h; exact h
    have e3 : -(r ^ 3 * x 0) + r ^ 2 * x 1 = 0 := by
      have h := (hpolar (Pi.single 3 1)).symm.trans (hx_orth _); simp at h; exact h
    have e4 : -(r * x 1) + x 2 = 0 := by
      have h := (hpolar (Pi.single 4 1)).symm.trans (hx_orth _); simp at h; exact h
    have hx1 : x 1 = r * x 0 := mul_left_cancel₀ (pow_ne_zero 2 hr_ne) (by linear_combination e3)
    have hx2 : x 2 = r ^ 2 * x 0 := by rw [← sub_eq_zero]; linear_combination e4 + r * hx1
    have hx3 : x 3 = r ^ 3 * x 0 := mul_left_cancel₀ (pow_ne_zero 3 hr_ne) (by linear_combination -e0 + r ^ 4 * hx2)
    have hx4 : x 4 = r ^ 4 * x 0 := mul_left_cancel₀ hr_ne (by linear_combination -e1 + r ^ 2 * hx3)
    have hx0 : x 0 = 0 :=
      (mul_eq_zero.mp (show 2 * r ^ 2 * (t + r ^ 2) * x 0 = 0 by
        linear_combination e2 - hx4 - (2 * t) * hx2)).resolve_left
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hr_ne)) ht_ne)
    have hx_zero : x = 0 := by funext i; fin_cases i <;> simp [hx0, hx1, hx2, hx3, hx4]
    exact e_Z.symm.injective (hx_zero.trans (map_zero e_Z.symm).symm)
  -- Apply `exists_cyclic5_eigenline_root`!
  obtain ⟨ω, s_val, hω_ne, hω_pow, hs_ne, hroot⟩ :=
    exists_cyclic5_eigenline_root hτ_ne F_Z hFZ_deg hFZ_inv hQ_nondeg
  set z₀ : Fin 5 → K := s_val • ![1, ω, ω ^ 2, ω ^ 3, ω ^ 4]
  set x₀ : Fin 5 → K := Z_inv_fun z₀
  set x6 : Fin 6 → K := ![x₀ 0, x₀ 1, x₀ 2, x₀ 3, x₀ 4, eval x₀ Λ]
  have hlow_eq : (![x6 0, x6 1, x6 2, x6 3, x6 4] : Fin 5 → K) = x₀ := by
    funext i; fin_cases i <;> rfl
  have hup_eq : (![x6 1, x6 2, x6 3, x6 4, x6 5] : Fin 5 → K) = A_fun x₀ := by
    funext i; fin_cases i <;> rfl
  have hFn_x0 : eval x₀ F_n = 0 := by rw [← heval_FZ z₀]; exact hroot
  have hF0 : eval ![x6 0, x6 1, x6 2, x6 3, x6 4] (layerPoly P) = 0 := by
    rw [hlow_eq]
    have h := hFn_x0; dsimp only [F_n] at h; rw [map_mul, eval_C] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hh2_ne)
  have hF1 : eval ![x6 1, x6 2, x6 3, x6 4, x6 5] (layerPoly P) = 0 := by
    rw [hup_eq, ← heval_pullA, hpullA_F, map_mul, eval_C, ← hlow_eq, hF0, mul_zero]
  have hZ_x0 (k : Fin 5) : eval x₀ (Z_poly k) = s_val * ω ^ k.val := by
    rw [hZ_Zinv z₀ k]
    fin_cases k <;> simp [z₀]
  have hZ_Ax0 (k : Fin 5) : eval (A_fun x₀) (Z_poly k) = ω * eval x₀ (Z_poly k) := by
    rw [hZ_x0 k, hA_Zinv z₀, hZ_Zinv]
    fin_cases k
    · simp [z₀, mul_comm]
    · simp [z₀, sq]; ring
    · simp [z₀]; ring
    · simp [z₀]; ring
    · simp [z₀, ← hω_pow]; ring
  have hA0_eval : eval x₀ (layerGrad P top4V) = h2 * s_val := by
    rw [hH_top, map_mul, eval_C, show H_n5 = Z_poly 0 from rfl, hZ_x0 0]; simp
  have hA0 : eval ![x6 0, x6 1, x6 2, x6 3, x6 4] (layerGrad P top4V) ≠ 0 := by
    rw [hlow_eq, hA0_eval]; exact mul_ne_zero hh2_ne hs_ne
  have hprop_all (v : Vertex 4) :
      eval ![x6 1, x6 2, x6 3, x6 4, x6 5] (layerGrad P v) =
        ω * eval ![x6 0, x6 1, x6 2, x6 3, x6 4] (layerGrad P v) := by
    rw [hlow_eq, hup_eq, hG_cycle v]
    simp only [map_mul, eval_C]
    by_cases hw4 : weight v < 4
    · let k : Fin 5 := ⟨weight v + 1, by omega⟩
      have hzk : pullA^[weight v + 1] H_n5 = Z_poly k := rfl
      rw [hzk, hZ_Ax0 k]; ring
    · have hweq : weight v + 1 = 5 := by
        have := Cube.CountingCompletion.weight_le v; omega
      rw [hweq, hHn_cycle]
      simp only [map_mul, eval_C, show H_n5 = Z_poly 0 from rfl, hZ_Ax0 0]
      ring
  have hA1 : eval ![x6 1, x6 2, x6 3, x6 4, x6 5] (layerGrad P top4V) ≠ 0 := by
    rw [hprop_all top4V]; exact mul_ne_zero hω_ne hA0
  exact hasRegularPropGradPair_of_layer x6 hF0 hF1 hA0 hA1 ⟨ω, hprop_all⟩

end ResonantAssociation

/-! ## 8. Main theorem -/

/-- Formalization of `docs/conjectures/o1-zero-endpoint-distinct-discriminant.md`:
if `layerAlpha P = 0` and `layerDisc P = L * M` with two non-associate degree-1 factors `L, M`,
then `P` admits a regular consecutive layered pair with proportional gradients. -/
theorem exists_regularPropGradPair_of_alpha_zero_distinct
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P))
    (hcRev : Consistent5 (polyFn (complementPoly P)))
    (hα : layerAlpha P = 0)
    {L M : MvPolynomial (Fin 3) K}
    (hL : L.totalDegree = 1) (hM : M.totalDegree = 1)
    (hLM : ¬ Associated L M)
    (hdisc : layerDisc P = L * M) :
    HasRegularPropGradPair P := by
  have hΔ_eq : layerDisc P = -(layerBeta P * layerGamma P) := by simp [layerDisc, hα]
  have hL0 := ne_zero_of_totalDegree_eq_one hL
  have hM0 := ne_zero_of_totalDegree_eq_one hM
  have hLM_ne : L * M ≠ 0 := mul_ne_zero hL0 hM0
  have hβγ_eq : -(layerBeta P * layerGamma P) = L * M := hΔ_eq.symm.trans hdisc
  have hβ0 : layerBeta P ≠ 0 := fun h ↦ hLM_ne (by rw [← hβγ_eq, h, zero_mul, neg_zero])
  have hγ0 : layerGamma P ≠ 0 := fun h ↦ hLM_ne (by rw [← hβγ_eq, h, mul_zero, neg_zero])
  have hdeg_prod : (layerBeta P).totalDegree + (layerGamma P).totalDegree = 2 := by
    have h1 := congrArg MvPolynomial.totalDegree hβγ_eq
    rw [totalDegree_neg, totalDegree_mul_eq hβ0 hγ0, totalDegree_mul_eq hL0 hM0, hL, hM] at h1
    exact h1
  have hβ_le := totalDegree_layerBeta_le hQ
  have hγ_le := totalDegree_layerGamma_le hQ
  have hβ_deg : (layerBeta P).totalDegree = 1 := by omega
  have hγ_deg : (layerGamma P).totalDegree = 1 := by omega
  have hβγ_nassoc : ¬ Associated (layerBeta P) (layerGamma P) := by
    intro hass
    obtain ⟨c, hc0, hγc⟩ := associated_iff_exists_C_mul.mp hass
    have hsq : L * M = C (-c) * (layerBeta P * layerBeta P) := by
      rw [← hβγ_eq, hγc]; simp only [map_neg]; ring
    have hL_p := prime_of_totalDegree_eq_one hL
    have hL_dvd : L ∣ layerBeta P * layerBeta P :=
      (not_dvd_C_mul_iff (neg_ne_zero.mpr hc0)).mp ⟨M, hsq.symm⟩
    have hL_dvd_β : L ∣ layerBeta P := (hL_p.dvd_or_dvd hL_dvd).elim id id
    have hLβ : Associated L (layerBeta P) := associated_of_dvd_of_totalDegree_eq_one hL hβ_deg hL_dvd_β
    have hM_p := prime_of_totalDegree_eq_one hM
    have hM_dvd : M ∣ layerBeta P * layerBeta P :=
      (not_dvd_C_mul_iff (neg_ne_zero.mpr hc0)).mp ⟨L, by rw [← hsq]; ring⟩
    have hM_dvd_β : M ∣ layerBeta P := (hM_p.dvd_or_dvd hM_dvd).elim id id
    have hMβ : Associated M (layerBeta P) := associated_of_dvd_of_totalDegree_eq_one hM hβ_deg hM_dvd_β
    exact hLM (hLβ.trans hMβ.symm)
  by_cases hBCs : Associated (rename Fin.castSucc (layerBeta P)) (rename Fin.succ (layerGamma P))
  · exact hasRegularPropGradPair_of_resonant_B_Cs hQ hc hα hβ_deg hγ_deg hβγ_nassoc hBCs
  · by_cases hCBs : Associated (rename Fin.castSucc (layerGamma P)) (rename Fin.succ (layerBeta P))
    · exact False.elim (false_of_cross_C_Bs hQ hc hcRev hα hβ_deg hγ_deg hβγ_nassoc hCBs)
    · exact False.elim (false_of_four_distinct hQ hc hcRev hα hβ_deg hγ_deg hβγ_nassoc hBCs hCBs)

end IntegrableSystems.BHCC.Quadric
