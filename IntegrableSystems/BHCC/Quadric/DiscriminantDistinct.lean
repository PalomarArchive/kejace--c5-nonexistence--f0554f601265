module

public import IntegrableSystems.BHCC.Quadric.DiscriminantFirstJet

/-!
# O1: Distinct affine discriminant factors with nonzero endpoint coupling

Formalizes `docs/conjectures/o1-distinct-discriminant-exclusion.md`:
over an algebraically closed field `K` of characteristic zero, a multiaffine quadric `P`
on the ordered four-cube satisfying both forward (`Consistent5 (polyFn P)`) and reverse
(`Consistent5 (polyFn (complementPoly P))`) consistency cannot simultaneously have
`layerAlpha P ≠ 0` and `layerDisc P = L * M` with two non-associate degree-1 factors `L, M`.

## Structure
1. Elementary polynomial, UFD, divisibility, and normalized (`α = 1`) numerator helpers.
2. Section 2: Constant singleton ratios are impossible (§2.1 `F₁ ≠ 0, F₃ ≠ 0`, §2.2 `e₂ ≠ 0`,
   §2.3 4D affine span `span{U, D, L, M}` closes the `J`-orbit, contradicting `CharZero K`).
3. Section 3: Period-2 ratio obstruction (`s²(L/M) ≠ L/M`) under four distinct factors.
4. Section 4: Four distinct factors force constant singleton ratios → §2 contradiction.
5. Section 5: Cross association forces constant singleton ratios → §2 contradiction.
6. Main theorem `false_of_alpha_ne_zero_distinct` by rescaling `P' = C (layerAlpha P)⁻¹ * P`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.Quadric

open Cube MvPolynomial Function

/-! ## 1. Polynomial UFD, divisibility, and normalized (`α = 1`) numerator helpers -/

section DistinctHelpers

variable {K : Type*} [Field K]

private theorem infinite_of_charZero [CharZero K] : Infinite K :=
  Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective

private theorem eq_of_C_eq {σ : Type*} {a b : K} (h : (C a : MvPolynomial σ K) = C b) : a = b :=
  C_injective σ K h

private theorem prime_of_totalDegree_eq_one {σ : Type*} {p : MvPolynomial σ K}
    (hp : p.totalDegree = 1) : Prime p :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_of_totalDegree_eq_one hp)

private theorem ne_zero_of_totalDegree_eq_one {σ : Type*} {p : MvPolynomial σ K}
    (hp : p.totalDegree = 1) : p ≠ 0 := by
  intro h; simp [h] at hp

private theorem associated_of_dvd_deg1 {σ : Type*} {p q : MvPolynomial σ K}
    (hp : p.totalDegree = 1) (hq : q.totalDegree = 1) (hd : p ∣ q) : Associated p q := by
  obtain ⟨u, hu⟩ := hd
  have hp0 : p ≠ 0 := ne_zero_of_totalDegree_eq_one hp
  have hq0 : q ≠ 0 := ne_zero_of_totalDegree_eq_one hq
  have hu0 : u ≠ 0 := fun h0 ↦ hq0 (by rw [hu, h0, mul_zero])
  have hdeg := congrArg MvPolynomial.totalDegree hu
  rw [hq, totalDegree_mul_eq hp0 hu0, hp] at hdeg
  obtain ⟨c, rfl⟩ := totalDegree_eq_zero_iff_exists_C.mp (by omega : u.totalDegree = 0)
  have hc0 : c ≠ 0 := fun h0 ↦ hu0 (by simp [h0])
  exact associated_iff_exists_C_mul.mpr ⟨c, hc0, by rw [hu, mul_comm]⟩

private theorem eq_C_mul_of_dvd_of_deg_le {σ : Type*} {p q : MvPolynomial σ K}
    (hp : p ≠ 0) (hd : p ∣ q) (hle : q.totalDegree ≤ p.totalDegree) :
    ∃ c : K, q = C c * p := by
  by_cases hq : q = 0
  · exact ⟨0, by simp [hq]⟩
  · obtain ⟨u, hu⟩ := hd
    have hu0 : u ≠ 0 := fun h0 ↦ hq (by rw [hu, h0, mul_zero])
    have hdeg := congrArg MvPolynomial.totalDegree hu
    rw [totalDegree_mul_eq hp hu0] at hdeg
    obtain ⟨c, rfl⟩ := totalDegree_eq_zero_iff_exists_C.mp (by omega : u.totalDegree = 0)
    exact ⟨c, by rw [hu, mul_comm]⟩

private theorem associated_rename_iff_of_injective {σ τ : Type*} {f : σ → τ} (hf : Injective f)
    {p q : MvPolynomial σ K} :
    Associated (rename f p) (rename f q) ↔ Associated p q := by
  simp only [associated_iff_exists_C_mul]
  constructor
  · rintro ⟨c, hc, h⟩
    refine ⟨c, hc, rename_injective f hf ?_⟩
    simpa [map_mul] using h
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, hc, by simp [map_mul]⟩

private theorem pderiv_rename_of_injective {σ τ : Type*} {f : σ → τ} (hf : Injective f)
    (i : σ) (p : MvPolynomial σ K) :
    pderiv (f i) (rename f p) = rename f (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j ih =>
    simp only [map_mul, rename_X, Derivation.leibniz, smul_eq_mul, ih]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, hf.ne hji]

private theorem pderiv_rename_of_notMem_range {σ τ : Type*} (f : σ → τ) (p : MvPolynomial σ K)
    {j : τ} (hj : ∀ i, f i ≠ j) :
    pderiv j (rename f p) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hm
  obtain ⟨i, _, hi⟩ := mem_vars_rename f p hm
  exact hj i hi

private theorem degreeOf_eq_zero_of_pderiv_eq_zero [CharZero K] {σ : Type*}
    {p : MvPolynomial σ K} {i : σ} (h : pderiv i p = 0) :
    p.degreeOf i = 0 := by
  classical
  rw [degreeOf_eq_sup]
  refine Finset.sup_eq_zero.mpr fun m hm ↦ ?_
  by_contra hmi
  let m' : σ →₀ ℕ := m - Finsupp.single i 1
  have hm_eq : m' + Finsupp.single i 1 = m := by
    ext j
    by_cases hj : j = i
    · subst hj
      simp only [m', Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    · simp [m', hj]
  have hc := congrArg (fun f : MvPolynomial σ K ↦ f.coeff m') h
  rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, hm_eq] at hc
  have hmi' : m' i + 1 = m i := by
    have := congrArg (fun g : σ →₀ ℕ ↦ g i) hm_eq
    simpa using this
  have hcast : ((m' i : K) + 1) = (m i : K) := by exact_mod_cast hmi'
  rw [hcast] at hc
  rcases mul_eq_zero.mp hc with hcm | hcz
  · exact mem_support_iff.mp hm hcm
  · exact hmi (Nat.cast_eq_zero.mp hcz)

private theorem not_dvd_of_degreeOf_eq_zero {σ : Type*} {p q : MvPolynomial σ K} {i : σ}
    (hp : p.degreeOf i ≠ 0) (hq0 : q ≠ 0) (hq : q.degreeOf i = 0) : ¬ p ∣ q := by
  rintro ⟨r, hr⟩
  have hp0 : p ≠ 0 := fun h0 ↦ hp (by simp [h0])
  have hr0 : r ≠ 0 := fun h0 ↦ hq0 (by rw [hr, h0, mul_zero])
  have hd := congrArg (MvPolynomial.degreeOf i) hr
  rw [hq, degreeOf_mul_eq hp0 hr0] at hd
  omega

/-- Elementary factorization of a degree-≤2 divisor of a product of four degree-1 polynomials. -/
private theorem dvd_mul_four_deg1 {σ : Type*} {f g p₁ p₂ p₃ p₄ : MvPolynomial σ K}
    (h1 : p₁.totalDegree = 1) (h2 : p₂.totalDegree = 1)
    (h3 : p₃.totalDegree = 1) (h4 : p₄.totalDegree = 1)
    (hf : f.totalDegree ≤ 2) (hg : g.totalDegree ≤ 2)
    (heq : f * g = p₁ * p₂ * p₃ * p₄) :
    ∃ c : K, c ≠ 0 ∧
      (f = C c * (p₁ * p₂) ∨ f = C c * (p₁ * p₃) ∨ f = C c * (p₁ * p₄) ∨
       f = C c * (p₂ * p₃) ∨ f = C c * (p₂ * p₄) ∨ f = C c * (p₃ * p₄)) := by
  have hp1 : p₁ ≠ 0 := ne_zero_of_totalDegree_eq_one h1
  have hp2 : p₂ ≠ 0 := ne_zero_of_totalDegree_eq_one h2
  have hp3 : p₃ ≠ 0 := ne_zero_of_totalDegree_eq_one h3
  have hp4 : p₄ ≠ 0 := ne_zero_of_totalDegree_eq_one h4
  have hprod0 : p₁ * p₂ * p₃ * p₄ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hp1 hp2) hp3) hp4
  have hf0 : f ≠ 0 := fun h0 ↦ hprod0 (by rw [← heq, h0, zero_mul])
  have hg0 : g ≠ 0 := fun h0 ↦ hprod0 (by rw [← heq, h0, mul_zero])
  have hdeg_prod : (p₁ * p₂ * p₃ * p₄).totalDegree = 4 := by
    rw [totalDegree_mul_eq (mul_ne_zero (mul_ne_zero hp1 hp2) hp3) hp4,
      totalDegree_mul_eq (mul_ne_zero hp1 hp2) hp3, totalDegree_mul_eq hp1 hp2, h1, h2, h3, h4]
  have hdeg_fg : f.totalDegree + g.totalDegree = 4 := by
    rw [← totalDegree_mul_eq hf0 hg0, heq, hdeg_prod]
  have hf2 : f.totalDegree = 2 := by omega
  have hg2 : g.totalDegree = 2 := by omega
  have hp1_prime : Prime p₁ := prime_of_totalDegree_eq_one h1
  have hp2_prime : Prime p₂ := prime_of_totalDegree_eq_one h2
  have hdvd1 : p₁ ∣ f * g := ⟨p₂ * p₃ * p₄, by rw [heq]; ring⟩
  rcases hp1_prime.dvd_or_dvd hdvd1 with ⟨f', hf'⟩ | ⟨g', hg'⟩
  · have hf'0 : f' ≠ 0 := fun h0 ↦ hf0 (by rw [hf', h0, mul_zero])
    have hf'1 : f'.totalDegree = 1 := by
      have h := congrArg MvPolynomial.totalDegree hf'
      rw [hf2, totalDegree_mul_eq hp1 hf'0, h1] at h; omega
    have hrest : f' * g = p₂ * p₃ * p₄ := mul_left_cancel₀ hp1 (by linear_combination -hf' * g + heq)
    have hf'_prime : Prime f' := prime_of_totalDegree_eq_one hf'1
    have hdvd_f' : f' ∣ p₂ * (p₃ * p₄) := ⟨g, by linear_combination hrest.symm⟩
    rcases hf'_prime.dvd_or_dvd hdvd_f' with h2' | h34'
    · obtain ⟨c, hc, hce⟩ := associated_iff_exists_C_mul.mp (associated_of_dvd_deg1 h2 hf'1
        (associated_of_dvd_deg1 hf'1 h2 h2').symm.dvd)
      exact ⟨c, hc, Or.inl (by rw [hf', hce]; ring)⟩
    · rcases hf'_prime.dvd_or_dvd h34' with h3' | h4'
      · obtain ⟨c, hc, hce⟩ := associated_iff_exists_C_mul.mp (associated_of_dvd_deg1 h3 hf'1
          (associated_of_dvd_deg1 hf'1 h3 h3').symm.dvd)
        exact ⟨c, hc, Or.inr (Or.inl (by rw [hf', hce]; ring))⟩
      · obtain ⟨c, hc, hce⟩ := associated_iff_exists_C_mul.mp (associated_of_dvd_deg1 h4 hf'1
          (associated_of_dvd_deg1 hf'1 h4 h4').symm.dvd)
        exact ⟨c, hc, Or.inr (Or.inr (Or.inl (by rw [hf', hce]; ring)))⟩
  · have hg'0 : g' ≠ 0 := fun h0 ↦ hg0 (by rw [hg', h0, mul_zero])
    have hg'1 : g'.totalDegree = 1 := by
      have h := congrArg MvPolynomial.totalDegree hg'
      rw [hg2, totalDegree_mul_eq hp1 hg'0, h1] at h; omega
    have hrest : f * g' = p₂ * p₃ * p₄ := mul_left_cancel₀ hp1 (by linear_combination -f * hg' + heq)
    have hdvd2 : p₂ ∣ f * g' := ⟨p₃ * p₄, by rw [hrest]; ring⟩
    rcases hp2_prime.dvd_or_dvd hdvd2 with ⟨f', hf'⟩ | ⟨g'', hg''⟩
    · have hf'0 : f' ≠ 0 := fun h0 ↦ hf0 (by rw [hf', h0, mul_zero])
      have hf'1 : f'.totalDegree = 1 := by
        have h := congrArg MvPolynomial.totalDegree hf'
        rw [hf2, totalDegree_mul_eq hp2 hf'0, h2] at h; omega
      have hrest2 : f' * g' = p₃ * p₄ := mul_left_cancel₀ hp2 (by linear_combination -hf' * g' + hrest)
      have hf'_prime : Prime f' := prime_of_totalDegree_eq_one hf'1
      rcases hf'_prime.dvd_or_dvd ⟨g', hrest2.symm⟩ with h3' | h4'
      · obtain ⟨c, hc, hce⟩ := associated_iff_exists_C_mul.mp (associated_of_dvd_deg1 h3 hf'1
          (associated_of_dvd_deg1 hf'1 h3 h3').symm.dvd)
        exact ⟨c, hc, Or.inr (Or.inr (Or.inr (Or.inl (by rw [hf', hce]; ring))))⟩
      · obtain ⟨c, hc, hce⟩ := associated_iff_exists_C_mul.mp (associated_of_dvd_deg1 h4 hf'1
          (associated_of_dvd_deg1 hf'1 h4 h4').symm.dvd)
        exact ⟨c, hc, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rw [hf', hce]; ring)))))⟩
    · have hg''0 : g'' ≠ 0 := fun h0 ↦ hg'0 (by rw [hg'', h0, mul_zero])
      have hg''_deg : g''.totalDegree = 0 := by
        have h := congrArg MvPolynomial.totalDegree hg''
        rw [hg'1, totalDegree_mul_eq hp2 hg''0, h2] at h; omega
      obtain ⟨u, rfl⟩ := totalDegree_eq_zero_iff_exists_C.mp hg''_deg
      have hu0 : u ≠ 0 := fun h0 ↦ hg''0 (by simp [h0])
      have hrest2 : f * C u = p₃ * p₄ := mul_left_cancel₀ hp2 (by linear_combination -f * hg'' + hrest)
      refine ⟨u⁻¹, inv_ne_zero hu0, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))⟩
      have hmul := congrArg (C u⁻¹ * ·) hrest2
      simpa [← mul_assoc, mul_comm f (C u), ← map_mul, inv_mul_cancel₀ hu0] using hmul

/-- Five vectors in `Fin 4 → K` (in general `n + 1` vectors in `Fin n → K`) are linearly dependent. -/
private theorem exists_nontriv_lincomb_fin :
    ∀ {n : ℕ} (v : Fin (n + 1) → Fin n → K),
      ∃ w : Fin (n + 1) → K, (∃ i, w i ≠ 0) ∧ ∀ k : Fin n, ∑ i : Fin (n + 1), w i * v i k = 0
  | 0, _ => ⟨fun _ ↦ 1, ⟨0, one_ne_zero⟩, fun k ↦ k.elim0⟩
  | n + 1, v => by
    by_cases h0 : ∀ i : Fin (n + 2), v i 0 = 0
    · obtain ⟨w, ⟨i0, hi0⟩, hw⟩ :=
        exists_nontriv_lincomb_fin (fun i : Fin (n + 1) ↦ fun k : Fin n ↦ v i.castSucc k.succ)
      refine ⟨Fin.snoc w 0, ⟨i0.castSucc, by simpa using hi0⟩, fun k ↦ ?_⟩
      refine Fin.cases ?_ (fun k' ↦ ?_) k
      · simp [h0]
      · rw [Fin.sum_univ_castSucc]; simp [hw k']
    · push Not at h0
      obtain ⟨j, hj⟩ := h0
      let σ : Equiv.Perm (Fin (n + 2)) := Equiv.swap j (Fin.last (n + 1))
      let u : Fin (n + 2) → Fin (n + 1) → K := fun i ↦ v (σ i)
      have hu_last : u (Fin.last (n + 1)) 0 ≠ 0 := by
        simpa [u, σ] using hj
      let u' : Fin (n + 1) → Fin n → K := fun i k ↦
        u i.castSucc k.succ - (u i.castSucc 0 / u (Fin.last (n + 1)) 0) * u (Fin.last (n + 1)) k.succ
      obtain ⟨w', ⟨i0, hi0⟩, hw'⟩ := exists_nontriv_lincomb_fin u'
      let cLast : K := -(∑ i : Fin (n + 1), w' i * (u i.castSucc 0 / u (Fin.last (n + 1)) 0))
      let w0 : Fin (n + 2) → K := Fin.snoc w' cLast
      refine ⟨fun i ↦ w0 (σ i), ⟨σ i0.castSucc, ?_⟩, fun k ↦ ?_⟩
      · simp only [σ, Equiv.swap_apply_self, w0, Fin.snoc_castSucc]; exact hi0
      · have hsum : ∑ i : Fin (n + 2), w0 (σ i) * v i k = ∑ i : Fin (n + 2), w0 i * u i k := by
          refine Fintype.sum_equiv σ _ _ fun i ↦ ?_
          simp only [u, σ, Equiv.swap_apply_self]
        rw [hsum, Fin.sum_univ_castSucc]
        simp only [w0, Fin.snoc_castSucc, Fin.snoc_last]
        refine Fin.cases ?_ (fun k' ↦ ?_) k
        · simp only [cLast, neg_mul, Finset.sum_mul]
          have hterm : ∀ i : Fin (n + 1),
              w' i * (u i.castSucc 0 / u (Fin.last (n + 1)) 0) * u (Fin.last (n + 1)) 0 =
                w' i * u i.castSucc 0 := fun i ↦ by
            rw [mul_assoc, div_mul_cancel₀ _ hu_last]
          simp_rw [hterm]
          ring
        · have hrew := hw' k'
          simp only [u', mul_sub, Finset.sum_sub_distrib, ← mul_assoc] at hrew
          simp only [cLast, neg_mul, Finset.sum_mul]
          linear_combination hrew

/-- Embed the shifted middle variables `(x₂, x₃, x₄)` into `Fin 5` as `(2, 3, 4)`. -/
private def upMidToFin5 (i : Fin 3) : Fin 5 := i.succ.succ

/-- Embed `(x₀, x₁, x₂)` into `Fin 5` as `(0, 1, 2)`. -/
private def lowMidToFin5 (i : Fin 3) : Fin 5 := i.castSucc.castSucc

private theorem midToFin5_injective : Injective midToFin5 := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [midToFin5]

private theorem upMidToFin5_injective : Injective upMidToFin5 := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [upMidToFin5]

private theorem lowMidToFin5_injective : Injective lowMidToFin5 := by
  intro a b h; fin_cases a <;> fin_cases b <;> simp_all [lowMidToFin5]

private theorem numN_rename_midToFin5 (P : MvPolynomial (Vertex 4) K) (q : MvPolynomial (Fin 3) K) :
    numN P (rename midToFin5 q) = centreD P * rename Fin.castSucc q := by
  rw [numN, coeff_rename_single_of_notMem_range midToFin5 q (fun i ↦ by fin_cases i <;> decide)]
  have hev : eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K) (rename midToFin5 q) =
      rename Fin.castSucc q := by
    rw [eval₂_rename, rename_eq_eval₂]
    congr 1; funext i; fin_cases i <;> rfl
  rw [hev]; simp

private theorem numN'_rename_midToFin5 (P : MvPolynomial (Vertex 4) K) (q : MvPolynomial (Fin 3) K) :
    numN' P (rename midToFin5 q) = centreE P * rename Fin.succ q := by
  rw [numN', coeff_rename_single_of_notMem_range midToFin5 q (fun i ↦ by fin_cases i <;> decide)]
  have hev : eval₂ C (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K) (rename midToFin5 q) =
      rename Fin.succ q := by
    rw [eval₂_rename, rename_eq_eval₂]
    congr 1; funext i; fin_cases i <;> rfl
  rw [hev]; simp

private theorem numN_rename_upMidToFin5 (P : MvPolynomial (Vertex 4) K) (q : MvPolynomial (Fin 3) K) :
    numN P (rename upMidToFin5 q) = centreD P * rename Fin.succ q := by
  rw [numN, coeff_rename_single_of_notMem_range upMidToFin5 q (fun i ↦ by fin_cases i <;> decide)]
  have hev : eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K) (rename upMidToFin5 q) =
      rename Fin.succ q := by
    rw [eval₂_rename, rename_eq_eval₂]
    congr 1; funext i; fin_cases i <;> rfl
  rw [hev]; simp

private theorem layerShift_rename_castSucc {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0)
    (q : MvPolynomial (Fin 3) K) :
    layerShift hΔ (toFF4 (rename Fin.castSucc q)) = toFF4 (rename Fin.succ q) := by
  rw [layerShift_toFF4, shiftPolyHom, coe_eval₂Hom, eval₂_rename, rename_eq_eval₂, hom_eval₂]
  congr 1; funext i; fin_cases i <;> rfl

private theorem layerShift_rename_succ {P : MvPolynomial (Vertex 4) K} (hΔ : layerDisc P ≠ 0)
    {q : MvPolynomial (Fin 3) K} (hq : q.totalDegree ≤ 1) :
    layerShift hΔ (toFF4 (rename Fin.succ q)) =
      toFF4 (numN' P (rename upMidToFin5 q)) / toFF4 (centreE P) := by
  have hD : toFF4 (centreD P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreD_ne_zero hΔ)
  have hG : (rename upMidToFin5 q).totalDegree ≤ 1 :=
    (totalDegree_rename_le _ _).trans hq
  have h := layerShift_numN_div_D hΔ hG
  rw [numN_rename_upMidToFin5, map_mul, mul_div_cancel_left₀ _ hD] at h
  exact h

private theorem degreeOf_3_centreD {P : MvPolynomial (Vertex 4) K} (hα : layerAlpha P = 1) :
    (centreD P).degreeOf 3 = 1 := by
  rw [centreD, hα, map_one, one_mul]
  have hβ3 : (rename Fin.castSucc (layerBeta P)).degreeOf 3 = 0 :=
    degreeOf_rename_eq_zero_of_notMem_range Fin.castSucc _ (fun i ↦ Fin.ne_of_lt i.is_lt)
  have hle : (X 3 + rename Fin.castSucc (layerBeta P) : R4 K).degreeOf 3 ≤ 1 :=
    (degreeOf_add_le 3 _ _).trans (max_le (by simp) (by omega))
  have hge : 1 ≤ (X 3 + rename Fin.castSucc (layerBeta P) : R4 K).degreeOf 3 := by
    have hc : (X 3 + rename Fin.castSucc (layerBeta P) : R4 K).coeff (Finsupp.single 3 1) = 1 := by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X,
        coeff_rename_single_of_notMem_range Fin.castSucc _ (fun i ↦ Fin.ne_of_lt i.is_lt)]
      simp
    have hmem : Finsupp.single 3 1 ∈ (X 3 + rename Fin.castSucc (layerBeta P) : R4 K).support :=
      mem_support_iff.mpr (by rw [hc]; exact one_ne_zero)
    simpa using monomial_le_degreeOf 3 hmem
  omega

private theorem degreeOf_0_centreE {P : MvPolynomial (Vertex 4) K} (hα : layerAlpha P = 1) :
    (centreE P).degreeOf 0 = 1 := by
  rw [centreE, hα, map_one, one_mul]
  have hγ0 : (rename Fin.succ (layerGamma P)).degreeOf 0 = 0 :=
    degreeOf_rename_eq_zero_of_notMem_range Fin.succ _ (fun i ↦ Fin.succ_ne_zero i)
  have hle : (X 0 + rename Fin.succ (layerGamma P) : R4 K).degreeOf 0 ≤ 1 :=
    (degreeOf_add_le 0 _ _).trans (max_le (by simp) (by omega))
  have hge : 1 ≤ (X 0 + rename Fin.succ (layerGamma P) : R4 K).degreeOf 0 := by
    have hc : (X 0 + rename Fin.succ (layerGamma P) : R4 K).coeff (Finsupp.single 0 1) = 1 := by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X,
        coeff_rename_single_of_notMem_range Fin.succ _ (fun i ↦ Fin.succ_ne_zero i)]
      simp
    have hmem : Finsupp.single 0 1 ∈ (X 0 + rename Fin.succ (layerGamma P) : R4 K).support :=
      mem_support_iff.mpr (by rw [hc]; exact one_ne_zero)
    simpa using monomial_le_degreeOf 0 hmem
  omega

private theorem totalDegree_centreD_eq_one {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hα : layerAlpha P = 1) :
    (centreD P).totalDegree = 1 := by
  have hle := totalDegree_centreD_le hQ
  have hge : 1 ≤ (centreD P).totalDegree := by
    rw [← degreeOf_3_centreD hα]; exact degreeOf_le_totalDegree (centreD P) 3
  omega

private theorem totalDegree_centreE_eq_one {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hα : layerAlpha P = 1) :
    (centreE P).totalDegree = 1 := by
  have hle := totalDegree_centreE_le hQ
  have hge : 1 ≤ (centreE P).totalDegree := by
    rw [← degreeOf_0_centreE hα]; exact degreeOf_le_totalDegree (centreE P) 0
  omega

private theorem numN_inj {P : MvPolynomial (Vertex 4) K}
    (hΔ : layerDisc P ≠ 0) (hα : layerAlpha P ≠ 0)
    {G₁ G₂ : MvPolynomial (Fin 5) K} (hG₁ : G₁.totalDegree ≤ 1) (hG₂ : G₂.totalDegree ≤ 1)
    (heq : numN P G₁ = numN P G₂) : G₁ = G₂ := by
  have hsub : (G₁ - G₂).totalDegree ≤ 1 := by
    rw [sub_eq_add_neg]; exact (totalDegree_add _ _).trans (max_le hG₁ (by simpa using hG₂))
  have h0 : numN P (G₁ - G₂) = 0 := by rw [numN_sub, heq, sub_self]
  exact sub_eq_zero.mp (numN_eq_zero_imp_zero_of_alpha_ne_zero hΔ hα hsub h0)

private theorem numN'_inj {P : MvPolynomial (Vertex 4) K}
    (hΔ : layerDisc P ≠ 0) (hα : layerAlpha P ≠ 0)
    {G₁ G₂ : MvPolynomial (Fin 5) K} (hG₁ : G₁.totalDegree ≤ 1) (hG₂ : G₂.totalDegree ≤ 1)
    (heq : numN' P G₁ = numN' P G₂) : G₁ = G₂ := by
  have hsub : (G₁ - G₂).totalDegree ≤ 1 := by
    rw [sub_eq_add_neg]; exact (totalDegree_add _ _).trans (max_le hG₁ (by simpa using hG₂))
  have h0 : numN' P (G₁ - G₂) = 0 := by rw [numN'_sub, heq, sub_self]
  exact sub_eq_zero.mp (numN'_eq_zero_imp_zero_of_alpha_ne_zero hΔ hα hsub h0)

/-- Canonical form (4) for `numN`: `N[G] = D * A - m * Δ`, with `A.totalDegree ≤ 1`. -/
private theorem numN_canonical_form {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hα : layerAlpha P = 1)
    {G : MvPolynomial (Fin 5) K} (hG : G.totalDegree ≤ 1) :
    ∃ A : R4 K, A.totalDegree ≤ 1 ∧
      numN P G = centreD P * A - C (G.coeff (Finsupp.single 0 1)) * centreDelta0 P := by
  set m := G.coeff (Finsupp.single 0 1)
  set A : R4 K := eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K) G -
    C m * rename Fin.castSucc (layerGamma P)
  refine ⟨A, ?_, ?_⟩
  · have hev : (eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K) G).totalDegree ≤ 1 := by
      conv_lhs => rw [eq_affine_of_totalDegree_le_one hG]
      rw [eval₂_add, eval₂_C, eval₂_sum]
      refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
      rw [eval₂_mul, eval₂_C, eval₂_X]
      refine (totalDegree_C_mul_le _ _).trans ?_
      fin_cases i <;> simp
    have hγ : (C m * rename Fin.castSucc (layerGamma P)).totalDegree ≤ 1 :=
      (totalDegree_C_mul_le _ _).trans ((totalDegree_rename_le _ _).trans (totalDegree_layerGamma_le hQ))
    rw [show A = eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K) G +
      -(C m * rename Fin.castSucc (layerGamma P)) from sub_eq_add_neg _ _]
    exact (totalDegree_add _ _).trans (max_le hev (by simpa using hγ))
  · simp only [A, numN, centreD, centrePsiNum, centreDelta0, layerDisc, hα, map_one, one_mul,
      map_sub, map_mul]
    ring

/-- Canonical form (4) for `numN'`: `N'[G] = E * A' - n * Δ^σ`, with `A'.totalDegree ≤ 1`. -/
private theorem numN'_canonical_form {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hα : layerAlpha P = 1)
    {G : MvPolynomial (Fin 5) K} (hG : G.totalDegree ≤ 1) :
    ∃ A' : R4 K, A'.totalDegree ≤ 1 ∧
      numN' P G = centreE P * A' - C (G.coeff (Finsupp.single 4 1)) * centreDelta1 P := by
  set n := G.coeff (Finsupp.single 4 1)
  set A' : R4 K := eval₂ C (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K) G -
    C n * rename Fin.succ (layerBeta P)
  refine ⟨A', ?_, ?_⟩
  · have hev : (eval₂ C (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K) G).totalDegree ≤ 1 := by
      conv_lhs => rw [eq_affine_of_totalDegree_le_one hG]
      rw [eval₂_add, eval₂_C, eval₂_sum]
      refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
      rw [eval₂_mul, eval₂_C, eval₂_X]
      refine (totalDegree_C_mul_le _ _).trans ?_
      fin_cases i <;> simp
    have hβ : (C n * rename Fin.succ (layerBeta P)).totalDegree ≤ 1 :=
      (totalDegree_C_mul_le _ _).trans ((totalDegree_rename_le _ _).trans (totalDegree_layerBeta_le hQ))
    rw [show A' = eval₂ C (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K) G +
      -(C n * rename Fin.succ (layerBeta P)) from sub_eq_add_neg _ _]
    exact (totalDegree_add _ _).trans (max_le hev (by simpa using hβ))
  · simp only [A', numN', centreE, centrePhiNum, centreDelta1, layerDisc, hα, map_one, one_mul,
      map_sub, map_mul]
    ring

/-- If `N'[G]` is independent of `x₁` (`degreeOf 0 = 0`), then `G = n * D_5`. -/
private theorem eq_C_mul_bot4V_of_numN'_deg0_zero {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hΔ : layerDisc P ≠ 0) (hα : layerAlpha P = 1)
    {G : MvPolynomial (Fin 5) K} (hG : G.totalDegree ≤ 1)
    (hdeg0 : (numN' P G).degreeOf 0 = 0) :
    G = C (G.coeff (Finsupp.single 4 1)) * layerGrad P bot4V := by
  set n := G.coeff (Finsupp.single 4 1)
  obtain ⟨A', _, hform⟩ := numN'_canonical_form hQ hα hG
  have hEA' : centreE P * A' = numN' P G + C n * centreDelta1 P := by
    linear_combination -hform
  have hΔ1_0 : (centreDelta1 P).degreeOf 0 = 0 :=
    degreeOf_rename_eq_zero_of_notMem_range Fin.succ _ (fun i ↦ Fin.succ_ne_zero i)
  have hEA'_0 : (centreE P * A').degreeOf 0 = 0 := by
    rw [hEA']
    have h1 := degreeOf_add_le 0 (numN' P G) (C n * centreDelta1 P)
    have h2 : (C n * centreDelta1 P).degreeOf 0 ≤ 0 := by
      have := degreeOf_mul_le 0 (C n) (centreDelta1 P)
      rw [degreeOf_C, hΔ1_0, zero_add] at this; exact this
    omega
  have hA'0 : A' = 0 := by
    by_contra hne
    rw [degreeOf_mul_eq (centreE_ne_zero hΔ) hne, degreeOf_0_centreE hα] at hEA'_0
    omega
  have hN'_eq : numN' P G = numN' P (C n * layerGrad P bot4V) := by
    rw [hform, hA'0, mul_zero, zero_sub, numN'_C_mul_arg, numN'_bot4V hQ]; ring
  exact numN'_inj hΔ (by rw [hα]; exact one_ne_zero) hG
    ((totalDegree_C_mul_le _ _).trans (totalDegree_layerGrad_le hQ bot4V)) hN'_eq

private theorem pderiv_mid_layerPoly {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (i : Fin 3) :
    pderiv (midToFin5 i) (layerPoly P) =
      rename midToFin5 (pderiv i (layerBeta P)) * X 0 +
      rename midToFin5 (pderiv i (layerGamma P)) * X 4 +
      rename midToFin5 (pderiv i (layerDelta P)) := by
  have h0 : midToFin5 i ≠ (0 : Fin 5) := by fin_cases i <;> decide
  have h4 : midToFin5 i ≠ (4 : Fin 5) := by fin_cases i <;> decide
  rw [layerPoly_eq_decomp hQ]
  simp only [map_add, Derivation.leibniz, pderiv_X, smul_eq_mul, pderiv_C,
    pderiv_rename_of_injective midToFin5_injective, Pi.single_eq_of_ne (Ne.symm h0),
    Pi.single_eq_of_ne (Ne.symm h4)]
  ring

private theorem pderiv_0_pderiv_mid_layerPoly {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (i : Fin 3) :
    pderiv 0 (pderiv (midToFin5 i) (layerPoly P)) =
      C ((layerBeta P).coeff (Finsupp.single i 1)) := by
  rw [pderiv_mid_layerPoly hQ i]
  have hnot : ∀ j : Fin 3, midToFin5 j ≠ (0 : Fin 5) := fun j ↦ by fin_cases j <;> decide
  simp only [map_add, Derivation.leibniz, pderiv_X, smul_eq_mul,
    pderiv_rename_of_notMem_range midToFin5 _ hnot]
  rw [pderiv_eq_C_of_totalDegree_le_one (totalDegree_layerBeta_le hQ) i, rename_C]
  simp

private theorem pderiv_4_pderiv_mid_layerPoly {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (i : Fin 3) :
    pderiv 4 (pderiv (midToFin5 i) (layerPoly P)) =
      C ((layerGamma P).coeff (Finsupp.single i 1)) := by
  rw [pderiv_mid_layerPoly hQ i]
  have hnot : ∀ j : Fin 3, midToFin5 j ≠ (4 : Fin 5) := fun j ↦ by fin_cases j <;> decide
  simp only [map_add, Derivation.leibniz, pderiv_X, smul_eq_mul,
    pderiv_rename_of_notMem_range midToFin5 _ hnot]
  rw [pderiv_eq_C_of_totalDegree_le_one (totalDegree_layerGamma_le hQ) i, rename_C]
  simp

private theorem pderiv_disc_eq_zero_of_pderiv_mid_layerPoly_eq_zero {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (i : Fin 3) (h0 : pderiv (midToFin5 i) (layerPoly P) = 0) :
    pderiv i (layerBeta P) = 0 ∧ pderiv i (layerGamma P) = 0 ∧
      pderiv i (layerDelta P) = 0 ∧ pderiv i (layerDisc P) = 0 := by
  have hβ : pderiv i (layerBeta P) = 0 := by
    have h := congrArg (pderiv (0 : Fin 5)) h0
    rw [pderiv_0_pderiv_mid_layerPoly hQ i, map_zero] at h
    rw [pderiv_eq_C_of_totalDegree_le_one (totalDegree_layerBeta_le hQ) i, C_eq_zero.mp h, map_zero]
  have hγ : pderiv i (layerGamma P) = 0 := by
    have h := congrArg (pderiv (4 : Fin 5)) h0
    rw [pderiv_4_pderiv_mid_layerPoly hQ i, map_zero] at h
    rw [pderiv_eq_C_of_totalDegree_le_one (totalDegree_layerGamma_le hQ) i, C_eq_zero.mp h, map_zero]
  have hδ : pderiv i (layerDelta P) = 0 := by
    rw [pderiv_mid_layerPoly hQ i] at h0
    simp only [hβ, hγ, map_zero, zero_mul, zero_add] at h0
    exact (rename_eq_zero_iff_of_injective _ midToFin5_injective).mp h0
  have hΔ : pderiv i (layerDisc P) = 0 := by
    rw [layerDisc, map_sub, pderiv_C_mul, Derivation.leibniz, hδ, hβ, hγ]; simp
  exact ⟨hβ, hγ, hδ, hΔ⟩

private theorem filter_weightFin5_one :
    Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 1) = Finset.univ.image single4V := by
  decide

private theorem filter_weightFin5_three :
    Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 3) = Finset.univ.image lagW3 := by
  decide

private theorem single4V_injective : Injective single4V := by
  intro i j h; by_contra hij
  have := congrFun h i; simp [single4V, bot4V, hij] at this

private theorem lagW3_injective : Injective lagW3 := by
  intro i j h; by_contra hij
  have := congrFun h i; simp [lagW3, hij] at this

private theorem pderiv_1_layerPoly_eq_sum (P : MvPolynomial (Vertex 4) K) :
    pderiv 1 (layerPoly P) = ∑ i : Fin 4, layerGrad P (single4V i) := by
  rw [pderiv_layerPoly, filter_weightFin5_one,
    Finset.sum_image (fun a _ b _ h ↦ single4V_injective h)]

private theorem coeff_0_layerGrad_single4V {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    (i : Fin 4) :
    (layerGrad P (single4V i)).coeff (Finsupp.single 0 1) = pCoeff P i := by
  have h := pderiv_0_layerGrad_single4V hQ i
  rw [pderiv_eq_C_of_totalDegree_le_one (totalDegree_layerGrad_le hQ _) 0] at h
  exact eq_of_C_eq h

private theorem coeff_4_layerGrad_lagW3 {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    (i : Fin 4) :
    (layerGrad P (lagW3 i)).coeff (Finsupp.single 4 1) = rCoeff P i := by
  have h := pderiv_4_layerGrad_lagW3 hQ i
  rw [pderiv_eq_C_of_totalDegree_le_one (totalDegree_layerGrad_le hQ _) 4] at h
  exact eq_of_C_eq h

private theorem sum_pCoeff_eq_beta1 {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) :
    ∑ i : Fin 4, pCoeff P i = (layerBeta P).coeff (Finsupp.single 0 1) := by
  have h := congrArg (pderiv (0 : Fin 5)) (pderiv_1_layerPoly_eq_sum P)
  have h1 : (1 : Fin 5) = midToFin5 0 := rfl
  rw [h1, pderiv_0_pderiv_mid_layerPoly hQ 0, map_sum] at h
  simp only [pderiv_0_layerGrad_single4V hQ, ← map_sum] at h
  exact eq_of_C_eq h.symm

private theorem coeff_0_layerGrad_top4V {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) :
    (layerGrad P top4V).coeff (Finsupp.single 0 1) = layerAlpha P := by
  rw [layerGrad_top4V hQ, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_X,
    coeff_rename_single_of_notMem_range midToFin5 _ (fun i ↦ by fin_cases i <;> decide)]
  simp

private theorem filter_single4V_true (i : Fin 4) :
    Finset.univ.filter (fun j : Fin 4 ↦ single4V i j = true) = {i} := by
  revert i; decide

private theorem filter_insert4V_true (n : Fin 4) (v : Vertex 4) (hvn : v n = false) :
    Finset.univ.filter (fun j : Fin 4 ↦ insert4V n v j = true) =
      insert n (Finset.univ.filter (fun j : Fin 4 ↦ v j = true)) := by
  revert n v hvn; decide

private theorem exists_single4V_w1 (v : Vertex 4) (hw : weight v = 1) :
    ∃ i : Fin 4, v = single4V i := by
  revert v hw; decide

private theorem exists_pair_w2 (v : Vertex 4) (hw : weight v = 2) :
    ∃ i j : Fin 4, i ≠ j ∧ v = insert4V j (single4V i) := by
  revert v hw; decide

private theorem exists_lagW3_w3 (v : Vertex 4) (hw : weight v = 3) :
    ∃ m : Fin 4, v = lagW3 m := by
  revert v hw; decide

end DistinctHelpers

/-! ## 2. Constant singleton ratios are impossible -/

section ConstantSingletonRatios

variable {K : Type*} [Field K] [CharZero K]

/-- §2.1: For `α = 1`, `Δ ≠ 0`, the layer derivative `F₁ = ∂₁ F` cannot vanish. -/
private theorem pderiv_1_layerPoly_ne_zero {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P))
    (hcRev : Consistent5 (polyFn (complementPoly P)))
    (hα : layerAlpha P = 1) (hΔ : layerDisc P ≠ 0) :
    pderiv 1 (layerPoly P) ≠ 0 := by
  have : Infinite K := infinite_of_charZero
  intro hF1
  have hα0 : layerAlpha P ≠ 0 := by rw [hα]; exact one_ne_zero
  have hF1' : pderiv (midToFin5 0) (layerPoly P) = 0 := hF1
  have hΔ_pderiv : pderiv 0 (layerDisc P) = 0 :=
    (pderiv_disc_eq_zero_of_pderiv_mid_layerPoly_eq_zero hQ 0 hF1').2.2.2
  have hΔ_deg0 : (layerDisc P).degreeOf 0 = 0 := degreeOf_eq_zero_of_pderiv_eq_zero hΔ_pderiv
  have hΔ0_deg0 : (centreDelta0 P).degreeOf 0 = 0 := by
    rw [centreDelta0]
    have h0 : (0 : Fin 4) = Fin.castSucc (0 : Fin 3) := rfl
    rw [h0, degreeOf_rename_of_injective (Fin.castSucc_injective 3), hΔ_deg0]
  have hΔ1_deg0 : (centreDelta1 P).degreeOf 0 = 0 :=
    degreeOf_rename_eq_zero_of_notMem_range Fin.succ _ (fun i ↦ Fin.succ_ne_zero i)
  have hprod_deg0 : (centreDelta0 P * centreDelta1 P).degreeOf 0 = 0 := by
    rw [degreeOf_mul_eq (centreDelta0_ne_zero hΔ) (centreDelta1_ne_zero hΔ), hΔ0_deg0, hΔ1_deg0]
  have hsingle_eq (i : Fin 4) :
      layerGrad P (single4V i) = C (pCoeff P i) * layerGrad P top4V ∧ pCoeff P i ≠ 0 := by
    have hcomp := numN_complementary hQ hc hΔ i
    have hN'_deg0 : (numN' P (layerGrad P (lagW3 i))).degreeOf 0 = 0 := by
      have hd := congrArg (MvPolynomial.degreeOf 0) hcomp
      rw [degreeOf_mul_eq (numN_ne_zero hQ hc hΔ _) (numN'_ne_zero hQ hc hΔ _), hprod_deg0] at hd
      omega
    have hlag := eq_C_mul_bot4V_of_numN'_deg0_zero hQ hΔ hα
      (totalDegree_layerGrad_le hQ (lagW3 i)) hN'_deg0
    rw [coeff_4_layerGrad_lagW3 hQ i] at hlag
    have hr_ne : rCoeff P i ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_mul] at hlag
      exact numN'_ne_zero hQ hc hΔ (lagW3 i) (by rw [hlag]; simp [numN'])
    have hN'_lag : numN' P (layerGrad P (lagW3 i)) = C (-rCoeff P i) * centreDelta1 P := by
      rw [hlag, numN'_C_mul_arg, numN'_bot4V hQ]; simp [map_neg]
    rw [hN'_lag] at hcomp
    have hN_single : numN P (layerGrad P (single4V i)) =
        numN P (C (rCoeff P i)⁻¹ * layerGrad P top4V) := by
      rw [numN_C_mul_arg, numN_top4V hQ]
      have h1 : (numN P (layerGrad P (single4V i)) * C (-rCoeff P i)) * centreDelta1 P =
          centreDelta0 P * centreDelta1 P := by linear_combination hcomp
      have h2 := mul_right_cancel₀ (centreDelta1_ne_zero hΔ) h1
      have h3 := congrArg (C (-(rCoeff P i)⁻¹) * ·) h2
      have hinv : C (-(rCoeff P i)⁻¹) * C (-rCoeff P i) = (1 : R4 K) := by
        rw [← map_mul]; simp [inv_mul_cancel₀ hr_ne]
      have h4 : numN P (layerGrad P (single4V i)) = C (-(rCoeff P i)⁻¹) * centreDelta0 P := by
        linear_combination h3 - numN P (layerGrad P (single4V i)) * hinv
      rw [h4, map_neg]; ring
    have hG_eq : layerGrad P (single4V i) = C (rCoeff P i)⁻¹ * layerGrad P top4V :=
      numN_inj hΔ hα0 (totalDegree_layerGrad_le hQ _)
        ((totalDegree_C_mul_le _ _).trans (totalDegree_layerGrad_le hQ _)) hN_single
    have hp_eq : pCoeff P i = (rCoeff P i)⁻¹ := by
      have hc0 := congrArg (fun p : MvPolynomial (Fin 5) K ↦ p.coeff (Finsupp.single 0 1)) hG_eq
      rw [coeff_0_layerGrad_single4V hQ i, coeff_C_mul, coeff_0_layerGrad_top4V hQ, hα, mul_one] at hc0
      exact hc0
    exact ⟨by rw [hp_eq]; exact hG_eq, by rw [hp_eq]; exact inv_ne_zero hr_ne⟩
  have hp_const (i j : Fin 4) : pCoeff P i = pCoeff P j := by
    have hmob := exact_lower_mobius hQ hcRev hΔ i j
    rw [(hsingle_eq i).1, (hsingle_eq j).1, numN'_C_mul_arg, numN'_C_mul_arg, numN'_top4V hQ] at hmob
    have hzero : centreD P * centreE P * C (pCoeff P i - pCoeff P j) = 0 := by
      linear_combination hmob
    have hDE : centreD P * centreE P ≠ 0 := mul_ne_zero (centreD_ne_zero hΔ) (centreE_ne_zero hΔ)
    exact sub_eq_zero.mp (C_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hDE))
  have hsum : pderiv 1 (layerPoly P) = C (4 * pCoeff P 0) * layerGrad P top4V := by
    rw [pderiv_1_layerPoly_eq_sum]
    simp_rw [fun i ↦ (hsingle_eq i).1, fun i ↦ hp_const i 0]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      show ((4 : ℕ) : MvPolynomial (Fin 5) K) = C (4 : K) by rw [Nat.cast_ofNat, map_ofNat],
      ← map_mul]
  rw [hF1] at hsum
  have h4p : (4 * pCoeff P 0 : K) ≠ 0 := mul_ne_zero (by norm_num) (hsingle_eq 0).2
  have htop0 : layerGrad P top4V = 0 :=
    (mul_eq_zero.mp hsum.symm).resolve_left (mt C_eq_zero.mp h4p)
  exact numN_ne_zero hQ hc hΔ top4V (by rw [htop0]; simp [numN])

/-- §2.1: By corner reversal, `F₃ = ∂₃ F` cannot vanish either. -/
private theorem pderiv_3_layerPoly_ne_zero {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P))
    (hcRev : Consistent5 (polyFn (complementPoly P)))
    (hα : layerAlpha P = 1) (hΔ : layerDisc P ≠ 0) :
    pderiv 3 (layerPoly P) ≠ 0 := by
  intro hF3
  have hΔ' : layerDisc (complementPoly P) ≠ 0 := by
    rw [layerDisc_complementPoly]
    intro h0
    exact hΔ ((rename_eq_zero_iff_of_injective (layerDisc P) Fin.rev_injective).mp h0)
  have h1 : pderiv 1 (layerPoly (complementPoly P)) = 0 := by
    rw [layerPoly_complementPoly, show (1 : Fin 5) = Fin.rev (3 : Fin 5) from rfl,
      pderiv_rename_of_injective Fin.rev_injective, hF3, map_zero]
  exact pderiv_1_layerPoly_ne_zero (isQuadric_complementPoly hQ) hcRev
    (by rwa [complementPoly_involutive]) (by rw [layerAlpha_complementPoly, hα]) hΔ' h1

/-- §2.2–§2.3: Constant singleton ratios are impossible when `α = 1` and `Δ = L * M` with
non-associate degree-1 factors `L, M`. -/
private theorem false_of_constant_singleton_ratios {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P))
    (hcRev : Consistent5 (polyFn (complementPoly P)))
    (hα : layerAlpha P = 1)
    {L M : MvPolynomial (Fin 3) K}
    (hL : L.totalDegree = 1) (hM : M.totalDegree = 1)
    (hLM : ¬ Associated L M)
    (hdisc : layerDisc P = L * M)
    (A1 : MvPolynomial (Fin 5) K) (hA1_deg : A1.totalDegree ≤ 1)
    (c : Fin 4 → K) (hc_ne : ∀ i, c i ≠ 0)
    (hsingle : ∀ i : Fin 4, layerGrad P (single4V i) = C (c i) * A1) : False := by
  classical
  have : Infinite K := infinite_of_charZero
  have hα0 : layerAlpha P ≠ 0 := by rw [hα]; exact one_ne_zero
  have hL0 : L ≠ 0 := ne_zero_of_totalDegree_eq_one hL
  have hM0 : M ≠ 0 := ne_zero_of_totalDegree_eq_one hM
  have hΔ : layerDisc P ≠ 0 := by rw [hdisc]; exact mul_ne_zero hL0 hM0
  -- Monomial products `c^v` and weight representatives `A k`.
  let cPow (v : Vertex 4) : K := ∏ i ∈ Finset.univ.filter (fun i : Fin 4 ↦ v i = true), c i
  have hcPow_ne (v : Vertex 4) : cPow v ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hc_ne i
  have hcPow_bot : cPow bot4V = 1 := by simp [cPow, bot4V]
  have hcPow_single (i : Fin 4) : cPow (single4V i) = c i := by
    simp [cPow, filter_single4V_true i]
  have hcPow_insert (n : Fin 4) (v : Vertex 4) (hvn : v n = false) :
      cPow (insert4V n v) = c n * cPow v := by
    have hnot : n ∉ Finset.univ.filter (fun j : Fin 4 ↦ v j = true) := by simp [hvn]
    simp [cPow, filter_insert4V_true n v hvn, Finset.prod_insert hnot]
  let Cprod : K := cPow top4V
  have hCprod_ne : Cprod ≠ 0 := hcPow_ne top4V
  have hCprod_eq : Cprod = c 0 * c 1 * c 2 * c 3 := by
    simp only [Cprod, cPow, top4V, Finset.filter_true, Fin.prod_univ_four]
  have hcPow_lagW3_mul (i : Fin 4) : cPow (lagW3 i) * c i = Cprod := by
    have h := hcPow_insert i (lagW3 i) (lagW3_apply_self i)
    rw [insert4V_lagW3] at h
    linear_combination h.symm
  -- Define the five affine weight representatives `A : Fin 5 → MvPolynomial (Fin 5) K`.
  let v2₀ : Vertex 4 := insert4V 1 (single4V 0)
  let A2 : MvPolynomial (Fin 5) K := C (cPow v2₀)⁻¹ * layerGrad P v2₀
  let A3 : MvPolynomial (Fin 5) K := C (cPow (lagW3 0))⁻¹ * layerGrad P (lagW3 0)
  let A4 : MvPolynomial (Fin 5) K := C Cprod⁻¹ * layerGrad P top4V
  let A : Fin 5 → MvPolynomial (Fin 5) K := ![layerGrad P bot4V, A1, A2, A3, A4]
  have hA_deg (k : Fin 5) : (A k).totalDegree ≤ 1 := by
    fin_cases k
    · exact totalDegree_layerGrad_le hQ bot4V
    · exact hA1_deg
    · exact (totalDegree_C_mul_le _ _).trans (totalDegree_layerGrad_le hQ _)
    · exact (totalDegree_C_mul_le _ _).trans (totalDegree_layerGrad_le hQ _)
    · exact (totalDegree_C_mul_le _ _).trans (totalDegree_layerGrad_le hQ _)
  -- Step A: `layerGrad P v = C (cPow v) * A (weightFin5 v)` and numerator recurrence for all weights.
  have hgrad_w2 (v : Vertex 4) (hw : weight v = 2) : layerGrad P v = C (cPow v) * A2 := by
    obtain ⟨i, j, hij, rfl⟩ := exists_pair_w2 v hw
    have h1 := numN_first_jet hQ hc hΔ (single4V i) j (by simp [single4V, bot4V, Ne.symm hij])
    have h2 := numN_first_jet hQ hc hΔ (single4V 0) 1 (by decide)
    rw [hsingle i, hsingle j, numN'_C_mul_arg, numN_C_mul_arg] at h1
    rw [hsingle 0, hsingle 1, numN'_C_mul_arg, numN_C_mul_arg] at h2
    have hcp1 : cPow (insert4V j (single4V i)) = c j * c i := by
      rw [hcPow_insert j _ (by simp [single4V, bot4V, Ne.symm hij]), hcPow_single]
    have hcp0 : cPow v2₀ = c 1 * c 0 := by
      rw [hcPow_insert 1 _ (by decide), hcPow_single]
    have hmul : (-centreDelta1 P) * numN P (layerGrad P (insert4V j (single4V i))) =
        (-centreDelta1 P) * numN P (C (cPow (insert4V j (single4V i))) * A2) := by
      simp only [A2, numN_C_mul_arg]
      have hinv : C (cPow v2₀)⁻¹ * C (c 1 * c 0) = (1 : R4 K) := by
        rw [← map_mul, hcp0, inv_mul_cancel₀ (mul_ne_zero (hc_ne 1) (hc_ne 0)), map_one]
      have h1' : (-centreDelta1 P) * numN P (layerGrad P (insert4V j (single4V i))) =
          C (c j * c i) * (numN' P A1 * numN P A1) := by
        rw [← h1, map_mul]; ring
      have h2' : (-centreDelta1 P) * numN P (layerGrad P v2₀) =
          C (c 1 * c 0) * (numN' P A1 * numN P A1) := by
        rw [← h2, map_mul]; ring
      rw [h1', hcp1]
      linear_combination -(C (c j * c i) * C (cPow v2₀)⁻¹) * h2' -
        (C (c j * c i) * (numN' P A1 * numN P A1)) * hinv
    have hN_eq := mul_left_cancel₀ (neg_ne_zero.mpr (centreDelta1_ne_zero hΔ)) hmul
    exact numN_inj hΔ hα0 (totalDegree_layerGrad_le hQ _)
      ((totalDegree_C_mul_le _ _).trans (hA_deg 2)) hN_eq
  have hrec1 : numN' P A1 * numN P A1 = -centreDelta1 P * numN P A2 := by
    have h2 := numN_first_jet hQ hc hΔ (single4V 0) 1 (by decide)
    rw [hsingle 0, hsingle 1, numN'_C_mul_arg, numN_C_mul_arg] at h2
    have hcp0 : cPow v2₀ = c 1 * c 0 := by
      rw [hcPow_insert 1 _ (by decide), hcPow_single]
    simp only [A2, numN_C_mul_arg]
    have hinv : C (cPow v2₀)⁻¹ * C (c 1 * c 0) = (1 : R4 K) := by
      rw [← map_mul, hcp0, inv_mul_cancel₀ (mul_ne_zero (hc_ne 1) (hc_ne 0)), map_one]
    have h2' : C (c 1 * c 0) * (numN' P A1 * numN P A1) =
        -centreDelta1 P * numN P (layerGrad P v2₀) := by rw [← h2, map_mul]; ring
    linear_combination C (cPow v2₀)⁻¹ * h2' - (numN' P A1 * numN P A1) * hinv
  have hgrad_w3 (m : Fin 4) : layerGrad P (lagW3 m) = C (cPow (lagW3 m)) * A3 := by
    have hex : ∀ m : Fin 4, ∃ (v : Vertex 4) (n : Fin 4),
        weight v = 2 ∧ v n = false ∧ insert4V n v = lagW3 m := by decide
    obtain ⟨v, n, hwv, hvn, hins⟩ := hex m
    obtain ⟨v0, n0, hwv0, hvn0, hins0⟩ := hex 0
    have h1 := numN_first_jet hQ hc hΔ v n hvn
    have h2 := numN_first_jet hQ hc hΔ v0 n0 hvn0
    rw [hins, hgrad_w2 v hwv, hsingle n, numN'_C_mul_arg, numN_C_mul_arg] at h1
    rw [hins0, hgrad_w2 v0 hwv0, hsingle n0, numN'_C_mul_arg, numN_C_mul_arg] at h2
    have hcp1 : cPow (lagW3 m) = c n * cPow v := by rw [← hins, hcPow_insert n v hvn]
    have hcp0 : cPow (lagW3 0) = c n0 * cPow v0 := by rw [← hins0, hcPow_insert n0 v0 hvn0]
    have hmul : (-centreDelta1 P) * numN P (layerGrad P (lagW3 m)) =
        (-centreDelta1 P) * numN P (C (cPow (lagW3 m)) * A3) := by
      simp only [A3, numN_C_mul_arg]
      have hinv : C (cPow (lagW3 0))⁻¹ * C (c n0 * cPow v0) = (1 : R4 K) := by
        rw [← map_mul, ← hcp0, inv_mul_cancel₀ (hcPow_ne _), map_one]
      have h1' : (-centreDelta1 P) * numN P (layerGrad P (lagW3 m)) =
          C (c n * cPow v) * (numN' P A2 * numN P A1) := by rw [← h1, map_mul]; ring
      have h2' : (-centreDelta1 P) * numN P (layerGrad P (lagW3 0)) =
          C (c n0 * cPow v0) * (numN' P A2 * numN P A1) := by rw [← h2, map_mul]; ring
      rw [h1', hcp1]
      linear_combination -(C (c n * cPow v) * C (cPow (lagW3 0))⁻¹) * h2' -
        (C (c n * cPow v) * (numN' P A2 * numN P A1)) * hinv
    have hN_eq := mul_left_cancel₀ (neg_ne_zero.mpr (centreDelta1_ne_zero hΔ)) hmul
    exact numN_inj hΔ hα0 (totalDegree_layerGrad_le hQ _)
      ((totalDegree_C_mul_le _ _).trans (hA_deg 3)) hN_eq
  have hrec2 : numN' P A2 * numN P A1 = -centreDelta1 P * numN P A3 := by
    have hex : ∃ (v0 : Vertex 4) (n0 : Fin 4),
        weight v0 = 2 ∧ v0 n0 = false ∧ insert4V n0 v0 = lagW3 0 := by decide
    obtain ⟨v0, n0, hwv0, hvn0, hins0⟩ := hex
    have h2 := numN_first_jet hQ hc hΔ v0 n0 hvn0
    rw [hins0, hgrad_w2 v0 hwv0, hsingle n0, numN'_C_mul_arg, numN_C_mul_arg] at h2
    have hcp0 : cPow (lagW3 0) = c n0 * cPow v0 := by rw [← hins0, hcPow_insert n0 v0 hvn0]
    simp only [A3, numN_C_mul_arg]
    have hinv : C (cPow (lagW3 0))⁻¹ * C (c n0 * cPow v0) = (1 : R4 K) := by
      rw [← map_mul, ← hcp0, inv_mul_cancel₀ (hcPow_ne _), map_one]
    have h2' : C (c n0 * cPow v0) * (numN' P A2 * numN P A1) =
        -centreDelta1 P * numN P (layerGrad P (lagW3 0)) := by rw [← h2, map_mul]; ring
    linear_combination C (cPow (lagW3 0))⁻¹ * h2' - (numN' P A2 * numN P A1) * hinv
  have hrec3 : numN' P A3 * numN P A1 = -centreDelta1 P * numN P A4 := by
    have h3 := numN_first_jet hQ hc hΔ (lagW3 0) 0 (lagW3_apply_self 0)
    rw [insert4V_lagW3, hgrad_w3 0, hsingle 0, numN'_C_mul_arg, numN_C_mul_arg] at h3
    simp only [A4, numN_C_mul_arg]
    have hinv : C Cprod⁻¹ * C (cPow (lagW3 0) * c 0) = (1 : R4 K) := by
      rw [← map_mul, hcPow_lagW3_mul 0, inv_mul_cancel₀ hCprod_ne, map_one]
    have h3' : C (cPow (lagW3 0) * c 0) * (numN' P A3 * numN P A1) =
        -centreDelta1 P * numN P (layerGrad P top4V) := by rw [← h3, map_mul]; ring
    linear_combination C Cprod⁻¹ * h3' - (numN' P A3 * numN P A1) * hinv
  have hrec (k : Fin 4) : numN' P (A k.castSucc) * numN P A1 = -centreDelta1 P * numN P (A k.succ) := by
    fin_cases k
    · change numN' P (layerGrad P bot4V) * numN P A1 = -centreDelta1 P * numN P A1
      rw [numN'_bot4V hQ]
    · exact hrec1
    · exact hrec2
    · exact hrec3
  have hgrad_all (v : Vertex 4) : layerGrad P v = C (cPow v) * A (weightFin5 v) := by
    have hle := Cube.CountingCompletion.weight_le v
    rcases Nat.le_succ_iff.mp hle with hle3 | hw4
    · rcases Nat.le_succ_iff.mp hle3 with hle2 | hw3
      · rcases Nat.le_succ_iff.mp hle2 with hle1 | hw2
        · rcases Nat.le_succ_iff.mp hle1 with hw0 | hw1
          · have hv0 : v = bot4V := (weightFin5_eq_zero_iff v).mp (Fin.ext (Nat.eq_zero_of_le_zero hw0))
            subst hv0; simp [A, hcPow_bot]
          · obtain ⟨i, rfl⟩ := exists_single4V_w1 v hw1
            rw [weightFin5_single4V, hcPow_single]; exact hsingle i
        · have hwf : weightFin5 v = 2 := Fin.ext hw2
          rw [hwf]; exact hgrad_w2 v hw2
      · obtain ⟨m, rfl⟩ := exists_lagW3_w3 v hw3
        rw [weightFin5_lagW3]; exact hgrad_w3 m
    · have hv4 : v = top4V := (weightFin5_eq_four_iff v).mp (Fin.ext hw4)
      subst hv4
      rw [weightFin5_top4V]
      change layerGrad P top4V = C Cprod * (C Cprod⁻¹ * layerGrad P top4V)
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hCprod_ne, map_one, one_mul]
  -- Elementary symmetric sums `e k` and `∂_k F = C (e k) * A k`.
  let e (k : Fin 5) : K :=
    ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = k), cPow v
  have hpderiv_F (k : Fin 5) : pderiv k (layerPoly P) = C (e k) * A k := by
    rw [pderiv_layerPoly]
    have hsum : ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = k), layerGrad P v =
        ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = k), C (cPow v) * A k := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [hgrad_all v, (Finset.mem_filter.mp hv).2]
    rw [hsum, ← Finset.sum_mul, ← map_sum]
  have he1_ne : e 1 ≠ 0 := by
    intro h0; apply pderiv_1_layerPoly_ne_zero hQ hc hcRev hα hΔ
    rw [hpderiv_F 1, h0, map_zero, zero_mul]
  have he3_ne : e 3 ≠ 0 := by
    intro h0; apply pderiv_3_layerPoly_ne_zero hQ hc hcRev hα hΔ
    rw [hpderiv_F 3, h0, map_zero, zero_mul]
  -- Step B: Möbius consequences for `m = A1_{x₀}` and `n = A3_{x₄}`.
  set m : K := A1.coeff (Finsupp.single 0 1)
  set n : K := A3.coeff (Finsupp.single 4 1)
  have hpCoeff_eq (i : Fin 4) : pCoeff P i = c i * m := by
    rw [← coeff_0_layerGrad_single4V hQ i, hsingle i, coeff_C_mul]
  have hrCoeff_eq (i : Fin 4) : rCoeff P i = cPow (lagW3 i) * n := by
    rw [← coeff_4_layerGrad_lagW3 hQ i, hgrad_w3 i, coeff_C_mul]
  have hm_forces_eq (hm : m ≠ 0) : ∀ i j : Fin 4, c i = c j := by
    intro i j
    have hmob := exact_lower_mobius hQ hcRev hΔ i j
    rw [hpCoeff_eq i, hpCoeff_eq j, hsingle i, hsingle j, numN'_C_mul_arg, numN'_C_mul_arg] at hmob
    simp only [map_mul] at hmob
    have hzero : centreD P * centreE P * C ((c i - c j) * m) = 0 := by
      rw [sub_mul]
      linear_combination hmob
    have hDE : centreD P * centreE P ≠ 0 := mul_ne_zero (centreD_ne_zero hΔ) (centreE_ne_zero hΔ)
    have hcm0 : (c i - c j) * m = 0 := C_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hDE)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcm0).resolve_right hm)
  have hn_forces_eq (hn : n ≠ 0) : ∀ i j : Fin 4, c i = c j := by
    intro i j
    have hmob := exact_upper_mobius hQ hc hΔ i j
    rw [hrCoeff_eq i, hrCoeff_eq j, hgrad_w3 i, hgrad_w3 j] at hmob
    have hN3 (k : Fin 4) : numN P (C (cPow (lagW3 k)) * A3) = C (cPow (lagW3 k)) * numN P A3 :=
      numN_C_mul_arg P _ _
    rw [hN3 i, hN3 j] at hmob
    simp only [map_mul] at hmob
    have hzero : centreE P * centreD P * C ((cPow (lagW3 i) - cPow (lagW3 j)) * n) = 0 := by
      rw [sub_mul]
      linear_combination hmob
    have hED : centreE P * centreD P ≠ 0 := mul_ne_zero (centreE_ne_zero hΔ) (centreD_ne_zero hΔ)
    have hcn0 : (cPow (lagW3 i) - cPow (lagW3 j)) * n = 0 :=
      C_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hED)
    have hlag_eq : cPow (lagW3 i) = cPow (lagW3 j) :=
      sub_eq_zero.mp ((mul_eq_zero.mp hcn0).resolve_right hn)
    have h1 := hcPow_lagW3_mul i
    have h2 := hcPow_lagW3_mul j
    rw [hlag_eq] at h1
    exact mul_left_cancel₀ (hcPow_ne (lagW3 j)) (h1.trans h2.symm)
  -- Step C (§2.2): `e 2 ≠ 0`.
  have he2_ne : e 2 ≠ 0 := by
    intro he2_0
    have hnot_eq : ¬ ∀ i j : Fin 4, c i = c j := by
      intro hall
      have he2_val : e 2 = 6 * (c 0) ^ 2 := by
        have hcard : (Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 2)).card = 6 := by decide
        have hterm : ∀ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 2),
            cPow v = (c 0) ^ 2 := by
          intro v hv
          have hw2 : weight v = 2 := congrArg Fin.val (Finset.mem_filter.mp hv).2
          have hcardv : (Finset.univ.filter (fun i : Fin 4 ↦ v i = true)).card = 2 := hw2
          simp only [cPow]
          rw [Finset.prod_congr rfl (fun i _ ↦ hall i 0), Finset.prod_const, hcardv]
        dsimp only [e]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
        norm_num
      rw [he2_val] at he2_0
      exact mul_ne_zero (by norm_num) (pow_ne_zero 2 (hc_ne 0)) he2_0
    have hm0 : m = 0 := by by_contra hm; exact hnot_eq (hm_forces_eq hm)
    have hn0 : n = 0 := by by_contra hn; exact hnot_eq (hn_forces_eq hn)
    -- `F₂ = 0` gives `∂₁ β = ∂₁ γ = ∂₁ δ = ∂₁ Δ = 0`.
    have hF2 : pderiv (midToFin5 1) (layerPoly P) = 0 := by
      change pderiv 2 (layerPoly P) = 0
      rw [hpderiv_F 2, he2_0, map_zero, zero_mul]
    obtain ⟨hβ1, hγ1, _, hΔ1⟩ := pderiv_disc_eq_zero_of_pderiv_mid_layerPoly_eq_zero hQ 1 hF2
    have hΔ_deg1 : (layerDisc P).degreeOf 1 = 0 := degreeOf_eq_zero_of_pderiv_eq_zero hΔ1
    -- `m = 0` gives `β₀ = 0` (`∂₀ β = 0`) and `n = 0` gives `γ₂ = 0` (`∂₂ γ = 0`).
    have hβ0_coeff : (layerBeta P).coeff (Finsupp.single 0 1) = 0 := by
      have h := congrArg (pderiv (0 : Fin 5)) (hpderiv_F 1)
      change pderiv 0 (pderiv (midToFin5 0) (layerPoly P)) = pderiv 0 (C (e 1) * A1) at h
      rw [pderiv_0_pderiv_mid_layerPoly hQ 0, pderiv_C_mul,
        pderiv_eq_C_of_totalDegree_le_one hA1_deg 0, ← map_mul] at h
      simpa [m, hm0] using eq_of_C_eq h
    have hγ2_coeff : (layerGamma P).coeff (Finsupp.single 2 1) = 0 := by
      have h := congrArg (pderiv (4 : Fin 5)) (hpderiv_F 3)
      change pderiv 4 (pderiv (midToFin5 2) (layerPoly P)) = pderiv 4 (C (e 3) * A3) at h
      rw [pderiv_4_pderiv_mid_layerPoly hQ 2, pderiv_C_mul,
        pderiv_eq_C_of_totalDegree_le_one (show A3.totalDegree ≤ 1 from hA_deg 3) 4, ← map_mul] at h
      simpa [n, hn0] using eq_of_C_eq h
    have hβ1_coeff : (layerBeta P).coeff (Finsupp.single 1 1) = 0 := by
      rw [pderiv_eq_C_of_totalDegree_le_one (totalDegree_layerBeta_le hQ) 1] at hβ1
      exact C_eq_zero.mp hβ1
    have hγ1_coeff : (layerGamma P).coeff (Finsupp.single 1 1) = 0 := by
      rw [pderiv_eq_C_of_totalDegree_le_one (totalDegree_layerGamma_le hQ) 1] at hγ1
      exact C_eq_zero.mp hγ1
    -- Since `m = n = 0`, `D ∣ N[A1]` and `E ∣ N'[A3]`, so `D ∣ Δ^σ` and `E ∣ Δ`.
    obtain ⟨A1_m, _, hNA1_form⟩ := numN_canonical_form hQ hα hA1_deg
    obtain ⟨A3_m, _, hN'A3_form⟩ := numN'_canonical_form hQ hα (show A3.totalDegree ≤ 1 from hA_deg 3)
    have hNA1_eq : numN P A1 = centreD P * A1_m := by
      simpa [m, hm0] using hNA1_form
    have hN'A3_eq : numN' P A3 = centreE P * A3_m := by
      simpa [n, hn0] using hN'A3_form
    have hcomp0 := numN_complementary hQ hc hΔ 0
    rw [hsingle 0, hgrad_w3 0, numN_C_mul_arg, numN'_C_mul_arg, hNA1_eq, hN'A3_eq] at hcomp0
    have hD_prime : Prime (centreD P) := prime_of_totalDegree_eq_one (totalDegree_centreD_eq_one hQ hα)
    have hE_prime : Prime (centreE P) := prime_of_totalDegree_eq_one (totalDegree_centreE_eq_one hQ hα)
    have hD_dvd_Δ1 : centreD P ∣ centreDelta1 P := by
      have hd : centreD P ∣ centreDelta0 P * centreDelta1 P :=
        ⟨C (c 0) * A1_m * (C (cPow (lagW3 0)) * (centreE P * A3_m)), by linear_combination hcomp0.symm⟩
      rcases hD_prime.dvd_or_dvd hd with hD0 | hD1
      · exfalso
        exact not_dvd_of_degreeOf_eq_zero (by rw [degreeOf_3_centreD hα]; decide)
          (centreDelta0_ne_zero hΔ)
          (degreeOf_rename_eq_zero_of_notMem_range Fin.castSucc _ (fun i ↦ Fin.ne_of_lt i.is_lt)) hD0
      · exact hD1
    have hE_dvd_Δ0 : centreE P ∣ centreDelta0 P := by
      have hd : centreE P ∣ centreDelta0 P * centreDelta1 P :=
        ⟨C (c 0) * (centreD P * A1_m) * (C (cPow (lagW3 0)) * A3_m), by linear_combination hcomp0.symm⟩
      rcases hE_prime.dvd_or_dvd hd with hE0 | hE1
      · exact hE0
      · exfalso
        exact not_dvd_of_degreeOf_eq_zero (by rw [degreeOf_0_centreE hα]; decide)
          (centreDelta1_ne_zero hΔ)
          (degreeOf_rename_eq_zero_of_notMem_range Fin.succ _ (fun i ↦ Fin.succ_ne_zero i)) hE1
    -- `Δ^σ` has `degreeOf 2 = 0` and `Δ` has `degreeOf 1 = 0`, forcing `β = b0`, `γ = g0`.
    have hΔ1_deg2 : (centreDelta1 P).degreeOf 2 = 0 := by
      rw [centreDelta1, show (2 : Fin 4) = Fin.succ (1 : Fin 3) from rfl,
        degreeOf_rename_of_injective (Fin.succ_injective 3), hΔ_deg1]
    have hΔ0_deg1 : (centreDelta0 P).degreeOf 1 = 0 := by
      rw [centreDelta0, show (1 : Fin 4) = Fin.castSucc (1 : Fin 3) from rfl,
        degreeOf_rename_of_injective (Fin.castSucc_injective 3), hΔ_deg1]
    have hD_deg2 : (centreD P).degreeOf 2 = 0 := by
      obtain ⟨q, hq⟩ := hD_dvd_Δ1
      have hq0 : q ≠ 0 := fun h0 ↦ centreDelta1_ne_zero hΔ (by rw [hq, h0, mul_zero])
      have hd := congrArg (MvPolynomial.degreeOf 2) hq
      rw [hΔ1_deg2, degreeOf_mul_eq (centreD_ne_zero hΔ) hq0] at hd
      omega
    have hE_deg1 : (centreE P).degreeOf 1 = 0 := by
      obtain ⟨q, hq⟩ := hE_dvd_Δ0
      have hq0 : q ≠ 0 := fun h0 ↦ centreDelta0_ne_zero hΔ (by rw [hq, h0, mul_zero])
      have hd := congrArg (MvPolynomial.degreeOf 1) hq
      rw [hΔ0_deg1, degreeOf_mul_eq (centreE_ne_zero hΔ) hq0] at hd
      omega
    have hβ2_coeff : (layerBeta P).coeff (Finsupp.single 2 1) = 0 := by
      by_contra hne
      have hc2 : (centreD P).coeff (Finsupp.single 2 1) = (layerBeta P).coeff (Finsupp.single 2 1) := by
        rw [centreD, hα, map_one, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X]
        have h32 : Finsupp.single (3 : Fin 4) (1 : ℕ) ≠ Finsupp.single 2 1 := by
          intro h; have := congrArg (fun g : Fin 4 →₀ ℕ ↦ g 3) h; simp at this
        rw [ite_eq_right h32, zero_add, show (2 : Fin 4) = Fin.castSucc (2 : Fin 3) from rfl,
          coeff_rename_single_of_injective (Fin.castSucc_injective 3)]
      have hmem : Finsupp.single 2 1 ∈ (centreD P).support := mem_support_iff.mpr (by rw [hc2]; exact hne)
      have hle := monomial_le_degreeOf 2 hmem
      simp [hD_deg2] at hle
    have hγ0_coeff : (layerGamma P).coeff (Finsupp.single 0 1) = 0 := by
      by_contra hne
      have hc1 : (centreE P).coeff (Finsupp.single 1 1) = (layerGamma P).coeff (Finsupp.single 0 1) := by
        rw [centreE, hα, map_one, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X]
        have h01 : Finsupp.single (0 : Fin 4) (1 : ℕ) ≠ Finsupp.single 1 1 := by
          intro h; have := congrArg (fun g : Fin 4 →₀ ℕ ↦ g 0) h; simp at this
        rw [ite_eq_right h01, zero_add, show (1 : Fin 4) = Fin.succ (0 : Fin 3) from rfl,
          coeff_rename_single_of_injective (Fin.succ_injective 3)]
      have hmem : Finsupp.single 1 1 ∈ (centreE P).support := mem_support_iff.mpr (by rw [hc1]; exact hne)
      have hle := monomial_le_degreeOf 1 hmem
      simp [hE_deg1] at hle
    set b0 : K := (layerBeta P).coeff 0
    set g0 : K := (layerGamma P).coeff 0
    have hβ_const : layerBeta P = C b0 := by
      rw [eq_affine_of_totalDegree_le_one (totalDegree_layerBeta_le hQ), Fin.sum_univ_three]
      simp [b0, hβ0_coeff, hβ1_coeff, hβ2_coeff]
    have hγ_const : layerGamma P = C g0 := by
      rw [eq_affine_of_totalDegree_le_one (totalDegree_layerGamma_le hQ), Fin.sum_univ_three]
      simp [g0, hγ0_coeff, hγ1_coeff, hγ2_coeff]
    -- `X 0 + C g0` and `X 2 + C b0` divide `layerDisc P`, so `Δ = κ (x₁ + g0)(x₃ + b0)`.
    have hf1_dvd : (X 0 + C g0 : MvPolynomial (Fin 3) K) ∣ layerDisc P := by
      obtain ⟨q, hq⟩ := hE_dvd_Δ0
      refine ⟨eval₂ C ![X 0, X 1, X 2, 0] q, ?_⟩
      have hev := congrArg (eval₂ C (![X 0, X 1, X 2, 0] : Fin 4 → MvPolynomial (Fin 3) K)) hq
      have hΔ_ev : eval₂ C (![X 0, X 1, X 2, 0] : Fin 4 → MvPolynomial (Fin 3) K) (centreDelta0 P) =
          layerDisc P := by
        rw [centreDelta0, eval₂_rename]
        have : (![X 0, X 1, X 2, 0] : Fin 4 → MvPolynomial (Fin 3) K) ∘ Fin.castSucc = X := by
          funext i; fin_cases i <;> rfl
        rw [this, eval₂_C_X]
      have hE_ev : eval₂ C (![X 0, X 1, X 2, 0] : Fin 4 → MvPolynomial (Fin 3) K) (centreE P) =
          X 0 + C g0 := by
        simp [centreE, hα, hγ_const]
      rw [hΔ_ev, eval₂_mul, hE_ev] at hev
      exact hev
    have hf2_dvd : (X 2 + C b0 : MvPolynomial (Fin 3) K) ∣ layerDisc P := by
      obtain ⟨q, hq⟩ := hD_dvd_Δ1
      refine ⟨eval₂ C ![0, X 0, X 1, X 2] q, ?_⟩
      have hev := congrArg (eval₂ C (![0, X 0, X 1, X 2] : Fin 4 → MvPolynomial (Fin 3) K)) hq
      have hΔ_ev : eval₂ C (![0, X 0, X 1, X 2] : Fin 4 → MvPolynomial (Fin 3) K) (centreDelta1 P) =
          layerDisc P := by
        rw [centreDelta1, eval₂_rename]
        have : (![0, X 0, X 1, X 2] : Fin 4 → MvPolynomial (Fin 3) K) ∘ Fin.succ = X := by
          funext i; fin_cases i <;> rfl
        rw [this, eval₂_C_X]
      have hD_ev : eval₂ C (![0, X 0, X 1, X 2] : Fin 4 → MvPolynomial (Fin 3) K) (centreD P) =
          X 2 + C b0 := by
        simp [centreD, hα, hβ_const]
      rw [hΔ_ev, eval₂_mul, hD_ev] at hev
      exact hev
    have hf1_deg : (X 0 + C g0 : MvPolynomial (Fin 3) K).totalDegree = 1 := by
      have hle : (X 0 + C g0 : MvPolynomial (Fin 3) K).totalDegree ≤ 1 :=
        (totalDegree_add _ _).trans (max_le (by simp) (by simp))
      have hge : 1 ≤ (X 0 + C g0 : MvPolynomial (Fin 3) K).totalDegree := by
        have hmem : Finsupp.single (0 : Fin 3) 1 ∈ (X 0 + C g0 : MvPolynomial (Fin 3) K).support := by
          rw [mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X, coeff_C]
          have h0 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 0 1 := by
            intro h; have := congrArg (fun g : Fin 3 →₀ ℕ ↦ g 0) h; simp at this
          simp [h0]
        simpa using le_totalDegree hmem
      omega
    have hf2_deg : (X 2 + C b0 : MvPolynomial (Fin 3) K).totalDegree = 1 := by
      have hle : (X 2 + C b0 : MvPolynomial (Fin 3) K).totalDegree ≤ 1 :=
        (totalDegree_add _ _).trans (max_le (by simp) (by simp))
      have hge : 1 ≤ (X 2 + C b0 : MvPolynomial (Fin 3) K).totalDegree := by
        have hmem : Finsupp.single (2 : Fin 3) 1 ∈ (X 2 + C b0 : MvPolynomial (Fin 3) K).support := by
          rw [mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X, coeff_C]
          have h0 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 2 1 := by
            intro h; have := congrArg (fun g : Fin 3 →₀ ℕ ↦ g 2) h; simp at this
          simp [h0]
        simpa using le_totalDegree hmem
      omega
    have hf12_na : ¬ Associated (X 0 + C g0 : MvPolynomial (Fin 3) K) (X 2 + C b0) := by
      intro ha
      obtain ⟨r, _, hr⟩ := associated_iff_exists_C_mul.mp ha
      have hc0 := congrArg (fun p : MvPolynomial (Fin 3) K ↦ p.coeff (Finsupp.single 0 1)) hr
      have hc2 := congrArg (fun p : MvPolynomial (Fin 3) K ↦ p.coeff (Finsupp.single 2 1)) hr
      have h20 : Finsupp.single (2 : Fin 3) (1 : ℕ) ≠ Finsupp.single 0 1 := by
        intro h; have := congrArg (fun g : Fin 3 →₀ ℕ ↦ g 2) h; simp at this
      have h0s : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 0 1 := by
        intro h; have := congrArg (fun g : Fin 3 →₀ ℕ ↦ g 0) h; simp at this
      have h2s : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 2 1 := by
        intro h; have := congrArg (fun g : Fin 3 →₀ ℕ ↦ g 2) h; simp at this
      simp [coeff_C_mul, coeff_X, coeff_C, h20, h20.symm, h0s, h2s] at hc0 hc2
    obtain ⟨q1, hq1⟩ := hf1_dvd
    have hf2_dvd_q1 : (X 2 + C b0 : MvPolynomial (Fin 3) K) ∣ q1 := by
      rw [hq1] at hf2_dvd
      rcases (prime_of_totalDegree_eq_one hf2_deg).dvd_or_dvd hf2_dvd with h12 | hq
      · exact absurd (associated_of_dvd_deg1 hf2_deg hf1_deg h12).symm hf12_na
      · exact hq
    obtain ⟨q2, rfl⟩ := hf2_dvd_q1
    have hΔ_deg : (layerDisc P).totalDegree = 2 := by
      rw [hdisc, totalDegree_mul_eq hL0 hM0, hL, hM]
    have hq2_ne : q2 ≠ 0 := fun h0 ↦ hΔ (by rw [hq1, h0]; simp)
    have hq2_deg : q2.totalDegree = 0 := by
      have hd := congrArg MvPolynomial.totalDegree hq1
      rw [hΔ_deg, totalDegree_mul_eq (ne_zero_of_totalDegree_eq_one hf1_deg)
        (mul_ne_zero (ne_zero_of_totalDegree_eq_one hf2_deg) hq2_ne),
        totalDegree_mul_eq (ne_zero_of_totalDegree_eq_one hf2_deg) hq2_ne, hf1_deg, hf2_deg] at hd
      omega
    obtain ⟨κ, rfl⟩ := totalDegree_eq_zero_iff_exists_C.mp hq2_deg
    have hκ : κ ≠ 0 := fun h0 ↦ hq2_ne (by simp [h0])
    have hΔ_eq : layerDisc P = C κ * (X 0 + C g0) * (X 2 + C b0) := by
      rw [hq1]; ring
    -- Compute `A1 = (κ / e₁) * (x₃ + b0)` and contradict `degreeOf 1` in `hrec1`.
    have hδ_eq : layerDelta P = C κ * (X 0 + C g0) * (X 2 + C b0) + C (b0 * g0) := by
      have h := congrArg (· + layerBeta P * layerGamma P) hΔ_eq
      rw [layerDisc, hα, map_one, one_mul, sub_add_cancel, hβ_const, hγ_const, ← map_mul] at h
      exact h
    have hA1_eq : A1 = C (κ * (e 1)⁻¹) * (X 3 + C b0) := by
      have hF1_eq : pderiv 1 (layerPoly P) = C κ * (X 3 + C b0) := by
        rw [show (1 : Fin 5) = midToFin5 0 from rfl, pderiv_mid_layerPoly hQ 0,
          hβ_const, hγ_const, hδ_eq]
        simp only [pderiv_C, map_zero, zero_mul, zero_add, map_add, Derivation.leibniz,
          pderiv_X, smul_eq_mul, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0)]
        simp [midToFin5]; ring
      rw [hpderiv_F 1] at hF1_eq
      change C (e 1) * A1 = C κ * (X 3 + C b0) at hF1_eq
      have hmul := congrArg (C (e 1)⁻¹ * ·) hF1_eq
      simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ he1_ne, map_one, one_mul] at hmul
      rw [hmul, mul_comm (e 1)⁻¹ κ]
    have hD_eq : centreD P = X 3 + C b0 := by simp [centreD, hα, hβ_const]
    have hE_eq : centreE P = X 0 + C g0 := by simp [centreE, hα, hγ_const]
    have hΔ1_eq : centreDelta1 P = C κ * (X 1 + C g0) * (X 3 + C b0) := by
      simp [centreDelta1, hΔ_eq]
    have hNA1_val : numN P A1 = C (κ * (e 1)⁻¹) * ((X 3 + C b0) * (X 2 + C b0)) := by
      rw [hA1_eq, numN_C_mul_arg, numN, hD_eq]
      have hc0 : (X 3 + C b0 : MvPolynomial (Fin 5) K).coeff (Finsupp.single 0 1) = 0 := by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X, coeff_C]
        have h30 : Finsupp.single (3 : Fin 5) (1 : ℕ) ≠ Finsupp.single 0 1 := by
          intro h; have := congrArg (fun g : Fin 5 →₀ ℕ ↦ g 3) h; simp at this
        have h0s : (0 : Fin 5 →₀ ℕ) ≠ Finsupp.single 0 1 := by
          intro h; have := congrArg (fun g : Fin 5 →₀ ℕ ↦ g 0) h; simp at this
        simp [h30, h0s]
      rw [hc0, map_zero, zero_mul, add_zero]
      simp
    have hN'A1_val : numN' P A1 = C (κ * (e 1)⁻¹) * ((X 0 + C g0) * (X 3 + C b0)) := by
      rw [hA1_eq, numN'_C_mul_arg, numN', hE_eq]
      have hc4 : (X 3 + C b0 : MvPolynomial (Fin 5) K).coeff (Finsupp.single 4 1) = 0 := by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X, coeff_C]
        have h34 : Finsupp.single (3 : Fin 5) (1 : ℕ) ≠ Finsupp.single 4 1 := by
          intro h; have := congrArg (fun g : Fin 5 →₀ ℕ ↦ g 3) h; simp at this
        have h4s : (0 : Fin 5 →₀ ℕ) ≠ Finsupp.single 4 1 := by
          intro h; have := congrArg (fun g : Fin 5 →₀ ℕ ↦ g 4) h; simp at this
        simp [h34, h4s]
      rw [hc4, map_zero, zero_mul, add_zero]
      simp
    -- Compare `degreeOf 1` on both sides of `hrec1`: LHS has `degreeOf 1 = 0`, RHS ≥ 1.
    have hNA2_ne : numN P A2 ≠ 0 := by
      simp only [A2, numN_C_mul_arg]
      exact mul_ne_zero (by simp [hcPow_ne]) (numN_ne_zero hQ hc hΔ v2₀)
    have hLHS_deg1 : (numN' P A1 * numN P A1).degreeOf 1 = 0 := by
      rw [hN'A1_val, hNA1_val]
      have hx0 : (X 0 + C g0 : R4 K).degreeOf 1 = 0 := by
        have := degreeOf_add_le (1 : Fin 4) (X 0 : R4 K) (C g0)
        simp [degreeOf_X] at this; omega
      have hx2 : (X 2 + C b0 : R4 K).degreeOf 1 = 0 := by
        have := degreeOf_add_le (1 : Fin 4) (X 2 : R4 K) (C b0)
        simp [degreeOf_X] at this; omega
      have hx3 : (X 3 + C b0 : R4 K).degreeOf 1 = 0 := by
        have := degreeOf_add_le (1 : Fin 4) (X 3 : R4 K) (C b0)
        simp [degreeOf_X] at this; omega
      have h1 := degreeOf_mul_le (1 : Fin 4) (C (κ * (e 1)⁻¹) * ((X 0 + C g0) * (X 3 + C b0)))
        (C (κ * (e 1)⁻¹) * ((X 3 + C b0) * (X 2 + C b0)))
      have h2 := degreeOf_mul_le (1 : Fin 4) (C (κ * (e 1)⁻¹)) ((X 0 + C g0) * (X 3 + C b0))
      have h3 := degreeOf_mul_le (1 : Fin 4) (X 0 + C g0) (X 3 + C b0)
      have h4 := degreeOf_mul_le (1 : Fin 4) (C (κ * (e 1)⁻¹)) ((X 3 + C b0) * (X 2 + C b0))
      have h5 := degreeOf_mul_le (1 : Fin 4) (X 3 + C b0) (X 2 + C b0)
      rw [degreeOf_C] at h2 h4
      omega
    have hx1_deg1 : (X 1 + C g0 : R4 K).degreeOf 1 = 1 := by
      have hle : (X 1 + C g0 : R4 K).degreeOf 1 ≤ 1 :=
        (degreeOf_add_le 1 _ _).trans (max_le (by simp) (by simp))
      have hge : 1 ≤ (X 1 + C g0 : R4 K).degreeOf 1 := by
        have hmem : Finsupp.single (1 : Fin 4) 1 ∈ (X 1 + C g0 : R4 K).support := by
          rw [mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X, coeff_C]
          have h0 : (0 : Fin 4 →₀ ℕ) ≠ Finsupp.single 1 1 := by
            intro h; have := congrArg (fun g : Fin 4 →₀ ℕ ↦ g 1) h; simp at this
          simp [h0]
        simpa using monomial_le_degreeOf 1 hmem
      omega
    have hx1_ne : (X 1 + C g0 : R4 K) ≠ 0 := fun h0 ↦ by simp [h0] at hx1_deg1
    have hx3_ne : (X 3 + C b0 : R4 K) ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : R4 K ↦ p.coeff (Finsupp.single 3 1)) h0
      have h0s : (0 : Fin 4 →₀ ℕ) ≠ Finsupp.single 3 1 := by
        intro h; have := congrArg (fun g : Fin 4 →₀ ℕ ↦ g 3) h; simp at this
      simp [coeff_X, coeff_C, h0s] at hc
    have hRHS_deg1 : (-centreDelta1 P * numN P A2).degreeOf 1 ≥ 1 := by
      rw [hΔ1_eq, show -(C κ * (X 1 + C g0) * (X 3 + C b0)) * numN P A2 =
        (X 1 + C g0) * (C (-κ) * (X 3 + C b0) * numN P A2) by simp [map_neg]; ring]
      have hrest_ne : C (-κ) * (X 3 + C b0) * numN P A2 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by simp [hκ]) hx3_ne) hNA2_ne
      rw [degreeOf_mul_eq hx1_ne hrest_ne, hx1_deg1]
      omega
    rw [hrec1] at hLHS_deg1
    omega
  -- Step D (§2.3): All five `A 0, ..., A 4` lie in `W = span_K {U5, D5, L5, M5}`.
  let U5 : MvPolynomial (Fin 5) K := layerGrad P top4V
  let D5 : MvPolynomial (Fin 5) K := layerGrad P bot4V
  let L5 : MvPolynomial (Fin 5) K := rename midToFin5 L
  let M5 : MvPolynomial (Fin 5) K := rename midToFin5 M
  let basisW : Fin 4 → MvPolynomial (Fin 5) K := ![U5, D5, L5, M5]
  have hF_UDLM : layerPoly P = U5 * D5 + L5 * M5 := by
    rw [layerPoly_eq_decomp hQ]
    have hLM5 : L5 * M5 = rename midToFin5 (layerDelta P) -
        rename midToFin5 (layerBeta P) * rename midToFin5 (layerGamma P) := by
      rw [show L5 * M5 = rename midToFin5 (L * M) by simp [L5, M5], ← hdisc, layerDisc, hα,
        map_one, one_mul, map_sub, map_mul]
    simp only [U5, D5, layerGrad_top4V hQ, layerGrad_bot4V hQ, hα, map_one, one_mul, hLM5]
    ring
  have hL5_deg : L5.totalDegree ≤ 1 := (totalDegree_rename_le _ _).trans (le_of_eq hL)
  have hM5_deg : M5.totalDegree ≤ 1 := (totalDegree_rename_le _ _).trans (le_of_eq hM)
  have hA_in_W (k : Fin 5) : ∃ v : Fin 4 → K, A k = ∑ j : Fin 4, C (v j) * basisW j := by
    have hmid (r : Fin 5) (hr : e r ≠ 0) :
        ∃ v : Fin 4 → K, A r = ∑ j : Fin 4, C (v j) * basisW j := by
      have hd : pderiv r (layerPoly P) =
          C (D5.coeff (Finsupp.single r 1)) * U5 + C (U5.coeff (Finsupp.single r 1)) * D5 +
          C (M5.coeff (Finsupp.single r 1)) * L5 + C (L5.coeff (Finsupp.single r 1)) * M5 := by
        rw [hF_UDLM, map_add, Derivation.leibniz, Derivation.leibniz,
          pderiv_eq_C_of_totalDegree_le_one (totalDegree_layerGrad_le hQ top4V) r,
          pderiv_eq_C_of_totalDegree_le_one (totalDegree_layerGrad_le hQ bot4V) r,
          pderiv_eq_C_of_totalDegree_le_one hL5_deg r,
          pderiv_eq_C_of_totalDegree_le_one hM5_deg r]
        simp only [smul_eq_mul]; ring
      rw [hpderiv_F r] at hd
      have hA_eq := congrArg (C (e r)⁻¹ * ·) hd
      simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hr, map_one, one_mul] at hA_eq
      refine ⟨![(e r)⁻¹ * D5.coeff (Finsupp.single r 1),
        (e r)⁻¹ * U5.coeff (Finsupp.single r 1),
        (e r)⁻¹ * M5.coeff (Finsupp.single r 1),
        (e r)⁻¹ * L5.coeff (Finsupp.single r 1)], ?_⟩
      rw [hA_eq, Fin.sum_univ_four]
      simp only [basisW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_mul]
      ring
    fin_cases k
    · refine ⟨![0, 1, 0, 0], ?_⟩
      rw [Fin.sum_univ_four]; simp [A, basisW, D5]
    · exact hmid 1 he1_ne
    · exact hmid 2 he2_ne
    · exact hmid 3 he3_ne
    · refine ⟨![Cprod⁻¹, 0, 0, 0], ?_⟩
      rw [Fin.sum_univ_four]; simp [A, A4, basisW, U5]
  choose vW hvW using hA_in_W
  -- Five vectors in `Fin 4 → K` have a nontrivial linear relation; isolate its highest nonzero index `r`.
  obtain ⟨w, hw_ne, hw_sum⟩ := exists_nontriv_lincomb_fin vW
  have hS_ne : (Finset.univ.filter (fun i : Fin 5 ↦ w i ≠ 0)).Nonempty := by
    obtain ⟨i, hi⟩ := hw_ne; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let r : Fin 5 := (Finset.univ.filter (fun i : Fin 5 ↦ w i ≠ 0)).max' hS_ne
  have hwr_ne : w r ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hS_ne)).2
  have hw_gt_zero (i : Fin 5) (hi : r < i) : w i = 0 := by
    by_contra hne
    have hle := Finset.le_max' (Finset.univ.filter (fun i : Fin 5 ↦ w i ≠ 0)) i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
    exact not_le_of_gt hi hle
  have hdep_A : ∑ i : Fin 5, C (w i) * A i = 0 := by
    simp_rw [hvW, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp_rw [← mul_assoc, ← map_mul]
    rw [← Finset.sum_mul, ← map_sum, hw_sum j, map_zero, zero_mul]
  have hAr_comb : A r = ∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ i < r), C (-(w r)⁻¹ * w i) * A i := by
    have hsplit : ∑ i : Fin 5, C (w i) * A i =
        C (w r) * A r + ∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ i < r), C (w i) * A i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
      congr 1
      symm
      refine Finset.sum_subset (fun i hi ↦ Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_filter.mp hi).2, Finset.mem_univ i⟩) ?_
      intro i hi hnot
      have hne : i ≠ r := (Finset.mem_erase.mp hi).1
      have hgt : r < i := lt_of_le_of_ne (not_lt.mp fun hlt ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)) hne.symm
      simp [hw_gt_zero i hgt]
    rw [hsplit] at hdep_A
    have h1 := congrArg (C (w r)⁻¹ * ·) hdep_A
    rw [mul_zero, mul_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hwr_ne, map_one, one_mul,
      Finset.mul_sum] at h1
    have h2 : A r = -(∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ i < r), C (w r)⁻¹ * (C (w i) * A i)) :=
      eq_neg_of_add_eq_zero_left h1
    rw [h2, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_mul, map_neg]; ring
  -- Define `gA k` and the `K`-linear shift-operator `J` on `FF4 K`.
  let gEval (G : MvPolynomial (Fin 5) K) : FF4 K := eval₂ constFF4 (lowerTuple P) G
  have hgEval_C_mul (a : K) (G : MvPolynomial (Fin 5) K) : gEval (C a * G) = constFF4 a * gEval G := by
    simp [gEval]
  let gA (k : Fin 5) : FF4 K := gEval (A k)
  let J (x : FF4 K) : FF4 K := layerShift hΔ x * gA 1 / layerShift hΔ (gA 0)
  have hJ_add (x y : FF4 K) : J (x + y) = J x + J y := by
    simp only [J, map_add, add_mul, add_div]
  have hJ_smul (a : K) (x : FF4 K) : J (constFF4 a * x) = constFF4 a * J x := by
    simp only [J, map_mul, layerShift_const]; ring
  have hJ_sum (s : Finset (Fin 5)) (f : Fin 5 → FF4 K) :
      J (∑ i ∈ s, f i) = ∑ i ∈ s, J (f i) := by
    induction s using Finset.induction_on with
    | empty => simp [J]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hJ_add, ih]
  have hJ_gA (k : Fin 4) : J (gA k.castSucc) = gA k.succ := by
    have hD : toFF4 (centreD P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreD_ne_zero hΔ)
    have hE : toFF4 (centreE P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreE_ne_zero hΔ)
    have hΔ1_ne : toFF4 (centreDelta1 P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreDelta1_ne_zero hΔ)
    simp only [J, gA, gEval, eval_lowerTuple_eq_numN_div hΔ (hA_deg _),
      layerShift_numN_div_D hΔ (hA_deg _)]
    change (toFF4 (numN' P (A k.castSucc)) / toFF4 (centreE P)) *
        (toFF4 (numN P A1) / toFF4 (centreD P)) /
        (toFF4 (numN' P (layerGrad P bot4V)) / toFF4 (centreE P)) =
      toFF4 (numN P (A k.succ)) / toFF4 (centreD P)
    rw [numN'_bot4V hQ, map_neg]
    have hrec_ff := congrArg (toFF4 (K := K)) (hrec k)
    simp only [map_mul, map_neg] at hrec_ff
    field_simp [hD, hE, hΔ1_ne]
    linear_combination -hrec_ff
  -- Show by induction that `gA k` (and hence `J (gA 4)`) lies in the `K`-span of `{gA i | i < r}`.
  let inSpanLT (x : FF4 K) : Prop :=
    ∃ coef : Fin 5 → K, x = ∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ i < r), constFF4 (coef i) * gA i
  have hinSpan_lt (i : Fin 5) (hi : i < r) : inSpanLT (gA i) := by
    refine ⟨fun j ↦ if j = i then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single i]
    · simp [constFF4]
    · intro j _ hji; simp [hji, constFF4]
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩) hnot
  have hinSpan_r : inSpanLT (gA r) := by
    refine ⟨fun i ↦ -(w r)⁻¹ * w i, ?_⟩
    change gEval (A r) = _
    rw [hAr_comb]
    dsimp only [gEval]
    rw [eval₂_sum]
    refine Finset.sum_congr rfl fun i _ ↦ hgEval_C_mul _ _
  have hinSpan_add {x y : FF4 K} (hx : inSpanLT x) (hy : inSpanLT y) : inSpanLT (x + y) := by
    obtain ⟨cx, rfl⟩ := hx; obtain ⟨cy, rfl⟩ := hy
    refine ⟨fun i ↦ cx i + cy i, ?_⟩
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_add, add_mul]
  have hinSpan_smul (a : K) {x : FF4 K} (hx : inSpanLT x) : inSpanLT (constFF4 a * x) := by
    obtain ⟨cx, rfl⟩ := hx
    refine ⟨fun i ↦ a * cx i, ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [map_mul, mul_assoc]
  have hinSpan_J {x : FF4 K} (hx : inSpanLT x) : inSpanLT (J x) := by
    obtain ⟨cx, rfl⟩ := hx
    rw [hJ_sum (Finset.univ.filter (fun i : Fin 5 ↦ i < r))]
    suffices hstep : ∀ s : Finset (Fin 5),
        (∀ i ∈ s, i < r) → inSpanLT (∑ i ∈ s, J (constFF4 (cx i) * gA i)) by
      exact hstep _ (fun i hi ↦ (Finset.mem_filter.mp hi).2)
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _; refine ⟨fun _ ↦ 0, by simp [constFF4]⟩
    | insert a s ha ih =>
      intro hlt
      rw [Finset.sum_insert ha]
      have ha_lt : a < r := hlt a (Finset.mem_insert_self a s)
      have ha_lt4 : a.val < 4 := lt_of_lt_of_le ha_lt (Nat.le_of_lt_succ r.isLt)
      let a4 : Fin 4 := ⟨a.val, ha_lt4⟩
      have ha_cast : a4.castSucc = a := Fin.ext rfl
      have hJa : inSpanLT (J (constFF4 (cx a) * gA a)) := by
        rw [hJ_smul, ← ha_cast, hJ_gA a4]
        apply hinSpan_smul
        have hle : a4.succ ≤ r := by
          change a.val + 1 ≤ r.val; exact ha_lt
        rcases lt_or_eq_of_le hle with hlt' | heq'
        · exact hinSpan_lt _ hlt'
        · rw [heq']; exact hinSpan_r
      exact hinSpan_add hJa (ih fun i hi ↦ hlt i (Finset.mem_insert_of_mem hi))
  have hgA_inSpan (k : ℕ) (hk : k < 5) : inSpanLT (gA ⟨k, hk⟩) := by
    induction k with
    | zero =>
      by_cases hr0 : (0 : Fin 5) < r
      · exact hinSpan_lt 0 hr0
      · have hr_eq : r = ⟨0, hk⟩ := le_antisymm (not_lt.mp hr0) (Fin.zero_le r)
        rw [← hr_eq]; exact hinSpan_r
    | succ k ih =>
      have hk4 : k < 4 := by omega
      have hprev := ih (by omega)
      have hstep := hinSpan_J hprev
      have hcast : (⟨k, hk4⟩ : Fin 4).castSucc = ⟨k, by omega⟩ := rfl
      have hsucc : (⟨k, hk4⟩ : Fin 4).succ = ⟨k + 1, hk⟩ := rfl
      rw [← hcast, hJ_gA ⟨k, hk4⟩, hsucc] at hstep
      exact hstep
  -- Thus `J (gA 4)` lies in `span_K {gA i | i < r} ⊆ span_K {gU, gD, gL, gM}`, so `J (gEval U5)` does too!
  obtain ⟨cS, hcS⟩ := hinSpan_J (hgA_inSpan 4 (by decide))
  have hJU_inW : ∃ a b c' d : K,
      J (gEval U5) = constFF4 a * gEval U5 + constFF4 b * gEval D5 +
        constFF4 c' * gEval L5 + constFF4 d * gEval M5 := by
    have hgA4_eq : gA 4 = constFF4 Cprod⁻¹ * gEval U5 := by
      change gEval (C Cprod⁻¹ * U5) = _; exact hgEval_C_mul _ _
    have hJU : J (gEval U5) = constFF4 Cprod * J (gA 4) := by
      rw [hgA4_eq, hJ_smul, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hCprod_ne, map_one, one_mul]
    have hgA_W (i : Fin 5) : gA i = ∑ j : Fin 4, constFF4 (vW i j) * gEval (basisW j) := by
      change gEval (A i) = _
      rw [hvW i]
      dsimp only [gEval]
      rw [eval₂_sum]
      refine Finset.sum_congr rfl fun j _ ↦ hgEval_C_mul _ _
    change J (gA 4) = _ at hcS
    rw [hJU, hcS, Finset.mul_sum]
    simp_rw [hgA_W, Finset.mul_sum]
    rw [Finset.sum_comm]
    let coef (j : Fin 4) : K :=
      ∑ i ∈ Finset.univ.filter (fun i : Fin 5 ↦ i < r), Cprod * (cS i * vW i j)
    refine ⟨coef 0, coef 1, coef 2, coef 3, ?_⟩
    rw [Fin.sum_univ_four]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_ <;>
      · simp only [coef, basisW, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [map_mul]; ring
  -- Clear denominators in `J (gEval U5) = a gU + b gD + c' gL + d gM`.
  obtain ⟨aW, bW, cW, dW, hJU_eq⟩ := hJU_inW
  let L0 : R4 K := rename Fin.castSucc L
  let M0 : R4 K := rename Fin.castSucc M
  let L1 : R4 K := rename Fin.succ L
  let M1 : R4 K := rename Fin.succ M
  have hΔ0_LM : centreDelta0 P = L0 * M0 := by simp [centreDelta0, hdisc, L0, M0]
  have hΔ1_LM : centreDelta1 P = L1 * M1 := by simp [centreDelta1, hdisc, L1, M1]
  have hcleared : -(centreE P ^ 2 * numN P A1) =
      centreDelta1 P * (C (-aW) * centreDelta0 P + C bW * centreD P ^ 2 +
        C cW * (centreD P * L0) + C dW * (centreD P * M0)) := by
    have hD : toFF4 (centreD P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreD_ne_zero hΔ)
    have hE : toFF4 (centreE P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreE_ne_zero hΔ)
    have hΔ1_ne : toFF4 (centreDelta1 P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreDelta1_ne_zero hΔ)
    change layerShift hΔ (eval₂ constFF4 (lowerTuple P) (layerGrad P top4V)) *
        eval₂ constFF4 (lowerTuple P) A1 /
        layerShift hΔ (eval₂ constFF4 (lowerTuple P) (layerGrad P bot4V)) =
      constFF4 aW * eval₂ constFF4 (lowerTuple P) (layerGrad P top4V) +
      constFF4 bW * eval₂ constFF4 (lowerTuple P) (layerGrad P bot4V) +
      constFF4 cW * eval₂ constFF4 (lowerTuple P) L5 +
      constFF4 dW * eval₂ constFF4 (lowerTuple P) M5 at hJU_eq
    rw [eval_lowerTuple_eq_numN_div hΔ (totalDegree_layerGrad_le hQ top4V),
      eval_lowerTuple_eq_numN_div hΔ (totalDegree_layerGrad_le hQ bot4V),
      eval_lowerTuple_eq_numN_div hΔ hL5_deg, eval_lowerTuple_eq_numN_div hΔ hM5_deg,
      eval_lowerTuple_eq_numN_div hΔ hA1_deg,
      layerShift_numN_div_D hΔ (totalDegree_layerGrad_le hQ top4V),
      layerShift_numN_div_D hΔ (totalDegree_layerGrad_le hQ bot4V),
      numN'_top4V hQ, numN'_bot4V hQ, numN_top4V hQ, numN_bot4V hQ,
      numN_rename_midToFin5, numN_rename_midToFin5] at hJU_eq
    apply toFF4_injective
    simp only [map_neg, map_add, map_mul, map_pow]
    simp only [constFF4, RingHom.comp_apply, map_neg, map_pow, map_mul] at hJU_eq
    field_simp [hD, hE, hΔ1_ne] at hJU_eq
    linear_combination hJU_eq
  -- `Δ^σ = L1 * M1` is coprime to `E`, so `Δ^σ ∣ N[A1]`, hence `N[A1] = C k * Δ^σ`.
  have hL1_deg : L1.totalDegree = 1 := by rw [totalDegree_rename_of_injective (Fin.succ_injective 3), hL]
  have hM1_deg : M1.totalDegree = 1 := by rw [totalDegree_rename_of_injective (Fin.succ_injective 3), hM]
  have hE_not_dvd_L1 : ¬ L1 ∣ centreE P := by
    intro hd
    have ha := associated_of_dvd_deg1 hL1_deg (totalDegree_centreE_eq_one hQ hα) hd
    exact not_dvd_of_degreeOf_eq_zero (by rw [degreeOf_0_centreE hα]; decide)
      (ne_zero_of_totalDegree_eq_one hL1_deg)
      (degreeOf_rename_eq_zero_of_notMem_range Fin.succ _ (fun i ↦ Fin.succ_ne_zero i)) ha.symm.dvd
  have hE_not_dvd_M1 : ¬ M1 ∣ centreE P := by
    intro hd
    have ha := associated_of_dvd_deg1 hM1_deg (totalDegree_centreE_eq_one hQ hα) hd
    exact not_dvd_of_degreeOf_eq_zero (by rw [degreeOf_0_centreE hα]; decide)
      (ne_zero_of_totalDegree_eq_one hM1_deg)
      (degreeOf_rename_eq_zero_of_notMem_range Fin.succ _ (fun i ↦ Fin.succ_ne_zero i)) ha.symm.dvd
  have hΔ1_dvd_NA1 : centreDelta1 P ∣ numN P A1 := by
    have hL1_dvd : L1 ∣ numN P A1 := by
      have hd : L1 ∣ -(centreE P ^ 2 * numN P A1) :=
        ⟨M1 * (C (-aW) * centreDelta0 P + C bW * centreD P ^ 2 +
          C cW * (centreD P * L0) + C dW * (centreD P * M0)), by rw [hcleared, hΔ1_LM]; ring⟩
      have hd' : L1 ∣ centreE P ^ 2 * numN P A1 := dvd_neg.mp hd
      rcases (prime_of_totalDegree_eq_one hL1_deg).dvd_or_dvd hd' with hE2 | hNA
      · exact absurd ((prime_of_totalDegree_eq_one hL1_deg).dvd_of_dvd_pow hE2) hE_not_dvd_L1
      · exact hNA
    obtain ⟨q, hq⟩ := hL1_dvd
    have hM1_dvd : M1 ∣ q := by
      have h1 : -(centreE P ^ 2 * q) * L1 =
          (M1 * (C (-aW) * centreDelta0 P + C bW * centreD P ^ 2 +
            C cW * (centreD P * L0) + C dW * (centreD P * M0))) * L1 := by
        rw [hΔ1_LM] at hcleared; linear_combination hcleared + centreE P ^ 2 * hq
      have h2 := mul_right_cancel₀ (ne_zero_of_totalDegree_eq_one hL1_deg) h1
      have hd : M1 ∣ centreE P ^ 2 * q := dvd_neg.mp ⟨_, h2⟩
      rcases (prime_of_totalDegree_eq_one hM1_deg).dvd_or_dvd hd with hE2 | hq'
      · exact absurd ((prime_of_totalDegree_eq_one hM1_deg).dvd_of_dvd_pow hE2) hE_not_dvd_M1
      · exact hq'
    obtain ⟨r', hr'⟩ := hM1_dvd
    exact ⟨r', by rw [hq, hr', hΔ1_LM]; ring⟩
  have hΔ1_deg : (centreDelta1 P).totalDegree = 2 := by
    rw [hΔ1_LM, totalDegree_mul_eq (ne_zero_of_totalDegree_eq_one hL1_deg)
      (ne_zero_of_totalDegree_eq_one hM1_deg), hL1_deg, hM1_deg]
  obtain ⟨k, hk_eq⟩ := eq_C_mul_of_dvd_of_deg_le (centreDelta1_ne_zero hΔ) hΔ1_dvd_NA1
    (by rw [hΔ1_deg]; exact totalDegree_numN_le hQ hA1_deg)
  have hk_ne : k ≠ 0 := by
    intro h0
    have hNA1_0 : numN P A1 = 0 := by rw [hk_eq, h0, map_zero, zero_mul]
    have h0' : numN P (layerGrad P (single4V 0)) = 0 := by
      rw [hsingle 0, numN_C_mul_arg, hNA1_0, mul_zero]
    exact numN_ne_zero hQ hc hΔ (single4V 0) h0'
  -- Substitute `N[A1] = C k * Δ^σ` into `hcleared`, cancel `Δ^σ`, and reduce modulo `D` via `evD`.
  have hE2_eq : centreE P ^ 2 =
      C (aW * k⁻¹) * (L0 * M0) + C (-bW * k⁻¹) * centreD P ^ 2 +
      C (-cW * k⁻¹) * (centreD P * L0) + C (-dW * k⁻¹) * (centreD P * M0) := by
    rw [hk_eq] at hcleared
    have h1 : (-(C k * centreE P ^ 2)) * centreDelta1 P =
        (C (-aW) * centreDelta0 P + C bW * centreD P ^ 2 +
          C cW * (centreD P * L0) + C dW * (centreD P * M0)) * centreDelta1 P := by
      linear_combination hcleared
    have h2 := mul_right_cancel₀ (centreDelta1_ne_zero hΔ) h1
    have h3 := congrArg (C (-k⁻¹) * ·) h2
    have hinv : C k⁻¹ * C k = (1 : R4 K) := by
      rw [← map_mul, inv_mul_cancel₀ hk_ne, map_one]
    rw [hΔ0_LM] at h3
    simp only [map_neg, map_mul] at h3 ⊢
    linear_combination h3 - centreE P ^ 2 * hinv
  let evD : R4 K →+* MvPolynomial (Fin 3) K := eval₂Hom C ![X 0, X 1, X 2, -layerBeta P]
  have hevD_C (x : K) : evD (C x) = C x := by simp [evD]
  have hevD_castSucc (q : MvPolynomial (Fin 3) K) : evD (rename Fin.castSucc q) = q := by
    simp only [evD, coe_eval₂Hom, eval₂_rename]
    have : (![X 0, X 1, X 2, -layerBeta P] : Fin 4 → MvPolynomial (Fin 3) K) ∘ Fin.castSucc = X := by
      funext i; fin_cases i <;> rfl
    rw [this, eval₂_C_X]
  have hevD_D : evD (centreD P) = 0 := by
    simp only [centreD, hα, map_one, one_mul, map_add, hevD_castSucc]
    simp [evD]
  have hE_ev_sq : evD (centreE P) ^ 2 = C (aW * k⁻¹) * (L * M) := by
    have h := congrArg evD hE2_eq
    simp only [map_pow, map_add, map_mul, hevD_C, hevD_D, mul_zero, zero_mul, add_zero] at h
    have hL0' : evD L0 = L := hevD_castSucc L
    have hM0' : evD M0 = M := hevD_castSucc M
    rw [hL0', hM0'] at h
    simpa using h
  have haW0 : aW * k⁻¹ = 0 := by
    by_contra ha_ne
    have hE_ev_deg : (evD (centreE P)).totalDegree ≤ 1 := by
      rw [centreE, hα, map_one, one_mul, map_add]
      have h1 : (evD (X 0)).totalDegree ≤ 1 := by simp [evD]
      have h2 : (evD (rename Fin.succ (layerGamma P))).totalDegree ≤ 1 := by
        rw [eq_affine_of_totalDegree_le_one (totalDegree_layerGamma_le hQ)]
        simp only [map_add, rename_C, map_sum, map_mul, rename_X]
        refine (totalDegree_add _ _).trans (max_le (by simp [evD]) ?_)
        refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
        rw [hevD_C]
        refine (totalDegree_C_mul_le _ _).trans ?_
        fin_cases i
        · simp [evD]
        · simp [evD]
        · simpa [evD] using totalDegree_layerBeta_le hQ
      exact (totalDegree_add _ _).trans (max_le h1 h2)
    have hL_dvd_sq : L ∣ evD (centreE P) ^ 2 := ⟨C (aW * k⁻¹) * M, by rw [hE_ev_sq]; ring⟩
    have hL_dvd : L ∣ evD (centreE P) := (prime_of_totalDegree_eq_one hL).dvd_of_dvd_pow hL_dvd_sq
    obtain ⟨u, hu⟩ := eq_C_mul_of_dvd_of_deg_le hL0 hL_dvd (by rw [hL]; exact hE_ev_deg)
    rw [hu] at hE_ev_sq
    have h1 : (C (u * u) * L) * L = (C (aW * k⁻¹) * M) * L := by
      rw [show C (u * u) = (C u * C u : MvPolynomial (Fin 3) K) from map_mul C u u]
      linear_combination hE_ev_sq
    have h2 := mul_right_cancel₀ hL0 h1
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0, mul_zero, map_zero, zero_mul] at h2
      exact mul_ne_zero (mt C_eq_zero.mp ha_ne) hM0 h2.symm
    apply hLM
    refine associated_iff_exists_C_mul.mpr ⟨u * u * (aW * k⁻¹)⁻¹,
      mul_ne_zero (mul_ne_zero hu_ne hu_ne) (inv_ne_zero ha_ne), ?_⟩
    have h3 := congrArg (C (aW * k⁻¹)⁻¹ * ·) h2.symm
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha_ne, map_one, one_mul] at h3
    rw [h3]; congr 1; congr 1; ring
  have hE_ev_0 : evD (centreE P) = 0 := by
    rw [haW0, map_zero, zero_mul] at hE_ev_sq
    exact eq_zero_of_pow_eq_zero hE_ev_sq
  -- Since `evD E = 0` and `E.totalDegree ≤ 1`, `E = C e_sc * D` with `e_sc ≠ 0`.
  set e_sc : K := (centreE P).coeff (Finsupp.single 3 1)
  have hE_eq_eD : centreE P = C e_sc * centreD P := by
    have hsplit := totalDegree_le_one_eq_add_C_mul_X_last (totalDegree_centreE_le hQ)
    have hlast : (Fin.last 3 : Fin 4) = 3 := rfl
    rw [hlast] at hsplit
    have hev := congrArg evD hsplit
    rw [hE_ev_0, map_add, map_mul, hevD_castSucc, hevD_C] at hev
    have hX3_ev : evD (X 3) = -layerBeta P := by simp [evD]
    rw [hX3_ev] at hev
    have hbase : eval₂ C (Fin.snoc X 0) (centreE P) = C e_sc * layerBeta P := by
      linear_combination -hev
    rw [hsplit, hbase, map_mul, rename_C, centreD, hα, map_one, one_mul]
    ring
  -- From `E = e_sc * D`, read off `β₁ = e_sc⁻¹` and `γ₃ = e_sc`, so `β₁ * γ₃ = 1`.
  have hβ1_eq : e_sc * (layerBeta P).coeff (Finsupp.single 0 1) = 1 := by
    have hc0 := congrArg (fun p : R4 K ↦ p.coeff (Finsupp.single 0 1)) hE_eq_eD
    have hE0 : (centreE P).coeff (Finsupp.single 0 1) = 1 := by
      rw [centreE, hα, map_one, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X,
        coeff_rename_single_of_notMem_range Fin.succ _ (fun i ↦ Fin.succ_ne_zero i)]
      simp
    have hD0 : (centreD P).coeff (Finsupp.single 0 1) = (layerBeta P).coeff (Finsupp.single 0 1) := by
      rw [centreD, hα, map_one, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X]
      have h30 : Finsupp.single (3 : Fin 4) (1 : ℕ) ≠ Finsupp.single 0 1 := by
        intro h; have := congrArg (fun g : Fin 4 →₀ ℕ ↦ g 3) h; simp at this
      rw [ite_eq_right h30, zero_add, show (0 : Fin 4) = Fin.castSucc (0 : Fin 3) from rfl,
        coeff_rename_single_of_injective (Fin.castSucc_injective 3)]
    rw [hE0, coeff_C_mul, hD0] at hc0
    exact hc0.symm
  have hγ3_eq : (layerGamma P).coeff (Finsupp.single 2 1) = e_sc := by
    have hc3 := congrArg (fun p : R4 K ↦ p.coeff (Finsupp.single 3 1)) hE_eq_eD
    have hE3 : (centreE P).coeff (Finsupp.single 3 1) = (layerGamma P).coeff (Finsupp.single 2 1) := by
      rw [centreE, hα, map_one, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X]
      have h03 : Finsupp.single (0 : Fin 4) (1 : ℕ) ≠ Finsupp.single 3 1 := by
        intro h; have := congrArg (fun g : Fin 4 →₀ ℕ ↦ g 0) h; simp at this
      rw [ite_eq_right h03, zero_add, show (3 : Fin 4) = Fin.succ (2 : Fin 3) from rfl,
        coeff_rename_single_of_injective (Fin.succ_injective 3)]
    have hD3 : (centreD P).coeff (Finsupp.single 3 1) = 1 := by
      rw [centreD, hα, map_one, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X,
        coeff_rename_single_of_notMem_range Fin.castSucc _ (fun i ↦ Fin.ne_of_lt i.is_lt)]
      simp
    rw [hE3, coeff_C_mul, hD3, mul_one] at hc3
    exact hc3
  have hβ1γ3 : (layerBeta P).coeff (Finsupp.single 0 1) *
      (layerGamma P).coeff (Finsupp.single 2 1) = 1 := by
    rw [hγ3_eq, mul_comm]; exact hβ1_eq
  -- Reduce `N[A1] = C k * Δ^σ` and `Cprod * k * N'[A3] = Δ` modulo `D` to get `Cprod * m * n = 1`.
  obtain ⟨A1_m, _, hNA1_form⟩ := numN_canonical_form hQ hα hA1_deg
  obtain ⟨A3_m, _, hN'A3_form⟩ := numN'_canonical_form hQ hα (show A3.totalDegree ≤ 1 from hA_deg 3)
  have hev1 : -C m * layerDisc P = C k * evD (centreDelta1 P) := by
    have h := congrArg evD (hNA1_form.symm.trans hk_eq)
    simp only [map_sub, map_mul, hevD_D, zero_mul, zero_sub, hevD_C] at h
    have hΔ0' : evD (centreDelta0 P) = layerDisc P := hevD_castSucc (layerDisc P)
    rw [hΔ0'] at h
    simpa [m, neg_mul] using h
  have hN'A3_eq : C (Cprod * k) * numN' P A3 = centreDelta0 P := by
    have hcomp0 := numN_complementary hQ hc hΔ 0
    rw [hsingle 0, hgrad_w3 0, numN_C_mul_arg, numN'_C_mul_arg, hk_eq] at hcomp0
    have h1 : (C (Cprod * k) * numN' P A3) * centreDelta1 P = centreDelta0 P * centreDelta1 P := by
      have hcp' : C (cPow (lagW3 0)) * C (c 0) = (C Cprod : R4 K) := by
        rw [← map_mul, hcPow_lagW3_mul 0]
      simp only [map_mul]
      linear_combination hcomp0 - (C k * numN' P A3 * centreDelta1 P) * hcp'
    exact mul_right_cancel₀ (centreDelta1_ne_zero hΔ) h1
  have hev2 : C (Cprod * k) * (-C n * evD (centreDelta1 P)) = layerDisc P := by
    have h := congrArg evD hN'A3_eq
    rw [hN'A3_form, hE_eq_eD] at h
    simp only [map_mul, map_sub, hevD_D, mul_zero, zero_mul, zero_sub, hevD_C] at h
    have hΔ0' : evD (centreDelta0 P) = layerDisc P := hevD_castSucc (layerDisc P)
    rw [hΔ0'] at h
    simpa [map_mul] using h
  have hCmn : Cprod * m * n = 1 := by
    have h1 : C (Cprod * m * n) * layerDisc P = layerDisc P := by
      have hrew : C (Cprod * k) * (-C n * evD (centreDelta1 P)) =
          -C (Cprod * n) * (C k * evD (centreDelta1 P)) := by simp only [map_mul]; ring
      rw [hrew, ← hev1] at hev2
      simp only [map_mul] at hev2 ⊢
      linear_combination hev2
    have h2 : C (Cprod * m * n - 1) * layerDisc P = 0 := by
      rw [map_sub, map_one]; linear_combination h1
    exact sub_eq_zero.mp (C_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hΔ))
  -- Therefore `m ≠ 0`, so all `c i = c 0`, and `β₁ = e₁ * m`, `γ₃ = e₃ * n` gives `16 c₀⁴ = c₀⁴`.
  have hm_ne : m ≠ 0 := by
    intro h0; rw [h0, mul_zero, zero_mul] at hCmn; exact zero_ne_one hCmn
  have hc_eq : ∀ i j : Fin 4, c i = c j := hm_forces_eq hm_ne
  have hβ1_em : (layerBeta P).coeff (Finsupp.single 0 1) = e 1 * m := by
    have h := congrArg (pderiv (0 : Fin 5)) (hpderiv_F 1)
    change pderiv 0 (pderiv (midToFin5 0) (layerPoly P)) = pderiv 0 (C (e 1) * A1) at h
    rw [pderiv_0_pderiv_mid_layerPoly hQ 0, pderiv_C_mul,
      pderiv_eq_C_of_totalDegree_le_one hA1_deg 0, ← map_mul] at h
    exact eq_of_C_eq h
  have hγ3_en : (layerGamma P).coeff (Finsupp.single 2 1) = e 3 * n := by
    have h := congrArg (pderiv (4 : Fin 5)) (hpderiv_F 3)
    change pderiv 4 (pderiv (midToFin5 2) (layerPoly P)) = pderiv 4 (C (e 3) * A3) at h
    rw [pderiv_4_pderiv_mid_layerPoly hQ 2, pderiv_C_mul,
      pderiv_eq_C_of_totalDegree_le_one (show A3.totalDegree ≤ 1 from hA_deg 3) 4, ← map_mul] at h
    exact eq_of_C_eq h
  have he1e3 : e 1 * e 3 = Cprod := by
    rw [hβ1_em, hγ3_en] at hβ1γ3
    linear_combination Cprod * hβ1γ3 - (e 1 * e 3) * hCmn
  have he1_val : e 1 = 4 * c 0 := by
    simp only [e, filter_weightFin5_one,
      Finset.sum_image (fun a _ b _ h ↦ single4V_injective h), hcPow_single]
    rw [Fin.sum_univ_four, hc_eq 1 0, hc_eq 2 0, hc_eq 3 0]; ring
  have he3_val : e 3 = 4 * (c 0) ^ 3 := by
    simp only [e, filter_weightFin5_three,
      Finset.sum_image (fun a _ b _ h ↦ lagW3_injective h)]
    have hlag_val (i : Fin 4) : cPow (lagW3 i) = (c 0) ^ 3 := by
      have h1 := hcPow_lagW3_mul i
      rw [hc_eq i 0, hCprod_eq, hc_eq 1 0, hc_eq 2 0, hc_eq 3 0] at h1
      exact mul_right_cancel₀ (hc_ne 0) (by linear_combination h1)
    simp_rw [hlag_val]
    rw [Fin.sum_univ_four]; ring
  have hCprod_val : Cprod = (c 0) ^ 4 := by
    rw [hCprod_eq, hc_eq 1 0, hc_eq 2 0, hc_eq 3 0]; ring
  rw [he1_val, he3_val, hCprod_val] at he1e3
  have h15 : (15 : K) * (c 0) ^ 4 = 0 := by linear_combination he1e3
  exact mul_ne_zero (by norm_num) (pow_ne_zero 4 (hc_ne 0)) h15

end ConstantSingletonRatios

/-! ## 3. Period-two ratio obstruction under four distinct factors -/

section PeriodTwo

variable {K : Type*} [Field K]

private theorem coeff_eval₂_zero4 (p : MvPolynomial (Fin 5) K) (e : Fin 5 →₀ ℕ) :
    (eval₂ C (fun j : Fin 5 ↦ if j = 4 then (0 : MvPolynomial (Fin 5) K) else X j) p).coeff e =
      if e 4 = 0 then p.coeff e else 0 := by
  induction p using MvPolynomial.induction_on generalizing e with
  | C a =>
    simp only [eval₂_C, coeff_C]
    by_cases he : (0 : Fin 5 →₀ ℕ) = e
    · subst he; simp
    · simp [he]
  | add p q hp hq =>
    simp only [eval₂_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
    split_ifs <;> ring
  | mul_X p j ih =>
    rw [eval₂_mul, eval₂_X]
    by_cases hj : j = 4
    · subst hj
      simp only [ite_true, mul_zero, AddMonoidAlgebra.coeff_zero, coeff_mul_X']
      by_cases he4 : e 4 = 0
      · have hnot : (4 : Fin 5) ∉ e.support := by simp [he4]
        simp [he4, hnot]
      · simp [he4]
    · simp only [hj, ite_false, coeff_mul_X']
      by_cases hmem : j ∈ e.support
      · rw [ite_eq_left hmem, ite_eq_left hmem, ih]
        have h4 : (e - Finsupp.single j (1 : ℕ)) 4 = e 4 := by
          simp [hj]
        rw [h4]
      · simp [hmem]

/-- Any polynomial `R ∈ K[x₀,…,x₄]` of total degree ≤ 2 and degree ≤ 1 in `x₄` vanishing on
`upperTuple P` is a scalar multiple of `layerPoly P` (when `α = 1`, `Δ ≠ 0`). -/
private theorem eq_C_mul_layerPoly_of_eval_upperTuple_eq_zero {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hα : layerAlpha P = 1) (hΔ : layerDisc P ≠ 0)
    {R : MvPolynomial (Fin 5) K} (hR_deg : R.totalDegree ≤ 2) (hR4 : R.degreeOf 4 ≤ 1)
    (heval : eval₂ constFF4 (upperTuple P) R = 0) :
    ∃ μ : K, R = C μ * layerPoly P := by
  let Ra : R4 K := eval₂ C (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K) (pderiv 4 R)
  let Rb : R4 K := eval₂ C (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K) R
  have hcast_ev (p : MvPolynomial (Fin 5) K) :
      rename Fin.castSucc (eval₂ C (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K) p) =
        eval₂ C (fun j : Fin 5 ↦ if j = 4 then (0 : MvPolynomial (Fin 5) K) else X j) p := by
    have h := hom_eval₂ p C (rename (Fin.castSucc : Fin 4 → Fin 5) (R := K)).toRingHom
      (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K)
    change rename Fin.castSucc (eval₂ C (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K) p) = _ at h
    rw [h]
    congr 1
    · ext a; simp
    · funext j; fin_cases j <;> simp
  -- Exact affine-in-`X 4` decomposition `R = rename castSucc Ra * X 4 + rename castSucc Rb`.
  have hR_split : R = rename Fin.castSucc Ra * X 4 + rename Fin.castSucc Rb := by
    classical
    ext d
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_mul_X',
      hcast_ev (pderiv 4 R), hcast_ev R, coeff_eval₂_zero4, coeff_eval₂_zero4]
    by_cases hd4 : d 4 = 0
    · simp [hd4]
    · have hmem4 : (4 : Fin 5) ∈ d.support := Finsupp.mem_support_iff.mpr hd4
      by_cases hd4_1 : d 4 = 1
      · have hsub4 : (d - Finsupp.single (4 : Fin 5) (1 : ℕ)) 4 = 0 := by simp [hd4_1]
        have hadd : (d - Finsupp.single (4 : Fin 5) (1 : ℕ)) + Finsupp.single 4 1 = d := by
          ext j; by_cases hj : j = 4
          · subst hj; simp [hd4_1]
          · simp [hj]
        rw [ite_eq_left hmem4, ite_eq_left hsub4, ite_eq_right hd4, add_zero, coeff_pderiv, hadd, hsub4]
        simp
      · have hnot_mem : d ∉ R.support := fun hm ↦ by
          have := (monomial_le_degreeOf 4 hm).trans hR4; omega
        have hR0 : R.coeff d = 0 := notMem_support_iff.mp hnot_mem
        have hsub4 : (d - Finsupp.single (4 : Fin 5) (1 : ℕ)) 4 ≠ 0 := by simp; omega
        rw [hR0, ite_eq_left hmem4, ite_eq_right hsub4, ite_eq_right hd4, add_zero]
  have hRa_deg : Ra.totalDegree ≤ 1 := by
    have hp4_deg : (pderiv 4 R).totalDegree ≤ 1 := by
      classical
      rw [totalDegree]
      refine Finset.sup_le fun m hm ↦ ?_
      have hne : (pderiv 4 R).coeff m ≠ 0 := mem_support_iff.mp hm
      rw [coeff_pderiv] at hne
      have hRne : R.coeff (m + Finsupp.single 4 1) ≠ 0 := left_ne_zero_of_mul hne
      have hle := (le_totalDegree (mem_support_iff.mpr hRne)).trans hR_deg
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl] at hle
      omega
    conv_lhs => rw [show Ra = eval₂ C (![X 0, X 1, X 2, X 3, 0] : Fin 5 → R4 K) (pderiv 4 R) from rfl,
      eq_affine_of_totalDegree_le_one hp4_deg]
    rw [eval₂_add, eval₂_C, eval₂_sum]
    refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
    rw [eval₂_mul, eval₂_C, eval₂_X]
    refine (totalDegree_C_mul_le _ _).trans ?_
    fin_cases i <;> simp
  -- Evaluate `R = rename castSucc Ra * X 4 + rename castSucc Rb` at `upperTuple P`.
  have hev_cast (q : R4 K) : eval₂ constFF4 (upperTuple P) (rename Fin.castSucc q) = toFF4 q := by
    rw [eval₂_rename]
    have hfun : upperTuple P ∘ Fin.castSucc = fun i ↦ toFF4 (X i) := by
      funext i; fin_cases i <;> rfl
    rw [hfun, show (constFF4 : K →+* FF4 K) = toFF4.comp C from rfl, ← hom_eval₂ q C toFF4 X,
      eval₂_C_X]
  rw [hR_split, eval₂_add, eval₂_mul, hev_cast, hev_cast, eval₂_X] at heval
  have hE : toFF4 (centreE P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreE_ne_zero hΔ)
  have hrel : Ra * centrePhiNum P + Rb * centreE P = 0 := by
    apply toFF4_injective
    simp only [map_add, map_mul, map_zero]
    change toFF4 Ra * centrePhi P + toFF4 Rb = 0 at heval
    rw [centrePhi] at heval
    field_simp [hE] at heval
    linear_combination heval
  -- `centreE P` is prime and does not divide `centrePhiNum P`, so `centreE P ∣ Ra`.
  have hE_not_dvd_phi : ¬ centreE P ∣ centrePhiNum P := by
    intro hdiv
    have hcomb : centrePhiNum P + rename Fin.succ (layerBeta P) * centreE P = -centreDelta1 P := by
      simp only [centrePhiNum, centreE, centreDelta1, layerDisc, hα, map_one, one_mul, map_sub,
        map_mul]
      ring
    have hd : centreE P ∣ centreDelta1 P := by
      have : centreE P ∣ -centreDelta1 P := by
        rw [← hcomb]; exact dvd_add hdiv (dvd_mul_left _ _)
      exact dvd_neg.mp this
    exact not_dvd_of_degreeOf_eq_zero (by rw [degreeOf_0_centreE hα]; decide)
      (centreDelta1_ne_zero hΔ)
      (degreeOf_rename_eq_zero_of_notMem_range Fin.succ _ (fun i ↦ Fin.succ_ne_zero i)) hd
  have hE_dvd_Ra : centreE P ∣ Ra := by
    have hd : centreE P ∣ Ra * centrePhiNum P := ⟨-Rb, by linear_combination hrel⟩
    rcases (prime_of_totalDegree_eq_one (totalDegree_centreE_eq_one hQ hα)).dvd_or_dvd hd with hRa | hphi
    · exact hRa
    · exact absurd hphi hE_not_dvd_phi
  obtain ⟨μ, hRa_eq⟩ := eq_C_mul_of_dvd_of_deg_le (centreE_ne_zero hΔ) hE_dvd_Ra
    (by rw [totalDegree_centreE_eq_one hQ hα]; exact hRa_deg)
  have hRb_eq : Rb = -C μ * centrePhiNum P := by
    rw [hRa_eq] at hrel
    have h1 : (Rb + C μ * centrePhiNum P) * centreE P = 0 := by linear_combination hrel
    have h2 := (mul_eq_zero.mp h1).resolve_right (centreE_ne_zero hΔ)
    linear_combination h2
  refine ⟨μ, ?_⟩
  rw [hR_split, hRa_eq, hRb_eq, layerPoly_eq_decomp hQ]
  have hcast_succ (q : MvPolynomial (Fin 3) K) :
      rename Fin.castSucc (rename Fin.succ q) = rename midToFin5 q := by
    rw [rename_rename]; rfl
  simp only [centreE, centrePhiNum, hα, map_one, one_mul, map_neg, map_add, map_mul,
    rename_C, rename_X, hcast_succ, show Fin.castSucc (0 : Fin 4) = (0 : Fin 5) from rfl]
  ring

/-- §3: When `L, M, L^σ, M^σ` are pairwise non-associate, `s²(L/M) ≠ L/M`. -/
private theorem layerShift_sq_ratio_ne {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hα : layerAlpha P = 1)
    {L M : MvPolynomial (Fin 3) K}
    (hL : L.totalDegree = 1) (hM : M.totalDegree = 1)
    (hLM : ¬ Associated L M)
    (hdisc : layerDisc P = L * M)
    (hLM1 : ¬ Associated (rename Fin.castSucc L) (rename Fin.succ M))
    (hML1 : ¬ Associated (rename Fin.castSucc M) (rename Fin.succ L)) :
    let hΔ : layerDisc P ≠ 0 := by
      rw [hdisc]; exact mul_ne_zero (ne_zero_of_totalDegree_eq_one hL) (ne_zero_of_totalDegree_eq_one hM)
    layerShift hΔ (layerShift hΔ (toFF4 (rename Fin.castSucc L) / toFF4 (rename Fin.castSucc M))) ≠
      toFF4 (rename Fin.castSucc L) / toFF4 (rename Fin.castSucc M) := by
  intro hΔ hper
  let L0 : R4 K := rename Fin.castSucc L
  let M0 : R4 K := rename Fin.castSucc M
  let L1 : R4 K := rename Fin.succ L
  let M1 : R4 K := rename Fin.succ M
  let L_low : MvPolynomial (Fin 5) K := rename lowMidToFin5 L
  let M_low : MvPolynomial (Fin 5) K := rename lowMidToFin5 M
  let L_hi : MvPolynomial (Fin 5) K := rename upMidToFin5 L
  let M_hi : MvPolynomial (Fin 5) K := rename upMidToFin5 M
  let R : MvPolynomial (Fin 5) K := L_hi * M_low - M_hi * L_low
  have hM0_ne : toFF4 M0 ≠ 0 :=
    (toFF4_ne_zero_iff _).mpr (by rw [ne_eq, rename_eq_zero_iff_of_injective _ (Fin.castSucc_injective 3)]; exact ne_zero_of_totalDegree_eq_one hM)
  have hE_ne : toFF4 (centreE P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreE_ne_zero hΔ)
  -- `R` vanishes on `upperTuple P`.
  have hR_eval : eval₂ constFF4 (upperTuple P) R = 0 := by
    have h1 : layerShift hΔ (toFF4 L0 / toFF4 M0) = toFF4 L1 / toFF4 M1 := by
      rw [map_div₀, layerShift_rename_castSucc hΔ, layerShift_rename_castSucc hΔ]
    rw [h1, map_div₀, layerShift_rename_succ hΔ (le_of_eq hL),
      layerShift_rename_succ hΔ (le_of_eq hM)] at hper
    have hlow_ev (q : MvPolynomial (Fin 3) K) :
        eval₂ constFF4 (upperTuple P) (rename lowMidToFin5 q) = toFF4 (rename Fin.castSucc q) := by
      rw [eval₂_rename, rename_eq_eval₂, hom_eval₂]
      congr 1; funext i; fin_cases i <;> rfl
    have hhi_ev (q : MvPolynomial (Fin 3) K) (hq : q.totalDegree ≤ 1) :
        eval₂ constFF4 (upperTuple P) (rename upMidToFin5 q) =
          toFF4 (numN' P (rename upMidToFin5 q)) / toFF4 (centreE P) :=
      eval_upperTuple_eq_numN'_div hΔ ((totalDegree_rename_le _ _).trans hq)
    have hNM_ne : toFF4 (numN' P M_hi) ≠ 0 := by
      intro h0
      have h0' := (toFF4_eq_zero_iff _).mp h0
      have hM_hi0 : M_hi = 0 := numN'_eq_zero_imp_zero_of_alpha_ne_zero hΔ
        (by rw [hα]; exact one_ne_zero) ((totalDegree_rename_le _ _).trans (le_of_eq hM)) h0'
      exact ne_zero_of_totalDegree_eq_one hM
        ((rename_eq_zero_iff_of_injective _ upMidToFin5_injective).mp hM_hi0)
    simp only [R, L_hi, M_hi, L_low, M_low, eval₂_sub, eval₂_mul, hlow_ev,
      hhi_ev L (le_of_eq hL), hhi_ev M (le_of_eq hM)]
    dsimp only [M0, M_hi] at hM0_ne hNM_ne
    field_simp [hE_ne, hM0_ne, hNM_ne] at hper ⊢
    linear_combination hper
  -- `R ≠ 0`, `R.totalDegree ≤ 2`, `R.degreeOf 4 ≤ 1`.
  have hR_ne : R ≠ 0 := by
    intro hR0
    have heq : L_hi * M_low = M_hi * L_low := sub_eq_zero.mp hR0
    have hL_low_deg : L_low.totalDegree = 1 := by
      rw [totalDegree_rename_of_injective lowMidToFin5_injective, hL]
    have hM_low_deg : M_low.totalDegree = 1 := by
      rw [totalDegree_rename_of_injective lowMidToFin5_injective, hM]
    have hL_hi_deg : L_hi.totalDegree = 1 := by
      rw [totalDegree_rename_of_injective upMidToFin5_injective, hL]
    have hdvd : L_low ∣ L_hi * M_low := ⟨M_hi, by rw [heq]; ring⟩
    rcases (prime_of_totalDegree_eq_one hL_low_deg).dvd_or_dvd hdvd with hLh | hMl
    · obtain ⟨r, hr, hre⟩ := associated_iff_exists_C_mul.mp (associated_of_dvd_deg1 hL_low_deg hL_hi_deg hLh)
      have hcoeff (j : Fin 5) : L_hi.coeff (Finsupp.single j 1) = r * L_low.coeff (Finsupp.single j 1) := by
        rw [hre, coeff_C_mul]
      have hl0 : L.coeff (Finsupp.single 0 1) = 0 := by
        have h := hcoeff 0
        rw [coeff_rename_single_of_notMem_range upMidToFin5 L (fun i ↦ by fin_cases i <;> decide),
          show (0 : Fin 5) = lowMidToFin5 0 from rfl,
          coeff_rename_single_of_injective lowMidToFin5_injective] at h
        exact (mul_eq_zero.mp h.symm).resolve_left hr
      have hl1 : L.coeff (Finsupp.single 1 1) = 0 := by
        have h := hcoeff 1
        rw [coeff_rename_single_of_notMem_range upMidToFin5 L (fun i ↦ by fin_cases i <;> decide),
          show (1 : Fin 5) = lowMidToFin5 1 from rfl,
          coeff_rename_single_of_injective lowMidToFin5_injective] at h
        exact (mul_eq_zero.mp h.symm).resolve_left hr
      have hl2 : L.coeff (Finsupp.single 2 1) = 0 := by
        have h := hcoeff 2
        rw [show (2 : Fin 5) = upMidToFin5 0 from rfl,
          coeff_rename_single_of_injective upMidToFin5_injective, hl0,
          show upMidToFin5 0 = lowMidToFin5 2 from rfl,
          coeff_rename_single_of_injective lowMidToFin5_injective] at h
        exact (mul_eq_zero.mp h.symm).resolve_left hr
      have hLc : L = C (L.coeff 0) := by
        rw [eq_affine_of_totalDegree_le_one (le_of_eq hL), Fin.sum_univ_three]
        simp [hl0, hl1, hl2]
      rw [hLc, totalDegree_C] at hL; exact zero_ne_one hL
    · exact hLM ((associated_rename_iff_of_injective lowMidToFin5_injective).mp
        (associated_of_dvd_deg1 hL_low_deg hM_low_deg hMl))
  have hR_deg : R.totalDegree ≤ 2 := by
    rw [show R = L_hi * M_low + -(M_hi * L_low) from sub_eq_add_neg _ _]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · exact (totalDegree_mul _ _).trans (by
        rw [totalDegree_rename_of_injective upMidToFin5_injective,
          totalDegree_rename_of_injective lowMidToFin5_injective, hL, hM])
    · rw [totalDegree_neg]
      exact (totalDegree_mul _ _).trans (by
        rw [totalDegree_rename_of_injective upMidToFin5_injective,
          totalDegree_rename_of_injective lowMidToFin5_injective, hL, hM])
  have hR4 : R.degreeOf 4 ≤ 1 := by
    have hML4 : M_low.degreeOf 4 = 0 :=
      degreeOf_rename_eq_zero_of_notMem_range lowMidToFin5 M (fun i ↦ by fin_cases i <;> decide)
    have hLL4 : L_low.degreeOf 4 = 0 :=
      degreeOf_rename_eq_zero_of_notMem_range lowMidToFin5 L (fun i ↦ by fin_cases i <;> decide)
    have hLH4 : L_hi.degreeOf 4 ≤ 1 :=
      (degreeOf_le_totalDegree _ 4).trans (by rw [totalDegree_rename_of_injective upMidToFin5_injective, hL])
    have hMH4 : M_hi.degreeOf 4 ≤ 1 :=
      (degreeOf_le_totalDegree _ 4).trans (by rw [totalDegree_rename_of_injective upMidToFin5_injective, hM])
    rw [show R = L_hi * M_low + -(M_hi * L_low) from sub_eq_add_neg _ _]
    refine (degreeOf_add_le 4 _ _).trans (max_le ?_ ?_)
    · exact (degreeOf_mul_le 4 _ _).trans (by omega)
    · rw [degreeOf_neg]; exact (degreeOf_mul_le 4 _ _).trans (by omega)
  obtain ⟨μ, hR_eq⟩ := eq_C_mul_layerPoly_of_eval_upperTuple_eq_zero hQ hα hΔ hR_deg hR4 hR_eval
  have hμ_ne : μ ≠ 0 := fun h0 ↦ hR_ne (by rw [hR_eq, h0, map_zero, zero_mul])
  -- Expand `L` and `M` explicitly and extract the `X 0 * X 4` coefficient `l3 * m1 - m3 * l1 = μ`.
  set l0 := L.coeff 0; set l1 := L.coeff (Finsupp.single 0 1)
  set l2 := L.coeff (Finsupp.single 1 1); set l3 := L.coeff (Finsupp.single 2 1)
  set m0 := M.coeff 0; set m1 := M.coeff (Finsupp.single 0 1)
  set m2 := M.coeff (Finsupp.single 1 1); set m3 := M.coeff (Finsupp.single 2 1)
  have hL_exp : L = C l0 + C l1 * X 0 + C l2 * X 1 + C l3 * X 2 := by
    rw [eq_affine_of_totalDegree_le_one (le_of_eq hL), Fin.sum_univ_three]; ring
  have hM_exp : M = C m0 + C m1 * X 0 + C m2 * X 1 + C m3 * X 2 := by
    rw [eq_affine_of_totalDegree_le_one (le_of_eq hM), Fin.sum_univ_three]; ring
  have hup0 : upMidToFin5 0 = (2 : Fin 5) := rfl
  have hup1 : upMidToFin5 1 = (3 : Fin 5) := rfl
  have hup2 : upMidToFin5 2 = (4 : Fin 5) := rfl
  have hlow0 : lowMidToFin5 0 = (0 : Fin 5) := rfl
  have hlow1 : lowMidToFin5 1 = (1 : Fin 5) := rfl
  have hlow2 : lowMidToFin5 2 = (2 : Fin 5) := rfl
  have hdet_eq : l3 * m1 - m3 * l1 = μ := by
    have h := congrArg (fun p : MvPolynomial (Fin 5) K ↦ pderiv 0 (pderiv 4 p)) hR_eq
    have hF_04 : pderiv 0 (pderiv 4 (layerPoly P)) = 1 := by
      rw [layerPoly_eq_decomp hQ, hα, map_one, one_mul]
      have hnot4 : ∀ i : Fin 3, midToFin5 i ≠ (4 : Fin 5) := fun i ↦ by fin_cases i <;> decide
      have hnot0 : ∀ i : Fin 3, midToFin5 i ≠ (0 : Fin 5) := fun i ↦ by fin_cases i <;> decide
      simp only [map_add, Derivation.leibniz, pderiv_X, smul_eq_mul,
        pderiv_rename_of_notMem_range midToFin5 _ hnot4,
        pderiv_rename_of_notMem_range midToFin5 _ hnot0]
      simp
    rw [pderiv_C_mul, pderiv_C_mul, hF_04, mul_one] at h
    have hR_04 : pderiv 0 (pderiv 4 R) = C (l3 * m1 - m3 * l1) := by
      simp only [R, L_hi, M_hi, L_low, M_low, hL_exp, hM_exp,
        map_add, map_mul, rename_C, rename_X, hup0, hup1, hup2, hlow0, hlow1, hlow2]
      simp only [map_sub, map_add, Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul]
      simp [map_mul]
    rw [hR_04] at h
    exact eq_of_C_eq h
  -- Change basis of `span(L, M)` to `A = x₁ + a x₂ + b`, `B = x₃ + c x₂ + d`.
  set D0 : K := l1 * m3 - m1 * l3
  have hD0_ne : D0 ≠ 0 := by
    have : D0 = -μ := by linear_combination -hdet_eq
    rw [this]; exact neg_ne_zero.mpr hμ_ne
  set a : K := (m3 * l2 - l3 * m2) / D0
  set b : K := (m3 * l0 - l3 * m0) / D0
  set c : K := (-m1 * l2 + l1 * m2) / D0
  set d : K := (-m1 * l0 + l1 * m0) / D0
  let A : MvPolynomial (Fin 3) K := X 0 + C a * X 1 + C b
  let B : MvPolynomial (Fin 3) K := X 2 + C c * X 1 + C d
  have hL_AB : L = C l1 * A + C l3 * B := by
    rw [hL_exp]
    have h1 : l1 * a + l3 * c = l2 := by
      dsimp only [a, c]; field_simp [hD0_ne]; dsimp only [D0]; ring
    have h2 : l1 * b + l3 * d = l0 := by
      dsimp only [b, d]; field_simp [hD0_ne]; dsimp only [D0]; ring
    simp only [A, B]
    have hC1 : C l1 * C a + C l3 * C c = (C l2 : MvPolynomial (Fin 3) K) := by
      rw [← map_mul, ← map_mul, ← map_add, h1]
    have hC2 : C l1 * C b + C l3 * C d = (C l0 : MvPolynomial (Fin 3) K) := by
      rw [← map_mul, ← map_mul, ← map_add, h2]
    linear_combination -(X 1) * hC1 - hC2
  have hM_AB : M = C m1 * A + C m3 * B := by
    rw [hM_exp]
    have h1 : m1 * a + m3 * c = m2 := by
      dsimp only [a, c]; field_simp [hD0_ne]; dsimp only [D0]; ring
    have h2 : m1 * b + m3 * d = m0 := by
      dsimp only [b, d]; field_simp [hD0_ne]; dsimp only [D0]; ring
    simp only [A, B]
    have hC1 : C m1 * C a + C m3 * C c = (C m2 : MvPolynomial (Fin 3) K) := by
      rw [← map_mul, ← map_mul, ← map_add, h1]
    have hC2 : C m1 * C b + C m3 * C d = (C m0 : MvPolynomial (Fin 3) K) := by
      rw [← map_mul, ← map_mul, ← map_add, h2]
    linear_combination -(X 1) * hC1 - hC2
  -- Compute `layerPoly P` and hence `layerDisc P` directly in terms of `a, b, c, d`.
  have hF_abcd : layerPoly P =
      (X 0 + C a * X 1 + C b) * (X 4 + C c * X 3 + C d) -
      (X 2 + C a * X 3 + C b) * (X 2 + C c * X 1 + C d) := by
    have hR_AB : R = C μ * ((X 0 + C a * X 1 + C b) * (X 4 + C c * X 3 + C d) -
        (X 2 + C a * X 3 + C b) * (X 2 + C c * X 1 + C d)) := by
      simp only [R, L_hi, M_hi, L_low, M_low, hL_AB, hM_AB, A, B,
        map_add, map_mul, rename_C, rename_X, hup0, hup1, hup2, hlow0, hlow1, hlow2]
      rw [← hdet_eq, map_sub, map_mul, map_mul]
      ring
    rw [hR_AB] at hR_eq
    exact mul_left_cancel₀ (by simp [hμ_ne]) hR_eq.symm
  have hΔ_abcd : layerDisc P = -(X 1 + C a * X 2 + C b) * (X 1 + C c * X 0 + C d) := by
    have hδ : layerDelta P =
        (C a * X 0 + C b) * (C c * X 2 + C d) - (X 1 + C a * X 2 + C b) * (X 1 + C c * X 0 + C d) := by
      rw [layerDelta, hF_abcd]
      simp [embedMid]
    have hβ : layerBeta P = C c * X 2 + C d := by
      rw [layerBeta, hδ, hF_abcd]
      simp [embedMid]; ring
    have hγ : layerGamma P = C a * X 0 + C b := by
      rw [layerGamma, hδ, hF_abcd]
      simp [embedMid]; ring
    rw [layerDisc, hα, map_one, one_mul, hδ, hβ, hγ]
    ring
  -- Both factors `P1 = X 1 + a X 2 + b` and `P2 = X 1 + c X 0 + d` divide `L * M`, so lie in `span(A, B)`.
  let P1 : MvPolynomial (Fin 3) K := X 1 + C a * X 2 + C b
  let P2 : MvPolynomial (Fin 3) K := X 1 + C c * X 0 + C d
  have hsum1 : (Finsupp.single (1 : Fin 3) (1 : ℕ)).sum (fun _ e ↦ e) = 1 :=
    Finsupp.sum_single_index rfl
  have hP1_deg : P1.totalDegree = 1 := by
    have hle : P1.totalDegree ≤ 1 :=
      (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le (by simp)
        ((totalDegree_C_mul_le _ _).trans (by simp)))) (by simp))
    have hge : 1 ≤ P1.totalDegree := by
      have hc1 : P1.coeff (Finsupp.single 1 1) = 1 := by
        simp only [P1, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_X, coeff_C]
        have h21 : Finsupp.single (2 : Fin 3) (1 : ℕ) ≠ Finsupp.single 1 1 := by
          intro h; have := congrArg (fun g : Fin 3 →₀ ℕ ↦ g 2) h; simp at this
        have h01 : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 1 1 := by
          intro h; have := congrArg (fun g : Fin 3 →₀ ℕ ↦ g 1) h; simp at this
        simp [h21, h01]
      rw [← hsum1]; exact le_totalDegree (mem_support_iff.mpr (by rw [hc1]; exact one_ne_zero))
    omega
  have hP2_deg : P2.totalDegree = 1 := by
    have hle : P2.totalDegree ≤ 1 :=
      (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le (by simp)
        ((totalDegree_C_mul_le _ _).trans (by simp)))) (by simp))
    have hge : 1 ≤ P2.totalDegree := by
      have hc1 : P2.coeff (Finsupp.single 1 1) = 1 := by
        simp only [P2, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_X, coeff_C]
        have h01 : Finsupp.single (0 : Fin 3) (1 : ℕ) ≠ Finsupp.single 1 1 := by
          intro h; have := congrArg (fun g : Fin 3 →₀ ℕ ↦ g 0) h; simp at this
        have h0s : (0 : Fin 3 →₀ ℕ) ≠ Finsupp.single 1 1 := by
          intro h; have := congrArg (fun g : Fin 3 →₀ ℕ ↦ g 1) h; simp at this
        simp [h01, h0s]
      rw [← hsum1]; exact le_totalDegree (mem_support_iff.mpr (by rw [hc1]; exact one_ne_zero))
    omega
  have hLM_eq : L * M = -P1 * P2 := by rw [← hdisc, hΔ_abcd]
  have hP_in_AB (Q : MvPolynomial (Fin 3) K) (hQ1 : Q.totalDegree = 1) (hd : Q ∣ L * M) :
      ∃ u v : K, Q = C u * A + C v * B := by
    rcases (prime_of_totalDegree_eq_one hQ1).dvd_or_dvd hd with hQL | hQM
    · obtain ⟨s, _, hs⟩ := associated_iff_exists_C_mul.mp (associated_of_dvd_deg1 hQ1 hL hQL).symm
      exact ⟨s * l1, s * l3, by rw [hs, hL_AB]; simp only [map_mul]; ring⟩
    · obtain ⟨s, _, hs⟩ := associated_iff_exists_C_mul.mp (associated_of_dvd_deg1 hQ1 hM hQM).symm
      exact ⟨s * m1, s * m3, by rw [hs, hM_AB]; simp only [map_mul]; ring⟩
  obtain ⟨u1, v1, hP1_AB⟩ := hP_in_AB P1 hP1_deg ⟨-P2, by rw [hLM_eq]; ring⟩
  -- Compare coefficients of `X 0, X 1, X 2, 1` in `P1 = u1 * A + v1 * B`.
  have hP1_c0 : (0 : K) = u1 := by
    have h := congrArg (fun p : MvPolynomial (Fin 3) K ↦ pderiv 0 p) hP1_AB
    simp only [P1, A, B, map_add, pderiv_C_mul, pderiv_X, pderiv_C, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0), mul_zero, add_zero, mul_one] at h
    exact eq_of_C_eq (by simpa using h)
  have hP1_c2 : a = v1 := by
    have h := congrArg (fun p : MvPolynomial (Fin 3) K ↦ pderiv 2 p) hP1_AB
    simp only [P1, A, B, map_add, pderiv_C_mul, pderiv_X, pderiv_C, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), mul_zero, add_zero, zero_add, mul_one] at h
    exact eq_of_C_eq h
  have hP1_c1 : (1 : K) = u1 * a + v1 * c := by
    have h := congrArg (fun p : MvPolynomial (Fin 3) K ↦ pderiv 1 p) hP1_AB
    simp only [P1, A, B, map_add, pderiv_C_mul, pderiv_X, pderiv_C, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1), mul_zero, add_zero, zero_add, mul_one] at h
    have h' : (C 1 : MvPolynomial (Fin 3) K) = C (u1 * a + v1 * c) := by
      simp only [map_one, map_add, map_mul]; exact h
    exact eq_of_C_eq h'
  have hP1_const : b = u1 * b + v1 * d := by
    have h := congrArg (MvPolynomial.eval (0 : Fin 3 → K)) hP1_AB
    simpa [P1, A, B] using h
  have hac : a * c = 1 := by rw [← hP1_c0, zero_mul, zero_add, ← hP1_c2] at hP1_c1; exact hP1_c1.symm
  have hbad : b = a * d := by rw [← hP1_c0, zero_mul, zero_add, ← hP1_c2] at hP1_const; exact hP1_const
  have ha_ne : a ≠ 0 := left_ne_zero_of_mul (by rw [hac]; exact one_ne_zero)
  have hP1_eq : P1 = C a * B := by
    rw [hP1_AB, ← hP1_c0, ← hP1_c2]; simp
  obtain ⟨u2, v2, hP2_AB⟩ := hP_in_AB P2 hP2_deg ⟨-P1, by rw [hLM_eq]; ring⟩
  have hP2_c0 : c = u2 := by
    have h := congrArg (fun p : MvPolynomial (Fin 3) K ↦ pderiv 0 p) hP2_AB
    simp only [P2, A, B, map_add, pderiv_C_mul, pderiv_X, pderiv_C, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0), mul_zero, add_zero, zero_add, mul_one] at h
    exact eq_of_C_eq h
  have hP2_c2 : (0 : K) = v2 := by
    have h := congrArg (fun p : MvPolynomial (Fin 3) K ↦ pderiv 2 p) hP2_AB
    simp only [P2, A, B, map_add, pderiv_C_mul, pderiv_X, pderiv_C, Pi.single_eq_same,
      Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), mul_zero, add_zero, zero_add, mul_one] at h
    exact eq_of_C_eq (by simpa using h)
  have hP2_eq : P2 = C c * A := by
    rw [hP2_AB, ← hP2_c0, ← hP2_c2]; simp
  -- Thus `L * M = -A * B`, and `rename succ A = C a * rename castSucc B` forces a cross association!
  have hLM_AB : L * M = -(A * B) := by
    rw [hLM_eq, hP1_eq, hP2_eq]
    have hCac : C a * C c = (1 : MvPolynomial (Fin 3) K) := by rw [← map_mul, hac, map_one]
    linear_combination -(A * B) * hCac
  have hA_deg : A.totalDegree = 1 := by
    rw [← totalDegree_C_mul (right_ne_zero_of_mul (by rw [hac]; exact one_ne_zero)) A, ← hP2_eq, hP2_deg]
  have hB_deg : B.totalDegree = 1 := by
    rw [← totalDegree_C_mul ha_ne B, ← hP1_eq, hP1_deg]
  have hBA_cross : Associated (rename Fin.castSucc B) (rename Fin.succ A) := by
    refine associated_iff_exists_C_mul.mpr ⟨a, ha_ne, ?_⟩
    simp only [A, B, map_add, map_mul, rename_C, rename_X]
    rw [show Fin.succ (0 : Fin 3) = (1 : Fin 4) from rfl,
      show Fin.succ (1 : Fin 3) = (2 : Fin 4) from rfl,
      show Fin.castSucc (1 : Fin 3) = (1 : Fin 4) from rfl,
      show Fin.castSucc (2 : Fin 3) = (2 : Fin 4) from rfl]
    have hCac : C a * C c = (1 : R4 K) := by rw [← map_mul, hac, map_one]
    have hCad : C a * C d = (C b : R4 K) := by rw [← map_mul, ← hbad]
    linear_combination -(X 1) * hCac - hCad
  -- Since `L * M = -A * B`, either `(L ~ A ∧ M ~ B)` or `(L ~ B ∧ M ~ A)`.
  rcases (prime_of_totalDegree_eq_one hA_deg).dvd_or_dvd ⟨-B, by rw [hLM_AB]; ring⟩ with hAL | hAM
  · have hLA : Associated L A := (associated_of_dvd_deg1 hA_deg hL hAL).symm
    obtain ⟨s, hs, hsL⟩ := associated_iff_exists_C_mul.mp hLA.symm
    have hMB : Associated M B := by
      rw [hsL] at hLM_AB
      have h1 : (C s * M) * A = (-B) * A := by linear_combination hLM_AB
      have h2 := mul_right_cancel₀ (ne_zero_of_totalDegree_eq_one hA_deg) h1
      exact associated_iff_exists_C_mul.mpr ⟨-s, neg_ne_zero.mpr hs, by
        rw [map_neg]; linear_combination h2⟩
    have hMB0 : Associated M0 (rename Fin.castSucc B) :=
      (associated_rename_iff_of_injective (Fin.castSucc_injective 3)).mpr hMB
    have hLA1 : Associated (rename Fin.succ A) L1 :=
      (associated_rename_iff_of_injective (Fin.succ_injective 3)).mpr hLA.symm
    exact hML1 (hMB0.trans (hBA_cross.trans hLA1))
  · have hMA : Associated M A := (associated_of_dvd_deg1 hA_deg hM hAM).symm
    obtain ⟨s, hs, hsM⟩ := associated_iff_exists_C_mul.mp hMA.symm
    have hLB : Associated L B := by
      rw [hsM] at hLM_AB
      have h1 : (C s * L) * A = (-B) * A := by linear_combination hLM_AB
      have h2 := mul_right_cancel₀ (ne_zero_of_totalDegree_eq_one hA_deg) h1
      exact associated_iff_exists_C_mul.mpr ⟨-s, neg_ne_zero.mpr hs, by
        rw [map_neg]; linear_combination h2⟩
    have hLB0 : Associated L0 (rename Fin.castSucc B) :=
      (associated_rename_iff_of_injective (Fin.castSucc_injective 3)).mpr hLB
    have hMA1 : Associated (rename Fin.succ A) M1 :=
      (associated_rename_iff_of_injective (Fin.succ_injective 3)).mpr hMA.symm
    exact hLM1 (hLB0.trans (hBA_cross.trans hMA1))

end PeriodTwo

/-! ## 4. Four distinct factors force constant singleton ratios -/

section FourDistinctFactors

variable {K : Type*} [Field K] [CharZero K]

private inductive FourType
  | LM | LLs | LMs | MLs | MMs | LsMs
  deriving DecidableEq

private def fourProd {K : Type*} [Field K] (L0 M0 L1 M1 : R4 K) : FourType → R4 K
  | .LM => L0 * M0
  | .LLs => L0 * L1
  | .LMs => L0 * M1
  | .MLs => M0 * L1
  | .MMs => M0 * M1
  | .LsMs => L1 * M1

/-- `A / A^σ` is never `layerShift`-invariant when `Δ = A * B` with `¬ Associated A B`. -/
private theorem no_self_shift_invariant {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hα : layerAlpha P = 1)
    {A B : MvPolynomial (Fin 3) K}
    (hA : A.totalDegree = 1) (hB : B.totalDegree = 1)
    (hAB : ¬ Associated A B) (hdisc : layerDisc P = A * B) :
    let hΔ : layerDisc P ≠ 0 := by
      rw [hdisc]; exact mul_ne_zero (ne_zero_of_totalDegree_eq_one hA) (ne_zero_of_totalDegree_eq_one hB)
    layerShift hΔ (toFF4 (rename Fin.castSucc A) / toFF4 (rename Fin.succ A)) ≠
      toFF4 (rename Fin.castSucc A) / toFF4 (rename Fin.succ A) := by
  intro hΔ h
  have hα0 : layerAlpha P ≠ 0 := by rw [hα]; exact one_ne_zero
  let A0 : R4 K := rename Fin.castSucc A
  let A1 : R4 K := rename Fin.succ A
  let B1 : R4 K := rename Fin.succ B
  let UA : R4 K := numN' P (rename upMidToFin5 A)
  have hA0_deg : A0.totalDegree = 1 := by rw [totalDegree_rename_of_injective (Fin.castSucc_injective 3), hA]
  have hA1_deg : A1.totalDegree = 1 := by rw [totalDegree_rename_of_injective (Fin.succ_injective 3), hA]
  have hE_ne : toFF4 (centreE P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreE_ne_zero hΔ)
  have hUA_ne : UA ≠ 0 := fun h0 ↦ ne_zero_of_totalDegree_eq_one hA
    ((rename_eq_zero_iff_of_injective _ upMidToFin5_injective).mp
      (numN'_eq_zero_imp_zero_of_alpha_ne_zero hΔ hα0 ((totalDegree_rename_le _ _).trans (le_of_eq hA)) h0))
  rw [map_div₀, layerShift_rename_castSucc hΔ A, layerShift_rename_succ hΔ (le_of_eq hA)] at h
  have heq : centreE P * A1 ^ 2 = UA * A0 := by
    apply toFF4_injective; simp only [map_mul, map_pow]
    change toFF4 A1 / (toFF4 UA / toFF4 (centreE P)) = toFF4 A0 / toFF4 A1 at h
    field_simp [hE_ne, (toFF4_ne_zero_iff _).mpr (ne_zero_of_totalDegree_eq_one hA1_deg),
      (toFF4_ne_zero_iff _).mpr hUA_ne] at h
    linear_combination h
  have hA0_dvd_E : A0 ∣ centreE P := by
    rcases (prime_of_totalDegree_eq_one hA0_deg).dvd_or_dvd ⟨UA, by rw [heq]; ring⟩ with hE' | hA1_2
    · exact hE'
    · exact absurd (associated_of_dvd_deg1 hA0_deg hA1_deg
        ((prime_of_totalDegree_eq_one hA0_deg).dvd_of_dvd_pow hA1_2)) (not_associated_shift_fin3 hA)
  obtain ⟨e, he, hE_eq⟩ := associated_iff_exists_C_mul.mp
    (associated_of_dvd_deg1 hA0_deg (totalDegree_centreE_eq_one hQ hα) hA0_dvd_E)
  rw [hE_eq] at heq
  have hUA_eq : UA = C e * A1 ^ 2 := by
    have h1 : UA * A0 = (C e * A1 ^ 2) * A0 := by linear_combination -heq
    exact mul_right_cancel₀ (ne_zero_of_totalDegree_eq_one hA0_deg) h1
  have hUA_deg0 : UA.degreeOf 0 = 0 := by
    rw [hUA_eq]
    have hA1_0 : A1.degreeOf 0 = 0 :=
      degreeOf_rename_eq_zero_of_notMem_range Fin.succ _ (fun r ↦ Fin.succ_ne_zero r)
    have h1 := degreeOf_mul_le 0 (C e) (A1 ^ 2)
    have h2 := degreeOf_mul_le 0 A1 A1
    rw [hA1_0] at h2
    rw [sq] at h1 ⊢
    rw [degreeOf_C] at h1; omega
  have hbot := eq_C_mul_bot4V_of_numN'_deg0_zero hQ hΔ hα
    ((totalDegree_rename_le _ _).trans (le_of_eq hA)) hUA_deg0
  have hUA_bot : UA = -C ((rename upMidToFin5 A).coeff (Finsupp.single 4 1)) * (A1 * B1) := by
    change numN' P (rename upMidToFin5 A) = _
    conv_lhs => rw [hbot]
    rw [numN'_C_mul_arg, numN'_bot4V hQ, centreDelta1, hdisc, map_mul]
    change C _ * -(A1 * B1) = _; ring
  rw [hUA_eq] at hUA_bot
  have h1 : (C e * A1) * A1 = (-C ((rename upMidToFin5 A).coeff (Finsupp.single 4 1)) * B1) * A1 := by
    linear_combination hUA_bot
  have h2 := mul_right_cancel₀ (ne_zero_of_totalDegree_eq_one hA1_deg) h1
  have hcoef_ne : (rename upMidToFin5 A).coeff (Finsupp.single 4 1) ≠ 0 := by
    intro h0; rw [h0, map_zero, neg_zero, zero_mul] at h2
    exact mul_ne_zero (by simp [he]) (ne_zero_of_totalDegree_eq_one hA1_deg) h2
  apply hAB
  rw [← associated_rename_iff_of_injective (Fin.succ_injective 3)]
  refine associated_iff_exists_C_mul.mpr ⟨-(e * ((rename upMidToFin5 A).coeff (Finsupp.single 4 1))⁻¹),
    neg_ne_zero.mpr (mul_ne_zero he (inv_ne_zero hcoef_ne)), ?_⟩
  have h3 := congrArg (C (-((rename upMidToFin5 A).coeff (Finsupp.single 4 1))⁻¹) * ·) h2.symm
  have hinv : C (-((rename upMidToFin5 A).coeff (Finsupp.single 4 1))⁻¹) *
      (-C ((rename upMidToFin5 A).coeff (Finsupp.single 4 1))) = (1 : R4 K) := by
    rw [mul_neg, ← map_mul, neg_mul, inv_mul_cancel₀ hcoef_ne, map_neg, map_one, neg_neg]
  have h4 : B1 = C (-((rename upMidToFin5 A).coeff (Finsupp.single 4 1))⁻¹) * (C e * A1) := by
    linear_combination h3 - B1 * hinv
  change B1 = C _ * A1
  rw [h4, ← mul_assoc, ← map_mul, neg_mul, mul_comm _ e]

/-- Extracting equation (12) (`B^σ = a D`, `E = -a A`) from `s(A / B^σ) = A / B^σ`. -/
private theorem cross_ratio_eq12 {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hα : layerAlpha P = 1)
    {A B : MvPolynomial (Fin 3) K}
    (hA : A.totalDegree = 1) (hB : B.totalDegree = 1)
    (hdisc : layerDisc P = A * B)
    (hAB1 : ¬ Associated (rename Fin.castSucc A) (rename Fin.succ B))
    (hinv : let hΔ : layerDisc P ≠ 0 :=
        (by rw [hdisc]; exact mul_ne_zero (ne_zero_of_totalDegree_eq_one hA) (ne_zero_of_totalDegree_eq_one hB))
      layerShift hΔ (toFF4 (rename Fin.castSucc A) / toFF4 (rename Fin.succ B)) =
        toFF4 (rename Fin.castSucc A) / toFF4 (rename Fin.succ B)) :
    ∃ a : K, a ≠ 0 ∧ rename Fin.succ B = C a * centreD P ∧
      centreE P = C (-a) * rename Fin.castSucc A := by
  have hα0 : layerAlpha P ≠ 0 := by rw [hα]; exact one_ne_zero
  have hΔ : layerDisc P ≠ 0 := by
    rw [hdisc]; exact mul_ne_zero (ne_zero_of_totalDegree_eq_one hA) (ne_zero_of_totalDegree_eq_one hB)
  let A0 : R4 K := rename Fin.castSucc A
  let A1 : R4 K := rename Fin.succ A
  let B1 : R4 K := rename Fin.succ B
  let UB : R4 K := numN' P (rename upMidToFin5 B)
  have hA0_deg : A0.totalDegree = 1 := by rw [totalDegree_rename_of_injective (Fin.castSucc_injective 3), hA]
  have hA1_deg : A1.totalDegree = 1 := by rw [totalDegree_rename_of_injective (Fin.succ_injective 3), hA]
  have hB1_deg : B1.totalDegree = 1 := by rw [totalDegree_rename_of_injective (Fin.succ_injective 3), hB]
  have hE_ne : toFF4 (centreE P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreE_ne_zero hΔ)
  have hUB_ne : UB ≠ 0 := fun h0 ↦ ne_zero_of_totalDegree_eq_one hB
    ((rename_eq_zero_iff_of_injective _ upMidToFin5_injective).mp
      (numN'_eq_zero_imp_zero_of_alpha_ne_zero hΔ hα0 ((totalDegree_rename_le _ _).trans (le_of_eq hB)) h0))
  dsimp only at hinv
  rw [map_div₀, layerShift_rename_castSucc hΔ A, layerShift_rename_succ hΔ (le_of_eq hB)] at hinv
  have heq : centreE P * (A1 * B1) = UB * A0 := by
    apply toFF4_injective; simp only [map_mul]
    change toFF4 A1 / (toFF4 UB / toFF4 (centreE P)) = toFF4 A0 / toFF4 B1 at hinv
    field_simp [hE_ne, (toFF4_ne_zero_iff _).mpr (ne_zero_of_totalDegree_eq_one hB1_deg),
      (toFF4_ne_zero_iff _).mpr hUB_ne] at hinv
    linear_combination hinv
  have hA0_dvd_E : A0 ∣ centreE P := by
    rcases (prime_of_totalDegree_eq_one hA0_deg).dvd_or_dvd ⟨UB, by rw [heq]; ring⟩ with hE' | hA1B1
    · exact hE'
    · rcases (prime_of_totalDegree_eq_one hA0_deg).dvd_or_dvd hA1B1 with h1 | h2
      · exact absurd (associated_of_dvd_deg1 hA0_deg hA1_deg h1) (not_associated_shift_fin3 hA)
      · exact absurd (associated_of_dvd_deg1 hA0_deg hB1_deg h2) hAB1
  obtain ⟨e, he, hE_eq⟩ := associated_iff_exists_C_mul.mp
    (associated_of_dvd_deg1 hA0_deg (totalDegree_centreE_eq_one hQ hα) hA0_dvd_E)
  rw [hE_eq] at heq
  have hUB_eq : UB = numN' P (C (-e) * layerGrad P bot4V) := by
    have h1 : UB * A0 = (C e * (A1 * B1)) * A0 := by linear_combination -heq
    have h2 := mul_right_cancel₀ (ne_zero_of_totalDegree_eq_one hA0_deg) h1
    rw [h2, numN'_C_mul_arg, numN'_bot4V hQ, centreDelta1, hdisc, map_mul]; simp [map_neg, A1, B1]
  have hG_eq : rename upMidToFin5 B = C (-e) * layerGrad P bot4V :=
    numN'_inj hΔ hα0 ((totalDegree_rename_le _ _).trans (le_of_eq hB))
      ((totalDegree_C_mul_le _ _).trans (totalDegree_layerGrad_le hQ _)) hUB_eq
  have hB1_D : B1 = C (-e) * centreD P := by
    have h := congrArg (eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K)) hG_eq
    have hL_ev : eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K) (rename upMidToFin5 B) = B1 := by
      dsimp only [B1]
      rw [eval₂_rename, rename_eq_eval₂]
      congr 1; funext r; fin_cases r <;> rfl
    have hR_ev : eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K) (layerGrad P bot4V) = centreD P := by
      rw [layerGrad_bot4V hQ, centreD, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_rename, rename_eq_eval₂]
      congr 2; funext r; fin_cases r <;> rfl
    rw [hL_ev, eval₂_mul, eval₂_C, hR_ev] at h
    exact h
  exact ⟨-e, neg_ne_zero.mpr he, hB1_D, by simpa using hE_eq⟩

/-- Core elimination of `L/M^σ`-invariant mixed types when `M^σ = a D` and `E = -a L`. -/
private theorem false_of_four_distinct_mixed {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P))
    (hα : layerAlpha P = 1)
    {L M : MvPolynomial (Fin 3) K}
    (hL : L.totalDegree = 1) (hM : M.totalDegree = 1)
    (hLM : ¬ Associated L M)
    (hdisc : layerDisc P = L * M)
    (hLM1 : ¬ Associated (rename Fin.castSucc L) (rename Fin.succ M))
    (hML1 : ¬ Associated (rename Fin.castSucc M) (rename Fin.succ L))
    (typ : Fin 4 → FourType) (cN : Fin 4 → K)
    (hcN : ∀ i, cN i ≠ 0)
    (htyp : ∀ i, numN P (layerGrad P (single4V i)) =
      C (cN i) * fourProd (rename Fin.castSucc L) (rename Fin.castSucc M)
        (rename Fin.succ L) (rename Fin.succ M) (typ i))
    {a : K} (ha : a ≠ 0)
    (hM1_D : rename Fin.succ M = C a * centreD P)
    (hclass : (∀ k, typ k = .LM ∨ typ k = .MMs) ∧ (∃ i, typ i = .LM) ∧ (∃ j, typ j = .MMs) ∨
              (∀ k, typ k = .LLs ∨ typ k = .LsMs) ∧ (∃ i, typ i = .LLs) ∧ (∃ j, typ j = .LsMs)) :
    False := by
  have : Infinite K := infinite_of_charZero
  let L0 : R4 K := rename Fin.castSucc L
  let M0 : R4 K := rename Fin.castSucc M
  let L1 : R4 K := rename Fin.succ L
  let M1 : R4 K := rename Fin.succ M
  have hα0 : layerAlpha P ≠ 0 := by rw [hα]; exact one_ne_zero
  have hL0_deg : L0.totalDegree = 1 := by rw [totalDegree_rename_of_injective (Fin.castSucc_injective 3), hL]
  have hM0_deg : M0.totalDegree = 1 := by rw [totalDegree_rename_of_injective (Fin.castSucc_injective 3), hM]
  have hL1_deg : L1.totalDegree = 1 := by rw [totalDegree_rename_of_injective (Fin.succ_injective 3), hL]
  have hM1_deg : M1.totalDegree = 1 := by rw [totalDegree_rename_of_injective (Fin.succ_injective 3), hM]
  have hL1M1_na : ¬ Associated L1 M1 :=
    fun h ↦ hLM ((associated_rename_iff_of_injective (Fin.succ_injective 3)).mp h)
  have hΔ : layerDisc P ≠ 0 := by
    rw [hdisc]; exact mul_ne_zero (ne_zero_of_totalDegree_eq_one hL) (ne_zero_of_totalDegree_eq_one hM)
  have hΔ0_LM : centreDelta0 P = L0 * M0 := by simp [centreDelta0, hdisc, L0, M0]
  have hΔ1_LM : centreDelta1 P = L1 * M1 := by simp [centreDelta1, hdisc, L1, M1]
  rcases hclass with ⟨_, ⟨i, hi⟩, ⟨j, hj⟩⟩ | ⟨hcls2, ⟨i0, hi0⟩, _⟩
  · -- Class 1: `{LM, MMs}` is impossible.
    have hij : i ≠ j := fun h ↦ by subst h; rw [hi] at hj; cases hj
    have hNi : numN P (layerGrad P (single4V i)) =
        numN P (C (-cN i) * layerGrad P top4V) := by
      rw [htyp i, hi, fourProd, ← hΔ0_LM, numN_C_mul_arg, numN_top4V hQ]; simp [map_neg]
    have hGi : layerGrad P (single4V i) = C (-cN i) * layerGrad P top4V :=
      numN_inj hΔ hα0 (totalDegree_layerGrad_le hQ _)
        ((totalDegree_C_mul_le _ _).trans (totalDegree_layerGrad_le hQ _)) hNi
    have hfj := numN_first_jet hQ hc hΔ (single4V i) j (by simp [single4V, bot4V, Ne.symm hij])
    rw [hGi, numN'_C_mul_arg, numN'_top4V hQ, htyp j, hj, fourProd, hΔ1_LM] at hfj
    have h1 : (C (-cN i * cN j) * (centreE P ^ 2 * M0)) * M1 =
        (-(L1 * numN P (layerGrad P (insert4V j (single4V i))))) * M1 := by
      simp only [map_mul, map_neg] at hfj ⊢; linear_combination hfj
    have h2 := mul_right_cancel₀ (ne_zero_of_totalDegree_eq_one hM1_deg) h1
    have hL1_dvd : L1 ∣ centreE P ^ 2 * M0 := by
      have h3 : L1 ∣ C (-cN i * cN j) * (centreE P ^ 2 * M0) :=
        ⟨-numN P (layerGrad P (insert4V j (single4V i))), by linear_combination h2⟩
      have hd : C (-cN i * cN j)⁻¹ * (C (-cN i * cN j) * (centreE P ^ 2 * M0)) =
          centreE P ^ 2 * M0 := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (mul_ne_zero (neg_ne_zero.mpr (hcN i)) (hcN j)),
          map_one, one_mul]
      rw [← hd]; exact dvd_mul_of_dvd_right h3 _
    rcases (prime_of_totalDegree_eq_one hL1_deg).dvd_or_dvd hL1_dvd with hE2 | hM0'
    · have hL1E := (prime_of_totalDegree_eq_one hL1_deg).dvd_of_dvd_pow hE2
      have hEA := associated_of_dvd_deg1 hL1_deg (totalDegree_centreE_eq_one hQ hα) hL1E
      exact not_dvd_of_degreeOf_eq_zero (by rw [degreeOf_0_centreE hα]; decide)
        (ne_zero_of_totalDegree_eq_one hL1_deg)
        (degreeOf_rename_eq_zero_of_notMem_range Fin.succ _ (fun k ↦ Fin.succ_ne_zero k)) hEA.symm.dvd
    · exact hML1 (associated_of_dvd_deg1 hL1_deg hM0_deg hM0').symm
  · -- Class 2: `{LLs, LsMs}` has at most one `LLs` index, contradicting `β₁ = 0`.
    have hβ1_0 : (layerBeta P).coeff (Finsupp.single 0 1) = 0 := by
      have hc0 := congrArg (fun p : R4 K ↦ p.coeff (Finsupp.single 0 1)) hM1_D
      rw [coeff_rename_single_of_notMem_range Fin.succ _ (fun k ↦ Fin.succ_ne_zero k), coeff_C_mul] at hc0
      have hD0 : (centreD P).coeff (Finsupp.single 0 1) = (layerBeta P).coeff (Finsupp.single 0 1) := by
        rw [centreD, hα, map_one, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X]
        have h30 : Finsupp.single (3 : Fin 4) (1 : ℕ) ≠ Finsupp.single 0 1 := by
          intro h; have := congrArg (fun g : Fin 4 →₀ ℕ ↦ g 3) h; simp at this
        rw [ite_eq_right h30, zero_add, show (0 : Fin 4) = Fin.castSucc (0 : Fin 3) from rfl,
          coeff_rename_single_of_injective (Fin.castSucc_injective 3)]
      rw [hD0] at hc0
      exact (mul_eq_zero.mp hc0.symm).resolve_left ha
    have hp_LsMs (k : Fin 4) (hk : typ k = .LsMs) : pCoeff P k = 0 := by
      have hNk : numN P (layerGrad P (single4V k)) =
          numN P (C (cN k * a) * rename upMidToFin5 L) := by
        rw [htyp k, hk, fourProd, hM1_D, numN_C_mul_arg, numN_rename_upMidToFin5]
        simp only [map_mul]; ring
      have hGk : layerGrad P (single4V k) = C (cN k * a) * rename upMidToFin5 L :=
        numN_inj hΔ hα0 (totalDegree_layerGrad_le hQ _)
          ((totalDegree_C_mul_le _ _).trans ((totalDegree_rename_le _ _).trans (le_of_eq hL))) hNk
      rw [← coeff_0_layerGrad_single4V hQ k, hGk, coeff_C_mul,
        coeff_rename_single_of_notMem_range upMidToFin5 L (fun r ↦ by fin_cases r <;> decide),
        mul_zero]
    have hLLs_form (k : Fin 4) (hk : typ k = .LLs) :
        pCoeff P k ≠ 0 ∧ ∃ u : K,
          layerGrad P (single4V k) = C u * rename midToFin5 L + C (pCoeff P k) * layerGrad P top4V := by
      obtain ⟨Ak, hAk_deg, hform⟩ := numN_canonical_form hQ hα (totalDegree_layerGrad_le hQ (single4V k))
      rw [coeff_0_layerGrad_single4V hQ k, hΔ0_LM, htyp k, hk, fourProd] at hform
      have hL0_dvd : L0 ∣ centreD P * Ak :=
        ⟨C (cN k) * L1 + C (pCoeff P k) * M0, by linear_combination -hform⟩
      have hL0_nd_D : ¬ L0 ∣ centreD P := by
        intro hd
        have ha' := associated_of_dvd_deg1 hL0_deg (totalDegree_centreD_eq_one hQ hα) hd
        exact not_dvd_of_degreeOf_eq_zero (by rw [degreeOf_3_centreD hα]; decide)
          (ne_zero_of_totalDegree_eq_one hL0_deg)
          (degreeOf_rename_eq_zero_of_notMem_range Fin.castSucc _ (fun r ↦ Fin.ne_of_lt r.is_lt)) ha'.symm.dvd
      have hL0_dvd_Ak : L0 ∣ Ak :=
        (prime_of_totalDegree_eq_one hL0_deg).dvd_or_dvd hL0_dvd |>.resolve_left hL0_nd_D
      obtain ⟨u, hu⟩ := eq_C_mul_of_dvd_of_deg_le (ne_zero_of_totalDegree_eq_one hL0_deg)
        hL0_dvd_Ak (by rw [hL0_deg]; exact hAk_deg)
      have hmk_ne : pCoeff P k ≠ 0 := by
        intro hm0
        rw [hu, hm0, map_zero, zero_mul, sub_zero] at hform
        have h1 : (C (cN k) * L1) * L0 = (C u * centreD P) * L0 := by linear_combination hform
        have h2 := mul_right_cancel₀ (ne_zero_of_totalDegree_eq_one hL0_deg) h1
        have h3 : C (cN k * a) * L1 = C u * M1 := by
          change C (cN k * a) * L1 = C u * rename Fin.succ M
          rw [hM1_D, map_mul]; linear_combination C a * h2
        have hu_ne : u ≠ 0 := by
          intro h0; rw [h0, map_zero, zero_mul] at h3
          exact mul_ne_zero (by simp [hcN k, ha]) (ne_zero_of_totalDegree_eq_one hL1_deg) h3
        exact hL1M1_na (associated_iff_exists_C_mul.mpr ⟨cN k * a * u⁻¹,
          mul_ne_zero (mul_ne_zero (hcN k) ha) (inv_ne_zero hu_ne), by
            have h4 := congrArg (C u⁻¹ * ·) h3.symm
            simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hu_ne, map_one, one_mul] at h4
            rw [h4]; congr 1; congr 1; ring⟩)
      have hGk_N : numN P (layerGrad P (single4V k)) =
          numN P (C u * rename midToFin5 L + C (pCoeff P k) * layerGrad P top4V) := by
        rw [htyp k, hk, fourProd, hform, hu, numN_add, numN_C_mul_arg, numN_C_mul_arg,
          numN_rename_midToFin5, numN_top4V hQ, hΔ0_LM]
        ring
      have hGk_deg : (C u * rename midToFin5 L + C (pCoeff P k) * layerGrad P top4V).totalDegree ≤ 1 :=
        (totalDegree_add _ _).trans (max_le
          ((totalDegree_C_mul_le _ _).trans ((totalDegree_rename_le _ _).trans (le_of_eq hL)))
          ((totalDegree_C_mul_le _ _).trans (totalDegree_layerGrad_le hQ _)))
      exact ⟨hmk_ne, u, numN_inj hΔ hα0 (totalDegree_layerGrad_le hQ _) hGk_deg hGk_N⟩
    have huniq_LLs (k : Fin 4) (hk : typ k = .LLs) : k = i0 := by
      by_contra hne
      obtain ⟨hm0, u0, hGi0⟩ := hLLs_form i0 hi0
      have hfj := numN_first_jet hQ hc hΔ (single4V i0) k (by simp [single4V, bot4V, hne])
      rw [hGi0, numN'_add, numN'_C_mul_arg, numN'_C_mul_arg, numN'_rename_midToFin5,
        numN'_top4V hQ, htyp k, hk, fourProd, hΔ1_LM] at hfj
      have h1 : (C (cN k) * centreE P * (C u0 * L1 + C (pCoeff P i0) * centreE P) * L0) * L1 =
          (-(M1 * numN P (layerGrad P (insert4V k (single4V i0))))) * L1 := by
        linear_combination hfj
      have h2 := mul_right_cancel₀ (ne_zero_of_totalDegree_eq_one hL1_deg) h1
      have hM1_dvd : M1 ∣ centreE P * (C u0 * L1 + C (pCoeff P i0) * centreE P) * L0 := by
        have h3 : M1 ∣ C (cN k) * centreE P * (C u0 * L1 + C (pCoeff P i0) * centreE P) * L0 :=
          ⟨-numN P (layerGrad P (insert4V k (single4V i0))), by linear_combination h2⟩
        have hmul : C (cN k)⁻¹ * (C (cN k) * centreE P * (C u0 * L1 + C (pCoeff P i0) * centreE P) * L0) =
            centreE P * (C u0 * L1 + C (pCoeff P i0) * centreE P) * L0 := by
          simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ (hcN k), map_one, one_mul]
        rw [← hmul]; exact dvd_mul_of_dvd_right h3 _
      have hM1_nd_E : ¬ M1 ∣ centreE P := by
        intro hd
        have ha' := associated_of_dvd_deg1 hM1_deg (totalDegree_centreE_eq_one hQ hα) hd
        exact not_dvd_of_degreeOf_eq_zero (by rw [degreeOf_0_centreE hα]; decide)
          (ne_zero_of_totalDegree_eq_one hM1_deg)
          (degreeOf_rename_eq_zero_of_notMem_range Fin.succ _ (fun r ↦ Fin.succ_ne_zero r)) ha'.symm.dvd
      have hM1_nd_L0 : ¬ M1 ∣ L0 := fun hd ↦ hLM1 (associated_of_dvd_deg1 hM1_deg hL0_deg hd).symm
      have hM1_dvd_lin : M1 ∣ C u0 * L1 + C (pCoeff P i0) * centreE P := by
        rcases (prime_of_totalDegree_eq_one hM1_deg).dvd_or_dvd hM1_dvd with h1' | hL0'
        · rcases (prime_of_totalDegree_eq_one hM1_deg).dvd_or_dvd h1' with hE' | hlin
          · exact absurd hE' hM1_nd_E
          · exact hlin
        · exact absurd hL0' hM1_nd_L0
      have hlin_deg : (C u0 * L1 + C (pCoeff P i0) * centreE P).totalDegree ≤ 1 :=
        (totalDegree_add _ _).trans (max_le
          ((totalDegree_C_mul_le _ _).trans (le_of_eq hL1_deg))
          ((totalDegree_C_mul_le _ _).trans (totalDegree_centreE_le hQ)))
      obtain ⟨w, hw⟩ := eq_C_mul_of_dvd_of_deg_le (ne_zero_of_totalDegree_eq_one hM1_deg)
        hM1_dvd_lin (by rw [hM1_deg]; exact hlin_deg)
      have hc0 := congrArg (fun p : R4 K ↦ p.coeff (Finsupp.single 0 1)) hw
      have hE0 : (centreE P).coeff (Finsupp.single 0 1) = 1 := by
        rw [centreE, hα, map_one, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X,
          coeff_rename_single_of_notMem_range Fin.succ _ (fun r ↦ Fin.succ_ne_zero r)]
        simp
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_C_mul, coeff_C_mul,
        coeff_rename_single_of_notMem_range Fin.succ _ (fun r ↦ Fin.succ_ne_zero r),
        coeff_rename_single_of_notMem_range Fin.succ _ (fun r ↦ Fin.succ_ne_zero r),
        hE0] at hc0
      simp [hm0] at hc0
    have hsum := sum_pCoeff_eq_beta1 hQ
    rw [hβ1_0, Finset.sum_eq_single i0] at hsum
    · exact (hLLs_form i0 hi0).1 hsum
    · intro k _ hki
      rcases hcls2 k with hk1 | hk2
      · exact absurd (huniq_LLs k hk1) hki
      · exact hp_LsMs k hk2
    · intro hnot; exact absurd (Finset.mem_univ i0) hnot

/-- §4: Four pairwise non-associate factors `L, M, L^σ, M^σ` are impossible. -/
private theorem false_of_four_distinct_factors {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P))
    (hcRev : Consistent5 (polyFn (complementPoly P)))
    (hα : layerAlpha P = 1)
    {L M : MvPolynomial (Fin 3) K}
    (hL : L.totalDegree = 1) (hM : M.totalDegree = 1)
    (hLM : ¬ Associated L M)
    (hdisc : layerDisc P = L * M)
    (hLM1 : ¬ Associated (rename Fin.castSucc L) (rename Fin.succ M))
    (hML1 : ¬ Associated (rename Fin.castSucc M) (rename Fin.succ L)) : False := by
  have : Infinite K := infinite_of_charZero
  let L0 : R4 K := rename Fin.castSucc L
  let M0 : R4 K := rename Fin.castSucc M
  let L1 : R4 K := rename Fin.succ L
  let M1 : R4 K := rename Fin.succ M
  have hα0 : layerAlpha P ≠ 0 := by rw [hα]; exact one_ne_zero
  have hL0_deg : L0.totalDegree = 1 := by rw [totalDegree_rename_of_injective (Fin.castSucc_injective 3), hL]
  have hM0_deg : M0.totalDegree = 1 := by rw [totalDegree_rename_of_injective (Fin.castSucc_injective 3), hM]
  have hL1_deg : L1.totalDegree = 1 := by rw [totalDegree_rename_of_injective (Fin.succ_injective 3), hL]
  have hM1_deg : M1.totalDegree = 1 := by rw [totalDegree_rename_of_injective (Fin.succ_injective 3), hM]
  have hL0_ne : L0 ≠ 0 := ne_zero_of_totalDegree_eq_one hL0_deg
  have hM0_ne : M0 ≠ 0 := ne_zero_of_totalDegree_eq_one hM0_deg
  have hL1_ne : L1 ≠ 0 := ne_zero_of_totalDegree_eq_one hL1_deg
  have hM1_ne : M1 ≠ 0 := ne_zero_of_totalDegree_eq_one hM1_deg
  have hL0M0_na : ¬ Associated L0 M0 :=
    fun h ↦ hLM ((associated_rename_iff_of_injective (Fin.castSucc_injective 3)).mp h)
  have hL1M1_na : ¬ Associated L1 M1 :=
    fun h ↦ hLM ((associated_rename_iff_of_injective (Fin.succ_injective 3)).mp h)
  have hL0L1_na : ¬ Associated L0 L1 := not_associated_shift_fin3 hL
  have hM0M1_na : ¬ Associated M0 M1 := not_associated_shift_fin3 hM
  have hΔ : layerDisc P ≠ 0 := by
    rw [hdisc]; exact mul_ne_zero (ne_zero_of_totalDegree_eq_one hL) (ne_zero_of_totalDegree_eq_one hM)
  have hΔ0_LM : centreDelta0 P = L0 * M0 := by simp [centreDelta0, hdisc, L0, M0]
  have hΔ1_LM : centreDelta1 P = L1 * M1 := by simp [centreDelta1, hdisc, L1, M1]
  have hex_typ (i : Fin 4) : ∃ (t : FourType) (c : K), c ≠ 0 ∧
      numN P (layerGrad P (single4V i)) = C c * fourProd L0 M0 L1 M1 t := by
    have hcomp := numN_complementary hQ hc hΔ i
    rw [hΔ0_LM, hΔ1_LM] at hcomp
    obtain ⟨c, hc0, hcases⟩ := dvd_mul_four_deg1 hL0_deg hM0_deg hL1_deg hM1_deg
      (totalDegree_numN_le hQ (totalDegree_layerGrad_le hQ _))
      (totalDegree_numN'_le hQ (totalDegree_layerGrad_le hQ _))
      (by linear_combination hcomp)
    rcases hcases with h | h | h | h | h | h
    · exact ⟨.LM, c, hc0, h⟩
    · exact ⟨.LLs, c, hc0, h⟩
    · exact ⟨.LMs, c, hc0, h⟩
    · exact ⟨.MLs, c, hc0, h⟩
    · exact ⟨.MMs, c, hc0, h⟩
    · exact ⟨.LsMs, c, hc0, h⟩
  choose typ cN hcN htyp using hex_typ
  by_cases hall : ∀ i j : Fin 4, typ i = typ j
  · refine false_of_constant_singleton_ratios hQ hc hcRev hα hL hM hLM hdisc
      (layerGrad P (single4V 0)) (totalDegree_layerGrad_le hQ _)
      (fun i ↦ cN i * (cN 0)⁻¹) (fun i ↦ mul_ne_zero (hcN i) (inv_ne_zero (hcN 0))) (fun i ↦ ?_)
    apply numN_inj hΔ hα0 (totalDegree_layerGrad_le hQ _)
      ((totalDegree_C_mul_le _ _).trans (totalDegree_layerGrad_le hQ _))
    rw [numN_C_mul_arg, htyp i, htyp 0, hall i 0]
    simp only [← mul_assoc, ← map_mul]
    rw [mul_assoc (cN i), inv_mul_cancel₀ (hcN 0), mul_one]
  have hE_ne : toFF4 (centreE P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreE_ne_zero hΔ)
  let UL : R4 K := numN' P (rename upMidToFin5 L)
  let UM : R4 K := numN' P (rename upMidToFin5 M)
  have hUL_ne : UL ≠ 0 := fun h0 ↦ ne_zero_of_totalDegree_eq_one hL
    ((rename_eq_zero_iff_of_injective _ upMidToFin5_injective).mp
      (numN'_eq_zero_imp_zero_of_alpha_ne_zero hΔ hα0 ((totalDegree_rename_le _ _).trans (le_of_eq hL)) h0))
  have hUM_ne : UM ≠ 0 := fun h0 ↦ ne_zero_of_totalDegree_eq_one hM
    ((rename_eq_zero_iff_of_injective _ upMidToFin5_injective).mp
      (numN'_eq_zero_imp_zero_of_alpha_ne_zero hΔ hα0 ((totalDegree_rename_le _ _).trans (le_of_eq hM)) h0))
  have hs_L0 : layerShift hΔ (toFF4 L0) = toFF4 L1 := layerShift_rename_castSucc hΔ L
  have hs_M0 : layerShift hΔ (toFF4 M0) = toFF4 M1 := layerShift_rename_castSucc hΔ M
  have hs_L1 : layerShift hΔ (toFF4 L1) = toFF4 UL / toFF4 (centreE P) :=
    layerShift_rename_succ hΔ (le_of_eq hL)
  have hs_M1 : layerShift hΔ (toFF4 M1) = toFF4 UM / toFF4 (centreE P) :=
    layerShift_rename_succ hΔ (le_of_eq hM)
  have hinv_pair (i j : Fin 4) :
      layerShift hΔ (toFF4 (fourProd L0 M0 L1 M1 (typ i)) / toFF4 (fourProd L0 M0 L1 M1 (typ j))) =
        toFF4 (fourProd L0 M0 L1 M1 (typ i)) / toFF4 (fourProd L0 M0 L1 M1 (typ j)) := by
    have hs := layerShift_singleton_ratio hQ hc hΔ i j
    rw [htyp i, htyp j, map_mul, map_mul] at hs
    have hci : constFF4 (cN i) ≠ 0 := by
      change toFF4 (C (cN i)) ≠ 0; exact (toFF4_ne_zero_iff _).mpr (by simp [hcN i])
    have hcj : constFF4 (cN j) ≠ 0 := by
      change toFF4 (C (cN j)) ≠ 0; exact (toFF4_ne_zero_iff _).mpr (by simp [hcN j])
    have hrew : toFF4 (C (cN i)) * toFF4 (fourProd L0 M0 L1 M1 (typ i)) /
        (toFF4 (C (cN j)) * toFF4 (fourProd L0 M0 L1 M1 (typ j))) =
        (constFF4 (cN i) / constFF4 (cN j)) *
          (toFF4 (fourProd L0 M0 L1 M1 (typ i)) / toFF4 (fourProd L0 M0 L1 M1 (typ j))) := by
      change constFF4 (cN i) * _ / (constFF4 (cN j) * _) = _; ring
    rw [hrew, map_mul, map_div₀, layerShift_const, layerShift_const] at hs
    exact mul_left_cancel₀ (div_ne_zero hci hcj) hs
  have hno_L0M0 : layerShift hΔ (toFF4 L0 / toFF4 M0) ≠ toFF4 L0 / toFF4 M0 := by
    intro h
    rw [map_div₀, hs_L0, hs_M0] at h
    have heq : L1 * M0 = M1 * L0 := by
      apply toFF4_injective; simp only [map_mul]
      field_simp [(toFF4_ne_zero_iff _).mpr hM0_ne, (toFF4_ne_zero_iff _).mpr hM1_ne] at h
      linear_combination h
    rcases (prime_of_totalDegree_eq_one hL1_deg).dvd_or_dvd ⟨M0, by rw [← heq]⟩ with h1 | h2
    · exact hL1M1_na (associated_of_dvd_deg1 hL1_deg hM1_deg h1)
    · exact hL0L1_na (associated_of_dvd_deg1 hL1_deg hL0_deg h2).symm
  have hno_L1M1 : layerShift hΔ (toFF4 L1 / toFF4 M1) ≠ toFF4 L1 / toFF4 M1 := by
    intro h
    apply hno_L0M0
    apply (layerShift hΔ).injective
    rw [map_div₀, hs_L0, hs_M0]
    exact h
  have hno_L0L1 : layerShift hΔ (toFF4 L0 / toFF4 L1) ≠ toFF4 L0 / toFF4 L1 :=
    no_self_shift_invariant hQ hα hL hM hLM hdisc
  have hno_M0M1 : layerShift hΔ (toFF4 M0 / toFF4 M1) ≠ toFF4 M0 / toFF4 M1 :=
    no_self_shift_invariant hQ hα hM hL (fun h ↦ hLM h.symm) (by rw [hdisc, mul_comm])
  have hno_Delta :
      layerShift hΔ (toFF4 (L0 * M0) / toFF4 (L1 * M1)) ≠ toFF4 (L0 * M0) / toFF4 (L1 * M1) := by
    intro h
    simp only [map_div₀, map_mul, hs_L0, hs_M0, hs_L1, hs_M1] at h
    have heq : centreE P ^ 2 * (L1 * M1) ^ 2 = UL * UM * (L0 * M0) := by
      apply toFF4_injective; simp only [map_mul, map_pow]
      field_simp [hE_ne, (toFF4_ne_zero_iff _).mpr hL1_ne, (toFF4_ne_zero_iff _).mpr hM1_ne,
        (toFF4_ne_zero_iff _).mpr hUL_ne, (toFF4_ne_zero_iff _).mpr hUM_ne] at h
      linear_combination h
    have hL0_dvd_E : L0 ∣ centreE P := by
      rcases (prime_of_totalDegree_eq_one hL0_deg).dvd_or_dvd ⟨UL * UM * M0, by rw [heq]; ring⟩ with hE2 | hLM2
      · exact (prime_of_totalDegree_eq_one hL0_deg).dvd_of_dvd_pow hE2
      · rcases (prime_of_totalDegree_eq_one hL0_deg).dvd_or_dvd
          ((prime_of_totalDegree_eq_one hL0_deg).dvd_of_dvd_pow hLM2) with h1 | h2
        · exact absurd (associated_of_dvd_deg1 hL0_deg hL1_deg h1) hL0L1_na
        · exact absurd (associated_of_dvd_deg1 hL0_deg hM1_deg h2) hLM1
    have hM0_dvd_E : M0 ∣ centreE P := by
      rcases (prime_of_totalDegree_eq_one hM0_deg).dvd_or_dvd ⟨UL * UM * L0, by rw [heq]; ring⟩ with hE2 | hLM2
      · exact (prime_of_totalDegree_eq_one hM0_deg).dvd_of_dvd_pow hE2
      · rcases (prime_of_totalDegree_eq_one hM0_deg).dvd_or_dvd
          ((prime_of_totalDegree_eq_one hM0_deg).dvd_of_dvd_pow hLM2) with h1 | h2
        · exact absurd (associated_of_dvd_deg1 hM0_deg hL1_deg h1) hML1
        · exact absurd (associated_of_dvd_deg1 hM0_deg hM1_deg h2) hM0M1_na
    exact hL0M0_na ((associated_of_dvd_deg1 hL0_deg (totalDegree_centreE_eq_one hQ hα) hL0_dvd_E).trans
      (associated_of_dvd_deg1 hM0_deg (totalDegree_centreE_eq_one hQ hα) hM0_dvd_E).symm)
  have hno_cross :
      layerShift hΔ (toFF4 (L0 * M1) / toFF4 (M0 * L1)) ≠ toFF4 (L0 * M1) / toFF4 (M0 * L1) := by
    intro h
    simp only [map_div₀, map_mul, hs_L0, hs_M0, hs_L1, hs_M1] at h
    have heq : UM * M0 * L1 ^ 2 = UL * L0 * M1 ^ 2 := by
      apply toFF4_injective; simp only [map_mul, map_pow]
      field_simp [hE_ne, (toFF4_ne_zero_iff _).mpr hM0_ne, (toFF4_ne_zero_iff _).mpr hL1_ne,
        (toFF4_ne_zero_iff _).mpr hM1_ne, (toFF4_ne_zero_iff _).mpr hUL_ne] at h
      linear_combination h
    have hL1_nd_L0 : ¬ L1 ∣ L0 := fun hd ↦ hL0L1_na (associated_of_dvd_deg1 hL1_deg hL0_deg hd).symm
    have hL1_nd_M1 : ¬ L1 ∣ M1 := fun hd ↦ hL1M1_na (associated_of_dvd_deg1 hL1_deg hM1_deg hd)
    have hL1_dvd_UL : L1 ∣ UL := by
      rcases (prime_of_totalDegree_eq_one hL1_deg).dvd_or_dvd ⟨UM * M0 * L1, by rw [← heq]; ring⟩ with h1 | hM1_2
      · rcases (prime_of_totalDegree_eq_one hL1_deg).dvd_or_dvd h1 with hUL' | hL0'
        · exact hUL'
        · exact absurd hL0' hL1_nd_L0
      · exact absurd ((prime_of_totalDegree_eq_one hL1_deg).dvd_of_dvd_pow hM1_2) hL1_nd_M1
    obtain ⟨qL, hqL⟩ := hL1_dvd_UL
    have hL1_dvd_qL : L1 ∣ qL := by
      have h1 : (UM * M0 * L1) * L1 = (qL * L0 * M1 ^ 2) * L1 := by rw [hqL] at heq; linear_combination heq
      have h2 := mul_right_cancel₀ hL1_ne h1
      rcases (prime_of_totalDegree_eq_one hL1_deg).dvd_or_dvd ⟨UM * M0, by rw [← h2]; ring⟩ with h3 | hM1_2
      · rcases (prime_of_totalDegree_eq_one hL1_deg).dvd_or_dvd h3 with hq' | hL0'
        · exact hq'
        · exact absurd hL0' hL1_nd_L0
      · exact absurd ((prime_of_totalDegree_eq_one hL1_deg).dvd_of_dvd_pow hM1_2) hL1_nd_M1
    obtain ⟨rL, hrL⟩ := hL1_dvd_qL
    have hL1_2_dvd : L1 ^ 2 ∣ UL := ⟨rL, by rw [hqL, hrL]; ring⟩
    have hL1_2_deg : (L1 ^ 2).totalDegree = 2 := by rw [sq, totalDegree_mul_eq hL1_ne hL1_ne, hL1_deg]
    obtain ⟨kL, hkL⟩ := eq_C_mul_of_dvd_of_deg_le (pow_ne_zero 2 hL1_ne) hL1_2_dvd
      (by rw [hL1_2_deg]; exact totalDegree_numN'_le hQ ((totalDegree_rename_le _ _).trans (le_of_eq hL)))
    have hkL_ne : kL ≠ 0 := fun h0 ↦ hUL_ne (by rw [hkL, h0, map_zero, zero_mul])
    rw [hkL] at heq
    have hcancel : UM * M0 = C kL * L0 * M1 ^ 2 := by
      have h1 : (UM * M0) * L1 ^ 2 = (C kL * L0 * M1 ^ 2) * L1 ^ 2 := by linear_combination heq
      exact mul_right_cancel₀ (pow_ne_zero 2 hL1_ne) h1
    have hM1_nd_M0 : ¬ M1 ∣ M0 := fun hd ↦ hM0M1_na (associated_of_dvd_deg1 hM1_deg hM0_deg hd).symm
    have hM1_dvd_UM : M1 ∣ UM :=
      (prime_of_totalDegree_eq_one hM1_deg).dvd_or_dvd ⟨C kL * L0 * M1, by rw [hcancel]; ring⟩
        |>.resolve_right hM1_nd_M0
    obtain ⟨qM, hqM⟩ := hM1_dvd_UM
    have hM1_dvd_qM : M1 ∣ qM := by
      have h1 : (qM * M0) * M1 = (C kL * L0 * M1) * M1 := by rw [hqM] at hcancel; linear_combination hcancel
      have h2 := mul_right_cancel₀ hM1_ne h1
      exact (prime_of_totalDegree_eq_one hM1_deg).dvd_or_dvd ⟨C kL * L0, by rw [h2]; ring⟩
        |>.resolve_right hM1_nd_M0
    obtain ⟨rM, hrM⟩ := hM1_dvd_qM
    have hM1_2_dvd : M1 ^ 2 ∣ UM := ⟨rM, by rw [hqM, hrM]; ring⟩
    have hM1_2_deg : (M1 ^ 2).totalDegree = 2 := by rw [sq, totalDegree_mul_eq hM1_ne hM1_ne, hM1_deg]
    obtain ⟨kM, hkM⟩ := eq_C_mul_of_dvd_of_deg_le (pow_ne_zero 2 hM1_ne) hM1_2_dvd
      (by rw [hM1_2_deg]; exact totalDegree_numN'_le hQ ((totalDegree_rename_le _ _).trans (le_of_eq hM)))
    have hkM_ne : kM ≠ 0 := fun h0 ↦ hUM_ne (by rw [hkM, h0, map_zero, zero_mul])
    rw [hkM] at hcancel
    have hLM_eq : C kM * M0 = C kL * L0 := by
      have h1 : (C kM * M0) * M1 ^ 2 = (C kL * L0) * M1 ^ 2 := by linear_combination hcancel
      exact mul_right_cancel₀ (pow_ne_zero 2 hM1_ne) h1
    apply hL0M0_na
    refine associated_iff_exists_C_mul.mpr ⟨kL * kM⁻¹, mul_ne_zero hkL_ne (inv_ne_zero hkM_ne), ?_⟩
    have h3 := congrArg (C kM⁻¹ * ·) hLM_eq
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hkM_ne, map_one, one_mul] at h3
    rw [h3, mul_comm kM⁻¹]
  have hno_per2 :
      layerShift hΔ (toFF4 (L0 * L1) / toFF4 (M0 * M1)) ≠ toFF4 (L0 * L1) / toFF4 (M0 * M1) := by
    intro h
    apply layerShift_sq_ratio_ne hQ hα hL hM hLM hdisc hLM1 hML1
    have hrew : toFF4 (L0 * L1) / toFF4 (M0 * M1) =
        (toFF4 L0 / toFF4 M0) * layerShift hΔ (toFF4 L0 / toFF4 M0) := by
      rw [map_div₀, hs_L0, hs_M0, map_mul, map_mul]; ring
    rw [hrew, map_mul] at h
    have hs_ne : layerShift hΔ (toFF4 L0 / toFF4 M0) ≠ 0 := by
      rw [map_div₀, hs_L0, hs_M0]
      exact div_ne_zero ((toFF4_ne_zero_iff _).mpr hL1_ne) ((toFF4_ne_zero_iff _).mpr hM1_ne)
    exact mul_left_cancel₀ hs_ne (by linear_combination h)
  have hinv_symm {x y : FF4 K} (h : layerShift hΔ (x / y) = x / y) :
      layerShift hΔ (y / x) = y / x := by
    rw [← inv_div x y, map_inv₀, h]
  have hpair_cases (i j : Fin 4) (hij : typ i ≠ typ j) :
      (layerShift hΔ (toFF4 L0 / toFF4 M1) = toFF4 L0 / toFF4 M1 ∧
        ((typ i = .LM ∧ typ j = .MMs) ∨ (typ i = .MMs ∧ typ j = .LM) ∨
         (typ i = .LLs ∧ typ j = .LsMs) ∨ (typ i = .LsMs ∧ typ j = .LLs))) ∨
      (layerShift hΔ (toFF4 M0 / toFF4 L1) = toFF4 M0 / toFF4 L1 ∧
        ((typ i = .LM ∧ typ j = .LLs) ∨ (typ i = .LLs ∧ typ j = .LM) ∨
         (typ i = .MMs ∧ typ j = .LsMs) ∨ (typ i = .LsMs ∧ typ j = .MMs))) := by
    have h := hinv_pair i j
    have hL0f : toFF4 L0 ≠ 0 := (toFF4_ne_zero_iff _).mpr hL0_ne
    have hM0f : toFF4 M0 ≠ 0 := (toFF4_ne_zero_iff _).mpr hM0_ne
    have hL1f : toFF4 L1 ≠ 0 := (toFF4_ne_zero_iff _).mpr hL1_ne
    have hM1f : toFF4 M1 ≠ 0 := (toFF4_ne_zero_iff _).mpr hM1_ne
    cases hti : typ i <;> cases htj : typ j
    all_goals try exact absurd (hti.trans htj.symm) hij
    all_goals simp only [hti, htj, fourProd, map_mul] at h
    · right; refine ⟨?_, Or.inl ⟨rfl, rfl⟩⟩; rwa [mul_div_mul_left _ _ hL0f] at h
    · exfalso; apply hno_M0M1; rwa [mul_div_mul_left _ _ hL0f] at h
    · exfalso; apply hno_L0L1
      rw [mul_comm (toFF4 L0) (toFF4 M0), mul_div_mul_left _ _ hM0f] at h; exact h
    · left; refine ⟨?_, Or.inl ⟨rfl, rfl⟩⟩
      rw [mul_comm (toFF4 L0) (toFF4 M0), mul_div_mul_left _ _ hM0f] at h; exact h
    · exfalso; apply hno_Delta; simpa [map_mul] using h
    · right; refine ⟨?_, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      rw [mul_div_mul_left _ _ hL0f] at h; exact hinv_symm h
    · exfalso; apply hno_L1M1; rwa [mul_div_mul_left _ _ hL0f] at h
    · exfalso; apply hno_L0M0; rwa [mul_div_mul_right _ _ hL1f] at h
    · exfalso; apply hno_per2; simpa [map_mul] using h
    · left; refine ⟨?_, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      rw [mul_comm (toFF4 L1) (toFF4 M1), mul_div_mul_right _ _ hL1f] at h; exact h
    · exfalso; apply hno_M0M1; rw [mul_div_mul_left _ _ hL0f] at h; exact hinv_symm h
    · exfalso; apply hno_L1M1; rw [mul_div_mul_left _ _ hL0f] at h; exact hinv_symm h
    · exfalso; apply hno_cross; simpa [map_mul] using h
    · exfalso; apply hno_L0M0; rwa [mul_div_mul_right _ _ hM1f] at h
    · exfalso; apply hno_L0L1; rwa [mul_div_mul_right _ _ hM1f] at h
    · exfalso; apply hno_L0L1
      rw [mul_comm (toFF4 L0) (toFF4 M0), mul_div_mul_left _ _ hM0f] at h; exact hinv_symm h
    · exfalso; apply hno_L0M0; rw [mul_div_mul_right _ _ hL1f] at h; exact hinv_symm h
    · exfalso; apply hno_cross; exact hinv_symm (by simpa [map_mul] using h)
    · exfalso; apply hno_L1M1; rwa [mul_div_mul_left _ _ hM0f] at h
    · exfalso; apply hno_M0M1
      rw [mul_comm (toFF4 L1) (toFF4 M1), mul_div_mul_right _ _ hL1f] at h; exact h
    · left; refine ⟨?_, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      rw [mul_comm (toFF4 L0) (toFF4 M0), mul_div_mul_left _ _ hM0f] at h; exact hinv_symm h
    · exfalso; apply hno_per2; exact hinv_symm (by simpa [map_mul] using h)
    · exfalso; apply hno_L0M0; rw [mul_div_mul_right _ _ hM1f] at h; exact hinv_symm h
    · exfalso; apply hno_L1M1; rw [mul_div_mul_left _ _ hM0f] at h; exact hinv_symm h
    · right; refine ⟨?_, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
      rwa [mul_div_mul_right _ _ hM1f] at h
    · exfalso; apply hno_Delta; exact hinv_symm (by simpa [map_mul] using h)
    · left; refine ⟨?_, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
      rw [mul_comm (toFF4 L1) (toFF4 M1), mul_div_mul_right _ _ hL1f] at h; exact hinv_symm h
    · exfalso; apply hno_L0L1; rw [mul_div_mul_right _ _ hM1f] at h; exact hinv_symm h
    · exfalso; apply hno_M0M1
      rw [mul_comm (toFF4 L1) (toFF4 M1), mul_div_mul_right _ _ hL1f] at h; exact hinv_symm h
    · right; refine ⟨?_, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
      rw [mul_div_mul_right _ _ hM1f] at h; exact hinv_symm h
  have hnot_both : ¬ (layerShift hΔ (toFF4 L0 / toFF4 M1) = toFF4 L0 / toFF4 M1 ∧
      layerShift hΔ (toFF4 M0 / toFF4 L1) = toFF4 M0 / toFF4 L1) := by
    rintro ⟨h1, h2⟩
    obtain ⟨a1, ha1, _, hEL0⟩ := cross_ratio_eq12 hQ hα hL hM hdisc hLM1 h1
    obtain ⟨a2, ha2, _, hEM0⟩ := cross_ratio_eq12 hQ hα hM hL (by rw [hdisc, mul_comm]) hML1 h2
    have haE1 : Associated L0 (centreE P) :=
      associated_iff_exists_C_mul.mpr ⟨-a1, neg_ne_zero.mpr ha1, hEL0⟩
    have haE2 : Associated M0 (centreE P) :=
      associated_iff_exists_C_mul.mpr ⟨-a2, neg_ne_zero.mpr ha2, hEM0⟩
    exact hL0M0_na (haE1.trans haE2.symm)
  push Not at hall
  obtain ⟨i0, j0, hij0⟩ := hall
  rcases hpair_cases i0 j0 hij0 with ⟨hinv_LM1, hform⟩ | ⟨hinv_ML1, hform⟩
  · obtain ⟨a, ha, hM1_D, _⟩ := cross_ratio_eq12 hQ hα hL hM hdisc hLM1 hinv_LM1
    have hno_ML1 : layerShift hΔ (toFF4 M0 / toFF4 L1) ≠ toFF4 M0 / toFF4 L1 :=
      fun h ↦ hnot_both ⟨hinv_LM1, h⟩
    have hclass : (∀ k, typ k = .LM ∨ typ k = .MMs) ∧ (∃ i, typ i = .LM) ∧ (∃ j, typ j = .MMs) ∨
        (∀ k, typ k = .LLs ∨ typ k = .LsMs) ∧ (∃ i, typ i = .LLs) ∧ (∃ j, typ j = .LsMs) := by
      rcases hform with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
      · left; refine ⟨fun k ↦ ?_, ⟨i0, hi⟩, ⟨j0, hj⟩⟩
        by_cases hki : typ k = typ i0
        · left; rw [hki, hi]
        · rcases hpair_cases k i0 hki with ⟨_, hk⟩ | ⟨hbad, _⟩
          · rw [hi] at hk; rcases hk with ⟨_, h⟩ | ⟨hk', _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> first | exact Or.inr hk' | cases h
          · exact absurd hbad hno_ML1
      · left; refine ⟨fun k ↦ ?_, ⟨j0, hj⟩, ⟨i0, hi⟩⟩
        by_cases hkj : typ k = typ j0
        · left; rw [hkj, hj]
        · rcases hpair_cases k j0 hkj with ⟨_, hk⟩ | ⟨hbad, _⟩
          · rw [hj] at hk; rcases hk with ⟨_, h⟩ | ⟨hk', _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> first | exact Or.inr hk' | cases h
          · exact absurd hbad hno_ML1
      · right; refine ⟨fun k ↦ ?_, ⟨i0, hi⟩, ⟨j0, hj⟩⟩
        by_cases hki : typ k = typ i0
        · left; rw [hki, hi]
        · rcases hpair_cases k i0 hki with ⟨_, hk⟩ | ⟨hbad, _⟩
          · rw [hi] at hk; rcases hk with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hk', _⟩ <;> first | exact Or.inr hk' | cases h
          · exact absurd hbad hno_ML1
      · right; refine ⟨fun k ↦ ?_, ⟨j0, hj⟩, ⟨i0, hi⟩⟩
        by_cases hkj : typ k = typ j0
        · left; rw [hkj, hj]
        · rcases hpair_cases k j0 hkj with ⟨_, hk⟩ | ⟨hbad, _⟩
          · rw [hj] at hk; rcases hk with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hk', _⟩ <;> first | exact Or.inr hk' | cases h
          · exact absurd hbad hno_ML1
    exact false_of_four_distinct_mixed hQ hc hα hL hM hLM hdisc hLM1 hML1 typ cN hcN htyp ha hM1_D hclass
  · obtain ⟨a, ha, hL1_D, _⟩ := cross_ratio_eq12 hQ hα hM hL (by rw [hdisc, mul_comm]) hML1 hinv_ML1
    have hno_LM1 : layerShift hΔ (toFF4 L0 / toFF4 M1) ≠ toFF4 L0 / toFF4 M1 :=
      fun h ↦ hnot_both ⟨h, hinv_ML1⟩
    let swapTyp : FourType → FourType
      | .LM => .LM
      | .LLs => .MMs
      | .LMs => .MLs
      | .MLs => .LMs
      | .MMs => .LLs
      | .LsMs => .LsMs
    have hswap_prod (t : FourType) :
        fourProd M0 L0 M1 L1 (swapTyp t) = fourProd L0 M0 L1 M1 t := by
      cases t <;> simp only [swapTyp, fourProd] <;> ring
    let typ' : Fin 4 → FourType := fun k ↦ swapTyp (typ k)
    have htyp' (k : Fin 4) : numN P (layerGrad P (single4V k)) =
        C (cN k) * fourProd M0 L0 M1 L1 (typ' k) := by
      rw [htyp k, hswap_prod]
    have hclass' : (∀ k, typ' k = .LM ∨ typ' k = .MMs) ∧ (∃ i, typ' i = .LM) ∧ (∃ j, typ' j = .MMs) ∨
        (∀ k, typ' k = .LLs ∨ typ' k = .LsMs) ∧ (∃ i, typ' i = .LLs) ∧ (∃ j, typ' j = .LsMs) := by
      rcases hform with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
      · left; refine ⟨fun k ↦ ?_, ⟨i0, by simp [typ', hi, swapTyp]⟩, ⟨j0, by simp [typ', hj, swapTyp]⟩⟩
        by_cases hki : typ k = typ i0
        · left; simp [typ', hki, hi, swapTyp]
        · rcases hpair_cases k i0 hki with ⟨hbad, _⟩ | ⟨_, hk⟩
          · exact absurd hbad hno_LM1
          · rw [hi] at hk; rcases hk with ⟨_, h⟩ | ⟨hk', _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
              first | (right; simp [typ', hk', swapTyp]) | cases h
      · left; refine ⟨fun k ↦ ?_, ⟨j0, by simp [typ', hj, swapTyp]⟩, ⟨i0, by simp [typ', hi, swapTyp]⟩⟩
        by_cases hkj : typ k = typ j0
        · left; simp [typ', hkj, hj, swapTyp]
        · rcases hpair_cases k j0 hkj with ⟨hbad, _⟩ | ⟨_, hk⟩
          · exact absurd hbad hno_LM1
          · rw [hj] at hk; rcases hk with ⟨_, h⟩ | ⟨hk', _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;>
              first | (right; simp [typ', hk', swapTyp]) | cases h
      · right; refine ⟨fun k ↦ ?_, ⟨i0, by simp [typ', hi, swapTyp]⟩, ⟨j0, by simp [typ', hj, swapTyp]⟩⟩
        by_cases hki : typ k = typ i0
        · left; simp [typ', hki, hi, swapTyp]
        · rcases hpair_cases k i0 hki with ⟨hbad, _⟩ | ⟨_, hk⟩
          · exact absurd hbad hno_LM1
          · rw [hi] at hk; rcases hk with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hk', _⟩ <;>
              first | (right; simp [typ', hk', swapTyp]) | cases h
      · right; refine ⟨fun k ↦ ?_, ⟨j0, by simp [typ', hj, swapTyp]⟩, ⟨i0, by simp [typ', hi, swapTyp]⟩⟩
        by_cases hkj : typ k = typ j0
        · left; simp [typ', hkj, hj, swapTyp]
        · rcases hpair_cases k j0 hkj with ⟨hbad, _⟩ | ⟨_, hk⟩
          · exact absurd hbad hno_LM1
          · rw [hj] at hk; rcases hk with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨hk', _⟩ <;>
              first | (right; simp [typ', hk', swapTyp]) | cases h
    exact false_of_four_distinct_mixed hQ hc hα hM hL (fun h ↦ hLM h.symm)
      (by rw [hdisc, mul_comm]) hML1 hLM1 typ' cN hcN htyp' ha hL1_D hclass'

end FourDistinctFactors

/-! ## 5. Cross association forces constant singleton ratios -/

section CrossAssociation

variable {K : Type*} [Field K] [CharZero K]

private inductive CrossType
  | HHs | HHss | Hs2 | HsHss
  deriving DecidableEq

private def crossProd {K : Type*} [Field K] (H0 H1 H2 : R4 K) : CrossType → R4 K
  | .HHs => H0 * H1
  | .HHss => H0 * H2
  | .Hs2 => H1 * H1
  | .HsHss => H1 * H2

/-- §5: A single cross association `M ~ L^σ` forces constant singleton ratios → §2 contradiction. -/
private theorem false_of_cross_associated {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P))
    (hcRev : Consistent5 (polyFn (complementPoly P)))
    (hα : layerAlpha P = 1)
    {L M : MvPolynomial (Fin 3) K}
    (hL : L.totalDegree = 1) (hM : M.totalDegree = 1)
    (hLM : ¬ Associated L M)
    (hdisc : layerDisc P = L * M)
    (hML1 : Associated (rename Fin.castSucc M) (rename Fin.succ L)) : False := by
  have : Infinite K := infinite_of_charZero
  let L0 : R4 K := rename Fin.castSucc L
  let M0 : R4 K := rename Fin.castSucc M
  let L1 : R4 K := rename Fin.succ L
  let M1 : R4 K := rename Fin.succ M
  have hα0 : layerAlpha P ≠ 0 := by rw [hα]; exact one_ne_zero
  have hΔ : layerDisc P ≠ 0 := by
    rw [hdisc]; exact mul_ne_zero (ne_zero_of_totalDegree_eq_one hL) (ne_zero_of_totalDegree_eq_one hM)
  have hLM1 : ¬ Associated L0 M1 := fun h ↦ not_both_cross_associated hL hM ⟨h, hML1⟩
  obtain ⟨lam, hlam, hM0_eq⟩ := associated_iff_exists_C_mul.mp hML1.symm
  -- `M0 = C lam * L1` (`lam ≠ 0`); set `H0 = L0`, `H1 = L1`, `H2 = C lam⁻¹ * M1`.
  let H0 : R4 K := L0
  let H1 : R4 K := L1
  let H2 : R4 K := C lam⁻¹ * M1
  have hH0_deg : H0.totalDegree = 1 := by rw [totalDegree_rename_of_injective (Fin.castSucc_injective 3), hL]
  have hH1_deg : H1.totalDegree = 1 := by rw [totalDegree_rename_of_injective (Fin.succ_injective 3), hL]
  have hH2_deg : H2.totalDegree = 1 := by
    rw [totalDegree_C_mul (inv_ne_zero hlam), totalDegree_rename_of_injective (Fin.succ_injective 3), hM]
  have hH0_ne : H0 ≠ 0 := ne_zero_of_totalDegree_eq_one hH0_deg
  have hH1_ne : H1 ≠ 0 := ne_zero_of_totalDegree_eq_one hH1_deg
  have hH2_ne : H2 ≠ 0 := ne_zero_of_totalDegree_eq_one hH2_deg
  have hH01_na : ¬ Associated H0 H1 := not_associated_shift_fin3 hL
  have hH12_na : ¬ Associated H1 H2 := by
    intro h
    have hM1_H2 : Associated H2 M1 := associated_iff_exists_C_mul.mpr ⟨lam, hlam, by
      simp only [H2, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hlam, map_one, one_mul]⟩
    exact hLM ((associated_rename_iff_of_injective (Fin.succ_injective 3)).mp (h.trans hM1_H2))
  have hH02_na : ¬ Associated H0 H2 := by
    intro h
    have hM1_H2 : Associated H2 M1 := associated_iff_exists_C_mul.mpr ⟨lam, hlam, by
      simp only [H2, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hlam, map_one, one_mul]⟩
    exact hLM1 (h.trans hM1_H2)
  have hΔ0_H : centreDelta0 P = C lam * (H0 * H1) := by
    rw [centreDelta0, hdisc, map_mul, hM0_eq]
    change H0 * (C lam * H1) = C lam * (H0 * H1); ring
  have hΔ1_H : centreDelta1 P = C lam * (H1 * H2) := by
    have hM1_eq : M1 = C lam * H2 := by
      simp only [H2, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hlam, map_one, one_mul]
    rw [centreDelta1, hdisc, map_mul]
    change H1 * M1 = C lam * (H1 * H2); rw [hM1_eq]; ring
  -- `layerShift` on `H0, H1, H2`.
  let M_norm : MvPolynomial (Fin 3) K := C lam⁻¹ * M
  have hM_norm_deg : M_norm.totalDegree = 1 := by rw [totalDegree_C_mul (inv_ne_zero hlam), hM]
  have hH1_cast : H1 = rename Fin.castSucc M_norm := by
    have h1 : rename Fin.castSucc M_norm = C lam⁻¹ * rename Fin.castSucc M := by
      simp [M_norm]
    rw [h1, hM0_eq]
    change H1 = C lam⁻¹ * (C lam * H1)
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hlam, map_one, one_mul]
  have hH2_succ : H2 = rename Fin.succ M_norm := by
    simp only [M_norm, map_mul, rename_C]; rfl
  let UH2 : R4 K := numN' P (rename upMidToFin5 M_norm)
  have hs_H0 : layerShift hΔ (toFF4 H0) = toFF4 H1 := layerShift_rename_castSucc hΔ L
  have hs_H1 : layerShift hΔ (toFF4 H1) = toFF4 H2 := by
    rw [hH1_cast, hH2_succ]; exact layerShift_rename_castSucc hΔ M_norm
  have hs_H2 : layerShift hΔ (toFF4 H2) = toFF4 UH2 / toFF4 (centreE P) := by
    rw [hH2_succ]; exact layerShift_rename_succ hΔ (le_of_eq hM_norm_deg)
  -- Classify each singleton numerator into the 4 types.
  have hex_typ (i : Fin 4) : ∃ (t : CrossType) (c : K), c ≠ 0 ∧
      numN P (layerGrad P (single4V i)) = C c * crossProd H0 H1 H2 t := by
    have hcomp := numN_complementary hQ hc hΔ i
    rw [hΔ0_H, hΔ1_H] at hcomp
    have hH2'_deg : (C (lam * lam) * H2).totalDegree = 1 := by
      rw [totalDegree_C_mul (mul_ne_zero hlam hlam), hH2_deg]
    obtain ⟨c, hc0, hcases⟩ := dvd_mul_four_deg1 hH0_deg hH1_deg hH1_deg hH2'_deg
      (totalDegree_numN_le hQ (totalDegree_layerGrad_le hQ _))
      (totalDegree_numN'_le hQ (totalDegree_layerGrad_le hQ _))
      (by simp only [map_mul] at hcomp ⊢; linear_combination hcomp)
    rcases hcases with h | h | h | h | h | h
    · exact ⟨.HHs, c, hc0, h⟩
    · exact ⟨.HHs, c, hc0, h⟩
    · exact ⟨.HHss, c * (lam * lam), mul_ne_zero hc0 (mul_ne_zero hlam hlam),
        by simp only [h, crossProd, map_mul]; ring⟩
    · exact ⟨.Hs2, c, hc0, h⟩
    · exact ⟨.HsHss, c * (lam * lam), mul_ne_zero hc0 (mul_ne_zero hlam hlam),
        by simp only [h, crossProd, map_mul]; ring⟩
    · exact ⟨.HsHss, c * (lam * lam), mul_ne_zero hc0 (mul_ne_zero hlam hlam),
        by simp only [h, crossProd, map_mul]; ring⟩
  choose typ cN hcN htyp using hex_typ
  -- Step 1: Exclude `HHs` from occurring at all!
  have hno_HHs (i : Fin 4) : typ i ≠ .HHs := by
    intro hi
    have hNi : numN P (layerGrad P (single4V i)) =
        numN P (C (-cN i * lam⁻¹) * layerGrad P top4V) := by
      rw [htyp i, hi, crossProd, numN_C_mul_arg, numN_top4V hQ, hΔ0_H]
      have hinv : C lam⁻¹ * C lam = (1 : R4 K) := by rw [← map_mul, inv_mul_cancel₀ hlam, map_one]
      simp only [map_mul, map_neg]
      linear_combination -(C (cN i) * H0 * H1) * hinv
    have hGi : layerGrad P (single4V i) = C (-cN i * lam⁻¹) * layerGrad P top4V :=
      numN_inj hΔ hα0 (totalDegree_layerGrad_le hQ _)
        ((totalDegree_C_mul_le _ _).trans (totalDegree_layerGrad_le hQ _)) hNi
    have hpi : pCoeff P i = -cN i * lam⁻¹ := by
      rw [← coeff_0_layerGrad_single4V hQ i, hGi, coeff_C_mul, coeff_0_layerGrad_top4V hQ, hα, mul_one]
    have hpi_ne : pCoeff P i ≠ 0 := by rw [hpi]; exact mul_ne_zero (neg_ne_zero.mpr (hcN i)) (inv_ne_zero hlam)
    have hother (j : Fin 4) (hji : j ≠ i) :
        pCoeff P j = 0 ∧ (layerBeta P).coeff (Finsupp.single 0 1) = 0 := by
      have hfj := numN_first_jet hQ hc hΔ (single4V i) j (by simp [single4V, bot4V, hji])
      rw [hGi, numN'_C_mul_arg, numN'_top4V hQ, hΔ1_H] at hfj
      have hE_nd_H1 : ¬ H1 ∣ centreE P := by
        intro hd
        have ha' := associated_of_dvd_deg1 hH1_deg (totalDegree_centreE_eq_one hQ hα) hd
        exact not_dvd_of_degreeOf_eq_zero (by rw [degreeOf_0_centreE hα]; decide) hH1_ne
          (degreeOf_rename_eq_zero_of_notMem_range Fin.succ _ (fun r ↦ Fin.succ_ne_zero r)) ha'.symm.dvd
      have hE_nd_H2 : ¬ H2 ∣ centreE P := by
        intro hd
        have ha' := associated_of_dvd_deg1 hH2_deg (totalDegree_centreE_eq_one hQ hα) hd
        have hH2_0 : H2.degreeOf 0 = 0 := by
          rw [hH2_succ]; exact degreeOf_rename_eq_zero_of_notMem_range Fin.succ _ (fun r ↦ Fin.succ_ne_zero r)
        exact not_dvd_of_degreeOf_eq_zero (by rw [degreeOf_0_centreE hα]; decide) hH2_ne hH2_0 ha'.symm.dvd
      have hcoef_ne : -cN i * lam⁻¹ ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (hcN i)) (inv_ne_zero hlam)
      have hH1_dvd_Nj : H1 ∣ numN P (layerGrad P (single4V j)) := by
        have hd : H1 ∣ C (-cN i * lam⁻¹) * centreE P ^ 2 * numN P (layerGrad P (single4V j)) :=
          ⟨-C lam * H2 * numN P (layerGrad P (insert4V j (single4V i))), by linear_combination hfj⟩
        have hd' : H1 ∣ centreE P ^ 2 * numN P (layerGrad P (single4V j)) := by
          have hrew : C (-cN i * lam⁻¹)⁻¹ * (C (-cN i * lam⁻¹) * centreE P ^ 2 * numN P (layerGrad P (single4V j))) =
              centreE P ^ 2 * numN P (layerGrad P (single4V j)) := by
            simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcoef_ne, map_one, one_mul]
          rw [← hrew]; exact dvd_mul_of_dvd_right hd _
        rcases (prime_of_totalDegree_eq_one hH1_deg).dvd_or_dvd hd' with hE2 | hNj
        · exact absurd ((prime_of_totalDegree_eq_one hH1_deg).dvd_of_dvd_pow hE2) hE_nd_H1
        · exact hNj
      obtain ⟨qj, hqj⟩ := hH1_dvd_Nj
      have hH2_dvd_qj : H2 ∣ qj := by
        have h1 : (C (-cN i * lam⁻¹) * centreE P ^ 2 * qj) * H1 =
            (-(C lam * H2 * numN P (layerGrad P (insert4V j (single4V i))))) * H1 := by
          rw [hqj] at hfj; linear_combination hfj
        have h2 := mul_right_cancel₀ hH1_ne h1
        have hd : H2 ∣ centreE P ^ 2 * qj := by
          have hd0 : H2 ∣ C (-cN i * lam⁻¹) * centreE P ^ 2 * qj :=
            ⟨-C lam * numN P (layerGrad P (insert4V j (single4V i))), by linear_combination h2⟩
          have hrew : C (-cN i * lam⁻¹)⁻¹ * (C (-cN i * lam⁻¹) * centreE P ^ 2 * qj) =
              centreE P ^ 2 * qj := by
            simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcoef_ne, map_one, one_mul]
          rw [← hrew]; exact dvd_mul_of_dvd_right hd0 _
        rcases (prime_of_totalDegree_eq_one hH2_deg).dvd_or_dvd hd with hE2 | hq'
        · exact absurd ((prime_of_totalDegree_eq_one hH2_deg).dvd_of_dvd_pow hE2) hE_nd_H2
        · exact hq'
      obtain ⟨rj, hrj⟩ := hH2_dvd_qj
      have hH12_dvd : H1 * H2 ∣ numN P (layerGrad P (single4V j)) := ⟨rj, by rw [hqj, hrj]; ring⟩
      have hH12_deg : (H1 * H2).totalDegree = 2 := by rw [totalDegree_mul_eq hH1_ne hH2_ne, hH1_deg, hH2_deg]
      obtain ⟨cj, hNj_eq⟩ := eq_C_mul_of_dvd_of_deg_le (mul_ne_zero hH1_ne hH2_ne) hH12_dvd
        (by rw [hH12_deg]; exact totalDegree_numN_le hQ (totalDegree_layerGrad_le hQ _))
      have hcj_ne : cj ≠ 0 := fun h0 ↦ numN_ne_zero hQ hc hΔ (single4V j) (by rw [hNj_eq, h0, map_zero, zero_mul])
      have hinv := numN_singleton_ratio_inv hQ hc hΔ j i
      rw [htyp i, hi, crossProd, hGi, numN'_C_mul_arg, numN'_top4V hQ, hNj_eq] at hinv
      have h1 : (numN' P (layerGrad P (single4V j)) * H0) * (C (cN i) * H1) =
          (C (-lam⁻¹ * cj) * centreE P ^ 2 * H2) * (C (cN i) * H1) := by
        simp only [map_mul, map_neg] at hinv ⊢; linear_combination hinv
      have h2 := mul_right_cancel₀ (mul_ne_zero (by simp [hcN i]) hH1_ne) h1
      have hH0_dvd_E : H0 ∣ centreE P := by
        have hd0 : H0 ∣ C (-lam⁻¹ * cj) * centreE P ^ 2 * H2 :=
          ⟨numN' P (layerGrad P (single4V j)), by linear_combination h2.symm⟩
        have hsc : -lam⁻¹ * cj ≠ 0 := mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hlam)) hcj_ne
        have hd : H0 ∣ centreE P ^ 2 * H2 := by
          have hrew : C (-lam⁻¹ * cj)⁻¹ * (C (-lam⁻¹ * cj) * centreE P ^ 2 * H2) =
              centreE P ^ 2 * H2 := by
            simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hsc, map_one, one_mul]
          rw [← hrew]; exact dvd_mul_of_dvd_right hd0 _
        rcases (prime_of_totalDegree_eq_one hH0_deg).dvd_or_dvd hd with hE2 | hH2'
        · exact (prime_of_totalDegree_eq_one hH0_deg).dvd_of_dvd_pow hE2
        · exact absurd (associated_of_dvd_deg1 hH0_deg hH2_deg hH2') hH02_na
      obtain ⟨e, he, hE_eq⟩ := associated_iff_exists_C_mul.mp
        (associated_of_dvd_deg1 hH0_deg (totalDegree_centreE_eq_one hQ hα) hH0_dvd_E)
      have hN'j_eq : numN' P (layerGrad P (single4V j)) =
          numN' P (C (-lam⁻¹ * cj * e) * rename midToFin5 M_norm) := by
        have h3 : numN' P (layerGrad P (single4V j)) * H0 =
            (C (-lam⁻¹ * cj * e) * centreE P * H2) * H0 := by
          rw [h2, hE_eq]; simp only [map_mul, map_neg]; ring
        have h4 := mul_right_cancel₀ hH0_ne h3
        rw [h4, numN'_C_mul_arg, numN'_rename_midToFin5, ← hH2_succ]; ring
      have hGj_eq : layerGrad P (single4V j) = C (-lam⁻¹ * cj * e) * rename midToFin5 M_norm :=
        numN'_inj hΔ hα0 (totalDegree_layerGrad_le hQ _)
          ((totalDegree_C_mul_le _ _).trans ((totalDegree_rename_le _ _).trans (le_of_eq hM_norm_deg)))
          hN'j_eq
      have hpj0 : pCoeff P j = 0 := by
        rw [← coeff_0_layerGrad_single4V hQ j, hGj_eq, coeff_C_mul,
          coeff_rename_single_of_notMem_range midToFin5 _ (fun r ↦ by fin_cases r <;> decide),
          mul_zero]
      have hH2_D : H2 = C (-lam⁻¹ * e) * centreD P := by
        have hN := congrArg (numN P) hGj_eq
        rw [hNj_eq, numN_C_mul_arg, numN_rename_midToFin5, ← hH1_cast] at hN
        have h5 : H2 * (C cj * H1) = (C (-lam⁻¹ * e) * centreD P) * (C cj * H1) := by
          simp only [map_mul, map_neg] at hN ⊢; linear_combination hN
        exact mul_right_cancel₀ (mul_ne_zero (by simp [hcj_ne]) hH1_ne) h5
      have hβ1_0 : (layerBeta P).coeff (Finsupp.single 0 1) = 0 := by
        have hc0 := congrArg (fun p : R4 K ↦ p.coeff (Finsupp.single 0 1)) hH2_D
        rw [hH2_succ, coeff_rename_single_of_notMem_range Fin.succ _ (fun r ↦ Fin.succ_ne_zero r),
          coeff_C_mul] at hc0
        have hD0 : (centreD P).coeff (Finsupp.single 0 1) = (layerBeta P).coeff (Finsupp.single 0 1) := by
          rw [centreD, hα, map_one, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X]
          have h30 : Finsupp.single (3 : Fin 4) (1 : ℕ) ≠ Finsupp.single 0 1 := by
            intro h; have := congrArg (fun g : Fin 4 →₀ ℕ ↦ g 3) h; simp at this
          rw [ite_eq_right h30, zero_add, show (0 : Fin 4) = Fin.castSucc (0 : Fin 3) from rfl,
            coeff_rename_single_of_injective (Fin.castSucc_injective 3)]
        rw [hD0] at hc0
        exact (mul_eq_zero.mp hc0.symm).resolve_left (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hlam)) he)
      exact ⟨hpj0, hβ1_0⟩
    obtain ⟨j0, hj0⟩ : ∃ j : Fin 4, j ≠ i := by
      fin_cases i
      · exact ⟨1, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
      · exact ⟨0, by decide⟩
    have hβ1_0 : (layerBeta P).coeff (Finsupp.single 0 1) = 0 := (hother j0 hj0).2
    have hsum := sum_pCoeff_eq_beta1 hQ
    rw [hβ1_0, Finset.sum_eq_single i] at hsum
    · exact hpi_ne hsum
    · intro k _ hki; exact (hother k hki).1
    · intro hnot; exact absurd (Finset.mem_univ i) hnot
  -- Step 2: Among `{HHss, Hs2, HsHss}`, all distinct pairs yield forbidden invariant quotients.
  have hno_H0H1 : layerShift hΔ (toFF4 H0 / toFF4 H1) ≠ toFF4 H0 / toFF4 H1 := by
    intro h
    rw [map_div₀, hs_H0, hs_H1] at h
    have heq : H1 * H1 = H2 * H0 := by
      apply toFF4_injective; simp only [map_mul]
      field_simp [(toFF4_ne_zero_iff _).mpr hH1_ne, (toFF4_ne_zero_iff _).mpr hH2_ne] at h
      linear_combination h
    rcases (prime_of_totalDegree_eq_one hH1_deg).dvd_or_dvd ⟨H1, by rw [← heq]⟩ with h2 | h0
    · exact hH12_na (associated_of_dvd_deg1 hH1_deg hH2_deg h2)
    · exact hH01_na (associated_of_dvd_deg1 hH1_deg hH0_deg h0).symm
  have hno_H1H2 : layerShift hΔ (toFF4 H1 / toFF4 H2) ≠ toFF4 H1 / toFF4 H2 := by
    intro h
    apply hno_H0H1
    apply (layerShift hΔ).injective
    rw [map_div₀, hs_H0, hs_H1]
    exact h
  have hno_H0H2_H1sq :
      layerShift hΔ (toFF4 (H0 * H2) / toFF4 (H1 * H1)) ≠ toFF4 (H0 * H2) / toFF4 (H1 * H1) := by
    intro h
    simp only [map_div₀, map_mul, hs_H0, hs_H1, hs_H2] at h
    have hE_ne : toFF4 (centreE P) ≠ 0 := (toFF4_ne_zero_iff _).mpr (centreE_ne_zero hΔ)
    have heq : UH2 * H1 ^ 3 = centreE P * H0 * H2 ^ 3 := by
      apply toFF4_injective; simp only [map_mul, map_pow]
      field_simp [hE_ne, (toFF4_ne_zero_iff _).mpr hH1_ne, (toFF4_ne_zero_iff _).mpr hH2_ne] at h
      linear_combination h
    have hH1_dvd_rhs : H1 ∣ centreE P * H0 * H2 ^ 3 := ⟨UH2 * H1 ^ 2, by rw [← heq]; ring⟩
    rcases (prime_of_totalDegree_eq_one hH1_deg).dvd_or_dvd hH1_dvd_rhs with hEH0 | hH2_3
    · rcases (prime_of_totalDegree_eq_one hH1_deg).dvd_or_dvd hEH0 with hE' | hH0'
      · have ha' := associated_of_dvd_deg1 hH1_deg (totalDegree_centreE_eq_one hQ hα) hE'
        exact not_dvd_of_degreeOf_eq_zero (by rw [degreeOf_0_centreE hα]; decide) hH1_ne
          (degreeOf_rename_eq_zero_of_notMem_range Fin.succ _ (fun r ↦ Fin.succ_ne_zero r)) ha'.symm.dvd
      · exact hH01_na (associated_of_dvd_deg1 hH1_deg hH0_deg hH0').symm
    · exact hH12_na (associated_of_dvd_deg1 hH1_deg hH2_deg
        ((prime_of_totalDegree_eq_one hH1_deg).dvd_of_dvd_pow hH2_3))
  have hall : ∀ i j : Fin 4, typ i = typ j := by
    intro i j
    by_contra hij
    have hinv :
        layerShift hΔ (toFF4 (crossProd H0 H1 H2 (typ i)) / toFF4 (crossProd H0 H1 H2 (typ j))) =
          toFF4 (crossProd H0 H1 H2 (typ i)) / toFF4 (crossProd H0 H1 H2 (typ j)) := by
      have hs := layerShift_singleton_ratio hQ hc hΔ i j
      rw [htyp i, htyp j, map_mul, map_mul] at hs
      have hci : constFF4 (cN i) ≠ 0 := by
        change toFF4 (C (cN i)) ≠ 0; exact (toFF4_ne_zero_iff _).mpr (by simp [hcN i])
      have hcj : constFF4 (cN j) ≠ 0 := by
        change toFF4 (C (cN j)) ≠ 0; exact (toFF4_ne_zero_iff _).mpr (by simp [hcN j])
      have hrew : toFF4 (C (cN i)) * toFF4 (crossProd H0 H1 H2 (typ i)) /
          (toFF4 (C (cN j)) * toFF4 (crossProd H0 H1 H2 (typ j))) =
          (constFF4 (cN i) / constFF4 (cN j)) *
            (toFF4 (crossProd H0 H1 H2 (typ i)) / toFF4 (crossProd H0 H1 H2 (typ j))) := by
        change constFF4 (cN i) * _ / (constFF4 (cN j) * _) = _; ring
      rw [hrew, map_mul, map_div₀, layerShift_const, layerShift_const] at hs
      exact mul_left_cancel₀ (div_ne_zero hci hcj) hs
    have hinv_symm {x y : FF4 K} (h : layerShift hΔ (x / y) = x / y) :
        layerShift hΔ (y / x) = y / x := by
      rw [← inv_div x y, map_inv₀, h]
    have hH1f : toFF4 H1 ≠ 0 := (toFF4_ne_zero_iff _).mpr hH1_ne
    have hH2f : toFF4 H2 ≠ 0 := (toFF4_ne_zero_iff _).mpr hH2_ne
    cases hti : typ i <;> cases htj : typ j
    all_goals try exact absurd hti (hno_HHs i)
    all_goals try exact absurd htj (hno_HHs j)
    all_goals try exact absurd (hti.trans htj.symm) hij
    all_goals simp only [hti, htj, crossProd, map_mul] at hinv
    · exact hno_H0H2_H1sq (by simpa [map_mul] using hinv)
    · exact hno_H0H1 (by rwa [mul_div_mul_right _ _ hH2f] at hinv)
    · exact hno_H0H2_H1sq (hinv_symm (by simpa [map_mul] using hinv))
    · exact hno_H1H2 (by rwa [mul_div_mul_left _ _ hH1f] at hinv)
    · exact hno_H0H1 (hinv_symm (by rwa [mul_div_mul_right _ _ hH2f] at hinv))
    · exact hno_H1H2 (hinv_symm (by rwa [mul_div_mul_left _ _ hH1f] at hinv))
  refine false_of_constant_singleton_ratios hQ hc hcRev hα hL hM hLM hdisc
    (layerGrad P (single4V 0)) (totalDegree_layerGrad_le hQ _)
    (fun i ↦ cN i * (cN 0)⁻¹) (fun i ↦ mul_ne_zero (hcN i) (inv_ne_zero (hcN 0))) (fun i ↦ ?_)
  apply numN_inj hΔ hα0 (totalDegree_layerGrad_le hQ _)
    ((totalDegree_C_mul_le _ _).trans (totalDegree_layerGrad_le hQ _))
  rw [numN_C_mul_arg, htyp i, htyp 0, hall i 0]
  simp only [← mul_assoc, ← map_mul]
  rw [mul_assoc (cN i), inv_mul_cancel₀ (hcN 0), mul_one]

end CrossAssociation

/-! ## 6. Main theorem: distinct affine discriminant exclusion (`α ≠ 0`) -/

/-- Rescaled version (`layerAlpha P = 1`). -/
private theorem false_of_alpha_eq_one_distinct
    {K : Type*} [Field K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P))
    (hcRev : Consistent5 (polyFn (complementPoly P)))
    (hα : layerAlpha P = 1)
    {L M : MvPolynomial (Fin 3) K}
    (hL : L.totalDegree = 1) (hM : M.totalDegree = 1)
    (hLM : ¬ Associated L M)
    (hdisc : layerDisc P = L * M) : False := by
  by_cases hML1 : Associated (rename Fin.castSucc M) (rename Fin.succ L)
  · exact false_of_cross_associated hQ hc hcRev hα hL hM hLM hdisc hML1
  · by_cases hLM1 : Associated (rename Fin.castSucc L) (rename Fin.succ M)
    · exact false_of_cross_associated hQ hc hcRev hα hM hL (fun h ↦ hLM h.symm)
        (by rw [hdisc, mul_comm]) hLM1
    · exact false_of_four_distinct_factors hQ hc hcRev hα hL hM hLM hdisc hLM1 hML1

/-- **Main Theorem (O1 distinct-discriminant exclusion with nonzero endpoint coupling):**
Over an algebraically closed field of characteristic zero, no multiaffine quadric `P` on the
four-cube satisfying forward and reverse `Consistent5` can have `layerAlpha P ≠ 0` and
`layerDisc P = L * M` with two non-associate degree-1 factors `L, M`. -/
theorem false_of_alpha_ne_zero_distinct
    {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P))
    (hcRev : Consistent5 (polyFn (complementPoly P)))
    (hα : layerAlpha P ≠ 0)
    {L M : MvPolynomial (Fin 3) K}
    (hL : L.totalDegree = 1) (hM : M.totalDegree = 1)
    (hLM : ¬ Associated L M)
    (hdisc : layerDisc P = L * M) : False := by
  let s : K := (layerAlpha P)⁻¹
  have hs : s ≠ 0 := inv_ne_zero hα
  let P' : MvPolynomial (Vertex 4) K := C s * P
  let L' : MvPolynomial (Fin 3) K := C s * L
  let M' : MvPolynomial (Fin 3) K := C s * M
  have hQ' : IsQuadric P' := ⟨isMultiAffine_C_mul s hQ.1, (totalDegree_C_mul_le s P).trans hQ.2⟩
  have hc' : Consistent5 (polyFn P') := consistent5_C_mul hs hc
  have hcomp_mul : complementPoly P' = C s * complementPoly P := by
    simp [P', complementPoly]
  have hcRev' : Consistent5 (polyFn (complementPoly P')) := by
    rw [hcomp_mul]; exact consistent5_C_mul hs hcRev
  have hα' : layerAlpha P' = 1 := by
    rw [layerAlpha_C_mul]; exact inv_mul_cancel₀ hα
  have hL' : L'.totalDegree = 1 := by rw [totalDegree_C_mul hs, hL]
  have hM' : M'.totalDegree = 1 := by rw [totalDegree_C_mul hs, hM]
  have hLM' : ¬ Associated L' M' := by
    intro h
    have h1 : Associated L L' := associated_iff_exists_C_mul.mpr ⟨s, hs, rfl⟩
    have h2 : Associated M M' := associated_iff_exists_C_mul.mpr ⟨s, hs, rfl⟩
    exact hLM (h1.trans (h.trans h2.symm))
  have hdisc' : layerDisc P' = L' * M' := by
    rw [layerDisc_C_mul, hdisc]; simp only [L', M', map_mul]; ring
  exact false_of_alpha_eq_one_distinct hQ' hc' hcRev' hα' hL' hM' hLM' hdisc'

end IntegrableSystems.BHCC.Quadric
