module

public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Coprime.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.MvPolynomial.Basic

/-!
# The 6-Line Bézout Unbounded-Pole Theorem over Any UFD

This completely self-contained module proves the pure algebraic engine behind pole annihilation
for arbitrary-degree BHCC polynomials in Stratum 5c:

- **`not_isCoprime_of_series_no_pole`**:
  Let `R` be a UFD (`[CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]`), `p : R` a prime
  element (`Prime p`), and `A B : Polynomial R` with:
  1. `A.coeff 0 = p * a₀` where `¬ p ∣ a₀`,
  2. `∃ r ≥ 1, ¬ p ∣ A.coeff r` (i.e., `p` does NOT divide all coefficients of `A`),
  3. There exists a formal power series `z : ℕ → FractionRing R` whose coefficients have NO
     factor of `p` in their denominators (`∀ n, ∃ num den : R, ¬ p ∣ den ∧ ι den * z n = ι num`),
     satisfying the formal convolution `∀ n, ∑ i ∈ range (n + 1), ι (A.coeff i) * z (n - i) = ι (B.coeff n)`.
  Then `A` and `B` CANNOT be coprime in `(FractionRing R)[X]`!

- **`dvd_coeff_of_series_no_pole_of_dvd`**:
  Conversely, if `∀ i, p ∣ A.coeff i` and `z` has no `p`-pole as above, then `∀ n, p ∣ B.coeff n`!

- **`series_no_pole_of_div`**:
  If `N M : Polynomial R` with `¬ p ∣ M.coeff 0`, then the formal power series quotient
  `z(t) = N(t) / M(t)` automatically exists in `ℕ → FractionRing R` and has NO `p`-pole!
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open Polynomial Finset

section BezoutPole

variable {R : Type*} [CommRing R]

/-- A formal power series `z : ℕ → FractionRing R` has no `p`-pole if every coefficient `z n`
can be written as `num / den` with `¬ p ∣ den`. -/
def SeriesNoPole (p : R) (z : ℕ → FractionRing R) : Prop :=
  ∀ n : ℕ, ∃ num den : R, ¬ p ∣ den ∧
    algebraMap R (FractionRing R) den * z n = algebraMap R (FractionRing R) num

/-- Formal Cauchy product of a polynomial `A : Polynomial R` with a series `z : ℕ → FractionRing R`. -/
noncomputable def polySeriesMul (A : Polynomial R) (z : ℕ → FractionRing R) (n : ℕ) :
    FractionRing R :=
  ∑ i ∈ range (n + 1), algebraMap R (FractionRing R) (A.coeff i) * z (n - i)

/-- Associativity of polynomial-polynomial-series Cauchy product. -/
theorem polySeriesMul_mul (U A : Polynomial R) (z : ℕ → FractionRing R) (n : ℕ) :
    polySeriesMul (U * A) z n =
      ∑ i ∈ range (n + 1), algebraMap R (FractionRing R) (U.coeff i) * polySeriesMul A z (n - i) := by
  let ι := algebraMap R (FractionRing R)
  unfold polySeriesMul
  simp_rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ U.coeff a * A.coeff b),
    map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
  have hL : (∑ k ∈ range (n + 1), ∑ a ∈ range (k + 1), ι (U.coeff a) * ι (A.coeff (k - a)) * z (n - k)) =
      ∑ p ∈ (range (n + 1) ×ˢ range (n + 1)).filter (fun p ↦ p.1 + p.2 ≤ n),
        ι (U.coeff p.1) * ι (A.coeff p.2) * z (n - (p.1 + p.2)) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ ↦ (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
    · intro ⟨k, a⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · intro ⟨k₁, a₁⟩ h1 ⟨k₂, a₂⟩ h2 heq
      simp only [Finset.mem_sigma, Finset.mem_range] at h1 h2
      have ha : a₁ = a₂ := congrArg Prod.fst heq
      have hb : k₁ - a₁ = k₂ - a₂ := congrArg Prod.snd heq
      have hk : k₁ = k₂ := by omega
      exact Sigma.ext hk (by subst hk; exact heq_of_eq ha)
    · intro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
      refine ⟨⟨a + b, a⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · ext <;> simp
    · intro ⟨k, a⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      have : a + (k - a) = k := by omega
      rw [this]
  have hR : (∑ a ∈ range (n + 1), ∑ b ∈ range (n - a + 1), ι (U.coeff a) * (ι (A.coeff b) * z (n - a - b))) =
      ∑ p ∈ (range (n + 1) ×ˢ range (n + 1)).filter (fun p ↦ p.1 + p.2 ≤ n),
        ι (U.coeff p.1) * ι (A.coeff p.2) * z (n - (p.1 + p.2)) := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ ↦ (x.1, x.2)) ?_ ?_ ?_ ?_
    · intro ⟨a, b⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_range] at hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
      have ha : a₁ = a₂ := congrArg Prod.fst heq
      have hb : b₁ = b₂ := congrArg Prod.snd heq
      subst ha; subst hb; rfl
    · intro ⟨a, b⟩ h
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
      refine ⟨⟨a, b⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · intro ⟨a, b⟩ _
      rw [mul_assoc, Nat.sub_sub]
  exact hL.trans hR.symm

/-- `polySeriesMul` is additive in the polynomial argument. -/
theorem polySeriesMul_add (A B : Polynomial R) (z : ℕ → FractionRing R) (n : ℕ) :
    polySeriesMul (A + B) z n = polySeriesMul A z n + polySeriesMul B z n := by
  unfold polySeriesMul
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Polynomial.coeff_add, map_add, add_mul]

/-- `polySeriesMul` of a constant polynomial `C d` scales every coefficient by `ι d`. -/
theorem polySeriesMul_C (d : R) (z : ℕ → FractionRing R) (n : ℕ) :
    polySeriesMul (Polynomial.C d) z n = algebraMap R (FractionRing R) d * z n := by
  unfold polySeriesMul
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos n))]
  · simp
  · intro i _ hi; simp [Polynomial.coeff_C, hi]

/-- Helper: a prime does not divide a finite product of non-multiples. -/
private theorem prime_not_dvd_finset_prod {p : R} (hp : Prime p) {ι' : Type*} (s : Finset ι')
    (f : ι' → R) (hf : ∀ i ∈ s, ¬ p ∣ f i) : ¬ p ∣ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact fun h ↦ hp.not_isUnit (isUnit_of_dvd_one h)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro hdvd
    rcases hp.dvd_or_dvd hdvd with h1 | h2
    · exact hf a (Finset.mem_insert_self a s) h1
    · exact ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) h2

/-- **Divisibility from `p ∣ A`:** If `p ∣ A.coeff i` for all `i` and `z` has no `p`-pole
with `A * z = B`, then `p ∣ B.coeff n` for all `n`! -/
theorem dvd_coeff_of_series_no_pole_of_dvd [IsDomain R] {p : R} (hp : Prime p)
    {A B : Polynomial R} {z : ℕ → FractionRing R}
    (hA : ∀ i : ℕ, p ∣ A.coeff i)
    (hz : SeriesNoPole p z)
    (heq : ∀ n : ℕ, polySeriesMul A z n = algebraMap R (FractionRing R) (B.coeff n)) :
    ∀ n : ℕ, p ∣ B.coeff n := by
  let ι := algebraMap R (FractionRing R)
  have hinj : Function.Injective ι := IsFractionRing.injective R (FractionRing R)
  intro n
  choose num den hden hmul using hz
  let D : R := ∏ i ∈ range (n + 1), den (n - i)
  have hD : ¬ p ∣ D := prime_not_dvd_finset_prod hp (range (n + 1)) (fun i ↦ den (n - i)) (fun i _ ↦ hden (n - i))
  have hprod_eq : ι (D * B.coeff n) =
      ∑ i ∈ range (n + 1), ι (A.coeff i * (∏ j ∈ (range (n + 1)).erase i, den (n - j)) * num (n - i)) := by
    rw [map_mul, ← heq n, polySeriesMul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hDsplit : D = (∏ j ∈ (range (n + 1)).erase i, den (n - j)) * den (n - i) := by
      rw [mul_comm]; exact (Finset.mul_prod_erase (range (n + 1)) (fun j ↦ den (n - j)) hi).symm
    have hzi : ι (den (n - i)) * z (n - i) = ι (num (n - i)) := hmul (n - i)
    change ι D * (ι (A.coeff i) * z (n - i)) = _
    rw [hDsplit]
    simp only [map_mul]
    calc ι (∏ j ∈ (range (n + 1)).erase i, den (n - j)) * ι (den (n - i)) * (ι (A.coeff i) * z (n - i))
        = ι (A.coeff i) * ι (∏ j ∈ (range (n + 1)).erase i, den (n - j)) * (ι (den (n - i)) * z (n - i)) := by ring
      _ = ι (A.coeff i) * ι (∏ j ∈ (range (n + 1)).erase i, den (n - j)) * ι (num (n - i)) := by rw [hzi]
  rw [← map_sum] at hprod_eq
  have hR : D * B.coeff n =
      ∑ i ∈ range (n + 1), A.coeff i * (∏ j ∈ (range (n + 1)).erase i, den (n - j)) * num (n - i) :=
    hinj hprod_eq
  have hdvd_sum : p ∣ D * B.coeff n := by
    rw [hR]
    refine Finset.dvd_sum fun i _ ↦ ?_
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hA i) _) _
  exact (hp.dvd_or_dvd hdvd_sum).resolve_left hD

/-- **Existence of pole-free formal quotient `N(t) / M(t)`:**
If `¬ p ∣ M.coeff 0`, then there exists `z : ℕ → FractionRing R` with `SeriesNoPole p z`
satisfying `polySeriesMul M z n = ι (N.coeff n)` for all `n`. -/
theorem series_no_pole_of_div [IsDomain R] {p : R} (hp : Prime p)
    (N M : Polynomial R) (hM0 : ¬ p ∣ M.coeff 0) :
    ∃ z : ℕ → FractionRing R, SeriesNoPole p z ∧
      ∀ n : ℕ, polySeriesMul M z n = algebraMap R (FractionRing R) (N.coeff n) := by
  let ι := algebraMap R (FractionRing R)
  have hinj : Function.Injective ι := IsFractionRing.injective R (FractionRing R)
  have hm0_ne : M.coeff 0 ≠ 0 := fun h ↦ hM0 (h ▸ dvd_zero p)
  have hm0_F : ι (M.coeff 0) ≠ 0 := fun h ↦ hm0_ne (hinj (h.trans (map_zero ι).symm))
  let z : ℕ → FractionRing R :=
    WellFounded.fix Nat.lt_wfRel.wf fun n rec ↦
      (ι (M.coeff 0))⁻¹ *
        (ι (N.coeff n) - ∑ i ∈ (Icc 1 n).attach, ι (M.coeff i.1) * rec (n - i.1) (by
          have hi1 := (Finset.mem_Icc.mp i.2).1
          have hi2 := (Finset.mem_Icc.mp i.2).2
          show n - i.1 < n; omega))
  have hz_eq (n : ℕ) :
      ι (M.coeff 0) * z n = ι (N.coeff n) - ∑ i ∈ Icc 1 n, ι (M.coeff i) * z (n - i) := by
    have hfix : z n = (ι (M.coeff 0))⁻¹ * (ι (N.coeff n) - ∑ i ∈ Icc 1 n, ι (M.coeff i) * z (n - i)) := by
      conv_lhs => dsimp only [z]; rw [WellFounded.fix_eq]
      congr 2
      exact Finset.sum_attach (Icc 1 n) (fun i ↦ ι (M.coeff i) * z (n - i))
    rw [hfix, mul_inv_cancel_left₀ hm0_F]
  have hmul_eq : ∀ n : ℕ, polySeriesMul M z n = ι (N.coeff n) := by
    intro n
    unfold polySeriesMul
    have hsplit : range (n + 1) = insert 0 (Icc 1 n) := by
      ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.sub_zero]
    change ι (M.coeff 0) * z n + ∑ i ∈ Icc 1 n, ι (M.coeff i) * z (n - i) = ι (N.coeff n)
    rw [hz_eq n]; ring
  have hpow : ∀ n : ℕ, ∃ num : R, ι ((M.coeff 0) ^ (n + 1)) * z n = ι num := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hterm : ∀ i : ℕ, ∃ a : R, i ∈ Icc 1 n →
          ι ((M.coeff 0) ^ n) * (ι (M.coeff i) * z (n - i)) = ι a := by
        intro i
        by_cases hi : i ∈ Icc 1 n
        · have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          have hin : i ≤ n := (Finset.mem_Icc.mp hi).2
          obtain ⟨b, hb⟩ := ih (n - i) (by omega)
          refine ⟨(M.coeff 0) ^ (i - 1) * M.coeff i * b, fun _ ↦ ?_⟩
          have hexp : n = (i - 1) + (n - i + 1) := by omega
          have h1 : (M.coeff 0) ^ n = (M.coeff 0) ^ (i - 1) * (M.coeff 0) ^ (n - i + 1) := by
            rw [← pow_add, ← hexp]
          calc ι ((M.coeff 0) ^ n) * (ι (M.coeff i) * z (n - i))
              = ι ((M.coeff 0) ^ (i - 1)) * ι (M.coeff i) * (ι ((M.coeff 0) ^ (n - i + 1)) * z (n - i)) := by
                rw [h1, map_mul]; ring
            _ = ι ((M.coeff 0) ^ (i - 1) * M.coeff i * b) := by rw [hb, map_mul, map_mul]
        · exact ⟨0, fun h ↦ absurd h hi⟩
      classical
      choose a ha using hterm
      refine ⟨(M.coeff 0) ^ n * N.coeff n - ∑ i ∈ Icc 1 n, a i, ?_⟩
      rw [pow_succ, map_mul, mul_assoc, hz_eq n, mul_sub, Finset.mul_sum, map_sub, map_mul, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ha i hi
  refine ⟨z, ?_, hmul_eq⟩
  intro n
  obtain ⟨num, hnum⟩ := hpow n
  exact ⟨num, (M.coeff 0) ^ (n + 1), fun hdvd ↦ hM0 (hp.dvd_of_dvd_pow hdvd), hnum⟩

/-- Helper: every finite sum of pole-free terms is pole-free. -/
private theorem series_no_pole_sum {p : R} (hp : Prime p) {ι' : Type*} (s : Finset ι')
    (f : ι' → FractionRing R)
    (hf : ∀ i ∈ s, ∃ num den : R, ¬ p ∣ den ∧
      algebraMap R (FractionRing R) den * f i = algebraMap R (FractionRing R) num) :
    ∃ num den : R, ¬ p ∣ den ∧
      algebraMap R (FractionRing R) den * (∑ i ∈ s, f i) = algebraMap R (FractionRing R) num := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0, 1, fun h ↦ hp.not_isUnit (isUnit_of_dvd_one h), by simp⟩
  | insert a s ha ih =>
    obtain ⟨n1, d1, hd1, h1⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨n2, d2, hd2, h2⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine ⟨d2 * n1 + d1 * n2, d1 * d2, fun hd ↦ (hp.dvd_or_dvd hd).elim hd1 hd2, ?_⟩
    rw [Finset.sum_insert ha, map_mul, mul_add, map_add, map_mul, map_mul]
    calc algebraMap R (FractionRing R) d1 * algebraMap R (FractionRing R) d2 * f a +
          algebraMap R (FractionRing R) d1 * algebraMap R (FractionRing R) d2 * ∑ x ∈ s, f x
        = algebraMap R (FractionRing R) d2 * (algebraMap R (FractionRing R) d1 * f a) +
          algebraMap R (FractionRing R) d1 * (algebraMap R (FractionRing R) d2 * ∑ x ∈ s, f x) := by ring
      _ = algebraMap R (FractionRing R) d2 * algebraMap R (FractionRing R) n1 +
          algebraMap R (FractionRing R) d1 * algebraMap R (FractionRing R) n2 := by rw [h1, h2]

/-- **The 6-Line Bézout Unbounded-Pole Theorem (`not_isCoprime_of_series_no_pole`):**
Over ANY UFD `R` with a prime `p : R`, if `A, B : Polynomial R` satisfy:
- `A.coeff 0 = p * a₀` with `¬ p ∣ a₀`,
- `∃ r ≥ 1, ¬ p ∣ A.coeff r`,
- `∃ z : ℕ → FractionRing R` with `SeriesNoPole p z` and `A * z = B`,
then `A` and `B` CANNOT be coprime in `(FractionRing R)[X]`! -/
theorem not_isCoprime_of_series_no_pole [IsDomain R] [UniqueFactorizationMonoid R]
    {p a₀ : R} (hp : Prime p) (ha₀ : ¬ p ∣ a₀)
    {A B : Polynomial R} (hA0 : A.coeff 0 = p * a₀)
    (hA_ndvd : ∃ r : ℕ, 1 ≤ r ∧ ¬ p ∣ A.coeff r)
    {z : ℕ → FractionRing R} (hz : SeriesNoPole p z)
    (hAz : ∀ n : ℕ, polySeriesMul A z n = algebraMap R (FractionRing R) (B.coeff n)) :
    ¬ IsCoprime (A.map (algebraMap R (FractionRing R))) (B.map (algebraMap R (FractionRing R))) := by
  classical
  let ι := algebraMap R (FractionRing R)
  have hinj : Function.Injective ι := IsFractionRing.injective R (FractionRing R)
  have hp_ne : p ≠ 0 := hp.ne_zero
  have ha₀_ne : a₀ ≠ 0 := fun h ↦ ha₀ (h ▸ dvd_zero p)
  have hpa₀_ne : p * a₀ ≠ 0 := mul_ne_zero hp_ne ha₀_ne
  have hpa₀_F : ι (p * a₀) ≠ 0 := fun h ↦ hpa₀_ne (hinj (h.trans (map_zero ι).symm))
  let r : ℕ := Nat.find hA_ndvd
  have hr_spec : 1 ≤ r ∧ ¬ p ∣ A.coeff r := Nat.find_spec hA_ndvd
  have hr_pos : 1 ≤ r := hr_spec.1
  have hr_ndvd : ¬ p ∣ A.coeff r := hr_spec.2
  have hlt_dvd : ∀ j : ℕ, j < r → p ∣ A.coeff j := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0; exact ⟨a₀, hA0⟩
    · by_contra hnd
      exact Nat.find_min hA_ndvd hj ⟨by omega, hnd⟩
  let c : ℕ → FractionRing R :=
    WellFounded.fix Nat.lt_wfRel.wf fun n rec ↦
      if hn : n = 0 then (ι (p * a₀))⁻¹
      else -(ι (p * a₀))⁻¹ * ∑ j ∈ (Icc 1 n).attach, ι (A.coeff j.1) * rec (n - j.1) (by
        have hj1 := (Finset.mem_Icc.mp j.2).1
        have hj2 := (Finset.mem_Icc.mp j.2).2
        show n - j.1 < n; omega)
  have hc0 : c 0 = (ι (p * a₀))⁻¹ := by
    dsimp only [c]; rw [WellFounded.fix_eq]; simp
  have hc_succ (n : ℕ) (hn : 1 ≤ n) :
      ι (p * a₀) * c n = - ∑ j ∈ Icc 1 n, ι (A.coeff j) * c (n - j) := by
    have hn0 : n ≠ 0 := by omega
    have hfix : c n = -(ι (p * a₀))⁻¹ * ∑ j ∈ Icc 1 n, ι (A.coeff j) * c (n - j) := by
      conv_lhs => dsimp only [c]; rw [WellFounded.fix_eq]
      simp only [hn0, ↓reduceDIte]
      congr 1
      exact Finset.sum_attach (Icc 1 n) (fun j ↦ ι (A.coeff j) * c (n - j))
    rw [hfix, ← mul_assoc, mul_neg, mul_inv_cancel₀ hpa₀_F, neg_one_mul]
  have hAc (n : ℕ) : polySeriesMul A c n = if n = 0 then 1 else 0 := by
    unfold polySeriesMul
    by_cases hn0 : n = 0
    · subst hn0
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.sub_zero, ↓reduceIte]
      change ι (A.coeff 0) * c 0 = 1
      rw [hA0, hc0, mul_inv_cancel₀ hpa₀_F]
    · have hsplit : range (n + 1) = insert 0 (Icc 1 n) := by
        ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp), Nat.sub_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hn0)]
      change ι (A.coeff 0) * c n + ∑ j ∈ Icc 1 n, ι (A.coeff j) * c (n - j) = 0
      rw [hA0, hc_succ n (by omega)]; ring
  -- Key valuation induction: for every `n`, `(p ^ (n / r + 1) * a₀ ^ (n + 1)) * c n = ι (num n)`
  -- AND whenever `r ∣ n`, `¬ p ∣ num n`!
  have hval : ∀ n : ℕ, ∃ num : R,
      ι (p ^ (n / r + 1) * a₀ ^ (n + 1)) * c n = ι num ∧ (r ∣ n → ¬ p ∣ num) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn0 : n = 0
      · subst hn0
        refine ⟨1, ?_, fun _ h ↦ hp.not_isUnit (isUnit_of_dvd_one h)⟩
        simp only [Nat.zero_div, zero_add, pow_one, map_one]
        rw [hc0, mul_inv_cancel₀ hpa₀_F]
      · have hn1 : 1 ≤ n := by omega
        have hterm : ∀ j : ℕ, ∃ t : R,
            (j ∈ Icc 1 n → ι (p ^ (n / r) * a₀ ^ n) * (ι (A.coeff j) * c (n - j)) = ι t) ∧
            (j ∈ Icc 1 n → r ∣ n → j ≠ r → p ∣ t) ∧
            (j ∈ Icc 1 n → r ∣ n → j = r → ¬ p ∣ t) := by
          intro j
          by_cases hj : j ∈ Icc 1 n
          · have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
            have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
            obtain ⟨m, hm_eq, hm_ndvd⟩ := ih (n - j) (by omega)
            by_cases hjlt : j < r
            · obtain ⟨a', ha'⟩ := hlt_dvd j hjlt
              have hle_div : (n - j) / r ≤ n / r := Nat.div_le_div_right (Nat.sub_le n j)
              refine ⟨a' * p ^ (n / r - (n - j) / r) * a₀ ^ (j - 1) * m, fun _ ↦ ?_, fun _ hdiv _ ↦ ?_, fun _ _ hjeq ↦ by omega⟩
              · have hexp_p : n / r + 1 = (n / r - (n - j) / r) + ((n - j) / r + 1) := by omega
                have hexp_a : n = (j - 1) + (n - j + 1) := by omega
                have hp1 : p ^ (n / r) * p = p ^ (n / r + 1) := by rw [pow_succ]
                have hp2 : p ^ (n / r + 1) = p ^ (n / r - (n - j) / r) * p ^ ((n - j) / r + 1) := by
                  rw [← pow_add, ← hexp_p]
                have ha2 : a₀ ^ n = a₀ ^ (j - 1) * a₀ ^ (n - j + 1) := by
                  rw [← pow_add, ← hexp_a]
                calc ι (p ^ (n / r) * a₀ ^ n) * (ι (A.coeff j) * c (n - j))
                    = ι (p ^ (n / r) * a₀ ^ n) * (ι (p * a') * c (n - j)) := by rw [ha']
                  _ = ι (p ^ (n / r) * p) * ι (a₀ ^ n) * ι a' * c (n - j) := by simp only [map_mul]; ring
                  _ = ι (p ^ (n / r - (n - j) / r) * p ^ ((n - j) / r + 1)) *
                        ι (a₀ ^ (j - 1) * a₀ ^ (n - j + 1)) * ι a' * c (n - j) := by rw [hp1, hp2, ha2]
                  _ = ι (a' * p ^ (n / r - (n - j) / r) * a₀ ^ (j - 1)) *
                        (ι (p ^ ((n - j) / r + 1) * a₀ ^ (n - j + 1)) * c (n - j)) := by simp only [map_mul]; ring
                  _ = ι (a' * p ^ (n / r - (n - j) / r) * a₀ ^ (j - 1) * m) := by rw [hm_eq, ← map_mul]
              · obtain ⟨k, rfl⟩ := hdiv
                have hk1 : 1 ≤ k := by
                  by_contra h0
                  have hk0 : k = 0 := by omega
                  exact hn0 (by rw [hk0, mul_zero])
                have hq1 : r * k / r = k := Nat.mul_div_cancel_left k (by omega)
                have hq2 : (r * k - j) / r < k := by
                  have hlt' : r * k - j < k * r := by rw [mul_comm k r]; omega
                  exact (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mpr hlt'
                have hpos : 1 ≤ r * k / r - (r * k - j) / r := by omega
                have hpd : p ∣ p ^ (r * k / r - (r * k - j) / r) := dvd_pow_self p (by omega)
                exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpd _) _) _
            · have hle_div : (n - j) / r + 1 ≤ n / r := by
                have h1 : n - j ≤ n - r := Nat.sub_le_sub_left (by omega) n
                have h2 : (n - j) / r ≤ (n - r) / r := Nat.div_le_div_right h1
                have h3 : (n - r) / r + 1 = n / r := by
                  have hsub : n = (n - r) + r := by omega
                  conv_rhs => rw [hsub]
                  rw [Nat.add_div_right _ (by omega)]
                omega
              refine ⟨A.coeff j * p ^ (n / r - ((n - j) / r + 1)) * a₀ ^ (j - 1) * m, fun _ ↦ ?_, fun _ hdiv hjne ↦ ?_, fun _ hdiv hjeq ↦ ?_⟩
              · have hexp_p : n / r = (n / r - ((n - j) / r + 1)) + ((n - j) / r + 1) := by omega
                have hexp_a : n = (j - 1) + (n - j + 1) := by omega
                have hp2 : p ^ (n / r) = p ^ (n / r - ((n - j) / r + 1)) * p ^ ((n - j) / r + 1) := by
                  rw [← pow_add, ← hexp_p]
                have ha2 : a₀ ^ n = a₀ ^ (j - 1) * a₀ ^ (n - j + 1) := by
                  rw [← pow_add, ← hexp_a]
                calc ι (p ^ (n / r) * a₀ ^ n) * (ι (A.coeff j) * c (n - j))
                    = ι (A.coeff j * p ^ (n / r - ((n - j) / r + 1)) * a₀ ^ (j - 1)) *
                        (ι (p ^ ((n - j) / r + 1) * a₀ ^ (n - j + 1)) * c (n - j)) := by
                      rw [hp2, ha2]; simp only [map_mul]; ring
                  _ = ι (A.coeff j * p ^ (n / r - ((n - j) / r + 1)) * a₀ ^ (j - 1) * m) := by
                      rw [hm_eq, ← map_mul]
              · have hjgt : r < j := by omega
                obtain ⟨k, rfl⟩ := hdiv
                have hq1 : r * k / r = k := Nat.mul_div_cancel_left k (by omega)
                have hk2 : 2 ≤ k := by
                  by_contra hlt2
                  have hk1 : k ≤ 1 := by omega
                  have : r * k ≤ r := by nlinarith
                  omega
                have hq2 : (r * k - j) / r < k - 1 := by
                  have hdist : r * (k - 1) = r * k - r := by
                    rw [Nat.mul_sub_left_distrib, mul_one]
                  have hlt' : r * k - j < (k - 1) * r := by rw [mul_comm (k - 1) r, hdist]; omega
                  exact (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mpr hlt'
                have hpos : 1 ≤ r * k / r - ((r * k - j) / r + 1) := by omega
                have hpd : p ∣ p ^ (r * k / r - ((r * k - j) / r + 1)) := dvd_pow_self p (by omega)
                exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpd _) _) _
              · subst hjeq
                have hdiv_sub : r ∣ (n - r) := by
                  obtain ⟨k, rfl⟩ := hdiv
                  refine ⟨k - 1, ?_⟩
                  rw [Nat.mul_sub_left_distrib, mul_one]
                have hq_eq : (n - r) / r + 1 = n / r := by
                  have hsub : n = (n - r) + r := by omega
                  conv_rhs => rw [hsub]
                  rw [Nat.add_div_right _ (by omega)]
                have hq0 : n / r - ((n - r) / r + 1) = 0 := by omega
                rw [hq0, pow_zero, mul_one]
                intro hdvd
                rcases hp.dvd_or_dvd hdvd with h1 | h2
                · rcases hp.dvd_or_dvd h1 with h1a | h1b
                  · exact hr_ndvd h1a
                  · exact ha₀ (hp.dvd_of_dvd_pow h1b)
                · exact hm_ndvd hdiv_sub h2
          · exact ⟨0, fun h ↦ absurd h hj, fun h ↦ absurd h hj, fun h ↦ absurd h hj⟩
        choose t ht_eq ht_ne ht_r using hterm
        refine ⟨- ∑ j ∈ Icc 1 n, t j, ?_, ?_⟩
        · rw [pow_succ, pow_succ]
          calc ι (p ^ (n / r) * p * (a₀ ^ n * a₀)) * c n
              = ι (p ^ (n / r) * a₀ ^ n) * (ι (p * a₀) * c n) := by simp only [map_mul]; ring
            _ = ι (p ^ (n / r) * a₀ ^ n) * (- ∑ j ∈ Icc 1 n, ι (A.coeff j) * c (n - j)) := by rw [hc_succ n hn1]
            _ = - ∑ j ∈ Icc 1 n, ι (p ^ (n / r) * a₀ ^ n) * (ι (A.coeff j) * c (n - j)) := by
                rw [mul_neg, Finset.mul_sum]
            _ = ι (- ∑ j ∈ Icc 1 n, t j) := by
                rw [map_neg, map_sum]; congr 1
                refine Finset.sum_congr rfl fun j hj ↦ ht_eq j hj
        · intro hdiv hpd
          have hpd' : p ∣ ∑ j ∈ Icc 1 n, t j := dvd_neg.mp hpd
          have hr_le : r ≤ n := by
            obtain ⟨k, rfl⟩ := hdiv
            have hk1 : 1 ≤ k := by
              by_contra h0
              have hk0 : k = 0 := by omega
              exact hn0 (by rw [hk0, mul_zero])
            nlinarith
          have hr_mem : r ∈ Icc 1 n := Finset.mem_Icc.mpr ⟨hr_pos, hr_le⟩
          rw [← Finset.add_sum_erase (Icc 1 n) t hr_mem] at hpd'
          have hrest : p ∣ ∑ j ∈ (Icc 1 n).erase r, t j :=
            Finset.dvd_sum fun j hj ↦
              ht_ne j (Finset.mem_of_mem_erase hj) hdiv (Finset.ne_of_mem_erase hj)
          have htr : p ∣ t r := (dvd_add_left hrest).mp hpd'
          exact ht_r r hr_mem hdiv rfl htr
  -- Now assume for contradiction `IsCoprime (A.map ι) (B.map ι)`!
  rintro ⟨U_F, V_F, hbez⟩
  have hclear (P_F : Polynomial (FractionRing R)) :
      ∃ (d : R) (P_R : Polynomial R), d ≠ 0 ∧ P_R.map ι = Polynomial.C (ι d) * P_F := by
    let S := P_F.support
    have hcoeff : ∀ i : ℕ, ∃ (n d : R), d ≠ 0 ∧ (i ∈ S → ι d * P_F.coeff i = ι n) := by
      intro i
      by_cases hi : i ∈ S
      · obtain ⟨⟨n, d⟩, hd⟩ := IsLocalization.surj (nonZeroDivisors R) (P_F.coeff i)
        refine ⟨n, d.1, mem_nonZeroDivisors_iff_ne_zero.mp d.2, fun _ ↦ ?_⟩
        simpa [mul_comm] using hd
      · exact ⟨0, 1, one_ne_zero, fun h ↦ absurd h hi⟩
    choose n d hd hnd using hcoeff
    let D : R := ∏ i ∈ S, d i
    have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i
    refine ⟨D, ∑ i ∈ S, Polynomial.monomial i ((∏ j ∈ S.erase i, d j) * n i), hD_ne, ?_⟩
    ext i
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, map_sum]
    by_cases hi : i ∈ S
    · rw [Finset.sum_eq_single_of_mem i hi (fun j _ hji ↦ by simp [hji])]
      simp only [Finsupp.single_eq_same, map_mul]
      have hDsplit : D = (∏ j ∈ S.erase i, d j) * d i := by
        rw [mul_comm]; exact (Finset.mul_prod_erase S d hi).symm
      rw [hDsplit, map_mul, mul_assoc, hnd i hi]
    · have h0 : P_F.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
      rw [h0, mul_zero]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
      simp [hji]
  obtain ⟨dU, U, hdU, hU⟩ := hclear U_F
  obtain ⟨dV, V, hdV, hV⟩ := hclear V_F
  let D : R := dU * dV
  have hD_ne : D ≠ 0 := mul_ne_zero hdU hdV
  let U' : Polynomial R := Polynomial.C dV * U
  let V' : Polynomial R := Polynomial.C dU * V
  have hUV : U' * A + V' * B = Polynomial.C D := by
    have hmap : (U' * A + V' * B).map ι = (Polynomial.C D).map ι := by
      simp only [U', V', D, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hU, hV, map_mul]
      calc Polynomial.C (ι dV) * (Polynomial.C (ι dU) * U_F) * A.map ι +
            Polynomial.C (ι dU) * (Polynomial.C (ι dV) * V_F) * B.map ι
          = Polynomial.C (ι dU) * Polynomial.C (ι dV) * (U_F * A.map ι + V_F * B.map ι) := by ring
        _ = Polynomial.C (ι dU) * Polynomial.C (ι dV) := by rw [hbez, mul_one]
    exact Polynomial.map_injective ι hinj hmap
  have hBc (m : ℕ) : polySeriesMul B c m = z m := by
    have h1 : polySeriesMul B c m = ∑ i ∈ range (m + 1), polySeriesMul A z i * c (m - i) := by
      rw [polySeriesMul]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [hAz i]
    have h2 : (∑ i ∈ range (m + 1), polySeriesMul A z i * c (m - i)) =
        ∑ j ∈ range (m + 1), z j * polySeriesMul A c (m - j) := by
      unfold polySeriesMul
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      have hL : (∑ i ∈ range (m + 1), ∑ a ∈ range (i + 1), ι (A.coeff a) * z (i - a) * c (m - i)) =
          ∑ t ∈ (range (m + 1) ×ˢ range (m + 1)).filter (fun t ↦ t.1 + t.2 ≤ m),
            ι (A.coeff t.1) * z t.2 * c (m - (t.1 + t.2)) := by
        rw [Finset.sum_sigma']
        refine Finset.sum_bij (fun x _ ↦ (x.2, x.1 - x.2)) ?_ ?_ ?_ ?_
        · intro ⟨i, a⟩ hx; simp only [Finset.mem_sigma, Finset.mem_range] at hx
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
        · intro ⟨i₁, a₁⟩ h1 ⟨i₂, a₂⟩ h2 heq
          simp only [Finset.mem_sigma, Finset.mem_range] at h1 h2
          have ha : a₁ = a₂ := congrArg Prod.fst heq
          have hb : i₁ - a₁ = i₂ - a₂ := congrArg Prod.snd heq
          have hi : i₁ = i₂ := by omega
          exact Sigma.ext hi (by subst hi; exact heq_of_eq ha)
        · intro ⟨a, b⟩ h; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
          exact ⟨⟨a + b, a⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, by ext <;> simp⟩
        · intro ⟨i, a⟩ hx; simp only [Finset.mem_sigma, Finset.mem_range] at hx
          have : a + (i - a) = i := by omega
          rw [this]
      have hR : (∑ b ∈ range (m + 1), ∑ a ∈ range (m - b + 1), z b * (ι (A.coeff a) * c (m - b - a))) =
          ∑ t ∈ (range (m + 1) ×ˢ range (m + 1)).filter (fun t ↦ t.1 + t.2 ≤ m),
            ι (A.coeff t.1) * z t.2 * c (m - (t.1 + t.2)) := by
        rw [Finset.sum_sigma']
        refine Finset.sum_bij (fun x _ ↦ (x.2, x.1)) ?_ ?_ ?_ ?_
        · intro ⟨b, a⟩ hx; simp only [Finset.mem_sigma, Finset.mem_range] at hx
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega
        · intro ⟨b₁, a₁⟩ _ ⟨b₂, a₂⟩ _ heq
          have ha := congrArg Prod.fst heq; have hb := congrArg Prod.snd heq
          subst ha; subst hb; rfl
        · intro ⟨a, b⟩ h; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at h
          exact ⟨⟨b, a⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, rfl⟩
        · intro ⟨b, a⟩ _
          have : m - b - a = m - (a + b) := by omega
          rw [this]; ring
      exact hL.trans hR.symm
    rw [h1, h2, Finset.sum_eq_single_of_mem m (Finset.mem_range.mpr (Nat.lt_succ_self m))]
    · simp [hAc 0]
    · intro j hj hjm
      have hne : m - j ≠ 0 := by have := Finset.mem_range.mp hj; omega
      simp [hAc (m - j), hne]
  have hDc_nopole (n : ℕ) : ∃ num den : R, ¬ p ∣ den ∧ ι den * (ι D * c n) = ι num := by
    have hC := congrArg (fun P ↦ polySeriesMul P c n) hUV
    rw [polySeriesMul_add, polySeriesMul_mul, polySeriesMul_mul, polySeriesMul_C] at hC
    have hUterm : (∑ i ∈ range (n + 1), ι (U'.coeff i) * polySeriesMul A c (n - i)) = ι (U'.coeff n) := by
      rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (Nat.lt_succ_self n))]
      · simp [hAc 0]
      · intro i hi hin
        have hne : n - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
        simp [hAc (n - i), hne]
    have hEq2 : ι D * c n = ι (U'.coeff n) + ∑ i ∈ range (n + 1), ι (V'.coeff i) * z (n - i) := by
      rw [← hC, hUterm]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by rw [hBc (n - i)]
    rw [hEq2]
    obtain ⟨numS, denS, hdenS, hS⟩ := series_no_pole_sum hp (range (n + 1))
      (fun i ↦ ι (V'.coeff i) * z (n - i)) fun i _ ↦ by
        obtain ⟨num', den', hden', hm'⟩ := hz (n - i)
        refine ⟨V'.coeff i * num', den', hden', ?_⟩
        rw [map_mul]
        calc ι den' * (ι (V'.coeff i) * z (n - i))
            = ι (V'.coeff i) * (ι den' * z (n - i)) := by ring
          _ = ι (V'.coeff i) * ι num' := by rw [hm']
    refine ⟨denS * U'.coeff n + numS, denS, hdenS, ?_⟩
    rw [mul_add, map_add, map_mul, hS]
  have hex_k : ∃ k : ℕ, ¬ p ^ (k + 1) ∣ D := by
    let _ : NormalizationMonoid R := UniqueFactorizationMonoid.strongNormalizationMonoid.toNormalizationMonoid
    refine ⟨(UniqueFactorizationMonoid.normalizedFactors D).card, fun hdvd ↦ ?_⟩
    obtain ⟨q, hq⟩ := hdvd
    have hq_ne : q ≠ 0 := fun h0 ↦ hD_ne (by rw [hq, h0, mul_zero])
    have hp_pow_ne : p ^ ((UniqueFactorizationMonoid.normalizedFactors D).card + 1) ≠ 0 := pow_ne_zero _ hp_ne
    have hnf := UniqueFactorizationMonoid.normalizedFactors_mul hp_pow_ne hq_ne
    rw [← hq, UniqueFactorizationMonoid.normalizedFactors_pow] at hnf
    have hcard := congrArg Multiset.card hnf
    rw [Multiset.card_add, Multiset.card_nsmul] at hcard
    have hp_card : (UniqueFactorizationMonoid.normalizedFactors p).card = 1 := by
      rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hp.irreducible, Multiset.card_singleton]
    rw [hp_card, mul_one] at hcard
    omega
  obtain ⟨k, hk⟩ := hex_k
  obtain ⟨num, hnum_eq, hnum_ndvd⟩ := hval (k * r)
  have hkr_div : r ∣ k * r := dvd_mul_left r k
  have hnum_nd : ¬ p ∣ num := hnum_ndvd hkr_div
  have hkr_quo : k * r / r = k := Nat.mul_div_cancel k (by omega)
  rw [hkr_quo] at hnum_eq
  obtain ⟨num', den, hden_nd, hden_eq⟩ := hDc_nopole (k * r)
  have hR_eq : den * D * num = p ^ (k + 1) * a₀ ^ (k * r + 1) * num' := by
    apply hinj
    simp only [map_mul, map_pow]
    calc ι den * ι D * ι num
        = ι den * ι D * (ι (p ^ (k + 1) * a₀ ^ (k * r + 1)) * c (k * r)) := by rw [hnum_eq]
      _ = ι (p ^ (k + 1) * a₀ ^ (k * r + 1)) * (ι den * (ι D * c (k * r))) := by ring
      _ = ι (p ^ (k + 1) * a₀ ^ (k * r + 1)) * ι num' := by rw [hden_eq]
      _ = ι p ^ (k + 1) * ι a₀ ^ (k * r + 1) * ι num' := by simp only [map_mul, map_pow]
  have hdvd_prod : p ^ (k + 1) ∣ den * D * num :=
    ⟨a₀ ^ (k * r + 1) * num', by rw [hR_eq]; ring⟩
  have hcancel : ∀ m : ℕ, ∀ x y : R, ¬ p ∣ x → p ^ m ∣ x * y → p ^ m ∣ y := by
    intro m
    induction m with
    | zero => intro _ _ _ _; simp
    | succ m ih =>
      intro x y hx hmul
      have hp_div : p ∣ x * y := (dvd_pow_self p (Nat.succ_ne_zero m)).trans hmul
      have hp_y : p ∣ y := (hp.dvd_or_dvd hp_div).resolve_left hx
      obtain ⟨y', rfl⟩ := hp_y
      have hmul' : p ^ m ∣ x * y' := by
        obtain ⟨q, hq⟩ := hmul
        refine ⟨q, ?_⟩
        apply mul_left_cancel₀ hp_ne
        calc p * (x * y') = x * (p * y') := by ring
          _ = p ^ (m + 1) * q := hq
          _ = p * (p ^ m * q) := by rw [pow_succ']; ring
      obtain ⟨q', hq'⟩ := ih x y' hx hmul'
      exact ⟨q', by rw [pow_succ', mul_assoc, ← hq']⟩
  have hdvd1 : p ^ (k + 1) ∣ den * D := hcancel (k + 1) num (den * D) hnum_nd (by rwa [mul_comm])
  have hdvd2 : p ^ (k + 1) ∣ D := hcancel (k + 1) den D hden_nd hdvd1
  exact hk hdvd2

end BezoutPole

end IntegrableSystems.BHCC.GlobalO1LevelInf
