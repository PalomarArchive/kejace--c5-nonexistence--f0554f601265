module

public import IntegrableSystems.BHCC.Quadric.OneStepSetup
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.CharZero.Infinite

/-!
# Normal-form reduction for the one-step shifted-product branch (`ONE`)

This module proves `constGrad_and_exists_L_ne_zero`, establishing that every irreducible
multiaffine quadric `P` on the ordered four-cube with `Consistent5 (polyFn P)` and the
one-step Hamming-layer form `IsOneStepLayerForm P a b c d` has:
1. a constant lower gradient `g_v ∈ K` (`∀ v, gE P a b c d v = toE (g v)`),
2. at least one nonzero first upper slope `L_i ≠ 0`, and
3. either first-slope span at least two, or a nonzero singleton block `M₁ ≠ 0`.

The proof combines:
* Rank ≥ 2 common-root reduction (`docs/conjectures/o1-one-step-common-root-reduction.md` §§2–3),
* Rank-1 nonzero-singleton-block constant-gradient theorem
  (`docs/conjectures/o1-one-step-orientation-refinement.md` §3),
* Zero-singleton-block collapse (`docs/conjectures/o1-one-step-zero-singleton-block.md` §§2–5),
* Zero-pivot exclusion (`docs/conjectures/o1-one-step-zero-pivot-exclusion.md` §§2–6,
  using irreducibility of `P` directly at `N = 0`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.Quadric.OneStep

open Cube MvPolynomial Function

/-! ### Section 1: Algebraic helpers and linear-form cross-multiplication -/

section Helpers

variable {K : Type*} [Field K]

private theorem mvCoeff_zero {σ R : Type*} [CommSemiring R] (m : σ →₀ ℕ) :
    (0 : MvPolynomial σ R).coeff m = 0 := rfl

private theorem mvCoeff_add {σ R : Type*} [CommSemiring R] (p q : MvPolynomial σ R) (m : σ →₀ ℕ) :
    (p + q).coeff m = p.coeff m + q.coeff m :=
  map_add (MvPolynomial.lcoeff R m) p q

private theorem weight_insertNth_true (i : Fin 5) (v : Vertex 4) :
    weight (Fin.insertNth i true v : Vertex 5) = weight v + 1 := by
  revert i v; decide

private theorem weight_insertNth_false (i : Fin 5) (v : Vertex 4) :
    weight (Fin.insertNth i false v : Vertex 5) = weight v := by
  revert i v; decide

theorem toE_ne_zero {x : K} (hx : x ≠ 0) : toE x ≠ (0 : LayerField K) := fun h ↦
  hx (toE_injective (by simpa using h))

/-- Any cube root of unity `ζ^2 + ζ + 1 = 0` in `LayerField K` over an infinite field `K`
lies in `K`. -/
theorem exists_toE_of_cubeRoot [Infinite K] {ζ : LayerField K} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ∃ z : K, ζ = toE z := by
  obtain ⟨f, g, hg, hfg⟩ := IsFractionRing.div_surjective (A := LayerRing K) ζ
  have hg0 : g ≠ 0 := nonZeroDivisors.ne_zero hg
  have hgE : algebraMap (LayerRing K) (LayerField K) g ≠ 0 := fun h ↦
    hg0 (IsFractionRing.injective (LayerRing K) (LayerField K) (by simpa using h))
  have hpoly : f ^ 2 + f * g + g ^ 2 = 0 := by
    apply IsFractionRing.injective (LayerRing K) (LayerField K)
    rw [map_zero, map_add, map_add, map_pow, map_mul, map_pow]
    have hmul : (algebraMap (LayerRing K) (LayerField K) f) ^ 2 +
        algebraMap (LayerRing K) (LayerField K) f * algebraMap (LayerRing K) (LayerField K) g +
        (algebraMap (LayerRing K) (LayerField K) g) ^ 2 =
        (ζ ^ 2 + ζ + 1) * (algebraMap (LayerRing K) (LayerField K) g) ^ 2 := by
      rw [← hfg]
      field_simp [hgE]
    rw [hmul, hζ, zero_mul]
  have hex : ∃ x : Fin 4 → K, MvPolynomial.eval x g ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hg0
    apply MvPolynomial.funext
    intro x
    simpa using hall x
  obtain ⟨x, hxg⟩ := hex
  set z : K := MvPolynomial.eval x f / MvPolynomial.eval x g
  have hev := congrArg (MvPolynomial.eval x) hpoly
  simp only [map_add, map_pow, map_mul, map_zero] at hev
  have hz : z ^ 2 + z + 1 = 0 := by
    dsimp only [z]
    field_simp [hxg]
    linear_combination hev
  have hfac : (ζ - toE z) * (ζ - toE (z ^ 2)) = 0 := by
    have hzsum : z + z ^ 2 = -1 := by linear_combination hz
    have hzprod : z * z ^ 2 = 1 := by linear_combination (z - 1) * hz
    calc (ζ - toE z) * (ζ - toE (z ^ 2))
        = ζ ^ 2 - toE (z + z ^ 2) * ζ + toE (z * z ^ 2) := by
          simp only [map_add, map_mul]; ring
      _ = ζ ^ 2 + ζ + 1 := by rw [hzsum, hzprod, map_neg, map_one]; ring
      _ = 0 := hζ
  rcases mul_eq_zero.mp hfac with h1 | h2
  · exact ⟨z, sub_eq_zero.mp h1⟩
  · exact ⟨z ^ 2, sub_eq_zero.mp h2⟩

theorem LForm_add (g h₁ h₂ : Vertex 4 → LayerField K) (i : Fin 5) :
    LForm g (fun v ↦ h₁ v + h₂ v) i = LForm g h₁ i + LForm g h₂ i := by
  simp only [LForm, map_add, add_mul, Finset.sum_add_distrib]

theorem LForm_smul (g h : Vertex 4 → LayerField K) (s : LayerField K) (i : Fin 5) :
    LForm g (fun v ↦ s * h v) i = C s * LForm g h i := by
  simp only [LForm, map_mul, mul_assoc, Finset.mul_sum]

/-- Predicate for a homogeneous linear form in `DevRing K`. -/
def IsLinearDevForm (p : DevRing K) : Prop :=
  ∃ c : Cube.InitialVertex 4 → LayerField K, p = ∑ M, C (c M) * X M

theorem LForm_isLinearDevForm (g h : Vertex 4 → LayerField K) (i : Fin 5) :
    IsLinearDevForm (LForm g h i) :=
  ⟨fun M ↦ (LForm g h i).coeff (Finsupp.single M 1), LForm_eq_sum_single g h i⟩

theorem IsLinearDevForm.sub {p q : DevRing K} (hp : IsLinearDevForm p) (hq : IsLinearDevForm q) :
    IsLinearDevForm (p - q) := by
  obtain ⟨cp, rfl⟩ := hp
  obtain ⟨cq, rfl⟩ := hq
  refine ⟨fun M ↦ cp M - cq M, ?_⟩
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun M _ ↦ by rw [map_sub, sub_mul]

theorem IsLinearDevForm.C_mul {p : DevRing K} (t : LayerField K) (hp : IsLinearDevForm p) :
    IsLinearDevForm (C t * p) := by
  obtain ⟨cp, rfl⟩ := hp
  refine ⟨fun M ↦ t * cp M, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ ↦ by rw [map_mul, mul_assoc]

theorem IsLinearDevForm.eq_sum_single {p : DevRing K} (hp : IsLinearDevForm p) :
    p = ∑ M : Cube.InitialVertex 4, C (p.coeff (Finsupp.single M 1)) * X M := by
  classical
  obtain ⟨c, rfl⟩ := hp
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  congr 1
  rw [coeff_sum, Finset.sum_eq_single M]
  · simp
  · intro N _ hNM
    rw [coeff_C_mul, coeff_X]
    have hne : Finsupp.single N (1 : ℕ) ≠ Finsupp.single M 1 := fun he ↦ by
      have h1 := congrArg (fun f : Cube.InitialVertex 4 →₀ ℕ ↦ f M) he
      rw [Finsupp.single_eq_of_ne (Ne.symm hNM), Finsupp.single_eq_same] at h1
      exact zero_ne_one h1
    simp [hne]
  · intro hm; exact absurd (Finset.mem_univ M) hm

theorem IsLinearDevForm.coeff_mul_single_two {p q : DevRing K}
    (hp : IsLinearDevForm p) (hq : IsLinearDevForm q) (u : Cube.InitialVertex 4) :
    (p * q).coeff (Finsupp.single u 2) =
      p.coeff (Finsupp.single u 1) * q.coeff (Finsupp.single u 1) := by
  classical
  conv_lhs => rw [hp.eq_sum_single, hq.eq_sum_single, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simp only [coeff_sum]
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single u]
    · have hmon : (C (p.coeff (Finsupp.single u 1)) * X u) *
          (C (q.coeff (Finsupp.single u 1)) * X u : DevRing K) =
          monomial (Finsupp.single u 2)
            (p.coeff (Finsupp.single u 1) * q.coeff (Finsupp.single u 1)) := by
        rw [show (C (p.coeff (Finsupp.single u 1)) * X u) *
              (C (q.coeff (Finsupp.single u 1)) * X u : DevRing K) =
              C (p.coeff (Finsupp.single u 1) * q.coeff (Finsupp.single u 1)) * (X u * X u) by
            rw [map_mul]; ring,
          X, monomial_mul_monomial, mul_one, ← Finsupp.single_add, C_mul_monomial, mul_one]
      rw [hmon, coeff_monomial, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · intro w _ hwu
      have hmon : (C (p.coeff (Finsupp.single u 1)) * X u) *
          (C (q.coeff (Finsupp.single w 1)) * X w : DevRing K) =
          monomial (Finsupp.single u 1 + Finsupp.single w 1)
            (p.coeff (Finsupp.single u 1) * q.coeff (Finsupp.single w 1)) := by
        rw [show (C (p.coeff (Finsupp.single u 1)) * X u) *
              (C (q.coeff (Finsupp.single w 1)) * X w : DevRing K) =
              C (p.coeff (Finsupp.single u 1) * q.coeff (Finsupp.single w 1)) * (X u * X w) by
            rw [map_mul]; ring,
          X, X, monomial_mul_monomial, mul_one, C_mul_monomial, mul_one]
      rw [hmon, coeff_monomial]
      have hne : Finsupp.single u (1 : ℕ) + Finsupp.single w 1 ≠ Finsupp.single u 2 := fun h ↦ by
        have h1 := congrArg (fun f : Cube.InitialVertex 4 →₀ ℕ ↦ f w) h
        simp [hwu] at h1
      simp [hne]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  · intro v _ hvu
    apply Finset.sum_eq_zero; intro w _
    have hmon : (C (p.coeff (Finsupp.single v 1)) * X v) *
        (C (q.coeff (Finsupp.single w 1)) * X w : DevRing K) =
        monomial (Finsupp.single v 1 + Finsupp.single w 1)
          (p.coeff (Finsupp.single v 1) * q.coeff (Finsupp.single w 1)) := by
      rw [show (C (p.coeff (Finsupp.single v 1)) * X v) *
            (C (q.coeff (Finsupp.single w 1)) * X w : DevRing K) =
            C (p.coeff (Finsupp.single v 1) * q.coeff (Finsupp.single w 1)) * (X v * X w) by
          rw [map_mul]; ring,
        X, X, monomial_mul_monomial, mul_one, C_mul_monomial, mul_one]
    rw [hmon, coeff_monomial]
    have hne : Finsupp.single v (1 : ℕ) + Finsupp.single w 1 ≠ Finsupp.single u 2 := fun h ↦ by
      have h1 := congrArg (fun f : Cube.InitialVertex 4 →₀ ℕ ↦ f v) h
      simp [hvu] at h1
    simp [hne]
  · intro hu; exact absurd (Finset.mem_univ u) hu

theorem IsLinearDevForm.coeff_mul_single_add {p q : DevRing K}
    (hp : IsLinearDevForm p) (hq : IsLinearDevForm q)
    {u v : Cube.InitialVertex 4} (huv : u ≠ v) :
    (p * q).coeff (Finsupp.single u 1 + Finsupp.single v 1) =
      p.coeff (Finsupp.single u 1) * q.coeff (Finsupp.single v 1) +
      p.coeff (Finsupp.single v 1) * q.coeff (Finsupp.single u 1) := by
  classical
  conv_lhs => rw [hp.eq_sum_single, hq.eq_sum_single, Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  simp only [coeff_sum]
  have hterm (a b : Cube.InitialVertex 4) :
      ((C (p.coeff (Finsupp.single a 1)) * X a) *
        (C (q.coeff (Finsupp.single b 1)) * X b : DevRing K)).coeff
          (Finsupp.single u 1 + Finsupp.single v 1) =
      if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then
        p.coeff (Finsupp.single a 1) * q.coeff (Finsupp.single b 1)
      else 0 := by
    have hmon : (C (p.coeff (Finsupp.single a 1)) * X a) *
        (C (q.coeff (Finsupp.single b 1)) * X b : DevRing K) =
        monomial (Finsupp.single a 1 + Finsupp.single b 1)
          (p.coeff (Finsupp.single a 1) * q.coeff (Finsupp.single b 1)) := by
      rw [show (C (p.coeff (Finsupp.single a 1)) * X a) *
            (C (q.coeff (Finsupp.single b 1)) * X b : DevRing K) =
            C (p.coeff (Finsupp.single a 1) * q.coeff (Finsupp.single b 1)) * (X a * X b) by
          rw [map_mul]; ring,
        X, X, monomial_mul_monomial, mul_one, C_mul_monomial, mul_one]
    rw [hmon, coeff_monomial]
    have hiff : Finsupp.single a (1 : ℕ) + Finsupp.single b 1 =
        Finsupp.single u 1 + Finsupp.single v 1 ↔ (a = u ∧ b = v) ∨ (a = v ∧ b = u) := by
      constructor
      · intro heq
        have ha := congrArg (fun f : Cube.InitialVertex 4 →₀ ℕ ↦ f a) heq
        by_cases hau : a = u
        · subst hau
          left; refine ⟨rfl, ?_⟩
          have hv := congrArg (fun f : Cube.InitialVertex 4 →₀ ℕ ↦ f v) heq
          by_contra hbv
          simp [Ne.symm huv, Ne.symm hbv] at hv
        · by_cases hav : a = v
          · subst hav
            right; refine ⟨rfl, ?_⟩
            have hu' := congrArg (fun f : Cube.InitialVertex 4 →₀ ℕ ↦ f u) heq
            by_contra hbu
            simp [huv, Ne.symm hbu] at hu'
          · simp [hau, hav] at ha
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · rfl
        · exact add_comm _ _
    by_cases hcond : (a = u ∧ b = v) ∨ (a = v ∧ b = u)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hcond) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hcond h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hcond,
        ite_eq_right_iff.mpr fun h ↦ absurd h hcond]
  simp_rw [hterm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩)]
  have h1 : ∑ b : Cube.InitialVertex 4,
      (if (u = u ∧ b = v) ∨ (u = v ∧ b = u) then
        p.coeff (Finsupp.single u 1) * q.coeff (Finsupp.single b 1) else 0) =
      p.coeff (Finsupp.single u 1) * q.coeff (Finsupp.single v 1) := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro b _ hbv; simp [hbv, huv]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  have h2 : ∑ b : Cube.InitialVertex 4,
      (if (v = u ∧ b = v) ∨ (v = v ∧ b = u) then
        p.coeff (Finsupp.single v 1) * q.coeff (Finsupp.single b 1) else 0) =
      p.coeff (Finsupp.single v 1) * q.coeff (Finsupp.single u 1) := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro b _ hbu; simp [hbu, Ne.symm huv]
    · intro hu; exact absurd (Finset.mem_univ u) hu
  have h3 : ∑ a ∈ (Finset.univ.erase u).erase v, ∑ b : Cube.InitialVertex 4,
      (if (a = u ∧ b = v) ∨ (a = v ∧ b = u) then
        p.coeff (Finsupp.single a 1) * q.coeff (Finsupp.single b 1) else 0) = 0 := by
    apply Finset.sum_eq_zero; intro a ha
    have hav : a ≠ v := Finset.ne_of_mem_erase ha
    have hau : a ≠ u := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase ha)
    apply Finset.sum_eq_zero; intro b _
    simp [hau, hav]
  rw [h1, h2, h3, add_zero]

/-- Elementary rank-1 dichotomy for linear forms satisfying `L₁ * M₂ = L₂ * M₁` with `L₁ ≠ 0`. -/
theorem linear_cross_eq_cases {L₁ L₂ M₁ M₂ : DevRing K}
    (hL₁ : IsLinearDevForm L₁) (hL₂ : IsLinearDevForm L₂)
    (hM₁ : IsLinearDevForm M₁) (hM₂ : IsLinearDevForm M₂)
    (hne : L₁ ≠ 0) (hcross : L₁ * M₂ = L₂ * M₁) :
    (∃ t : LayerField K, M₁ = C t * L₁ ∧ M₂ = C t * L₂) ∨
    (∃ s : LayerField K, L₂ = C s * L₁ ∧ M₂ = C s * M₁) := by
  have hex : ∃ u₀ : Cube.InitialVertex 4, L₁.coeff (Finsupp.single u₀ 1) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne
    rw [hL₁.eq_sum_single]
    apply Finset.sum_eq_zero; intro M _
    simp [hall M]
  obtain ⟨u₀, hu₀⟩ := hex
  set a₀ := L₁.coeff (Finsupp.single u₀ 1)
  set b₀ := L₂.coeff (Finsupp.single u₀ 1)
  set c₀ := M₁.coeff (Finsupp.single u₀ 1)
  set d₀ := M₂.coeff (Finsupp.single u₀ 1)
  set t : LayerField K := c₀ / a₀
  set s : LayerField K := b₀ / a₀
  set L₂' : DevRing K := L₂ - C s * L₁
  set M₁' : DevRing K := M₁ - C t * L₁
  set M₂'' : DevRing K := M₂ - C t * L₂ - C s * M₁'
  have hL₂' : IsLinearDevForm L₂' := hL₂.sub (hL₁.C_mul s)
  have hM₁' : IsLinearDevForm M₁' := hM₁.sub (hL₁.C_mul t)
  have hM₂'' : IsLinearDevForm M₂'' := (hM₂.sub (hL₂.C_mul t)).sub (hM₁'.C_mul s)
  have hrel : L₁ * M₂'' = L₂' * M₁' := by
    dsimp only [L₂', M₁', M₂'']
    linear_combination hcross
  have hL₂'_u0 : L₂'.coeff (Finsupp.single u₀ 1) = 0 := by
    simp only [L₂', coeff_sub, coeff_C_mul, s]
    field_simp [hu₀]; ring
  have hM₁'_u0 : M₁'.coeff (Finsupp.single u₀ 1) = 0 := by
    simp only [M₁', coeff_sub, coeff_C_mul, t]
    field_simp [hu₀]; ring
  have hsq : a₀ * d₀ = b₀ * c₀ := by
    have h := congrArg (fun p : DevRing K ↦ p.coeff (Finsupp.single u₀ 2)) hcross
    rwa [hL₁.coeff_mul_single_two hM₂ u₀, hL₂.coeff_mul_single_two hM₁ u₀] at h
  have hM₂''_u0 : M₂''.coeff (Finsupp.single u₀ 1) = 0 := by
    simp only [M₂'', coeff_sub, coeff_C_mul, hM₁'_u0, mul_zero, sub_zero, t]
    have h : a₀ * (d₀ - c₀ / a₀ * b₀) = 0 := by
      have hc : a₀ * (c₀ / a₀) = c₀ := mul_div_cancel₀ c₀ hu₀
      linear_combination hsq - b₀ * hc
    exact (mul_eq_zero.mp h).resolve_left hu₀
  have hM₂''_zero : M₂'' = 0 := by
    rw [hM₂''.eq_sum_single]
    apply Finset.sum_eq_zero; intro v _
    have hv : M₂''.coeff (Finsupp.single v 1) = 0 := by
      by_cases hvu : v = u₀
      · subst hvu; exact hM₂''_u0
      · have h := congrArg (fun p : DevRing K ↦
            p.coeff (Finsupp.single u₀ 1 + Finsupp.single v 1)) hrel
        rw [hL₁.coeff_mul_single_add hM₂'' (Ne.symm hvu),
            hL₂'.coeff_mul_single_add hM₁' (Ne.symm hvu),
            hM₂''_u0, hL₂'_u0, hM₁'_u0] at h
        simp only [mul_zero, zero_mul, add_zero] at h
        exact (mul_eq_zero.mp h).resolve_left hu₀
    simp [hv]
  have hprod0 : L₂' * M₁' = 0 := by rw [← hrel, hM₂''_zero, mul_zero]
  rcases mul_eq_zero.mp hprod0 with hL20 | hM10
  · right
    refine ⟨s, sub_eq_zero.mp hL20, ?_⟩
    have hL2eq : L₂ = C s * L₁ := sub_eq_zero.mp hL20
    have hM2eq : M₂ - C t * L₂ - C s * (M₁ - C t * L₁) = 0 := hM₂''_zero
    linear_combination hM2eq + C t * hL2eq
  · left
    refine ⟨t, sub_eq_zero.mp hM10, ?_⟩
    have hM1eq : M₁ - C t * L₁ = 0 := hM10
    have hM2eq : M₂ - C t * L₂ - C s * (M₁ - C t * L₁) = 0 := hM₂''_zero
    linear_combination hM2eq + C s * hM1eq

/-- If the five first slopes `L_i` span dimension at least two under `Consistent5`, they admit
a common scalar first-pencil root `T^* ∈ LayerField K`. -/
theorem exists_common_root_of_rank_ge_two [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P)) {a b c d : K}
    (h1 : IsOneStepLayerForm P a b c d)
    (hRank2 : ∃ i j : Fin 5, LOneStep P a b c d i ≠ 0 ∧
      ∀ s : LayerField K, LOneStep P a b c d j ≠ C s * LOneStep P a b c d i) :
    ∃ Tstar : LayerField K, ∀ k : Fin 5,
      C Tstar * LOneStep P a b c d k + MOneStep P a b c d k = 0 := by
  obtain ⟨i, j, hLi, hLj⟩ := hRank2
  have hcross := first_pencil_cross hQ hc h1 i j
  rcases linear_cross_eq_cases (LForm_isLinearDevForm _ _ i) (LForm_isLinearDevForm _ _ j)
      (LForm_isLinearDevForm _ _ i) (LForm_isLinearDevForm _ _ j) hLi hcross with
      ⟨t, hMi, _⟩ | ⟨s, hLji, _⟩
  · change MOneStep P a b c d i = C t * LOneStep P a b c d i at hMi
    refine ⟨-t, fun k ↦ ?_⟩
    have hck := first_pencil_cross hQ hc h1 i k
    rw [hMi] at hck
    have hfac : LOneStep P a b c d i * (MOneStep P a b c d k - C t * LOneStep P a b c d k) = 0 := by
      linear_combination hck
    have hMk : MOneStep P a b c d k = C t * LOneStep P a b c d k :=
      sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hLi)
    rw [hMk, map_neg]
    ring
  · exact absurd hLji (hLj s)

end Helpers

/-! ### Section 2: Common-root reduction (`o1-one-step-common-root-reduction.md` §§2–3) -/

section CommonRootReduction

variable {K : Type*} [Field K]

private noncomputable def x4Poly (a b c d : K) : LayerRing K :=
  -C a * X 1 - C c * X 2 - C d * X 3 - C b

private noncomputable def τPoly (a b c d : K) : LayerRing K :=
  -C a * X 2 - C c * X 3 - C d * x4Poly a b c d - C b

private noncomputable def lowerLayerPoly (a b c d : K) (v : Vertex 4) : LayerRing K :=
  match weightFin5 v with
  | ⟨0, _⟩ => X 0
  | ⟨1, _⟩ => X 1
  | ⟨2, _⟩ => X 2
  | ⟨3, _⟩ => X 3
  | ⟨4, _⟩ => x4Poly a b c d

private noncomputable def upperLayerPoly (a b c d : K) (v : Vertex 4) : LayerRing K :=
  match weightFin5 v with
  | ⟨0, _⟩ => X 1
  | ⟨1, _⟩ => X 2
  | ⟨2, _⟩ => X 3
  | ⟨3, _⟩ => x4Poly a b c d
  | ⟨4, _⟩ => τPoly a b c d

private theorem algebraMap_lowerLayerPoly (a b c d : K) (v : Vertex 4) :
    algebraMap (LayerRing K) (LayerField K) (lowerLayerPoly a b c d v) =
      lowerLayerE a b c d v := by
  unfold lowerLayerPoly lowerLayerE
  generalize weightFin5 v = k
  fin_cases k <;> simp [xE, x4Poly, toE]

private theorem algebraMap_upperLayerPoly (a b c d : K) (v : Vertex 4) :
    algebraMap (LayerRing K) (LayerField K) (upperLayerPoly a b c d v) =
      upperLayerE a b c d (τE a b c d) v := by
  rw [upperLayerE_eq_layer]
  unfold upperLayerPoly
  generalize weightFin5 v = k
  fin_cases k <;> simp [xE, x4Poly, τPoly, τE, toE]

private theorem pderiv_zero_x4Poly (a b c d : K) :
    pderiv (0 : Fin 4) (x4Poly a b c d) = 0 := by
  simp [x4Poly, pderiv_X]

private theorem pderiv_zero_τPoly (a b c d : K) :
    pderiv (0 : Fin 4) (τPoly a b c d) = 0 := by
  simp [τPoly, pderiv_X, pderiv_zero_x4Poly]

private theorem pderiv_zero_upperLayerPoly (a b c d : K) (v : Vertex 4) :
    pderiv (0 : Fin 4) (upperLayerPoly a b c d v) = 0 := by
  unfold upperLayerPoly
  generalize weightFin5 v = k
  fin_cases k <;> simp [pderiv_X, pderiv_zero_x4Poly, pderiv_zero_τPoly]

private theorem pderiv_zero_lowerLayerPoly (a b c d : K) (v : Vertex 4) :
    pderiv (0 : Fin 4) (lowerLayerPoly a b c d v) = if v = bot4V then 1 else 0 := by
  have hiff : weightFin5 v = 0 ↔ v = bot4V := weightFin5_eq_zero_iff v
  unfold lowerLayerPoly
  generalize hk : weightFin5 v = k
  fin_cases k
  · have hvb : v = bot4V := hiff.mp hk
    simp [hvb, pderiv_X]
  · have hvb : v ≠ bot4V := fun h ↦ by
      have h0 := hiff.mpr h; rw [hk] at h0; exact absurd (congrArg Fin.val h0) (by decide)
    simp [hvb, pderiv_X]
  · have hvb : v ≠ bot4V := fun h ↦ by
      have h0 := hiff.mpr h; rw [hk] at h0; exact absurd (congrArg Fin.val h0) (by decide)
    simp [hvb, pderiv_X]
  · have hvb : v ≠ bot4V := fun h ↦ by
      have h0 := hiff.mpr h; rw [hk] at h0; exact absurd (congrArg Fin.val h0) (by decide)
    simp [hvb, pderiv_X]
  · have hvb : v ≠ bot4V := fun h ↦ by
      have h0 := hiff.mpr h; rw [hk] at h0; exact absurd (congrArg Fin.val h0) (by decide)
    simp [hvb, pderiv_zero_x4Poly]

private theorem pderiv_zero_UPoly (a b c d : K) :
    pderiv (0 : Fin 4) (UPoly a b c d) = 1 := by
  simp [UPoly, pderiv_X]

private noncomputable def shiftHom (a b c d : K) : LayerRing K →+* LayerRing K :=
  eval₂Hom C ![X 1, X 2, X 3, x4Poly a b c d]

private theorem shiftHom_UPoly {a b c d : K} (ha : a ≠ 0) :
    shiftHom a b c d (UPoly a b c d) = 0 := by
  simp only [shiftHom, UPoly, map_add, map_mul, eval₂Hom_C, eval₂Hom_X',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, x4Poly]
  have h1 : (C a⁻¹ * C a : LayerRing K) = 1 := by rw [← map_mul, inv_mul_cancel₀ ha, map_one]
  have h2 : (C a⁻¹ * C c : LayerRing K) = C (c / a) := by rw [← map_mul, div_eq_inv_mul]
  have h3 : (C a⁻¹ * C d : LayerRing K) = C (d / a) := by rw [← map_mul, div_eq_inv_mul]
  have h4 : (C a⁻¹ * C b : LayerRing K) = C (b / a) := by rw [← map_mul, div_eq_inv_mul]
  linear_combination -(X 1) * h1 - (X 2) * h2 - (X 3) * h3 - h4

private theorem shiftHom_lowerLayerPoly (a b c d : K) (v : Vertex 4) :
    shiftHom a b c d (lowerLayerPoly a b c d v) = upperLayerPoly a b c d v := by
  unfold lowerLayerPoly upperLayerPoly
  generalize weightFin5 v = k
  fin_cases k <;> simp [shiftHom, x4Poly, τPoly]

private def privTripleInit (i j : Fin 5) (hij : i ≠ j) : Cube.InitialVertex 4 :=
  ⟨fun k ↦ decide (k ≠ i ∧ k ≠ j), by revert i j; decide⟩

private theorem removeNth_privTripleInit (i j : Fin 5) (hij : i ≠ j) :
    (Fin.removeNth j (privTripleInit i j hij).val : Vertex 4) = lagW3 (ell j i) := by
  revert i j; decide

private theorem privTripleInit_false_iff (i j : Fin 5) (hij : i ≠ j) (k : Fin 5) :
    (privTripleInit i j hij).val k = false ↔ k = i ∨ k = j := by
  revert i j k; decide

private def pair34Init : Cube.InitialVertex 4 :=
  ⟨fun k ↦ decide (k = 3 ∨ k = 4), by decide⟩

/-- Common-root reduction (`o1-one-step-common-root-reduction.md` §§2–3):
if some `L_i ≠ 0` and all five first pencils share a scalar root `T^* ∈ E`, then `g_v ∈ K`
for every vertex `v`. -/
theorem constGrad_of_common_root [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) {a b c d : K} (h1 : IsOneStepLayerForm P a b c d)
    (hL : ∃ i : Fin 5, LOneStep P a b c d i ≠ 0)
    {Tstar : LayerField K}
    (hRoot : ∀ i : Fin 5, C Tstar * LOneStep P a b c d i + MOneStep P a b c d i = 0) :
    ∃ g : Vertex 4 → K, ∀ v : Vertex 4, gE P a b c d v = toE (g v) := by
  set q : Vertex 4 → LayerField K := fun v ↦ eval₂ toE (upperLayerE a b c d Tstar) (pderiv v P)
  have hq_lin (v : Vertex 4) :
      q v = Tstar * toE (hK P v) + eval₂ toE (upperLayerE a b c d 0) (pderiv v P) := by
    have h := eval₂_upperLayerE_pderiv_linear_Z hQ a b c d Tstar 0 v
    linear_combination h
  have hLq (i : Fin 5) : LForm (gE P a b c d) q i = 0 := by
    have heq : q = fun v ↦ Tstar * toE (hK P v) + eval₂ toE (upperLayerE a b c d 0) (pderiv v P) :=
      funext hq_lin
    rw [heq, LForm_add, LForm_smul]
    exact hRoot i
  set k : LayerField K := Tstar - τE a b c d
  by_cases hk : k ≠ 0
  · exfalso
    set qhat : Vertex 4 → LayerField K := fun v ↦ k⁻¹ * q v
    have hLqhat (i : Fin 5) : LForm (gE P a b c d) qhat i = 0 := by
      rw [show qhat = fun v ↦ k⁻¹ * q v from rfl, LForm_smul, hLq i, mul_zero]
    have hqhat_bot : qhat bot4V = 1 := by
      simp only [qhat, q, eval₂_upperLayerE_pderiv_bot h1 Tstar]
      exact inv_mul_cancel₀ hk
    have hqhat_sum3 : ∑ n : Fin 4, qhat (lagW3 n) = toE a⁻¹ := by
      have h3 := eval₂_upperLayerE_pderiv_sum h1 Tstar 3
      have hf3 : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 3) =
          Finset.univ.image lagW3 := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · intro hv; exact ⟨lagW3Idx v, lagW3_lagW3Idx v (congrArg Fin.val hv)⟩
        · rintro ⟨n, rfl⟩; ext; exact weight_lagW3 n
      have hinj : Function.Injective lagW3 := fun m n h ↦ by
        have := congrArg lagW3Idx h; simpa [lagW3Idx_lagW3] using this
      rw [hf3, Finset.sum_image (fun m _ n _ h ↦ hinj h)] at h3
      have h3' : ∑ n : Fin 4, q (lagW3 n) = toE a⁻¹ * k := by simpa [q, k] using h3
      calc ∑ n : Fin 4, qhat (lagW3 n)
          = k⁻¹ * ∑ n : Fin 4, q (lagW3 n) := by rw [Finset.mul_sum]
        _ = k⁻¹ * (toE a⁻¹ * k) := by rw [h3']
        _ = toE a⁻¹ := by field_simp [hk]
    set R : Fin 4 → LayerField K := fun n ↦ qhat (lagW3 n)
    have hadj (n : Fin 4) {v : Vertex 4} (hv : v n = false) (hw : weight v ≤ 2) :
        qhat v = R n * gE P a b c d (update v n true) := by
      have h := coeff_LForm_adjacent_sub (gE P a b c d) qhat n hv hw
      rw [hLqhat n.castSucc, hLqhat n.succ, sub_self, mvCoeff_zero] at h
      exact sub_eq_zero.mp h.symm
    have hRg (n : Fin 4) : R n * gE P a b c d (singV n) = 1 := by
      have h := hadj n (v := bot4V) rfl (by decide)
      rw [hqhat_bot] at h
      exact h.symm
    have hRne (n : Fin 4) : R n ≠ 0 := fun h0 ↦ by
      have h := hRg n; rw [h0, zero_mul] at h; exact zero_ne_one h
    have hg_sing (n : Fin 4) : gE P a b c d (singV n) = (R n)⁻¹ := by
      have h := hRg n
      field_simp [hRne n]
      linear_combination h
    have hg_w3 (m : Fin 4) : gE P a b c d (lagW3 m) = 0 := by
      have hne : m.castSucc ≠ m.succ := castSucc_ne_succ m
      set M := privTripleInit m.castSucc m.succ hne
      have hc := congrArg (fun p : DevRing K ↦ p.coeff (Finsupp.single M 1)) (hLqhat m.castSucc)
      rw [mvCoeff_zero, coeff_LForm] at hc
      have hM1 : M.val m.castSucc = false := (privTripleInit_false_iff _ _ hne _).mpr (Or.inl rfl)
      have hfilt : Finset.univ.filter (fun j : Fin 5 ↦ j ≠ m.castSucc ∧ M.val j = false) =
          {m.succ} := by
        ext j; simp only [M, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          privTripleInit_false_iff]
        constructor
        · rintro ⟨h1', h2' | h2'⟩
          · exact absurd h2' h1'
          · exact h2'
        · rintro rfl; exact ⟨Ne.symm hne, Or.inr rfl⟩
      rw [hM1, hfilt, Finset.sum_singleton, ell_castSucc_succ,
        removeNth_privTripleInit _ _ hne, ell_succ_castSucc] at hc
      simp only [Bool.false_eq_true, ite_false, zero_sub, neg_eq_zero] at hc
      exact (mul_eq_zero.mp hc).resolve_left (hRne m)
    have hpair_eq (n m : Fin 4) (hnm : n ≠ m) :
        qhat (singV n) = R m * gE P a b c d (pairV n m) := by
      have hv : singV n m = false := by simp [singV, bot4V, Ne.symm hnm]
      have h := hadj m hv (by rw [weight_singV]; omega)
      simpa [pairV] using h
    have hpairV_symm (n m : Fin 4) : pairV n m = pairV m n := by revert n m; decide
    have hCeq (n m : Fin 4) : R n * qhat (singV n) = R m * qhat (singV m) := by
      by_cases hnm : n = m
      · subst hnm; rfl
      · rw [hpair_eq n m hnm, hpair_eq m n (Ne.symm hnm), hpairV_symm n m]; ring
    set Cval : LayerField K := R 0 * qhat (singV 0)
    have hg_pair (n m : Fin 4) (hnm : n ≠ m) :
        gE P a b c d (pairV n m) = Cval / (R n * R m) := by
      have h1' := hpair_eq n m hnm
      have h2' := hCeq n 0
      field_simp [hRne n, hRne m]
      linear_combination R n * h1'.symm + h2'
    have hR012 : R 0 + R 1 + R 2 = 0 := by
      have hc := congrArg (fun p : DevRing K ↦ p.coeff (Finsupp.single (singInit 4) 1)) (hLqhat 0)
      rw [mvCoeff_zero, coeff_LForm_singInit _ _ hqhat_bot 0 4] at hc
      simp only [singletonBlock, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
        Fin.sum_univ_five, zeroDiagMat] at hc
      have hsimp : (0 : LayerField K) -
          (0 + R 0 * gE P a b c d (singV 3) + R 1 * gE P a b c d (singV 3) +
            R 2 * gE P a b c d (singV 3) + 0) = 0 := by
        simpa [ell, R] using hc
      have hfac : (R 0 + R 1 + R 2) * (R 3)⁻¹ = 0 := by
        rw [← hg_sing 3]; linear_combination -hsimp
      exact (mul_eq_zero.mp hfac).resolve_right (inv_ne_zero (hRne 3))
    have hCval0 : Cval = 0 := by
      have hc := congrArg (fun p : DevRing K ↦ p.coeff (Finsupp.single pair34Init 1)) (hLqhat 0)
      rw [mvCoeff_zero, coeff_LForm] at hc
      have h0f : pair34Init.val 0 = false := by decide
      have hfilt : Finset.univ.filter (fun j : Fin 5 ↦ j ≠ 0 ∧ pair34Init.val j = false) =
          {1, 2} := by decide
      have hr1 : (Fin.removeNth 1 pair34Init.val : Vertex 4) = pairV 2 3 := by decide
      have hr2 : (Fin.removeNth 2 pair34Init.val : Vertex 4) = pairV 2 3 := by decide
      rw [h0f, hfilt] at hc
      simp only [Bool.false_eq_true, ite_false, zero_sub, neg_eq_zero,
        Finset.sum_insert (by decide : (1 : Fin 5) ∉ ({2} : Finset (Fin 5))),
        Finset.sum_singleton, hr1, hr2] at hc
      have hsum : (R 0 + R 1) * gE P a b c d (pairV 2 3) = 0 := by
        have h01 : ell 0 1 = 0 := rfl
        have h02 : ell 0 2 = 1 := rfl
        rw [h01, h02] at hc
        linear_combination hc
      have hR01ne : R 0 + R 1 ≠ 0 := fun h ↦ hRne 2 (by linear_combination hR012 - h)
      have hgp : gE P a b c d (pairV 2 3) = 0 := (mul_eq_zero.mp hsum).resolve_left hR01ne
      rw [hg_pair 2 3 (by decide)] at hgp
      exact (div_eq_zero_iff.mp hgp).resolve_right (mul_ne_zero (hRne 2) (hRne 3))
    have hg_pair0 (n m : Fin 4) (hnm : n ≠ m) : gE P a b c d (pairV n m) = 0 := by
      rw [hg_pair n m hnm, hCval0, zero_div]
    have hR123 : R 1 + R 2 + R 3 = 0 := by
      have hc := congrArg (fun p : DevRing K ↦ p.coeff (Finsupp.single (singInit 0) 1)) (hLqhat 4)
      rw [mvCoeff_zero, coeff_LForm_singInit _ _ hqhat_bot 4 0] at hc
      simp only [singletonBlock, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
        Fin.sum_univ_five, zeroDiagMat] at hc
      have hsimp : (0 : LayerField K) -
          (0 + R 1 * gE P a b c d (singV 0) + R 2 * gE P a b c d (singV 0) +
            R 3 * gE P a b c d (singV 0) + 0) = 0 := by
        simpa [ell, R] using hc
      have hfac : (R 1 + R 2 + R 3) * (R 0)⁻¹ = 0 := by
        rw [← hg_sing 0]; linear_combination -hsimp
      exact (mul_eq_zero.mp hfac).resolve_right (inv_ne_zero (hRne 0))
    have hR30 : R 3 = R 0 := by linear_combination hR123 - hR012
    have hR0_eq : R 0 = toE a⁻¹ := by
      have hs : R 0 + R 1 + R 2 + R 3 = toE a⁻¹ := by
        simpa [Fin.sum_univ_four, R] using hqhat_sum3
      linear_combination hs - hR012 - hR30
    have hM02 : R 0 * (R 1)⁻¹ + R 2 * (R 2)⁻¹ + R 3 * (R 2)⁻¹ = 0 := by
      have hc := congrArg (fun p : DevRing K ↦ p.coeff (Finsupp.single (singInit 2) 1)) (hLqhat 0)
      rw [mvCoeff_zero, coeff_LForm_singInit _ _ hqhat_bot 0 2] at hc
      simp only [singletonBlock, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
        Fin.sum_univ_five, zeroDiagMat] at hc
      have hsimp : (0 : LayerField K) -
          (0 + R 0 * gE P a b c d (singV 1) + 0 +
            R 2 * gE P a b c d (singV 2) + R 3 * gE P a b c d (singV 2)) = 0 := by
        simpa [ell, R] using hc
      rw [hg_sing 1, hg_sing 2] at hsimp
      linear_combination -hsimp
    set ζ : LayerField K := R 1 / R 0
    have hR1_eq : R 1 = ζ * R 0 := (div_mul_cancel₀ (R 1) (hRne 0)).symm
    have hR2_eq : R 2 = -(1 + ζ) * R 0 := by linear_combination hR012 - hR1_eq
    have hζne : ζ ≠ 0 := div_ne_zero (hRne 1) (hRne 0)
    have h1ζne : 1 + ζ ≠ 0 := fun h ↦ hRne 2 (by rw [hR2_eq, h]; ring)
    have hζ : ζ ^ 2 + ζ + 1 = 0 := by
      have h := hM02
      rw [hR30, hR1_eq, hR2_eq] at h
      have h0 := hRne 0
      field_simp [h0, hζne, h1ζne] at h
      linear_combination h
    obtain ⟨z, hz⟩ := exists_toE_of_cubeRoot hζ
    have hR_const (n : Fin 4) : ∃ rK : K, R n = toE rK := by
      fin_cases n
      · exact ⟨a⁻¹, hR0_eq⟩
      · exact ⟨z * a⁻¹, by dsimp only; change R 1 = _; rw [hR1_eq, hz, hR0_eq, map_mul]⟩
      · exact ⟨-(1 + z) * a⁻¹, by
          dsimp only; change R 2 = _; rw [hR2_eq, hz, hR0_eq, map_mul, map_neg, map_add, map_one]⟩
      · exact ⟨a⁻¹, by dsimp only; change R 3 = _; rw [hR30, hR0_eq]⟩
    have hg_const (v : Vertex 4) : ∃ gv : K, gE P a b c d v = toE gv := by
      have hle := Cube.CountingCompletion.weight_le v
      interval_cases hw : weight v
      · have hv : v = bot4V := (weightFin5_eq_zero_iff v).mp (Fin.ext hw)
        exact ⟨0, by rw [hv, gE_bot h1, map_zero]⟩
      · have hex : ∃ n : Fin 4, v = singV n := by
          have : ∀ u : Vertex 4, weight u = 1 → ∃ n : Fin 4, u = singV n := by decide
          exact this v hw
        obtain ⟨n, rfl⟩ := hex
        obtain ⟨rK, hrK⟩ := hR_const n
        exact ⟨rK⁻¹, by rw [hg_sing n, hrK, map_inv₀]⟩
      · have hex : ∃ n m : Fin 4, n ≠ m ∧ v = pairV n m := by
          have : ∀ u : Vertex 4, weight u = 2 → ∃ n m : Fin 4, n ≠ m ∧ u = pairV n m := by decide
          exact this v hw
        obtain ⟨n, m, hnm, rfl⟩ := hex
        exact ⟨0, by rw [hg_pair0 n m hnm, map_zero]⟩
      · exact ⟨0, by rw [← lagW3_lagW3Idx v hw, hg_w3, map_zero]⟩
      · have hv : v = top4V := (weightFin5_eq_four_iff v).mp (Fin.ext hw)
        exact ⟨1, by rw [hv, gE_top h1, map_one]⟩
    choose g hg using hg_const
    have hqhat_eq_h (v : Vertex 4) : qhat v = toE (hK P v) := by
      have hlin := eval₂_upperLayerE_pderiv_linear_Z hQ a b c d Tstar (τE a b c d) v
      rw [eval₂_upperLayerE_pderiv_eq_zero_of_constGrad hQ h1 hg v, sub_zero] at hlin
      have hqeq : q v = toE (hK P v) * k := hlin
      dsimp only [qhat]
      rw [hqeq]
      field_simp [hk]
    obtain ⟨i, hLi⟩ := hL
    apply hLi
    have heq : (fun v ↦ toE (hK P v)) = qhat := funext fun v ↦ (hqhat_eq_h v).symm
    change LForm (gE P a b c d) (fun v ↦ toE (hK P v)) i = 0
    rw [heq]
    exact hLqhat i
  · push Not at hk
    have hTstar : Tstar = τE a b c d := sub_eq_zero.mp hk
    subst hTstar
    set qPoly : Vertex 4 → LayerRing K := fun v ↦
      eval₂ C (upperLayerPoly a b c d) (pderiv v P)
    set pLower : Vertex 4 → LayerRing K := fun v ↦
      eval₂ C (lowerLayerPoly a b c d) (pderiv v P)
    have hqPoly_map (v : Vertex 4) :
        algebraMap (LayerRing K) (LayerField K) (qPoly v) = q v := by
      dsimp only [qPoly, q]
      rw [hom_eval₂ (pderiv v P) C (algebraMap (LayerRing K) (LayerField K)) (upperLayerPoly a b c d)]
      congr 1; funext w; exact algebraMap_upperLayerPoly a b c d w
    have hpLower_map (v : Vertex 4) :
        algebraMap (LayerRing K) (LayerField K) (pLower v) =
          gE P a b c d v * UE a b c d := by
      dsimp only [pLower]
      rw [gE, div_mul_cancel₀ _ (UE_ne_zero a b c d),
        hom_eval₂ (pderiv v P) C (algebraMap (LayerRing K) (LayerField K)) (lowerLayerPoly a b c d)]
      congr 1; funext w; exact algebraMap_lowerLayerPoly a b c d w
    have hpderiv_qPoly (v : Vertex 4) : pderiv (0 : Fin 4) (qPoly v) = 0 := by
      dsimp only [qPoly]
      rw [eval₂_pderiv_of_isQuadric C hQ, map_add, pderiv_C, zero_add, map_sum]
      apply Finset.sum_eq_zero; intro w _
      rw [Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero,
        pderiv_zero_upperLayerPoly, mul_zero, add_zero]
    have hpderiv_pLower (v : Vertex 4) :
        pderiv (0 : Fin 4) (pLower v) = C (quadCoeff P v bot4V) := by
      dsimp only [pLower]
      rw [eval₂_pderiv_of_isQuadric C hQ, map_add, pderiv_C, zero_add, map_sum]
      rw [Finset.sum_eq_single bot4V]
      · rw [Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
          pderiv_zero_lowerLayerPoly, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one]
      · intro w _ hwb
        rw [Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
          pderiv_zero_lowerLayerPoly, ite_eq_right_iff.mpr (fun h ↦ absurd h hwb), mul_zero]
      · intro hb; exact absurd (Finset.mem_univ bot4V) hb
    have hshift_pLower (v : Vertex 4) : shiftHom a b c d (pLower v) = qPoly v := by
      dsimp only [pLower, qPoly]
      rw [hom_eval₂ (pderiv v P) C (shiftHom a b c d) (lowerLayerPoly a b c d)]
      have hC : (shiftHom a b c d).comp C = C := by ext x; simp [shiftHom]
      rw [hC]; congr 1; funext w; exact shiftHom_lowerLayerPoly a b c d w
    have hadj_poly (n : Fin 4) {v : Vertex 4} (hv : v n = false) (hw : weight v ≤ 2) :
        qPoly v * UPoly a b c d = qPoly (lagW3 n) * pLower (update v n true) := by
      apply IsFractionRing.injective (LayerRing K) (LayerField K)
      rw [map_mul, map_mul, hqPoly_map, hqPoly_map, hpLower_map, ← UE_eq_algebraMap]
      have h := coeff_LForm_adjacent_sub (gE P a b c d) q n hv hw
      rw [hLq n.castSucc, hLq n.succ, sub_self, mvCoeff_zero] at h
      have hqeq : q v = q (lagW3 n) * gE P a b c d (update v n true) := sub_eq_zero.mp h.symm
      rw [hqeq]; ring
    have hR0 (n : Fin 4) : qPoly (lagW3 n) = 0 := by
      by_contra hRn
      have hqm0 (m : Fin 4) (hmn : m ≠ n) : qPoly (lagW3 m) = 0 := by
        set v : Vertex 4 := update (lagW3 m) n false
        have hvn : v n = false := by simp [v]
        have hvw : weight v ≤ 2 := by
          have : ∀ m' n' : Fin 4, m' ≠ n' → weight (update (lagW3 m') n' false) ≤ 2 := by decide
          exact this m n hmn
        have hvupd : update v n true = lagW3 m := by
          have : ∀ m' n' : Fin 4, m' ≠ n' → update (update (lagW3 m') n' false) n' true = lagW3 m' := by
            decide
          exact this m n hmn
        have hadj := hadj_poly n hvn hvw
        rw [hvupd] at hadj
        have hd := congrArg (pderiv (0 : Fin 4)) hadj
        simp only [Derivation.leibniz, smul_eq_mul, hpderiv_qPoly, pderiv_zero_UPoly,
          hpderiv_pLower, mul_zero, add_zero, mul_one] at hd
        have hfac : qPoly (lagW3 n) *
            (pLower (lagW3 m) - C (quadCoeff P (lagW3 m) bot4V) * UPoly a b c d) = 0 := by
          linear_combination -hadj + UPoly a b c d * hd
        have hpEq : pLower (lagW3 m) = C (quadCoeff P (lagW3 m) bot4V) * UPoly a b c d :=
          sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hRn)
        have hsh := congrArg (shiftHom a b c d) hpEq
        rw [hshift_pLower, map_mul, shiftHom_UPoly h1.1, mul_zero] at hsh
        exact hsh
      have hsum3 : ∑ m : Fin 4, qPoly (lagW3 m) = 0 := by
        apply IsFractionRing.injective (LayerRing K) (LayerField K)
        rw [map_sum, map_zero]
        simp_rw [hqPoly_map]
        have h3 := eval₂_upperLayerE_pderiv_sum h1 (τE a b c d) 3
        simp only [sub_self, mul_zero] at h3
        have hf3 : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 3) =
            Finset.univ.image lagW3 := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hv; exact ⟨lagW3Idx v, lagW3_lagW3Idx v (congrArg Fin.val hv)⟩
          · rintro ⟨m, rfl⟩; ext; exact weight_lagW3 m
        have hinj : Function.Injective lagW3 := fun m₁ m₂ h ↦ by
          have := congrArg lagW3Idx h; simpa [lagW3Idx_lagW3] using this
        rw [hf3, Finset.sum_image (fun m₁ _ m₂ _ h ↦ hinj h)] at h3
        exact h3
      rw [Finset.sum_eq_single n] at hsum3
      · exact hRn hsum3
      · intro m _ hmn; exact hqm0 m hmn
      · intro hn; exact absurd (Finset.mem_univ n) hn
    have hqPoly0 (v : Vertex 4) : qPoly v = 0 := by
      have hle := Cube.CountingCompletion.weight_le v
      by_cases hw2 : weight v ≤ 2
      · have hex : ∃ n : Fin 4, v n = false := by
          by_contra hall; push Not at hall
          have htop : v = top4V := by
            funext n; cases hvn : v n
            · exact absurd hvn (hall n)
            · rfl
          rw [htop, weight_top4V] at hw2; omega
        obtain ⟨n, hn⟩ := hex
        have hadj := hadj_poly n hn hw2
        rw [hR0 n, zero_mul] at hadj
        exact (mul_eq_zero.mp hadj).resolve_right (UPoly_ne_zero a b c d)
      · by_cases hw3 : weight v = 3
        · rw [← lagW3_lagW3Idx v hw3]; exact hR0 _
        · have hv : v = top4V := (weightFin5_eq_four_iff v).mp (Fin.ext (show weight v = 4 by omega))
          apply IsFractionRing.injective (LayerRing K) (LayerField K)
          rw [map_zero, hqPoly_map, hv]
          exact eval₂_upperLayerE_pderiv_top h1 (τE a b c d)
    refine ⟨fun v ↦ quadCoeff P v bot4V, fun v ↦ ?_⟩
    set D : LayerRing K := pLower v - C (quadCoeff P v bot4V) * UPoly a b c d
    have hD_shift : shiftHom a b c d D = 0 := by
      simp only [D, map_sub, map_mul, hshift_pLower, hqPoly0, shiftHom_UPoly h1.1, mul_zero, sub_zero]
    have hD_form : ∃ c₀ c₁ c₂ c₃ : K,
        D = C c₀ + C c₁ * X 1 + C c₂ * X 2 + C c₃ * X 3 := by
      set s1 : K := ∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 1), quadCoeff P v w
      set s2 : K := ∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 2), quadCoeff P v w
      set s3 : K := ∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 3), quadCoeff P v w
      set q0 : K := quadCoeff P v bot4V
      set q4 : K := quadCoeff P v top4V
      refine ⟨linCoeff P v - q4 * b - q0 * (b / a),
        s1 - q4 * a - q0 * (c / a),
        s2 - q4 * c - q0 * (d / a),
        s3 - q4 * d - q0 * a⁻¹, ?_⟩
      dsimp only [D, pLower]
      rw [eval₂_pderiv_of_isQuadric C hQ]
      have hpart : (Finset.univ : Finset (Vertex 4)) =
          Finset.biUnion (Finset.univ : Finset (Fin 5))
            (fun m ↦ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = m)) := by
        ext w; simp
      rw [hpart, Finset.sum_biUnion (fun k₁ _ k₂ _ hne ↦
        Finset.disjoint_filter.mpr fun _ _ h1' h2' ↦ hne (h1'.symm.trans h2'))]
      simp only [Fin.sum_univ_five]
      have hlayer (m : Fin 5) (val : LayerRing K)
          (hval : ∀ w : Vertex 4, weightFin5 w = m → lowerLayerPoly a b c d w = val) :
          ∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = m),
            C (quadCoeff P v w) * lowerLayerPoly a b c d w =
          C (∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = m), quadCoeff P v w) * val := by
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [hval w (Finset.mem_filter.mp hw).2]
      rw [hlayer 0 (X 0) (fun w hw ↦ by simp [lowerLayerPoly, hw]),
          hlayer 1 (X 1) (fun w hw ↦ by simp [lowerLayerPoly, hw]),
          hlayer 2 (X 2) (fun w hw ↦ by simp [lowerLayerPoly, hw]),
          hlayer 3 (X 3) (fun w hw ↦ by simp [lowerLayerPoly, hw]),
          hlayer 4 (x4Poly a b c d) (fun w hw ↦ by simp [lowerLayerPoly, hw])]
      have hf0 : Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 0) = {bot4V} := by
        ext w; simp [weightFin5_eq_zero_iff]
      have hf4 : Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 4) = {top4V} := by
        ext w; simp [weightFin5_eq_four_iff]
      rw [hf0, hf4, Finset.sum_singleton, Finset.sum_singleton]
      simp only [UPoly, x4Poly, map_sub, map_mul]
      dsimp only [s1, s2, s3, q0, q4]
      ring
    obtain ⟨c₀, c₁, c₂, c₃, hDeq⟩ := hD_form
    rw [hDeq] at hD_shift
    simp only [shiftHom, map_add, map_mul, eval₂Hom_C, eval₂Hom_X',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, x4Poly] at hD_shift
    have he0 := congrArg (MvPolynomial.eval ![0, 0, 0, 0]) hD_shift
    have he1 := congrArg (MvPolynomial.eval ![0, 1, 0, 0]) hD_shift
    have he2 := congrArg (MvPolynomial.eval ![0, 0, 1, 0]) hD_shift
    have he3 := congrArg (MvPolynomial.eval ![0, 0, 0, 1]) hD_shift
    simp only [map_add, map_sub, map_mul, map_neg, eval_C, eval_X, map_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      mul_zero, mul_one, add_zero, sub_zero] at he0 he1 he2 he3
    have hc3 : c₃ = 0 := by
      have h : -(c₃ * a) = 0 := by linear_combination he1 - he0
      exact (mul_eq_zero.mp (neg_eq_zero.mp h)).resolve_right h1.1
    have hc1 : c₁ = 0 := by linear_combination he2 - he0 + c * hc3
    have hc2 : c₂ = 0 := by linear_combination he3 - he0 + d * hc3
    have hc0 : c₀ = 0 := by linear_combination he0 + b * hc3
    have hD0 : D = 0 := by rw [hDeq, hc0, hc1, hc2, hc3]; simp
    have hpEq : pLower v = C (quadCoeff P v bot4V) * UPoly a b c d := sub_eq_zero.mp hD0
    have hmap := congrArg (algebraMap (LayerRing K) (LayerField K)) hpEq
    rw [hpLower_map, map_mul, ← UE_eq_algebraMap] at hmap
    have hmap' : gE P a b c d v * UE a b c d = toE (quadCoeff P v bot4V) * UE a b c d := hmap
    exact mul_right_cancel₀ (UE_ne_zero a b c d) hmap'

end CommonRootReduction

/-! ### Section 3: Rank-one with nonzero singleton block (`o1-one-step-orientation-refinement.md` §3) -/

section RankOneNonzeroBlock

variable {K : Type*} [Field K]

theorem constGrad_of_rank_le_one_and_singletonBlock_ne_zero {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) {a b c d : K} (h1 : IsOneStepLayerForm P a b c d)
    (hSpan : ∃ L : DevRing K, ∀ i : Fin 5, ∃ ci : LayerField K, LOneStep P a b c d i = C ci * L)
    (hM1 : singletonBlock (fun n ↦ toE (hK P (lagW3 n))) (fun n ↦ gE P a b c d (singV n)) ≠ 0) :
    ∃ g : Vertex 4 → K, ∀ v : Vertex 4, gE P a b c d v = toE (g v) := by
  obtain ⟨L, hL⟩ := hSpan
  choose ci hci using hL
  set r : Fin 4 → LayerField K := fun n ↦ toE (hK P (lagW3 n))
  set p : Fin 4 → LayerField K := fun n ↦ gE P a b c d (singV n)
  set vSing : Fin 5 → LayerField K := fun k ↦ L.coeff (Finsupp.single (singInit k) 1)
  have hM1_eq (i k : Fin 5) : singletonBlock r p i k = ci i * vSing k := by
    rw [← coeff_LForm_singInit (gE P a b c d) (fun v ↦ toE (hK P v)) (by rw [hK_bot hQ h1, map_one])]
    change (LOneStep P a b c d i).coeff (Finsupp.single (singInit k) 1) = ci i * vSing k
    rw [hci i, coeff_C_mul]
  have hex_k0 : ∃ k₀ : Fin 5, vSing k₀ ≠ 0 := by
    by_contra hall; push Not at hall
    apply hM1; ext i k; rw [hM1_eq i k, hall k, mul_zero]; rfl
  obtain ⟨k₀, hk₀⟩ := hex_k0
  have hrow_sub (n : Fin 4) (k : Fin 5) :
      (ci n.castSucc - ci n.succ) * vSing k =
        (1 - r n * p n) * ((if k = n.castSucc then 1 else 0) - (if k = n.succ then 1 else 0)) := by
    have h := singletonBlock_row_sub r p n k
    rw [hM1_eq n.castSucc k, hM1_eq n.succ k] at h
    linear_combination h
  have hatMostOne (n₁ n₂ : Fin 4) (h1' : 1 - r n₁ * p n₁ ≠ 0) (h2' : 1 - r n₂ * p n₂ ≠ 0) :
      n₁ = n₂ := by
    have hcs2 : ci n₂.castSucc - ci n₂.succ ≠ 0 := fun h0 ↦ by
      have h := hrow_sub n₂ n₂.castSucc
      rw [h0, zero_mul] at h
      simp [castSucc_ne_succ n₂] at h
      exact h2' h.symm
    have hv_ne (n : Fin 4) (hn : 1 - r n * p n ≠ 0) :
        vSing n.castSucc ≠ 0 ∧ vSing n.succ ≠ 0 := by
      constructor
      · intro h0
        have h := hrow_sub n n.castSucc
        rw [h0, mul_zero] at h
        simp [castSucc_ne_succ n] at h
        exact hn h.symm
      · intro h0
        have h := hrow_sub n n.succ
        rw [h0, mul_zero] at h
        simp [Ne.symm (castSucc_ne_succ n)] at h
        exact hn (by linear_combination h)
    have hv_zero_out (k : Fin 5) (hka : k ≠ n₂.castSucc) (hkb : k ≠ n₂.succ) :
        vSing k = 0 := by
      have h := hrow_sub n₂ k
      simp [hka, hkb] at h
      exact h.resolve_left hcs2
    obtain ⟨hva, hvb⟩ := hv_ne n₁ h1'
    have ha_in : n₁.castSucc = n₂.castSucc ∨ n₁.castSucc = n₂.succ := by
      by_contra hnot; push Not at hnot
      exact hva (hv_zero_out n₁.castSucc hnot.1 hnot.2)
    have hb_in : n₁.succ = n₂.castSucc ∨ n₁.succ = n₂.succ := by
      by_contra hnot; push Not at hnot
      exact hvb (hv_zero_out n₁.succ hnot.1 hnot.2)
    ext
    rcases ha_in with ha | ha <;> rcases hb_in with hb | hb
    · have := congrArg Fin.val ha; exact this
    · have := congrArg Fin.val ha; have := congrArg Fin.val hb; simp at *; omega
    · have := congrArg Fin.val ha; have := congrArg Fin.val hb; simp at *; omega
    · have := congrArg Fin.val hb; simp at *; omega
  have hgood_p (n : Fin 4) (hg : 1 - r n * p n = 0) :
      hK P (lagW3 n) ≠ 0 ∧ p n = toE (hK P (lagW3 n))⁻¹ := by
    have hmul : r n * p n = 1 := by linear_combination -hg
    have hrne : r n ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hmul; exact zero_ne_one hmul
    have hKne : hK P (lagW3 n) ≠ 0 := fun h0 ↦ hrne (by simp [r, h0])
    refine ⟨hKne, ?_⟩
    rw [map_inv₀]
    change p n = (r n)⁻¹
    field_simp [hrne]; linear_combination hmul
  have hgood_upd (n : Fin 4) (hg : 1 - r n * p n = 0) {v : Vertex 4}
      (hv : v n = false) (hw : weight v ≤ 2) :
      gE P a b c d (update v n true) = toE (hK P v / hK P (lagW3 n)) := by
    have hcs : ci n.castSucc = ci n.succ := by
      have h := hrow_sub n k₀
      rw [hg, zero_mul] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hk₀)
    have hLeq : LOneStep P a b c d n.castSucc = LOneStep P a b c d n.succ := by
      rw [hci n.castSucc, hci n.succ, hcs]
    have hadj := coeff_LForm_adjacent_sub (gE P a b c d) (fun w ↦ toE (hK P w)) n hv hw
    change (LOneStep P a b c d n.castSucc - LOneStep P a b c d n.succ).coeff _ = _ at hadj
    rw [hLeq, sub_self, mvCoeff_zero] at hadj
    have hKne := (hgood_p n hg).1
    have hrne : toE (hK P (lagW3 n)) ≠ 0 := toE_ne_zero hKne
    rw [map_div₀]
    field_simp [hrne]
    linear_combination hadj
  have hall : ∀ v : Vertex 4, ∃ gv : K, gE P a b c d v = toE gv := by
    intro v
    have hle := Cube.CountingCompletion.weight_le v
    interval_cases hw : weight v
    · have hv : v = bot4V := (weightFin5_eq_zero_iff v).mp (Fin.ext hw)
      exact ⟨0, by rw [hv, gE_bot h1, map_zero]⟩
    · have hex : ∃ n : Fin 4, v = singV n := by
        have : ∀ u : Vertex 4, weight u = 1 → ∃ n : Fin 4, u = singV n := by decide
        exact this v hw
      obtain ⟨n, rfl⟩ := hex
      by_cases hgn : 1 - r n * p n = 0
      · exact ⟨(hK P (lagW3 n))⁻¹, (hgood_p n hgn).2⟩
      · have hsum1 : ∑ m : Fin 4, p m = toE a := by
          have hs := sum_gE_weight h1 1
          have hf1 : Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 1) =
              Finset.univ.image singV := by
            ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hw1
              have : ∀ u : Vertex 4, weight u = 1 → ∃ m : Fin 4, u = singV m := by decide
              obtain ⟨m, rfl⟩ := this w (congrArg Fin.val hw1)
              exact ⟨m, rfl⟩
            · rintro ⟨m, rfl⟩; ext; exact weight_singV m
          have hinj : Function.Injective singV := fun m₁ m₂ h ↦ by
            by_contra hne
            have := congrFun h m₁
            simp [singV, bot4V, hne] at this
          rw [hf1, Finset.sum_image (fun m₁ _ m₂ _ h ↦ hinj h)] at hs
          simpa [p] using hs
        refine ⟨a - ∑ m ∈ Finset.univ.erase n, (hK P (lagW3 m))⁻¹, ?_⟩
        rw [map_sub, map_sum, ← hsum1, ← Finset.add_sum_erase _ _ (Finset.mem_univ n)]
        have hrest : ∑ m ∈ Finset.univ.erase n, p m =
            ∑ m ∈ Finset.univ.erase n, toE (hK P (lagW3 m))⁻¹ := by
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hmn : m ≠ n := Finset.ne_of_mem_erase hm
          have hgm : 1 - r m * p m = 0 := by
            by_contra hbad
            exact hmn (hatMostOne m n hbad hgn)
          exact (hgood_p m hgm).2
        rw [hrest]; ring
    · have hex : ∃ n₁ n₂ : Fin 4, n₁ ≠ n₂ ∧ v n₁ = true ∧ v n₂ = true := by
        have : ∀ u : Vertex 4, weight u = 2 → ∃ n₁ n₂ : Fin 4, n₁ ≠ n₂ ∧ u n₁ = true ∧ u n₂ = true := by
          decide
        exact this v hw
      obtain ⟨n₁, n₂, hne, ht1, ht2⟩ := hex
      have hgood : ∃ n : Fin 4, 1 - r n * p n = 0 ∧ v n = true := by
        by_cases h1' : 1 - r n₁ * p n₁ = 0
        · exact ⟨n₁, h1', ht1⟩
        · by_cases h2' : 1 - r n₂ * p n₂ = 0
          · exact ⟨n₂, h2', ht2⟩
          · exact absurd (hatMostOne n₁ n₂ h1' h2') hne
      obtain ⟨n, hgn, hvn⟩ := hgood
      set u : Vertex 4 := update v n false
      have hun : u n = false := by simp [u]
      have huw : weight u ≤ 2 := by
        have : ∀ w : Vertex 4, ∀ m : Fin 4, weight w = 2 → w m = true → weight (update w m false) ≤ 2 := by
          decide
        exact this v n hw hvn
      have huv : update u n true = v := by
        funext m; by_cases hm : m = n
        · subst hm; simp [u, hvn]
        · simp [u, hm]
      refine ⟨hK P u / hK P (lagW3 n), ?_⟩
      rw [← huv]
      exact hgood_upd n hgn hun huw
    · have hex : ∃ n₁ n₂ : Fin 4, n₁ ≠ n₂ ∧ v n₁ = true ∧ v n₂ = true := by
        have : ∀ u : Vertex 4, weight u = 3 → ∃ n₁ n₂ : Fin 4, n₁ ≠ n₂ ∧ u n₁ = true ∧ u n₂ = true := by
          decide
        exact this v hw
      obtain ⟨n₁, n₂, hne, ht1, ht2⟩ := hex
      have hgood : ∃ n : Fin 4, 1 - r n * p n = 0 ∧ v n = true := by
        by_cases h1' : 1 - r n₁ * p n₁ = 0
        · exact ⟨n₁, h1', ht1⟩
        · by_cases h2' : 1 - r n₂ * p n₂ = 0
          · exact ⟨n₂, h2', ht2⟩
          · exact absurd (hatMostOne n₁ n₂ h1' h2') hne
      obtain ⟨n, hgn, hvn⟩ := hgood
      set u : Vertex 4 := update v n false
      have hun : u n = false := by simp [u]
      have huw : weight u ≤ 2 := by
        have : ∀ w : Vertex 4, ∀ m : Fin 4, weight w = 3 → w m = true → weight (update w m false) ≤ 2 := by
          decide
        exact this v n hw hvn
      have huv : update u n true = v := by
        funext m; by_cases hm : m = n
        · subst hm; simp [u, hvn]
        · simp [u, hm]
      refine ⟨hK P u / hK P (lagW3 n), ?_⟩
      rw [← huv]
      exact hgood_upd n hgn hun huw
    · have hv : v = top4V := (weightFin5_eq_four_iff v).mp (Fin.ext hw)
      exact ⟨1, by rw [hv, gE_top h1, map_one]⟩
  exact Classical.axiomOfChoice hall

end RankOneNonzeroBlock

/-! ### Section 4: Zero-singleton-block collapse (`o1-one-step-zero-singleton-block.md` §§2–5) -/

section ZeroSingletonBlock

variable {K : Type*} [Field K]

private theorem zeroDiagMat_cubeRoot_mul_left {R : Type*} [CommRing R] {ζ : R} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    zeroDiagMat (![1, ζ ^ 2, ζ, 1] : Fin 4 → R) * zeroDiagMat (![1, ζ, ζ ^ 2, 1] : Fin 4 → R) = 1 := by
  have h2 : ζ ^ 2 = -ζ - 1 := by linear_combination hζ
  have h3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
  have h4 : ζ ^ 4 = ζ := by linear_combination ζ * h3
  have hB : zeroDiagMat (![1, ζ ^ 2, ζ, 1] : Fin 4 → R) =
      Matrix.of ![![0, 1, ζ ^ 2, ζ, 1], ![1, 0, ζ ^ 2, ζ, 1], ![1, ζ ^ 2, 0, ζ, 1],
                  ![1, ζ ^ 2, ζ, 0, 1], ![1, ζ ^ 2, ζ, 1, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hC : zeroDiagMat (![1, ζ, ζ ^ 2, 1] : Fin 4 → R) =
      Matrix.of ![![0, 1, ζ, ζ ^ 2, 1], ![1, 0, ζ, ζ ^ 2, 1], ![1, ζ, 0, ζ ^ 2, 1],
                  ![1, ζ, ζ ^ 2, 0, 1], ![1, ζ, ζ ^ 2, 1, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hB, hC]
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [Matrix.mul_apply, Fin.sum_univ_five, Matrix.of_apply];
     ring_nf; simp only [h4, h3, h2]; ring)

/-- Generic inverse identity for the cube-root zero-diagonal matrices over any commutative ring `R`. -/
private theorem zeroDiagMat_cubeRoot_mul {R : Type*} [CommRing R] {ζ : R} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    zeroDiagMat (![1, ζ ^ 2, ζ, 1] : Fin 4 → R) * zeroDiagMat (![1, ζ, ζ ^ 2, 1] : Fin 4 → R) = 1 ∧
    zeroDiagMat (![1, ζ, ζ ^ 2, 1] : Fin 4 → R) * zeroDiagMat (![1, ζ ^ 2, ζ, 1] : Fin 4 → R) = 1 := by
  refine ⟨zeroDiagMat_cubeRoot_mul_left hζ, ?_⟩
  have hζ' : (ζ ^ 2) ^ 2 + ζ ^ 2 + 1 = 0 := by linear_combination (ζ ^ 2 - ζ + 1) * hζ
  have h4 : (ζ ^ 2) ^ 2 = ζ := by linear_combination (ζ ^ 2 - ζ) * hζ
  have h := zeroDiagMat_cubeRoot_mul_left hζ'
  simpa only [h4] using h

/-- §2: Rank-one edge-column interval lemma. -/
theorem edge_column_interval {F : Type*} [Field F] {s u : Fin 4 → F}
    (hs : ∀ a, s a ≠ 0) (hu : ∃ a, u a ≠ 0)
    {d : Fin 5 → F} {f : (a b : Fin 4) → a ≤ b → F}
    (h1 : ∀ (a b : Fin 4) (hab : a ≤ b), d a.castSucc * f a b hab = s b * u a)
    (h2 : ∀ (a b : Fin 4) (hab : a ≤ b), d b.succ * f a b hab = s a * u b) :
    ∃ (k l : Fin 4) (lam d₀ : F), k ≤ l ∧ lam ≠ 0 ∧ d₀ ≠ 0 ∧
      (∀ a : Fin 4, u a = if k ≤ a ∧ a ≤ l then lam * s a else 0) ∧
      (∀ i : Fin 5, d i = if k.castSucc ≤ i ∧ i ≤ l.succ then d₀ else 0) := by
  classical
  set S : Finset (Fin 4) := Finset.univ.filter (fun a ↦ u a ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨a, ha⟩ := hu
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  set k : Fin 4 := S.min' hS
  set l : Fin 4 := S.max' hS
  have hk_mem : k ∈ S := Finset.min'_mem S hS
  have hl_mem : l ∈ S := Finset.max'_mem S hS
  have huk : u k ≠ 0 := (Finset.mem_filter.mp hk_mem).2
  have hul : u l ≠ 0 := (Finset.mem_filter.mp hl_mem).2
  have hkl : k ≤ l := Finset.min'_le S l hl_mem
  have hlt_k (a : Fin 4) (ha : a < k) : u a = 0 := by
    by_contra hne
    have hmem : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩
    exact absurd (Finset.min'_le S a hmem) (not_le_of_gt ha)
  have hgt_l (a : Fin 4) (ha : l < a) : u a = 0 := by
    by_contra hne
    have hmem : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ a, hne⟩
    exact absurd (Finset.le_max' S a hmem) (not_le_of_gt ha)
  have hadj_eq (a : Fin 4) (hua : u a ≠ 0) : d a.castSucc = d a.succ ∧ d a.castSucc ≠ 0 := by
    have ha1 := h1 a a le_rfl
    have ha2 := h2 a a le_rfl
    have hne : s a * u a ≠ 0 := mul_ne_zero (hs a) hua
    have hfne : f a a le_rfl ≠ 0 := fun h0 ↦ hne (by rw [h0, mul_zero] at ha1; exact ha1.symm)
    have hdne : d a.castSucc ≠ 0 := fun h0 ↦ hne (by rw [h0, zero_mul] at ha1; exact ha1.symm)
    refine ⟨mul_right_cancel₀ hfne (ha1.trans ha2.symm), hdne⟩
  have hd_k_ne : d k.castSucc ≠ 0 := (hadj_eq k huk).2
  have hratio (b : Fin 4) (hkb : k ≤ b) :
      d b.succ * (s b * u k) = s k * u b * d k.castSucc := by
    have hb1 := h1 k b hkb
    have hb2 := h2 k b hkb
    calc d b.succ * (s b * u k)
        = d b.succ * (d k.castSucc * f k b hkb) := by rw [hb1]
      _ = (d b.succ * f k b hkb) * d k.castSucc := by ring
      _ = s k * u b * d k.castSucc := by rw [hb2]
  have hu_in (a : Fin 4) (hka : k ≤ a) (hal : a ≤ l) : u a ≠ 0 := by
    by_contra hu0
    have hprop : ∀ m : ℕ, a.val ≤ m → (hm : m ≤ l.val) → u ⟨m, by omega⟩ = 0 := by
      intro m
      induction m with
      | zero =>
        intro hge hm
        have ha0 : a = ⟨0, by omega⟩ := Fin.ext (Nat.le_zero.mp hge)
        rwa [← ha0]
      | succ m ih =>
        intro hge hm
        by_cases heq : m + 1 = a.val
        · have hae : a = ⟨m + 1, by omega⟩ := Fin.ext heq.symm
          rwa [← hae]
        · have hm0 : u ⟨m, by omega⟩ = 0 := ih (by omega) (by omega)
          have hkm : k ≤ (⟨m, by omega⟩ : Fin 4) := by
            show k.val ≤ m; have : k.val ≤ a.val := hka; omega
          have hrm := hratio ⟨m, by omega⟩ hkm
          rw [hm0, mul_zero, zero_mul] at hrm
          have hdm0 : d (⟨m, by omega⟩ : Fin 4).succ = 0 :=
            (mul_eq_zero.mp hrm).resolve_right (mul_ne_zero (hs _) huk)
          have hcast : (⟨m + 1, by omega⟩ : Fin 4).castSucc = (⟨m, by omega⟩ : Fin 4).succ := by
            ext; rfl
          have h1m := h1 ⟨m + 1, by omega⟩ ⟨m + 1, by omega⟩ le_rfl
          rw [hcast, hdm0, zero_mul] at h1m
          exact (mul_eq_zero.mp h1m.symm).resolve_left (hs _)
    exact hul (by convert hprop l.val hal le_rfl)
  have hd_in : ∀ (m : ℕ) (hm : m < 5), k.val ≤ m → m ≤ l.val + 1 →
      d ⟨m, hm⟩ = d k.castSucc := by
    intro m
    induction m with
    | zero =>
      intro hm hge _
      have hk0 : k.castSucc = ⟨0, hm⟩ := Fin.ext (by show k.val = 0; omega)
      rw [hk0]
    | succ m ih =>
      intro hm hge hle
      by_cases heq : m + 1 = k.val
      · have hke : k.castSucc = ⟨m + 1, hm⟩ := Fin.ext heq.symm
        rw [hke]
      · have hm_lt4 : m < 4 := by omega
        have hkm : k ≤ (⟨m, hm_lt4⟩ : Fin 4) := by show k.val ≤ m; omega
        have hml : (⟨m, hm_lt4⟩ : Fin 4) ≤ l := by show m ≤ l.val; omega
        have hsucc : (⟨m + 1, hm⟩ : Fin 5) = (⟨m, hm_lt4⟩ : Fin 4).succ := Fin.ext rfl
        have hcast : (⟨m, by omega⟩ : Fin 5) = (⟨m, hm_lt4⟩ : Fin 4).castSucc := Fin.ext rfl
        rw [hsucc, ← (hadj_eq ⟨m, hm_lt4⟩ (hu_in _ hkm hml)).1, ← hcast]
        exact ih (by omega) (by omega) (by omega)
  set lam : F := u k / s k
  have hlam : lam ≠ 0 := div_ne_zero huk (hs k)
  refine ⟨k, l, lam, d k.castSucc, hkl, hlam, hd_k_ne, ?_, ?_⟩
  · intro a
    by_cases hka : k ≤ a
    · by_cases hal : a ≤ l
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hka, hal⟩ h]
        have hda : d a.succ = d k.castSucc :=
          hd_in a.succ.val a.succ.isLt (by show k.val ≤ a.val + 1; have : k.val ≤ a.val := hka; omega)
            (by show a.val + 1 ≤ l.val + 1; have : a.val ≤ l.val := hal; omega)
        have hr := hratio a hka
        rw [hda] at hr
        have hcancel2 : s a * u k = s k * u a := mul_right_cancel₀ hd_k_ne (by linear_combination hr)
        dsimp only [lam]
        field_simp [hs k]
        linear_combination -hcancel2
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hal]
        exact hgt_l a (lt_of_not_ge hal)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hka]
      exact hlt_k a (lt_of_not_ge hka)
  · intro i
    by_cases hki : k.castSucc ≤ i
    · by_cases hil : i ≤ l.succ
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hki, hil⟩ h]
        exact hd_in i.val i.isLt hki hil
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hil]
        have hgt : l.val + 1 < i.val := lt_of_not_ge hil
        set b : Fin 4 := ⟨i.val - 1, by omega⟩
        have hb_succ : b.succ = i := Fin.ext (by show i.val - 1 + 1 = i.val; omega)
        have hkb : k ≤ b := by show k.val ≤ i.val - 1; have : k.val ≤ l.val := hkl; omega
        have hlb : l < b := by show l.val < i.val - 1; omega
        have hr := hratio b hkb
        rw [hb_succ, hgt_l b hlb, mul_zero, zero_mul] at hr
        exact (mul_eq_zero.mp hr).resolve_right (mul_ne_zero (hs b) huk)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 hki]
      have hlt : i.val < k.val := lt_of_not_ge hki
      set a : Fin 4 := ⟨i.val, by omega⟩
      have ha_cast : a.castSucc = i := Fin.ext rfl
      have hak : a ≤ k := by show i.val ≤ k.val; omega
      have hak_lt : a < k := by show i.val < k.val; exact hlt
      have hb1 := h1 a k hak
      have hb2 := h2 a k hak
      rw [ha_cast, hlt_k a hak_lt, mul_zero] at hb1
      have hne : s a * u k ≠ 0 := mul_ne_zero (hs a) huk
      have hfne : f a k hak ≠ 0 := fun h0 ↦ hne (by rw [h0, mul_zero] at hb2; exact hb2.symm)
      exact (mul_eq_zero.mp hb1).resolve_right hfne

/-- §3: When `M₁ = 0`, `p = a(1, ζ, ζ^2, 1)` and `r = (1, ζ^2, ζ, 1)/a` with `ζ^2 + ζ + 1 = 0`,
and `zeroDiagMat rbar` and `zeroDiagMat pbar` are mutual inverses. -/
theorem singletonBlock_eq_zero_cubeRoot {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) {a b c d : K} (h1 : IsOneStepLayerForm P a b c d)
    (hM1 : singletonBlock (fun n ↦ toE (hK P (lagW3 n))) (fun n ↦ gE P a b c d (singV n)) = 0) :
    ∃ ζ : LayerField K, ζ ^ 2 + ζ + 1 = 0 ∧
      (fun n ↦ gE P a b c d (singV n)) = (fun n ↦ toE a * (![1, ζ, ζ ^ 2, 1] : Fin 4 → LayerField K) n) ∧
      (fun n ↦ toE (hK P (lagW3 n))) = (fun n ↦ toE a⁻¹ * (![1, ζ ^ 2, ζ, 1] : Fin 4 → LayerField K) n) ∧
      zeroDiagMat (![1, ζ ^ 2, ζ, 1] : Fin 4 → LayerField K) *
        zeroDiagMat (![1, ζ, ζ ^ 2, 1] : Fin 4 → LayerField K) = 1 ∧
      zeroDiagMat (![1, ζ, ζ ^ 2, 1] : Fin 4 → LayerField K) *
        zeroDiagMat (![1, ζ ^ 2, ζ, 1] : Fin 4 → LayerField K) = 1 := by
  set r : Fin 4 → LayerField K := fun n ↦ toE (hK P (lagW3 n))
  set p : Fin 4 → LayerField K := fun n ↦ gE P a b c d (singV n)
  have haE : toE a ≠ (0 : LayerField K) := toE_ne_zero h1.1
  have hrp (n : Fin 4) : r n * p n = 1 := by
    have h := singletonBlock_row_sub r p n n.castSucc
    rw [hM1] at h
    simp only [Matrix.zero_apply, sub_zero, ite_true, castSucc_ne_succ n, ite_false,
      mul_one] at h
    linear_combination h
  have hpne (n : Fin 4) : p n ≠ 0 := fun h0 ↦ by
    have h := hrp n; rw [h0, mul_zero] at h; exact zero_ne_one h
  have hsum_p : p 0 + p 1 + p 2 + p 3 = toE a := by
    have hs := sum_gE_weight h1 1
    have hf1 : Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 1) =
        Finset.univ.image singV := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hw1
        have : ∀ u : Vertex 4, weight u = 1 → ∃ m : Fin 4, u = singV m := by decide
        obtain ⟨m, rfl⟩ := this w (congrArg Fin.val hw1)
        exact ⟨m, rfl⟩
      · rintro ⟨m, rfl⟩; ext; exact weight_singV m
    have hinj : Function.Injective singV := fun m₁ m₂ h ↦ by
      by_contra hne; have := congrFun h m₁; simp [singV, bot4V, hne] at this
    rw [hf1, Finset.sum_image (fun m₁ _ m₂ _ h ↦ hinj h), Fin.sum_univ_four] at hs
    simpa [p] using hs
  have hsum_r : r 0 + r 1 + r 2 + r 3 = toE a⁻¹ := by
    have hs := sum_hK_weight hQ h1 3
    have hf3 : Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 3) =
        Finset.univ.image lagW3 := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hw3; exact ⟨lagW3Idx w, lagW3_lagW3Idx w (congrArg Fin.val hw3)⟩
      · rintro ⟨m, rfl⟩; ext; exact weight_lagW3 m
    have hinj : Function.Injective lagW3 := fun m₁ m₂ h ↦ by
      have := congrArg lagW3Idx h; simpa [lagW3Idx_lagW3] using this
    rw [hf3, Finset.sum_image (fun m₁ _ m₂ _ h ↦ hinj h), Fin.sum_univ_four] at hs
    have hmap := congrArg toE hs
    simpa [r, map_add] using hmap
  have hBC (i k : Fin 5) : (zeroDiagMat r * zeroDiagMat p) i k = (1 : Matrix (Fin 5) (Fin 5) (LayerField K)) i k := by
    have h := congrFun (congrFun hM1 i) k
    exact (sub_eq_zero.mp h).symm
  have hp0 : p 0 = toE a := by
    have h := hBC 0 0
    simp only [Matrix.mul_apply, Fin.sum_univ_five, zeroDiagMat, Matrix.one_apply, ite_true] at h
    have h' : (r 0 + r 1 + r 2 + r 3) * p 0 = 1 := by
      have h'' : 0 + r 0 * p 0 + r 1 * p 0 + r 2 * p 0 + r 3 * p 0 = 1 := by
        simpa [ell] using h
      linear_combination h''
    rw [hsum_r, map_inv₀] at h'
    field_simp [haE] at h'
    exact h'
  have hp3 : p 3 = toE a := by
    have h := hBC 4 4
    simp only [Matrix.mul_apply, Fin.sum_univ_five, zeroDiagMat, Matrix.one_apply, ite_true] at h
    have h' : (r 0 + r 1 + r 2 + r 3) * p 3 = 1 := by
      have h'' : r 0 * p 3 + r 1 * p 3 + r 2 * p 3 + r 3 * p 3 + 0 = 1 := by
        simpa [ell] using h
      linear_combination h''
    rw [hsum_r, map_inv₀] at h'
    field_simp [haE] at h'
    exact h'
  have hr0 : r 0 = toE a⁻¹ := by
    have h := hrp 0; rw [hp0] at h; rw [map_inv₀]; field_simp [haE]; linear_combination h
  have hr3 : r 3 = toE a⁻¹ := by
    have h := hrp 3; rw [hp3] at h; rw [map_inv₀]; field_simp [haE]; linear_combination h
  have hp12 : p 1 + p 2 = -toE a := by linear_combination hsum_p - hp0 - hp3
  have h03 : (r 0 + r 1) * p 2 + 1 = 0 := by
    have h := hBC 0 3
    simp only [Matrix.mul_apply, Fin.sum_univ_five, zeroDiagMat, Matrix.one_apply] at h
    have h'' : 0 + r 0 * p 2 + r 1 * p 2 + 0 + r 3 * p 3 = 0 := by
      simpa [ell] using h
    rw [hrp 3] at h''
    linear_combination h''
  set ζ : LayerField K := p 1 / toE a
  have hp1 : p 1 = toE a * ζ := by dsimp only [ζ]; field_simp [haE]
  have hp2_lin : p 2 = -toE a * (1 + ζ) := by linear_combination hp12 - hp1
  have hζne : ζ ≠ 0 := div_ne_zero (hpne 1) haE
  have hr1_eq : r 1 = (toE a * ζ)⁻¹ := by
    have h := hrp 1; rw [hp1] at h; field_simp [haE, hζne]; linear_combination h
  have hζ : ζ ^ 2 + ζ + 1 = 0 := by
    have h := h03
    rw [hr0, hr1_eq, hp2_lin, map_inv₀] at h
    field_simp [haE, hζne] at h
    linear_combination -h
  have hp2 : p 2 = toE a * ζ ^ 2 := by
    rw [hp2_lin]; linear_combination -toE a * hζ
  have hr1 : r 1 = toE a⁻¹ * ζ ^ 2 := by
    rw [hr1_eq, map_inv₀]; field_simp [haE, hζne]
    linear_combination -(ζ - 1) * hζ
  have hr2 : r 2 = toE a⁻¹ * ζ := by
    have h := hrp 2; rw [hp2] at h
    have hprod : (r 2 * toE a - ζ) * ζ ^ 2 = 0 := by
      linear_combination h - (ζ - 1) * hζ
    have hmul : r 2 * toE a = ζ :=
      sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (pow_ne_zero 2 hζne))
    rw [map_inv₀]; field_simp [haE]; exact hmul
  obtain ⟨hBC1, hCB1⟩ := zeroDiagMat_cubeRoot_mul hζ
  refine ⟨ζ, hζ, ?_, ?_, hBC1, hCB1⟩
  · funext n; fin_cases n
    · simpa [p] using hp0
    · simpa [p] using hp1
    · simpa [p] using hp2
    · simpa [p] using hp3
  · funext n; fin_cases n
    · simpa [r] using hr0
    · simpa [r] using hr1
    · simpa [r] using hr2
    · simpa [r] using hr3

private def pairInit (a b : Fin 4) (hab : a ≤ b) : Cube.InitialVertex 4 :=
  ⟨fun k ↦ decide (k = a.castSucc ∨ k = b.succ), by
    have : ∀ a' b' : Fin 4, a' ≤ b' →
        weight (fun k : Fin 5 ↦ decide (k = a'.castSucc ∨ k = b'.succ)) < 4 := by decide
    exact this a b hab⟩

private def tripleInit (a b : Fin 4) (hab : a ≤ b) : Cube.InitialVertex 4 :=
  ⟨fun k ↦ decide (k ≠ a.castSucc ∧ k ≠ b.succ), by
    have : ∀ a' b' : Fin 4, a' ≤ b' →
        weight (fun k : Fin 5 ↦ decide (k ≠ a'.castSucc ∧ k ≠ b'.succ)) < 4 := by decide
    exact this a b hab⟩

private theorem removeNth_pairInit_left (a b : Fin 4) (hab : a ≤ b) :
    (Fin.removeNth a.castSucc (pairInit a b hab).val : Vertex 4) = singV b := by
  have : ∀ a' b' : Fin 4, a' ≤ b' →
      (Fin.removeNth a'.castSucc (fun k : Fin 5 ↦ decide (k = a'.castSucc ∨ k = b'.succ)) : Vertex 4) =
      singV b' := by decide
  exact this a b hab

private theorem removeNth_pairInit_right (a b : Fin 4) (hab : a ≤ b) :
    (Fin.removeNth b.succ (pairInit a b hab).val : Vertex 4) = singV a := by
  have : ∀ a' b' : Fin 4, a' ≤ b' →
      (Fin.removeNth b'.succ (fun k : Fin 5 ↦ decide (k = a'.castSucc ∨ k = b'.succ)) : Vertex 4) =
      singV a' := by decide
  exact this a b hab

private theorem removeNth_tripleInit_left (a b : Fin 4) (hab : a ≤ b) :
    (Fin.removeNth a.castSucc (tripleInit a b hab).val : Vertex 4) = lagW3 b := by
  have : ∀ a' b' : Fin 4, a' ≤ b' →
      (Fin.removeNth a'.castSucc (fun k : Fin 5 ↦ decide (k ≠ a'.castSucc ∧ k ≠ b'.succ)) : Vertex 4) =
      lagW3 b' := by decide
  exact this a b hab

private theorem removeNth_tripleInit_right (a b : Fin 4) (hab : a ≤ b) :
    (Fin.removeNth b.succ (tripleInit a b hab).val : Vertex 4) = lagW3 a := by
  have : ∀ a' b' : Fin 4, a' ≤ b' →
      (Fin.removeNth b'.succ (fun k : Fin 5 ↦ decide (k ≠ a'.castSucc ∧ k ≠ b'.succ)) : Vertex 4) =
      lagW3 a' := by decide
  exact this a b hab

private theorem ell_castSucc_succ_le (a b : Fin 4) (hab : a ≤ b) :
    ell a.castSucc b.succ = b := by
  have : ∀ a' b' : Fin 4, a' ≤ b' → ell a'.castSucc b'.succ = b' := by decide
  exact this a b hab

private theorem ell_succ_castSucc_le (a b : Fin 4) (hab : a ≤ b) :
    ell b.succ a.castSucc = a := by
  have : ∀ a' b' : Fin 4, a' ≤ b' → ell b'.succ a'.castSucc = a' := by decide
  exact this a b hab

private theorem sum_filter_weight2 {R : Type*} [AddCommMonoid R] (f : Vertex 4 → R) :
    ∑ v ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 2), f v =
      f (pairV 0 1) + f (pairV 0 2) + f (pairV 0 3) +
      f (pairV 1 2) + f (pairV 1 3) + f (pairV 2 3) := by
  have hf2 : Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 2) =
      {pairV 0 1, pairV 0 2, pairV 0 3, pairV 1 2, pairV 1 3, pairV 2 3} := by decide
  rw [hf2]
  have h1 : pairV 0 1 ∉ ({pairV 0 2, pairV 0 3, pairV 1 2, pairV 1 3, pairV 2 3} : Finset (Vertex 4)) := by decide
  have h2 : pairV 0 2 ∉ ({pairV 0 3, pairV 1 2, pairV 1 3, pairV 2 3} : Finset (Vertex 4)) := by decide
  have h3 : pairV 0 3 ∉ ({pairV 1 2, pairV 1 3, pairV 2 3} : Finset (Vertex 4)) := by decide
  have h4 : pairV 1 2 ∉ ({pairV 1 3, pairV 2 3} : Finset (Vertex 4)) := by decide
  have h5 : pairV 1 3 ∉ ({pairV 2 3} : Finset (Vertex 4)) := by decide
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
      Finset.sum_insert h4, Finset.sum_insert h5, Finset.sum_singleton]
  ac_rfl

/-- §4: Pair-block vanishing under `M₁ = 0` and span ≤ 1. -/
private theorem pair_block_zero_of_rank_le_one {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) {a b c d : K} (h1 : IsOneStepLayerForm P a b c d)
    {L : DevRing K} {dvec : Fin 5 → LayerField K}
    (hdvec : ∀ i : Fin 5, LOneStep P a b c d i = C (dvec i) * L)
    {ζ : LayerField K} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hr_eq : (fun n ↦ toE (hK P (lagW3 n))) =
      (fun n ↦ toE a⁻¹ * (![1, ζ ^ 2, ζ, 1] : Fin 4 → LayerField K) n))
    (hBC1 : zeroDiagMat (![1, ζ ^ 2, ζ, 1] : Fin 4 → LayerField K) *
      zeroDiagMat (![1, ζ, ζ ^ 2, 1] : Fin 4 → LayerField K) = 1)
    (hCB1 : zeroDiagMat (![1, ζ, ζ ^ 2, 1] : Fin 4 → LayerField K) *
      zeroDiagMat (![1, ζ ^ 2, ζ, 1] : Fin 4 → LayerField K) = 1) :
    (∀ n : Fin 4, hK P (singV n) = 0) ∧ (∀ v : Vertex 4, weight v = 2 → gE P a b c d v = 0) := by
  have haE : toE a ≠ (0 : LayerField K) := toE_ne_zero h1.1
  set pbar : Fin 4 → LayerField K := ![1, ζ, ζ ^ 2, 1]
  set rbar : Fin 4 → LayerField K := ![1, ζ ^ 2, ζ, 1]
  set Bmat : Matrix (Fin 5) (Fin 5) (LayerField K) := zeroDiagMat rbar
  set Cmat : Matrix (Fin 5) (Fin 5) (LayerField K) := zeroDiagMat pbar
  have hζne : ζ ≠ 0 := fun h0 ↦ by rw [h0] at hζ; norm_num at hζ
  have hpbar_ne (n : Fin 4) : pbar n ≠ 0 := by fin_cases n <;> simp [pbar, hζne]
  have hrbar_ne (n : Fin 4) : rbar n ≠ 0 := by fin_cases n <;> simp [rbar, hζne]
  have hpr_one (n : Fin 4) : pbar n * rbar n = 1 := by
    fin_cases n
    · simp [pbar, rbar]
    · simp only [pbar, rbar]; change ζ * ζ ^ 2 = 1; linear_combination (ζ - 1) * hζ
    · simp only [pbar, rbar]; change ζ ^ 2 * ζ = 1; linear_combination (ζ - 1) * hζ
    · simp [pbar, rbar]
  have hLcoeff (i : Fin 5) (M : Cube.InitialVertex 4) :
      (LOneStep P a b c d i).coeff (Finsupp.single M 1) =
        (if M.val i = true then toE (hK P (Fin.removeNth i M.val)) else 0) -
        ∑ j : Fin 5, Bmat i j *
          (if M.val j = false then gE P a b c d (Fin.removeNth j M.val) / toE a else 0) := by
    rw [LOneStep, coeff_LForm]
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; simp [Bmat, zeroDiagMat]
    · by_cases hMj : M.val j = false
      · have hij : i ≠ j := Ne.symm hji
        have hcond : j ≠ i ∧ M.val j = false := ⟨hji, hMj⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
            ite_eq_left_iff.mpr fun h ↦ absurd hMj h]
        simp only [Bmat, zeroDiagMat, hij, ite_false]
        have hrj : toE (hK P (lagW3 (ell i j))) = toE a⁻¹ * rbar (ell i j) :=
          congrFun hr_eq (ell i j)
        rw [hrj, map_inv₀]
        field_simp [haE]
      · simp [hMj]
  have hadj_bar (n : Fin 4) {v : Vertex 4} (hv : v n = false) (hw : weight v ≤ 2) :
      (LOneStep P a b c d n.castSucc - LOneStep P a b c d n.succ).coeff
          (Finsupp.single ⟨Fin.insertNth n.castSucc true v, weight_insertNth_true_le_three hw n.castSucc⟩ 1) =
        toE (hK P v) - rbar n * (gE P a b c d (update v n true) / toE a) := by
    have h := coeff_LForm_adjacent_sub (gE P a b c d) (fun w ↦ toE (hK P w)) n hv hw
    change (LOneStep P a b c d n.castSucc - LOneStep P a b c d n.succ).coeff _ = _ at h
    rw [h]
    have hrn : toE (hK P (lagW3 n)) = toE a⁻¹ * rbar n := congrFun hr_eq n
    rw [hrn, map_inv₀]
    field_simp [haE]
  set h1v : Fin 4 → LayerField K := fun n ↦ toE (hK P (singV n))
  set q2v : Vertex 4 → LayerField K := fun v ↦ gE P a b c d v / toE a
  set d' : Fin 5 → LayerField K := fun i ↦ ∑ j : Fin 5, Cmat i j * dvec j
  have hd_from_d' (i : Fin 5) : dvec i = ∑ j : Fin 5, Bmat i j * d' j := by
    simp only [d', Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum : ∑ k : Fin 5, ∑ j : Fin 5, Bmat i j * (Cmat j k * dvec k) =
        ∑ k : Fin 5, (Bmat * Cmat) i k * dvec k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum, hBC1]
    simp [Matrix.one_apply]
  have hd_adj_of_d' (n : Fin 4) (heq : d' n.castSucc = d' n.succ) :
      dvec n.castSucc = dvec n.succ := by
    have hsub : dvec n.castSucc - dvec n.succ =
        ∑ j : Fin 5, (Bmat n.castSucc j - Bmat n.succ j) * d' j := by
      rw [hd_from_d' n.castSucc, hd_from_d' n.succ, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have h0 : dvec n.castSucc - dvec n.succ = 0 := by
      rw [hsub]
      simp_rw [Bmat, zeroDiagMat_row_sub]
      have hsplit : ∀ j : Fin 5,
          rbar n * ((if j = n.succ then 1 else 0) - (if j = n.castSucc then 1 else 0)) * d' j =
          (if j = n.succ then rbar n * d' j else 0) -
            (if j = n.castSucc then rbar n * d' j else 0) := by
        intro j
        by_cases h1' : j = n.succ
        · subst h1'; simp [Ne.symm (castSucc_ne_succ n)]
        · by_cases h2' : j = n.castSucc
          · subst h2'; simp [castSucc_ne_succ n]
          · simp [h1', h2']
      simp_rw [hsplit]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp [heq]
    exact sub_eq_zero.mp h0
  have hK2 (i : Fin 5) (M : Cube.InitialVertex 4) :
      d' i * L.coeff (Finsupp.single M 1) =
        (∑ j : Fin 5, Cmat i j * (if M.val j = true then toE (hK P (Fin.removeNth j M.val)) else 0)) -
        (if M.val i = false then q2v (Fin.removeNth i M.val) else 0) := by
    have hmul : d' i * L.coeff (Finsupp.single M 1) =
        ∑ j : Fin 5, Cmat i j * (LOneStep P a b c d j).coeff (Finsupp.single M 1) := by
      simp only [d', Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [hdvec j, coeff_C_mul, mul_assoc]
    rw [hmul]
    simp_rw [hLcoeff, mul_sub, Finset.sum_sub_distrib]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum : ∑ k : Fin 5, ∑ j : Fin 5,
        Cmat i j * (Bmat j k * (if M.val k = false then q2v (Fin.removeNth k M.val) else 0)) =
        ∑ k : Fin 5, (Cmat * Bmat) i k *
          (if M.val k = false then q2v (Fin.removeNth k M.val) else 0) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum, hCB1, Finset.sum_eq_single i]
    · simp []
    · intro k _ hki; simp [Ne.symm hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  suffices hpair_vanish : (∀ n : Fin 4, h1v n = 0) ∧ (∀ v : Vertex 4, weight v = 2 → q2v v = 0) by
    exact ⟨fun n ↦ toE_injective (by simpa [h1v] using hpair_vanish.1 n),
      fun v hv ↦ (div_eq_zero_iff.mp (hpair_vanish.2 v hv)).resolve_right haE⟩
  by_cases hh : ∀ n : Fin 4, h1v n = 0
  · refine ⟨hh, fun v hv ↦ ?_⟩
    by_contra hqv
    have hH0_of_w2 (i : Fin 5) (M : Cube.InitialVertex 4) (hMw : weight M.val = 2) :
        ∑ j : Fin 5, Cmat i j *
          (if M.val j = true then toE (hK P (Fin.removeNth j M.val)) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      by_cases hMj : M.val j = true
      · simp only [hMj, ite_true]
        have hrw : weight (Fin.removeNth j M.val : Vertex 4) = 1 := by
          have hins : (Fin.insertNth j true (Fin.removeNth j M.val) : Vertex 5) = M.val := by
            rw [← hMj, Fin.insertNth_self_removeNth]
          have hwi := weight_insertNth_true j (Fin.removeNth j M.val)
          rw [hins, hMw] at hwi; omega
        have hex : ∃ n : Fin 4, (Fin.removeNth j M.val : Vertex 4) = singV n := by
          have : ∀ u : Vertex 4, weight u = 1 → ∃ n : Fin 4, u = singV n := by decide
          exact this _ hrw
        obtain ⟨n, hn⟩ := hex
        rw [hn]; change Cmat i j * h1v n = 0; rw [hh n, mul_zero]
      · simp [hMj]
    have hd'_ne (i : Fin 5) : d' i ≠ 0 := by
      have hlt : weight (Fin.insertNth i false v : Vertex 5) < 4 := by
        rw [weight_insertNth_false]; omega
      set M : Cube.InitialVertex 4 := ⟨Fin.insertNth i false v, hlt⟩
      have hMw : weight M.val = 2 := by rw [show M.val = Fin.insertNth i false v from rfl, weight_insertNth_false, hv]
      have hKeq := hK2 i M
      have hMi : M.val i = false := by simp [M]
      have hrem : (Fin.removeNth i M.val : Vertex 4) = v := by simp [M]
      rw [hH0_of_w2 i M hMw, hMi, hrem] at hKeq
      simp only [ite_true, zero_sub] at hKeq
      intro h0; rw [h0, zero_mul] at hKeq; exact hqv (neg_eq_zero.mp hKeq.symm)
    have hlt0 : weight (Fin.insertNth 0 false v : Vertex 5) < 4 := by
      rw [weight_insertNth_false]; omega
    set M0 : Cube.InitialVertex 4 := ⟨Fin.insertNth 0 false v, hlt0⟩
    have hM0w : weight M0.val = 2 := by rw [show M0.val = Fin.insertNth 0 false v from rfl, weight_insertNth_false, hv]
    have hexj : ∃ j : Fin 5, M0.val j = true := by
      by_contra hall; push Not at hall
      have h0 : weight M0.val = 0 := by
        simp only [weight, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _; exact hall j
      omega
    obtain ⟨j, hMj⟩ := hexj
    have hKj := hK2 j M0
    rw [hH0_of_w2 j M0 hM0w, hMj] at hKj
    simp only [Bool.true_eq_false, ite_false, sub_zero] at hKj
    have hf0 : L.coeff (Finsupp.single M0 1) = 0 := (mul_eq_zero.mp hKj).resolve_left (hd'_ne j)
    have hK0 := hK2 0 M0
    have hM00 : M0.val 0 = false := by simp [M0]
    have hrem0 : (Fin.removeNth 0 M0.val : Vertex 4) = v := by simp [M0]
    rw [hf0, mul_zero, hH0_of_w2 0 M0 hM0w, hM00, hrem0] at hK0
    simp only [ite_true, zero_sub] at hK0
    exact hqv (neg_eq_zero.mp hK0.symm)
  · exfalso
    push Not at hh
    have hK2_left (a' b' : Fin 4) (hab : a' ≤ b') :
        d' a'.castSucc * L.coeff (Finsupp.single (pairInit a' b' hab) 1) = pbar b' * h1v a' := by
      rw [hK2]
      have hta : (pairInit a' b' hab).val a'.castSucc = true := by simp [pairInit]
      have htb : (pairInit a' b' hab).val b'.succ = true := by simp [pairInit]
      have hne : a'.castSucc ≠ b'.succ := by
        intro h; have h1' := congrArg Fin.val h; have h2' : a'.val ≤ b'.val := hab; simp at h1'; omega
      rw [hta]; simp only [Bool.true_eq_false, ite_false, sub_zero]
      rw [Finset.sum_eq_single b'.succ]
      · rw [htb, removeNth_pairInit_right a' b' hab]
        simp [Cmat, zeroDiagMat, hne, ell_castSucc_succ_le a' b' hab, h1v]
      · intro j _ hjb
        by_cases hja : j = a'.castSucc
        · subst hja; simp [Cmat, zeroDiagMat]
        · have hjf : (pairInit a' b' hab).val j = false := by simp [pairInit, hja, hjb]
          simp [hjf]
      · intro hb; exact absurd (Finset.mem_univ _) hb
    have hK2_right (a' b' : Fin 4) (hab : a' ≤ b') :
        d' b'.succ * L.coeff (Finsupp.single (pairInit a' b' hab) 1) = pbar a' * h1v b' := by
      rw [hK2]
      have hta : (pairInit a' b' hab).val a'.castSucc = true := by simp [pairInit]
      have htb : (pairInit a' b' hab).val b'.succ = true := by simp [pairInit]
      have hne : b'.succ ≠ a'.castSucc := by
        intro h; have h1' := congrArg Fin.val h; have h2' : a'.val ≤ b'.val := hab; simp at h1'; omega
      rw [htb]; simp only [Bool.true_eq_false, ite_false, sub_zero]
      rw [Finset.sum_eq_single a'.castSucc]
      · rw [hta, removeNth_pairInit_left a' b' hab]
        simp [Cmat, zeroDiagMat, hne, ell_succ_castSucc_le a' b' hab, h1v]
      · intro j _ hja
        by_cases hjb : j = b'.succ
        · subst hjb; simp [Cmat, zeroDiagMat]
        · have hjf : (pairInit a' b' hab).val j = false := by simp [pairInit, hja, hjb]
          simp [hjf]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    obtain ⟨k, l, lam, d₀, hkl, hlam, _, hh1_eq, hd'_eq⟩ :=
      edge_column_interval hpbar_ne hh hK2_left hK2_right
    have hgood_rel (n m : Fin 4) (hmn : m ≠ n) (hgood : d' n.castSucc = d' n.succ) :
        q2v (pairV m n) = h1v m / rbar n := by
      have hdeq := hd_adj_of_d' n hgood
      have hLeq : LOneStep P a b c d n.castSucc = LOneStep P a b c d n.succ := by
        rw [hdvec n.castSucc, hdvec n.succ, hdeq]
      have hvm : singV m n = false := by simp [singV, bot4V, Ne.symm hmn]
      have hadj := hadj_bar n hvm (by rw [weight_singV]; omega)
      rw [hLeq, sub_self, mvCoeff_zero] at hadj
      have hhr : h1v m - rbar n * q2v (pairV m n) = 0 := by simpa [pairV, h1v, q2v] using hadj.symm
      field_simp [hrbar_ne n]; linear_combination -hhr
    have hpairV_symm (m n : Fin 4) : pairV m n = pairV n m := by revert m n; decide
    have hkl_cases : (k = 0 ∧ l = 3) ∨ (k = 0 ∧ l = 2) ∨ (k = 1 ∧ l = 3) ∨ (k = 1 ∧ l = 2) := by
      have hno_out (m : Fin 4) (hout : ¬ (k ≤ m ∧ m ≤ l)) (hgoodm : d' m.castSucc = d' m.succ) :
          False := by
        have hgoodk : d' k.castSucc = d' k.succ := by
          rw [hd'_eq k.castSucc, hd'_eq k.succ]
          have h1' : k.castSucc ≤ k.castSucc ∧ k.castSucc ≤ l.succ :=
            ⟨le_rfl, by show k.val ≤ l.val + 1; have : k.val ≤ l.val := hkl; omega⟩
          have h2' : k.castSucc ≤ k.succ ∧ k.succ ≤ l.succ :=
            ⟨by show k.val ≤ k.val + 1; omega, by show k.val + 1 ≤ l.val + 1; have : k.val ≤ l.val := hkl; omega⟩
          rw [ite_eq_left_iff.mpr fun h ↦ absurd h1' h, ite_eq_left_iff.mpr fun h ↦ absurd h2' h]
        have hmk : m ≠ k := fun h ↦ hout (h.symm ▸ ⟨le_rfl, hkl⟩)
        have hq1 := hgood_rel k m hmk hgoodk
        have hq2 := hgood_rel m k (Ne.symm hmk) hgoodm
        rw [hpairV_symm m k] at hq1
        rw [hh1_eq m, ite_eq_right_iff.mpr (fun h ↦ absurd h hout), zero_div] at hq1
        rw [hh1_eq k, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨le_rfl, hkl⟩ h)] at hq2
        rw [hq1] at hq2
        exact div_ne_zero (mul_ne_zero hlam (hpbar_ne k)) (hrbar_ne m) hq2.symm
      have hite0 : ∀ (p q : Prop) [Decidable p] [Decidable q], ¬ p → ¬ q →
          (if p then d₀ else (0 : LayerField K)) = (if q then d₀ else 0) := by
        intro p q _ _ hp hq; simp [hp, hq]
      fin_cases k <;> fin_cases l
      all_goals first
        | (left; exact ⟨rfl, rfl⟩)
        | (right; left; exact ⟨rfl, rfl⟩)
        | (right; right; left; exact ⟨rfl, rfl⟩)
        | (right; right; right; exact ⟨rfl, rfl⟩)
        | (exfalso; exact absurd hkl (by decide))
        | (exfalso; apply hno_out 3 (by decide);
            rw [hd'_eq, hd'_eq]; exact hite0 _ _ (by decide) (by decide))
        | (exfalso; apply hno_out 0 (by decide);
            rw [hd'_eq, hd'_eq]; exact hite0 _ _ (by decide) (by decide))
    rcases hkl_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hgood_all (n : Fin 4) : d' n.castSucc = d' n.succ := by
        rw [hd'_eq n.castSucc, hd'_eq n.succ]
        have h1' : (0 : Fin 4).castSucc ≤ n.castSucc ∧ n.castSucc ≤ (3 : Fin 4).succ := by
          fin_cases n <;> decide
        have h2' : (0 : Fin 4).castSucc ≤ n.succ ∧ n.succ ≤ (3 : Fin 4).succ := by
          fin_cases n <;> decide
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h1' h, ite_eq_left_iff.mpr fun h ↦ absurd h2' h]
      have hh1_all (n : Fin 4) : h1v n = lam * pbar n := by
        rw [hh1_eq n]; fin_cases n <;> simp
      have hq2_all (m n : Fin 4) (hmn : m ≠ n) : q2v (pairV m n) = lam * pbar m * pbar n := by
        rw [hgood_rel n m hmn (hgood_all n), hh1_all m, div_eq_iff (hrbar_ne n),
          mul_assoc (lam * pbar m), hpr_one n, mul_one]
      have hsum_h1 : ∑ n : Fin 4, h1v n = lam := by
        simp only [Fin.sum_univ_four, hh1_all, pbar, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        linear_combination lam * hζ
      have hsum_q2 : ∑ v ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 2), q2v v = 0 := by
        rw [sum_filter_weight2]
        rw [hq2_all 0 1 (by decide), hq2_all 0 2 (by decide), hq2_all 0 3 (by decide),
          hq2_all 1 2 (by decide), hq2_all 1 3 (by decide), hq2_all 2 3 (by decide)]
        simp only [pbar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination lam * (ζ + 1) * hζ
      have hlayer_eq : ∑ v ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 2), q2v v =
          ∑ n : Fin 4, h1v n := by
        have hg2 := sum_gE_weight h1 2
        have hh1 := sum_hK_weight hQ h1 1
        have hf1 : Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 1) =
            Finset.univ.image singV := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hw1
            have : ∀ u : Vertex 4, weight u = 1 → ∃ m : Fin 4, u = singV m := by decide
            obtain ⟨m, rfl⟩ := this w (congrArg Fin.val hw1)
            exact ⟨m, rfl⟩
          · rintro ⟨m, rfl⟩; ext; exact weight_singV m
        have hinj : Function.Injective singV := fun m₁ m₂ h ↦ by
          by_contra hne; have := congrFun h m₁; simp [singV, bot4V, hne] at this
        rw [hf1, Finset.sum_image (fun m₁ _ m₂ _ h ↦ hinj h)] at hh1
        calc ∑ v ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 2), q2v v
            = (∑ v ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 2), gE P a b c d v) / toE a := by
              simp only [q2v, Finset.sum_div]
          _ = toE c / toE a := by rw [hg2]; simp
          _ = toE (c / a) := (map_div₀ toE c a).symm
          _ = toE (∑ n : Fin 4, hK P (singV n)) := by rw [hh1]; simp
          _ = ∑ n : Fin 4, h1v n := map_sum toE _ _
      rw [hsum_q2, hsum_h1] at hlayer_eq
      exact hlam hlayer_eq.symm
    · have hd4 : d' 4 = 0 := by rw [hd'_eq 4]; simp
      have h0good : d' (0 : Fin 4).castSucc = d' (0 : Fin 4).succ := by
        rw [hd'_eq (0 : Fin 4).castSucc, hd'_eq (0 : Fin 4).succ]; simp
      have hq01 : q2v (pairV 0 1) = lam * ζ := by
        rw [hpairV_symm 0 1, hgood_rel 0 1 (by decide) h0good, hh1_eq 1]
        simp [pbar, rbar]
      have hKeq := hK2 4 (pairInit 0 0 le_rfl)
      rw [hd4, zero_mul] at hKeq
      have hr0 : (Fin.removeNth 0 (pairInit 0 0 le_rfl).val : Vertex 4) = singV 0 := by decide
      have hr1 : (Fin.removeNth 1 (pairInit 0 0 le_rfl).val : Vertex 4) = singV 0 := by decide
      have hr4 : (Fin.removeNth 4 (pairInit 0 0 le_rfl).val : Vertex 4) = pairV 0 1 := by decide
      have hv0 : (pairInit 0 0 le_rfl).val 0 = true := by decide
      have hv1 : (pairInit 0 0 le_rfl).val 1 = true := by decide
      have hv2 : (pairInit 0 0 le_rfl).val 2 = false := by decide
      have hv3 : (pairInit 0 0 le_rfl).val 3 = false := by decide
      have hv4 : (pairInit 0 0 le_rfl).val 4 = false := by decide
      rw [Fin.sum_univ_five, hv0, hv1, hv2, hv3, hv4, hr0, hr1, hr4] at hKeq
      have hK' : (pbar 0 * h1v 0 + pbar 1 * h1v 0) - q2v (pairV 0 1) = 0 := by
        have h'' : (0 : LayerField K) = (pbar 0 * h1v 0 + pbar 1 * h1v 0 + 0 + 0 + 0) - q2v (pairV 0 1) := by
          simpa [Cmat, zeroDiagMat, ell, h1v] using hKeq
        linear_combination -h''
      rw [hh1_eq 0, hq01] at hK'
      simp only [pbar, Matrix.cons_val_zero, Matrix.cons_val_one, le_refl, Fin.zero_le, and_self, ite_true] at hK'
      exact hlam (by linear_combination hK')
    · have hd0 : d' 0 = 0 := by rw [hd'_eq 0]; simp
      have h3good : d' (3 : Fin 4).castSucc = d' (3 : Fin 4).succ := by
        rw [hd'_eq (3 : Fin 4).castSucc, hd'_eq (3 : Fin 4).succ]; simp
      have hq23 : q2v (pairV 2 3) = lam * ζ ^ 2 := by
        rw [hgood_rel 3 2 (by decide) h3good, hh1_eq 2]
        simp [pbar, rbar]
      have hKeq := hK2 0 (pairInit 3 3 le_rfl)
      rw [hd0, zero_mul] at hKeq
      have hr3 : (Fin.removeNth 3 (pairInit 3 3 le_rfl).val : Vertex 4) = singV 3 := by decide
      have hr4 : (Fin.removeNth 4 (pairInit 3 3 le_rfl).val : Vertex 4) = singV 3 := by decide
      have hr0 : (Fin.removeNth 0 (pairInit 3 3 le_rfl).val : Vertex 4) = pairV 2 3 := by decide
      have hv0 : (pairInit 3 3 le_rfl).val 0 = false := by decide
      have hv1 : (pairInit 3 3 le_rfl).val 1 = false := by decide
      have hv2 : (pairInit 3 3 le_rfl).val 2 = false := by decide
      have hv3 : (pairInit 3 3 le_rfl).val 3 = true := by decide
      have hv4 : (pairInit 3 3 le_rfl).val 4 = true := by decide
      rw [Fin.sum_univ_five, hv0, hv1, hv2, hv3, hv4, hr3, hr4, hr0] at hKeq
      have hK' : (pbar 2 * h1v 3 + pbar 3 * h1v 3) - q2v (pairV 2 3) = 0 := by
        have h'' : (0 : LayerField K) = (0 + 0 + 0 + pbar 2 * h1v 3 + pbar 3 * h1v 3) - q2v (pairV 2 3) := by
          simpa [Cmat, zeroDiagMat, ell, h1v] using hKeq
        linear_combination -h''
      rw [hh1_eq 3, hq23] at hK'
      simp only [pbar, Matrix.cons_val,
        le_refl, and_true] at hK'
      have h1le3 : (1 : Fin 4) ≤ 3 := by decide
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1le3 h] at hK'
      exact hlam (by linear_combination hK')
    · have hd0 : d' 0 = 0 := by rw [hd'_eq 0]; simp
      have h1good : d' (1 : Fin 4).castSucc = d' (1 : Fin 4).succ := by
        rw [hd'_eq (1 : Fin 4).castSucc, hd'_eq (1 : Fin 4).succ]; simp
      have hq01 : q2v (pairV 0 1) = 0 := by
        rw [hgood_rel 1 0 (by decide) h1good, hh1_eq 0]; simp
      have hKeq := hK2 0 (pairInit 1 1 le_rfl)
      rw [hd0, zero_mul] at hKeq
      have hr1 : (Fin.removeNth 1 (pairInit 1 1 le_rfl).val : Vertex 4) = singV 1 := by decide
      have hr2 : (Fin.removeNth 2 (pairInit 1 1 le_rfl).val : Vertex 4) = singV 1 := by decide
      have hr0 : (Fin.removeNth 0 (pairInit 1 1 le_rfl).val : Vertex 4) = pairV 0 1 := by decide
      have hv0 : (pairInit 1 1 le_rfl).val 0 = false := by decide
      have hv1 : (pairInit 1 1 le_rfl).val 1 = true := by decide
      have hv2 : (pairInit 1 1 le_rfl).val 2 = true := by decide
      have hv3 : (pairInit 1 1 le_rfl).val 3 = false := by decide
      have hv4 : (pairInit 1 1 le_rfl).val 4 = false := by decide
      rw [Fin.sum_univ_five, hv0, hv1, hv2, hv3, hv4, hr1, hr2, hr0] at hKeq
      have hK' : (pbar 0 * h1v 1 + pbar 1 * h1v 1) - q2v (pairV 0 1) = 0 := by
        have h'' : (0 : LayerField K) = (0 + pbar 0 * h1v 1 + pbar 1 * h1v 1 + 0 + 0) - q2v (pairV 0 1) := by
          simpa [Cmat, zeroDiagMat, ell, h1v] using hKeq
        linear_combination -h''
      rw [hh1_eq 1, hq01] at hK'
      simp only [pbar, Matrix.cons_val_zero, Matrix.cons_val_one, le_refl, true_and, sub_zero] at hK'
      have h1le2 : (1 : Fin 4) ≤ 2 := by decide
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1le2 h] at hK'
      exact hlam (by linear_combination -hK' + lam * hζ)

/-- §5: Triple-block vanishing under `M₁ = 0` and span ≤ 1. -/
private theorem triple_block_zero_of_rank_le_one {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) {a b c d : K} (h1 : IsOneStepLayerForm P a b c d)
    {L : DevRing K} {dvec : Fin 5 → LayerField K}
    (hdvec : ∀ i : Fin 5, LOneStep P a b c d i = C (dvec i) * L)
    {ζ : LayerField K} (hζ : ζ ^ 2 + ζ + 1 = 0)
    (hr_eq : (fun n ↦ toE (hK P (lagW3 n))) =
      (fun n ↦ toE a⁻¹ * (![1, ζ ^ 2, ζ, 1] : Fin 4 → LayerField K) n)) :
    (∀ n : Fin 4, gE P a b c d (lagW3 n) = 0) ∧ (∀ v : Vertex 4, weight v = 2 → hK P v = 0) := by
  have haE : toE a ≠ (0 : LayerField K) := toE_ne_zero h1.1
  set rbar : Fin 4 → LayerField K := ![1, ζ ^ 2, ζ, 1]
  set Bmat : Matrix (Fin 5) (Fin 5) (LayerField K) := zeroDiagMat rbar
  have hζne : ζ ≠ 0 := fun h0 ↦ by rw [h0] at hζ; norm_num at hζ
  have hrbar_ne (n : Fin 4) : rbar n ≠ 0 := by fin_cases n <;> simp [rbar, hζne]
  have hLcoeff (i : Fin 5) (M : Cube.InitialVertex 4) :
      (LOneStep P a b c d i).coeff (Finsupp.single M 1) =
        (if M.val i = true then toE (hK P (Fin.removeNth i M.val)) else 0) -
        ∑ j : Fin 5, Bmat i j *
          (if M.val j = false then gE P a b c d (Fin.removeNth j M.val) / toE a else 0) := by
    rw [LOneStep, coeff_LForm]
    congr 1
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; simp [Bmat, zeroDiagMat]
    · by_cases hMj : M.val j = false
      · have hij : i ≠ j := Ne.symm hji
        have hcond : j ≠ i ∧ M.val j = false := ⟨hji, hMj⟩
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h,
            ite_eq_left_iff.mpr fun h ↦ absurd hMj h]
        simp only [Bmat, zeroDiagMat, hij, ite_false]
        have hrj : toE (hK P (lagW3 (ell i j))) = toE a⁻¹ * rbar (ell i j) :=
          congrFun hr_eq (ell i j)
        rw [hrj, map_inv₀]
        field_simp [haE]
      · simp [hMj]
  have hadj_bar (n : Fin 4) {v : Vertex 4} (hv : v n = false) (hw : weight v ≤ 2) :
      (LOneStep P a b c d n.castSucc - LOneStep P a b c d n.succ).coeff
          (Finsupp.single ⟨Fin.insertNth n.castSucc true v, weight_insertNth_true_le_three hw n.castSucc⟩ 1) =
        toE (hK P v) - rbar n * (gE P a b c d (update v n true) / toE a) := by
    have h := coeff_LForm_adjacent_sub (gE P a b c d) (fun w ↦ toE (hK P w)) n hv hw
    change (LOneStep P a b c d n.castSucc - LOneStep P a b c d n.succ).coeff _ = _ at h
    rw [h]
    have hrn : toE (hK P (lagW3 n)) = toE a⁻¹ * rbar n := congrFun hr_eq n
    rw [hrn, map_inv₀]
    field_simp [haE]
  set tvec : Fin 4 → LayerField K := fun n ↦ gE P a b c d (lagW3 n) / toE a
  set h2v : Vertex 4 → LayerField K := fun v ↦ toE (hK P v)
  suffices htriple : (∀ n : Fin 4, tvec n = 0) ∧ (∀ v : Vertex 4, weight v = 2 → h2v v = 0) by
    exact ⟨fun n ↦ (div_eq_zero_iff.mp (htriple.1 n)).resolve_right haE,
      fun v hv ↦ toE_injective (by simpa [h2v] using htriple.2 v hv)⟩
  by_cases ht : ∀ n : Fin 4, tvec n = 0
  · refine ⟨ht, fun v hv ↦ ?_⟩
    by_contra hhv
    have hB0_of_w3 (i : Fin 5) (M : Cube.InitialVertex 4) (hMw : weight M.val = 3) :
        ∑ j : Fin 5, Bmat i j *
          (if M.val j = false then gE P a b c d (Fin.removeNth j M.val) / toE a else 0) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      by_cases hMj : M.val j = false
      · simp only [hMj, ite_true]
        have hrw : weight (Fin.removeNth j M.val : Vertex 4) = 3 := by
          have hins : (Fin.insertNth j false (Fin.removeNth j M.val) : Vertex 5) = M.val := by
            rw [← hMj, Fin.insertNth_self_removeNth]
          have hwi := weight_insertNth_false j (Fin.removeNth j M.val)
          rw [hins, hMw] at hwi; exact hwi.symm
        rw [← lagW3_lagW3Idx (Fin.removeNth j M.val) hrw]
        change Bmat i j * tvec _ = 0
        rw [ht, mul_zero]
      · simp [hMj]
    have hd_ne (i : Fin 5) : dvec i ≠ 0 := by
      have hlt : weight (Fin.insertNth i true v : Vertex 5) < 4 :=
        weight_insertNth_true_le_three (by omega) i
      set M : Cube.InitialVertex 4 := ⟨Fin.insertNth i true v, hlt⟩
      have hMw : weight M.val = 3 := by rw [show M.val = Fin.insertNth i true v from rfl, weight_insertNth_true, hv]
      have hc := hLcoeff i M
      rw [hdvec i, coeff_C_mul] at hc
      have hMi : M.val i = true := by simp [M]
      have hrem : (Fin.removeNth i M.val : Vertex 4) = v := by simp [M]
      rw [hMi, hrem, hB0_of_w3 i M hMw] at hc
      simp only [ite_true, sub_zero] at hc
      intro h0; rw [h0, zero_mul] at hc; exact hhv hc.symm
    have hlt0 : weight (Fin.insertNth 0 true v : Vertex 5) < 4 :=
      weight_insertNth_true_le_three (by omega) 0
    set M0 : Cube.InitialVertex 4 := ⟨Fin.insertNth 0 true v, hlt0⟩
    have hM0w : weight M0.val = 3 := by rw [show M0.val = Fin.insertNth 0 true v from rfl, weight_insertNth_true, hv]
    have hexj : ∃ j : Fin 5, M0.val j = false := by
      by_contra hall; push Not at hall
      have hallT : ∀ j : Fin 5, M0.val j = true := fun j ↦ by
        cases hj : M0.val j
        · exact absurd hj (hall j)
        · rfl
      have h5 : weight M0.val = 5 := by
        simp [weight, Finset.filter_true_of_mem fun j _ ↦ hallT j]
      omega
    obtain ⟨j, hMj⟩ := hexj
    have hcj := hLcoeff j M0
    rw [hdvec j, coeff_C_mul, hMj, hB0_of_w3 j M0 hM0w] at hcj
    simp only [Bool.false_eq_true, ite_false, sub_zero] at hcj
    have hf0 : L.coeff (Finsupp.single M0 1) = 0 := (mul_eq_zero.mp hcj).resolve_left (hd_ne j)
    have hc0 := hLcoeff 0 M0
    have hM00 : M0.val 0 = true := by simp [M0]
    have hrem0 : (Fin.removeNth 0 M0.val : Vertex 4) = v := by simp [M0]
    rw [hdvec 0, coeff_C_mul, hf0, mul_zero, hM00, hrem0, hB0_of_w3 0 M0 hM0w] at hc0
    simp only [ite_true, sub_zero] at hc0
    exact hhv hc0.symm
  · exfalso
    push Not at ht
    have hL3_left (a' b' : Fin 4) (hab : a' ≤ b') :
        dvec a'.castSucc * (-L.coeff (Finsupp.single (tripleInit a' b' hab) 1)) = rbar b' * tvec a' := by
      have hc := hLcoeff a'.castSucc (tripleInit a' b' hab)
      rw [hdvec a'.castSucc, coeff_C_mul] at hc
      have hfa : (tripleInit a' b' hab).val a'.castSucc = false := by simp [tripleInit]
      have hfb : (tripleInit a' b' hab).val b'.succ = false := by simp [tripleInit]
      have hne : a'.castSucc ≠ b'.succ := by
        intro h; have h1' := congrArg Fin.val h; have h2' : a'.val ≤ b'.val := hab; simp at h1'; omega
      rw [hfa] at hc
      simp only [Bool.false_eq_true, ite_false, zero_sub] at hc
      rw [Finset.sum_eq_single b'.succ] at hc
      · rw [hfb, removeNth_tripleInit_right a' b' hab] at hc
        simp only [Bmat, zeroDiagMat, hne, ite_false, ite_true, ell_castSucc_succ_le a' b' hab] at hc
        linear_combination -hc
      · intro j _ hjb
        by_cases hja : j = a'.castSucc
        · subst hja; simp [Bmat, zeroDiagMat]
        · have hjt : (tripleInit a' b' hab).val j = true := by simp [tripleInit, hja, hjb]
          simp [hjt]
      · intro hb; exact absurd (Finset.mem_univ _) hb
    have hL3_right (a' b' : Fin 4) (hab : a' ≤ b') :
        dvec b'.succ * (-L.coeff (Finsupp.single (tripleInit a' b' hab) 1)) = rbar a' * tvec b' := by
      have hc := hLcoeff b'.succ (tripleInit a' b' hab)
      rw [hdvec b'.succ, coeff_C_mul] at hc
      have hfa : (tripleInit a' b' hab).val a'.castSucc = false := by simp [tripleInit]
      have hfb : (tripleInit a' b' hab).val b'.succ = false := by simp [tripleInit]
      have hne : b'.succ ≠ a'.castSucc := by
        intro h; have h1' := congrArg Fin.val h; have h2' : a'.val ≤ b'.val := hab; simp at h1'; omega
      rw [hfb] at hc
      simp only [Bool.false_eq_true, ite_false, zero_sub] at hc
      rw [Finset.sum_eq_single a'.castSucc] at hc
      · rw [hfa, removeNth_tripleInit_left a' b' hab] at hc
        simp only [Bmat, zeroDiagMat, hne, ite_false, ite_true, ell_succ_castSucc_le a' b' hab] at hc
        linear_combination -hc
      · intro j _ hja
        by_cases hjb : j = b'.succ
        · subst hjb; simp [Bmat, zeroDiagMat]
        · have hjt : (tripleInit a' b' hab).val j = true := by simp [tripleInit, hja, hjb]
          simp [hjt]
      · intro ha; exact absurd (Finset.mem_univ _) ha
    obtain ⟨k, l, lam, d₀, hkl, hlam, _, ht_eq, hd_eq⟩ :=
      edge_column_interval hrbar_ne ht hL3_left hL3_right
    have hgood_rel (n m : Fin 4) (hmn : m ≠ n) (hgood : dvec n.castSucc = dvec n.succ) :
        h2v (update (lagW3 m) n false) = rbar n * tvec m := by
      have hLeq : LOneStep P a b c d n.castSucc = LOneStep P a b c d n.succ := by
        rw [hdvec n.castSucc, hdvec n.succ, hgood]
      set v : Vertex 4 := update (lagW3 m) n false
      have hvn : v n = false := by simp [v]
      have hvw : weight v ≤ 2 := by
        have : ∀ m' n' : Fin 4, m' ≠ n' → weight (update (lagW3 m') n' false) ≤ 2 := by decide
        exact this m n hmn
      have hvupd : update v n true = lagW3 m := by
        have : ∀ m' n' : Fin 4, m' ≠ n' → update (update (lagW3 m') n' false) n' true = lagW3 m' := by
          decide
        exact this m n hmn
      have hadj := hadj_bar n hvn hvw
      rw [hLeq, sub_self, mvCoeff_zero, hvupd] at hadj
      exact sub_eq_zero.mp hadj.symm
    have hupd_symm (m n : Fin 4) : update (lagW3 m) n false = update (lagW3 n) m false := by
      revert m n; decide
    have hkl_cases : (k = 0 ∧ l = 3) ∨ (k = 0 ∧ l = 2) ∨ (k = 1 ∧ l = 3) ∨ (k = 1 ∧ l = 2) := by
      have hno_out (m : Fin 4) (hout : ¬ (k ≤ m ∧ m ≤ l)) (hgoodm : dvec m.castSucc = dvec m.succ) :
          False := by
        have hgoodk : dvec k.castSucc = dvec k.succ := by
          rw [hd_eq k.castSucc, hd_eq k.succ]
          have h1' : k.castSucc ≤ k.castSucc ∧ k.castSucc ≤ l.succ :=
            ⟨le_rfl, by show k.val ≤ l.val + 1; have : k.val ≤ l.val := hkl; omega⟩
          have h2' : k.castSucc ≤ k.succ ∧ k.succ ≤ l.succ :=
            ⟨by show k.val ≤ k.val + 1; omega, by show k.val + 1 ≤ l.val + 1; have : k.val ≤ l.val := hkl; omega⟩
          rw [ite_eq_left_iff.mpr fun h ↦ absurd h1' h, ite_eq_left_iff.mpr fun h ↦ absurd h2' h]
        have hmk : m ≠ k := fun h ↦ hout (h.symm ▸ ⟨le_rfl, hkl⟩)
        have hh1 := hgood_rel k m hmk hgoodk
        have hh2 := hgood_rel m k (Ne.symm hmk) hgoodm
        rw [hupd_symm m k] at hh1
        rw [ht_eq m, ite_eq_right_iff.mpr (fun h ↦ absurd h hout), mul_zero] at hh1
        rw [ht_eq k, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨le_rfl, hkl⟩ h)] at hh2
        rw [hh1] at hh2
        exact mul_ne_zero (hrbar_ne m) (mul_ne_zero hlam (hrbar_ne k)) hh2.symm
      have hite0 : ∀ (p q : Prop) [Decidable p] [Decidable q], ¬ p → ¬ q →
          (if p then d₀ else (0 : LayerField K)) = (if q then d₀ else 0) := by
        intro p q _ _ hp hq; simp [hp, hq]
      fin_cases k <;> fin_cases l
      all_goals first
        | (left; exact ⟨rfl, rfl⟩)
        | (right; left; exact ⟨rfl, rfl⟩)
        | (right; right; left; exact ⟨rfl, rfl⟩)
        | (right; right; right; exact ⟨rfl, rfl⟩)
        | (exfalso; exact absurd hkl (by decide))
        | (exfalso; apply hno_out 3 (by decide);
            rw [hd_eq, hd_eq]; exact hite0 _ _ (by decide) (by decide))
        | (exfalso; apply hno_out 0 (by decide);
            rw [hd_eq, hd_eq]; exact hite0 _ _ (by decide) (by decide))
    rcases hkl_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hgood_all (n : Fin 4) : dvec n.castSucc = dvec n.succ := by
        rw [hd_eq n.castSucc, hd_eq n.succ]
        have h1' : (0 : Fin 4).castSucc ≤ n.castSucc ∧ n.castSucc ≤ (3 : Fin 4).succ := by
          fin_cases n <;> decide
        have h2' : (0 : Fin 4).castSucc ≤ n.succ ∧ n.succ ≤ (3 : Fin 4).succ := by
          fin_cases n <;> decide
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h1' h, ite_eq_left_iff.mpr fun h ↦ absurd h2' h]
      have ht_all (n : Fin 4) : tvec n = lam * rbar n := by
        rw [ht_eq n]; fin_cases n <;> simp
      have hh2_all (m n : Fin 4) (hmn : m ≠ n) :
          h2v (update (lagW3 m) n false) = lam * rbar m * rbar n := by
        rw [hgood_rel n m hmn (hgood_all n), ht_all m]; ring
      have hsum_t : ∑ n : Fin 4, tvec n = lam := by
        simp only [Fin.sum_univ_four, ht_all, rbar, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        linear_combination lam * hζ
      have hsum_h2 : ∑ v ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 2), h2v v = 0 := by
        rw [sum_filter_weight2]
        have e01 : pairV 0 1 = update (lagW3 2) 3 false := by decide
        have e02 : pairV 0 2 = update (lagW3 1) 3 false := by decide
        have e03 : pairV 0 3 = update (lagW3 1) 2 false := by decide
        have e12 : pairV 1 2 = update (lagW3 0) 3 false := by decide
        have e13 : pairV 1 3 = update (lagW3 0) 2 false := by decide
        have e23 : pairV 2 3 = update (lagW3 0) 1 false := by decide
        rw [e01, e02, e03, e12, e13, e23,
          hh2_all 2 3 (by decide), hh2_all 1 3 (by decide), hh2_all 1 2 (by decide),
          hh2_all 0 3 (by decide), hh2_all 0 2 (by decide), hh2_all 0 1 (by decide)]
        simp only [rbar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        linear_combination lam * (ζ + 1) * hζ
      have hlayer_eq : ∑ n : Fin 4, tvec n =
          ∑ v ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 2), h2v v := by
        have hg3 := sum_gE_weight h1 3
        have hh2 := sum_hK_weight hQ h1 2
        have hf3 : Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 3) =
            Finset.univ.image lagW3 := by
          ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hw3; exact ⟨lagW3Idx w, lagW3_lagW3Idx w (congrArg Fin.val hw3)⟩
          · rintro ⟨m, rfl⟩; ext; exact weight_lagW3 m
        have hinj : Function.Injective lagW3 := fun m₁ m₂ h ↦ by
          have := congrArg lagW3Idx h; simpa [lagW3Idx_lagW3] using this
        rw [hf3, Finset.sum_image (fun m₁ _ m₂ _ h ↦ hinj h)] at hg3
        calc ∑ n : Fin 4, tvec n
            = (∑ n : Fin 4, gE P a b c d (lagW3 n)) / toE a := by simp only [tvec, Finset.sum_div]
          _ = toE d / toE a := by rw [hg3]; simp
          _ = toE (d / a) := (map_div₀ toE d a).symm
          _ = toE (∑ v ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 2), hK P v) := by
              rw [hh2]; simp
          _ = ∑ v ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 2), h2v v :=
              map_sum toE _ _
      rw [hsum_t, hsum_h2] at hlayer_eq
      exact hlam hlayer_eq
    · have hd4 : dvec 4 = 0 := by rw [hd_eq 4]; simp
      have h2good : dvec (2 : Fin 4).castSucc = dvec (2 : Fin 4).succ := by
        rw [hd_eq (2 : Fin 4).castSucc, hd_eq (2 : Fin 4).succ]; simp
      have hh01 : h2v (pairV 0 1) = 0 := by
        have heq : pairV 0 1 = update (lagW3 3) 2 false := by decide
        rw [heq, hgood_rel 2 3 (by decide) h2good, ht_eq 3]; simp
      have hc := hLcoeff 4 (tripleInit 2 2 le_rfl)
      rw [hdvec 4, hd4, map_zero, zero_mul, mvCoeff_zero] at hc
      have hr4 : (Fin.removeNth 4 (tripleInit 2 2 le_rfl).val : Vertex 4) = pairV 0 1 := by decide
      have hr2 : (Fin.removeNth 2 (tripleInit 2 2 le_rfl).val : Vertex 4) = lagW3 2 := by decide
      have hr3 : (Fin.removeNth 3 (tripleInit 2 2 le_rfl).val : Vertex 4) = lagW3 2 := by decide
      have hv0 : (tripleInit 2 2 le_rfl).val 0 = true := by decide
      have hv1 : (tripleInit 2 2 le_rfl).val 1 = true := by decide
      have hv2 : (tripleInit 2 2 le_rfl).val 2 = false := by decide
      have hv3 : (tripleInit 2 2 le_rfl).val 3 = false := by decide
      have hv4 : (tripleInit 2 2 le_rfl).val 4 = true := by decide
      rw [Fin.sum_univ_five, hv0, hv1, hv2, hv3, hv4, hr4, hr2, hr3] at hc
      have hc' : h2v (pairV 0 1) - (rbar 2 * tvec 2 + rbar 3 * tvec 2) = 0 := by
        have h'' : (0 : LayerField K) = h2v (pairV 0 1) - (0 + 0 + rbar 2 * tvec 2 + rbar 3 * tvec 2 + 0) := by
          simpa [Bmat, zeroDiagMat, ell, h2v, tvec] using hc
        linear_combination -h''
      rw [hh01, ht_eq 2] at hc'
      simp only [rbar, Matrix.cons_val,
        Fin.zero_le, le_refl, and_self, ite_true] at hc'
      exact hlam (by linear_combination hc' + lam * hζ)
    · have hd0 : dvec 0 = 0 := by rw [hd_eq 0]; simp
      have h1good : dvec (1 : Fin 4).castSucc = dvec (1 : Fin 4).succ := by
        rw [hd_eq (1 : Fin 4).castSucc, hd_eq (1 : Fin 4).succ]; simp
      have hh23 : h2v (pairV 2 3) = 0 := by
        have heq : pairV 2 3 = update (lagW3 0) 1 false := by decide
        rw [heq, hgood_rel 1 0 (by decide) h1good, ht_eq 0]; simp
      have hc := hLcoeff 0 (tripleInit 1 1 le_rfl)
      rw [hdvec 0, hd0, map_zero, zero_mul, mvCoeff_zero] at hc
      have hr0 : (Fin.removeNth 0 (tripleInit 1 1 le_rfl).val : Vertex 4) = pairV 2 3 := by decide
      have hr1 : (Fin.removeNth 1 (tripleInit 1 1 le_rfl).val : Vertex 4) = lagW3 1 := by decide
      have hr2 : (Fin.removeNth 2 (tripleInit 1 1 le_rfl).val : Vertex 4) = lagW3 1 := by decide
      have hv0 : (tripleInit 1 1 le_rfl).val 0 = true := by decide
      have hv1 : (tripleInit 1 1 le_rfl).val 1 = false := by decide
      have hv2 : (tripleInit 1 1 le_rfl).val 2 = false := by decide
      have hv3 : (tripleInit 1 1 le_rfl).val 3 = true := by decide
      have hv4 : (tripleInit 1 1 le_rfl).val 4 = true := by decide
      rw [Fin.sum_univ_five, hv0, hv1, hv2, hv3, hv4, hr0, hr1, hr2] at hc
      have hc' : h2v (pairV 2 3) - (rbar 0 * tvec 1 + rbar 1 * tvec 1) = 0 := by
        have h'' : (0 : LayerField K) = h2v (pairV 2 3) - (0 + rbar 0 * tvec 1 + rbar 1 * tvec 1 + 0 + 0) := by
          simpa [Bmat, zeroDiagMat, ell, h2v, tvec] using hc
        linear_combination -h''
      rw [hh23, ht_eq 1] at hc'
      simp only [rbar, Matrix.cons_val_zero, Matrix.cons_val_one, le_refl, true_and] at hc'
      have h1le3 : (1 : Fin 4) ≤ 3 := by decide
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1le3 h] at hc'
      exact hlam (by linear_combination hc' + lam * (ζ ^ 2 - ζ + 1) * hζ)
    · have hd0 : dvec 0 = 0 := by rw [hd_eq 0]; simp
      have h1good : dvec (1 : Fin 4).castSucc = dvec (1 : Fin 4).succ := by
        rw [hd_eq (1 : Fin 4).castSucc, hd_eq (1 : Fin 4).succ]; simp
      have hh03 : h2v (pairV 0 3) = lam := by
        have heq : pairV 0 3 = update (lagW3 2) 1 false := by decide
        rw [heq, hgood_rel 1 2 (by decide) h1good, ht_eq 2]
        simp only [rbar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          le_refl, and_true]
        have h1le2 : (1 : Fin 4) ≤ 2 := by decide
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h1le2 h]
        linear_combination lam * (ζ - 1) * hζ
      have hc := hLcoeff 0 (tripleInit 2 2 le_rfl)
      rw [hdvec 0, hd0, map_zero, zero_mul, mvCoeff_zero] at hc
      have hr0 : (Fin.removeNth 0 (tripleInit 2 2 le_rfl).val : Vertex 4) = pairV 0 3 := by decide
      have hr2 : (Fin.removeNth 2 (tripleInit 2 2 le_rfl).val : Vertex 4) = lagW3 2 := by decide
      have hr3 : (Fin.removeNth 3 (tripleInit 2 2 le_rfl).val : Vertex 4) = lagW3 2 := by decide
      have hv0 : (tripleInit 2 2 le_rfl).val 0 = true := by decide
      have hv1 : (tripleInit 2 2 le_rfl).val 1 = true := by decide
      have hv2 : (tripleInit 2 2 le_rfl).val 2 = false := by decide
      have hv3 : (tripleInit 2 2 le_rfl).val 3 = false := by decide
      have hv4 : (tripleInit 2 2 le_rfl).val 4 = true := by decide
      rw [Fin.sum_univ_five, hv0, hv1, hv2, hv3, hv4, hr0, hr2, hr3] at hc
      have hc' : h2v (pairV 0 3) - (rbar 1 * tvec 2 + rbar 2 * tvec 2) = 0 := by
        have h'' : (0 : LayerField K) = h2v (pairV 0 3) - (0 + 0 + rbar 1 * tvec 2 + rbar 2 * tvec 2 + 0) := by
          simpa [Bmat, zeroDiagMat, ell, h2v, tvec] using hc
        linear_combination -h''
      rw [hh03, ht_eq 2] at hc'
      simp only [rbar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        le_refl, and_true] at hc'
      have h1le2 : (1 : Fin 4) ≤ 2 := by decide
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1le2 h] at hc'
      have hlam0 : lam * ζ ^ 2 = 0 := by linear_combination -hc' - lam * (ζ - 1) * hζ
      exact hlam ((mul_eq_zero.mp hlam0).resolve_right (pow_ne_zero 2 hζne))

/-- §6: Zero singleton block with first-slope span ≤ 1 kills all five `L_i`
(and kills weight-1/2 `h`, weight-2/3 `g`, and `c = d = 0`). -/
theorem all_L_eq_zero_of_rank_le_one_and_singletonBlock_eq_zero {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) {a b c d : K} (h1 : IsOneStepLayerForm P a b c d)
    (hSpan : ∃ L : DevRing K, ∀ i : Fin 5, ∃ ci : LayerField K, LOneStep P a b c d i = C ci * L)
    (hM1 : singletonBlock (fun n ↦ toE (hK P (lagW3 n))) (fun n ↦ gE P a b c d (singV n)) = 0) :
    (∀ i : Fin 5, LOneStep P a b c d i = 0) ∧
    (∀ n : Fin 4, hK P (singV n) = 0) ∧
    (∀ v : Vertex 4, weight v = 2 → gE P a b c d v = 0) ∧
    (∀ v : Vertex 4, weight v = 2 → hK P v = 0) ∧
    (∀ n : Fin 4, gE P a b c d (lagW3 n) = 0) ∧
    c = 0 ∧ d = 0 := by
  obtain ⟨L, hL⟩ := hSpan
  choose dvec hdvec using hL
  obtain ⟨ζ, hζ, _, hr_eq, hBC1, hCB1⟩ := singletonBlock_eq_zero_cubeRoot hQ h1 hM1
  obtain ⟨hh1_K, hg2_0⟩ := pair_block_zero_of_rank_le_one hQ h1 hdvec hζ hr_eq hBC1 hCB1
  obtain ⟨hg3_0, hh2_K⟩ := triple_block_zero_of_rank_le_one hQ h1 hdvec hζ hr_eq
  have hc0 : c = 0 := by
    have hs := sum_gE_weight h1 2
    have hzero : ∑ v ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 2), gE P a b c d v = 0 :=
      Finset.sum_eq_zero fun v hv ↦ hg2_0 v (congrArg Fin.val (Finset.mem_filter.mp hv).2)
    rw [hzero] at hs
    exact toE_injective (by simpa using hs.symm)
  have hd0 : d = 0 := by
    have hs := sum_gE_weight h1 3
    have hzero : ∑ v ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 3), gE P a b c d v = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hw3 : weight v = 3 := congrArg Fin.val (Finset.mem_filter.mp hv).2
      rw [← lagW3_lagW3Idx v hw3]; exact hg3_0 _
    rw [hzero] at hs
    exact toE_injective (by simpa using hs.symm)
  have hL0 (i : Fin 5) : LOneStep P a b c d i = 0 := by
    rw [LOneStep, LForm_eq_sum_single]
    apply Finset.sum_eq_zero; intro M _
    have hcoeff : (LOneStep P a b c d i).coeff (Finsupp.single M 1) = 0 := by
      have hlt := M.property
      interval_cases hw : weight M.val
      · rw [LOneStep, coeff_LForm]
        have hM0 : M.val = fun _ ↦ false := by
          have : ∀ x : Vertex 5, weight x = 0 → x = fun _ ↦ false := by decide
          exact this M.val hw
        have hMi : M.val i = false := by rw [hM0]
        rw [hMi]; simp only [Bool.false_eq_true, ite_false, zero_sub, neg_eq_zero]
        apply Finset.sum_eq_zero; intro j _
        have hrem : (Fin.removeNth j M.val : Vertex 4) = bot4V := by
          funext m; simp [Fin.removeNth, hM0, bot4V]
        rw [hrem, gE_bot h1, mul_zero]
      · have hex : ∃ k : Fin 5, M = singInit k := by
          have : ∀ x : Vertex 5, weight x = 1 → ∃ k : Fin 5, x = (singInit k).val := by decide
          obtain ⟨k, hk⟩ := this M.val hw
          exact ⟨k, Subtype.ext hk⟩
        obtain ⟨k, rfl⟩ := hex
        rw [LOneStep, coeff_LForm_singInit _ _ (by rw [hK_bot hQ h1, map_one])]
        exact congrFun (congrFun hM1 i) k
      · rw [LOneStep, coeff_LForm]
        have h1' : (if M.val i = true then toE (hK P (Fin.removeNth i M.val)) else 0) = 0 := by
          by_cases hMi : M.val i = true
          · simp only [hMi, ite_true]
            have hrw : weight (Fin.removeNth i M.val : Vertex 4) = 1 := by
              have hins : (Fin.insertNth i true (Fin.removeNth i M.val) : Vertex 5) = M.val := by
                rw [← hMi, Fin.insertNth_self_removeNth]
              have hwi := weight_insertNth_true i (Fin.removeNth i M.val)
              rw [hins, hw] at hwi; omega
            have hex : ∃ n : Fin 4, (Fin.removeNth i M.val : Vertex 4) = singV n := by
              have : ∀ u : Vertex 4, weight u = 1 → ∃ n : Fin 4, u = singV n := by decide
              exact this _ hrw
            obtain ⟨n, hn⟩ := hex
            rw [hn, hh1_K n, map_zero]
          · simp [hMi]
        have h2' : ∑ j ∈ Finset.univ.filter (fun j : Fin 5 ↦ j ≠ i ∧ M.val j = false),
            toE (hK P (lagW3 (ell i j))) * gE P a b c d (Fin.removeNth j M.val) = 0 := by
          apply Finset.sum_eq_zero; intro j hj
          have hMj : M.val j = false := (Finset.mem_filter.mp hj).2.2
          have hrw : weight (Fin.removeNth j M.val : Vertex 4) = 2 := by
            have hins : (Fin.insertNth j false (Fin.removeNth j M.val) : Vertex 5) = M.val := by
              rw [← hMj, Fin.insertNth_self_removeNth]
            have hwi := weight_insertNth_false j (Fin.removeNth j M.val)
            rw [hins, hw] at hwi; exact hwi.symm
          rw [hg2_0 _ hrw, mul_zero]
        rw [h1', h2', sub_zero]
      · rw [LOneStep, coeff_LForm]
        have h1' : (if M.val i = true then toE (hK P (Fin.removeNth i M.val)) else 0) = 0 := by
          by_cases hMi : M.val i = true
          · simp only [hMi, ite_true]
            have hrw : weight (Fin.removeNth i M.val : Vertex 4) = 2 := by
              have hins : (Fin.insertNth i true (Fin.removeNth i M.val) : Vertex 5) = M.val := by
                rw [← hMi, Fin.insertNth_self_removeNth]
              have hwi := weight_insertNth_true i (Fin.removeNth i M.val)
              rw [hins, hw] at hwi; omega
            rw [hh2_K _ hrw, map_zero]
          · simp [hMi]
        have h2' : ∑ j ∈ Finset.univ.filter (fun j : Fin 5 ↦ j ≠ i ∧ M.val j = false),
            toE (hK P (lagW3 (ell i j))) * gE P a b c d (Fin.removeNth j M.val) = 0 := by
          apply Finset.sum_eq_zero; intro j hj
          have hMj : M.val j = false := (Finset.mem_filter.mp hj).2.2
          have hrw : weight (Fin.removeNth j M.val : Vertex 4) = 3 := by
            have hins : (Fin.insertNth j false (Fin.removeNth j M.val) : Vertex 5) = M.val := by
              rw [← hMj, Fin.insertNth_self_removeNth]
            have hwi := weight_insertNth_false j (Fin.removeNth j M.val)
            rw [hins, hw] at hwi; exact hwi.symm
          rw [← lagW3_lagW3Idx (Fin.removeNth j M.val) hrw, hg3_0 _, mul_zero]
        rw [h1', h2', sub_zero]
    change C ((LOneStep P a b c d i).coeff (Finsupp.single M 1)) * X M = 0
    rw [hcoeff, map_zero, zero_mul]
  exact ⟨hL0, hh1_K, hg2_0, hh2_K, hg3_0, hc0, hd0⟩

end ZeroSingletonBlock

/-! ### Section 5: Zero-pivot exclusion (`o1-one-step-zero-pivot-exclusion.md`) -/

section ZeroPivotExclusion

variable {K : Type*} [Field K]

private theorem totalDegree_sum_le {ι σ R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (d : ℕ)
    (hf : ∀ x ∈ s, (f x).totalDegree ≤ d) : (∑ x ∈ s, f x).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (totalDegree_add _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)))

private theorem totalDegree_prod_le {ι σ R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) :
    (∏ x ∈ s, f x).totalDegree ≤ ∑ x ∈ s, (f x).totalDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)

private theorem degreeOf_sum_eq_zero {ι σ R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (v : σ)
    (hf : ∀ x ∈ s, (f x).degreeOf v = 0) : (∑ x ∈ s, f x).degreeOf v = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le v _ _).trans
      (max_le (le_of_eq (hf a (Finset.mem_insert_self a s)))
        (le_of_eq (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx)))))

private theorem eq_C_of_totalDegree_eq_zero {σ R : Type*} [CommSemiring R]
    {f : MvPolynomial σ R} (hf : f.totalDegree = 0) : f = C (f.coeff 0) := by
  classical
  ext m
  by_cases hm : m = 0
  · subst hm; simp
  · rw [coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hm]
    by_contra hne
    have hmem : m ∈ f.support := mem_support_iff.mpr hne
    have hle : m.sum (fun _ e ↦ e) ≤ f.totalDegree := le_totalDegree hmem
    rw [hf] at hle
    obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hm
    have hvpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
    have hle2 : m v ≤ m.sum (fun _ e ↦ e) :=
      Finset.single_le_sum (f := fun w ↦ m w) (fun _ _ ↦ Nat.zero_le _) hv
    omega

private theorem homogeneousComponent_totalDegree_ne_zero {σ R : Type*} [CommRing R]
    {f : MvPolynomial σ R} (hf : f ≠ 0) :
    MvPolynomial.homogeneousComponent f.totalDegree f ≠ 0 := by
  have hsup : f.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hf)
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup f.support hsup (fun s ↦ s.sum fun _ e ↦ e)
  have hdeg : Finsupp.degree m = f.totalDegree := hmax.symm
  intro h0
  have hc := congrArg (fun p : MvPolynomial σ R ↦ p.coeff m) h0
  rw [coeff_homogeneousComponent, mvCoeff_zero, ite_eq_left_iff.mpr fun h ↦ absurd hdeg h] at hc
  exact (mem_support_iff.mp hm) hc

private theorem homogeneousComponent_mul_top {σ R : Type*} [CommRing R]
    (p q : MvPolynomial σ R) :
    MvPolynomial.homogeneousComponent (p.totalDegree + q.totalDegree) (p * q) =
      MvPolynomial.homogeneousComponent p.totalDegree p *
        MvPolynomial.homogeneousComponent q.totalDegree q := by
  classical
  have hdeg_add : ∀ a b : σ →₀ ℕ, Finsupp.degree (a + b) = Finsupp.degree a + Finsupp.degree b :=
    fun a b ↦ map_add Finsupp.degree a b
  ext m
  rw [coeff_homogeneousComponent, coeff_mul, coeff_mul]
  by_cases hm : Finsupp.degree m = p.totalDegree + q.totalDegree
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hadd : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
    have hsum : Finsupp.degree x.1 + Finsupp.degree x.2 = p.totalDegree + q.totalDegree := by
      rw [← hdeg_add, hadd, hm]
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases h1 : Finsupp.degree x.1 = p.totalDegree
    · have h2 : Finsupp.degree x.2 = q.totalDegree := by omega
      simp [h1, h2]
    · by_cases hp0 : p.coeff x.1 = 0
      · simp [hp0]
      · have hle1 : Finsupp.degree x.1 ≤ p.totalDegree :=
          le_totalDegree (mem_support_iff.mpr hp0)
        have hq0 : q.coeff x.2 = 0 := by
          by_contra hqne
          have hle2 : Finsupp.degree x.2 ≤ q.totalDegree :=
            le_totalDegree (mem_support_iff.mpr hqne)
          omega
        simp [hq0]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
    symm
    apply Finset.sum_eq_zero; intro x hx
    have hadd : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases h1 : Finsupp.degree x.1 = p.totalDegree
    · have h2 : Finsupp.degree x.2 ≠ q.totalDegree := fun h2' ↦
        hm (by rw [← hadd, hdeg_add, h1, h2'])
      simp [h1, h2]
    · simp [h1]

private theorem totalDegree_mul_eq_of_isDomain {σ R : Type*} [CommRing R] [IsDomain R]
    {p q : MvPolynomial σ R} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).totalDegree = p.totalDegree + q.totalDegree := by
  apply le_antisymm (totalDegree_mul p q)
  have htop : MvPolynomial.homogeneousComponent (p.totalDegree + q.totalDegree) (p * q) ≠ 0 := by
    rw [homogeneousComponent_mul_top]
    exact mul_ne_zero (homogeneousComponent_totalDegree_ne_zero hp)
      (homogeneousComponent_totalDegree_ne_zero hq)
  obtain ⟨m, hm⟩ := Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp htop)
  have hmc : (MvPolynomial.homogeneousComponent (p.totalDegree + q.totalDegree) (p * q)).coeff m ≠ 0 :=
    mem_support_iff.mp hm
  rw [coeff_homogeneousComponent] at hmc
  by_cases hdeg : Finsupp.degree m = p.totalDegree + q.totalDegree
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hdeg h] at hmc
    rw [← hdeg]
    exact le_totalDegree (mem_support_iff.mpr hmc)
  · simp [hdeg] at hmc

private theorem exists_degreeOf_pos_of_totalDegree_pos {σ R : Type*} [CommRing R]
    {f : MvPolynomial σ R} (hf : 0 < f.totalDegree) :
    ∃ v : σ, 0 < f.degreeOf v := by
  have hne : f ≠ 0 := fun h0 ↦ by simp [h0] at hf
  have hsup : f.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt MvPolynomial.support_eq_empty.mp hne)
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup f.support hsup (fun s ↦ s.sum fun _ e ↦ e)
  have hdeg : m.sum (fun _ e ↦ e) = f.totalDegree := hmax.symm
  have hm0 : m ≠ 0 := fun h0 ↦ by rw [h0] at hdeg; simp at hdeg; omega
  obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hm0
  refine ⟨v, lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv))
    (monomial_le_degreeOf v hm)⟩

private theorem dvd_of_no_common_var {σ F : Type*} [Fintype σ] [DecidableEq σ] [Field F]
    {Q S : Fin 5 → MvPolynomial σ F}
    (hQne : ∀ i, Q i ≠ 0)
    (hNoCommon : ∀ v : σ, ∃ i : Fin 5, (Q i).degreeOf v = 0) :
    ∀ (n : ℕ) (a b : MvPolynomial σ F), b.totalDegree = n → b ≠ 0 →
      (∀ i : Fin 5, b * S i = a * Q i) → b ∣ a := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a b hbn hb hrel
    by_cases hunit : IsUnit b
    · exact hunit.dvd
    · obtain ⟨p, hp_irr, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hunit hb
      have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp_irr
      have hp_ne : p ≠ 0 := hp_prime.ne_zero
      have hp_deg : 0 < p.totalDegree := by
        by_contra h0
        have hp0 : p.totalDegree = 0 := by omega
        have hC : p = C (p.coeff 0) := eq_C_of_totalDegree_eq_zero hp0
        have hc0 : p.coeff 0 ≠ 0 := fun hc ↦ hp_ne (by rw [hC, hc, map_zero])
        apply hp_irr.not_isUnit
        rw [hC]
        exact (isUnit_iff_ne_zero.mpr hc0).map C
      by_cases hpa : p ∣ a
      · obtain ⟨a', rfl⟩ := hpa
        obtain ⟨b', rfl⟩ := hp_dvd
        have hb'ne : b' ≠ 0 := right_ne_zero_of_mul hb
        have hlt : b'.totalDegree < n := by
          rw [← hbn, totalDegree_mul_eq_of_isDomain hp_ne hb'ne]
          omega
        have hrel' : ∀ i : Fin 5, b' * S i = a' * Q i := fun i ↦ by
          have hi := hrel i
          exact mul_left_cancel₀ hp_ne (by linear_combination hi)
        exact mul_dvd_mul_left p (ih b'.totalDegree hlt a' b' rfl hb'ne hrel')
      · exfalso
        have hpQ (i : Fin 5) : p ∣ Q i := by
          have h1 : p ∣ a * Q i := by
            rw [← hrel i]
            exact dvd_mul_of_dvd_left hp_dvd (S i)
          exact (hp_prime.dvd_or_dvd h1).resolve_left hpa
        obtain ⟨v, hv⟩ := exists_degreeOf_pos_of_totalDegree_pos hp_deg
        obtain ⟨i, hi⟩ := hNoCommon v
        obtain ⟨r, hr⟩ := hpQ i
        have hrne : r ≠ 0 := fun h0 ↦ hQne i (by rw [hr, h0, mul_zero])
        have hdeg := degreeOf_mul_eq (n := v) hp_ne hrne
        rw [← hr, hi] at hdeg
        omega

private def singInitIdx (M : Cube.InitialVertex 4) : Fin 5 :=
  if M.val 0 = true then 0 else if M.val 1 = true then 1 else
  if M.val 2 = true then 2 else if M.val 3 = true then 3 else 4

private theorem singInitIdx_singInit (k : Fin 5) : singInitIdx (singInit k) = k := by
  revert k; decide

private theorem singInit_singInitIdx (M : Cube.InitialVertex 4) (hw : weight M.val = 1) :
    singInit (singInitIdx M) = M := by
  apply Subtype.ext
  have : ∀ x : Vertex 5, weight x = 1 →
      (singInit (if x 0 = true then 0 else if x 1 = true then 1 else
        if x 2 = true then 2 else if x 3 = true then 3 else 4)).val = x := by decide
  exact this M.val hw

private noncomputable def lowerDev (j : Fin 5) (v : Vertex 4) : DevRing K :=
  if h : weight (Fin.insertNth j false v : Vertex 5) < 4 then
    MvPolynomial.X ⟨Fin.insertNth j false v, h⟩
  else 0

private def embedUp (i : Fin 5) (v : Vertex 4) : Cube.InitialVertex 4 :=
  if h : weight (Fin.insertNth i true v : Vertex 5) < 4 then ⟨Fin.insertNth i true v, h⟩
  else singInit (i.succAbove (lagW3Idx v))

private theorem embedUp_injective (i : Fin 5) {u v : Vertex 4}
    (hu1 : u ≠ bot4V) (hu2 : u ≠ top4V) (hv1 : v ≠ bot4V) (hv2 : v ≠ top4V)
    (heq : embedUp i u = embedUp i v) : u = v := by
  have hw_of_ne (w : Vertex 4) (h1' : w ≠ bot4V) (h2' : w ≠ top4V) :
      weight w = 1 ∨ weight w = 2 ∨ weight w = 3 := by
    have hle := Cube.CountingCompletion.weight_le w
    have hne0 : weight w ≠ 0 := fun h0 ↦ h1' ((weightFin5_eq_zero_iff w).mp (Fin.ext h0))
    have hne4 : weight w ≠ 4 := fun h4 ↦ h2' ((Cube.CountingCompletion.weight_eq_dimension w).mp h4)
    omega
  unfold embedUp at heq
  by_cases hlu : weight (Fin.insertNth i true u : Vertex 5) < 4 <;>
    by_cases hlv : weight (Fin.insertNth i true v : Vertex 5) < 4
  · simp only [hlu, hlv, dite_true] at heq
    have hval := congrArg (fun M : Cube.InitialVertex 4 ↦ Fin.removeNth i M.val) heq
    simpa using hval
  · simp only [hlu, hlv, dite_true, dite_false] at heq
    have hw1 := congrArg (fun M : Cube.InitialVertex 4 ↦ weight M.val) heq
    have hws : weight (singInit (i.succAbove (lagW3Idx v))).val = 1 := by
      have : ∀ k : Fin 5, weight (singInit k).val = 1 := by decide
      exact this _
    rw [weight_insertNth_true, hws] at hw1
    rcases hw_of_ne u hu1 hu2 with h | h | h <;> omega
  · simp only [hlu, hlv, dite_true, dite_false] at heq
    have hw1 := congrArg (fun M : Cube.InitialVertex 4 ↦ weight M.val) heq
    have hws : weight (singInit (i.succAbove (lagW3Idx u))).val = 1 := by
      have : ∀ k : Fin 5, weight (singInit k).val = 1 := by decide
      exact this _
    rw [hws, weight_insertNth_true] at hw1
    rcases hw_of_ne v hv1 hv2 with h | h | h <;> omega
  · simp only [hlu, hlv, dite_false] at heq
    have hidx := congrArg singInitIdx heq
    simp only [singInitIdx_singInit] at hidx
    have hlag := Fin.succAbove_right_injective hidx
    have hu3 : weight u = 3 := by
      rcases hw_of_ne u hu1 hu2 with h | h | h
      · exact absurd (weight_insertNth_true_le_three (by omega) i) hlu
      · exact absurd (weight_insertNth_true_le_three (by omega) i) hlu
      · exact h
    have hv3 : weight v = 3 := by
      rcases hw_of_ne v hv1 hv2 with h | h | h
      · exact absurd (weight_insertNth_true_le_three (by omega) i) hlv
      · exact absurd (weight_insertNth_true_le_three (by omega) i) hlv
      · exact h
    rw [← lagW3_lagW3Idx u hu3, ← lagW3_lagW3Idx v hv3, hlag]

private theorem exists_i_embedUp_ne (M : Cube.InitialVertex 4) :
    ∃ i : Fin 5, ∀ u : Vertex 4, u ≠ bot4V → u ≠ top4V → embedUp i u ≠ M := by
  have hlt := M.property
  interval_cases hw : weight M.val
  · refine ⟨0, fun u _ _ heq ↦ ?_⟩
    have h0 := congrArg (fun X : Cube.InitialVertex 4 ↦ weight X.val) heq
    rw [hw] at h0; unfold embedUp at h0
    split_ifs at h0
    · rw [weight_insertNth_true] at h0; omega
    · have hws : weight (singInit ((0 : Fin 5).succAbove (lagW3Idx u))).val = 1 := by
        have : ∀ k : Fin 5, weight (singInit k).val = 1 := by decide
        exact this _
      omega
  · refine ⟨singInitIdx M, fun u hu1 _ heq ↦ ?_⟩
    unfold embedUp at heq
    split_ifs at heq with hlt'
    · have h0 := congrArg (fun X : Cube.InitialVertex 4 ↦ weight X.val) heq
      rw [weight_insertNth_true, hw] at h0
      have hne0 : weight u ≠ 0 := fun h ↦ hu1 ((weightFin5_eq_zero_iff u).mp (Fin.ext h))
      omega
    · have hidx := congrArg singInitIdx heq
      simp only [singInitIdx_singInit] at hidx
      exact Fin.succAbove_ne (singInitIdx M) (lagW3Idx u) hidx
  · have hex_f : ∃ i : Fin 5, M.val i = false := by
      by_contra hall; push Not at hall
      have hT : ∀ j : Fin 5, M.val j = true := fun j ↦ by
        cases hj : M.val j
        · exact absurd hj (hall j)
        · rfl
      have h5 : weight M.val = 5 := by simp [weight, Finset.filter_true_of_mem fun j _ ↦ hT j]
      omega
    obtain ⟨i, hi⟩ := hex_f
    refine ⟨i, fun u _ _ heq ↦ ?_⟩
    unfold embedUp at heq
    split_ifs at heq with hlt'
    · have hMi := congrArg (fun X : Cube.InitialVertex 4 ↦ X.val i) heq
      simp [hi] at hMi
    · have h0 := congrArg (fun X : Cube.InitialVertex 4 ↦ weight X.val) heq
      have hws : weight (singInit (i.succAbove (lagW3Idx u))).val = 1 := by
        have : ∀ k : Fin 5, weight (singInit k).val = 1 := by decide
        exact this _
      omega
  · have hex_f : ∃ i : Fin 5, M.val i = false := by
      by_contra hall; push Not at hall
      have hT : ∀ j : Fin 5, M.val j = true := fun j ↦ by
        cases hj : M.val j
        · exact absurd hj (hall j)
        · rfl
      have h5 : weight M.val = 5 := by simp [weight, Finset.filter_true_of_mem fun j _ ↦ hT j]
      omega
    obtain ⟨i, hi⟩ := hex_f
    refine ⟨i, fun u _ _ heq ↦ ?_⟩
    unfold embedUp at heq
    split_ifs at heq with hlt'
    · have hMi := congrArg (fun X : Cube.InitialVertex 4 ↦ X.val i) heq
      simp [hi] at hMi
    · have h0 := congrArg (fun X : Cube.InitialVertex 4 ↦ weight X.val) heq
      have hws : weight (singInit (i.succAbove (lagW3Idx u))).val = 1 := by
        have : ∀ k : Fin 5, weight (singInit k).val = 1 := by decide
        exact this _
      omega

/-- Helper: Construct the invertible singleton coordinate change `Φ, Ψ` on `DevRing K`. -/
private theorem zero_pivot_coord_equiv {P : MvPolynomial (Vertex 4) K}
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d)
    (hg2_0 : ∀ v : Vertex 4, weight v = 2 → gE P a b c d v = 0)
    (hg3_0 : ∀ n : Fin 4, gE P a b c d (lagW3 n) = 0)
    (hBmat_Cmat : zeroDiagMat (fun n ↦ toE (hK P (lagW3 n))) *
      zeroDiagMat (fun n ↦ gE P a b c d (singV n)) = 1)
    (hCmat_Bmat : zeroDiagMat (fun n ↦ gE P a b c d (singV n)) *
      zeroDiagMat (fun n ↦ toE (hK P (lagW3 n))) = 1) :
    ∃ (Φ Ψ : DevRing K →ₐ[LayerField K] DevRing K),
      (∀ p, Φ (Ψ p) = p) ∧
      (∀ M, (Ψ (X M)).totalDegree ≤ 1) ∧
      (∀ i v, v ≠ bot4V → v ≠ top4V → Ψ (UForm (gE P a b c d) i v) = X (embedUp i v)) := by
  set Bmat : Matrix (Fin 5) (Fin 5) (LayerField K) := zeroDiagMat (fun n ↦ toE (hK P (lagW3 n)))
  set Cmat : Matrix (Fin 5) (Fin 5) (LayerField K) := zeroDiagMat (fun n ↦ gE P a b c d (singV n))
  set Φ : DevRing K →ₐ[LayerField K] DevRing K :=
    MvPolynomial.aeval (fun M : Cube.InitialVertex 4 ↦
      if weight M.val = 1 then
        -∑ k : Fin 5, C (Cmat (singInitIdx M) k) * X (singInit k)
      else X M)
  set Ψ : DevRing K →ₐ[LayerField K] DevRing K :=
    MvPolynomial.aeval (fun M : Cube.InitialVertex 4 ↦
      if weight M.val = 1 then
        -∑ k : Fin 5, C (Bmat (singInitIdx M) k) * X (singInit k)
      else X M)
  have hΦΨ (p : DevRing K) : Φ (Ψ p) = p := by
    have hcomp : Φ.comp Ψ = AlgHom.id (LayerField K) (DevRing K) := by
      apply MvPolynomial.algHom_ext; intro M
      simp only [AlgHom.comp_apply, AlgHom.id_apply, Ψ, MvPolynomial.aeval_X]
      by_cases hw : weight M.val = 1
      · simp only [hw, ite_true, map_neg, map_sum, map_mul]
        have hterm (k : Fin 5) :
            Φ (X (singInit k)) = -∑ l : Fin 5, C (Cmat k l) * X (singInit l) := by
          have hw1 : weight (singInit k).val = 1 := by revert k; decide
          simp [Φ, hw1, singInitIdx_singInit]
        have hsum0 : -∑ k : Fin 5, Φ (C (Bmat (singInitIdx M) k)) * Φ (X (singInit k)) =
            ∑ k : Fin 5, ∑ l : Fin 5,
              C (Bmat (singInitIdx M) k) * (C (Cmat k l) * X (singInit l)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq, hterm k]
          rw [show -(C (Bmat (singInitIdx M) k) * -∑ l : Fin 5, C (Cmat k l) * X (singInit l)) =
              C (Bmat (singInitIdx M) k) * ∑ l : Fin 5, C (Cmat k l) * X (singInit l) by ring,
            Finset.mul_sum]
        rw [hsum0, Finset.sum_comm]
        have hsum : ∑ l : Fin 5, ∑ k : Fin 5,
              C (Bmat (singInitIdx M) k) * (C (Cmat k l) * X (singInit l)) =
            ∑ l : Fin 5, C ((Bmat * Cmat) (singInitIdx M) l) * X (singInit l) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, mul_assoc]
        rw [hsum, hBmat_Cmat, Finset.sum_eq_single (singInitIdx M)]
        · simp [singInit_singInitIdx M hw]
        · intro l _ hl; simp [Ne.symm hl]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp [Φ, hw]
    exact congrArg (fun f : DevRing K →ₐ[LayerField K] DevRing K ↦ f p) hcomp
  have hΨΦ (p : DevRing K) : Ψ (Φ p) = p := by
    have hcomp : Ψ.comp Φ = AlgHom.id (LayerField K) (DevRing K) := by
      apply MvPolynomial.algHom_ext; intro M
      simp only [AlgHom.comp_apply, AlgHom.id_apply, Φ, MvPolynomial.aeval_X]
      by_cases hw : weight M.val = 1
      · simp only [hw, ite_true, map_neg, map_sum, map_mul]
        have hterm (k : Fin 5) :
            Ψ (X (singInit k)) = -∑ l : Fin 5, C (Bmat k l) * X (singInit l) := by
          have hw1 : weight (singInit k).val = 1 := by revert k; decide
          simp [Ψ, hw1, singInitIdx_singInit]
        have hsum0 : -∑ k : Fin 5, Ψ (C (Cmat (singInitIdx M) k)) * Ψ (X (singInit k)) =
            ∑ k : Fin 5, ∑ l : Fin 5,
              C (Cmat (singInitIdx M) k) * (C (Bmat k l) * X (singInit l)) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq, hterm k]
          rw [show -(C (Cmat (singInitIdx M) k) * -∑ l : Fin 5, C (Bmat k l) * X (singInit l)) =
              C (Cmat (singInitIdx M) k) * ∑ l : Fin 5, C (Bmat k l) * X (singInit l) by ring,
            Finset.mul_sum]
        rw [hsum0, Finset.sum_comm]
        have hsum : ∑ l : Fin 5, ∑ k : Fin 5,
              C (Cmat (singInitIdx M) k) * (C (Bmat k l) * X (singInit l)) =
            ∑ l : Fin 5, C ((Cmat * Bmat) (singInitIdx M) l) * X (singInit l) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, mul_assoc]
        rw [hsum, hCmat_Bmat, Finset.sum_eq_single (singInitIdx M)]
        · simp [singInit_singInitIdx M hw]
        · intro l _ hl; simp [Ne.symm hl]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · simp [Ψ, hw]
    exact congrArg (fun f : DevRing K →ₐ[LayerField K] DevRing K ↦ f p) hcomp
  have hZ_eq_Φ (j : Fin 5) : ZForm (gE P a b c d) j = Φ (X (singInit j)) := by
    have hw1 : weight (singInit j).val = 1 := by revert j; decide
    simp only [Φ, MvPolynomial.aeval_X, hw1, ite_true, singInitIdx_singInit]
    rw [ZForm]; congr 1
    have hsplit : (Finset.univ : Finset {v : Vertex 4 // v ≠ top4V}) =
        Finset.univ.filter (fun v : {v : Vertex 4 // v ≠ top4V} ↦ weight v.val = 1) ∪
        Finset.univ.filter (fun v : {v : Vertex 4 // v ≠ top4V} ↦ weight v.val ≠ 1) := by
      ext v; simp [em]
    rw [hsplit, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1' h2' ↦ h2' h1')]
    have hother0 : ∑ v ∈ Finset.univ.filter (fun v : {v : Vertex 4 // v ≠ top4V} ↦ weight v.val ≠ 1),
        (C (gE P a b c d v.val) *
          X (⟨Fin.insertNth j false v.val, lower4_of_ne_top j v.property⟩ : Cube.InitialVertex 4) : DevRing K) = 0 := by
      apply Finset.sum_eq_zero; intro v hv
      have hwne := (Finset.mem_filter.mp hv).2
      have hg0 : gE P a b c d v.val = 0 := by
        have hle := Cube.CountingCompletion.weight_le v.val
        have hne4 : weight v.val ≠ 4 := fun h4 ↦ v.property ((Cube.CountingCompletion.weight_eq_dimension _).mp h4)
        have hle3 : weight v.val ≤ 3 := by omega
        interval_cases hw : weight v.val
        · rw [(weightFin5_eq_zero_iff v.val).mp (Fin.ext hw), gE_bot h1]
        · exact absurd rfl hwne
        · exact hg2_0 v.val hw
        · rw [← lagW3_lagW3Idx v.val hw]; exact hg3_0 _
      rw [hg0, map_zero, zero_mul]
    rw [hother0, add_zero, ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    simp only [Cmat, zeroDiagMat, ite_true, map_zero, zero_mul, add_zero]
    refine Finset.sum_bij
      (fun v _ ↦ singInitIdx (⟨Fin.insertNth j false v.val, lower4_of_ne_top j v.property⟩ : Cube.InitialVertex 4))
      (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_) (fun k hk ↦ ?_) (fun v hv ↦ ?_)
    · have hw1v : weight v.val = 1 := (Finset.mem_filter.mp hv).2
      set M : Cube.InitialVertex 4 := ⟨Fin.insertNth j false v.val, lower4_of_ne_top j v.property⟩
      have hM_eq := singInit_singInitIdx M (by rw [show M.val = Fin.insertNth j false v.val from rfl, weight_insertNth_false, hw1v])
      have hne : singInitIdx M ≠ j := fun h ↦ by
        have hMj : M.val j = false := by simp [M]
        have ht : (singInit j).val j = true := by simp [singInit]
        rw [← hM_eq, h] at hMj
        exact Bool.false_ne_true (hMj.symm.trans ht)
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
    · have hw1_1 : weight v₁.val = 1 := (Finset.mem_filter.mp hv₁).2
      have hw1_2 : weight v₂.val = 1 := (Finset.mem_filter.mp hv₂).2
      have h1M := singInit_singInitIdx ⟨Fin.insertNth j false v₁.val, lower4_of_ne_top j v₁.property⟩
        (by rw [weight_insertNth_false, hw1_1])
      have h2M := singInit_singInitIdx ⟨Fin.insertNth j false v₂.val, lower4_of_ne_top j v₂.property⟩
        (by rw [weight_insertNth_false, hw1_2])
      rw [heq, h2M] at h1M
      exact Subtype.ext (by simpa using (congrArg (fun M : Cube.InitialVertex 4 ↦ Fin.removeNth j M.val) h1M).symm)
    · have hkj : k ≠ j := Finset.ne_of_mem_erase hk
      have hne_top : singV (ell j k) ≠ top4V := fun h ↦ by
        have := congrArg weight h; rw [weight_singV, weight_top4V] at this; omega
      refine ⟨⟨singV (ell j k), hne_top⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, weight_singV _⟩, ?_⟩
      have hins : (Fin.insertNth j false (singV (ell j k)) : Vertex 5) = (singInit k).val := by
        have : ∀ j' k' : Fin 5, k' ≠ j' →
            (Fin.insertNth j' false (singV (ell j' k')) : Vertex 5) = (singInit k').val := by decide
        exact this j k hkj
      have hsub : (⟨Fin.insertNth j false (singV (ell j k)), lower4_of_ne_top j hne_top⟩ :
          Cube.InitialVertex 4) = singInit k := Subtype.ext hins
      rw [hsub, singInitIdx_singInit]
    · have hw1v : weight v.val = 1 := (Finset.mem_filter.mp hv).2
      set M : Cube.InitialVertex 4 := ⟨Fin.insertNth j false v.val, lower4_of_ne_top j v.property⟩
      have hM_eq := singInit_singInitIdx M (by rw [show M.val = Fin.insertNth j false v.val from rfl, weight_insertNth_false, hw1v])
      have hne : j ≠ singInitIdx M := fun h ↦ by
        have hMj : M.val j = false := by simp [M]
        have ht : (singInit j).val j = true := by simp [singInit]
        rw [← hM_eq, ← h] at hMj
        exact Bool.false_ne_true (hMj.symm.trans ht)
      simp only [hne, ite_false]
      have hv_eq : v.val = singV (ell j (singInitIdx M)) := by
        have h1' : ∀ j' k' : Fin 5, j' ≠ k' →
            (Fin.removeNth j' (singInit k').val : Vertex 4) = singV (ell j' k') := by decide
        have h2' := h1' j (singInitIdx M) hne
        rw [hM_eq] at h2'; simpa [M] using h2'
      rw [hM_eq, hv_eq]
  refine ⟨Φ, Ψ, hΦΨ, ?_, ?_⟩
  · intro M
    simp only [Ψ, MvPolynomial.aeval_X]
    split_ifs
    · rw [totalDegree_neg]
      refine totalDegree_sum_le _ _ 1 fun k _ ↦ (totalDegree_mul _ _).trans (by simp [totalDegree_X])
    · simp [totalDegree_X]
  · intro i v hv1 hv2
    unfold UForm embedUp
    by_cases hlt : weight (Fin.insertNth i true v : Vertex 5) < 4
    · simp only [hlt, dite_true]
      have hwne1 : weight (Fin.insertNth i true v : Vertex 5) ≠ 1 := by
        rw [weight_insertNth_true]
        have hne0 : weight v ≠ 0 := fun h ↦ hv1 ((weightFin5_eq_zero_iff v).mp (Fin.ext h))
        omega
      simp [Ψ, hwne1]
    · simp only [hlt, dite_false, hv2, ite_false]
      have hw3 : weight v = 3 := by
        have hle := Cube.CountingCompletion.weight_le v
        have hne4 : weight v ≠ 4 := fun h4 ↦ hv2 ((Cube.CountingCompletion.weight_eq_dimension v).mp h4)
        have hnotle2 : ¬ weight v ≤ 2 := fun h2 ↦ hlt (weight_insertNth_true_le_three h2 i)
        omega
      have hveq : lagW3 (lagW3Idx v) = v := lagW3_lagW3Idx v hw3
      rw [← hveq, missCoord_insertNth_true_lagW3, lagW3Idx_lagW3, hZ_eq_Φ, hΨΦ]

/-- Helper (§4a): Degree, nonvanishing, and no-common-variable properties of transformed `Q'_i`. -/
private theorem zero_pivot_Q'_props {N_poly : MvPolynomial (Vertex 4) K} (hNne : N_poly ≠ 0)
    (hN_eq_sum : N_poly =
      ∑ u ∈ Finset.univ.filter (fun u : Vertex 4 ↦ u ≠ bot4V ∧ u ≠ top4V),
        ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦
            v ≠ bot4V ∧ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
          C (quadCoeff N_poly u v) * X u * X v) :
    let Q' : Fin 5 → DevRing K := fun i ↦
      ∑ u ∈ Finset.univ.filter (fun u : Vertex 4 ↦ u ≠ bot4V ∧ u ≠ top4V),
        ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦
            v ≠ bot4V ∧ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
          C (toE (quadCoeff N_poly u v)) * X (embedUp i u) * X (embedUp i v)
    (∀ i : Fin 5, Q' i ≠ 0) ∧
    (∀ i : Fin 5, (Q' i).totalDegree = 2) ∧
    (∀ M : Cube.InitialVertex 4, ∃ i : Fin 5, (Q' i).degreeOf M = 0) := by
  intro Q'
  set nC : Vertex 4 → Vertex 4 → K := quadCoeff N_poly
  have hex_nC : ∃ u₀ v₀ : Vertex 4,
      u₀ ≠ bot4V ∧ u₀ ≠ top4V ∧ v₀ ≠ bot4V ∧ v₀ ≠ top4V ∧
      Fintype.equivFin (Vertex 4) u₀ < Fintype.equivFin (Vertex 4) v₀ ∧ nC u₀ v₀ ≠ 0 := by
    by_contra hall; push Not at hall
    apply hNne
    rw [hN_eq_sum]
    apply Finset.sum_eq_zero; intro u hu
    apply Finset.sum_eq_zero; intro v hv
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    rw [hall u v hu'.1 hu'.2 hv'.1 hv'.2.1 hv'.2.2, map_zero, zero_mul, zero_mul]
  have hQ'_coeff (i : Fin 5) {u₀ v₀ : Vertex 4}
      (hu1 : u₀ ≠ bot4V) (hu2 : u₀ ≠ top4V) (hv1 : v₀ ≠ bot4V) (hv2 : v₀ ≠ top4V)
      (hlt : Fintype.equivFin (Vertex 4) u₀ < Fintype.equivFin (Vertex 4) v₀) :
      (Q' i).coeff (Finsupp.single (embedUp i u₀) 1 + Finsupp.single (embedUp i v₀) 1) =
        toE (nC u₀ v₀) := by
    dsimp only [Q']
    rw [coeff_sum, Finset.sum_eq_single u₀]
    · rw [coeff_sum, Finset.sum_eq_single v₀]
      · have hmon : C (toE (nC u₀ v₀)) * X (embedUp i u₀) * X (embedUp i v₀) =
            monomial (Finsupp.single (embedUp i u₀) 1 + Finsupp.single (embedUp i v₀) 1) (toE (nC u₀ v₀)) := by
          rw [mul_assoc, X, X, monomial_mul_monomial, mul_one, C_mul_monomial, mul_one]
        rw [hmon, coeff_monomial, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      · intro v hv hvv₀
        have hv' := (Finset.mem_filter.mp hv).2
        have hmon : C (toE (nC u₀ v)) * X (embedUp i u₀) * X (embedUp i v) =
            monomial (Finsupp.single (embedUp i u₀) 1 + Finsupp.single (embedUp i v) 1) (toE (nC u₀ v)) := by
          rw [mul_assoc, X, X, monomial_mul_monomial, mul_one, C_mul_monomial, mul_one]
        rw [hmon, coeff_monomial]
        have hne : Finsupp.single (embedUp i u₀) (1 : ℕ) + Finsupp.single (embedUp i v) 1 ≠
            Finsupp.single (embedUp i u₀) 1 + Finsupp.single (embedUp i v₀) 1 := fun he ↦ by
          have h1' : Finsupp.single (embedUp i v) (1 : ℕ) = Finsupp.single (embedUp i v₀) 1 :=
            add_left_cancel he
          have h2' : embedUp i v = embedUp i v₀ := by
            by_contra hne'
            have := congrArg (fun m : Cube.InitialVertex 4 →₀ ℕ ↦ m (embedUp i v)) h1'
            rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne'] at this
            exact one_ne_zero this
          exact hvv₀ (embedUp_injective i hv'.1 hv'.2.1 hv1 hv2 h2')
        simp [hne]
      · intro hv0; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1, hv2, hlt⟩) hv0
    · intro u hu huu₀
      have hu' := (Finset.mem_filter.mp hu).2
      rw [coeff_sum]; apply Finset.sum_eq_zero; intro v hv
      have hv' := (Finset.mem_filter.mp hv).2
      have hmon : C (toE (nC u v)) * X (embedUp i u) * X (embedUp i v) =
          monomial (Finsupp.single (embedUp i u) 1 + Finsupp.single (embedUp i v) 1) (toE (nC u v)) := by
        rw [mul_assoc, X, X, monomial_mul_monomial, mul_one, C_mul_monomial, mul_one]
      rw [hmon, coeff_monomial]
      have hne : Finsupp.single (embedUp i u) (1 : ℕ) + Finsupp.single (embedUp i v) 1 ≠
          Finsupp.single (embedUp i u₀) 1 + Finsupp.single (embedUp i v₀) 1 := fun he ↦ by
        have hmu := congrArg (fun m : Cube.InitialVertex 4 →₀ ℕ ↦ m (embedUp i u)) he
        have hne_u0 : embedUp i u ≠ embedUp i u₀ := fun h ↦ huu₀ (embedUp_injective i hu'.1 hu'.2 hu1 hu2 h)
        by_cases huv0 : embedUp i u = embedUp i v₀
        · have hmv := congrArg (fun m : Cube.InitialVertex 4 →₀ ℕ ↦ m (embedUp i v)) he
          have hu_eq_v0 : u = v₀ := embedUp_injective i hu'.1 hu'.2 hv1 hv2 huv0
          have hne_v_u0 : embedUp i v ≠ embedUp i u₀ := fun h ↦ by
            have hv_eq_u0 : v = u₀ := embedUp_injective i hv'.1 hv'.2.1 hu1 hu2 h
            rw [hu_eq_v0, hv_eq_u0] at hv'
            exact lt_asymm hlt hv'.2.2
          have hne_v_v0 : embedUp i v ≠ embedUp i v₀ := fun h ↦ by
            have hv_eq_v0 : v = v₀ := embedUp_injective i hv'.1 hv'.2.1 hv1 hv2 h
            rw [hu_eq_v0, hv_eq_v0] at hv'
            exact lt_irrefl _ hv'.2.2
          simp [hne_v_u0, hne_v_v0] at hmv
        · simp [hne_u0, huv0] at hmu
      simp [hne]
    · intro hu0; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu1, hu2⟩) hu0
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun M ↦ ?_⟩
  · obtain ⟨u₀, v₀, hu1, hu2, hv1, hv2, hlt, hn⟩ := hex_nC
    intro h0
    have hc' := congrArg (fun p : DevRing K ↦
      p.coeff (Finsupp.single (embedUp i u₀) 1 + Finsupp.single (embedUp i v₀) 1)) h0
    rw [hQ'_coeff i hu1 hu2 hv1 hv2 hlt, mvCoeff_zero] at hc'
    exact toE_ne_zero hn hc'
  · apply le_antisymm
    · dsimp only [Q']
      refine totalDegree_sum_le _ _ 2 fun u _ ↦ totalDegree_sum_le _ _ 2 fun v _ ↦ ?_
      change (C (toE (nC u v)) * X (embedUp i u) * X (embedUp i v) : DevRing K).totalDegree ≤ 2
      refine (totalDegree_mul _ _).trans ?_
      have h1' := totalDegree_mul (C (toE (nC u v)) : DevRing K) (X (embedUp i u))
      simp only [totalDegree_C, zero_add, totalDegree_X] at h1' ⊢; omega
    · obtain ⟨u₀, v₀, hu1, hu2, hv1, hv2, hlt, hn⟩ := hex_nC
      have hmem : Finsupp.single (embedUp i u₀) 1 + Finsupp.single (embedUp i v₀) 1 ∈ (Q' i).support :=
        mem_support_iff.mpr (by rw [hQ'_coeff i hu1 hu2 hv1 hv2 hlt]; exact toE_ne_zero hn)
      have hle := le_totalDegree hmem
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl] at hle
      exact hle
  · obtain ⟨i, hi⟩ := exists_i_embedUp_ne M
    refine ⟨i, ?_⟩
    dsimp only [Q']
    refine degreeOf_sum_eq_zero _ _ M fun u hu ↦ degreeOf_sum_eq_zero _ _ M fun v hv ↦ ?_
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    have h1' : (C (toE (nC u v)) * X (embedUp i u) * X (embedUp i v) : DevRing K).degreeOf M ≤ 0 := by
      refine (degreeOf_mul_le M _ _).trans ?_
      have h2' := degreeOf_mul_le M (C (toE (nC u v)) : DevRing K) (X (embedUp i u))
      simp only [degreeOf_C, zero_add, degreeOf_X,
        Ne.symm (hi u hu'.1 hu'.2),
        Ne.symm (hi v hv'.1 hv'.2.1),
        ite_false] at h2' ⊢
      omega
    exact Nat.eq_zero_of_le_zero h1'

/-- Helper (§4b): A degree-preserving algebra endomorphism `Ψ` keeps `S'_i` of total degree ≤ 2. -/
private theorem zero_pivot_S'_deg {P : MvPolynomial (Vertex 4) K}
    {N_poly : MvPolynomial (Vertex 4) K}
    (hN_eq_sum : N_poly =
      ∑ u ∈ Finset.univ.filter (fun u : Vertex 4 ↦ u ≠ bot4V ∧ u ≠ top4V),
        ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦
            v ≠ bot4V ∧ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
          C (quadCoeff N_poly u v) * X u * X v)
    (Ψ : DevRing K →ₐ[LayerField K] DevRing K) (hΨ_X_deg : ∀ M, (Ψ (X M)).totalDegree ≤ 1)
    (i : Fin 5) :
    (Ψ (∑ k : Fin 5, C (zeroDiagMat (fun n ↦ toE (hK P (lagW3 n))) i k) *
      eval₂ ((MvPolynomial.C : LayerField K →+* DevRing K).comp toE) (lowerDev k) N_poly)).totalDegree ≤ 2 := by
  have hΨ_deg (p : DevRing K) (hp : p.totalDegree ≤ 2) : (Ψ p).totalDegree ≤ 2 := by
    rw [p.as_sum, map_sum]
    refine totalDegree_sum_le _ _ 2 fun m hm ↦ ?_
    rw [monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      MvPolynomial.algebraMap_eq, Finsupp.prod, map_prod]
    refine (totalDegree_mul _ _).trans ?_
    simp only [totalDegree_C, zero_add]
    have hprod_le : (∏ v ∈ m.support, Ψ (X v ^ m v)).totalDegree ≤ ∑ v ∈ m.support, m v := by
      refine (totalDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ ↦ ?_)
      rw [map_pow]
      refine (totalDegree_pow _ _).trans ?_
      have := Nat.mul_le_mul_left (m v) (hΨ_X_deg v)
      simpa using this
    exact hprod_le.trans ((le_totalDegree hm).trans hp)
  apply hΨ_deg
  refine totalDegree_sum_le _ _ 2 fun j _ ↦ ?_
  refine (totalDegree_mul _ _).trans ?_
  simp only [totalDegree_C, zero_add]
  conv_lhs => rw [hN_eq_sum]
  simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_X, RingHom.comp_apply]
  refine totalDegree_sum_le _ _ 2 fun u _ ↦ totalDegree_sum_le _ _ 2 fun v _ ↦ ?_
  have hld (w : Vertex 4) : (lowerDev (K := K) j w).totalDegree ≤ 1 := by
    unfold lowerDev; split_ifs <;> simp [totalDegree_X]
  refine (totalDegree_mul _ _).trans ?_
  have h1' := totalDegree_mul (C (toE (quadCoeff N_poly u v)) : DevRing K) (lowerDev (K := K) j u)
  have := hld u; have := hld v; simp only [totalDegree_C, zero_add] at h1'; omega

/-- Abstract proportionality over any field `F`: if `S'_i * Q'_j = S'_j * Q'_i`, each `Q'_i` has
total degree 2 with no common variable across all 5, and `totalDegree (S'_i) ≤ 2`, then `S'_i = C κ * Q'_i`. -/
private theorem proportional_of_cross_eq {σ F : Type*} [Field F] [Fintype σ] [DecidableEq σ]
    {Q' S' : Fin 5 → MvPolynomial σ F}
    (hQ'_ne : ∀ i, Q' i ≠ 0) (hQ'_deg : ∀ i, (Q' i).totalDegree = 2)
    (hS'_deg : ∀ i, (S' i).totalDegree ≤ 2)
    (hNoCommon : ∀ v : σ, ∃ i : Fin 5, (Q' i).degreeOf v = 0)
    (hSQ' : ∀ i j : Fin 5, S' i * Q' j = S' j * Q' i) :
    ∃ κ : F, ∀ i : Fin 5, S' i = C κ * Q' i := by
  obtain ⟨f_rat, hf_rat⟩ :=
    dvd_of_no_common_var hQ'_ne hNoCommon (Q' 0).totalDegree (S' 0) (Q' 0) rfl (hQ'_ne 0)
      (fun i ↦ by rw [mul_comm (Q' 0) (S' i)]; exact hSQ' i 0)
  have hκ_const : ∃ κ : F, f_rat = C κ := by
    by_cases hf0 : f_rat = 0
    · exact ⟨0, by simp [hf0]⟩
    · have hdeg := totalDegree_mul_eq_of_isDomain (hQ'_ne 0) hf0
      rw [← hf_rat, hQ'_deg 0] at hdeg
      have hle := hS'_deg 0
      exact ⟨f_rat.coeff 0, eq_C_of_totalDegree_eq_zero (by omega)⟩
  obtain ⟨κ, rfl⟩ := hκ_const
  refine ⟨κ, fun i ↦ ?_⟩
  have h := hSQ' i 0
  rw [hf_rat, mul_comm (S' i) (Q' 0), mul_assoc] at h
  exact mul_left_cancel₀ (hQ'_ne 0) h

/-- Helper (§4): When `N_poly ≠ 0` is a homogeneous multiaffine middle quadratic and `S_i * Q_j = S_j * Q_i`,
there exists a scalar `κ : LayerField K` with `S_i = C κ * Q_i` for all `i : Fin 5`. -/
private theorem zero_pivot_proportional {P : MvPolynomial (Vertex 4) K}
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d)
    {N_poly : MvPolynomial (Vertex 4) K} (hNne : N_poly ≠ 0)
    (hN_eq_sum : N_poly =
      ∑ u ∈ Finset.univ.filter (fun u : Vertex 4 ↦ u ≠ bot4V ∧ u ≠ top4V),
        ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦
            v ≠ bot4V ∧ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
          C (quadCoeff N_poly u v) * X u * X v)
    (hg2_0 : ∀ v : Vertex 4, weight v = 2 → gE P a b c d v = 0)
    (hg3_0 : ∀ n : Fin 4, gE P a b c d (lagW3 n) = 0)
    (hBmat_Cmat : zeroDiagMat (fun n ↦ toE (hK P (lagW3 n))) *
      zeroDiagMat (fun n ↦ gE P a b c d (singV n)) = 1)
    (hCmat_Bmat : zeroDiagMat (fun n ↦ gE P a b c d (singV n)) *
      zeroDiagMat (fun n ↦ toE (hK P (lagW3 n))) = 1)
    (hSQ_cross : ∀ i j : Fin 5,
      (∑ k : Fin 5, C (zeroDiagMat (fun n ↦ toE (hK P (lagW3 n))) i k) *
        eval₂ ((MvPolynomial.C : LayerField K →+* DevRing K).comp toE) (lowerDev k) N_poly) *
        eval₂ ((MvPolynomial.C : LayerField K →+* DevRing K).comp toE) (UForm (gE P a b c d) j) N_poly =
      (∑ k : Fin 5, C (zeroDiagMat (fun n ↦ toE (hK P (lagW3 n))) j k) *
        eval₂ ((MvPolynomial.C : LayerField K →+* DevRing K).comp toE) (lowerDev k) N_poly) *
        eval₂ ((MvPolynomial.C : LayerField K →+* DevRing K).comp toE) (UForm (gE P a b c d) i) N_poly) :
    ∃ κ : LayerField K, ∀ i : Fin 5,
      (∑ k : Fin 5, C (zeroDiagMat (fun n ↦ toE (hK P (lagW3 n))) i k) *
        eval₂ ((MvPolynomial.C : LayerField K →+* DevRing K).comp toE) (lowerDev k) N_poly) =
      C κ * eval₂ ((MvPolynomial.C : LayerField K →+* DevRing K).comp toE) (UForm (gE P a b c d) i) N_poly := by
  obtain ⟨Φ, Ψ, hΦΨ, hΨ_X_deg, hΨ_U⟩ :=
    zero_pivot_coord_equiv h1 hg2_0 hg3_0 hBmat_Cmat hCmat_Bmat
  let Q_dev : Fin 5 → DevRing K := fun i ↦
    eval₂ ((MvPolynomial.C : LayerField K →+* DevRing K).comp toE) (UForm (gE P a b c d) i) N_poly
  let S_dev : Fin 5 → DevRing K := fun i ↦
    ∑ k : Fin 5, C (zeroDiagMat (fun n ↦ toE (hK P (lagW3 n))) i k) *
      eval₂ ((MvPolynomial.C : LayerField K →+* DevRing K).comp toE) (lowerDev k) N_poly
  have hQ'_sum (i : Fin 5) : Ψ (Q_dev i) =
      ∑ u ∈ Finset.univ.filter (fun u : Vertex 4 ↦ u ≠ bot4V ∧ u ≠ top4V),
        ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦
            v ≠ bot4V ∧ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
          C (toE (quadCoeff N_poly u v)) * X (embedUp i u) * X (embedUp i v) := by
    dsimp only [Q_dev]
    conv_lhs => rw [hN_eq_sum]
    simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_X, RingHom.comp_apply, map_sum, map_mul]
    refine Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦ ?_
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq,
      hΨ_U i u hu'.1 hu'.2, hΨ_U i v hv'.1 hv'.2.1]
  obtain ⟨hQ'_ne0, hQ'_deg0, hNoCommon0⟩ := zero_pivot_Q'_props hNne hN_eq_sum
  obtain ⟨κ, hS'_eq⟩ := proportional_of_cross_eq
    (Q' := fun i ↦ Ψ (Q_dev i)) (S' := fun i ↦ Ψ (S_dev i))
    (fun i ↦ by rw [hQ'_sum i]; exact hQ'_ne0 i)
    (fun i ↦ by rw [hQ'_sum i]; exact hQ'_deg0 i)
    (fun i ↦ zero_pivot_S'_deg hN_eq_sum Ψ hΨ_X_deg i)
    (fun M ↦ let ⟨i, hi⟩ := hNoCommon0 M; ⟨i, by rw [hQ'_sum i]; exact hi⟩)
    (fun i j ↦ by rw [← map_mul, ← map_mul, hSQ_cross i j])
  refine ⟨κ, fun i ↦ ?_⟩
  have h := congrArg Φ (hS'_eq i)
  rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq,
    hΦΨ, hΦΨ] at h
  exact h

/-- Helper (§5): Six-block elimination (`N_33 → N_11 → N_22 → N_23 → N_13 → N_12`) shows
`S_i = C κ * Q_i` forces `N_poly = 0`. -/
private theorem zero_pivot_six_block_zero {P : MvPolynomial (Vertex 4) K}
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d)
    {N_poly : MvPolynomial (Vertex 4) K}
    (hN_eq_sum : N_poly =
      ∑ u ∈ Finset.univ.filter (fun u : Vertex 4 ↦ u ≠ bot4V ∧ u ≠ top4V),
        ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦
            v ≠ bot4V ∧ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
          C (quadCoeff N_poly u v) * X u * X v)
    (hnC_bot : ∀ v : Vertex 4, quadCoeff N_poly bot4V v = 0)
    (hnC_top : ∀ v : Vertex 4, quadCoeff N_poly top4V v = 0)
    (hg2_0 : ∀ v : Vertex 4, weight v = 2 → gE P a b c d v = 0)
    (hg3_0 : ∀ n : Fin 4, gE P a b c d (lagW3 n) = 0)
    (hr_ne : ∀ n : Fin 4, toE (hK P (lagW3 n)) ≠ 0)
    (hCmat_Bmat : zeroDiagMat (fun n ↦ gE P a b c d (singV n)) *
      zeroDiagMat (fun n ↦ toE (hK P (lagW3 n))) = 1)
    {κ : LayerField K}
    (hS_eq : ∀ i : Fin 5,
      (∑ k : Fin 5, C (zeroDiagMat (fun n ↦ toE (hK P (lagW3 n))) i k) *
        eval₂ ((MvPolynomial.C : LayerField K →+* DevRing K).comp toE) (lowerDev k) N_poly) =
      C κ * eval₂ ((MvPolynomial.C : LayerField K →+* DevRing K).comp toE) (UForm (gE P a b c d) i) N_poly) :
    N_poly = 0 := by
  set nC : Vertex 4 → Vertex 4 → K := quadCoeff N_poly
  have hnC_symm (u v : Vertex 4) : nC u v = nC v u := quadCoeff_symm N_poly u v
  have hnC_self (u : Vertex 4) : nC u u = 0 := quadCoeff_self N_poly u
  set Bmat : Matrix (Fin 5) (Fin 5) (LayerField K) := zeroDiagMat (fun n ↦ toE (hK P (lagW3 n)))
  set Cmat : Matrix (Fin 5) (Fin 5) (LayerField K) := zeroDiagMat (fun n ↦ gE P a b c d (singV n))
  set fD : K →+* DevRing K := (MvPolynomial.C : LayerField K →+* DevRing K).comp toE
  set Q_dev : Fin 5 → DevRing K := fun i ↦ eval₂ fD (UForm (gE P a b c d) i) N_poly
  set N_dev : Fin 5 → DevRing K := fun j ↦ eval₂ fD (lowerDev j) N_poly
  set S_dev : Fin 5 → DevRing K := fun i ↦ ∑ j : Fin 5, C (Bmat i j) * N_dev j
  have hS_eq' (i : Fin 5) : S_dev i = C κ * Q_dev i := hS_eq i
  have hBmat_ne {i j : Fin 5} (hij : i ≠ j) : Bmat i j ≠ 0 := by
    simp only [Bmat, zeroDiagMat, hij, ite_false]; exact hr_ne (ell i j)
  have hNdev_coeff (j : Fin 5) {M₁ M₂ : Cube.InitialVertex 4} (hMne : M₁ ≠ M₂) :
      (N_dev j).coeff (Finsupp.single M₁ 1 + Finsupp.single M₂ 1) =
        if M₁.val j = false ∧ M₂.val j = false then
          toE (nC (Fin.removeNth j M₁.val) (Fin.removeNth j M₂.val))
        else 0 := by
    dsimp only [N_dev]
    conv_lhs => rw [hN_eq_sum]
    simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_X, fD, RingHom.comp_apply, coeff_sum]
    have hterm (u v : Vertex 4) (hu : u ≠ bot4V ∧ u ≠ top4V)
        (hv : v ≠ bot4V ∧ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v) :
        (C (toE (nC u v)) * lowerDev j u * lowerDev j v).coeff (Finsupp.single M₁ 1 + Finsupp.single M₂ 1) =
          if ((Fin.insertNth j false u : Vertex 5) = M₁.val ∧ (Fin.insertNth j false v : Vertex 5) = M₂.val) ∨
             ((Fin.insertNth j false u : Vertex 5) = M₂.val ∧ (Fin.insertNth j false v : Vertex 5) = M₁.val)
          then toE (nC u v) else 0 := by
      have hlu := lower4_of_ne_top j hu.2
      have hlv := lower4_of_ne_top j hv.2.1
      set Mu : Cube.InitialVertex 4 := ⟨Fin.insertNth j false u, hlu⟩
      set Mv : Cube.InitialVertex 4 := ⟨Fin.insertNth j false v, hlv⟩
      have hmon : C (toE (nC u v)) * lowerDev j u * lowerDev j v =
          monomial (Finsupp.single Mu 1 + Finsupp.single Mv 1) (toE (nC u v)) := by
        simp only [lowerDev, hlu, hlv, dite_true, Mu, Mv]
        rw [mul_assoc, X, X, monomial_mul_monomial, mul_one, C_mul_monomial, mul_one]
      rw [hmon, coeff_monomial]
      have hiff : Finsupp.single Mu (1 : ℕ) + Finsupp.single Mv 1 =
          Finsupp.single M₁ 1 + Finsupp.single M₂ 1 ↔
          (Mu.val = M₁.val ∧ Mv.val = M₂.val) ∨ (Mu.val = M₂.val ∧ Mv.val = M₁.val) := by
        constructor
        · intro he
          have h1' := congrArg (fun m : Cube.InitialVertex 4 →₀ ℕ ↦ m M₁) he
          have h2' := congrArg (fun m : Cube.InitialVertex 4 →₀ ℕ ↦ m M₂) he
          by_cases hMu1 : Mu = M₁
          · subst hMu1; left; refine ⟨rfl, ?_⟩
            have : Mv = M₂ := by
              by_contra hne; simp [Ne.symm hMne, Ne.symm hne] at h2'
            exact congrArg Subtype.val this
          · by_cases hMu2 : Mu = M₂
            · subst hMu2; right; refine ⟨rfl, ?_⟩
              have : Mv = M₁ := by
                by_contra hne; simp [hMne, Ne.symm hne] at h1'
              exact congrArg Subtype.val this
            · have h3' := congrArg (fun m : Cube.InitialVertex 4 →₀ ℕ ↦ m Mu) he
              simp [hMu1, hMu2] at h3'
        · rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
          · rw [Subtype.ext h1', Subtype.ext h2']
          · rw [Subtype.ext h1', Subtype.ext h2', add_comm]
      by_cases hc' : (Mu.val = M₁.val ∧ Mv.val = M₂.val) ∨ (Mu.val = M₂.val ∧ Mv.val = M₁.val)
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hc') h,
            ite_eq_left_iff.mpr fun h ↦ absurd hc' h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hc',
            ite_eq_right_iff.mpr fun h ↦ absurd h hc']
    have hcongr : ∑ u ∈ Finset.univ.filter (fun u : Vertex 4 ↦ u ≠ bot4V ∧ u ≠ top4V),
          ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦
            v ≠ bot4V ∧ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
            (C (toE (nC u v)) * lowerDev j u * lowerDev j v).coeff (Finsupp.single M₁ 1 + Finsupp.single M₂ 1) =
        ∑ u ∈ Finset.univ.filter (fun u : Vertex 4 ↦ u ≠ bot4V ∧ u ≠ top4V),
          ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦
            v ≠ bot4V ∧ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
            if ((Fin.insertNth j false u : Vertex 5) = M₁.val ∧ (Fin.insertNth j false v : Vertex 5) = M₂.val) ∨
               ((Fin.insertNth j false u : Vertex 5) = M₂.val ∧ (Fin.insertNth j false v : Vertex 5) = M₁.val)
            then toE (nC u v) else 0 :=
      Finset.sum_congr rfl fun u hu ↦ Finset.sum_congr rfl fun v hv ↦
        hterm u v (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2
    rw [hcongr]
    by_cases hMj : M₁.val j = false ∧ M₂.val j = false
    · simp only [hMj, and_self, ite_true]
      set r1 : Vertex 4 := Fin.removeNth j M₁.val
      set r2 : Vertex 4 := Fin.removeNth j M₂.val
      have hr1_ins : (Fin.insertNth j false r1 : Vertex 5) = M₁.val := by
        dsimp only [r1]; rw [← hMj.1, Fin.insertNth_self_removeNth]
      have hr2_ins : (Fin.insertNth j false r2 : Vertex 5) = M₂.val := by
        dsimp only [r2]; rw [← hMj.2, Fin.insertNth_self_removeNth]
      have hr1_ne_r2 : r1 ≠ r2 := fun h ↦ hMne (Subtype.ext (by rw [← hr1_ins, ← hr2_ins, h]))
      have hr1_top : r1 ≠ top4V := removeNth_ne_top M₁ j hMj.1
      have hr2_top : r2 ≠ top4V := removeNth_ne_top M₂ j hMj.2
      by_cases hbot : r1 = bot4V ∨ r2 = bot4V
      · have hn0 : nC r1 r2 = 0 := by
          rcases hbot with h | h
          · rw [h]; exact hnC_bot r2
          · rw [h, hnC_symm]; exact hnC_bot r1
        rw [hn0, map_zero]
        apply Finset.sum_eq_zero; intro u hu
        apply Finset.sum_eq_zero; intro v hv
        have hu' := (Finset.mem_filter.mp hu).2
        have hv' := (Finset.mem_filter.mp hv).2
        rw [ite_eq_right_iff]; rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
        · have hu1 : u = r1 := by have := congrArg (Fin.removeNth j) h1'; simpa [r1] using this
          have hv2 : v = r2 := by have := congrArg (Fin.removeNth j) h2'; simpa [r2] using this
          rcases hbot with h | h
          · exact absurd (hu1.trans h) hu'.1
          · exact absurd (hv2.trans h) hv'.1
        · have hu2 : u = r2 := by have := congrArg (Fin.removeNth j) h1'; simpa [r2] using this
          have hv1 : v = r1 := by have := congrArg (Fin.removeNth j) h2'; simpa [r1] using this
          rcases hbot with h | h
          · exact absurd (hv1.trans h) hv'.1
          · exact absurd (hu2.trans h) hu'.1
      · push Not at hbot
        rcases lt_or_gt_of_ne (fun h ↦ hr1_ne_r2 ((Fintype.equivFin (Vertex 4)).injective h)) with hlt | hgt
        · rw [Finset.sum_eq_single r1]
          · rw [Finset.sum_eq_single r2]
            · simp [hr1_ins, hr2_ins]
            · intro v _ hvr2
              rw [ite_eq_right_iff]; rintro (⟨_, h2'⟩ | ⟨h1', _⟩)
              · exact absurd (by have := congrArg (Fin.removeNth j) h2'; simpa [r2] using this) hvr2
              · exact absurd (by have := congrArg (Fin.removeNth j) h1'; simpa [r2] using this) hr1_ne_r2
            · intro hr2m; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbot.2, hr2_top, hlt⟩) hr2m
          · intro u _ hur1
            apply Finset.sum_eq_zero; intro v hv
            have hv' := (Finset.mem_filter.mp hv).2
            rw [ite_eq_right_iff]; rintro (⟨h1', _⟩ | ⟨h1', h2'⟩)
            · exact absurd (by have := congrArg (Fin.removeNth j) h1'; simpa [r1] using this) hur1
            · exfalso
              have hu2 : u = r2 := by have := congrArg (Fin.removeNth j) h1'; simpa [r2] using this
              have hv1 : v = r1 := by have := congrArg (Fin.removeNth j) h2'; simpa [r1] using this
              rw [hu2, hv1] at hv'; exact lt_asymm hlt hv'.2.2
          · intro hr1m; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbot.1, hr1_top⟩) hr1m
        · rw [Finset.sum_eq_single r2]
          · rw [Finset.sum_eq_single r1]
            · simp [hr1_ins, hr2_ins, hnC_symm]
            · intro v _ hvr1
              rw [ite_eq_right_iff]; rintro (⟨h1', _⟩ | ⟨_, h2'⟩)
              · exact absurd (by have := congrArg (Fin.removeNth j) h1'; simpa [r1] using this) (Ne.symm hr1_ne_r2)
              · exact absurd (by have := congrArg (Fin.removeNth j) h2'; simpa [r1] using this) hvr1
            · intro hr1m; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbot.1, hr1_top, hgt⟩) hr1m
          · intro u _ hur2
            apply Finset.sum_eq_zero; intro v hv
            have hv' := (Finset.mem_filter.mp hv).2
            rw [ite_eq_right_iff]; rintro (⟨h1', h2'⟩ | ⟨h1', _⟩)
            · exfalso
              have hu1 : u = r1 := by have := congrArg (Fin.removeNth j) h1'; simpa [r1] using this
              have hv2 : v = r2 := by have := congrArg (Fin.removeNth j) h2'; simpa [r2] using this
              rw [hu1, hv2] at hv'; exact lt_asymm hgt hv'.2.2
            · exact absurd (by have := congrArg (Fin.removeNth j) h1'; simpa [r2] using this) hur2
          · intro hr2m; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbot.2, hr2_top⟩) hr2m
    · simp only [hMj, ite_false]
      apply Finset.sum_eq_zero; intro u _
      apply Finset.sum_eq_zero; intro v _
      rw [ite_eq_right_iff]; rintro (⟨h1', h2'⟩ | ⟨h1', h2'⟩)
      · exfalso; apply hMj; exact ⟨by rw [← h1']; simp, by rw [← h2']; simp⟩
      · exfalso; apply hMj; exact ⟨by rw [← h2']; simp, by rw [← h1']; simp⟩
  have hSdev_coeff (i : Fin 5) {M₁ M₂ : Cube.InitialVertex 4} (hMne : M₁ ≠ M₂) :
      (S_dev i).coeff (Finsupp.single M₁ 1 + Finsupp.single M₂ 1) =
        ∑ j : Fin 5, Bmat i j *
          if M₁.val j = false ∧ M₂.val j = false then
            toE (nC (Fin.removeNth j M₁.val) (Fin.removeNth j M₂.val))
          else 0 := by
    dsimp only [S_dev]; rw [coeff_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [coeff_C_mul, hNdev_coeff j hMne]
  have hN_from_S (j : Fin 5) : N_dev j = ∑ i : Fin 5, C (Cmat j i) * S_dev i := by
    simp only [S_dev, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum : ∑ k : Fin 5, ∑ i : Fin 5, C (Cmat j i) * (C (Bmat i k) * N_dev k) =
        ∑ k : Fin 5, C ((Cmat * Bmat) j k) * N_dev k := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, mul_assoc]
    rw [hsum, hCmat_Bmat, Finset.sum_eq_single j]
    · simp []
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hkill_block (r s : ℕ)
      (hQ0 : ∀ (i : Fin 5) (M₁ M₂ : Cube.InitialVertex 4),
        M₁ ≠ M₂ → weight M₁.val = r → weight M₂.val = s →
        (Q_dev i).coeff (Finsupp.single M₁ 1 + Finsupp.single M₂ 1) = 0) :
      ∀ (u v : Vertex 4), weight u = r → weight v = s → nC u v = 0 := by
    intro u v hu hv
    by_cases huv : u = v
    · subst huv; exact hnC_self u
    · by_cases hlt : r < 4 ∧ s < 4
      · have hu_ne : u ≠ top4V := fun h ↦ by rw [h, weight_top4V] at hu; omega
        have hv_ne : v ≠ top4V := fun h ↦ by rw [h, weight_top4V] at hv; omega
        set M₁ : Cube.InitialVertex 4 := ⟨Fin.insertNth 0 false u, lower4_of_ne_top 0 hu_ne⟩
        set M₂ : Cube.InitialVertex 4 := ⟨Fin.insertNth 0 false v, lower4_of_ne_top 0 hv_ne⟩
        have hMne : M₁ ≠ M₂ := fun h ↦ huv (by
          have := congrArg (fun M : Cube.InitialVertex 4 ↦ Fin.removeNth 0 M.val) h
          simpa [M₁, M₂] using this)
        have hw1 : weight M₁.val = r := by rw [show M₁.val = Fin.insertNth 0 false u from rfl, weight_insertNth_false, hu]
        have hw2 : weight M₂.val = s := by rw [show M₂.val = Fin.insertNth 0 false v from rfl, weight_insertNth_false, hv]
        have hN0 : (N_dev 0).coeff (Finsupp.single M₁ 1 + Finsupp.single M₂ 1) = 0 := by
          rw [hN_from_S 0, coeff_sum]
          apply Finset.sum_eq_zero; intro i _
          rw [coeff_C_mul, hS_eq' i, coeff_C_mul, hQ0 i M₁ M₂ hMne hw1 hw2, mul_zero, mul_zero]
        rw [hNdev_coeff 0 hMne] at hN0
        have h0f : M₁.val 0 = false ∧ M₂.val 0 = false := by simp [M₁, M₂]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h0f h] at hN0
        have hr1 : (Fin.removeNth 0 M₁.val : Vertex 4) = u := by simp [M₁]
        have hr2 : (Fin.removeNth 0 M₂.val : Vertex 4) = v := by simp [M₂]
        rw [hr1, hr2] at hN0
        exact toE_injective (by simpa using hN0)
      · have htop : u = top4V ∨ v = top4V := by
          have := Cube.CountingCompletion.weight_le u
          have := Cube.CountingCompletion.weight_le v
          by_cases hr4 : r = 4
          · left; exact (weightFin5_eq_four_iff u).mp (Fin.ext (show weight u = 4 by omega))
          · right; exact (weightFin5_eq_four_iff v).mp (Fin.ext (show weight v = 4 by omega))
        rcases htop with rfl | rfl
        · exact hnC_top v
        · rw [hnC_symm]; exact hnC_top u
  have hU_coeff (i : Fin 5) {u : Vertex 4} (hu1 : u ≠ bot4V) (hu2 : u ≠ top4V)
      (M : Cube.InitialVertex 4) :
      (UForm (gE P a b c d) i u).coeff (Finsupp.single M 1) ≠ 0 →
        (weight u = 1 ∧ weight M.val = 2 ∧ M.val i = true) ∨
        (weight u = 2 ∧ weight M.val = 3 ∧ M.val i = true) ∨
        (weight u = 3 ∧ weight M.val = 1) := by
    intro hne
    have hle := Cube.CountingCompletion.weight_le u
    have hne0 : weight u ≠ 0 := fun h ↦ hu1 ((weightFin5_eq_zero_iff u).mp (Fin.ext h))
    have hne4 : weight u ≠ 4 := fun h ↦ hu2 ((Cube.CountingCompletion.weight_eq_dimension u).mp h)
    have hge1 : 1 ≤ weight u := by omega
    have hle3 : weight u ≤ 3 := by omega
    interval_cases hwu : weight u
    · have hlt := weight_insertNth_true_le_three (by omega : weight u ≤ 2) i
      unfold UForm at hne
      simp only [hlt, dite_true, coeff_X] at hne
      have hMeq : (⟨Fin.insertNth i true u, hlt⟩ : Cube.InitialVertex 4) = M := by
        by_contra hneM
        have hneS : Finsupp.single (⟨Fin.insertNth i true u, hlt⟩ : Cube.InitialVertex 4) (1 : ℕ) ≠
            Finsupp.single M 1 := fun h ↦ by
          have := congrArg (fun f : Cube.InitialVertex 4 →₀ ℕ ↦ f M) h
          rw [Finsupp.single_eq_of_ne (Ne.symm hneM), Finsupp.single_eq_same] at this
          exact zero_ne_one this
        simp [hneS] at hne
      subst hMeq
      left; exact ⟨rfl, by rw [weight_insertNth_true, hwu], by simp⟩
    · have hlt := weight_insertNth_true_le_three (by omega : weight u ≤ 2) i
      unfold UForm at hne
      simp only [hlt, dite_true, coeff_X] at hne
      have hMeq : (⟨Fin.insertNth i true u, hlt⟩ : Cube.InitialVertex 4) = M := by
        by_contra hneM
        have hneS : Finsupp.single (⟨Fin.insertNth i true u, hlt⟩ : Cube.InitialVertex 4) (1 : ℕ) ≠
            Finsupp.single M 1 := fun h ↦ by
          have := congrArg (fun f : Cube.InitialVertex 4 →₀ ℕ ↦ f M) h
          rw [Finsupp.single_eq_of_ne (Ne.symm hneM), Finsupp.single_eq_same] at this
          exact zero_ne_one this
        simp [hneS] at hne
      subst hMeq
      right; left; exact ⟨rfl, by rw [weight_insertNth_true, hwu], by simp⟩
    · have hnotlt : ¬ weight (Fin.insertNth i true u : Vertex 5) < 4 := by
        rw [weight_insertNth_true]; omega
      unfold UForm at hne
      simp only [hnotlt, dite_false, hu2, ite_false, coeff_ZForm] at hne
      set j := missCoord (Fin.insertNth i true u)
      by_cases hMj : M.val j = false
      · simp only [hMj, ite_true] at hne
        have hgne : gE P a b c d (Fin.removeNth j M.val) ≠ 0 := fun h ↦ hne (by simp [h])
        have hrw : weight (Fin.removeNth j M.val : Vertex 4) = 1 := by
          have hrle := Cube.CountingCompletion.weight_le (Fin.removeNth j M.val)
          have hrne4 : weight (Fin.removeNth j M.val : Vertex 4) ≠ 4 := fun h4 ↦
            removeNth_ne_top M j hMj ((Cube.CountingCompletion.weight_eq_dimension _).mp h4)
          have hrle3 : weight (Fin.removeNth j M.val : Vertex 4) ≤ 3 := by omega
          interval_cases hrw' : weight (Fin.removeNth j M.val : Vertex 4)
          · exfalso; apply hgne; rw [(weightFin5_eq_zero_iff _).mp (Fin.ext hrw'), gE_bot h1]
          · rfl
          · exfalso; exact hgne (hg2_0 _ hrw')
          · exfalso; apply hgne; rw [← lagW3_lagW3Idx _ hrw']; exact hg3_0 _
        right; right; refine ⟨rfl, ?_⟩
        have hins : (Fin.insertNth j false (Fin.removeNth j M.val) : Vertex 5) = M.val := by
          rw [← hMj, Fin.insertNth_self_removeNth]
        have hwi := weight_insertNth_false j (Fin.removeNth j M.val)
        rw [hins, hrw] at hwi; exact hwi
      · simp [hMj] at hne
  have hU_lin (i : Fin 5) (u : Vertex 4) : IsLinearDevForm (UForm (gE P a b c d) i u) := by
    unfold UForm
    split_ifs with h1' h2'
    · refine ⟨fun M ↦ if M = ⟨Fin.insertNth i true u, h1'⟩ then 1 else 0, ?_⟩
      rw [Finset.sum_eq_single ⟨Fin.insertNth i true u, h1'⟩]
      · simp
      · intro M _ hM; simp [hM]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · exact ⟨0, by simp⟩
    · set j := missCoord (Fin.insertNth i true u)
      refine ⟨fun M ↦ if M.val j = false then -gE P a b c d (Fin.removeNth j M.val) else 0, ?_⟩
      rw [ZForm, ← Finset.sum_neg_distrib]
      have hrhs : ∑ M : Cube.InitialVertex 4,
          C (if M.val j = false then -gE P a b c d (Fin.removeNth j M.val) else 0) * X M =
          ∑ M ∈ Finset.univ.filter (fun M : Cube.InitialVertex 4 ↦ M.val j = false),
            -(C (gE P a b c d (Fin.removeNth j M.val)) * X M) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun M _ ↦ ?_
        split_ifs
        · rw [map_neg]; ring
        · simp
      rw [hrhs]
      refine Finset.sum_bij
        (fun v _ ↦ ⟨Fin.insertNth j false v.val, lower4_of_ne_top j v.property⟩)
        (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
        (fun v₁ _ v₂ _ heq ↦ Subtype.ext (by
          simpa using congrArg (fun M : Cube.InitialVertex 4 ↦ Fin.removeNth j M.val) heq))
        (fun M hM ↦ by
          have hMj := (Finset.mem_filter.mp hM).2
          refine ⟨⟨Fin.removeNth j M.val, removeNth_ne_top M j hMj⟩, Finset.mem_univ _, Subtype.ext ?_⟩
          show (Fin.insertNth j false (Fin.removeNth j M.val) : Vertex 5) = M.val
          rw [← hMj, Fin.insertNth_self_removeNth])
        (fun v _ ↦ by simp)
  have hQ_coeff_zero_of (i : Fin 5) {M₁ M₂ : Cube.InitialVertex 4} (hMne : M₁ ≠ M₂)
      (hkill : ∀ u v : Vertex 4, u ≠ bot4V → u ≠ top4V → v ≠ bot4V → v ≠ top4V →
        nC u v ≠ 0 →
        ¬ ((UForm (gE P a b c d) i u).coeff (Finsupp.single M₁ 1) ≠ 0 ∧
           (UForm (gE P a b c d) i v).coeff (Finsupp.single M₂ 1) ≠ 0) ∧
        ¬ ((UForm (gE P a b c d) i u).coeff (Finsupp.single M₂ 1) ≠ 0 ∧
           (UForm (gE P a b c d) i v).coeff (Finsupp.single M₁ 1) ≠ 0)) :
      (Q_dev i).coeff (Finsupp.single M₁ 1 + Finsupp.single M₂ 1) = 0 := by
    dsimp only [Q_dev]
    conv_lhs => rw [hN_eq_sum]
    simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_X, fD, RingHom.comp_apply, coeff_sum]
    apply Finset.sum_eq_zero; intro u hu
    apply Finset.sum_eq_zero; intro v hv
    have hu' := (Finset.mem_filter.mp hu).2
    have hv' := (Finset.mem_filter.mp hv).2
    rw [mul_assoc, coeff_C_mul, (hU_lin i u).coeff_mul_single_add (hU_lin i v) hMne]
    by_cases hnuv : nC u v = 0
    · simp [hnuv]
    · obtain ⟨hk1, hk2⟩ := hkill u v hu'.1 hu'.2 hv'.1 hv'.2.1 hnuv
      have h1' : (UForm (gE P a b c d) i u).coeff (Finsupp.single M₁ 1) *
          (UForm (gE P a b c d) i v).coeff (Finsupp.single M₂ 1) = 0 := by
        by_contra h; exact hk1 ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
      have h2' : (UForm (gE P a b c d) i u).coeff (Finsupp.single M₂ 1) *
          (UForm (gE P a b c d) i v).coeff (Finsupp.single M₁ 1) = 0 := by
        by_contra h; exact hk2 ⟨left_ne_zero_of_mul h, right_ne_zero_of_mul h⟩
      rw [h1', h2', add_zero, mul_zero]
  -- Block 1: `N_33 = 0`
  have hN33 : ∀ u v : Vertex 4, weight u = 3 → weight v = 3 → nC u v = 0 := by
    intro u v hu hv
    by_cases huv : u = v
    · subst huv; exact hnC_self u
    · set a' := lagW3Idx u
      set b' := lagW3Idx v
      have hab : a' ≠ b' := fun h ↦ huv (by
        have h' : lagW3Idx u = lagW3Idx v := h
        rw [← lagW3_lagW3Idx u hu, ← lagW3_lagW3Idx v hv, h'])
      rw [← lagW3_lagW3Idx u hu, ← lagW3_lagW3Idx v hv]
      set M₁ : Cube.InitialVertex 4 := ⟨Fin.insertNth 0 false (lagW3 a'), lower4_of_ne_top 0 (lagW3_ne_top4V a')⟩
      set M₂ : Cube.InitialVertex 4 := ⟨Fin.insertNth 0 false (lagW3 b'), lower4_of_ne_top 0 (lagW3_ne_top4V b')⟩
      have hMne : M₁ ≠ M₂ := fun h ↦ hab (by
        have := congrArg (fun M : Cube.InitialVertex 4 ↦ lagW3Idx (Fin.removeNth 0 M.val)) h
        simpa [M₁, M₂, lagW3Idx_lagW3] using this)
      set i : Fin 5 := b'.succ
      have hi0 : i ≠ 0 := Fin.succ_ne_zero b'
      have hM2i : M₂.val i = false := by
        have : ∀ x : Fin 4, (Fin.insertNth 0 false (lagW3 x) : Vertex 5) x.succ = false := by decide
        exact this b'
      have hM2_w : weight M₂.val = 3 := by
        rw [show M₂.val = Fin.insertNth 0 false (lagW3 b') from rfl, weight_insertNth_false, weight_lagW3]
      have hQ0 : (Q_dev i).coeff (Finsupp.single M₁ 1 + Finsupp.single M₂ 1) = 0 := by
        apply hQ_coeff_zero_of i hMne
        intro u' v' hu1 hu2 hv1 hv2 _
        constructor
        · rintro ⟨_, h2⟩
          rcases hU_coeff i hv1 hv2 M₂ h2 with ⟨_, hw2, _⟩ | ⟨_, _, hT⟩ | ⟨_, hw1⟩
          · omega
          · rw [hM2i] at hT; exact Bool.noConfusion hT
          · omega
        · rintro ⟨h1', _⟩
          rcases hU_coeff i hu1 hu2 M₂ h1' with ⟨_, hw2, _⟩ | ⟨_, _, hT⟩ | ⟨_, hw1⟩
          · omega
          · rw [hM2i] at hT; exact Bool.noConfusion hT
          · omega
      have hS0 : (S_dev i).coeff (Finsupp.single M₁ 1 + Finsupp.single M₂ 1) = 0 := by
        rw [hS_eq' i, coeff_C_mul, hQ0, mul_zero]
      rw [hSdev_coeff i hMne, Finset.sum_eq_single 0] at hS0
      · have h0f : M₁.val 0 = false ∧ M₂.val 0 = false := by simp [M₁, M₂]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd h0f h] at hS0
        have hr1 : (Fin.removeNth 0 M₁.val : Vertex 4) = lagW3 a' := by simp [M₁]
        have hr2 : (Fin.removeNth 0 M₂.val : Vertex 4) = lagW3 b' := by simp [M₂]
        rw [hr1, hr2] at hS0
        exact toE_injective (by simpa using (mul_eq_zero.mp hS0).resolve_left (hBmat_ne hi0))
      · intro j _ hj0
        have hnot : ¬ (M₁.val j = false ∧ M₂.val j = false) := by
          have : ∀ x y : Fin 4, x ≠ y → ∀ j' : Fin 5, j' ≠ 0 →
              ¬ ((Fin.insertNth 0 false (lagW3 x) : Vertex 5) j' = false ∧
                 (Fin.insertNth 0 false (lagW3 y) : Vertex 5) j' = false) := by decide
          exact this a' b' hab j hj0
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ 0) h
  -- Block 2: `N_11 = 0`
  have hN11 : ∀ u v : Vertex 4, weight u = 1 → weight v = 1 → nC u v = 0 := by
    apply hkill_block 1 1
    intro i M₁ M₂ hMne hw1 hw2
    apply hQ_coeff_zero_of i hMne
    intro u v hu1 hu2 hv1 hv2 hnuv
    constructor
    · rintro ⟨h1', h2'⟩
      rcases hU_coeff i hu1 hu2 M₁ h1' with ⟨_, hw, _⟩ | ⟨_, hw, _⟩ | ⟨hu3, _⟩
      · omega
      · omega
      · rcases hU_coeff i hv1 hv2 M₂ h2' with ⟨_, hw, _⟩ | ⟨_, hw, _⟩ | ⟨hv3, _⟩
        · omega
        · omega
        · exact hnuv (hN33 u v hu3 hv3)
    · rintro ⟨h1', h2'⟩
      rcases hU_coeff i hu1 hu2 M₂ h1' with ⟨_, hw, _⟩ | ⟨_, hw, _⟩ | ⟨hu3, _⟩
      · omega
      · omega
      · rcases hU_coeff i hv1 hv2 M₁ h2' with ⟨_, hw, _⟩ | ⟨_, hw, _⟩ | ⟨hv3, _⟩
        · omega
        · omega
        · exact hnuv (hN33 u v hu3 hv3)
  -- Block 3: `N_22 = 0`
  have hN22 : ∀ u v : Vertex 4, weight u = 2 → weight v = 2 → nC u v = 0 := by
    apply hkill_block 2 2
    intro i M₁ M₂ hMne hw1 hw2
    apply hQ_coeff_zero_of i hMne
    intro u v hu1 hu2 hv1 hv2 hnuv
    constructor
    · rintro ⟨h1', h2'⟩
      rcases hU_coeff i hu1 hu2 M₁ h1' with ⟨hu1', _, _⟩ | ⟨_, hw, _⟩ | ⟨_, hw⟩
      · rcases hU_coeff i hv1 hv2 M₂ h2' with ⟨hv1', _, _⟩ | ⟨_, hw, _⟩ | ⟨_, hw⟩
        · exact hnuv (hN11 u v hu1' hv1')
        · omega
        · omega
      · omega
      · omega
    · rintro ⟨h1', h2'⟩
      rcases hU_coeff i hu1 hu2 M₂ h1' with ⟨hu1', _, _⟩ | ⟨_, hw, _⟩ | ⟨_, hw⟩
      · rcases hU_coeff i hv1 hv2 M₁ h2' with ⟨hv1', _, _⟩ | ⟨_, hw, _⟩ | ⟨_, hw⟩
        · exact hnuv (hN11 u v hu1' hv1')
        · omega
        · omega
      · omega
      · omega
  -- Block 4: `N_23 = 0`
  have hN23 : ∀ u v : Vertex 4, weight u = 2 → weight v = 3 → nC u v = 0 := by
    intro u v hu hv
    have hu_ne : u ≠ top4V := fun h ↦ by rw [h, weight_top4V] at hu; omega
    have hv_ne : v ≠ top4V := fun h ↦ by rw [h, weight_top4V] at hv; omega
    set M₁ : Cube.InitialVertex 4 := ⟨Fin.insertNth 0 false u, lower4_of_ne_top 0 hu_ne⟩
    set M₂ : Cube.InitialVertex 4 := ⟨Fin.insertNth 0 false v, lower4_of_ne_top 0 hv_ne⟩
    have hw1 : weight M₁.val = 2 := by rw [show M₁.val = Fin.insertNth 0 false u from rfl, weight_insertNth_false, hu]
    have hw2 : weight M₂.val = 3 := by rw [show M₂.val = Fin.insertNth 0 false v from rfl, weight_insertNth_false, hv]
    have hMne : M₁ ≠ M₂ := fun h ↦ by
      have := congrArg (fun M : Cube.InitialVertex 4 ↦ weight M.val) h; omega
    set i : Fin 5 := (lagW3Idx v).succ
    have hi0 : i ≠ 0 := Fin.succ_ne_zero _
    have hM2i : M₂.val i = false := by
      have hv' := lagW3_lagW3Idx v hv
      have : ∀ x : Fin 4, (Fin.insertNth 0 false (lagW3 x) : Vertex 5) x.succ = false := by decide
      simpa [M₂, i, hv'] using this (lagW3Idx v)
    have hM2_only (j : Fin 5) (hj0 : j ≠ 0) (hji : j ≠ i) : M₂.val j = true := by
      have hv' := lagW3_lagW3Idx v hv
      have : ∀ (x : Fin 4) (j' : Fin 5), j' ≠ 0 → j' ≠ x.succ →
          (Fin.insertNth 0 false (lagW3 x) : Vertex 5) j' = true := by decide
      simpa [M₂, hv'] using this (lagW3Idx v) j hj0 hji
    have hQ0 : (Q_dev i).coeff (Finsupp.single M₁ 1 + Finsupp.single M₂ 1) = 0 := by
      apply hQ_coeff_zero_of i hMne
      intro u' v' hu1 hu2 hv1 hv2 _
      constructor
      · rintro ⟨_, h2'⟩
        rcases hU_coeff i hv1 hv2 M₂ h2' with ⟨_, hw, _⟩ | ⟨_, _, hT⟩ | ⟨_, hw⟩
        · omega
        · rw [hM2i] at hT; exact Bool.noConfusion hT
        · omega
      · rintro ⟨h1', _⟩
        rcases hU_coeff i hu1 hu2 M₂ h1' with ⟨_, hw, _⟩ | ⟨_, _, hT⟩ | ⟨_, hw⟩
        · omega
        · rw [hM2i] at hT; exact Bool.noConfusion hT
        · omega
    have hS0 : (S_dev i).coeff (Finsupp.single M₁ 1 + Finsupp.single M₂ 1) = 0 := by
      rw [hS_eq' i, coeff_C_mul, hQ0, mul_zero]
    rw [hSdev_coeff i hMne, Finset.sum_eq_single 0] at hS0
    · have h0f : M₁.val 0 = false ∧ M₂.val 0 = false := by simp [M₁, M₂]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h0f h] at hS0
      have hr1 : (Fin.removeNth 0 M₁.val : Vertex 4) = u := by simp [M₁]
      have hr2 : (Fin.removeNth 0 M₂.val : Vertex 4) = v := by simp [M₂]
      rw [hr1, hr2] at hS0
      exact toE_injective (by simpa using (mul_eq_zero.mp hS0).resolve_left (hBmat_ne hi0))
    · intro j _ hj0
      by_cases hji : j = i
      · subst hji; simp [Bmat, zeroDiagMat]
      · have hT := hM2_only j hj0 hji; simp [hT]
    · intro h; exact absurd (Finset.mem_univ 0) h
  -- Block 5: `N_13 = 0`
  have hN13 : ∀ u v : Vertex 4, weight u = 1 → weight v = 3 → nC u v = 0 := by
    apply hkill_block 1 3
    intro i M₁ M₂ hMne hw1 hw2
    apply hQ_coeff_zero_of i hMne
    intro u v hu1 hu2 hv1 hv2 hnuv
    constructor
    · rintro ⟨h1', h2'⟩
      rcases hU_coeff i hu1 hu2 M₁ h1' with ⟨_, hw, _⟩ | ⟨_, hw, _⟩ | ⟨hu3, _⟩
      · omega
      · omega
      · rcases hU_coeff i hv1 hv2 M₂ h2' with ⟨_, hw, _⟩ | ⟨hv2', _, _⟩ | ⟨_, hw⟩
        · omega
        · rw [hnC_symm] at hnuv; exact hnuv (hN23 v u hv2' hu3)
        · omega
    · rintro ⟨h1', h2'⟩
      rcases hU_coeff i hu1 hu2 M₂ h1' with ⟨_, hw, _⟩ | ⟨hu2', _, _⟩ | ⟨_, hw⟩
      · omega
      · rcases hU_coeff i hv1 hv2 M₁ h2' with ⟨_, hw, _⟩ | ⟨_, hw, _⟩ | ⟨hv3, _⟩
        · omega
        · omega
        · exact hnuv (hN23 u v hu2' hv3)
      · omega
  -- Block 6: `N_12 = 0`
  have hN12 : ∀ u v : Vertex 4, weight u = 1 → weight v = 2 → nC u v = 0 := by
    apply hkill_block 1 2
    intro i M₁ M₂ hMne hw1 hw2
    apply hQ_coeff_zero_of i hMne
    intro u v hu1 hu2 hv1 hv2 hnuv
    constructor
    · rintro ⟨h1', h2'⟩
      rcases hU_coeff i hu1 hu2 M₁ h1' with ⟨_, hw, _⟩ | ⟨_, hw, _⟩ | ⟨hu3, _⟩
      · omega
      · omega
      · rcases hU_coeff i hv1 hv2 M₂ h2' with ⟨hv1', _, _⟩ | ⟨_, hw, _⟩ | ⟨_, hw⟩
        · rw [hnC_symm] at hnuv; exact hnuv (hN13 v u hv1' hu3)
        · omega
        · omega
    · rintro ⟨h1', h2'⟩
      rcases hU_coeff i hu1 hu2 M₂ h1' with ⟨hu1', _, _⟩ | ⟨_, hw, _⟩ | ⟨_, hw⟩
      · rcases hU_coeff i hv1 hv2 M₁ h2' with ⟨_, hw, _⟩ | ⟨_, hw, _⟩ | ⟨hv3, _⟩
        · omega
        · omega
        · exact hnuv (hN13 u v hu1' hv3)
      · omega
      · omega
  rw [hN_eq_sum]
  apply Finset.sum_eq_zero; intro u hu
  apply Finset.sum_eq_zero; intro v hv
  have hu' := (Finset.mem_filter.mp hu).2
  have hv' := (Finset.mem_filter.mp hv).2
  have hwu : weight u = 1 ∨ weight u = 2 ∨ weight u = 3 := by
    have := Cube.CountingCompletion.weight_le u
    have h0 : weight u ≠ 0 := fun h ↦ hu'.1 ((weightFin5_eq_zero_iff u).mp (Fin.ext h))
    have h4 : weight u ≠ 4 := fun h ↦ hu'.2 ((Cube.CountingCompletion.weight_eq_dimension u).mp h)
    omega
  have hwv : weight v = 1 ∨ weight v = 2 ∨ weight v = 3 := by
    have := Cube.CountingCompletion.weight_le v
    have h0 : weight v ≠ 0 := fun h ↦ hv'.1 ((weightFin5_eq_zero_iff v).mp (Fin.ext h))
    have h4 : weight v ≠ 4 := fun h ↦ hv'.2.1 ((Cube.CountingCompletion.weight_eq_dimension v).mp h)
    omega
  have hn0 : nC u v = 0 := by
    rcases hwu with h1' | h1' | h1' <;> rcases hwv with h2' | h2' | h2'
    · exact hN11 u v h1' h2'
    · exact hN12 u v h1' h2'
    · exact hN13 u v h1' h2'
    · rw [hnC_symm]; exact hN12 v u h2' h1'
    · exact hN22 u v h1' h2'
    · exact hN23 u v h1' h2'
    · rw [hnC_symm]; exact hN13 v u h2' h1'
    · rw [hnC_symm]; exact hN23 v u h2' h1'
    · exact hN33 u v h1' h2'
  rw [hn0, map_zero, zero_mul, zero_mul]

/-- Helper: `A_poly P a b * D_poly b gK` is a multiaffine quadric whenever `hK P v * gK v = 0`. -/
private theorem zero_pivot_AD_quad {P : MvPolynomial (Vertex 4) K} {a b : K}
    {gK : Vertex 4 → K} (hhK_mul_gK : ∀ v, hK P v * gK v = 0) :
    IsQuadric (A_poly P a b * D_poly b gK) := by
  have hlin_deg (c₀ : K) (f : Vertex 4 → K) :
      (C c₀ + ∑ w : Vertex 4, C (f w) * X w : MvPolynomial (Vertex 4) K).totalDegree ≤ 1 := by
    refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
    exact totalDegree_sum_le _ _ 1 fun w _ ↦ (totalDegree_mul _ _).trans (by simp [totalDegree_X])
  have hlin_degOf (c₀ : K) (f : Vertex 4 → K) (v : Vertex 4) :
      (C c₀ + ∑ w : Vertex 4, C (f w) * X w : MvPolynomial (Vertex 4) K).degreeOf v ≤ 1 := by
    refine (degreeOf_add_le v _ _).trans (max_le (by simp) ?_)
    have hle : ∀ s : Finset (Vertex 4),
        (∑ w ∈ s, (C (f w) * X w : MvPolynomial (Vertex 4) K)).degreeOf v ≤ 1 := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert w s hw ih =>
        rw [Finset.sum_insert hw]
        refine (degreeOf_add_le v _ _).trans (max_le ?_ ih)
        refine (degreeOf_mul_le v _ _).trans ?_
        simp only [degreeOf_C, zero_add, degreeOf_X]; split_ifs <;> omega
    exact hle Finset.univ
  have hlin_degOf0 (c₀ : K) (f : Vertex 4 → K) (v : Vertex 4) (hfv : f v = 0) :
      (C c₀ + ∑ w : Vertex 4, C (f w) * X w : MvPolynomial (Vertex 4) K).degreeOf v = 0 := by
    refine Nat.eq_zero_of_le_zero ((degreeOf_add_le v _ _).trans (max_le (by simp) ?_))
    refine le_of_eq (degreeOf_sum_eq_zero _ _ v fun w _ ↦ ?_)
    by_cases hwv : w = v
    · subst hwv; simp [hfv]
    · exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le v _ _).trans
        (by simp [degreeOf_X, Ne.symm hwv]))
  refine ⟨fun v ↦ ?_, (totalDegree_mul _ _).trans
    (Nat.add_le_add (hlin_deg (b / a) (hK P)) (hlin_deg b gK))⟩
  refine (degreeOf_mul_le v _ _).trans ?_
  rcases mul_eq_zero.mp (hhK_mul_gK v) with hh0 | hg0
  · rw [A_poly, hlin_degOf0 (b / a) (hK P) v hh0, zero_add]; exact hlin_degOf b gK v
  · rw [D_poly, hlin_degOf0 b gK v hg0, add_zero]; exact hlin_degOf (b / a) (hK P) v

/-- Helper: Multiaffine quadraticity of `A_poly * D_poly` and middle-sum decomposition of `N_poly`. -/
private theorem zero_pivot_N_poly_props {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) {a b c d : K} (h1 : IsOneStepLayerForm P a b c d)
    {gK : Vertex 4 → K} (hgK : ∀ v, gE P a b c d v = toE (gK v))
    (hhK_mul_gK : ∀ v, hK P v * gK v = 0) :
    let N_poly := P - A_poly P a b * D_poly b gK
    IsQuadric N_poly ∧
    (∀ v, pderiv v N_poly = pderiv v P - C (hK P v) * D_poly b gK - C (gK v) * A_poly P a b) ∧
    (∀ v, quadCoeff N_poly bot4V v = 0) ∧
    (∀ v, quadCoeff N_poly top4V v = 0) ∧
    (N_poly =
      ∑ u ∈ Finset.univ.filter (fun u : Vertex 4 ↦ u ≠ bot4V ∧ u ≠ top4V),
        ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦
            v ≠ bot4V ∧ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
          C (quadCoeff N_poly u v) * X u * X v) ∧
    (Q_poly P = Ahat_poly P * G_poly gK + N_poly) := by
  intro N_poly
  obtain ⟨hX0_c, hlin_c, _, _, _⟩ := constGrad_coeffs hQ h1 hgK
  have hgT : gK top4V = 1 := toE_injective (by rw [← hgK, gE_top h1, map_one])
  have hgB : gK bot4V = 0 := toE_injective (by rw [← hgK, gE_bot h1, map_zero])
  have hconst_P : constCoeff P = (b / a) * b := by
    have h0 := eval_layerPoly P 0
    rw [h1.2] at h0
    simp only [map_mul, map_add, eval_C, eval_X, Pi.zero_apply, mul_zero, zero_add, add_zero] at h0
    have hP0 : eval (fun _ : Vertex 4 ↦ (0 : K)) P = P.coeff 0 := by
      change eval (0 : Vertex 4 → K) P = constantCoeff P
      exact DFunLike.congr_fun (eval_zero (σ := Vertex 4) (R := K)) P
    rw [hP0] at h0
    dsimp only [constCoeff]
    rw [div_eq_mul_inv]
    linear_combination -h0
  have hAD_quad : IsQuadric (A_poly P a b * D_poly b gK) := zero_pivot_AD_quad hhK_mul_gK
  have hN_quad : IsQuadric N_poly := by
    rw [show N_poly = P + -(A_poly P a b * D_poly b gK) from sub_eq_add_neg _ _]
    exact ⟨fun v ↦ (degreeOf_add_le v _ _).trans
        (max_le (hQ.1 v) (by simpa [degreeOf_neg] using hAD_quad.1 v)),
      (totalDegree_add _ _).trans (max_le hQ.2 (by simpa [totalDegree_neg] using hAD_quad.2))⟩
  have hN_const : constCoeff N_poly = 0 := by
    dsimp only [constCoeff, N_poly]
    rw [MvPolynomial.coeff_sub, show P.coeff 0 = constCoeff P from rfl, hconst_P]
    have h0 : (A_poly P a b * D_poly b gK).coeff 0 = (b / a) * b := by
      have hev := DFunLike.congr_fun (eval_zero (σ := Vertex 4) (R := K)) (A_poly P a b * D_poly b gK)
      change eval 0 (A_poly P a b * D_poly b gK) = (A_poly P a b * D_poly b gK).coeff 0 at hev
      rw [← hev, eval_mul]; simp [A_poly, D_poly]
    rw [h0, sub_self]
  have hN_pderiv (v : Vertex 4) :
      pderiv v N_poly = pderiv v P - C (hK P v) * D_poly b gK - C (gK v) * A_poly P a b := by
    dsimp only [N_poly]
    rw [map_sub, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have hpA : pderiv v (A_poly P a b) = C (hK P v) := by
      simp only [A_poly, map_add, pderiv_C, zero_add, map_sum, pderiv_C_mul, pderiv_X,
        Pi.single_apply]
      rw [Finset.sum_eq_single v]
      · simp
      · intro w _ hwv; simp [hwv]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    have hpD : pderiv v (D_poly b gK) = C (gK v) := by
      simp only [D_poly, map_add, pderiv_C, zero_add, map_sum, pderiv_C_mul, pderiv_X,
        Pi.single_apply]
      rw [Finset.sum_eq_single v]
      · simp
      · intro w _ hwv; simp [hwv]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    rw [hpA, hpD]; ring
  have hN_lin (v : Vertex 4) : linCoeff N_poly v = 0 := by
    have h := congrArg (MvPolynomial.eval 0) (hN_pderiv v)
    simp only [map_sub, map_mul, eval_C] at h
    have hN0 : MvPolynomial.eval 0 (pderiv v N_poly) = linCoeff N_poly v := by
      rw [pderiv_eq_of_isQuadric hN_quad v]; simp
    have hP0 : MvPolynomial.eval 0 (pderiv v P) = linCoeff P v := by
      rw [pderiv_eq_of_isQuadric hQ v]; simp
    have hA0 : MvPolynomial.eval 0 (A_poly P a b) = b / a := by simp [A_poly]
    have hD0 : MvPolynomial.eval 0 (D_poly b gK) = b := by simp [D_poly]
    rw [hN0, hP0, hA0, hD0, hlin_c v] at h
    linear_combination h
  have hnC_top (v : Vertex 4) : quadCoeff N_poly top4V v = 0 := by
    have h : pderiv top4V N_poly = 0 := by
      rw [hN_pderiv, pderiv_top_eq_A_poly hQ h1, hK_top, map_zero, zero_mul, sub_zero, hgT, map_one, one_mul, sub_self]
    have h2 := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff (Finsupp.single v 1)) h
    rw [pderiv_eq_of_isQuadric hN_quad top4V, mvCoeff_zero, mvCoeff_add, coeff_C,
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Finsupp.single_ne_zero.mpr one_ne_zero).symm,
      zero_add, coeff_sum, Finset.sum_eq_single v] at h2
    · simpa using h2
    · intro w _ hwv
      rw [coeff_C_mul, coeff_X]
      have hne : Finsupp.single w (1 : ℕ) ≠ Finsupp.single v 1 := fun he ↦ by
        have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f v) he
        rw [Finsupp.single_eq_of_ne (Ne.symm hwv), Finsupp.single_eq_same] at this
        exact zero_ne_one this
      simp [hne]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  have hnC_bot (v : Vertex 4) : quadCoeff N_poly bot4V v = 0 := by
    have h : pderiv bot4V N_poly = 0 := by
      rw [hN_pderiv, hK_bot hQ h1, map_one, one_mul, hgB, map_zero, zero_mul, sub_zero]
      rw [pderiv_eq_of_isQuadric hQ bot4V, hlin_c bot4V, hK_bot hQ h1, hgB, mul_zero, zero_add,
        mul_one, D_poly]
      simp_rw [hX0_c]; ring
    have h2 := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff (Finsupp.single v 1)) h
    rw [pderiv_eq_of_isQuadric hN_quad bot4V, mvCoeff_zero, mvCoeff_add, coeff_C,
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Finsupp.single_ne_zero.mpr one_ne_zero).symm,
      zero_add, coeff_sum, Finset.sum_eq_single v] at h2
    · simpa using h2
    · intro w _ hwv
      rw [coeff_C_mul, coeff_X]
      have hne : Finsupp.single w (1 : ℕ) ≠ Finsupp.single v 1 := fun he ↦ by
        have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f v) he
        rw [Finsupp.single_eq_of_ne (Ne.symm hwv), Finsupp.single_eq_same] at this
        exact zero_ne_one this
      simp [hne]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  have hN_eq_sum : N_poly =
      ∑ u ∈ Finset.univ.filter (fun u : Vertex 4 ↦ u ≠ bot4V ∧ u ≠ top4V),
        ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦
            v ≠ bot4V ∧ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
          C (quadCoeff N_poly u v) * X u * X v := by
    have hT := eval₂_add_of_isQuadric C hN_quad 0 X
    have h0X : (0 : Vertex 4 → MvPolynomial (Vertex 4) K) + X = X := zero_add X
    rw [h0X, eval₂_eta] at hT
    have h0N : eval₂ C (0 : Vertex 4 → MvPolynomial (Vertex 4) K) N_poly = 0 := by
      have : eval₂ C (0 : Vertex 4 → MvPolynomial (Vertex 4) K) N_poly = C (constCoeff N_poly) := by
        have h := hom_eval₂ N_poly (RingHom.id K) (C : K →+* MvPolynomial (Vertex 4) K) (0 : Vertex 4 → K)
        have h' : (C : K →+* MvPolynomial (Vertex 4) K).comp (RingHom.id K) = C := by ext; simp
        have h0' : (fun x : Vertex 4 ↦ (C : K →+* MvPolynomial (Vertex 4) K) ((0 : Vertex 4 → K) x)) = 0 := by
          funext; simp
        rw [h', h0'] at h
        rw [← h, eval₂_id]
        exact congrArg C (DFunLike.congr_fun (eval_zero (σ := Vertex 4) (R := K)) N_poly)
      rw [this, hN_const, map_zero]
    have hpN0 (v : Vertex 4) : eval₂ C (0 : Vertex 4 → MvPolynomial (Vertex 4) K) (pderiv v N_poly) = 0 := by
      rw [pderiv_eq_of_isQuadric hN_quad v, hN_lin v]; simp
    rw [h0N, zero_add] at hT
    simp only [hpN0, zero_mul, Finset.sum_const_zero, zero_add] at hT
    conv_lhs => rw [hT]
    simp_rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : u ≠ bot4V ∧ u ≠ top4V
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hlt : Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v
      · by_cases hv : v ≠ bot4V ∧ v ≠ top4V
        · simp [hv, hlt]
        · push Not at hv
          have hn0 : quadCoeff N_poly u v = 0 := by
            by_cases hvb : v = bot4V
            · subst hvb; rw [quadCoeff_symm]; exact hnC_bot u
            · rw [hv hvb, quadCoeff_symm]; exact hnC_top u
          simp [hlt, hn0]
      · simp [hlt]
    · simp only [hu, ite_false]
      apply Finset.sum_eq_zero; intro v _
      by_cases hlt : Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v
      · push Not at hu
        have hn0 : quadCoeff N_poly u v = 0 := by
          by_cases hub : u = bot4V
          · subst hub; exact hnC_bot v
          · rw [hu hub]; exact hnC_top v
        simp [hlt, hn0]
      · simp [hlt]
  have hQ_decomp : Q_poly P = Ahat_poly P * G_poly gK + N_poly := by
    have hq_rel (u v : Vertex 4) :
        quadCoeff P u v = hK P u * gK v + hK P v * gK u + quadCoeff N_poly u v := by
      by_cases huv : u = v
      · subst huv; simp [quadCoeff_self, hhK_mul_gK u]
      · have hc' := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff (Finsupp.single v 1)) (hN_pderiv u)
        rw [pderiv_eq_of_isQuadric hN_quad u, pderiv_eq_of_isQuadric hQ u, A_poly, D_poly] at hc'
        have hlin_c' (f : Vertex 4 → K) (c₀ : K) :
            (C c₀ + ∑ w : Vertex 4, C (f w) * X w : MvPolynomial (Vertex 4) K).coeff (Finsupp.single v 1) =
              f v := by
          rw [mvCoeff_add, coeff_C,
            ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Finsupp.single_ne_zero.mpr one_ne_zero).symm,
            zero_add, coeff_sum, Finset.sum_eq_single v]
          · simp
          · intro w _ hwv
            rw [coeff_C_mul, coeff_X]
            have hne : Finsupp.single w (1 : ℕ) ≠ Finsupp.single v 1 := fun he ↦ by
              have := congrArg (fun m : Vertex 4 →₀ ℕ ↦ m v) he
              rw [Finsupp.single_eq_of_ne (Ne.symm hwv), Finsupp.single_eq_same] at this
              exact zero_ne_one this
            simp [hne]
          · intro hv; exact absurd (Finset.mem_univ v) hv
        rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sub, coeff_C_mul, coeff_C_mul,
          hlin_c', hlin_c', hlin_c', hlin_c'] at hc'
        linear_combination -hc'
    have hAG : Ahat_poly P * G_poly gK =
        ∑ u ∈ Finset.univ.filter (· ≠ top4V),
          ∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
            C (hK P u * gK v + hK P v * gK u) * X u * X v := by
      simp only [Ahat_poly, G_poly]
      have hA' : ∑ u : Vertex 4, C (hK P u) * X u =
          ∑ u ∈ Finset.univ.filter (· ≠ top4V), C (hK P u) * X u := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V), hK_top, map_zero, zero_mul, zero_add]
        refine Finset.sum_congr (by ext u; simp) fun _ _ ↦ rfl
      rw [hA', Finset.sum_mul]
      have hprod : ∑ u ∈ Finset.univ.filter (· ≠ top4V),
            (C (hK P u) * X u) * ∑ v ∈ Finset.univ.filter (· ≠ top4V), C (gK v) * X v =
          ∑ u ∈ Finset.univ.filter (· ≠ top4V),
            ∑ v ∈ Finset.univ.filter (· ≠ top4V), C (hK P u * gK v) * (X u * X v) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ by rw [map_mul]; ring
      rw [hprod]
      have hsplit (u : Vertex 4) (hu : u ≠ top4V) :
          Finset.univ.filter (· ≠ top4V) =
          insert u (Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v) ∪
            Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) u)) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union]
        constructor
        · intro hv
          by_cases hvu : v = u
          · left; exact hvu
          · right
            rcases lt_or_gt_of_ne (fun h ↦ hvu ((Fintype.equivFin (Vertex 4)).injective h)) with h | h
            · right; exact ⟨hv, h⟩
            · left; exact ⟨hv, h⟩
        · rintro (rfl | ⟨hv, _⟩ | ⟨hv, _⟩) <;> assumption
      have h2 : ∑ u ∈ Finset.univ.filter (· ≠ top4V),
            ∑ v ∈ Finset.univ.filter (· ≠ top4V), C (hK P u * gK v) * (X u * X v) =
          (∑ u ∈ Finset.univ.filter (· ≠ top4V),
            ∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
              C (hK P u * gK v) * (X u * X v)) +
          (∑ u ∈ Finset.univ.filter (· ≠ top4V),
            ∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) u),
              C (hK P u * gK v) * (X u * X v)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        conv_lhs => rw [hsplit u (Finset.mem_filter.mp hu).2]
        rw [Finset.sum_insert (by simp), hhK_mul_gK u, map_zero, zero_mul, zero_add,
          Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1' h2' ↦ lt_asymm h1'.2 h2'.2)]
      rw [h2]
      have hswap : ∑ u ∈ Finset.univ.filter (· ≠ top4V),
            ∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) u),
              C (hK P u * gK v) * (X u * X v) =
          ∑ u ∈ Finset.univ.filter (· ≠ top4V),
            ∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
              C (hK P v * gK u) * (X u * X v) := by
        have hrew (p : Vertex 4 → Vertex 4 → Prop) [∀ u v, Decidable (p u v)]
            (F : Vertex 4 → Vertex 4 → MvPolynomial (Vertex 4) K) :
            ∑ u ∈ Finset.univ.filter (· ≠ top4V),
              ∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ top4V ∧ p u v), F u v =
            ∑ u ∈ Finset.univ.filter (· ≠ top4V),
              ∑ v ∈ Finset.univ.filter (· ≠ top4V), if p u v then F u v else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          rw [← Finset.sum_filter, Finset.filter_filter]
        rw [hrew, hrew, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
        split_ifs <;> first | rfl | ring
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ by rw [map_add]; ring
    rw [hAG, hN_eq_sum, Q_poly]
    have hN' : ∑ u ∈ Finset.univ.filter (fun u : Vertex 4 ↦ u ≠ bot4V ∧ u ≠ top4V),
          ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦
            v ≠ bot4V ∧ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
            C (quadCoeff N_poly u v) * X u * X v =
        ∑ u ∈ Finset.univ.filter (· ≠ top4V),
          ∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
            C (quadCoeff N_poly u v) * X u * X v := by
      simp_rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hut : u ≠ top4V
      · by_cases hub : u = bot4V
        · subst hub
          rw [ite_eq_right_iff.mpr fun h ↦ absurd rfl h.1, ite_eq_left_iff.mpr fun h ↦ absurd hut h]
          symm; apply Finset.sum_eq_zero; intro v _; simp [hnC_bot v]
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hub, hut⟩ h, ite_eq_left_iff.mpr fun h ↦ absurd hut h]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases hvb : v = bot4V
          · subst hvb; rw [quadCoeff_symm, hnC_bot u]; simp
          · simp [hvb]
      · simp [hut]
    rw [hN', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ by rw [hq_rel u v, map_add]; ring
  exact ⟨hN_quad, hN_pderiv, hnC_bot, hnC_top, hN_eq_sum, hQ_decomp⟩

/-- Helper (§3): Compute `PowerSeries.coeff 2 (upperASeries i) = -C (UE⁻¹) * S_i` and deduce
`S_i * Q_j = S_j * Q_i` from `zero_pivot_cross`. -/
private theorem zero_pivot_coeff2_cross [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P)) {a b c d : K}
    (h1 : IsOneStepLayerForm P a b c d) (hL0 : ∀ i : Fin 5, LOneStep P a b c d i = 0)
    {gK : Vertex 4 → K} (hgK : ∀ v, gE P a b c d v = toE (gK v))
    (hN_quad : IsQuadric (P - A_poly P a b * D_poly b gK))
    (hN_pderiv : ∀ v, pderiv v (P - A_poly P a b * D_poly b gK) =
      pderiv v P - C (hK P v) * D_poly b gK - C (gK v) * A_poly P a b)
    (hnC_bot : ∀ v, quadCoeff (P - A_poly P a b * D_poly b gK) bot4V v = 0)
    (hnC_top : ∀ v, quadCoeff (P - A_poly P a b * D_poly b gK) top4V v = 0)
    (hN_eq_sum : P - A_poly P a b * D_poly b gK =
      ∑ u ∈ Finset.univ.filter (fun u : Vertex 4 ↦ u ≠ bot4V ∧ u ≠ top4V),
        ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦
            v ≠ bot4V ∧ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
          C (quadCoeff (P - A_poly P a b * D_poly b gK) u v) * X u * X v)
    (hQ_decomp : Q_poly P = Ahat_poly P * G_poly gK + (P - A_poly P a b * D_poly b gK)) :
    ∀ i j : Fin 5,
      (∑ k : Fin 5, C (zeroDiagMat (fun n ↦ toE (hK P (lagW3 n))) i k) *
        eval₂ ((MvPolynomial.C : LayerField K →+* DevRing K).comp toE) (lowerDev k)
          (P - A_poly P a b * D_poly b gK)) *
        eval₂ ((MvPolynomial.C : LayerField K →+* DevRing K).comp toE) (UForm (gE P a b c d) j)
          (P - A_poly P a b * D_poly b gK) =
      (∑ k : Fin 5, C (zeroDiagMat (fun n ↦ toE (hK P (lagW3 n))) j k) *
        eval₂ ((MvPolynomial.C : LayerField K →+* DevRing K).comp toE) (lowerDev k)
          (P - A_poly P a b * D_poly b gK)) *
        eval₂ ((MvPolynomial.C : LayerField K →+* DevRing K).comp toE) (UForm (gE P a b c d) i)
          (P - A_poly P a b * D_poly b gK) := by
  set N_poly := P - A_poly P a b * D_poly b gK
  set nC := quadCoeff N_poly
  have hnC_symm (u v : Vertex 4) : nC u v = nC v u := quadCoeff_symm N_poly u v
  have hgT : gK top4V = 1 := toE_injective (by rw [← hgK, gE_top h1, map_one])
  set rE : Fin 4 → LayerField K := fun n ↦ toE (hK P (lagW3 n))
  set Bmat : Matrix (Fin 5) (Fin 5) (LayerField K) := zeroDiagMat rE
  set fD : K →+* DevRing K := (MvPolynomial.C : LayerField K →+* DevRing K).comp toE
  set Q_dev : Fin 5 → DevRing K := fun i ↦ eval₂ fD (UForm (gE P a b c d) i) N_poly
  set N_dev : Fin 5 → DevRing K := fun j ↦ eval₂ fD (lowerDev j) N_poly
  set S_dev : Fin 5 → DevRing K := fun i ↦ ∑ j : Fin 5, C (Bmat i j) * N_dev j
  have hQ_eq (i : Fin 5) : QOneStep P a b c d i = Q_dev i := by
    rw [QOneStep, hQ_decomp, eval₂_add, eval₂_mul]
    have hAhat_eq : eval₂ fD (UForm (gE P a b c d) i) (Ahat_poly P) = LOneStep P a b c d i := by
      simp only [Ahat_poly, eval₂_sum, eval₂_mul, eval₂_C, eval₂_X, fD, RingHom.comp_apply]
      rw [LOneStep, LForm, ← Finset.add_sum_erase _ _ (Finset.mem_univ top4V),
        hK_top, map_zero, map_zero, zero_mul, zero_add]
      refine Finset.sum_bij (fun v hv ↦ ⟨v, Finset.ne_of_mem_erase hv⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun v _ ↦ ⟨v.val, Finset.mem_erase.mpr ⟨v.property, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hAhat_eq, hL0 i, zero_mul, zero_add]
  have hcoeff2_z (j : Fin 5) :
      PowerSeries.coeff 2 (zSeries P a b c d j) = -C (UE a b c d)⁻¹ * N_dev j := by
    set f : Vertex 4 → SeriesRing K := update (lowerSeries a b c d j) top4V (zSeries P a b c d j)
    set y : Vertex 4 → SeriesRing K := fun v ↦ PowerSeries.C (MvPolynomial.C (lowerLayerE a b c d v))
    set V : Vertex 4 → SeriesRing K := fun v ↦ f v - y v
    have hf_eq : f = y + V := by funext v; simp [V]
    have hV_ne {v : Vertex 4} (hv : v ≠ top4V) :
        V v = PowerSeries.X * PowerSeries.C (lowerDev j v) := by
      have hlt := lower4_of_ne_top j hv
      simp only [V, f, y, update_of_ne hv, lowerSeries, lowerDev, hlt, dite_true, initSeries, lowerLayerE]
      have hwt : (⟨weight (Fin.insertNth j false v : Vertex 5),
          Nat.lt_trans hlt (by omega)⟩ : Fin 5) = weightFin5 v := by
        ext; exact weight_insertNth_false j v
      rw [hwt]; ring
    have hA_c0 : PowerSeries.constantCoeff (eval₂ (algebraMap K (SeriesRing K)) f (A_poly P a b)) =
        MvPolynomial.C (UE a b c d) := by
      rw [← pderiv_top_eq_A_poly hQ h1, constantCoeff_eval₂_series]
      set gD : K →+* DevRing K := (MvPolynomial.C : LayerField K →+* DevRing K).comp toE
      have htop : eval₂ gD (fun v ↦ PowerSeries.constantCoeff (f v)) (pderiv top4V P) =
          eval₂ gD (fun v ↦ (MvPolynomial.C : LayerField K →+* DevRing K) (lowerLayerE a b c d v)) (pderiv top4V P) := by
        rw [eval₂_pderiv_of_isQuadric gD hQ, eval₂_pderiv_of_isQuadric gD hQ]
        refine congrArg (gD (linCoeff P top4V) + ·) (Finset.sum_congr rfl fun v _ ↦ ?_)
        by_cases hv : v = top4V
        · subst hv; simp [quadCoeff_self]
        · simp [f, hv, constantCoeff_lowerSeries a b c d j hv]
      exact htop.trans ((eval₂_const_dev (pderiv top4V P) (lowerLayerE a b c d)).trans
        (congrArg MvPolynomial.C (eval₂_lowerLayerE_pderiv_top h1)))
    have hD_eval_y : eval₂ toE (lowerLayerE a b c d) (D_poly b gK) = 0 := by
      simp only [D_poly, eval₂_add, eval₂_C, eval₂_sum, eval₂_mul, eval₂_X]
      have hpart : (Finset.univ : Finset (Vertex 4)) =
          Finset.biUnion (Finset.univ : Finset (Fin 5))
            (fun k ↦ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = k)) := by
        ext w; simp
      rw [hpart, Finset.sum_biUnion (fun k₁ _ k₂ _ hne ↦
        Finset.disjoint_filter.mpr fun _ _ h1' h2' ↦ hne (h1'.symm.trans h2'))]
      simp only [Fin.sum_univ_five]
      have hk (k : Fin 5) :
          ∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = k),
            toE (gK w) * lowerLayerE a b c d w =
          (∑ w ∈ Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = k), gE P a b c d w) *
            xE a b c d k := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun w hw ↦ by rw [hgK w, lowerLayerE, (Finset.mem_filter.mp hw).2]
      rw [hk 0, hk 1, hk 2, hk 3, hk 4,
        sum_gE_weight h1 0, sum_gE_weight h1 1, sum_gE_weight h1 2,
        sum_gE_weight h1 3, sum_gE_weight h1 4]
      simp only [Fin.isValue, show (1 : Fin 5) ≠ 0 by decide,
        show (2 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 1 by decide,
        show (3 : Fin 5) ≠ 0 by decide, show (3 : Fin 5) ≠ 1 by decide, show (3 : Fin 5) ≠ 2 by decide,
        show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 1 by decide, show (4 : Fin 5) ≠ 2 by decide,
        show (4 : Fin 5) ≠ 3 by decide, ite_true, ite_false, zero_mul, zero_add, one_mul]
      linear_combination oneStep_H1_lower a b c d
    have hD_c0 : PowerSeries.constantCoeff (eval₂ (algebraMap K (SeriesRing K)) f (D_poly b gK)) = 0 := by
      rw [constantCoeff_eval₂_series]
      have hfc : (fun v ↦ PowerSeries.constantCoeff (f v)) =
          fun v ↦ (MvPolynomial.C : LayerField K →+* DevRing K) (lowerLayerE a b c d v) := by
        funext v
        by_cases hv : v = top4V
        · subst hv; simp [f, constantCoeff_zSeries hQ h1 j, lowerLayerE]
        · simp [f, hv, constantCoeff_lowerSeries a b c d j hv]
      rw [hfc, eval₂_const_dev, hD_eval_y, map_zero]
    have hD_c1 : PowerSeries.coeff 1 (eval₂ (algebraMap K (SeriesRing K)) f (D_poly b gK)) = 0 := by
      simp only [D_poly, eval₂_add, eval₂_C, eval₂_sum, eval₂_mul, eval₂_X,
        algebraMap_seriesRing, map_add, map_sum, PowerSeries.coeff_C, one_ne_zero, ite_false,
        zero_add, PowerSeries.coeff_C_mul]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V)]
      rw [hgT, map_one, map_one, one_mul, show f top4V = zSeries P a b c d j by simp [f],
        coeff_one_zSeries hQ h1 j, ZForm]
      have hrest : ∑ v ∈ Finset.univ.erase top4V,
            C (toE (gK v)) * PowerSeries.coeff 1 (f v) =
          ∑ v : {v : Vertex 4 // v ≠ top4V},
            C (gE P a b c d v.val) * X ⟨Fin.insertNth j false v.val, lower4_of_ne_top j v.property⟩ := by
        refine Finset.sum_bij (fun v hv ↦ ⟨v, Finset.ne_of_mem_erase hv⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun v _ ↦ ⟨v.val, Finset.mem_erase.mpr ⟨v.property, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
          (fun v hv ↦ ?_)
        have hvt : v ≠ top4V := Finset.ne_of_mem_erase hv
        have hlt := lower4_of_ne_top j hvt
        rw [hgK v]; simp [f, hvt, lowerSeries, hlt, initSeries]
      rw [hrest, neg_add_cancel]
    have hD_c2 : PowerSeries.coeff 2 (eval₂ (algebraMap K (SeriesRing K)) f (D_poly b gK)) =
        PowerSeries.coeff 2 (zSeries P a b c d j) := by
      simp only [D_poly, eval₂_add, eval₂_C, eval₂_sum, eval₂_mul, eval₂_X,
        algebraMap_seriesRing, map_add, map_sum, PowerSeries.coeff_C, OfNat.ofNat_ne_zero,
        ite_false, zero_add, PowerSeries.coeff_C_mul]
      rw [Finset.sum_eq_single top4V]
      · simp [f, hgT]
      · intro v _ hv
        have hlt := lower4_of_ne_top j hv
        have hc2 : PowerSeries.coeff 2 (f v) = 0 := by
          rw [show (2 : ℕ) = 1 + 1 from rfl]
          simp [f, hv, lowerSeries, hlt, initSeries, PowerSeries.coeff_X]
        rw [hc2, mul_zero]
      · intro h; exact absurd (Finset.mem_univ top4V) h
    have hN_c2 : PowerSeries.coeff 2 (eval₂ (algebraMap K (SeriesRing K)) f N_poly) = N_dev j := by
      rw [hf_eq, eval₂_add_of_isQuadric _ hN_quad]
      have hNy0 : eval₂ (algebraMap K (SeriesRing K)) y N_poly = 0 := by
        rw [eval₂_const_series]
        have hNE : eval₂ toE (lowerLayerE a b c d) N_poly = 0 := by
          simp only [N_poly, eval₂_sub, eval₂_mul, eval₂_lowerLayerE_P h1, hD_eval_y, mul_zero, sub_self]
        rw [hNE, map_zero, map_zero]
      have hpNy0 (v : Vertex 4) : eval₂ (algebraMap K (SeriesRing K)) y (pderiv v N_poly) = 0 := by
        rw [eval₂_const_series]
        have hpNE : eval₂ toE (lowerLayerE a b c d) (pderiv v N_poly) = 0 := by
          rw [hN_pderiv v, eval₂_sub, eval₂_sub, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C,
            hD_eval_y, mul_zero, sub_zero, ← pderiv_top_eq_A_poly hQ h1,
            eval₂_lowerLayerE_pderiv_top h1]
          have hgv := hgK v
          rw [gE, div_eq_iff (UE_ne_zero a b c d)] at hgv
          linear_combination hgv
        rw [hpNE, map_zero, map_zero]
      rw [hNy0, zero_add]
      simp only [hpNy0, zero_mul, Finset.sum_const_zero, zero_add]
      rw [map_sum]
      have hNdev_eq : N_dev j =
          ∑ u : Vertex 4, ∑ v ∈ Finset.univ.filter (fun v ↦ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
            fD (nC u v) * lowerDev j u * lowerDev j v := by
        dsimp only [N_dev]; conv_lhs => rw [hN_eq_sum]
        simp only [eval₂_sum, eval₂_mul, eval₂_C, eval₂_X]
        simp only [Finset.sum_filter]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hu : u ≠ bot4V ∧ u ≠ top4V
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          by_cases hlt : Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v
          · by_cases hv : v ≠ bot4V ∧ v ≠ top4V
            · simp [hv, hlt]
            · push Not at hv
              have hn0 : nC u v = 0 := by
                by_cases hvb : v = bot4V
                · subst hvb; rw [hnC_symm]; exact hnC_bot u
                · rw [hv hvb, hnC_symm]; exact hnC_top u
              simp [hlt, hn0]
          · simp [hlt]
        · simp only [hu, ite_false]
          symm; apply Finset.sum_eq_zero; intro v _
          by_cases hlt : Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v
          · push Not at hu
            have hn0 : nC u v = 0 := by
              by_cases hub : u = bot4V
              · subst hub; exact hnC_bot v
              · rw [hu hub]; exact hnC_top v
            simp [hlt, hn0]
          · simp [hlt]
      rw [hNdev_eq]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hu : u = top4V
      · subst hu; simp [nC, hnC_top v]
      · by_cases hv : v = top4V
        · subst hv; rw [show quadCoeff N_poly u top4V = nC u top4V from rfl, hnC_symm, hnC_top u]; simp
        · rw [hV_ne hu, hV_ne hv]
          have hprod : algebraMap K (SeriesRing K) (quadCoeff N_poly u v) *
              (PowerSeries.X * PowerSeries.C (lowerDev j u)) *
              (PowerSeries.X * PowerSeries.C (lowerDev j v)) =
              PowerSeries.X * (PowerSeries.X * PowerSeries.C (fD (nC u v) * lowerDev j u * lowerDev j v)) := by
            rw [algebraMap_seriesRing, map_mul, map_mul]
            dsimp only [fD, nC, RingHom.comp_apply]
            ring
          rw [hprod, show (2 : ℕ) = 1 + 1 from rfl, PowerSeries.coeff_succ_X_mul,
            show (1 : ℕ) = 0 + 1 from rfl, PowerSeries.coeff_succ_X_mul,
            PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_C]
    have hP0 := congrArg (PowerSeries.coeff 2) (eval₂_lowerFace_zSeries hQ h1 j)
    change PowerSeries.coeff 2 (eval₂ (algebraMap K (SeriesRing K)) f P) = 0 at hP0
    have hdecomp : P = A_poly P a b * D_poly b gK + N_poly := by dsimp only [N_poly]; ring
    conv_lhs at hP0 => rw [hdecomp, eval₂_add, eval₂_mul]
    rw [map_add, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at hP0
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, hA_c0, hD_c0, hD_c1, hD_c2, hN_c2,
      mul_zero, zero_add, add_zero] at hP0
    have hUinv : C (UE a b c d)⁻¹ * C (UE a b c d) = (1 : DevRing K) := by
      rw [← map_mul, inv_mul_cancel₀ (UE_ne_zero a b c d), map_one]
    linear_combination C (UE a b c d)⁻¹ * hP0 - PowerSeries.coeff 2 (zSeries P a b c d j) * hUinv
  have hcoeff2_A (i : Fin 5) :
      PowerSeries.coeff 2 (upperASeries P a b c d i) = -C (UE a b c d)⁻¹ * S_dev i := by
    rw [upperASeries, eval₂_pderiv_of_isQuadric _ hQ]
    simp only [algebraMap_seriesRing, map_add, map_sum, PowerSeries.coeff_C, OfNat.ofNat_ne_zero,
      ite_false, zero_add, PowerSeries.coeff_C_mul]
    have hsplit : (Finset.univ : Finset (Vertex 4)) =
        Finset.univ.filter (fun v : Vertex 4 ↦ weight v = 3) ∪
        Finset.univ.filter (fun v : Vertex 4 ↦ weight v ≠ 3) := by
      ext v; simp [em]
    rw [hsplit, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1' h2' ↦ h2' h1')]
    have hother0 : ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weight v ≠ 3),
        C (toE (quadCoeff P top4V v)) * PowerSeries.coeff 2 (upperSeries P a b c d i v) = 0 := by
      apply Finset.sum_eq_zero; intro v hv
      have hwne := (Finset.mem_filter.mp hv).2
      have hle := Cube.CountingCompletion.weight_le v
      by_cases hvt : v = top4V
      · subst hvt; simp [quadCoeff_self]
      · have hw2 : weight v ≤ 2 := by
          have hne4 : weight v ≠ 4 := fun h4 ↦ hvt ((Cube.CountingCompletion.weight_eq_dimension v).mp h4)
          omega
        have hlt := weight_insertNth_true_le_three hw2 i
        have hc2 : PowerSeries.coeff 2 (upperSeries P a b c d i v) = 0 := by
          rw [show (2 : ℕ) = 1 + 1 from rfl]
          simp [upperSeries, hlt, initSeries, PowerSeries.coeff_X]
        rw [hc2, mul_zero]
    rw [hother0, add_zero]
    have hbij : ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weight v = 3),
          C (toE (quadCoeff P top4V v)) * PowerSeries.coeff 2 (upperSeries P a b c d i v) =
        ∑ k : Fin 4, C (rE k) * (-C (UE a b c d)⁻¹ * N_dev (i.succAbove k)) := by
      refine Finset.sum_bij (fun v _ ↦ lagW3Idx v) (fun _ _ ↦ Finset.mem_univ _)
        (fun v₁ hv₁ v₂ hv₂ heq ↦ by
          rw [← lagW3_lagW3Idx v₁ (Finset.mem_filter.mp hv₁).2,
              ← lagW3_lagW3Idx v₂ (Finset.mem_filter.mp hv₂).2, heq])
        (fun k _ ↦ ⟨lagW3 k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, weight_lagW3 k⟩, lagW3Idx_lagW3 k⟩)
        (fun v hv ↦ ?_)
      have hw3 := (Finset.mem_filter.mp hv).2
      have hveq : lagW3 (lagW3Idx v) = v := lagW3_lagW3Idx v hw3
      have hw4 : weight (Fin.insertNth i true v : Vertex 5) = 4 :=
        (weight_insertNth_true_eq4_iff i v).mpr hw3
      have hnotlt : ¬ weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
      have hmiss : missCoord (Fin.insertNth i true v) = i.succAbove (lagW3Idx v) := by
        rw [← hveq, missCoord_insertNth_true_lagW3, lagW3Idx_lagW3]
      have hU : upperSeries P a b c d i v = zSeries P a b c d (i.succAbove (lagW3Idx v)) := by
        unfold upperSeries
        simp only [hnotlt, dite_false]
        simp only [hw4, ite_true, hmiss]
      rw [hU, hcoeff2_z]
      dsimp only [rE]
      rw [hK, hveq]
    rw [hbij]
    dsimp only [S_dev]
    rw [Finset.mul_sum, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [Bmat, zeroDiagMat, ite_true, map_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_bij (fun k _ ↦ i.succAbove k)
      (fun k _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne i k, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
      (fun j hj ↦ ⟨ell i j, Finset.mem_univ _, succAbove_ell i j (Finset.ne_of_mem_erase hj)⟩)
      (fun k _ ↦ ?_)
    have hne : i ≠ i.succAbove k := Ne.symm (Fin.succAbove_ne i k)
    simp only [hne, ite_false, ell_succAbove]; ring
  intro i j
  have h := zero_pivot_cross hQ hc h1 hgK hL0 i j
  rw [hcoeff2_A i, hcoeff2_A j, hQ_eq i, hQ_eq j] at h
  have hU : (-C (UE a b c d)⁻¹ : DevRing K) ≠ 0 := by
    intro h0
    have h1' : (UE a b c d)⁻¹ = 0 :=
      MvPolynomial.C_injective (Cube.InitialVertex 4) (LayerField K) (by simpa using neg_eq_zero.mp h0)
    exact inv_ne_zero (UE_ne_zero a b c d) h1'
  have hfac : (-C (UE a b c d)⁻¹) * (S_dev i * Q_dev j - S_dev j * Q_dev i) = 0 := by
    linear_combination h
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hU)

/-- Zero-pivot exclusion (`o1-one-step-zero-pivot-exclusion.md`):
an irreducible consistent one-step quadric cannot have all five `L_i = 0`. -/
theorem zero_pivot_exclusion [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hIrr : Irreducible P) (hc : Consistent5 (polyFn P))
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d)
    (hL0 : ∀ i : Fin 5, LOneStep P a b c d i = 0) : False := by
  have haE : toE a ≠ (0 : LayerField K) := toE_ne_zero h1.1
  have hM1 : singletonBlock (fun n ↦ toE (hK P (lagW3 n))) (fun n ↦ gE P a b c d (singV n)) = 0 := by
    ext i k
    rw [← coeff_LForm_singInit (gE P a b c d) (fun v ↦ toE (hK P v)) (by rw [hK_bot hQ h1, map_one])]
    change (LOneStep P a b c d i).coeff (Finsupp.single (singInit k) 1) = 0
    rw [hL0 i, mvCoeff_zero]
  have hSpan0 : ∃ L : DevRing K, ∀ i : Fin 5, ∃ ci : LayerField K, LOneStep P a b c d i = C ci * L :=
    ⟨0, fun i ↦ ⟨0, by simp [hL0 i]⟩⟩
  obtain ⟨_, hh1_K, hg2_0, hh2_K, hg3_0, _, _⟩ :=
    all_L_eq_zero_of_rank_le_one_and_singletonBlock_eq_zero hQ h1 hSpan0 hM1
  obtain ⟨ζ, hζ, hp_eq, hr_eq, _, hCBbar⟩ :=
    singletonBlock_eq_zero_cubeRoot hQ h1 hM1
  set rE : Fin 4 → LayerField K := fun n ↦ toE (hK P (lagW3 n))
  set pE : Fin 4 → LayerField K := fun n ↦ gE P a b c d (singV n)
  set Bmat : Matrix (Fin 5) (Fin 5) (LayerField K) := zeroDiagMat rE
  set Cmat : Matrix (Fin 5) (Fin 5) (LayerField K) := zeroDiagMat pE
  have hBmat_Cmat : Bmat * Cmat = 1 := by
    ext i k; exact (sub_eq_zero.mp (congrFun (congrFun hM1 i) k)).symm
  have hCmat_Bmat : Cmat * Bmat = 1 := by
    ext i k
    have hCB := congrFun (congrFun hCBbar i) k
    have hCe (x y : Fin 5) : Cmat x y = toE a * zeroDiagMat (![1, ζ, ζ ^ 2, 1] : Fin 4 → LayerField K) x y := by
      simp only [Cmat, zeroDiagMat]
      by_cases hxy : x = y
      · simp [hxy]
      · simp [hxy, pE, congrFun hp_eq (ell x y)]
    have hBe (x y : Fin 5) : Bmat x y = toE a⁻¹ * zeroDiagMat (![1, ζ ^ 2, ζ, 1] : Fin 4 → LayerField K) x y := by
      simp only [Bmat, zeroDiagMat]
      by_cases hxy : x = y
      · simp [hxy]
      · simp [hxy, rE, congrFun hr_eq (ell x y)]
    simp only [Matrix.mul_apply, hCe, hBe]
    calc ∑ j : Fin 5,
          (toE a * zeroDiagMat (![1, ζ, ζ ^ 2, 1] : Fin 4 → LayerField K) i j) *
            (toE a⁻¹ * zeroDiagMat (![1, ζ ^ 2, ζ, 1] : Fin 4 → LayerField K) j k)
        = (toE a * toE a⁻¹) * ∑ j : Fin 5,
            zeroDiagMat (![1, ζ, ζ ^ 2, 1] : Fin 4 → LayerField K) i j *
              zeroDiagMat (![1, ζ ^ 2, ζ, 1] : Fin 4 → LayerField K) j k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (1 : Matrix (Fin 5) (Fin 5) (LayerField K)) i k := by
          rw [map_inv₀, mul_inv_cancel₀ haE, one_mul]
          simpa [Matrix.mul_apply] using hCB
  have hζne : ζ ≠ 0 := fun h0 ↦ by rw [h0] at hζ; norm_num at hζ
  have hr_ne (n : Fin 4) : rE n ≠ 0 := by
    rw [congrFun hr_eq n]
    refine mul_ne_zero (toE_ne_zero (inv_ne_zero h1.1)) ?_
    fin_cases n <;> simp [hζne]
  set zK : K := a * hK P (lagW3 2)
  have hzK : toE zK = ζ := by
    have hr2 : toE (hK P (lagW3 2)) = toE a⁻¹ * ζ := by simpa using congrFun hr_eq 2
    dsimp only [zK]; rw [map_mul, hr2, map_inv₀]; field_simp [haE]
  set gK : Vertex 4 → K := fun v ↦
    if v = top4V then 1
    else if v = singV 0 then a
    else if v = singV 1 then a * zK
    else if v = singV 2 then a * zK ^ 2
    else if v = singV 3 then a
    else 0
  have hgK (v : Vertex 4) : gE P a b c d v = toE (gK v) := by
    have hle := Cube.CountingCompletion.weight_le v
    interval_cases hw : weight v
    · have hv : v = bot4V := (weightFin5_eq_zero_iff v).mp (Fin.ext hw)
      subst hv
      have hne : bot4V ≠ top4V ∧ ∀ n : Fin 4, bot4V ≠ singV n := by decide
      simp [gK, hne.1, hne.2 0, hne.2 1, hne.2 2, hne.2 3, gE_bot h1]
    · have hex : ∃ n : Fin 4, v = singV n := by
        have : ∀ u : Vertex 4, weight u = 1 → ∃ n : Fin 4, u = singV n := by decide
        exact this v hw
      obtain ⟨n, rfl⟩ := hex
      have hp := congrFun hp_eq n
      fin_cases n
      · have hne : singV 0 ≠ top4V := by decide
        simpa [gK, hne] using hp
      · have hne : singV 1 ≠ top4V ∧ singV 1 ≠ singV 0 := by decide
        simpa [gK, hne.1, hne.2, map_mul, hzK] using hp
      · have hne : singV 2 ≠ top4V ∧ singV 2 ≠ singV 0 ∧ singV 2 ≠ singV 1 := by decide
        simpa [gK, hne.1, hne.2.1, hne.2.2, map_mul, map_pow, hzK] using hp
      · have hne : singV 3 ≠ top4V ∧ singV 3 ≠ singV 0 ∧ singV 3 ≠ singV 1 ∧ singV 3 ≠ singV 2 := by
          decide
        simpa [gK, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2] using hp
    · have hne : v ≠ top4V ∧ ∀ n : Fin 4, v ≠ singV n :=
        ⟨fun h ↦ by rw [h, weight_top4V] at hw; omega,
         fun n h ↦ by rw [h, weight_singV] at hw; omega⟩
      simp [gK, hne.1, hne.2 0, hne.2 1, hne.2 2, hne.2 3, hg2_0 v hw]
    · have hne : v ≠ top4V ∧ ∀ n : Fin 4, v ≠ singV n :=
        ⟨fun h ↦ by rw [h, weight_top4V] at hw; omega,
         fun n h ↦ by rw [h, weight_singV] at hw; omega⟩
      rw [← lagW3_lagW3Idx v hw] at *
      simp [gK, hne.1, hne.2 0, hne.2 1, hne.2 2, hne.2 3, hg3_0]
    · have hv : v = top4V := (weightFin5_eq_four_iff v).mp (Fin.ext hw)
      subst hv; simp [gK, gE_top h1]
  have hhK_mul_gK (v : Vertex 4) : hK P v * gK v = 0 := by
    have hle := Cube.CountingCompletion.weight_le v
    interval_cases hw : weight v
    · have hv : v = bot4V := (weightFin5_eq_zero_iff v).mp (Fin.ext hw)
      have hg0 : gK bot4V = 0 := toE_injective (by rw [← hgK, gE_bot h1, map_zero])
      rw [hv, hg0, mul_zero]
    · have hex : ∃ n : Fin 4, v = singV n := by
        have : ∀ u : Vertex 4, weight u = 1 → ∃ n : Fin 4, u = singV n := by decide
        exact this v hw
      obtain ⟨n, rfl⟩ := hex
      rw [hh1_K n, zero_mul]
    · rw [hh2_K v hw, zero_mul]
    · have hg0 : gK v = 0 := toE_injective (by rw [← hgK, ← lagW3_lagW3Idx v hw, hg3_0, map_zero])
      rw [hg0, mul_zero]
    · have hv : v = top4V := (weightFin5_eq_four_iff v).mp (Fin.ext hw)
      rw [hv, hK_top, zero_mul]
  obtain ⟨hN_quad, hN_pderiv, hnC_bot, hnC_top, hN_eq_sum, hQ_decomp⟩ :=
    zero_pivot_N_poly_props hQ h1 hgK hhK_mul_gK
  have hSQ_cross :=
    zero_pivot_coeff2_cross hQ hc h1 hL0 hgK hN_quad hN_pderiv hnC_bot hnC_top hN_eq_sum hQ_decomp
  have hN_zero : P - A_poly P a b * D_poly b gK = 0 := by
    by_contra hNne
    obtain ⟨κ, hS_eq⟩ :=
      zero_pivot_proportional h1 hNne hN_eq_sum hg2_0 hg3_0 hBmat_Cmat hCmat_Bmat hSQ_cross
    exact hNne (zero_pivot_six_block_zero h1 hN_eq_sum hnC_bot hnC_top hg2_0 hg3_0 hr_ne hCmat_Bmat hS_eq)
  have hP_fac : P = A_poly P a b * D_poly b gK := sub_eq_zero.mp hN_zero
  have hnotUnit_A : ¬ IsUnit (A_poly P a b) := by
    intro hu
    obtain ⟨q, hq⟩ := hu.exists_right_inv
    have hA_ne : A_poly P a b ≠ 0 := left_ne_zero_of_mul (hq.symm ▸ one_ne_zero)
    have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hq.symm ▸ one_ne_zero)
    have hdeg := totalDegree_mul_eq_of_isDomain hA_ne hq_ne
    rw [hq, totalDegree_one] at hdeg
    have hA_C : A_poly P a b = C ((A_poly P a b).coeff 0) :=
      eq_C_of_totalDegree_eq_zero (by omega)
    have hc' := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff (Finsupp.single bot4V 1)) hA_C
    rw [coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h (Finsupp.single_ne_zero.mpr one_ne_zero).symm] at hc'
    have hA_bot : (A_poly P a b).coeff (Finsupp.single bot4V 1) = 1 := by
      simp only [A_poly, mvCoeff_add, coeff_C,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finsupp.single_ne_zero.mpr one_ne_zero).symm,
        zero_add, coeff_sum]
      rw [Finset.sum_eq_single bot4V]
      · simp [hK_bot hQ h1]
      · intro w _ hwb
        rw [coeff_C_mul, coeff_X]
        have hne : Finsupp.single w (1 : ℕ) ≠ Finsupp.single bot4V 1 := fun he ↦ by
          have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f bot4V) he
          rw [Finsupp.single_eq_of_ne (Ne.symm hwb), Finsupp.single_eq_same] at this
          exact zero_ne_one this
        simp [hne]
      · intro hb; exact absurd (Finset.mem_univ bot4V) hb
    rw [hA_bot] at hc'
    exact one_ne_zero hc'
  have hnotUnit_D : ¬ IsUnit (D_poly b gK) := by
    intro hu
    obtain ⟨q, hq⟩ := hu.exists_right_inv
    have hD_ne : D_poly b gK ≠ 0 := left_ne_zero_of_mul (hq.symm ▸ one_ne_zero)
    have hq_ne : q ≠ 0 := right_ne_zero_of_mul (hq.symm ▸ one_ne_zero)
    have hdeg := totalDegree_mul_eq_of_isDomain hD_ne hq_ne
    rw [hq, totalDegree_one] at hdeg
    have hD_C : D_poly b gK = C ((D_poly b gK).coeff 0) :=
      eq_C_of_totalDegree_eq_zero (by omega)
    have hc' := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff (Finsupp.single top4V 1)) hD_C
    rw [coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h (Finsupp.single_ne_zero.mpr one_ne_zero).symm] at hc'
    have hD_top : (D_poly b gK).coeff (Finsupp.single top4V 1) = 1 := by
      simp only [D_poly, mvCoeff_add, coeff_C,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finsupp.single_ne_zero.mpr one_ne_zero).symm,
        zero_add, coeff_sum]
      rw [Finset.sum_eq_single top4V]
      · simp [gK]
      · intro w _ hwt
        rw [coeff_C_mul, coeff_X]
        have hne : Finsupp.single w (1 : ℕ) ≠ Finsupp.single top4V 1 := fun he ↦ by
          have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f top4V) he
          rw [Finsupp.single_eq_of_ne (Ne.symm hwt), Finsupp.single_eq_same] at this
          exact zero_ne_one this
        simp [hne]
      · intro ht; exact absurd (Finset.mem_univ top4V) ht
    rw [hD_top] at hc'
    exact one_ne_zero hc'
  rcases hIrr.isUnit_or_isUnit hP_fac with hA | hD
  · exact hnotUnit_A hA
  · exact hnotUnit_D hD

end ZeroPivotExclusion

/-! ### Section 6: Public Normal-Form Theorem -/

theorem constGrad_and_exists_L_ne_zero {K : Type*} [Field K] [CharZero K]
    {P : MvPolynomial (Cube.Vertex 4) K} (hQ : IsQuadric P) (hIrr : Irreducible P)
    (hc : Consistent5 (polyFn P)) {a b c d : K} (h1 : IsOneStepLayerForm P a b c d) :
    (∃ g : Cube.Vertex 4 → K, ∀ v, gE P a b c d v = toE (g v)) ∧
    (∃ i : Fin 5, LOneStep P a b c d i ≠ 0) ∧
    ((∃ i j : Fin 5, LOneStep P a b c d i ≠ 0 ∧
        ∀ t : LayerField K, LOneStep P a b c d j ≠ MvPolynomial.C t * LOneStep P a b c d i) ∨
      singletonBlock (fun n ↦ toE (hK P (lagW3 n))) (fun n ↦ gE P a b c d (singV n)) ≠ 0) := by
  by_cases hRank2 : ∃ i j : Fin 5, LOneStep P a b c d i ≠ 0 ∧
      ∀ t : LayerField K, LOneStep P a b c d j ≠ MvPolynomial.C t * LOneStep P a b c d i
  · obtain ⟨Tstar, hRoot⟩ := exists_common_root_of_rank_ge_two hQ hc h1 hRank2
    have hL : ∃ i : Fin 5, LOneStep P a b c d i ≠ 0 := by
      obtain ⟨i, _, hi, _⟩ := hRank2; exact ⟨i, hi⟩
    exact ⟨constGrad_of_common_root hQ h1 hL hRoot, hL, Or.inl hRank2⟩
  · have hSpan : ∃ L : DevRing K, ∀ i : Fin 5, ∃ ci : LayerField K,
        LOneStep P a b c d i = C ci * L := by
      by_cases hEx : ∃ i₀ : Fin 5, LOneStep P a b c d i₀ ≠ 0
      · obtain ⟨i₀, hi₀⟩ := hEx
        refine ⟨LOneStep P a b c d i₀, fun j ↦ ?_⟩
        by_contra hno
        push Not at hno
        exact hRank2 ⟨i₀, j, hi₀, hno⟩
      · push Not at hEx
        exact ⟨0, fun j ↦ ⟨0, by simp [hEx j]⟩⟩
    by_cases hM1 : singletonBlock (fun n ↦ toE (hK P (lagW3 n))) (fun n ↦ gE P a b c d (singV n)) = 0
    · exfalso
      have hL0 := (all_L_eq_zero_of_rank_le_one_and_singletonBlock_eq_zero hQ h1 hSpan hM1).1
      exact zero_pivot_exclusion hQ hIrr hc h1 hL0
    · have hL : ∃ i : Fin 5, LOneStep P a b c d i ≠ 0 := by
        by_contra hall; push Not at hall
        apply hM1
        ext i k
        rw [← coeff_LForm_singInit (gE P a b c d) (fun v ↦ toE (hK P v)) (by rw [hK_bot hQ h1, map_one])]
        change (LOneStep P a b c d i).coeff (Finsupp.single (singInit k) 1) = 0
        rw [hall i, mvCoeff_zero]
      exact ⟨constGrad_of_rank_le_one_and_singletonBlock_ne_zero hQ h1 hSpan hM1, hL, Or.inr hM1⟩

end IntegrableSystems.BHCC.Quadric.OneStep
