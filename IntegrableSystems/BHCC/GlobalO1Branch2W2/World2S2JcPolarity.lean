module

public import IntegrableSystems.BHCC.GlobalO1.AllDegConjugacy
public import IntegrableSystems.BHCC.GlobalO1Branch2.InvertPolyPreserve
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# World II, Subcase S2, `G ≡ 0` (`Q ∈ J_c`): Diagonal Möbius Gauge & Multiaffine Polarity Lemma

Provides the two foundational pure-kernel tools for the unconditional `¬ (Q ∈ J_c)` theorem:

1. **Diagonal Möbius gauge (`commonTranslatePoly`, `commonMobiusPoly`):**
   `commonMobiusPoly λ P := invertPoly (AffineCubeConjugacy.substitute (fun _ ↦ 1) (fun _ ↦ λ) P)`
   implements the simultaneous vertex change `x_v ↦ λ + 1 / y_v`, preserving `AllDegCandidate`
   over any infinite field `K` (`allDegCandidate_commonMobiusPoly`). For generic `λ ≠ c`, the top
   slope `∂_top (commonMobiusPoly λ P)` avoids divisibility by `(Y_{bot} - c')` and `(Y_{u_r} - c')`
   (since `A_P` and `B_P` are coprime).
2. **Elementary Multiaffine Polarity Lemma (`multiaffine_polarity_lemma`):**
   Let `A, B ∈ MvPolynomial (Fin s) F` be multiaffine over a field `F`, with `A ≠ 0`, `eval 0 A = 0`,
   and `gcd(A, B) = 1` (coprime). Then there is NO power series `S = ∑_d p_d(δ) ε^d` with
   polynomial coefficients `p_d ∈ MvPolynomial (Fin s) F` satisfying
   `B(ε δ) + A(ε δ) * S = 0` in `(MvPolynomial (Fin s) F)⟦ε⟧`.
   Proof: pick a variable `j` occurring in the lowest homogeneous part `[A]_m` (`m ≥ 1`), write
   `A = a₁ X_j + a₀`, `B = b₁ X_j + b₀`, solve `X_j = u(ε) := -(a₀(ε δ')/ε^m) / (a₁(ε δ')/ε^{m-1})`
   inside `(FractionRing (MvPolynomial (Fin s) F))⟦ε⟧` (a well-defined power series with no negative
   powers of `ε`), evaluate to get `a₁ b₀ = a₀ b₁`, hence `a₁ B = b₁ A`, contradicting coprimality.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2

/-! ### 1. Diagonal translation and Möbius gauge on `AllDegCandidate` -/

section MobiusGauge

variable {K : Type*} [Field K]

/-- Simultaneous translation `x_v ↦ x_v + λ` on all 16 vertices of the 4-cube. -/
def commonTranslatePoly (lam : K) (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  AffineCubeConjugacy.substitute (fun _ ↦ 1) (fun _ ↦ lam) P

theorem eval_commonTranslatePoly (lam : K) (P : MvPolynomial (Vertex 4) K) (x : Vertex 4 → K) :
    eval x (commonTranslatePoly lam P) = eval (fun v ↦ x v + lam) P := by
  unfold commonTranslatePoly AffineCubeConjugacy.substitute
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v ih => simp only [map_mul, bind₁_X_right, eval_add, eval_C, eval_X, one_mul, ih]

/-- Common translation preserves `AllDegCandidate` over every field `K`. -/
theorem allDegCandidate_commonTranslatePoly {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (lam : K) : AllDegCandidate (commonTranslatePoly lam P) := by
  refine allDegCandidate_of_face_affine h (fun _ ↦ 1) (fun _ ↦ lam) (fun _ ↦ one_ne_zero)
    (fun _ ↦ 1) (fun _ ↦ lam) (fun _ _ ↦ 1) (fun _ ↦ one_ne_zero) (fun _ _ ↦ one_ne_zero) ?_
  intro i b f
  simp only [one_mul, polyFn]
  exact (eval_commonTranslatePoly lam P f).symm

/-- Simultaneous Möbius transformation `x_v ↦ λ + 1 / y_v` (cleared of denominators). -/
def commonMobiusPoly (lam : K) (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  invertPoly (commonTranslatePoly lam P)

/-- Simultaneous Möbius transformation preserves `AllDegCandidate` over every infinite field `K`. -/
theorem allDegCandidate_commonMobiusPoly [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (lam : K) : AllDegCandidate (commonMobiusPoly lam P) :=
  allDegCandidate_invertPoly (allDegCandidate_commonTranslatePoly h lam)

theorem eval_commonMobiusPoly (lam : K) {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine (commonTranslatePoly lam P))
    {y : Vertex 4 → K} (hy : ∀ v, y v ≠ 0) :
    eval y (commonMobiusPoly lam P) =
      (∏ v : Vertex 4, y v) * eval (fun v ↦ (y v)⁻¹ + lam) P := by
  unfold commonMobiusPoly
  rw [eval_invertPoly hMA y hy, eval_commonTranslatePoly]

end MobiusGauge

/-! ### 2. Elementary Multiaffine Polarity Lemma -/

section MultiaffinePolarity

variable {F : Type*} [Field F]

/-- The scaled evaluation ring homomorphism `P ↦ P(ε · X)` from `MvPolynomial (Fin s) F` to
`(MvPolynomial (Fin s) F)⟦ε⟧`. Its `k`-th coefficient is `P.homogeneousComponent k`. -/
def scalePS {s : ℕ} : MvPolynomial (Fin s) F →+* PowerSeries (MvPolynomial (Fin s) F) :=
  MvPolynomial.eval₂Hom (PowerSeries.C.comp MvPolynomial.C)
    (fun j ↦ PowerSeries.C (X j) * PowerSeries.X)

theorem scalePS_C {s : ℕ} (c : F) :
    scalePS (C c : MvPolynomial (Fin s) F) = PowerSeries.C (C c) := by
  simp [scalePS]

theorem scalePS_X {s : ℕ} (j : Fin s) :
    scalePS (X j : MvPolynomial (Fin s) F) = PowerSeries.C (X j) * PowerSeries.X := by
  simp [scalePS]

private theorem scalePS_monomial {s : ℕ} (d : Fin s →₀ ℕ) (a : F) :
    scalePS (monomial d a) = PowerSeries.C (monomial d a) * PowerSeries.X ^ d.degree := by
  rw [monomial_eq, map_mul, scalePS_C, Finsupp.prod, map_prod]
  have hterm : ∀ k ∈ d.support,
      scalePS ((X k : MvPolynomial (Fin s) F) ^ d k) =
        PowerSeries.C ((X k : MvPolynomial (Fin s) F) ^ d k) * PowerSeries.X ^ d k := by
    intro k _
    rw [map_pow, scalePS_X, mul_pow, map_pow]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
  have hdeg : ∑ k ∈ d.support, d k = d.degree := rfl
  rw [hdeg, ← mul_assoc, ← map_mul]

theorem coeff_scalePS {s : ℕ} (P : MvPolynomial (Fin s) F) (k : ℕ) :
    PowerSeries.coeff k (scalePS P) = P.homogeneousComponent k := by
  conv_lhs => rw [P.as_sum, map_sum, map_sum]
  rw [MvPolynomial.homogeneousComponent_apply]
  have hterm (d : Fin s →₀ ℕ) :
      PowerSeries.coeff k (scalePS (monomial d (P.coeff d))) =
        if d.degree = k then monomial d (P.coeff d) else 0 := by
    rw [scalePS_monomial, mul_comm, PowerSeries.coeff_X_pow_mul']
    by_cases hle : d.degree ≤ k
    · rw [ite_eq_left hle, PowerSeries.coeff_C]
      by_cases heq : d.degree = k
      · rw [ite_eq_left heq, ite_eq_left (by omega)]
      · rw [ite_eq_right heq, ite_eq_right (by omega)]
    · have hne : d.degree ≠ k := by omega
      rw [ite_eq_right hle, ite_eq_right hne]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- Evaluate a polynomial `P ∈ MvPolynomial (Fin s) F` at `j ↦ u`, `k ≠ j ↦ C (X k)` inside
`K_s⟦ε⟧` where `K_s = FractionRing (MvPolynomial (Fin s) F)`. -/
private def substAtJ {s : ℕ} (j : Fin s)
    (u : PowerSeries (FractionRing (MvPolynomial (Fin s) F))) :
    MvPolynomial (Fin s) F →+* PowerSeries (FractionRing (MvPolynomial (Fin s) F)) :=
  MvPolynomial.eval₂Hom
    (PowerSeries.C.comp ((algebraMap (MvPolynomial (Fin s) F)
      (FractionRing (MvPolynomial (Fin s) F))).comp MvPolynomial.C))
    (fun k ↦ if k = j then u else
      PowerSeries.C (algebraMap (MvPolynomial (Fin s) F)
        (FractionRing (MvPolynomial (Fin s) F)) (X k)))

/-- Evaluating `S = ∑_d p_d ε^d` at `X j ↦ u(ε)` (for ANY power series `u` in `K_s⟦ε⟧`):
the `n`-th coefficient is `∑_{d ≤ n} coeff (n - d) (substAtJ j u (p_d))`. -/
private def evalSeriesAtJ {s : ℕ} (j : Fin s)
    (u : PowerSeries (FractionRing (MvPolynomial (Fin s) F)))
    (S : PowerSeries (MvPolynomial (Fin s) F)) :
    PowerSeries (FractionRing (MvPolynomial (Fin s) F)) :=
  PowerSeries.mk fun n ↦
    ∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.2 (substAtJ j u (PowerSeries.coeff p.1 S))

private theorem evalSeriesAtJ_add {s : ℕ} (j : Fin s)
    (u : PowerSeries (FractionRing (MvPolynomial (Fin s) F)))
    (S₁ S₂ : PowerSeries (MvPolynomial (Fin s) F)) :
    evalSeriesAtJ j u (S₁ + S₂) = evalSeriesAtJ j u S₁ + evalSeriesAtJ j u S₂ := by
  ext n
  simp only [evalSeriesAtJ, PowerSeries.coeff_mk, map_add, Finset.sum_add_distrib]

private theorem evalSeriesAtJ_mul {s : ℕ} (j : Fin s)
    (u : PowerSeries (FractionRing (MvPolynomial (Fin s) F)))
    (S₁ S₂ : PowerSeries (MvPolynomial (Fin s) F)) :
    evalSeriesAtJ j u (S₁ * S₂) = evalSeriesAtJ j u S₁ * evalSeriesAtJ j u S₂ := by
  ext n
  simp only [evalSeriesAtJ, PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum, map_mul]
  let φ := substAtJ j u
  have hL : ∑ p ∈ Finset.antidiagonal n,
      ∑ q ∈ Finset.antidiagonal p.1,
        ∑ r ∈ Finset.antidiagonal p.2,
          PowerSeries.coeff r.1 (φ (PowerSeries.coeff q.1 S₁)) *
          PowerSeries.coeff r.2 (φ (PowerSeries.coeff q.2 S₂)) =
      ∑ x ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ
        Finset.range (n + 1)).filter (fun t ↦ t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = n),
        PowerSeries.coeff x.2.2.1 (φ (PowerSeries.coeff x.1 S₁)) *
        PowerSeries.coeff x.2.2.2 (φ (PowerSeries.coeff x.2.1 S₂)) := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij (fun x ↦ (x.1.2.1, x.1.2.2, x.2.1, x.2.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩
    · intro x hx y hy hxy
      rcases x with ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨e, f⟩⟩
      rcases y with ⟨⟨⟨a', b'⟩, ⟨c', d'⟩⟩, ⟨e', f'⟩⟩
      simp only [Prod.mk.injEq] at hxy
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal] at hx hy
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hxy
      have ha : a = a' := by omega
      have hb : b = b' := by omega
      subst ha; subst hb; rfl
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
      refine ⟨⟨⟨(t.1 + t.2.1, t.2.2.1 + t.2.2.2), (t.1, t.2.1)⟩, (t.2.2.1, t.2.2.2)⟩, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal]
      refine ⟨⟨by omega, ?_⟩, ?_⟩ <;> simp
    · intro _ _; rfl
  have hR : ∑ p ∈ Finset.antidiagonal n,
      (∑ q ∈ Finset.antidiagonal p.1, PowerSeries.coeff q.2 (φ (PowerSeries.coeff q.1 S₁))) *
      (∑ r ∈ Finset.antidiagonal p.2, PowerSeries.coeff r.2 (φ (PowerSeries.coeff r.1 S₂))) =
      ∑ x ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ
        Finset.range (n + 1)).filter (fun t ↦ t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = n),
        PowerSeries.coeff x.2.2.1 (φ (PowerSeries.coeff x.1 S₁)) *
        PowerSeries.coeff x.2.2.2 (φ (PowerSeries.coeff x.2.1 S₂)) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij (fun x ↦ (x.1.2.1, x.2.1, x.1.2.2, x.2.2)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨by omega, by omega, by omega, by omega⟩, by omega⟩
    · intro x hx y hy hxy
      rcases x with ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, ⟨e, f⟩⟩
      rcases y with ⟨⟨⟨a', b'⟩, ⟨c', d'⟩⟩, ⟨e', f'⟩⟩
      simp only [Prod.mk.injEq] at hxy
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal] at hx hy
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hxy
      have ha : a = a' := by omega
      have hb : b = b' := by omega
      subst ha; subst hb; rfl
    · intro t ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
      refine ⟨⟨⟨(t.1 + t.2.2.1, t.2.1 + t.2.2.2), (t.1, t.2.2.1)⟩, (t.2.1, t.2.2.2)⟩, ?_, rfl⟩
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_antidiagonal]
      refine ⟨⟨by omega, ?_⟩, ?_⟩ <;> simp
    · intro _ _; rfl
  exact hL.trans hR.symm

private theorem evalSeriesAtJ_C {s : ℕ} (j : Fin s)
    (u : PowerSeries (FractionRing (MvPolynomial (Fin s) F)))
    (p : MvPolynomial (Fin s) F) :
    evalSeriesAtJ j u (PowerSeries.C p) = substAtJ j u p := by
  ext n
  simp only [evalSeriesAtJ, PowerSeries.coeff_mk, PowerSeries.coeff_C]
  rw [Finset.sum_eq_single (0, n)]
  · simp
  · rintro ⟨a, b⟩ hab hne
    have ha : a ≠ 0 := by
      rw [Finset.mem_antidiagonal] at hab
      intro h0; apply hne; simp only [Prod.mk.injEq]; omega
    simp [ha]
  · intro h
    have hm : (0, n) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (zero_add n)
    exact absurd hm h

private theorem evalSeriesAtJ_X {s : ℕ} (j : Fin s)
    (u : PowerSeries (FractionRing (MvPolynomial (Fin s) F))) :
    evalSeriesAtJ j u PowerSeries.X = PowerSeries.X := by
  ext n
  simp only [evalSeriesAtJ, PowerSeries.coeff_mk, PowerSeries.coeff_X]
  by_cases hn : n = 0
  · subst hn
    have h0 : Finset.antidiagonal 0 = {(0, 0)} := by decide
    rw [h0, Finset.sum_singleton]; simp
  · rw [Finset.sum_eq_single (1, n - 1)]
    · simp only [ite_true, map_one, PowerSeries.coeff_one]
      by_cases h1 : n = 1
      · subst h1; simp
      · have hne : n - 1 ≠ 0 := by omega
        simp [h1, hne]
    · rintro ⟨a, b⟩ hab hne
      have ha : a ≠ 1 := by
        rw [Finset.mem_antidiagonal] at hab
        intro h1; apply hne; simp only [Prod.mk.injEq]; omega
      simp [ha]
    · intro h
      have hm : (1, n - 1) ∈ Finset.antidiagonal n := Finset.mem_antidiagonal.mpr (by omega)
      exact absurd hm h

private theorem evalSeriesAtJ_scalePS {s : ℕ} (j : Fin s)
    (u : PowerSeries (FractionRing (MvPolynomial (Fin s) F)))
    (P : MvPolynomial (Fin s) F) :
    evalSeriesAtJ j u (scalePS P) =
      MvPolynomial.eval₂
        (PowerSeries.C.comp ((algebraMap (MvPolynomial (Fin s) F)
          (FractionRing (MvPolynomial (Fin s) F))).comp MvPolynomial.C))
        (fun k ↦ (if k = j then u else
          PowerSeries.C (algebraMap (MvPolynomial (Fin s) F)
            (FractionRing (MvPolynomial (Fin s) F)) (X k))) * PowerSeries.X) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [scalePS_C, evalSeriesAtJ_C, MvPolynomial.eval₂_C]
    simp [substAtJ]
  | add p q hp hq =>
    rw [map_add, evalSeriesAtJ_add, hp, hq, MvPolynomial.eval₂_add]
  | mul_X p k ih =>
    rw [map_mul, scalePS_X, evalSeriesAtJ_mul, evalSeriesAtJ_mul, evalSeriesAtJ_C, evalSeriesAtJ_X,
      ih, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    simp [substAtJ]

private theorem scalePS_ne_zero {s : ℕ} {P : MvPolynomial (Fin s) F} (hP : P ≠ 0) :
    scalePS P ≠ 0 := by
  intro h0
  apply hP
  rw [← MvPolynomial.sum_homogeneousComponent P]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have := congrArg (PowerSeries.coeff k) h0
  simpa [coeff_scalePS] using this

/-- Write a polynomial of degree `≤ 1` in `j` as `a₁ * X j + a₀` with `j ∉ vars(a₁), vars(a₀)`. -/
private theorem decomp_linear_in {s : ℕ} {P : MvPolynomial (Fin s) F} {j : Fin s}
    (hP : P.degreeOf j ≤ 1) :
    ∃ a₁ a₀ : MvPolynomial (Fin s) F,
      P = a₁ * X j + a₀ ∧ a₁.degreeOf j = 0 ∧ a₀.degreeOf j = 0 := by
  classical
  refine ⟨pderiv j P, aeval (fun k ↦ if k = j then (0 : MvPolynomial (Fin s) F) else X k) P, ?_, ?_, ?_⟩
  · ext d
    change P.coeff d = (pderiv j P * X j).coeff d +
      (aeval (fun k ↦ if k = j then (0 : MvPolynomial (Fin s) F) else X k) P).coeff d
    rw [coeff_mul_X', MvPolynomial.coeff_pderiv]
    have hae : (aeval (fun k ↦ if k = j then (0 : MvPolynomial (Fin s) F) else X k) P).coeff d =
        if d j = 0 then P.coeff d else 0 := by
      conv_lhs => rw [P.as_sum, map_sum, coeff_sum]
      have hterm (m : Fin s →₀ ℕ) :
          (aeval (fun k ↦ if k = j then (0 : MvPolynomial (Fin s) F) else X k)
            (monomial m (P.coeff m))).coeff d =
          if m j = 0 ∧ m = d then P.coeff m else 0 := by
        rw [aeval_monomial, algebraMap_eq]
        by_cases hmj : m j = 0
        · have hprod : (m.prod fun k e ↦ (if k = j then (0 : MvPolynomial (Fin s) F) else X k) ^ e) =
              monomial m (1 : F) := by
            rw [monomial_eq, map_one, one_mul, Finsupp.prod, Finsupp.prod]
            refine Finset.prod_congr rfl fun k hk ↦ ?_
            have hne : k ≠ j := fun hkj ↦ by
              subst hkj; exact (Finsupp.mem_support_iff.mp hk) hmj
            simp [hne]
          rw [hprod, C_mul_monomial, mul_one, coeff_monomial]
          by_cases hmd : m = d
          · subst hmd; simp [hmj]
          · simp [hmd]
        · have hmj_mem : j ∈ m.support := Finsupp.mem_support_iff.mpr hmj
          have hprod0 : (m.prod fun k e ↦ (if k = j then (0 : MvPolynomial (Fin s) F) else X k) ^ e) = 0 := by
            rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hmj_mem]
            simp [zero_pow hmj]
          rw [hprod0, mul_zero]; simp [hmj]
      simp only [hterm]
      by_cases hdj : d j = 0
      · rw [ite_eq_left hdj]
        by_cases hd : d ∈ P.support
        · rw [Finset.sum_eq_single d]
          · simp [hdj]
          · intro m _ hne; simp [hne]
          · intro h; exact absurd hd h
        · rw [Finset.sum_eq_zero]
          · exact (MvPolynomial.notMem_support_iff.mp hd).symm
          · intro m hm; refine ite_eq_right fun ⟨_, hmd⟩ ↦ hd (hmd ▸ hm)
      · rw [ite_eq_right hdj]
        refine Finset.sum_eq_zero fun m _ ↦ ite_eq_right fun ⟨hmj, hmd⟩ ↦ hdj (hmd ▸ hmj)
    rw [hae]
    by_cases hdj : d j = 0
    · simp only [hdj, ite_true]
      have hnot : j ∉ d.support := Finsupp.notMem_support_iff.mpr hdj
      rw [ite_eq_right hnot, zero_add]
    · have hmem : j ∈ d.support := Finsupp.mem_support_iff.mpr hdj
      have hle_single : Finsupp.single j 1 ≤ d := by
        intro k
        by_cases hk : k = j
        · subst hk; simp; omega
        · simp [hk]
      rw [ite_eq_left hmem, ite_eq_right hdj, add_zero]
      have hadd : d - Finsupp.single j 1 + Finsupp.single j 1 = d := tsub_add_cancel_of_le hle_single
      rw [hadd]
      by_cases hd : d ∈ P.support
      · have hdj1 : d j = 1 :=
          le_antisymm ((monomial_le_degreeOf j hd).trans hP) (Nat.pos_of_ne_zero hdj)
        simp [hdj1]
      · rw [MvPolynomial.notMem_support_iff.mp hd, zero_mul]
  · refine Nat.eq_zero_of_le_zero ?_
    rw [degreeOf_eq_sup]
    refine Finset.sup_le fun m hm ↦ ?_
    rw [mem_support_iff, coeff_pderiv] at hm
    have hne : P.coeff (m + Finsupp.single j 1) ≠ 0 := left_ne_zero_of_mul hm
    have hle := (monomial_le_degreeOf j (mem_support_iff.mpr hne)).trans hP
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
    omega
  · refine Nat.eq_zero_of_le_zero ?_
    rw [degreeOf_eq_sup]
    refine Finset.sup_le fun m hm ↦ ?_
    by_contra hpos
    have hmj : m j ≠ 0 := by omega
    have h0 : (aeval (fun k ↦ if k = j then (0 : MvPolynomial (Fin s) F) else X k) P).coeff m = 0 := by
      rw [P.as_sum, map_sum, coeff_sum]
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      rw [aeval_monomial, algebraMap_eq]
      by_cases hdj : d j = 0
      · have hprod : (d.prod fun k e ↦ (if k = j then (0 : MvPolynomial (Fin s) F) else X k) ^ e) =
            monomial d (1 : F) := by
          rw [monomial_eq, map_one, one_mul, Finsupp.prod, Finsupp.prod]
          refine Finset.prod_congr rfl fun k hk ↦ ?_
          have hne : k ≠ j := fun hkj ↦ by subst hkj; exact (Finsupp.mem_support_iff.mp hk) hdj
          simp [hne]
        rw [hprod, C_mul_monomial, mul_one, coeff_monomial]
        refine ite_eq_right fun hdm ↦ ?_
        subst hdm; exact hmj hdj
      · have hdj_mem : j ∈ d.support := Finsupp.mem_support_iff.mpr hdj
        have hprod0 : (d.prod fun k e ↦ (if k = j then (0 : MvPolynomial (Fin s) F) else X k) ^ e) = 0 := by
          rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hdj_mem]
          simp [zero_pow hdj]
        rw [hprod0, mul_zero]; simp
    exact (mem_support_iff.mp hm) h0

/-- **Elementary Multiaffine Polarity Lemma.**
Let `A, B : MvPolynomial (Fin s) F` be multiaffine over a field `F`, with `A ≠ 0`, `eval 0 A = 0`,
and `gcd(A, B) = 1` (coprime). Then there is NO power series `S ∈ (MvPolynomial (Fin s) F)⟦ε⟧`
such that `scalePS B + scalePS A * S = 0`. -/
theorem multiaffine_polarity_lemma {s : ℕ} {A B : MvPolynomial (Fin s) F}
    (hA_ma : ∀ j : Fin s, A.degreeOf j ≤ 1) (hB_ma : ∀ j : Fin s, B.degreeOf j ≤ 1)
    (hA_ne : A ≠ 0) (hA0 : eval 0 A = 0)
    (hcop : ∀ q : MvPolynomial (Fin s) F, q ∣ A → q ∣ B → IsUnit q) :
    ¬ ∃ S : PowerSeries (MvPolynomial (Fin s) F), scalePS B + scalePS A * S = 0 := by
  classical
  rintro ⟨S, hS⟩
  -- Pick minimal homogeneous order `m ≥ 1` of `A`
  have hex : ∃ k : ℕ, A.homogeneousComponent k ≠ 0 := by
    by_contra hall; push Not at hall
    apply hA_ne
    rw [← MvPolynomial.sum_homogeneousComponent A]
    exact Finset.sum_eq_zero fun k _ ↦ hall k
  set m : ℕ := Nat.find hex
  have hAm_ne : A.homogeneousComponent m ≠ 0 := Nat.find_spec hex
  have hAmin : ∀ k < m, A.homogeneousComponent k = 0 := fun k hk ↦ by
    by_contra hne; exact Nat.find_min hex hk hne
  have hm_pos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, MvPolynomial.homogeneousComponent_zero] at hAm_ne
    have hc0 : A.coeff 0 = 0 := by
      have h1 : eval 0 A = A.coeff 0 := by simp [MvPolynomial.constantCoeff_eq]
      exact h1.symm.trans hA0
    rw [hc0, map_zero] at hAm_ne
    exact hAm_ne rfl
  -- Pick a variable `j : Fin s` occurring in `A.homogeneousComponent m`
  obtain ⟨d₀, hd₀⟩ := MvPolynomial.support_nonempty.mpr hAm_ne
  have hd₀_deg : d₀.degree = m := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hd₀
    split_ifs at hd₀ with h
    · exact h
    · exact absurd rfl hd₀
  have hd₀_ne : d₀ ≠ 0 := fun h0 ↦ by rw [h0] at hd₀_deg; simp at hd₀_deg; omega
  obtain ⟨j, hj_supp⟩ := Finsupp.support_nonempty_iff.mpr hd₀_ne
  -- Decompose `A = a₁ * X j + a₀`, `B = b₁ * X j + b₀`
  obtain ⟨a₁, a₀, hAeq, ha₁_deg, ha₀_deg⟩ := decomp_linear_in (hA_ma j)
  obtain ⟨b₁, b₀, hBeq, hb₁_deg, hb₀_deg⟩ := decomp_linear_in (hB_ma j)
  -- Show `a₁.homogeneousComponent (m - 1) ≠ 0`, `a₁.homogeneousComponent k = 0` for `k < m - 1`,
  -- and `a₀.homogeneousComponent k = 0` for `k < m`
  have hsplit_comp (k : ℕ) :
      A.homogeneousComponent k =
        (if k = 0 then 0 else a₁.homogeneousComponent (k - 1) * X j) + a₀.homogeneousComponent k := by
    have hsc : scalePS A = scalePS a₁ * (PowerSeries.C (X j) * PowerSeries.X) + scalePS a₀ := by
      rw [hAeq, map_add, map_mul, scalePS_X]
    have h1 := congrArg (PowerSeries.coeff k) hsc
    rw [coeff_scalePS, map_add, coeff_scalePS] at h1
    rw [h1]
    congr 1
    have hmul : scalePS a₁ * (PowerSeries.C (X j) * PowerSeries.X) =
        PowerSeries.X ^ 1 * scalePS a₁ * PowerSeries.C (X j) := by rw [pow_one]; ring
    rw [hmul, PowerSeries.coeff_mul_C, PowerSeries.coeff_X_pow_mul']
    by_cases hk : k = 0
    · subst hk; simp
    · have h1le : 1 ≤ k := Nat.pos_of_ne_zero hk
      rw [ite_eq_left h1le, ite_eq_right hk, coeff_scalePS]
  have hsplit_deg0 (P : MvPolynomial (Fin s) F) (hP0 : P.degreeOf j = 0) (k : ℕ) :
      (P.homogeneousComponent k).degreeOf j = 0 := by
    refine Nat.eq_zero_of_le_zero ?_
    rw [degreeOf_eq_sup]
    refine Finset.sup_le fun d hd ↦ ?_
    have hmem : d ∈ P.support := by
      rw [mem_support_iff, coeff_homogeneousComponent] at hd
      split_ifs at hd with h
      · exact mem_support_iff.mpr hd
      · exact absurd rfl hd
    exact (monomial_le_degreeOf j hmem).trans (le_of_eq hP0)
  have hparts_zero (k : ℕ) (hk : k < m) :
      (if k = 0 then 0 else a₁.homogeneousComponent (k - 1) * X j) = 0 ∧
      a₀.homogeneousComponent k = 0 := by
    have h0 := hAmin k hk
    rw [hsplit_comp k] at h0
    by_cases hk0 : k = 0
    · subst hk0; simp at h0 ⊢; exact h0
    · rw [ite_eq_right hk0] at h0 ⊢
      have ha0_eq : a₀.homogeneousComponent k = 0 := by
        ext d
        have hcd := congrArg (fun p : MvPolynomial (Fin s) F ↦ p.coeff d) h0
        change ((a₁.homogeneousComponent (k - 1) * X j).coeff d) +
          (a₀.homogeneousComponent k).coeff d = 0 at hcd
        by_cases hdj : d j = 0
        · rw [coeff_mul_X'] at hcd
          have hnot : j ∉ d.support := Finsupp.notMem_support_iff.mpr hdj
          rw [ite_eq_right hnot, zero_add] at hcd
          exact hcd
        · by_contra hne
          have hle := (monomial_le_degreeOf j (mem_support_iff.mpr hne)).trans
            (le_of_eq (hsplit_deg0 a₀ ha₀_deg k))
          omega
      rw [ha0_eq, add_zero] at h0
      exact ⟨h0, ha0_eq⟩
  have ha₁_low (k : ℕ) (hk : k < m - 1) : a₁.homogeneousComponent k = 0 := by
    have h := (hparts_zero (k + 1) (by omega)).1
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel] at h
    exact (mul_eq_zero.mp h).resolve_right (MvPolynomial.X_ne_zero j)
  have ha₀_low (k : ℕ) (hk : k < m) : a₀.homogeneousComponent k = 0 := (hparts_zero k hk).2
  have ha₁_lead_ne : a₁.homogeneousComponent (m - 1) ≠ 0 := by
    intro h0
    have hAm_eq := hsplit_comp m
    rw [ite_eq_right (by omega : m ≠ 0), h0, zero_mul, zero_add] at hAm_eq
    have hdeg_Am : (A.homogeneousComponent m).degreeOf j = 0 := by
      rw [hAm_eq]; exact hsplit_deg0 a₀ ha₀_deg m
    have hle := (monomial_le_degreeOf j hd₀).trans (le_of_eq hdeg_Am)
    exact (Finsupp.mem_support_iff.mp hj_supp) (Nat.eq_zero_of_le_zero hle)
  -- Build shifted power series `A₁, A₀` in `K_s⟦ε⟧` where `K_s = FractionRing (MvPolynomial (Fin s) F)`
  let Ks := FractionRing (MvPolynomial (Fin s) F)
  let ι : MvPolynomial (Fin s) F →+* Ks := algebraMap _ _
  have hι_inj : Function.Injective ι := IsFractionRing.injective _ _
  let A₁ : PowerSeries Ks := PowerSeries.mk fun k ↦ ι (a₁.homogeneousComponent (k + (m - 1)))
  let A₀ : PowerSeries Ks := PowerSeries.mk fun k ↦ ι (a₀.homogeneousComponent (k + m))
  have hA₁_const : PowerSeries.constantCoeff A₁ ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, zero_add]
    exact fun h0 ↦ ha₁_lead_ne (hι_inj (h0.trans (map_zero ι).symm))
  have hA₁_unit : IsUnit A₁ := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hA₁_const)
  let u : PowerSeries Ks := -A₀ * (↑hA₁_unit.unit⁻¹ : PowerSeries Ks)
  have hu_eq : A₁ * u + A₀ = 0 := by
    dsimp only [u]
    calc A₁ * (-A₀ * (↑hA₁_unit.unit⁻¹ : PowerSeries Ks)) + A₀
        = -(A₀ * (A₁ * (↑hA₁_unit.unit⁻¹ : PowerSeries Ks))) + A₀ := by ring
      _ = -(A₀ * 1) + A₀ := by rw [hA₁_unit.mul_val_inv]
      _ = 0 := by ring
  -- Helper: for any polynomial `P` with `P.degreeOf j = 0`, `evalSeriesAtJ j u (scalePS P)` is
  -- simply `PowerSeries.map ι (scalePS P)`!
  have heval_indep (P : MvPolynomial (Fin s) F) (hP0 : P.degreeOf j = 0) :
      evalSeriesAtJ j u (scalePS P) = PowerSeries.map ι (scalePS P) := by
    rw [evalSeriesAtJ_scalePS]
    have hscale_sum (q : MvPolynomial (Fin s) F) :
        PowerSeries.map ι (scalePS q) =
        MvPolynomial.eval₂ (PowerSeries.C.comp (ι.comp MvPolynomial.C))
          (fun k ↦ PowerSeries.C (ι (X k)) * PowerSeries.X) q := by
      induction q using MvPolynomial.induction_on with
      | C c =>
        rw [scalePS_C, PowerSeries.map_C, MvPolynomial.eval₂_C]; rfl
      | add p₁ p₂ h1 h2 =>
        rw [map_add, map_add, h1, h2, MvPolynomial.eval₂_add]
      | mul_X p₁ k ih =>
        rw [map_mul, scalePS_X, map_mul, map_mul, PowerSeries.map_C, PowerSeries.map_X,
          ih, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    rw [hscale_sum P, P.as_sum, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdj : d j = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf j hd).trans (le_of_eq hP0))
    rw [MvPolynomial.eval₂_monomial, MvPolynomial.eval₂_monomial]
    congr 1
    rw [Finsupp.prod, Finsupp.prod]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hne : k ≠ j := fun hkj ↦ by subst hkj; exact (Finsupp.mem_support_iff.mp hk) hdj
    rw [ite_eq_right hne]
  -- Show `PowerSeries.map ι (scalePS a₁) = PowerSeries.X ^ (m - 1) * A₁`
  -- and `PowerSeries.map ι (scalePS a₀) = PowerSeries.X ^ m * A₀`
  have hmap_a₁ : PowerSeries.map ι (scalePS a₁) = PowerSeries.X ^ (m - 1) * A₁ := by
    ext k
    rw [PowerSeries.coeff_map, coeff_scalePS, PowerSeries.coeff_X_pow_mul']
    split_ifs with hk
    · rw [PowerSeries.coeff_mk, Nat.sub_add_cancel hk]
    · rw [ha₁_low k (by omega), map_zero]
  have hmap_a₀ : PowerSeries.map ι (scalePS a₀) = PowerSeries.X ^ m * A₀ := by
    ext k
    rw [PowerSeries.coeff_map, coeff_scalePS, PowerSeries.coeff_X_pow_mul']
    split_ifs with hk
    · rw [PowerSeries.coeff_mk, Nat.sub_add_cancel hk]
    · rw [ha₀_low k (by omega), map_zero]
  -- Compute `evalSeriesAtJ j u (scalePS A) = 0`!
  have hA_zero : evalSeriesAtJ j u (scalePS A) = 0 := by
    rw [hAeq, map_add, map_mul, scalePS_X, evalSeriesAtJ_add, evalSeriesAtJ_mul,
      heval_indep a₁ ha₁_deg, heval_indep a₀ ha₀_deg, hmap_a₁, hmap_a₀]
    have hX_eval : evalSeriesAtJ j u (PowerSeries.C (X j) * PowerSeries.X) = u * PowerSeries.X := by
      rw [← scalePS_X, evalSeriesAtJ_scalePS, MvPolynomial.eval₂_X]; simp
    rw [hX_eval]
    have hpow : PowerSeries.X ^ (m - 1) * PowerSeries.X = (PowerSeries.X : PowerSeries Ks) ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel hm_pos]
    calc (PowerSeries.X : PowerSeries Ks) ^ (m - 1) * A₁ * (u * PowerSeries.X) +
          PowerSeries.X ^ m * A₀
        = (PowerSeries.X ^ (m - 1) * PowerSeries.X) * (A₁ * u) + PowerSeries.X ^ m * A₀ := by ring
      _ = PowerSeries.X ^ m * (A₁ * u + A₀) := by rw [hpow]; ring
      _ = 0 := by rw [hu_eq, mul_zero]
  -- Apply `evalSeriesAtJ j u` to `scalePS B + scalePS A * S = 0` to get `evalSeriesAtJ j u (scalePS B) = 0`
  have hB_zero : evalSeriesAtJ j u (scalePS B) = 0 := by
    have h0 := congrArg (evalSeriesAtJ j u) hS
    rw [evalSeriesAtJ_add, evalSeriesAtJ_mul, hA_zero, zero_mul, add_zero] at h0
    have hzero : evalSeriesAtJ j u (0 : PowerSeries (MvPolynomial (Fin s) F)) = 0 := by
      ext n; simp [evalSeriesAtJ]
    exact h0.trans hzero
  -- Expand `evalSeriesAtJ j u (scalePS B) = 0` to get `a₁ * b₀ = a₀ * b₁`!
  have hB_exp : PowerSeries.map ι (scalePS b₁) * (u * PowerSeries.X) +
      PowerSeries.map ι (scalePS b₀) = 0 := by
    rw [hBeq, map_add, map_mul, scalePS_X, evalSeriesAtJ_add, evalSeriesAtJ_mul,
      heval_indep b₁ hb₁_deg, heval_indep b₀ hb₀_deg] at hB_zero
    have hX_eval : evalSeriesAtJ j u (PowerSeries.C (X j) * PowerSeries.X) = u * PowerSeries.X := by
      rw [← scalePS_X, evalSeriesAtJ_scalePS, MvPolynomial.eval₂_X]; simp
    rwa [hX_eval] at hB_zero
  have hcross_PS : PowerSeries.map ι (scalePS (a₁ * b₀ - a₀ * b₁)) = 0 := by
    have hpow : PowerSeries.X ^ (m - 1) * PowerSeries.X = (PowerSeries.X : PowerSeries Ks) ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel hm_pos]
    rw [map_sub, map_mul, map_mul, map_sub, map_mul, map_mul, hmap_a₁, hmap_a₀]
    calc (PowerSeries.X : PowerSeries Ks) ^ (m - 1) * A₁ * PowerSeries.map ι (scalePS b₀) -
          PowerSeries.X ^ m * A₀ * PowerSeries.map ι (scalePS b₁)
        = PowerSeries.X ^ (m - 1) * A₁ *
            (PowerSeries.map ι (scalePS b₁) * (u * PowerSeries.X) +
              PowerSeries.map ι (scalePS b₀)) -
          (PowerSeries.X ^ (m - 1) * PowerSeries.X) * (A₁ * u + A₀) *
            PowerSeries.map ι (scalePS b₁) := by rw [← hpow]; ring
      _ = 0 := by rw [hB_exp, hu_eq]; ring
  have hcross_poly : a₁ * b₀ - a₀ * b₁ = 0 := by
    by_contra hne
    have hsn := scalePS_ne_zero hne
    apply hsn
    refine PowerSeries.ext fun k ↦ ?_
    have hc := congrArg (PowerSeries.coeff k) hcross_PS
    rw [PowerSeries.coeff_map, map_zero] at hc
    exact hι_inj (hc.trans (map_zero ι).symm)
  -- Hence `a₁ * B = b₁ * A`, contradicting coprimality because `a₁.degreeOf j = 0 < 1 = A.degreeOf j`!
  have hrel : a₁ * B = b₁ * A := by
    rw [hAeq, hBeq]; linear_combination hcross_poly
  have ha₁_ne : a₁ ≠ 0 := fun h0 ↦ ha₁_lead_ne (by rw [h0, map_zero])
  have hA_deg1 : A.degreeOf j = 1 := by
    refine le_antisymm (hA_ma j) ?_
    have hd_A : d₀ ∈ A.support := by
      rw [mem_support_iff, coeff_homogeneousComponent] at hd₀
      split_ifs at hd₀
      exact mem_support_iff.mpr hd₀
    exact (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj_supp)).trans_le
      (monomial_le_degreeOf j hd_A)
  -- Over the UFD `MvPolynomial (Fin s) F`, `gcd(A, B) = 1` and `A ∣ a₁ * B` force `A ∣ a₁`
  have hA_dvd_a₁ : A ∣ a₁ := by
    have hcop_isRelPrime : IsRelPrime A B := fun q hqA hqB ↦ hcop q hqA hqB
    exact hcop_isRelPrime.dvd_of_dvd_mul_right ⟨b₁, by rw [mul_comm A, hrel]⟩
  obtain ⟨r, hr⟩ := hA_dvd_a₁
  have hr_ne : r ≠ 0 := fun h0 ↦ ha₁_ne (by rw [hr, h0, mul_zero])
  -- Contradiction on `degreeOf j`: `0 = a₁.degreeOf j = (A * r).degreeOf j ≥ A.degreeOf j = 1`!
  have hdeg_le : A.degreeOf j ≤ (A * r).degreeOf j := by
    rw [MvPolynomial.degreeOf_mul_eq hA_ne hr_ne]
    exact Nat.le_add_right _ _
  rw [← hr, ha₁_deg, hA_deg1] at hdeg_le
  omega

end MultiaffinePolarity

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc
