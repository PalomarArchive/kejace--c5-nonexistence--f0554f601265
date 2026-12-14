module

public import IntegrableSystems.BHCC.GlobalO1.AllDegLayer
public import IntegrableSystems.BHCC.GlobalO1.AllDegConjugacy
public import IntegrableSystems.BHCC.Quadric.DiscriminantFirstJet

/-!
# All-degree dominant layer shift (`d ≤ 16`) and 4D `Thm12Norm` (Universal Segre Pair Normalization)

This module formalizes in **arbitrary total degree `d ≤ 16`** (no degree bound, no
irreducibility, no full-support, no characteristic-zero or algebraic-closure assumption
for the dominant shift!):

1. **All-degree birational layer shift (`allDegShift : FF4 K ≃+* FF4 K`):**
   Whenever `allDegDisc P ≠ 0`, `layerPoly P = (α x₀ + γ) x₄ + (β x₀ + δ)` has nonzero
   determinant `Δ = α δ - β γ ∈ K[x₁, x₂, x₃]`, so
   `σ(x₀, x₁, x₂, x₃) = (x₁, x₂, x₃, -(β x₀ + δ)/(α x₀ + γ))`
   extends to an explicit ring automorphism `allDegShift : FF4 K ≃+* FF4 K` with explicit
   inverse `σ⁻¹(y₀, y₁, y₂, y₃) = (-(γ y₃ + δ)/(α y₃ + β), y₀, y₁, y₂)`.
2. **All-degree first-jet relations & nonvanishing of all 32 layered derivatives:**
   For any multiaffine `Consistent5` polynomial `P` over an infinite field `K` with
   `allDegDisc P ≠ 0`, all 32 generic layered derivatives `G_v(x⁽⁰⁾)` and `G_v(x⁽¹⁾)` are
   nonzero in `FF4 K`, and all 32 bilinear first-jet identities
   `h_v * g_{n} = h_∅ * g_{v ∪ {n}}` hold in `FF4 K`.
3. **Actual `K`-point realization (`exists_allNonzeroGrad_layered_completion`):**
   Clearing the finitely many denominators in `FF4 K` yields actual `x₀, …, x₅ ∈ K` with
   `P(X) = P(Y) = 0`, all 32 derivatives `(∂_v P)(X) ≠ 0`, `(∂_v P)(Y) ≠ 0`, and all 32
   bilinear first-jet identities at `x`.
   Equivalently (`allDegDisc_eq_zero_of_no_allNonzeroGrad`): if `P` admits no layered
   5-cube completion with all 32 derivatives nonzero, then `allDegDisc P = 0`.
4. **4D `Thm12Norm` — Universal All-Degree Segre Frame Normalization
   (`exists_segrePair_of_allDegDisc_ne_zero`):**
   From the 32 bilinear first-jet identities at `x`, construct an explicit 6-level affine
   frame `u_m = x_{|m|} + λ_{|m|} ξ_m` (`λ_k ∈ Kˣ`) producing two invertible affine
   conjugates `(P_lo, P_up)` of `P` (hence preserving `Irreducible`, `FullSupport`,
   `IsMultiAffine`, `totalDegree`, and `E1Edge`) such that `P_lo(0) = P_up(0) = 0` and
   **both** `P_lo` and `P_up` share the **exact same Segre gradient** `segreGrad r` at `0`!
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric

/-! ## 1. All-degree birational layer shift on `FF4 K = FractionRing (MvPolynomial (Fin 4) K)` -/

section AllDegShift

variable {K : Type*} [Field K]

/-- Embed `MvPolynomial (Fin 3) K` into `R4 K` as variables `(X 1, X 2, X 3)`. -/
def midHighR4 (G : MvPolynomial (Fin 3) K) : R4 K :=
  rename Fin.succ G

/-- Embed `MvPolynomial (Fin 3) K` into `R4 K` as variables `(X 0, X 1, X 2)`. -/
def midLowR4 (G : MvPolynomial (Fin 3) K) : R4 K :=
  rename Fin.castSucc G

/-- The forward rational solve `φ = -B / A ∈ FF4 K` for arbitrary-degree `P`. -/
def allDegPhi (P : MvPolynomial (Vertex 4) K) : FF4 K :=
  - toFF4 (allDegB P) / toFF4 (allDegA P)

/-- The backward denominator `A^{rev}(y₀, y₁, y₂, y₃) = α(y₀, y₁, y₂) y₃ + β(y₀, y₁, y₂) ∈ R4 K`. -/
def allDegARev (P : MvPolynomial (Vertex 4) K) : R4 K :=
  midLowR4 (allDegAlpha P) * X 3 + midLowR4 (allDegBeta P)

/-- The backward numerator `B^{rev}(y₀, y₁, y₂, y₃) = γ(y₀, y₁, y₂) y₃ + δ(y₀, y₁, y₂) ∈ R4 K`. -/
def allDegBRev (P : MvPolynomial (Vertex 4) K) : R4 K :=
  midLowR4 (allDegGamma P) * X 3 + midLowR4 (allDegDelta P)

/-- The backward rational solve `ψ = -B^{rev} / A^{rev} ∈ FF4 K`. -/
def allDegPsi (P : MvPolynomial (Vertex 4) K) : FF4 K :=
  - toFF4 (allDegBRev P) / toFF4 (allDegARev P)

private theorem rename_eq_zero_iff_inj {σ τ : Type*} {f : σ → τ} (hf : Injective f)
    (p : MvPolynomial σ K) : rename f p = 0 ↔ p = 0 :=
  ⟨fun h ↦ MvPolynomial.rename_injective f hf (by simpa using h), fun h ↦ by simp [h]⟩

theorem allDegARev_ne_zero_of_allDegDisc_ne_zero {P : MvPolynomial (Vertex 4) K}
    (hΔ : allDegDisc P ≠ 0) : allDegARev P ≠ 0 := by
  intro h0
  have hα : allDegAlpha P = 0 := by
    have hd := congrArg (pderiv (3 : Fin 4)) h0
    have hnot3 (G : MvPolynomial (Fin 3) K) : pderiv (3 : Fin 4) (midLowR4 G) = 0 := by
      rw [midLowR4]
      induction G using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i ih =>
        simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih]
        have hne : (Fin.castSucc i : Fin 4) ≠ 3 := (Fin.castSucc_lt_last i).ne
        simp [Pi.single_eq_of_ne hne]
    simp only [allDegARev, map_add, Derivation.leibniz, pderiv_X, smul_eq_mul, hnot3,
      Pi.single_eq_same, map_zero, mul_zero, mul_one, add_zero] at hd
    exact (rename_eq_zero_iff_inj (Fin.castSucc_injective 3) _).mp hd
  have hβ : allDegBeta P = 0 := by
    simp only [allDegARev, hα, midLowR4, map_zero, zero_mul, zero_add] at h0
    exact (rename_eq_zero_iff_inj (Fin.castSucc_injective 3) _).mp h0
  apply hΔ
  simp [allDegDisc, hα, hβ]

/-- Forward polynomial homomorphism `R4 K →+* FF4 K` sending `(X 0, X 1, X 2, X 3) ↦ (X 1, X 2, X 3, φ)`. -/
def allDegFwdHom (P : MvPolynomial (Vertex 4) K) : R4 K →+* FF4 K :=
  eval₂Hom constFF4 ![toFF4 (X 1), toFF4 (X 2), toFF4 (X 3), allDegPhi P]

/-- Backward polynomial homomorphism `R4 K →+* FF4 K` sending `(X 0, X 1, X 2, X 3) ↦ (ψ, X 0, X 1, X 2)`. -/
def allDegBwdHom (P : MvPolynomial (Vertex 4) K) : R4 K →+* FF4 K :=
  eval₂Hom constFF4 ![allDegPsi P, toFF4 (X 0), toFF4 (X 1), toFF4 (X 2)]

private theorem allDegFwdHom_midLowR4 (P : MvPolynomial (Vertex 4) K) (G : MvPolynomial (Fin 3) K) :
    allDegFwdHom P (midLowR4 G) = toFF4 (midHighR4 G) := by
  rw [allDegFwdHom, midLowR4, midHighR4, eval₂Hom_rename]
  have h1 : toFF4 (rename Fin.succ G) = eval₂ constFF4 (fun i : Fin 3 ↦ toFF4 (X i.succ)) G := by
    rw [rename_eq_eval₂, toFF4, hom_eval₂]
    rfl
  rw [h1]
  have hfun : ![toFF4 (X 1), toFF4 (X 2), toFF4 (X 3), allDegPhi P] ∘ (Fin.castSucc : Fin 3 → Fin 4) =
      fun i : Fin 3 ↦ toFF4 (X i.succ) := by
    funext i; fin_cases i <;> rfl
  change eval₂ constFF4 (![toFF4 (X 1), toFF4 (X 2), toFF4 (X 3), allDegPhi P] ∘ Fin.castSucc) G = _
  rw [hfun]

private theorem allDegBwdHom_midHighR4 (P : MvPolynomial (Vertex 4) K) (G : MvPolynomial (Fin 3) K) :
    allDegBwdHom P (midHighR4 G) = toFF4 (midLowR4 G) := by
  rw [allDegBwdHom, midHighR4, midLowR4, eval₂Hom_rename]
  have h1 : toFF4 (rename Fin.castSucc G) =
      eval₂ constFF4 (fun i : Fin 3 ↦ toFF4 (X i.castSucc)) G := by
    rw [rename_eq_eval₂, toFF4, hom_eval₂]
    rfl
  rw [h1]
  have hfun : ![allDegPsi P, toFF4 (X 0), toFF4 (X 1), toFF4 (X 2)] ∘ (Fin.succ : Fin 3 → Fin 4) =
      fun i : Fin 3 ↦ toFF4 (X i.castSucc) := by
    funext i; fin_cases i <;> rfl
  change eval₂ constFF4 (![allDegPsi P, toFF4 (X 0), toFF4 (X 1), toFF4 (X 2)] ∘ Fin.succ) G = _
  rw [hfun]

theorem allDegFwdHom_ARev {P : MvPolynomial (Vertex 4) K} (hΔ : allDegDisc P ≠ 0) :
    allDegFwdHom P (allDegARev P) = - toFF4 (midHighR4 (allDegDisc P)) / toFF4 (allDegA P) := by
  have hA : toFF4 (allDegA P) ≠ 0 :=
    (toFF4_ne_zero_iff _).mpr (allDegA_ne_zero_of_allDegDisc_ne_zero hΔ)
  rw [allDegARev, map_add, map_mul, allDegFwdHom_midLowR4, allDegFwdHom_midLowR4]
  have hX3 : allDegFwdHom P (X 3) = allDegPhi P := by simp [allDegFwdHom]
  rw [hX3, allDegPhi, allDegA, allDegB, allDegDisc]
  change toFF4 (midHighR4 (allDegAlpha P)) *
      (-toFF4 (midHighR4 (allDegBeta P) * X 0 + midHighR4 (allDegDelta P)) /
        toFF4 (midHighR4 (allDegAlpha P) * X 0 + midHighR4 (allDegGamma P))) +
      toFF4 (midHighR4 (allDegBeta P)) =
    -toFF4 (midHighR4 (allDegAlpha P * allDegDelta P - allDegBeta P * allDegGamma P)) /
      toFF4 (midHighR4 (allDegAlpha P) * X 0 + midHighR4 (allDegGamma P))
  have hA' : toFF4 (midHighR4 (allDegAlpha P) * X 0 + midHighR4 (allDegGamma P)) ≠ 0 := hA
  field_simp [hA']
  simp only [midHighR4, map_add, map_sub, map_mul]
  ring

theorem allDegBwdHom_A {P : MvPolynomial (Vertex 4) K} (hΔ : allDegDisc P ≠ 0) :
    allDegBwdHom P (allDegA P) = - toFF4 (midLowR4 (allDegDisc P)) / toFF4 (allDegARev P) := by
  have hAR : toFF4 (allDegARev P) ≠ 0 :=
    (toFF4_ne_zero_iff _).mpr (allDegARev_ne_zero_of_allDegDisc_ne_zero hΔ)
  rw [allDegA]
  change allDegBwdHom P (midHighR4 (allDegAlpha P) * X 0 + midHighR4 (allDegGamma P)) = _
  rw [map_add, map_mul, allDegBwdHom_midHighR4, allDegBwdHom_midHighR4]
  have hX0 : allDegBwdHom P (X 0) = allDegPsi P := by simp [allDegBwdHom]
  rw [hX0, allDegPsi, allDegARev, allDegBRev, allDegDisc]
  have hAR' : toFF4 (midLowR4 (allDegAlpha P) * X 3 + midLowR4 (allDegBeta P)) ≠ 0 := hAR
  field_simp [hAR']
  simp only [midLowR4, map_add, map_sub, map_mul]
  ring

private theorem allDegFwdHom_BRev {P : MvPolynomial (Vertex 4) K} (hΔ : allDegDisc P ≠ 0) :
    allDegFwdHom P (allDegBRev P) =
      toFF4 (midHighR4 (allDegDisc P)) * toFF4 (X 0) / toFF4 (allDegA P) := by
  have hA : toFF4 (allDegA P) ≠ 0 :=
    (toFF4_ne_zero_iff _).mpr (allDegA_ne_zero_of_allDegDisc_ne_zero hΔ)
  rw [allDegBRev, map_add, map_mul, allDegFwdHom_midLowR4, allDegFwdHom_midLowR4]
  have hX3 : allDegFwdHom P (X 3) = allDegPhi P := by simp [allDegFwdHom]
  rw [hX3, allDegPhi, allDegA, allDegB, allDegDisc]
  change toFF4 (midHighR4 (allDegGamma P)) *
      (-toFF4 (midHighR4 (allDegBeta P) * X 0 + midHighR4 (allDegDelta P)) /
        toFF4 (midHighR4 (allDegAlpha P) * X 0 + midHighR4 (allDegGamma P))) +
      toFF4 (midHighR4 (allDegDelta P)) =
    toFF4 (midHighR4 (allDegAlpha P * allDegDelta P - allDegBeta P * allDegGamma P)) * toFF4 (X 0) /
      toFF4 (midHighR4 (allDegAlpha P) * X 0 + midHighR4 (allDegGamma P))
  have hA' : toFF4 (midHighR4 (allDegAlpha P) * X 0 + midHighR4 (allDegGamma P)) ≠ 0 := hA
  field_simp [hA']
  simp only [midHighR4, map_add, map_sub, map_mul]
  ring

private theorem allDegBwdHom_B {P : MvPolynomial (Vertex 4) K} (hΔ : allDegDisc P ≠ 0) :
    allDegBwdHom P (allDegB P) =
      toFF4 (midLowR4 (allDegDisc P)) * toFF4 (X 3) / toFF4 (allDegARev P) := by
  have hAR : toFF4 (allDegARev P) ≠ 0 :=
    (toFF4_ne_zero_iff _).mpr (allDegARev_ne_zero_of_allDegDisc_ne_zero hΔ)
  rw [allDegB]
  change allDegBwdHom P (midHighR4 (allDegBeta P) * X 0 + midHighR4 (allDegDelta P)) = _
  rw [map_add, map_mul, allDegBwdHom_midHighR4, allDegBwdHom_midHighR4]
  have hX0 : allDegBwdHom P (X 0) = allDegPsi P := by simp [allDegBwdHom]
  rw [hX0, allDegPsi, allDegARev, allDegBRev, allDegDisc]
  have hAR' : toFF4 (midLowR4 (allDegAlpha P) * X 3 + midLowR4 (allDegBeta P)) ≠ 0 := hAR
  field_simp [hAR']
  simp only [midLowR4, map_add, map_sub, map_mul]
  ring

theorem allDegFwdHom_injective {P : MvPolynomial (Vertex 4) K} (hΔ : allDegDisc P ≠ 0) :
    Injective (allDegFwdHom P) := by
  -- Show `allDegFwdHom P p = 0 → p = 0` by applying `allDegBwdHom` after clearing denominators!
  -- Actually even simpler: lift `allDegBwdHom` on the localization or prove `allDegFwdHom` is
  -- injective via `allDegBwdHom`! First prove `allDegFwdHom` has a left inverse on `allDegFwdHom`!
  -- Wait: use `Localization.Away (allDegARev P)`? Even simpler: clear `A^d` directly via
  -- homogenization / `IsFractionRing.lift` once we show `allDegFwdHom p = 0 → p = 0`!
  -- Better: clear the denominator `allDegA P` in `allDegFwdHom P p = 0` and apply `allDegBwdHom P`!
  intro p q hpq
  suffices h0 : ∀ r : R4 K, allDegFwdHom P r = 0 → r = 0 by
    exact sub_eq_zero.mp (h0 (p - q) (by rw [map_sub, hpq, sub_self]))
  intro r hr
  -- Write `allDegA P ^ d * allDegFwdHom P r = toFF4 R` for explicit `R : R4 K`.
  have hA : toFF4 (allDegA P) ≠ 0 :=
    (toFF4_ne_zero_iff _).mpr (allDegA_ne_zero_of_allDegDisc_ne_zero hΔ)
  have hAR : toFF4 (allDegARev P) ≠ 0 :=
    (toFF4_ne_zero_iff _).mpr (allDegARev_ne_zero_of_allDegDisc_ne_zero hΔ)
  have hΔlow : toFF4 (midLowR4 (allDegDisc P)) ≠ 0 :=
    (toFF4_ne_zero_iff _).mpr ((rename_eq_zero_iff_inj (Fin.castSucc_injective 3) _).not.mpr hΔ)
  -- Define cleared polynomial substitution `clearFwd r ∈ R4 K` satisfying
  -- `toFF4 (clearFwd r) = toFF4 (allDegA P) ^ r.totalDegree * allDegFwdHom P r`
  -- AND `allDegBwdHom P (clearFwd r) = (allDegBwdHom P (allDegA P)) ^ r.totalDegree * toFF4 r`!
  have hclear : ∀ s : R4 K, ∃ (d : ℕ) (R : R4 K),
      toFF4 R = toFF4 (allDegA P) ^ d * allDegFwdHom P s ∧
      allDegBwdHom P R = allDegBwdHom P (allDegA P) ^ d * toFF4 s := by
    intro s
    induction s using MvPolynomial.induction_on with
    | C c =>
      refine ⟨0, C c, by simp [allDegFwdHom, constFF4], by simp [allDegBwdHom, constFF4]⟩
    | add p₁ p₂ ih₁ ih₂ =>
      obtain ⟨d₁, R₁, h₁, hb₁⟩ := ih₁
      obtain ⟨d₂, R₂, h₂, hb₂⟩ := ih₂
      refine ⟨d₁ + d₂, allDegA P ^ d₂ * R₁ + allDegA P ^ d₁ * R₂, ?_, ?_⟩
      · simp only [map_add, map_mul, map_pow, h₁, h₂, pow_add]; ring
      · simp only [map_add, map_mul, map_pow, hb₁, hb₂, pow_add]; ring
    | mul_X p₁ i ih =>
      obtain ⟨d₁, R₁, h₁, hb₁⟩ := ih
      have hF0 : allDegFwdHom P (X 0) = toFF4 (X 1) := by simp [allDegFwdHom]
      have hF1 : allDegFwdHom P (X 1) = toFF4 (X 2) := by simp [allDegFwdHom]
      have hF2 : allDegFwdHom P (X 2) = toFF4 (X 3) := by simp [allDegFwdHom]
      have hF3 : allDegFwdHom P (X 3) = allDegPhi P := by simp [allDegFwdHom]
      have hB1 : allDegBwdHom P (X 1) = toFF4 (X 0) := by simp [allDegBwdHom]
      have hB2 : allDegBwdHom P (X 2) = toFF4 (X 1) := by simp [allDegBwdHom]
      have hB3 : allDegBwdHom P (X 3) = toFF4 (X 2) := by simp [allDegBwdHom]
      fin_cases i
      · refine ⟨d₁, R₁ * X 1, ?_, ?_⟩
        · change toFF4 (R₁ * X 1) = toFF4 (allDegA P) ^ d₁ * (allDegFwdHom P (p₁ * X 0))
          rw [map_mul, map_mul, h₁, hF0]; ring
        · change allDegBwdHom P (R₁ * X 1) = allDegBwdHom P (allDegA P) ^ d₁ * toFF4 (p₁ * X 0)
          rw [map_mul, map_mul, hb₁, hB1]; ring
      · refine ⟨d₁, R₁ * X 2, ?_, ?_⟩
        · change toFF4 (R₁ * X 2) = toFF4 (allDegA P) ^ d₁ * (allDegFwdHom P (p₁ * X 1))
          rw [map_mul, map_mul, h₁, hF1]; ring
        · change allDegBwdHom P (R₁ * X 2) = allDegBwdHom P (allDegA P) ^ d₁ * toFF4 (p₁ * X 1)
          rw [map_mul, map_mul, hb₁, hB2]; ring
      · refine ⟨d₁, R₁ * X 3, ?_, ?_⟩
        · change toFF4 (R₁ * X 3) = toFF4 (allDegA P) ^ d₁ * (allDegFwdHom P (p₁ * X 2))
          rw [map_mul, map_mul, h₁, hF2]; ring
        · change allDegBwdHom P (R₁ * X 3) = allDegBwdHom P (allDegA P) ^ d₁ * toFF4 (p₁ * X 2)
          rw [map_mul, map_mul, hb₁, hB3]; ring
      · refine ⟨d₁ + 1, R₁ * (- allDegB P), ?_, ?_⟩
        · change toFF4 (R₁ * -allDegB P) = toFF4 (allDegA P) ^ (d₁ + 1) * (allDegFwdHom P (p₁ * X 3))
          rw [map_mul, map_neg, h₁, map_mul, hF3, allDegPhi, pow_succ]
          field_simp [hA]
        · change allDegBwdHom P (R₁ * -allDegB P) =
            allDegBwdHom P (allDegA P) ^ (d₁ + 1) * toFF4 (p₁ * X 3)
          rw [map_mul, map_neg, hb₁, map_mul, pow_succ, allDegBwdHom_A hΔ, allDegBwdHom_B hΔ]
          field_simp [hAR]
  obtain ⟨d, R, hR_fwd, hR_bwd⟩ := hclear r
  rw [hr, mul_zero] at hR_fwd
  have hR0 : R = 0 := toFF4_injective (by simpa using hR_fwd)
  rw [hR0, map_zero] at hR_bwd
  have hAd_ne : allDegBwdHom P (allDegA P) ^ d ≠ 0 := by
    rw [allDegBwdHom_A hΔ]
    exact pow_ne_zero d (div_ne_zero (neg_ne_zero.mpr hΔlow) hAR)
  have hto0 : toFF4 r = 0 := (mul_eq_zero.mp hR_bwd.symm).resolve_left hAd_ne
  exact toFF4_injective (by simpa using hto0)

/-- **All-degree injective shift field homomorphism `allDegShift : FF4 K →+* FF4 K`**
sending `(x₀, x₁, x₂, x₃) ↦ (x₁, x₂, x₃, φ(x₀, x₁, x₂, x₃))` whenever `allDegDisc P ≠ 0`. -/
def allDegShift {P : MvPolynomial (Vertex 4) K} (hΔ : allDegDisc P ≠ 0) : FF4 K →+* FF4 K :=
  IsFractionRing.lift (allDegFwdHom_injective hΔ)

theorem allDegShift_toFF4 {P : MvPolynomial (Vertex 4) K} (hΔ : allDegDisc P ≠ 0) (p : R4 K) :
    allDegShift hΔ (toFF4 p) = allDegFwdHom P p :=
  IsFractionRing.lift_algebraMap (allDegFwdHom_injective hΔ) p

theorem allDegShift_const {P : MvPolynomial (Vertex 4) K} (hΔ : allDegDisc P ≠ 0) (c : K) :
    allDegShift hΔ (constFF4 c) = constFF4 c := by
  change allDegShift hΔ (toFF4 (C c)) = constFF4 c
  rw [allDegShift_toFF4, allDegFwdHom, eval₂Hom_C]

/-- The generic lower 5-tuple `(x₀, x₁, x₂, x₃, φ)` in `FF4 K`. -/
def allDegLower5 (P : MvPolynomial (Vertex 4) K) : Fin 5 → FF4 K :=
  ![toFF4 (X 0), toFF4 (X 1), toFF4 (X 2), toFF4 (X 3), allDegPhi P]

/-- The generic upper 5-tuple `(x₁, x₂, x₃, φ, σ(φ))` in `FF4 K`. -/
def allDegUpper5 {P : MvPolynomial (Vertex 4) K} (hΔ : allDegDisc P ≠ 0) : Fin 5 → FF4 K :=
  ![toFF4 (X 1), toFF4 (X 2), toFF4 (X 3), allDegPhi P, allDegShift hΔ (allDegPhi P)]

/-- The generic 6-tuple `(x₀, x₁, x₂, x₃, φ, σ(φ))` in `FF4 K`. -/
def allDegTuple6 {P : MvPolynomial (Vertex 4) K} (hΔ : allDegDisc P ≠ 0) : Fin 6 → FF4 K :=
  ![toFF4 (X 0), toFF4 (X 1), toFF4 (X 2), toFF4 (X 3), allDegPhi P, allDegShift hΔ (allDegPhi P)]

theorem allDegShift_lower5 {P : MvPolynomial (Vertex 4) K} (hΔ : allDegDisc P ≠ 0) (i : Fin 5) :
    allDegShift hΔ (allDegLower5 P i) = allDegUpper5 hΔ i := by
  fin_cases i
  · simp [allDegLower5, allDegUpper5, allDegShift_toFF4, allDegFwdHom]
  · simp [allDegLower5, allDegUpper5, allDegShift_toFF4, allDegFwdHom]
  · simp [allDegLower5, allDegUpper5, allDegShift_toFF4, allDegFwdHom]
  · simp [allDegLower5, allDegUpper5, allDegShift_toFF4, allDegFwdHom]
  · simp [allDegLower5, allDegUpper5]

theorem allDegShift_eval_lower5 {P : MvPolynomial (Vertex 4) K} (hΔ : allDegDisc P ≠ 0)
    (G : MvPolynomial (Fin 5) K) :
    allDegShift hΔ (eval₂ constFF4 (allDegLower5 P) G) =
      eval₂ constFF4 (allDegUpper5 hΔ) G := by
  rw [hom_eval₂]
  have hc : (allDegShift hΔ).comp constFF4 = constFF4 :=
    RingHom.ext fun c ↦ allDegShift_const hΔ c
  have hv : (fun i : Fin 5 ↦ allDegShift hΔ (allDegLower5 P i)) = allDegUpper5 hΔ :=
    funext fun i ↦ allDegShift_lower5 hΔ i
  rw [hc, hv]

theorem eval_layerPoly_allDegLower5 {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P ≠ 0) :
    eval₂ constFF4 (allDegLower5 P) (layerPoly P) = 0 := by
  have hA : toFF4 (allDegA P) ≠ 0 :=
    (toFF4_ne_zero_iff _).mpr (allDegA_ne_zero_of_allDegDisc_ne_zero hΔ)
  rw [layerPoly_eq_allDegA_B hMA, eval₂_add, eval₂_mul, eval₂_rename, eval₂_rename, eval₂_X]
  have hcast (G : MvPolynomial (Fin 4) K) :
      eval₂ constFF4 (allDegLower5 P ∘ Fin.castSucc) G = toFF4 G := by
    have h1 : toFF4 G = eval₂ constFF4 (fun i : Fin 4 ↦ toFF4 (X i)) G := by
      conv_lhs => rw [← eval₂_C_X G]
      rw [toFF4, hom_eval₂]; rfl
    have hfun : allDegLower5 P ∘ (Fin.castSucc : Fin 4 → Fin 5) =
        fun i : Fin 4 ↦ toFF4 (X i) := by
      funext i; fin_cases i <;> rfl
    rw [h1, hfun]
  rw [hcast, hcast]
  change toFF4 (allDegA P) * (-toFF4 (allDegB P) / toFF4 (allDegA P)) + toFF4 (allDegB P) = 0
  field_simp [hA]; ring

theorem eval_layerPoly_allDegUpper5 {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P ≠ 0) :
    eval₂ constFF4 (allDegUpper5 hΔ) (layerPoly P) = 0 := by
  rw [← allDegShift_eval_lower5 hΔ, eval_layerPoly_allDegLower5 hMA hΔ, map_zero]

theorem eval_top4V_allDegLower5_ne_zero {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P ≠ 0) :
    eval₂ constFF4 (allDegLower5 P) (allDegLayerGrad P top4V) ≠ 0 := by
  rw [allDegLayerGrad_top4V hMA, eval₂_rename]
  have hcast : eval₂ constFF4 (allDegLower5 P ∘ Fin.castSucc) (allDegA P) = toFF4 (allDegA P) := by
    have h1 : toFF4 (allDegA P) = eval₂ constFF4 (fun i : Fin 4 ↦ toFF4 (X i)) (allDegA P) := by
      conv_lhs => rw [← eval₂_C_X (allDegA P)]
      rw [toFF4, hom_eval₂]; rfl
    have hfun : allDegLower5 P ∘ (Fin.castSucc : Fin 4 → Fin 5) =
        fun i : Fin 4 ↦ toFF4 (X i) := by
      funext i; fin_cases i <;> rfl
    rw [h1, hfun]
  rw [hcast]
  exact (toFF4_ne_zero_iff _).mpr (allDegA_ne_zero_of_allDegDisc_ne_zero hΔ)

theorem eval_top4V_allDegUpper5_ne_zero {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P ≠ 0) :
    eval₂ constFF4 (allDegUpper5 hΔ) (allDegLayerGrad P top4V) ≠ 0 := by
  rw [← allDegShift_eval_lower5 hΔ]
  exact map_ne_zero_of_mem_nonZeroDivisors _ (allDegShift hΔ).injective
    (mem_nonZeroDivisors_of_ne_zero (eval_top4V_allDegLower5_ne_zero hMA hΔ))

theorem eval_bot4V_allDegLower5_ne_zero {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P ≠ 0) :
    eval₂ constFF4 (allDegLower5 P) (allDegLayerGrad P bot4V) ≠ 0 := by
  rw [allDegLayerGrad_bot4V hMA, eval₂_add, eval₂_mul, eval₂_rename, eval₂_rename, eval₂_X]
  have hmid (G : MvPolynomial (Fin 3) K) :
      eval₂ constFF4 (allDegLower5 P ∘ midToFin5) G = toFF4 (midHighR4 G) := by
    rw [midHighR4, rename_eq_eval₂, toFF4, hom_eval₂]
    have hfun : allDegLower5 P ∘ midToFin5 =
        (algebraMap (R4 K) (FF4 K)) ∘ (X ∘ (Fin.succ : Fin 3 → Fin 4)) := by
      funext i; fin_cases i <;> rfl
    change eval₂ constFF4 (allDegLower5 P ∘ midToFin5) G =
      eval₂ constFF4 ((algebraMap (R4 K) (FF4 K)) ∘ (X ∘ Fin.succ)) G
    rw [hfun]
  rw [hmid, hmid]
  have hA : toFF4 (allDegA P) ≠ 0 :=
    (toFF4_ne_zero_iff _).mpr (allDegA_ne_zero_of_allDegDisc_ne_zero hΔ)
  have hΔhigh : toFF4 (midHighR4 (allDegDisc P)) ≠ 0 :=
    (toFF4_ne_zero_iff _).mpr ((rename_eq_zero_iff_inj (Fin.succ_injective 3) _).not.mpr hΔ)
  have heq : toFF4 (midHighR4 (allDegAlpha P)) * allDegLower5 P 4 +
      toFF4 (midHighR4 (allDegBeta P)) =
      - toFF4 (midHighR4 (allDegDisc P)) / toFF4 (allDegA P) := by
    change toFF4 (midHighR4 (allDegAlpha P)) *
        (-toFF4 (allDegB P) / toFF4 (allDegA P)) +
        toFF4 (midHighR4 (allDegBeta P)) = _
    rw [allDegA, allDegB, allDegDisc]
    change toFF4 (midHighR4 (allDegAlpha P)) *
        (-toFF4 (midHighR4 (allDegBeta P) * X 0 + midHighR4 (allDegDelta P)) /
          toFF4 (midHighR4 (allDegAlpha P) * X 0 + midHighR4 (allDegGamma P))) +
        toFF4 (midHighR4 (allDegBeta P)) =
      -toFF4 (midHighR4 (allDegAlpha P * allDegDelta P - allDegBeta P * allDegGamma P)) /
        toFF4 (midHighR4 (allDegAlpha P) * X 0 + midHighR4 (allDegGamma P))
    have hA' : toFF4 (midHighR4 (allDegAlpha P) * X 0 + midHighR4 (allDegGamma P)) ≠ 0 := hA
    field_simp [hA']
    simp only [midHighR4, map_add, map_sub, map_mul]
    ring
  rw [heq]
  exact div_ne_zero (neg_ne_zero.mpr hΔhigh) hA

end AllDegShift

/-! ## 2. All-degree first-jet identities over an abstract extension field `L` -/

section AllDegFirstJetAbstract

variable {K L : Type*} [Field K] [Field L]

private def initU6A (x : Fin 6 → L) : ℕ → L
  | 0 => x 0
  | 1 => x 1
  | 2 => x 2
  | 3 => x 3
  | _ => 0

private def lower5A (x : Fin 6 → L) : Fin 5 → L := ![x 0, x 1, x 2, x 3, x 4]
private def upper5A (x : Fin 6 → L) : Fin 5 → L := ![x 1, x 2, x 3, x 4, x 5]

private def delCoordA (i : Fin 5) (M : Vertex 5) : Vertex 4 := fun k ↦ M (Fin.succAbove i k)

private theorem insertNth_delCoordA {i : Fin 5} {M : Vertex 5} {b : Bool} (h : M i = b) :
    Fin.insertNth (α := fun _ ↦ Bool) i b (delCoordA i M) = M := by
  funext k
  obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove i k
  · simpa using h.symm
  · simp [delCoordA]

private theorem insertNth_eq_iff_delCoordA {i : Fin 5} {b : Bool} {v : Vertex 4} {M : Vertex 5} :
    Fin.insertNth (α := fun _ ↦ Bool) i b v = M ↔ M i = b ∧ v = delCoordA i M := by
  constructor
  · rintro rfl; exact ⟨by simp, by funext k; simp [delCoordA]⟩
  · rintro ⟨h1, rfl⟩; exact insertNth_delCoordA h1

private theorem weight_insertNth_false_topA (j : Fin 5) :
    weight (Fin.insertNth (α := fun _ ↦ Bool) j false top4V) = 4 := by
  revert j; decide

private theorem fin_insertNth_castSucc_succ_eqA (v : Vertex 4) (n : Fin 4) (hvn : v n = false) :
    Fin.insertNth (α := fun _ ↦ Bool) n.castSucc true v n.succ = false := by
  revert v n hvn; decide

private theorem delCoordA_succ_insertNth_castSucc (v : Vertex 4) (n : Fin 4) (hvn : v n = false) :
    delCoordA n.succ (Fin.insertNth (α := fun _ ↦ Bool) n.castSucc true v) = insert4V n v := by
  revert v n hvn; decide

private theorem succAbove_castSucc_selfA (n : Fin 4) : Fin.succAbove n.castSucc n = n.succ := by
  revert n; decide

private theorem succAbove_succ_selfA (n : Fin 4) : Fin.succAbove n.succ n = n.castSucc := by
  revert n; decide

private theorem succAbove_castSucc_eq_succA (n k : Fin 4) (hkn : k ≠ n) :
    Fin.succAbove n.castSucc k = Fin.succAbove n.succ k := by
  revert n k hkn; decide

private theorem insertNth_true_lagW3A (i : Fin 5) (k : Fin 4) :
    Fin.insertNth (α := fun _ ↦ Bool) i true (lagW3 k) =
      Fin.insertNth (α := fun _ ↦ Bool) (Fin.succAbove i k) false top4V := by
  revert i k; decide

private theorem exists_single4V_of_weight_oneA (v : Vertex 4) (hw : weight v = 1) :
    ∃ n : Fin 4, v = single4V n := by
  revert v hw; decide

private theorem exists_pair_of_weight_twoA (v : Vertex 4) (hw : weight v = 2) :
    ∃ i j : Fin 4, i ≠ j ∧ v = insert4V j (single4V i) := by
  revert v hw; decide

private theorem exists_lagW3_of_weight_threeA (v : Vertex 4) (hw : weight v = 3) :
    ∃ n : Fin 4, v = lagW3 n := by
  revert v hw; decide

private theorem eq_lagW3_of_not_le_twoA (v : Vertex 4) (n : Fin 4)
    (hvn : v n = false) (hw : ¬ weight v ≤ 2) : v = lagW3 n := by
  revert v n hvn hw; decide

private theorem initU6A_eq_lower5A (x : Fin 6 → L) (k : Fin 5) (hk : k.val < 4) :
    initU6A x k.val = lower5A x k := by
  fin_cases k <;> first | rfl | exact absurd hk (by decide)

private theorem initU6A_eq_upper5A (x : Fin 6 → L) (k : Fin 5) (hk : k.val < 4) :
    (if 1 + k.val < 4 then initU6A x (1 + k.val)
      else if 1 + k.val = 4 then x 4 else 0) = upper5A x k := by
  fin_cases k <;> first | rfl | exact absurd hk (by decide)

private theorem notMem_vars_pderiv_of_degreeOf_le_one {σ : Type*} [DecidableEq σ]
    {P : MvPolynomial σ K} {v : σ} (h : P.degreeOf v ≤ 1) : v ∉ (pderiv v P).vars := by
  intro hmem
  have hpos : (pderiv v P).degreeOf v ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hmem
  obtain ⟨m, hm, hmv⟩ : ∃ m ∈ (pderiv v P).support, 0 < m v := by
    have hne : (pderiv v P).support.Nonempty := by
      refine Finset.nonempty_iff_ne_empty.mpr ?_
      intro hemp
      apply hpos
      rw [degreeOf_eq_sup, hemp]; rfl
    obtain ⟨m, hm, hsup⟩ := Finset.exists_mem_eq_sup (pderiv v P).support hne (fun m ↦ m v)
    refine ⟨m, hm, Nat.pos_of_ne_zero ?_⟩
    rw [degreeOf_eq_sup, hsup] at hpos; exact hpos
  have hc : (pderiv v P).coeff m ≠ 0 := mem_support_iff.mp hm
  rw [coeff_pderiv] at hc
  have hPne : P.coeff (m + Finsupp.single v 1) ≠ 0 := left_ne_zero_of_mul hc
  have hle := (monomial_le_degreeOf v (mem_support_iff.mpr hPne)).trans h
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
  omega

private theorem slope4_map_update_top4V_allDeg (f : K →+* L) {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (y : Fin 5 → L) :
    slope4 (polyFn (map f P)) (update (fun v : Vertex 4 ↦ y (weightFin5 v)) top4V 0) =
      eval₂ f y (allDegLayerGrad P top4V) := by
  have hd : (map f P).degreeOf top4V ≤ 1 := BaseChange4.degreeOf_map_le_one f hMA top4V
  rw [slope4, polyFn, polyFn,
    eval_update_of_degreeOf_le_one hd _ 1, eval_update_of_degreeOf_le_one hd _ 0]
  simp only [one_mul, zero_mul, zero_add, add_sub_cancel_right]
  rw [pderiv_map, eval_map]
  have hnot : top4V ∉ (pderiv top4V P).vars := notMem_vars_pderiv_of_degreeOf_le_one (hMA top4V)
  have hindep :
      eval₂ f (update (fun v ↦ y (weightFin5 v)) top4V 0) (pderiv top4V P) =
        eval₂ f (fun v ↦ y (weightFin5 v)) (pderiv top4V P) := by
    have hnotL : top4V ∉ (map f (pderiv top4V P)).vars := by
      intro hmem
      have hdegL : (map f (pderiv top4V P)).degreeOf top4V ≠ 0 :=
        mem_vars_iff_degreeOf_ne_zero.mp hmem
      have hle : (map f (pderiv top4V P)).degreeOf top4V ≤ (pderiv top4V P).degreeOf top4V := by
        classical
        rw [degreeOf_eq_sup, degreeOf_eq_sup]
        refine Finset.sup_le fun m hm ↦ ?_
        have hm' : m ∈ (pderiv top4V P).support := mem_support_iff.mpr fun h0 ↦
          mem_support_iff.mp hm (by rw [coeff_map, h0, map_zero])
        exact Finset.le_sup (f := fun s : Vertex 4 →₀ ℕ ↦ s top4V) hm'
      have hdeg0 : (pderiv top4V P).degreeOf top4V = 0 := by
        by_contra hne; exact hnot (mem_vars_iff_degreeOf_ne_zero.mpr hne)
      omega
    rw [← eval_map, ← eval_map]
    exact CubeType.eval_update_of_notMem_vars hnotL (fun v ↦ y (weightFin5 v)) 0
  rw [hindep, allDegLayerGrad, layerPoly, eval₂_rename]
  rfl

private theorem solve4_map_update_top4V_allDeg (f : K →+* L) {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (y : Fin 5 → L)
    (hs : eval₂ f y (allDegLayerGrad P top4V) ≠ 0)
    (hzero : eval₂ f y (layerPoly P) = 0) :
    solve4 (polyFn (map f P)) (update (fun v : Vertex 4 ↦ y (weightFin5 v)) top4V 0) = y 4 := by
  have hs' : slope4 (polyFn (map f P))
      (update (fun v : Vertex 4 ↦ y (weightFin5 v)) top4V 0) ≠ 0 := by
    rw [slope4_map_update_top4V_allDeg f hMA y]; exact hs
  have hma : MultiAffine4 (polyFn (map f P)) :=
    multiAffine4_polyFn (BaseChange4.degreeOf_map_le_one f hMA)
  symm
  rw [← solve4_spec hma _ hs', update_idem]
  have hupd : update (fun v : Vertex 4 ↦ y (weightFin5 v)) top4V (y 4) =
      fun v ↦ y (weightFin5 v) := by
    funext v
    by_cases hv : v = top4V
    · subst hv; simp
    · exact update_of_ne hv _ _
  rw [hupd, polyFn, eval_map]
  have hl : eval₂ f (fun v ↦ y (weightFin5 v)) P = eval₂ f y (layerPoly P) := by
    rw [layerPoly, eval₂_rename]; rfl
  rw [hl, hzero]

private theorem lowerProfile_initU6A (x : Fin 6 → L) :
    LayeredBackground.lowerProfile (initU6A x) =
      update (fun v : Vertex 4 ↦ lower5A x (weightFin5 v)) top4V 0 := by
  funext v
  by_cases hv : v = top4V
  · subst hv
    have hw : weight (top4V : Vertex 4) = 4 := by decide
    simp [LayeredBackground.lowerProfile, hw]
  · rw [update_of_ne hv]
    have hlt : weight v < 4 := by
      have hle := Cube.CountingCompletion.weight_le v
      have hne : weight v ≠ 4 := fun h4 ↦ hv ((Cube.CountingCompletion.weight_eq_dimension v).mp h4)
      omega
    simp only [LayeredBackground.lowerProfile, hlt, ite_true]
    exact initU6A_eq_lower5A x (weightFin5 v) hlt

private theorem upperProfile_initU6A (f : K →+* L) {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (x : Fin 6 → L)
    (hA0 : eval₂ f (lower5A x) (allDegLayerGrad P top4V) ≠ 0)
    (hF0 : eval₂ f (lower5A x) (layerPoly P) = 0) :
    LayeredBackground.upperProfile (polyFn (map f P)) (initU6A x) =
      update (fun v : Vertex 4 ↦ upper5A x (weightFin5 v)) top4V 0 := by
  have hsol : solve4 (polyFn (map f P)) (LayeredBackground.lowerProfile (initU6A x)) = x 4 := by
    rw [lowerProfile_initU6A]
    exact solve4_map_update_top4V_allDeg f hMA (lower5A x) hA0 hF0
  funext v
  by_cases hv : v = top4V
  · subst hv
    have hw : weight (top4V : Vertex 4) = 4 := by decide
    simp [LayeredBackground.upperProfile, hw]
  · rw [update_of_ne hv]
    have hlt : weight v < 4 := by
      have hle := Cube.CountingCompletion.weight_le v
      have hne : weight v ≠ 4 := fun h4 ↦ hv ((Cube.CountingCompletion.weight_eq_dimension v).mp h4)
      omega
    simp only [LayeredBackground.upperProfile, hsol]
    exact initU6A_eq_upper5A x (weightFin5 v) hlt

private theorem fill4_initU6A_lower (f : K →+* L) {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (x : Fin 6 → L)
    (hA0 : eval₂ f (lower5A x) (allDegLayerGrad P top4V) ≠ 0)
    (hF0 : eval₂ f (lower5A x) (layerPoly P) = 0)
    (j : Fin 5) (v : Vertex 4) :
    fill4 (polyFn (map f P)) (LayeredBackground.initial (initU6A x))
      (Fin.insertNth j false v) = lower5A x (weightFin5 v) := by
  have hsol : solve4 (polyFn (map f P)) (LayeredBackground.lowerProfile (initU6A x)) = x 4 := by
    rw [lowerProfile_initU6A]
    exact solve4_map_update_top4V_allDeg f hMA (lower5A x) hA0 hF0
  by_cases hv : v = top4V
  · subst hv
    have hne : Fin.insertNth j false top4V ≠ top5V := fun h ↦ by
      have := (insertNth_eq_top5_iff j false top4V).mp h; simp at this
    rw [fill4, update_of_ne hne, ext1_lowerTop, lowerVal4, LayeredBackground.lower4_initial, hsol]
    rfl
  · have hlt : weight (Fin.insertNth j false v) < 4 := lower4_of_ne_top j hv
    rw [fill4_extends _ _ ⟨_, hlt⟩]
    have hw : weight (Fin.insertNth j false v) = weight v := by
      simp [Cube.CountingCompletion.weight_insertNth]
    have hvlt : (weightFin5 v).val < 4 := by change weight v < 4; omega
    simp only [LayeredBackground.initial, hw]
    exact initU6A_eq_lower5A x (weightFin5 v) hvlt

private theorem fill4_initU6A_upper (f : K →+* L) {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (x : Fin 6 → L)
    (hA0 : eval₂ f (lower5A x) (allDegLayerGrad P top4V) ≠ 0)
    (hF0 : eval₂ f (lower5A x) (layerPoly P) = 0)
    (hA1 : eval₂ f (upper5A x) (allDegLayerGrad P top4V) ≠ 0)
    (hF1 : eval₂ f (upper5A x) (layerPoly P) = 0)
    (i : Fin 5) (v : Vertex 4) :
    fill4 (polyFn (map f P)) (LayeredBackground.initial (initU6A x))
      (Fin.insertNth i true v) = upper5A x (weightFin5 v) := by
  have hsol0 : solve4 (polyFn (map f P)) (LayeredBackground.lowerProfile (initU6A x)) = x 4 := by
    rw [lowerProfile_initU6A]
    exact solve4_map_update_top4V_allDeg f hMA (lower5A x) hA0 hF0
  have hsol1 : solve4 (polyFn (map f P))
      (LayeredBackground.upperProfile (polyFn (map f P)) (initU6A x)) = x 5 := by
    rw [upperProfile_initU6A f hMA x hA0 hF0]
    exact solve4_map_update_top4V_allDeg f hMA (upper5A x) hA1 hF1
  by_cases hv : v = top4V
  · subst hv
    have htop : Fin.insertNth i true top4V = top5V :=
      (insertNth_eq_top5_iff i true top4V).mpr ⟨rfl, rfl⟩
    rw [htop, fill4, update_self, top4, LayeredBackground.upper4_initial, hsol1]
    rfl
  · have hne : Fin.insertNth i true v ≠ top5V := fun h ↦
      hv ((insertNth_eq_top5_iff i true v).mp h).2
    rw [fill4, update_of_ne hne]
    have hw : weight (Fin.insertNth i true v) = 1 + weight v := by
      simp [Cube.CountingCompletion.weight_insertNth]
    have hlt : weight v < 4 := by
      have hle := Cube.CountingCompletion.weight_le v
      have hne4 : weight v ≠ 4 := fun h4 ↦ hv ((Cube.CountingCompletion.weight_eq_dimension v).mp h4)
      omega
    have hext : ext1 (polyFn (map f P)) (LayeredBackground.initial (initU6A x))
        (Fin.insertNth i true v) =
        if 1 + weight v < 4 then initU6A x (1 + weight v)
        else if 1 + weight v = 4 then x 4 else 0 := by
      by_cases hw3 : weight v = 3
      · have hw4 : weight (Fin.insertNth i true v) = 4 := by omega
        simp only [ext1, hw4, lt_self_iff_false, dite_false, ite_true, lowerVal4,
          LayeredBackground.lower4_initial, hsol0, hw3]
        simp
      · have hwlt : weight (Fin.insertNth i true v) < 4 := by omega
        have hlt1 : 1 + weight v < 4 := by omega
        simp only [ext1, dite_true, LayeredBackground.initial, hw, hlt1, ite_true]
    rw [hext]
    exact initU6A_eq_upper5A x (weightFin5 v) hlt

private def gNormA (f : K →+* L) (P : MvPolynomial (Vertex 4) K) (x : Fin 6 → L) (v : Vertex 4) : L :=
  eval₂ f (lower5A x) (allDegLayerGrad P v) / eval₂ f (lower5A x) (allDegLayerGrad P top4V)

private def hNormA (f : K →+* L) (P : MvPolynomial (Vertex 4) K) (x : Fin 6 → L) (v : Vertex 4) : L :=
  eval₂ f (upper5A x) (allDegLayerGrad P v) / eval₂ f (upper5A x) (allDegLayerGrad P top4V)

private def cJetA (f : K →+* L) (P : MvPolynomial (Vertex 4) K) (x : Fin 6 → L)
    (i : Fin 5) (M : Vertex 5) : L :=
  -(if M i = true then hNormA f P x (delCoordA i M) else 0) +
    ∑ k : Fin 4,
      if M (Fin.succAbove i k) = false then
        hNormA f P x (lagW3 k) * gNormA f P x (delCoordA (Fin.succAbove i k) M)
      else 0

/-- **All-degree first-jet agreement** at any regular layered completion `(x₀, …, x₅)` over an
extension field `L` of `K` (no total-degree bound on `P`!). -/
private theorem cJetA_eq [Infinite K] [Infinite L] (f : K →+* L)
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (x : Fin 6 → L)
    (hA0 : eval₂ f (lower5A x) (allDegLayerGrad P top4V) ≠ 0)
    (hF0 : eval₂ f (lower5A x) (layerPoly P) = 0)
    (hA1 : eval₂ f (upper5A x) (allDegLayerGrad P top4V) ≠ 0)
    (hF1 : eval₂ f (upper5A x) (layerPoly P) = 0)
    (M : InitialVertex 4) (i₁ i₂ : Fin 5) :
    cJetA f P x i₁ M.val = cJetA f P x i₂ M.val := by
  have hP_L : ∀ v, (map f P).degreeOf v ≤ 1 := BaseChange4.degreeOf_map_le_one f hMA
  have hc_L : Consistent5 (polyFn (map f P)) :=
    (BaseChange4.consistent5_map_iff f hMA).mpr hc
  have hl : slope4 (polyFn (map f P)) (LayeredBackground.lowerProfile (initU6A x)) ≠ 0 := by
    rw [lowerProfile_initU6A, slope4_map_update_top4V_allDeg f hMA (lower5A x)]; exact hA0
  have hu : slope4 (polyFn (map f P))
      (LayeredBackground.upperProfile (polyFn (map f P)) (initU6A x)) ≠ 0 := by
    rw [upperProfile_initU6A f hMA x hA0 hF0, slope4_map_update_top4V_allDeg f hMA (upper5A x)]
    exact hA1
  let a : InitialData 4 (PowerSeries L) := fun v ↦
    PowerSeries.C (initU6A x (weight v.val)) + if v = M then PowerSeries.X else 0
  have ha : ∀ v, PowerSeries.constantCoeff (a v) = initU6A x (weight v.val) := by
    intro v; simp only [a, map_add, PowerSeries.constantCoeff_C]; split_ifs <;> simp
  obtain ⟨s, hs_init, _, hs_jet⟩ :=
    LayeredBackground.exists_jet_tower hP_L hc_L (initU6A x) hl hu a ha
  have hforce (i : Fin 5) (b : Bool) : faceJetForcing (map f P) 1 s i b = 0 := by
    rw [faceJetForcing]
    have hpref : PolynomialJetTower.jetPrefix 1 (fun v ↦ s (Fin.insertNth i b v)) =
        fun v ↦ PowerSeries.C (PowerSeries.constantCoeff (s (Fin.insertNth i b v))) := by
      funext v; ext k; rw [PolynomialJetTower.coeff_prefix]
      cases k <;> simp
    rw [hpref]
    have hC : eval₂ PowerSeries.C
        (fun v ↦ PowerSeries.C (PowerSeries.constantCoeff (s (Fin.insertNth i b v)))) (map f P) =
        PowerSeries.C (eval (fun v ↦ PowerSeries.constantCoeff (s (Fin.insertNth i b v)))
          (map f P)) := by
      have h := hom_eval₂ (map f P) (RingHom.id L) PowerSeries.C
        (fun v ↦ PowerSeries.constantCoeff (s (Fin.insertNth i b v)))
      simpa only [RingHom.comp_id, eval₂_id] using h.symm
    rw [hC, PowerSeries.coeff_C, ite_eq_right (by decide)]
  have hs1_init (v : InitialVertex 4) :
      PowerSeries.coeff 1 (s v.val) = if v = M then 1 else 0 := by
    rw [hs_init v]
    simp only [a, map_add, PowerSeries.coeff_C, ite_eq_right (by decide : (1 : ℕ) ≠ 0), zero_add]
    split_ifs <;> simp
  have hs1_w4 (j : Fin 5) :
      PowerSeries.coeff 1 (s (Fin.insertNth j false top4V)) =
        if M.val j = false then - gNormA f P x (delCoordA j M.val) else 0 := by
    have heq := hs_jet 1 zero_lt_one j false
    rw [hforce j false, zero_add] at heq
    have hgrad (v : Vertex 4) :
        eval (fun w ↦ fill4 (polyFn (map f P)) (LayeredBackground.initial (initU6A x))
          (Fin.insertNth j false w)) (pderiv v (map f P)) =
          eval₂ f (lower5A x) (allDegLayerGrad P v) := by
      have hfun : (fun w ↦ fill4 (polyFn (map f P)) (LayeredBackground.initial (initU6A x))
          (Fin.insertNth j false w)) = fun w ↦ lower5A x (weightFin5 w) :=
        funext (fill4_initU6A_lower f hMA x hA0 hF0 j)
      rw [hfun, pderiv_map, eval_map, allDegLayerGrad, layerPoly, eval₂_rename]; rfl
    simp only [hgrad] at heq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V)] at heq
    have hrest :
        ∑ v ∈ Finset.univ.erase top4V,
            eval₂ f (lower5A x) (allDegLayerGrad P v) *
              PowerSeries.coeff 1 (s (Fin.insertNth j false v)) =
          if M.val j = false then eval₂ f (lower5A x) (allDegLayerGrad P (delCoordA j M.val)) else 0 := by
      by_cases hMj : M.val j = false
      · rw [ite_eq_left hMj]
        have hdel_ne : delCoordA j M.val ≠ top4V := by
          intro htop
          have hM4 := insertNth_delCoordA hMj
          rw [htop] at hM4
          have hw := congrArg weight hM4
          rw [weight_insertNth_false_topA] at hw
          exact absurd hw (ne_of_gt M.property)
        rw [Finset.sum_eq_single (delCoordA j M.val)]
        · have hlt := lower4_of_ne_top j hdel_ne
          have hM_eq : (⟨Fin.insertNth j false (delCoordA j M.val), hlt⟩ : InitialVertex 4) = M :=
            Subtype.ext (insertNth_delCoordA hMj)
          rw [show PowerSeries.coeff 1 (s (Fin.insertNth j false (delCoordA j M.val))) = 1 by
            simpa [hM_eq] using hs1_init ⟨_, hlt⟩, mul_one]
        · intro v hv hvd
          have hlt := lower4_of_ne_top j (Finset.mem_erase.mp hv).1
          have hneM : (⟨Fin.insertNth j false v, hlt⟩ : InitialVertex 4) ≠ M := fun hEq ↦
            hvd (insertNth_eq_iff_delCoordA.mp (congrArg Subtype.val hEq)).2
          rw [show PowerSeries.coeff 1 (s (Fin.insertNth j false v)) = 0 by
            simpa [hneM] using hs1_init ⟨_, hlt⟩, mul_zero]
        · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hdel_ne, Finset.mem_univ _⟩) hnot
      · rw [ite_eq_right hMj]
        apply Finset.sum_eq_zero
        intro v hv
        have hlt := lower4_of_ne_top j (Finset.mem_erase.mp hv).1
        have hneM : (⟨Fin.insertNth j false v, hlt⟩ : InitialVertex 4) ≠ M := fun hEq ↦
          hMj (insertNth_eq_iff_delCoordA.mp (congrArg Subtype.val hEq)).1
        rw [show PowerSeries.coeff 1 (s (Fin.insertNth j false v)) = 0 by
          simpa [hneM] using hs1_init ⟨_, hlt⟩, mul_zero]
    rw [hrest] at heq
    split_ifs at heq ⊢ with hMj
    · rw [gNormA]
      apply mul_left_cancel₀ hA0
      have hdiv := mul_div_cancel₀ (eval₂ f (lower5A x) (allDegLayerGrad P (delCoordA j M.val))) hA0
      linear_combination heq + hdiv
    · rw [add_zero] at heq
      exact (mul_eq_zero.mp heq).resolve_left hA0
  have hs1_top (i : Fin 5) : PowerSeries.coeff 1 (s top5V) = cJetA f P x i M.val := by
    have heq := hs_jet 1 zero_lt_one i true
    rw [hforce i true, zero_add] at heq
    have hgrad (v : Vertex 4) :
        eval (fun w ↦ fill4 (polyFn (map f P)) (LayeredBackground.initial (initU6A x))
          (Fin.insertNth i true w)) (pderiv v (map f P)) =
          eval₂ f (upper5A x) (allDegLayerGrad P v) := by
      have hfun : (fun w ↦ fill4 (polyFn (map f P)) (LayeredBackground.initial (initU6A x))
          (Fin.insertNth i true w)) = fun w ↦ upper5A x (weightFin5 w) :=
        funext (fill4_initU6A_upper f hMA x hA0 hF0 hA1 hF1 i)
      rw [hfun, pderiv_map, eval_map, allDegLayerGrad, layerPoly, eval₂_rename]; rfl
    simp only [hgrad] at heq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V)] at heq
    have htop5 : Fin.insertNth i true top4V = top5V :=
      (insertNth_eq_top5_iff i true top4V).mpr ⟨rfl, rfl⟩
    rw [htop5] at heq
    have hsplit :
        ∑ v ∈ Finset.univ.erase top4V,
            eval₂ f (upper5A x) (allDegLayerGrad P v) *
              PowerSeries.coeff 1 (s (Fin.insertNth i true v)) =
          (∑ v ∈ (Finset.univ.erase top4V).filter (fun v ↦ weight v < 3),
            eval₂ f (upper5A x) (allDegLayerGrad P v) *
              PowerSeries.coeff 1 (s (Fin.insertNth i true v))) +
          (∑ v ∈ (Finset.univ.erase top4V).filter (fun v ↦ ¬ weight v < 3),
            eval₂ f (upper5A x) (allDegLayerGrad P v) *
              PowerSeries.coeff 1 (s (Fin.insertNth i true v))) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hpart1 :
        ∑ v ∈ (Finset.univ.erase top4V).filter (fun v ↦ weight v < 3),
            eval₂ f (upper5A x) (allDegLayerGrad P v) *
              PowerSeries.coeff 1 (s (Fin.insertNth i true v)) =
          if M.val i = true then eval₂ f (upper5A x) (allDegLayerGrad P (delCoordA i M.val)) else 0 := by
      by_cases hMi : M.val i = true
      · rw [ite_eq_left hMi]
        have hdel_w : weight (delCoordA i M.val) < 3 := by
          have hw := congrArg weight (insertNth_delCoordA hMi)
          rw [Cube.CountingCompletion.weight_insertNth] at hw
          have hMlt := M.property; simp at hw; omega
        have hdel_ne : delCoordA i M.val ≠ top4V := by
          intro ht; rw [ht] at hdel_w; exact absurd hdel_w (by decide)
        rw [Finset.sum_eq_single (delCoordA i M.val)]
        · have hlt : weight (Fin.insertNth i true (delCoordA i M.val)) < 4 := by
            rw [insertNth_delCoordA hMi]; exact M.property
          have hM_eq : (⟨Fin.insertNth i true (delCoordA i M.val), hlt⟩ : InitialVertex 4) = M :=
            Subtype.ext (insertNth_delCoordA hMi)
          rw [show PowerSeries.coeff 1 (s (Fin.insertNth i true (delCoordA i M.val))) = 1 by
            simpa [hM_eq] using hs1_init ⟨_, hlt⟩, mul_one]
        · intro v hv hvd
          have hvlt : weight v < 3 := (Finset.mem_filter.mp hv).2
          have hlt : weight (Fin.insertNth i true v) < 4 := by
            rw [Cube.CountingCompletion.weight_insertNth]; simp; omega
          have hneM : (⟨Fin.insertNth i true v, hlt⟩ : InitialVertex 4) ≠ M := fun hEq ↦
            hvd (insertNth_eq_iff_delCoordA.mp (congrArg Subtype.val hEq)).2
          rw [show PowerSeries.coeff 1 (s (Fin.insertNth i true v)) = 0 by
            simpa [hneM] using hs1_init ⟨_, hlt⟩, mul_zero]
        · intro hnot
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hdel_ne, Finset.mem_univ _⟩,
            hdel_w⟩) hnot
      · rw [ite_eq_right hMi]
        apply Finset.sum_eq_zero
        intro v hv
        have hvlt : weight v < 3 := (Finset.mem_filter.mp hv).2
        have hlt : weight (Fin.insertNth i true v) < 4 := by
          rw [Cube.CountingCompletion.weight_insertNth]; simp; omega
        have hneM : (⟨Fin.insertNth i true v, hlt⟩ : InitialVertex 4) ≠ M := fun hEq ↦
          hMi (insertNth_eq_iff_delCoordA.mp (congrArg Subtype.val hEq)).1
        rw [show PowerSeries.coeff 1 (s (Fin.insertNth i true v)) = 0 by
          simpa [hneM] using hs1_init ⟨_, hlt⟩, mul_zero]
    have hfilt_w3 :
        (Finset.univ.erase top4V).filter (fun v : Vertex 4 ↦ ¬ weight v < 3) =
          Finset.univ.image lagW3 := by decide
    have hlag_inj : Injective lagW3 := by
      intro k₁ k₂ h; have h1 := congrFun h k₁; by_contra hne; simp [lagW3, hne] at h1
    have hpart2 :
        ∑ v ∈ (Finset.univ.erase top4V).filter (fun v ↦ ¬ weight v < 3),
            eval₂ f (upper5A x) (allDegLayerGrad P v) *
              PowerSeries.coeff 1 (s (Fin.insertNth i true v)) =
          ∑ k : Fin 4,
            eval₂ f (upper5A x) (allDegLayerGrad P (lagW3 k)) *
              (if M.val (Fin.succAbove i k) = false then
                - gNormA f P x (delCoordA (Fin.succAbove i k) M.val) else 0) := by
      rw [hfilt_w3, Finset.sum_image (fun a _ b _ h ↦ hlag_inj h)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [insertNth_true_lagW3A i k, hs1_w4]
    rw [hsplit, hpart1, hpart2] at heq
    apply mul_left_cancel₀ hA1
    have hcjet_mul :
        eval₂ f (upper5A x) (allDegLayerGrad P top4V) * cJetA f P x i M.val =
          -(if M.val i = true then eval₂ f (upper5A x) (allDegLayerGrad P (delCoordA i M.val)) else 0) +
          ∑ k : Fin 4,
            eval₂ f (upper5A x) (allDegLayerGrad P (lagW3 k)) *
              (if M.val (Fin.succAbove i k) = false then
                gNormA f P x (delCoordA (Fin.succAbove i k) M.val) else 0) := by
      rw [cJetA, mul_add, mul_neg, Finset.mul_sum]
      refine congrArg₂ (· + ·) ?_ ?_
      · refine congrArg Neg.neg ?_
        split_ifs
        · exact mul_div_cancel₀ _ hA1
        · simp
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        split_ifs
        · rw [hNormA, ← mul_assoc, mul_div_cancel₀ _ hA1]
        · simp
    rw [hcjet_mul]
    have hsum_neg :
        ∑ k : Fin 4,
            eval₂ f (upper5A x) (allDegLayerGrad P (lagW3 k)) *
              (if M.val (Fin.succAbove i k) = false then
                - gNormA f P x (delCoordA (Fin.succAbove i k) M.val) else 0) =
          - ∑ k : Fin 4,
            eval₂ f (upper5A x) (allDegLayerGrad P (lagW3 k)) *
              (if M.val (Fin.succAbove i k) = false then
                gNormA f P x (delCoordA (Fin.succAbove i k) M.val) else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs <;> ring
    rw [hsum_neg] at heq
    linear_combination heq
  rw [← hs1_top i₁, hs1_top i₂]

end AllDegFirstJetAbstract

/-! ## 3. All-degree dominant layer shift: all 32 derivatives nonzero & 32 bilinear identities -/

section AllDegDominantMain

variable {K : Type*} [Field K] [Infinite K]

omit [Infinite K] in
private theorem lower5A_allDegTuple6 {P : MvPolynomial (Vertex 4) K} (hΔ : allDegDisc P ≠ 0) :
    lower5A (allDegTuple6 hΔ) = allDegLower5 P := by
  funext i; fin_cases i <;> rfl

omit [Infinite K] in
private theorem upper5A_allDegTuple6 {P : MvPolynomial (Vertex 4) K} (hΔ : allDegDisc P ≠ 0) :
    upper5A (allDegTuple6 hΔ) = allDegUpper5 hΔ := by
  funext i; fin_cases i <;> rfl

omit [Infinite K] in
private theorem allDegShift_gNormA {P : MvPolynomial (Vertex 4) K} (hΔ : allDegDisc P ≠ 0)
    (v : Vertex 4) :
    allDegShift hΔ (gNormA constFF4 P (allDegTuple6 hΔ) v) =
      hNormA constFF4 P (allDegTuple6 hΔ) v := by
  simp only [gNormA, hNormA, lower5A_allDegTuple6, upper5A_allDegTuple6,
    map_div₀, allDegShift_eval_lower5]

private theorem hNormA_eq_lagW3_mul_gNormA {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P)) (hΔ : allDegDisc P ≠ 0)
    (v : Vertex 4) (hv : weight v ≤ 2) (n : Fin 4) (hvn : v n = false) :
    hNormA constFF4 P (allDegTuple6 hΔ) v =
      hNormA constFF4 P (allDegTuple6 hΔ) (lagW3 n) *
        gNormA constFF4 P (allDegTuple6 hΔ) (insert4V n v) := by
  have : Infinite (FF4 K) :=
    Infinite.of_injective (constFF4 (K := K)) (RingHom.injective (constFF4 (K := K)))
  let M_val : Vertex 5 := Fin.insertNth n.castSucc true v
  have hMlt : weight M_val < 4 := by
    simp only [M_val, Cube.CountingCompletion.weight_insertNth]; simp; omega
  let M : InitialVertex 4 := ⟨M_val, hMlt⟩
  have heq := cJetA_eq constFF4 hMA hc (allDegTuple6 hΔ)
    (by rw [lower5A_allDegTuple6]; exact eval_top4V_allDegLower5_ne_zero hMA hΔ)
    (by rw [lower5A_allDegTuple6]; exact eval_layerPoly_allDegLower5 hMA hΔ)
    (by rw [upper5A_allDegTuple6]; exact eval_top4V_allDegUpper5_ne_zero hMA hΔ)
    (by rw [upper5A_allDegTuple6]; exact eval_layerPoly_allDegUpper5 hMA hΔ)
    M n.castSucc n.succ
  have hM_c : M.val n.castSucc = true := by simp [M, M_val]
  have hM_s : M.val n.succ = false := fin_insertNth_castSucc_succ_eqA v n hvn
  have hdel_c : delCoordA n.castSucc M.val = v := by funext k; simp [delCoordA, M, M_val]
  have hdel_s : delCoordA n.succ M.val = insert4V n v :=
    delCoordA_succ_insertNth_castSucc v n hvn
  have hterm_c :
      ∑ k : Fin 4,
          (if M.val (Fin.succAbove n.castSucc k) = false then
            hNormA constFF4 P (allDegTuple6 hΔ) (lagW3 k) *
              gNormA constFF4 P (allDegTuple6 hΔ) (delCoordA (Fin.succAbove n.castSucc k) M.val)
          else 0) =
        hNormA constFF4 P (allDegTuple6 hΔ) (lagW3 n) *
          gNormA constFF4 P (allDegTuple6 hΔ) (insert4V n v) +
        ∑ k ∈ Finset.univ.erase n,
          (if M.val (Fin.succAbove n.castSucc k) = false then
            hNormA constFF4 P (allDegTuple6 hΔ) (lagW3 k) *
              gNormA constFF4 P (allDegTuple6 hΔ) (delCoordA (Fin.succAbove n.castSucc k) M.val)
          else 0) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n)]
    congr 1
    rw [succAbove_castSucc_selfA n, ite_eq_left hM_s, hdel_s]
  have hterm_s :
      ∑ k : Fin 4,
          (if M.val (Fin.succAbove n.succ k) = false then
            hNormA constFF4 P (allDegTuple6 hΔ) (lagW3 k) *
              gNormA constFF4 P (allDegTuple6 hΔ) (delCoordA (Fin.succAbove n.succ k) M.val)
          else 0) =
        ∑ k ∈ Finset.univ.erase n,
          (if M.val (Fin.succAbove n.succ k) = false then
            hNormA constFF4 P (allDegTuple6 hΔ) (lagW3 k) *
              gNormA constFF4 P (allDegTuple6 hΔ) (delCoordA (Fin.succAbove n.succ k) M.val)
          else 0) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n)]
    rw [succAbove_succ_selfA n, hM_c]; simp
  have hsame :
      ∑ k ∈ Finset.univ.erase n,
          (if M.val (Fin.succAbove n.castSucc k) = false then
            hNormA constFF4 P (allDegTuple6 hΔ) (lagW3 k) *
              gNormA constFF4 P (allDegTuple6 hΔ) (delCoordA (Fin.succAbove n.castSucc k) M.val)
          else 0) =
        ∑ k ∈ Finset.univ.erase n,
          (if M.val (Fin.succAbove n.succ k) = false then
            hNormA constFF4 P (allDegTuple6 hΔ) (lagW3 k) *
              gNormA constFF4 P (allDegTuple6 hΔ) (delCoordA (Fin.succAbove n.succ k) M.val)
          else 0) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [succAbove_castSucc_eq_succA n k (Finset.mem_erase.mp hk).1]
  simp only [cJetA, hM_c, hM_s, ite_true, hdel_c, hterm_c, hterm_s, hsame] at heq
  simp only [Bool.false_eq_true, ite_false, neg_zero, zero_add] at heq
  linear_combination -heq

/-- **All-degree generic nonvanishing of all 32 layered derivatives in `FF4 K`** (Theorem 5 of
`docs/conjectures/o1-dominant-layer-shift.md`, arbitrary degree `d ≤ 16`, no irreducibility or
full-support assumption!). -/
theorem eval_allDegLayerGrad_ne_zero {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P)) (hΔ : allDegDisc P ≠ 0)
    (v : Vertex 4) :
    eval₂ constFF4 (allDegLower5 P) (allDegLayerGrad P v) ≠ 0 ∧
      eval₂ constFF4 (allDegUpper5 hΔ) (allDegLayerGrad P v) ≠ 0 := by
  have hA0 := eval_top4V_allDegLower5_ne_zero hMA hΔ
  have hA1 := eval_top4V_allDegUpper5_ne_zero hMA hΔ
  have hgh (w : Vertex 4) :
      hNormA constFF4 P (allDegTuple6 hΔ) w ≠ 0 ↔ gNormA constFF4 P (allDegTuple6 hΔ) w ≠ 0 := by
    rw [← allDegShift_gNormA hΔ w]
    exact not_congr ⟨fun h ↦ (allDegShift hΔ).injective (by rw [h, map_zero]),
      fun h ↦ by rw [h, map_zero]⟩
  have hbot_g : gNormA constFF4 P (allDegTuple6 hΔ) bot4V ≠ 0 := by
    rw [gNormA, lower5A_allDegTuple6]
    exact div_ne_zero (eval_bot4V_allDegLower5_ne_zero hMA hΔ) hA0
  have hbot : hNormA constFF4 P (allDegTuple6 hΔ) bot4V ≠ 0 := (hgh bot4V).mpr hbot_g
  have hsingle (n : Fin 4) : gNormA constFF4 P (allDegTuple6 hΔ) (single4V n) ≠ 0 := by
    have heq := hNormA_eq_lagW3_mul_gNormA hMA hc hΔ bot4V (by decide) n rfl
    rw [insert4V_bot4V] at heq
    intro h0; rw [h0, mul_zero] at heq; exact hbot heq
  have hlag_h (n : Fin 4) : hNormA constFF4 P (allDegTuple6 hΔ) (lagW3 n) ≠ 0 := by
    have heq := hNormA_eq_lagW3_mul_gNormA hMA hc hΔ bot4V (by decide) n rfl
    intro h0; rw [h0, zero_mul] at heq; exact hbot heq
  have hlag_g (n : Fin 4) : gNormA constFF4 P (allDegTuple6 hΔ) (lagW3 n) ≠ 0 :=
    (hgh (lagW3 n)).mp (hlag_h n)
  have hsingle_h (n : Fin 4) : hNormA constFF4 P (allDegTuple6 hΔ) (single4V n) ≠ 0 :=
    (hgh (single4V n)).mpr (hsingle n)
  have hg_ne : gNormA constFF4 P (allDegTuple6 hΔ) v ≠ 0 := by
    have hle := Cube.CountingCompletion.weight_le v
    rcases Nat.le_succ_iff.mp hle with hle3 | hw4
    · rcases Nat.le_succ_iff.mp hle3 with hle2 | hw3
      · rcases Nat.le_succ_iff.mp hle2 with hle1 | hw2
        · rcases Nat.le_succ_iff.mp hle1 with hw0 | hw1
          · have hv0 : v = bot4V :=
              (weightFin5_eq_zero_iff v).mp (Fin.ext (Nat.eq_zero_of_le_zero hw0))
            subst hv0; exact hbot_g
          · obtain ⟨n, rfl⟩ := exists_single4V_of_weight_oneA v hw1
            exact hsingle n
        · obtain ⟨i, j, hij, rfl⟩ := exists_pair_of_weight_twoA v hw2
          have hif : single4V i j = false := by simp [single4V, bot4V, hij.symm]
          have heq := hNormA_eq_lagW3_mul_gNormA hMA hc hΔ (single4V i)
            (by rw [weight_single4V]; omega) j hif
          intro h0; rw [h0, mul_zero] at heq; exact hsingle_h i heq
      · obtain ⟨n, rfl⟩ := exists_lagW3_of_weight_threeA v hw3
        exact hlag_g n
    · have hv4 : v = top4V := (weightFin5_eq_four_iff v).mp (Fin.ext hw4)
      subst hv4
      rw [gNormA, lower5A_allDegTuple6, div_self hA0]; exact one_ne_zero
  have hh_ne : hNormA constFF4 P (allDegTuple6 hΔ) v ≠ 0 := (hgh v).mpr hg_ne
  rw [gNormA, lower5A_allDegTuple6] at hg_ne
  rw [hNormA, upper5A_allDegTuple6] at hh_ne
  exact ⟨fun h0 ↦ hg_ne (by rw [h0, zero_div]), fun h0 ↦ hh_ne (by rw [h0, zero_div])⟩

/-- **All 32 bilinear first-jet identities in `FF4 K`** in arbitrary degree `d ≤ 16`:
`G_v(x⁽¹⁾) * G_{ {n} }(x⁽⁰⁾) = G_∅(x⁽¹⁾) * G_{v ∪ {n}}(x⁽⁰⁾)` for every `v` and `n` with `v n = false`. -/
theorem allDeg_bilinear_first_jet_FF4 {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P)) (hΔ : allDegDisc P ≠ 0)
    (v : Vertex 4) (n : Fin 4) (hvn : v n = false) :
    eval₂ constFF4 (allDegUpper5 hΔ) (allDegLayerGrad P v) *
        eval₂ constFF4 (allDegLower5 P) (allDegLayerGrad P (single4V n)) =
      eval₂ constFF4 (allDegUpper5 hΔ) (allDegLayerGrad P bot4V) *
        eval₂ constFF4 (allDegLower5 P) (allDegLayerGrad P (insert4V n v)) := by
  have hA0 := eval_top4V_allDegLower5_ne_zero hMA hΔ
  have hA1 := eval_top4V_allDegUpper5_ne_zero hMA hΔ
  have hnorm :
      hNormA constFF4 P (allDegTuple6 hΔ) v * gNormA constFF4 P (allDegTuple6 hΔ) (single4V n) =
        hNormA constFF4 P (allDegTuple6 hΔ) bot4V *
          gNormA constFF4 P (allDegTuple6 hΔ) (insert4V n v) := by
    have hbot_n := hNormA_eq_lagW3_mul_gNormA hMA hc hΔ bot4V (by decide) n rfl
    rw [insert4V_bot4V] at hbot_n
    by_cases hw3 : weight v ≤ 2
    · have hv_n := hNormA_eq_lagW3_mul_gNormA hMA hc hΔ v hw3 n hvn
      rw [hv_n, hbot_n]; ring
    · have hvl : v = lagW3 n := eq_lagW3_of_not_le_twoA v n hvn hw3
      subst hvl
      have hgtop : gNormA constFF4 P (allDegTuple6 hΔ) top4V = 1 := by
        rw [gNormA, lower5A_allDegTuple6, div_self hA0]
      rw [insert4V_lagW3, hbot_n, hgtop, mul_one]
  simp only [hNormA, gNormA, lower5A_allDegTuple6, upper5A_allDegTuple6] at hnorm
  field_simp [hA0, hA1] at hnorm
  linear_combination hnorm

/-- Cleared step first-jet identity in `FF4 K` for `weight v ≤ 2` and `v n = false`. -/
theorem allDeg_step_first_jet_FF4 {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P)) (hΔ : allDegDisc P ≠ 0)
    (v : Vertex 4) (n : Fin 4) (hv : weight v ≤ 2) (hvn : v n = false) :
    eval₂ constFF4 (allDegUpper5 hΔ) (allDegLayerGrad P v) *
        eval₂ constFF4 (allDegLower5 P) (allDegLayerGrad P top4V) =
      eval₂ constFF4 (allDegUpper5 hΔ) (allDegLayerGrad P (lagW3 n)) *
        eval₂ constFF4 (allDegLower5 P) (allDegLayerGrad P (insert4V n v)) := by
  have hnorm := hNormA_eq_lagW3_mul_gNormA hMA hc hΔ v hv n hvn
  simp only [hNormA, gNormA, lower5A_allDegTuple6, upper5A_allDegTuple6] at hnorm
  have hA0 := eval_top4V_allDegLower5_ne_zero hMA hΔ
  have hA1 := eval_top4V_allDegUpper5_ne_zero hMA hΔ
  field_simp [hA0, hA1] at hnorm
  linear_combination hnorm

/-- Helper: specialize finitely many nonzero elements of `FF4 K` to an actual point `p : Fin 4 → K`
preserving all algebraic equations and nonvanishings. -/
theorem exists_specialization_of_allDegDisc_ne_zero {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P)) (hΔ : allDegDisc P ≠ 0) :
    ∃ x : Fin 6 → K,
      eval (layerProfileLower x) P = 0 ∧
      eval (layerProfileUpper x) P = 0 ∧
      (∀ v : Vertex 4,
        eval (layerProfileLower x) (pderiv v P) ≠ 0 ∧
        eval (layerProfileUpper x) (pderiv v P) ≠ 0) ∧
      (∀ (v : Vertex 4) (n : Fin 4), v n = false →
        eval (layerProfileUpper x) (pderiv v P) *
          eval (layerProfileLower x) (pderiv (single4V n) P) =
        eval (layerProfileUpper x) (pderiv bot4V P) *
          eval (layerProfileLower x) (pderiv (insert4V n v) P)) ∧
      (∀ (v : Vertex 4) (n : Fin 4), weight v ≤ 2 → v n = false →
        eval (layerProfileUpper x) (pderiv v P) * eval (layerProfileLower x) (pderiv top4V P) =
          eval (layerProfileUpper x) (pderiv (lagW3 n) P) *
            eval (layerProfileLower x) (pderiv (insert4V n v) P)) := by
  classical
  -- Express `allDegPhi P` and `allDegShift hΔ (allDegPhi P)` as fractions in `R4 K`,
  -- and express all 32 nonzero derivatives as fractions in `R4 K`!
  obtain ⟨⟨num4, ⟨den4, hden4⟩⟩, h4eq⟩ :=
    IsLocalization.surj (nonZeroDivisors (R4 K)) (allDegPhi P)
  obtain ⟨⟨num5, ⟨den5, hden5⟩⟩, h5eq⟩ :=
    IsLocalization.surj (nonZeroDivisors (R4 K)) (allDegShift hΔ (allDegPhi P))
  have hden4_ne : den4 ≠ 0 := nonZeroDivisors.ne_zero hden4
  have hden5_ne : den5 ≠ 0 := nonZeroDivisors.ne_zero hden5
  -- For each of the 32 nonzero derivatives, pick a fraction representation in `R4 K`.
  have hfrac (z : FF4 K) (hz : z ≠ 0) :
      ∃ a b : R4 K, a ≠ 0 ∧ b ≠ 0 ∧ z * toFF4 b = toFF4 a := by
    obtain ⟨⟨a, ⟨b, hb⟩⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (R4 K)) z
    have hbne : b ≠ 0 := nonZeroDivisors.ne_zero hb
    have hane : a ≠ 0 := by
      intro ha0
      rw [ha0, map_zero] at hab
      exact hz ((mul_eq_zero.mp hab).resolve_right ((toFF4_ne_zero_iff _).mpr hbne))
    exact ⟨a, b, hane, hbne, hab⟩
  choose aLo bLo haLo hbLo hLo_eq using fun v : Vertex 4 ↦
    hfrac _ (eval_allDegLayerGrad_ne_zero hMA hc hΔ v).1
  choose aUp bUp haUp hbUp hUp_eq using fun v : Vertex 4 ↦
    hfrac _ (eval_allDegLayerGrad_ne_zero hMA hc hΔ v).2
  -- Product of all denominators and nonzero numerators in `R4 K`
  let W : R4 K :=
    den4 * den5 * (∏ v : Vertex 4, aLo v * bLo v) * (∏ v : Vertex 4, aUp v * bUp v)
  have hWne : W ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (mul_ne_zero hden4_ne hden5_ne)
        (Finset.prod_ne_zero_iff.mpr fun v _ ↦ mul_ne_zero (haLo v) (hbLo v)))
      (Finset.prod_ne_zero_iff.mpr fun v _ ↦ mul_ne_zero (haUp v) (hbUp v))
  obtain ⟨p, hpW⟩ := exists_eval_ne_zero hWne
  -- Extract individual nonvanishings at `p`
  have hp_den4 : eval p den4 ≠ 0 := by
    have := left_ne_zero_of_mul (left_ne_zero_of_mul (by simpa only [W, map_mul] using hpW))
    exact left_ne_zero_of_mul (by simpa only [map_mul] using this)
  have hp_den5 : eval p den5 ≠ 0 := by
    have := left_ne_zero_of_mul (left_ne_zero_of_mul (by simpa only [W, map_mul] using hpW))
    exact right_ne_zero_of_mul (by simpa only [map_mul] using this)
  have hp_aLo (v : Vertex 4) : eval p (aLo v) ≠ 0 := by
    have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul (by simpa only [W, map_mul] using hpW))
    rw [map_prod, Finset.prod_ne_zero_iff] at h1
    exact left_ne_zero_of_mul (by simpa only [map_mul] using h1 v (Finset.mem_univ v))
  have hp_bLo (v : Vertex 4) : eval p (bLo v) ≠ 0 := by
    have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul (by simpa only [W, map_mul] using hpW))
    rw [map_prod, Finset.prod_ne_zero_iff] at h1
    exact right_ne_zero_of_mul (by simpa only [map_mul] using h1 v (Finset.mem_univ v))
  have hp_aUp (v : Vertex 4) : eval p (aUp v) ≠ 0 := by
    have h1 := right_ne_zero_of_mul (by simpa only [W, map_mul] using hpW)
    rw [map_prod, Finset.prod_ne_zero_iff] at h1
    exact left_ne_zero_of_mul (by simpa only [map_mul] using h1 v (Finset.mem_univ v))
  have hp_bUp (v : Vertex 4) : eval p (bUp v) ≠ 0 := by
    have h1 := right_ne_zero_of_mul (by simpa only [W, map_mul] using hpW)
    rw [map_prod, Finset.prod_ne_zero_iff] at h1
    exact right_ne_zero_of_mul (by simpa only [map_mul] using h1 v (Finset.mem_univ v))
  -- Build a ring homomorphism `ev : Localization.Away W →+* K` sending `algebraMap R4 K r ↦ eval p r`
  -- and evaluate the subring of `FF4 K` generated by `R4 K` and `W⁻¹`!
  let L0 := Localization.Away W
  have hWpow : Submonoid.powers W ≤ Submonoid.comap (RingHom.id (R4 K)) (nonZeroDivisors (R4 K)) := by
    rintro _ ⟨n, rfl⟩; exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n hWne)
  let emb : L0 →+* FF4 K := IsLocalization.map (FF4 K) (RingHom.id (R4 K)) hWpow
  let evL0 : L0 →+* K :=
    IsLocalization.Away.lift W (g := MvPolynomial.eval p) (isUnit_iff_ne_zero.mpr hpW)
  have hev_alg (r : R4 K) : evL0 (algebraMap (R4 K) L0 r) = eval p r :=
    IsLocalization.Away.lift_eq W (isUnit_iff_ne_zero.mpr hpW) r
  have hemb_alg (r : R4 K) : emb (algebraMap (R4 K) L0 r) = toFF4 r := by
    simp [emb, toFF4]
  have hemb_inj : Injective emb := by
    intro u₁ u₂ hu
    obtain ⟨⟨r₁, ⟨_, n₁, rfl⟩⟩, h₁⟩ := IsLocalization.surj (Submonoid.powers W) u₁
    obtain ⟨⟨r₂, ⟨_, n₂, rfl⟩⟩, h₂⟩ := IsLocalization.surj (Submonoid.powers W) u₂
    dsimp only at h₁ h₂
    have h1' := congrArg emb h₁; have h2' := congrArg emb h₂
    simp only [map_mul, hemb_alg, map_pow] at h1' h2'
    have heq : toFF4 (r₁ * W ^ n₂) = toFF4 (r₂ * W ^ n₁) := by
      simp only [map_mul, map_pow]
      rw [← h1', ← h2', hu]; ring
    have hR : r₁ * W ^ n₂ = r₂ * W ^ n₁ := toFF4_injective heq
    have hL : u₁ * algebraMap (R4 K) L0 (W ^ (n₁ + n₂)) =
        u₂ * algebraMap (R4 K) L0 (W ^ (n₁ + n₂)) := by
      calc u₁ * algebraMap (R4 K) L0 (W ^ (n₁ + n₂))
          = (u₁ * algebraMap (R4 K) L0 (W ^ n₁)) * algebraMap (R4 K) L0 (W ^ n₂) := by
            rw [pow_add, map_mul]; ring
        _ = algebraMap (R4 K) L0 (r₁ * W ^ n₂) := by rw [h₁, map_mul]
        _ = algebraMap (R4 K) L0 (r₂ * W ^ n₁) := by rw [hR]
        _ = (u₂ * algebraMap (R4 K) L0 (W ^ n₂)) * algebraMap (R4 K) L0 (W ^ n₁) := by
            rw [h₂, map_mul]
        _ = u₂ * algebraMap (R4 K) L0 (W ^ (n₁ + n₂)) := by
            rw [pow_add, map_mul]; ring
    have huW : IsUnit (algebraMap (R4 K) L0 (W ^ (n₁ + n₂))) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit W).pow _
    exact huW.mul_left_inj.mp hL
  -- Helper: lift any fraction `num / den` with `den ∣ W` into `L0`
  have liftFrac (num den : R4 K) (hdvd : den ∣ W) :
      ∃ u : L0, emb u = toFF4 num / toFF4 den ∧ evL0 u = eval p num / eval p den := by
    let invD : L0 := ((IsLocalization.Away.isUnit_of_dvd W hdvd).unit⁻¹ : L0ˣ)
    have hmul : algebraMap (R4 K) L0 den * invD = 1 :=
      (IsLocalization.Away.isUnit_of_dvd W hdvd).mul_val_inv
    refine ⟨algebraMap (R4 K) L0 num * invD, ?_, ?_⟩
    · have h1 := congrArg emb hmul
      rw [map_mul, hemb_alg, map_one] at h1
      have hden0 : toFF4 den ≠ 0 := (toFF4_ne_zero_iff _).mpr (fun h0 ↦ hWne (by
        obtain ⟨q, hq⟩ := hdvd; rw [hq, h0, zero_mul]))
      rw [map_mul, hemb_alg, eq_inv_of_mul_eq_one_right h1, div_eq_mul_inv]
    · have h1 := congrArg evL0 hmul
      rw [map_mul, hev_alg, map_one] at h1
      rw [map_mul, hev_alg, eq_inv_of_mul_eq_one_right h1, div_eq_mul_inv]
  have hdvd_den4 : den4 ∣ W :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have hdvd_den5 : den5 ∣ W :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hdvd_bLo (v : Vertex 4) : bLo v ∣ W :=
    dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (dvd_trans (dvd_mul_left _ _)
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ v))) _) _
  have hdvd_bUp (v : Vertex 4) : bUp v ∣ W :=
    dvd_mul_of_dvd_right (dvd_trans (dvd_mul_left _ _)
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ v))) _
  obtain ⟨u4, hu4_emb, hu4_ev⟩ := liftFrac num4 den4 hdvd_den4
  obtain ⟨u5, hu5_emb, hu5_ev⟩ := liftFrac num5 den5 hdvd_den5
  have hphi4_eq : emb u4 = allDegPhi P := by
    rw [hu4_emb]
    have hden4' : toFF4 den4 ≠ 0 := (toFF4_ne_zero_iff _).mpr hden4_ne
    rw [div_eq_iff hden4']; exact h4eq.symm
  have hphi5_eq : emb u5 = allDegShift hΔ (allDegPhi P) := by
    rw [hu5_emb]
    have hden5' : toFF4 den5 ≠ 0 := (toFF4_ne_zero_iff _).mpr hden5_ne
    rw [div_eq_iff hden5']; exact h5eq.symm
  let xL0 : Fin 6 → L0 :=
    ![algebraMap (R4 K) L0 (X 0), algebraMap (R4 K) L0 (X 1),
      algebraMap (R4 K) L0 (X 2), algebraMap (R4 K) L0 (X 3), u4, u5]
  let x : Fin 6 → K := fun k ↦ evL0 (xL0 k)
  let constL0 : K →+* L0 := (algebraMap (R4 K) L0).comp C
  have hemb_const : emb.comp constL0 = constFF4 := by
    ext c; simp [constL0, constFF4, hemb_alg]
  have hev_const : evL0.comp constL0 = RingHom.id K := by
    ext c; simp [constL0, hev_alg]
  have hemb_lo5 : (fun i : Fin 5 ↦ emb (lower5A xL0 i)) = allDegLower5 P := by
    funext i; fin_cases i <;> simp [lower5A, xL0, allDegLower5, hemb_alg, hphi4_eq]
  have hemb_up5 : (fun i : Fin 5 ↦ emb (upper5A xL0 i)) = allDegUpper5 hΔ := by
    funext i; fin_cases i <;> simp [upper5A, xL0, allDegUpper5, hemb_alg, hphi4_eq, hphi5_eq]
  have hev_lo5 (G : MvPolynomial (Fin 5) K) :
      evL0 (eval₂ constL0 (lower5A xL0) G) = eval (lower5A x) G := by
    rw [hom_eval₂, hev_const]
    have hfun : (fun i : Fin 5 ↦ evL0 (lower5A xL0 i)) = lower5A x := by
      funext i; fin_cases i <;> rfl
    change eval₂ (RingHom.id K) (fun i ↦ evL0 (lower5A xL0 i)) G = eval₂ (RingHom.id K) (lower5A x) G
    rw [hfun]
  have hev_up5 (G : MvPolynomial (Fin 5) K) :
      evL0 (eval₂ constL0 (upper5A xL0) G) = eval (upper5A x) G := by
    rw [hom_eval₂, hev_const]
    have hfun : (fun i : Fin 5 ↦ evL0 (upper5A xL0 i)) = upper5A x := by
      funext i; fin_cases i <;> rfl
    change eval₂ (RingHom.id K) (fun i ↦ evL0 (upper5A xL0 i)) G = eval₂ (RingHom.id K) (upper5A x) G
    rw [hfun]
  have hemb_eval_lo5 (G : MvPolynomial (Fin 5) K) :
      emb (eval₂ constL0 (lower5A xL0) G) = eval₂ constFF4 (allDegLower5 P) G := by
    rw [hom_eval₂, hemb_const, ← hemb_lo5]
  have hemb_eval_up5 (G : MvPolynomial (Fin 5) K) :
      emb (eval₂ constL0 (upper5A xL0) G) = eval₂ constFF4 (allDegUpper5 hΔ) G := by
    rw [hom_eval₂, hemb_const, ← hemb_up5]
  have hlo5_cast (k : Fin 5) : lower5A x k = x k.castSucc := by fin_cases k <;> rfl
  have hup5_succ (k : Fin 5) : upper5A x k = x k.succ := by fin_cases k <;> rfl
  have hprof_lo : (fun v ↦ lower5A x (weightFin5 v)) = layerProfileLower x := by
    funext v; rw [hlo5_cast]; rfl
  have hprof_up : (fun v ↦ upper5A x (weightFin5 v)) = layerProfileUpper x := by
    funext v; rw [hup5_succ]; rfl
  have hev_P_lo : eval (layerProfileLower x) P = evL0 (eval₂ constL0 (lower5A xL0) (layerPoly P)) := by
    rw [hev_lo5, eval_layerPoly, hprof_lo]
  have hev_P_up : eval (layerProfileUpper x) P = evL0 (eval₂ constL0 (upper5A xL0) (layerPoly P)) := by
    rw [hev_up5, eval_layerPoly, hprof_up]
  have hev_G_lo (v : Vertex 4) :
      eval (layerProfileLower x) (pderiv v P) =
        evL0 (eval₂ constL0 (lower5A xL0) (allDegLayerGrad P v)) := by
    rw [hev_lo5, eval_allDegLayerGrad, hprof_lo]
  have hev_G_up (v : Vertex 4) :
      eval (layerProfileUpper x) (pderiv v P) =
        evL0 (eval₂ constL0 (upper5A xL0) (allDegLayerGrad P v)) := by
    rw [hev_up5, eval_allDegLayerGrad, hprof_up]
  refine ⟨x, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hev_P_lo]
    have h0 : eval₂ constL0 (lower5A xL0) (layerPoly P) = 0 :=
      hemb_inj (by rw [hemb_eval_lo5, map_zero]; exact eval_layerPoly_allDegLower5 hMA hΔ)
    rw [h0, map_zero]
  · rw [hev_P_up]
    have h0 : eval₂ constL0 (upper5A xL0) (layerPoly P) = 0 :=
      hemb_inj (by rw [hemb_eval_up5, map_zero]; exact eval_layerPoly_allDegUpper5 hMA hΔ)
    rw [h0, map_zero]
  · intro v
    constructor
    · rw [hev_G_lo v]
      have heqL0 : eval₂ constL0 (lower5A xL0) (allDegLayerGrad P v) *
          algebraMap (R4 K) L0 (bLo v) = algebraMap (R4 K) L0 (aLo v) :=
        hemb_inj (by rw [map_mul, hemb_eval_lo5, hemb_alg, hemb_alg]; exact hLo_eq v)
      have h1 := congrArg evL0 heqL0
      rw [map_mul, hev_alg, hev_alg] at h1
      intro h0; rw [h0, zero_mul] at h1; exact hp_aLo v h1.symm
    · rw [hev_G_up v]
      have heqL0 : eval₂ constL0 (upper5A xL0) (allDegLayerGrad P v) *
          algebraMap (R4 K) L0 (bUp v) = algebraMap (R4 K) L0 (aUp v) :=
        hemb_inj (by rw [map_mul, hemb_eval_up5, hemb_alg, hemb_alg]; exact hUp_eq v)
      have h1 := congrArg evL0 heqL0
      rw [map_mul, hev_alg, hev_alg] at h1
      intro h0; rw [h0, zero_mul] at h1; exact hp_aUp v h1.symm
  · intro v n hvn
    rw [hev_G_up v, hev_G_lo (single4V n), hev_G_up bot4V, hev_G_lo (insert4V n v),
      ← map_mul, ← map_mul]
    exact congrArg evL0 (hemb_inj (by
      rw [map_mul, map_mul, hemb_eval_up5, hemb_eval_lo5, hemb_eval_up5, hemb_eval_lo5]
      exact allDeg_bilinear_first_jet_FF4 hMA hc hΔ v n hvn))
  · intro v n hv hvn
    rw [hev_G_up v, hev_G_lo top4V, hev_G_up (lagW3 n), hev_G_lo (insert4V n v),
      ← map_mul, ← map_mul]
    exact congrArg evL0 (hemb_inj (by
      rw [map_mul, map_mul, hemb_eval_up5, hemb_eval_lo5, hemb_eval_up5, hemb_eval_lo5]
      exact allDeg_step_first_jet_FF4 hMA hc hΔ v n hv hvn))

/-- **All-degree Dominant Layer Shift** (`docs/conjectures/o1-dominant-layer-shift.md`):
for any multiaffine `Consistent5` polynomial `P` of arbitrary degree `d ≤ 16` over an
infinite field `K`, if `allDegDisc P ≠ 0`, then `P` admits a regular layered 5-cube
completion with all 32 coordinate derivatives nonzero! -/
theorem exists_allNonzeroGrad_layered_completion {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P)) (hΔ : allDegDisc P ≠ 0) :
    ∃ x : Fin 6 → K,
      eval (layerProfileLower x) P = 0 ∧
      eval (layerProfileUpper x) P = 0 ∧
      ∀ v : Vertex 4,
        eval (layerProfileLower x) (pderiv v P) ≠ 0 ∧
        eval (layerProfileUpper x) (pderiv v P) ≠ 0 := by
  obtain ⟨x, h0, h1, hgrad, _, _⟩ := exists_specialization_of_allDegDisc_ne_zero hMA hc hΔ
  exact ⟨x, h0, h1, hgrad⟩

/-- **Exceptional-class corollary**: if `P` admits no layered 5-cube completion with all 32
coordinate derivatives nonzero, then `allDegDisc P = 0` (`α δ - β γ = 0`). -/
theorem allDegDisc_eq_zero_of_no_allNonzeroGrad {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hno : ¬ ∃ x : Fin 6 → K,
      eval (layerProfileLower x) P = 0 ∧
      eval (layerProfileUpper x) P = 0 ∧
      ∀ v : Vertex 4,
        eval (layerProfileLower x) (pderiv v P) ≠ 0 ∧
        eval (layerProfileUpper x) (pderiv v P) ≠ 0) :
    allDegDisc P = 0 := by
  by_contra hΔ
  exact hno (exists_allNonzeroGrad_layered_completion hMA hc hΔ)

end AllDegDominantMain

/-! ## 4. 4D `Thm12Norm` — Universal All-Degree Segre Pair Normalization -/

section SegrePairNormalization

variable {K : Type*} [Field K]

/-- The Segre gradient vector `g_v(r) = ∏_{i : v i = false} r i` on `Vertex 4`. -/
def segreVec (r : Fin 4 → K) (v : Vertex 4) : K :=
  ∏ i : Fin 4, if v i = false then r i else 1

theorem segreVec_top4V (r : Fin 4 → K) : segreVec r top4V = 1 := by
  simp [segreVec, top4V]

theorem segreVec_lagW3 (r : Fin 4 → K) (n : Fin 4) : segreVec r (lagW3 n) = r n := by
  unfold segreVec
  rw [Finset.prod_eq_single n]
  · simp [lagW3]
  · intro i _ hin; simp [lagW3, hin]
  · intro h; exact absurd (Finset.mem_univ n) h

theorem segreVec_insert4V (r : Fin 4 → K) (v : Vertex 4) (n : Fin 4) (hvn : v n = false) :
    segreVec r v = r n * segreVec r (insert4V n v) := by
  unfold segreVec
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ n),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ n)]
  simp only [hvn, ↓reduceIte, insert4V, update_self, Bool.true_eq_false, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hin : i ≠ n := (Finset.mem_erase.mp hi).1
  simp [update_of_ne hin]

/-- **4D `Thm12Norm` (Universal All-Degree Segre Frame Normalization)**:
for EVERY multiaffine `Consistent5` polynomial `P` of arbitrary degree `d ≤ 16` over an
infinite field `K` with `allDegDisc P ≠ 0`, there exist:
- a 6-level affine frame `(x, lam)` with `∀ k, lam k ≠ 0`,
- nonzero normalization factors `cLo, cUp : K`,
- a Segre torus point `r : Fin 4 → K` (`∀ i, r i ≠ 0`),
such that the two level-frame conjugates
`P_lo = C cLo * substitute (fun v ↦ lam (weight v)) (layerProfileLower x) P` and
`P_up = C cUp * substitute (fun v ↦ lam (weight v + 1)) (layerProfileUpper x) P`
satisfy:
1. `eval 0 P_lo = 0` and `eval 0 P_up = 0`;
2. **BOTH `P_lo` and `P_up` have the EXACT SAME Segre gradient at `0`**:
   `∀ v, eval 0 (pderiv v P_lo) = segreVec r v ∧ eval 0 (pderiv v P_up) = segreVec r v`!

In particular, both `P_lo` and `P_up` are invertible coordinate-wise affine conjugates of `P`,
preserving `Irreducible`, `FullSupport`, `IsMultiAffine`, `totalDegree`, and `E1Edge`! -/
theorem exists_segrePair_of_allDegDisc_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P)) (hΔ : allDegDisc P ≠ 0) :
    ∃ (x lam : Fin 6 → K) (cLo cUp : K) (r : Fin 4 → K),
      (∀ k, lam k ≠ 0) ∧ cLo ≠ 0 ∧ cUp ≠ 0 ∧ (∀ i, r i ≠ 0) ∧
      let scaleLo : Vertex 4 → K := fun v ↦
        lam ⟨weight v, Nat.lt_trans (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v)) (by omega)⟩
      let scaleUp : Vertex 4 → K := fun v ↦
        lam ⟨weight v + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v))⟩
      let Plo := C cLo * AffineCubeConjugacy.substitute scaleLo (layerProfileLower x) P
      let Pup := C cUp * AffineCubeConjugacy.substitute scaleUp (layerProfileUpper x) P
      MvPolynomial.eval 0 Plo = 0 ∧ MvPolynomial.eval 0 Pup = 0 ∧
      ∀ v : Vertex 4,
        MvPolynomial.eval 0 (pderiv v Plo) = segreVec r v ∧
        MvPolynomial.eval 0 (pderiv v Pup) = segreVec r v := by
  obtain ⟨x, hPX, hPY, hgrad, _, hrel⟩ :=
    exists_specialization_of_allDegDisc_ne_zero hMA hc hΔ
  set A : K := eval (layerProfileLower x) (pderiv top4V P)
  set B : K := eval (layerProfileUpper x) (pderiv top4V P)
  have hA : A ≠ 0 := (hgrad top4V).1
  have hB : B ≠ 0 := (hgrad top4V).2
  let g : Vertex 4 → K := fun v ↦ eval (layerProfileLower x) (pderiv v P) / A
  let h : Vertex 4 → K := fun v ↦ eval (layerProfileUpper x) (pderiv v P) / B
  have hg_ne (v : Vertex 4) : g v ≠ 0 := div_ne_zero (hgrad v).1 hA
  have hh_ne (v : Vertex 4) : h v ≠ 0 := div_ne_zero (hgrad v).2 hB
  have hg_top : g top4V = 1 := div_self hA
  have hh_top : h top4V = 1 := div_self hB
  let r : Fin 4 → K := fun n ↦ h (lagW3 n)
  have hr_ne (n : Fin 4) : r n ≠ 0 := hh_ne (lagW3 n)
  have hstep (v : Vertex 4) (n : Fin 4) (hv : weight v ≤ 2) (hvn : v n = false) :
      h v = r n * g (insert4V n v) := by
    have hr := hrel v n hv hvn
    dsimp only [h, g, r]
    field_simp [hA, hB]
    linear_combination hr
  -- Key proportionality: within each Hamming weight `k ∈ {0,1,2,3,4}`, `g v / segreVec r v`
  -- is constant! We prove this explicitly using the representative vertices:
  -- weight 4: `top4V`, weight 3: `lagW3 0`, weight 2: `insert4V 3 (single4V 2)` (i.e. {2,3}),
  -- weight 1: `single4V 3`, weight 0: `bot4V`.
  let v3 : Vertex 4 := lagW3 0
  let v2 : Vertex 4 := insert4V 3 (single4V 2)
  let v1 : Vertex 4 := single4V 3
  have hseg_ne (v : Vertex 4) : segreVec r v ≠ 0 := by
    unfold segreVec
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    split_ifs
    · exact hr_ne i
    · exact one_ne_zero
  -- Check `g v / segreVec r v` depends only on `weight v`:
  -- First, for any `v` of weight 2: `v = {i, j}` (`i ≠ j`). Take the two remaining indices `a, b`.
  -- `h v = r a * g (insert4V a v) = r b * g (insert4V b v)`, so
  -- `g (lagW3 b) / r b = g (lagW3 a) / r a` for all `a ≠ b`!
  have hg_w3_eq (a b : Fin 4) : g (lagW3 a) / r a = g (lagW3 b) / r b := by
    by_cases hab : a = b
    · subst hab; rfl
    · -- Let `w` be the weight-2 vertex false at `a` and `b`, true elsewhere
      let w : Vertex 4 := fun k ↦ decide (k ≠ a ∧ k ≠ b)
      have hw2 : weight w ≤ 2 := by
        have : weight w = 2 := by revert a b hab; decide
        omega
      have hwa : w a = false := by simp [w]
      have hwb : w b = false := by simp [w]
      have hins_a : insert4V a w = lagW3 b := by revert a b hab; decide
      have hins_b : insert4V b w = lagW3 a := by revert a b hab; decide
      have h1 := hstep w a hw2 hwa
      have h2 := hstep w b hw2 hwb
      rw [hins_a] at h1
      rw [hins_b] at h2
      have h12 : r a * g (lagW3 b) = r b * g (lagW3 a) := h1.symm.trans h2
      have hra := hr_ne a
      have hrb := hr_ne b
      field_simp [hra, hrb]
      linear_combination -h12
  -- Next, for any `u` of weight 1 (`single4V i`) and `j ≠ k` both `≠ i`:
  -- `h (single4V i) = r j * g (insert4V j (single4V i)) = r k * g (insert4V k (single4V i))`
  -- hence `g v / segreVec r v` is constant on ALL weight-2 vertices!
  have hg_w2_eq (u₁ u₂ : Vertex 4) (hu₁ : weight u₁ = 2) (hu₂ : weight u₂ = 2) :
      g u₁ / segreVec r u₁ = g u₂ / segreVec r u₂ := by
    -- Suffices to show: if two weight-2 vertices share a true coordinate `i` (so `u₁ = {i, j}`,
    -- `u₂ = {i, k}`), then `g u₁ / segreVec r u₁ = g u₂ / segreVec r u₂`.
    have hshare (i j k : Fin 4) (hij : i ≠ j) (hik : i ≠ k) :
        g (insert4V j (single4V i)) / segreVec r (insert4V j (single4V i)) =
          g (insert4V k (single4V i)) / segreVec r (insert4V k (single4V i)) := by
      have hw1 : weight (single4V i) ≤ 2 := by rw [weight_single4V]; omega
      have hfj : single4V i j = false := by simp [single4V, bot4V, hij.symm]
      have hfk : single4V i k = false := by simp [single4V, bot4V, hik.symm]
      have h1 := hstep (single4V i) j hw1 hfj
      have h2 := hstep (single4V i) k hw1 hfk
      have hs1 := segreVec_insert4V r (single4V i) j hfj
      have hs2 := segreVec_insert4V r (single4V i) k hfk
      have hne1 := hseg_ne (insert4V j (single4V i))
      have hne2 := hseg_ne (insert4V k (single4V i))
      have hrj := hr_ne j
      have hrk := hr_ne k
      field_simp [hne1, hne2]
      have heq1 : r j * g (insert4V j (single4V i)) = r k * g (insert4V k (single4V i)) :=
        h1.symm.trans h2
      have heq2 : r j * segreVec r (insert4V j (single4V i)) =
          r k * segreVec r (insert4V k (single4V i)) := hs1.symm.trans hs2
      apply mul_left_cancel₀ (mul_ne_zero hrj hrk)
      linear_combination r k * segreVec r (insert4V k (single4V i)) * heq1 -
        r k * g (insert4V k (single4V i)) * heq2
    obtain ⟨i₁, j₁, hij₁, rfl⟩ := exists_pair_of_weight_twoA u₁ hu₁
    obtain ⟨i₂, j₂, hij₂, rfl⟩ := exists_pair_of_weight_twoA u₂ hu₂
    by_cases h12 : i₁ = i₂
    · subst h12; exact hshare i₁ j₁ j₂ hij₁ hij₂
    · by_cases h12' : i₁ = j₂
      · subst h12'
        rw [show insert4V i₁ (single4V i₂) = insert4V i₂ (single4V i₁) from
          (insert4V_single4V_comm i₁ i₂).symm]
        exact hshare i₁ j₁ i₂ hij₁ (Ne.symm hij₂)
      · calc g (insert4V j₁ (single4V i₁)) / segreVec r (insert4V j₁ (single4V i₁))
            = g (insert4V i₂ (single4V i₁)) / segreVec r (insert4V i₂ (single4V i₁)) :=
              hshare i₁ j₁ i₂ hij₁ h12
          _ = g (insert4V i₁ (single4V i₂)) / segreVec r (insert4V i₁ (single4V i₂)) := by
              rw [insert4V_single4V_comm]
          _ = g (insert4V j₂ (single4V i₂)) / segreVec r (insert4V j₂ (single4V i₂)) :=
              hshare i₂ i₁ j₂ (Ne.symm h12) hij₂
  -- Next, for any `a, b : Fin 4`, `g (single4V a) / segreVec r (single4V a)` is constant!
  have hg_w1_eq (a b : Fin 4) :
      g (single4V a) / segreVec r (single4V a) = g (single4V b) / segreVec r (single4V b) := by
    have h1 := hstep bot4V a (by decide) rfl
    have h2 := hstep bot4V b (by decide) rfl
    rw [insert4V_bot4V] at h1 h2
    have hs1 := segreVec_insert4V r bot4V a rfl
    have hs2 := segreVec_insert4V r bot4V b rfl
    rw [insert4V_bot4V] at hs1 hs2
    have hne1 := hseg_ne (single4V a)
    have hne2 := hseg_ne (single4V b)
    have hra := hr_ne a
    have hrb := hr_ne b
    field_simp [hne1, hne2]
    have heq1 : r a * g (single4V a) = r b * g (single4V b) := h1.symm.trans h2
    have heq2 : r a * segreVec r (single4V a) = r b * segreVec r (single4V b) := hs1.symm.trans hs2
    apply mul_left_cancel₀ (mul_ne_zero hra hrb)
    linear_combination r b * segreVec r (single4V b) * heq1 -
      r b * g (single4V b) * heq2
  -- Define the explicit 6-level scales `lam : Fin 6 → K`!
  let α0 : K := g bot4V / segreVec r bot4V
  let α1 : K := g v1 / segreVec r v1
  let α2 : K := g v2 / segreVec r v2
  let α3 : K := g v3 / segreVec r v3
  have hα0 : α0 ≠ 0 := div_ne_zero (hg_ne bot4V) (hseg_ne bot4V)
  have hα1 : α1 ≠ 0 := div_ne_zero (hg_ne v1) (hseg_ne v1)
  have hα2 : α2 ≠ 0 := div_ne_zero (hg_ne v2) (hseg_ne v2)
  have hα3 : α3 ≠ 0 := div_ne_zero (hg_ne v3) (hseg_ne v3)
  let lam : Fin 6 → K := fun k ↦
    if k.val = 0 then α0⁻¹
    else if k.val = 1 then α1⁻¹
    else if k.val = 2 then α2⁻¹
    else if k.val = 3 then α3⁻¹
    else 1
  have hlam_ne : ∀ k : Fin 6, lam k ≠ 0 := fun k ↦ by
    fin_cases k
    · simpa [lam] using inv_ne_zero hα0
    · simpa [lam] using inv_ne_zero hα1
    · simpa [lam] using inv_ne_zero hα2
    · simpa [lam] using inv_ne_zero hα3
    · simp [lam]
    · simp [lam]
  -- Core identity: for every `v : Vertex 4`,
  -- `lam |v| * g v = segreVec r v` AND `lam (|v|+1) * h v = segreVec r v`!
  have hg_norm (v : Vertex 4) :
      lam ⟨weight v, Nat.lt_trans (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v)) (by omega)⟩ *
        g v = segreVec r v := by
    have hle := Cube.CountingCompletion.weight_le v
    rcases Nat.le_succ_iff.mp hle with hle3 | hw4
    · rcases Nat.le_succ_iff.mp hle3 with hle2 | hw3
      · rcases Nat.le_succ_iff.mp hle2 with hle1 | hw2
        · rcases Nat.le_succ_iff.mp hle1 with hw0 | hw1
          · have hv0 : v = bot4V :=
              (weightFin5_eq_zero_iff v).mp (Fin.ext (Nat.eq_zero_of_le_zero hw0))
            subst hv0
            have hw : weight (bot4V : Vertex 4) = 0 := by decide
            have hlam0 : lam ⟨weight (bot4V : Vertex 4),
                Nat.lt_trans (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le bot4V)) (by omega)⟩ =
                α0⁻¹ := by simp [lam, hw]
            rw [hlam0]
            have hgb := hg_ne bot4V; have hsb := hseg_ne bot4V
            dsimp only [α0]; field_simp [hgb, hsb]
          · obtain ⟨n, rfl⟩ := exists_single4V_of_weight_oneA v hw1
            have hw : weight (single4V n) = 1 := weight_single4V n
            have hlam1 : lam ⟨weight (single4V n),
                Nat.lt_trans (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le _)) (by omega)⟩ =
                α1⁻¹ := by simp [lam, hw]
            rw [hlam1]
            have heq := hg_w1_eq n 3
            have hα1' : α1 = g (single4V n) / segreVec r (single4V n) := heq.symm
            rw [hα1']
            have hgn := hg_ne (single4V n); have hsn := hseg_ne (single4V n)
            field_simp [hgn, hsn]
        · have hv2w : weight v2 = 2 := by decide
          have heq := hg_w2_eq v v2 hw2 hv2w
          have hα2' : α2 = g v / segreVec r v := heq.symm
          have hlam2 : lam ⟨weight v,
              Nat.lt_trans (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v)) (by omega)⟩ =
              α2⁻¹ := by simp [lam, hw2]
          rw [hlam2, hα2']
          have hgv := hg_ne v; have hsv := hseg_ne v
          field_simp [hgv, hsv]
      · obtain ⟨n, rfl⟩ := exists_lagW3_of_weight_threeA v hw3
        have hw : weight (lagW3 n) = 3 := weight_lagW3 n
        have hlam3 : lam ⟨weight (lagW3 n),
            Nat.lt_trans (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le _)) (by omega)⟩ =
            α3⁻¹ := by simp [lam, hw]
        rw [hlam3]
        have heq := hg_w3_eq n 0
        have hα3' : α3 = g (lagW3 n) / r n := by
          dsimp only [α3, v3]; rw [segreVec_lagW3]; exact heq.symm
        rw [hα3', segreVec_lagW3]
        have hgn := hg_ne (lagW3 n); have hrn := hr_ne n
        field_simp [hgn, hrn]
    · have hv4 : v = top4V := (weightFin5_eq_four_iff v).mp (Fin.ext hw4)
      subst hv4
      have hw : weight (top4V : Vertex 4) = 4 := by decide
      have hlam4 : lam ⟨weight (top4V : Vertex 4),
          Nat.lt_trans (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le _)) (by omega)⟩ =
          1 := by simp [lam, hw]
      rw [hlam4, hg_top, segreVec_top4V, mul_one]
  have hh_norm (v : Vertex 4) :
      lam ⟨weight v + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v))⟩ *
        h v = segreVec r v := by
    by_cases hw2 : weight v ≤ 2
    · -- Pick any `n : Fin 4` with `v n = false`!
      obtain ⟨n, hvn⟩ : ∃ n : Fin 4, v n = false := by
        by_contra hall; push Not at hall
        have htop : v = top4V := funext fun i ↦ Bool.eq_true_of_not_eq_false (hall i)
        subst htop; exact absurd hw2 (by decide)
      have hw_ins : weight (insert4V n v) = weight v + 1 := by
        have : weight (insert4V n v) = weight v + 1 := by revert v n hvn; decide
        exact this
      have hlam_eq :
          lam ⟨weight v + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v))⟩ =
            lam ⟨weight (insert4V n v),
              Nat.lt_trans (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le _)) (by omega)⟩ := by
        congr 1; exact Fin.ext hw_ins.symm
      rw [hstep v n hw2 hvn, segreVec_insert4V r v n hvn, hlam_eq]
      calc lam ⟨weight (insert4V n v), _⟩ * (r n * g (insert4V n v))
          = r n * (lam ⟨weight (insert4V n v), _⟩ * g (insert4V n v)) := by ring
        _ = r n * segreVec r (insert4V n v) := by rw [hg_norm (insert4V n v)]
    · have hle := Cube.CountingCompletion.weight_le v
      rcases Nat.le_succ_iff.mp hle with hle3 | hw4
      · have hw3 : weight v = 3 := by omega
        obtain ⟨n, rfl⟩ := exists_lagW3_of_weight_threeA v hw3
        have hw : weight (lagW3 n) = 3 := weight_lagW3 n
        have hlam4 : lam ⟨weight (lagW3 n) + 1,
            Nat.succ_lt_succ (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le _))⟩ =
            1 := by simp [lam, hw]
        rw [hlam4, one_mul, segreVec_lagW3]
      · have hv4 : v = top4V := (weightFin5_eq_four_iff v).mp (Fin.ext hw4)
        subst hv4
        have hw : weight (top4V : Vertex 4) = 4 := by decide
        have hlam5 : lam ⟨weight (top4V : Vertex 4) + 1,
            Nat.succ_lt_succ (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le _))⟩ =
            1 := by simp [lam, hw]
        rw [hlam5, hh_top, segreVec_top4V, mul_one]
  refine ⟨x, lam, A⁻¹, B⁻¹, r, hlam_ne, inv_ne_zero hA, inv_ne_zero hB, hr_ne, ?_, ?_, ?_⟩
  · rw [map_mul, eval_C, AffineCubeConjugacy.eval_substitute]
    simp only [Pi.zero_apply, mul_zero, zero_add, hPX, mul_zero]
  · rw [map_mul, eval_C, AffineCubeConjugacy.eval_substitute]
    simp only [Pi.zero_apply, mul_zero, zero_add, hPY, mul_zero]
  · intro v
    constructor
    · rw [pderiv_C_mul, pderiv_substitute_allDeg]
      simp only [map_mul, eval_C, AffineCubeConjugacy.eval_substitute, Pi.zero_apply,
        mul_zero, zero_add]
      have h1 := hg_norm v
      dsimp only [g] at h1
      rw [div_eq_mul_inv] at h1
      linear_combination h1
    · rw [pderiv_C_mul, pderiv_substitute_allDeg]
      simp only [map_mul, eval_C, AffineCubeConjugacy.eval_substitute, Pi.zero_apply,
        mul_zero, zero_add]
      have h1 := hh_norm v
      dsimp only [h] at h1
      rw [div_eq_mul_inv] at h1
      linear_combination h1

end SegrePairNormalization

end IntegrableSystems.BHCC.GlobalO1
