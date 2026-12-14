module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1GoodCore

/-!
# World II, stratum `(1,1)`, lane L4t: extending the same-group identities to all defined data

For the pole shape every coordinate of `M̃_j` is a quotient by `∏ᵢ Denᵢ`. So an identity
`F ∘ M̃_j = F ∘ M̃_{j'}` that holds where the lower solves are defined and a nonzero polynomial `g`
does not vanish holds wherever the lower solves are defined (`inv_extend`). Kernel-checked.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.PoleJetGood

open MvPolynomial Function

section Ext

variable {K : Type*} [Field K] (V : PJV) (P : R2Par K)

/-- Clearing a common denominator in a substitution (as in `GraphPlacementEngine.exists_cleared`). -/
theorem exists_cleared_mv {σ τ : Type*} (D : MvPolynomial τ K) (N : σ → MvPolynomial τ K)
    (G : MvPolynomial σ K) : ∃ (n : ℕ) (H : MvPolynomial τ K), ∀ x : τ → K, eval x D ≠ 0 →
      eval x H = eval x D ^ n * eval (fun s ↦ eval x (N s) / eval x D) G := by
  induction G using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, fun x _ ↦ by simp⟩
  | add p q ihp ihq =>
    obtain ⟨n₁, H₁, h₁⟩ := ihp
    obtain ⟨n₂, H₂, h₂⟩ := ihq
    refine ⟨n₁ + n₂, H₁ * D ^ n₂ + H₂ * D ^ n₁, fun x hx ↦ ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, h₁ x hx, h₂ x hx, map_add]
    ring
  | mul_X p s ih =>
    obtain ⟨n, H, hH⟩ := ih
    refine ⟨n + 1, H * N s, fun x hx ↦ ?_⟩
    rw [map_mul, hH x hx, map_mul, eval_X, pow_succ]
    field_simp

/-- The numerator of `θ_i` over `Den_i`. -/
def numP (i : Fin 5) : MvPolynomial V5 K :=
  (C P.phi * X (lo i V.q) + C P.beta * nnP V i) * denP V P i - C P.c * nnP V i ^ 2

/-- The common denominator. -/
def prodDen : MvPolynomial V5 K := ∏ i, denP V P i

/-- The numerators of the coordinates of `M̃_j` over `∏ Den`. -/
def phiNum (j : Fin 5) (v : V4) : MvPolynomial V5 K :=
  if v = top4 then 0 else if Cube.weight v = 3 then
    numP V P (j.succAbove (lagIdx v)) * ∏ k ∈ Finset.univ.erase (j.succAbove (lagIdx v)), denP V P k
  else X (up j v) * prodDen V P

theorem phi2_eq_div (j : Fin 5) (η : V5 → K) (hη : η ∈ good2 V P) :
    phi2 V P j η = fun v ↦ eval η (phiNum V P j v) / eval η (prodDen V P) := by
  have hD : eval η (prodDen V P) ≠ 0 := by
    simp only [prodDen, map_prod, eval_denP]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hη i
  funext v
  unfold phi2 mt phiNum
  split_ifs with h1 h2
  · simp
  · set i := j.succAbove (lagIdx v)
    have hsplit : eval η (prodDen V P) =
        den2 V P i η * ∏ k ∈ Finset.univ.erase i, den2 V P k η := by
      simp only [prodDen, map_prod, eval_denP]
      exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    have hrest : ∏ k ∈ Finset.univ.erase i, den2 V P k η ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ hη k
    rw [hsplit]
    simp only [numP, map_mul, map_sub, map_add, map_pow, eval_C, eval_X, eval_nnP, eval_denP,
      map_prod, th2]
    have := hη i
    field_simp
  · simp only [map_mul, eval_X]
    field_simp

/-- **Extension of the same-group identities.** -/
theorem inv_extend [Infinite K] (hden : ∀ i : Fin 5, lo i V.s ≠ bot5 ∧ lo i V.v1 ≠ bot5 ∧
      lo i V.v2 ≠ bot5)
    (g : MvPolynomial V5 K) (hg : g ≠ 0) (F : MvPolynomial V4 K) {j j' : Fin 5}
    (h : ∀ η ∈ good2 V P, eval η g ≠ 0 → eval (phi2 V P j η) F = eval (phi2 V P j' η) F) :
    ∀ η ∈ good2 V P, eval (phi2 V P j η) F = eval (phi2 V P j' η) F := by
  classical
  obtain ⟨n₁, H₁, h₁⟩ := exists_cleared_mv (prodDen V P) (phiNum V P j) F
  obtain ⟨n₂, H₂, h₂⟩ := exists_cleared_mv (prodDen V P) (phiNum V P j') F
  have hgood : ∀ η, eval η (prodDen V P) ≠ 0 → η ∈ good2 V P := by
    intro η hη i
    simp only [prodDen, map_prod, eval_denP] at hη
    exact Finset.prod_ne_zero_iff.mp hη i (Finset.mem_univ i)
  have hDne : prodDen V P ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.eval (fun w ↦ if w = bot5 then (1 : K) else 0)) h0
    simp only [prodDen, map_prod, eval_denP, map_zero] at this
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp this
    obtain ⟨hs, hv1, hv2⟩ := hden i
    simp [den2, ee2, nn2, hs, hv1, hv2] at hi
  let Δ : MvPolynomial V5 K := H₁ * prodDen V P ^ n₂ - H₂ * prodDen V P ^ n₁
  have hΔ : ∀ η, eval η (prodDen V P) ≠ 0 → eval η Δ =
      eval η (prodDen V P) ^ (n₁ + n₂) *
        (eval (phi2 V P j η) F - eval (phi2 V P j' η) F) := by
    intro η hη
    simp only [Δ, map_sub, map_mul, map_pow, h₁ η hη, h₂ η hη,
      ← phi2_eq_div V P j η (hgood η hη), ← phi2_eq_div V P j' η (hgood η hη)]
    ring
  have hΔ0 : Δ = 0 := by
    have hprod : Δ * (g * prodDen V P) = 0 := by
      apply MvPolynomial.funext
      intro η
      rw [map_mul, map_zero, map_mul]
      by_cases h1 : eval η g = 0
      · rw [h1, zero_mul, mul_zero]
      by_cases h2 : eval η (prodDen V P) = 0
      · rw [h2, mul_zero, mul_zero]
      rw [hΔ η h2, h η (hgood η h2) h1, sub_self, mul_zero, zero_mul]
    exact (mul_eq_zero.mp hprod).resolve_right (mul_ne_zero hg hDne)
  intro η hη
  have hD : eval η (prodDen V P) ≠ 0 := by
    simp only [prodDen, map_prod, eval_denP]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ hη i
  have := hΔ η hD
  rw [hΔ0, map_zero] at this
  exact sub_eq_zero.mp ((mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero _ hD))

end Ext

end PoleJetGood

end IntegrableSystems.BHCC.GlobalO1Branch2W2
