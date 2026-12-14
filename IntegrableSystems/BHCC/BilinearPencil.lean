module

public import IntegrableSystems.BHCC.BilinearRank

/-!
# Two-generator pencils from vanishing bilinear section minors

The argument keeps the rank-one branch and constructs the spanning coefficients explicitly.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.BilinearRank

open MvPolynomial Matrix

variable {K : Type*} [Field K]

/-- A nonzero two-column pivot gives explicit spanning coefficients from zero triple minors. -/
theorem eq_smul_add_smul_of_minors (u v w : Fin 4 → K) (a b : Fin 4)
    (hD : u a * v b - u b * v a ≠ 0)
    (h : ∀ j, coefficientMinor ![u, v, w] a b j = 0) :
    w = ((w a * v b - w b * v a) / (u a * v b - u b * v a)) • u +
      ((u a * w b - u b * w a) / (u a * v b - u b * v a)) • v := by
  funext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hD]
  have hj := h j
  simp [coefficientMinor, det_fin_three] at hj
  linear_combination hj

/-- A nonzero family with vanishing triple minors is spanned by two coefficient vectors. -/
theorem exists_pair_spanning_of_minors {ι : Type*} (c : ι → Fin 4 → K)
    (hne : ∃ s, c s ≠ 0)
    (h : ∀ s t r a b j, coefficientMinor ![c s, c t, c r] a b j = 0) :
    ∃ u v : Fin 4 → K, u ≠ 0 ∧ ∀ t, ∃ α β : K, c t = α • u + β • v := by
  obtain ⟨s, hs⟩ := hne
  obtain ⟨a, ha⟩ : ∃ a, c s a ≠ 0 := by
    simpa only [Pi.zero_apply] using Function.ne_iff.mp hs
  by_cases htwo : ∃ t b, c s a * c t b - c s b * c t a ≠ 0
  · obtain ⟨t, b, hD⟩ := htwo
    exact ⟨c s, c t, hs, fun r ↦
      ⟨_, _, eq_smul_add_smul_of_minors (c s) (c t) (c r) a b hD (h s t r a b)⟩⟩
  · push Not at htwo
    refine ⟨c s, 0, hs, fun t ↦ ⟨c t a / c s a, 0, ?_⟩⟩
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero]
    rw [div_mul_eq_mul_div, eq_div_iff ha]
    simpa only [mul_comm] using sub_eq_zero.mp (htwo t j)

/-- Forming a bilinear polynomial respects two scalar-weighted coefficient rows. -/
theorem bilinearPoly_smul_add_smul (u v : Fin 4 → K) (α β : K) :
    bilinearPoly (α • u + β • v) = C α * bilinearPoly u + C β * bilinearPoly v := by
  simp [bilinearPoly, Pi.smul_apply, smul_eq_mul]
  ring

/-- A nonzero coefficient row gives a nonzero bilinear polynomial, over every field. -/
theorem bilinearPoly_ne_zero {c : Fin 4 → K} (hc : c ≠ 0) : bilinearPoly c ≠ 0 := by
  intro h
  have hxy (x y : K) : bil c x y = 0 := by simpa using congrArg (eval ![x, y]) h
  have h3 : c 3 = 0 := by simpa [bil] using hxy 0 0
  have h1 : c 1 = 0 := by simpa [bil, h3] using hxy 1 0
  have h2 : c 2 = 0 := by simpa [bil, h3] using hxy 0 1
  have h0 : c 0 = 0 := by simpa [bil, h1, h2, h3] using hxy 1 1
  exact hc (funext fun i ↦ by fin_cases i <;> assumption)

end IntegrableSystems.BHCC.BilinearRank
