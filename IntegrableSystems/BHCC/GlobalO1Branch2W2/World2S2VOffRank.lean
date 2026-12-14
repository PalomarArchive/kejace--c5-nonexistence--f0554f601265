module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2VOffTransfer
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2TRank

/-!
# World II, S2, case (T): the rank condition on a pole line (lane S2V)

This module proves no exclusion and discharges no open hypothesis of the O1 chain. It is the
rank lemma for `HypWorldIIS2FifthTopPoleLine` in direction `0`, the kernel-checked form of the
exact computation `scripts/cas/o1-s2v/` (§4.3 of `docs/conjectures/o1-s2-top-s2t.md`).

Configuration: the base data `a⁰(s)` move the weight-1 initial value `a₀` along the pole line.
Lower face `0` does not see `a₀` and sits at the layered pole point `W`; the lower faces
`m = 1, …, 4` see it at their weight-1 slot `0` and sit at `W' = W + s·e_{singV 0}`. With a pole
line in direction `0` all five are zeros of the top pair. Write `c_m = ∇B + ζ_m ∇A` at the base
point of face `m` (the coefficient vector of the constraint form of face `m`), restricted to the
bottom and weight-1 vertices; let `ζ_1 = … = ζ_4`, so that `c_1 = … = c_4 =: (β; γ)`, and let
`c_0 =: (α; δ)` with `δ₀ = 0` (the pole line).

* `exists_solve_faces_poleLine`: the `5 × 5` system of the constraint forms in the bottom and the
  four weight-1 coordinates `{1}, …, {4}` is solvable when `γ₁γ₂γ₃ ≠ 0` and
  `β (δ₁ + δ₂ + δ₃) ≠ α (γ₁ + γ₂ + γ₃)`. (The exact computation shows that this minor, times
  `ζ − f`, is the only nonzero maximal minor of the bottom and weight-1 block.)
* `offN_lowDir`, `offM_lowDir`: the constraint forms on the directions of `lowDir`.
* `exists_lowDir_offPoleLine`: the rank condition (`hsolve` of `homogPart_upLimB_eq_zero`, for
  every pair, with a direction supported on the bottom and weight-1 vertices) at general base data
  whose lower faces `1, …, 4` have the same coefficient vector, under the two conditions above.

**Warning: not applicable on the pole family.** On an actual pole line the condition
`β Σδ ≠ α Σγ` never holds: `(A, B)` vanish at `W(x) + s·e_{singV 0}` for all generic pole
parameters `x` and all `s`, and differentiating in `x₁` gives `Σ_{n≥1} γ_n = −∂₁ψ · β` at `W'`
and `Σ_{n≥1} δ_n = −∂₁ψ · α` at `W`, so the minor is identically `0`. The low block has rank 4
there (`scripts/cas/o1-s2v/results/s2v-offfamily-constrained.txt`), and the rank condition must
use pair and triple coordinates (`homogPart_upLimB_eq_zero` allows this). This module is kept as
the exact record of that computation; it is not a step of a proof.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-- **The constraint system on a pole line in direction `0`.** Row `0` has coefficients
`(α; δ)` with `δ₀ = 0`, rows `1, …, 4` have coefficients `(β; γ)`; the unknown at `{0}` is `0`. -/
theorem exists_solve_faces_poleLine (α β : K) (δ γ : Fin 4 → K) (hδ0 : δ 0 = 0)
    (hγ1 : γ 1 ≠ 0) (hγ2 : γ 2 ≠ 0) (hγ3 : γ 3 ≠ 0)
    (hdet : β * (δ 1 + δ 2 + δ 3) - α * (γ 1 + γ 2 + γ 3) ≠ 0) (T : Fin 5 → K) :
    ∃ (r₀ : K) (r : Fin 5 → K), r 0 = 0 ∧
      α * r₀ + ∑ n : Fin 4, δ n * r ((0 : Fin 5).succAbove n) = T 0 ∧
      ∀ m : Fin 5, m ≠ 0 → β * r₀ + ∑ n : Fin 4, γ n * r (m.succAbove n) = T m := by
  set a1 := (T 2 - T 1) / γ 1 with ha1
  set a2 := (T 3 - T 2) / γ 2 with ha2
  set a3 := (T 4 - T 3) / γ 3 with ha3
  set Sγ := γ 1 + γ 2 + γ 3
  set Sδ := δ 1 + δ 2 + δ 3
  set U1 := T 1 - γ 1 * (a3 + a2) - γ 2 * a3 with hU1
  set U0 := T 0 - δ 1 * (a3 + a2) - δ 2 * a3 with hU0
  set dt := β * Sδ - α * Sγ with hdt
  set r₀ := (U1 * Sδ - U0 * Sγ) / dt with hr₀
  set y := (β * U0 - α * U1) / dt with hy
  have e1 : β * r₀ + Sγ * y = U1 := by
    rw [hr₀, hy]; field_simp; rw [hdt]; ring
  have e0 : α * r₀ + Sδ * y = U0 := by
    rw [hr₀, hy]; field_simp; rw [hdt]; ring
  have g1 : γ 1 * a1 = T 2 - T 1 := by rw [ha1]; field_simp
  have g2 : γ 2 * a2 = T 3 - T 2 := by rw [ha2]; field_simp
  have g3 : γ 3 * a3 = T 4 - T 3 := by rw [ha3]; field_simp
  refine ⟨r₀, ![0, y + a3 + a2 + a1, y + a3 + a2, y + a3, y], rfl, ?_, ?_⟩
  · simp only [Fin.sum_univ_four, hδ0]
    simp [Fin.succAbove]
    linear_combination e0
  · intro m hm
    fin_cases m
    · exact absurd rfl hm
    · simp only [Fin.sum_univ_four]
      simp [Fin.succAbove]
      linear_combination e1
    · simp only [Fin.sum_univ_four]
      simp [Fin.succAbove]
      linear_combination e1 + g1
    · simp only [Fin.sum_univ_four]
      simp [Fin.succAbove]
      linear_combination e1 + g1 + g2
    · simp only [Fin.sum_univ_four]
      simp [Fin.succAbove]
      linear_combination e1 + g1 + g2 + g3

private theorem sum_low_or (F : Vertex 4 → K) (hF : ∀ v, 2 ≤ Cube.weight v → F v = 0) :
    ∑ v, F v = F bot4V + ∑ n : Fin 4, F (singV n) := by
  classical
  have hmem : ∀ v : Vertex 4, v ∉ insert bot4V (Finset.univ.image singV) → 2 ≤ Cube.weight v := by
    decide
  rw [← Finset.sum_subset (Finset.subset_univ (insert bot4V (Finset.univ.image singV)))
    (fun v _ hv ↦ hF v (hmem v hv)),
    Finset.sum_insert (by decide), Finset.sum_image (by decide)]

private theorem lowEta_lowDir_bot_or (r₀ : K) (r : Fin 5 → K) (m : Fin 5) :
    lowEta (lowDir r₀ r) m bot4V = r₀ := by
  have h1 : (bot4V : Vertex 4) ≠ top4V := by decide
  have h2 : Cube.weight (Fin.insertNth m false bot4V : Vertex 5) = 0 := by revert m; decide
  unfold lowEta lowDir
  rw [if_neg h1, if_pos h2]

private theorem lowEta_lowDir_sing_or (r₀ : K) (r : Fin 5 → K) (m : Fin 5) (n : Fin 4) :
    lowEta (lowDir r₀ r) m (singV n) = r (m.succAbove n) := by
  have h1 : singV n ≠ top4V := by revert n; decide
  have h2 : Cube.weight (Fin.insertNth m false (singV n) : Vertex 5) = 1 := by
    revert m n; decide
  have h3 : ∀ j : Fin 5,
      ((Fin.insertNth m false (singV n) : Vertex 5) j = true) ↔ j = m.succAbove n := by
    revert m n; decide
  unfold lowEta lowDir
  rw [if_neg h1, if_neg (by omega), if_pos h2]
  simp only [h3, Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem lowEta_lowDir_high_or (r₀ : K) (r : Fin 5 → K) (m : Fin 5) (v : Vertex 4)
    (hv : 2 ≤ Cube.weight v) : lowEta (lowDir r₀ r) m v = 0 := by
  unfold lowEta
  split_ifs with h
  · rfl
  · have hw : Cube.weight (Fin.insertNth m false v : Vertex 5) = Cube.weight v := by
      revert m v; decide
    exact lowDir_of_two_le _ _ _ (by omega)

theorem offN_lowDir (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (r₀ : K)
    (r : Fin 5 → K) (m : Fin 5) :
    offN Q b (lowDir r₀ r) m =
      eval (lower4 b m) (pderiv bot4V (pderiv top4V Q)) * r₀ +
        ∑ n : Fin 4, eval (lower4 b m) (pderiv (singV n) (pderiv top4V Q)) *
          r (m.succAbove n) := by
  unfold offN
  rw [sum_low_or _ (fun v hv ↦ by rw [lowEta_lowDir_high_or _ _ _ _ hv, mul_zero])]
  simp only [lowEta_lowDir_bot_or, lowEta_lowDir_sing_or]

theorem offM_lowDir (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (r₀ : K)
    (r : Fin 5 → K) (m : Fin 5) :
    offM Q b (lowDir r₀ r) m =
      eval (lower4 b m) (pderiv bot4V (killVarBT top4V Q)) * r₀ +
        ∑ n : Fin 4, eval (lower4 b m) (pderiv (singV n) (killVarBT top4V Q)) *
          r (m.succAbove n) := by
  unfold offM
  rw [sum_low_or _ (fun v hv ↦ by rw [lowEta_lowDir_high_or _ _ _ _ hv, mul_zero])]
  simp only [lowEta_lowDir_bot_or, lowEta_lowDir_sing_or]

/-- The coefficient of the constraint form of lower face `m` at the vertex `v`:
`∂_v B + ζ ∂_v A` at the base point of face `m`. -/
def offCoef (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (ζ : K) (m : Fin 5)
    (v : Vertex 4) : K :=
  eval (lower4 b m) (pderiv v (killVarBT top4V Q)) +
    ζ * eval (lower4 b m) (pderiv v (pderiv top4V Q))

theorem offCons_lowDir (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (ζ : K) (r₀ : K)
    (r : Fin 5 → K) (m : Fin 5) :
    offM Q b (lowDir r₀ r) m + ζ * offN Q b (lowDir r₀ r) m =
      offCoef Q b ζ m bot4V * r₀ + ∑ n : Fin 4, offCoef Q b ζ m (singV n) * r (m.succAbove n) := by
  rw [offM_lowDir, offN_lowDir]
  have hs : ∑ n : Fin 4, offCoef Q b ζ m (singV n) * r (m.succAbove n) =
      ∑ n : Fin 4, eval (lower4 b m) (pderiv (singV n) (killVarBT top4V Q)) * r (m.succAbove n) +
        ζ * ∑ n : Fin 4, eval (lower4 b m) (pderiv (singV n) (pderiv top4V Q)) *
          r (m.succAbove n) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by unfold offCoef; ring
  rw [hs]
  unfold offCoef
  ring

/-- **The rank condition on a pole line in direction `0`.** Let the lower faces `1, …, 4` of `b`
have the same coefficient vector `(β; γ)` at the bottom and on weight 1 (they sit at one base
point and have one limit value), and let face `0` have `(α; δ)` with `δ₀ = 0`. If
`γ₁γ₂γ₃ ≠ 0` and `β (δ₁ + δ₂ + δ₃) ≠ α (γ₁ + γ₂ + γ₃)`, every value of the five constraint forms
is attained by a direction supported on the bottom and weight-1 vertices. -/
theorem exists_lowDir_offPoleLine (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (ζ : Fin 5 → K)
    (hsame : ∀ m : Fin 5, m ≠ 0 → ∀ v : Vertex 4,
      offCoef Q b (ζ m) m v = offCoef Q b (ζ 1) 1 v)
    (hδ0 : offCoef Q b (ζ 0) 0 (singV 0) = 0)
    (hγ1 : offCoef Q b (ζ 1) 1 (singV 1) ≠ 0) (hγ2 : offCoef Q b (ζ 1) 1 (singV 2) ≠ 0)
    (hγ3 : offCoef Q b (ζ 1) 1 (singV 3) ≠ 0)
    (hdet : offCoef Q b (ζ 1) 1 bot4V * (offCoef Q b (ζ 0) 0 (singV 1) +
        offCoef Q b (ζ 0) 0 (singV 2) + offCoef Q b (ζ 0) 0 (singV 3)) -
      offCoef Q b (ζ 0) 0 bot4V * (offCoef Q b (ζ 1) 1 (singV 1) +
        offCoef Q b (ζ 1) 1 (singV 2) + offCoef Q b (ζ 1) 1 (singV 3)) ≠ 0)
    (T : Fin 5 → K) :
    ∃ ρ : Vertex 5 → K, (∀ S, 2 ≤ Cube.weight S → ρ S = 0) ∧
      ∀ m, offM Q b ρ m + ζ m * offN Q b ρ m = T m := by
  obtain ⟨r₀, r, -, h0, hm⟩ := exists_solve_faces_poleLine (offCoef Q b (ζ 0) 0 bot4V)
    (offCoef Q b (ζ 1) 1 bot4V) (fun n ↦ offCoef Q b (ζ 0) 0 (singV n))
    (fun n ↦ offCoef Q b (ζ 1) 1 (singV n)) hδ0 hγ1 hγ2 hγ3 hdet T
  refine ⟨lowDir r₀ r, fun S hS ↦ lowDir_of_two_le _ _ _ hS, fun m ↦ ?_⟩
  rw [offCons_lowDir]
  by_cases hm0 : m = 0
  · subst hm0; exact h0
  · rw [hsame m hm0 bot4V]
    simp only [hsame m hm0 (singV _)]
    exact hm m hm0

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
