module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2TFirstOrder

/-!
# World II, Subcase S2, case (T): the rank condition without a weight-1 pole line (lane S2T)

This module proves no exclusion and discharges no open hypothesis. It discharges the hypothesis
`hsurj` of `S2T.transverse_grad_eq_zero_of_profile` under the conditions of Proposition 4.1 of
`docs/conjectures/o1-s2-top-s2t.md`.

At a layered zero `Z = poleZ x` of the top pair let `D = ∇(∂_top Q)(Z)`, `E = ∇Q(Z, top = 0)`.
Assume `D(bot) ≠ 0`, `D(singV n) ≠ 0` for `n = 0, 1, 2, 3` (no pole line in a weight-1
direction), and `E = −f·D` at the bottom and on weight 1 (the gradient of `Q` at the top value
`f` vanishes there). Then for limit values `ζ_m ≠ f` the five constraint forms
`(E + ζ_m D) · ρ⁽ᵐ⁾` take every value on the directions `ρ` supported on the bottom and weight-1
vertices of the 5-cube (`exists_lowDir_of_delta`: an explicit solution of a `5 × 6` system).

* `transverse_grad_eq_zero_of_profile_of_delta`: Theorem 2 of the dossier in pointwise form, in
  case (T), with the rank condition discharged: all weight-1 and weight-2 partial derivatives of
  `Q(·, top = c)` vanish at the limit points of the five upper faces.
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

/-- The `5 × 6` system `α r₀ + ∑_n δ_n r_{m.succAbove n} = T_m` (`m = 0..4`) is solvable when
`α ≠ 0` and all `δ_n ≠ 0`. -/
theorem exists_solve_faces (α : K) (δ : Fin 4 → K) (hα : α ≠ 0) (hδ : ∀ n, δ n ≠ 0)
    (T : Fin 5 → K) :
    ∃ (r₀ : K) (r : Fin 5 → K),
      ∀ m : Fin 5, α * r₀ + ∑ n : Fin 4, δ n * r (m.succAbove n) = T m := by
  have h0 := hδ 0
  have h1 := hδ 1
  have h2 := hδ 2
  have h3 := hδ 3
  refine ⟨(T 4 - (δ 1 * ((T 0 - T 1) / δ 0) + δ 2 * ((T 0 - T 1) / δ 0 + (T 1 - T 2) / δ 1) +
      δ 3 * ((T 0 - T 1) / δ 0 + (T 1 - T 2) / δ 1 + (T 2 - T 3) / δ 2))) / α,
    ![0, (T 0 - T 1) / δ 0, (T 0 - T 1) / δ 0 + (T 1 - T 2) / δ 1,
      (T 0 - T 1) / δ 0 + (T 1 - T 2) / δ 1 + (T 2 - T 3) / δ 2,
      (T 0 - T 1) / δ 0 + (T 1 - T 2) / δ 1 + (T 2 - T 3) / δ 2 + (T 3 - T 4) / δ 3], ?_⟩
  intro m
  fin_cases m <;> simp [Fin.sum_univ_four, Fin.succAbove] <;> field_simp <;> ring

private theorem sum_low_s2t (F : Vertex 4 → K) (hF : ∀ v, 2 ≤ Cube.weight v → F v = 0) :
    ∑ v, F v = F bot4V + ∑ n : Fin 4, F (singV n) := by
  classical
  have hmem : ∀ v : Vertex 4, v ∉ insert bot4V (Finset.univ.image singV) → 2 ≤ Cube.weight v := by
    decide
  rw [← Finset.sum_subset (Finset.subset_univ (insert bot4V (Finset.univ.image singV)))
    (fun v _ hv ↦ hF v (hmem v hv)),
    Finset.sum_insert (by decide), Finset.sum_image (by decide)]

/-- The direction of the 26 initial data with the value `r₀` at the bottom, `r j` at the
weight-1 vertex `{j}`, and `0` at the pairs and triples. -/
def lowDir (r₀ : K) (r : Fin 5 → K) (S : Vertex 5) : K :=
  if Cube.weight S = 0 then r₀
  else if Cube.weight S = 1 then ∑ j : Fin 5, if S j = true then r j else 0
  else 0

theorem lowDir_of_two_le (r₀ : K) (r : Fin 5 → K) (S : Vertex 5) (h : 2 ≤ Cube.weight S) :
    lowDir r₀ r S = 0 := by
  unfold lowDir
  rw [if_neg (by omega), if_neg (by omega)]

private theorem lowEta_lowDir_bot (r₀ : K) (r : Fin 5 → K) (m : Fin 5) :
    lowEta (lowDir r₀ r) m bot4V = r₀ := by
  have h1 : (bot4V : Vertex 4) ≠ top4V := by decide
  have h2 : Cube.weight (Fin.insertNth m false bot4V : Vertex 5) = 0 := by revert m; decide
  unfold lowEta lowDir
  rw [if_neg h1, if_pos h2]

private theorem lowEta_lowDir_sing (r₀ : K) (r : Fin 5 → K) (m : Fin 5) (n : Fin 4) :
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

private theorem lowEta_lowDir_high (r₀ : K) (r : Fin 5 → K) (m : Fin 5) (v : Vertex 4)
    (hv : 2 ≤ Cube.weight v) : lowEta (lowDir r₀ r) m v = 0 := by
  unfold lowEta
  split_ifs with h
  · rfl
  · have hw : Cube.weight (Fin.insertNth m false v : Vertex 5) = Cube.weight v := by
      revert m v; decide
    exact lowDir_of_two_le _ _ _ (by omega)

theorem poleN_lowDir (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (r₀ : K) (r : Fin 5 → K)
    (m : Fin 5) :
    poleN Q x (lowDir r₀ r) m =
      eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) * r₀ +
        ∑ n : Fin 4, eval (poleZ x) (pderiv (singV n) (pderiv top4V Q)) * r (m.succAbove n) := by
  unfold poleN
  rw [sum_low_s2t _ (fun v hv ↦ by rw [lowEta_lowDir_high _ _ _ _ hv, mul_zero])]
  simp only [lowEta_lowDir_bot, lowEta_lowDir_sing]

theorem poleM_lowDir (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (r₀ : K) (r : Fin 5 → K)
    (m : Fin 5) :
    poleM Q x (lowDir r₀ r) m =
      eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) * r₀ +
        ∑ n : Fin 4, eval (poleZ x) (pderiv (singV n) (killVarBT top4V Q)) *
          r (m.succAbove n) := by
  unfold poleM
  rw [sum_low_s2t _ (fun v hv ↦ by rw [lowEta_lowDir_high _ _ _ _ hv, mul_zero])]
  simp only [lowEta_lowDir_bot, lowEta_lowDir_sing]

/-- **The rank condition without a weight-1 pole line** (Proposition 4.1 of the dossier). If
`∇A(Z)` is nonzero at the bottom and at the four weight-1 vertices, and `∇B(Z) = −f ∇A(Z)` at
these five vertices, then for `ζ_m ≠ f` every value `T` of the five constraint forms
`(∇B(Z) + ζ_m ∇A(Z)) · ρ⁽ᵐ⁾` is attained by a direction supported on the bottom and weight-1
vertices of the 5-cube. -/
theorem exists_lowDir_of_delta (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (ζ : Fin 5 → K)
    (f : K)
    (hα : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hδ : ∀ n : Fin 4, eval (poleZ x) (pderiv (singV n) (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (hE1 : ∀ n : Fin 4, eval (poleZ x) (pderiv (singV n) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (singV n) (pderiv top4V Q)))
    (hζ : ∀ m, ζ m ≠ f) (T : Fin 5 → K) :
    ∃ ρ : Vertex 5 → K, (∀ S, 2 ≤ Cube.weight S → ρ S = 0) ∧
      ∀ m, poleM Q x ρ m + ζ m * poleN Q x ρ m = T m := by
  obtain ⟨r₀, r, hr⟩ := exists_solve_faces (eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (fun n ↦ eval (poleZ x) (pderiv (singV n) (pderiv top4V Q))) hα hδ
    (fun m ↦ T m / (ζ m - f))
  refine ⟨lowDir r₀ r, fun S hS ↦ lowDir_of_two_le _ _ _ hS, fun m ↦ ?_⟩
  have hm : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) * r₀ +
      ∑ n : Fin 4, eval (poleZ x) (pderiv (singV n) (pderiv top4V Q)) * r (m.succAbove n) =
        T m / (ζ m - f) := hr m
  have hz : ζ m - f ≠ 0 := sub_ne_zero.mpr (hζ m)
  rw [poleM_lowDir, poleN_lowDir, hEb]
  simp only [hE1]
  have hs : ∑ n : Fin 4, -f * eval (poleZ x) (pderiv (singV n) (pderiv top4V Q)) *
        r (m.succAbove n) =
      -f * ∑ n : Fin 4, eval (poleZ x) (pderiv (singV n) (pderiv top4V Q)) *
        r (m.succAbove n) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hT : T m = (ζ m - f) * (T m / (ζ m - f)) := by field_simp
  rw [hs, hT, ← hm]
  ring

/-- **Case (T), no weight-1 pole line: the transverse gradient vanishes at the blown-up point**
(Theorem 2 of the dossier, pointwise, with Proposition 4.1). Let `Z = poleZ x` be a layered zero
of the top pair at which `∇A(Z)` is nonzero at the bottom and at the four weight-1 vertices and
`∇B(Z) = −f ∇A(Z)` there. Let `η` be a direction with nonzero first-order lower slopes and limit
values `≠ f`, such that all five upper faces are regular at their limit points. If
`Q(·, top = c)` vanishes on the collapsed profile over `(x 2, x 3)` (case (T)), then every
weight-1 and weight-2 partial derivative of `Q(·, top = c)` vanishes at the limit points. -/
theorem transverse_grad_eq_zero_of_profile_of_delta [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0)
    (x : Fin 4 → K) (hA0 : eval (poleZ x) (pderiv top4V Q) = 0)
    (hB0 : eval (poleZ x) (killVarBT top4V Q) = 0) (f : K)
    (hα : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hδ : ∀ n : Fin 4, eval (poleZ x) (pderiv (singV n) (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (hE1 : ∀ n : Fin 4, eval (poleZ x) (pderiv (singV n) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (singV n) (pderiv top4V Q)))
    (η : Vertex 5 → K) (hN : ∀ m : Fin 5, poleN Q x η m ≠ 0)
    (hζ : ∀ m : Fin 5, poleLim Q x η m ≠ f) (c : K)
    (hreg : ∀ k : Fin 5, tSlope Q x η k ≠ 0)
    (hprof : ∀ P : Vertex 4 → K, (∀ v, Cube.weight v = 1 → P v = x 2) →
      (∀ v, Cube.weight v = 2 → P v = x 3) → eval P (topAt c Q) = 0)
    (i : Fin 5) (v₀ : Vertex 4) (hv : Cube.weight v₀ = 1 ∨ Cube.weight v₀ = 2) :
    tGrad Q x η c i v₀ = 0 :=
  transverse_grad_eq_zero_of_profile hMA hcross x hA0 hB0 η hN c hreg hprof
    (fun Δ ↦ exists_lowDir_of_delta Q x (poleLim Q x η) f hα hδ hEb hE1 hζ
      (fun m ↦ poleM Q x Δ m + poleLim Q x η m * poleN Q x Δ m))
    i v₀ hv

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
