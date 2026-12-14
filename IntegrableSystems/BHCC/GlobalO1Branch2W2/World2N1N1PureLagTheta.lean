module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1PureLagCore

/-!
# World II, stratum `(1,1)`: the first-order lower solves as functions of the bottom value
(lane N11J)

Parametrize the bottom value by `xShift0 P x s` (so `A(x_s) = α s`, `s = 0` is the pole
`x₀ = ψ(x₁)`). The first-order coefficient of the lower solve of face `m` along `ε η` is

`θ_m(s) = Σ_{v ≠ top} (L₀ v + s⁻¹ L₁ v) η(lo m v)`,

`L₀ v = −∂_bot ∂_v P(W₀)/α`, `L₁ v = −∂_v P(W₀)/α`, where `W₀ = splitProfX P (xShift0 P x 0)` is the
layered point on the pole with top value `φ` (`theta1_xShift0`). At `W₀` the grand identity gives
`α ∂_v P(W₀) = ∂_v (botTopDisc P)(midProf m)` (`alpha_mul_pderiv_W0`), so `L₁` is the gradient of
`botTopDisc` at the middle profile, divided by `−α²`: the pole term `λ = s⁻¹` multiplies exactly
the first-order part of `botTopDisc` (§13.2 of `docs/conjectures/o1-branch2-world2.md`, case `r = 1`).
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2

variable {K : Type*} [Field K]

/-- The layered point on the pole, with top value `φ = x4Val`. -/
def poleW0 (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : Vertex 4 → K :=
  splitProfX P (xShift0 P x 0)

theorem splitProfX_xShift0 (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (s : K) :
    splitProfX P (xShift0 P x s) = update (poleW0 P x) bot4V (poleW0 P x bot4V + s) := by
  funext w
  unfold poleW0
  rw [splitProfX_eq_weightFin5, splitProfX_eq_weightFin5, x4Val_xShift0, x4Val_xShift0]
  by_cases hw : w = bot4V
  · subst hw
    rw [update_self]
    simp only [(weightFin5_eq_zero_iff bot4V).mpr rfl]
    simp [xShift0]
    ring
  · rw [update_of_ne hw]
    have hw0 : weightFin5 w ≠ 0 := fun h ↦ hw ((weightFin5_eq_zero_iff w).mp h)
    simp only
    generalize weightFin5 w = k at hw0
    fin_cases k
    · exact absurd rfl hw0
    all_goals simp [xShift0]

/-- **The first-order lower solve as a function of the bottom value.** -/
theorem theta1_xShift0 [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hΔ : allDegDisc P = 0) {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0) {s : K} (hs : s ≠ 0)
    (η : Vertex 5 → K) (m : Fin 5) :
    theta1 P (xShift0 P x s) η m =
      ∑ v : Vertex 4, if v = top4V then 0 else
        (-(MvPolynomial.eval (poleW0 P x) (pderiv bot4V (pderiv v P))) /
            MvPolynomial.eval (midTriple x) (allDegAlpha P) +
          s⁻¹ * (-(MvPolynomial.eval (poleW0 P x) (pderiv v P)) /
            MvPolynomial.eval (midTriple x) (allDegAlpha P))) * η (Fin.insertNth m false v) := by
  classical
  set α := MvPolynomial.eval (midTriple x) (allDegAlpha P) with hαdef
  have hαs : MvPolynomial.eval (midTriple (xShift0 P x s)) (allDegAlpha P) ≠ 0 := by
    rwa [midTriple_xShift0]
  have hAs : MvPolynomial.eval (xShift0 P x s) (allDegA P) = α * s := eval_allDegA_xShift0 P hα s
  have hAs0 : MvPolynomial.eval (xShift0 P x s) (allDegA P) ≠ 0 := by
    rw [hAs]; exact mul_ne_zero hα hs
  have hu0 : ∀ M, PowerSeries.coeff 0 (etaSer η M) = 0 := fun M ↦ by simp [etaSer]
  rw [theta1, coeff_one_genLowerZ hMA hΔ hαs hAs0 hu0]
  unfold ZFormK
  rw [map_neg, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : v = top4V
  · subst hv; simp
  · rw [dif_pos hv, if_neg hv, map_mul, eval_C, eval_X]
    simp only [etaSer, PowerSeries.coeff_C_mul, PowerSeries.coeff_one_X, mul_one]
    rw [hAs]
    -- the affine dependence on `s`
    have hdeg : (pderiv v P).degreeOf bot4V ≤ 1 := (pderiv_degreeOf_le_bt v bot4V P).trans (hMA bot4V)
    have h1 := eval_update_of_degreeOf_le_one hdeg (poleW0 P x) (poleW0 P x bot4V + s)
    have h2 := eval_update_of_degreeOf_le_one hdeg (poleW0 P x) (poleW0 P x bot4V)
    rw [update_eq_self] at h2
    rw [splitProfX_xShift0, h1]
    have hfin : (poleW0 P x bot4V + s) * MvPolynomial.eval (poleW0 P x) (pderiv bot4V (pderiv v P)) +
        MvPolynomial.eval (update (poleW0 P x) bot4V 0) (pderiv v P) =
        MvPolynomial.eval (poleW0 P x) (pderiv v P) +
          s * MvPolynomial.eval (poleW0 P x) (pderiv bot4V (pderiv v P)) := by
      linear_combination -h2
    rw [hfin]
    field_simp
    ring

/-- **At the pole point, the gradient of `P` is the gradient of `botTopDisc` over `α`.** -/
theorem alpha_mul_pderiv_W0 [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hΔ : allDegDisc P = 0) {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0) (v : Vertex 4) :
    MvPolynomial.eval (midTriple x) (allDegAlpha P) * MvPolynomial.eval (poleW0 P x) (pderiv v P) =
      MvPolynomial.eval (midProf (midTriple x)) (pderiv v (botTopDisc P)) := by
  have hα0 : MvPolynomial.eval (midTriple (xShift0 P x 0)) (allDegAlpha P) ≠ 0 := by
    rwa [midTriple_xShift0]
  have hP0 : MvPolynomial.eval (poleW0 P x) P = 0 := eval_splitProfX_eq_zero hMA hΔ hα0
  have hA0 : MvPolynomial.eval (poleW0 P x) (pderiv top4V P) = 0 := by
    rw [poleW0, eval_pderiv_top4V_splitProfX hMA, eval_allDegA_xShift0 P hα 0, mul_zero]
  have hB0 : MvPolynomial.eval (poleW0 P x) (pderiv bot4V P) = 0 :=
    eval_pderiv_bot4V_splitProfX_eq_zero hMA hα0
  have hc11 : MvPolynomial.eval (poleW0 P x) (botTopC11 P) =
      MvPolynomial.eval (midTriple x) (allDegAlpha P) := by
    rw [poleW0, eval_botTopC11_splitProfX hMA, midTriple_xShift0]
  have hg := congrArg (fun R ↦ MvPolynomial.eval (poleW0 P x) (pderiv v R)) (botTop_grand_identity hMA)
  simp only [Derivation.leibniz, map_add, smul_eq_mul, map_mul, hA0, hB0, hP0, hc11] at hg
  -- `∂_v botTopDisc` at `W₀` equals its value at the middle profile
  have hdeg := botTopDisc_deg_bot_top hMA
  have hb : (pderiv v (botTopDisc P)).degreeOf bot4V = 0 :=
    Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt v bot4V _).trans_eq hdeg.1)
  have ht : (pderiv v (botTopDisc P)).degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt v top4V _).trans_eq hdeg.2)
  set W := poleW0 P x
  set M := midProf (midTriple x)
  have e1 := eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hb
    (f := W) (g := update W bot4V (M bot4V)) (fun w hw ↦ by rw [update_of_ne hw])
  have e2 := eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) ht
    (f := update W bot4V (M bot4V)) (g := M) (fun w hw ↦ by
      by_cases hwb : w = bot4V
      · subst hwb; simp
      · rw [update_of_ne hwb]
        have := splitProfX_eq_midProf_of_ne P (xShift0 P x 0) hwb hw
        rw [midTriple_xShift0] at this
        exact this)
  have hWM : MvPolynomial.eval W (pderiv v (botTopDisc P)) =
      MvPolynomial.eval M (pderiv v (botTopDisc P)) := e1.trans e2
  rw [← hWM]
  linear_combination hg

end IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
