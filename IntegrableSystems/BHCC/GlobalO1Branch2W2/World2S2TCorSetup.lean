module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2TRank
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FifthGlobal

/-!
# World II, Subcase S2, case (T): set-up for Corollary 4.2 (lane S2U)

This module proves no exclusion and discharges no open hypothesis. It supplies the pieces of
Corollary 4.2 of `docs/conjectures/o1-s2-top-s2t.md` that the tools `World2S2TFirstOrder`,
`World2S2TRank` left as hypotheses.

* `topAt_eq_zero_of_topPropAt` (missing piece (a)): if `TopPropAt Q b q r` holds for every
  bottom value `b`, and `α(q, r, t) ≠ 0`, then `Q(·, top = c)`, `c = −β(q, r, t)/α(q, r, t)`,
  vanishes at every point whose weight-1 entries are `q` and whose weight-2 entries are `r`
  (bottom and weight-3 entries arbitrary). Only `Δ = 0` is used.
* `exists_eta_const` (missing piece (b)): at a layered zero of the top pair without a weight-1
  pole line, with `∇B = −f ∇A` at the bottom and on weight 1 and with the weight-2 part of
  `∇B + f ∇A` nonzero, every value `ζ ≠ f` is the common first-order limit of the five lower
  solves along some direction `η` with nonzero lower slopes.
* `upLim_const`: if all five limits equal `ζ`, every upper face tends to the layered point
  `(x₁, x₂, x₃, ζ)`.
* conversions between `poleZ`, `topProfile`, `layeredGradA`/`layeredGradB` and the layer
  polynomials `allDegA`, `allDegB`, `α`, `β`.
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
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-! ### Conversions -/

private theorem pderiv_top_top_eq_zero_su {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) :
    pderiv top4V (pderiv top4V Q) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hmem
  have h0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
  obtain ⟨d, hd, hdi⟩ := (MvPolynomial.mem_vars_iff_mem_support top4V).mp hmem
  have h1 := monomial_le_degreeOf top4V hd
  rw [h0] at h1
  exact (Finsupp.mem_support_iff.mp hdi) (by omega)

/-- The slope `∂_top Q` does not depend on the top entry. -/
theorem eval_pderiv_top_update_top {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (P : Vertex 4 → K) (z : K) :
    eval (update P top4V z) (pderiv top4V Q) = eval (update P top4V 0) (pderiv top4V Q) := by
  have h := eval_update_of_degreeOf_le_one
    ((pderiv_degreeOf_le_bt top4V top4V Q).trans (hMA top4V)) P z
  rw [pderiv_top_top_eq_zero_su hMA, map_zero, mul_zero, zero_add] at h
  exact h

/-- `Q(·, top = c)` does not depend on the top entry. -/
theorem eval_topAt_update_top {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (c : K)
    (P : Vertex 4 → K) (z : K) :
    eval (update P top4V z) (topAt c Q) = eval (update P top4V 0) (topAt c Q) := by
  unfold topAt
  simp only [map_add, map_mul, eval_C, eval_killVarBT, update_idem]
  rw [eval_pderiv_top_update_top hMA, eval_pderiv_top_update_top hMA P 0]

theorem eval_topAt_topProfile {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (c : K)
    (b q r : K) (y : Fin 4 → K) (z : K) :
    eval (topProfile b q r y z) (topAt c Q) =
      eval y (topB Q b q r) + c * eval y (topA Q b q r) := by
  rw [← topProfile_update_top4V b q r y 0 z, eval_topAt_update_top hMA, topProfile_update_top4V,
    eval_topB, eval_topA]
  unfold topAt
  simp only [map_add, map_mul, eval_C, eval_killVarBT, topProfile_update_top4V]

private theorem topProfile_update_bot_su (b b' q r : K) (y : Fin 4 → K) (z : K) :
    update (topProfile b q r y z) bot4V b' = topProfile b' q r y z := by
  funext v
  by_cases hv : v = bot4V
  · subst hv; simp [topProfile, (by decide : Cube.weight (bot4V : Vertex 4) = 0)]
  · rw [update_of_ne hv]
    have hw : Cube.weight v ≠ 0 := fun h ↦ hv (by revert v; decide)
    simp [topProfile, hw]

/-- A point whose weight-1 entries are `q` and whose weight-2 entries are `r` is a profile. -/
theorem eq_topProfile_of_weights (P : Vertex 4 → K) (q r : K)
    (h1 : ∀ v, Cube.weight v = 1 → P v = q) (h2 : ∀ v, Cube.weight v = 2 → P v = r) :
    P = topProfile (P bot4V) q r (fun n ↦ P (lagW3 n)) (P top4V) := by
  funext v
  have hle := Cube.CountingCompletion.weight_le v
  have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
      Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
  rcases hcases with h | h | h | h | h
  · have hb : v = bot4V := by revert v; decide
    subst hb; simp [topProfile, h]
  · simp [topProfile, h, h1 v h]
  · simp [topProfile, h, h2 v h]
  · simp [topProfile, h, lagW3_lagW3Idx h]
  · have ht : v = top4V := (weight_eq_four_iff v).mp h
    subst ht; simp [topProfile, h]

private theorem eval_allDegA_su (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegA P) =
      eval ![x₁, x₂, t] (allDegAlpha P) * x₀ + eval ![x₁, x₂, t] (allDegGamma P) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]
  rfl

private theorem eval_allDegB_su (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegB P) =
      eval ![x₁, x₂, t] (allDegBeta P) * x₀ + eval ![x₁, x₂, t] (allDegDelta P) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegB, map_add, map_mul, eval_rename, eval_X, hs]
  rfl

/-! ### Missing piece (a): the profile hypothesis from `TopPropAt` -/

/-- **Case (T) on the collapsed profile.** Let `TopPropAt Q b q r` hold for every bottom value
`b`, let `Δ = 0` and `α(q, r, t) ≠ 0`. Then `Q(·, top = c)` with `c = −β(q, r, t)/α(q, r, t)`
vanishes at every point whose weight-1 entries are `q` and whose weight-2 entries are `r`. -/
theorem topAt_eq_zero_of_topPropAt [CharZero K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hΔ : allDegDisc Q = 0) {q r t : K} (hT : ∀ b : K, TopPropAt Q b q r)
    (hα : eval ![q, r, t] (allDegAlpha Q) ≠ 0) (P : Vertex 4 → K)
    (h1 : ∀ v, Cube.weight v = 1 → P v = q) (h2 : ∀ v, Cube.weight v = 2 → P v = r) :
    eval P (topAt (-eval ![q, r, t] (allDegBeta Q) / eval ![q, r, t] (allDegAlpha Q)) Q) = 0 := by
  set α := eval ![q, r, t] (allDegAlpha Q) with hαdef
  set β := eval ![q, r, t] (allDegBeta Q) with hβdef
  set γ := eval ![q, r, t] (allDegGamma Q) with hγdef
  set δ := eval ![q, r, t] (allDegDelta Q) with hδdef
  set c := -β / α with hc
  have hdisc : α * δ - β * γ = 0 := by
    have h := congrArg (MvPolynomial.eval ![q, r, t]) hΔ
    simp only [allDegDisc, map_sub, map_mul, map_zero] at h
    exact h
  set y : Fin 4 → K := fun n ↦ P (lagW3 n)
  -- the value on the profile with bottom `b`
  have hgood : ∀ b : K, α * b + γ ≠ 0 →
      eval y (topB Q b q r) + c * eval y (topA Q b q r) = 0 := by
    intro b hb
    have hp := hT b y (fun _ ↦ t)
    obtain ⟨hAd, hBd⟩ := eval_diag_topA_topB_eq_allDeg hMA b q r t
    rw [hAd, hBd, eval_allDegA_su, eval_allDegB_su] at hp
    rw [← hαdef, ← hβdef, ← hγdef, ← hδdef] at hp
    have hb' : α * b + γ ≠ 0 := hb
    have hδ' : δ = β * γ / α := by rw [eq_div_iff hα]; linear_combination hdisc
    have hB : β * b + δ = (β / α) * (α * b + γ) := by
      rw [hδ', mul_add, ← mul_assoc, div_mul_cancel₀ β hα, div_mul_eq_mul_div]
    rw [hc]
    have : (eval y (topB Q b q r) + -β / α * eval y (topA Q b q r)) * (α * b + γ) = 0 := by
      rw [show β * b + δ = β / α * (α * b + γ) from hB] at hp
      linear_combination hp
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd (by linear_combination h) hb'
  -- the value is affine in the bottom
  have hdeg : (topAt c Q).degreeOf bot4V ≤ 1 := by
    unfold topAt
    refine (degreeOf_add_le bot4V _ _).trans (max_le ((degreeOf_killVarBT_le top4V bot4V Q).trans
      (hMA bot4V)) ?_)
    exact (degreeOf_C_mul_le _ bot4V c).trans
      ((IntegrableSystems.BHCC.GlobalO1LevelIdeal.degreeOf_pderiv_le' top4V bot4V Q).trans
        (hMA bot4V))
  have haff : ∀ b : K, eval y (topB Q b q r) + c * eval y (topA Q b q r) =
      b * eval (topProfile 0 q r y 0) (pderiv bot4V (topAt c Q)) +
        eval (topProfile 0 q r y 0) (topAt c Q) := by
    intro b
    have h := eval_update_of_degreeOf_le_one hdeg (topProfile 0 q r y 0) b
    rw [topProfile_update_bot_su, topProfile_update_bot_su, eval_topAt_topProfile hMA] at h
    rw [h, eval_topAt_topProfile hMA]
  have hb1 : α * ((1 - γ) / α) + γ ≠ 0 := by field_simp; simp
  have hb2 : α * ((2 - γ) / α) + γ ≠ 0 := by field_simp; norm_num
  have e1 := hgood _ hb1
  have e2 := hgood _ hb2
  rw [haff] at e1 e2
  have hS : eval (topProfile 0 q r y 0) (pderiv bot4V (topAt c Q)) = 0 := by
    have h3 : ((1 - γ) / α - (2 - γ) / α) *
        eval (topProfile 0 q r y 0) (pderiv bot4V (topAt c Q)) = 0 := by
      linear_combination e1 - e2
    have hne : (1 - γ) / α - (2 - γ) / α ≠ 0 := by
      rw [div_sub_div_same]; exact div_ne_zero (by ring_nf; norm_num) hα
    exact (mul_eq_zero.mp h3).resolve_left hne
  have hG : eval (topProfile 0 q r y 0) (topAt c Q) = 0 := by
    rw [hS, mul_zero, zero_add] at e1; exact e1
  rw [eq_topProfile_of_weights P q r h1 h2, eval_topAt_topProfile hMA, haff, hS, hG]
  ring

/-! ### Layered points -/

theorem poleZ_eq_topProfile (x₀ x₁ x₂ x₃ : K) :
    poleZ ![x₀, x₁, x₂, x₃] = topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 := by
  rw [topProfile_diag]; rfl

theorem poleZ_top (x : Fin 4 → K) : poleZ x top4V = 0 := by
  simp [poleZ, weightFin5_top4V]

/-- Off the top, the gradient of `Q(·, top = 0)` at `poleZ x` is the gradient of `Q`. -/
theorem eval_poleZ_pderiv_killVar {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x : Fin 4 → K) (v : Vertex 4) (hv : v ≠ top4V) :
    eval (poleZ x) (pderiv v (killVarBT top4V Q)) = eval (poleZ x) (pderiv v Q) := by
  have hdec := eq_killVarBT_add_X_mul_pderiv (hMA top4V)
  have hvt : top4V ≠ v := Ne.symm hv
  conv_rhs => rw [hdec]
  rw [map_add, Derivation.leibniz, pderiv_X, Pi.single_eq_of_ne hvt, smul_zero, add_zero,
    smul_eq_mul, map_add, map_mul, eval_X, poleZ_top, zero_mul, add_zero]

theorem eval_poleZ_layeredGradA (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K)
    (v : Vertex 4) :
    eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv v (pderiv top4V Q)) =
      layeredGradA Q x₀ x₁ x₂ x₃ v := by
  rw [poleZ_eq_topProfile]; rfl

theorem eval_poleZ_layeredGradB {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x₀ x₁ x₂ x₃ : K) (v : Vertex 4) (hv : v ≠ top4V) :
    eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv v (killVarBT top4V Q)) =
      layeredGradB Q x₀ x₁ x₂ x₃ v := by
  rw [eval_poleZ_pderiv_killVar hMA _ v hv, poleZ_eq_topProfile]; rfl

theorem eval_poleZ_pderiv_top {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x₀ x₁ x₂ x₃ : K) :
    eval (poleZ ![x₀, x₁, x₂, x₃]) (pderiv top4V Q) = eval ![x₀, x₁, x₂, x₃] (allDegA Q) := by
  rw [poleZ_eq_topProfile, ← eval_topA]
  exact (eval_diag_topA_topB_eq_allDeg hMA x₀ x₁ x₂ x₃).1

theorem eval_poleZ_killVar {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x₀ x₁ x₂ x₃ : K) :
    eval (poleZ ![x₀, x₁, x₂, x₃]) (killVarBT top4V Q) = eval ![x₀, x₁, x₂, x₃] (allDegB Q) := by
  rw [eval_killVarBT, ← poleZ_top ![x₀, x₁, x₂, x₃], update_eq_self, poleZ_eq_topProfile,
    ← eval_topB]
  exact (eval_diag_topA_topB_eq_allDeg hMA x₀ x₁ x₂ x₃).2

private theorem wt_ins_true_su (k : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth k true v : Vertex 5) = Cube.weight v + 1 := by
  revert k v; decide

private theorem wt5_su (v : Vertex 4) : (weightFin5 v : ℕ) = Cube.weight v := by
  revert v; decide

/-- **Equal limit values.** If all five lower limits are `ζ`, every upper face tends to the
layered point `(x₁, x₂, x₃, ζ)` (top `0`). -/
theorem upLim_const (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (ζ : K) (k : Fin 5) :
    upLim Q x (fun _ ↦ ζ) k = poleZ ![x 1, x 2, x 3, ζ] := by
  funext v
  have hw := wt_ins_true_su k v
  have h5 := wt5_su v
  have hle := Cube.CountingCompletion.weight_le v
  unfold upLim poleZ
  have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
      Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
  rcases hcases with h | h | h | h | h
  · have hlt : Cube.weight (Fin.insertNth k true v : Vertex 5) < 4 := by omega
    rw [dif_pos hlt]
    have e : weightFin5 v = 0 := Fin.ext (by rw [h5, h]; rfl)
    rw [e]
    have key : ∀ i : Fin 5, (i : ℕ) = 1 →
        (![x 0, x 1, x 2, x 3, x4Val Q x] : Fin 5 → K) i = x 1 := by
      intro i hi; have : i = 1 := Fin.ext hi
      subst this; rfl
    exact key _ (by simp only; omega)
  · have hlt : Cube.weight (Fin.insertNth k true v : Vertex 5) < 4 := by omega
    rw [dif_pos hlt]
    have e : weightFin5 v = 1 := Fin.ext (by rw [h5, h]; rfl)
    rw [e]
    have key : ∀ i : Fin 5, (i : ℕ) = 2 →
        (![x 0, x 1, x 2, x 3, x4Val Q x] : Fin 5 → K) i = x 2 := by
      intro i hi; have : i = 2 := Fin.ext hi
      subst this; rfl
    exact key _ (by simp only; omega)
  · have hlt : Cube.weight (Fin.insertNth k true v : Vertex 5) < 4 := by omega
    rw [dif_pos hlt]
    have e : weightFin5 v = 2 := Fin.ext (by rw [h5, h]; rfl)
    rw [e]
    have key : ∀ i : Fin 5, (i : ℕ) = 3 →
        (![x 0, x 1, x 2, x 3, x4Val Q x] : Fin 5 → K) i = x 3 := by
      intro i hi; have : i = 3 := Fin.ext hi
      subst this; rfl
    exact key _ (by simp only; omega)
  · have hlt : ¬ Cube.weight (Fin.insertNth k true v : Vertex 5) < 4 := by omega
    rw [dif_neg hlt, if_pos (by omega)]
    have e : weightFin5 v = 3 := Fin.ext (by rw [h5, h]; rfl)
    rw [e]; rfl
  · have hlt : ¬ Cube.weight (Fin.insertNth k true v : Vertex 5) < 4 := by omega
    rw [dif_neg hlt, if_neg (by omega)]
    have e : weightFin5 v = 4 := Fin.ext (by rw [h5, h]; rfl)
    rw [e]; rfl

/-! ### Missing piece (b): a direction with given equal limit values -/

/-- The weight-2 linear form `σ ↦ ∑_{|v| = 2} G v · σ_{lo_m v}` of lower face `m`. -/
private def faceForm (G : Vertex 4 → K) (m : Fin 5) : MvPolynomial (Vertex 5) K :=
  ∑ v : Vertex 4, C (if Cube.weight v = 2 then G v else 0) * X (Fin.insertNth m false v)

private theorem eval_faceForm (G : Vertex 4 → K) (m : Fin 5) (σ : Vertex 5 → K) :
    eval σ (faceForm G m) =
      ∑ v : Vertex 4, (if Cube.weight v = 2 then G v else 0) * σ (Fin.insertNth m false v) := by
  simp [faceForm]

private theorem faceForm_ne_zero (G : Vertex 4 → K) (m : Fin 5) (v₂ : Vertex 4)
    (hv₂ : Cube.weight v₂ = 2) (hG : G v₂ ≠ 0) : faceForm G m ≠ 0 := by
  intro h
  have h1 := congrArg (eval (Pi.single (Fin.insertNth m false v₂ : Vertex 5) (1 : K))) h
  rw [eval_faceForm, map_zero, Finset.sum_eq_single v₂] at h1
  · rw [if_pos hv₂, Pi.single_eq_same, mul_one] at h1
    exact hG h1
  · intro v _ hne
    have hne' : (Fin.insertNth m false v : Vertex 5) ≠ Fin.insertNth m false v₂ := fun h' ↦
      hne (Fin.insertNth_right_injective (α := fun _ : Fin 5 ↦ Bool) (p := m) false h')
    rw [Pi.single_eq_of_ne hne', mul_zero]
  · intro h'; exact absurd (Finset.mem_univ _) h'

private theorem wt_lo_su (m : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth m false v : Vertex 5) = Cube.weight v := by
  revert m v; decide

/-- **A direction with given limit values** (missing piece (b)). At a layered
zero `Z = poleZ x` of the top pair with `∇A(Z)` nonzero at the bottom and on weight 1, and
`∇B(Z) = −f ∇A(Z)` at the bottom and on weight 1, let the weight-2 part of `∇B(Z) + f ∇A(Z)`
be nonzero (not case (G)). Then every `ζ ∈ K⁵` with all `ζ m ≠ f` is the vector of limits of the
five lower solves along a direction `η` with nonzero first-order lower slopes. -/
theorem exists_eta [Infinite K] (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (f : K)
    (ζ : Fin 5 → K)
    (hα : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hδ : ∀ n : Fin 4, eval (poleZ x) (pderiv (singV n) (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (hE1 : ∀ n : Fin 4, eval (poleZ x) (pderiv (singV n) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (singV n) (pderiv top4V Q)))
    (hζ : ∀ m, ζ m ≠ f) (v₂ : Vertex 4) (hv₂ : Cube.weight v₂ = 2)
    (hg : eval (poleZ x) (pderiv v₂ (killVarBT top4V Q)) +
      f * eval (poleZ x) (pderiv v₂ (pderiv top4V Q)) ≠ 0) :
    ∃ η : Vertex 5 → K, (∀ m, poleN Q x η m ≠ 0) ∧ ∀ m, poleLim Q x η m = ζ m := by
  classical
  set G : Vertex 4 → K := fun v ↦ eval (poleZ x) (pderiv v (killVarBT top4V Q)) +
    f * eval (poleZ x) (pderiv v (pderiv top4V Q)) with hGdef
  have hprod : ∏ m : Fin 5, faceForm G m ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m _ ↦ faceForm_ne_zero G m v₂ hv₂ hg
  obtain ⟨σ, hσ⟩ : ∃ σ : Vertex 5 → K, eval σ (∏ m : Fin 5, faceForm G m) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hprod (MvPolynomial.funext fun σ ↦ by rw [hcon σ, map_zero])
  rw [map_prod] at hσ
  have hb : ∀ m, eval σ (faceForm G m) ≠ 0 := fun m ↦
    (Finset.prod_ne_zero_iff.mp hσ) m (Finset.mem_univ _)
  set π : Vertex 5 → K := fun S ↦ if Cube.weight S = 2 then σ S else 0 with hπdef
  have hπ : ∀ m, poleM Q x π m + f * poleN Q x π m = eval σ (faceForm G m) := by
    intro m
    unfold poleM poleN
    rw [eval_faceForm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    unfold lowEta
    by_cases hvt : v = top4V
    · subst hvt
      have : ¬ Cube.weight (top4V : Vertex 4) = 2 := by decide
      simp [this]
    · rw [if_neg hvt]
      simp only [hπdef, wt_lo_su, hGdef]
      split_ifs <;> ring
  set b : Fin 5 → K := fun m ↦ eval σ (faceForm G m) with hbdef
  have hzf : ∀ m, ζ m - f ≠ 0 := fun m ↦ sub_ne_zero.mpr (hζ m)
  obtain ⟨r₀, r, hr⟩ := exists_solve_faces (eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (fun n ↦ eval (poleZ x) (pderiv (singV n) (pderiv top4V Q))) hα hδ
    (fun m ↦ -b m / (ζ m - f) - poleN Q x π m)
  refine ⟨fun S ↦ lowDir r₀ r S + 1 * π S, ?_⟩
  have hNlow : ∀ m, poleN Q x (lowDir r₀ r) m = -b m / (ζ m - f) - poleN Q x π m := by
    intro m; rw [poleN_lowDir]; exact hr m
  have hMlow : ∀ m, poleM Q x (lowDir r₀ r) m = -f * poleN Q x (lowDir r₀ r) m := by
    intro m
    rw [poleM_lowDir, poleN_lowDir, hEb]
    simp only [hE1]
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun n _ ↦ by ring
  have hN : ∀ m, poleN Q x (fun S ↦ lowDir r₀ r S + 1 * π S) m = -b m / (ζ m - f) := by
    intro m; rw [poleN_lin, hNlow]; ring
  have hM : ∀ m, poleM Q x (fun S ↦ lowDir r₀ r S + 1 * π S) m =
      -f * (-b m / (ζ m - f)) + b m := by
    intro m
    rw [poleM_lin, hMlow, hNlow]
    have := hπ m
    linear_combination this
  have hNne : ∀ m, -b m / (ζ m - f) ≠ 0 := fun m ↦ div_ne_zero (neg_ne_zero.mpr (hb m)) (hzf m)
  refine ⟨fun m ↦ by rw [hN]; exact hNne m, fun m ↦ ?_⟩
  rw [poleLim_eq, hN, hM]
  have hbm : b m ≠ 0 := hb m
  have hz : ζ m - f ≠ 0 := hzf m
  field_simp
  ring

/-- `exists_eta` with five equal limit values. -/
theorem exists_eta_const [Infinite K] (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (f ζ : K)
    (hα : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0)
    (hδ : ∀ n : Fin 4, eval (poleZ x) (pderiv (singV n) (pderiv top4V Q)) ≠ 0)
    (hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)))
    (hE1 : ∀ n : Fin 4, eval (poleZ x) (pderiv (singV n) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (singV n) (pderiv top4V Q)))
    (hζ : ζ ≠ f) (v₂ : Vertex 4) (hv₂ : Cube.weight v₂ = 2)
    (hg : eval (poleZ x) (pderiv v₂ (killVarBT top4V Q)) +
      f * eval (poleZ x) (pderiv v₂ (pderiv top4V Q)) ≠ 0) :
    ∃ η : Vertex 5 → K, (∀ m, poleN Q x η m ≠ 0) ∧ ∀ m, poleLim Q x η m = ζ :=
  exists_eta Q x f (fun _ ↦ ζ) hα hδ hEb hE1 (fun _ ↦ hζ) v₂ hv₂ hg

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
