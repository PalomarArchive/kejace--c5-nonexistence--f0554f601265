module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2TCorSetup
public import IntegrableSystems.BHCC.GlobalO1Branch2.OneStepWorldIRank2AllDeg

/-!
# World II, Subcase S2, case (T): `W₁ = 0` outside case (G) without a weight-1 pole line (lane S2U)

This module proves no exclusion and discharges no open hypothesis of the O1 chain. It proves the
first half of Corollary 4.2 of `docs/conjectures/o1-s2-top-s2t.md` (Theorem 2 in global form):
in case (T), if at one generic pole point the weight-2 part `g₂` of `∇Q(W_φ)` is nonzero (not case
(G)) and none of the four weight-1 lines is a pole line (`δ_n ≠ 0`), and the weight-1 part of
`∇Q(W_φ)` vanishes at every generic pole point (the weight-1 fact of L7h §3, an explicit
hypothesis here), then `wronskian1 Q = 0`: the layered top solve `−β/α` does not depend on the
weight-2 value. With `wronskian0 Q = 0` and `wronskian2 Q = 0` it is constant (`f′ = 0`).

* `wronskian1_eval_eq_zero_of_point`: the pointwise statement. The blow-up uses equal limit
  values `ζ` on the five lower faces (`exists_eta_const`), so all five upper faces tend to the
  layered point `(x₁, x₂, x₃, ζ)`; the vanishing of the weight-2 gradient of `Q(·, top = c)` there
  (`transverse_grad_eq_zero_of_profile_of_delta`) is `W₁(x₂, x₃, ζ) = 0` by the layer-sum identity
  `sum_layer_pderiv_splitProfX_eq_wronskian`.
* `wronskian1_eq_zero_of_caseT`: the density step on the generic pole family.

The remaining step of Corollary 4.2 is Theorem 3 of the dossier (a constant top solve together
with (LA), (DOM) forces `Q = (X_top − c)·A`); it is not proved here.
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

theorem splitProfX_eq_update_poleZ (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :
    splitProfX P x = update (poleZ x) top4V (x4Val P x) := by
  funext w
  rw [splitProfX_eq_weightFin5]
  by_cases hw : w = top4V
  · subst hw; simp [weightFin5_top4V]
  · rw [update_of_ne hw]
    unfold poleZ
    have h4 : weightFin5 w ≠ 4 := fun h ↦ hw ((weightFin5_eq_four_iff w).mp h)
    show (![x 0, x 1, x 2, x 3, x4Val P x] : Fin 5 → K) (weightFin5 w) =
      (![x 0, x 1, x 2, x 3, 0] : Fin 5 → K) (weightFin5 w)
    generalize weightFin5 w = k at h4
    fin_cases k <;> first | rfl | exact absurd rfl h4

/-- Off the top, the gradient of `Q(·, top = c)` at `Z` (top entry `0`) is the gradient of `Q`
at `(Z, top = c)`. -/
theorem eval_pderiv_topAt_poleZ {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (c : K)
    (x : Fin 4 → K) (v : Vertex 4) (hv : v ≠ top4V) :
    eval (poleZ x) (pderiv v (topAt c Q)) = eval (update (poleZ x) top4V c) (pderiv v Q) := by
  have h := eval_update_of_degreeOf_le_one
    ((pderiv_degreeOf_le_bt v top4V Q).trans (hMA top4V)) (poleZ x) c
  rw [← poleZ_top x, update_eq_self] at h
  rw [h]
  simp only [topAt, map_add, Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul,
    map_mul, eval_C]
  rw [eval_poleZ_pderiv_killVar hMA x v hv, pderiv_comm_bt v top4V Q, map_zero]
  ring

private theorem weight_two_of_mid_su (v : Vertex 4) (h : weightFin5 v = midToFin5 1) :
    Cube.weight v = 2 := by
  revert v h; decide

/-- **`W₁ = 0` at one blown-up point** (Theorem 2 with equal limit values). Let `(x₀, x₁, x₂)` be a
generic pole triple and `x₃` a weight-3 value. Write `DA = layeredGradA`, `DB = layeredGradB` at
`(x₀, x₁, x₂, x₃)`. Assume case (T), `DA bot ≠ 0`, no weight-1 pole line (`DA (singV n) ≠ 0`), the
weight-1 fact `DA bot · DB (singV n) = DB bot · DA (singV n)`, and not case (G) at this point
(`DA bot · DB v₂ ≠ DB bot · DA v₂` for one weight-2 vertex `v₂`). Then for every `ζ` with
`DA bot · ζ + DB bot ≠ 0` (`ζ ≠ f`), `A(x₁, x₂, x₃, ζ) ≠ 0` and `α(x₂, x₃, ζ) ≠ 0`:
`W₁(x₂, x₃, ζ) = 0`. -/
theorem wronskian1_eval_eq_zero_of_point [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0)
    (hΔ : allDegDisc Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hT : ∀ p q r : K, TopPropAt Q p q r) {x₀ x₁ x₂ x₃ ζ : K}
    (hgen : GenericPoleTriple Q x₀ x₁ x₂)
    (hDA : layeredGradA Q x₀ x₁ x₂ x₃ bot4V ≠ 0)
    (hδ : ∀ n : Fin 4, layeredGradA Q x₀ x₁ x₂ x₃ (singV n) ≠ 0)
    (hE1 : ∀ n : Fin 4, layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ (singV n) -
      layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ (singV n) = 0)
    (v₂ : Vertex 4) (hv₂ : Cube.weight v₂ = 2)
    (hg : layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
      layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ ≠ 0)
    (hζf : layeredGradA Q x₀ x₁ x₂ x₃ bot4V * ζ + layeredGradB Q x₀ x₁ x₂ x₃ bot4V ≠ 0)
    (hA : eval ![x₁, x₂, x₃, ζ] (allDegA Q) ≠ 0)
    (hα' : eval ![x₂, x₃, ζ] (allDegAlpha Q) ≠ 0) :
    eval ![x₂, x₃, ζ] (wronskian1 Q) = 0 := by
  classical
  set x : Fin 4 → K := ![x₀, x₁, x₂, x₃] with hxdef
  set DAb := layeredGradA Q x₀ x₁ x₂ x₃ bot4V with hDAb
  set DBb := layeredGradB Q x₀ x₁ x₂ x₃ bot4V with hDBb
  set f : K := -DBb / DAb with hfdef
  obtain ⟨hA0', hB0'⟩ := allDegA_allDegB_eq_zero_of_genericPoleTriple hΔ hW0R hgen x₃
  have hA0 : eval (poleZ x) (pderiv top4V Q) = 0 := by
    rw [hxdef, eval_poleZ_pderiv_top hMA]; exact hA0'
  have hB0 : eval (poleZ x) (killVarBT top4V Q) = 0 := by
    rw [hxdef, eval_poleZ_killVar hMA]; exact hB0'
  have hbt : (bot4V : Vertex 4) ≠ top4V := by decide
  have hst : ∀ n : Fin 4, singV n ≠ top4V := by decide
  have hv₂t : v₂ ≠ top4V := fun h ↦ by rw [h] at hv₂; exact absurd hv₂ (by decide)
  have hα : eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) ≠ 0 := by
    rw [hxdef, eval_poleZ_layeredGradA]; exact hDA
  have hδ' : ∀ n : Fin 4, eval (poleZ x) (pderiv (singV n) (pderiv top4V Q)) ≠ 0 := by
    intro n; rw [hxdef, eval_poleZ_layeredGradA]; exact hδ n
  have hEb : eval (poleZ x) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv bot4V (pderiv top4V Q)) := by
    rw [hxdef, eval_poleZ_layeredGradA, eval_poleZ_layeredGradB hMA _ _ _ _ _ hbt, ← hDAb, ← hDBb,
      hfdef]
    field_simp
  have hE1' : ∀ n : Fin 4, eval (poleZ x) (pderiv (singV n) (killVarBT top4V Q)) =
      -f * eval (poleZ x) (pderiv (singV n) (pderiv top4V Q)) := by
    intro n
    rw [hxdef, eval_poleZ_layeredGradA, eval_poleZ_layeredGradB hMA _ _ _ _ _ (hst n), hfdef]
    have h := hE1 n
    field_simp
    linear_combination h
  have hg' : eval (poleZ x) (pderiv v₂ (killVarBT top4V Q)) +
      f * eval (poleZ x) (pderiv v₂ (pderiv top4V Q)) ≠ 0 := by
    rw [hxdef, eval_poleZ_layeredGradA, eval_poleZ_layeredGradB hMA _ _ _ _ _ hv₂t]
    intro h
    apply hg
    have key : DAb * (layeredGradB Q x₀ x₁ x₂ x₃ v₂ + f * layeredGradA Q x₀ x₁ x₂ x₃ v₂) =
        DAb * layeredGradB Q x₀ x₁ x₂ x₃ v₂ - DBb * layeredGradA Q x₀ x₁ x₂ x₃ v₂ := by
      rw [hfdef]; field_simp; ring
    rw [← key, h, mul_zero]
  have hζ : ζ ≠ f := by
    intro h
    apply hζf
    rw [h, hfdef]
    field_simp
    ring
  obtain ⟨η, hN, hlim⟩ := exists_eta_const Q x f ζ hα hδ' hEb hE1' hζ v₂ hv₂ hg'
  have hlimf : poleLim Q x η = fun _ ↦ ζ := funext hlim
  have hU : ∀ k : Fin 5, upLim Q x (poleLim Q x η) k = poleZ ![x₁, x₂, x₃, ζ] := by
    intro k; rw [hlimf, upLim_const]; rfl
  set c : K := -eval ![x₂, x₃, ζ] (allDegBeta Q) / eval ![x₂, x₃, ζ] (allDegAlpha Q) with hcdef
  have hprof : ∀ P : Vertex 4 → K, (∀ v, Cube.weight v = 1 → P v = x 2) →
      (∀ v, Cube.weight v = 2 → P v = x 3) → eval P (topAt c Q) = 0 :=
    fun P h1 h2 ↦ topAt_eq_zero_of_topPropAt hMA hΔ (fun b ↦ hT b x₂ x₃) hα' P h1 h2
  have hreg : ∀ k : Fin 5, tSlope Q x η k ≠ 0 := by
    intro k
    unfold tSlope
    rw [hU, eval_poleZ_pderiv_top hMA]
    exact hA
  have hgrad : ∀ v : Vertex 4, Cube.weight v = 2 →
      eval (poleZ ![x₁, x₂, x₃, ζ]) (pderiv v (topAt c Q)) = 0 := by
    intro v hv
    have h := transverse_grad_eq_zero_of_profile_of_delta hMA hcross x hA0 hB0 f hα hδ' hEb hE1'
      η hN (fun m ↦ by rw [hlim m]; exact hζ) c hreg hprof 0 v (Or.inr hv)
    unfold tGrad at h
    rw [hU] at h
    exact h
  -- the layer-sum identity at `x' = (x₁, x₂, x₃, ζ)`
  have hsum := sum_layer_pderiv_splitProfX_eq_wronskian hMA hΔ 1 (x := ![x₁, x₂, x₃, ζ]) hα'
  have hzero : (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = midToFin5 1),
      eval (splitProfX Q ![x₁, x₂, x₃, ζ]) (pderiv v Q)) = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hw := weight_two_of_mid_su v (Finset.mem_filter.mp hv).2
    have hvt : v ≠ top4V := fun h ↦ by rw [h] at hw; exact absurd hw (by decide)
    rw [splitProfX_eq_update_poleZ, ← eval_pderiv_topAt_poleZ hMA _ _ v hvt]
    exact hgrad v hw
  rw [hzero, mul_zero] at hsum
  have hA' : eval ![x₁, x₂, x₃, ζ] (allDegA Q) ≠ 0 := hA
  have h2 := (mul_eq_zero.mp hsum.symm).resolve_left hA'
  exact h2
/-! ### Density on the generic pole family -/

private theorem eval_allDegA_w1 (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegA P) =
      eval ![x₁, x₂, t] (allDegAlpha P) * x₀ + eval ![x₁, x₂, t] (allDegGamma P) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]
  rfl

private theorem eval_allDegB_w1 (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegB P) =
      eval ![x₁, x₂, t] (allDegBeta P) * x₀ + eval ![x₁, x₂, t] (allDegDelta P) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegB, map_add, map_mul, eval_rename, eval_X, hs]
  rfl

/-- At a generic pole triple, `DA bot = α(x₁, x₂, x₃)` and `DB bot = β(x₁, x₂, x₃)`. -/
theorem layeredGrad_bot_eq_of_genericPoleTriple [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    {x₀ x₁ x₂ : K} (hgen : GenericPoleTriple Q x₀ x₁ x₂) (x₃ : K) :
    layeredGradA Q x₀ x₁ x₂ x₃ bot4V = eval ![x₁, x₂, x₃] (allDegAlpha Q) ∧
      layeredGradB Q x₀ x₁ x₂ x₃ bot4V = eval ![x₁, x₂, x₃] (allDegBeta Q) := by
  obtain ⟨hA0, hB0⟩ := allDegA_allDegB_eq_zero_of_genericPoleTriple hΔ hW0R hgen x₃
  obtain ⟨hAd, hBd⟩ := eval_diag_topA_topB_eq_allDeg hMA x₀ x₁ x₂ x₃
  obtain ⟨hAd1, hBd1⟩ := eval_diag_topA_topB_eq_allDeg hMA (x₀ + 1) x₁ x₂ x₃
  rw [eval_allDegA_w1] at hA0 hAd1
  rw [eval_allDegB_w1] at hB0 hBd1
  refine ⟨?_, ?_⟩
  · rw [layeredGradA_bot hMA (by rw [hAd, eval_allDegA_w1]; exact hA0), hAd1]
    linear_combination hA0
  · rw [layeredGradB_bot hMA (by rw [hBd, eval_allDegB_w1]; exact hB0), hBd1]
    linear_combination hB0

private theorem vec_eta_w1 (p : Fin 4 → K) : (![p 0, p 1, p 2, p 3] : Fin 4 → K) = p := by
  funext i; fin_cases i <;> rfl

private theorem eval_rename_succ_w1 (F : MvPolynomial (Fin 3) K) (p : Fin 4 → K) :
    eval p (rename Fin.succ F) = eval ![p 1, p 2, p 3] F := by
  rw [eval_rename]
  exact congrArg (fun g ↦ eval g F) (funext fun i ↦ by fin_cases i <;> rfl)

private theorem eval_rename_castSucc_w1 (F : MvPolynomial (Fin 3) K) (p : Fin 4 → K) :
    eval p (rename Fin.castSucc F) = eval ![p 0, p 1, p 2] F := by
  rw [eval_rename]
  exact congrArg (fun g ↦ eval g F) (funext fun i ↦ by fin_cases i <;> rfl)

private theorem exists_ne_zero_w1 [Infinite K] {σ : Type*} {F : MvPolynomial σ K} (hF : F ≠ 0) :
    ∃ y : σ → K, eval y F ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact hF (MvPolynomial.funext fun y ↦ by rw [hcon y, map_zero])

/-- **Case (T): `W₁ = 0` outside case (G) without a weight-1 pole line** (Theorem 2 of the
dossier, global form). Let `Q` be multiaffine with vanishing cross polynomials, `α ≠ 0`, `Δ = 0`,
`W₀(REV Q) = 0`, and `TopPropAt Q p q r` at every triple (case (T)). Assume the weight-1 fact of
L7h §3 at every generic pole point (`DA bot · DB (singV n) = DB bot · DA (singV n)`: the weight-1
part of `∇Q(W_φ)` vanishes). If at one generic pole point `(x₀, x₁, x₂; x₃)` the weight-2 part of
`DA bot · DB − DB bot · DA` is nonzero (not case (G)) and no weight-1 line is a pole line
(`DA (singV n) ≠ 0` for all `n`), then `wronskian1 Q = 0`. -/
theorem wronskian1_eq_zero_of_caseT [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hT : ∀ p q r : K, TopPropAt Q p q r)
    (hW1 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V ≠ 0 → ∀ n : Fin 4,
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ (singV n) -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ (singV n) = 0)
    {x₀ x₁ x₂ x₃ : K} (hgen : GenericPoleTriple Q x₀ x₁ x₂) (v₂ : Vertex 4)
    (hv₂ : Cube.weight v₂ = 2)
    (hg : layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
      layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ ≠ 0)
    (hδ : ∀ n : Fin 4, layeredGradA Q x₀ x₁ x₂ x₃ (singV n) ≠ 0) :
    wronskian1 Q = 0 := by
  classical
  -- the chart condition (no pole line, not case (G)) as a polynomial in `(x₀, x₁, x₂, x₃)`
  set M₂ : MvPolynomial (Fin 4) K :=
    (∏ n : Fin 4, layeredGradAPoly Q (singV n)) *
      (layeredGradAPoly Q bot4V * layeredGradBPoly Q v₂ -
        layeredGradBPoly Q bot4V * layeredGradAPoly Q v₂) with hM₂
  have hevM₂ : ∀ y₀ y₁ y₂ y₃ : K, eval ![y₀, y₁, y₂, y₃] M₂ =
      (∏ n : Fin 4, layeredGradA Q y₀ y₁ y₂ y₃ (singV n)) *
        (layeredGradA Q y₀ y₁ y₂ y₃ bot4V * layeredGradB Q y₀ y₁ y₂ y₃ v₂ -
          layeredGradB Q y₀ y₁ y₂ y₃ bot4V * layeredGradA Q y₀ y₁ y₂ y₃ v₂) := by
    intro y₀ y₁ y₂ y₃
    simp only [hM₂, map_mul, map_sub, map_prod, eval_layeredGradAPoly, eval_layeredGradBPoly]
  have hne : eval ![x₀, x₁, x₂, x₃] M₂ ≠ 0 := by
    rw [hevM₂]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun n _ ↦ hδ n) hg
  obtain ⟨G₂, hG₂, hchart⟩ := exists_genericPole_chart M₂ hgen hne
  -- the other conditions, polynomials in `p = (x₁, x₂, x₃, ζ)`
  set H₅ : MvPolynomial (Fin 4) K := allDegA Q
  set H₆ : MvPolynomial (Fin 4) K := rename Fin.succ (allDegAlpha Q)
  set H₂ : MvPolynomial (Fin 4) K := rename Fin.castSucc (allDegAlpha Q)
  set H₇ : MvPolynomial (Fin 4) K :=
    X 3 * rename Fin.castSucc (allDegAlpha Q) + rename Fin.castSucc (allDegBeta Q)
  obtain ⟨y, hy⟩ := exists_ne_zero_w1 hα
  have hy3 : (![y 0, y 1, y 2] : Fin 3 → K) = y := by funext i; fin_cases i <;> rfl
  have hyα : eval ![y 0, y 1, y 2] (allDegAlpha Q) ≠ 0 := by rw [hy3]; exact hy
  have hH₅ : H₅ ≠ 0 := by
    intro h0
    have h := congrArg (MvPolynomial.eval ![(1 - eval ![y 0, y 1, y 2] (allDegGamma Q)) /
      eval ![y 0, y 1, y 2] (allDegAlpha Q), y 0, y 1, y 2]) h0
    rw [eval_allDegA_w1, map_zero] at h
    field_simp at h
    simp at h
  have hH₆ : H₆ ≠ 0 := by
    intro h0
    have h := congrArg (MvPolynomial.eval ![0, y 0, y 1, y 2]) h0
    rw [eval_rename_succ_w1, map_zero] at h
    exact hyα h
  have hH₂ : H₂ ≠ 0 := by
    intro h0
    have h := congrArg (MvPolynomial.eval ![y 0, y 1, y 2, 0]) h0
    rw [eval_rename_castSucc_w1, map_zero] at h
    exact hyα h
  have hH₇ : H₇ ≠ 0 := by
    intro h0
    have h := congrArg (MvPolynomial.eval ![y 0, y 1, y 2, (1 - eval ![y 0, y 1, y 2] (allDegBeta Q)) /
      eval ![y 0, y 1, y 2] (allDegAlpha Q)]) h0
    simp only [H₇, map_add, map_mul, eval_X, eval_rename_castSucc_w1, map_zero] at h
    have h3 : (![y 0, y 1, y 2, (1 - eval ![y 0, y 1, y 2] (allDegBeta Q)) /
        eval ![y 0, y 1, y 2] (allDegAlpha Q)] : Fin 4 → K) 3 =
        (1 - eval ![y 0, y 1, y 2] (allDegBeta Q)) / eval ![y 0, y 1, y 2] (allDegAlpha Q) := rfl
    have hv : (![(![y 0, y 1, y 2, (1 - eval ![y 0, y 1, y 2] (allDegBeta Q)) /
        eval ![y 0, y 1, y 2] (allDegAlpha Q)] : Fin 4 → K) 0,
        (![y 0, y 1, y 2, (1 - eval ![y 0, y 1, y 2] (allDegBeta Q)) /
        eval ![y 0, y 1, y 2] (allDegAlpha Q)] : Fin 4 → K) 1,
        (![y 0, y 1, y 2, (1 - eval ![y 0, y 1, y 2] (allDegBeta Q)) /
        eval ![y 0, y 1, y 2] (allDegAlpha Q)] : Fin 4 → K) 2] : Fin 3 → K) = ![y 0, y 1, y 2] :=
      rfl
    rw [h3, hv] at h
    field_simp at h
    simp at h
  set Gt : MvPolynomial (Fin 4) K := G₂ * H₅ * H₆ * H₂ * H₇ with hGt
  have hGt0 : Gt ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hG₂ hH₅) hH₆) hH₂) hH₇
  have hpt : ∀ p : Fin 4 → K, eval p Gt ≠ 0 → eval ![p 1, p 2, p 3] (wronskian1 Q) = 0 := by
    intro p hp
    simp only [hGt, map_mul] at hp
    have hp7 := right_ne_zero_of_mul hp
    have hp2 := right_ne_zero_of_mul (left_ne_zero_of_mul hp)
    have hp6 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hp))
    have hp5 := right_ne_zero_of_mul
      (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hp)))
    have hpG := left_ne_zero_of_mul
      (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hp)))
    obtain ⟨hαp, hMp⟩ := hchart p hpG
    have hgp := genericPoleTriple_genericPoleX0 Q p hαp
    set z₀ := genericPoleX0 Q p
    rw [hevM₂] at hMp
    have hδp : ∀ n : Fin 4, layeredGradA Q z₀ (p 0) (p 1) (p 2) (singV n) ≠ 0 := fun n ↦
      (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hMp)) n (Finset.mem_univ _)
    have hgp' := right_ne_zero_of_mul hMp
    obtain ⟨hDAe, hDBe⟩ := layeredGrad_bot_eq_of_genericPoleTriple hMA hΔ hW0R hgp (p 2)
    have hDA : layeredGradA Q z₀ (p 0) (p 1) (p 2) bot4V ≠ 0 := by
      rw [hDAe]; rw [eval_rename_castSucc_w1] at hp2; exact hp2
    have hζf : layeredGradA Q z₀ (p 0) (p 1) (p 2) bot4V * p 3 +
        layeredGradB Q z₀ (p 0) (p 1) (p 2) bot4V ≠ 0 := by
      rw [hDAe, hDBe]
      simp only [H₇, map_add, map_mul, eval_X, eval_rename_castSucc_w1] at hp7
      rw [mul_comm]; exact hp7
    have hAp : eval ![p 0, p 1, p 2, p 3] (allDegA Q) ≠ 0 := by rw [vec_eta_w1]; exact hp5
    have hα' : eval ![p 1, p 2, p 3] (allDegAlpha Q) ≠ 0 := by
      rw [eval_rename_succ_w1] at hp6; exact hp6
    exact wronskian1_eval_eq_zero_of_point hMA hcross hΔ hW0R hT hgp hDA hδp
      (hW1 _ _ _ (p 2) hgp hDA) v₂ hv₂ hgp' hζf hAp hα'
  have hprod : rename Fin.succ (wronskian1 Q) * Gt = 0 := by
    refine MvPolynomial.funext fun p ↦ ?_
    rw [map_mul, map_zero, eval_rename_succ_w1]
    by_cases hp : eval p Gt = 0
    · rw [hp, mul_zero]
    · rw [hpt p hp, zero_mul]
  have hW := (mul_eq_zero.mp hprod).resolve_right hGt0
  exact (rename_injective Fin.succ (Fin.succ_injective 3)) (by rw [hW, map_zero])

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
