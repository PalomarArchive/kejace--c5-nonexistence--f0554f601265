/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2R2ThetaBridge
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2SPACell123
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2DegBound
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2DegW3OneTwoDualDr

/-!
# The admissible Theta data at `r = 2`, cell `{1,2,3}`

`World2S2FlatBotRevS2Ge2R2ThetaBridge` identifies the `r = 2` pole path of a
`DoublePoleVanishData` polynomial with the Theta face map of the tangent-cone data
`thetaDataOf R x = (α, π, ζ, R₂)` of `R = complementPoly Q` at its singular point `P₀`. This file
proves the constraints that DPV imposes on that data at generic `x`, and packages them as
`ThetaData.AdmissibleCell123`. With it, the open input P2' (`FourFaceRatio`) of the cell
`{1,2,3}` exclusion becomes a statement about an explicitly constrained family of tangent cones.

## The constraints

Write `Dr := α R₂ − ℓπ ℓζ` (`ThetaData.drPoly`). At generic `x`, with `T` the `W₃` support of the
cleared gradients of `Q`, `A2Q` (resp. `A2R`) the `W₂` support of the cleared gradients of `Q`
(resp. `R`):
* `α ≠ 0`; `π_bot = α`, `π_top = 0`, `ζ_bot = 0`, `ζ_top = α`;
* `π_{s_q} ≠ 0 ⟺ q ∈ T`; `π_w ≠ 0 ⟺ wᶜ ∈ A2Q` on `W₂`; `π = 0` on `W₃`
  (through Lemma T: `π^R_v(x) = ζ^Q_{vᶜ}(x')`, `x' = (x₀, x₃, x₂, x₁)`);
* `ζ = 0` on `W₁`; `ζ_w ≠ 0 ⟺ w ∈ A2R` on `W₂`; `ζ_{l_q} ≠ 0 ⟺ q ≠ 0` (the cell);
* `∑_{W₁} π ≠ 0` and `∑_{W₃} ζ ≠ 0` (so `τ₃ = −∑_{W₃} ζ / α ≠ 0`), from the Wronskians
  `wronskian2 Q ≠ 0`, `wronskian2 R ≠ 0`;
* `R₂` is homogeneous of degree 2 and multiaffine (no squares);
* `Dr ≠ 0`, `Dr` free of the bottom and top variables, no pure-`W₁` and no pure-`W₃` monomials,
  and the layer invariance `∑_{|v| = k} ∂_v Dr = 0` for `k = 1, 2, 3`.

## Main results

* `ThetaData.drPoly`, `ThetaData.AdmissibleCell123`, `ThetaData.LeadAdmissible`.
* `thetaDataOf_pi_eq_zeta_complementPoly` (Lemma T in Theta form),
  `thetaDataOf_zeta_ne_zero_iff`, `thetaDataOf_sum_zeta_lagW3`, `drPoly_thetaDataOf`.
* `exists_generic_thetaDataOf_admissibleCell123`: DPV, cell `{1,2,3}`, `r = 2` ⇒ at generic `x`,
  `thetaDataOf R x` is admissible.
* `AdmissibleCell123.eval_R2_pureW1`, `AdmissibleCell123.eval_R2_pureW3`,
  `AdmissibleCell123.coeff_sq_drPoly`: derived block and square constraints.
* `AdmissibleP2Cell123`, `false_of_dpvR2_cell123_admissibleP2`: if every admissible `J` satisfies
  `FourFaceRatio` for every nonzero homogeneous multiaffine top-free `L`, cell `{1,2,3}` at `r = 2`
  is impossible.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

variable {K : Type*} [Field K]

/-! ### Small facts about the profiles -/

theorem poleW0_bot (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :
    poleW0 P x bot4V =
      -eval (midTriple x) (allDegGamma P) / eval (midTriple x) (allDegAlpha P) := by
  unfold poleW0
  rw [congrFun (splitProfX_eq_weightFin5 P _) bot4V, (weightFin5_eq_zero_iff bot4V).mpr rfl]
  simp [xShift0]
  ring

theorem splitProfX_eq_poleW0_of_ne (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    {w : Vertex 4} (hw : w ≠ bot4V) : splitProfX P x w = poleW0 P x w := by
  unfold poleW0
  rw [congrFun (splitProfX_eq_weightFin5 P _) w, congrFun (splitProfX_eq_weightFin5 P _) w]
  have h0 : weightFin5 w ≠ 0 := fun h ↦ hw ((weightFin5_eq_zero_iff w).mp h)
  generalize weightFin5 w = k at h0 ⊢
  fin_cases k
  · exact absurd rfl h0
  · rfl
  · rfl
  · rfl
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
    unfold x4Val
    rw [midTriple_xShift0]

/-- Evaluation at `P₀` of a polynomial free of the bottom and top variables is evaluation at the
middle profile. -/
theorem eval_poleW0_eq_midProf {R : MvPolynomial (Vertex 4) K} (x : Fin 4 → K)
    {F : MvPolynomial (Vertex 4) K} (hb : F.degreeOf bot4V = 0) (ht : F.degreeOf top4V = 0) :
    eval (poleW0 R x) F = eval (midProf (midTriple x)) F := by
  have h1 : eval (poleW0 R x) F =
      eval (update (poleW0 R x) bot4V (midProf (midTriple x) bot4V)) F :=
    eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hb fun w hw ↦ (update_of_ne hw _ _).symm
  rw [h1]
  refine eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) ht fun w hw ↦ ?_
  by_cases hwb : w = bot4V
  · subst hwb; rw [update_self]
  · rw [update_of_ne hwb]; exact poleW0_eq_midProf_of_ne R x hwb hw

/-! ### `ζ` support for any vertex -/

/-- `ζ_v ≠ 0 ⟺ G_v(x) ≠ 0` (`G = clearedGradX`), for a DPV polynomial at `r ≥ 2`, any vertex. -/
theorem thetaDataOf_zeta_ne_zero_iff {Q : MvPolynomial (Vertex 4) K} [IsAlgClosed K]
    [CharZero K] (h : DoublePoleVanishData Q) (hr2 : 2 ≤ globalMinOrderBT (dpvCandR h))
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0)
    (hAx : eval x (allDegA (complementPoly Q)) ≠ 0) (v : Vertex 4) :
    (thetaDataOf (complementPoly Q) x).ζ v ≠ 0 ↔
      eval x (clearedGradX (complementPoly Q) v) ≠ 0 := by
  have h1 := thetaDataOf_zeta_div h hr2 hαx hAx v
  rw [eval_clearedGradX _ _ x hαx, mul_ne_zero_iff, and_iff_right (pow_ne_zero _ hαx)]
  constructor
  · intro hz hs
    rw [hs, neg_zero, zero_div, neg_div, neg_eq_zero, div_eq_zero_iff] at h1
    exact hz (h1.resolve_right hαx)
  · intro hs hz
    rw [hz, neg_zero, zero_div, eq_comm, neg_div, neg_eq_zero, div_eq_zero_iff] at h1
    exact hs (h1.resolve_right hAx)

/-- `ζ_v = α ∂_v R(X) / A(x)`. -/
theorem thetaDataOf_zeta_eq {Q : MvPolynomial (Vertex 4) K} [IsAlgClosed K] [CharZero K]
    (h : DoublePoleVanishData Q) (hr2 : 2 ≤ globalMinOrderBT (dpvCandR h)) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0)
    (hAx : eval x (allDegA (complementPoly Q)) ≠ 0) (v : Vertex 4) :
    (thetaDataOf (complementPoly Q) x).ζ v =
      eval (midTriple x) (allDegAlpha (complementPoly Q)) *
        eval (splitProfX (complementPoly Q) x) (pderiv v (complementPoly Q)) /
        eval x (allDegA (complementPoly Q)) := by
  have h1 := thetaDataOf_zeta_div h hr2 hαx hAx v
  field_simp at h1
  rw [eq_div_iff hAx]
  linear_combination -h1

/-! ### `∑_{W₃} ζ` and the Wronskian -/

theorem filter_weightFin5_midToFin5_two :
    (Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = midToFin5 2)) =
      Finset.univ.image lagW3 := by
  decide

/-- **`∑_{W₃} ζ = W₂(m) / α`** for a DPV polynomial at `r ≥ 2`. -/
theorem thetaDataOf_sum_zeta_lagW3 {Q : MvPolynomial (Vertex 4) K} [IsAlgClosed K] [CharZero K]
    (h : DoublePoleVanishData Q) (hr2 : 2 ≤ globalMinOrderBT (dpvCandR h)) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0)
    (hAx : eval x (allDegA (complementPoly Q)) ≠ 0) :
    ∑ q, (thetaDataOf (complementPoly Q) x).ζ (lagW3 q) =
      eval (midTriple x) (wronskian2 (complementPoly Q)) /
        eval (midTriple x) (allDegAlpha (complementPoly Q)) := by
  have hMAR : IsMultiAffine (complementPoly Q) := (dpvCandR h).multiAffine
  have hΔR : allDegDisc (complementPoly Q) = 0 := allDegDisc_rev_aw3 h.hΔ
  have hW := sum_layer_pderiv_splitProfX_eq_wronskian hMAR hΔR 2 hαx
  rw [filter_weightFin5_midToFin5_two,
    Finset.sum_image (fun a _ b _ hab ↦ lagW3_injective hab)] at hW
  rw [Finset.sum_congr rfl (fun q _ ↦ thetaDataOf_zeta_eq h hr2 hαx hAx (lagW3 q))]
  rw [← Finset.sum_div, ← Finset.mul_sum]
  unfold wronskian2
  field_simp
  linear_combination hW

/-! ### `π` through Lemma T -/

/-- The swap `(x₀, x₁, x₂, x₃) ↦ (x₀, x₃, x₂, x₁)` of the reversed middle triple. -/
def swapMid : Fin 4 → Fin 4 := ![0, 3, 2, 1]

theorem swapMid_injective : Function.Injective swapMid := by decide

omit [Field K] in
theorem midTriple_comp_swapMid (x : Fin 4 → K) :
    midTriple (x ∘ swapMid) = midTriple x ∘ Fin.rev := by
  funext i; fin_cases i <;> rfl

/-- **Lemma T for the Theta data.** For a middle vertex `v`, `π^R_v` at `x` is `ζ^Q_{vᶜ}` at
`x'` whenever `midTriple x' = rev (midTriple x)`. -/
theorem thetaDataOf_pi_eq_zeta_complementPoly {Q : MvPolynomial (Vertex 4) K}
    (hMAQ : IsMultiAffine Q) (x x' : Fin 4 → K) (hmid : midTriple x' = midTriple x ∘ Fin.rev)
    {v : Vertex 4} (hvb : v ≠ bot4V) :
    (thetaDataOf (complementPoly Q) x).π v = (thetaDataOf Q x').ζ (vertexComplement v) := by
  set R := complementPoly Q
  have hMAR : IsMultiAffine R := isMultiAffine_complementPoly hMAQ
  have hT := eval_midProf_pderiv_poleNum_complementPoly hMAQ hvb (midTriple x) hmid
  set b₀ : K := -eval (midTriple x) (allDegGamma R) / eval (midTriple x) (allDegAlpha R)
  have hsb : (bot4V : Vertex 4) ≠ v := hvb.symm
  have h01 := botTopC01_deg_bot_top hMAR
  have h11 := botTopC11_deg_bot_top hMAR
  have hdb (G : MvPolynomial (Vertex 4) K) (hG : G.degreeOf bot4V = 0) :
      (pderiv v G).degreeOf bot4V = 0 :=
    Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt v bot4V G).trans_eq hG)
  have hdt (G : MvPolynomial (Vertex 4) K) (hG : G.degreeOf top4V = 0) :
      (pderiv v G).degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt v top4V G).trans_eq hG)
  -- the left side of Lemma T
  have hL : eval (midProf (midTriple x))
      (pderiv v (botTopC01 R + C b₀ * botTopC11 R)) =
      eval (midProf (midTriple x)) (pderiv v (botTopC01 R)) +
        b₀ * eval (midProf (midTriple x)) (pderiv v (botTopC11 R)) := by
    rw [map_add, Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul]
    simp only [map_add, map_mul, eval_C]
  -- `π` at `P₀`
  have hπ : (thetaDataOf R x).π v =
      eval (poleW0 R x) (pderiv v (botTopC01 R)) +
        poleW0 R x bot4V * eval (poleW0 R x) (pderiv v (botTopC11 R)) := by
    change eval (poleW0 R x) (pderiv v (pderiv top4V R)) = _
    rw [pderiv_top4V_eq_botTop hMAR, map_add, Derivation.leibniz, pderiv_X,
      Pi.single_eq_of_ne hsb, smul_zero, add_zero, smul_eq_mul]
    simp only [map_add, map_mul, eval_X]
  -- the right side of Lemma T
  have hζ : (thetaDataOf Q x').ζ (vertexComplement v) =
      eval (splitProfX Q x') (pderiv (vertexComplement v) (pderiv bot4V Q)) := by
    change MvPolynomial.eval (poleW0 Q x') _ = _
    have hdeg : (pderiv (vertexComplement v) (pderiv bot4V Q)).degreeOf bot4V = 0 :=
      Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt (vertexComplement v) bot4V _).trans_eq
        (degreeOf_pderiv_self_eq_zero_bt (hMAQ bot4V)))
    exact eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hdeg fun w hw ↦
      (splitProfX_eq_poleW0_of_ne Q x' hw).symm
  rw [hπ, hζ, ← hT, hL, poleW0_bot,
    eval_poleW0_eq_midProf x (hdb _ h01.1) (hdt _ h01.2),
    eval_poleW0_eq_midProf x (hdb _ h11.1) (hdt _ h11.2)]


/-! ### `Dr` of the Theta data -/

/-- The linear polynomial with coefficient vector `c`. -/
def linPolyT (c : Vertex 4 → K) : MvPolynomial (Vertex 4) K := ∑ v, C (c v) * X v

theorem eval_linPolyT (c z : Vertex 4 → K) : eval z (linPolyT c) = linFormT c z := by
  simp [linPolyT, linFormT]

/-- `Dr = α R₂ − ℓπ ℓζ`, the bottom/top discriminant of the tangent cone `J`. -/
def ThetaData.drPoly (J : ThetaData K) : MvPolynomial (Vertex 4) K :=
  C J.α * J.R2 - linPolyT J.π * linPolyT J.ζ

theorem ThetaData.eval_drPoly (J : ThetaData K) (z : Vertex 4 → K) :
    eval z J.drPoly = J.α * eval z J.R2 - linFormT J.π z * linFormT J.ζ z := by
  simp [ThetaData.drPoly, eval_linPolyT]

/-- **`Dr` of the extracted data is the degree-2 part of the discriminant** (as polynomials). -/
theorem drPoly_thetaDataOf {Q : MvPolynomial (Vertex 4) K} [IsAlgClosed K] [CharZero K]
    (h : DoublePoleVanishData Q) (hr2 : 2 ≤ globalMinOrderBT (dpvCandR h)) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0) :
    (thetaDataOf (complementPoly Q) x).drPoly =
      homogPartBT 2 (shiftPolyBT (midProf (midTriple x)) (botTopDisc (complementPoly Q))) := by
  have hMAR : IsMultiAffine (complementPoly Q) := (dpvCandR h).multiAffine
  have hΔR : allDegDisc (complementPoly Q) = 0 := allDegDisc_rev_aw3 h.hΔ
  have hR0 : eval (poleW0 (complementPoly Q) x) (complementPoly Q) = 0 := by
    have hα' : eval (midTriple (xShift0 (complementPoly Q) x 0))
        (allDegAlpha (complementPoly Q)) ≠ 0 := by
      rwa [midTriple_xShift0]
    exact eval_splitProfX_eq_zero hMAR hΔR hα'
  have hgrad : ∀ v, eval (poleW0 (complementPoly Q) x) (pderiv v (complementPoly Q)) = 0 :=
    eval_poleW0_pderiv_eq_zero_of_revN1_r2 h.hQ h.hΔ hr2 hαx
  refine MvPolynomial.funext fun z ↦ ?_
  rw [ThetaData.eval_drPoly, eval_Dr_eq_theta hMAR x hR0 hgrad z]

/-! ### The admissible family -/

/-- **Admissible Theta data for the cell `{1,2,3}`**, with `π`-support data `T` (singletons) and
`A2Q` (`W₂`, through complements) and `ζ`-support data `A2R` (`W₂`). These are the constraints a
`DoublePoleVanishData` polynomial at `r = 2` in the cell `{1,2,3}` imposes on its tangent-cone data
at generic `x` (`exists_generic_thetaDataOf_admissibleCell123`). -/
structure ThetaData.AdmissibleCell123 (J : ThetaData K) (T : Finset (Fin 4))
    (A2Q A2R : Finset (Vertex 4)) : Prop where
  alpha_ne : J.α ≠ 0
  pi_bot : J.π bot4V = J.α
  pi_top : J.π top4V = 0
  zeta_bot : J.ζ bot4V = 0
  zeta_top : J.ζ top4V = J.α
  pi_singV : ∀ q : Fin 4, J.π (singV q) ≠ 0 ↔ q ∈ T
  pi_w2 : ∀ w : Vertex 4, Cube.weight w = 2 → (J.π w ≠ 0 ↔ vertexComplement w ∈ A2Q)
  pi_lagW3 : ∀ q : Fin 4, J.π (lagW3 q) = 0
  zeta_singV : ∀ q : Fin 4, J.ζ (singV q) = 0
  zeta_w2 : ∀ w : Vertex 4, Cube.weight w = 2 → (J.ζ w ≠ 0 ↔ w ∈ A2R)
  zeta_lagW3 : ∀ q : Fin 4, J.ζ (lagW3 q) ≠ 0 ↔ q ≠ 0
  sum_pi_singV : ∑ q, J.π (singV q) ≠ 0
  sum_zeta_lagW3 : ∑ q, J.ζ (lagW3 q) ≠ 0
  R2_homog : J.R2.IsHomogeneous 2
  R2_multiAffine : ∀ v, J.R2.degreeOf v ≤ 1
  drPoly_ne : J.drPoly ≠ 0
  drPoly_bot : J.drPoly.degreeOf bot4V = 0
  drPoly_top : J.drPoly.degreeOf top4V = 0
  drPoly_pureW1 : layerRestrict 1 J.drPoly = 0
  drPoly_pureW3 : layerRestrict 3 J.drPoly = 0
  drPoly_layer : ∀ j : Fin 3,
    ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = j.val + 1), pderiv v J.drPoly = 0

/-- `T` of a DPV polynomial: the `W₃` support of the cleared gradients of `Q`. -/
def dpvT (Q : MvPolynomial (Vertex 4) K) : Finset (Fin 4) := by
  classical exact Finset.univ.filter fun q ↦ clearedGradX Q (lagW3 q) ≠ 0

/-- `A2Q`: the `W₂` support of the cleared gradients of `Q`. -/
def dpvA2Q (Q : MvPolynomial (Vertex 4) K) : Finset (Vertex 4) := by
  classical exact Finset.univ.filter fun w ↦ Cube.weight w = 2 ∧ clearedGradX Q w ≠ 0

/-- `A2R`: the `W₂` support of the cleared gradients of `R = complementPoly Q`. -/
def dpvA2R (Q : MvPolynomial (Vertex 4) K) : Finset (Vertex 4) := dpvA2Q (complementPoly Q)

theorem mem_dpvT {Q : MvPolynomial (Vertex 4) K} {q : Fin 4} :
    q ∈ dpvT Q ↔ clearedGradX Q (lagW3 q) ≠ 0 := by
  classical
  unfold dpvT
  simp

theorem mem_dpvA2Q {Q : MvPolynomial (Vertex 4) K} {w : Vertex 4} :
    w ∈ dpvA2Q Q ↔ Cube.weight w = 2 ∧ clearedGradX Q w ≠ 0 := by
  classical
  unfold dpvA2Q
  simp

theorem rename_ne_zero_of_injective_ta {σ τ : Type*} {f : σ → τ} (hf : Function.Injective f)
    {p : MvPolynomial σ K} (hp : p ≠ 0) : rename f p ≠ 0 := fun h0 ↦
  hp (MvPolynomial.rename_injective f hf (h0.trans (map_zero _).symm))

theorem vertexComplement_singV (q : Fin 4) : vertexComplement (singV q) = lagW3 q := by
  revert q; decide

theorem vertexComplement_lagW3 (q : Fin 4) : vertexComplement (lagW3 q) = singV q := by
  revert q; decide

/-- **Admissibility of the extracted data at a point.** For a `DoublePoleVanishData` polynomial
`Q` in the cell `{1,2,3}` at `r = 2`, the tangent-cone data `thetaDataOf R x` are admissible at
every `x` satisfying the explicit nondegeneracy conditions below (`x' = (x₀, x₃, x₂, x₁)`). -/
theorem thetaDataOf_admissibleCell123 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {1, 2, 3})
    (hr : globalMinOrderBT (dpvCandR h) = 2) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0)
    (hAx : eval x (allDegA (complementPoly Q)) ≠ 0)
    (hAx' : eval (x ∘ swapMid) (allDegA Q) ≠ 0)
    (hGR : ∀ v, clearedGradX (complementPoly Q) v ≠ 0 →
      eval x (clearedGradX (complementPoly Q) v) ≠ 0)
    (hGQ : ∀ v, clearedGradX Q v ≠ 0 → eval (x ∘ swapMid) (clearedGradX Q v) ≠ 0)
    (hWR : eval (midTriple x) (wronskian2 (complementPoly Q)) ≠ 0)
    (hWQ : eval (midTriple x ∘ Fin.rev) (wronskian2 Q) ≠ 0)
    (hDx : homogPartBT 2 (shiftPolyBT (midProf (midTriple x))
      (botTopDisc (complementPoly Q))) ≠ 0) :
    (thetaDataOf (complementPoly Q) x).AdmissibleCell123 (dpvT Q) (dpvA2Q Q) (dpvA2R Q) := by
  have h' : DoublePoleVanishData (complementPoly Q) := doublePoleVanishData_complementPoly h
  have hr2 : 2 ≤ globalMinOrderBT (dpvCandR h) := hr.ge
  have hr2' : 2 ≤ globalMinOrderBT (dpvCandR h') := by
    rw [globalMinOrderBT_complementPoly (dpvCandR h) (dpvCandR h')]; exact hr2
  have hMAQ : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hMAR : IsMultiAffine (complementPoly Q) := (dpvCandR h).multiAffine
  have hαR : allDegAlpha (complementPoly Q) ≠ 0 := allDegAlpha_rev_ne_aw3 h.hα
  have hΔR : allDegDisc (complementPoly Q) = 0 := allDegDisc_rev_aw3 h.hΔ
  have hmid' : midTriple (x ∘ swapMid) = midTriple x ∘ Fin.rev := midTriple_comp_swapMid x
  have hGRiff : ∀ v, eval x (clearedGradX (complementPoly Q) v) ≠ 0 ↔
      clearedGradX (complementPoly Q) v ≠ 0 := fun v ↦
    ⟨fun h0 hc ↦ h0 (by rw [hc, map_zero]), hGR v⟩
  have hGQiff : ∀ v, eval (x ∘ swapMid) (clearedGradX Q v) ≠ 0 ↔ clearedGradX Q v ≠ 0 :=
    fun v ↦ ⟨fun h0 hc ↦ h0 (by rw [hc, map_zero]), hGQ v⟩
  have hαQx' : eval (midTriple (x ∘ swapMid)) (allDegAlpha Q) ≠ 0 := by
    rw [hmid', ← eval_rename, ← allDegAlpha_complementPoly]
    exact hαx
  have hαx' : eval (midTriple (x ∘ swapMid))
      (allDegAlpha (complementPoly (complementPoly Q))) ≠ 0 := by
    rw [complementPoly_involutive]; exact hαQx'
  have hAx'' : eval (x ∘ swapMid) (allDegA (complementPoly (complementPoly Q))) ≠ 0 := by
    rw [complementPoly_involutive]; exact hAx'
  have hπζ : ∀ v, v ≠ bot4V → (thetaDataOf (complementPoly Q) x).π v =
      (thetaDataOf Q (x ∘ swapMid)).ζ (vertexComplement v) :=
    fun v hv ↦ thetaDataOf_pi_eq_zeta_complementPoly hMAQ x (x ∘ swapMid) hmid' hv
  have hζQ : ∀ w, (thetaDataOf Q (x ∘ swapMid)).ζ w ≠ 0 ↔
      eval (x ∘ swapMid) (clearedGradX Q w) ≠ 0 := fun w ↦ by
    have := thetaDataOf_zeta_ne_zero_iff h' hr2' hαx' hAx'' w
    rwa [complementPoly_involutive] at this
  have hζQ1 : ∀ q, (thetaDataOf Q (x ∘ swapMid)).ζ (singV q) = 0 := fun q ↦ by
    have := thetaDataOf_zeta_singV h' hr2' hαx' hAx'' q
    rwa [complementPoly_involutive] at this
  have hsumQ : ∑ q, (thetaDataOf Q (x ∘ swapMid)).ζ (lagW3 q) =
      eval (midTriple (x ∘ swapMid)) (wronskian2 Q) /
        eval (midTriple (x ∘ swapMid)) (allDegAlpha Q) := by
    have := thetaDataOf_sum_zeta_lagW3 h' hr2' hαx' hAx''
    rwa [complementPoly_involutive] at this
  have hDr := drPoly_thetaDataOf h hr2 hαx
  have hw2 : ∀ w : Vertex 4, Cube.weight w = 2 →
      w ≠ bot4V ∧ Cube.weight (vertexComplement w) = 2 := by decide
  have hs1 : ∀ q : Fin 4, singV q ≠ bot4V := by decide
  have hs3 : ∀ q : Fin 4, lagW3 q ≠ bot4V := by decide
  have hcell : ∀ q : Fin 4, q ∈ ({1, 2, 3} : Finset (Fin 4)) ↔ q ≠ 0 := by decide
  exact
    { alpha_ne := by rw [thetaDataOf_alpha hMAR]; exact hαx
      pi_bot := thetaDataOf_pi_bot _ _
      pi_top := thetaDataOf_pi_top hMAR x
      zeta_bot := thetaDataOf_zeta_bot hMAR x
      zeta_top := thetaDataOf_zeta_top _ _
      pi_singV := fun q ↦ by
        rw [hπζ _ (hs1 q), vertexComplement_singV, hζQ, hGQiff, mem_dpvT]
      pi_w2 := fun w hw ↦ by
        rw [hπζ _ (hw2 w hw).1, hζQ, hGQiff, mem_dpvA2Q, and_iff_right (hw2 w hw).2]
      pi_lagW3 := fun q ↦ by
        rw [hπζ _ (hs3 q), vertexComplement_lagW3, hζQ1]
      zeta_singV := thetaDataOf_zeta_singV h hr2 hαx hAx
      zeta_w2 := fun w hw ↦ by
        rw [thetaDataOf_zeta_ne_zero_iff h hr2 hαx hAx, hGRiff, dpvA2R, mem_dpvA2Q,
          and_iff_right hw]
      zeta_lagW3 := fun q ↦ by
        rw [thetaDataOf_zeta_ne_zero_iff h hr2 hαx hAx, hGRiff, hT q, hcell]
      sum_pi_singV := by
        rw [Finset.sum_congr rfl fun q _ ↦ hπζ (singV q) (hs1 q)]
        simp only [vertexComplement_singV]
        rw [hsumQ, hmid']
        exact div_ne_zero hWQ (hmid' ▸ hαQx')
      sum_zeta_lagW3 := by
        rw [thetaDataOf_sum_zeta_lagW3 h hr2 hαx hAx]
        exact div_ne_zero hWR hαx
      R2_homog := homogPartBT_isHomogeneous 2 _
      R2_multiAffine := fun v ↦ (degreeOf_homogPartBT_le 2 v _).trans
        ((IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.degreeOf_shiftPolyBT_le _ v _).trans
          (hMAR v))
      drPoly_ne := by rw [hDr]; exact hDx
      drPoly_bot := by
        rw [hDr]
        exact Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le 2 bot4V _).trans_eq
          (degreeOf_shiftPolyBT_eq_zero _ (botTopDisc_deg_bot_top hMAR).1))
      drPoly_top := by
        rw [hDr]
        exact Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le 2 top4V _).trans_eq
          (degreeOf_shiftPolyBT_eq_zero _ (botTopDisc_deg_bot_top hMAR).2))
      drPoly_pureW1 := by
        rw [hDr]; exact pureW1_homogPartBT_eq_zero_of_doublePoleVanishData h (midTriple x) 2
      drPoly_pureW3 := by
        rw [hDr]; exact pureW3_homogPartBT_eq_zero_of_doublePoleVanishData h (midTriple x) 2
      drPoly_layer := fun j ↦ by
        rw [hDr]
        have := homogPartBT_globalMinOrder_layer_deriv_zero (dpvCandR h) hαR hΔR j (midTriple x)
        rwa [hr] at this }

/-- **Admissibility of the extracted data at generic `x`.** For a `DoublePoleVanishData`
polynomial `Q` in the cell `{1,2,3}` at `r = 2`, there is a nonzero polynomial `F` such that at
every `x` with `F(x) ≠ 0` the tangent-cone data `thetaDataOf R x` are admissible, with `T`, `A2Q`,
`A2R` the gradient supports of `Q` and `R`. -/
theorem exists_generic_thetaDataOf_admissibleCell123 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {1, 2, 3})
    (hr : globalMinOrderBT (dpvCandR h) = 2) :
    ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      (thetaDataOf (complementPoly Q) x).AdmissibleCell123 (dpvT Q) (dpvA2Q Q) (dpvA2R Q) := by
  classical
  have h' : DoublePoleVanishData (complementPoly Q) := doublePoleVanishData_complementPoly h
  have hαR : allDegAlpha (complementPoly Q) ≠ 0 := allDegAlpha_rev_ne_aw3 h.hα
  have hAR : allDegA (complementPoly Q) ≠ 0 := dpv_allDegA_ne_zero h
  have hAQ : allDegA Q ≠ 0 := by
    have := dpv_allDegA_ne_zero h'; rwa [complementPoly_involutive] at this
  obtain ⟨D, hD, hDm⟩ := exists_nonzero_poly_homogPartBT_globalMinOrder (dpvCandR h)
  have hsucc : Function.Injective (Fin.succ : Fin 3 → Fin 4) := Fin.succ_injective _
  set GR := ∏ v ∈ Finset.univ.filter (fun v ↦ clearedGradX (complementPoly Q) v ≠ 0),
    clearedGradX (complementPoly Q) v with hGRdef
  set GQ := ∏ v ∈ Finset.univ.filter (fun v ↦ clearedGradX Q v ≠ 0),
    rename swapMid (clearedGradX Q v) with hGQdef
  have hGR0 : GR ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v hv ↦ (Finset.mem_filter.mp hv).2
  have hGQ0 : GQ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v hv ↦
    rename_ne_zero_of_injective_ta swapMid_injective (Finset.mem_filter.mp hv).2
  refine ⟨rename Fin.succ (allDegAlpha (complementPoly Q)) * allDegA (complementPoly Q) *
      rename swapMid (allDegA Q) * GR * GQ *
      rename Fin.succ (wronskian2 (complementPoly Q)) *
      rename Fin.succ (rename Fin.rev (wronskian2 Q)) * rename Fin.succ D, ?_, fun x hx ↦ ?_⟩
  · refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (mul_ne_zero (rename_ne_zero_of_injective_ta hsucc hαR) hAR)
      (rename_ne_zero_of_injective_ta swapMid_injective hAQ)) hGR0) hGQ0)
      (rename_ne_zero_of_injective_ta hsucc h.hW2R))
      (rename_ne_zero_of_injective_ta hsucc
        (rename_ne_zero_of_injective_ta Fin.rev_injective h.hW2Q)))
      (rename_ne_zero_of_injective_ta hsucc hD)
  have hmx : x ∘ Fin.succ = midTriple x := by funext i; fin_cases i <;> rfl
  rw [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨hx, hDx⟩ := hx
  rw [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨hx, hWQ⟩ := hx
  rw [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨hx, hWR⟩ := hx
  rw [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨hx, hGQx⟩ := hx
  rw [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨hx, hGRx⟩ := hx
  rw [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨hx, hAx'⟩ := hx
  rw [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨hαx, hAx⟩ := hx
  rw [eval_rename, hmx] at hαx hWR hDx
  rw [eval_rename, eval_rename, hmx] at hWQ
  rw [eval_rename] at hAx'
  rw [hGRdef, map_prod] at hGRx
  rw [hGQdef, map_prod] at hGQx
  refine thetaDataOf_admissibleCell123 h hT hr hαx hAx hAx'
    (fun v hv ↦ Finset.prod_ne_zero_iff.mp hGRx v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩))
    (fun v hv ↦ by
      have := Finset.prod_ne_zero_iff.mp hGQx v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
      rwa [eval_rename] at this)
    hWR hWQ ?_
  have := hDm (midTriple x) hDx
  rwa [hr] at this

/-! ### Derived constraints -/

namespace ThetaData.AdmissibleCell123

variable {J : ThetaData K} {T : Finset (Fin 4)} {A2Q A2R : Finset (Vertex 4)}

theorem eval_eq_zero_of_layerRestrict_eq_zero (hw : ℕ) (D : MvPolynomial (Vertex 4) K)
    (hD : layerRestrict hw D = 0) (z : Vertex 4 → K)
    (hz : ∀ v, Cube.weight v ≠ hw → z v = 0) : eval z D = 0 := by
  have h1 := eval_layerRestrict hw z D
  rw [hD, map_zero] at h1
  have hzz : (fun v ↦ if Cube.weight v = hw then z v else 0) = z := by
    funext v
    by_cases hv : Cube.weight v = hw
    · rw [ite_eq_left hv]
    · rw [ite_eq_right hv, hz v hv]
  rw [hzz] at h1
  exact h1.symm

/-- **`R₂` has no pure-`W₁` part**: `R₂(z) = 0` for every `z` supported on `W₁`. -/
theorem eval_R2_pureW1 (hJ : J.AdmissibleCell123 T A2Q A2R) (z : Vertex 4 → K)
    (hz : ∀ v, Cube.weight v ≠ 1 → z v = 0) : eval z J.R2 = 0 := by
  have hD := eval_eq_zero_of_layerRestrict_eq_zero 1 _ hJ.drPoly_pureW1 z hz
  have hζ : linFormT J.ζ z = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hv : Cube.weight v = 1
    · obtain ⟨q, rfl⟩ := (by decide : ∀ v : Vertex 4, Cube.weight v = 1 → ∃ q, v = singV q) v hv
      rw [hJ.zeta_singV q, zero_mul]
    · rw [hz v hv, mul_zero]
  rw [ThetaData.eval_drPoly, hζ, mul_zero, sub_zero] at hD
  exact (mul_eq_zero.mp hD).resolve_left hJ.alpha_ne

/-- **`R₂` has no pure-`W₃` part**: `R₂(z) = 0` for every `z` supported on `W₃`. -/
theorem eval_R2_pureW3 (hJ : J.AdmissibleCell123 T A2Q A2R) (z : Vertex 4 → K)
    (hz : ∀ v, Cube.weight v ≠ 3 → z v = 0) : eval z J.R2 = 0 := by
  have hD := eval_eq_zero_of_layerRestrict_eq_zero 3 _ hJ.drPoly_pureW3 z hz
  have hπ : linFormT J.π z = 0 := by
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hv : Cube.weight v = 3
    · obtain ⟨q, rfl⟩ := (by decide : ∀ v : Vertex 4, Cube.weight v = 3 → ∃ q, v = lagW3 q) v hv
      rw [hJ.pi_lagW3 q, zero_mul]
    · rw [hz v hv, mul_zero]
  rw [ThetaData.eval_drPoly, hπ, zero_mul, sub_zero] at hD
  exact (mul_eq_zero.mp hD).resolve_left hJ.alpha_ne

/-- `τ₃ = −∑_{W₃} ζ / α ≠ 0`. -/
theorem tau3_ne_zero (hJ : J.AdmissibleCell123 T A2Q A2R) :
    -(∑ q, J.ζ (lagW3 q)) / J.α ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr hJ.sum_zeta_lagW3) hJ.alpha_ne

/-- The square coefficients of `R₂` vanish. -/
theorem coeff_sq_R2 (hJ : J.AdmissibleCell123 T A2Q A2R) (v : Vertex 4) (n : ℕ) (hn : 2 ≤ n) :
    J.R2.coeff (Finsupp.single v n) = 0 := by
  by_contra hne
  have hle := monomial_le_degreeOf v (mem_support_iff.mpr hne)
  rw [Finsupp.single_eq_same] at hle
  have := hJ.R2_multiAffine v
  omega

end ThetaData.AdmissibleCell123

/-! ### The leading form `L` -/

/-- The constraints proved for the leading form `L` of `∂_top R` at the upper base point: nonzero,
homogeneous of degree `a`, free of `X_top`, multiaffine. -/
structure ThetaData.LeadAdmissible (L : MvPolynomial (Vertex 4) K) (a : ℕ) : Prop where
  ne_zero : L ≠ 0
  homog : L.IsHomogeneous a
  top_free : L ∈ supported K nonTop4
  multiAffine : ∀ v, L.degreeOf v ≤ 1

theorem leadAdmissible_of_isLeadingOrderBT {R : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine R) {U : Vertex 4 → K} {a : ℕ}
    (ha : IsLeadingOrderBT U (pderiv top4V R) a) :
    ThetaData.LeadAdmissible (homogPartBT a (shiftPolyBT U (pderiv top4V R))) a := by
  have hdeg : ∀ v, (homogPartBT a (shiftPolyBT U (pderiv top4V R))).degreeOf v ≤
      (pderiv top4V R).degreeOf v := fun v ↦ (degreeOf_homogPartBT_le a v _).trans
    (IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.degreeOf_shiftPolyBT_le _ v _)
  have htop : (homogPartBT a (shiftPolyBT U (pderiv top4V R))).degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((hdeg top4V).trans_eq (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)))
  refine ⟨ha.1, homogPartBT_isHomogeneous a _, ?_, fun v ↦
    (hdeg v).trans ((pderiv_degreeOf_le_bt top4V v R).trans (hMA v))⟩
  rw [mem_supported]
  intro v hv
  change v ≠ top4V
  rintro rfl
  exact (mem_vars_iff_degreeOf_ne_zero.mp (Finset.mem_coe.mp hv)) htop

/-! ### P2' for the admissible family -/

/-- **P2' on the admissible family, cell `{1,2,3}`** (with fixed support data): every admissible
`J` satisfies `FourFaceRatio` for every leading-form-admissible `L`. -/
def AdmissibleP2Cell123At (T : Finset (Fin 4)) (A2Q A2R : Finset (Vertex 4)) : Prop :=
  ∀ J : ThetaData K, J.AdmissibleCell123 T A2Q A2R →
    ∀ (a : ℕ) (L : MvPolynomial (Vertex 4) K), ThetaData.LeadAdmissible L a → J.FourFaceRatio L a

/-- **P2' on the whole admissible family, cell `{1,2,3}`**, for all support data. -/
def AdmissibleP2Cell123 (K : Type*) [Field K] : Prop :=
  ∀ (T : Finset (Fin 4)) (A2Q A2R : Finset (Vertex 4)), AdmissibleP2Cell123At (K := K) T A2Q A2R

/-- **Cell `{1,2,3}` at `r = 2`, modulo P2' on the admissible family.** If every admissible Theta
datum with the support data `(T, A2Q, A2R)` of `Q` satisfies `FourFaceRatio` for every nonzero
homogeneous multiaffine top-free `L`, then DPV in the cell `{1,2,3}` with `r = 2` is impossible.
The hypothesis no longer mentions `R`: the tangent-cone data enter only through the admissibility
constraints, and `L` only through `LeadAdmissible`. -/
theorem false_of_dpvR2_cell123_admissibleP2At [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {1, 2, 3})
    (hr : globalMinOrderBT (dpvCandR h) = 2)
    (hP2 : AdmissibleP2Cell123At (K := K) (dpvT Q) (dpvA2Q Q) (dpvA2R Q)) : False := by
  obtain ⟨F, hF, hFx⟩ := exists_generic_thetaDataOf_admissibleCell123 h hT hr
  exact false_of_dpvR2_cell123_thetaFourFaceRatio h hT hr
    ⟨F, hF, fun x hx a ha ↦ hP2 _ (hFx x hx) a _
      (leadAdmissible_of_isLeadingOrderBT (dpvCandR h).multiAffine ha)⟩

/-- **Cell `{1,2,3}` at `r = 2` is impossible if P2' holds on the whole admissible family.** -/
theorem false_of_dpvR2_cell123_admissibleP2 [IsAlgClosed K] [CharZero K]
    (hP2 : AdmissibleP2Cell123 K) {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hT : W3SuppEq Q {1, 2, 3}) (hr : globalMinOrderBT (dpvCandR h) = 2) : False :=
  false_of_dpvR2_cell123_admissibleP2At h hT hr (hP2 _ _ _)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
