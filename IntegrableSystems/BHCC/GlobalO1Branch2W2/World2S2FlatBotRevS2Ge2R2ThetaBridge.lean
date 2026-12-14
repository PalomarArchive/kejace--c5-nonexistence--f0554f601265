module

/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2AllW3Base
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2R2FaceOneDom
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2Rigidity
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2R2PolePathGeneric

/-!
# The DPV-to-Theta bridge at `r = 2`

The CAS and paper work on the `r = 2` five-face problem uses the *Theta model*: with the tangent
cone `J = α Y_b Y_t + Y_b ℓζ(Y_M) + Y_t ℓπ(Y_M) + R₂(Y_M)` of `R` at its singular point `P₀`,
`w_s = α t + ℓπ(z_s)`, `Θ_s = -(t ℓζ(z_s) + R₂(z_s)) / w_s`, and upper face `i` has the
coordinates `F_i(v) = η_{ins(i,1,v)}` for `|v| ≤ 2` and `Θ_{miss(ins(i,1,v))}` for `|v| = 3`.

This file defines that model from data extracted from `R` (`ThetaData`, `thetaDataOf`) and proves
that it *is* the Lean pole path `polePathVt` for a `DoublePoleVanishData` polynomial at `r ≥ 2`,
with no change of variables, at every `x` with `α(x) ≠ 0` and `A(x) ≠ 0` and every good `(η, t)`.

## The data

`P₀ := poleW0 R x` (the point where all first derivatives of `R` vanish). Then
* `α := ∂_bot ∂_top R (P₀)`;
* `π v := ∂_v ∂_top R (P₀)` (the linear form `ℓπ`);
* `ζ v := ∂_v ∂_bot R (P₀)` (the linear form `ℓζ`);
* `R₂ := ` the degree-2 homogeneous part of `R` at `P₀` (the tangent cone), evaluated only at
  middle directions `z_s = midDir η s` (bottom and top coordinates `0`), where it is `R₂(Y_M)`.

## The proof

* `eval_Dr_eq_theta`: for every direction `z`, `Dr(z) = α R₂(z) − ℓπ(z) ℓζ(z)`. It is the
  degree-2 part at `P₀` of `botTop_grand_identity` (`c₁₁ R = ∂_t R ∂_b R + Disc`), using that `R`,
  `∂_t R`, `∂_b R` and all first derivatives of `R` vanish at `P₀`, and that the discriminant does
  not involve the bottom or top variable (so its expansion at `P₀` equals the one at `midProf`).
* `tauUp_lagW3_eq_theta`: the first-order displacement at a weight-3 slot is `−ℓζ(z_s)/α`
  (from `tauUp_layB_lagW3_eq_w23`; `ζ` vanishes on the bottom and on `W₁`).
* `polePathVt_eq_thetaFace`: combining the two, `polePathVt R x η t i = (thetaDataOf R x).face η t i`.

## Main results

* `ThetaData`, `ThetaData.face`, `ThetaData.Good`, `ThetaData.FourFaceRatio`: the Theta model.
* `thetaDataOf`: the data of `R` at `P₀`; `thetaDataOf_alpha`, `poleCForm_eq_theta`.
* `eval_Dr_eq_theta`: `Dr = α R₂ − ℓπ ℓζ` (round 20261204-O1-dpv-r2-dominance, lemma 0).
* `polePathVt_eq_thetaFace`, `polePathGood_iff_theta`: the bridge.
* `fourFaceRatio_iff_theta`: `FourFaceRatio R x L a ↔ (thetaDataOf R x).FourFaceRatio L a`.
* `false_of_dpvR2_cell123_thetaFourFaceRatio`: the cell `{1,2,3}` exclusion with its only open input
  stated for the Theta model.
* `thetaDataOf_zeta_bot`, `thetaDataOf_zeta_singV`, `thetaDataOf_zeta_l0_of_cell123`,
  `thetaDataOf_zeta_lagW3_ne_zero_iff`, `thetaDataOf_pi_top`, `thetaDataOf_pi_bot`,
  `thetaDataOf_zeta_top`: support relations of the extracted data.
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

/-! ### The Theta model -/

/-- The data of a Theta model: `α`, the coefficient vectors of `ℓπ` and `ℓζ`, and the quadric
`R₂` (only its values at middle directions are used). -/
structure ThetaData (K : Type*) [Field K] where
  α : K
  π : Vertex 4 → K
  ζ : Vertex 4 → K
  R2 : MvPolynomial (Vertex 4) K

/-- The linear form with coefficient vector `c`. -/
def linFormT (c z : Vertex 4 → K) : K := ∑ v, c v * z v

/-- The middle direction `z_s` of lower face `s`: `η_{ins(s,0,v)}` off the bottom and the top,
`0` at both. -/
def midDir (η : Vertex 5 → K) (s : Fin 5) : Vertex 4 → K := fun v ↦
  if v = bot4V ∨ v = top4V then 0 else η (Fin.insertNth s false v)

namespace ThetaData

/-- `w_s = α t + ℓπ(z_s)`. -/
def w (J : ThetaData K) (η : Vertex 5 → K) (t : K) (s : Fin 5) : K :=
  J.α * t + linFormT J.π (midDir η s)

/-- `Θ_s = -(t ℓζ(z_s) + R₂(z_s)) / w_s`. -/
def theta (J : ThetaData K) (η : Vertex 5 → K) (t : K) (s : Fin 5) : K :=
  -(t * linFormT J.ζ (midDir η s) + eval (midDir η s) J.R2) / J.w η t s

/-- The Theta face map: `η_{ins(i,1,v)}` for `|v| ≤ 2`, `Θ_{miss(ins(i,1,v))}` for `|v| = 3`,
`0` at the top. -/
def face (J : ThetaData K) (η : Vertex 5 → K) (t : K) (i : Fin 5) : Vertex 4 → K := fun v ↦
  if Cube.weight v = 3 then J.theta η t (missCoord (Fin.insertNth i true v))
  else if v = top4V then 0 else η (Fin.insertNth i true v)

/-- Good parameters: no `w_s` vanishes. -/
def Good (J : ThetaData K) (η : Vertex 5 → K) (t : K) : Prop := ∀ s : Fin 5, J.w η t s ≠ 0

/-- `FourFaceRatio` (P2') for the Theta model: every homogeneous `N` of degree `k ≥ a`, free of
`X_top`, satisfying the pair identity `N(F_i) L(F_j) = N(F_j) L(F_i)` on faces `1..4` at every
good parameter, is `κ X_l0 ^ (k - a) L`. -/
def FourFaceRatio (J : ThetaData K) (L : MvPolynomial (Vertex 4) K) (a : ℕ) : Prop :=
  ∀ (k : ℕ) (N : MvPolynomial (Vertex 4) K), a ≤ k → N ∈ supported K nonTop4 →
    N.IsHomogeneous k →
    (∀ i j : Fin 5, i ≠ 0 → j ≠ 0 → ∀ (η : Vertex 5 → K) (t : K), J.Good η t →
      eval (J.face η t i) N * eval (J.face η t j) L =
        eval (J.face η t j) N * eval (J.face η t i) L) →
    ∃ κ : K, N = C κ * X l0V ^ (k - a) * L

end ThetaData

/-- **The Theta data of `R` at `x`**, read off at the singular point `P₀ = poleW0 R x`:
`α = ∂_b ∂_t R(P₀)`, `π v = ∂_v ∂_t R(P₀)`, `ζ v = ∂_v ∂_b R(P₀)`, and `R₂` the degree-2 part
of `R` at `P₀`. -/
def thetaDataOf (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : ThetaData K where
  α := eval (poleW0 R x) (botTopC11 R)
  π := fun v ↦ eval (poleW0 R x) (pderiv v (pderiv top4V R))
  ζ := fun v ↦ eval (poleW0 R x) (pderiv v (pderiv bot4V R))
  R2 := homogPartBT 2 (shiftPolyBT (poleW0 R x) R)

/-! ### Small facts -/

theorem shiftPolyBT_mul_tb {σ : Type*} [DecidableEq σ] (P : σ → K) (A B : MvPolynomial σ K) :
    shiftPolyBT P (A * B) = shiftPolyBT P A * shiftPolyBT P B := by
  unfold shiftPolyBT; exact eval₂_mul _ _

theorem shiftPolyBT_add_tb {σ : Type*} [DecidableEq σ] (P : σ → K) (A B : MvPolynomial σ K) :
    shiftPolyBT P (A + B) = shiftPolyBT P A + shiftPolyBT P B := by
  unfold shiftPolyBT; exact eval₂_add _ _

/-- The degree-2 part of a product. -/
theorem eval_homogPartBT_two_mul {σ : Type*} [DecidableEq σ] (P Q : MvPolynomial σ K)
    (z : σ → K) :
    eval z (homogPartBT 2 (P * Q)) =
      eval z (homogPartBT 0 P) * eval z (homogPartBT 2 Q) +
      eval z (homogPartBT 1 P) * eval z (homogPartBT 1 Q) +
      eval z (homogPartBT 2 P) * eval z (homogPartBT 0 Q) := by
  rw [homogPartBT_mul_eq_sum]
  simp only [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    map_add, map_mul, zero_add]
  ring

/-- The degree-0 part at `P₀` is the value at `P₀`. -/
theorem eval_homogPartBT_zero_shift {σ : Type*} [DecidableEq σ] (P₀ z : σ → K)
    (G : MvPolynomial σ K) : eval z (homogPartBT 0 (shiftPolyBT P₀ G)) = eval P₀ G := by
  rw [homogPartBT_zero_eq_C_rig, eval_C]
  have h := eval_shiftPolyBT P₀ (0 : σ → K) G
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq] at h
  rw [h]
  simp only [Pi.zero_apply, zero_add]

/-- Changing the base point in a variable the polynomial does not involve. -/
theorem shiftPolyBT_congr_of_deg0 {σ : Type*} [DecidableEq σ] {F : MvPolynomial σ K} {v : σ}
    (hdeg : F.degreeOf v = 0) {P P' : σ → K} (h : ∀ w, w ≠ v → P w = P' w) :
    shiftPolyBT P F = shiftPolyBT P' F :=
  eval₂_eq_of_degreeOf_zero_bt C hdeg fun w hw ↦ by rw [h w hw]

theorem poleW0_eq_midProf_of_ne (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) {v : Vertex 4}
    (hb : v ≠ bot4V) (ht : v ≠ top4V) : poleW0 R x v = midProf (midTriple x) v := by
  unfold poleW0
  rw [splitProfX_eq_midProf_of_ne R _ hb ht, midTriple_xShift0]

theorem poleZ_xShift0_eq_poleW0_of_ne (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    {v : Vertex 4} (ht : v ≠ top4V) : poleZ (xShift0 R x 0) v = poleW0 R x v := by
  unfold poleW0 poleZ
  rw [splitProfX_eq_weightFin5]
  dsimp only
  have h4 : weightFin5 v ≠ 4 := fun h ↦ ht ((weightFin5_eq_four_iff v).mp h)
  generalize weightFin5 v = k at h4 ⊢
  fin_cases k
  · rfl
  · rfl
  · rfl
  · rfl
  · exact absurd rfl h4

theorem missCoord_insertNth_lagW3 (i : Fin 5) (q : Fin 4) :
    missCoord (Fin.insertNth i true (lagW3 q) : Vertex 5) = i.succAbove q := by
  revert i q; decide

theorem lowEta_eq_midDir_of_ne (η : Vertex 5 → K) (s : Fin 5) {v : Vertex 4} (hb : v ≠ bot4V) :
    lowEta η s v = midDir η s v := by
  unfold lowEta midDir
  by_cases ht : v = top4V
  · simp [ht]
  · simp [ht, hb]

/-! ### The extracted data -/

theorem thetaDataOf_alpha {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R) (x : Fin 4 → K) :
    (thetaDataOf R x).α = eval (midTriple x) (allDegAlpha R) := by
  change eval (splitProfX R (xShift0 R x 0)) (botTopC11 R) = _
  rw [eval_botTopC11_splitProfX hMA, midTriple_xShift0]

/-- The pole forms of `polePathVt` are `ℓπ` at the middle directions. -/
theorem poleCForm_eq_theta {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R)
    (x : Fin 4 → K) (m : Fin 5) (η : Vertex 5 → K) :
    poleCForm R (xShift0 R x 0) m η = linFormT (thetaDataOf R x).π (midDir η m) := by
  unfold poleCForm linFormT
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ bot4V)]
  have hbot : midDir η m bot4V = 0 := by simp [midDir]
  rw [hbot, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hvb : v ≠ bot4V := Finset.ne_of_mem_erase hv
  rw [lowEta_eq_midDir_of_ne η m hvb]
  by_cases ht : v = top4V
  · subst ht; simp [midDir]
  · congr 1
    have hdeg : (pderiv v (pderiv top4V R)).degreeOf top4V = 0 :=
      Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt v top4V _).trans_eq
        (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)))
    exact eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hdeg fun w hw ↦
      poleZ_xShift0_eq_poleW0_of_ne R x hw

theorem polePathGood_iff_theta {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R)
    (x : Fin 4 → K) (η : Vertex 5 → K) (t : K) :
    PolePathGood R x η t ↔ (thetaDataOf R x).Good η t := by
  unfold PolePathGood ThetaData.Good ThetaData.w
  simp only [thetaDataOf_alpha hMA, poleCForm_eq_theta hMA]

/-! ### `Dr = α R₂ − ℓπ ℓζ` -/

/-- **`Dr = α R₂ − ℓπ ℓζ`** at every direction `z` (lemma 0 of round
20261204-O1-dpv-r2-dominance). Hypotheses: `R` multiaffine, `R(P₀) = 0` and `∇R(P₀) = 0`. -/
theorem eval_Dr_eq_theta {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R) (x : Fin 4 → K)
    (hR0 : eval (poleW0 R x) R = 0) (hgrad : ∀ v, eval (poleW0 R x) (pderiv v R) = 0)
    (z : Vertex 4 → K) :
    eval z (homogPartBT 2 (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))) =
      (thetaDataOf R x).α * eval z (thetaDataOf R x).R2 -
        linFormT (thetaDataOf R x).π z * linFormT (thetaDataOf R x).ζ z := by
  set P₀ := poleW0 R x with hP₀
  -- the discriminant is expanded at `P₀` equivalently
  have hDisc : shiftPolyBT P₀ (botTopDisc R) = shiftPolyBT (midProf (midTriple x)) (botTopDisc R) := by
    rw [shiftPolyBT_congr_of_deg0 (botTopDisc_deg_bot_top hMA).1
      (P' := update P₀ bot4V (midProf (midTriple x) bot4V))
      (fun w hw ↦ (update_of_ne hw _ _).symm)]
    refine shiftPolyBT_congr_of_deg0 (botTopDisc_deg_bot_top hMA).2 fun w hw ↦ ?_
    by_cases hwb : w = bot4V
    · subst hwb; rw [update_self]
    · rw [update_of_ne hwb]; exact poleW0_eq_midProf_of_ne R x hwb hw
  have hkey := congrArg (fun F ↦ eval z (homogPartBT 2 (shiftPolyBT P₀ F)))
    (botTop_grand_identity hMA)
  simp only [shiftPolyBT_mul_tb, shiftPolyBT_add_tb, homogPartBT_add_rig, map_add,
    eval_homogPartBT_two_mul, eval_homogPartBT_zero_shift, hDisc] at hkey
  have hT0 : eval P₀ (pderiv top4V R) = 0 := hgrad top4V
  have hB0 : eval P₀ (pderiv bot4V R) = 0 := hgrad bot4V
  have h1R : eval z (homogPartBT 1 (shiftPolyBT P₀ R)) = 0 := by
    rw [eval_homogPart_one R P₀ hR0]
    exact Finset.sum_eq_zero fun v _ ↦ by rw [hgrad v, zero_mul]
  have h1T : eval z (homogPartBT 1 (shiftPolyBT P₀ (pderiv top4V R))) =
      linFormT (thetaDataOf R x).π z := eval_homogPart_one _ P₀ hT0 z
  have h1B : eval z (homogPartBT 1 (shiftPolyBT P₀ (pderiv bot4V R))) =
      linFormT (thetaDataOf R x).ζ z := eval_homogPart_one _ P₀ hB0 z
  rw [h1R, h1T, h1B, hR0, hT0, hB0] at hkey
  change _ = eval P₀ (botTopC11 R) * eval z (homogPartBT 2 (shiftPolyBT P₀ R)) -
    linFormT (thetaDataOf R x).π z * linFormT (thetaDataOf R x).ζ z
  linear_combination -hkey

/-- `Dr` does not see the bottom coordinate of the lower-face direction. -/
theorem eval_lowEta_Dr_eq_midDir {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R)
    (x : Fin 4 → K) (η : Vertex 5 → K) (s : Fin 5) :
    eval (lowEta η s) (homogPartBT 2 (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))) =
      eval (midDir η s) (homogPartBT 2 (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))) := by
  have hdeg : (homogPartBT 2 (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))).degreeOf
      bot4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le 2 bot4V _).trans_eq
      (degreeOf_shiftPolyBT_eq_zero _ (botTopDisc_deg_bot_top hMA).1))
  exact eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hdeg fun w hw ↦
    lowEta_eq_midDir_of_ne η s hw

/-! ### The first-order displacement at a weight-3 slot -/

private theorem sum_neg_div_mul_tb {ι : Type*} (S : Finset ι) (f g : ι → K) (a : K) :
    ∑ i ∈ S, (-f i / a) * g i = -(∑ i ∈ S, f i * g i) / a := by
  rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- For a DPV polynomial at `r ≥ 2`: `ζ v / α = ∂_v R(X) / A(x)` (`X` the split profile). -/
theorem thetaDataOf_zeta_div {Q : MvPolynomial (Vertex 4) K} [IsAlgClosed K] [CharZero K]
    (h : DoublePoleVanishData Q) (hr2 : 2 ≤ globalMinOrderBT (dpvCandR h)) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0)
    (hAx : eval x (allDegA (complementPoly Q)) ≠ 0) (v : Vertex 4) :
    -(thetaDataOf (complementPoly Q) x).ζ v / eval (midTriple x) (allDegAlpha (complementPoly Q)) =
      -eval (splitProfX (complementPoly Q) x) (pderiv v (complementPoly Q)) /
        eval x (allDegA (complementPoly Q)) := by
  set R := complementPoly Q
  have hMAR : IsMultiAffine R := (dpvCandR h).multiAffine
  have hvanQ_pole : ∀ v : Vertex 4, eval (poleW0 R x) (pderiv v R) = 0 :=
    eval_poleW0_pderiv_eq_zero_of_revN1_r2 h.hQ h.hΔ hr2 hαx
  change -eval (poleW0 R x) (pderiv v (pderiv bot4V R)) / _ = _
  rw [pderiv_comm_bt v bot4V R]
  set t₀ := x 0 + eval (midTriple x) (allDegGamma R) / eval (midTriple x) (allDegAlpha R)
  have hxs : x = xShift0 R x t₀ := by funext i; fin_cases i <;> simp [xShift0, t₀]
  have ht₀ : t₀ ≠ 0 := fun h0 ↦ hAx (by rw [hxs, eval_allDegA_xShift0 R hαx t₀, h0, mul_zero])
  have hAt : eval x (allDegA R) = eval (midTriple x) (allDegAlpha R) * t₀ := by
    conv_lhs => rw [hxs]; exact eval_allDegA_xShift0 R hαx t₀
  have hsp' : eval (splitProfX R x) (pderiv v R) =
      t₀ * eval (poleW0 R x) (pderiv bot4V (pderiv v R)) := by
    have hlin := eval_update_of_degreeOf_le_one
      ((pderiv_degreeOf_le_bt v bot4V R).trans (hMAR bot4V)) (poleW0 R x) (poleW0 R x bot4V + t₀)
    have hlin0 := eval_update_of_degreeOf_le_one
      ((pderiv_degreeOf_le_bt v bot4V R).trans (hMAR bot4V)) (poleW0 R x) (poleW0 R x bot4V)
    have h1 : splitProfX R x = update (poleW0 R x) bot4V (poleW0 R x bot4V + t₀) := by
      conv_lhs => rw [hxs]; exact splitProfX_xShift0 R x t₀
    rw [← h1] at hlin; rw [update_eq_self, hvanQ_pole v] at hlin0
    linear_combination hlin - hlin0
  rw [hAt, hsp']; field_simp [hαx, ht₀]

/-- `ζ` vanishes on `W₁` for a DPV polynomial at `r ≥ 2`. -/
theorem thetaDataOf_zeta_singV {Q : MvPolynomial (Vertex 4) K} [IsAlgClosed K] [CharZero K]
    (h : DoublePoleVanishData Q) (hr2 : 2 ≤ globalMinOrderBT (dpvCandR h)) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0)
    (hAx : eval x (allDegA (complementPoly Q)) ≠ 0) (p : Fin 4) :
    (thetaDataOf (complementPoly Q) x).ζ (singV p) = 0 := by
  have hCQ := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have h1 := thetaDataOf_zeta_div h hr2 hαx hAx (singV p)
  rw [eval_splitProfX_pderiv_singV_eq_zero_of_flatPropBotPoleVanish hCQ.multiAffine h.hvanQ hαx p,
    neg_zero, zero_div, neg_div, neg_eq_zero, div_eq_zero_iff] at h1
  exact h1.resolve_right hαx

theorem pderiv_pderiv_self_eq_zero_tb {σ : Type*} [DecidableEq σ] {F : MvPolynomial σ K} {v : σ}
    (hdeg : F.degreeOf v ≤ 1) : pderiv v (pderiv v F) = 0 :=
  pderiv_eq_zero_of_notMem_vars fun hm ↦
    (mem_vars_iff_degreeOf_ne_zero.mp hm) (degreeOf_pderiv_self_eq_zero_bt hdeg)

/-- `ζ` vanishes at the bottom (multiaffinity). -/
theorem thetaDataOf_zeta_bot {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R)
    (x : Fin 4 → K) : (thetaDataOf R x).ζ bot4V = 0 := by
  change eval (poleW0 R x) (pderiv bot4V (pderiv bot4V R)) = 0
  rw [pderiv_pderiv_self_eq_zero_tb (hMA bot4V), map_zero]

/-- The first-order displacement at a weight-3 slot is `−ℓζ(z_s)/α`. -/
theorem tauUp_lagW3_eq_theta {Q : MvPolynomial (Vertex 4) K} [IsAlgClosed K] [CharZero K]
    (h : DoublePoleVanishData Q) (hr2 : 2 ≤ globalMinOrderBT (dpvCandR h)) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0)
    (hAx : eval x (allDegA (complementPoly Q)) ≠ 0) (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4) :
    tauUp (complementPoly Q) (layB (x 0) (x 1) (x 2) (x 3)) η i (lagW3 q) =
      -linFormT (thetaDataOf (complementPoly Q) x).ζ (midDir η (i.succAbove q)) /
        eval (midTriple x) (allDegAlpha (complementPoly Q)) := by
  set R := complementPoly Q
  set J := thetaDataOf R x
  set s := i.succAbove q
  have hCQ := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hMAR : IsMultiAffine R := (dpvCandR h).multiAffine
  rw [tauUp_layB_lagW3_eq_w23 hCQ.multiAffine h.hΔ h.hvanQ hαx hAx η i q]
  simp only [← thetaDataOf_zeta_div h hr2 hαx hAx]
  rw [sum_neg_div_mul_tb, sum_neg_div_mul_tb, ← add_div, ← neg_add]
  congr 2
  unfold linFormT
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ top4V)]
  have htop : midDir η s top4V = 0 := by simp [midDir]
  rw [htop, mul_zero, add_zero]
  have hpart : (Finset.univ.erase top4V : Finset (Vertex 4)) =
      ({bot4V} ∪ Finset.univ.image singV) ∪ (Finset.univ.image w2V ∪ Finset.univ.image lagW3) := by
    decide
  have hd1 : Disjoint ({bot4V} ∪ Finset.univ.image singV : Finset (Vertex 4))
      (Finset.univ.image w2V ∪ Finset.univ.image lagW3) := by decide
  have hd2 : Disjoint ({bot4V} : Finset (Vertex 4)) (Finset.univ.image singV) := by decide
  have hd3 : Disjoint (Finset.univ.image w2V : Finset (Vertex 4)) (Finset.univ.image lagW3) := by
    decide
  rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_union hd3]
  have hbot : ∑ v ∈ ({bot4V} : Finset (Vertex 4)), J.ζ v * midDir η s v = 0 := by
    rw [Finset.sum_singleton]; simp [midDir]
  have hw1 : ∑ v ∈ Finset.univ.image singV, J.ζ v * midDir η s v = 0 := by
    rw [Finset.sum_image
      (fun a' _ b' _ h' ↦ (by decide : ∀ p q : Fin 4, singV p = singV q → p = q) a' b' h')]
    exact Finset.sum_eq_zero fun p _ ↦ by rw [thetaDataOf_zeta_singV h hr2 hαx hAx p, zero_mul]
  rw [hbot, hw1, zero_add, zero_add,
    Finset.sum_image (fun a' _ b' _ h' ↦ (by decide : ∀ p q : Fin 6, w2V p = w2V q → p = q) a' b' h'),
    Finset.sum_image (fun a' _ b' _ h' ↦ lagW3_injective h')]
  have hw2 : ∀ r : Fin 6, w2V r ≠ bot4V ∧ w2V r ≠ top4V := by decide
  have hw3 : ∀ p : Fin 4, lagW3 p ≠ bot4V ∧ lagW3 p ≠ top4V := by decide
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [midDir, (hw2 r).1, (hw2 r).2]
    rfl
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [midDir, (hw3 p).1, (hw3 p).2]
    rfl

/-! ### The bridge -/

/-- **The DPV-to-Theta bridge.** For a `DoublePoleVanishData` polynomial `Q` at `r ≥ 2`, with
`R = complementPoly Q`, at every `x` with `α(x) ≠ 0` and `A(x) ≠ 0` and every good `(η, t)`, the
pole-path face `polePathVt R x η t i` is the Theta face map of the data of `R` at `P₀`. No change
of variables is needed. -/
theorem polePathVt_eq_thetaFace {Q : MvPolynomial (Vertex 4) K} [IsAlgClosed K] [CharZero K]
    (h : DoublePoleVanishData Q) (hr2 : 2 ≤ globalMinOrderBT (dpvCandR h)) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0)
    (hAx : eval x (allDegA (complementPoly Q)) ≠ 0) (η : Vertex 5 → K) (t : K)
    (hgood : PolePathGood (complementPoly Q) x η t) (i : Fin 5) :
    polePathVt (complementPoly Q) x η t i = (thetaDataOf (complementPoly Q) x).face η t i := by
  set R := complementPoly Q
  have hMAR : IsMultiAffine R := (dpvCandR h).multiAffine
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_aw3 h.hΔ
  have hR0 : eval (poleW0 R x) R = 0 := by
    have hα' : eval (midTriple (xShift0 R x 0)) (allDegAlpha R) ≠ 0 := by
      rwa [midTriple_xShift0]
    exact eval_splitProfX_eq_zero hMAR hΔR hα'
  have hgrad : ∀ v, eval (poleW0 R x) (pderiv v R) = 0 :=
    eval_poleW0_pderiv_eq_zero_of_revN1_r2 h.hQ h.hΔ hr2 hαx
  have hαJ := thetaDataOf_alpha hMAR x
  funext v
  unfold polePathVt ThetaData.face
  by_cases hv3 : Cube.weight v = 3
  · obtain ⟨q, rfl⟩ :=
      (by decide : ∀ v' : Vertex 4, Cube.weight v' = 3 → ∃ q : Fin 4, v' = lagW3 q) v hv3
    rw [ite_eq_left hv3, ite_eq_left hv3, missCoord_insertNth_lagW3, tauUp_lagW3_eq_theta h hr2 hαx hAx,
      eval_lowEta_Dr_eq_midDir hMAR, eval_Dr_eq_theta hMAR x hR0 hgrad, poleCForm_eq_theta hMAR]
    have hw : (thetaDataOf R x).w η t (i.succAbove q) ≠ 0 :=
      (polePathGood_iff_theta hMAR x η t).mp hgood _
    unfold ThetaData.theta
    unfold ThetaData.w at hw ⊢
    rw [← hαJ] at hαx ⊢
    field_simp
    ring
  · rw [ite_eq_right hv3, ite_eq_right hv3, add_zero]
    by_cases ht : v = top4V
    · subst ht; rw [ite_eq_left rfl, tauUp_top]
    · rw [ite_eq_right ht]
      have hlt4 : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 :=
        (by decide : ∀ (i' : Fin 5) (v' : Vertex 4), v' ≠ top4V → Cube.weight v' ≠ 3 →
          Cube.weight (Fin.insertNth i' true v' : Vertex 5) < 4) i v ht hv3
      unfold tauUp
      rw [ite_eq_left hlt4]

/-- The bridge at generic `x`: one nonzero polynomial `F` in `x` off whose zero set the bridge
holds. -/
theorem exists_generic_polePathVt_eq_thetaFace {Q : MvPolynomial (Vertex 4) K} [IsAlgClosed K]
    [CharZero K] (h : DoublePoleVanishData Q) (hr2 : 2 ≤ globalMinOrderBT (dpvCandR h)) :
    ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0 ∧
      eval x (allDegA (complementPoly Q)) ≠ 0 ∧
      (∀ η t, PolePathGood (complementPoly Q) x η t ↔
        (thetaDataOf (complementPoly Q) x).Good η t) ∧
      ∀ η t, PolePathGood (complementPoly Q) x η t → ∀ i,
        polePathVt (complementPoly Q) x η t i = (thetaDataOf (complementPoly Q) x).face η t i := by
  set R := complementPoly Q
  have hαR : allDegAlpha R ≠ 0 := allDegAlpha_rev_ne_aw3 h.hα
  have hren_ne : rename Fin.succ (allDegAlpha R) ≠ 0 := fun h0 ↦
    hαR (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  refine ⟨rename Fin.succ (allDegAlpha R) * allDegA R, mul_ne_zero hren_ne (dpv_allDegA_ne_zero h),
    fun x hx ↦ ?_⟩
  have hmx : x ∘ Fin.succ = midTriple x := by funext i; fin_cases i <;> rfl
  simp only [map_mul, eval_rename, hmx, mul_ne_zero_iff] at hx
  obtain ⟨hαx, hAx⟩ := hx
  exact ⟨hαx, hAx, fun η t ↦ polePathGood_iff_theta (dpvCandR h).multiAffine x η t,
    fun η t hg i ↦ polePathVt_eq_thetaFace h hr2 hαx hAx η t hg i⟩

/-! ### Transport of `FourFaceRatio` -/

/-- **`FourFaceRatio` is a statement about the Theta model.** -/
theorem fourFaceRatio_iff_theta {Q : MvPolynomial (Vertex 4) K} [IsAlgClosed K] [CharZero K]
    (h : DoublePoleVanishData Q) (hr2 : 2 ≤ globalMinOrderBT (dpvCandR h)) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0)
    (hAx : eval x (allDegA (complementPoly Q)) ≠ 0) (L : MvPolynomial (Vertex 4) K) (a : ℕ) :
    FourFaceRatio (complementPoly Q) x L a ↔
      (thetaDataOf (complementPoly Q) x).FourFaceRatio L a := by
  have hMA := (dpvCandR h).multiAffine
  have hbr := polePathVt_eq_thetaFace h hr2 hαx hAx
  constructor
  · intro hF k N hk hN hH hpair
    refine hF k N hk hN hH fun i j hi hj η t hg ↦ ?_
    rw [hbr η t hg i, hbr η t hg j]
    exact hpair i j hi hj η t ((polePathGood_iff_theta hMA x η t).mp hg)
  · intro hF k N hk hN hH hpair
    refine hF k N hk hN hH fun i j hi hj η t hg ↦ ?_
    have hg' := (polePathGood_iff_theta hMA x η t).mpr hg
    rw [← hbr η t hg' i, ← hbr η t hg' j]
    exact hpair i j hi hj η t hg'

/-- **Cell `{1,2,3}` at `r = 2`, modulo the Theta-model FourFaceRatio.** The only open input of
`false_of_dpvR2_cell123_fourFaceRatio`, stated for the Theta face maps of the tangent-cone data
`thetaDataOf R x`. -/
theorem false_of_dpvR2_cell123_thetaFourFaceRatio [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {1, 2, 3})
    (hr : globalMinOrderBT (dpvCandR h) = 2)
    (hgen : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, MvPolynomial.eval x F ≠ 0 →
      ∀ a : ℕ, IsLeadingOrderBT (oneStepProfY (complementPoly Q) x 0)
          (pderiv top4V (complementPoly Q)) a →
        (thetaDataOf (complementPoly Q) x).FourFaceRatio
          (homogPartBT a (shiftPolyBT (oneStepProfY (complementPoly Q) x 0)
            (pderiv top4V (complementPoly Q)))) a) :
    False := by
  obtain ⟨F₁, hF₁, hF₁x⟩ := hgen
  obtain ⟨F₂, hF₂, hF₂x⟩ := exists_generic_polePathVt_eq_thetaFace h hr.ge
  refine false_of_dpvR2_cell123_fourFaceRatio h hT hr
    ⟨F₁ * F₂, mul_ne_zero hF₁ hF₂, fun x hx a ha ↦ ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨hαx, hAx, -, -⟩ := hF₂x x hx.2
  exact (fourFaceRatio_iff_theta h hr.ge hαx hAx _ a).mpr (hF₁x x hx.1 a ha)

/-! ### Support relations of the extracted data -/

/-- `π` vanishes at the top (multiaffinity). -/
theorem thetaDataOf_pi_top {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R)
    (x : Fin 4 → K) : (thetaDataOf R x).π top4V = 0 := by
  change eval (poleW0 R x) (pderiv top4V (pderiv top4V R)) = 0
  rw [pderiv_pderiv_self_eq_zero_tb (hMA top4V), map_zero]

/-- The bottom coefficient of `π` is `α` (the `Y_b Y_t` coefficient of `J`). -/
theorem thetaDataOf_pi_bot (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :
    (thetaDataOf R x).π bot4V = (thetaDataOf R x).α := rfl

/-- The top coefficient of `ζ` is `α`. -/
theorem thetaDataOf_zeta_top (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :
    (thetaDataOf R x).ζ top4V = (thetaDataOf R x).α := by
  change eval (poleW0 R x) (pderiv top4V (pderiv bot4V R)) =
    eval (poleW0 R x) (pderiv bot4V (pderiv top4V R))
  rw [pderiv_comm_bt]

/-- `ζ_{l_q} ≠ 0 ⟺ G_{l_q}(x) ≠ 0` (`G = clearedGradX`), for a DPV polynomial at `r ≥ 2`. -/
theorem thetaDataOf_zeta_lagW3_ne_zero_iff {Q : MvPolynomial (Vertex 4) K} [IsAlgClosed K]
    [CharZero K] (h : DoublePoleVanishData Q) (hr2 : 2 ≤ globalMinOrderBT (dpvCandR h))
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0)
    (hAx : eval x (allDegA (complementPoly Q)) ≠ 0) (q : Fin 4) :
    (thetaDataOf (complementPoly Q) x).ζ (lagW3 q) ≠ 0 ↔
      eval x (clearedGradX (complementPoly Q) (lagW3 q)) ≠ 0 := by
  have h1 := thetaDataOf_zeta_div h hr2 hαx hAx (lagW3 q)
  rw [eval_clearedGradX _ _ x hαx, mul_ne_zero_iff, and_iff_right (pow_ne_zero _ hαx)]
  constructor
  · intro hz hs
    rw [hs, neg_zero, zero_div, neg_div, neg_eq_zero, div_eq_zero_iff] at h1
    exact hz (h1.resolve_right hαx)
  · intro hs hz
    rw [hz, neg_zero, zero_div, eq_comm, neg_div, neg_eq_zero, div_eq_zero_iff] at h1
    exact hs (h1.resolve_right hAx)

/-- **Cell `{1,2,3}`: `ζ_{l_0} = 0`, `ζ_{l_q} ≠ 0 ⟺ G_{l_q}(x) ≠ 0` for `q = 1, 2, 3`.** -/
theorem thetaDataOf_zeta_l0_of_cell123 {Q : MvPolynomial (Vertex 4) K} [IsAlgClosed K]
    [CharZero K] (h : DoublePoleVanishData Q) (hr2 : 2 ≤ globalMinOrderBT (dpvCandR h))
    (hT : W3SuppEq Q {1, 2, 3}) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0)
    (hAx : eval x (allDegA (complementPoly Q)) ≠ 0) :
    (thetaDataOf (complementPoly Q) x).ζ (lagW3 0) = 0 := by
  have hG : clearedGradX (complementPoly Q) (lagW3 0) = 0 := by
    by_contra hne
    exact absurd ((hT 0).mp hne) (by decide)
  by_contra hz
  exact ((thetaDataOf_zeta_lagW3_ne_zero_iff h hr2 hαx hAx 0).mp hz) (by rw [hG, map_zero])

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
