/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell03ExcGe3

/-!
# The DPV cell `{0,3}`, `a = 0`, `r = 2`: the exact pole-path identity and the algebraic residual

The reduction of the cell at `r = 2` and exceptional `ρ` to a statement of polynomial algebra
(the setting of `docs/conjectures/o1-dpv-cell03-inf04.md`, section 11).

* `cell03R2Vt`: the corrected first-order profile of the `r = 2` pole path in the cell,
  `J_i η + P_i`, with `P_i` supported on the `W₃` slots, entry `-D(z_m) / (α (α t + β_m))` at the
  slot of lower face `m`.
* `poleCoef_lagW3_eq_zero`: the pole form has no `W₃` coefficient (every `r ≥ 2`, any cell).
* `Cell03ExcR2Alg K`: the residual statement of polynomial algebra (no DPV polynomial occurs): for
  exceptional `(g0, g3)`, `α ≠ 0`, a pole vector with zero `W₃` part and nonzero `W₁` sum, an
  admissible quadratic form `D` and multiaffine forms `H`, `L` with (LO) for all face pairs and the
  exact `r = 2` identity `H(v_t i) L(v_t j) = H(v_t j) L(v_t i)` for all faces and all good
  `(η, t)`: `H = μ L`.
* `false_of_dpv_cell03A0_r2_of_excAlg`: `Cell03ExcR2Alg K` excludes the cell at `r = 2` when `ρ`
  is exceptional (`cell03ExcPoly Q = 0`).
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

/-- The corrected first-order profile of upper face `m'` on the `r = 2` pole path in the cell:
`loJ g0 g3 m' η`, plus `-D(z_m) / (α (α t + β_m))` at the `W₃` slot of lower face `m`. -/
def cell03R2Vt (g0 g3 α : K) (hp : Vertex 4 → K) (D : MvPolynomial (Vertex 4) K)
    (η : Vertex 5 → K) (t : K) (m' : Fin 5) : Vertex 4 → K := fun v ↦
  loJ g0 g3 m' η v +
    if Cube.weight v = 3 then
      -(eval (lowEta η (missCoord (Fin.insertNth m' true v))) D /
        (α * (α * t + poleLin hp (missCoord (Fin.insertNth m' true v)) η)))
    else 0

/-- **The pole form has no `W₃` coefficient** (every `r ≥ 2`, no `W3SuppEq` hypothesis): at `x`
with `α(x) ≠ 0` and `A_Q(x ∘ swapMid) ≠ 0`, `∂_{l_q} ∂_top R` vanishes at the pole point. -/
theorem poleCoef_lagW3_eq_zero [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hr2 : 2 ≤ globalMinOrderBT (dpvCandR h)) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0)
    (hAx' : eval (x ∘ swapMid) (allDegA Q) ≠ 0) (q : Fin 4) :
    eval (poleZ (xShift0 (complementPoly Q) x 0))
      (pderiv (lagW3 q) (pderiv top4V (complementPoly Q))) = 0 := by
  set R := complementPoly Q
  have h' : DoublePoleVanishData R := doublePoleVanishData_complementPoly h
  have hr2' : 2 ≤ globalMinOrderBT (dpvCandR h') := by
    rw [globalMinOrderBT_complementPoly (dpvCandR h) (dpvCandR h')]; exact hr2
  have hMAQ : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hMAR : IsMultiAffine R := (dpvCandR h).multiAffine
  have hmid' : midTriple (x ∘ swapMid) = midTriple x ∘ Fin.rev := midTriple_comp_swapMid x
  have hαQx' : eval (midTriple (x ∘ swapMid)) (allDegAlpha Q) ≠ 0 := by
    rw [hmid', ← eval_rename, ← allDegAlpha_complementPoly]
    exact hαx
  have hαx' : eval (midTriple (x ∘ swapMid)) (allDegAlpha (complementPoly R)) ≠ 0 := by
    rw [complementPoly_involutive]; exact hαQx'
  have hAx'' : eval (x ∘ swapMid) (allDegA (complementPoly R)) ≠ 0 := by
    rw [complementPoly_involutive]; exact hAx'
  have hdeg : (pderiv (lagW3 q) (pderiv top4V R)).degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt (lagW3 q) top4V _).trans_eq
      (degreeOf_pderiv_self_eq_zero_bt (hMAR top4V)))
  have hπ : eval (poleZ (xShift0 R x 0)) (pderiv (lagW3 q) (pderiv top4V R)) =
      (thetaDataOf R x).π (lagW3 q) :=
    eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hdeg fun w hw ↦
      poleZ_xShift0_eq_poleW0_of_ne R x hw
  have hz := thetaDataOf_zeta_singV h' hr2' hαx' hAx'' q
  rw [complementPoly_involutive] at hz
  rw [hπ, thetaDataOf_pi_eq_zeta_complementPoly hMAQ x (x ∘ swapMid) hmid'
    ((by decide : ∀ q : Fin 4, lagW3 q ≠ bot4V) q),
    (by decide : ∀ q : Fin 4, vertexComplement (lagW3 q) = singV q) q, hz]

/-- **The residual of the cell `{0,3}`, `a = 0`, at `r = 2` and exceptional `ρ`, as a statement of
polynomial algebra** (section 11 of the note). Data: `g0, g3` with `g0 g3 (g0 + g3) ≠ 0` and
`g3 / g0` one of the nine exceptional roots of unity (`excForm g3 g0 = 0`); `α ≠ 0`; a pole vector
`hp` with zero `W₃` part and nonzero `W₁` sum; a nonzero quadratic form `D`, free of the bottom and
top variables, annihilated by the three layer sums of derivatives, with zero pure-`W₁` and
pure-`W₃` parts; nonzero multiaffine forms `H`, `L` of degrees `k, a ≥ 1`, free of the top
variable, with (LO) for all faces and the exact `r = 2` pole-path identity
`H(v_t i) L(v_t j) = H(v_t j) L(v_t i)` (`v_t = cell03R2Vt`) for all faces `i, j`, all `η` and all
`t` off the five poles. Conclusion: `H = μ L`. -/
def Cell03ExcR2Alg (K : Type*) [Field K] : Prop :=
  ∀ (g0 g3 α : K) (hp : Vertex 4 → K) (D H L : MvPolynomial (Vertex 4) K) (k a : ℕ),
    g0 ≠ 0 → g3 ≠ 0 → g0 + g3 ≠ 0 → excForm g3 g0 = 0 → α ≠ 0 →
    (∀ q : Fin 4, hp (lagW3 q) = 0) → hp top4V = 0 → ∑ q : Fin 4, hp (singV q) ≠ 0 →
    D.IsHomogeneous 2 → D ≠ 0 → D.degreeOf bot4V = 0 → D.degreeOf top4V = 0 →
    (∀ j : Fin 3, ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = j.val + 1),
      pderiv v D = 0) →
    layerRestrict 1 D = 0 → layerRestrict 3 D = 0 →
    H.IsHomogeneous k → L.IsHomogeneous a → H ≠ 0 → L ≠ 0 → 1 ≤ k → 1 ≤ a →
    (∀ v, H.degreeOf v ≤ 1) → (∀ v, L.degreeOf v ≤ 1) →
    H.degreeOf top4V = 0 → L.degreeOf top4V = 0 →
    (∀ (i j : Fin 5) (η : Vertex 5 → K), eval (loJ g0 g3 i η) H * eval (loJ g0 g3 j η) L =
      eval (loJ g0 g3 j η) H * eval (loJ g0 g3 i η) L) →
    (∀ (i j : Fin 5) (η : Vertex 5 → K) (t : K), (∀ m : Fin 5, α * t + poleLin hp m η ≠ 0) →
      eval (cell03R2Vt g0 g3 α hp D η t i) H * eval (cell03R2Vt g0 g3 α hp D η t j) L =
        eval (cell03R2Vt g0 g3 α hp D η t j) H * eval (cell03R2Vt g0 g3 α hp D η t i) L) →
    ∃ μ : K, H = C μ * L

set_option maxHeartbeats 800000 in
/-- **The cell at `r = 2` and exceptional `ρ`, reduced to polynomial algebra.** If
`Cell03ExcR2Alg K` holds, a DPV polynomial `Q` of the cell `{0,3}`, `a = 0`, with `r = 2` and
`cell03ExcPoly Q = 0` does not exist. -/
theorem false_of_dpv_cell03A0_r2_of_excAlg [IsAlgClosed K] [CharZero K]
    (hAlg : Cell03ExcR2Alg K)
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {0, 3})
    (hr2 : globalMinOrderBT (dpvCandR h) = 2)
    (ha : ∀ k : Fin 6, clearedGradX (complementPoly Q) (w2V k) = 0)
    (hexc : cell03ExcPoly Q = 0) : False := by
  classical
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hr : 2 ≤ globalMinOrderBT (dpvCandR h) := hr2.ge
  set R := complementPoly Q with hRdef
  have hCQ := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hCR : AllDegCandidate R := dpvCandR h
  have hMAR : IsMultiAffine R := hCR.multiAffine
  have hαR : allDegAlpha R ≠ 0 := allDegAlpha_rev_ne_aw3 h.hα
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_aw3 h.hΔ
  have h' : DoublePoleVanishData R := doublePoleVanishData_complementPoly h
  obtain ⟨F₁, hF₁, hF₁x⟩ := dpv_cell03A0_lam1_impossible h hT hr ha
  obtain ⟨F₂, hF₂, hF₂x⟩ := dpv_polePath_eval_pair_r2_generic h hr
  obtain ⟨Dp, hDp_ne, hDp_spec⟩ := exists_nonzero_poly_homogPartBT_globalMinOrder hCR
  have hren_ne {F : MvPolynomial (Fin 3) K} (hF : F ≠ 0) : rename Fin.succ F ≠ 0 := fun h0 ↦
    hF (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  have hW2Q_rev_ne : rename Fin.rev (wronskian2 Q) ≠ 0 := fun h0 ↦
    h.hW2Q (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))
  have hAQ_ne : rename swapMid (allDegA Q) ≠ 0 := by
    have hA0 : allDegA (complementPoly R) ≠ 0 := dpv_allDegA_ne_zero h'
    rw [complementPoly_involutive] at hA0
    exact fun h0 ↦ hA0 (MvPolynomial.rename_injective swapMid swapMid_injective
      (h0.trans (map_zero _).symm))
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero hF₁ hF₂) (hren_ne hDp_ne)) (hren_ne hW2Q_rev_ne)) hAQ_ne)
  have hmx : x ∘ Fin.succ = midTriple x := by funext i; fin_cases i <;> rfl
  simp only [map_mul, eval_rename, hmx, mul_ne_zero_iff] at hx
  obtain ⟨⟨⟨⟨hx1, hx2⟩, hDp_m⟩, hW2Q_m⟩, hAx'⟩ := hx
  obtain ⟨hαx, hAx, hg0, hg3, hsum03, -⟩ := hF₁x x hx1
  obtain ⟨-, hpair⟩ := hF₂x x hx2
  set g0 := offPoleGrad R (midTriple x) (lagW3 0) with hg0def
  set g3 := offPoleGrad R (midTriple x) (lagW3 3) with hg3def
  set α := eval (midTriple x) (allDegAlpha R) with hαdef
  have hE : excForm g3 g0 = 0 := by
    obtain ⟨t, ht, hA', hB'⟩ := eval_cell03Rho h hr hαx hAx
    have hev : eval x (cell03ExcPoly Q) =
        excForm (eval x (cell03RhoA Q)) (eval x (cell03RhoB Q)) := by
      unfold cell03ExcPoly excForm
      simp only [map_mul, map_sub, map_add, map_pow]
    rw [hexc, map_zero, hA', hB', excForm_smul] at hev
    exact (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero _ ht)
  -- the pole vector
  let hp : Vertex 4 → K := fun v ↦ eval (poleZ (xShift0 R x 0)) (pderiv v (pderiv top4V R))
  have hp_w3 (q : Fin 4) : hp (lagW3 q) = 0 := poleCoef_lagW3_eq_zero h hr hαx hAx' q
  have hp_top : hp top4V = 0 := by
    change eval _ (pderiv top4V (pderiv top4V R)) = 0
    rw [pderiv_pderiv_self_eq_zero_tb (hMAR top4V), map_zero]
  have hp_sum : ∑ q : Fin 4, hp (singV q) ≠ 0 := by
    intro hsum0
    have heq := eval_rename_rev_wronskian2_eq_sum_poleP hCQ.multiAffine hαx
    dsimp only at heq
    change _ = _ * ∑ q : Fin 4, hp (singV q) at heq
    rw [hsum0, mul_zero, eval_rename] at heq
    exact hW2Q_m heq
  -- the order-2 part of the discriminant
  set Dr := homogPartBT 2 (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) with hDrdef
  have hDr_ne : Dr ≠ 0 := by
    have := hDp_spec (midTriple x) hDp_m
    rwa [hr2] at this
  have hDr_le (v : Vertex 4) : Dr.degreeOf v ≤ (botTopDisc R).degreeOf v :=
    (degreeOf_homogPartBT_le _ v _).trans
      (IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.degreeOf_shiftPolyBT_le _ v _)
  have hDr_bot : Dr.degreeOf bot4V = 0 :=
    Nat.eq_zero_of_le_zero ((hDr_le _).trans_eq (botTopDisc_deg_bot_top hMAR).1)
  have hDr_top : Dr.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((hDr_le _).trans_eq (botTopDisc_deg_bot_top hMAR).2)
  have hDr_layer (j : Fin 3) :
      ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = j.val + 1), pderiv v Dr = 0 := by
    have := homogPartBT_globalMinOrder_layer_deriv_zero hCR hαR hΔR j (midTriple x)
    rwa [hr2] at this
  set b := layB (x 0) (x 1) (x 2) (x 3) with hbdef
  have htau (η : Vertex 5 → K) (i : Fin 5) : tauUp R b η i = loJ g0 g3 i η :=
    tauUp_eq_loJ_cell03A0 h hT hr ha hαx hAx η i
  set U := oneStepProfY R x 0 with hUdef
  have hA0 : eval U (pderiv top4V R) = 0 := by
    rw [hUdef, eval_pderiv_top4V_oneStepProfY hMAR]
    have h1 := eval_clearedA1 R x hαx
    rw [h.hA1R, map_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ hαx)
  have hB0 (c : K) : eval U (topAt c R) = 0 := by
    have h1 := eval_clearedB1 R x hαx
    rw [h.hB1R, map_zero] at h1
    have hBs := (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ hαx)
    unfold topAt
    rw [map_add, map_mul, eval_C, hA0, mul_zero, add_zero, eval_killVarBT, hUdef,
      oneStepProfY_update_top, eval_oneStepProfY_eq hMAR, hBs, mul_zero, add_zero]
  refine not_topShiftRatio_of_allDegCandidate hCR U fun c k a hk ha' ↦ ?_
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    exact hk.1 (hk0 ▸ homogPart_zero_shift_eq_zero _ U (hB0 c))
  have ha1 : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    exact ha'.1 (ha0 ▸ homogPart_zero_shift_eq_zero _ U hA0)
  have hH_MA (v : Vertex 4) : (homogPartBT k (shiftPolyBT U (topAt c R))).degreeOf v ≤ 1 :=
    (degreeOf_homogPartBT_le k v _).trans (degreeOf_shiftPolyBT_le_aw3 U (isMultiAffine_topAt hMAR c v))
  have hH_top : (homogPartBT k (shiftPolyBT U (topAt c R))).degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le k top4V _).trans_eq
      (degreeOf_shiftPolyBT_eq_zero U (degreeOf_topAt_top4V hMAR c)))
  have hL_MA (v : Vertex 4) : (homogPartBT a (shiftPolyBT U (pderiv top4V R))).degreeOf v ≤ 1 :=
    (degreeOf_homogPartBT_le a v _).trans
      (degreeOf_shiftPolyBT_le_aw3 U ((pderiv_degreeOf_le_bt top4V v R).trans (hMAR v)))
  have hL_top : (homogPartBT a (shiftPolyBT U (pderiv top4V R))).degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le a top4V _).trans_eq
      (degreeOf_shiftPolyBT_eq_zero U (degreeOf_pderiv_self_eq_zero_bt (hMAR top4V))))
  refine hAlg g0 g3 α hp Dr _ _ k a hg0 hg3 hsum03 hE hαx hp_w3 hp_top hp_sum
    (homogPartBT_isHomogeneous 2 _) hDr_ne hDr_bot hDr_top hDr_layer
    (pureW1_homogPartBT_eq_zero_of_doublePoleVanishData h (midTriple x) 2)
    (pureW3_homogPartBT_eq_zero_of_doublePoleVanishData h (midTriple x) 2)
    (homogPartBT_isHomogeneous k _) (homogPartBT_isHomogeneous a _) hk.1 ha'.1 hk1 ha1
    hH_MA hL_MA hH_top hL_top (fun i j η ↦ ?_) (fun i j η t hgood ↦ ?_)
  · have hLO := dpvCell03A0_lo h hT hr ha hαx hAx c k a hk.2 ha'.2 η i j
    dsimp only at hLO
    exact hLO
  · have hid := hpair c k a hk.2 ha'.2 i j η t hgood
    dsimp only at hid
    have hvt (m' : Fin 5) : (fun v ↦ tauUp R b η m' v +
        if Cube.weight v = 3 then
          -(eval (lowEta η (missCoord (Fin.insertNth m' true v))) Dr /
            (α * (α * t + poleCForm R (xShift0 R x 0) (missCoord (Fin.insertNth m' true v)) η)))
        else 0) = cell03R2Vt g0 g3 α hp Dr η t m' := by
      funext v
      rw [htau]
      rfl
    rw [hvt i, hvt j] at hid
    exact hid

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
