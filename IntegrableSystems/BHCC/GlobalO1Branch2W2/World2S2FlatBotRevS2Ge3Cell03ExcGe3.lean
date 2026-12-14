/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell03Generic
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell03Inf

/-!
# The DPV cell `{0,3}`, `a = 0`, `r ≥ 3`: the class relations and the algebraic residual

The three cited inputs of `docs/conjectures/o1-dpv-cell03-inf04.md`, section 10, in Lean, and the
reduction of the cell at `r ≥ 3` to a statement of polynomial algebra.

* (i) `dpv_polePath_04_classSums_r_ge_3`: the class relations (R-cls) of section 9 for the faces
  `0` and `4`, for an arbitrary pair of leading forms `(H, L)` of `(B + c A, A)` at the degenerate
  upper point, every `r ≥ 3`: for every `η` and every pole value `c₀`,
  `∑_{m : β_m(η) = c₀} c_m(η) · D_r(z_m) = 0`, with `c_m = cell03CCoef H L (J_0 η) (J_4 η) m` the
  coefficient of the lower top `m` in the Wronskian of `(H, L)` (the vector `c` of the note, times
  `L(J_0 η) L(J_4 η)`). This is `polePath_partialFrac_raw_r_ge_3` for the pair `(0, 4)` with the
  partial-fraction residue extraction. No `W3SuppEq` hypothesis.
* (ii) `poleCoef_eq_zero_cell03_r_ge_3`: at `r ≥ 3` in the cell, the pole form `∇bb` vanishes at
  every non-bottom slot that contains the coordinate `0` or `3` (`Z ⊇ {0,3}`): it is supported on
  `X_{s1}, X_{s2}, X_{w12}`. Proof: Lemma T (`thetaDataOf_pi_eq_zeta_complementPoly`) and the
  support restriction `clearedGradX_eq_zero_of_w3SuppEq_03_r_ge_3`.
* (iii) the nonzero `W₁` sum of the pole form, from `wronskian2 Q ≠ 0`.
* `Cell03ExcGe3Alg K`: the residual statement of polynomial algebra (no DPV polynomial occurs):
  for exceptional `(g0, g3)`, a pole vector supported on `X_{s1}, X_{s2}, X_{w12}` with nonzero
  `W₁` sum, an admissible form `D` of degree `r ≥ 3` and multiaffine forms `H`, `L` with (LO) for
  all face pairs and the class relations for the faces `0`, `4`: `H = μ L`.
* `false_of_dpv_cell03A0_ge3_of_excAlg`: `Cell03ExcGe3Alg K` excludes the cell at `r ≥ 3` when
  `ρ` is exceptional (`cell03ExcPoly Q = 0`).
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

/-! ### 1. The class relations for an arbitrary pair, `r ≥ 3` -/

/-- The cleared Wronskian of `(H, L)` in the direction `lagW3 q`, at the face value `τi`, with the
other face at `τj`: `L(τj) ∂_q H(τi) - H(τj) ∂_q L(τi)`. -/
def lo04W (H L : MvPolynomial (Vertex 4) K) (τi τj : Vertex 4 → K) (q : Fin 4) : K :=
  eval τj L * eval τi (pderiv (lagW3 q) H) - eval τj H * eval τi (pderiv (lagW3 q) L)

/-- **The vector `c` of the note (section 9), cleared.** The coefficient of the pole of lower face
`m` in the pole-path identity of the faces `0` and `4`: lower face `m` is the slot `l_{m-1}` of
face `0` and the slot `l_m` of face `4`. -/
def cell03CCoef (H L : MvPolynomial (Vertex 4) K) (τ0 τ4 : Vertex 4 → K) : Fin 5 → K :=
  ![-lo04W H L τ4 τ0 0, lo04W H L τ0 τ4 0 - lo04W H L τ4 τ0 1,
    lo04W H L τ0 τ4 1 - lo04W H L τ4 τ0 2, lo04W H L τ0 τ4 2 - lo04W H L τ4 τ0 3,
    lo04W H L τ0 τ4 3]

/-- **(R-cls) for the faces `0` and `4`, every `r ≥ 3`, arbitrary leading forms.** For a DPV
polynomial `Q` with `r = globalMinOrderBT ≥ 3`, `R = complementPoly Q` and generic `x`: for every
top shift `c`, orders `k, a ≥ 1` below which `topAt c R` and `∂_top R` vanish at
`U = oneStepProfY R x 0`, with `H`, `L` the parts of degree `k`, `a`, every `η` and every pole
value `c₀`, the sum of `cell03CCoef H L (τ_0 η) (τ_4 η) m · D_r(z_m)` over the lower faces `m` with
pole `poleCForm m η = c₀` vanishes. -/
theorem dpv_polePath_04_classSums_r_ge_3 [IsAlgClosed K] [CharZero K] [DecidableEq K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hr3 : 3 ≤ globalMinOrderBT (dpvCandR h)) :
    ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      ∀ (c : K) (k a_ord : ℕ), 1 ≤ k → 1 ≤ a_ord →
      (∀ n < k, homogPartBT n (shiftPolyBT (oneStepProfY (complementPoly Q) x 0)
        (topAt c (complementPoly Q))) = 0) →
      (∀ n < a_ord, homogPartBT n (shiftPolyBT (oneStepProfY (complementPoly Q) x 0)
        (pderiv top4V (complementPoly Q))) = 0) →
      ∀ (η : Vertex 5 → K) (c₀ : K),
      ∑ m ∈ Finset.univ.filter
          (fun m ↦ poleCForm (complementPoly Q) (xShift0 (complementPoly Q) x 0) m η = c₀),
        cell03CCoef
            (homogPartBT k (shiftPolyBT (oneStepProfY (complementPoly Q) x 0)
              (topAt c (complementPoly Q))))
            (homogPartBT a_ord (shiftPolyBT (oneStepProfY (complementPoly Q) x 0)
              (pderiv top4V (complementPoly Q))))
            (tauUp (complementPoly Q) (layB (x 0) (x 1) (x 2) (x 3)) η 0)
            (tauUp (complementPoly Q) (layB (x 0) (x 1) (x 2) (x 3)) η 4) m *
          eval (lowEta η m) (homogPartBT (globalMinOrderBT (dpvCandR h))
            (shiftPolyBT (midProf (midTriple x)) (botTopDisc (complementPoly Q)))) = 0 := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  obtain ⟨hMAR, hcons, hΔR, hW0R, hA1R, hB1R, F, hF, hFx⟩ :=
    dpv_polePath_hyps_generic h (by omega : 2 ≤ globalMinOrderBT (dpvCandR h))
  refine ⟨F, hF, fun x hx c k a_ord hk1 ha1 hk_lt ha_lt η c₀ ↦ ?_⟩
  obtain ⟨hαx, hAx, hvanQ_pole, -, hinf_tau⟩ := hFx x hx
  obtain ⟨C_inf, hvan⟩ := polePath_partialFrac_raw_r_ge_3 hMAR hcons hΔR hαx hAx hW0R hA1R hB1R
    hvanQ_pole hr3
    (fun n hn ↦ homogPartBT_lt_globalMinOrderBT_eq_zero (dpvCandR h) hn (midTriple x))
    hk1 ha1 hk_lt ha_lt hinf_tau 0 4 η
  set R := complementPoly Q
  set H := homogPartBT k (shiftPolyBT (oneStepProfY R x 0) (topAt c R))
  set L := homogPartBT a_ord (shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R))
  set τ0 := tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η 0
  set τ4 := tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η 4
  set Dr := homogPartBT (globalMinOrderBT (dpvCandR h))
    (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))
  refine partialFrac_sum_res_eq_zero hαx (S := Finset.univ) (K_c := C_inf) (B := ∅)
    (res := fun m ↦ cell03CCoef H L τ0 τ4 m * eval (lowEta η m) Dr)
    (c_val := fun m ↦ poleCForm R (xShift0 R x 0) m η) (fun t _ hgood ↦ ?_) c₀
  have hv := hvan t (fun m ↦ hgood m (Finset.mem_univ m))
  have s00 : (0 : Fin 5).succAbove 0 = 1 := by decide
  have s01 : (0 : Fin 5).succAbove 1 = 2 := by decide
  have s02 : (0 : Fin 5).succAbove 2 = 3 := by decide
  have s03 : (0 : Fin 5).succAbove 3 = 4 := by decide
  have s40 : (4 : Fin 5).succAbove 0 = 0 := by decide
  have s41 : (4 : Fin 5).succAbove 1 = 1 := by decide
  have s42 : (4 : Fin 5).succAbove 2 = 2 := by decide
  have s43 : (4 : Fin 5).succAbove 3 = 3 := by decide
  simp only [Fin.sum_univ_four, s00, s01, s02, s03, s40, s41, s42, s43] at hv
  have p0 : cell03CCoef H L τ0 τ4 0 = -lo04W H L τ4 τ0 0 := rfl
  have p1 : cell03CCoef H L τ0 τ4 1 = lo04W H L τ0 τ4 0 - lo04W H L τ4 τ0 1 := rfl
  have p2 : cell03CCoef H L τ0 τ4 2 = lo04W H L τ0 τ4 1 - lo04W H L τ4 τ0 2 := rfl
  have p3 : cell03CCoef H L τ0 τ4 3 = lo04W H L τ0 τ4 2 - lo04W H L τ4 τ0 3 := rfl
  have p4 : cell03CCoef H L τ0 τ4 4 = lo04W H L τ0 τ4 3 := rfl
  simp only [Fin.sum_univ_five, p0, p1, p2, p3, p4, lo04W]
  linear_combination hv

/-! ### 2. The pole form at `r ≥ 3` in the cell -/

/-- **`Z ⊇ {0,3}` at `r ≥ 3` (cited input (ii)).** In the cell `{0,3}` at `r ≥ 3`, at `x` with
`α(x) ≠ 0` and `A_Q(x ∘ swapMid) ≠ 0`, the pole coefficient `∂_v ∂_top R` at the pole point
vanishes at every non-bottom slot `v` containing the coordinate `0` or the coordinate `3`. -/
theorem poleCoef_eq_zero_cell03_r_ge_3 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {0, 3})
    (hr3 : 3 ≤ globalMinOrderBT (dpvCandR h)) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0)
    (hAx' : eval (x ∘ swapMid) (allDegA Q) ≠ 0) {v : Vertex 4} (hvb : v ≠ bot4V)
    (hv : v 0 = true ∨ v 3 = true) :
    eval (poleZ (xShift0 (complementPoly Q) x 0))
      (pderiv v (pderiv top4V (complementPoly Q))) = 0 := by
  set R := complementPoly Q
  have h' : DoublePoleVanishData R := doublePoleVanishData_complementPoly h
  have hr2' : 2 ≤ globalMinOrderBT (dpvCandR h') := by
    rw [globalMinOrderBT_complementPoly (dpvCandR h) (dpvCandR h')]; omega
  have hMAQ : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hMAR : IsMultiAffine R := (dpvCandR h).multiAffine
  by_cases hvt : v = top4V
  · subst hvt
    rw [pderiv_pderiv_self_eq_zero_tb (hMAR top4V), map_zero]
  have hmid' : midTriple (x ∘ swapMid) = midTriple x ∘ Fin.rev := midTriple_comp_swapMid x
  have hαQx' : eval (midTriple (x ∘ swapMid)) (allDegAlpha Q) ≠ 0 := by
    rw [hmid', ← eval_rename, ← allDegAlpha_complementPoly]
    exact hαx
  have hαx' : eval (midTriple (x ∘ swapMid)) (allDegAlpha (complementPoly R)) ≠ 0 := by
    rw [complementPoly_involutive]; exact hαQx'
  have hAx'' : eval (x ∘ swapMid) (allDegA (complementPoly R)) ≠ 0 := by
    rw [complementPoly_involutive]; exact hAx'
  -- pass from `poleZ` to `poleW0`, i.e. to `π` of the Theta data
  have hdeg : (pderiv v (pderiv top4V R)).degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt v top4V _).trans_eq
      (degreeOf_pderiv_self_eq_zero_bt (hMAR top4V)))
  have hπ : eval (poleZ (xShift0 R x 0)) (pderiv v (pderiv top4V R)) = (thetaDataOf R x).π v :=
    eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hdeg fun w hw ↦
      poleZ_xShift0_eq_poleW0_of_ne R x hw
  rw [hπ, thetaDataOf_pi_eq_zeta_complementPoly hMAQ x (x ∘ swapMid) hmid' hvb]
  by_contra hne
  have hiff := thetaDataOf_zeta_ne_zero_iff h' hr2' hαx' hAx'' (vertexComplement v)
  rw [complementPoly_involutive] at hiff
  have hg := hiff.mp hne
  refine hg ?_
  rw [clearedGradX_eq_zero_of_w3SuppEq_03_r_ge_3 h hT hr3
    (fun hc ↦ hvt ((by decide : ∀ w : Vertex 4, vertexComplement w = bot4V → w = top4V) v hc))
    (fun hc ↦ hvb ((by decide : ∀ w : Vertex 4, vertexComplement w = top4V → w = bot4V) v hc))
    ((by decide : ∀ w : Vertex 4, w 0 = true ∨ w 3 = true →
      vertexComplement w 0 = false ∨ vertexComplement w 3 = false) v hv), map_zero]

/-! ### 3. The algebraic residual at `r ≥ 3` and the reduction -/

/-- **The residual of the cell `{0,3}`, `a = 0`, at `r ≥ 3` and exceptional `ρ`, as a statement of
polynomial algebra** (sections 9-10 of the note). Data: `g0, g3` with `g0 g3 (g0 + g3) ≠ 0` and
`g3 / g0` one of the nine exceptional roots of unity (`excForm g3 g0 = 0`); a pole vector `hp`
vanishing at every non-bottom slot that contains the coordinate `0` or `3`, with
`hp s1 + hp s2 ≠ 0`; a nonzero form `D` of degree `r ≥ 3`, free of the bottom and top variables, of
degree at most two in every variable, annihilated by the three layer sums of derivatives, with zero
pure-`W₁` and pure-`W₃` parts; nonzero multiaffine forms `H`, `L` of degrees `k, a ≥ 1`, free of
the top variable, with (LO) `H(J_i η) L(J_j η) = H(J_j η) L(J_i η)` for all faces (`J_i = loJ g0 g3 i`)
and the class relations for the faces `0`, `4`: for every `η`, pole value `c₀` and set `S` of lower
faces with `m ∈ S ↔ β_m(η) = c₀`, `∑_{m ∈ S} c_m(η) D(z_m) = 0`. Conclusion: `H = μ L`. -/
def Cell03ExcGe3Alg (K : Type*) [Field K] : Prop :=
  ∀ (g0 g3 : K) (hp : Vertex 4 → K) (r : ℕ) (D H L : MvPolynomial (Vertex 4) K) (k a : ℕ),
    g0 ≠ 0 → g3 ≠ 0 → g0 + g3 ≠ 0 → excForm g3 g0 = 0 →
    (∀ v : Vertex 4, v ≠ bot4V → v 0 = true ∨ v 3 = true → hp v = 0) →
    hp (singV 1) + hp (singV 2) ≠ 0 →
    3 ≤ r → D.IsHomogeneous r → D ≠ 0 → D.degreeOf bot4V = 0 → D.degreeOf top4V = 0 →
    (∀ v : Vertex 4, D.degreeOf v ≤ 2) →
    (∀ j : Fin 3, ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = j.val + 1),
      pderiv v D = 0) →
    layerRestrict 1 D = 0 → layerRestrict 3 D = 0 →
    H.IsHomogeneous k → L.IsHomogeneous a → H ≠ 0 → L ≠ 0 → 1 ≤ k → 1 ≤ a →
    (∀ v, H.degreeOf v ≤ 1) → (∀ v, L.degreeOf v ≤ 1) →
    H.degreeOf top4V = 0 → L.degreeOf top4V = 0 →
    (∀ (i j : Fin 5) (η : Vertex 5 → K), eval (loJ g0 g3 i η) H * eval (loJ g0 g3 j η) L =
      eval (loJ g0 g3 j η) H * eval (loJ g0 g3 i η) L) →
    (∀ (η : Vertex 5 → K) (c₀ : K) (S : Finset (Fin 5)), (∀ m, m ∈ S ↔ poleLin hp m η = c₀) →
      ∑ m ∈ S, cell03CCoef H L (loJ g0 g3 0 η) (loJ g0 g3 4 η) m * eval (lowEta η m) D = 0) →
    ∃ μ : K, H = C μ * L

set_option maxHeartbeats 800000 in
/-- **The cell at `r ≥ 3` and exceptional `ρ`, reduced to polynomial algebra.** If
`Cell03ExcGe3Alg K` holds, a DPV polynomial `Q` of the cell `{0,3}`, `a = 0`, with `r ≥ 3` and
`cell03ExcPoly Q = 0` does not exist. All inputs of sections 9-10 of the note are discharged:
(LO) for all pairs, the class relations for an arbitrary pair, the support of the pole form, the
nonzero `W₁` sum, and the admissibility of `D_r`. -/
theorem false_of_dpv_cell03A0_ge3_of_excAlg [IsAlgClosed K] [CharZero K]
    (hAlg : Cell03ExcGe3Alg K)
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {0, 3})
    (hr3 : 3 ≤ globalMinOrderBT (dpvCandR h))
    (ha : ∀ k : Fin 6, clearedGradX (complementPoly Q) (w2V k) = 0)
    (hexc : cell03ExcPoly Q = 0) : False := by
  classical
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hr : 2 ≤ globalMinOrderBT (dpvCandR h) := by omega
  set R := complementPoly Q with hRdef
  have hCQ := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hCR : AllDegCandidate R := dpvCandR h
  have hMAR : IsMultiAffine R := hCR.multiAffine
  have hαR : allDegAlpha R ≠ 0 := allDegAlpha_rev_ne_aw3 h.hα
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_aw3 h.hΔ
  have h' : DoublePoleVanishData R := doublePoleVanishData_complementPoly h
  obtain ⟨F₁, hF₁, hF₁x⟩ := dpv_cell03A0_lam1_impossible h hT hr ha
  obtain ⟨F₂, hF₂, hF₂x⟩ := dpv_polePath_04_classSums_r_ge_3 h hr3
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
  set g0 := offPoleGrad R (midTriple x) (lagW3 0) with hg0def
  set g3 := offPoleGrad R (midTriple x) (lagW3 3) with hg3def
  -- `ρ` is exceptional at `x`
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
  have hp_supp (v : Vertex 4) (hvb : v ≠ bot4V) (hv : v 0 = true ∨ v 3 = true) : hp v = 0 :=
    poleCoef_eq_zero_cell03_r_ge_3 h hT hr3 hαx hAx' hvb hv
  have hp12 : hp (singV 1) + hp (singV 2) ≠ 0 := by
    intro hsum0
    have heq := eval_rename_rev_wronskian2_eq_sum_poleP hCQ.multiAffine hαx
    dsimp only at heq
    rw [Fin.sum_univ_four] at heq
    have z0 : hp (singV 0) = 0 := hp_supp _ (by decide) (Or.inl (by decide))
    have z3 : hp (singV 3) = 0 := hp_supp _ (by decide) (Or.inr (by decide))
    have hzero : hp (singV 0) + hp (singV 1) + hp (singV 2) + hp (singV 3) = 0 := by
      rw [z0, z3]; linear_combination hsum0
    change _ = _ * (hp (singV 0) + hp (singV 1) + hp (singV 2) + hp (singV 3)) at heq
    rw [hzero, mul_zero, eval_rename] at heq
    exact hW2Q_m heq
  -- the order-`r` part of the discriminant
  set r := globalMinOrderBT hCR with hrdef
  set Dr := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) with hDrdef
  have hDr_ne : Dr ≠ 0 := hDp_spec (midTriple x) hDp_m
  have hDr_le (v : Vertex 4) : Dr.degreeOf v ≤ (botTopDisc R).degreeOf v :=
    (degreeOf_homogPartBT_le _ v _).trans
      (IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.degreeOf_shiftPolyBT_le _ v _)
  have hDr_bot : Dr.degreeOf bot4V = 0 :=
    Nat.eq_zero_of_le_zero ((hDr_le _).trans_eq (botTopDisc_deg_bot_top hMAR).1)
  have hDr_top : Dr.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((hDr_le _).trans_eq (botTopDisc_deg_bot_top hMAR).2)
  have hDr_two (v : Vertex 4) : Dr.degreeOf v ≤ 2 :=
    (hDr_le v).trans (degreeOf_botTopDisc_le_two hMAR v)
  -- the first-order maps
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
  refine hAlg g0 g3 hp r Dr _ _ k a hg0 hg3 hsum03 hE hp_supp hp12 hr3
    (homogPartBT_isHomogeneous r _) hDr_ne hDr_bot hDr_top hDr_two
    (fun j ↦ homogPartBT_globalMinOrder_layer_deriv_zero hCR hαR hΔR j (midTriple x))
    (pureW1_homogPartBT_eq_zero_of_doublePoleVanishData h (midTriple x) r)
    (pureW3_homogPartBT_eq_zero_of_doublePoleVanishData h (midTriple x) r)
    (homogPartBT_isHomogeneous k _) (homogPartBT_isHomogeneous a _) hk.1 ha'.1 hk1 ha1
    hH_MA hL_MA hH_top hL_top (fun i j η ↦ ?_) (fun η c₀ S hS ↦ ?_)
  · have hLO := dpvCell03A0_lo h hT hr ha hαx hAx c k a hk.2 ha'.2 η i j
    dsimp only at hLO
    exact hLO
  · have hcls := hF₂x x hx2 c k a hk1 ha1 hk.2 ha'.2 η c₀
    rw [htau, htau] at hcls
    have hSeq : S = Finset.univ.filter (fun m ↦ poleCForm R (xShift0 R x 0) m η = c₀) := by
      ext m
      rw [Finset.mem_filter, hS m]
      exact ⟨fun hm ↦ ⟨Finset.mem_univ _, hm⟩, fun hm ↦ hm.2⟩
    rw [hSeq]
    exact hcls

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
