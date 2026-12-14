/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03ResE12
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03RegSer
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03RegCascade

/-!
# Sing cell `{0,3}`: Theorem R at a degenerate upper layered point (`World2S2ZSing03RegMain`)

The bridge from the abstract regularity cascade (`World2S2ZSing03RegCascade`) to the Sing data
(`docs/conjectures/o1-sing03-close.md`, section 14.2).

* `regPsi U`: the polynomial `P(U + ·)` in the `15` low variables (`Fin 15`, through `v4Low`);
  `isRelPrime_regPsi`, `degreeOf_regPsi_le`.
* `regF Q b U i`: the upper-face series of `World2S2ZSing03RegSer`, centred at `U`; their
  `ε`-coefficients are polynomials in the directions `η`, which is the hypothesis Theorem R needs.
  `regM Q b i` is the matrix of the first-order part `tauUp Q b · i`.
* `reg_closure_dual`: a subspace of `K¹⁵` closed under the faces gives an invariant set of
  covectors in the sense of `S03DualInv`.
* `sing_reg_setup`: for `SingData Q` at a nondegenerate point, the abstract data of Theorem R:
  coprime multiaffine `A`, `B` vanishing at the origin, the series and the cross identities.
* `sing_false_of_dualSpan_line` (**Theorem R for the Sing cell**, objective 14.6 (4)): two onto
  faces `0`, `4` with invariance closure of codimension at most one are impossible.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function IntegrableSystems.Cube Matrix
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T (upLimB offPath offQA offQB offLim offInd
  coeff_zero_offUpSer off_series_cross topAt)
open IntegrableSystems.BHCC.RegCascade (Ser linForm)

variable {K : Type*} [Field K]

/-! ### The fifteen low variables -/

private theorem v4Low_ne_top_reg : ∀ r : Fin 15, v4Low r ≠ top4V := by decide

/-- The variable of the low vertex `v`; `0` at the top vertex. -/
def regG15 (v : Vertex 4) : MvPolynomial (Fin 15) K := (v4LowIdx v).elim 0 X

theorem regG15_v4Low (r : Fin 15) : regG15 (K := K) (v4Low r) = X r := by
  simp [regG15, v4LowIdx_v4Low]

theorem regG15_top : regG15 (K := K) top4V = 0 := by
  simp [regG15, v4LowIdx_top4V]

theorem eval_regG15 (w : Fin 15 → K) (v : Vertex 4) : eval w (regG15 v) = embedV4 w v := by
  unfold regG15 embedV4
  cases v4LowIdx v <;> simp

/-- `P ↦ P(U + ·)` in the low variables. -/
def regPsi (U : Vertex 4 → K) : MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial (Fin 15) K :=
  aeval (fun v ↦ regG15 v + C (U v))

/-- The inverse substitution `X r ↦ X (v4Low r) - U (v4Low r)`. -/
def regIota (U : Vertex 4 → K) : MvPolynomial (Fin 15) K →ₐ[K] MvPolynomial (Vertex 4) K :=
  aeval (fun r ↦ X (v4Low r) - C (U (v4Low r)))

theorem eval_regPsi (U : Vertex 4 → K) (w : Fin 15 → K) (P : MvPolynomial (Vertex 4) K) :
    eval w (regPsi U P) = eval (embedV4 w + U) P := by
  rw [regPsi, RegCascade.eval_aeval_rc]
  have h : (fun v ↦ eval w (regG15 v + C (U v))) = embedV4 w + U := by
    funext v
    simp [eval_regG15]
  rw [h]

theorem eval_regIota (U : Vertex 4 → K) (w : Vertex 4 → K) (P : MvPolynomial (Fin 15) K) :
    eval w (regIota U P) = eval (restrictV4 w - restrictV4 U) P := by
  rw [regIota, RegCascade.eval_aeval_rc]
  have h : (fun r ↦ eval w (X (v4Low r) - C (U (v4Low r)))) = restrictV4 w - restrictV4 U := by
    funext r
    simp [restrictV4]
  rw [h]

theorem embedV4_restrict_sub_add (U w : Vertex 4 → K) :
    embedV4 (restrictV4 w - restrictV4 U) + U = update w top4V (U top4V) := by
  funext v
  by_cases hv : v = top4V
  · subst hv
    simp [embedV4_top]
  · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
    simp [embedV4_v4Low, restrictV4, update_of_ne hv]

theorem regIota_regPsi [Infinite K] (U : Vertex 4 → K) {P : MvPolynomial (Vertex 4) K}
    (hP : P.degreeOf top4V = 0) : regIota U (regPsi U P) = P :=
  MvPolynomial.funext fun w ↦ by
    rw [eval_regIota, eval_regPsi, embedV4_restrict_sub_add,
      eval_update_of_degreeOf_eq_zero_RT hP]

theorem regPsi_regIota (U : Vertex 4 → K) (P : MvPolynomial (Fin 15) K) :
    regPsi U (regIota U P) = P := by
  have h : (regPsi U).comp (regIota U) = AlgHom.id K _ := by
    refine MvPolynomial.algHom_ext fun r ↦ ?_
    simp [regPsi, regIota, regG15_v4Low]
  exact AlgHom.congr_fun h P

theorem isRelPrime_regPsi [Infinite K] (U : Vertex 4 → K) {A B : MvPolynomial (Vertex 4) K}
    (hA : A.degreeOf top4V = 0) (hB : B.degreeOf top4V = 0) (h : IsRelPrime A B) :
    IsRelPrime (regPsi U A) (regPsi U B) := by
  intro d hdA hdB
  have h1 : regIota U d ∣ A := by
    have := map_dvd (regIota U) hdA
    rwa [regIota_regPsi U hA] at this
  have h2 : regIota U d ∣ B := by
    have := map_dvd (regIota U) hdB
    rwa [regIota_regPsi U hB] at this
  have hu := (h h1 h2).map (regPsi U)
  rwa [regPsi_regIota] at hu

theorem rename_regPsi [Infinite K] (U : Vertex 4 → K) {P : MvPolynomial (Vertex 4) K}
    (hP : P.degreeOf top4V = 0) : rename v4Low (regPsi U P) = shiftPolyBT U P := by
  refine MvPolynomial.funext fun w ↦ ?_
  have h1 : embedV4 (w ∘ v4Low) + U = update (w + U) top4V (U top4V) := by
    funext v
    by_cases hv : v = top4V
    · subst hv
      simp [embedV4_top]
    · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
      simp [embedV4_v4Low, update_of_ne hv]
  have h2 : eval w (shiftPolyBT U P) = eval (w + U) P := by
    have h3 : shiftPolyBT U P = aeval (fun v ↦ (X v + C (U v) : MvPolynomial (Vertex 4) K)) P := by
      rw [shiftPolyBT, aeval_def, MvPolynomial.algebraMap_eq]
    rw [h3, RegCascade.eval_aeval_rc]
    have h4 : (fun v ↦ eval w (X v + C (U v))) = w + U := by
      funext v
      simp
    rw [h4]
  rw [eval_rename, eval_regPsi, h1, eval_update_of_degreeOf_eq_zero_RT hP, h2]

theorem degreeOf_regPsi_le [Infinite K] (U : Vertex 4 → K) {P : MvPolynomial (Vertex 4) K}
    (hP : P.degreeOf top4V = 0) (r : Fin 15) :
    (regPsi U P).degreeOf r ≤ P.degreeOf (v4Low r) := by
  rw [← degreeOf_rename_of_injective v4Low_injective r, rename_regPsi U hP]
  exact S2Z.degreeOf_shiftPolyBT_le U (v4Low r) P

/-- The slope and the constant term of an irreducible multiaffine polynomial are coprime. -/
theorem isRelPrime_pderiv_killVarBT {Q : MvPolynomial (Vertex 4) K} (hdeg : Q.degreeOf top4V ≤ 1)
    (hirr : Irreducible Q) (hA : pderiv top4V Q ≠ 0) :
    IsRelPrime (pderiv top4V Q) (killVarBT top4V Q) := by
  intro d hdA hdB
  have hQ := eq_killVarBT_add_X_mul_pderiv (v := top4V) hdeg
  have hdQ : d ∣ Q := by
    rw [hQ]
    exact dvd_add hdB (Dvd.dvd.mul_left hdA _)
  obtain ⟨e, he⟩ := hdQ
  rcases hirr.isUnit_or_isUnit he with hu | hu
  · exact hu
  · exfalso
    have hQd : Q ∣ d := by
      obtain ⟨e', he'⟩ := hu.exists_right_inv
      exact ⟨e', by rw [he, mul_assoc, he', mul_one]⟩
    obtain ⟨W, hW⟩ := hQd.trans hdA
    have hW0 : W ≠ 0 := fun h ↦ hA (by rw [hW, h, mul_zero])
    have h1 : (pderiv top4V Q).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt hdeg
    have h2 : (Q * W).degreeOf top4V = 0 := hW ▸ h1
    rw [degreeOf_mul_eq hirr.ne_zero hW0] at h2
    have h3 : top4V ∉ Q.vars := fun hmem ↦ mem_vars_iff_degreeOf_ne_zero.mp hmem (by omega)
    exact hA (pderiv_eq_zero_of_notMem_vars h3)

/-! ### The centred series and their first-order matrices -/

/-- The upper-face series of face `i`, centred at `U`, in the low variables. -/
def regF (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (U : Vertex 4 → K) (i : Fin 5)
    (r : Fin 15) : Ser (Vertex 5) K :=
  regUpSer Q b i (v4Low r) - PowerSeries.C (C (U (v4Low r)))

/-- The matrix of the first-order part `η ↦ tauUp Q b η i` in the low rows. -/
def regM (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (i : Fin 5) (r : Fin 15)
    (S : Vertex 5) : K :=
  tauUp Q b (Pi.single S 1) i (v4Low r)

theorem regUpSer_top (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (i : Fin 5) :
    regUpSer Q b i top4V = 0 := by
  have h5 : Cube.weight (Fin.insertNth i true top4V : Vertex 5) = 5 := by revert i; decide
  unfold regUpSer
  rw [dite_eq_right (by omega), ite_eq_right (by omega)]

theorem upLimB_top (b : InitialData 4 K) (z : Fin 5 → K) (i : Fin 5) :
    upLimB b z i top4V = 0 := by
  have h5 : Cube.weight (Fin.insertNth i true top4V : Vertex 5) = 5 := by revert i; decide
  unfold upLimB
  rw [dite_eq_right (by omega), ite_eq_right (by omega)]

theorem linForm_regM (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (i : Fin 5)
    (r : Fin 15) : linForm (regM Q b i r) = tauUpPoly Q b i (v4Low r) := by
  unfold RegCascade.linForm tauUpPoly regM
  exact Finset.sum_congr rfl fun S _ ↦ by congr

theorem act_regM (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (i : Fin 5)
    (η : Vertex 5 → K) : RegCascade.act (regM Q b i) η = restrictV4 (tauUp Q b η i) := by
  funext r
  have h := eval_tauUpPoly Q b η i (v4Low r)
  rw [← linForm_regM, RegCascade.eval_linForm] at h
  exact h

section Series

variable [Infinite K] {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K} {U : Vertex 4 → K}

theorem constantCoeff_regF (hreg : ∀ m, eval (lower4 b m) (pderiv top4V Q) ≠ 0)
    (hU : ∀ i, upLimB b (lowVal Q b) i = U) (i : Fin 5) (r : Fin 15) :
    PowerSeries.constantCoeff (regF Q b U i r) = 0 := by
  rw [regF, map_sub, constantCoeff_regUpSer Q b hreg, PowerSeries.constantCoeff_C, hU, sub_self]

theorem coeff_one_regF (hreg : ∀ m, eval (lower4 b m) (pderiv top4V Q) ≠ 0) (i : Fin 5)
    (r : Fin 15) : PowerSeries.coeff 1 (regF Q b U i r) = linForm (regM Q b i r) := by
  rw [regF, map_sub, coeff_one_regUpSer Q b hreg, PowerSeries.coeff_C, ite_eq_right one_ne_zero,
    sub_zero, linForm_regM]

theorem aeval_regF_regPsi (hU : ∀ i, upLimB b (lowVal Q b) i = U) (i : Fin 5) (P : MvPolynomial (Vertex 4) K) :
    aeval (regF Q b U i) (regPsi U P) = aeval (regUpSer Q b i) P := by
  have hf : (fun v ↦ aeval (regF Q b U i) (regG15 v + C (U v))) = regUpSer Q b i := by
    funext v
    by_cases hv : v = top4V
    · subst hv
      rw [regG15_top, zero_add, aeval_C, regUpSer_top, ← hU i, upLimB_top, map_zero]
    · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
      rw [regG15_v4Low, map_add, aeval_X, aeval_C, regF, PowerSeries.algebraMap_apply,
        MvPolynomial.algebraMap_eq, sub_add_cancel]
  have h : (aeval (regF Q b U i)).comp (regPsi U) = aeval (regUpSer Q b i) := by
    rw [regPsi, comp_aeval, hf]
  exact AlgHom.congr_fun h P

end Series

/-! ### Onto faces and the dual form of the closure -/

section Closure

variable {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K} {ν : Fin 15 → K}

theorem regM_embedV5
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    (x : Fin 26 → K) (i : Fin 5) :
    RegCascade.act (regM Q b i) (embedV5 x) = tauMat (fun _ ↦ ν) i *ᵥ x := by
  rw [act_regM, s03_tauUp_embedV5 hG, restrictV4_embedV4]

theorem regM_onto
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    {i : Fin 5} (h : S03Onto ν i) : Function.Surjective (RegCascade.act (regM Q b i)) := by
  intro w
  obtain ⟨η, hη⟩ := s03_surj_of_onto hG h (embedV4 w)
  refine ⟨η, ?_⟩
  rw [act_regM]
  funext r
  rw [restrictV4, hη _ (v4Low_ne_top_reg r), embedV4_v4Low]

/-- **The dual form of a closed subspace.** If `T ⊆ K¹⁵` is closed under `J_i J_j⁻¹` for targets
`i ∈ Dom` and sources `j ∈ Src`, the covectors vanishing on `T` form an invariant set, and `T` is
their common kernel. -/
theorem reg_closure_dual
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    (Dom Src : Finset (Fin 5)) (T : Submodule K (Fin 15 → K))
    (hT : ∀ i ∈ Dom, ∀ j ∈ Src, ∀ n : Vertex 5 → K,
      RegCascade.act (regM Q b j) n ∈ T → RegCascade.act (regM Q b i) n ∈ T) :
    ∃ W : Set (Fin 15 → K),
      (∀ i ∈ Dom, ∀ j ∈ Src, ∀ x : Fin 26 → K,
        (∀ U ∈ W, s03Pair U ν j x = 0) → ∀ U ∈ W, s03Pair U ν i x = 0) ∧
      ∀ e : Fin 15 → K, (∀ U ∈ W, ∑ r : Fin 15, U r * e r = 0) → e ∈ T := by
  classical
  let W : Set (Fin 15 → K) := {U | ∀ w ∈ T, ∑ r : Fin 15, U r * w r = 0}
  have hmem (y : Fin 15 → K) (hy : ∀ U ∈ W, ∑ r : Fin 15, U r * y r = 0) : y ∈ T := by
    by_contra hne
    obtain ⟨U, hU, hUy⟩ := s03_exists_covector hne
    exact hUy (hy U hU)
  refine ⟨W, fun i hi j hj x hx U hU ↦ ?_, hmem⟩
  have hj' : RegCascade.act (regM Q b j) (embedV5 x) ∈ T := by
    rw [regM_embedV5 hG]
    exact hmem _ fun U' hU' ↦ by rw [← s03Pair_eq_dot]; exact hx U' hU'
  have hi' := hT i hi j hj _ hj'
  rw [regM_embedV5 hG] at hi'
  rw [s03Pair_eq_dot]
  exact hU _ hi'

end Closure

/-! ### The Sing data at a nondegenerate point -/

section Sing

variable [CharZero K] [IsAlgClosed K]

theorem eval_layU_pderiv {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0) :
    eval (layU Q (x 0) (x 1) (x 2) (x 3)) (pderiv top4V Q) = 0 := by
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have h1 := eval_clearedA1 Q x hαx
  rw [h.hA1, map_zero] at h1
  have h0 : eval (shift4Val Q x) (allDegA Q) = 0 :=
    (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ hαx)
  have hsh : shift4Val Q x = ![x 1, x 2, x 3, x4Val Q ![x 0, x 1, x 2, x 3]] := by
    funext i; fin_cases i <;> simp [shift4Val, x4Val, midTriple]
  rw [hsh] at h0
  unfold layU
  rw [← eval_topA, (eval_diag_topA_topB_eq_allDeg hMA (x 1) (x 2) (x 3) _).1]
  exact h0

theorem eval_layU_killVarBT {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0) :
    eval (layU Q (x 0) (x 1) (x 2) (x 3)) (killVarBT top4V Q) = 0 := by
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have h1 := eval_clearedB1 Q x hαx
  rw [h.hB1, map_zero] at h1
  have h0 : eval (shift4Val Q x) (allDegB Q) = 0 :=
    (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero _ hαx)
  have hsh : shift4Val Q x = ![x 1, x 2, x 3, x4Val Q ![x 0, x 1, x 2, x 3]] := by
    funext i; fin_cases i <;> simp [shift4Val, x4Val, midTriple]
  rw [hsh] at h0
  unfold layU
  have hupd : update (topProfile (x 1) (x 2) (x 3) (fun _ ↦ x4Val Q ![x 0, x 1, x 2, x 3]) 0)
      top4V 0 = topProfile (x 1) (x 2) (x 3) (fun _ ↦ x4Val Q ![x 0, x 1, x 2, x 3]) 0 := by
    funext v
    by_cases hv : v = top4V
    · subst hv; simp [topProfile, show Cube.weight top4V = 4 by decide]
    · simp [hv]
  rw [eval_killVarBT, hupd, ← eval_topB,
    (eval_diag_topA_topB_eq_allDeg hMA (x 1) (x 2) (x 3) _).2]
  exact h0

/-- **The abstract data of the regularity cascade at a nondegenerate Sing point.** -/
theorem sing_reg_setup {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hAx : eval x (allDegA Q) ≠ 0) :
    IsRelPrime (regPsi (layU Q (x 0) (x 1) (x 2) (x 3)) (pderiv top4V Q))
        (regPsi (layU Q (x 0) (x 1) (x 2) (x 3)) (killVarBT top4V Q)) ∧
      eval (0 : Fin 15 → K) (regPsi (layU Q (x 0) (x 1) (x 2) (x 3)) (pderiv top4V Q)) = 0 ∧
      eval (0 : Fin 15 → K) (regPsi (layU Q (x 0) (x 1) (x 2) (x 3)) (killVarBT top4V Q)) = 0 ∧
      (∀ r, (regPsi (layU Q (x 0) (x 1) (x 2) (x 3)) (pderiv top4V Q)).degreeOf r ≤ 1) ∧
      (∀ r, (regPsi (layU Q (x 0) (x 1) (x 2) (x 3)) (killVarBT top4V Q)).degreeOf r ≤ 1) ∧
      (∀ i r, PowerSeries.constantCoeff (regF Q (layB (x 0) (x 1) (x 2) (x 3))
        (layU Q (x 0) (x 1) (x 2) (x 3)) i r) = 0) ∧
      (∀ i r, PowerSeries.coeff 1 (regF Q (layB (x 0) (x 1) (x 2) (x 3))
        (layU Q (x 0) (x 1) (x 2) (x 3)) i r) =
          linForm (regM Q (layB (x 0) (x 1) (x 2) (x 3)) i r)) ∧
      ∀ i j : Fin 5,
        aeval (regF Q (layB (x 0) (x 1) (x 2) (x 3)) (layU Q (x 0) (x 1) (x 2) (x 3)) i)
            (regPsi (layU Q (x 0) (x 1) (x 2) (x 3)) (killVarBT top4V Q)) *
          aeval (regF Q (layB (x 0) (x 1) (x 2) (x 3)) (layU Q (x 0) (x 1) (x 2) (x 3)) j)
            (regPsi (layU Q (x 0) (x 1) (x 2) (x 3)) (pderiv top4V Q)) =
        aeval (regF Q (layB (x 0) (x 1) (x 2) (x 3)) (layU Q (x 0) (x 1) (x 2) (x 3)) j)
            (regPsi (layU Q (x 0) (x 1) (x 2) (x 3)) (killVarBT top4V Q)) *
          aeval (regF Q (layB (x 0) (x 1) (x 2) (x 3)) (layU Q (x 0) (x 1) (x 2) (x 3)) i)
            (regPsi (layU Q (x 0) (x 1) (x 2) (x 3)) (pderiv top4V Q)) := by
  classical
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hMA : IsMultiAffine Q := hCQ.multiAffine
  have hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0 := fun i l ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hCQ.consistent i l
  set b := layB (x 0) (x 1) (x 2) (x 3)
  set U := layU Q (x 0) (x 1) (x 2) (x 3)
  have hreg : ∀ m : Fin 5, eval (lower4 b m) (pderiv top4V Q) ≠ 0 := fun m ↦ by
    rw [(eval_layB_A_B hMA x m).1]
    exact hAx
  have hU : ∀ i : Fin 5, upLimB b (lowVal Q b) i = U := upLimB_layB_eq_layU hMA h.hΔ hαx hAx
  have hA_ne : pderiv top4V Q ≠ 0 := fun h0 ↦ hreg 0 (by rw [h0, map_zero])
  have hdA : (pderiv top4V Q).degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
  have hdB : (killVarBT top4V Q).degreeOf top4V = 0 := degreeOf_killVarBT_self top4V Q
  refine ⟨isRelPrime_regPsi U hdA hdB
    (isRelPrime_pderiv_killVarBT (hMA top4V) hCQ.irreducible hA_ne), ?_, ?_, fun r ↦ ?_,
    fun r ↦ ?_, constantCoeff_regF hreg hU, coeff_one_regF hreg, fun i j ↦ ?_⟩
  · rw [eval_regPsi, embedV4_zero, zero_add]
    exact eval_layU_pderiv h hαx
  · rw [eval_regPsi, embedV4_zero, zero_add]
    exact eval_layU_killVarBT h hαx
  · exact (degreeOf_regPsi_le U hdA r).trans
      ((pderiv_degreeOf_le_bt top4V (v4Low r) Q).trans (hMA _))
  · exact (degreeOf_regPsi_le U hdB r).trans
      ((GlobalO1Branch2.degreeOf_killVarBT_le top4V (v4Low r) Q).trans (hMA _))
  · rw [aeval_regF_regPsi hU, aeval_regF_regPsi hU, aeval_regF_regPsi hU, aeval_regF_regPsi hU]
    exact regUpSer_cross hMA hcross b hreg i j

/-- **Theorem R for the Sing cell** (objective 14.6 (4)). At a nondegenerate point of a Sing
polynomial whose first-order maps are `tauMat (fun _ ↦ ν)`, the faces `0` and `4` cannot both be
onto with an invariance closure of codimension at most one (`lam = 0`: full closure). -/
theorem sing_false_of_dualSpan_line {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0) {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) =
      tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    (h0 : S03Onto ν 0) (h4 : S03Onto ν 4) (lam : Fin 15 → K)
    (hspan : ∀ W : Set (Fin 15 → K), S03DualInv ({0, 4} : Finset (Fin 5)) ν W →
      ∀ U ∈ W, ∃ t : K, U = t • lam) : False := by
  classical
  obtain ⟨hcop, hA0, hB0, -, -, hF0, hF1, hcr⟩ := sing_reg_setup h hαx hAx
  have honto : ∀ i ∈ ((({0, 4} : Finset (Fin 5)) : Set (Fin 5))),
      Function.Surjective (RegCascade.act (regM Q (layB (x 0) (x 1) (x 2) (x 3)) i)) := by
    intro i hi
    have hi' : i = 0 ∨ i = 4 := by simpa using hi
    rcases hi' with rfl | rfl
    · exact regM_onto hG h0
    · exact regM_onto hG h4
  refine RegCascade.reg_false _ hF0 _ hF1 hcop hA0 hB0 _ (fun i _ j _ ↦ hcr i j) honto lam
    fun T hT e he ↦ ?_
  obtain ⟨W, hW1, hW2⟩ := reg_closure_dual hG {0, 4} {0, 4} T
    fun i hi j hj n hn ↦ hT i (Finset.mem_coe.mpr hi) j (Finset.mem_coe.mpr hj) n hn
  refine hW2 e fun U hU ↦ ?_
  obtain ⟨t, rfl⟩ := hspan W hW1 U hU
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, he, mul_zero]

end Sing

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
