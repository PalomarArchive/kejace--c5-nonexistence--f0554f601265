/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZUnitLinksGeo

/-!
# Concrete local chart and solved pair-01 lift

Source-only continuation. No Lean process has been run. The declarations in this file
are uncompiled proof drafts; the exact algebra and coordinate checks are separate.
The final consumers use these bodies without geometric availability hypotheses.
-/

@[expose] public section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.UnitLinks

open MvPolynomial IntegrableSystems.Cube
open Function hiding eval
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1LevelIdeal

variable {K : Type*} [Field K] [Infinite K]

/-- The private variable of the companion numbered `q`. -/
def chartPrivateSlot (face : Fin 5) (q : Fin 4) : Vertex 4 :=
  lagW3 (lagIndex (face.succAbove q) face)

theorem chartPrivateSlot_ne_top (face : Fin 5) (q : Fin 4) :
    chartPrivateSlot face q ≠ top4V := Quadric.lagW3_ne_top4V _

/-- Classify a source vertex in the full, unabridged chart. -/
def chartInputIndex (face : Fin 5) (M : InitialVertex 4) : ChartIndex :=
  chartIndex face ((v5InitIdx M.val).getD 0)

theorem chartInputIndex_initialColumn (face : Fin 5) (col : Fin 26) :
    chartInputIndex face (initialColumn col) = chartIndex face col := by
  simp [chartInputIndex, initialColumn, v5InitIdx_v5Init]

theorem initialColumn_chartInputIndex : ∀ face : Fin 5, ∀ M : InitialVertex 4,
    initialColumn (chartColumn face (chartInputIndex face M)) = M := by decide

/-- The lower profile's finite code, before assigning any ring values. -/
def chartLowerSlotCode (face : Fin 5) (q : Fin 4) (v : Vertex 4) : Option ChartIndex :=
  (v5InitIdx (Fin.insertNth (face.succAbove q) false v)).map (chartIndex face)

theorem chartLowerSlotCode_private : ∀ face : Fin 5, ∀ q : Fin 4,
    chartLowerSlotCode face q (chartPrivateSlot face q) = some (Sum.inr (Sum.inl q)) :=
  by decide

theorem chartLowerSlotCode_private_iff : ∀ face : Fin 5, ∀ q r : Fin 4,
    ∀ v : Vertex 4,
      chartLowerSlotCode face q v = some (Sum.inr (Sum.inl r)) ↔
        v = chartPrivateSlot face q ∧ r = q := by decide

theorem chartLowerSlotCode_top : ∀ face : Fin 5, ∀ q : Fin 4,
    chartLowerSlotCode face q top4V = none := by decide

/-- Interpret the retained coordinates and the four private coordinates separately. -/
def chartFillValue {R : Type*} (w : (Fin 15 ⊕ Fin 11) → R) (u : Fin 4 → R) :
    ChartIndex → R
  | Sum.inl r => w (Sum.inl ⟨r.val, by omega⟩)
  | Sum.inr (Sum.inl q) => u q
  | Sum.inr (Sum.inr r) => w (Sum.inr r)

/-- A genuine initial tuple, with every source coordinate retained or explicitly solved. -/
def chartFill {R : Type*} (face : Fin 5) (w : (Fin 15 ⊕ Fin 11) → R)
    (u : Fin 4 → R) : InitialVertex 4 → R :=
  fun M ↦ chartFillValue w u (chartInputIndex face M)

theorem lowerVec4_zero_code (m : Fin 5) (v : Vertex 4) :
    (lowerVec4 (0 : InitRing K) m v) =
      (v5InitIdx (Fin.insertNth m false v)).elim 0 (fun col ↦ X (initialColumn col)) := by
  unfold lowerVec4
  split_ifs with hv
  · obtain ⟨col, hc⟩ := v5Init_of_wt_lt4 _ hv
    simp only [← hc, v5InitIdx_v5Init, Option.elim_some]
    rfl
  · rw [v5InitIdx_of_wt_ge4 _ (by omega)]
    rfl

/-- The polynomial lower slope is its actual derivative coefficient. -/
theorem lowerA4_eq_aeval {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (m : Fin 5) :
    lowerA4 (polyFn Q) m = (aeval (R := K)) (lowerVec4 (0 : InitRing K) m) (pderiv top4V Q) := by
  refine MvPolynomial.funext fun b ↦ ?_
  rw [eval_lowerA4 (multiAffine4_polyFn hMA)]
  have hev : eval b ((aeval (R := K)) (lowerVec4 (0 : InitRing K) m) (pderiv top4V Q)) =
      eval (lower4 b m) (pderiv top4V Q) := by
    have hcomp : ∀ P : MvPolynomial (Vertex 4) K,
        eval b ((aeval (R := K)) (lowerVec4 (0 : InitRing K) m) P) =
          eval (fun v ↦ eval b (lowerVec4 (0 : InitRing K) m v)) P := by
      intro P
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i ih => simp only [map_mul, aeval_X, eval_X, ih]
    rw [hcomp]
    refine congrArg (fun f ↦ eval f (pderiv top4V Q)) (funext fun v ↦ ?_)
    simp only [lowerVec4, lower4, ext0]
    split_ifs <;> simp
  rw [hev]
  unfold slope4 polyFn
  have h1 := congrArg (eval (update (lower4 b m) top4V 1))
    (eq_killVarBT_add_X_mul_pderiv (hMA top4V))
  simp only [map_add, map_mul, eval_X, update_self, eval_killVarBT, update_idem,
    one_mul] at h1
  rw [h1, add_sub_cancel_left]
  exact eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) (degreeOf_pderiv_self_eq_zero_bt (hMA top4V))
    (fun w hw ↦ by simp [hw])

/-- The polynomial lower constant is the actual top-zero coefficient. -/
theorem lowerB4_eq_aeval {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (m : Fin 5) :
    lowerB4 (polyFn Q) m = (aeval (R := K)) (lowerVec4 (0 : InitRing K) m) (killVarBT top4V Q) := by
  rw [lowerB4, homog4_eq_eval₂ hMA]
  change eval₂ C (lowerVec4 (0 : InitRing K) m) Q = eval₂ C (lowerVec4 (0 : InitRing K) m) (killVarBT top4V Q)
  rw [eval₂_killVarBT]
  congr 1
  funext v
  by_cases hv : v = top4V
  · subst v
    simp [lowerVec4, weight_insertNth_false_top]
  · simp [hv]

section CoefficientEvaluation

variable {R : Type*} [CommRing R] [Algebra K R]

/-- An affine coefficient expansion, valid in any commutative coefficient algebra. -/
theorem eval₂_affine_update {σ : Type*} [DecidableEq σ]
    {P : MvPolynomial σ K} {v : σ} (hP : P.degreeOf v ≤ 1)
    (f : σ → R) (u : R) :
    eval₂ (algebraMap K R) (update f v u) P =
      eval₂ (algebraMap K R) (update f v 0) P +
        u * eval₂ (algebraMap K R) (update f v 0) (pderiv v P) := by
  have he := congrArg (eval₂ (algebraMap K R) (update f v u))
    (eq_killVarBT_add_X_mul_pderiv hP)
  simp only [eval₂_add, eval₂_mul, eval₂_X, update_self, eval₂_killVarBT,
    update_idem] at he
  rw [eval₂_eq_of_degreeOf_zero_bt (algebraMap K R)
    (degreeOf_pderiv_self_eq_zero_bt hP) (g := update f v 0)
    (fun w hw ↦ by simp [hw])] at he
  exact he

/-- Applying an algebra homomorphism to a polynomial substitution composes its values. -/
theorem algHom_eval₂_C {σ τ : Type*} (f : MvPolynomial σ K →ₐ[K] R)
    (b : τ → MvPolynomial σ K) (P : MvPolynomial τ K) :
    f (eval₂ C b P) = eval₂ (algebraMap K R) (fun v ↦ f (b v)) P := by
  have hc : f.toRingHom.comp C = algebraMap K R := by
    ext a
    exact f.commutes a
  change f.toRingHom (eval₂ C b P) = _
  rw [hom_eval₂, hc]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

theorem chartFill_lower_code (face : Fin 5) (q : Fin 4)
    (w : (Fin 15 ⊕ Fin 11) → R) (u : Fin 4 → R) (v : Vertex 4) :
    (aeval (R := K)) (chartFill face w u) (lowerVec4 (0 : InitRing K) (face.succAbove q) v) =
      (chartLowerSlotCode face q v).elim 0 (chartFillValue w u) := by
  rw [lowerVec4_zero_code]
  unfold chartLowerSlotCode
  cases h : v5InitIdx (Fin.insertNth (face.succAbove q) false v) with
  | none => simp
  | some col =>
    simp [chartFill, chartInputIndex_initialColumn]

theorem chartLowerBase_eval_code (Qface : Fin 5) (q : Fin 4)
    (w : (Fin 15 ⊕ Fin 11) → R) (v : Vertex 4) :
    eval₂ (algebraMap K R) w (chartLowerBase Qface q v) =
      (chartLowerSlotCode Qface q v).elim 0
        (fun i ↦ eval₂ (algebraMap K R) w (chartBaseValue i)) := by
  unfold chartLowerBase chartLowerSlotCode
  cases v5InitIdx (Fin.insertNth (Qface.succAbove q) false v) <;> simp

theorem chartLowerBase_private_zero (face : Fin 5) (q : Fin 4)
    (w : (Fin 15 ⊕ Fin 11) → R) :
    eval₂ (algebraMap K R) w (chartLowerBase face q (chartPrivateSlot face q)) = 0 := by
  rw [chartLowerBase_eval_code, chartLowerSlotCode_private]
  simp [chartBaseValue]

/-- The only private value occurring in a companion is its own, in the specified slot. -/
theorem chartFill_lower (face : Fin 5) (q : Fin 4)
    (w : (Fin 15 ⊕ Fin 11) → R) (u : Fin 4 → R) :
    (fun v ↦ (aeval (R := K)) (chartFill face w u) (lowerVec4 (0 : InitRing K) (face.succAbove q) v)) =
      update (fun v ↦ eval₂ (algebraMap K R) w (chartLowerBase face q v))
        (chartPrivateSlot face q) (u q) := by
  funext v
  rw [chartFill_lower_code]
  by_cases hv : v = chartPrivateSlot face q
  · subst v
    rw [chartLowerSlotCode_private]
    simp [chartFillValue]
  · rw [update_of_ne hv, chartLowerBase_eval_code]
    cases hc : chartLowerSlotCode face q v with
    | none => rfl
    | some i =>
      rcases i with r | (r | r)
      · simp [chartFillValue, chartBaseValue]
      · exact (hv ((chartLowerSlotCode_private_iff face q r v).mp hc).1).elim
      · simp [chartFillValue, chartBaseValue]

/-- Lower slopes, with their concrete multiaffine coefficient pencils. -/
theorem chartFill_lowerA {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (face : Fin 5) (q : Fin 4) (w : (Fin 15 ⊕ Fin 11) → R) (u : Fin 4 → R) :
    (aeval (R := K)) (chartFill face w u) (lowerA4 (polyFn Q) (face.succAbove q)) =
      eval₂ (algebraMap K R) w (chartC11 Q face q) * u q +
        eval₂ (algebraMap K R) w (chartC01 Q face q) := by
  rw [lowerA4_eq_aeval hMA]
  change (aeval (R := K)) (chartFill face w u) (eval₂ C _ _) = _
  rw [algHom_eval₂_C, chartFill_lower]
  have hp : (pderiv top4V Q).degreeOf (chartPrivateSlot face q) ≤ 1 :=
    (pderiv_degreeOf_le_bt top4V _ Q).trans (hMA _)
  rw [eval₂_affine_update hp]
  have hz : update (fun v ↦ eval₂ (algebraMap K R) w (chartLowerBase face q v))
      (chartPrivateSlot face q) 0 =
      fun v ↦ eval₂ (algebraMap K R) w (chartLowerBase face q v) := by
    exact update_eq_self_iff.mpr (chartLowerBase_private_zero face q w).symm
  rw [hz]
  simp only [chartC11, chartC01, chartPrivateSlot, ← eval₂_assoc]
  ring

/-- Lower constants, with the same private variable and the actual top-zero polynomial. -/
theorem chartFill_lowerB {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (face : Fin 5) (q : Fin 4) (w : (Fin 15 ⊕ Fin 11) → R) (u : Fin 4 → R) :
    (aeval (R := K)) (chartFill face w u) (lowerB4 (polyFn Q) (face.succAbove q)) =
      eval₂ (algebraMap K R) w (chartC10 Q face q) * u q +
        eval₂ (algebraMap K R) w (chartC00 Q face q) := by
  rw [lowerB4_eq_aeval hMA]
  change (aeval (R := K)) (chartFill face w u) (eval₂ C _ _) = _
  rw [algHom_eval₂_C, chartFill_lower]
  have hp : (killVarBT top4V Q).degreeOf (chartPrivateSlot face q) ≤ 1 :=
    (GlobalO1Branch2.degreeOf_killVarBT_le top4V _ Q).trans (hMA _)
  rw [eval₂_affine_update hp]
  have hz : update (fun v ↦ eval₂ (algebraMap K R) w (chartLowerBase face q v))
      (chartPrivateSlot face q) 0 =
      fun v ↦ eval₂ (algebraMap K R) w (chartLowerBase face q v) := by
    exact update_eq_self_iff.mpr (chartLowerBase_private_zero face q w).symm
  rw [hz]
  simp only [chartC10, chartC00, chartPrivateSlot, ← eval₂_assoc]
  ring

/-- The actual source determinant becomes the concrete retained-coordinate determinant. -/
theorem chartFill_privateDisc {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (face : Fin 5) (q : Fin 4) (w : (Fin 15 ⊕ Fin 11) → R) (u : Fin 4 → R) :
    (aeval (R := K)) (chartFill face w u) (initPrivateDisc Q face q) =
      eval₂ (algebraMap K R) w (chartSolveDet Q face q) := by
  unfold initPrivateDisc
  change (aeval (R := K)) (chartFill face w u) (eval₂ C _ _) = _
  rw [algHom_eval₂_C, chartFill_lower]
  change eval₂ (algebraMap K R) _ (privateDisc Q (chartPrivateSlot face q) top4V) = _
  rw [eval₂_eq_of_degreeOf_zero_bt (algebraMap K R)
    (privateDisc_degree_private hMA (chartPrivateSlot_ne_top face q))
    (fun v hv ↦ update_of_ne hv _ _)]
  rw [privateDisc_eq_free (hMA top4V) (chartPrivateSlot_ne_top face q)]
  simp only [eval₂_sub, eval₂_mul, chartSolveDet, chartC11, chartC10, chartC01,
    chartC00, chartPrivateSlot, ← eval₂_assoc]
  ring

end CoefficientEvaluation

/-- Evaluation of polynomial generators through a coefficient-algebra map. -/
theorem eval₂_algebraMap_X {σ R : Type*} [CommRing R] [Algebra K R]
    [Algebra (MvPolynomial σ K) R] [IsScalarTower K (MvPolynomial σ K) R]
    (P : MvPolynomial σ K) :
    eval₂ (algebraMap K R) (fun i ↦ algebraMap (MvPolynomial σ K) R (X i)) P =
      algebraMap (MvPolynomial σ K) R P := by
  have h : ((aeval (R := K)) (fun i ↦ algebraMap (MvPolynomial σ K) R (X i)) :
      MvPolynomial σ K →ₐ[K] R) = IsScalarTower.toAlgHom K (MvPolynomial σ K) R := by
    ext i
    simp [IsScalarTower.toAlgHom_apply]
  exact AlgHom.congr_fun h P

/-- The inverse substitution really is a filled tuple with its four specified pivots. -/
theorem chartLocalInverse_eq_fill (Q : MvPolynomial (Vertex 4) K) (face : Fin 5) :
    chartLocalInverse Q face =
      (aeval (R := K)) (chartFill face (fun r ↦ algebraMap (ChartRing K) (TargetChartLocal Q face) (X r))
        (fun q ↦ chartLocalInverseValue Q face (Sum.inr (Sum.inl q)))) := by
  ext M
  simp only [chartLocalInverse, aeval_X]
  change chartLocalInverseValue Q face (chartInputIndex face M) =
    chartFillValue _ _ (chartInputIndex face M)
  rcases chartInputIndex face M with r | (q | r) <;> rfl

/-- The actual lower slope under the concrete inverse substitution. -/
theorem chartLocalInverse_lowerA {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (face : Fin 5) (q : Fin 4) :
    chartLocalInverse Q face (lowerA4 (polyFn Q) (face.succAbove q)) =
      algebraMap _ _ (chartC11 Q face q) *
        chartLocalInverseValue Q face (Sum.inr (Sum.inl q)) +
          algebraMap _ _ (chartC01 Q face q) := by
  rw [chartLocalInverse_eq_fill, chartFill_lowerA hMA,
    eval₂_algebraMap_X, eval₂_algebraMap_X]

/-- The actual lower constant under the concrete inverse substitution. -/
theorem chartLocalInverse_lowerB {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (face : Fin 5) (q : Fin 4) :
    chartLocalInverse Q face (lowerB4 (polyFn Q) (face.succAbove q)) =
      algebraMap _ _ (chartC10 Q face q) *
        chartLocalInverseValue Q face (Sum.inr (Sum.inl q)) +
          algebraMap _ _ (chartC00 Q face q) := by
  rw [chartLocalInverse_eq_fill, chartFill_lowerB hMA,
    eval₂_algebraMap_X, eval₂_algebraMap_X]

/-- The actual source determinant maps to the corresponding target determinant. -/
theorem chartLocalInverse_privateDisc {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (face : Fin 5) (q : Fin 4) :
    chartLocalInverse Q face (initPrivateDisc Q face q) =
      algebraMap _ _ (chartSolveDet Q face q) := by
  rw [chartLocalInverse_eq_fill, chartFill_privateDisc hMA, eval₂_algebraMap_X]

/-- The inverse sends the full source denominator, with all eight factors, to a unit. -/
theorem chartLocalInverse_den_isUnit {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (face : Fin 5) :
    IsUnit (chartLocalInverse Q face (initChartDen Q face)) := by
  rw [initChartDen, map_mul, map_prod, map_prod]
  apply IsUnit.mul
  · apply IsUnit.prod_univ_iff.mpr
    intro q
    rw [chartLocalInverse_lowerA hMA]
    exact chartLocalInverse_private_slope_isUnit Q face q
  · apply IsUnit.prod_univ_iff.mpr
    intro q
    rw [chartLocalInverse_privateDisc hMA]
    exact target_det_isUnit Q face q

/-- The inverse homomorphism on the actual source localization, with no unit hypothesis. -/
def chartInverseRegular {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (face : Fin 5) : InitChartLocal Q face →+* TargetChartLocal Q face :=
  chartInverseLift Q face (chartLocalInverse_den_isUnit hMA face)

@[simp]
theorem chartInverseRegular_algebraMap {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (face : Fin 5) (P : InitRing K) :
    chartInverseRegular hMA face (algebraMap _ _ P) = chartLocalInverse Q face P :=
  by
    apply IsLocalization.Away.lift_eq
    exact chartLocalInverse_den_isUnit hMA face

/-- A retained source coordinate, independent of the four target lag coordinates. -/
def chartRetainedSourceValue (face : Fin 5) : (Fin 15 ⊕ Fin 11) → InitRing K
  | Sum.inl r =>
    if h : r.val < 11 then X (initialColumn (chartColumn face (Sum.inl ⟨r.val, h⟩)))
    else 0
  | Sum.inr r => X (initialColumn (chartColumn face (Sum.inr (Sum.inr r))))

/-- Replacing all four private coordinates by their original source values recovers the tuple. -/
theorem chartFill_source {R : Type*} [CommRing R] [Algebra K R]
    [Algebra (InitRing K) R] [IsScalarTower K (InitRing K) R] (face : Fin 5) :
    chartFill face (fun r ↦ algebraMap (InitRing K) R (chartRetainedSourceValue face r))
      (fun q ↦ algebraMap (InitRing K) R
        (X (initialColumn (chartColumn face (Sum.inr (Sum.inl q)))))) =
      fun M ↦ algebraMap (InitRing K) R (X M) := by
  funext M
  have hc := initialColumn_chartInputIndex face M
  unfold chartFill
  rcases hi : chartInputIndex face M with r | (q | r)
  · simpa [chartFillValue, chartRetainedSourceValue, hi] using
      congrArg (fun N ↦ algebraMap (InitRing K) R (X N)) hc
  · simpa [chartFillValue, hi] using
      congrArg (fun N ↦ algebraMap (InitRing K) R (X N)) hc
  · simpa [chartFillValue, chartRetainedSourceValue, hi] using
      congrArg (fun N ↦ algebraMap (InitRing K) R (X N)) hc

/-- Substituting arbitrary lag values does not alter any companion coefficient polynomial. -/
theorem chartC_retained {R : Type*} [CommRing R] [Algebra K R]
    (face : Fin 5) (q : Fin 4) (w z : (Fin 15 ⊕ Fin 11) → R)
    (hw : ∀ r : Fin 11, w (Sum.inl ⟨r.val, by omega⟩) =
      z (Sum.inl ⟨r.val, by omega⟩))
    (hz : ∀ r, w (Sum.inr r) = z (Sum.inr r)) (P : MvPolynomial (Vertex 4) K) :
    eval₂ (algebraMap K R) w (eval₂ C (chartLowerBase face q) P) =
      eval₂ (algebraMap K R) z (eval₂ C (chartLowerBase face q) P) := by
  rw [← eval₂_assoc, ← eval₂_assoc]
  congr 1
  funext v
  rw [chartLowerBase_eval_code, chartLowerBase_eval_code]
  cases chartLowerSlotCode face q v with
  | none => rfl
  | some i =>
    rcases i with r | (r | r)
    · simpa [chartBaseValue] using hw r
    · simp [chartBaseValue]
    · simpa [chartBaseValue] using hz r

/-- Filling with the forward retained values recovers every original source variable. -/
theorem chartFill_forward (Q : MvPolynomial (Vertex 4) K) (face : Fin 5) :
    chartFill face (chartLocalForwardValue Q face)
      (fun q ↦ algebraMap (InitRing K) (InitChartLocal Q face)
        (X (initialColumn (chartColumn face (Sum.inr (Sum.inl q)))))) =
      fun M ↦ algebraMap (InitRing K) (InitChartLocal Q face) (X M) := by
  funext M
  have hc := initialColumn_chartInputIndex face M
  unfold chartFill
  rcases hi : chartInputIndex face M with r | (q | r)
  · simpa [chartFillValue, chartLocalForwardValue, hi] using
      congrArg (fun N ↦ algebraMap (InitRing K) (InitChartLocal Q face) (X N)) hc
  · simpa [chartFillValue, hi] using
      congrArg (fun N ↦ algebraMap (InitRing K) (InitChartLocal Q face) (X N)) hc
  · simpa [chartFillValue, chartLocalForwardValue, hi] using
      congrArg (fun N ↦ algebraMap (InitRing K) (InitChartLocal Q face) (X N)) hc

/-- The source lower slope is the forward image of its retained coefficient pencil. -/
theorem chartLocalForward_lowerA {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (face : Fin 5) (q : Fin 4) :
    algebraMap (InitRing K) (InitChartLocal Q face) (lowerA4 (polyFn Q) (face.succAbove q)) =
      chartLocalForward Q face (chartC11 Q face q) *
        algebraMap (InitRing K) _ (X (initialColumn (chartColumn face (Sum.inr (Sum.inl q))))) +
          chartLocalForward Q face (chartC01 Q face q) := by
  have h := chartFill_lowerA hMA face q (chartLocalForwardValue Q face)
    (fun q ↦ algebraMap (InitRing K) (InitChartLocal Q face)
      (X (initialColumn (chartColumn face (Sum.inr (Sum.inl q))))))
  rw [chartFill_forward] at h
  change eval₂ (algebraMap K _) (fun M ↦ algebraMap (InitRing K) _ (X M)) _ = _ at h
  rw [eval₂_algebraMap_X] at h
  exact h

/-- The source lower constant is the corresponding second coefficient pencil. -/
theorem chartLocalForward_lowerB {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (face : Fin 5) (q : Fin 4) :
    algebraMap (InitRing K) (InitChartLocal Q face) (lowerB4 (polyFn Q) (face.succAbove q)) =
      chartLocalForward Q face (chartC10 Q face q) *
        algebraMap (InitRing K) _ (X (initialColumn (chartColumn face (Sum.inr (Sum.inl q))))) +
          chartLocalForward Q face (chartC00 Q face q) := by
  have h := chartFill_lowerB hMA face q (chartLocalForwardValue Q face)
    (fun q ↦ algebraMap (InitRing K) (InitChartLocal Q face)
      (X (initialColumn (chartColumn face (Sum.inr (Sum.inl q))))))
  rw [chartFill_forward] at h
  change eval₂ (algebraMap K _) (fun M ↦ algebraMap (InitRing K) _ (X M)) _ = _ at h
  rw [eval₂_algebraMap_X] at h
  exact h

/-- Forward transport identifies the actual source and target determinant polynomials. -/
theorem chartLocalForward_privateDisc {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (face : Fin 5) (q : Fin 4) :
    chartLocalForward Q face (chartSolveDet Q face q) =
      algebraMap _ _ (initPrivateDisc Q face q) := by
  have h := chartFill_privateDisc hMA face q (chartLocalForwardValue Q face)
    (fun q ↦ algebraMap (InitRing K) (InitChartLocal Q face)
      (X (initialColumn (chartColumn face (Sum.inr (Sum.inl q))))))
  rw [chartFill_forward] at h
  change eval₂ (algebraMap K _) (fun M ↦ algebraMap (InitRing K) _ (X M)) _ = _ at h
  rw [eval₂_algebraMap_X] at h
  exact h.symm

/-- The forward image of each target lag is the actual lower solve. -/
theorem chartLocalForward_lag (Q : MvPolynomial (Vertex 4) K) (face : Fin 5)
    (q : Fin 4) :
    chartLocalForward Q face (chartLag q) =
      -algebraMap _ _ (lowerB4 (polyFn Q) (face.succAbove q)) *
        regularInv (init_slope_isUnit Q face q) := by
  rw [chartLocalForward, chartLag, aeval_X]
  simp only [chartLocalForwardValue]
  have hnot : ¬ q.val + 11 < 11 := by omega
  simp only [Fin.val_mk, hnot, dite_false, Nat.add_sub_cancel, Fin.eta]

/-- The forward denominator identity holds in the source localization itself. -/
theorem chartLocalForward_den_mul {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (face : Fin 5) (q : Fin 4) :
    chartLocalForward Q face (chartSolveDen Q face q) *
      algebraMap _ _ (lowerA4 (polyFn Q) (face.succAbove q)) =
        algebraMap _ _ (initPrivateDisc Q face q) := by
  have hA := chartLocalForward_lowerA hMA face q
  have hB := chartLocalForward_lowerB hMA face q
  have hD := chartLocalForward_privateDisc hMA face q
  have hi := mul_regularInv (init_slope_isUnit Q face q)
  rw [chartSolveDen, map_add, map_mul, chartLocalForward_lag]
  simp only [chartSolveDet, map_sub, map_mul] at hD
  linear_combination
    -chartLocalForward Q face (chartC11 Q face q) *
      algebraMap (InitRing K) (InitChartLocal Q face)
        (lowerB4 (polyFn Q) (face.succAbove q)) * hi +
    chartLocalForward Q face (chartC10 Q face q) * hA -
    chartLocalForward Q face (chartC11 Q face q) * hB + hD

/-- Each actual source determinant is a unit in the specified source localization. -/
theorem init_det_isUnit (Q : MvPolynomial (Vertex 4) K) (face : Fin 5) (q : Fin 4) :
    IsUnit (algebraMap (InitRing K) (InitChartLocal Q face) (initPrivateDisc Q face q)) :=
  away_product_second_factor_isUnit
    (fun q ↦ lowerA4 (polyFn Q) (face.succAbove q)) (initPrivateDisc Q face) q

/-- The forward map sends the entire target denominator to a unit. -/
theorem chartLocalForward_den_isUnit {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (face : Fin 5) :
    IsUnit (chartLocalForward Q face (targetChartDen Q face)) := by
  rw [targetChartDen, map_mul, map_prod, map_prod]
  apply IsUnit.mul
  · apply IsUnit.prod_univ_iff.mpr
    intro q
    apply isUnit_of_mul_isUnit_left (y := algebraMap _ _
      (lowerA4 (polyFn Q) (face.succAbove q)))
    rw [chartLocalForward_den_mul hMA]
    exact init_det_isUnit Q face q
  · apply IsUnit.prod_univ_iff.mpr
    intro q
    rw [chartLocalForward_privateDisc hMA]
    exact init_det_isUnit Q face q

/-- The forward homomorphism on the actual target localization, without extra hypotheses. -/
def chartForwardRegular {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (face : Fin 5) : TargetChartLocal Q face →+* InitChartLocal Q face :=
  chartForwardLift Q face (chartLocalForward_den_isUnit hMA face)

@[simp]
theorem chartForwardRegular_algebraMap {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (face : Fin 5) (P : ChartRing K) :
    chartForwardRegular hMA face (algebraMap _ _ P) = chartLocalForward Q face P :=
  by
    apply IsLocalization.Away.lift_eq
    exact chartLocalForward_den_isUnit hMA face

theorem chartLocalForward_lower_equation (Q : MvPolynomial (Vertex 4) K)
    (face : Fin 5) (q : Fin 4) :
    algebraMap (InitRing K) (InitChartLocal Q face) (lowerA4 (polyFn Q) (face.succAbove q)) *
      chartLocalForward Q face (chartLag q) +
        algebraMap _ _ (lowerB4 (polyFn Q) (face.succAbove q)) = 0 := by
  rw [chartLocalForward_lag]
  linear_combination -algebraMap (InitRing K) (InitChartLocal Q face)
    (lowerB4 (polyFn Q) (face.succAbove q)) * mul_regularInv (init_slope_isUnit Q face q)

/-- The backward solve satisfies the actual companion lower equation. -/
theorem chartLocalInverse_lower_equation {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (face : Fin 5) (q : Fin 4) :
    chartLocalInverse Q face (lowerA4 (polyFn Q) (face.succAbove q)) *
      algebraMap (ChartRing K) _ (chartLag q) +
        chartLocalInverse Q face (lowerB4 (polyFn Q) (face.succAbove q)) = 0 := by
  rw [chartLocalInverse_lowerA hMA, chartLocalInverse_lowerB hMA,
    chartLocalInverseValue_private]
  exact (by
    convert regularPivot_equation
      (algebraMap (ChartRing K) (TargetChartLocal Q face) (chartC11 Q face q))
      (algebraMap _ _ (chartC10 Q face q)) (algebraMap _ _ (chartC01 Q face q))
      (algebraMap _ _ (chartC00 Q face q)) (algebraMap (ChartRing K) _ (chartLag q))
      (by simpa only [chartSolveDen, map_add, map_mul] using target_den_isUnit Q face q)
      using 1 <;> ring)

/-- Denominator transformation factor by factor in the target local ring. -/
theorem chartLocalInverse_den_mul {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (face : Fin 5) (q : Fin 4) :
    chartLocalInverse Q face (lowerA4 (polyFn Q) (face.succAbove q)) *
      algebraMap _ _ (chartSolveDen Q face q) = algebraMap _ _ (chartSolveDet Q face q) := by
  rw [chartLocalInverse_lowerA hMA, chartLocalInverseValue_private]
  simp only [chartSolveDen, chartSolveDet, map_add, map_mul, map_sub]
  exact regularPivot_slope _ _ _ _ _ _

/-- Multiplication form of `source_product(inverse) = prod(det)^2 / prod(backward_den)`.
It is meaningful even in a commutative ring with zero divisors. -/
theorem chartLocalInverse_product {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (face : Fin 5) :
    chartLocalInverse Q face (initChartDen Q face) *
      (∏ q : Fin 4, algebraMap (ChartRing K) (TargetChartLocal Q face) (chartSolveDen Q face q)) =
        (∏ q : Fin 4, algebraMap (ChartRing K) (TargetChartLocal Q face)
          (chartSolveDet Q face q)) ^ 2 := by
  have hp :
      (∏ q : Fin 4, chartLocalInverse Q face (lowerA4 (polyFn Q) (face.succAbove q))) *
        (∏ q : Fin 4, algebraMap (ChartRing K) (TargetChartLocal Q face) (chartSolveDen Q face q)) =
      ∏ q : Fin 4, algebraMap (ChartRing K) (TargetChartLocal Q face) (chartSolveDet Q face q) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro q _
    exact chartLocalInverse_den_mul hMA face q
  rw [initChartDen, map_mul, map_prod, map_prod]
  simp only [chartLocalInverse_privateDisc hMA]
  calc
    _ = ((∏ q : Fin 4, chartLocalInverse Q face (lowerA4 (polyFn Q) (face.succAbove q))) *
        ∏ q : Fin 4, algebraMap (ChartRing K) (TargetChartLocal Q face) (chartSolveDen Q face q)) *
        ∏ q : Fin 4, algebraMap (ChartRing K) (TargetChartLocal Q face) (chartSolveDet Q face q) := by ring
    _ = _ := by rw [hp]; ring

/-- The analogous multiplication identity for the complete forward denominator product. -/
theorem chartLocalForward_product {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (face : Fin 5) :
    chartLocalForward Q face (targetChartDen Q face) *
      (∏ q : Fin 4, algebraMap (InitRing K) (InitChartLocal Q face)
        (lowerA4 (polyFn Q) (face.succAbove q))) =
      (∏ q : Fin 4, algebraMap (InitRing K) (InitChartLocal Q face)
        (initPrivateDisc Q face q)) ^ 2 := by
  have hp : (∏ q : Fin 4, chartLocalForward Q face (chartSolveDen Q face q)) *
      (∏ q : Fin 4, algebraMap (InitRing K) (InitChartLocal Q face)
        (lowerA4 (polyFn Q) (face.succAbove q))) =
      ∏ q : Fin 4, algebraMap (InitRing K) (InitChartLocal Q face) (initPrivateDisc Q face q) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro q _
    exact chartLocalForward_den_mul hMA face q
  rw [targetChartDen, map_mul, map_prod, map_prod]
  simp only [chartLocalForward_privateDisc hMA]
  calc
    _ = ((∏ q : Fin 4, chartLocalForward Q face (chartSolveDen Q face q)) *
        ∏ q : Fin 4, algebraMap (InitRing K) (InitChartLocal Q face)
          (lowerA4 (polyFn Q) (face.succAbove q))) *
        ∏ q : Fin 4, algebraMap (InitRing K) (InitChartLocal Q face) (initPrivateDisc Q face q) := by ring
    _ = _ := by rw [hp]; ring

/-- The forward lift recovers each of the four actual private source values. -/
theorem chartForwardRegular_private {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (face : Fin 5) (q : Fin 4) :
    chartForwardRegular hMA face (chartLocalInverseValue Q face (Sum.inr (Sum.inl q))) =
      algebraMap (InitRing K) _ (X (initialColumn (chartColumn face (Sum.inr (Sum.inl q))))) := by
  have hinv := chartLocalInverse_lower_equation hMA face q
  rw [chartLocalInverse_lowerA hMA, chartLocalInverse_lowerB hMA] at hinv
  have he := congrArg (chartForwardRegular hMA face) hinv
  simp only [map_add, map_mul, map_zero, chartForwardRegular_algebraMap] at he
  have hs := chartLocalForward_lower_equation Q face q
  rw [chartLocalForward_lowerA hMA, chartLocalForward_lowerB hMA] at hs
  have hu := (target_den_isUnit Q face q).map (chartForwardRegular hMA face)
  simp only [chartForwardRegular_algebraMap, chartSolveDen, map_add, map_mul] at hu
  apply hu.mul_left_inj.mp
  linear_combination he - hs

/-- The two substitutions are inverse on every polynomial source generator. -/
theorem chartForward_inverse_polynomial {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (face : Fin 5) (P : InitRing K) :
    chartForwardRegular hMA face (chartLocalInverse Q face P) = algebraMap _ _ P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [show chartLocalInverse Q face (C a) = algebraMap K _ a from
      (chartLocalInverse Q face).commutes a]
    change chartForwardRegular hMA face (algebraMap K (TargetChartLocal Q face) a) = _
    rw [IsScalarTower.algebraMap_apply K (ChartRing K) (TargetChartLocal Q face),
      chartForwardRegular_algebraMap]
    simpa only [MvPolynomial.algebraMap_eq,
      IsScalarTower.algebraMap_apply K (InitRing K) (InitChartLocal Q face)] using
      (chartLocalForward Q face).commutes a
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p M hp =>
    have hM : chartForwardRegular hMA face (chartLocalInverse Q face (X M)) =
        algebraMap (InitRing K) (InitChartLocal Q face) (X M) := by
      have hc := initialColumn_chartInputIndex face M
      simp only [chartLocalInverse, aeval_X]
      change chartForwardRegular hMA face
        (chartLocalInverseValue Q face (chartInputIndex face M)) = _
      rcases hi : chartInputIndex face M with r | (q | r)
      · simpa [chartLocalInverseValue, chartLocalForward, chartLocalForwardValue, hi] using
          congrArg (fun N ↦ algebraMap (InitRing K) (InitChartLocal Q face) (X N)) hc
      · rw [chartForwardRegular_private hMA]
        simpa only [hi] using
          congrArg (fun N ↦ algebraMap (InitRing K) (InitChartLocal Q face) (X N)) hc
      · simpa [chartLocalInverseValue, chartLocalForward, chartLocalForwardValue, hi] using
          congrArg (fun N ↦ algebraMap (InitRing K) (InitChartLocal Q face) (X N)) hc
    simp only [map_mul, hp, hM]

/-- The inverse lift recovers a target lag using the actual lower equation and a unit slope. -/
theorem chartInverseRegular_lag {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (face : Fin 5) (q : Fin 4) :
    chartInverseRegular hMA face (chartLocalForward Q face (chartLag q)) =
      algebraMap (ChartRing K) _ (chartLag q) := by
  have he := congrArg (chartInverseRegular hMA face) (chartLocalForward_lower_equation Q face q)
  simp only [map_add, map_mul, map_zero, chartInverseRegular_algebraMap] at he
  have hs := chartLocalInverse_lower_equation hMA face q
  have hu := (init_slope_isUnit Q face q).map (chartInverseRegular hMA face)
  simp only [chartInverseRegular_algebraMap] at hu
  apply hu.mul_left_inj.mp
  linear_combination he - hs

/-- The two substitutions are inverse on all target and fibre polynomial generators. -/
theorem chartInverse_forward_polynomial {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (face : Fin 5) (P : ChartRing K) :
    chartInverseRegular hMA face (chartLocalForward Q face P) = algebraMap _ _ P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [show chartLocalForward Q face (C a) = algebraMap K _ a from
      (chartLocalForward Q face).commutes a]
    change chartInverseRegular hMA face (algebraMap K (InitChartLocal Q face) a) = _
    rw [IsScalarTower.algebraMap_apply K (InitRing K) (InitChartLocal Q face),
      chartInverseRegular_algebraMap]
    simpa only [MvPolynomial.algebraMap_eq,
      IsScalarTower.algebraMap_apply K (ChartRing K) (TargetChartLocal Q face)] using
      (chartLocalInverse Q face).commutes a
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    have hi : chartInverseRegular hMA face (chartLocalForward Q face (X i)) =
        algebraMap (ChartRing K) (TargetChartLocal Q face) (X i) := by
      rcases i with r | r
      · by_cases hr : r.val < 11
        · simp [chartLocalForward, chartLocalForwardValue, hr, chartLocalInverse,
            initialColumn, v5InitIdx_v5Init, chartIndex_column, chartLocalInverseValue]
        · let q : Fin 4 := ⟨r.val - 11, by omega⟩
          have hrq : r = ⟨q.val + 11, by omega⟩ := Fin.ext (by dsimp [q]; omega)
          rw [hrq]
          exact chartInverseRegular_lag hMA face q
      · simp [chartLocalForward, chartLocalForwardValue, chartLocalInverse,
          initialColumn, v5InitIdx_v5Init, chartIndex_column, chartLocalInverseValue]
    simp only [map_mul, hp, hi]

/-- The concrete anchor chart is an equivalence of the two specified localizations. -/
def chartRegularEquiv {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (face : Fin 5) : TargetChartLocal Q face ≃+* InitChartLocal Q face := by
  have hsource : (chartForwardRegular hMA face).comp (chartInverseRegular hMA face) =
      RingHom.id (InitChartLocal Q face) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (initChartDen Q face))
    apply RingHom.ext
    intro P
    simpa only [RingHom.comp_apply, RingHom.id_apply, chartInverseRegular_algebraMap] using
      chartForward_inverse_polynomial hMA face P
  have htarget : (chartInverseRegular hMA face).comp (chartForwardRegular hMA face) =
      RingHom.id (TargetChartLocal Q face) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (targetChartDen Q face))
    apply RingHom.ext
    intro P
    simpa only [RingHom.comp_apply, RingHom.id_apply, chartForwardRegular_algebraMap] using
      chartInverse_forward_polynomial hMA face P
  exact {
    toFun := chartForwardRegular hMA face
    invFun := chartInverseRegular hMA face
    left_inv := fun P ↦ RingHom.congr_fun htarget P
    right_inv := fun P ↦ RingHom.congr_fun hsource P
    map_mul' := (chartForwardRegular hMA face).map_mul
    map_add' := (chartForwardRegular hMA face).map_add }

section UpperClearing

variable {R : Type*} [CommRing R] [Algebra K R]

theorem algHom_homog4 (φ : InitRing K →ₐ[K] R) (Q : (Vertex 4 → K) → K)
    (n d : Vertex 4 → InitRing K) :
    φ (homog4 Q n d) = homog4 Q (fun v ↦ φ (n v)) (fun v ↦ φ (d v)) := by
  have hC (a : K) : φ (C a) = algebraMap K R a := φ.commutes a
  simp only [homog4, map_sum, map_mul, map_prod, map_sub,
    MvPolynomial.algebraMap_eq, hC]

/-- Clearing for the actual Boolean homogenization in an arbitrary coefficient algebra. -/
theorem regular_upper_clearing {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (φ : InitRing K →ₐ[K] R) (face : Fin 5) (V : Vertex 4 → R) (hV : V top4V = 0)
    (hscale : ∀ v, φ (upperN4 (polyFn Q) 0 face v) =
      φ (upperD4 (polyFn Q) 1 face v) * V v) :
    φ (hatA Q face) =
        (∏ m ∈ Finset.univ.erase face, φ (lowerA4 (polyFn Q) m)) * (aeval (R := K)) V (pderiv top4V Q) ∧
      φ (hatB Q face) =
        (∏ m ∈ Finset.univ.erase face, φ (lowerA4 (polyFn Q) m)) *
          (aeval (R := K)) V (killVarBT top4V Q) := by
  let n : Vertex 4 → R := fun v ↦ φ (upperN4 (polyFn Q) 0 face v)
  let d : Vertex 4 → R := fun v ↦ φ (upperD4 (polyFn Q) 1 face v)
  have htop : ¬ weight (Fin.insertNth face true top4V : Vertex 5) < 4 ∧
      weight (Fin.insertNth face true top4V : Vertex 5) ≠ 4 := by
    rw [insertNth_true_top4, weight_top5]
    omega
  have hdtop : d top4V = 1 := by simp [d, upperD4, htop]
  have hn1 : (fun v ↦ φ (upperN4 (polyFn Q) 1 face v)) = update n top4V 1 := by
    funext v
    by_cases hv : v = top4V
    · subst v
      simp [n, upperN4, htop]
    · simp only [update_of_ne hv, n, upperN4]
      rcases AffineSource.upper_weight face ⟨v, hv⟩ with hw | hw <;>
        (dsimp only at hw; simp [hw])
  have hd0 : (fun v ↦ φ (upperD4 (polyFn Q) 0 face v)) = update d top4V 0 := by
    funext v
    by_cases hv : v = top4V
    · subst v
      simp [d, upperD4, htop]
    · simp only [update_of_ne hv, d, upperD4]
      rcases AffineSource.upper_weight face ⟨v, hv⟩ with hw | hw <;>
        (dsimp only at hw; simp [hw])
  have hdn : ∀ t : R, update n top4V t = fun v ↦ d v * update V top4V t v := by
    intro t
    funext v
    by_cases hv : v = top4V
    · subst v
      simp [hdtop]
    · simpa only [update_of_ne hv] using hscale v
  have hd1 : update d top4V 1 = d := update_eq_self_iff.mpr hdtop.symm
  have hn0 : update n top4V 0 = n := by
    apply update_eq_self_iff.mpr
    simp [n, hscale, hV]
  have hprod : (∏ v, d v) = ∏ m ∈ Finset.univ.erase face, φ (lowerA4 (polyFn Q) m) := by
    change (∏ v, φ (upperD4 (polyFn Q) 1 face v)) = _
    rw [← map_prod, upper_den_prod, map_prod]
  have hhom (t : R) : homog4 (polyFn Q) (update n top4V t) d =
      (∏ v, d v) * homog4 (polyFn Q) (update V top4V t) 1 := by
    rw [hdn]
    have hh := homog4_mul (polyFn Q) d (update V top4V t) 1
    simpa only [Pi.one_apply, mul_one] using hh
  constructor
  · rw [hatA, upperA4, algHom_homog4, hn1, hd0,
      homog4_update_top, hd1, one_mul, zero_sub, hhom 1, hhom 0]
    have hs := homog4_slope_eq_eval₂ hMA V
    change _ = (∏ m ∈ Finset.univ.erase face, φ (lowerA4 (polyFn Q) m)) *
      eval₂ (algebraMap K R) V (pderiv top4V Q)
    rw [← hs, ← hprod]
    ring
  · rw [hatB, upperB4, algHom_homog4]
    change homog4 (polyFn Q) n d = _
    rw [← hn0, hhom 0, hprod, homog4_eq_eval₂ hMA]
    change _ = (∏ m ∈ Finset.univ.erase face, φ (lowerA4 (polyFn Q) m)) *
      eval₂ (algebraMap K R) V (killVarBT top4V Q)
    rw [eval₂_killVarBT]

end UpperClearing

/-- The fifteen raw target coordinates embedded in the actual target localization. -/
def chartTargetProfile (Q : MvPolynomial (Vertex 4) K) (face : Fin 5) :
    Vertex 4 → TargetChartLocal Q face :=
  fun v ↦ (v4LowIdx v).elim 0 (fun r ↦ algebraMap (ChartRing K) _ (X (Sum.inl r)))

theorem chartTargetProfile_low (Q : MvPolynomial (Vertex 4) K) (face : Fin 5)
    (r : Fin 15) :
    chartTargetProfile Q face (v4Low r) = algebraMap (ChartRing K) _ (X (Sum.inl r)) := by
  simp [chartTargetProfile, v4LowIdx_v4Low]

theorem chartTargetProfile_top (Q : MvPolynomial (Vertex 4) K) (face : Fin 5) :
    chartTargetProfile Q face top4V = 0 := by simp [chartTargetProfile, v4LowIdx_top4V]

theorem chartUpper_direct_vertex : ∀ face : Fin 5, ∀ r : Fin 11,
    Fin.insertNth face true (v4Low ⟨r.val, by omega⟩) =
      v5Init (chartColumn face (Sum.inl r)) := by decide

theorem chartUpper_lag_weight : ∀ face : Fin 5, ∀ q : Fin 4,
    weight (Fin.insertNth face true (lagW3 q) : Vertex 5) = 4 := by decide

/-- All actual upper numerator/denominator pairs are scaled raw target coordinates. -/
theorem chartLocalInverse_upper_scaled {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (face : Fin 5) (v : Vertex 4) :
    chartLocalInverse Q face (upperN4 (polyFn Q) 0 face v) =
      chartLocalInverse Q face (upperD4 (polyFn Q) 1 face v) *
        chartTargetProfile Q face v := by
  by_cases hv : v = top4V
  · subst v
    have ht : ¬ weight (Fin.insertNth face true top4V : Vertex 5) < 4 ∧
        weight (Fin.insertNth face true top4V : Vertex 5) ≠ 4 := by
      rw [insertNth_true_top4, weight_top5]
      omega
    simp [upperN4, upperD4, ht, chartTargetProfile_top]
  · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
    rw [chartTargetProfile_low]
    by_cases hr : r.val < 11
    · let r' : Fin 11 := ⟨r.val, hr⟩
      have hcol := chartUpper_direct_vertex face r'
      have hw : weight (Fin.insertNth face true (v4Low r) : Vertex 5) < 4 := by
        rw [hcol]
        exact wt_v5Init_lt4 _
      simp only [upperN4, upperD4, hw, dite_true, map_one, one_mul]
      have hM : (⟨Fin.insertNth face true (v4Low r), hw⟩ : InitialVertex 4) =
          initialColumn (chartColumn face (Sum.inl r')) := Subtype.ext hcol
      rw [hM]
      simp [chartLocalInverse, initialColumn, v5InitIdx_v5Init, chartIndex_column,
        chartLocalInverseValue, r']
    · let q : Fin 4 := ⟨r.val - 11, by omega⟩
      have hrq : r = ⟨q.val + 11, by omega⟩ := Fin.ext (by dsimp [q]; omega)
      rw [hrq, v4Low_lagW3]
      have hw := chartUpper_lag_weight face q
      simp only [upperN4, upperD4, hw, show ¬ (4 : ℕ) < 4 by omega,
        dite_false, ite_false, ite_true, missCoord_insertNth_true_lagW3, map_neg]
      have he := chartLocalInverse_lower_equation hMA face q
      change -chartLocalInverse Q face (lowerB4 (polyFn Q) (face.succAbove q)) =
        chartLocalInverse Q face (lowerA4 (polyFn Q) (face.succAbove q)) *
          algebraMap (ChartRing K) _ (chartLag q)
      linear_combination -he

/-- The complete upper clearing identities in the target ring of regular functions. -/
theorem chartLocalInverse_upper_clearing {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (face : Fin 5) :
    chartLocalInverse Q face (hatA Q face) =
        (∏ m ∈ Finset.univ.erase face, chartLocalInverse Q face (lowerA4 (polyFn Q) m)) *
          (aeval (R := K)) (chartTargetProfile Q face) (pderiv top4V Q) ∧
      chartLocalInverse Q face (hatB Q face) =
        (∏ m ∈ Finset.univ.erase face, chartLocalInverse Q face (lowerA4 (polyFn Q) m)) *
          (aeval (R := K)) (chartTargetProfile Q face) (killVarBT top4V Q) :=
  regular_upper_clearing hMA (chartLocalInverse Q face) face (chartTargetProfile Q face)
    (chartTargetProfile_top Q face) (chartLocalInverse_upper_scaled hMA face)

/-- The common upper clearing factor is a unit in the actual target localization. -/
theorem chartLocalInverse_upper_scale_isUnit {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (face : Fin 5) :
    IsUnit (∏ m ∈ Finset.univ.erase face,
      chartLocalInverse Q face (lowerA4 (polyFn Q) m)) := by
  apply IsUnit.prod_iff.mpr
  intro m hm
  obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hm).1
  rw [chartLocalInverse_lowerA hMA]
  exact chartLocalInverse_private_slope_isUnit Q face q

/-- The actual forward point, with four lower solves and all eleven fibre values. -/
def chartForwardPoint (Q : MvPolynomial (Vertex 4) K) (face : Fin 5)
    (y : InitialData 4 K) : (Fin 15 ⊕ Fin 11) → K
  | Sum.inl r =>
    if h : r.val < 11 then y (initialColumn (chartColumn face (Sum.inl ⟨r.val, h⟩)))
    else
      let q : Fin 4 := ⟨r.val - 11, by omega⟩;
      -eval y (lowerB4 (polyFn Q) (face.succAbove q)) /
        eval y (lowerA4 (polyFn Q) (face.succAbove q))
  | Sum.inr r => y (initialColumn (chartColumn face (Sum.inr (Sum.inr r))))

/-- The layered target is a field-valued point, rather than a fraction-field evaluation. -/
def targetLayered (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :
    (Fin 15 ⊕ Fin 11) → K := chartForwardPoint Q 0 (baseInit x)

theorem initAtPoint_forwardValue (Q : MvPolynomial (Vertex 4) K) (face : Fin 5)
    (y : InitialData 4 K) (hy : eval y (initChartDen Q face) ≠ 0)
    (r : Fin 15 ⊕ Fin 11) :
    initAtPoint Q face y hy (chartLocalForwardValue Q face r) =
      chartForwardPoint Q face y r := by
  rcases r with r | r
  · by_cases hr : r.val < 11
    · simp only [chartLocalForwardValue, chartForwardPoint, hr, dite_true,
        initAtPoint_algebraMap, eval_X]
    · simp only [chartLocalForwardValue, chartForwardPoint, hr, dite_false]
      rw [map_mul, map_neg, initAtPoint_algebraMap, map_regularInv,
        initAtPoint_algebraMap]
      simp only [div_eq_mul_inv]
  · simp only [chartLocalForwardValue, chartForwardPoint, initAtPoint_algebraMap, eval_X]

theorem initAtPoint_forward (Q : MvPolynomial (Vertex 4) K) (face : Fin 5)
    (y : InitialData 4 K) (hy : eval y (initChartDen Q face) ≠ 0) (P : ChartRing K) :
    initAtPoint Q face y hy (chartLocalForward Q face P) =
      eval (chartForwardPoint Q face y) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [show chartLocalForward Q face (C a) = algebraMap K _ a from
      (chartLocalForward Q face).commutes a]
    simp only [eval_C]
    change initAtPoint Q face y hy (algebraMap K (InitChartLocal Q face) a) = a
    rw [IsScalarTower.algebraMap_apply K (InitRing K) (InitChartLocal Q face)]
    simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p r hp =>
    simp only [map_mul, chartLocalForward, aeval_X, initAtPoint_forwardValue, eval_X] at hp ⊢
    exact congrArg (fun t ↦ t * chartForwardPoint Q face y r) hp

/-- Source regularity puts its actual forward point on the specified target open set. -/
theorem eval_chartForwardPoint_den_ne_zero {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (face : Fin 5) (y : InitialData 4 K)
    (hy : eval y (initChartDen Q face) ≠ 0) :
    eval (chartForwardPoint Q face y) (targetChartDen Q face) ≠ 0 := by
  rw [← initAtPoint_forward Q face y hy]
  exact isUnit_iff_ne_zero.mp
    ((chartLocalForward_den_isUnit hMA face).map (initAtPoint Q face y hy))

/-- In particular the concrete layered target denominator is nonzero. -/
theorem eval_targetLayered_den_ne_zero {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg0 : normG Q x 0 ≠ 0) :
    eval (targetLayered Q x) (targetChartDen Q 0) ≠ 0 :=
  eval_chartForwardPoint_den_ne_zero hMA 0 (baseInit x)
    (eval_initChartDen_zero_ne_zero hMA hΔ hα hA hg0)

theorem eval_lowerA4_derivative {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (y : InitialData 4 K) (m : Fin 5) :
    eval y (lowerA4 (polyFn Q) m) = eval (lower4 y m) (pderiv top4V Q) := by
  rw [lowerA4_eq_aeval hMA, RegCascade.eval_aeval_rc]
  congr 2
  funext v
  unfold lowerVec4 lower4 ext0
  split_ifs <;> simp

/-- The actual backward denominator at the layered target is `-g0*A`, with one power of A. -/
theorem eval_targetLayered_solveDen {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg0 : normG Q x 0 ≠ 0) (q : Fin 4) :
    eval (targetLayered Q x) (chartSolveDen Q 0 q) =
      -normG Q x 0 * eval x (allDegA Q) := by
  have hy := eval_initChartDen_zero_ne_zero hMA hΔ hα hA hg0
  have he := congrArg (initAtPoint Q 0 (baseInit x) hy)
    (chartLocalForward_den_mul hMA 0 q)
  rw [map_mul, initAtPoint_forward, initAtPoint_algebraMap, initAtPoint_algebraMap,
    eval_lowerA4_derivative hMA, (eval_layB_A_B hMA x _).1, eval_initPrivateDisc] at he
  have hi : lagIndex ((0 : Fin 5).succAbove q) 0 = 0 := by fin_cases q <;> rfl
  rw [hi, eval_privateDisc_layered hMA hΔ hα hA] at he
  apply mul_right_cancel₀ hA
  change eval (chartForwardPoint Q 0 (baseInit x)) (chartSolveDen Q 0 q) * _ = _
  linear_combination he

theorem chartFill_forwardPoint (Q : MvPolynomial (Vertex 4) K) (face : Fin 5)
    (y : InitialData 4 K) :
    chartFill face (chartForwardPoint Q face y)
      (fun q ↦ y (initialColumn (chartColumn face (Sum.inr (Sum.inl q))))) = y := by
  funext M
  have hc := congrArg y (initialColumn_chartInputIndex face M)
  unfold chartFill
  rcases hi : chartInputIndex face M with r | (q | r)
  · simpa [chartFillValue, chartForwardPoint, hi] using hc
  · simpa [chartFillValue, hi] using hc
  · simpa [chartFillValue, chartForwardPoint, hi] using hc

theorem targetAtPoint_forwardPoint_private {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (face : Fin 5) (y : InitialData 4 K)
    (hy : eval y (initChartDen Q face) ≠ 0) (q : Fin 4) :
    targetAtPoint Q face (chartForwardPoint Q face y)
      (eval_chartForwardPoint_den_ne_zero hMA face y hy)
      (chartLocalInverseValue Q face (Sum.inr (Sum.inl q))) =
        y (initialColumn (chartColumn face (Sum.inr (Sum.inl q)))) := by
  let w := chartForwardPoint Q face y
  let u := y (initialColumn (chartColumn face (Sum.inr (Sum.inl q))))
  let a := eval w (chartC11 Q face q)
  let b := eval w (chartC10 Q face q)
  let c := eval w (chartC01 Q face q)
  let d := eval w (chartC00 Q face q)
  have hA := chartFill_lowerA hMA face q w
    (fun q ↦ y (initialColumn (chartColumn face (Sum.inr (Sum.inl q)))))
  have hB := chartFill_lowerB hMA face q w
    (fun q ↦ y (initialColumn (chartColumn face (Sum.inr (Sum.inl q)))))
  rw [chartFill_forwardPoint] at hA hB
  change eval y (lowerA4 (polyFn Q) (face.succAbove q)) = a * u + c at hA
  change eval y (lowerB4 (polyFn Q) (face.succAbove q)) = b * u + d at hB
  have hlow : eval y (lowerA4 (polyFn Q) (face.succAbove q)) ≠ 0 := by
    have hh := (init_slope_isUnit Q face q).map (initAtPoint Q face y hy)
    simpa only [initAtPoint_algebraMap] using isUnit_iff_ne_zero.mp hh
  have hden : eval w (chartSolveDen Q face q) ≠ 0 := by
    have hh := (target_den_isUnit Q face q).map
      (targetAtPoint Q face w (eval_chartForwardPoint_den_ne_zero hMA face y hy))
    simpa only [targetAtPoint_algebraMap] using isUnit_iff_ne_zero.mp hh
  have he : (a * u + c) * w (Sum.inl ⟨q.val + 11, by omega⟩) + b * u + d = 0 := by
    rw [add_assoc, ← hA, ← hB]
    have hz : w (Sum.inl ⟨q.val + 11, by omega⟩) =
        -eval y (lowerB4 (polyFn Q) (face.succAbove q)) /
          eval y (lowerA4 (polyFn Q) (face.succAbove q)) := by
      simp [w, chartForwardPoint]
    rw [hz]
    field_simp [hlow]
    ring
  rw [targetAtPoint_private]
  apply (div_eq_iff hden).mpr
  simp only [chartSolveDen, chartLag, map_add, map_mul, eval_X]
  change -(c * w (Sum.inl ⟨q.val + 11, by omega⟩) + d) =
    u * (a * w (Sum.inl ⟨q.val + 11, by omega⟩) + b)
  linear_combination -he

/-- Specializing the actual inverse substitution recovers the source evaluation. -/
theorem targetAtPoint_comp_inverse {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (face : Fin 5) (y : InitialData 4 K)
    (hy : eval y (initChartDen Q face) ≠ 0) :
    (targetAtPoint Q face (chartForwardPoint Q face y)
      (eval_chartForwardPoint_den_ne_zero hMA face y hy)).comp
        (chartLocalInverse Q face).toRingHom = eval y := by
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      chartLocalInverse, aeval_C, eval_C]
    change targetAtPoint Q face _ _ (algebraMap K (TargetChartLocal Q face) a) = a
    rw [IsScalarTower.algebraMap_apply K (ChartRing K) (TargetChartLocal Q face)]
    simp
  · intro M
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      chartLocalInverse, aeval_X, eval_X]
    have hc := congrArg y (initialColumn_chartInputIndex face M)
    change targetAtPoint Q face _ _
      (chartLocalInverseValue Q face (chartInputIndex face M)) = y M
    rcases hi : chartInputIndex face M with r | (q | r)
    · simpa [chartLocalInverseValue, chartForwardPoint, hi] using hc
    · rw [targetAtPoint_forwardPoint_private hMA face y hy]
      simpa only [hi] using hc
    · simpa [chartLocalInverseValue, chartForwardPoint, hi] using hc

/-- The specialization identity also holds on the full source localization. -/
theorem targetAtPoint_comp_inverseRegular {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (face : Fin 5) (y : InitialData 4 K)
    (hy : eval y (initChartDen Q face) ≠ 0) :
    (targetAtPoint Q face (chartForwardPoint Q face y)
      (eval_chartForwardPoint_den_ne_zero hMA face y hy)).comp
        (chartInverseRegular hMA face) = initAtPoint Q face y hy := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (initChartDen Q face))
  apply RingHom.ext
  intro P
  simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    chartInverseRegular_algebraMap,
    initAtPoint_algebraMap] using
      RingHom.congr_fun (targetAtPoint_comp_inverse hMA face y hy) P

/-- Raw, uncentered upper polynomials use precisely the chart's fifteen target variables. -/
theorem chartTargetProfile_aeval (Q : MvPolynomial (Vertex 4) K) (face : Fin 5)
    (P : MvPolynomial (Vertex 4) K) :
    (aeval (R := K)) (chartTargetProfile Q face) P =
      algebraMap (ChartRing K) (TargetChartLocal Q face)
        (rename Sum.inl (regPsi (0 : Vertex 4 → K) P)) := by
  have hh : ((aeval (R := K)) (chartTargetProfile Q face) :
      MvPolynomial (Vertex 4) K →ₐ[K] TargetChartLocal Q face) =
      (IsScalarTower.toAlgHom K (ChartRing K) (TargetChartLocal Q face)).comp
        ((rename Sum.inl).comp (regPsi (0 : Vertex 4 → K))) := by
    ext v
    simp only [AlgHom.comp_apply, aeval_X, regPsi]
    change chartTargetProfile Q face v =
      algebraMap (ChartRing K) (TargetChartLocal Q face) (rename Sum.inl (regG15 v + C ((0 : Vertex 4 → K) v)))
    simp only [Pi.zero_apply, map_zero, add_zero]
    unfold chartTargetProfile regG15
    cases v4LowIdx v <;> simp
  exact AlgHom.congr_fun hh P

/-- Forward upper clearing in the source localization; the scale is exactly the product
of the four actual companion lower slopes. -/
theorem chartLocalForward_upper_clearing {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (face : Fin 5) :
    algebraMap (InitRing K) (InitChartLocal Q face) (hatA Q face) =
        (∏ m ∈ Finset.univ.erase face, algebraMap _ _ (lowerA4 (polyFn Q) m)) *
          chartLocalForward Q face
            (rename Sum.inl (regPsi (0 : Vertex 4 → K) (pderiv top4V Q))) ∧
      algebraMap (InitRing K) (InitChartLocal Q face) (hatB Q face) =
        (∏ m ∈ Finset.univ.erase face, algebraMap _ _ (lowerA4 (polyFn Q) m)) *
          chartLocalForward Q face
            (rename Sum.inl (regPsi (0 : Vertex 4 → K) (killVarBT top4V Q))) := by
  obtain ⟨ha, hb⟩ := chartLocalInverse_upper_clearing hMA face
  rw [chartTargetProfile_aeval] at ha hb
  constructor
  · have he := congrArg (chartForwardRegular hMA face) ha
    simpa only [map_mul, map_prod, chartForward_inverse_polynomial,
      chartForwardRegular_algebraMap] using he
  · have he := congrArg (chartForwardRegular hMA face) hb
    simpa only [map_mul, map_prod, chartForward_inverse_polynomial,
      chartForwardRegular_algebraMap] using he

/-- A four-private chart regular at the layered source makes its common anchor factor
nonzero there. This argument uses the full retained target ring for coprimality. -/
theorem anchor_unit_zero {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hI : Irreducible Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg0 : normG Q x 0 ≠ 0) {N D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : hatA Q 0 = G 0 * D) (hfacB : hatB Q 0 = -G 0 * N) :
    eval (baseInit x) (G 0) ≠ 0 := by
  have hy := eval_initChartDen_zero_ne_zero hMA hΔ hα hA hg0
  have hw := eval_chartForwardPoint_den_ne_zero hMA 0 (baseInit x) hy
  have hden : targetChartDen Q 0 ≠ 0 := by
    intro hz
    exact hw (by rw [hz, map_zero])
  have hp : pderiv top4V Q ≠ 0 := by
    intro hz
    have he := (eval_layB_A_B hMA x (0 : Fin 5)).1
    rw [hz, map_zero] at he
    exact hA he.symm
  have hdA := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
  have hdB := degreeOf_killVarBT_self top4V Q
  let A := regPsi (0 : Vertex 4 → K) (pderiv top4V Q)
  let B := regPsi (0 : Vertex 4 → K) (killVarBT top4V Q)
  have hraw : A ≠ 0 := by
    intro hz
    have he := congrArg (regIota (0 : Vertex 4 → K)) hz
    rw [regIota_regPsi _ hdA, map_zero] at he
    exact hp he
  have hrename : (rename Sum.inl A : ChartRing K) ≠ 0 := by
    simpa only [map_zero] using (rename_injective Sum.inl Sum.inl_injective).ne hraw
  have hinj : Function.Injective (algebraMap (ChartRing K) (TargetChartLocal Q 0)) :=
    IsLocalization.injective (TargetChartLocal Q 0)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hden)
  have hlocal : algebraMap (ChartRing K) (TargetChartLocal Q 0) (rename Sum.inl A) ≠ 0 := by
    simpa only [map_zero] using hinj.ne hrename
  have hcop : IsRelPrime
      (algebraMap (ChartRing K) (TargetChartLocal Q 0) (rename Sum.inl A))
      (algebraMap (ChartRing K) (TargetChartLocal Q 0) (rename Sum.inl B)) :=
    isRelPrime_localize (Submonoid.powers (targetChartDen Q 0)) hlocal
      (isRelPrime_chart_target hraw
        (isRelPrime_regPsi (0 : Vertex 4 → K) hdA hdB
          (isRelPrime_pderiv_killVarBT (hMA top4V) hI hp)))
  obtain ⟨hcA, hcB⟩ := chartLocalInverse_upper_clearing hMA 0
  rw [chartTargetProfile_aeval] at hcA hcB
  have hv := unit_of_coprime_chart (chartLocalInverse Q 0).toRingHom
    (targetAtPoint Q 0 (chartForwardPoint Q 0 (baseInit x)) hw)
    hfacA hfacB hcA hcB (chartLocalInverse_upper_scale_isUnit hMA 0) hcop
  have he := RingHom.congr_fun (targetAtPoint_comp_inverse hMA 0 (baseInit x) hy) (G 0)
  change targetAtPoint Q 0 _ hw (chartLocalInverse Q 0 (G 0)) =
    eval (baseInit x) (G 0) at he
  exact he ▸ hv

/-! ## Pair 01: sixteen retained source values and three independent target lag values -/

/-- The sixteen source parameters remaining after the three private orbits are deleted. -/
abbrev L2RetainedRing (K : Type*) [Field K] := MvPolynomial (Fin 8 ⊕ Fin 8) K

/-- Eleven target coordinates and eight retained fibre coordinates form the solve chart. -/
abbrev L2SolveRing (K : Type*) [Field K] := MvPolynomial (Fin 11 ⊕ Fin 8) K

def l2FibreProject (r : Fin 11) : Fin 8 :=
  ⟨(sigmaProject 0 ⟨r.val, by omega⟩).val, by fin_cases r <;> decide⟩

def l2PrivateIndex : Fin 4 → Fin 3 := ![0, 0, 1, 2]

def l2Companion : Fin 3 → Fin 4 := ![0, 2, 3]

theorem l2PrivateIndex_companion : ∀ j : Fin 3, l2PrivateIndex (l2Companion j) = j :=
  by decide

/-- The full Delta/Sigma substitution retains eight independent fibre coordinates. -/
def l2ChartValue : (Fin 15 ⊕ Fin 11) → L2SolveRing K
  | Sum.inl r => X (Sum.inl (sigmaProject 0 r))
  | Sum.inr r => X (Sum.inr (l2FibreProject r))

def l2ChartMap : ChartRing K →ₐ[K] L2SolveRing K := (aeval (R := K)) l2ChartValue

/-- Finite code for any source coordinate in the nineteen-orbit pair-01 chart. -/
def l2SourceCode (M : InitialVertex 4) : (Fin 11 ⊕ Fin 8) ⊕ Fin 3 :=
  match chartInputIndex 2 M with
  | Sum.inl r => Sum.inl (Sum.inl (sigmaProject 0 ⟨r.val, by omega⟩))
  | Sum.inr (Sum.inl q) => Sum.inr (l2PrivateIndex q)
  | Sum.inr (Sum.inr r) => Sum.inl (Sum.inr (l2FibreProject r))

/-- A source section; its last three target positions are unused source coordinates. -/
def l2SourceColumn : ((Fin 11 ⊕ Fin 8) ⊕ Fin 3) → Fin 26
  | Sum.inl (Sum.inl r) => (![3, 10, 13, 14, 25, 23, 22, 16, 0, 0, 0] : Fin 11 → Fin 26) r
  | Sum.inl (Sum.inr r) => (![0, 2, 4, 5, 15, 12, 11, 6] : Fin 8 → Fin 26) r
  | Sum.inr j => (![24, 18, 17] : Fin 3 → Fin 26) j

theorem l2SourceCode_delta : ∀ M : InitialVertex 4,
    l2SourceCode (deltaRep 0 M) = l2SourceCode M := by decide

theorem l2SourceColumn_code : ∀ M : InitialVertex 4,
    initialColumn (l2SourceColumn (l2SourceCode M)) = deltaRep 0 M := by decide

/-- The only three private values are shared by companions 0/1, 3, and 4. -/
def l2Fill {R : Type*} (w : (Fin 11 ⊕ Fin 8) → R) (u : Fin 3 → R) : InitialVertex 4 → R :=
  fun M ↦ (l2SourceCode M).elim w u

theorem l2Fill_chartFill {R : Type*} [CommRing R] [Algebra K R]
    (w : (Fin 11 ⊕ Fin 8) → R) (u : Fin 3 → R) :
    l2Fill w u = chartFill 2
      (fun r ↦ eval₂ (algebraMap K R) w (l2ChartValue r))
      (fun q ↦ u (l2PrivateIndex q)) := by
  funext M
  unfold l2Fill l2SourceCode chartFill
  rcases chartInputIndex 2 M with r | (q | r) <;>
    simp [chartFillValue, l2ChartValue]

theorem l2Fill_delta {R : Type*} (w : (Fin 11 ⊕ Fin 8) → R) (u : Fin 3 → R)
    (M : InitialVertex 4) : l2Fill w u (deltaRep 0 M) = l2Fill w u M := by
  simp only [l2Fill, l2SourceCode_delta]

/-- Retained lower-face codes discard the private value, rather than assigning it a parameter. -/
def l2BaseCode (q : Fin 4) (v : Vertex 4) : Option (Fin 11 ⊕ Fin 8) :=
  (chartLowerSlotCode 2 q v).bind fun i ↦
    match i with
    | Sum.inl r => some (Sum.inl (sigmaProject 0 ⟨r.val, by omega⟩))
    | Sum.inr (Sum.inl _) => none
    | Sum.inr (Sum.inr r) => some (Sum.inr (l2FibreProject r))

def l2BaseLower (q : Fin 4) (v : Vertex 4) : L2SolveRing K :=
  l2ChartMap (chartLowerBase 2 q v)

theorem l2BaseLower_eq_code (q : Fin 4) (v : Vertex 4) :
    l2BaseLower (K := K) q v = (l2BaseCode q v).elim 0 X := by
  change eval₂ (algebraMap K (L2SolveRing K)) l2ChartValue (chartLowerBase 2 q v) = _
  rw [chartLowerBase_eval_code]
  unfold l2BaseCode
  cases chartLowerSlotCode 2 q v with
  | none => rfl
  | some i => rcases i with r | (q | r) <;> simp [chartBaseValue, l2ChartValue]

theorem l2BaseCode_target_lt_eight : ∀ q : Fin 4, ∀ v : Vertex 4, ∀ j : Fin 11,
    l2BaseCode q v = some (Sum.inl j) → j.val < 8 := by decide

theorem l2BaseCode_generic_none : ∀ v : Vertex 4,
    l2BaseCode 0 v = none ↔ v = chartPrivateSlot 2 0 ∨ v = top4V := by decide

theorem l2BaseCode_generic_injective : ∀ v w : Vertex 4, ∀ i : Fin 11 ⊕ Fin 8,
    l2BaseCode 0 v = some i → l2BaseCode 0 w = some i → v = w := by decide

theorem l2BaseCode_mirror : ∀ v : Vertex 4, l2BaseCode 1 v = l2BaseCode 0 v := by decide

def l2Coefficient (P : MvPolynomial (Vertex 4) K) (q : Fin 4) : L2SolveRing K :=
  (aeval (R := K)) (l2BaseLower q) P

theorem l2ChartMap_coefficient (P : MvPolynomial (Vertex 4) K) (q : Fin 4) :
    l2ChartMap (eval₂ C (chartLowerBase 2 q) P) = l2Coefficient P q :=
  algHom_eval₂_C l2ChartMap _ P

def l2Det (Q : MvPolynomial (Vertex 4) K) (q : Fin 4) : L2SolveRing K :=
  l2ChartMap (chartSolveDet Q 2 q)

def l2Den (Q : MvPolynomial (Vertex 4) K) (q : Fin 4) : L2SolveRing K :=
  l2ChartMap (chartSolveDen Q 2 q)

theorem l2Det_eq_coefficient {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (q : Fin 4) :
    l2Det Q q = l2Coefficient (privateDisc Q (chartPrivateSlot 2 q) top4V) q := by
  rw [privateDisc_eq_free (hMA top4V) (chartPrivateSlot_ne_top 2 q)]
  simp only [l2Det, chartSolveDet, map_sub, map_mul, chartC11, chartC10, chartC01,
    chartC00, l2ChartMap_coefficient, l2Coefficient, chartPrivateSlot]
  ring

/-- Compare two evaluations while ignoring two degree-zero slots. -/
theorem eval₂_eq_of_two_degreeOf_zero {σ R : Type*} [DecidableEq σ] [CommRing R]
    (φ : K →+* R) {P : MvPolynomial σ K} {p t : σ}
    (hp : P.degreeOf p = 0) (ht : P.degreeOf t = 0) {f g : σ → R}
    (hfg : ∀ v, v ≠ p → v ≠ t → f v = g v) : eval₂ φ f P = eval₂ φ g P := by
  trans eval₂ φ (update g t (f t)) P
  · apply eval₂_eq_of_degreeOf_zero_bt φ hp
    intro v hv
    by_cases hvt : v = t
    · subst v
      simp
    · simpa [hvt] using hfg v hv hvt
  · apply eval₂_eq_of_degreeOf_zero_bt φ ht
    intro v hv
    exact update_of_ne hv _ _

def l2GenericLeftValue (i : Fin 11 ⊕ Fin 8) : MvPolynomial (Vertex 4) K :=
  if h : ∃ v : Vertex 4, l2BaseCode 0 v = some i then X (Classical.choose h) else 0

def l2GenericLeft : L2SolveRing K →ₐ[K] MvPolynomial (Vertex 4) K := (aeval (R := K)) l2GenericLeftValue

theorem l2GenericLeft_base (v : Vertex 4) (hp : v ≠ chartPrivateSlot 2 0)
    (ht : v ≠ top4V) : l2GenericLeft (l2BaseLower 0 v) = (X v : MvPolynomial _ K) := by
  rw [l2BaseLower_eq_code]
  cases hc : l2BaseCode 0 v with
  | none =>
    exact ((l2BaseCode_generic_none v).mp hc).elim
      (fun h ↦ (hp h).elim) (fun h ↦ (ht h).elim)
  | some i =>
    have he : ∃ v : Vertex 4, l2BaseCode 0 v = some i := ⟨v, hc⟩
    simp only [Option.elim_some, l2GenericLeft, aeval_X, l2GenericLeftValue, dif_pos he]
    rw [l2BaseCode_generic_injective _ v i (Classical.choose_spec he) hc]

/-- The generic companion determinant survives in the actual retained solve parameters. -/
theorem l2Det_generic_ne_zero {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hI : Irreducible Q) (hp : Q.degreeOf (lagW3 1) = 1)
    (ht : Q.degreeOf top4V = 1) : l2Det Q 0 ≠ 0 := by
  have hn : chartPrivateSlot 2 0 ≠ top4V := chartPrivateSlot_ne_top 2 0
  let P := privateDisc Q (chartPrivateSlot 2 0) top4V
  have hP : P ≠ 0 := privateDisc_ne_zero hI hp ht
  intro hz
  rw [l2Det_eq_coefficient hMA] at hz
  have he := congrArg l2GenericLeft hz
  rw [map_zero] at he
  have hr : l2GenericLeft (l2Coefficient P 0) = P := by
    change l2GenericLeft (eval₂ C (l2BaseLower 0) P) = P
    rw [algHom_eval₂_C]
    trans eval₂ C X P
    · exact eval₂_eq_of_two_degreeOf_zero C
        (privateDisc_degree_private hMA hn) (privateDisc_degree_top hMA hn)
        (l2GenericLeft_base (K := K))
    · exact eval₂_eta P
  rw [hr] at he
  exact hP he

def l2BasePoint (y : InitialData 4 K) (i : Fin 11 ⊕ Fin 8) : K :=
  y (initialColumn (l2SourceColumn (Sum.inl i)))

def l2PrivatePoint (y : InitialData 4 K) (j : Fin 3) : K :=
  y (initialColumn (l2SourceColumn (Sum.inr j)))

theorem l2Fill_basePoint (y : InitialData 4 K) (M : InitialVertex 4) :
    l2Fill (l2BasePoint y) (l2PrivatePoint y) M = y (deltaRep 0 M) := by
  rw [← l2SourceColumn_code]
  unfold l2Fill
  cases l2SourceCode M <;> rfl

theorem l2Fill_layered (x : Fin 4 → K) :
    l2Fill (l2BasePoint (baseInit x)) (l2PrivatePoint (baseInit x)) = baseInit x := by
  funext M
  rw [l2Fill_basePoint]
  have he := eval_deltaMap_layered x 0 (X M : InitRing K)
  simpa only [deltaMap, rename_X, eval_X] using he

theorem l2Fill_privateDisc_eval {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (w : (Fin 11 ⊕ Fin 8) → K) (u : Fin 3 → K) (q : Fin 4) :
    eval (l2Fill w u) (initPrivateDisc Q 2 q) = eval w (l2Det Q q) := by
  change (aeval (R := K)) (l2Fill w u) (initPrivateDisc Q 2 q) = _
  rw [l2Fill_chartFill (K := K), chartFill_privateDisc hMA]
  change _ = eval w ((aeval (R := K)) l2ChartValue (chartSolveDet Q 2 q))
  rw [RegCascade.eval_aeval_rc]
  rfl

/-- The two symmetric determinants survive in the same concrete retained chart as the
generic determinant; they are evaluated at a retained lower layered point. -/
theorem l2Det_symmetric_ne_zero {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg2 : normG Q x 2 ≠ 0) (q : Fin 4) (hq : q = 2 ∨ q = 3) : l2Det Q q ≠ 0 := by
  have hn := delta01_symmetric_privateDisc_layered hMA hΔ hα hA hg2 q hq
  rw [eval_deltaMap_layered] at hn
  intro hz
  apply hn
  change eval (baseInit x) (initPrivateDisc Q 2 q) = 0
  rw [← l2Fill_layered x, l2Fill_privateDisc_eval hMA, hz, map_zero]

/-- Specialize one of the three independent target lag parameters. -/
def l2FixLag (j : Fin 3) (t : L2SolveRing K) : L2SolveRing K →ₐ[K] L2SolveRing K :=
  (aeval (R := K)) (update X (Sum.inl ⟨j.val + 8, by omega⟩) t)

theorem l2FixLag_base (j : Fin 3) (t : L2SolveRing K) (q : Fin 4) (v : Vertex 4) :
    l2FixLag j t (l2BaseLower q v) = l2BaseLower q v := by
  rw [l2BaseLower_eq_code]
  cases hc : l2BaseCode q v with
  | none => simp
  | some i =>
    rcases i with r | r
    · have hr := l2BaseCode_target_lt_eight q v r hc
      have hne : (Sum.inl r : Fin 11 ⊕ Fin 8) ≠ Sum.inl ⟨j.val + 8, by omega⟩ := by
        intro he
        have hv := congrArg Fin.val (Sum.inl.inj he)
        dsimp only at hv
        omega
      simp [l2FixLag, hne]
    · simp [l2FixLag]

theorem l2FixLag_coefficient (j : Fin 3) (t : L2SolveRing K)
    (P : MvPolynomial (Vertex 4) K) (q : Fin 4) :
    l2FixLag j t (l2Coefficient P q) = l2Coefficient P q := by
  rw [l2Coefficient, MvPolynomial.comp_aeval_apply]
  simp only [l2FixLag_base]

theorem l2ChartMap_lag (j : Fin 3) :
    l2ChartMap (chartLag (l2Companion j)) = (X (Sum.inl ⟨j.val + 8, by omega⟩) : L2SolveRing K) := by
  fin_cases j <;> simp [l2ChartMap, chartLag, l2Companion, l2ChartValue, sigmaProject]

/-- Independence of the target lag proves each actual solve denominator nonzero.
No assertion about the generic companion's layered gradient is used. -/
theorem l2Den_ne_zero {Q : MvPolynomial (Vertex 4) K} (j : Fin 3)
    (hdet : l2Det Q (l2Companion j) ≠ 0) : l2Den Q (l2Companion j) ≠ 0 := by
  let q := l2Companion j
  let a := l2ChartMap (chartC11 Q 2 q)
  let b := l2ChartMap (chartC10 Q 2 q)
  have hfixA (t : L2SolveRing K) : l2FixLag j t a = a := by
    simpa only [a, chartC11, chartPrivateSlot, l2ChartMap_coefficient] using
      l2FixLag_coefficient j t (pderiv (chartPrivateSlot 2 q) (pderiv top4V Q)) q
  have hfixB (t : L2SolveRing K) : l2FixLag j t b = b := by
    simpa only [b, chartC10, chartPrivateSlot, l2ChartMap_coefficient] using
      l2FixLag_coefficient j t (pderiv (chartPrivateSlot 2 q) (killVarBT top4V Q)) q
  intro hz
  have he : a * X (Sum.inl ⟨j.val + 8, by omega⟩) + b = (0 : L2SolveRing K) := by
    simpa only [l2Den, chartSolveDen, map_add, map_mul, l2ChartMap_lag] using hz
  have hb : b = 0 := by
    have hh := congrArg (l2FixLag j (0 : L2SolveRing K)) he
    simp only [map_add, map_mul, map_zero, hfixA, hfixB] at hh
    simpa only [l2FixLag, aeval_X, update_self, mul_zero, zero_add] using hh
  have ha : a = 0 := by
    have hh := congrArg (l2FixLag j (1 : L2SolveRing K)) he
    simp only [map_add, map_mul, map_zero, hfixA, hfixB] at hh
    simpa only [l2FixLag, aeval_X, update_self, mul_one, hb, add_zero] using hh
  apply hdet
  simp only [l2Det, chartSolveDet, map_sub, map_mul]
  change b * l2ChartMap (chartC01 Q 2 q) - a * l2ChartMap (chartC00 Q 2 q) = 0
  rw [ha, hb, zero_mul, zero_mul, sub_self]

/-- The raw symmetric target profile, using eleven independent target coordinates. -/
def l2TargetProfile (v : Vertex 4) : L2SolveRing K :=
  (v4LowIdx v).elim 0 (fun r ↦ X (Sum.inl (sigmaProject 0 r)))

def l2UpperSlope (Q : MvPolynomial (Vertex 4) K) : L2SolveRing K :=
  (aeval (R := K)) l2TargetProfile (pderiv top4V Q)

def l2SlopePoint (x : Fin 4 → K) : (Fin 11 ⊕ Fin 8) → K
  | Sum.inl r => lower4 (baseInit x) 0 (v4Low (sigmaRows 0 r))
  | Sum.inr _ => 0

/-- The target slope is nonzero at the lower layered tuple, regardless of its value
at the singular upper tuple. -/
theorem l2UpperSlope_ne_zero {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0) : l2UpperSlope Q ≠ 0 := by
  intro hz
  have he := congrArg (eval (l2SlopePoint x)) hz
  rw [l2UpperSlope, RegCascade.eval_aeval_rc, map_zero] at he
  have hh : eval (fun v ↦ eval (l2SlopePoint x) (l2TargetProfile v)) (pderiv top4V Q) =
      eval (lower4 (baseInit x) 0) (pderiv top4V Q) := by
    apply eval₂_eq_of_degreeOf_zero_bt (RingHom.id K)
      (degreeOf_pderiv_self_eq_zero_bt (hMA top4V))
    intro v hv
    obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
    simp only [l2TargetProfile, v4LowIdx_v4Low, Option.elim_some, eval_X, l2SlopePoint]
    exact geo_lowerPoint_project x 0 r
  rw [hh, (eval_layB_A_B hMA x 0).1] at he
  exact hA he

/-- The common finite open set of target regularity, determinants, and solve denominators. -/
def l2Good (Q : MvPolynomial (Vertex 4) K) : L2SolveRing K :=
  l2UpperSlope Q * (∏ j : Fin 3, l2Det Q (l2Companion j)) *
    ∏ j : Fin 3, l2Den Q (l2Companion j)

theorem l2Good_ne_zero {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0)
    (hdet : ∀ j : Fin 3, l2Det Q (l2Companion j) ≠ 0) : l2Good Q ≠ 0 := by
  apply mul_ne_zero
  · exact mul_ne_zero (l2UpperSlope_ne_zero hMA hA)
      (Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hdet j))
  · exact Finset.prod_ne_zero_iff.mpr (fun j _ ↦ l2Den_ne_zero j (hdet j))

/-- After proving the generic good product nonzero, three fibre values can be fixed.
This is the requested eleven-target-plus-five-free parameter ring. -/
abbrev L2FinalRing (K : Type*) [Field K] := MvPolynomial (Fin 11 ⊕ Fin 5) K

def l2SpecializeFibres (fixed : Fin 3 → K) : L2SolveRing K →ₐ[K] L2FinalRing K :=
  (aeval (R := K)) fun i ↦
    match i with
    | Sum.inl r => X (Sum.inl r)
    | Sum.inr r =>
      if h : r.val < 5 then X (Sum.inr ⟨r.val, h⟩)
      else C (fixed ⟨r.val - 5, by omega⟩)

def l2LiftSixteenPoint (fixed : Fin 3 → K) (pt : (Fin 11 ⊕ Fin 5) → K) :
    (Fin 11 ⊕ Fin 8) → K
  | Sum.inl r => pt (Sum.inl r)
  | Sum.inr r =>
    if h : r.val < 5 then pt (Sum.inr ⟨r.val, h⟩)
    else fixed ⟨r.val - 5, by omega⟩

theorem eval_l2SpecializeFibres (fixed : Fin 3 → K) (pt : (Fin 11 ⊕ Fin 5) → K)
    (P : L2SolveRing K) :
    eval pt (l2SpecializeFibres fixed P) = eval (l2LiftSixteenPoint fixed pt) P := by
  rw [l2SpecializeFibres, RegCascade.eval_aeval_rc]
  congr 2
  funext i
  rcases i with r | r
  · simp [l2LiftSixteenPoint]
  · by_cases hr : r.val < 5 <;> simp [l2LiftSixteenPoint, hr]

/-- Specialization is justified by an actual generic good point; fixing arbitrary fibre
values before the fourteen-coordinate argument would not prove this statement. -/
theorem exists_l2Good_sixteen {Q : MvPolynomial (Vertex 4) K} (hgood : l2Good Q ≠ 0) :
    ∃ fixed : Fin 3 → K, l2SpecializeFibres fixed (l2Good Q) ≠ 0 := by
  obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hgood
  let fixed : Fin 3 → K := fun j ↦ w (Sum.inr ⟨j.val + 5, by omega⟩)
  let pt : (Fin 11 ⊕ Fin 5) → K := Sum.elim
    (fun r ↦ w (Sum.inl r)) (fun r ↦ w (Sum.inr ⟨r.val, by omega⟩))
  have hlift : l2LiftSixteenPoint fixed pt = w := by
    funext i
    rcases i with r | r
    · rfl
    · by_cases hr : r.val < 5
      · simp [l2LiftSixteenPoint, pt, hr]
      · simp [l2LiftSixteenPoint, fixed, hr, Nat.sub_add_cancel (by omega : 5 ≤ r.val)]
  refine ⟨fixed, fun hz ↦ hw ?_⟩
  have he := congrArg (eval pt) hz
  rw [eval_l2SpecializeFibres, hlift, map_zero] at he
  exact he

theorem exists_l2Good_point_sixteen {Q : MvPolynomial (Vertex 4) K} (hgood : l2Good Q ≠ 0) :
    ∃ (fixed : Fin 3 → K) (pt : (Fin 11 ⊕ Fin 5) → K),
      eval (l2LiftSixteenPoint fixed pt) (l2Good Q) ≠ 0 := by
  obtain ⟨fixed, hf⟩ := exists_l2Good_sixteen hgood
  obtain ⟨pt, hp⟩ := CubeType.exists_eval_ne_zero_iff.mpr hf
  exact ⟨fixed, pt, by simpa only [eval_l2SpecializeFibres] using hp⟩

theorem eval_l2Fill_deltaMap (w : (Fin 11 ⊕ Fin 8) → K) (u : Fin 3 → K)
    (P : InitRing K) : eval (l2Fill w u) (deltaMap 0 P) = eval (l2Fill w u) P := by
  rw [deltaMap, eval_rename]
  congr 2
  funext M
  exact l2Fill_delta w u M

theorem l2Fill_lowerA_eval {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (w : (Fin 11 ⊕ Fin 8) → K) (u : Fin 3 → K) (q : Fin 4) :
    eval (l2Fill w u) (lowerA4 (polyFn Q) ((2 : Fin 5).succAbove q)) =
      eval w (l2ChartMap (chartC11 Q 2 q)) * u (l2PrivateIndex q) +
        eval w (l2ChartMap (chartC01 Q 2 q)) := by
  change (aeval (R := K)) (l2Fill w u) _ = _
  rw [l2Fill_chartFill (K := K), chartFill_lowerA hMA]
  simp only [l2ChartMap, RegCascade.eval_aeval_rc, Algebra.algebraMap_self, eval₂_id]

theorem l2Fill_lowerB_eval {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (w : (Fin 11 ⊕ Fin 8) → K) (u : Fin 3 → K) (q : Fin 4) :
    eval (l2Fill w u) (lowerB4 (polyFn Q) ((2 : Fin 5).succAbove q)) =
      eval w (l2ChartMap (chartC10 Q 2 q)) * u (l2PrivateIndex q) +
        eval w (l2ChartMap (chartC00 Q 2 q)) := by
  change (aeval (R := K)) (l2Fill w u) _ = _
  rw [l2Fill_chartFill (K := K), chartFill_lowerB hMA]
  simp only [l2ChartMap, RegCascade.eval_aeval_rc, Algebra.algebraMap_self, eval₂_id]

/-- Solve exactly the three private orbits; face one's value is automatically mirrored. -/
def l2SolvedPrivate (Q : MvPolynomial (Vertex 4) K) (w : (Fin 11 ⊕ Fin 8) → K)
    (j : Fin 3) : K :=
  -(eval w (l2ChartMap (chartC01 Q 2 (l2Companion j))) *
      w (Sum.inl ⟨j.val + 8, by omega⟩) +
        eval w (l2ChartMap (chartC00 Q 2 (l2Companion j)))) /
    eval w (l2Den Q (l2Companion j))

theorem l2_solved_companion {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (w : (Fin 11 ⊕ Fin 8) → K) (j : Fin 3)
    (hden : eval w (l2Den Q (l2Companion j)) ≠ 0)
    (hdet : eval w (l2Det Q (l2Companion j)) ≠ 0) :
    eval (l2Fill w (l2SolvedPrivate Q w))
        (lowerA4 (polyFn Q) ((2 : Fin 5).succAbove (l2Companion j))) ≠ 0 ∧
      eval (l2Fill w (l2SolvedPrivate Q w))
          (lowerA4 (polyFn Q) ((2 : Fin 5).succAbove (l2Companion j))) *
        eval w (l2ChartMap (chartLag (l2Companion j))) +
        eval (l2Fill w (l2SolvedPrivate Q w))
          (lowerB4 (polyFn Q) ((2 : Fin 5).succAbove (l2Companion j))) = 0 := by
  let q := l2Companion j
  let a := eval w (l2ChartMap (chartC11 Q 2 q))
  let b := eval w (l2ChartMap (chartC10 Q 2 q))
  let c := eval w (l2ChartMap (chartC01 Q 2 q))
  let d := eval w (l2ChartMap (chartC00 Q 2 q))
  let z := w (Sum.inl ⟨j.val + 8, by omega⟩)
  have hden' : a * z + b ≠ 0 := by
    simpa only [l2Den, chartSolveDen, map_add, map_mul, l2ChartMap_lag, eval_X] using hden
  have hdet' : b * c - a * d ≠ 0 := by
    simpa only [l2Det, chartSolveDet, map_sub, map_mul] using hdet
  have hp : l2SolvedPrivate Q w j = -(c * z + d) / (a * z + b) := by
    simp only [l2SolvedPrivate, l2Den, chartSolveDen, map_add, map_mul,
      l2ChartMap_lag, eval_X]
    rfl
  obtain ⟨hreg, hsolve⟩ := pivot_right_inverse a b c d z hden' hdet'
  simp only [l2Fill_lowerA_eval hMA, l2Fill_lowerB_eval hMA, l2PrivateIndex_companion,
    hp, l2ChartMap_lag, eval_X]
  constructor
  · exact hreg
  · have he := (div_eq_iff hreg).mp hsolve
    linear_combination -he

/-- All four companion equations hold, with the paired face recovered by actual Delta
identities rather than by assuming symmetry of the polynomial Q. -/
theorem l2_solved_all {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (w : (Fin 11 ⊕ Fin 8) → K)
    (hden : ∀ j : Fin 3, eval w (l2Den Q (l2Companion j)) ≠ 0)
    (hdet : ∀ j : Fin 3, eval w (l2Det Q (l2Companion j)) ≠ 0) (q : Fin 4) :
    eval (l2Fill w (l2SolvedPrivate Q w)) (lowerA4 (polyFn Q) ((2 : Fin 5).succAbove q)) ≠ 0 ∧
      eval (l2Fill w (l2SolvedPrivate Q w)) (lowerA4 (polyFn Q) ((2 : Fin 5).succAbove q)) *
        eval w (l2ChartMap (chartLag q)) +
          eval (l2Fill w (l2SolvedPrivate Q w))
            (lowerB4 (polyFn Q) ((2 : Fin 5).succAbove q)) = 0 := by
  fin_cases q
  · exact l2_solved_companion hMA w 0 (hden 0) (hdet 0)
  · have hA01 := congrArg (eval (l2Fill w (l2SolvedPrivate Q w)))
      (delta_lowerA_pair (polyFn Q) 0)
    have hB01 := congrArg (eval (l2Fill w (l2SolvedPrivate Q w)))
      (delta_lowerB_pair (polyFn Q) 0)
    change eval (l2Fill w (l2SolvedPrivate Q w)) (deltaMap 0 (lowerA4 (polyFn Q) 0)) =
      eval (l2Fill w (l2SolvedPrivate Q w)) (deltaMap 0 (lowerA4 (polyFn Q) 1)) at hA01
    change eval (l2Fill w (l2SolvedPrivate Q w)) (deltaMap 0 (lowerB4 (polyFn Q) 0)) =
      eval (l2Fill w (l2SolvedPrivate Q w)) (deltaMap 0 (lowerB4 (polyFn Q) 1)) at hB01
    simp only [eval_l2Fill_deltaMap] at hA01 hB01
    have hlag : l2ChartMap (chartLag 1) = (l2ChartMap (chartLag 0) : L2SolveRing K) := by
      simp [l2ChartMap, l2ChartValue, chartLag, sigmaProject]
    have hs := l2_solved_companion hMA w 0 (hden 0) (hdet 0)
    have hzlag := congrArg (eval w) hlag
    refine ⟨fun hz ↦ hs.1 (hA01.trans hz), ?_⟩
    exact (congrArg₂ (fun a b : K ↦ a + b)
      (congrArg₂ (fun a b : K ↦ a * b) hA01.symm hzlag) hB01.symm).trans hs.2

  · exact l2_solved_companion hMA w 1 (hden 1) (hdet 1)
  · exact l2_solved_companion hMA w 2 (hden 2) (hdet 2)

/-- The raw upper target profile over any coefficient algebra. -/
def chartRawProfile {R : Type*} [Zero R] (w : (Fin 15 ⊕ Fin 11) → R) (v : Vertex 4) : R :=
  (v4LowIdx v).elim 0 (fun r ↦ w (Sum.inl r))

theorem chartFill_upper_scaled {R : Type*} [CommRing R] [Algebra K R]
    {Q : MvPolynomial (Vertex 4) K} (face : Fin 5) (w : (Fin 15 ⊕ Fin 11) → R)
    (u : Fin 4 → R)
    (heq : ∀ q : Fin 4,
      (aeval (R := K)) (chartFill face w u) (lowerA4 (polyFn Q) (face.succAbove q)) *
        w (Sum.inl ⟨q.val + 11, by omega⟩) +
          (aeval (R := K)) (chartFill face w u) (lowerB4 (polyFn Q) (face.succAbove q)) = 0)
    (v : Vertex 4) :
    (aeval (R := K)) (chartFill face w u) (upperN4 (polyFn Q) 0 face v) =
      (aeval (R := K)) (chartFill face w u) (upperD4 (polyFn Q) 1 face v) * chartRawProfile w v := by
  by_cases hv : v = top4V
  · subst v
    have ht : ¬ weight (Fin.insertNth face true top4V : Vertex 5) < 4 ∧
        weight (Fin.insertNth face true top4V : Vertex 5) ≠ 4 := by
      rw [insertNth_true_top4, weight_top5]
      omega
    simp [upperN4, upperD4, ht, chartRawProfile, v4LowIdx_top4V]
  · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
    simp only [chartRawProfile, v4LowIdx_v4Low, Option.elim_some]
    by_cases hr : r.val < 11
    · let r' : Fin 11 := ⟨r.val, hr⟩
      have hcol := chartUpper_direct_vertex face r'
      have hw : weight (Fin.insertNth face true (v4Low r) : Vertex 5) < 4 := by
        rw [hcol]
        exact wt_v5Init_lt4 _
      simp only [upperN4, upperD4, hw, dite_true, map_one, one_mul, aeval_X]
      have hM : (⟨Fin.insertNth face true (v4Low r), hw⟩ : InitialVertex 4) =
          initialColumn (chartColumn face (Sum.inl r')) := Subtype.ext hcol
      rw [hM]
      simp [chartFill, chartInputIndex_initialColumn, chartIndex_column, chartFillValue, r']
    · let q : Fin 4 := ⟨r.val - 11, by omega⟩
      have hrq : r = ⟨q.val + 11, by omega⟩ := Fin.ext (by dsimp [q]; omega)
      rw [hrq, v4Low_lagW3]
      have hw := chartUpper_lag_weight face q
      simp only [upperN4, upperD4, hw, show ¬ (4 : ℕ) < 4 by omega,
        dite_false, ite_false, ite_true, missCoord_insertNth_true_lagW3, map_neg]
      linear_combination -(heq q)

/-- Solving a common good parameter point gives the actual nonzero cleared helper on
Delta_01. The infinite-field point is chosen before any private division is performed. -/
theorem delta01_hatA2_ne_zero [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg2 : normG Q x 2 ≠ 0) : deltaMap 0 (hatA Q 2) ≠ 0 := by
  have hcan := (IntegrableSystems.BHCC.GlobalO1.allDegCandidate_of_isBHCCPoly h.hQ).1
  have hMA := hcan.multiAffine
  have hdet : ∀ j : Fin 3, l2Det Q (l2Companion j) ≠ 0 := by
    intro j
    fin_cases j
    · exact l2Det_generic_ne_zero hMA hcan.irreducible
        (h.hQ.degreeOf_eq_one (lagW3 1)) (h.hQ.degreeOf_eq_one top4V)
    · exact l2Det_symmetric_ne_zero hMA h.hΔ hα hA hg2 2 (Or.inl rfl)
    · exact l2Det_symmetric_ne_zero hMA h.hΔ hα hA hg2 3 (Or.inr rfl)
  obtain ⟨fixed, pt, hw⟩ := exists_l2Good_point_sixteen (l2Good_ne_zero hMA hA hdet)
  let w := l2LiftSixteenPoint fixed pt
  change eval w (l2Good Q) ≠ 0 at hw
  rw [l2Good, map_mul, map_mul, map_prod, map_prod] at hw
  obtain ⟨hfirst, hdenprod⟩ := mul_ne_zero_iff.mp hw
  obtain ⟨hslope, hdetprod⟩ := mul_ne_zero_iff.mp hfirst
  have hdenpt (j : Fin 3) : eval w (l2Den Q (l2Companion j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hdenprod j (Finset.mem_univ _)
  have hdetpt (j : Fin 3) : eval w (l2Det Q (l2Companion j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp hdetprod j (Finset.mem_univ _)
  let y := l2Fill w (l2SolvedPrivate Q w)
  let z : (Fin 15 ⊕ Fin 11) → K := fun r ↦ eval w (l2ChartValue r)
  let u : Fin 4 → K := fun q ↦ l2SolvedPrivate Q w (l2PrivateIndex q)
  have hfill : chartFill 2 z u = y := (l2Fill_chartFill (K := K) w (l2SolvedPrivate Q w)).symm
  have hsolved := l2_solved_all hMA w hdenpt hdetpt
  have heq (q : Fin 4) :
      (aeval (R := K)) (chartFill 2 z u) (lowerA4 (polyFn Q) ((2 : Fin 5).succAbove q)) *
        z (Sum.inl ⟨q.val + 11, by omega⟩) +
          (aeval (R := K)) (chartFill 2 z u) (lowerB4 (polyFn Q) ((2 : Fin 5).succAbove q)) = 0 := by
    rw [hfill]
    simpa only [y, z, l2ChartMap, chartLag, aeval_X, aeval_eq_eval] using (hsolved q).2
  have hscale := chartFill_upper_scaled 2 z u heq
  have htop : chartRawProfile z top4V = 0 := by simp [chartRawProfile, v4LowIdx_top4V]
  obtain ⟨hcA, -⟩ := regular_upper_clearing hMA ((aeval (R := K)) (chartFill 2 z u)) 2
    (chartRawProfile z) htop hscale
  rw [hfill] at hcA
  have hprofile : (fun v ↦ eval w (l2TargetProfile v)) = chartRawProfile z := by
    funext v
    unfold l2TargetProfile chartRawProfile
    cases v4LowIdx v <;> simp [z, l2ChartValue]
  have hv : (aeval (R := K)) (chartRawProfile z) (pderiv top4V Q) = eval w (l2UpperSlope Q) := by
    rw [l2UpperSlope, RegCascade.eval_aeval_rc, hprofile]
    rfl
  rw [hv] at hcA
  have hprod : (∏ m ∈ Finset.univ.erase (2 : Fin 5),
      (aeval (R := K)) y (lowerA4 (polyFn Q) m)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro m hm
    obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hm).1
    exact (hsolved q).1
  have hvalue : eval y (hatA Q 2) ≠ 0 := by
    rw [show eval y (hatA Q 2) = (aeval (R := K)) y (hatA Q 2) from rfl, hcA]
    exact mul_ne_zero hprod hslope
  intro hz
  apply hvalue
  rw [← eval_l2Fill_deltaMap w (l2SolvedPrivate Q w), hz, map_zero]

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.UnitLinks
