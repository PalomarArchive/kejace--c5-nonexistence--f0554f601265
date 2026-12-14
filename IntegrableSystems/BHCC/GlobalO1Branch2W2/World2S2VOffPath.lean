module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2TFirstOrder

/-!
# World II, S2, case (T): the cross identity along paths through general base data (lane S2V)

This module proves no exclusion and discharges no open hypothesis of the O1 chain. It is a tool
for `HypWorldIIS2FifthTopPoleLine` (a weight-1 pole line at every generic pole point).

The S2T/S2U tools (`pole_series_cross`, `pole_firstOrder_cross`) blow up the layered pole point:
all five lower faces sit at the same layered zero `poleZ x` of the top pair. With a pole line in
direction `n` the exact computations of `scripts/cas/o1-s2v/` show that the rank condition of the
transfer step holds instead at the base data `a⁰(s)` that moves one weight-1 initial value along
the pole line (§4.3 of `docs/conjectures/o1-s2-top-s2t.md`): there the lower faces sit at
*different* base points, some of them zeros of the top pair (indeterminate) and the others
regular. This module provides the path machinery for an arbitrary base `b` of initial data.

* `offPath b η`: the formal path `b + ε η` of the 26 initial data.
* `offQA`, `offQB`: on lower face `m`, the slope and constant term along the path, divided by `ε`
  when face `m` is indeterminate (`∂_top Q = 0` at its base point `lower4 b m`).
* `offLim`: the limit value of the lower solve on face `m`: `−(∇B·η⁽ᵐ⁾)/(∇A·η⁽ᵐ⁾)` on an
  indeterminate face, `−B/A` at the base point on a regular face.
* `off_series_cross`: the cross identity of the upper profiles in `K⟦X⟧`
  (from `poleSeries_cross` with `r m ∈ {0, 1}`).
* `off_firstOrder_cross`: the first-order identity (Theorem 1 of the dossier) at these points.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

private theorem eval_aeval_op {σ τ : Type*} (g : σ → MvPolynomial τ K) (F : MvPolynomial σ K)
    (M : τ → K) : eval M (aeval g F) = eval (fun v ↦ eval M (g v)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp only [map_add, hp, hr]
  | mul_X p v ih => simp only [map_mul, ih, aeval_X, eval_X]

private theorem eval₂_aeval_op {σ τ : Type*} (g : σ → MvPolynomial τ K) (F : MvPolynomial σ K)
    (M : τ → PowerSeries K) :
    eval₂ PowerSeries.C M (aeval g F) =
      eval₂ PowerSeries.C (fun v ↦ eval₂ PowerSeries.C M (g v)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_eq]
  | add p r hp hr => simp only [map_add, eval₂_add, hp, hr]
  | mul_X p v ih => simp only [map_mul, eval₂_mul, ih, aeval_X, eval₂_X]

private theorem eval_lowSub_op (b : InitialData 4 K) (m : Fin 5) :
    (fun v ↦ eval b (lowSub m v)) = lower4 b m := by
  funext v
  unfold lowSub lower4 ext0
  by_cases hv : v = top4V
  · subst hv
    have : ¬ Cube.weight (Fin.insertNth m false top4V : Vertex 5) < 4 := by revert m; decide
    simp [this]
  · simp [hv, lower4_of_ne_top m hv]

private theorem lowerA4_eq_aeval_op [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (m : Fin 5) :
    lowerA4 (polyFn Q) m = aeval (lowSub m) (pderiv top4V Q) := by
  refine MvPolynomial.funext fun b ↦ ?_
  rw [eval_aeval_op, eval_lowSub_op, eval_lowerA4 (multiAffine4_polyFn hMA)]
  unfold slope4 polyFn
  have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (lower4 b m) 1
  linear_combination h1

private theorem lowerB4_eq_aeval_op [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (m : Fin 5) :
    lowerB4 (polyFn Q) m = aeval (lowSub m) (killVarBT top4V Q) := by
  refine MvPolynomial.funext fun b ↦ ?_
  rw [eval_aeval_op, eval_lowSub_op, eval_lowerB4 (multiAffine4_polyFn hMA), eval_killVarBT]
  have htop : lower4 b m top4V = 0 := by
    have : ¬ Cube.weight (Fin.insertNth m false top4V : Vertex 5) < 4 := by revert m; decide
    simp [lower4, ext0, this]
  rw [← htop, update_eq_self]
  rfl

/-- The formal path `b + ε η` of initial data. -/
def offPath (b : InitialData 4 K) (η : Vertex 5 → K) : InitialVertex 4 → PowerSeries K :=
  fun M ↦ PowerSeries.C (b M) + PowerSeries.C (η M.1) * PowerSeries.X

theorem offPath_lowSub (b : InitialData 4 K) (η : Vertex 5 → K) (m : Fin 5) :
    (fun v ↦ eval₂ PowerSeries.C (offPath b η) (lowSub m v)) =
      linSer (lower4 b m) (lowEta η m) := by
  funext v
  unfold lowSub linSer lowEta lower4 ext0
  by_cases hv : v = top4V
  · subst hv
    have : ¬ Cube.weight (Fin.insertNth m false top4V : Vertex 5) < 4 := by revert m; decide
    simp [this]
  · simp [hv, lower4_of_ne_top m hv, offPath]

/-- The slope `∂_top Q` of lower face `m` along the path (before division). -/
def offSA (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (η : Vertex 5 → K) (m : Fin 5) :
    PowerSeries K :=
  eval₂ PowerSeries.C (linSer (lower4 b m) (lowEta η m)) (pderiv top4V Q)

/-- The constant term of lower face `m` along the path (before division). -/
def offSB (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (η : Vertex 5 → K) (m : Fin 5) :
    PowerSeries K :=
  eval₂ PowerSeries.C (linSer (lower4 b m) (lowEta η m)) (killVarBT top4V Q)

/-- Lower face `m` of `b` is indeterminate: its slope vanishes at the base point. -/
def offInd (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (m : Fin 5) : Prop :=
  eval (lower4 b m) (pderiv top4V Q) = 0

open Classical in
/-- The order of the common factor `ε^r` of lower face `m`. -/
def offR (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (m : Fin 5) : ℕ :=
  if offInd Q b m then 1 else 0

open Classical in
/-- The slope of lower face `m`, divided by `ε` on an indeterminate face. -/
def offQA (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (η : Vertex 5 → K) (m : Fin 5) :
    PowerSeries K :=
  if offInd Q b m then divX (offSA Q b η m) else offSA Q b η m

open Classical in
/-- The constant term of lower face `m`, divided by `ε` on an indeterminate face. -/
def offQB (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (η : Vertex 5 → K) (m : Fin 5) :
    PowerSeries K :=
  if offInd Q b m then divX (offSB Q b η m) else offSB Q b η m

/-- The first-order slope `∇A · η⁽ᵐ⁾` of lower face `m` at its base point. -/
def offN (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (η : Vertex 5 → K) (m : Fin 5) :
    K :=
  ∑ v, eval (lower4 b m) (pderiv v (pderiv top4V Q)) * lowEta η m v

/-- The first-order constant term `∇B · η⁽ᵐ⁾` of lower face `m` at its base point. -/
def offM (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (η : Vertex 5 → K) (m : Fin 5) :
    K :=
  ∑ v, eval (lower4 b m) (pderiv v (killVarBT top4V Q)) * lowEta η m v

open Classical in
/-- The limit value of the lower solve on face `m`. -/
def offLim (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (η : Vertex 5 → K) (m : Fin 5) :
    K :=
  if offInd Q b m then -offM Q b η m / offN Q b η m
  else -eval (lower4 b m) (killVarBT top4V Q) / eval (lower4 b m) (pderiv top4V Q)

/-- The limit point of upper face `k`: `b` at the initial vertices, the value `z m` at the
weight-four vertex that misses `m`, and `0` at the top. -/
def upLimB (b : InitialData 4 K) (z : Fin 5 → K) (k : Fin 5) (v : Vertex 4) : K :=
  if h : Cube.weight (Fin.insertNth k true v) < 4 then b ⟨_, h⟩
  else if Cube.weight (Fin.insertNth k true v) = 4 then z (missCoord (Fin.insertNth k true v))
  else 0

open Classical in
theorem coeff_zero_offQA (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (η : Vertex 5 → K) (m : Fin 5) :
    PowerSeries.coeff 0 (offQA Q b η m) =
      if offInd Q b m then offN Q b η m else eval (lower4 b m) (pderiv top4V Q) := by
  unfold offQA
  split_ifs
  · rw [coeff_divX]; exact coeff_one_linSer _ _ _
  · exact coeff_zero_linSer _ _ _

open Classical in
theorem coeff_zero_offQB (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (η : Vertex 5 → K) (m : Fin 5) :
    PowerSeries.coeff 0 (offQB Q b η m) =
      if offInd Q b m then offM Q b η m else eval (lower4 b m) (killVarBT top4V Q) := by
  unfold offQB
  split_ifs
  · rw [coeff_divX]; exact coeff_one_linSer _ _ _
  · exact coeff_zero_linSer _ _ _

/-- The constant terms of the upper profile along the path are the limit point. -/
theorem coeff_zero_offUpSer (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (η : Vertex 5 → K) (k : Fin 5) :
    (fun v ↦ PowerSeries.coeff 0
        (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) k v)) =
      upLimB b (offLim Q b η) k := by
  funext v
  unfold poleUpSer upLimB
  by_cases h : Cube.weight (Fin.insertNth k true v : Vertex 5) < 4
  · rw [dif_pos h, dif_pos h]
    simp [offPath]
  · rw [dif_neg h, dif_neg h]
    by_cases h4 : Cube.weight (Fin.insertNth k true v : Vertex 5) = 4
    · rw [if_pos h4, if_pos h4, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_neg,
        PowerSeries.constantCoeff_inv, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_offQA, coeff_zero_offQB,
        offLim]
      split_ifs <;> rw [div_eq_mul_inv, neg_mul]
    · rw [if_neg h4, if_neg h4]
      simp

/-- The `ε`-coefficients of the upper profile at the directly seen entries and at the top. -/
theorem coeff_one_offUpSer (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (η : Vertex 5 → K) (k : Fin 5) (v : Vertex 4)
    (h4 : Cube.weight (Fin.insertNth k true v : Vertex 5) ≠ 4) :
    PowerSeries.coeff 1 (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) k v) =
      upVel η k v := by
  unfold poleUpSer upVel
  by_cases h : Cube.weight (Fin.insertNth k true v : Vertex 5) < 4
  · rw [dif_pos h, if_pos h]
    simp [offPath, PowerSeries.coeff_C]
  · rw [dif_neg h, if_neg h4, if_neg h]
    simp

/-- **The cross identity along `b + ε η`** in `K⟦X⟧`, when every lower face is regular or an
indeterminate zero of the top pair with nonzero first-order slope. -/
theorem off_series_cross [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0) (b : InitialData 4 K)
    (hB0 : ∀ m, offInd Q b m → eval (lower4 b m) (killVarBT top4V Q) = 0)
    (η : Vertex 5 → K) (hN : ∀ m, offInd Q b m → offN Q b η m ≠ 0) (i l : Fin 5) :
    eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i)
          (killVarBT top4V Q) *
        eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) l)
          (pderiv top4V Q) =
      eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) l)
          (killVarBT top4V Q) *
        eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i)
          (pderiv top4V Q) := by
  have hAm : ∀ m, eval₂ PowerSeries.C (offPath b η) (lowerA4 (polyFn Q) m) =
      PowerSeries.X ^ offR Q b m * offQA Q b η m := by
    intro m
    rw [lowerA4_eq_aeval_op hMA, eval₂_aeval_op, offPath_lowSub]
    unfold offR offQA
    by_cases hm : offInd Q b m
    · have h0 : PowerSeries.coeff 0 (offSA Q b η m) = 0 := by
        rw [offSA, coeff_zero_linSer]; exact hm
      rw [if_pos hm, if_pos hm, pow_one, X_mul_divX h0]; rfl
    · rw [if_neg hm, if_neg hm, pow_zero, one_mul]; rfl
  have hBm : ∀ m, eval₂ PowerSeries.C (offPath b η) (lowerB4 (polyFn Q) m) =
      PowerSeries.X ^ offR Q b m * offQB Q b η m := by
    intro m
    rw [lowerB4_eq_aeval_op hMA, eval₂_aeval_op, offPath_lowSub]
    unfold offR offQB
    by_cases hm : offInd Q b m
    · have h0 : PowerSeries.coeff 0 (offSB Q b η m) = 0 := by
        rw [offSB, coeff_zero_linSer]; exact hB0 m hm
      rw [if_pos hm, if_pos hm, pow_one, X_mul_divX h0]; rfl
    · rw [if_neg hm, if_neg hm, pow_zero, one_mul]; rfl
  have hq : ∀ m, PowerSeries.constantCoeff (offQA Q b η m) ≠ 0 := by
    intro m
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_zero_offQA]
    split_ifs with hm
    · exact hN m hm
    · exact hm
  exact poleSeries_cross hMA hcross (offPath b η) (offR Q b) (offQA Q b η) (offQB Q b η)
    hAm hBm hq i l

/-- **The first-order identity at blown-up general base data** (Theorem 1 of the dossier). -/
theorem off_firstOrder_cross [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0) (b : InitialData 4 K)
    (hB0 : ∀ m, offInd Q b m → eval (lower4 b m) (killVarBT top4V Q) = 0)
    (η : Vertex 5 → K) (hN : ∀ m, offInd Q b m → offN Q b η m ≠ 0)
    (c : K) (i l : Fin 5)
    (hi : eval (upLimB b (offLim Q b η) i) (topAt c Q) = 0)
    (hl : eval (upLimB b (offLim Q b η) l) (topAt c Q) = 0)
    (hwi : ∀ v, Cube.weight v = 3 →
      eval (upLimB b (offLim Q b η) i) (pderiv v (topAt c Q)) = 0)
    (hwl : ∀ v, Cube.weight v = 3 →
      eval (upLimB b (offLim Q b η) l) (pderiv v (topAt c Q)) = 0) :
    (∑ v, eval (upLimB b (offLim Q b η) i) (pderiv v (topAt c Q)) * upVel η i v) *
        eval (upLimB b (offLim Q b η) l) (pderiv top4V Q) =
      (∑ v, eval (upLimB b (offLim Q b η) l) (pderiv v (topAt c Q)) * upVel η l v) *
        eval (upLimB b (offLim Q b η) i) (pderiv top4V Q) := by
  have hwt : ∀ (k : Fin 5) (v : Vertex 4),
      Cube.weight (Fin.insertNth k true v : Vertex 5) = Cube.weight v + 1 := by
    intro k v; revert k v; decide
  have hc := off_series_cross hMA hcross b hB0 η hN i l
  have key := firstOrder_of_series_cross Q c _ _ hc
    (by rw [coeff_zero_offUpSer]; exact hi) (by rw [coeff_zero_offUpSer]; exact hl)
  rw [coeff_zero_offUpSer, coeff_zero_offUpSer] at key
  have hsum : ∀ k : Fin 5,
      (∀ v, Cube.weight v = 3 → eval (upLimB b (offLim Q b η) k) (pderiv v (topAt c Q)) = 0) →
      ∑ v, eval (upLimB b (offLim Q b η) k) (pderiv v (topAt c Q)) *
          PowerSeries.coeff 1 (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) k v) =
        ∑ v, eval (upLimB b (offLim Q b η) k) (pderiv v (topAt c Q)) * upVel η k v := by
    intro k hw
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases h4 : Cube.weight (Fin.insertNth k true v : Vertex 5) = 4
    · rw [hw v (by have := hwt k v; omega), zero_mul, zero_mul]
    · rw [coeff_one_offUpSer Q b η k v h4]
  rw [hsum i hwi, hsum l hwl] at key
  exact key

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
