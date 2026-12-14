module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZStrong

/-!
# Upper-face series with polynomial `ε`-coefficients (regular case)

For fixed directions `η : Vertex 5 → K`, the upper-face profile along `b + ε η` is
`poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η)`. Here the direction is taken as
indeterminates: `regUpSer Q b i v` is a power series over `R = MvPolynomial (Vertex 5) K`,
defined when every lower slope of `b` is nonzero (`hreg`). Then the constant coefficient of
each lower slope series is the scalar `eval (lower4 b m) (pderiv top4V Q)`, a unit of `R`, so
the lower solve `-B / A` exists over `R`.

* `map_regUpSer`: evaluating the coefficients at `η` gives the profile along `b + ε η`.
* `regSeries_ext`: series over `R` agreeing under every evaluation are equal (`K` infinite).
* `constantCoeff_regUpSer`, `coeff_one_regUpSer`: the coefficients of order `0` and `1`.
* `regUpSer_cross`: the cross identity between `killVarBT top4V Q` and `pderiv top4V Q`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T (upLimB offPath offQA offQB offLim offInd
  offSA offSB coeff_zero_offUpSer off_series_cross)

variable {K : Type*} [Field K]

/-- The polynomial version of `lowEta`: the variable of the lower vertex, `0` at the top. -/
def regLowEta (m : Fin 5) (v : Vertex 4) : MvPolynomial (Vertex 5) K :=
  if v = top4V then 0 else X (Fin.insertNth m false v)

theorem eval_regLowEta (η : Vertex 5 → K) (m : Fin 5) (v : Vertex 4) :
    eval η (regLowEta m v) = lowEta η m v := by
  unfold regLowEta lowEta
  split_ifs <;> simp

/-- The formal path `b + ε X` of initial data over the polynomial ring in the directions. -/
def regPath (b : InitialData 4 K) : InitialVertex 4 → PowerSeries (MvPolynomial (Vertex 5) K) :=
  fun M ↦ PowerSeries.C (C (b M)) + PowerSeries.C (X M.1) * PowerSeries.X

/-- The lower-face path `lower4 b m + ε (regLowEta m)`. -/
def regLin (b : InitialData 4 K) (m : Fin 5) (v : Vertex 4) :
    PowerSeries (MvPolynomial (Vertex 5) K) :=
  PowerSeries.C (C (lower4 b m v)) + PowerSeries.C (regLowEta m v) * PowerSeries.X

/-- The scalar ring map `K → R⟦X⟧`. -/
abbrev regCK : K →+* PowerSeries (MvPolynomial (Vertex 5) K) :=
  (PowerSeries.C : MvPolynomial (Vertex 5) K →+* PowerSeries (MvPolynomial (Vertex 5) K)).comp
    (C : K →+* MvPolynomial (Vertex 5) K)

/-- The slope `∂_top Q` of lower face `m` along the polynomial path. -/
def regSA (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (m : Fin 5) :
    PowerSeries (MvPolynomial (Vertex 5) K) :=
  eval₂ regCK (regLin b m) (pderiv top4V Q)

/-- The constant term of lower face `m` along the polynomial path. -/
def regSB (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (m : Fin 5) :
    PowerSeries (MvPolynomial (Vertex 5) K) :=
  eval₂ regCK (regLin b m) (killVarBT top4V Q)

open Classical in
/-- The inverse of `regSA Q b m` when its constant coefficient is nonzero (`0` otherwise). -/
def regInv (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (m : Fin 5) :
    PowerSeries (MvPolynomial (Vertex 5) K) :=
  if h : eval (lower4 b m) (pderiv top4V Q) = 0 then 0
  else PowerSeries.invOfUnit (regSA Q b m)
    (Units.map (C : K →+* MvPolynomial (Vertex 5) K).toMonoidHom (Units.mk0 _ h))

/-- The upper-face profile over the polynomial ring in the directions. -/
def regUpSer (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (i : Fin 5) (v : Vertex 4) :
    PowerSeries (MvPolynomial (Vertex 5) K) :=
  if h : Cube.weight (Fin.insertNth i true v) < 4 then regPath b ⟨_, h⟩
  else if Cube.weight (Fin.insertNth i true v) = 4 then
    -regSB Q b (missCoord (Fin.insertNth i true v)) *
      regInv Q b (missCoord (Fin.insertNth i true v))
  else 0

/-! ### Evaluation at a direction -/

private theorem map_regCK (η : Vertex 5 → K) :
    (PowerSeries.map (MvPolynomial.eval η)).comp regCK = (PowerSeries.C : K →+* PowerSeries K) := by
  ext a : 1
  simp [regCK]

private theorem map_eval₂_regCK (η : Vertex 5 → K) (g : Vertex 4 → PowerSeries (MvPolynomial (Vertex 5) K))
    (P : MvPolynomial (Vertex 4) K) :
    PowerSeries.map (MvPolynomial.eval η) (eval₂ regCK g P) =
      eval₂ PowerSeries.C (fun v ↦ PowerSeries.map (MvPolynomial.eval η) (g v)) P := by
  rw [hom_eval₂, map_regCK]

private theorem map_regLin (η : Vertex 5 → K) (b : InitialData 4 K) (m : Fin 5) :
    (fun v ↦ PowerSeries.map (MvPolynomial.eval η) (regLin b m v)) =
      linSer (lower4 b m) (lowEta η m) := by
  funext v
  simp [regLin, linSer, eval_regLowEta]

theorem map_regSA (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (η : Vertex 5 → K)
    (m : Fin 5) : PowerSeries.map (MvPolynomial.eval η) (regSA Q b m) = offSA Q b η m := by
  rw [regSA, map_eval₂_regCK, map_regLin]
  rfl

theorem map_regSB (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (η : Vertex 5 → K)
    (m : Fin 5) : PowerSeries.map (MvPolynomial.eval η) (regSB Q b m) = offSB Q b η m := by
  rw [regSB, map_eval₂_regCK, map_regLin]
  rfl

theorem constantCoeff_regSA (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (m : Fin 5) :
    PowerSeries.constantCoeff (regSA Q b m) = C (eval (lower4 b m) (pderiv top4V Q)) := by
  rw [regSA, hom_eval₂]
  have h1 : (PowerSeries.constantCoeff : PowerSeries (MvPolynomial (Vertex 5) K) →+* _).comp
      regCK = C := by
    ext a : 1; simp [regCK]
  have h2 : (fun v ↦ PowerSeries.constantCoeff (regLin b m v)) = fun v ↦ C (lower4 b m v) := by
    funext v; simp [regLin]
  rw [h1, h2]
  induction (pderiv top4V Q : MvPolynomial (Vertex 4) K) using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp only [eval₂_add, map_add, hp, hr]
  | mul_X p v ih => simp only [eval₂_mul, eval₂_X, map_mul, ih, eval_X]

theorem regInv_mul (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (m : Fin 5)
    (h : eval (lower4 b m) (pderiv top4V Q) ≠ 0) : regInv Q b m * regSA Q b m = 1 := by
  rw [regInv, dif_neg h]
  exact PowerSeries.invOfUnit_mul _ _ (by rw [constantCoeff_regSA]; rfl)

theorem map_regInv (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (η : Vertex 5 → K)
    (m : Fin 5) (h : eval (lower4 b m) (pderiv top4V Q) ≠ 0) :
    PowerSeries.map (MvPolynomial.eval η) (regInv Q b m) = (offSA Q b η m)⁻¹ := by
  have hc : PowerSeries.constantCoeff (offSA Q b η m) ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, offSA, coeff_zero_linSer]; exact h
  rw [PowerSeries.eq_inv_iff_mul_eq_one hc, ← map_regSA, ← map_mul, regInv_mul Q b m h, map_one]

/-- **Evaluation of the polynomial profile** at a direction `η` is the profile along
`b + ε η`. -/
theorem map_regUpSer (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (hreg : ∀ m, eval (lower4 b m) (pderiv top4V Q) ≠ 0) (η : Vertex 5 → K) (i : Fin 5)
    (v : Vertex 4) :
    PowerSeries.map (MvPolynomial.eval η) (regUpSer Q b i v) =
      poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i v := by
  unfold regUpSer poleUpSer
  by_cases h : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4
  · rw [dif_pos h, dif_pos h]
    simp [regPath, offPath]
  · rw [dif_neg h, dif_neg h]
    by_cases h4 : Cube.weight (Fin.insertNth i true v : Vertex 5) = 4
    · rw [if_pos h4, if_pos h4]
      set m := missCoord (Fin.insertNth i true v)
      have hnot : ¬ offInd Q b m := hreg m
      have hA : offQA Q b η m = offSA Q b η m := by unfold offQA; rw [if_neg hnot]
      have hB : offQB Q b η m = offSB Q b η m := by unfold offQB; rw [if_neg hnot]
      rw [hA, hB, map_mul, map_neg, map_regSB, map_regInv Q b η m (hreg m)]
    · rw [if_neg h4, if_neg h4, map_zero]

/-- Series over the polynomial ring agreeing under every evaluation are equal. -/
theorem regSeries_ext [Infinite K] {f g : PowerSeries (MvPolynomial (Vertex 5) K)}
    (h : ∀ η : Vertex 5 → K,
      PowerSeries.map (MvPolynomial.eval η) f = PowerSeries.map (MvPolynomial.eval η) g) :
    f = g := by
  ext n : 1
  refine MvPolynomial.funext fun η ↦ ?_
  have := congrArg (PowerSeries.coeff n) (h η)
  simpa [PowerSeries.coeff_map] using this

theorem map_aeval_regSer (η : Vertex 5 → K)
    (F : Vertex 4 → PowerSeries (MvPolynomial (Vertex 5) K)) (P : MvPolynomial (Vertex 4) K) :
    PowerSeries.map (MvPolynomial.eval η) (MvPolynomial.aeval F P) =
      MvPolynomial.eval₂ PowerSeries.C (fun v ↦ PowerSeries.map (MvPolynomial.eval η) (F v)) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [PowerSeries.algebraMap_apply, MvPolynomial.algebraMap_eq]
  | add p r hp hr => simp only [map_add, eval₂_add, hp, hr]
  | mul_X p v ih => simp only [map_mul, eval₂_mul, ih, aeval_X, eval₂_X]

/-- The constant coefficients of the polynomial profile are the limit point. -/
theorem constantCoeff_regUpSer [Infinite K] (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (hreg : ∀ m, eval (lower4 b m) (pderiv top4V Q) ≠ 0) (i : Fin 5) (v : Vertex 4) :
    PowerSeries.constantCoeff (regUpSer Q b i v) = C (upLimB b (lowVal Q b) i v) := by
  refine MvPolynomial.funext fun η ↦ ?_
  have hlim : offLim Q b η = lowVal Q b := by
    funext m; unfold offLim lowVal; rw [if_neg (show ¬ offInd Q b m from hreg m)]
  have h := congrFun (coeff_zero_offUpSer Q b η i) v
  rw [← map_regUpSer Q b hreg, PowerSeries.coeff_map, hlim,
    PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  rw [h, eval_C]

/-- The `ε`-coefficients of the polynomial profile are `tauUpPoly`. -/
theorem coeff_one_regUpSer [Infinite K] (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (hreg : ∀ m, eval (lower4 b m) (pderiv top4V Q) ≠ 0) (i : Fin 5) (v : Vertex 4) :
    PowerSeries.coeff 1 (regUpSer Q b i v) = tauUpPoly Q b i v := by
  refine MvPolynomial.funext fun η ↦ ?_
  have h := coeff_one_upSer Q b hreg η i v
  rw [← map_regUpSer Q b hreg, PowerSeries.coeff_map] at h
  rw [h, eval_tauUpPoly]

/-- **The cross identity for the polynomial profile.** -/
theorem regUpSer_cross [Infinite K] {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0) (b : InitialData 4 K)
    (hreg : ∀ m, eval (lower4 b m) (pderiv top4V Q) ≠ 0) (i l : Fin 5) :
    MvPolynomial.aeval (regUpSer Q b i) (killVarBT top4V Q) *
        MvPolynomial.aeval (regUpSer Q b l) (pderiv top4V Q) =
      MvPolynomial.aeval (regUpSer Q b l) (killVarBT top4V Q) *
        MvPolynomial.aeval (regUpSer Q b i) (pderiv top4V Q) := by
  refine regSeries_ext fun η ↦ ?_
  have hk (k : Fin 5) : (fun v ↦ PowerSeries.map (MvPolynomial.eval η) (regUpSer Q b k v)) =
      poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) k :=
    funext fun v ↦ map_regUpSer Q b hreg η k v
  simp only [map_mul, map_aeval_regSer, hk]
  exact off_series_cross hMA hcross b (fun m hm ↦ absurd hm (hreg m)) η
    (fun m hm ↦ absurd hm (hreg m)) i l

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
