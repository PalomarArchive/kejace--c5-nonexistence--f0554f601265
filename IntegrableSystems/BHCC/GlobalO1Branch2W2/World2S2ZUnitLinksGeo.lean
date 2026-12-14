/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZUnitLinksChart
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZUnitLinksGeoIndices
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Regular private-pivot algebra for the E2 chart

Source-only scratch development: Lean and Lake have not been run. The concrete local
rings and their evaluation maps are defined here, together with the ring-valued pivot
identities. The remaining connection to the nonlinear cube chart is described in DESIGN_GEO.md.
-/

@[expose] public section

set_option maxHeartbeats 1600000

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

section UnitInverse

variable {R : Type*} [CommRing R]

/-- A chosen inverse of a unit, requiring no field structure on the ambient ring. -/
def regularInv {a : R} (h : IsUnit a) : R := ↑h.unit⁻¹

@[simp]
theorem regularInv_mul {a : R} (h : IsUnit a) : regularInv h * a = 1 :=
  h.val_inv_mul

@[simp]
theorem mul_regularInv {a : R} (h : IsUnit a) : a * regularInv h = 1 := by
  rw [mul_comm, regularInv_mul]

/-- A right inverse in a commutative ring agrees with the chosen inverse of a unit. -/
theorem regularInv_eq {a b : R} (h : IsUnit a) (hab : a * b = 1) : regularInv h = b := by
  calc
    regularInv h = regularInv h * (a * b) := by rw [hab, mul_one]
    _ = b := by rw [← mul_assoc, regularInv_mul, one_mul]

/-- Specializing a regular inverse to a field gives ordinary inversion. -/
theorem map_regularInv (f : R →+* K) {a : R} (h : IsUnit a) :
    f (regularInv h) = (f a)⁻¹ := by
  have ha : f a ≠ 0 := isUnit_iff_ne_zero.mp (h.map f)
  apply mul_left_cancel₀ ha
  rw [← map_mul, mul_regularInv, map_one, mul_inv_cancel₀ ha]

/-- Solve one affine private pencil in an arbitrary local coefficient ring. -/
def regularPivot (a b c d z : R) (hz : IsUnit (a * z + b)) : R :=
  -(c * z + d) * regularInv hz

/-- The backward substitution satisfies the original bilinear equation. -/
theorem regularPivot_equation (a b c d z : R) (hz : IsUnit (a * z + b)) :
    a * regularPivot a b c d z hz * z + b * regularPivot a b c d z hz +
      c * z + d = 0 := by
  unfold regularPivot
  linear_combination -(c * z + d) * (mul_regularInv hz)

/-- The lower slope times the backward denominator is exactly the private determinant. -/
theorem regularPivot_slope (a b c d z : R) (hz : IsUnit (a * z + b)) :
    (a * regularPivot a b c d z hz + c) * (a * z + b) = b * c - a * d := by
  unfold regularPivot
  linear_combination -a * (c * z + d) * (mul_regularInv hz)

/-- Inverting the backward denominator and determinant makes the lower slope a unit. -/
theorem regularPivot_slope_isUnit (a b c d z : R) (hz : IsUnit (a * z + b))
    (hdet : IsUnit (b * c - a * d)) :
    IsUnit (a * regularPivot a b c d z hz + c) := by
  apply isUnit_of_mul_isUnit_left (y := a * z + b)
  rw [regularPivot_slope]
  exact hdet

/-- Forward recovery after the backward solve, in the same commutative ring. -/
theorem regularPivot_forward (a b c d z : R) (hz : IsUnit (a * z + b))
    (hdet : IsUnit (b * c - a * d)) :
    -(b * regularPivot a b c d z hz + d) *
      regularInv (regularPivot_slope_isUnit a b c d z hz hdet) = z := by
  let u := regularPivot a b c d z hz
  have he : a * u * z + b * u + c * z + d = 0 :=
    regularPivot_equation a b c d z hz
  have hi := mul_regularInv (regularPivot_slope_isUnit a b c d z hz hdet)
  change -(b * u + d) * regularInv _ = z
  linear_combination -regularInv (regularPivot_slope_isUnit a b c d z hz hdet) * he + z * hi

/-- The forward substitution has the same determinant identity. -/
theorem regularForward_den (a b c d u : R) (hu : IsUnit (a * u + c)) :
    (a * (-(b * u + d) * regularInv hu) + b) * (a * u + c) = b * c - a * d := by
  linear_combination -a * (b * u + d) * (mul_regularInv hu)

/-- Backward recovery from a regular source, without passing to a fraction field. -/
theorem regularPivot_backward (a b c d u : R) (hu : IsUnit (a * u + c))
    (hz : IsUnit (a * (-(b * u + d) * regularInv hu) + b)) :
    regularPivot a b c d (-(b * u + d) * regularInv hu) hz = u := by
  let z := -(b * u + d) * regularInv hu
  have he : a * u * z + b * u + c * z + d = 0 := by
    dsimp [z]
    linear_combination -(b * u + d) * (mul_regularInv hu)
  have hi := mul_regularInv hz
  unfold regularPivot
  change -(c * z + d) * regularInv hz = u
  linear_combination -regularInv hz * he + u * hi

/-- The four backward solves are independent and valid in a ring of regular functions. -/
theorem regularFourPivot (a b c d z : Fin 4 → R)
    (hz : ∀ q, IsUnit (a q * z q + b q))
    (hdet : ∀ q, IsUnit (b q * c q - a q * d q)) :
    ∃ u : Fin 4 → R, (∀ q, IsUnit (a q * u q + c q)) ∧
      (∀ q, -(b q * u q + d q) *
        regularInv (regularPivot_slope_isUnit (a q) (b q) (c q) (d q) (z q)
          (hz q) (hdet q)) = z q) := by
  exact ⟨fun q ↦ regularPivot (a q) (b q) (c q) (d q) (z q) (hz q),
    fun q ↦ regularPivot_slope_isUnit _ _ _ _ _ (hz q) (hdet q),
    fun q ↦ regularPivot_forward _ _ _ _ _ (hz q) (hdet q)⟩

end UnitInverse

/-- The actual private determinant pulled back to the initial polynomial ring. -/
def initPrivateDisc (Q : MvPolynomial (Vertex 4) K) (face : Fin 5) (q : Fin 4) :
    InitRing K :=
  aeval (lowerVec4 0 (face.succAbove q))
    (privateDisc Q (lagW3 (lagIndex (face.succAbove q) face)) top4V)

/-- A single element inverting all lower slopes and private determinants of an anchor. -/
def initChartDen (Q : MvPolynomial (Vertex 4) K) (face : Fin 5) : InitRing K :=
  (∏ q : Fin 4, lowerA4 (polyFn Q) (face.succAbove q)) *
    ∏ q : Fin 4, initPrivateDisc Q face q

/-- A single element inverting all backward denominators and private determinants. -/
def targetChartDen (Q : MvPolynomial (Vertex 4) K) (face : Fin 5) : ChartRing K :=
  (∏ q : Fin 4, chartSolveDen Q face q) * ∏ q : Fin 4, chartSolveDet Q face q

/-- Source ring of regular functions for the concrete anchor chart. -/
abbrev InitChartLocal (Q : MvPolynomial (Vertex 4) K) (face : Fin 5) :=
  Localization.Away (initChartDen Q face)

/-- Target ring of regular functions; all eleven fibre coordinates are retained. -/
abbrev TargetChartLocal (Q : MvPolynomial (Vertex 4) K) (face : Fin 5) :=
  Localization.Away (targetChartDen Q face)

/-- Each factor of a product denominator is invertible in its localization. -/
theorem away_product_factor_isUnit {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (a b : ι → R) (i : ι) :
    IsUnit (algebraMap R (Localization.Away ((∏ j, a j) * ∏ j, b j)) (a i)) := by
  apply IsLocalization.Away.isUnit_of_dvd ((∏ j, a j) * ∏ j, b j)
  exact (Finset.dvd_prod_of_mem a (Finset.mem_univ i)).trans (dvd_mul_right _ _)

/-- The determinant factors are units in the same localization. -/
theorem away_product_second_factor_isUnit {R : Type*} [CommRing R] {ι : Type*}
    [Fintype ι] (a b : ι → R) (i : ι) :
    IsUnit (algebraMap R (Localization.Away ((∏ j, a j) * ∏ j, b j)) (b i)) := by
  apply IsLocalization.Away.isUnit_of_dvd ((∏ j, a j) * ∏ j, b j)
  exact (Finset.dvd_prod_of_mem b (Finset.mem_univ i)).trans (dvd_mul_left _ _)

/-- The actual inverse-solve denominator is a unit in the concrete target local ring. -/
theorem target_den_isUnit (Q : MvPolynomial (Vertex 4) K) (face : Fin 5) (q : Fin 4) :
    IsUnit (algebraMap (ChartRing K) (TargetChartLocal Q face) (chartSolveDen Q face q)) :=
  away_product_factor_isUnit (chartSolveDen Q face) (chartSolveDet Q face) q

/-- The actual determinant is a unit in the concrete target local ring. -/
theorem target_det_isUnit (Q : MvPolynomial (Vertex 4) K) (face : Fin 5) (q : Fin 4) :
    IsUnit (algebraMap (ChartRing K) (TargetChartLocal Q face) (chartSolveDet Q face q)) :=
  away_product_second_factor_isUnit (chartSolveDen Q face) (chartSolveDet Q face) q

/-- The actual lower slope is a unit in the concrete source local ring. -/
theorem init_slope_isUnit (Q : MvPolynomial (Vertex 4) K) (face : Fin 5) (q : Fin 4) :
    IsUnit (algebraMap (InitRing K) (InitChartLocal Q face)
      (lowerA4 (polyFn Q) (face.succAbove q))) :=
  away_product_factor_isUnit (fun q ↦ lowerA4 (polyFn Q) (face.succAbove q))
    (initPrivateDisc Q face) q

/-- A specialization exists on precisely the finite open set used to define the chart. -/
def targetAtPoint (Q : MvPolynomial (Vertex 4) K) (face : Fin 5)
    (w : (Fin 15 ⊕ Fin 11) → K) (hw : eval w (targetChartDen Q face) ≠ 0) :
    TargetChartLocal Q face →+* K :=
  IsLocalization.Away.lift (targetChartDen Q face) (g := eval w)
    (isUnit_iff_ne_zero.mpr hw)

@[simp]
theorem targetAtPoint_algebraMap (Q : MvPolynomial (Vertex 4) K) (face : Fin 5)
    (w : (Fin 15 ⊕ Fin 11) → K) (hw : eval w (targetChartDen Q face) ≠ 0)
    (P : ChartRing K) :
    targetAtPoint Q face w hw (algebraMap _ _ P) = eval w P :=
  IsLocalization.Away.lift_eq _ _ _

/-- The source evaluation uses the source product and never evaluates a fraction field. -/
def initAtPoint (Q : MvPolynomial (Vertex 4) K) (face : Fin 5) (y : InitialData 4 K)
    (hy : eval y (initChartDen Q face) ≠ 0) : InitChartLocal Q face →+* K :=
  IsLocalization.Away.lift (initChartDen Q face) (g := eval y)
    (isUnit_iff_ne_zero.mpr hy)

@[simp]
theorem initAtPoint_algebraMap (Q : MvPolynomial (Vertex 4) K) (face : Fin 5)
    (y : InitialData 4 K) (hy : eval y (initChartDen Q face) ≠ 0) (P : InitRing K) :
    initAtPoint Q face y hy (algebraMap _ _ P) = eval y P :=
  IsLocalization.Away.lift_eq _ _ _

/-- Private determinant evaluation agrees with the actual companion lower profile. -/
theorem eval_initPrivateDisc (Q : MvPolynomial (Vertex 4) K) (face : Fin 5)
    (q : Fin 4) (y : InitialData 4 K) :
    eval y (initPrivateDisc Q face q) =
      eval (lower4 y (face.succAbove q))
        (privateDisc Q (lagW3 (lagIndex (face.succAbove q) face)) top4V) := by
  rw [initPrivateDisc, RegCascade.eval_aeval_rc]
  apply congrArg (fun z : Vertex 4 → K ↦
    eval z (privateDisc Q (lagW3 (lagIndex (face.succAbove q) face)) top4V))
  funext v
  unfold lowerVec4 lower4 ext0
  split_ifs <;> simp

/-- The source product is nonzero at the layered point when the anchor is face zero. -/
theorem eval_initChartDen_zero_ne_zero {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg0 : normG Q x 0 ≠ 0) :
    eval (baseInit x) (initChartDen Q 0) ≠ 0 := by
  rw [initChartDen, map_mul, map_prod, map_prod]
  apply mul_ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro q _
    rw [eval_lowerA4 (multiAffine4_polyFn hMA)]
    have hs : slope4 (polyFn Q) (lower4 (baseInit x) (Fin.succAbove 0 q)) =
        eval (lower4 (baseInit x) (Fin.succAbove 0 q)) (pderiv top4V Q) := by
      have h1 := eval_update_of_degreeOf_le_one (hMA top4V)
        (lower4 (baseInit x) (Fin.succAbove 0 q)) 1
      have h0 := eval_update_of_degreeOf_le_one (hMA top4V)
        (lower4 (baseInit x) (Fin.succAbove 0 q)) 0
      unfold slope4 polyFn
      linear_combination h1 - h0
    rw [hs, (eval_layB_A_B hMA x _).1]
    exact hA
  · apply Finset.prod_ne_zero_iff.mpr
    intro q _
    rw [eval_initPrivateDisc]
    exact face_zero_private_denominators hMA hΔ hα hA hg0 _ (Fin.succAbove_ne _ _)


/-- Degree zero is preserved by products and differences. -/
private theorem degreeOf_mul_sub_zero {σ : Type*} [DecidableEq σ]
    (v : σ) (a b c d : MvPolynomial σ K) (ha : a.degreeOf v = 0)
    (hb : b.degreeOf v = 0) (hc : c.degreeOf v = 0) (hd : d.degreeOf v = 0) :
    (a * b - c * d).degreeOf v = 0 := by
  have hab : (a * b).degreeOf v ≤ 0 := by
    calc
      (a * b).degreeOf v ≤ a.degreeOf v + b.degreeOf v := degreeOf_mul_le v a b
      _ = 0 := by rw [ha, hb]
  have hcd : (c * d).degreeOf v ≤ 0 := by
    calc
      (c * d).degreeOf v ≤ c.degreeOf v + d.degreeOf v := degreeOf_mul_le v c d
      _ = 0 := by rw [hc, hd]
  exact Nat.eq_zero_of_le_zero ((degreeOf_sub_le v _ _).trans (max_le hab hcd))

/-- Eliminating the private coordinate in the determinant is a polynomial identity. -/
theorem privateDisc_eq_private_free {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {u : Vertex 4} (hu : u ≠ top4V) :
    privateDisc Q u top4V =
      pderiv u (killVarBT top4V Q) * killVarBT u (pderiv top4V Q) -
        killVarBT u (killVarBT top4V Q) * pderiv u (pderiv top4V Q) := by
  have hA := eq_killVarBT_add_X_mul_pderiv (v := u) (Q := pderiv top4V Q)
    ((pderiv_degreeOf_le_bt top4V u Q).trans (hMA u))
  have hB := eq_killVarBT_add_X_mul_pderiv (v := u) (Q := killVarBT top4V Q)
    ((GlobalO1Branch2.degreeOf_killVarBT_le top4V u Q).trans (hMA u))
  rw [privateDisc_eq_free (hMA top4V) hu]
  linear_combination pderiv u (killVarBT top4V Q) * hA -
    pderiv u (pderiv top4V Q) * hB

/-- The private determinant does not contain its private coordinate. -/
theorem privateDisc_degree_private {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {u : Vertex 4} (hu : u ≠ top4V) :
    (privateDisc Q u top4V).degreeOf u = 0 := by
  rw [privateDisc_eq_private_free hMA hu]
  apply degreeOf_mul_sub_zero
  · exact degreeOf_pderiv_self_eq_zero_bt
      ((GlobalO1Branch2.degreeOf_killVarBT_le top4V u Q).trans (hMA u))
  · exact degreeOf_killVarBT_self _ _
  · exact degreeOf_killVarBT_self _ _
  · exact degreeOf_pderiv_self_eq_zero_bt
      ((pderiv_degreeOf_le_bt top4V u Q).trans (hMA u))

/-- The private determinant does not contain the top coordinate either. -/
theorem privateDisc_degree_top {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {u : Vertex 4} (hu : u ≠ top4V) :
    (privateDisc Q u top4V).degreeOf top4V = 0 := by
  rw [privateDisc_eq_free (hMA top4V) hu]
  apply degreeOf_mul_sub_zero
  · exact Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt u top4V _).trans_eq
      (degreeOf_killVarBT_self top4V Q))
  · exact degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
  · exact degreeOf_killVarBT_self _ _
  · exact Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt u top4V _).trans_eq
      (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)))

/-- Deleting the top slot from a lower face is injective on polynomials free of that slot. -/
theorem lower_pullback_ne_zero {P : MvPolynomial (Vertex 4) K}
    (htop : P.degreeOf top4V = 0) (hP : P ≠ 0) (m : Fin 5) :
    aeval (lowerVec4 (0 : InitRing K) m) P ≠ 0 := by
  intro hz
  apply hP
  apply MvPolynomial.funext
  intro z
  let y : InitialData 4 K := fun M ↦ z (Fin.removeNth m M.val)
  have he := congrArg (eval y) hz
  rw [RegCascade.eval_aeval_rc, map_zero] at he
  have harg : ∀ v : Vertex 4, v ≠ top4V →
      eval y (lowerVec4 (0 : InitRing K) m v) = z v := by
    intro v hv
    simp [lowerVec4, lower4_of_ne_top m hv, y]
  have heq := eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) htop harg
  simpa only [map_zero, eval₂_id] using heq.symm.trans he

/-- The generic companion determinant is nonzero before imposing symmetry. -/
theorem initPrivateDisc_ne_zero {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hI : Irreducible Q)
    (hdeg : ∀ v, Q.degreeOf v = 1) (face : Fin 5) (q : Fin 4) :
    initPrivateDisc Q face q ≠ 0 := by
  apply lower_pullback_ne_zero
  · exact privateDisc_degree_top hMA (by
      have hn : ∀ r : Fin 4, lagW3 r ≠ top4V := by decide
      exact hn _)
  · exact privateDisc_ne_zero hI (hdeg _) (hdeg _)

/-- On Delta_01, every coordinate of lower face zero is retained unchanged. -/
theorem deltaMap_zero_lower (P : MvPolynomial (Vertex 4) K) :
    deltaMap (K := K) 0 (aeval (lowerVec4 0 0) P) = aeval (lowerVec4 0 0) P := by
  have hX (v : Vertex 4) : deltaMap (K := K) 0 (lowerVec4 0 0 v) = lowerVec4 0 0 v := by
    unfold lowerVec4
    split_ifs with hv
    · simp [deltaMap, deltaRep, deltaVertex]
    · simp
  induction P using MvPolynomial.induction_on with
  | C a => simp [deltaMap]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp => simp only [map_mul, aeval_X, hp, hX]

/-- The unpaired face-zero determinant is nonzero even after Delta_01 restriction.
The full-support degree of the private slot is used explicitly. -/
theorem delta01_generic_privateDisc_ne_zero {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hI : Irreducible Q)
    (hu : Q.degreeOf (lagW3 1) = 1) (ht : Q.degreeOf top4V = 1) :
    deltaMap 0 (initPrivateDisc Q 2 0) ≠ 0 := by
  change deltaMap 0 (aeval (lowerVec4 0 0) (privateDisc Q (lagW3 1) top4V)) ≠ 0
  rw [deltaMap_zero_lower]
  exact lower_pullback_ne_zero (privateDisc_degree_top hMA (by decide))
    (privateDisc_ne_zero hI hu ht) 0

/-- The two symmetric private determinants of the L2 pair-01 lift are nonzero
at the lower layered point. -/
theorem delta01_symmetric_privateDisc_layered {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg2 : normG Q x 2 ≠ 0) (q : Fin 4) (hq : q = 2 ∨ q = 3) :
    eval (baseInit x) (deltaMap 0 (initPrivateDisc Q 2 q)) ≠ 0 := by
  rw [eval_deltaMap_layered, eval_initPrivateDisc]
  have hi : lagIndex ((2 : Fin 5).succAbove q) 2 = 2 := by
    rcases hq with rfl | rfl <;> rfl
  rw [hi, eval_privateDisc_layered hMA hΔ hα hA]
  exact mul_ne_zero (neg_ne_zero.mpr hg2) (pow_ne_zero 2 hA)


/-! ## Nineteen-direction restrictions and the nonlinear symmetric upper image -/

open IntegrableSystems.BHCC.RegCascade (Ser linForm)
open Matrix

/-- Fold the initial directions onto nineteen orbit coordinates. -/
def geoDirectionMap (pair : Fin 3) :
    MvPolynomial (Vertex 5) K →ₐ[K] MvPolynomial (Fin 19) K :=
  rename (geoDirectionIndex pair)

/-- Apply the direction substitution coefficient by coefficient. -/
def geoSeries (pair : Fin 3) : Ser (Vertex 5) K →ₐ[K] Ser (Fin 19) K :=
  PowerSeries.mapAlgHom (geoDirectionMap pair)

theorem coeff_geoSeries (pair : Fin 3) (S : Ser (Vertex 5) K) (n : ℕ) :
    PowerSeries.coeff n (geoSeries pair S) = geoDirectionMap pair (PowerSeries.coeff n S) := by
  simp [geoSeries, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map]

theorem constantCoeff_geoSeries (pair : Fin 3) (S : Ser (Vertex 5) K) :
    PowerSeries.constantCoeff (geoSeries pair S) =
      geoDirectionMap pair (PowerSeries.constantCoeff S) := by
  simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using coeff_geoSeries pair S 0

private theorem geo_base_delta (x : Fin 4 → K) (pair : Fin 4) (M : InitialVertex 4) :
    baseInit x (deltaRep pair M) = baseInit x M := by
  have hh := eval_deltaMap_layered x pair (X M : InitRing K)
  simpa only [deltaMap, rename_X, eval_X] using hh

/-- Every formal path in the nineteen-direction restriction lies on the actual Delta locus. -/
theorem geoSeries_regPath_delta (x : Fin 4 → K) (pair : Fin 3) (M : InitialVertex 4) :
    geoSeries pair (regPath (baseInit x) (deltaRep pair.succ M)) =
      geoSeries pair (regPath (baseInit x) M) := by
  simp [regPath, geoSeries, PowerSeries.mapAlgHom_apply, geoDirectionMap,
    geo_base_delta, geoDirectionIndex_delta]

/-- Restriction of Taylor expansion factors through polynomial restriction to Delta. -/
theorem geoSeries_taylor_delta (x : Fin 4 → K) (pair : Fin 3) (P : InitRing K) :
    geoSeries pair (taylor (baseInit x) (deltaMap pair.succ P)) =
      geoSeries pair (taylor (baseInit x) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [deltaMap, taylor]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p M hp =>
    simp only [map_mul, deltaMap, rename_X, taylor, aeval_X] at hp ⊢
    rw [geoSeries_regPath_delta, hp]

/-- Equal restricted lower polynomials give equal restricted series. -/
theorem geoSeries_taylor_eq (x : Fin 4 → K) (pair : Fin 3) {P R : InitRing K}
    (h : deltaMap pair.succ P = deltaMap pair.succ R) :
    geoSeries pair (taylor (baseInit x) P) = geoSeries pair (taylor (baseInit x) R) := by
  rw [← geoSeries_taylor_delta x pair P, ← geoSeries_taylor_delta x pair R, h]

/-- The paired lower slopes coincide on the full formal symmetric path. -/
theorem geoSeries_lowerA_pair {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x : Fin 4 → K) (pair : Fin 3) :
    geoSeries pair (regSA Q (baseInit x) pair.succ.castSucc) =
      geoSeries pair (regSA Q (baseInit x) pair.succ.succ) := by
  rw [← taylor_lowerA hMA, ← taylor_lowerA hMA]
  exact geoSeries_taylor_eq x pair (delta_lowerA_pair (polyFn Q) pair.succ)

/-- The paired lower constants coincide on the full formal symmetric path. -/
theorem geoSeries_lowerB_pair {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x : Fin 4 → K) (pair : Fin 3) :
    geoSeries pair (regSB Q (baseInit x) pair.succ.castSucc) =
      geoSeries pair (regSB Q (baseInit x) pair.succ.succ) := by
  rw [← taylor_lowerB hMA, ← taylor_lowerB hMA]
  exact geoSeries_taylor_eq x pair (delta_lowerB_pair (polyFn Q) pair.succ)

/-- Equality of the inverse slopes follows from their multiplicative identities. -/
theorem geoSeries_inverse_pair {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0) (pair : Fin 3) :
    geoSeries pair (regInv Q (baseInit x) pair.succ.castSucc) =
      geoSeries pair (regInv Q (baseInit x) pair.succ.succ) := by
  have hreg (m : Fin 5) : eval (lower4 (baseInit x) m) (pderiv top4V Q) ≠ 0 := by
    rw [(eval_layB_A_B hMA x m).1]
    exact hA
  have hc := congrArg (geoSeries pair)
    (regInv_mul Q (baseInit x) pair.succ.castSucc (hreg _))
  have hd := congrArg (geoSeries pair)
    (regInv_mul Q (baseInit x) pair.succ.succ (hreg _))
  simp only [map_mul, map_one] at hc hd
  rw [geoSeries_lowerA_pair hMA x pair] at hc
  linear_combination geoSeries pair (regInv Q (baseInit x) pair.succ.succ) * hc -
    geoSeries pair (regInv Q (baseInit x) pair.succ.castSucc) * hd

/-- The nonlinear upper profile is described by its folded finite coordinate codes. -/
theorem geoSeries_upper_code {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0) (pair : Fin 3) (r : Fin 15) :
    geoSeries pair (regUpSer Q (baseInit x) 0 (v4Low r)) =
      (geoUpperCode pair r).elim 0 (Sum.elim
        (fun M ↦ geoSeries pair (regPath (baseInit x) M))
        (fun m ↦ -geoSeries pair (regSB Q (baseInit x) m) *
          geoSeries pair (regInv Q (baseInit x) m))) := by
  unfold regUpSer geoUpperCode
  dsimp only
  split_ifs with hw hw4
  · simp only [Option.elim_some, Sum.elim_inl]
    exact (geoSeries_regPath_delta x pair _).symm
  · simp only [map_mul, map_neg, Option.elim_some, Sum.elim_inr, geoFaceRep]
    split_ifs with hm
    · rw [hm, geoSeries_lowerB_pair hMA x pair, geoSeries_inverse_pair hMA hA pair]
    · rfl
  · simp

/-- The layered upper point has equal coordinates on each target orbit. -/
theorem geo_upperPoint_project (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (pair : Fin 3) (r : Fin 15) :
    upperPoint Q x (v4Low (sigmaRows pair (sigmaProject pair r))) =
      upperPoint Q x (v4Low r) := by
  simp only [upperPoint, layU, topProfile]
  rw [sigmaProject_weight]

/-- The lower tuple used to witness nonzero target slope has the same target symmetry. -/
theorem geo_lowerPoint_project (x : Fin 4 → K) (pair : Fin 3) (r : Fin 15) :
    lower4 (baseInit x) 0 (v4Low (sigmaRows pair (sigmaProject pair r))) =
      lower4 (baseInit x) 0 (v4Low r) := by
  rw [show baseInit x = w3PerturbInit (x 0) (x 1) (x 2) (x 3) (0 : Edge5 → K) 0 by rfl]
  rw [lower4_w3PerturbInit_of_ne_top _ _ _ _ _ _ _ (v4Low_ne_top _),
    lower4_w3PerturbInit_of_ne_top _ _ _ _ _ _ _ (v4Low_ne_top _)]
  simp only [Pi.zero_apply, mul_zero, add_zero, topProfile]
  rw [sigmaProject_weight]

/-- Eleven independent output series of the nonlinear restricted upper map. -/
def geoRestrictedF (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (pair : Fin 3)
    (r : Fin 11) : Ser (Fin 19) K :=
  geoSeries pair (regF Q (baseInit x) (upperPoint Q x) 0 (sigmaRows pair r))

/-- Every output coordinate is the corresponding one of the eleven Sigma coordinates. -/
theorem geoRestrictedF_image {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0) (pair : Fin 3) (r : Fin 15) :
    geoSeries pair (regF Q (baseInit x) (upperPoint Q x) 0 r) =
      geoRestrictedF Q x pair (sigmaProject pair r) := by
  unfold geoRestrictedF regF
  simp only [map_sub, geoSeries, PowerSeries.mapAlgHom_apply, PowerSeries.map_C,
    geoDirectionMap, rename_C]
  change geoSeries pair (regUpSer Q (baseInit x) 0 (v4Low r)) - _ =
    geoSeries pair (regUpSer Q (baseInit x) 0 (v4Low (sigmaRows pair (sigmaProject pair r)))) - _
  rw [geoSeries_upper_code hMA hA, geoSeries_upper_code hMA hA, geoUpperCode_project,
    geo_upperPoint_project]

/-- The restricted differential in the nineteen independent Delta directions. -/
def geoRestrictedM (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (pair : Fin 3)
    (r : Fin 11) (j : Fin 19) : K :=
  ∑ S : Vertex 5, regM Q (baseInit x) 0 (sigmaRows pair r) S *
    if geoDirectionIndex pair S = j then 1 else 0

/-- Folding the variables of a linear form gives exactly the restricted differential. -/
theorem geoRestrictedM_linForm (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (pair : Fin 3) (r : Fin 11) :
    geoDirectionMap pair (linForm (regM Q (baseInit x) 0 (sigmaRows pair r))) =
      linForm (geoRestrictedM Q x pair r) := by
  apply MvPolynomial.funext
  intro w
  rw [geoDirectionMap, eval_rename, RegCascade.eval_linForm, RegCascade.eval_linForm]
  simp only [geoRestrictedM, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  simp [Function.comp_apply, mul_ite, ite_mul]

/-- Scalar action agrees with evaluation of the original differential on the folded path. -/
theorem geoRestrictedM_act (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (pair : Fin 3) (w : Fin 19 → K) (r : Fin 11) :
    RegCascade.act (geoRestrictedM Q x pair) w r =
      RegCascade.act (regM Q (baseInit x) 0) (fun S ↦ w (geoDirectionIndex pair S)) (sigmaRows pair r) := by
  have he := congrArg (eval w) (geoRestrictedM_linForm Q x pair r)
  simpa only [geoDirectionMap, eval_rename, RegCascade.eval_linForm, RegCascade.act,
    Function.comp_apply] using he.symm

/-- Zero coefficient of every restricted output series. -/
theorem constantCoeff_geoRestrictedF {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (hreg : ∀ m, eval (lower4 (baseInit x) m) (pderiv top4V Q) ≠ 0)
    (hU : ∀ i, S2T.upLimB (baseInit x) (lowVal Q (baseInit x)) i = upperPoint Q x)
    (pair : Fin 3) (r : Fin 11) :
    PowerSeries.constantCoeff (geoRestrictedF Q x pair r) = 0 := by
  rw [geoRestrictedF, constantCoeff_geoSeries, constantCoeff_regF hreg hU, map_zero]

/-- First coefficient of every restricted output series. -/
theorem coeff_one_geoRestrictedF {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (hreg : ∀ m, eval (lower4 (baseInit x) m) (pderiv top4V Q) ≠ 0)
    (pair : Fin 3) (r : Fin 11) :
    PowerSeries.coeff 1 (geoRestrictedF Q x pair r) = linForm (geoRestrictedM Q x pair r) := by
  rw [geoRestrictedF, coeff_geoSeries, coeff_one_regF hreg, geoRestrictedM_linForm]

/-- Uniform notation for the three already certified symmetric lifts. -/
def geoLift (pair : Fin 3) (g0 g2 : K) (w : Fin 11 → K) : Fin 26 → K :=
  match pair with
  | 0 => l3Lift12 g0 g2 w
  | 1 => l3Lift23 g0 g2 w
  | 2 => l3Lift34 g0 g2 w

theorem geoLift_delta (pair : Fin 3) (g0 g2 : K) (w : Fin 11 → K) :
    DeltaDirection pair.succ (geoLift pair g0 g2 w) := by
  fin_cases pair
  · exact l3Lift12_delta g0 g2 w
  · exact l3Lift23_delta g0 g2 w
  · exact l3Lift34_delta g0 g2 w

theorem geoLift_image (pair : Fin 3) (a1 g0 g2 : K) (hg0 : g0 ≠ 0) (w : Fin 11 → K) :
    tauMat (fun _ ↦ rl02Nu 0 0 0 0 0 a1 0 0 0 0 g0 g2) 0 *ᵥ
      geoLift pair g0 g2 w = sigmaEmbed pair w := by
  fin_cases pair
  · exact l3Lift12_image a1 g0 g2 hg0 w
  · exact l3Lift23_image a1 g0 g2 hg0 w
  · exact l3Lift34_image a1 g0 g2 hg0 w

/-- The restricted differential is onto, in exactly nineteen source directions. -/
theorem geoRestrictedM_onto {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    {a1 g0 g2 : K}
    (hG : ∀ η, restrictV4 (tauUp Q (baseInit x) η 0) =
      tauMat (fun _ ↦ rl02Nu 0 0 0 0 0 a1 0 0 0 0 g0 g2) 0 *ᵥ restrictV5 η)
    (hg0 : g0 ≠ 0) (pair : Fin 3) : Function.Surjective (RegCascade.act (geoRestrictedM Q x pair)) := by
  intro w
  let z : Fin 19 → K := fun j ↦ geoLift pair g0 g2 w (delta19Rep pair j)
  have hz : restrictV5 (fun S ↦ z (geoDirectionIndex pair S)) = geoLift pair g0 g2 w := by
    funext col
    simp only [restrictV5, z, geoDirectionIndex, v5InitIdx_v5Init, Option.getD_some,
      delta19Rep_index]
    exact geoLift_delta pair g0 g2 w col
  refine ⟨z, ?_⟩
  funext r
  rw [geoRestrictedM_act]
  have hh := hG (fun S ↦ z (geoDirectionIndex pair S))
  rw [hz, geoLift_image pair a1 g0 g2 hg0] at hh
  have he := congrFun (act_regM Q (baseInit x) 0 (fun S ↦ z (geoDirectionIndex pair S)))
    (sigmaRows pair r)
  rw [hh] at he
  exact he.trans (by rw [sigmaEmbed_project, sigmaProject_rows])

/-- Target slope restricted to the eleven independent symmetric coordinates. -/
def geoSigmaA (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (pair : Fin 3) :
    MvPolynomial (Fin 11) K := rename (sigmaProject pair) (centerA Q x)

/-- A lower layered witness proves that the restricted target slope is nonzero.
No assertion is made about the slope at the singular upper layered tuple. -/
theorem geoSigmaA_ne_zero {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0) (pair : Fin 3) :
    geoSigmaA Q x pair ≠ 0 := by
  intro hz
  let w : Fin 11 → K := fun r ↦
    lower4 (baseInit x) 0 (v4Low (sigmaRows pair r)) -
      upperPoint Q x (v4Low (sigmaRows pair r))
  have he := congrArg (eval w) hz
  rw [geoSigmaA, eval_rename, centerA, eval_regPsi, map_zero] at he
  have harg : ∀ v : Vertex 4, v ≠ top4V →
      (embedV4 (w ∘ sigmaProject pair) + upperPoint Q x) v = lower4 (baseInit x) 0 v := by
    intro v hv
    obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
    simp only [Pi.add_apply, embedV4_v4Low, Function.comp_apply, w]
    rw [geo_lowerPoint_project, geo_upperPoint_project]
    ring
  have heq := eval₂_eq_of_degreeOf_zero_bt (RingHom.id K)
    (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)) harg
  have hh : eval (lower4 (baseInit x) 0) (pderiv top4V Q) = 0 := heq.symm.trans he
  rw [(eval_layB_A_B hMA x 0).1] at hh
  exact hA hh

/-- Substitution through the nonlinear symmetric output commutes with target restriction. -/
theorem geoRestrictedF_aeval {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0) (pair : Fin 3)
    (P : MvPolynomial (Fin 15) K) :
    geoSeries pair (aeval (regF Q (baseInit x) (upperPoint Q x) 0) P) =
      aeval (geoRestrictedF Q x pair) (rename (sigmaProject pair) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p r hp =>
    simp only [map_mul, aeval_X, rename_X, hp]
    rw [geoRestrictedF_image hMA hA]

/-- Full L3 nonlinear nonvanishing on each of Delta_12, Delta_23, Delta_34. -/
theorem geo_l3_hatA_nonzero {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    {a1 g0 g2 : K}
    (hG : ∀ η, restrictV4 (tauUp Q (baseInit x) η 0) =
      tauMat (fun _ ↦ rl02Nu 0 0 0 0 0 a1 0 0 0 0 g0 g2) 0 *ᵥ restrictV5 η)
    (hg0 : g0 ≠ 0) (pair : Fin 3) : deltaMap pair.succ (hatA Q 0) ≠ 0 := by
  have hreg (m : Fin 5) : eval (lower4 (baseInit x) m) (pderiv top4V Q) ≠ 0 := by
    rw [(eval_layB_A_B hMA x m).1]
    exact hA
  have hU := upLimB_layB_eq_layU hMA hΔ hα hA
  let μ := geoSeries pair (chartMu Q (baseInit x) 0)
  have hμ : μ ≠ 0 := by
    intro hz
    have he := congrArg PowerSeries.constantCoeff hz
    change PowerSeries.constantCoeff (geoSeries pair (chartMu Q (baseInit x) 0)) = 0 at he
    rw [constantCoeff_geoSeries, constantCoeff_chartMu hMA] at he
    have he' := congrArg (eval (0 : Fin 19 → K)) he
    have hzA : eval x (allDegA Q) ^ 4 = 0 := by
      simpa only [geoDirectionMap, rename_C, eval_C, map_zero] using he'
    exact pow_ne_zero 4 hA hzA
  apply cleared_nonzero_of_onto
    ((geoSeries pair).toRingHom.comp (taylor (baseInit x)).toRingHom)
    (deltaMap pair.succ (hatA Q 0)) μ hμ (geoRestrictedF Q x pair)
    (constantCoeff_geoRestrictedF hreg hU pair) (geoRestrictedM Q x pair)
    (coeff_one_geoRestrictedF hreg pair) (geoRestrictedM_onto hG hg0 pair)
    (geoSigmaA_ne_zero hMA hA pair)
  change geoSeries pair (taylor (baseInit x) (deltaMap pair.succ (hatA Q 0))) = _
  rw [geoSeries_taylor_delta, (layered_taylor_clearing hMA hA hU).1 0, map_mul,
    geoRestrictedF_aeval hMA hA]
  rfl


/-! ## Concrete polynomial maps into the regular-function rings -/

/-- Private source values as elements of the actual target localization. -/
def chartLocalInverseValue (Q : MvPolynomial (Vertex 4) K) (face : Fin 5) :
    ChartIndex → TargetChartLocal Q face
  | Sum.inl r => algebraMap (ChartRing K) (TargetChartLocal Q face) (X (Sum.inl ⟨r.val, by omega⟩))
  | Sum.inr (Sum.inl q) =>
    -algebraMap (ChartRing K) (TargetChartLocal Q face) (chartC01 Q face q * chartLag q + chartC00 Q face q) *
      regularInv (target_den_isUnit Q face q)
  | Sum.inr (Sum.inr r) => algebraMap (ChartRing K) (TargetChartLocal Q face) (X (Sum.inr r))

/-- The inverse polynomial substitution has values in the concrete target local ring. -/
def chartLocalInverse (Q : MvPolynomial (Vertex 4) K) (face : Fin 5) :
    InitRing K →ₐ[K] TargetChartLocal Q face :=
  aeval (fun M ↦ chartLocalInverseValue Q face (chartIndex face ((v5InitIdx M.val).getD 0)))

/-- Forward target coordinates, using only the lower slopes inverted in the source ring. -/
def chartLocalForwardValue (Q : MvPolynomial (Vertex 4) K) (face : Fin 5) :
    (Fin 15 ⊕ Fin 11) → InitChartLocal Q face
  | Sum.inl r =>
    if h : r.val < 11 then
      algebraMap (InitRing K) (InitChartLocal Q face) (X (initialColumn (chartColumn face (Sum.inl ⟨r.val, h⟩))))
    else
      let q : Fin 4 := ⟨r.val - 11, by omega⟩;
      -algebraMap (InitRing K) (InitChartLocal Q face) (lowerB4 (polyFn Q) (face.succAbove q)) *
        regularInv (init_slope_isUnit Q face q)
  | Sum.inr r =>
    algebraMap (InitRing K) (InitChartLocal Q face) (X (initialColumn (chartColumn face (Sum.inr (Sum.inr r)))))

/-- Forward polynomial substitution into the concrete source localization. -/
def chartLocalForward (Q : MvPolynomial (Vertex 4) K) (face : Fin 5) :
    ChartRing K →ₐ[K] InitChartLocal Q face := aeval (chartLocalForwardValue Q face)

/-- The private formula is the ring-valued backward solve of its actual pencil. -/
theorem chartLocalInverseValue_private (Q : MvPolynomial (Vertex 4) K) (face : Fin 5)
    (q : Fin 4) :
    chartLocalInverseValue Q face (Sum.inr (Sum.inl q)) =
      regularPivot (algebraMap (ChartRing K) (TargetChartLocal Q face) (chartC11 Q face q))
        (algebraMap (ChartRing K) (TargetChartLocal Q face) (chartC10 Q face q))
        (algebraMap (ChartRing K) (TargetChartLocal Q face) (chartC01 Q face q))
        (algebraMap (ChartRing K) (TargetChartLocal Q face) (chartC00 Q face q))
        (algebraMap (ChartRing K) (TargetChartLocal Q face) (chartLag q))
        (by simpa only [chartSolveDen, map_add, map_mul] using target_den_isUnit Q face q) := by
  simp only [chartLocalInverseValue, regularPivot, chartSolveDen, map_add, map_mul, map_neg]

/-- The substituted lower slope is a unit as soon as its concrete coefficient identity
has been established; this is the scalar identity used by the nonlinear chart. -/
theorem chartLocalInverse_private_slope_isUnit (Q : MvPolynomial (Vertex 4) K)
    (face : Fin 5) (q : Fin 4) :
    IsUnit (algebraMap (ChartRing K) (TargetChartLocal Q face) (chartC11 Q face q) *
      chartLocalInverseValue Q face (Sum.inr (Sum.inl q)) +
      algebraMap (ChartRing K) (TargetChartLocal Q face) (chartC01 Q face q)) := by
  rw [chartLocalInverseValue_private]
  apply regularPivot_slope_isUnit
  simpa only [chartSolveDet, map_sub, map_mul] using target_det_isUnit Q face q

/-- Pointwise specialization of the actual localized private solve. -/
theorem targetAtPoint_private (Q : MvPolynomial (Vertex 4) K) (face : Fin 5)
    (w : (Fin 15 ⊕ Fin 11) → K) (hw : eval w (targetChartDen Q face) ≠ 0) (q : Fin 4) :
    targetAtPoint Q face w hw (chartLocalInverseValue Q face (Sum.inr (Sum.inl q))) =
      -(eval w (chartC01 Q face q) * w (Sum.inl ⟨q.val + 11, by omega⟩) +
        eval w (chartC00 Q face q)) / eval w (chartSolveDen Q face q) := by
  rw [chartLocalInverseValue, map_mul, map_neg, targetAtPoint_algebraMap,
    map_regularInv, targetAtPoint_algebraMap]
  simp only [map_add, map_mul, chartLag, eval_X, div_eq_mul_inv]

/-- A map in the backward direction extends to the source localization once its
explicit source product is a unit. This hypothesis is the concrete chart equation to prove. -/
def chartInverseLift (Q : MvPolynomial (Vertex 4) K) (face : Fin 5)
    (h : IsUnit (chartLocalInverse Q face (initChartDen Q face))) :
    InitChartLocal Q face →+* TargetChartLocal Q face :=
  IsLocalization.Away.lift (initChartDen Q face)
    (g := (chartLocalInverse Q face).toRingHom) h

/-- The analogous forward extension uses exactly the concrete target product. -/
def chartForwardLift (Q : MvPolynomial (Vertex 4) K) (face : Fin 5)
    (h : IsUnit (chartLocalForward Q face (targetChartDen Q face))) :
    TargetChartLocal Q face →+* InitChartLocal Q face :=
  IsLocalization.Away.lift (targetChartDen Q face)
    (g := (chartLocalForward Q face).toRingHom) h


/-- Full BHCC support supplies the degree-one private slot needed by the generic companion. -/
theorem bhcc_delta01_generic_privateDisc_ne_zero [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly Q) :
    deltaMap 0 (initPrivateDisc Q 2 0) ≠ 0 := by
  have hcan := (IntegrableSystems.BHCC.GlobalO1.allDegCandidate_of_isBHCCPoly h).1
  exact delta01_generic_privateDisc_ne_zero hcan.multiAffine hcan.irreducible
    (h.degreeOf_eq_one (lagW3 1)) (h.degreeOf_eq_one top4V)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.UnitLinks
