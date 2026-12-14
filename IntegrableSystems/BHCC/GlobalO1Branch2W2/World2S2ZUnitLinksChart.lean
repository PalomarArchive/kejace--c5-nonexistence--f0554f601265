/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZUnitLinks
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZUnitLinksL3Cert
public import IntegrableSystems.BHCC.Quadric.OneStepSetup
public import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Concrete Taylor clearing and private-coordinate algebra

Uncompiled scratch draft. The Taylor construction below uses the actual `regSA`, `regSB`
and `regUpSer`, rather than an assumed clearing identity. The ring chart and symmetric
lifting obligations are tracked separately in DESIGN_CHART.md.
-/

@[expose] public section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.UnitLinks

open MvPolynomial IntegrableSystems.Cube
open Function (update update_of_ne)
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.RegCascade (Ser)
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T (upLimB)

variable {K : Type*} [Field K] [Infinite K]

/-- Product of precisely the four lower slopes used by face `i`. -/
def chartMu (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (i : Fin 5) :
    Ser (Vertex 5) K :=
  ∏ m ∈ Finset.univ.erase i, regSA Q b m

private theorem taylor_homog (b : InitialData 4 K)
    (Q : (Vertex 4 → K) → K) (n d : Vertex 4 → InitRing K) :
    taylor b (homog4 Q n d) =
      homog4 Q (fun v ↦ taylor b (n v)) (fun v ↦ taylor b (d v)) := by
  have hC (a : K) : taylor b (C a) = algebraMap K (Ser (Vertex 5) K) a :=
    (taylor b).commutes a
  simp only [homog4, map_sum, map_mul, map_prod, map_sub,
    MvPolynomial.algebraMap_eq, hC]

private theorem regLin_top (b : InitialData 4 K) (m : Fin 5) : regLin b m top4V = 0 := by
  simp [regLin, lower4, regLowEta, ext0, weight_insertNth_false_top]

private theorem taylor_lowerVec (b : InitialData 4 K) (m : Fin 5)
    (t : InitRing K) :
    (fun v ↦ taylor b (lowerVec4 t m v)) = update (regLin b m) top4V (taylor b t) := by
  funext v
  by_cases hv : v = top4V
  · subst v
    simp [lowerVec4, weight_insertNth_false_top]
  · simp [lowerVec4, lower4_of_ne_top m hv, regLin, regLowEta, lower4, ext0, hv, taylor, regPath]

private theorem algebraMap_regCK : algebraMap K (Ser (Vertex 5) K) = regCK := by
  ext a
  simp [PowerSeries.algebraMap_apply, regCK, MvPolynomial.algebraMap_eq]

/-- Taylor expansion of the actual lower constant polynomial. -/
theorem taylor_lowerB {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (b : InitialData 4 K) (m : Fin 5) :
    taylor b (lowerB4 (polyFn Q) m) = regSB Q b m := by
  rw [lowerB4, taylor_homog, taylor_lowerVec]
  have hone : (fun v : Vertex 4 ↦ taylor b ((1 : Vertex 4 → InitRing K) v)) = 1 := by
    funext v
    simp
  rw [hone, map_zero, homog4_eq_eval₂ hMA]
  rw [algebraMap_regCK, regSB, eval₂_killVarBT]

/-- Taylor expansion of the actual lower slope polynomial. -/
theorem taylor_lowerA {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (b : InitialData 4 K) (m : Fin 5) :
    taylor b (lowerA4 (polyFn Q) m) = regSA Q b m := by
  rw [lowerA4, map_sub, taylor_homog, taylor_lowerVec, taylor_lowerB hMA]
  have hone : (fun v : Vertex 4 ↦ taylor b ((1 : Vertex 4 → InitRing K) v)) = 1 := by
    funext v
    simp
  rw [hone, map_one, regSB, ← algebraMap_regCK, eval₂_killVarBT]
  change homog4 (polyFn Q) (update (regLin b m) top4V 1) 1 -
      eval₂ (algebraMap K (Ser (Vertex 5) K)) (update (regLin b m) top4V 0) Q = _
  rw [← homog4_eq_eval₂ hMA, homog4_slope_eq_eval₂ hMA, algebraMap_regCK]
  rfl

/-- Boolean denominator pairs contain one lower slope for each `m ≠ i`, and no others. -/
theorem upper_den_prod (Q : (Vertex 4 → K) → K) (i : Fin 5) :
    (∏ v : Vertex 4, upperD4 Q 1 i v) =
      ∏ m ∈ Finset.univ.erase i, lowerA4 Q m := by
  classical
  let S := Finset.univ.filter fun v : Vertex 4 ↦ weight (Fin.insertNth i true v) = 4
  have hprod : (∏ v : Vertex 4, upperD4 Q 1 i v) = ∏ v ∈ S, upperD4 Q 1 i v := by
    symm
    apply Finset.prod_subset (Finset.subset_univ S)
    intro v _ hv
    have h4 : weight (Fin.insertNth i true v) ≠ 4 := by simpa [S] using hv
    simp [upperD4, h4]
  rw [hprod]
  refine Finset.prod_bij (fun v _ ↦ missCoord (Fin.insertNth i true v)) ?_ ?_ ?_ ?_
  · intro v hv
    have h4 : weight (Fin.insertNth i true v) = 4 := (Finset.mem_filter.mp hv).2
    have hne : missCoord (Fin.insertNth i true v) ≠ i := by
      intro he
      have hf := missCoord_false (Fin.insertNth i true v) h4
      rw [he, Fin.insertNth_apply_same] at hf
      exact Bool.noConfusion hf
    exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  · intro v hv w hw he
    have hv4 := (Finset.mem_filter.mp hv).2
    have hw4 := (Finset.mem_filter.mp hw).2
    have heq : (Fin.insertNth i true v : Vertex 5) = Fin.insertNth i true w := by
      rw [eq_insertNth_missCoord _ hv4, eq_insertNth_missCoord _ hw4, he]
    have hh := congrArg (Fin.removeNth i) heq
    simpa using hh
  · intro m hm
    have hmi : m ≠ i := (Finset.mem_erase.mp hm).1
    obtain ⟨q, hq⟩ := Fin.exists_succAbove_eq hmi
    refine ⟨lagW3 q, ?_, ?_⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [weight_insertNth_true_eq4_iff]
      exact OneStep.weight_lagW3 q
    · rw [missCoord_insertNth_true_lagW3, hq]
  · intro v hv
    have h4 := (Finset.mem_filter.mp hv).2
    simp [upperD4, h4]

/-- The homogeneous denominator product becomes the prescribed four-slope series. -/
theorem taylor_upper_den_prod {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (b : InitialData 4 K) (i : Fin 5) :
    (∏ v : Vertex 4, taylor b (upperD4 (polyFn Q) 1 i v)) = chartMu Q b i := by
  rw [← map_prod, upper_den_prod, map_prod]
  simp only [map_prod, taylor_lowerA hMA, chartMu]

private theorem upper_top_weight (i : Fin 5) :
    ¬ weight (Fin.insertNth i true top4V : Vertex 5) < 4 ∧
      weight (Fin.insertNth i true top4V : Vertex 5) ≠ 4 := by
  rw [insertNth_true_top4, weight_top5]
  omega

private theorem taylor_upper_scaled {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (b : InitialData 4 K) (hreg : ∀ m, eval (lower4 b m) (pderiv top4V Q) ≠ 0)
    (i : Fin 5) (t : Ser (Vertex 5) K) (v : Vertex 4) :
    (if v = top4V then t else taylor b (upperN4 (polyFn Q) 0 i v)) =
      taylor b (upperD4 (polyFn Q) 1 i v) * update (regUpSer Q b i) top4V t v := by
  by_cases hv : v = top4V
  · subst v
    simp [upperD4, (upper_top_weight i).1, (upper_top_weight i).2]
  · simp only [hv, ite_false, update_of_ne hv]
    unfold upperN4 upperD4 regUpSer
    rcases AffineSource.upper_weight i ⟨v, hv⟩ with hw | hw
    · dsimp only at hw
      simp [hw, taylor]
    · dsimp only at hw
      have hnot : ¬ weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
      rw [dif_neg hnot, if_pos hw, if_neg hnot, if_pos hw, dif_neg hnot, if_pos hw,
        map_neg, taylor_lowerB hMA, taylor_lowerA hMA]
      have hi := regInv_mul Q b (missCoord (Fin.insertNth i true v)) (hreg _)
      linear_combination regSB Q b (missCoord (Fin.insertNth i true v)) * hi

/-- Concrete clearing for B along arbitrary regular initial data. -/
theorem taylor_hatB {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (b : InitialData 4 K) (hreg : ∀ m, eval (lower4 b m) (pderiv top4V Q) ≠ 0)
    (i : Fin 5) :
    taylor b (hatB Q i) = chartMu Q b i * aeval (regUpSer Q b i) (killVarBT top4V Q) := by
  rw [hatB, upperB4, taylor_homog]
  have hn : (fun v ↦ taylor b (upperN4 (polyFn Q) 0 i v)) =
      fun v ↦ taylor b (upperD4 (polyFn Q) 1 i v) * regUpSer Q b i v := by
    funext v
    have h := taylor_upper_scaled hMA b hreg i 0 v
    by_cases hv : v = top4V
    · subst v
      simp [upperN4, regUpSer, (upper_top_weight i).1, (upper_top_weight i).2]
    · simpa [hv] using h
  rw [hn]
  have hm := homog4_mul (polyFn Q) (fun v ↦ taylor b (upperD4 (polyFn Q) 1 i v))
    (regUpSer Q b i) 1
  simp only [Pi.one_apply, mul_one] at hm
  rw [hm, taylor_upper_den_prod hMA, homog4_eq_eval₂ hMA]
  change _ = chartMu Q b i * eval₂ _ _ (killVarBT top4V Q)
  rw [eval₂_killVarBT]
  congr 2
  funext v
  by_cases hv : v = top4V
  · subst v
    simp [regUpSer_top]
  · simp [hv]

/-- Concrete clearing for A, including the homogeneous top pair `(1,0)`. -/
theorem taylor_hatA {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (b : InitialData 4 K) (hreg : ∀ m, eval (lower4 b m) (pderiv top4V Q) ≠ 0)
    (i : Fin 5) :
    taylor b (hatA Q i) = chartMu Q b i * aeval (regUpSer Q b i) (pderiv top4V Q) := by
  rw [hatA, upperA4, taylor_homog]
  have hn : (fun v ↦ taylor b (upperN4 (polyFn Q) 1 i v)) =
      update (fun v ↦ taylor b (upperN4 (polyFn Q) 0 i v)) top4V 1 := by
    funext v
    by_cases hv : v = top4V
    · subst v
      simp [upperN4, (upper_top_weight i).1, (upper_top_weight i).2]
    · simp only [update_of_ne hv, upperN4]
      rcases AffineSource.upper_weight i ⟨v, hv⟩ with hw | hw <;>
        (dsimp only at hw; simp [hw])
  have hd : (fun v ↦ taylor b (upperD4 (polyFn Q) 0 i v)) =
      update (fun v ↦ taylor b (upperD4 (polyFn Q) 1 i v)) top4V 0 := by
    funext v
    by_cases hv : v = top4V
    · subst v
      simp [upperD4, (upper_top_weight i).1, (upper_top_weight i).2]
    · simp only [update_of_ne hv, upperD4]
      rcases AffineSource.upper_weight i ⟨v, hv⟩ with hw | hw <;>
        (dsimp only at hw; simp [hw])
  rw [hn, hd, homog4_update_top, one_mul, zero_sub]
  have hfun (t : Ser (Vertex 5) K) :
      update (fun v ↦ taylor b (upperN4 (polyFn Q) 0 i v)) top4V t =
        fun v ↦ taylor b (upperD4 (polyFn Q) 1 i v) *
          update (regUpSer Q b i) top4V t v := by
    funext v
    have hh := taylor_upper_scaled hMA b hreg i t v
    by_cases hv : v = top4V <;> simpa [hv] using hh
  have hd1 : update (fun v ↦ taylor b (upperD4 (polyFn Q) 1 i v)) top4V 1 =
      fun v ↦ taylor b (upperD4 (polyFn Q) 1 i v) := by
    funext v
    by_cases hv : v = top4V
    · subst v
      simp [upperD4, (upper_top_weight i).1, (upper_top_weight i).2]
    · simp [hv]
  rw [hd1, hfun 1, hfun 0]
  have hm1 := homog4_mul (polyFn Q) (fun v ↦ taylor b (upperD4 (polyFn Q) 1 i v))
    (update (regUpSer Q b i) top4V 1) 1
  have hm0 := homog4_mul (polyFn Q) (fun v ↦ taylor b (upperD4 (polyFn Q) 1 i v))
    (update (regUpSer Q b i) top4V 0) 1
  simp only [Pi.one_apply, mul_one] at hm1 hm0
  rw [hm1, hm0, taylor_upper_den_prod hMA]
  have hs := homog4_slope_eq_eval₂ hMA (regUpSer Q b i)
  change chartMu Q b i * _ + -1 * (chartMu Q b i * _) = chartMu Q b i * _
  change _ = chartMu Q b i * eval₂ (algebraMap K (Ser (Vertex 5) K))
    (regUpSer Q b i) (pderiv top4V Q)
  rw [← hs]
  ring

/-- At a layered point all four factors have the same nonzero scalar constant. -/
theorem constantCoeff_chartMu {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x : Fin 4 → K) (i : Fin 5) :
    PowerSeries.constantCoeff (chartMu Q (baseInit x) i) = C ((eval x (allDegA Q)) ^ 4) := by
  simp only [chartMu, map_prod, constantCoeff_regSA]
  have he (m : Fin 5) : eval (lower4 (baseInit x) m) (pderiv top4V Q) =
      eval x (allDegA Q) := (eval_layB_A_B hMA x m).1
  simp only [he]
  simp

/-- The requested Taylor fields in the coordinates used by `PointData`. -/
theorem layered_taylor_clearing {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    {x : Fin 4 → K} (hAx : eval x (allDegA Q) ≠ 0)
    (hU : ∀ i, upLimB (baseInit x) (lowVal Q (baseInit x)) i = upperPoint Q x) :
    (∀ i, taylor (baseInit x) (hatA Q i) = chartMu Q (baseInit x) i *
      aeval (regF Q (baseInit x) (upperPoint Q x) i) (centerA Q x)) ∧
    (∀ i, taylor (baseInit x) (hatB Q i) = chartMu Q (baseInit x) i *
      aeval (regF Q (baseInit x) (upperPoint Q x) i) (centerB Q x)) := by
  have hreg (m : Fin 5) : eval (lower4 (baseInit x) m) (pderiv top4V Q) ≠ 0 := by
    rw [(eval_layB_A_B hMA x m).1]
    exact hAx
  constructor
  · intro i
    rw [centerA, aeval_regF_regPsi hU]
    exact taylor_hatA hMA _ hreg i
  · intro i
    rw [centerB, aeval_regF_regPsi hU]
    exact taylor_hatB hMA _ hreg i

/-- The mixed two-slot determinant, with the private-solve sign convention. -/
def privateDisc (Q : MvPolynomial (Vertex 4) K) (u t : Vertex 4) :
    MvPolynomial (Vertex 4) K :=
  pderiv u Q * pderiv t Q - Q * pderiv u (pderiv t Q)

/-- Lemma 3.1: irreducibility and degree one in the two slots exclude a zero determinant.
The argument uses primality and degree, without a resultant or a Bezout identity. -/
theorem privateDisc_ne_zero {Q : MvPolynomial (Vertex 4) K} (hI : Irreducible Q)
    {u t : Vertex 4} (hu : Q.degreeOf u = 1) (ht : Q.degreeOf t = 1) :
    privateDisc Q u t ≠ 0 := by
  have hp (v : Vertex 4) (hv : Q.degreeOf v = 1) : pderiv v Q ≠ 0 := by
    intro hz
    have hq := eq_killVarBT_add_X_mul_pderiv (v := v) (le_of_eq hv)
    rw [hz, mul_zero, add_zero] at hq
    have hd := degreeOf_killVarBT_self v Q
    rw [← hq, hv] at hd
    exact Nat.one_ne_zero hd
  have hn (v : Vertex 4) (hv : Q.degreeOf v = 1) : ¬ Q ∣ pderiv v Q := by
    rintro ⟨r, hr⟩
    have hr0 : r ≠ 0 := right_ne_zero_of_mul (hr ▸ hp v hv)
    have hd := degreeOf_pderiv_self_eq_zero_bt (le_of_eq hv)
    rw [hr, degreeOf_mul_eq hI.ne_zero hr0, hv] at hd
    omega
  intro hz
  have he := sub_eq_zero.mp hz
  have hdiv : Q ∣ pderiv u Q * pderiv t Q := ⟨pderiv u (pderiv t Q), he⟩
  rcases hI.prime.dvd_or_dvd hdiv with hd | hd
  · exact hn u hu hd
  · exact hn t ht hd

/-- Value of the determinant at a lower solution in normalized gradient coordinates. -/
theorem eval_privateDisc {Q : MvPolynomial (Vertex 4) K} {u t : Vertex 4}
    (y : Vertex 4 → K) (g a : K) (hQ : eval y Q = 0)
    (ht : eval y (pderiv t Q) = a) (hu : eval y (pderiv u Q) = -g * a) :
    eval y (privateDisc Q u t) = -g * a ^ 2 := by
  simp only [privateDisc, map_sub, map_mul, hQ, ht, hu, zero_mul, sub_zero]
  ring

/-! ## Relative primality through free variables and localization -/

/-- Adjoining any family of free variables preserves relative primality.
This uses the constant-divisor theorem, not a Bezout identity. -/
theorem isRelPrime_adjoin {R ν : Type*} [CommRing R] [IsDomain R]
    {A B : R} (hA : A ≠ 0) (hcop : IsRelPrime A B) :
    IsRelPrime (C A : MvPolynomial ν R) (C B) := by
  intro d hdA hdB
  obtain ⟨r, hrA, rfl⟩ := (MvPolynomial.dvd_C_iff_exists hA).mp hdA
  have hrB : r ∣ B := by
    have hh := map_dvd (MvPolynomial.eval (0 : ν → R)) hdB
    simpa only [MvPolynomial.eval_C] using hh
  exact (hcop hrA hrB).map (C : R →+* MvPolynomial ν R)

/-- Localization preserves relative primality in a UFD. The sole nonzero-image
hypothesis excludes a collapsed localization and is automatic for the chart rings. -/
theorem isRelPrime_localize {R S : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [CommRing S] (M : Submonoid R) [Algebra R S]
    [IsLocalization M S] {A B : R} (hA : algebraMap R S A ≠ 0)
    (hcop : IsRelPrime A B) :
    IsRelPrime (algebraMap R S A) (algebraMap R S B) := by
  let f := IsLocalization.toLocalizationMap M S
  change f A ≠ 0 at hA
  have hcommon : ∀ r : R, f r ∣ f A → f r ∣ f B → IsUnit (f r) := by
    intro r
    induction r using WfDvdMonoid.induction_on_irreducible with
    | zero =>
      intro hdA _
      exact (hA (eq_zero_of_zero_dvd (by simpa only [map_zero] using hdA))).elim
    | unit r hr =>
      intro _ _
      exact hr.map f
    | mul r p _ hp ih =>
      intro hdA hdB
      rw [map_mul] at hdA hdB
      have hpA : f p ∣ f A := (dvd_mul_right (f p) (f r)).trans hdA
      have hpB : f p ∣ f B := (dvd_mul_right (f p) (f r)).trans hdB
      have hrA : f r ∣ f A := (dvd_mul_left (f r) (f p)).trans hdA
      have hrB : f r ∣ f B := (dvd_mul_left (f r) (f p)).trans hdB
      have hpu : IsUnit (f p) := by
        by_contra hnu
        have hdesc (T : R) (hd : f p ∣ f T) : p ∣ T := by
          obtain ⟨m, hm, hd⟩ := f.map_dvd_map.mp hd
          rcases hp.prime.dvd_or_dvd hd with hpm | hpT
          · exact (hnu (isUnit_of_dvd_unit (map_dvd f hpm)
              (f.map_units ⟨m, hm⟩))).elim
          · exact hpT
        exact hp.not_isUnit (hcop (hdesc A hpA) (hdesc B hpB))
      simpa only [map_mul] using hpu.mul (ih hrA hrB)
  intro d hdA hdB
  obtain ⟨⟨r, m⟩, he⟩ := f.surj d
  have hrA : f r ∣ f A := by
    rw [← he]
    exact (f.map_units m).mul_right_dvd.mpr hdA
  have hrB : f r ∣ f B := by
    rw [← he]
    exact (f.map_units m).mul_right_dvd.mpr hdB
  have hu : IsUnit (d * f m) := by
    rw [he]
    exact hcommon r hrA hrB
  exact isUnit_of_mul_isUnit_left hu

/-- The exact two-step preservation needed for the `15 + 11` chart target. -/
theorem isRelPrime_adjoin_localize {R S ν : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid (MvPolynomial ν R)] [CommRing S]
    (M : Submonoid (MvPolynomial ν R)) [Algebra (MvPolynomial ν R) S]
    [IsLocalization M S] {A B : R} (hA : A ≠ 0)
    (himage : algebraMap (MvPolynomial ν R) S (C A) ≠ 0) (hcop : IsRelPrime A B) :
    IsRelPrime (algebraMap (MvPolynomial ν R) S (C A))
      (algebraMap (MvPolynomial ν R) S (C B)) :=
  isRelPrime_localize M himage (isRelPrime_adjoin hA hcop)

/-! ## The actual private discriminants and the normalized gradient -/

/-- The determinant is independent of the top coordinate. -/
theorem privateDisc_eq_free {Q : MvPolynomial (Vertex 4) K}
    (ht : Q.degreeOf top4V ≤ 1) {u : Vertex 4} (hu : u ≠ top4V) :
    privateDisc Q u top4V =
      pderiv u (killVarBT top4V Q) * pderiv top4V Q -
        killVarBT top4V Q * pderiv u (pderiv top4V Q) := by
  have hQ := eq_killVarBT_add_X_mul_pderiv (v := top4V) ht
  have hDu := congrArg (pderiv u) hQ
  simp only [map_add, Derivation.leibniz, pderiv_X, smul_eq_mul] at hDu
  simp [hu, Ne.symm hu] at hDu
  unfold privateDisc
  linear_combination pderiv top4V Q * hDu - pderiv u (pderiv top4V Q) * hQ

/-- Exact determinant value, directly in the project's `lowGrad` coordinates. -/
theorem eval_privateDisc_lowGrad {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (b : InitialData 4 K) (m : Fin 5) (r : Fin 15)
    (hA : eval (lower4 b m) (pderiv top4V Q) ≠ 0) :
    eval (lower4 b m) (privateDisc Q (v4Low r) top4V) =
      -lowGrad Q b m r * eval (lower4 b m) (pderiv top4V Q) ^ 2 := by
  rw [privateDisc_eq_free (hMA top4V) (v4Low_ne_top r)]
  simp only [map_sub, map_mul, lowGrad]
  field_simp [hA]

/-- At the layered point the private determinant is precisely `-g_q A^2`. -/
theorem eval_privateDisc_layered {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (m : Fin 5) (q : Fin 4) :
    eval (lower4 (baseInit x) m) (privateDisc Q (lagW3 q) top4V) =
      -normG Q x q * eval x (allDegA Q) ^ 2 := by
  have hr : eval (lower4 (baseInit x) m) (pderiv top4V Q) ≠ 0 := by
    rw [(eval_layB_A_B hMA x m).1]
    exact hA
  have hh := eval_privateDisc_lowGrad hMA (baseInit x) m ⟨q.val + 11, by omega⟩ hr
  rw [v4Low_lagW3, lowGrad_layB_eq hMA hΔ hα hA, v4Low_lagW3,
    (eval_layB_A_B hMA x m).1] at hh
  exact hh

/-- All four private determinants for face 0 are regular at the layered source. -/
theorem face_zero_private_denominators {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg0 : normG Q x 0 ≠ 0) :
    ∀ m : Fin 5, m ≠ 0 →
      eval (lower4 (baseInit x) m)
        (privateDisc Q (lagW3 (lagIndex m 0)) top4V) ≠ 0 := by
  intro m hm
  have hi : lagIndex m 0 = 0 := by fin_cases m <;> simp_all [lagIndex]
  rw [hi, eval_privateDisc_layered hMA hΔ hα hA]
  exact mul_ne_zero (neg_ne_zero.mpr hg0) (pow_ne_zero 2 hA)

/-! ## Explicit 26-coordinate partition for every anchor face -/

/-- Eleven direct values, four private triples, and eleven free fibre values. -/
abbrev ChartIndex := Fin 11 ⊕ (Fin 4 ⊕ Fin 11)

/-- Column of an initial value in the project's fixed enumeration. -/
def chartColumn (face : Fin 5) : ChartIndex → Fin 26
  | Sum.inl r => tauLowCol face r
  | Sum.inr (Sum.inl q) => tauW3Col face ⟨q.val + 11, by omega⟩
  | Sum.inr (Sum.inr r) => tauW3Col face ⟨r.val, by omega⟩

/-- The explicit inverse classification of an initial column.
The fallback values are unreachable on the 26 initial columns. -/
def chartIndex (face : Fin 5) (col : Fin 26) : ChartIndex :=
  let n := ((v4LowIdx (Fin.removeNth face (v5Init col))).getD 0).val
  if v5Init col face then
    Sum.inl (if h : n < 11 then ⟨n, h⟩ else 0)
  else if h : n < 11 then Sum.inr (Sum.inr ⟨n, h⟩)
  else if h : n - 11 < 4 then Sum.inr (Sum.inl ⟨n - 11, h⟩)
  else Sum.inl 0

theorem chartIndex_column : ∀ face : Fin 5, ∀ r : ChartIndex,
    chartIndex face (chartColumn face r) = r := by decide

theorem chartColumn_index : ∀ face : Fin 5, ∀ col : Fin 26,
    chartColumn face (chartIndex face col) = col := by decide

/-- The complete finite coordinate permutation, retaining every fibre variable. -/
def chartCoordinateEquiv (face : Fin 5) : ChartIndex ≃ Fin 26 where
  toFun := chartColumn face
  invFun := chartIndex face
  left_inv := chartIndex_column face
  right_inv := chartColumn_index face

/-- The private value labelled `q` is `[5] \ {face, face.succAbove q}`. -/
theorem chartColumn_private : ∀ face : Fin 5, ∀ q : Fin 4,
    v5Init (chartColumn face (Sum.inr (Sum.inl q))) =
      fun k ↦ if k = face ∨ k = face.succAbove q then false else true := by decide

/-- The private value is the correct lag slot of its companion lower face. -/
theorem chartColumn_private_lower : ∀ face : Fin 5, ∀ q : Fin 4,
    v5Init (chartColumn face (Sum.inr (Sum.inl q))) =
      Fin.insertNth (face.succAbove q) false
        (lagW3 (lagIndex (face.succAbove q) face)) := by decide

/-! ## Concrete polynomial coefficient families and rational chart maps

These maps retain all eleven fibre coordinates. Their definitions are concrete, but the
localization inverse identities are not asserted below: those remain formalization obligations.
-/

/-- Fifteen target coordinates and eleven free fibre coordinates. -/
abbrev ChartRing (K : Type*) [Field K] := MvPolynomial (Fin 15 ⊕ Fin 11) K

/-- Regroup the target ring as eleven free variables over the fifteen-slot ring. -/
def chartFibreEquiv : ChartRing K ≃ₐ[K] MvPolynomial (Fin 11) (MvPolynomial (Fin 15) K) :=
  (renameEquiv K (Equiv.sumComm (Fin 15) (Fin 11))).trans
    (sumAlgEquiv K (Fin 11) (Fin 15))

/-- The fifteen target variables become coefficients under the regrouping. -/
theorem chartFibreEquiv_target (P : MvPolynomial (Fin 15) K) :
    chartFibreEquiv (rename Sum.inl P) = C P := by
  have hX (r : Fin 15) : chartFibreEquiv (K := K) (X (Sum.inl r)) = C (X r) := by
    change sumAlgEquiv K (Fin 11) (Fin 15)
      (rename (Equiv.sumComm (Fin 15) (Fin 11)) (X (Sum.inl r))) = C (X r)
    rw [rename_X]
    exact sumAlgEquiv_X_inr K (Fin 11) (Fin 15) r
  have hC (a : K) : chartFibreEquiv (C a) = C (C a) := by
    have hh := (chartFibreEquiv (K := K)).commutes a
    simpa only [MvPolynomial.algebraMap_apply, MvPolynomial.algebraMap_eq] using hh
  induction P using MvPolynomial.induction_on with
  | C a => simpa only [rename_C] using hC a
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P r hP => simp only [map_mul, rename_X, hX, hP]

/-- Relative primality in the concrete `15 + 11` polynomial ring. -/
theorem isRelPrime_chart_target {A B : MvPolynomial (Fin 15) K}
    (hA : A ≠ 0) (hcop : IsRelPrime A B) :
    IsRelPrime (rename Sum.inl A : ChartRing K) (rename Sum.inl B) := by
  intro d hdA hdB
  have hAd := map_dvd (chartFibreEquiv (K := K)) hdA
  have hBd := map_dvd (chartFibreEquiv (K := K)) hdB
  rw [chartFibreEquiv_target] at hAd hBd
  have hu := (isRelPrime_adjoin (ν := Fin 11) hA hcop) hAd hBd
  have hh := hu.map (chartFibreEquiv (K := K)).symm.toRingHom
  change IsUnit ((chartFibreEquiv (K := K)).symm (chartFibreEquiv d)) at hh
  simpa only [AlgEquiv.symm_apply_apply] using hh

/-- The initial vertex belonging to a column of the fixed enumeration. -/
def initialColumn (col : Fin 26) : InitialVertex 4 := ⟨v5Init col, wt_v5Init_lt4 col⟩

/-- Set the four private source values to zero, keeping the other 22 coordinates free. -/
def chartBaseValue : ChartIndex → ChartRing K
  | Sum.inl r => X (Sum.inl ⟨r.val, by omega⟩)
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr r) => X (Sum.inr r)

/-- The companion lower profile over the retained-coordinate polynomial ring. -/
def chartLowerBase (face : Fin 5) (q : Fin 4) (v : Vertex 4) : ChartRing K :=
  match v5InitIdx (Fin.insertNth (face.succAbove q) false v) with
  | none => 0
  | some col => chartBaseValue (chartIndex face col)

/-- Coefficient of `private * top` in a companion lower face. -/
def chartC11 (Q : MvPolynomial (Vertex 4) K) (face : Fin 5) (q : Fin 4) : ChartRing K :=
  eval₂ C (chartLowerBase face q)
    (pderiv (lagW3 (lagIndex (face.succAbove q) face)) (pderiv top4V Q))

/-- Coefficient of `private` in a companion lower face with top zero. -/
def chartC10 (Q : MvPolynomial (Vertex 4) K) (face : Fin 5) (q : Fin 4) : ChartRing K :=
  eval₂ C (chartLowerBase face q)
    (pderiv (lagW3 (lagIndex (face.succAbove q) face)) (killVarBT top4V Q))

/-- Coefficient of `top` in a companion lower face with private value zero. -/
def chartC01 (Q : MvPolynomial (Vertex 4) K) (face : Fin 5) (q : Fin 4) : ChartRing K :=
  eval₂ C (chartLowerBase face q) (pderiv top4V Q)

/-- Constant coefficient of the companion lower pencil. -/
def chartC00 (Q : MvPolynomial (Vertex 4) K) (face : Fin 5) (q : Fin 4) : ChartRing K :=
  eval₂ C (chartLowerBase face q) (killVarBT top4V Q)

/-- The target lag corresponding to the companion `face.succAbove q`. -/
def chartLag (q : Fin 4) : ChartRing K := X (Sum.inl ⟨q.val + 11, by omega⟩)

/-- Denominator for the inverse private solve. -/
def chartSolveDen (Q : MvPolynomial (Vertex 4) K) (face : Fin 5) (q : Fin 4) : ChartRing K :=
  chartC11 Q face q * chartLag q + chartC10 Q face q

/-- The private determinant, as a polynomial in the retained variables. -/
def chartSolveDet (Q : MvPolynomial (Vertex 4) K) (face : Fin 5) (q : Fin 4) : ChartRing K :=
  chartC10 Q face q * chartC01 Q face q - chartC11 Q face q * chartC00 Q face q

/-- Source values expressed rationally in all 26 target and fibre coordinates. -/
def chartInverseValue (Q : MvPolynomial (Vertex 4) K) (face : Fin 5) :
    ChartIndex → FractionRing (ChartRing K)
  | Sum.inl r => algebraMap (ChartRing K) (FractionRing (ChartRing K)) (X (Sum.inl ⟨r.val, by omega⟩))
  | Sum.inr (Sum.inl q) =>
    -algebraMap (ChartRing K) (FractionRing (ChartRing K)) (chartC01 Q face q * chartLag q + chartC00 Q face q) /
      algebraMap (ChartRing K) (FractionRing (ChartRing K)) (chartSolveDen Q face q)
  | Sum.inr (Sum.inr r) => algebraMap (ChartRing K) (FractionRing (ChartRing K)) (X (Sum.inr r))

/-- The concrete inverse substitution on the 26-variable initial polynomial ring. -/
def chartInverse (Q : MvPolynomial (Vertex 4) K) (face : Fin 5) :
    InitRing K →ₐ[K] FractionRing (ChartRing K) :=
  aeval (fun M ↦ chartInverseValue Q face (chartIndex face ((v5InitIdx M.val).getD 0)))

/-- Concrete forward substitution: eleven direct values, four lower solves, eleven fibres. -/
def chartForwardValue (Q : MvPolynomial (Vertex 4) K) (face : Fin 5) :
    (Fin 15 ⊕ Fin 11) → FractionRing (InitRing K)
  | Sum.inl r =>
    if h : r.val < 11 then
      algebraMap (InitRing K) (FractionRing (InitRing K)) (X (initialColumn (chartColumn face (Sum.inl ⟨r.val, h⟩))))
    else
      let q : Fin 4 := ⟨r.val - 11, by omega⟩;
      -(algebraMap (InitRing K) (FractionRing (InitRing K))
        (lowerB4 (polyFn Q) (face.succAbove q))) /
          (algebraMap (InitRing K) (FractionRing (InitRing K))
            (lowerA4 (polyFn Q) (face.succAbove q)))
  | Sum.inr r =>
    algebraMap (InitRing K) (FractionRing (InitRing K)) (X (initialColumn (chartColumn face (Sum.inr (Sum.inr r)))))

/-- The forward rational substitution on the target polynomial ring. -/
def chartForward (Q : MvPolynomial (Vertex 4) K) (face : Fin 5) :
    ChartRing K →ₐ[K] FractionRing (InitRing K) := aeval (chartForwardValue Q face)

/-- No fibre coordinate is discarded by the forward substitution. -/
theorem chartForward_fibre (Q : MvPolynomial (Vertex 4) K) (face : Fin 5) (r : Fin 11) :
    chartForward Q face (X (Sum.inr r)) =
      algebraMap (InitRing K) (FractionRing (InitRing K))
        (X (initialColumn (chartColumn face (Sum.inr (Sum.inr r))))) := by
  simp [chartForward, chartForwardValue]

/-! ## Completing the Taylor portion of `PointData` -/

section Sing

variable [CharZero K] [IsAlgClosed K]

/-- Construct `PointData` from a reduced factorization and the two outstanding
geometric conclusions. Taylor clearing and its nonzero scale are now concrete. -/
def pointData_of_factors {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0) (N D : InitRing K) (G : Fin 5 → InitRing K)
    (hD : D ≠ 0) (hcop : IsRelPrime N D)
    (hfacA : ∀ i, hatA Q i = G i * D) (hfacB : ∀ i, hatB Q i = -G i * N)
    (hanchor : eval (baseInit x) (G 0) ≠ 0)
    (hhelper : ∀ c : Fin 4, ∃ d : Fin 5,
      deltaMap c (hatA Q d) ≠ 0 ∨ deltaMap c (hatB Q d) ≠ 0) : PointData Q x := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hU := upLimB_layB_eq_layU hMA h.hΔ hα hA
  obtain ⟨hclearA, hclearB⟩ := layered_taylor_clearing hMA hA hU
  exact {
    N := N
    D := D
    G := G
    μ := chartMu Q (baseInit x)
    m0 := eval x (allDegA Q) ^ 4
    denominator_ne_zero := hD
    reduced := hcop
    factorA := hfacA
    factorB := hfacB
    scale_ne_zero := pow_ne_zero 4 hA
    scale_zero := constantCoeff_chartMu hMA x
    anchor_unit := hanchor
    clearA := hclearA
    clearB := hclearB
    helper_nonzero := hhelper }

end Sing

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.UnitLinks
