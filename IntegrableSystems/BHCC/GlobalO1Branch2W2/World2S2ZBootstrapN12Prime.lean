/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZBootstrapN12Van

/-!
# Carrier domain, same-component propagation, height-one lower prime, and unconditional Theorem N12

This module completes Steps 4, 5, and 6 of the N12 bootstrap:
1. Constructs the 3-step localized carrier domain `N12Carrier0 Q → N12Carrier1 Q → N12Carrier2 Q → N12Carrier3 Q`
   over `B := MvPolynomial (Fin 15) K ⧸ n12DiagPrime Q`, equipped with:
   - the carrier source hom `n12CarrierInitHom : InitRing K →ₐ[K] N12Carrier3 Q`,
   - layered-point evaluation `ev3 : N12Carrier3 Q →ₐ[K] K` recovering `eval (baseInit x)`,
   - diagonal specialization `d3ToDelta : N12Carrier3 Q →ₐ[K] Delta12Frac K` recovering `delta12FracHom`.
2. Propagates vanishing from upper face 1 to upper face 2 using `n12_anchor_unit_one` and `IsDomain (N12Carrier3 Q)`,
   and applies `same_prime_of_coprime_of_height_two` to prove `P₂ = n12DiagPrime Q`.
3. Constructs the lower-face-0 image prime `P_low` of exact height `1` (using `n12_lower_projection_over` and
   `height_le_card_compl_of_disjoint_subring`), shows both cleared difference numerators belong to `P_low`
   and `P_low` vanishes at `s₀`, and closes `False` via `n12_no_common_prime_of_restriction`.
4. Exports the unconditional Theorem N12: `not_van12_of_c0_c1_g1_nonparallel` and `n12_link12_nonzero`.
-/

@[expose] public section

set_option maxHeartbeats 800000
set_option maxRecDepth 4000
noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap
open MvPolynomial IntegrableSystems.Cube
open IntegrableSystems.BHCC IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1Branch2 IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1LevelIdeal UnitLinks
open Function hiding eval
variable {K : Type*} [Field K]

/-! ### Layered Point Vanishing on `n12DiagPrime Q` -/

private theorem eval_lowerB4_killVarBT [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (y : InitialData 4 K) (m : Fin 5) :
    eval y (lowerB4 (polyFn Q) m) = eval (lower4 y m) (killVarBT top4V Q) := by
  rw [lowerB4_eq_aeval hMA, RegCascade.eval_aeval_rc]
  apply congrArg (fun f ↦ eval f (killVarBT top4V Q))
  funext v
  unfold lowerVec4 lower4 ext0
  split_ifs <;> simp

/-- `K`-algebra hom out of `MvPolynomial σ A` given `f : A →ₐ[K] B` and `g : σ → B`. -/
def mvEvalAlgHom {A B σ : Type*} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (f : A →ₐ[K] B) (g : σ → B) : MvPolynomial σ A →ₐ[K] B :=
  { MvPolynomial.eval₂Hom f.toRingHom g with
    commutes' := fun k ↦ by
      change eval₂ f.toRingHom g (C (algebraMap K A k)) = algebraMap K B k
      rw [eval₂_C]
      exact f.commutes k }

@[simp] theorem mvEvalAlgHom_C {A B σ : Type*} [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] (f : A →ₐ[K] B) (g : σ → B) (a : A) :
    mvEvalAlgHom f g (C a) = f a := by
  simp [mvEvalAlgHom]

@[simp] theorem mvEvalAlgHom_X {A B σ : Type*} [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] (f : A →ₐ[K] B) (g : σ → B) (i : σ) :
    mvEvalAlgHom f g (X i) = g i := by
  simp [mvEvalAlgHom]

/-- Upper 15-coordinate evaluation point at the layered datum `baseInit x`. -/
def n12Upper15Point (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : Fin 15 → K :=
  fun r ↦ upperPoint Q x (v4Low r)

/-- Evaluation on `Localization.Away (delta12InitHom (n12InitDen Q))` at `baseDelta12 x`. -/
def delta12LocAtPoint [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hc1 : normC Q x 1 ≠ 0) (hg1 : normG Q x 1 ≠ 0) :
    Localization.Away (delta12InitHom (n12InitDen Q)) →ₐ[K] K :=
  awayLiftAlgHom (delta12InitHom (n12InitDen Q)) (aeval (baseDelta12 x))
    (isUnit_iff_ne_zero.mpr (by
      rw [aeval_eq_eval, eval_baseDelta12_delta12InitHom]
      exact eval_n12InitDen_ne_zero hMA hΔ hα hA hc1 hg1))

private theorem n12Direct_insertNth : ∀ i : Fin 11,
    Fin.insertNth (1 : Fin 5) true (v4Low ⟨i.val, by omega⟩) = v5Init (n12DirectColumn i) := by
  decide

private theorem n12Upper15Point_direct [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (r : Fin 15) (hr : r.val < 11) :
    baseInit x (initialColumn (n12DirectColumn ⟨r.val, hr⟩)) = n12Upper15Point Q x r := by
  have hU := congrFun (upLimB_layB_eq_layU hMA hΔ hα hA 1) (v4Low r)
  change S2T.upLimB (baseInit x) (lowVal Q (baseInit x)) 1 (v4Low r) = n12Upper15Point Q x r at hU
  rw [← hU]
  have hins : Fin.insertNth (1 : Fin 5) true (v4Low r) = v5Init (n12DirectColumn ⟨r.val, hr⟩) :=
    n12Direct_insertNth ⟨r.val, hr⟩
  have hw : weight (Fin.insertNth (1 : Fin 5) true (v4Low r) : Vertex 5) < 4 := by
    rw [hins]; exact wt_v5Init_lt4 _
  simp only [S2T.upLimB, hw, ↓reduceDIte]
  exact congrArg (baseInit x) (Subtype.ext hins.symm)

private theorem n12Lag_insertNth_weight : ∀ q : Fin 4,
    weight (Fin.insertNth (1 : Fin 5) true (v4Low ⟨q.val + 11, by omega⟩) : Vertex 5) = 4 := by
  decide

private theorem n12Lag_missCoord : ∀ q : Fin 4,
    missCoord (Fin.insertNth (1 : Fin 5) true (v4Low ⟨q.val + 11, by omega⟩)) = n12Companion q := by
  decide

private theorem n12Upper15Point_lag [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (r : Fin 15) (hr : ¬ r.val < 11) (q : Fin 4) :
    -eval (lower4 (baseInit x) (n12Companion q)) (killVarBT top4V Q) *
        (eval (lower4 (baseInit x) (n12Companion q)) (pderiv top4V Q))⁻¹ =
      n12Upper15Point Q x r := by
  let q' : Fin 4 := ⟨r.val - 11, by omega⟩
  have hrq : r = ⟨q'.val + 11, by omega⟩ := Fin.ext (show r.val = r.val - 11 + 11 by omega)
  have hU := congrFun (upLimB_layB_eq_layU hMA hΔ hα hA 1) (v4Low r)
  change S2T.upLimB (baseInit x) (lowVal Q (baseInit x)) 1 (v4Low r) = n12Upper15Point Q x r at hU
  rw [← hU, hrq]
  have hw := n12Lag_insertNth_weight q'
  simp only [S2T.upLimB, hw, show ¬ (4 : ℕ) < 4 by omega, ↓reduceDIte, ↓reduceIte,
    n12Lag_missCoord, lowVal, div_eq_mul_inv]
  rw [(eval_layB_A_B hMA x (n12Companion q)).1, (eval_layB_A_B hMA x (n12Companion q)).2,
    (eval_layB_A_B hMA x (n12Companion q')).1, (eval_layB_A_B hMA x (n12Companion q')).2]

private def n12LagIdx (r : Fin 15) : Fin 4 :=
  ⟨(r.val - 11) % 4, Nat.mod_lt _ (by omega)⟩

private theorem n12LagIdx_val (r : Fin 15) (hr : ¬ r.val < 11) :
    (n12LagIdx r).val = r.val - 11 := by
  have hlt : r.val - 11 < 4 := by omega
  exact Nat.mod_eq_of_lt hlt

private theorem psi1DeltaCoord_lag_eq (Q : MvPolynomial (Vertex 4) K)
    (r : Fin 15) (hr : ¬ r.val < 11) (q : Fin 4) (hq : q.val = r.val - 11) :
    psi1DeltaCoord Q r =
      algebraMap (Delta12Ring K) (Delta12Frac K) (-delta12InitHom (lowerB4 (polyFn Q) (n12Companion q))) /
        algebraMap (Delta12Ring K) (Delta12Frac K) (delta12InitHom (lowerA4 (polyFn Q) (n12Companion q))) := by
  unfold psi1DeltaCoord
  simp only [hr, ↓reduceDIte]
  exact congrArg (fun (q' : Fin 4) ↦
    algebraMap (Delta12Ring K) (Delta12Frac K) (-delta12InitHom (lowerB4 (polyFn Q) (n12Companion q'))) /
      algebraMap (Delta12Ring K) (Delta12Frac K) (delta12InitHom (lowerA4 (polyFn Q) (n12Companion q'))))
    (Fin.ext hq.symm)

private theorem toFrac_lag_eq_div {R F L : Type*} [CommRing R] [Field F] [CommRing L]
    [Algebra R F] [Algebra R L] (toFrac : L →+* F)
    (htoFrac : ∀ p : R, toFrac (algebraMap R L p) = algebraMap R F p)
    {a b : R} (hu : IsUnit (algebraMap R L a)) (ha : algebraMap R F a ≠ 0) :
    toFrac (algebraMap R L b * regularInv hu) = algebraMap R F b / algebraMap R F a := by
  rw [map_mul, map_regularInv_hom, htoFrac]
  have hinv : algebraMap R F a * regularInv (hu.map toFrac) = 1 := by
    simpa only [htoFrac] using mul_regularInv (hu.map toFrac)
  apply mul_right_cancel₀ ha
  rw [div_mul_cancel₀ _ ha]
  calc
    algebraMap R F b * regularInv (hu.map toFrac) * algebraMap R F a
        = algebraMap R F b * (algebraMap R F a * regularInv (hu.map toFrac)) := by ring
    _ = algebraMap R F b * 1 := by rw [hinv]
    _ = algebraMap R F b := mul_one _

private theorem delta12InitHom_dvd_prod {ι : Type*} (s : Finset ι) (f : ι → InitRing K)
    {i : ι} (hi : i ∈ s) (g : InitRing K) :
    delta12InitHom (f i) ∣ delta12InitHom ((∏ j ∈ s, f j) * g) := by
  rw [map_mul, map_prod]
  exact (Finset.dvd_prod_of_mem (fun j ↦ delta12InitHom (f j)) hi).trans (dvd_mul_right _ _)

private theorem eval_of_loc_lift [Infinite K]
    (d : Delta12Ring K) (hd_ne : d ≠ 0)
    (LA LB : Fin 4 → Delta12Ring K)
    (hdvd : ∀ q : Fin 4, LA q ∣ d)
    (hLA_ne : ∀ q : Fin 4, LA q ≠ 0)
    (evPt : Delta12Ring K →ₐ[K] K) (hevPt_d : IsUnit (evPt d))
    (pt15 : Fin 15 → K)
    (hpt_lt : ∀ (r : Fin 15) (hr : r.val < 11), evPt (X (n12Delta12Direct ⟨r.val, hr⟩)) = pt15 r)
    (hpt_ge : ∀ (r : Fin 15) (_hr : ¬ r.val < 11),
      evPt (LB (n12LagIdx r)) * (evPt (LA (n12LagIdx r)))⁻¹ = pt15 r)
    {P : MvPolynomial (Fin 15) K}
    (hP : aeval (fun r : Fin 15 ↦
      if hr : r.val < 11 then algebraMap (Delta12Ring K) (Delta12Frac K) (X (n12Delta12Direct ⟨r.val, hr⟩))
      else algebraMap (Delta12Ring K) (Delta12Frac K) (LB (n12LagIdx r)) /
        algebraMap (Delta12Ring K) (Delta12Frac K) (LA (n12LagIdx r))) P = 0) :
    eval pt15 P = 0 := by
  let L := Localization.Away d
  have hu_low (q : Fin 4) : IsUnit (algebraMap (Delta12Ring K) L (LA q)) :=
    IsLocalization.Away.isUnit_of_dvd d (hdvd q)
  let coordLoc : Fin 15 → L := fun r ↦
    if hr : r.val < 11 then
      algebraMap (Delta12Ring K) L (X (n12Delta12Direct ⟨r.val, hr⟩))
    else
      let q : Fin 4 := n12LagIdx r
      algebraMap (Delta12Ring K) L (LB q) * regularInv (hu_low q)
  let psiLoc : MvPolynomial (Fin 15) K →ₐ[K] L := aeval coordLoc
  have hd_unit : IsUnit (algebraMap (Delta12Ring K) (Delta12Frac K) d) :=
    isUnit_iff_ne_zero.mpr fun hz ↦ hd_ne
      (IsFractionRing.injective (Delta12Ring K) (Delta12Frac K) (by simpa using hz))
  let toFrac : L →ₐ[K] Delta12Frac K :=
    awayLiftAlgHom d (IsScalarTower.toAlgHom K (Delta12Ring K) (Delta12Frac K)) hd_unit
  have htoFrac_alg (p : Delta12Ring K) :
      toFrac (algebraMap (Delta12Ring K) L p) = algebraMap (Delta12Ring K) (Delta12Frac K) p :=
    IsLocalization.lift_eq _ p
  have htoFrac_inj : Function.Injective toFrac := by
    intro a b hab
    obtain ⟨⟨p₁, ⟨_, k₁, rfl⟩⟩, hp₁⟩ := IsLocalization.surj (Submonoid.powers d) a
    obtain ⟨⟨p₂, ⟨_, k₂, rfl⟩⟩, hp₂⟩ := IsLocalization.surj (Submonoid.powers d) b
    have hmul : algebraMap (Delta12Ring K) (Delta12Frac K) (p₁ * d ^ k₂) =
        algebraMap (Delta12Ring K) (Delta12Frac K) (p₂ * d ^ k₁) := by
      have h1 := congrArg toFrac hp₁
      have h2 := congrArg toFrac hp₂
      simp only [map_mul, htoFrac_alg] at h1 h2
      rw [map_mul, map_mul, ← h1, ← h2, hab]
      ring
    have heq : p₁ * d ^ k₂ = p₂ * d ^ k₁ :=
      IsFractionRing.injective (Delta12Ring K) (Delta12Frac K) hmul
    have hu1 : IsUnit (algebraMap (Delta12Ring K) L (d ^ k₁)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit d).pow k₁
    have hu2 : IsUnit (algebraMap (Delta12Ring K) L (d ^ k₂)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit d).pow k₂
    have hL : a * algebraMap (Delta12Ring K) L (d ^ k₁) * algebraMap (Delta12Ring K) L (d ^ k₂) =
        b * algebraMap (Delta12Ring K) L (d ^ k₁) * algebraMap (Delta12Ring K) L (d ^ k₂) := by
      calc
        a * algebraMap (Delta12Ring K) L (d ^ k₁) * algebraMap (Delta12Ring K) L (d ^ k₂)
            = algebraMap (Delta12Ring K) L (p₁ * d ^ k₂) := by rw [map_mul, ← hp₁]
        _ = algebraMap (Delta12Ring K) L (p₂ * d ^ k₁) := by rw [heq]
        _ = b * algebraMap (Delta12Ring K) L (d ^ k₁) * algebraMap (Delta12Ring K) L (d ^ k₂) := by
            rw [map_mul, ← hp₂]; ring
    exact (hu1.mul hu2).mul_right_cancel (by linear_combination hL)
  have hcomp : toFrac.comp psiLoc = aeval (fun r : Fin 15 ↦
      if hr : r.val < 11 then algebraMap (Delta12Ring K) (Delta12Frac K) (X (n12Delta12Direct ⟨r.val, hr⟩))
      else algebraMap (Delta12Ring K) (Delta12Frac K) (LB (n12LagIdx r)) /
        algebraMap (Delta12Ring K) (Delta12Frac K) (LA (n12LagIdx r))) := by
    apply MvPolynomial.algHom_ext
    intro r
    simp only [AlgHom.comp_apply, psiLoc, aeval_X]
    by_cases hr : r.val < 11
    · simp only [coordLoc, hr, ↓reduceDIte, htoFrac_alg]
    · simp only [coordLoc, hr, ↓reduceDIte]
      set q : Fin 4 := n12LagIdx r
      have hA_ne : algebraMap (Delta12Ring K) (Delta12Frac K) (LA q) ≠ 0 := fun hz ↦
        hLA_ne q (IsFractionRing.injective (Delta12Ring K) (Delta12Frac K) (by simpa using hz))
      exact toFrac_lag_eq_div toFrac.toRingHom htoFrac_alg (hu_low q) hA_ne
  have hloc0 : psiLoc P = 0 := htoFrac_inj (by
    rw [map_zero, ← AlgHom.comp_apply, hcomp]
    exact hP)
  let evL : L →ₐ[K] K := awayLiftAlgHom d evPt hevPt_d
  have hevL_alg (p : Delta12Ring K) : evL (algebraMap (Delta12Ring K) L p) = evPt p :=
    awayLiftAlgHom_algebraMap (S := L) d evPt hevPt_d p
  have hev_comp : evL.comp psiLoc = aeval pt15 := by
    apply MvPolynomial.algHom_ext
    intro r
    simp only [AlgHom.comp_apply, psiLoc, aeval_X]
    by_cases hr : r.val < 11
    · simp only [coordLoc, hr, ↓reduceDIte, hevL_alg]
      exact hpt_lt r hr
    · simp only [coordLoc, hr, ↓reduceDIte]
      set q : Fin 4 := n12LagIdx r
      rw [map_mul]
      change evL (algebraMap (Delta12Ring K) L _) * evL.toRingHom (regularInv (hu_low q)) = _
      rw [map_regularInv (evL.toRingHom) (hu_low q)]
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hevL_alg]
      exact hpt_ge r hr
  have he := congrArg evL hloc0
  rw [map_zero, ← AlgHom.comp_apply, hev_comp, aeval_eq_eval] at he
  exact he

/-- Every element of `n12DiagPrime Q` vanishes at the layered upper point `n12Upper15Point Q x`. -/
theorem eval_n12Upper15Point_eq_zero_of_mem_diagPrime [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0) (hc1 : normC Q x 1 ≠ 0) (hg1 : normG Q x 1 ≠ 0)
    {P : MvPolynomial (Fin 15) K} (hP : P ∈ n12DiagPrime Q) :
    eval (n12Upper15Point Q x) P = 0 := by
  have hd_ne : delta12InitHom (n12InitDen Q) ≠ 0 := by
    intro hz
    have he := congrArg (eval (baseDelta12 x)) hz
    rw [eval_baseDelta12_delta12InitHom, map_zero] at he
    exact eval_n12InitDen_ne_zero hMA hΔ hα hA hc1 hg1 he
  have hev_d : IsUnit (aeval (baseDelta12 x) (delta12InitHom (n12InitDen Q))) := by
    rw [aeval_eq_eval, eval_baseDelta12_delta12InitHom]
    exact isUnit_iff_ne_zero.mpr (eval_n12InitDen_ne_zero hMA hΔ hα hA hc1 hg1)
  have hP' : aeval (fun r : Fin 15 ↦
      if hr : r.val < 11 then algebraMap (Delta12Ring K) (Delta12Frac K) (X (n12Delta12Direct ⟨r.val, hr⟩))
      else algebraMap (Delta12Ring K) (Delta12Frac K) (-delta12InitHom (lowerB4 (polyFn Q) (n12Companion (n12LagIdx r)))) /
        algebraMap (Delta12Ring K) (Delta12Frac K) (delta12InitHom (lowerA4 (polyFn Q) (n12Companion (n12LagIdx r))))) P = 0 := by
    have hfn : (fun r : Fin 15 ↦
        if hr : r.val < 11 then algebraMap (Delta12Ring K) (Delta12Frac K) (X (n12Delta12Direct ⟨r.val, hr⟩))
        else algebraMap (Delta12Ring K) (Delta12Frac K) (-delta12InitHom (lowerB4 (polyFn Q) (n12Companion (n12LagIdx r)))) /
          algebraMap (Delta12Ring K) (Delta12Frac K) (delta12InitHom (lowerA4 (polyFn Q) (n12Companion (n12LagIdx r))))) =
        psi1DeltaCoord Q := by
      funext r
      by_cases hr : r.val < 11
      · simp only [psi1DeltaCoord, hr, ↓reduceDIte]
      · simp only [hr, ↓reduceDIte]
        exact (psi1DeltaCoord_lag_eq Q r hr (n12LagIdx r) (n12LagIdx_val r hr)).symm
    rw [hfn]
    exact hP
  refine eval_of_loc_lift (delta12InitHom (n12InitDen Q)) hd_ne
    (fun q ↦ delta12InitHom (lowerA4 (polyFn Q) (n12Companion q)))
    (fun q ↦ -delta12InitHom (lowerB4 (polyFn Q) (n12Companion q)))
    (fun q ↦ by
      unfold n12InitDen
      exact delta12InitHom_dvd_prod Finset.univ (lowerA4 (polyFn Q))
        (Finset.mem_univ (n12Companion q)) _)
    (fun q ↦ delta12InitHom_lowerA4_ne_zero hMA hA (n12Companion q))
    (aeval (baseDelta12 x)) hev_d (n12Upper15Point Q x) ?_ ?_ hP'
  · intro r hr
    rw [aeval_X]
    simp only [baseDelta12, n12Delta12Direct]
    have hwt_eq : baseInit x (initialColumn (delta19Rep 0 (delta19Index 0 (n12DirectColumn ⟨r.val, hr⟩)))) =
        baseInit x (initialColumn (n12DirectColumn ⟨r.val, hr⟩)) := by
      simp [baseInit, layB, w3PerturbInit, initialColumn, weight_delta19Rep_index]
    rw [hwt_eq]
    exact n12Upper15Point_direct hMA hΔ hα hA r hr
  · intro r hr
    have hneg_ev (p : Delta12Ring K) : eval (baseDelta12 x) (-p) = -eval (baseDelta12 x) p :=
      map_neg (eval (baseDelta12 x)) p
    simp only [aeval_eq_eval, hneg_ev, eval_baseDelta12_delta12InitHom,
      eval_lowerA4_derivative hMA, eval_lowerB4_killVarBT hMA]
    exact n12Upper15Point_lag hMA hΔ hα hA r hr (n12LagIdx r)

/-! ### 3-Step Carrier Localization Tower `N12Carrier0 → N12Carrier1 → N12Carrier2 → N12Carrier3` -/

/-- Base quotient domain `K[X_0..X_14] / P_diag`. -/
abbrev N12DiagQuot (Q : MvPolynomial (Vertex 4) K) :=
  MvPolynomial (Fin 15) K ⧸ n12DiagPrime Q

instance (Q : MvPolynomial (Vertex 4) K) : IsDomain (N12DiagQuot Q) :=
  Ideal.Quotient.isDomain (n12DiagPrime Q)

/-- Base carrier domain `E₀ = (K[X_0..X_14] / P_diag)[F_0..F_10]`. -/
abbrev N12Carrier0 (Q : MvPolynomial (Vertex 4) K) :=
  MvPolynomial (Fin 11) (N12DiagQuot Q)

/-- Canonical `K`-algebra hom `ChartRing K →ₐ[K] N12Carrier0 Q`. -/
def chartToCarrier0 (Q : MvPolynomial (Vertex 4) K) : ChartRing K →ₐ[K] N12Carrier0 Q :=
  aeval (Sum.elim
    (fun r : Fin 15 ↦ C (Ideal.Quotient.mk (n12DiagPrime Q) (X r)))
    (fun r : Fin 11 ↦ X r))

/-- Stage 1 carrier ring, localizing at `chartToCarrier0 (n12TargetDen0 Q)`. -/
def N12Carrier1 (Q : MvPolynomial (Vertex 4) K) : Type _ :=
  Localization.Away (chartToCarrier0 Q (n12TargetDen0 Q))

instance (Q : MvPolynomial (Vertex 4) K) : CommRing (N12Carrier1 Q) :=
  inferInstanceAs (CommRing (Localization.Away (chartToCarrier0 Q (n12TargetDen0 Q))))

instance (Q : MvPolynomial (Vertex 4) K) : Algebra K (N12Carrier1 Q) :=
  inferInstanceAs (Algebra K (Localization.Away (chartToCarrier0 Q (n12TargetDen0 Q))))

instance (Q : MvPolynomial (Vertex 4) K) : Algebra (N12Carrier0 Q) (N12Carrier1 Q) :=
  inferInstanceAs (Algebra (N12Carrier0 Q) (Localization.Away (chartToCarrier0 Q (n12TargetDen0 Q))))

instance (Q : MvPolynomial (Vertex 4) K) : IsScalarTower K (N12Carrier0 Q) (N12Carrier1 Q) :=
  inferInstanceAs (IsScalarTower K (N12Carrier0 Q) (Localization.Away (chartToCarrier0 Q (n12TargetDen0 Q))))

instance (Q : MvPolynomial (Vertex 4) K) :
    IsLocalization.Away (chartToCarrier0 Q (n12TargetDen0 Q)) (N12Carrier1 Q) :=
  inferInstanceAs (IsLocalization.Away (chartToCarrier0 Q (n12TargetDen0 Q))
    (Localization.Away (chartToCarrier0 Q (n12TargetDen0 Q))))

/-- Map `N12Target1 Q →ₐ[K] N12Carrier1 Q`. -/
def target1ToCarrier1 (Q : MvPolynomial (Vertex 4) K) : N12Target1 Q →ₐ[K] N12Carrier1 Q :=
  awayLiftAlgHom (n12TargetDen0 Q)
    ((IsScalarTower.toAlgHom K (N12Carrier0 Q) (N12Carrier1 Q)).comp (chartToCarrier0 Q))
    (IsLocalization.Away.algebraMap_isUnit (S := N12Carrier1 Q)
      (chartToCarrier0 Q (n12TargetDen0 Q)))

/-- Stage 2 carrier ring, localizing at `target1ToCarrier1 (n12TargetDen2 Q)`. -/
def N12Carrier2 [Infinite K] (Q : MvPolynomial (Vertex 4) K) : Type _ :=
  Localization.Away (target1ToCarrier1 Q (n12TargetDen2 Q))

instance [Infinite K] (Q : MvPolynomial (Vertex 4) K) : CommRing (N12Carrier2 Q) :=
  inferInstanceAs (CommRing (Localization.Away (target1ToCarrier1 Q (n12TargetDen2 Q))))

instance [Infinite K] (Q : MvPolynomial (Vertex 4) K) : Algebra K (N12Carrier2 Q) :=
  inferInstanceAs (Algebra K (Localization.Away (target1ToCarrier1 Q (n12TargetDen2 Q))))

instance [Infinite K] (Q : MvPolynomial (Vertex 4) K) : Algebra (N12Carrier1 Q) (N12Carrier2 Q) :=
  inferInstanceAs (Algebra (N12Carrier1 Q) (Localization.Away (target1ToCarrier1 Q (n12TargetDen2 Q))))

instance [Infinite K] (Q : MvPolynomial (Vertex 4) K) :
    IsScalarTower K (N12Carrier1 Q) (N12Carrier2 Q) :=
  inferInstanceAs (IsScalarTower K (N12Carrier1 Q) (Localization.Away (target1ToCarrier1 Q (n12TargetDen2 Q))))

instance [Infinite K] (Q : MvPolynomial (Vertex 4) K) :
    IsLocalization.Away (target1ToCarrier1 Q (n12TargetDen2 Q)) (N12Carrier2 Q) :=
  inferInstanceAs (IsLocalization.Away (target1ToCarrier1 Q (n12TargetDen2 Q))
    (Localization.Away (target1ToCarrier1 Q (n12TargetDen2 Q))))

/-- Map `N12Target2 Q →ₐ[K] N12Carrier2 Q`. -/
def target2ToCarrier2 [Infinite K] (Q : MvPolynomial (Vertex 4) K) :
    N12Target2 Q →ₐ[K] N12Carrier2 Q :=
  awayLiftAlgHom (n12TargetDen2 Q)
    ((IsScalarTower.toAlgHom K (N12Carrier1 Q) (N12Carrier2 Q)).comp (target1ToCarrier1 Q))
    (IsLocalization.Away.algebraMap_isUnit (S := N12Carrier2 Q)
      (target1ToCarrier1 Q (n12TargetDen2 Q)))

/-- Stage 3 carrier ring, localizing at `target2ToCarrier2 (n12TargetSlope1 Q)`. -/
def N12Carrier3 [Infinite K] (Q : MvPolynomial (Vertex 4) K) : Type _ :=
  Localization.Away (target2ToCarrier2 Q (n12TargetSlope1 Q))

instance [Infinite K] (Q : MvPolynomial (Vertex 4) K) : CommRing (N12Carrier3 Q) :=
  inferInstanceAs (CommRing (Localization.Away (target2ToCarrier2 Q (n12TargetSlope1 Q))))

instance [Infinite K] (Q : MvPolynomial (Vertex 4) K) : Algebra K (N12Carrier3 Q) :=
  inferInstanceAs (Algebra K (Localization.Away (target2ToCarrier2 Q (n12TargetSlope1 Q))))

instance [Infinite K] (Q : MvPolynomial (Vertex 4) K) : Algebra (N12Carrier2 Q) (N12Carrier3 Q) :=
  inferInstanceAs (Algebra (N12Carrier2 Q) (Localization.Away (target2ToCarrier2 Q (n12TargetSlope1 Q))))

instance [Infinite K] (Q : MvPolynomial (Vertex 4) K) :
    IsScalarTower K (N12Carrier2 Q) (N12Carrier3 Q) :=
  inferInstanceAs (IsScalarTower K (N12Carrier2 Q) (Localization.Away (target2ToCarrier2 Q (n12TargetSlope1 Q))))

instance [Infinite K] (Q : MvPolynomial (Vertex 4) K) :
    IsLocalization.Away (target2ToCarrier2 Q (n12TargetSlope1 Q)) (N12Carrier3 Q) :=
  inferInstanceAs (IsLocalization.Away (target2ToCarrier2 Q (n12TargetSlope1 Q))
    (Localization.Away (target2ToCarrier2 Q (n12TargetSlope1 Q))))

/-- Map `TargetN12Local Q →ₐ[K] N12Carrier3 Q`. -/
def target3ToCarrier3 [Infinite K] (Q : MvPolynomial (Vertex 4) K) :
    TargetN12Local Q →ₐ[K] N12Carrier3 Q :=
  awayLiftAlgHom (n12TargetSlope1 Q)
    ((IsScalarTower.toAlgHom K (N12Carrier2 Q) (N12Carrier3 Q)).comp (target2ToCarrier2 Q))
    (IsLocalization.Away.algebraMap_isUnit (S := N12Carrier3 Q)
      (target2ToCarrier2 Q (n12TargetSlope1 Q)))

/-- Canonical carrier source homomorphism `φ_Z : InitRing K →ₐ[K] N12Carrier3 Q`. -/
def n12CarrierInitHom [Infinite K] (Q : MvPolynomial (Vertex 4) K) :
    InitRing K →ₐ[K] N12Carrier3 Q :=
  (target3ToCarrier3 Q).comp (n12Pull3 Q)

/-- Canonical map `N12Carrier0 Q →ₐ[K] N12Carrier3 Q`. -/
def carrier0To3 [Infinite K] (Q : MvPolynomial (Vertex 4) K) :
    N12Carrier0 Q →ₐ[K] N12Carrier3 Q :=
  (IsScalarTower.toAlgHom K (N12Carrier2 Q) (N12Carrier3 Q)).comp
    ((IsScalarTower.toAlgHom K (N12Carrier1 Q) (N12Carrier2 Q)).comp
      (IsScalarTower.toAlgHom K (N12Carrier0 Q) (N12Carrier1 Q)))

theorem target3ToCarrier3_comp_chart [Infinite K] (Q : MvPolynomial (Vertex 4) K) :
    (target3ToCarrier3 Q).comp (chartToTarget3 Q) =
      (carrier0To3 Q).comp (chartToCarrier0 Q) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, chartToTarget3, chartToTarget2, carrier0To3,
    IsScalarTower.coe_toAlgHom', target3ToCarrier3, target2ToCarrier2, target1ToCarrier1,
    awayLiftAlgHom_algebraMap]
  congr 2
  exact awayLiftAlgHom_algebraMap (S := N12Target1 Q) (n12TargetDen0 Q) _ _ (X i)

theorem n12Carrier_kill_diag [Infinite K] (Q : MvPolynomial (Vertex 4) K)
    {P : MvPolynomial (Fin 15) K} (hP : P ∈ n12DiagPrime Q) :
    carrier0To3 Q (chartToCarrier0 Q (rename Sum.inl P)) = 0 := by
  have h0 : chartToCarrier0 Q (rename Sum.inl P) = 0 := by
    rw [chartToCarrier0, aeval_rename]
    have hsub : (Sum.elim (fun r : Fin 15 ↦ C (Ideal.Quotient.mk (n12DiagPrime Q) (X r)))
          (fun r : Fin 11 ↦ X r)) ∘ Sum.inl =
        (fun r : Fin 15 ↦ C (Ideal.Quotient.mk (n12DiagPrime Q) (X r))) := rfl
    rw [hsub]
    have hfactor : (aeval (R := K)) (fun r : Fin 15 ↦
          (C (Ideal.Quotient.mk (n12DiagPrime Q) (X r)) : N12Carrier0 Q)) =
        (IsScalarTower.toAlgHom K (N12DiagQuot Q) (N12Carrier0 Q)).comp
          (Ideal.Quotient.mkₐ K (n12DiagPrime Q)) := by
      apply MvPolynomial.algHom_ext; intro r; simp [MvPolynomial.algebraMap_eq]
    rw [hfactor, AlgHom.comp_apply]
    have hmk : Ideal.Quotient.mkₐ K (n12DiagPrime Q) P = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hP
    rw [hmk, map_zero]
  rw [h0, map_zero]

/-! ### Layered Point Evaluation & Diagonal Specialization on the Carrier Tower -/

/-- Base carrier point evaluation `N12Carrier0 Q →ₐ[K] K`. -/
def n12Carrier0AtPoint [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hc1 : normC Q x 1 ≠ 0) (hg1 : normG Q x 1 ≠ 0) : N12Carrier0 Q →ₐ[K] K :=
  mvEvalAlgHom
    (Ideal.Quotient.liftₐ (n12DiagPrime Q) (aeval (n12Upper15Point Q x)) fun P hP ↦ by
      simpa only [aeval_eq_eval] using
        eval_n12Upper15Point_eq_zero_of_mem_diagPrime hMA hΔ hα hA hc1 hg1 hP)
    (fun r : Fin 11 ↦ baseInit x (initialColumn (n12FibreColumn r)))

theorem n12Carrier0AtPoint_comp_chart [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hc1 : normC Q x 1 ≠ 0) (hg1 : normG Q x 1 ≠ 0) :
    (n12Carrier0AtPoint hMA hΔ hα hA hc1 hg1).comp (chartToCarrier0 Q) =
      (n12InitAtPoint Q (baseInit x) (eval_n12InitDen_ne_zero hMA hΔ hα hA hc1 hg1)).comp
        (n12Forward0 Q) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, chartToCarrier0, n12Forward0, aeval_X]
  rcases i with r | r
  · simp only [Sum.elim_inl, n12Carrier0AtPoint, mvEvalAlgHom_C]
    have hL : Ideal.Quotient.liftₐ (n12DiagPrime Q) (aeval (n12Upper15Point Q x))
        (fun P hP ↦ by
          simpa only [aeval_eq_eval] using
            eval_n12Upper15Point_eq_zero_of_mem_diagPrime hMA hΔ hα hA hc1 hg1 hP)
        (Ideal.Quotient.mk (n12DiagPrime Q) (X r)) = n12Upper15Point Q x r := by
      change (aeval (n12Upper15Point Q x)) (X r) = _
      simp
    rw [hL]
    by_cases hr : r.val < 11
    · simp only [n12ForwardChartVal, hr, ↓reduceDIte, n12InitAtPoint_algebraMap, eval_X]
      exact (n12Upper15Point_direct hMA hΔ hα hA r hr).symm
    · simp only [n12ForwardChartVal, hr, ↓reduceDIte]
      rw [map_mul]
      change _ = n12InitAtPoint Q (baseInit x) _ _ *
        (n12InitAtPoint Q (baseInit x) _).toRingHom (regularInv _)
      rw [map_regularInv (n12InitAtPoint Q (baseInit x) _).toRingHom, map_neg]
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, n12InitAtPoint_algebraMap,
        eval_lowerA4_derivative hMA, eval_lowerB4_killVarBT hMA]
      exact (n12Upper15Point_lag hMA hΔ hα hA r hr ⟨r.val - 11, by omega⟩).symm
  · simp [n12Carrier0AtPoint, n12ForwardChartVal]

/-- Base carrier diagonal specialization `N12Carrier0 Q →ₐ[K] Delta12Frac K`. -/
def n12Carrier0ToDelta12 (Q : MvPolynomial (Vertex 4) K) : N12Carrier0 Q →ₐ[K] Delta12Frac K :=
  mvEvalAlgHom
    (Ideal.Quotient.liftₐ (n12DiagPrime Q) (psi1Delta Q) fun _ h ↦ h)
    (fun r : Fin 11 ↦ delta12FracHom (X (initialColumn (n12FibreColumn r))))

/-- Lift `delta12FracHom` to `InitN12Local Q →ₐ[K] Delta12Frac K`. -/
def delta12InitLocalHom [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hc1 : normC Q x 1 ≠ 0) (hg1 : normG Q x 1 ≠ 0) : InitN12Local Q →ₐ[K] Delta12Frac K :=
  awayLiftAlgHom (n12InitDen Q) delta12FracHom (isUnit_iff_ne_zero.mpr fun hz ↦ by
    have h0 : delta12InitHom (n12InitDen Q) = 0 :=
      IsFractionRing.injective (Delta12Ring K) (Delta12Frac K) (by simpa [delta12FracHom] using hz)
    have he := congrArg (eval (baseDelta12 x)) h0
    rw [eval_baseDelta12_delta12InitHom, map_zero] at he
    exact eval_n12InitDen_ne_zero hMA hΔ hα hA hc1 hg1 he)

private theorem map_regularInv_field {R F : Type*} [CommRing R] [Field F]
    (f : R →+* F) {a : R} (h : IsUnit a) : f (regularInv h) = (f a)⁻¹ := by
  rw [map_regularInv_hom]
  exact regularInv_eq (h.map f) (mul_inv_cancel₀ (h.map f).ne_zero)

theorem n12Carrier0ToDelta12_comp_chart [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hc1 : normC Q x 1 ≠ 0) (hg1 : normG Q x 1 ≠ 0) :
    (n12Carrier0ToDelta12 Q).comp (chartToCarrier0 Q) =
      (delta12InitLocalHom hMA hΔ hα hA hc1 hg1).comp (n12Forward0 Q) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, chartToCarrier0, n12Forward0, aeval_X]
  rcases i with r | r
  · simp only [Sum.elim_inl, n12Carrier0ToDelta12, mvEvalAlgHom_C]
    have hL : Ideal.Quotient.liftₐ (n12DiagPrime Q) (psi1Delta Q) (fun _ h ↦ h)
        (Ideal.Quotient.mk (n12DiagPrime Q) (X r)) = psi1DeltaCoord Q r := by
      change psi1Delta Q (X r) = psi1DeltaCoord Q r
      simp [psi1Delta]
    rw [hL]
    by_cases hr : r.val < 11
    · simp only [psi1DeltaCoord, n12ForwardChartVal, hr, ↓reduceDIte, delta12InitLocalHom,
        awayLiftAlgHom_algebraMap, delta12FracHom, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
        delta12InitHom, rename_X, n12Delta12Direct]
      congr 2
      simp [initialColumn, v5InitIdx_v5Init]
    · simp only [psi1DeltaCoord, n12ForwardChartVal, hr, ↓reduceDIte]
      rw [map_mul]
      change _ = delta12InitLocalHom hMA hΔ hα hA hc1 hg1 _ *
        (delta12InitLocalHom hMA hΔ hα hA hc1 hg1).toRingHom (regularInv _)
      rw [map_regularInv_field (delta12InitLocalHom hMA hΔ hα hA hc1 hg1).toRingHom, map_neg]
      simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, delta12InitLocalHom,
        awayLiftAlgHom_algebraMap, delta12FracHom, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
        div_eq_mul_inv, map_neg]
  · simp [n12Carrier0ToDelta12, n12ForwardChartVal, delta12InitLocalHom]

/-- Bundled domain, injectivity, point-evaluation, and diagonal-specialization data for
`N12Carrier3 Q`. -/
structure N12CarrierData [Infinite K] (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) where
  dom : IsDomain (N12Carrier3 Q)
  inj03 : Function.Injective (carrier0To3 Q)
  ev3 : N12Carrier3 Q →ₐ[K] K
  d3ToDelta : N12Carrier3 Q →ₐ[K] Delta12Frac K
  ev_init : ∀ P : InitRing K, ev3 (n12CarrierInitHom Q P) = eval (baseInit x) P
  delta_init : ∀ P : InitRing K, d3ToDelta (n12CarrierInitHom Q P) = delta12FracHom P
  slope_unit : ∀ m : Fin 5, IsUnit (n12CarrierInitHom Q (lowerA4 (polyFn Q) m))

/-- Construct `N12CarrierData Q x` by climbing the 3-step `Localization.Away` tower. -/
def n12CarrierData_mk [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hc1 : normC Q x 1 ≠ 0) (hg1 : normG Q x 1 ≠ 0) : N12CarrierData Q x := by
  have hy := eval_n12InitDen_ne_zero hMA hΔ hα hA hc1 hg1
  let ev0 := n12Carrier0AtPoint hMA hΔ hα hA hc1 hg1
  let d0ToDelta := n12Carrier0ToDelta12 Q
  let evInit := n12InitAtPoint Q (baseInit x) hy
  let toDeltaInit := delta12InitLocalHom hMA hΔ hα hA hc1 hg1
  have hev0_comp := n12Carrier0AtPoint_comp_chart hMA hΔ hα hA hc1 hg1
  have hd0_comp := n12Carrier0ToDelta12_comp_chart hMA hΔ hα hA hc1 hg1
  -- Stage 1
  have hden0_ev : ev0 (chartToCarrier0 Q (n12TargetDen0 Q)) ≠ 0 := by
    rw [← AlgHom.comp_apply, hev0_comp, AlgHom.comp_apply]
    exact isUnit_iff_ne_zero.mp ((n12Forward0_den0_isUnit hMA).map evInit.toRingHom)
  have hden0_ne : chartToCarrier0 Q (n12TargetDen0 Q) ≠ 0 := fun hz ↦
    hden0_ev (by rw [hz, map_zero])
  haveI : IsDomain (N12Carrier1 Q) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (N12Carrier1 Q)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hden0_ne)
  have hinj01 : Function.Injective (algebraMap (N12Carrier0 Q) (N12Carrier1 Q)) :=
    @IsLocalization.injective (N12Carrier0 Q) _
      (Submonoid.powers (chartToCarrier0 Q (n12TargetDen0 Q))) (N12Carrier1 Q) _ _ _
      (powers_le_nonZeroDivisors_of_noZeroDivisors hden0_ne)
  let ev1 : N12Carrier1 Q →ₐ[K] K :=
    awayLiftAlgHom (S := N12Carrier1 Q) (chartToCarrier0 Q (n12TargetDen0 Q)) ev0
      (isUnit_iff_ne_zero.mpr hden0_ev)
  have hev1_comp : ev1.comp (target1ToCarrier1 Q) = evInit.comp (n12Forward1 hMA) := by
    apply awayAlgHom_ext (K := K) (n12TargetDen0 Q)
    intro P
    have ht : target1ToCarrier1 Q (algebraMap (ChartRing K) (N12Target1 Q) P) =
        algebraMap (N12Carrier0 Q) (N12Carrier1 Q) (chartToCarrier0 Q P) :=
      IsLocalization.lift_eq _ P
    have he : ev1 (algebraMap (N12Carrier0 Q) (N12Carrier1 Q) (chartToCarrier0 Q P)) =
        ev0 (chartToCarrier0 Q P) :=
      IsLocalization.lift_eq _ (chartToCarrier0 Q P)
    have hf : n12Forward1 hMA (algebraMap (ChartRing K) (N12Target1 Q) P) = n12Forward0 Q P :=
      IsLocalization.lift_eq _ P
    simp only [AlgHom.comp_apply, ht, he, hf]
    exact AlgHom.congr_fun hev0_comp P
  have hden0_d : d0ToDelta (chartToCarrier0 Q (n12TargetDen0 Q)) ≠ 0 := by
    rw [← AlgHom.comp_apply, hd0_comp, AlgHom.comp_apply]
    exact isUnit_iff_ne_zero.mp ((n12Forward0_den0_isUnit hMA).map toDeltaInit.toRingHom)
  let d1ToDelta : N12Carrier1 Q →ₐ[K] Delta12Frac K :=
    awayLiftAlgHom (S := N12Carrier1 Q) (chartToCarrier0 Q (n12TargetDen0 Q)) d0ToDelta
      (isUnit_iff_ne_zero.mpr hden0_d)
  have hd1_comp : d1ToDelta.comp (target1ToCarrier1 Q) = toDeltaInit.comp (n12Forward1 hMA) := by
    apply awayAlgHom_ext (K := K) (n12TargetDen0 Q)
    intro P
    have ht : target1ToCarrier1 Q (algebraMap (ChartRing K) (N12Target1 Q) P) =
        algebraMap (N12Carrier0 Q) (N12Carrier1 Q) (chartToCarrier0 Q P) :=
      IsLocalization.lift_eq _ P
    have he : d1ToDelta (algebraMap (N12Carrier0 Q) (N12Carrier1 Q) (chartToCarrier0 Q P)) =
        d0ToDelta (chartToCarrier0 Q P) :=
      IsLocalization.lift_eq _ (chartToCarrier0 Q P)
    have hf : n12Forward1 hMA (algebraMap (ChartRing K) (N12Target1 Q) P) = n12Forward0 Q P :=
      IsLocalization.lift_eq _ P
    simp only [AlgHom.comp_apply, ht, he, hf]
    exact AlgHom.congr_fun hd0_comp P
  -- Stage 2
  have hden2_ev : ev1 (target1ToCarrier1 Q (n12TargetDen2 Q)) ≠ 0 := by
    rw [← AlgHom.comp_apply, hev1_comp, AlgHom.comp_apply]
    exact isUnit_iff_ne_zero.mp ((n12Forward1_den2_isUnit hMA).map evInit.toRingHom)
  have hden2_ne : target1ToCarrier1 Q (n12TargetDen2 Q) ≠ 0 := fun hz ↦
    hden2_ev (by rw [hz, map_zero])
  haveI : IsDomain (N12Carrier2 Q) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (N12Carrier2 Q)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hden2_ne)
  have hinj12 : Function.Injective (algebraMap (N12Carrier1 Q) (N12Carrier2 Q)) :=
    IsLocalization.injective (N12Carrier2 Q) (powers_le_nonZeroDivisors_of_noZeroDivisors hden2_ne)
  let ev2 : N12Carrier2 Q →ₐ[K] K :=
    awayLiftAlgHom (S := N12Carrier2 Q) (target1ToCarrier1 Q (n12TargetDen2 Q)) ev1
      (isUnit_iff_ne_zero.mpr hden2_ev)
  have hev2_comp : ev2.comp (target2ToCarrier2 Q) = evInit.comp (n12Forward2 hMA) := by
    apply awayAlgHom_ext (K := K) (n12TargetDen2 Q)
    intro x₁
    have ht : target2ToCarrier2 Q (algebraMap (N12Target1 Q) (N12Target2 Q) x₁) =
        algebraMap (N12Carrier1 Q) (N12Carrier2 Q) (target1ToCarrier1 Q x₁) :=
      IsLocalization.lift_eq _ x₁
    have he : ev2 (algebraMap (N12Carrier1 Q) (N12Carrier2 Q) (target1ToCarrier1 Q x₁)) =
        ev1 (target1ToCarrier1 Q x₁) :=
      IsLocalization.lift_eq _ (target1ToCarrier1 Q x₁)
    have hf : n12Forward2 hMA (algebraMap (N12Target1 Q) (N12Target2 Q) x₁) = n12Forward1 hMA x₁ :=
      IsLocalization.lift_eq _ x₁
    simp only [AlgHom.comp_apply, ht, he, hf]
    exact AlgHom.congr_fun hev1_comp x₁
  have hden2_d : d1ToDelta (target1ToCarrier1 Q (n12TargetDen2 Q)) ≠ 0 := by
    rw [← AlgHom.comp_apply, hd1_comp, AlgHom.comp_apply]
    exact isUnit_iff_ne_zero.mp ((n12Forward1_den2_isUnit hMA).map toDeltaInit.toRingHom)
  let d2ToDelta : N12Carrier2 Q →ₐ[K] Delta12Frac K :=
    awayLiftAlgHom (S := N12Carrier2 Q) (target1ToCarrier1 Q (n12TargetDen2 Q)) d1ToDelta
      (isUnit_iff_ne_zero.mpr hden2_d)
  have hd2_comp : d2ToDelta.comp (target2ToCarrier2 Q) = toDeltaInit.comp (n12Forward2 hMA) := by
    apply awayAlgHom_ext (K := K) (n12TargetDen2 Q)
    intro x₁
    have ht : target2ToCarrier2 Q (algebraMap (N12Target1 Q) (N12Target2 Q) x₁) =
        algebraMap (N12Carrier1 Q) (N12Carrier2 Q) (target1ToCarrier1 Q x₁) :=
      IsLocalization.lift_eq _ x₁
    have he : d2ToDelta (algebraMap (N12Carrier1 Q) (N12Carrier2 Q) (target1ToCarrier1 Q x₁)) =
        d1ToDelta (target1ToCarrier1 Q x₁) :=
      IsLocalization.lift_eq _ (target1ToCarrier1 Q x₁)
    have hf : n12Forward2 hMA (algebraMap (N12Target1 Q) (N12Target2 Q) x₁) = n12Forward1 hMA x₁ :=
      IsLocalization.lift_eq _ x₁
    simp only [AlgHom.comp_apply, ht, he, hf]
    exact AlgHom.congr_fun hd1_comp x₁
  -- Stage 3
  have hsl1_ev : ev2 (target2ToCarrier2 Q (n12TargetSlope1 Q)) ≠ 0 := by
    rw [← AlgHom.comp_apply, hev2_comp, AlgHom.comp_apply]
    exact isUnit_iff_ne_zero.mp ((n12Forward2_slope1_isUnit hMA).map evInit.toRingHom)
  have hsl1_ne : target2ToCarrier2 Q (n12TargetSlope1 Q) ≠ 0 := fun hz ↦
    hsl1_ev (by rw [hz, map_zero])
  have hdom3 : IsDomain (N12Carrier3 Q) :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (N12Carrier3 Q)
      (powers_le_nonZeroDivisors_of_noZeroDivisors hsl1_ne)
  have hinj23 : Function.Injective (algebraMap (N12Carrier2 Q) (N12Carrier3 Q)) :=
    IsLocalization.injective (N12Carrier3 Q) (powers_le_nonZeroDivisors_of_noZeroDivisors hsl1_ne)
  let ev3 : N12Carrier3 Q →ₐ[K] K :=
    awayLiftAlgHom (S := N12Carrier3 Q) (target2ToCarrier2 Q (n12TargetSlope1 Q)) ev2
      (isUnit_iff_ne_zero.mpr hsl1_ev)
  have hev3_comp : ev3.comp (target3ToCarrier3 Q) = evInit.comp (n12LocalForward hMA) := by
    apply awayAlgHom_ext (K := K) (S := TargetN12Local Q) (n12TargetSlope1 Q)
    intro x₂
    have ht : target3ToCarrier3 Q (algebraMap (N12Target2 Q) (TargetN12Local Q) x₂) =
        algebraMap (N12Carrier2 Q) (N12Carrier3 Q) (target2ToCarrier2 Q x₂) :=
      IsLocalization.lift_eq _ x₂
    have he : ev3 (algebraMap (N12Carrier2 Q) (N12Carrier3 Q) (target2ToCarrier2 Q x₂)) =
        ev2 (target2ToCarrier2 Q x₂) :=
      IsLocalization.lift_eq _ (target2ToCarrier2 Q x₂)
    have hf : n12LocalForward hMA (algebraMap (N12Target2 Q) (TargetN12Local Q) x₂) =
        n12Forward2 hMA x₂ :=
      IsLocalization.lift_eq _ x₂
    simp only [AlgHom.comp_apply, ht, he, hf]
    exact AlgHom.congr_fun hev2_comp x₂
  have hsl1_d : d2ToDelta (target2ToCarrier2 Q (n12TargetSlope1 Q)) ≠ 0 := by
    rw [← AlgHom.comp_apply, hd2_comp, AlgHom.comp_apply]
    exact isUnit_iff_ne_zero.mp ((n12Forward2_slope1_isUnit hMA).map toDeltaInit.toRingHom)
  let d3ToDelta : N12Carrier3 Q →ₐ[K] Delta12Frac K :=
    awayLiftAlgHom (S := N12Carrier3 Q) (target2ToCarrier2 Q (n12TargetSlope1 Q)) d2ToDelta
      (isUnit_iff_ne_zero.mpr hsl1_d)
  have hd3_comp : d3ToDelta.comp (target3ToCarrier3 Q) = toDeltaInit.comp (n12LocalForward hMA) := by
    apply awayAlgHom_ext (K := K) (S := TargetN12Local Q) (n12TargetSlope1 Q)
    intro x₂
    have ht : target3ToCarrier3 Q (algebraMap (N12Target2 Q) (TargetN12Local Q) x₂) =
        algebraMap (N12Carrier2 Q) (N12Carrier3 Q) (target2ToCarrier2 Q x₂) :=
      IsLocalization.lift_eq _ x₂
    have he : d3ToDelta (algebraMap (N12Carrier2 Q) (N12Carrier3 Q) (target2ToCarrier2 Q x₂)) =
        d2ToDelta (target2ToCarrier2 Q x₂) :=
      IsLocalization.lift_eq _ (target2ToCarrier2 Q x₂)
    have hf : n12LocalForward hMA (algebraMap (N12Target2 Q) (TargetN12Local Q) x₂) =
        n12Forward2 hMA x₂ :=
      IsLocalization.lift_eq _ x₂
    simp only [AlgHom.comp_apply, ht, he, hf]
    exact AlgHom.congr_fun hd2_comp x₂
  have hfp (P : InitRing K) :
      n12LocalForward hMA (n12Pull3 Q P) = algebraMap (InitRing K) (InitN12Local Q) P := by
    have he := AlgHom.congr_fun (n12LocalForward_comp_inverse hMA) (algebraMap _ _ P)
    simpa only [AlgHom.comp_apply, AlgHom.id_apply, n12LocalInverse_algebraMap] using he
  exact
    { dom := hdom3
      inj03 := hinj23.comp (hinj12.comp hinj01)
      ev3 := ev3
      d3ToDelta := d3ToDelta
      ev_init := fun P ↦ by
        change (ev3.comp (target3ToCarrier3 Q)) (n12Pull3 Q P) = _
        rw [hev3_comp, AlgHom.comp_apply, hfp]
        simp [evInit]
      delta_init := fun P ↦ by
        change (d3ToDelta.comp (target3ToCarrier3 Q)) (n12Pull3 Q P) = _
        rw [hd3_comp, AlgHom.comp_apply, hfp]
        simp [toDeltaInit, delta12InitLocalHom]
      slope_unit := fun m ↦ by
        have hu := (n12Init_slope_isUnit Q m).map (n12LocalInverse hMA).toRingHom
        have hu' : IsUnit (n12Pull3 Q (lowerA4 (polyFn Q) m)) := by
          simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
            n12LocalInverse_algebraMap] using hu
        exact hu'.map (target3ToCarrier3 Q).toRingHom }

/-! ### Step 4 (Same-Component Propagation) & Step 5 (Height-1 Lower Prime) -/

private theorem n12_readA_upper1_col : ∀ i : Fin 7,
    initialColumn (n12DirectColumn ⟨(n12UpperRead i).val, by fin_cases i <;> decide⟩) =
      ⟨Fin.insertNth (0 : Fin 5) false (v4Low (n12ReadA i)), by
        have h : ∀ r : Fin 15, weight (Fin.insertNth (0 : Fin 5) false (v4Low r) : Vertex 5) < 4 := by decide
        exact h _⟩ := by
  intro i; fin_cases i <;> decide

private theorem n12_readB_upper2_col : ∀ i : Fin 7,
    initialColumn (chartColumn 2 (.inl ⟨(n12UpperRead i).val, by fin_cases i <;> decide⟩)) =
      ⟨Fin.insertNth (0 : Fin 5) false (v4Low (n12ReadB i)), by
        have h : ∀ r : Fin 15, weight (Fin.insertNth (0 : Fin 5) false (v4Low r) : Vertex 5) < 4 := by decide
        exact h _⟩ := by
  intro i; fin_cases i <;> decide

private theorem delta19_upper2_direct : ∀ r : Fin 11,
    delta19Index 0 (chartColumn 2 (.inl r)) = n12Delta12Direct r := by decide

private theorem n12_lower_projection_over {R : Type*} [Zero R]
    (w : (Fin 11 ⊕ Fin 11) → R) (u : Fin 4 → R) (r : Fin 14) :
    n12Lower (n12Fill w u) 0 (v4Low (n12ProjectionRow r)) = w (n12ProjectionIndex r) := by
  fin_cases r <;> rfl

/-- Upper face 2 coordinate map on the carrier `N12Carrier3 Q`. -/
def n12CarrierPsi2Coord [Infinite K] {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (cd : N12CarrierData Q x) (r : Fin 15) : N12Carrier3 Q :=
  if hr : r.val < 11 then
    n12CarrierInitHom Q (X (initialColumn (chartColumn 2 (.inl ⟨r.val, hr⟩))))
  else
    let q : Fin 4 := ⟨r.val - 11, by omega⟩
    (-(n12CarrierInitHom Q (lowerB4 (polyFn Q) ((2 : Fin 5).succAbove q)))) *
      regularInv (cd.slope_unit ((2 : Fin 5).succAbove q))

/-- Upper face 2 pullback `K[X_0..X_14] →ₐ[K] N12Carrier3 Q`. -/
def n12CarrierPsi2 [Infinite K] {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (cd : N12CarrierData Q x) : MvPolynomial (Fin 15) K →ₐ[K] N12Carrier3 Q :=
  aeval (n12CarrierPsi2Coord cd)

/-- **Step 4**: Same-component equality `ker (n12CarrierPsi2 cd) = n12DiagPrime Q`. -/
theorem n12Carrier_psi2_prime_eq [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hc0 : normC Q x 0 ≠ 0) (hc1 : normC Q x 1 ≠ 0) (hg1 : normG Q x 1 ≠ 0)
    (hvanA : deltaMap 1 (hatA Q 1) = 0) (hvanB : deltaMap 1 (hatB Q 1) = 0)
    (cd : N12CarrierData Q x) :
    RingHom.ker (n12CarrierPsi2 cd).toRingHom = n12DiagPrime Q := by
  have hcan := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hMA := hcan.multiAffine
  have hI := hcan.irreducible
  have hΔ := h.hΔ
  have hC := hcan.consistent
  have := cd.dom
  let φZ := n12CarrierInitHom Q
  -- `φZ (hatA Q 1) = 0 ∧ φZ (hatB Q 1) = 0`
  obtain ⟨hA_diag, hB_diag⟩ := n12A15_n12B15_mem_diagPrime hMA hA hvanA hvanB
  have hφZ_hat1 : φZ (hatA Q 1) = 0 ∧ φZ (hatB Q 1) = 0 := by
    obtain ⟨hcA, hcB⟩ := n12_regular_upper_clearing hMA (n12Target2W Q) (n12Target2Z Q)
      (n12Target2_den0_isUnit Q) (n12Target2_den_isUnit Q)
    rw [n12Target2_rawProfile_aeval] at hcA hcB
    have hch (P : MvPolynomial (Fin 15) K) :
        target3ToCarrier3 Q (algebraMap (N12Target2 Q) (TargetN12Local Q)
            (chartToTarget2 Q (rename Sum.inl P))) =
          carrier0To3 Q (chartToCarrier0 Q (rename Sum.inl P)) := by
      simpa only [AlgHom.comp_apply, chartToTarget3, IsScalarTower.coe_toAlgHom'] using
        AlgHom.congr_fun (target3ToCarrier3_comp_chart Q) (rename Sum.inl P)
    constructor
    · change target3ToCarrier3 Q (algebraMap (N12Target2 Q) (TargetN12Local Q)
        (n12Pull (n12Target2W Q) (n12RegularInverse Q (n12Target2W Q) (n12Target2Z Q)
          (n12Target2_den0_isUnit Q) (n12Target2_den_isUnit Q)) (hatA Q 1))) = 0
      rw [hcA, map_mul, map_mul, show regPsi (0 : Vertex 4 → K) (pderiv top4V Q) = n12A15 Q from rfl,
        hch (n12A15 Q), n12Carrier_kill_diag Q hA_diag, mul_zero]
    · change target3ToCarrier3 Q (algebraMap (N12Target2 Q) (TargetN12Local Q)
        (n12Pull (n12Target2W Q) (n12RegularInverse Q (n12Target2W Q) (n12Target2Z Q)
          (n12Target2_den0_isUnit Q) (n12Target2_den_isUnit Q)) (hatB Q 1))) = 0
      rw [hcB, map_mul, map_mul, show regPsi (0 : Vertex 4 → K) (killVarBT top4V Q) = n12B15 Q from rfl,
        hch (n12B15 Q), n12Carrier_kill_diag Q hB_diag, mul_zero]
  -- Propagate to upper face 2 via reduced factorization and `n12_anchor_unit_one`
  have htop_mem : top4V ∈ Q.vars :=
    mem_vars_iff_degreeOf_ne_zero.mpr (by rw [h.hQ.degreeOf_eq_one top4V]; omega)
  obtain ⟨Nfac, Dfac, Gfac, -, -, hfacA, hfacB⟩ :=
    cleared_reduced hMA hC (hatA_ne_zero hMA hI htop_mem 0)
  have hG1_ne : φZ (Gfac 1) ≠ 0 := fun hz ↦ by
    have he := congrArg cd.ev3 hz
    rw [cd.ev_init, map_zero] at he
    exact n12_anchor_unit_one hMA hI hΔ hα hA hc1 hg1 (hfacA 1) (hfacB 1) he
  have hDfac0 : φZ Dfac = 0 := by
    have h1 := hφZ_hat1.1
    rw [hfacA 1, map_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left hG1_ne
  have hNfac0 : φZ Nfac = 0 := by
    have h1 := hφZ_hat1.2
    rw [hfacB 1, map_mul, map_neg] at h1
    exact (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr hG1_ne)
  have hφZ_hat2 : φZ (hatA Q 2) = 0 ∧ φZ (hatB Q 2) = 0 := by
    rw [hfacA 2, hfacB 2, map_mul, map_mul, map_neg, hDfac0, hNfac0]
    simp
  -- `n12A15 Q, n12B15 Q ∈ P₂`
  let P₂ : Ideal (MvPolynomial (Fin 15) K) := RingHom.ker (n12CarrierPsi2 cd).toRingHom
  have : P₂.IsPrime := RingHom.ker_isPrime (n12CarrierPsi2 cd).toRingHom
  have hAB_P₂ : n12A15 Q ∈ P₂ ∧ n12B15 Q ∈ P₂ := by
    let w₂ : (Fin 15 ⊕ Fin 11) → N12Carrier3 Q :=
      Sum.elim (n12CarrierPsi2Coord cd) (fun r ↦ φZ (X (initialColumn (chartColumn 2 (.inr (.inr r))))))
    let u₂ : Fin 4 → N12Carrier3 Q :=
      fun q ↦ φZ (X (initialColumn (chartColumn 2 (.inr (.inl q)))))
    have hfill₂ : (aeval (R := K)) (chartFill 2 w₂ u₂) = φZ := by
      apply MvPolynomial.algHom_ext
      intro M
      have hM : ∃ col : Fin 26, initialColumn col = M := by
        have hh : ∀ M : InitialVertex 4, ∃ col : Fin 26, initialColumn col = M := by decide
        exact hh M
      obtain ⟨col, rfl⟩ := hM
      simp only [aeval_X, chartFill, chartInputIndex_initialColumn]
      rcases hi : chartIndex 2 col with r | (q | r)
      · have hcol : col = chartColumn 2 (.inl r) := by rw [← chartColumn_index 2 col, hi]
        have hlt : (⟨r.val, by omega⟩ : Fin 15).val < 11 := r.isLt
        simp only [chartFillValue, w₂, Sum.elim_inl, n12CarrierPsi2Coord, hlt, ↓reduceDIte]
        rw [hcol]
      · have hcol : col = chartColumn 2 (.inr (.inl q)) := by rw [← chartColumn_index 2 col, hi]
        simp [chartFillValue, u₂, hcol]
      · have hcol : col = chartColumn 2 (.inr (.inr r)) := by rw [← chartColumn_index 2 col, hi]
        simp [chartFillValue, w₂, hcol]
    have heq₂ (q : Fin 4) :
        (aeval (R := K)) (chartFill 2 w₂ u₂) (lowerA4 (polyFn Q) ((2 : Fin 5).succAbove q)) *
            w₂ (.inl ⟨q.val + 11, by omega⟩) +
          (aeval (R := K)) (chartFill 2 w₂ u₂) (lowerB4 (polyFn Q) ((2 : Fin 5).succAbove q)) = 0 := by
      rw [hfill₂]
      have hlt : ¬ (q.val + 11 < 11) := by omega
      have hsub : (⟨q.val + 11 - 11, by omega⟩ : Fin 4) = q :=
        Fin.ext (show q.val + 11 - 11 = q.val by omega)
      simp only [w₂, Sum.elim_inl, n12CarrierPsi2Coord, hlt, ↓reduceDIte, hsub]
      have hinv := mul_regularInv (cd.slope_unit ((2 : Fin 5).succAbove q))
      linear_combination -φZ (lowerB4 (polyFn Q) ((2 : Fin 5).succAbove q)) * hinv
    have hscale₂ := chartFill_upper_scaled 2 w₂ u₂ heq₂
    have hraw₂ (P : MvPolynomial (Vertex 4) K) :
        (aeval (R := K)) (chartRawProfile w₂) P = n12CarrierPsi2 cd (regPsi (0 : Vertex 4 → K) P) := by
      rw [n12CarrierPsi2, ← AlgHom.comp_apply, regPsi, comp_aeval]
      apply congrArg (fun f ↦ (aeval (R := K)) f P)
      funext v
      simp only [Pi.zero_apply, map_zero, add_zero, chartRawProfile, regG15]
      cases v4LowIdx v <;> simp [w₂]
    obtain ⟨hcA, hcB⟩ := regular_upper_clearing hMA ((aeval (R := K)) (chartFill 2 w₂ u₂)) 2
      (chartRawProfile w₂) (by simp [chartRawProfile, v4LowIdx_top4V]) hscale₂
    rw [hfill₂, hraw₂] at hcA hcB
    have hprod_unit : IsUnit (∏ m ∈ Finset.univ.erase (2 : Fin 5), φZ (lowerA4 (polyFn Q) m)) :=
      IsUnit.prod_iff.mpr fun m _ ↦ cd.slope_unit m
    rw [hφZ_hat2.1] at hcA
    rw [hφZ_hat2.2] at hcB
    exact ⟨(mul_eq_zero.mp hcA.symm).resolve_left hprod_unit.ne_zero,
      (mul_eq_zero.mp hcB.symm).resolve_left hprod_unit.ne_zero⟩
  -- Containment `P₂ ≤ n12DiagPrime Q`
  have hd3_psi2 : cd.d3ToDelta.comp (n12CarrierPsi2 cd) = psi1Delta Q := by
    apply MvPolynomial.algHom_ext
    intro r
    simp only [AlgHom.comp_apply, n12CarrierPsi2, psi1Delta, aeval_X]
    by_cases hr : r.val < 11
    · simp only [n12CarrierPsi2Coord, psi1DeltaCoord, hr, ↓reduceDIte, cd.delta_init,
        delta12FracHom, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', delta12InitHom, rename_X]
      congr 2
      simpa [initialColumn, v5InitIdx_v5Init] using delta19_upper2_direct ⟨r.val, hr⟩
    · simp only [n12CarrierPsi2Coord, psi1DeltaCoord, hr, ↓reduceDIte]
      have hq_eq (q : Fin 4) :
          cd.d3ToDelta (-(φZ (lowerB4 (polyFn Q) ((2 : Fin 5).succAbove q))) *
              regularInv (cd.slope_unit ((2 : Fin 5).succAbove q))) =
            -delta12FracHom (lowerB4 (polyFn Q) (n12Companion q)) /
              delta12FracHom (lowerA4 (polyFn Q) (n12Companion q)) := by
        rw [map_mul, map_neg]
        change -(cd.d3ToDelta (φZ _)) * cd.d3ToDelta.toRingHom (regularInv _) = _
        rw [map_regularInv_field cd.d3ToDelta.toRingHom]
        simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, φZ, cd.delta_init, delta12FracHom,
          AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', div_eq_mul_inv]
        have hA_eq : delta12InitHom (lowerA4 (polyFn Q) ((2 : Fin 5).succAbove q)) =
            delta12InitHom (lowerA4 (polyFn Q) (n12Companion q)) := by
          fin_cases q
          · rfl
          · change delta12InitHom (lowerA4 (polyFn Q) (1 : Fin 4).castSucc) =
              delta12InitHom (lowerA4 (polyFn Q) (1 : Fin 4).succ)
            rw [← AlgHom.congr_fun delta12InitHom_comp_deltaMap,
              ← AlgHom.congr_fun delta12InitHom_comp_deltaMap, AlgHom.comp_apply, AlgHom.comp_apply,
              delta_lowerA_pair]
          · rfl
          · rfl
        have hB_eq : delta12InitHom (lowerB4 (polyFn Q) ((2 : Fin 5).succAbove q)) =
            delta12InitHom (lowerB4 (polyFn Q) (n12Companion q)) := by
          fin_cases q
          · rfl
          · change delta12InitHom (lowerB4 (polyFn Q) (1 : Fin 4).castSucc) =
              delta12InitHom (lowerB4 (polyFn Q) (1 : Fin 4).succ)
            rw [← AlgHom.congr_fun delta12InitHom_comp_deltaMap,
              ← AlgHom.congr_fun delta12InitHom_comp_deltaMap, AlgHom.comp_apply, AlgHom.comp_apply,
              delta_lowerB_pair]
          · rfl
          · rfl
        rw [hA_eq, hB_eq]
      simpa only [delta12FracHom, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom', map_neg] using
        hq_eq ⟨r.val - 11, by omega⟩
  have hP₂_le : P₂ ≤ n12DiagPrime Q := by
    intro f hf
    change psi1Delta Q f = 0
    rw [← AlgHom.congr_fun hd3_psi2 f, AlgHom.comp_apply, show n12CarrierPsi2 cd f = 0 from hf, map_zero]
  have hh2 := n12DiagPrime_height_eq_two hMA hI hΔ hα hA hc0 hg1 hvanA hvanB
  have hp : pderiv top4V Q ≠ 0 := by
    intro hz
    have he := (eval_layB_A_B hMA x (0 : Fin 5)).1
    rw [hz, map_zero] at he
    exact hA he.symm
  have hdA := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
  have hdB := degreeOf_killVarBT_self top4V Q
  have hA15_ne : n12A15 Q ≠ 0 := by
    intro hz
    have he := congrArg (regIota (0 : Vertex 4 → K)) hz
    rw [n12A15, regIota_regPsi _ hdA, map_zero] at he
    exact hp he
  have hcop15 : IsRelPrime (n12A15 Q) (n12B15 Q) :=
    isRelPrime_regPsi (0 : Vertex 4 → K) hdA hdB (isRelPrime_pderiv_killVarBT (hMA top4V) hI hp)
  exact same_prime_of_coprime_of_height_two hA15_ne hcop15 (n12DiagPrime Q) P₂ hh2 hP₂_le
    hAB_P₂.1 hAB_P₂.2

/-- Lower face 0 pullback on `N12Carrier3 Q`. -/
def n12CarrierLow0 [Infinite K] (Q : MvPolynomial (Vertex 4) K) :
    MvPolynomial (Fin 15) K →ₐ[K] N12Carrier3 Q :=
  aeval fun r : Fin 15 ↦ n12CarrierInitHom Q (lowerVec4 (0 : InitRing K) 0 (v4Low r))

/-- **Step 5a**: The lower-face-0 image prime `ker (n12CarrierLow0 Q)` has height at most `1`. -/
theorem n12CarrierLow0_height_le_one [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hdom : IsDomain (N12Carrier3 Q)) (hinj03 : Function.Injective (carrier0To3 Q)) :
    (RingHom.ker (n12CarrierLow0 Q).toRingHom).height ≤ 1 := by
  let P_low : Ideal (MvPolynomial (Fin 15) K) := RingHom.ker (n12CarrierLow0 Q).toRingHom
  have : P_low.IsPrime := RingHom.ker_isPrime (n12CarrierLow0 Q).toRingHom
  let S₁₄ : Finset (Fin 15) := Finset.univ.image n12ProjectionRow
  have hS14card : S₁₄.card = 14 := by decide
  have hPlow_disj : ∀ f : MvPolynomial S₁₄ K, rename Subtype.val f ∈ P_low → f = 0 := by
    intro f hf
    let e14 : Fin 14 ≃ S₁₄ := Equiv.ofBijective
      (fun i ↦ ⟨n12ProjectionRow i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
      ⟨fun i j h ↦ n12_projection_rows_injective (congrArg Subtype.val h),
       fun ⟨r, hr⟩ ↦ by obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hr; exact ⟨i, rfl⟩⟩
    let g : MvPolynomial (Fin 14) K := rename e14.symm f
    have hlow_proj (r : Fin 14) :
        n12CarrierLow0 Q (X (n12ProjectionRow r)) =
          carrier0To3 Q (chartToCarrier0 Q (n12ChartW (n12ProjectionIndex r))) := by
      simp only [n12CarrierLow0, aeval_X]
      have h1 : n12Pull (n12Target2W Q) (n12Target2U Q)
          (lowerVec4 (0 : InitRing K) 0 (v4Low (n12ProjectionRow r))) =
          n12Target2W Q (n12ProjectionIndex r) := by
        rw [n12_pull_lowerVec, n12_lower_projection_over]
      have h2 : n12CarrierInitHom Q (lowerVec4 (0 : InitRing K) 0 (v4Low (n12ProjectionRow r))) =
          target3ToCarrier3 Q (chartToTarget3 Q (n12ChartW (n12ProjectionIndex r))) := by
        change target3ToCarrier3 Q (algebraMap (N12Target2 Q) (TargetN12Local Q)
            (n12Pull (n12Target2W Q) (n12Target2U Q)
              (lowerVec4 (0 : InitRing K) 0 (v4Low (n12ProjectionRow r))))) = _
        rw [h1]
        rfl
      rw [h2, ← AlgHom.comp_apply, target3ToCarrier3_comp_chart]
      rfl
    have hg_zero3 : carrier0To3 Q
        ((aeval (R := K)) (fun r : Fin 14 ↦ chartToCarrier0 Q (n12ChartW (n12ProjectionIndex r))) g) = 0 := by
      have hcomp : (carrier0To3 Q).comp ((aeval (R := K))
          (fun r : Fin 14 ↦ chartToCarrier0 Q (n12ChartW (n12ProjectionIndex r)))) =
          (n12CarrierLow0 Q).comp (rename n12ProjectionRow) := by
        apply MvPolynomial.algHom_ext
        intro r
        simp only [AlgHom.comp_apply, aeval_X, rename_X, hlow_proj r]
      rw [← AlgHom.comp_apply, hcomp, AlgHom.comp_apply]
      have hren : rename n12ProjectionRow g = rename Subtype.val f := by
        rw [rename_rename]
        apply congrArg (fun h ↦ rename h f)
        funext s
        exact congrArg Subtype.val (e14.apply_symm_apply s)
      rw [hren]
      exact hf
    have hg_zero0 : (aeval (R := K))
        (fun r : Fin 14 ↦ chartToCarrier0 Q (n12ChartW (n12ProjectionIndex r))) g = 0 :=
      hinj03 (by simpa only [map_zero] using hg_zero3)
    let e77 : Fin 7 ⊕ Fin 7 ≃ Fin 14 :=
      { toFun := Sum.elim (fun i ↦ ⟨i.val + 7, by omega⟩) (fun i ↦ ⟨i.val, by omega⟩)
        invFun := fun r ↦ if hr : r.val < 7 then .inr ⟨r.val, hr⟩ else .inl ⟨r.val - 7, by omega⟩
        left_inv := fun s ↦ by rcases s with i | i <;> fin_cases i <;> rfl
        right_inv := fun r ↦ by fin_cases r <;> rfl }
    let idxF : Fin 7 → Fin 11 := ![0, 2, 3, 7, 8, 9, 10]
    let idxD : Fin 7 → Fin 15 := ![0, 2, 3, 4, 7, 6, 5]
    have hidxF_inj : Function.Injective idxF := by decide
    have hidxD_eq : ∀ i : Fin 7,
        chartToCarrier0 Q (n12ChartW (n12ProjectionIndex (e77 (.inr i)))) =
          C (Ideal.Quotient.mk (n12DiagPrime Q) (X (idxD i))) := by
      intro i; fin_cases i <;> simp [e77, n12ProjectionIndex, n12ChartW, chartToCarrier0, idxD]
    have hidxF_eq : ∀ i : Fin 7,
        chartToCarrier0 Q (n12ChartW (n12ProjectionIndex (e77 (.inl i)))) = X (idxF i) := by
      intro i; fin_cases i <;> simp [e77, n12ProjectionIndex, n12ChartW, chartToCarrier0, idxF]
    let g77 : MvPolynomial (Fin 7) (MvPolynomial (Fin 7) K) :=
      sumAlgEquiv K (Fin 7) (Fin 7) (rename e77.symm g)
    let dirHom : MvPolynomial (Fin 7) K →ₐ[K] N12DiagQuot Q :=
      (Ideal.Quotient.mkₐ K (n12DiagPrime Q)).comp (rename idxD)
    have hdirHom_inj : Function.Injective dirHom := by
      rw [injective_iff_map_eq_zero]
      intro p hp
      have hpsi : psi1Delta Q (rename idxD p) = 0 := Ideal.Quotient.eq_zero_iff_mem.mp hp
      have hdir19 : psi1Delta Q (rename idxD p) =
          algebraMap (Delta12Ring K) (Delta12Frac K)
            (rename (fun i : Fin 7 ↦ n12Delta12Direct ⟨(idxD i).val, by fin_cases i <;> decide⟩) p) := by
        have h1 : (psi1Delta Q).comp (rename idxD) =
            (IsScalarTower.toAlgHom K (Delta12Ring K) (Delta12Frac K)).comp
              (rename (fun i : Fin 7 ↦ n12Delta12Direct ⟨(idxD i).val, by fin_cases i <;> decide⟩)) := by
          apply MvPolynomial.algHom_ext
          intro i
          fin_cases i <;> simp [idxD, psi1Delta, psi1DeltaCoord, n12Delta12Direct]
        exact AlgHom.congr_fun h1 p
      rw [hdir19] at hpsi
      have h0 := IsFractionRing.injective (Delta12Ring K) (Delta12Frac K) (by simpa using hpsi)
      have hinj19 : Function.Injective
          (fun i : Fin 7 ↦ n12Delta12Direct ⟨(idxD i).val, by fin_cases i <;> decide⟩) := by decide
      exact (rename_injective _ hinj19) (by simpa using h0)
    have hmap_eq : rename idxF (MvPolynomial.map dirHom.toRingHom g77) =
        (aeval (R := K)) (fun r : Fin 14 ↦ chartToCarrier0 Q (n12ChartW (n12ProjectionIndex r))) g := by
      have h1 : ∀ h : MvPolynomial (Fin 7 ⊕ Fin 7) K,
          rename idxF (MvPolynomial.map dirHom.toRingHom (sumAlgEquiv K (Fin 7) (Fin 7) h)) =
            (aeval (R := K)) (fun s : Fin 7 ⊕ Fin 7 ↦
              chartToCarrier0 Q (n12ChartW (n12ProjectionIndex (e77 s)))) h := by
        intro h
        induction h using MvPolynomial.induction_on with
        | C a =>
          rw [sumAlgEquiv_C_inl]
          simp [dirHom]
        | add h₁ h₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
        | mul_X h s ih =>
          simp only [map_mul, ih]
          congr 1
          rcases s with i | i
          · rw [sumAlgEquiv_X_inl, map_X, rename_X, aeval_X, hidxF_eq i]
          · rw [sumAlgEquiv_X_inr, map_C, rename_C, aeval_X, hidxD_eq i]
            simp [dirHom]
      have h2 := h1 (rename e77.symm g)
      rw [h2, aeval_rename]
      apply congrArg (fun w ↦ (aeval (R := K)) w g)
      funext r
      simp [e77.apply_symm_apply r]
    rw [← hmap_eq] at hg_zero0
    have hmap0 : MvPolynomial.map dirHom.toRingHom g77 = 0 :=
      (rename_injective idxF hidxF_inj) (by simpa using hg_zero0)
    have hg77_0 : g77 = 0 :=
      MvPolynomial.map_injective dirHom.toRingHom hdirHom_inj (by simpa using hmap0)
    have hren0 : rename e77.symm g = 0 :=
      (sumAlgEquiv K (Fin 7) (Fin 7)).injective (by simpa [g77] using hg77_0)
    have hg0 : g = 0 := (rename_injective e77.symm e77.symm.injective) (by simpa using hren0)
    exact (rename_injective e14.symm e14.symm.injective) (by simpa [g] using hg0)
  have h := height_le_card_compl_of_disjoint_subring S₁₄ P_low hPlow_disj
  rw [Fintype.card_fin, hS14card] at h
  exact h

/-- **Unconditional Theorem N12**: on the `c0, c1, g1 ≠ 0` nonparallel locus
(`c1 * g1 - c0 * g0 ≠ 0`), `VAN(12)` (`deltaMap 1 (hatA Q 1) = 0 ∧ deltaMap 1 (hatB Q 1) = 0`)
is impossible. -/
theorem not_van12_of_c0_c1_g1_nonparallel [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hc0 : normC Q x 0 ≠ 0) (hc1 : normC Q x 1 ≠ 0) (hg1 : normG Q x 1 ≠ 0)
    (hminor : normC Q x 1 * normG Q x 1 - normC Q x 0 * normG Q x 0 ≠ 0)
    (hvanA : deltaMap 1 (hatA Q 1) = 0) (hvanB : deltaMap 1 (hatB Q 1) = 0) : False := by
  have hcan := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hMA := hcan.multiAffine
  have hI := hcan.irreducible
  have hΔ := h.hΔ
  let cd := n12CarrierData_mk hMA hΔ hα hA hc1 hg1
  have := cd.dom
  have hP₂_eq := n12Carrier_psi2_prime_eq h hα hA hc0 hc1 hg1 hvanA hvanB cd
  let low0 := n12CarrierLow0 Q
  let P_low : Ideal (MvPolynomial (Fin 15) K) := RingHom.ker low0.toRingHom
  have : P_low.IsPrime := RingHom.ker_isPrime low0.toRingHom
  -- `low0 (n12A15 Q) = φZ (lowerA4 0)` and `low0 (n12B15 Q) = φZ (lowerB4 0)`
  have hlow0_A : low0 (n12A15 Q) = n12CarrierInitHom Q (lowerA4 (polyFn Q) 0) := by
    rw [lowerA4_eq_aeval hMA]
    change low0 (regPsi 0 (pderiv top4V Q)) = n12CarrierInitHom Q (eval₂ C _ _)
    rw [algHom_eval₂_C, ← AlgHom.comp_apply, regPsi, comp_aeval]
    change (aeval (R := K)) _ (pderiv top4V Q) = (aeval (R := K)) _ (pderiv top4V Q)
    apply congrArg (fun f ↦ (aeval (R := K)) f (pderiv top4V Q))
    funext v
    by_cases hv : v = top4V
    · subst hv
      have h4 : ¬ weight (Fin.cons false top4V : Vertex 5) < 4 := by decide
      simp [v4LowIdx_top4V, regG15, lowerVec4, h4]
    · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
      simp [v4LowIdx_v4Low, regG15, low0, n12CarrierLow0]
  have hlow0_B : low0 (n12B15 Q) = n12CarrierInitHom Q (lowerB4 (polyFn Q) 0) := by
    rw [lowerB4_eq_aeval hMA]
    change low0 (regPsi 0 (killVarBT top4V Q)) = n12CarrierInitHom Q (eval₂ C _ _)
    rw [algHom_eval₂_C, ← AlgHom.comp_apply, regPsi, comp_aeval]
    change (aeval (R := K)) _ (killVarBT top4V Q) = (aeval (R := K)) _ (killVarBT top4V Q)
    apply congrArg (fun f ↦ (aeval (R := K)) f (killVarBT top4V Q))
    funext v
    by_cases hv : v = top4V
    · subst hv
      have h4 : ¬ weight (Fin.cons false top4V : Vertex 5) < 4 := by decide
      simp [v4LowIdx_top4V, regG15, lowerVec4, h4]
    · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
      simp [v4LowIdx_v4Low, regG15, low0, n12CarrierLow0]
  -- Point vanishing at `s₀`
  let s₀ : Fin 11 → K := baseDelta12 x ∘ sigma11ToDelta19
  have hs₀_eq : s₀ ∘ sigmaProject 0 = fun r : Fin 15 ↦ lower4 (baseInit x) 0 (v4Low r) := by
    have h1 : s₀ ∘ sigmaProject 0 = baseDelta12 x ∘ lowDelta12Col 0 := by
      funext r; exact congrArg (baseDelta12 x) (lowDelta12Col_zero_eq r).symm
    exact h1.trans (baseDelta12_comp_lowDelta12Col x 0)
  have hPlow_pt : ∀ f ∈ P_low, eval (s₀ ∘ sigmaProject 0) f = 0 := by
    intro f hf
    have hev_low0 : cd.ev3.comp low0 = aeval (s₀ ∘ sigmaProject 0) := by
      apply MvPolynomial.algHom_ext
      intro r
      simp only [AlgHom.comp_apply, low0, n12CarrierLow0, aeval_X, cd.ev_init, hs₀_eq]
      unfold lowerVec4 lower4 ext0
      split_ifs <;> simp
    have he := congrArg cd.ev3 (show low0 f = 0 from hf)
    rw [map_zero, ← AlgHom.comp_apply, hev_low0, aeval_eq_eval] at he
    exact he
  -- Extract `(R, S)` from `n12_sigma01_restriction_of_van12`
  obtain ⟨R, S, hcross, hSreg, hgraph⟩ :=
    n12_sigma01_restriction_of_van12 hMA hI hΔ hα hA hc0 hg1 hvanA hvanB
  -- First cleared numerator `Pa ∈ P_low`
  have hPa_mem : (-n12B15 Q) * rename n12ReadA S - rename n12ReadA R * n12A15 Q ∈ P_low := by
    have hg0 : carrier0To3 Q (chartToCarrier0 Q (rename Sum.inl
        (X 11 * rename n12UpperRead S - rename n12UpperRead R))) = 0 :=
      n12Carrier_kill_diag Q hgraph
    rw [← AlgHom.comp_apply, ← target3ToCarrier3_comp_chart Q, AlgHom.comp_apply] at hg0
    have hX11 : target3ToCarrier3 Q (chartToTarget3 Q (rename Sum.inl (X (11 : Fin 15)))) =
        -(n12CarrierInitHom Q (lowerB4 (polyFn Q) 0)) * regularInv (cd.slope_unit 0) := by
      have heq := n12_regular_lower_equation hMA (n12Target2W Q) (n12Target2Z Q)
        (n12Target2_den0_isUnit Q) (n12Target2_den_isUnit Q) 0
      have hA0 := n12_pull_lowerA hMA (n12Target2W Q) (n12Target2U Q) 0
      have hB0 := n12_pull_lowerB hMA (n12Target2W Q) (n12Target2U Q) 0
      have hsum : n12CarrierInitHom Q (lowerA4 (polyFn Q) 0) *
          target3ToCarrier3 Q (chartToTarget3 Q (rename Sum.inl (X (11 : Fin 15)))) +
          n12CarrierInitHom Q (lowerB4 (polyFn Q) 0) = 0 := by
        have hz : chartToTarget3 Q (rename Sum.inl (X (11 : Fin 15))) =
            algebraMap (N12Target2 Q) (TargetN12Local Q) (n12Target2Z Q 0) := by
          simp only [rename_X, chartToTarget3, chartToTarget2, AlgHom.comp_apply,
            IsScalarTower.coe_toAlgHom', n12Target2Z, n12Target1Z, n12ChartZ]
          rfl
        rw [hz]
        change target3ToCarrier3 Q (algebraMap (N12Target2 Q) (TargetN12Local Q) (n12Pull2 Q (lowerA4 (polyFn Q) 0))) *
            target3ToCarrier3 Q (algebraMap (N12Target2 Q) (TargetN12Local Q) (n12Target2Z Q 0)) +
            target3ToCarrier3 Q (algebraMap (N12Target2 Q) (TargetN12Local Q) (n12Pull2 Q (lowerB4 (polyFn Q) 0))) = 0
        rw [← map_mul, ← map_add, ← map_mul, ← map_add]
        have heq' : n12Pull2 Q (lowerA4 (polyFn Q) 0) * n12Target2Z Q 0 +
            n12Pull2 Q (lowerB4 (polyFn Q) 0) = 0 := by
          change n12Pull (n12Target2W Q) (n12Target2U Q) (lowerA4 (polyFn Q) 0) * n12Target2Z Q 0 +
            n12Pull (n12Target2W Q) (n12Target2U Q) (lowerB4 (polyFn Q) 0) = 0
          rw [hA0, hB0]
          exact heq
        rw [heq', map_zero, map_zero]
      have hinv := mul_regularInv (cd.slope_unit 0)
      linear_combination
        regularInv (cd.slope_unit 0) * hsum -
          target3ToCarrier3 Q (chartToTarget3 Q (rename Sum.inl (X (11 : Fin 15)))) * hinv
    have hReadA (P : MvPolynomial (Fin 7) K) :
        target3ToCarrier3 Q (chartToTarget3 Q (rename Sum.inl (rename n12UpperRead P))) =
          low0 (rename n12ReadA P) := by
      have h1 : ((target3ToCarrier3 Q).comp (chartToTarget3 Q)).comp
          ((rename Sum.inl).comp (rename n12UpperRead)) = low0.comp (rename n12ReadA) := by
        apply MvPolynomial.algHom_ext
        intro i
        have hlt : (n12UpperRead i).val < 11 := by fin_cases i <;> decide
        simp only [AlgHom.comp_apply, rename_X, low0, n12CarrierLow0, aeval_X]
        have hch : chartToTarget3 Q (X (.inl (n12UpperRead i))) =
            n12Pull3 Q (X (initialColumn (n12DirectColumn ⟨(n12UpperRead i).val, hlt⟩))) := by
          simp only [chartToTarget3, chartToTarget2, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom',
            n12Pull3, n12Pull2, n12Pull, aeval_X]
          have hidx : (v5InitIdx (initialColumn (n12DirectColumn ⟨(n12UpperRead i).val, hlt⟩)).val).getD 0 =
              n12DirectColumn ⟨(n12UpperRead i).val, hlt⟩ := by simp [initialColumn, v5InitIdx_v5Init]
          rw [hidx, n12Fill_direct]
          simp only [n12Target2W, n12Target1W, n12ChartW]
        rw [hch]
        change n12CarrierInitHom Q (X (initialColumn (n12DirectColumn ⟨(n12UpperRead i).val, hlt⟩))) =
          n12CarrierInitHom Q (lowerVec4 (0 : InitRing K) 0 (v4Low (n12ReadA i)))
        congr 1
        have hw : weight (Fin.insertNth (0 : Fin 5) false (v4Low (n12ReadA i)) : Vertex 5) < 4 := by
          fin_cases i <;> decide
        simp only [lowerVec4, hw, ↓reduceDIte]
        exact congrArg X (n12_readA_upper1_col i)
      exact AlgHom.congr_fun h1 P
    simp only [map_sub, map_mul, hX11, hReadA] at hg0
    change low0 ((-n12B15 Q) * rename n12ReadA S - rename n12ReadA R * n12A15 Q) = 0
    rw [map_sub, map_mul, map_mul, map_neg, hlow0_A, hlow0_B]
    have hinv := mul_regularInv (cd.slope_unit 0)
    linear_combination n12CarrierInitHom Q (lowerA4 (polyFn Q) 0) * hg0 -
      (-n12CarrierInitHom Q (lowerB4 (polyFn Q) 0)) * low0 (rename n12ReadA S) * hinv
  -- Second cleared numerator `Pb ∈ P_low` (from same-component equality `hP₂_eq`!)
  have hPb_mem : (-n12B15 Q) * rename n12ReadB S - rename n12ReadB R * n12A15 Q ∈ P_low := by
    have hg0 : n12CarrierPsi2 cd (X 11 * rename n12UpperRead S - rename n12UpperRead R) = 0 := by
      rw [← hP₂_eq] at hgraph
      exact hgraph
    have hX11 : n12CarrierPsi2 cd (X (11 : Fin 15)) =
        -(n12CarrierInitHom Q (lowerB4 (polyFn Q) 0)) * regularInv (cd.slope_unit 0) := by
      simp only [n12CarrierPsi2, aeval_X, n12CarrierPsi2Coord]
      rfl
    have hReadB (P : MvPolynomial (Fin 7) K) :
        n12CarrierPsi2 cd (rename n12UpperRead P) = low0 (rename n12ReadB P) := by
      have h1 : (n12CarrierPsi2 cd).comp (rename n12UpperRead) = low0.comp (rename n12ReadB) := by
        apply MvPolynomial.algHom_ext
        intro i
        have hlt : (n12UpperRead i).val < 11 := by fin_cases i <;> decide
        simp only [AlgHom.comp_apply, rename_X, n12CarrierPsi2, low0, n12CarrierLow0, aeval_X,
          n12CarrierPsi2Coord, hlt, ↓reduceDIte]
        congr 1
        have hw : weight (Fin.insertNth (0 : Fin 5) false (v4Low (n12ReadB i)) : Vertex 5) < 4 := by
          fin_cases i <;> decide
        simp only [lowerVec4, hw, ↓reduceDIte]
        exact congrArg X (n12_readB_upper2_col i)
      exact AlgHom.congr_fun h1 P
    simp only [map_sub, map_mul, hX11, hReadB] at hg0
    change low0 ((-n12B15 Q) * rename n12ReadB S - rename n12ReadB R * n12A15 Q) = 0
    rw [map_sub, map_mul, map_mul, map_neg, hlow0_A, hlow0_B]
    have hinv := mul_regularInv (cd.slope_unit 0)
    linear_combination n12CarrierInitHom Q (lowerA4 (polyFn Q) 0) * hg0 -
      (-n12CarrierInitHom Q (lowerB4 (polyFn Q) 0)) * low0 (rename n12ReadB S) * hinv
  -- Compute exact `rationalNormal` entries and close height = 1 + `n12_no_common_prime_of_restriction`
  have hrat_eq (r : Fin 15) :
      rationalNormal (-n12B15 Q) (n12A15 Q) (s₀ ∘ sigmaProject 0) r = lowGrad Q (baseInit x) 0 r := by
    have h1 : s₀ ∘ sigmaProject 0 = baseDelta12 x ∘ lowDelta12Col 0 := by
      funext j; exact congrArg (baseDelta12 x) (lowDelta12Col_zero_eq j).symm
    rw [h1, rationalNormal_lower_eq_lowGrad hMA x 0 r]
  have hν1 : rationalNormal (-n12B15 Q) (n12A15 Q) (s₀ ∘ sigmaProject 0) 1 = normC Q x 0 := by
    rw [hrat_eq, lowGrad_layB_eq hMA hΔ hα hA, show v4Low 1 = singV 0 by decide]; rfl
  have hν2 : rationalNormal (-n12B15 Q) (n12A15 Q) (s₀ ∘ sigmaProject 0) 2 = normC Q x 1 := by
    rw [hrat_eq, lowGrad_layB_eq hMA hΔ hα hA, show v4Low 2 = singV 1 by decide]; rfl
  have hν11 : rationalNormal (-n12B15 Q) (n12A15 Q) (s₀ ∘ sigmaProject 0) 11 = normG Q x 0 := by
    rw [hrat_eq, lowGrad_layB_eq hMA hΔ hα hA, show v4Low 11 = lagW3 0 by decide]; rfl
  have hν12 : rationalNormal (-n12B15 Q) (n12A15 Q) (s₀ ∘ sigmaProject 0) 12 = normG Q x 1 := by
    rw [hrat_eq, lowGrad_layB_eq hMA hΔ hα hA, show v4Low 12 = lagW3 1 by decide]; rfl
  have hA15_ev : eval (s₀ ∘ sigmaProject 0) (n12A15 Q) ≠ 0 := by
    rw [hs₀_eq, n12A15, eval_regPsi_lower4 _ (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)),
      (eval_layB_A_B hMA x 0).1]
    exact hA
  have hPa_ne : (-n12B15 Q) * rename n12ReadA S - rename n12ReadA R * n12A15 Q ≠ 0 := by
    intro hz
    obtain ⟨hu, -⟩ := n12_chain_normals (-n12B15 Q) (n12A15 Q) R S hcross s₀ hA15_ev hSreg
    have h2 := congrFun hu 2
    rw [hz] at h2
    have hlhs : rationalNormal (0 : MvPolynomial (Fin 15) K)
        (n12A15 Q * rename n12ReadA S) (s₀ ∘ sigmaProject 0) 2 = 0 := by
      simp [rationalNormal]
    rw [hlhs] at h2
    simp only [n12NormalA, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, hν2] at h2
    exact hc1 h2.symm
  have hPlow_ge1 : 1 ≤ P_low.height := by
    apply Order.one_le_iff_ne_zero.mpr
    intro hz
    have hb := Ideal.height_eq_zero_iff_eq_bot.mp hz
    exact hPa_ne (by simpa only [hb, Ideal.mem_bot] using hPa_mem)
  have hPlow_ht1 : P_low.height = 1 :=
    le_antisymm (n12CarrierLow0_height_le_one cd.dom cd.inj03) hPlow_ge1
  exact n12_no_common_prime_of_restriction (-n12B15 Q) (n12A15 Q) R S hcross s₀
    hA15_ev hSreg P_low hPlow_ht1 hPlow_pt hPa_mem hPb_mem
    (by rwa [hν2]) (by rwa [hν1, hν2, hν11, hν12])

/-- Positive form of Theorem N12: `LINK(12)` helper nonvanishing
(`deltaMap 1 (hatA Q 1) ≠ 0 ∨ deltaMap 1 (hatB Q 1) ≠ 0`). -/
theorem n12_link12_nonzero [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hc0 : normC Q x 0 ≠ 0) (hc1 : normC Q x 1 ≠ 0) (hg1 : normG Q x 1 ≠ 0)
    (hminor : normC Q x 1 * normG Q x 1 - normC Q x 0 * normG Q x 0 ≠ 0) :
    deltaMap 1 (hatA Q 1) ≠ 0 ∨ deltaMap 1 (hatB Q 1) ≠ 0 := by
  by_contra hvan
  push Not at hvan
  exact not_van12_of_c0_c1_g1_nonparallel h hα hA hc0 hc1 hg1 hminor hvan.1 hvan.2

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap
