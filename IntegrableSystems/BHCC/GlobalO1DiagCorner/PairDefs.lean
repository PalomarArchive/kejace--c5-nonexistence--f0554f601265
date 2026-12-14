module

public import IntegrableSystems.BHCC.GlobalO1.AllDegHomogLimit
public import IntegrableSystems.BHCC.AllDegConstBg.PlusDefs
public import IntegrableSystems.BHCC.AllDegConstBg.PlusLinearFacesBase
public import IntegrableSystems.BHCC.AllDegConstBg.PlusJetBridge
public import IntegrableSystems.BHCC.LayeredBackground
public import IntegrableSystems.BHCC.PolynomialSeriesCompletion

/-!
# Core definitions for the unique projective diagonal corner `r = (1, 1, 1, 1)` pair tower

Defines:
1. `HasFormalCompletionPair Plo Pup`: formal power-series completions of the 5-cube around `0`
   solving `Plo` on all 5 lower faces and `Pup` on all 5 upper faces.
2. `hasFormalCompletionPair_of_projSegrePair`: derives `HasFormalCompletionPair Plo Pup` directly
   from `Consistent5 (polyFn P)` and a 6-level affine Segre frame `(x, lam)` at `r = (1, 1, 1, 1)`
   via `PolynomialSource.exists_series_completion_at` and `LayeredBackground`.
3. `mobiusVec`, `mobiusLevel`, and the 6-level Möbius gauge `(mobius6Lo c, mobius6Up c)` with its
   exact additive group law (`mobiusVec_comp`), degree-2 `G_6` shift, and preservation of
   `HasFormalCompletionPair` (`hasFormalCompletionPair_mobius6`).
4. `pairDefectPlus`, `antiPoly`, `symDefectPlus`, `antiDefectPlus`, and the exact antipodal
   splitting theorem `pairDefectPlus_eq_zero_iff_sym_anti`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1DiagCorner

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.AllDegConstBg
open IntegrableSystems.BHCC.GlobalO1

/-! ## 1. Pair formal completions on the 5-cube -/

section FormalCompletionPair

variable {K : Type*} [Field K]

/-- A pair `(Plo, Pup)` of 4-cube equations has formal completions around `0` if every initial
power-series datum with zero constant term extends to all 32 vertices of the 5-cube solving `Plo`
on all 5 lower faces and `Pup` on all 5 upper faces. -/
def HasFormalCompletionPair (Plo Pup : MvPolynomial (Vertex 4) K) : Prop :=
  ∀ a : InitialData 4 (PowerSeries K),
    (∀ v, PowerSeries.constantCoeff (a v) = 0) →
    ∃ x : Vertex 5 → PowerSeries K,
      (∀ v : InitialVertex 4, x v.val = a v) ∧
      (∀ v, PowerSeries.constantCoeff (x v) = 0) ∧
      (∀ i : Fin 5, eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i false v)) Plo = 0) ∧
      (∀ i : Fin 5, eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i true v)) Pup = 0)

/-- The equal pair `(QPlus κ, QPlus κ)` has formal completions around `0`. -/
theorem hasFormalCompletionPair_QPlus [CharZero K] (κ : K) :
    HasFormalCompletionPair (QPlus κ) (QPlus κ) := by
  intro a ha
  obtain ⟨x, hi, hc, hf⟩ := exists_series_completion_QPlus κ a ha
  exact ⟨x, hi, hc, fun i ↦ hf i false, fun i ↦ hf i true⟩

/-- Helper index for 4-cube vertex weight in `Fin 5`. -/
def wt4 (v : Vertex 4) : Fin 5 :=
  ⟨weight v, Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v)⟩

/-- Helper index for 5-cube vertex weight in `Fin 6`. -/
def wt5 (w : Vertex 5) : Fin 6 :=
  ⟨weight w, Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le w)⟩

theorem wt5_insertNth_false (i : Fin 5) (v : Vertex 4) :
    wt5 (Fin.insertNth i false v) = (wt4 v).castSucc := by
  ext
  simp [wt5, wt4, Cube.CountingCompletion.weight_insertNth]

theorem wt5_insertNth_true (i : Fin 5) (v : Vertex 4) :
    wt5 (Fin.insertNth i true v) = (wt4 v).succ := by
  ext
  simp [wt5, wt4, Cube.CountingCompletion.weight_insertNth, add_comm]

private theorem eval₂_substitute_series {K : Type*} [Field K]
    (Q : MvPolynomial (Vertex 4) K) (sc sh : Vertex 4 → K)
    (y_f : Vertex 4 → PowerSeries K) :
    eval₂ PowerSeries.C y_f (AffineCubeConjugacy.substitute sc sh Q) =
      eval₂ PowerSeries.C (fun v ↦ PowerSeries.C (sc v) * y_f v + PowerSeries.C (sh v)) Q := by
  unfold AffineCubeConjugacy.substitute
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => rw [map_add, eval₂_add, eval₂_add, ihp, ihq]
  | mul_X p v ih => rw [map_mul, eval₂_mul, eval₂_mul, ih, bind₁_X_right, eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_C, eval₂_X]

private theorem pderiv_prod_X_of_notMem {R : Type*} [CommRing R]
    (S : Finset (Vertex 4)) {v : Vertex 4} (hv : v ∉ S) :
    pderiv v (∏ u ∈ S, (X u : MvPolynomial (Vertex 4) R)) = 0 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hva : a ≠ v := fun h ↦ hv (h ▸ Finset.mem_insert_self a S)
    have hvS : v ∉ S := fun h ↦ hv (Finset.mem_insert_of_mem h)
    rw [Finset.prod_insert ha, Derivation.leibniz, pderiv_X, Pi.single_eq_of_ne hva,
        ih hvS, smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, add_zero]

private theorem slope4_eq_eval_pderiv {K : Type*} [Field K]
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (f : Vertex 4 → K) :
    slope4 (polyFn P) f = eval f (pderiv top4V P) := by
  have hexp := eq_sum_sqExp_of_multiaffine hMA
  have hev (c : K) : eval (Function.update f top4V c) P =
      ∑ S : Finset (Vertex 4), P.coeff (sqExp S) *
        (if top4V ∈ S then c * ∏ v ∈ S.erase top4V, f v else ∏ v ∈ S, f v) := by
    conv_lhs => rw [hexp]
    simp only [eval_sum, eval_mul, eval_C, eval_prod, eval_X]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    congr 1
    by_cases htop : top4V ∈ S
    · rw [ite_eq_left htop, ← Finset.mul_prod_erase S _ htop, Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun v hv ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
    · rw [ite_eq_right htop]
      refine Finset.prod_congr rfl fun v hv ↦ by
        rw [Function.update_of_ne (by rintro rfl; exact htop hv)]
  have hpd : eval f (pderiv top4V P) =
      ∑ S : Finset (Vertex 4), P.coeff (sqExp S) *
        (if top4V ∈ S then ∏ v ∈ S.erase top4V, f v else 0) := by
    conv_lhs => rw [hexp]
    rw [map_sum, eval_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [pderiv_C_mul, eval_mul, eval_C]
    congr 1
    by_cases htop : top4V ∈ S
    · rw [ite_eq_left htop, ← Finset.mul_prod_erase S _ htop, Derivation.leibniz, pderiv_X_self,
          smul_eq_mul, smul_eq_mul, mul_one,
          pderiv_prod_X_of_notMem _ (Finset.notMem_erase top4V S), mul_zero, zero_add, eval_prod]
      simp
    · rw [ite_eq_right htop, pderiv_prod_X_of_notMem _ htop, map_zero]
  unfold slope4 polyFn
  rw [hev 1, hev 0, hpd, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases htop : top4V ∈ S <;> simp [htop]

/-- A 6-level affine Segre frame `(x, lam)` at `r = (1, 1, 1, 1)` for a multiaffine `Consistent5`
polynomial `P` yields `HasFormalCompletionPair Plo Pup`. -/
theorem hasFormalCompletionPair_of_projSegrePair [Infinite K]
    {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (x lam : Fin 6 → K) (cLo cUp : K)
    (hlam : ∀ k, lam k ≠ 0) (hcLo : cLo ≠ 0) (hcUp : cUp ≠ 0)
    (hPlo0 : eval 0 (C cLo * AffineCubeConjugacy.substitute
      (fun v ↦ lam (wt4 v).castSucc) (layerProfileLower x) P) = 0)
    (hPup0 : eval 0 (C cUp * AffineCubeConjugacy.substitute
      (fun v ↦ lam (wt4 v).succ) (layerProfileUpper x) P) = 0)
    (hPlo_top : eval 0 (pderiv top4V (C cLo * AffineCubeConjugacy.substitute
      (fun v ↦ lam (wt4 v).castSucc) (layerProfileLower x) P)) ≠ 0)
    (hPup_top : eval 0 (pderiv top4V (C cUp * AffineCubeConjugacy.substitute
      (fun v ↦ lam (wt4 v).succ) (layerProfileUpper x) P)) ≠ 0) :
    HasFormalCompletionPair
      (C cLo * AffineCubeConjugacy.substitute
        (fun v ↦ lam (wt4 v).castSucc) (layerProfileLower x) P)
      (C cUp * AffineCubeConjugacy.substitute
        (fun v ↦ lam (wt4 v).succ) (layerProfileUpper x) P) := by
  set scaleLo : Vertex 4 → K := fun v ↦ lam (wt4 v).castSucc
  set scaleUp : Vertex 4 → K := fun v ↦ lam (wt4 v).succ
  set Plo := C cLo * AffineCubeConjugacy.substitute scaleLo (layerProfileLower x) P
  set Pup := C cUp * AffineCubeConjugacy.substitute scaleUp (layerProfileUpper x) P
  -- Extract root and top-slope conditions for `P` on `layerProfileLower x` and `layerProfileUpper x`.
  have hP_lo0 : polyFn P (layerProfileLower x) = 0 := by
    change eval 0 Plo = 0 at hPlo0
    simp only [Plo, map_mul, eval_C, AffineCubeConjugacy.eval_substitute, Pi.zero_apply,
      mul_zero, zero_add] at hPlo0
    exact (mul_eq_zero.mp hPlo0).resolve_left hcLo
  have hP_up0 : polyFn P (layerProfileUpper x) = 0 := by
    change eval 0 Pup = 0 at hPup0
    simp only [Pup, map_mul, eval_C, AffineCubeConjugacy.eval_substitute, Pi.zero_apply,
      mul_zero, zero_add] at hPup0
    exact (mul_eq_zero.mp hPup0).resolve_left hcUp
  have hP_lo_slope : slope4 (polyFn P) (layerProfileLower x) ≠ 0 := by
    rw [slope4_eq_eval_pderiv hMA]
    intro h0
    apply hPlo_top
    simp only [Plo, pderiv_C_mul, pderiv_substitute_allDeg, map_mul, eval_C,
      AffineCubeConjugacy.eval_substitute, Pi.zero_apply, mul_zero, zero_add, h0, mul_zero]
  have hP_up_slope : slope4 (polyFn P) (layerProfileUpper x) ≠ 0 := by
    rw [slope4_eq_eval_pderiv hMA]
    intro h0
    apply hPup_top
    simp only [Pup, pderiv_C_mul, pderiv_substitute_allDeg, map_mul, eval_C,
      AffineCubeConjugacy.eval_substitute, Pi.zero_apply, mul_zero, zero_add, h0, mul_zero]
  -- Define layered background `b w = x (wt5 w)` and `u : ℕ → K` matching `x`.
  let u : ℕ → K := fun n ↦ if h : n < 6 then x ⟨n, h⟩ else 0
  let b : Vertex 5 → K := fun w ↦ x (wt5 w)
  have hlo_prof : ∀ v : Vertex 4, v ≠ top4V →
      LayeredBackground.lowerProfile u v = layerProfileLower x v := by
    intro v hv
    have hw : weight v < 4 := by
      have hle := Cube.CountingCompletion.weight_le v
      by_contra hge
      have heq4 : weight v = 4 := by omega
      apply hv
      have hall : (Finset.univ.filter fun i : Fin 4 ↦ v i = true) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa [weight] using heq4)
      funext i
      have hi : i ∈ Finset.univ.filter (fun j : Fin 4 ↦ v j = true) := by rw [hall]; simp
      exact (Finset.mem_filter.mp hi).2
    simp [LayeredBackground.lowerProfile, layerProfileLower, u, hw, Nat.lt_trans hw (by omega : 4 < 6)]
  have hslope_lo : slope4 (polyFn P) (LayeredBackground.lowerProfile u) ≠ 0 := by
    have hupd (c : K) : Function.update (LayeredBackground.lowerProfile u) top4V c =
        Function.update (layerProfileLower x) top4V c := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp
      · rw [Function.update_of_ne hv, Function.update_of_ne hv, hlo_prof v hv]
    have heq : slope4 (polyFn P) (LayeredBackground.lowerProfile u) =
        slope4 (polyFn P) (layerProfileLower x) := by
      unfold slope4; rw [hupd 1, hupd 0]
    rw [heq]; exact hP_lo_slope
  have hsolve_lo : solve4 (polyFn P) (LayeredBackground.lowerProfile u) = x 4 := by
    have hupd : Function.update (LayeredBackground.lowerProfile u) top4V (x 4) =
        layerProfileLower x := by
      funext v
      by_cases hv : v = top4V
      · subst hv
        simp only [Function.update_self, layerProfileLower]
        rfl
      · rw [Function.update_of_ne hv, hlo_prof v hv]
    have hroot_upd : polyFn P (Function.update (LayeredBackground.lowerProfile u) top4V (x 4)) = 0 := by
      rw [hupd]; exact hP_lo0
    exact ((solve4_spec (multiAffine4_polyFn hMA) (LayeredBackground.lowerProfile u) hslope_lo (x 4)).mp hroot_upd).symm
  have hup_prof : ∀ v : Vertex 4, v ≠ top4V →
      LayeredBackground.upperProfile (polyFn P) u v = layerProfileUpper x v := by
    intro v hv
    have hw : weight v < 4 := by
      have hle := Cube.CountingCompletion.weight_le v
      by_contra hge
      have heq4 : weight v = 4 := by omega
      apply hv
      have hall : (Finset.univ.filter fun i : Fin 4 ↦ v i = true) = Finset.univ :=
        Finset.eq_univ_of_card _ (by simpa [weight] using heq4)
      funext i
      have hi : i ∈ Finset.univ.filter (fun j : Fin 4 ↦ v j = true) := by rw [hall]; simp
      exact (Finset.mem_filter.mp hi).2
    unfold LayeredBackground.upperProfile layerProfileUpper
    by_cases h3 : 1 + weight v < 4
    · rw [ite_eq_left h3]
      simp [u, show 1 + weight v < 6 by omega, show weight v + 1 = 1 + weight v by omega]
    · have hw3 : weight v = 3 := by omega
      rw [ite_eq_right h3, ite_eq_left (by omega), hsolve_lo]
      simp [hw3]
  have hslope_up : slope4 (polyFn P) (LayeredBackground.upperProfile (polyFn P) u) ≠ 0 := by
    have hupd (c : K) : Function.update (LayeredBackground.upperProfile (polyFn P) u) top4V c =
        Function.update (layerProfileUpper x) top4V c := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp
      · rw [Function.update_of_ne hv, Function.update_of_ne hv, hup_prof v hv]
    have heq : slope4 (polyFn P) (LayeredBackground.upperProfile (polyFn P) u) =
        slope4 (polyFn P) (layerProfileUpper x) := by
      unfold slope4; rw [hupd 1, hupd 0]
    rw [heq]; exact hP_up_slope
  have hfr : ForwardRegular4 (polyFn P) (fun v : InitialVertex 4 ↦ b v.val) := by
    have heq : (fun v : InitialVertex 4 ↦ b v.val) = LayeredBackground.initial u := by
      funext v
      have hv : weight v.val < 6 := Nat.lt_trans v.property (by omega)
      simp [b, wt5, LayeredBackground.initial, u, hv]
    rw [heq]
    exact (LayeredBackground.forwardRegular4_initial_iff (polyFn P) u).mpr ⟨hslope_lo, hslope_up⟩
  have hb_lo (i : Fin 5) : (fun v ↦ b (Fin.insertNth i false v)) = layerProfileLower x := by
    funext v
    simp [b, wt5_insertNth_false, layerProfileLower, wt4]
  have hb_up (i : Fin 5) : (fun v ↦ b (Fin.insertNth i true v)) = layerProfileUpper x := by
    funext v
    simp [b, wt5_insertNth_true, layerProfileUpper, wt4]
  -- Now lift any zero-constant initial series `a` to `a_u v = C (b v) + C (lam (wt5 v)) * a v`!
  intro a ha
  let a_u : InitialData 4 (PowerSeries K) := fun v ↦
    PowerSeries.C (b v.val) + PowerSeries.C (lam (wt5 v.val)) * a v
  have ha_u : ∀ v, PowerSeries.constantCoeff (a_u v) = b v.val := fun v ↦ by
    simp [a_u, ha v]
  obtain ⟨xu, hxu_init, hxu_const, hxu_face⟩ :=
    PolynomialSource.exists_series_completion_at hMA hc b hfr
      (fun i ↦ by rw [hb_lo i]; exact hP_lo0) (by rw [hb_up 0]; exact hP_up0) a_u ha_u
  let y : Vertex 5 → PowerSeries K := fun w ↦
    PowerSeries.C (lam (wt5 w))⁻¹ * (xu w - PowerSeries.C (b w))
  have hxu_eq : ∀ w : Vertex 5, xu w = PowerSeries.C (lam (wt5 w)) * y w + PowerSeries.C (b w) := by
    intro w
    dsimp only [y]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (hlam (wt5 w)), map_one, one_mul, sub_add_cancel]
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · intro v
    dsimp only [y]
    rw [hxu_init v]
    dsimp only [a_u]
    rw [add_sub_cancel_left, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hlam (wt5 v.val)),
      map_one, one_mul]
  · intro w
    simp [y, hxu_const w]
  · intro i
    have hsub : eval₂ PowerSeries.C (fun v ↦ y (Fin.insertNth i false v)) Plo =
        PowerSeries.C cLo * eval₂ PowerSeries.C (fun v ↦ xu (Fin.insertNth i false v)) P := by
      dsimp only [Plo]
      rw [eval₂_mul, eval₂_C, eval₂_substitute_series]
      congr 1
      have harg : (fun v ↦ PowerSeries.C (scaleLo v) * y (Fin.insertNth i false v) +
            PowerSeries.C (layerProfileLower x v)) =
          fun v ↦ xu (Fin.insertNth i false v) := by
        funext v
        rw [hxu_eq (Fin.insertNth i false v), wt5_insertNth_false]
        have hbv : b (Fin.insertNth i false v) = layerProfileLower x v := congrFun (hb_lo i) v
        rw [hbv]
      rw [harg]
    rw [hsub, hxu_face i false, mul_zero]
  · intro i
    have hsub : eval₂ PowerSeries.C (fun v ↦ y (Fin.insertNth i true v)) Pup =
        PowerSeries.C cUp * eval₂ PowerSeries.C (fun v ↦ xu (Fin.insertNth i true v)) P := by
      dsimp only [Pup]
      rw [eval₂_mul, eval₂_C, eval₂_substitute_series]
      congr 1
      have harg : (fun v ↦ PowerSeries.C (scaleUp v) * y (Fin.insertNth i true v) +
            PowerSeries.C (layerProfileUpper x v)) =
          fun v ↦ xu (Fin.insertNth i true v) := by
        funext v
        rw [hxu_eq (Fin.insertNth i true v), wt5_insertNth_true]
        have hbv : b (Fin.insertNth i true v) = layerProfileUpper x v := congrFun (hb_up i) v
        rw [hbv]
      rw [harg]
    rw [hsub, hxu_face i true, mul_zero]

end FormalCompletionPair

/-! ## 2. Coordinate-wise and 6-level Möbius gauge -/

section MobiusVec

variable {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]

/-- Coordinate-wise multiaffine Möbius transform:
`∏_v (1 + t_v X_v) * P(X_v / (1 + t_v X_v))`. -/
noncomputable def mobiusVec (t : σ → R) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ S : Finset σ,
    C (P.coeff (sqExp S)) * (∏ v ∈ S, X v) * (∏ v ∈ Sᶜ, (1 + C (t v) * X v))

theorem mobiusVec_zero {P : MvPolynomial σ R} (hP : ∀ v, P.degreeOf v ≤ 1) :
    mobiusVec (0 : σ → R) P = P := by
  simp only [mobiusVec, Pi.zero_apply, map_zero, zero_mul, add_zero, Finset.prod_const_one, mul_one]
  exact (eq_sum_sqExp_of_multiaffine hP).symm

theorem degreeOf_mobiusVec_le_one (t : σ → R) (P : MvPolynomial σ R) (v : σ) :
    (mobiusVec t P).degreeOf v ≤ 1 := by
  classical
  have hexp : ∀ S : Finset σ,
      C (P.coeff (sqExp S)) * (∏ u ∈ S, X u) * (∏ u ∈ Sᶜ, (1 + C (t u) * X u)) =
        ∑ T ∈ Sᶜ.powerset, C (P.coeff (sqExp S) * ∏ u ∈ T, t u) * ∏ u ∈ S ∪ T, X u := by
    intro S
    have hcomm : ∏ u ∈ Sᶜ, ((1 : MvPolynomial σ R) + C (t u) * X u) =
        ∏ u ∈ Sᶜ, (C (t u) * X u + 1) :=
      Finset.prod_congr rfl fun _ _ ↦ add_comm _ _
    rw [hcomm, Finset.prod_add, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hdisj : Disjoint S T := disjoint_compl_right.mono_right (Finset.mem_powerset.mp hT)
    simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, ← map_prod,
      map_mul, Finset.prod_union hdisj]
    ring
  unfold mobiusVec
  rw [Finset.sum_congr rfl fun S _ ↦ hexp S]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun T _ ↦ ?_)
  exact (degreeOf_C_mul_le _ _ _).trans (degreeOf_prod_X_le_one (S ∪ T) v)

theorem coeff_mobiusVec_sqExp (t : σ → R) (P : MvPolynomial σ R) (U : Finset σ) :
    (mobiusVec t P).coeff (sqExp U) =
      ∑ S ∈ U.powerset, P.coeff (sqExp S) * ∏ v ∈ U \ S, t v := by
  classical
  unfold mobiusVec
  rw [coeff_sum]
  have hterm (S : Finset σ) :
      (C (P.coeff (sqExp S)) * (∏ v ∈ S, X v) * (∏ v ∈ Sᶜ, (1 + C (t v) * X v))).coeff (sqExp U) =
        if S ⊆ U then P.coeff (sqExp S) * ∏ v ∈ U \ S, t v else 0 := by
    have hexp : ∏ v ∈ Sᶜ, ((1 : MvPolynomial σ R) + C (t v) * X v) =
        ∑ T ∈ Sᶜ.powerset, C (∏ v ∈ T, t v) * ∏ v ∈ T, X v := by
      have hcomm : ∏ v ∈ Sᶜ, ((1 : MvPolynomial σ R) + C (t v) * X v) =
          ∏ v ∈ Sᶜ, (C (t v) * X v + 1) :=
        Finset.prod_congr rfl fun _ _ ↦ add_comm _ _
      rw [hcomm, Finset.prod_add]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, ← map_prod]
    rw [hexp, Finset.mul_sum, coeff_sum]
    have hsub (T : Finset σ) (hT : T ∈ Sᶜ.powerset) :
        (C (P.coeff (sqExp S)) * (∏ v ∈ S, X v) * (C (∏ v ∈ T, t v) * ∏ v ∈ T, X v)).coeff
          (sqExp U) =
        if S ∪ T = U then P.coeff (sqExp S) * ∏ v ∈ T, t v else 0 := by
      have hdisj : Disjoint S T :=
        disjoint_compl_right.mono_right (Finset.mem_powerset.mp hT)
      have hrew : C (P.coeff (sqExp S)) * (∏ v ∈ S, X v) * (C (∏ v ∈ T, t v) * ∏ v ∈ T, X v) =
          C (P.coeff (sqExp S) * ∏ v ∈ T, t v) * ∏ v ∈ S ∪ T, X v := by
        rw [Finset.prod_union hdisj, map_mul]; ring
      rw [hrew, coeff_C_mul, ← monomial_sqExp, coeff_monomial]
      by_cases h : S ∪ T = U
      · simp [h]
      · have hne : sqExp (S ∪ T) ≠ sqExp U := fun heq ↦ h (sqExp_injective heq)
        simp [h, hne]
    rw [Finset.sum_congr rfl hsub]
    by_cases hSU : S ⊆ U
    · rw [ite_eq_left hSU, Finset.sum_eq_single (U \ S)]
      · rw [ite_eq_left (Finset.union_sdiff_of_subset hSU)]
      · intro T hT hne
        have hdisj : Disjoint S T := disjoint_compl_right.mono_right (Finset.mem_powerset.mp hT)
        have : S ∪ T ≠ U := fun hu ↦ hne (by rw [← hu, Finset.union_sdiff_cancel_left hdisj])
        simp [this]
      · intro hnot
        exfalso; apply hnot
        rw [Finset.mem_powerset]
        intro v hv; exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hv).2
    · rw [ite_eq_right hSU]
      refine Finset.sum_eq_zero fun T _ ↦ ?_
      have : S ∪ T ≠ U := fun hu ↦ hSU (hu ▸ Finset.subset_union_left)
      simp [this]
  rw [Finset.sum_congr rfl fun S _ ↦ hterm S, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext S; simp

theorem coeff_mobiusVec_comp_sqExp (s t : σ → R) (P : MvPolynomial σ R) (U : Finset σ) :
    (mobiusVec s (mobiusVec t P)).coeff (sqExp U) = (mobiusVec (s + t) P).coeff (sqExp U) := by
  classical
  rw [coeff_mobiusVec_sqExp, coeff_mobiusVec_sqExp]
  have hstep : ∑ T ∈ U.powerset, (mobiusVec t P).coeff (sqExp T) * ∏ v ∈ U \ T, s v =
      ∑ T ∈ U.powerset, ∑ S ∈ U.powerset,
        if S ⊆ T then P.coeff (sqExp S) * (∏ v ∈ T \ S, t v) * (∏ v ∈ U \ T, s v) else 0 := by
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [coeff_mobiusVec_sqExp, Finset.sum_mul, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext S; simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun h ↦ ⟨h.trans (Finset.mem_powerset.mp hT), h⟩, fun h ↦ h.2⟩
  rw [hstep, Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSU : S ⊆ U := Finset.mem_powerset.mp hS
  rw [← Finset.sum_filter]
  have hfilt : U.powerset.filter (fun T ↦ S ⊆ T) = (U \ S).powerset.image (S ∪ ·) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    constructor
    · rintro ⟨hTU, hST⟩
      refine ⟨T \ S, Finset.sdiff_subset_sdiff hTU Finset.Subset.rfl, Finset.union_sdiff_of_subset hST⟩
    · rintro ⟨A, hA, rfl⟩
      exact ⟨Finset.union_subset hSU (hA.trans Finset.sdiff_subset), Finset.subset_union_left⟩
  rw [hfilt, Finset.sum_image]
  · have hprod : ∏ v ∈ U \ S, (s v + t v) =
        ∑ A ∈ (U \ S).powerset, (∏ v ∈ A, t v) * (∏ v ∈ (U \ S) \ A, s v) := by
      have hcomm : ∏ v ∈ U \ S, (s v + t v) = ∏ v ∈ U \ S, (t v + s v) :=
        Finset.prod_congr rfl fun _ _ ↦ add_comm _ _
      rw [hcomm, Finset.prod_add]
    simp only [Pi.add_apply, hprod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hdisj : Disjoint S A := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hA)
    have hts : (S ∪ A) \ S = A := Finset.union_sdiff_cancel_left hdisj
    have hus : U \ (S ∪ A) = (U \ S) \ A := by
      ext v; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto
    rw [hts, hus]; ring
  · intro A₁ hA₁ A₂ hA₂ heq
    dsimp only at heq
    have hd1 : Disjoint S A₁ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hA₁)
    have hd2 : Disjoint S A₂ := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp hA₂)
    calc A₁ = (S ∪ A₁) \ S := (Finset.union_sdiff_cancel_left hd1).symm
      _ = (S ∪ A₂) \ S := by rw [heq]
      _ = A₂ := Finset.union_sdiff_cancel_left hd2

theorem mobiusVec_comp (s t : σ → R) (P : MvPolynomial σ R) :
    mobiusVec s (mobiusVec t P) = mobiusVec (s + t) P := by
  classical
  rw [eq_sum_sqExp_of_multiaffine (degreeOf_mobiusVec_le_one s (mobiusVec t P)),
      eq_sum_sqExp_of_multiaffine (degreeOf_mobiusVec_le_one (s + t) P)]
  refine Finset.sum_congr rfl fun U _ ↦ ?_
  rw [coeff_mobiusVec_comp_sqExp]

theorem eval_zero_mobiusVec (t : σ → R) {P : MvPolynomial σ R} (h0 : eval 0 P = 0) :
    eval 0 (mobiusVec t P) = 0 := by
  rw [eval_zero_eq_coeff_zero] at h0 ⊢
  have hsq : (0 : σ →₀ ℕ) = sqExp (∅ : Finset σ) := by ext v; simp [sqExp_apply]
  rw [hsq, coeff_mobiusVec_sqExp]
  simp only [Finset.powerset_empty, Finset.sum_singleton, Finset.sdiff_empty, Finset.prod_empty,
    mul_one]
  rwa [← hsq]

theorem eval_zero_pderiv_mobiusVec (t : σ → R) {P : MvPolynomial σ R}
    (h0 : eval 0 P = 0) (v : σ) :
    eval 0 (pderiv v (mobiusVec t P)) = eval 0 (pderiv v P) := by
  rw [eval_zero_pderiv_eq_coeff_single, eval_zero_pderiv_eq_coeff_single, coeff_mobiusVec_sqExp]
  have hpow : ({v} : Finset σ).powerset = {∅, {v}} := by
    ext S; simp [Finset.subset_singleton_iff]
  have hc0 : P.coeff (sqExp (∅ : Finset σ)) = 0 := by
    rw [eval_zero_eq_coeff_zero] at h0
    have hsq : sqExp (∅ : Finset σ) = 0 := by ext u; simp [sqExp_apply]
    rwa [hsq]
  rw [hpow, Finset.sum_pair (Finset.singleton_ne_empty v).symm, hc0, zero_mul, zero_add]
  simp

/-- On degree-2 coefficients, `mobiusVec t` shifts a normalized polynomial (`P(0) = 0`, `∇P(0) = 1`)
by `t u + t v` on every pair `{u, v}` (`u ≠ v`). -/
theorem coeff_mobiusVec_pair (t : σ → R) {P : MvPolynomial σ R}
    (h0 : eval 0 P = 0) (hg : ∀ v, eval 0 (pderiv v P) = 1)
    {u v : σ} (huv : u ≠ v) :
    (mobiusVec t P).coeff (sqExp ({u, v} : Finset σ)) =
      P.coeff (sqExp ({u, v} : Finset σ)) + t u + t v := by
  rw [coeff_mobiusVec_sqExp]
  have hpow : ({u, v} : Finset σ).powerset = {∅, {u}, {v}, {u, v}} := by
    ext S
    simp only [Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hS
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · right; right; right; ext x; constructor
        · intro hx; exact hS hx
        · intro hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
      · right; left; ext x; constructor
        · intro hx; have := hS hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl
          · rfl
          · exact absurd hx hv
        · intro hx; rw [Finset.mem_singleton.mp hx]; exact hu
      · right; right; left; ext x; constructor
        · intro hx; have := hS hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
          rcases this with rfl | rfl
          · exact absurd hx hu
          · rfl
        · intro hx; rw [Finset.mem_singleton.mp hx]; exact hv
      · left; ext x; simp only [Finset.notMem_empty, iff_false]
        intro hx; have := hS hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this
        rcases this with rfl | rfl <;> contradiction
    · rintro (rfl | rfl | rfl | rfl) <;> simp
  have h0c : P.coeff (sqExp (∅ : Finset σ)) = 0 := by
    rw [eval_zero_eq_coeff_zero] at h0
    have hsq : sqExp (∅ : Finset σ) = 0 := by ext w; simp [sqExp_apply]
    rwa [hsq]
  have h1c (w : σ) : P.coeff (sqExp ({w} : Finset σ)) = 1 := by
    rw [← eval_zero_pderiv_eq_coeff_single, hg w]
  have hne1 : (∅ : Finset σ) ∉ ({({u} : Finset σ), {v}, {u, v}} : Finset (Finset σ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨(Finset.singleton_ne_empty u).symm, (Finset.singleton_ne_empty v).symm,
      (Finset.insert_ne_empty u {v}).symm⟩
  have hne2 : ({u} : Finset σ) ∉ ({({v} : Finset σ), {u, v}} : Finset (Finset σ)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨fun h ↦ huv (Finset.singleton_injective h), fun h ↦ huv.symm ?_⟩
    have hvmem : v ∈ ({u} : Finset σ) := by rw [h]; simp
    exact Finset.mem_singleton.mp hvmem
  have hne3 : ({v} : Finset σ) ∉ ({({u, v} : Finset σ)} : Finset (Finset σ)) := by
    simp only [Finset.mem_singleton]
    intro h; apply huv
    have humem : u ∈ ({v} : Finset σ) := by rw [h]; simp
    exact Finset.mem_singleton.mp humem
  rw [hpow, Finset.sum_insert hne1, Finset.sum_insert hne2, Finset.sum_insert hne3,
      Finset.sum_singleton, h0c, zero_mul, zero_add, h1c u, h1c v, one_mul, one_mul]
  have hs1 : ({u, v} : Finset σ) \ {u} = {v} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hne⟩
      · exact absurd rfl hne
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, huv.symm⟩
  have hs2 : ({u, v} : Finset σ) \ {v} = {u} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hne⟩
      · rfl
      · exact absurd rfl hne
    · rintro rfl; exact ⟨Or.inl rfl, huv⟩
  rw [hs1, hs2, Finset.sdiff_self, Finset.prod_singleton, Finset.prod_singleton,
      Finset.prod_empty, mul_one]
  ring

end MobiusVec

/-! ### 5-level and 6-level Möbius gauge -/

section Mobius6

variable {R : Type*} [CommRing R]

/-- 5-level Möbius transform on `Vertex 4`: parameter `c |v|` at vertex `v`. -/
noncomputable def mobiusLevel (c : Fin 5 → R) (P : MvPolynomial (Vertex 4) R) :
    MvPolynomial (Vertex 4) R :=
  mobiusVec (fun v ↦ c (wt4 v)) P

/-- Lower component of the 6-level Möbius gauge (`c_0, c_1, c_2, c_3, c_4`). -/
noncomputable def mobius6Lo (c : Fin 6 → R) (Plo : MvPolynomial (Vertex 4) R) :
    MvPolynomial (Vertex 4) R :=
  mobiusLevel (fun k : Fin 5 ↦ c k.castSucc) Plo

/-- Upper component of the 6-level Möbius gauge (`c_1, c_2, c_3, c_4, c_5`). -/
noncomputable def mobius6Up (c : Fin 6 → R) (Pup : MvPolynomial (Vertex 4) R) :
    MvPolynomial (Vertex 4) R :=
  mobiusLevel (fun k : Fin 5 ↦ c k.succ) Pup

theorem mobiusLevel_comp (c₁ c₂ : Fin 5 → R) (P : MvPolynomial (Vertex 4) R) :
    mobiusLevel c₁ (mobiusLevel c₂ P) = mobiusLevel (c₁ + c₂) P :=
  mobiusVec_comp _ _ P

theorem mobiusLevel_zero {P : MvPolynomial (Vertex 4) R} (hP : ∀ v, P.degreeOf v ≤ 1) :
    mobiusLevel (0 : Fin 5 → R) P = P :=
  mobiusVec_zero hP

theorem degreeOf_mobiusLevel_le_one (c : Fin 5 → R) (P : MvPolynomial (Vertex 4) R) (v : Vertex 4) :
    (mobiusLevel c P).degreeOf v ≤ 1 :=
  degreeOf_mobiusVec_le_one _ P v

/-- Evaluation identity for `mobiusVec` on power series with zero constant term. -/
private theorem eval₂_mobiusVec_series {K : Type*} [Field K]
    (t : Vertex 4 → K) {P : MvPolynomial (Vertex 4) K} (hP : ∀ v, P.degreeOf v ≤ 1)
    (y : Vertex 4 → PowerSeries K) (hy0 : ∀ v, PowerSeries.constantCoeff (y v) = 0) :
    let u : Vertex 4 → PowerSeries K := fun v ↦ 1 + PowerSeries.C (t v) * y v
    eval₂ PowerSeries.C y (mobiusVec t P) =
      (∏ v : Vertex 4, u v) * eval₂ PowerSeries.C (fun v ↦ y v * (u v)⁻¹) P := by
  classical
  intro u
  have hu_unit : ∀ v : Vertex 4, IsUnit (u v) := fun v ↦ by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [u, hy0 v]
  have hu_mul_inv : ∀ v : Vertex 4, u v * (u v)⁻¹ = 1 := fun v ↦
    PowerSeries.mul_inv_cancel (u v) (by simp [u, hy0 v])
  conv_rhs => rw [eq_sum_sqExp_of_multiaffine hP]
  simp only [mobiusVec, eval₂_sum, eval₂_mul, eval₂_C, eval₂_prod, eval₂_X, eval₂_add, eval₂_one,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hsplit : ∏ v : Vertex 4, u v = (∏ v ∈ S, u v) * (∏ v ∈ Sᶜ, u v) := by
    rw [← Finset.prod_union disjoint_compl_right, Finset.union_compl]
  rw [hsplit, Finset.prod_mul_distrib]
  have hcancel : (∏ v ∈ S, u v) * (∏ v ∈ S, (u v)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun v _ ↦ hu_mul_inv v
  calc PowerSeries.C (P.coeff (sqExp S)) * (∏ v ∈ S, y v) * (∏ v ∈ Sᶜ, u v)
      = PowerSeries.C (P.coeff (sqExp S)) * (∏ v ∈ S, y v) * (∏ v ∈ Sᶜ, u v) *
          ((∏ v ∈ S, u v) * (∏ v ∈ S, (u v)⁻¹)) := by rw [hcancel, mul_one]
    _ = (∏ v ∈ S, u v) * (∏ v ∈ Sᶜ, u v) *
          (PowerSeries.C (P.coeff (sqExp S)) * ((∏ v ∈ S, y v) * (∏ v ∈ S, (u v)⁻¹))) := by ring

/-- The 6-level Möbius gauge preserves `HasFormalCompletionPair`. -/
theorem hasFormalCompletionPair_mobius6 {K : Type*} [Field K]
    (c : Fin 6 → K) {Plo Pup : MvPolynomial (Vertex 4) K}
    (hlo : ∀ v, Plo.degreeOf v ≤ 1) (hup : ∀ v, Pup.degreeOf v ≤ 1)
    (hfc : HasFormalCompletionPair Plo Pup) :
    HasFormalCompletionPair (mobius6Lo c Plo) (mobius6Up c Pup) := by
  intro a ha
  let a' : InitialData 4 (PowerSeries K) := fun v ↦
    a v * (1 + PowerSeries.C (c (wt5 v.val)) * a v)⁻¹
  have ha' : ∀ v, PowerSeries.constantCoeff (a' v) = 0 := fun v ↦ by
    simp [a', ha v]
  obtain ⟨x, hxi, hxc, hxlo, hxup⟩ := hfc a' ha'
  let y : Vertex 5 → PowerSeries K := fun w ↦
    x w * (1 - PowerSeries.C (c (wt5 w)) * x w)⁻¹
  have hy_const : ∀ w, PowerSeries.constantCoeff (y w) = 0 := fun w ↦ by
    simp [y, hxc w]
  have hy_back : ∀ w : Vertex 5,
      y w * (1 + PowerSeries.C (c (wt5 w)) * y w)⁻¹ = x w := by
    intro w
    set cw := PowerSeries.C (c (wt5 w))
    set d := 1 - cw * x w
    have hd_unit : PowerSeries.constantCoeff d ≠ 0 := by simp [d, hxc w]
    have hdmul : d * d⁻¹ = 1 := PowerSeries.mul_inv_cancel d hd_unit
    have hden : 1 + cw * y w = d⁻¹ := by
      have h1 : d * (1 + cw * y w) = 1 := by
        dsimp only [y]
        calc d * (1 + cw * (x w * d⁻¹))
            = d + cw * x w * (d * d⁻¹) := by ring
          _ = (1 - cw * x w) + cw * x w * 1 := by rw [hdmul]
          _ = 1 := by ring
      linear_combination d⁻¹ * h1 - (1 + cw * y w) * hdmul
    have hden_inv : (1 + cw * y w)⁻¹ = d := by
      rw [hden]
      have h2 : d⁻¹ * (d⁻¹)⁻¹ = 1 := PowerSeries.mul_inv_cancel d⁻¹ (by
        have h := congrArg PowerSeries.constantCoeff hdmul
        rw [map_mul, map_one] at h
        exact right_ne_zero_of_mul_eq_one h)
      linear_combination d * h2 - (d⁻¹)⁻¹ * hdmul
    rw [hden_inv]
    dsimp only [y]
    calc x w * d⁻¹ * d = x w * (d * d⁻¹) := by ring
      _ = x w * 1 := by rw [hdmul]
      _ = x w := mul_one _
  refine ⟨y, ?_, hy_const, ?_, ?_⟩
  · intro v
    dsimp only [y]
    rw [hxi v]
    dsimp only [a']
    set cv := PowerSeries.C (c (wt5 v.val))
    set u := 1 + cv * a v
    have hu_unit : PowerSeries.constantCoeff u ≠ 0 := by simp [u, ha v]
    have humul : u * u⁻¹ = 1 := PowerSeries.mul_inv_cancel u hu_unit
    have hsub : 1 - cv * (a v * u⁻¹) = u⁻¹ := by
      have h1 : u * (1 - cv * (a v * u⁻¹)) = 1 := by
        calc u * (1 - cv * (a v * u⁻¹))
            = u - cv * a v * (u * u⁻¹) := by ring
          _ = (1 + cv * a v) - cv * a v * 1 := by rw [humul]
          _ = 1 := by ring
      linear_combination u⁻¹ * h1 - (1 - cv * (a v * u⁻¹)) * humul
    rw [hsub]
    have hinv_inv : (u⁻¹)⁻¹ = u := by
      have h2 : u⁻¹ * (u⁻¹)⁻¹ = 1 := PowerSeries.mul_inv_cancel u⁻¹ (by
        have h := congrArg PowerSeries.constantCoeff humul
        rw [map_mul, map_one] at h
        exact right_ne_zero_of_mul_eq_one h)
      linear_combination u * h2 - (u⁻¹)⁻¹ * humul
    rw [hinv_inv]
    calc a v * u⁻¹ * u = a v * (u * u⁻¹) := by ring
      _ = a v * 1 := by rw [humul]
      _ = a v := mul_one _
  · intro i
    dsimp only [mobius6Lo, mobiusLevel]
    rw [eval₂_mobiusVec_series _ hlo _ (fun v ↦ hy_const _)]
    have harg : (fun v : Vertex 4 ↦ y (Fin.insertNth i false v) *
        (1 + PowerSeries.C (c (wt4 v).castSucc) * y (Fin.insertNth i false v))⁻¹) =
        fun v ↦ x (Fin.insertNth i false v) := by
      funext v
      rw [← wt5_insertNth_false i v]
      exact hy_back (Fin.insertNth i false v)
    rw [harg, hxlo i, mul_zero]
  · intro i
    dsimp only [mobius6Up, mobiusLevel]
    rw [eval₂_mobiusVec_series _ hup _ (fun v ↦ hy_const _)]
    have harg : (fun v : Vertex 4 ↦ y (Fin.insertNth i true v) *
        (1 + PowerSeries.C (c (wt4 v).succ) * y (Fin.insertNth i true v))⁻¹) =
        fun v ↦ x (Fin.insertNth i true v) := by
      funext v
      rw [← wt5_insertNth_true i v]
      exact hy_back (Fin.insertNth i true v)
    rw [harg, hxup i, mul_zero]

end Mobius6

/-! ## 3. Pair defect operator & exact antipodal splitting at `r = (1, 1, 1, 1)` -/

section PairDefect

variable {R : Type*} [CommRing R]

/-- Pair defect operator at `r = (1, 1, 1, 1)` on `(Flo, Fup)`:
`(Flo(L_i) - Flo(L_0)) + (Fup(U_i) - Fup(U_0))`. -/
def pairDefectPlus (Flo Fup : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (i : Fin 5) : R :=
  (eval (linLowerPlus z i) Flo - eval (linLowerPlus z 0) Flo) +
    (eval (linUpperPlus z i) Fup - eval (linUpperPlus z 0) Fup)

/-- Consecutive-difference pair defect operator at `r = (1, 1, 1, 1)`:
`(Flo(L_j) - Flo(L_{j+1})) + (Fup(U_j) - Fup(U_{j+1}))`. -/
def pairConsecDefect (Flo Fup : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (j : Fin 4) : R :=
  (eval (linLowerPlus z j.castSucc) Flo - eval (linLowerPlus z j.succ) Flo) +
    (eval (linUpperPlus z j.castSucc) Fup - eval (linUpperPlus z j.succ) Fup)

theorem pairConsecDefect_eq_sub (Flo Fup : MvPolynomial (Vertex 4) R)
    (z : InitialData 4 R) (j : Fin 4) :
    pairConsecDefect Flo Fup z j =
      pairDefectPlus Flo Fup z j.castSucc - pairDefectPlus Flo Fup z j.succ := by
  unfold pairConsecDefect pairDefectPlus; ring

theorem pairDefectPlus_zero_iff_consec (Flo Fup : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) :
    (∀ i : Fin 5, pairDefectPlus Flo Fup z i = 0) ↔
      (∀ j : Fin 4, pairConsecDefect Flo Fup z j = 0) := by
  constructor
  · intro h j; rw [pairConsecDefect_eq_sub, h j.castSucc, h j.succ, sub_self]
  · intro h i
    have h0 : pairDefectPlus Flo Fup z 0 = 0 := by simp [pairDefectPlus]
    have hstep (j : Fin 4) : pairDefectPlus Flo Fup z j.succ = pairDefectPlus Flo Fup z j.castSucc := by
      have hj := h j; rw [pairConsecDefect_eq_sub] at hj; linear_combination -hj
    fin_cases i
    · exact h0
    · exact (hstep 0).trans h0
    · exact (hstep 1).trans ((hstep 0).trans h0)
    · exact (hstep 2).trans ((hstep 1).trans ((hstep 0).trans h0))
    · exact (hstep 3).trans ((hstep 2).trans ((hstep 1).trans ((hstep 0).trans h0)))

/-- Antipodal pullback on 4-cube polynomials: `(antiPoly F)(X) = F(X ∘ anti4V)`. -/
noncomputable def antiPoly (F : MvPolynomial (Vertex 4) R) : MvPolynomial (Vertex 4) R :=
  rename anti4V F

theorem antiPoly_invol (F : MvPolynomial (Vertex 4) R) : antiPoly (antiPoly F) = F := by
  unfold antiPoly
  rw [rename_rename]
  have hcomp : anti4V ∘ anti4V = id := by funext v j; simp [anti4V]
  rw [hcomp, rename_id]
  rfl

theorem eval_antiPoly (f : Vertex 4 → R) (F : MvPolynomial (Vertex 4) R) :
    eval f (antiPoly F) = eval (f ∘ anti4V) F := by
  simp [antiPoly, eval_rename]

private theorem mapDomain_anti4V_apply (m : Vertex 4 →₀ ℕ) (v : Vertex 4) :
    (m.mapDomain anti4V) (anti4V v) = m v := by
  classical
  rw [Finsupp.mapDomain_apply, Finsupp.sum]
  by_cases hv : v ∈ m.support
  · rw [Finset.sum_eq_single v]
    · simp
    · intro a _ hav
      have hne : anti4V a ≠ anti4V v := fun h ↦ hav (anti4V_bijective.1 h)
      simp [hne]
    · intro h; exact absurd hv h
  · rw [Finsupp.notMem_support_iff.mp hv]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have hav : a ≠ v := fun h ↦ hv (h ▸ ha)
    have hne : anti4V a ≠ anti4V v := fun h ↦ hav (anti4V_bijective.1 h)
    simp [hne]

theorem degreeOf_antiPoly_le_one {F : MvPolynomial (Vertex 4) R} (hF : ∀ v, F.degreeOf v ≤ 1)
    (v : Vertex 4) : (antiPoly F).degreeOf v ≤ 1 := by
  unfold antiPoly
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hne : (rename anti4V F).coeff m ≠ 0 := mem_support_iff.mp hm
  have hm_eq : m = (m.mapDomain anti4V).mapDomain anti4V := by
    rw [← Finsupp.mapDomain_comp]
    have hcomp : anti4V ∘ anti4V = id := by funext u j; simp [anti4V]
    rw [hcomp, Finsupp.mapDomain_id]
  rw [hm_eq, coeff_rename_mapDomain anti4V anti4V_bijective.1 F] at hne
  have hmem : m.mapDomain anti4V ∈ F.support := mem_support_iff.mpr hne
  have hle := (monomial_le_degreeOf (anti4V v) hmem).trans (hF (anti4V v))
  have hval : (m.mapDomain anti4V) (anti4V v) = m v := mapDomain_anti4V_apply m v
  omega

theorem coeff_antiPoly_sqExp {F : MvPolynomial (Vertex 4) R} (_hF : ∀ v, F.degreeOf v ≤ 1)
    (S : Finset (Vertex 4)) :
    (antiPoly F).coeff (sqExp S) = F.coeff (sqExp (S.image anti4V)) := by
  have hmap : (sqExp (S.image anti4V)).mapDomain anti4V = sqExp S := by
    ext v
    have hv_eq : v = anti4V (anti4V v) := by funext j; simp [anti4V]
    conv_lhs => rw [hv_eq]
    rw [mapDomain_anti4V_apply, sqExp_apply, sqExp_apply]
    have hmem : anti4V v ∈ S.image anti4V ↔ v ∈ S := by
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨u, hu, heq⟩; have := anti4V_bijective.1 heq; rwa [← this]
      · intro hv; exact ⟨v, hv, rfl⟩
    simp [hmem]
  unfold antiPoly
  rw [← hmap, coeff_rename_mapDomain anti4V anti4V_bijective.1 F]

private theorem degreeOf_homogSqPart_le_one' (d : ℕ) (F : MvPolynomial (Vertex 4) R) (v : Vertex 4) :
    (homogSqPart d F).degreeOf v ≤ 1 := by
  unfold homogSqPart
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun S _ ↦ ?_)
  exact (degreeOf_C_mul_le _ _ _).trans (degreeOf_prod_X_le_one S v)

theorem homogSqPart_antiPoly {F : MvPolynomial (Vertex 4) R} (hF : ∀ v, F.degreeOf v ≤ 1)
    (d : ℕ) : homogSqPart d (antiPoly F) = antiPoly (homogSqPart d F) := by
  have h1 := degreeOf_homogSqPart_le_one' d (antiPoly F)
  have h2 : ∀ v, (antiPoly (homogSqPart d F)).degreeOf v ≤ 1 :=
    degreeOf_antiPoly_le_one (degreeOf_homogSqPart_le_one' d F)
  rw [eq_sum_sqExp_of_multiaffine h1, eq_sum_sqExp_of_multiaffine h2]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hc : (homogSqPart d (antiPoly F)).coeff (sqExp S) =
      (antiPoly (homogSqPart d F)).coeff (sqExp S) := by
    rw [coeff_homogSqPart_sqExp, coeff_antiPoly_sqExp (degreeOf_homogSqPart_le_one' d F),
        coeff_homogSqPart_sqExp, coeff_antiPoly_sqExp hF,
        Finset.card_image_of_injective _ anti4V_bijective.1]
  rw [hc]

/-- Symmetric (`+`) single-polynomial defect operator: `D_d^(+)(F) = D_d^pair(F, antiPoly F)`. -/
noncomputable def symDefectPlus (F : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (i : Fin 5) : R :=
  pairDefectPlus F (antiPoly F) z i

/-- Antisymmetric (`-`) single-polynomial defect operator: `D_d^(-)(F) = D_d^pair(F, -antiPoly F)`. -/
noncomputable def antiDefectPlus (F : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (i : Fin 5) : R :=
  pairDefectPlus F (-antiPoly F) z i

/-- Antipodal reflection of an all-plus linear 5-cube solution is again an all-plus linear
5-cube solution. -/
theorem linSolPlus_anti5V (z : InitialData 4 R) :
    (fun w : Vertex 5 ↦ linSolPlus z (anti5V w)) =
      linSolPlus (fun v : InitialVertex 4 ↦ linSolPlus z (anti5V v.val)) := by
  refine linSolPlus_unique (fun _ ↦ rfl) (fun j ↦ ?_) ?_
  · have hbij : ∑ v : Vertex 4, linSolPlus z (anti5V (Fin.insertNth j false v)) =
        ∑ u : Vertex 4, linSolPlus z (Fin.insertNth j true u) := by
      refine Fintype.sum_bijective anti4V anti4V_bijective _ _ fun v ↦ ?_
      congr 1; funext k
      by_cases hk : k = j
      · subst hk; simp [anti5V]
      · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hk; simp [anti5V, anti4V]
    rw [hbij, linSolPlus_face]
  · have hbij : ∑ v : Vertex 4, linSolPlus z (anti5V (Fin.insertNth 0 true v)) =
        ∑ u : Vertex 4, linSolPlus z (Fin.insertNth 0 false u) := by
      refine Fintype.sum_bijective anti4V anti4V_bijective _ _ fun v ↦ ?_
      congr 1; funext k
      by_cases hk : k = 0
      · subst hk; simp [anti5V]
      · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hk; simp [anti5V, anti4V]
    rw [hbij, linSolPlus_face]

/-- Antipodal involution swaps `(Flo, Fup)` with `(antiPoly Fup, antiPoly Flo)` on `pairDefectPlus`. -/
theorem pairDefectPlus_swap (Flo Fup : MvPolynomial (Vertex 4) R)
    (z : InitialData 4 R) (i : Fin 5) :
    pairDefectPlus (antiPoly Fup) (antiPoly Flo) z i =
      pairDefectPlus Flo Fup (fun v : InitialVertex 4 ↦ linSolPlus z (anti5V v.val)) i := by
  have hanti := linSolPlus_anti5V z
  have hL (j : Fin 5) : eval (linLowerPlus z j) (antiPoly Fup) =
      eval (linUpperPlus (fun v : InitialVertex 4 ↦ linSolPlus z (anti5V v.val)) j) Fup := by
    rw [eval_antiPoly]
    refine congrArg (fun f ↦ eval f Fup) (funext fun v ↦ ?_)
    simp only [Function.comp_apply, linLowerPlus, linUpperPlus]
    rw [← congrFun hanti]
    congr 1; funext k
    by_cases hk : k = j
    · subst hk; simp [anti5V]
    · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hk; simp [anti5V, anti4V]
  have hU (j : Fin 5) : eval (linUpperPlus z j) (antiPoly Flo) =
      eval (linLowerPlus (fun v : InitialVertex 4 ↦ linSolPlus z (anti5V v.val)) j) Flo := by
    rw [eval_antiPoly]
    refine congrArg (fun f ↦ eval f Flo) (funext fun v ↦ ?_)
    simp only [Function.comp_apply, linLowerPlus, linUpperPlus]
    rw [← congrFun hanti]
    congr 1; funext k
    by_cases hk : k = j
    · subst hk; simp [anti5V]
    · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hk; simp [anti5V, anti4V]
  unfold pairDefectPlus
  rw [hL i, hL 0, hU i, hU 0]
  ring

theorem pairDefectPlus_add (F₁ F₂ G₁ G₂ : MvPolynomial (Vertex 4) R)
    (z : InitialData 4 R) (i : Fin 5) :
    pairDefectPlus (F₁ + F₂) (G₁ + G₂) z i =
      pairDefectPlus F₁ G₁ z i + pairDefectPlus F₂ G₂ z i := by
  simp only [pairDefectPlus, map_add]; ring

theorem pairDefectPlus_sub (F₁ F₂ G₁ G₂ : MvPolynomial (Vertex 4) R)
    (z : InitialData 4 R) (i : Fin 5) :
    pairDefectPlus (F₁ - F₂) (G₁ - G₂) z i =
      pairDefectPlus F₁ G₁ z i - pairDefectPlus F₂ G₂ z i := by
  simp only [pairDefectPlus, map_sub]; ring

/-- **Exact antipodal splitting of `pairDefectPlus`:** over any field of characteristic zero,
`pairDefectPlus Flo Fup = 0` iff BOTH `symDefectPlus (Flo + antiPoly Fup) = 0` and
`antiDefectPlus (Flo - antiPoly Fup) = 0`! -/
theorem pairDefectPlus_eq_zero_iff_sym_anti {K : Type*} [Field K] [CharZero K]
    (Flo Fup : MvPolynomial (Vertex 4) K) :
    (∀ z i, pairDefectPlus Flo Fup z i = 0) ↔
      (∀ z i, symDefectPlus (Flo + antiPoly Fup) z i = 0) ∧
      (∀ z i, antiDefectPlus (Flo - antiPoly Fup) z i = 0) := by
  constructor
  · intro h
    have hsw : ∀ z i, pairDefectPlus (antiPoly Fup) (antiPoly Flo) z i = 0 := fun z i ↦ by
      rw [pairDefectPlus_swap]; exact h _ i
    refine ⟨fun z i ↦ ?_, fun z i ↦ ?_⟩
    · unfold symDefectPlus
      have ha : antiPoly (Flo + antiPoly Fup) = antiPoly Flo + Fup := by
        rw [antiPoly, map_add]; change antiPoly Flo + antiPoly (antiPoly Fup) = _; rw [antiPoly_invol]
      rw [ha, add_comm (antiPoly Flo) Fup, pairDefectPlus_add, h z i, hsw z i, add_zero]
    · unfold antiDefectPlus
      have ha : -(antiPoly (Flo - antiPoly Fup)) = Fup - antiPoly Flo := by
        have h1 : antiPoly (Flo - antiPoly Fup) = antiPoly Flo - Fup := by
          rw [antiPoly, map_sub]; change antiPoly Flo - antiPoly (antiPoly Fup) = _; rw [antiPoly_invol]
        rw [h1]; ring
      rw [ha, pairDefectPlus_sub, h z i, hsw z i, sub_self]
  · rintro ⟨hs, ha⟩ z i
    have h2 : (2 : K) * pairDefectPlus Flo Fup z i =
        symDefectPlus (Flo + antiPoly Fup) z i + antiDefectPlus (Flo - antiPoly Fup) z i := by
      unfold symDefectPlus antiDefectPlus
      have h1 : antiPoly (Flo + antiPoly Fup) = Fup + antiPoly Flo := by
        rw [antiPoly, map_add]; change antiPoly Flo + antiPoly (antiPoly Fup) = _; rw [antiPoly_invol, add_comm]
      have h2' : -(antiPoly (Flo - antiPoly Fup)) = Fup - antiPoly Flo := by
        have hm : antiPoly (Flo - antiPoly Fup) = antiPoly Flo - Fup := by
          rw [antiPoly, map_sub]; change antiPoly Flo - antiPoly (antiPoly Fup) = _; rw [antiPoly_invol]
        rw [hm]; ring
      rw [h1, h2', pairDefectPlus_add, pairDefectPlus_sub]
      ring
    rw [hs z i, ha z i, add_zero] at h2
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

end PairDefect

end IntegrableSystems.BHCC.GlobalO1DiagCorner
