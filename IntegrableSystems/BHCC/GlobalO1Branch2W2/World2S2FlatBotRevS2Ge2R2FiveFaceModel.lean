/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2R2FiveFace

/-!
# The explicit five-face model and the one-point rank certificate

`World2S2FlatBotRevS2Ge2R2FiveFace` excludes DPV at `r ≥ 2` given `FiveFaceCritAt` at generic
`x`, i.e. (i) a rational model `FiveFaceModel` of the five pole-path faces and (ii) generic `CRIT`
(`GenericFaceCrit`). This file supplies (i) for every `x` with `α(x) ≠ 0`, reduces (ii) to `CRIT`
at a single source point, and packages the result as one open input.

## The model

Write `η = (y (some S))_S`, `t = y none`, `b = layB x`, `α = α(x)`. Then
* `tauUp R b η i v` is a polynomial in `η` (`tauUpP`): `η S` at the low slots and
  `-(offM A_m - B_m offN) / A_m²` at the weight-3 slots, where `A_m`, `B_m` do not depend on `η`;
* the correction at a weight-3 slot of face `i` is `-Dr(η⁽ᵐ⁾) / (α (α t + C_m(η)))` with
  `m = missCoord`, `Dr(η⁽ᵐ⁾) = aeval lowEtaP Dr` and `L_m = α t + C_m(η)` linear (`poleLP`).
With `Den = ∏_m L_m` (`fiveDen`), `P i v = tauUpP · Den - α⁻¹ Dr(η⁽ᵐ⁾) ∏_{m' ≠ m} L_{m'}`
(`fiveP`). The genericity polynomial is `G = Den` itself: off its zero set the parameters are
good (`PolePathGood`) and `v_t = P / Den`. `Den ≠ 0` because `α ≠ 0`.

## One point suffices for `CRIT`

`CRIT` at `y` is injectivity of the evaluated matrix `faceMat` (rows `(i, j, s)`, columns
`(l, v)`, `i, j, l ∈ D`). Injectivity at `y₀` gives a square row selection `e` with nonzero
determinant at `y₀` (`Matrix.exists_submatrix_det_ne_zero`); that minor is the polynomial `E`
of `GenericFaceCrit`.

## Main results

* `S2Z.fiveFaceModel_fiveP`: `α(x) ≠ 0 → FiveFaceModel R x (fiveP R x) (fiveDen R x)`.
* `FiveFace.faceCrit_iff_mulVec`: `CRIT` as triviality of the kernel of `faceMat`.
* `FiveFace.genericFaceCrit_of_det`: a square minor of `faceMat`, nonzero at one point, gives
  `GenericFaceCrit` (the form a CAS certificate takes).
* `FiveFace.genericFaceCrit_of_faceCrit`: `CRIT` at one point gives `GenericFaceCrit`.
* `S2Z.DpvR2FiveFaceRank`: the open input (CRIT of the explicit model at one source point, for
  generic `x`), and `S2Z.false_of_dpvR2FiveFaceRank`.
* `S2Z.DpvR2FiveFaceRankJoint`, `S2Z.dpvR2FiveFaceRank_of_joint`,
  `S2Z.false_of_dpvR2FiveFaceRankJoint`: the same with genericity in `(η, t, x)` jointly, given by
  one nonzero polynomial in all variables.
-/

@[expose] public section

noncomputable section

/-! ### A nonzero maximal minor of an injective matrix -/

namespace Matrix

/-- A matrix over a field with trivial kernel has a square row selection with nonzero
determinant. -/
theorem exists_submatrix_det_ne_zero {K m n : Type*} [Field K] [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n K) (hA : ∀ w, A *ᵥ w = 0 → w = 0) :
    ∃ e : n → m, (A.submatrix e id).det ≠ 0 := by
  classical
  have hinj : Function.Injective A.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun w hw ↦ hA w hw
  have hrank : A.rank = Fintype.card n := by
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fintype_fun_eq_card]
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' K A.row
  let : Fintype κ := Fintype.ofInjective a ha
  have hcard : Fintype.card κ = Fintype.card n := by
    rw [← finrank_span_eq_card hli, hsp, ← Matrix.rank_eq_finrank_span_row, hrank]
  let f : n ≃ κ := Fintype.equivOfCardEq hcard.symm
  refine ⟨a ∘ f, ?_⟩
  have hli' : LinearIndependent K (A.submatrix (a ∘ f) id).row := hli.comp f f.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).1
    (Matrix.linearIndependent_rows_iff_isUnit.1 hli')).ne_zero

end Matrix

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.FiveFace

open MvPolynomial

/-! ### `CRIT` as a matrix kernel; one point suffices -/

section Rank

open Matrix

variable {K : Type*} [Field K] {ι σ ω : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq ω]

/-- The polynomial matrix of the `CRIT` system: row `(i, j, s)`, column `(l, v)` carries
`[l = i] jacQ_{i,v,s} - [l = j] jacQ_{j,v,s}`. -/
def faceMat (P : ω → ι → MvPolynomial σ K) (Q : MvPolynomial σ K) (D : Finset ω) :
    Matrix (D × D × σ) (D × ι) (MvPolynomial σ K) :=
  fun r c ↦ (if c.1 = r.1 then jacQ (P r.1) Q c.2 r.2.2 else 0) -
    (if c.1 = r.2.1 then jacQ (P r.2.1) Q c.2 r.2.2 else 0)

omit [DecidableEq ι] in
private theorem sum_prod_ite_fst {α R : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid R]
    (i : α) (f : α × ι → R) : (∑ c : α × ι, if c.1 = i then f c else 0) = ∑ v, f (i, v) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single i (fun b _ hb ↦ by simp [hb]) (by simp)]
  simp

omit [DecidableEq ι] in
theorem mulVec_faceMat (P : ω → ι → MvPolynomial σ K) (Q : MvPolynomial σ K) (D : Finset ω)
    (y : σ → K) (w : D × ι → K) (r : D × D × σ) :
    ((faceMat P Q D).map (eval y) *ᵥ w) r =
      ∑ v, w (r.1, v) * eval y (jacQ (P r.1) Q v r.2.2) -
        ∑ v, w (r.2.1, v) * eval y (jacQ (P r.2.1) Q v r.2.2) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, faceMat, map_sub, apply_ite (eval y),
    map_zero, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib]
  rw [sum_prod_ite_fst r.1 (fun c ↦ eval y (jacQ (P r.1) Q c.2 r.2.2) * w c),
    sum_prod_ite_fst r.2.1 (fun c ↦ eval y (jacQ (P r.2.1) Q c.2 r.2.2) * w c)]
  simp only [mul_comm]

omit [DecidableEq ι] in
/-- **`CRIT` is the triviality of the kernel of the evaluated `faceMat`.** -/
theorem faceCrit_iff_mulVec (P : ω → ι → MvPolynomial σ K) (Q : MvPolynomial σ K)
    (D : Finset ω) (y : σ → K) :
    FaceCrit P Q D y ↔ ∀ w, (faceMat P Q D).map (eval y) *ᵥ w = 0 → w = 0 := by
  constructor
  · intro hc w hw
    let a : ω → ι → K := fun l v ↦ if h : l ∈ D then w (⟨l, h⟩, v) else 0
    have hsys : ∀ i ∈ D, ∀ j ∈ D, ∀ s : σ,
        ∑ v, a i v * eval y (jacQ (P i) Q v s) = ∑ v, a j v * eval y (jacQ (P j) Q v s) := by
      intro i hi j hj s
      have := congrFun hw (⟨i, hi⟩, ⟨j, hj⟩, s)
      rw [mulVec_faceMat] at this
      simpa [a, hi, hj, sub_eq_zero] using this
    funext c
    obtain ⟨⟨l, hl⟩, v⟩ := c
    have := congrFun (hc a hsys l hl) v
    simpa [a, hl] using this
  · intro hk a hsys i hi
    have hw := hk (fun c ↦ a c.1 c.2) (funext fun r ↦ by
      rw [mulVec_faceMat]
      exact sub_eq_zero.2 (hsys _ r.1.2 _ r.2.1.2 r.2.2))
    funext v
    exact congrFun hw (⟨i, hi⟩, v)

/-- **One-point certificate.** If some square row selection `e` of `faceMat` has determinant
nonzero at one source point `y₀`, then `CRIT` holds generically, with `E` that determinant. -/
theorem genericFaceCrit_of_det [CharZero K] {P : ω → ι → MvPolynomial σ K}
    {Q : MvPolynomial σ K} {D : Finset ω} (e : D × ι → D × D × σ) (y₀ : σ → K)
    (h : eval y₀ ((faceMat P Q D).submatrix e id).det ≠ 0) : GenericFaceCrit P Q D := by
  refine ⟨((faceMat P Q D).submatrix e id).det, fun h0 ↦ h (by rw [h0, map_zero]), fun y hy ↦ ?_⟩
  rw [faceCrit_iff_mulVec]
  intro w hw
  rw [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map] at hy
  refine Matrix.eq_zero_of_mulVec_eq_zero hy (funext fun r ↦ ?_)
  exact congrFun hw (e r)

/-- **`CRIT` at one point gives generic `CRIT`.** -/
theorem genericFaceCrit_of_faceCrit [Fintype σ] [CharZero K] {P : ω → ι → MvPolynomial σ K}
    {Q : MvPolynomial σ K} {D : Finset ω} {y₀ : σ → K} (h : FaceCrit P Q D y₀) :
    GenericFaceCrit P Q D := by
  rw [faceCrit_iff_mulVec] at h
  obtain ⟨e, he⟩ := Matrix.exists_submatrix_det_ne_zero _ h
  refine genericFaceCrit_of_det e y₀ ?_
  rwa [RingHom.map_det, RingHom.mapMatrix_apply, ← Matrix.submatrix_map]

end Rank

end IntegrableSystems.BHCC.GlobalO1Branch2W2.FiveFace

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
open IntegrableSystems.BHCC.GlobalO1Branch2W2.FiveFace

variable {K : Type*} [Field K]

/-! ### The explicit model -/

/-- The source polynomial of `lowEta η m v`. -/
def lowEtaP (m : Fin 5) (v : Vertex 4) : MvPolynomial PoleSrc K :=
  if v = top4V then 0 else X (some (Fin.insertNth m false v))

theorem eval_lowEtaP (y : PoleSrc → K) (m : Fin 5) (v : Vertex 4) :
    eval y (lowEtaP m v) = lowEta (fun S ↦ y (some S)) m v := by
  unfold lowEtaP lowEta
  split_ifs <;> simp

/-- The source polynomial of `offN R b η m`. -/
def offNP (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (m : Fin 5) :
    MvPolynomial PoleSrc K :=
  ∑ v, C (eval (lower4 b m) (pderiv v (pderiv top4V R))) * lowEtaP m v

/-- The source polynomial of `offM R b η m`. -/
def offMP (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (m : Fin 5) :
    MvPolynomial PoleSrc K :=
  ∑ v, C (eval (lower4 b m) (pderiv v (killVarBT top4V R))) * lowEtaP m v

theorem eval_offNP (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (y : PoleSrc → K)
    (m : Fin 5) : eval y (offNP R b m) = offN R b (fun S ↦ y (some S)) m := by
  simp [offNP, offN, eval_lowEtaP]

theorem eval_offMP (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (y : PoleSrc → K)
    (m : Fin 5) : eval y (offMP R b m) = offM R b (fun S ↦ y (some S)) m := by
  simp [offMP, offM, eval_lowEtaP]

/-- The source polynomial of `tauUp R b η i v` (polynomial in `η`: the denominators `A_m²` do
not depend on `η`). -/
def tauUpP (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (i : Fin 5) (v : Vertex 4) :
    MvPolynomial PoleSrc K :=
  if Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 then
    X (some (Fin.insertNth i true v))
  else if Cube.weight (Fin.insertNth i true v : Vertex 5) = 4 then
    C ((eval (lower4 b (missCoord (Fin.insertNth i true v))) (pderiv top4V R) ^ 2)⁻¹) *
      -(offMP R b (missCoord (Fin.insertNth i true v)) *
          C (eval (lower4 b (missCoord (Fin.insertNth i true v))) (pderiv top4V R)) -
        C (eval (lower4 b (missCoord (Fin.insertNth i true v))) (killVarBT top4V R)) *
          offNP R b (missCoord (Fin.insertNth i true v)))
  else 0

theorem eval_tauUpP (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (y : PoleSrc → K)
    (i : Fin 5) (v : Vertex 4) :
    eval y (tauUpP R b i v) = tauUp R b (fun S ↦ y (some S)) i v := by
  unfold tauUpP tauUp
  split_ifs
  · simp
  · simp only [map_mul, map_neg, map_sub, eval_C, eval_offMP, eval_offNP]
    rw [div_eq_inv_mul]
  · simp

/-- The source polynomial of `poleCForm R x_pole m η`. -/
def poleCP (R : MvPolynomial (Vertex 4) K) (x_pole : Fin 4 → K) (m : Fin 5) :
    MvPolynomial PoleSrc K :=
  ∑ v ∈ Finset.univ.erase bot4V, C (eval (poleZ x_pole) (pderiv v (pderiv top4V R))) * lowEtaP m v

theorem eval_poleCP (R : MvPolynomial (Vertex 4) K) (x_pole : Fin 4 → K) (y : PoleSrc → K)
    (m : Fin 5) : eval y (poleCP R x_pole m) = poleCForm R x_pole m (fun S ↦ y (some S)) := by
  simp [poleCP, poleCForm, eval_lowEtaP]

/-- The pole factor `L_m = α t + C_m(η)` of face `m`. -/
def poleLP (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (m : Fin 5) : MvPolynomial PoleSrc K :=
  C (eval (midTriple x) (allDegAlpha R)) * X none + poleCP R (xShift0 R x 0) m

theorem eval_poleLP (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (y : PoleSrc → K)
    (m : Fin 5) : eval y (poleLP R x m) = eval (midTriple x) (allDegAlpha R) * y none +
      poleCForm R (xShift0 R x 0) m (fun S ↦ y (some S)) := by
  simp [poleLP, eval_poleCP]

/-- The common denominator `∏_m L_m` of the five-face model. -/
def fiveDen (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : MvPolynomial PoleSrc K :=
  ∏ m, poleLP R x m

/-- The source polynomial of `Dr(lowEta η m)`. -/
def drP (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (m : Fin 5) : MvPolynomial PoleSrc K :=
  aeval (lowEtaP m) (homogPartBT 2 (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)))

theorem eval_drP (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (y : PoleSrc → K) (m : Fin 5) :
    eval y (drP R x m) = eval (lowEta (fun S ↦ y (some S)) m)
      (homogPartBT 2 (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))) := by
  rw [drP, GlobalO1LevelIdeal.eval_aeval_eq]
  exact congrArg (fun z ↦ MvPolynomial.eval z _) (funext fun v ↦ eval_lowEtaP y m v)

/-- **The five-face numerators.** `P i v = tauUpP · Den - α⁻¹ Dr(η⁽ᵐ⁾) ∏_{m' ≠ m} L_{m'}` at a
weight-3 slot (`m = missCoord`), `tauUpP · Den` elsewhere. -/
def fiveP (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (i : Fin 5) (v : NonTop4) :
    MvPolynomial PoleSrc K :=
  tauUpP R (layB (x 0) (x 1) (x 2) (x 3)) i v.1 * fiveDen R x +
    if Cube.weight v.1 = 3 then
      C (-(eval (midTriple x) (allDegAlpha R))⁻¹) * drP R x (missCoord (Fin.insertNth i true v.1)) *
        ∏ m' ∈ Finset.univ.erase (missCoord (Fin.insertNth i true v.1)), poleLP R x m'
    else 0

theorem poleLP_ne_zero {R : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha R) ≠ 0) (m : Fin 5) : poleLP R x m ≠ 0 := by
  intro h0
  have h1 := congrArg (MvPolynomial.eval (fun o : PoleSrc ↦ o.elim (1 : K) fun _ ↦ 0)) h0
  rw [eval_poleLP, map_zero] at h1
  have hC : poleCForm R (xShift0 R x 0) m (fun _ ↦ (0 : K)) = 0 := by
    simp [poleCForm, lowEta]
  simp only [Option.elim, mul_one] at h1
  rw [hC, add_zero] at h1
  exact hα h1

theorem fiveDen_ne_zero {R : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha R) ≠ 0) : fiveDen R x ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun m _ ↦ poleLP_ne_zero hα m

/-- **The explicit five-face model.** For every `R` and every `x` with `α(x) ≠ 0`,
`fiveP R x / fiveDen R x` is a rational model of the five pole-path faces, with genericity
polynomial `G = fiveDen R x`. -/
theorem fiveFaceModel_fiveP (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (hα : eval (midTriple x) (allDegAlpha R) ≠ 0) :
    FiveFaceModel R x (fiveP R x) (fiveDen R x) := by
  classical
  refine ⟨fiveDen R x, fiveDen_ne_zero hα, fun y hy ↦ ?_⟩
  have hL : ∀ m, eval y (poleLP R x m) ≠ 0 := by
    intro m hm
    apply hy
    rw [fiveDen, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ m) hm
  refine ⟨fun m ↦ by rw [← eval_poleLP]; exact hL m, hy, fun i v ↦ ?_⟩
  have hprod : ∏ m', eval y (poleLP R x m') =
      eval y (poleLP R x (missCoord (Fin.insertNth i true v.1 : Vertex 5))) *
        ∏ m' ∈ Finset.univ.erase (missCoord (Fin.insertNth i true v.1 : Vertex 5)),
          eval y (poleLP R x m') :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ _)).symm
  have hLm := hL (missCoord (Fin.insertNth i true v.1 : Vertex 5))
  rw [eval_poleLP] at hLm
  rw [eq_div_iff hy]
  unfold polePathVt fiveP
  rw [← eval_tauUpP, fiveDen]
  split_ifs with hw
  · simp only [map_add, map_mul, map_neg, eval_C, map_prod, eval_drP]
    rw [hprod, eval_poleLP]
    field_simp
  · simp

/-! ### The open input: `CRIT` of the explicit model at one source point -/

/-- **Open input: the five-face rank condition at one point.** For a `DoublePoleVanishData`
polynomial `Q` (`R := complementPoly Q`), there is a nonzero polynomial `F` in `x` such that
at every `x` off its zero set some nonempty family `D` of faces of the explicit model
(`fiveP R x`, `fiveDen R x`) satisfies `CRIT` at **one** source point `y₀ = (η, t)`, i.e. the
evaluated face-Jacobian system `faceMat` has trivial kernel there.

This is exactly what a CAS rank certificate at one rational point `(x, y₀)` gives for one `x`;
the passage to generic `x` is `DpvR2FiveFaceRankJoint` (one nonzero polynomial in `(η, t, x)`).
It is **not** proved here. -/
def DpvR2FiveFaceRank [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (_h : DoublePoleVanishData Q) : Prop :=
  ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
    ∃ D : Finset (Fin 5), D.Nonempty ∧ ∃ y₀ : PoleSrc → K,
      FaceCrit (fiveP (complementPoly Q) x) (fiveDen (complementPoly Q) x) D y₀

/-- **`DpvR2FiveFaceRank` gives the five-face criterion at generic `x`.** -/
theorem fiveFaceCrit_of_dpvR2FiveFaceRank [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hr2 : 2 ≤ globalMinOrderBT (dpvCandR h)) (hrank : DpvR2FiveFaceRank h) :
    ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      FiveFaceCritAt (complementPoly Q) x := by
  obtain ⟨F₁, hF₁, hF₁x⟩ := hrank
  obtain ⟨-, -, -, -, -, -, F₂, hF₂, hF₂x⟩ := dpv_polePath_hyps_generic h hr2
  refine ⟨F₁ * F₂, mul_ne_zero hF₁ hF₂, fun x hx ↦ ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨D, hD, y₀, hy₀⟩ := hF₁x x hx.1
  exact ⟨_, _, D, hD, fiveFaceModel_fiveP _ x (hF₂x x hx.2).1, genericFaceCrit_of_faceCrit hy₀⟩

/-- **DPV at `r ≥ 2` modulo the one-point five-face rank condition.** -/
theorem false_of_dpvR2FiveFaceRank [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hr2 : 2 ≤ globalMinOrderBT (dpvCandR h)) (hrank : DpvR2FiveFaceRank h) : False :=
  false_of_fiveFaceCrit h hr2 (fiveFaceCrit_of_dpvR2FiveFaceRank h hr2 hrank)

/-! ### Joint genericity in `(η, t, x)` -/

theorem eval_map_sumAlgEquiv {σ τ : Type*} (E : MvPolynomial (σ ⊕ τ) K) (x : τ → K)
    (y : σ → K) :
    eval y (map (eval x) (sumAlgEquiv K σ τ E)) = eval (Sum.elim y x) E := by
  induction E using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, hp]
    congr 1
    cases v <;> simp

/-- A nonzero polynomial in `(σ ⊕ τ)` over an infinite field: off the zero set of a nonzero
polynomial `F` in the `τ`-variables, its `τ`-slice is a nonzero polynomial, so it is nonzero at
some point of the `σ`-variables. -/
theorem exists_eval_ne_zero_slice [Infinite K] {σ τ : Type*} {E : MvPolynomial (σ ⊕ τ) K}
    (hE : E ≠ 0) : ∃ F : MvPolynomial τ K, F ≠ 0 ∧ ∀ x : τ → K, eval x F ≠ 0 →
      ∃ y : σ → K, eval (Sum.elim y x) E ≠ 0 := by
  classical
  set E' := sumAlgEquiv K σ τ E
  have hE' : E' ≠ 0 := fun h0 ↦ hE ((sumAlgEquiv K σ τ).injective (h0.trans (map_zero _).symm))
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hE'
  refine ⟨E'.coeff d, hd, fun x hx ↦ ?_⟩
  have hmap : map (eval x) E' ≠ 0 := by
    intro h0
    apply hx
    rw [← coeff_map, h0]; rfl
  by_contra hcon
  push Not at hcon
  apply hmap
  exact MvPolynomial.funext fun y ↦ by rw [eval_map_sumAlgEquiv, hcon y, map_zero]

/-- **Open input, joint form.** One nonzero polynomial `E` in the source variables and `x`
jointly, off whose zero set `CRIT` of the explicit model holds for the family `D`. A CAS rank
certificate at one rational point `(y₀, x₀)` with a symbolic minor gives such an `E`. -/
def DpvR2FiveFaceRankJoint [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (_h : DoublePoleVanishData Q) : Prop :=
  ∃ (D : Finset (Fin 5)) (E : MvPolynomial (PoleSrc ⊕ Fin 4) K), D.Nonempty ∧ E ≠ 0 ∧
    ∀ (y : PoleSrc → K) (x : Fin 4 → K), eval (Sum.elim y x) E ≠ 0 →
      FaceCrit (fiveP (complementPoly Q) x) (fiveDen (complementPoly Q) x) D y

theorem dpvR2FiveFaceRank_of_joint [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    {h : DoublePoleVanishData Q} (hj : DpvR2FiveFaceRankJoint h) : DpvR2FiveFaceRank h := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  obtain ⟨D, E, hD, hE, hEc⟩ := hj
  obtain ⟨F, hF, hFx⟩ := exists_eval_ne_zero_slice hE
  refine ⟨F, hF, fun x hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := hFx x hx
  exact ⟨D, hD, y, hEc y x hy⟩

/-- **DPV at `r ≥ 2` modulo the joint five-face rank condition.** -/
theorem false_of_dpvR2FiveFaceRankJoint [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hr2 : 2 ≤ globalMinOrderBT (dpvCandR h)) (hj : DpvR2FiveFaceRankJoint h) : False :=
  false_of_dpvR2FiveFaceRank h hr2 (dpvR2FiveFaceRank_of_joint hj)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
