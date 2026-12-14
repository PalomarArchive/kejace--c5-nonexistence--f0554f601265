module

public import IntegrableSystems.BHCC.GlobalO1LevelProp.FourFaceBlowup
public import IntegrableSystems.BHCC.GlobalO1LevelProp.Fw1CrossKill

/-!
# 4-Face Blowup Helpers at `k_up = 2` (`FourFaceK2Blowup.lean`)

Zero `sorry`, zero `native_decide`, zero custom axioms!

Modular definitions and polynomial nonvanishing lemmas for the `k_up = 2` 4-face engine,
specialized to `topA P x₀ x₁ x₂ = (X 1 - X 2) * HA`, `topB P x₀ x₁ x₂ = (X 1 - X 2) * HB`,
with `HA(c, c) ≢ 0`.
Also proves the `revPoly` symmetry swapping trailing orders `k₁ ↔ k₂` between `W₁` and `W₂`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelProp

open Cube MvPolynomial
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1LevelProp.PinComb

section FourFaceK2

variable {K : Type*} [Field K]

private lemma degreeOf_pderiv_le' {σ : Type*} [DecidableEq σ] (Q : MvPolynomial σ K) (v w : σ) :
    (pderiv v Q).degreeOf w ≤ Q.degreeOf w := by
  rw [degreeOf_eq_sup]; refine Finset.sup_le fun d hd ↦ ?_
  have hm : d + Finsupp.single v 1 ∈ Q.support := by
    rw [mem_support_iff] at hd ⊢; rw [coeff_pderiv] at hd; exact left_ne_zero_of_mul hd
  have hle := monomial_le_degreeOf w hm
  simp only [Finsupp.add_apply] at hle; omega

private lemma pderiv_eq_zero_of_degreeOf_zero' {σ : Type*} [DecidableEq σ] {Q : MvPolynomial σ K}
    {i : σ} (h0 : Q.degreeOf i = 0) : pderiv i Q = 0 := by
  ext d; rw [coeff_pderiv, MvPolynomial.coeff_zero]
  by_cases hmem : d + Finsupp.single i 1 ∈ Q.support
  · exfalso; have hle := (monomial_le_degreeOf i hmem).trans h0.le
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
  · simp [MvPolynomial.notMem_support_iff.mp hmem]

private lemma evalMv_num_eval0_of_den1 {σ : Type*} [Fintype σ] [DecidableEq σ]
    (f : σ → SmoothRat K) (Q : MvPolynomial σ K) (hd : (SmoothRat.evalMv f Q).den = 1) :
    (SmoothRat.evalMv f Q).num.eval 0 = eval (fun i ↦ (f i).val0) Q := by
  have h := SmoothRat.evalMv_val0 f Q
  unfold SmoothRat.val0 at h; rw [hd, Polynomial.eval_one, div_one] at h; exact h

private lemma eval_pderiv_topA' {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x₀ x₁ x₂ : K) (y : Fin 4 → K) (m : Fin 4) :
    eval y (pderiv m (topA P x₀ x₁ x₂)) =
      eval (topProfile x₀ x₁ x₂ y 0) (pderiv (lagW3 m) (pderiv top4V P)) := by
  have hMA1 := isMultiAffine_topA hMA x₀ x₁ x₂ m
  have hMA2 := isMultiAffine_pderiv_top4V hMA (lagW3 m)
  have h1 := eval_update_of_degreeOf_le_one hMA1 y 1
  have h2 := eval_update_of_degreeOf_le_one hMA2 (topProfile x₀ x₁ x₂ y 0) 1
  have htp (c : K) : topProfile x₀ x₁ x₂ (Function.update y m c) 0 =
      Function.update (topProfile x₀ x₁ x₂ y 0) (lagW3 m) c := by
    funext v; by_cases hv : v = lagW3 m
    · subst hv; simp [topProfile, weight_lagW3_eq m, lagW3Idx_lagW3]
    · rw [Function.update_of_ne hv]; unfold topProfile; split_ifs with h0' h1' h2' h3'
      · rfl
      · rfl
      · rfl
      · have hne : lagW3Idx v ≠ m := fun hm ↦ hv (by rw [← lagW3_lagW3Idx h3', hm])
        simp [hne]
      · rfl
  rw [eval_topA, eval_topA, htp 1, htp 0] at h1; linear_combination h2 - h1

/-- Active 4-cube slot for the 4 lower faces `r : Fin 4` mapped via `(2 : Fin 5).succAbove r`:
faces `0, 1` (`r < 2`) have active slot `1`, faces `3, 4` (`r ≥ 2`) have active slot `2`. -/
def activeSlotK2 (r : Fin 4) : Fin 4 := if r.1 < 2 then 1 else 2

/-- Index `0..3` of a weight-2 5-cube vertex with bit `2 = true`. -/
def e2Idx5 (w : Cube.InitialVertex 4) : Fin 4 :=
  lagW1Idx (Fin.removeNth (α := fun _ ↦ Bool) 2 w.1)

/-- Index `0..3` of a weight-3 5-cube vertex with bit `2 = false`. -/
def u2Idx5 (w : Cube.InitialVertex 4) : Fin 4 :=
  lagW3Idx (Fin.removeNth (α := fun _ ↦ Bool) 2 w.1)

/-- Index `0..2` among the 3 weight-2 4-cube vertices with `v s = true`. -/
def w2ActIdx (s : Fin 4) (v : Vertex 4) : Fin 3 :=
  let j := lagW1Idx (Function.update v s false)
  if h : j.1 < s.1 then ⟨j.1, by omega⟩ else ⟨j.1 - 1, by omega⟩

/-- Index `0..2` among the 3 weight-2 4-cube vertices with `v s = false`. -/
def w2OthIdx (s : Fin 4) (v : Vertex 4) : Fin 3 :=
  let m := lagW3Idx (Function.update v s true)
  if h : m.1 < s.1 then ⟨m.1, by omega⟩ else ⟨m.1 - 1, by omega⟩

/-- Index `0..2` among the 3 weight-3 4-cube vertices `≠ lagW3 s`. -/
def w3OthIdx (s : Fin 4) (v : Vertex 4) : Fin 3 :=
  let m := lagW3Idx v
  if h : m.1 < s.1 then ⟨m.1, by omega⟩ else ⟨m.1 - 1, by omega⟩

/-- Inverse of `w2ActIdx s`: the `idx`-th weight-2 vertex of the 4-cube with bit `s = true`. -/
def w2ActVert (s : Fin 4) (idx : Fin 3) : Vertex 4 :=
  Function.update (lagW1 (s.succAbove idx)) s true

/-- Inverse of `w2OthIdx s`: the `idx`-th weight-2 vertex of the 4-cube with bit `s = false`. -/
def w2OthVert (s : Fin 4) (idx : Fin 3) : Vertex 4 :=
  Function.update (lagW3 (s.succAbove idx)) s false

/-- Inverse of `w3OthIdx s`: `lagW3 (s.succAbove idx)`. -/
def w3OthVert (s : Fin 4) (idx : Fin 3) : Vertex 4 :=
  lagW3 (s.succAbove idx)

private lemma lagW1_lagW1Idx_k2 (v : Vertex 4) (h1 : Cube.weight v = 1) :
    lagW1 (lagW1Idx v) = v := by revert v h1; decide

private lemma w2ActVert_w2ActIdx_k2 (s : Fin 4) (v : Vertex 4) (h2 : Cube.weight v = 2) (hvs : v s = true) :
    w2ActVert s (w2ActIdx s v) = v := by revert s v h2 hvs; decide

private lemma w2OthVert_w2OthIdx_k2 (s : Fin 4) (v : Vertex 4) (h2 : Cube.weight v = 2) (hvs : ¬ v s = true) :
    w2OthVert s (w2OthIdx s v) = v := by revert s v h2 hvs; decide

private lemma w3OthVert_w3OthIdx_k2 (s : Fin 4) (v : Vertex 4) (h3 : Cube.weight v = 3) (hm : lagW3Idx v ≠ s) :
    w3OthVert s (w3OthIdx s v) = v := by revert s v h3 hm; decide

/-- Standard 16-variable base curve `aLK2 isStage2 s` (`ε = 0` values) on the 4-cube for active slot `s`:
- `0, 1, 2`: `x₀, x₁, x₂`
- `3..6`: `dv` (`ε`-slopes of weight-1 vertices, `0` in Stage 1)
- `7..9`: `eA` (the 3 weight-2 vertices with `v s = true`: free at `ε = 0` in Stage 2, `ε`-slope in Stage 1)
- `10..12`: `deO` (the 3 weight-2 vertices with `v s = false`: `ε`-slope)
- `13..15`: `wO` (the 3 weight-3 vertices `≠ lagW3 s`). -/
noncomputable def aLK2 (isStage2 : Bool) (s : Fin 4) : Vertex 4 → MvPolynomial (Fin 16) K := fun v ↦
  if Cube.weight v = 0 then X 0
  else if Cube.weight v = 1 then X 1
  else if Cube.weight v = 2 then
    if v s then (if isStage2 then X ⟨7 + (w2ActIdx s v).1, by omega⟩ else X 2)
    else X 2
  else if Cube.weight v = 3 then
    if lagW3Idx v = s then 0 else X ⟨13 + (w3OthIdx s v).1, by omega⟩
  else 0

/-- `ε`-slope part `bLK2 isStage2 s` on the 4-cube for active slot `s`. -/
noncomputable def bLK2 (isStage2 : Bool) (s : Fin 4) : Vertex 4 → MvPolynomial (Fin 16) K := fun v ↦
  if Cube.weight v = 0 then 0
  else if Cube.weight v = 1 then
    if isStage2 then X ⟨3 + (lagW1Idx v).1, by omega⟩ else 0
  else if Cube.weight v = 2 then
    if v s then (if isStage2 then 0 else X ⟨7 + (w2ActIdx s v).1, by omega⟩)
    else X ⟨10 + (w2OthIdx s v).1, by omega⟩
  else 0

/-- `Fin 16` involution induced by `Fin.rev` on the 4-cube swapping active slot `1 ↔ 2`. -/
def revPerm16 : Fin 16 ≃ Fin 16 :=
  { toFun := fun i ↦
      if i.1 < 3 then i
      else if h1 : i.1 < 7 then ⟨3 + (Fin.rev ⟨i.1 - 3, by omega⟩ : Fin 4).1, by omega⟩
      else if h2 : i.1 < 10 then
        ⟨7 + (w2ActIdx 2 (w2ActVert 1 ⟨i.1 - 7, by omega⟩ ∘ Fin.rev)).1, by omega⟩
      else if h3 : i.1 < 13 then
        ⟨10 + (w2OthIdx 2 (w2OthVert 1 ⟨i.1 - 10, by omega⟩ ∘ Fin.rev)).1, by omega⟩
      else
        ⟨13 + (w3OthIdx 2 (w3OthVert 1 ⟨i.1 - 13, by omega⟩ ∘ Fin.rev)).1, by omega⟩
    invFun := fun i ↦
      if i.1 < 3 then i
      else if h1 : i.1 < 7 then ⟨3 + (Fin.rev ⟨i.1 - 3, by omega⟩ : Fin 4).1, by omega⟩
      else if h2 : i.1 < 10 then
        ⟨7 + (w2ActIdx 1 (w2ActVert 2 ⟨i.1 - 7, by omega⟩ ∘ Fin.rev)).1, by omega⟩
      else if h3 : i.1 < 13 then
        ⟨10 + (w2OthIdx 1 (w2OthVert 2 ⟨i.1 - 10, by omega⟩ ∘ Fin.rev)).1, by omega⟩
      else
        ⟨13 + (w3OthIdx 1 (w3OthVert 2 ⟨i.1 - 13, by omega⟩ ∘ Fin.rev)).1, by omega⟩
    left_inv := by decide
    right_inv := by decide }

lemma aLK2_rev (isStage2 : Bool) (v : Vertex 4) :
    rename revPerm16 (aLK2 (K := K) isStage2 1 v) = aLK2 (K := K) isStage2 2 (v ∘ Fin.rev) := by
  have hwt : Cube.weight (v ∘ Fin.rev) = Cube.weight v := by revert v; decide
  have hb : (v ∘ Fin.rev) 2 = v 1 := by revert v; decide
  have hr0 : revPerm16 0 = 0 := by decide
  have hr1 : revPerm16 1 = 1 := by decide
  have hr2 : revPerm16 2 = 2 := by decide
  unfold aLK2
  by_cases h0 : Cube.weight v = 0
  · simp [h0, hwt, hr0]
  · by_cases h1 : Cube.weight v = 1
    · simp [h0, h1, hwt, hr1]
    · by_cases h2 : Cube.weight v = 2
      · by_cases hv1 : v 1 = true
        · have hv2 : (v ∘ Fin.rev) 2 = true := by rw [hb, hv1]
          have hidx : revPerm16 ⟨7 + (w2ActIdx 1 v).1, by omega⟩ = ⟨7 + (w2ActIdx 2 (v ∘ Fin.rev)).1, by omega⟩ := by
            clear * - h2 hv1; revert v h2 hv1; decide
          cases isStage2 <;> simp [h0, h1, h2, hwt, hv1, hv2, hidx, hr2]
        · have hv2 : ¬ (v ∘ Fin.rev) 2 = true := by rw [hb]; exact hv1
          simp [h0, h1, h2, hwt, hv1, hv2, hr2]
      · by_cases h3 : Cube.weight v = 3
        · have hl3 : lagW3Idx (v ∘ Fin.rev) = 2 ↔ lagW3Idx v = 1 := by clear * - h3; revert v h3; decide
          by_cases hm : lagW3Idx v = 1
          · have hm2 : lagW3Idx (v ∘ Fin.rev) = 2 := hl3.mpr hm
            simp [h0, h1, h2, h3, hwt, hm, hm2]
          · have hm2 : lagW3Idx (v ∘ Fin.rev) ≠ 2 := fun hc ↦ hm (hl3.mp hc)
            have hidx : revPerm16 ⟨13 + (w3OthIdx 1 v).1, by omega⟩ = ⟨13 + (w3OthIdx 2 (v ∘ Fin.rev)).1, by omega⟩ := by
              clear * - h3 hm; revert v h3 hm; decide
            simp [h0, h1, h2, h3, hwt, hm, hm2, hidx]
        · simp [h0, h1, h2, h3, hwt]

lemma bLK2_rev (isStage2 : Bool) (v : Vertex 4) :
    rename revPerm16 (bLK2 (K := K) isStage2 1 v) = bLK2 (K := K) isStage2 2 (v ∘ Fin.rev) := by
  have hwt : Cube.weight (v ∘ Fin.rev) = Cube.weight v := by revert v; decide
  have hb : (v ∘ Fin.rev) 2 = v 1 := by revert v; decide
  unfold bLK2
  by_cases h0 : Cube.weight v = 0
  · simp [h0, hwt]
  · by_cases h1 : Cube.weight v = 1
    · have hidx : revPerm16 ⟨3 + (lagW1Idx v).1, by omega⟩ = ⟨3 + (lagW1Idx (v ∘ Fin.rev)).1, by omega⟩ := by
        clear * - h1; revert v h1; decide
      cases isStage2 <;> simp [h0, h1, hwt, hidx]
    · by_cases h2 : Cube.weight v = 2
      · by_cases hv1 : v 1 = true
        · have hv2 : (v ∘ Fin.rev) 2 = true := by rw [hb, hv1]
          have hidx : revPerm16 ⟨7 + (w2ActIdx 1 v).1, by omega⟩ = ⟨7 + (w2ActIdx 2 (v ∘ Fin.rev)).1, by omega⟩ := by
            clear * - h2 hv1; revert v h2 hv1; decide
          cases isStage2 <;> simp [h0, h1, h2, hwt, hv1, hv2, hidx]
        · have hv2 : ¬ (v ∘ Fin.rev) 2 = true := by rw [hb]; exact hv1
          have hidx : revPerm16 ⟨10 + (w2OthIdx 1 v).1, by omega⟩ = ⟨10 + (w2OthIdx 2 (v ∘ Fin.rev)).1, by omega⟩ := by
            clear * - h2 hv1; revert v h2 hv1; decide
          simp [h0, h1, h2, hwt, hv1, hv2, hidx]
      · simp [h0, h1, h2, hwt]

private lemma degreeOf_solveWronskian_top4V_k2 {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (w : Vertex 4) : (solveWronskian P w).degreeOf top4V = 0 := by
  have hA0 : (pderiv top4V P).degreeOf top4V = 0 := degreeOf_pderiv_self_zero (hMA top4V)
  have hB0 : (topFreeB P).degreeOf top4V = 0 := by
    unfold topFreeB
    let sub0 : Vertex 4 → MvPolynomial (Vertex 4) K := Function.update X top4V (C 0)
    have hstep : ∀ S : MvPolynomial (Vertex 4) K, (aeval sub0 S).degreeOf top4V = 0 := by
      intro S; induction S using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq =>
        rw [map_add]; have := degreeOf_add_le top4V (aeval sub0 p) (aeval sub0 q); omega
      | mul_X p v hp =>
        rw [map_mul, aeval_X]
        by_cases hv : v = top4V
        · subst hv; simp [sub0]
        · rw [show sub0 v = X v by simp [sub0, hv]]
          have := degreeOf_mul_le top4V (aeval sub0 p) (X v)
          rw [degreeOf_X, if_neg (Ne.symm hv)] at this; omega
    exact hstep P
  have hdA0 : (pderiv w (pderiv top4V P)).degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le' _ w top4V).trans (le_of_eq hA0))
  have hdB0 : (pderiv w (topFreeB P)).degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le' _ w top4V).trans (le_of_eq hB0))
  unfold solveWronskian
  exact Nat.eq_zero_of_le_zero ((degreeOf_sub_le _ _ _).trans (max_le
    ((degreeOf_mul_le _ _ _).trans (by rw [hB0, hdA0]))
    ((degreeOf_mul_le _ _ _).trans (by rw [hdB0, hA0]))))

/-- `evalLinPoly` on `revPoly P` at slot `1` is the exact `revPerm16.symm`-rename of `evalLinPoly` on `P` at slot `2`! -/
lemma evalLinPoly_revPoly_slot1_eq_slot2 {P : MvPolynomial (Vertex 4) K}
    (isStage2 : Bool) (n : ℕ) :
    (evalLinPoly (aLK2 (K := K) isStage2 1) (bLK2 (K := K) isStage2 1) (solveWronskian (revPoly P) (lagW3 1))).coeff n =
      rename revPerm16.symm
        ((evalLinPoly (aLK2 (K := K) isStage2 2) (bLK2 (K := K) isStage2 2) (solveWronskian P (lagW3 2))).coeff n) := by
  have hrev_inj : Function.Injective revVertex4 := Function.LeftInverse.injective revVertex4_revVertex4
  have hrev_W : solveWronskian (revPoly P) (lagW3 1) = rename revVertex4 (solveWronskian P (lagW3 2)) := by
    have htop : revVertex4 top4V = top4V := revVertex4_top4V
    have h12 : revVertex4 (lagW3 2) = lagW3 1 := by decide
    have hpd_rev (Q : MvPolynomial (Vertex 4) K) (v₀ : Vertex 4) :
        pderiv (revVertex4 v₀) (rename revVertex4 Q) = rename revVertex4 (pderiv v₀ Q) := by
      have h1 : rename revVertex4 (pderiv v₀ Q) =
          pderiv (revVertex4 v₀) (rename revVertex4 Q) := by
        induction Q using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [map_add, hp, hq]
        | mul_X p v hp =>
          simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, hp]
          congr 2; by_cases hv : v = v₀
          · subst hv; simp
          · simp [hv, hrev_inj.ne hv]
      exact h1.symm
    have hB_rev : topFreeB (revPoly P) = rename revVertex4 (topFreeB P) := by
      unfold topFreeB revPoly
      have h1 : aeval (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K) top4V (C 0)) (rename revVertex4 P) =
          aeval (fun v ↦ rename revVertex4 (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K) top4V (C 0) v)) P := by
        rw [aeval_rename]; congr 2; funext v; by_cases hv : v = top4V
        · subst hv; simp [htop]
        · have hne : revVertex4 v ≠ top4V := by rw [← htop]; exact hrev_inj.ne hv
          simp [hv, hne]
      rw [h1]
      change aeval (fun v ↦ (rename (R := K) revVertex4 : MvPolynomial (Vertex 4) K →ₐ[K] _) _) P =
        (rename (R := K) revVertex4 : MvPolynomial (Vertex 4) K →ₐ[K] _) (aeval _ P)
      rw [← AlgHom.comp_apply]; congr 1; apply MvPolynomial.algHom_ext; intro v; simp
    unfold solveWronskian
    have hA_rev : pderiv top4V (revPoly P) = rename revVertex4 (pderiv top4V P) := by
      unfold revPoly; rw [← htop]; exact hpd_rev P top4V
    rw [hB_rev, hA_rev, ← h12, hpd_rev _ (lagW3 2), hpd_rev _ (lagW3 2)]
    simp [map_sub, map_mul]
  have hpoly : evalLinPoly (aLK2 (K := K) isStage2 1) (bLK2 (K := K) isStage2 1) (solveWronskian (revPoly P) (lagW3 1)) =
      (evalLinPoly (aLK2 (K := K) isStage2 2) (bLK2 (K := K) isStage2 2) (solveWronskian P (lagW3 2))).map (rename (R := K) revPerm16.symm).toRingHom := by
    rw [hrev_W]; unfold evalLinPoly
    rw [MvPolynomial.eval₂_rename, ← Polynomial.coe_mapRingHom, MvPolynomial.hom_eval₂]
    congr 1
    · ext c; simp
    · funext v
      simp only [Function.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_add,
        Polynomial.map_C, Polynomial.map_mul, Polynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      have hv_eq : revVertex4 v ∘ Fin.rev = v := by
        funext i; unfold revVertex4 rev4; simp only [Function.comp_apply]; congr 1; fin_cases i <;> decide
      have ha' : aLK2 (K := K) isStage2 1 (revVertex4 v) = rename revPerm16.symm (aLK2 (K := K) isStage2 2 v) := by
        have h1 := aLK2_rev (K := K) isStage2 (revVertex4 v)
        rw [hv_eq] at h1; rw [← h1, MvPolynomial.rename_rename]; simp
      have hb' : bLK2 (K := K) isStage2 1 (revVertex4 v) = rename revPerm16.symm (bLK2 (K := K) isStage2 2 v) := by
        have h1 := bLK2_rev (K := K) isStage2 (revVertex4 v)
        rw [hv_eq] at h1; rw [← h1, MvPolynomial.rename_rename]; simp
      rw [ha', hb']
  rw [hpoly, Polynomial.coeff_map]; rfl

/-- Unconditional trailing order on Stage 2 (`isStage2 = true`) for ANY slot `s : Fin 4`! -/
lemma k2_trailing_order_stage2 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (s : Fin 4) :
    ∃ k : ℕ,
      (∀ j < k, (evalLinPoly (aLK2 (K := K) true s) (bLK2 (K := K) true s) (solveWronskian P (lagW3 s))).coeff j = 0) ∧
      (evalLinPoly (aLK2 (K := K) true s) (bLK2 (K := K) true s) (solveWronskian P (lagW3 s))).coeff k ≠ 0 := by
  classical
  set W := solveWronskian P (lagW3 s)
  set p := evalLinPoly (aLK2 (K := K) true s) (bLK2 (K := K) true s) W
  have hp_ne : p ≠ 0 := by
    intro hp0
    apply not_omegaZeroOnPin_empty h.irreducible h.fullSupport h.multiAffine s
    intro x₁ x₂ f
    let u : Fin 16 → K := fun i ↦
      if i.1 = 0 then f (fun _ ↦ false)
      else if i.1 = 1 then 0
      else if i.1 = 2 then 0
      else if h1 : i.1 < 7 then f (lagW1 ⟨i.1 - 3, by omega⟩)
      else if h2 : i.1 < 10 then f (w2ActVert s ⟨i.1 - 7, by omega⟩)
      else if h3 : i.1 < 13 then f (w2OthVert s ⟨i.1 - 10, by omega⟩)
      else f (w3OthVert s ⟨i.1 - 13, by omega⟩)
    have hmap := map_eval_evalLinPoly (aLK2 (K := K) true s) (bLK2 (K := K) true s) W u
    dsimp only [p] at hp0; rw [hp0, Polynomial.map_zero] at hmap
    have hev1 := congrArg (Polynomial.eval 1) hmap.symm
    rw [Polynomial.eval_zero] at hev1
    have hden1 : (SmoothRat.evalMv (fun v ↦ SmoothRat.lin (eval u (aLK2 true s v)) (eval u (bLK2 true s v))) W).den = 1 := by
      simp [SmoothRat.evalMv, SmoothRat.lin]
    have h1 := SmoothRat.evalMv_evalAt (fun v ↦ SmoothRat.lin (eval u (aLK2 true s v)) (eval u (bLK2 true s v))) W 1
      (fun _ ↦ by simp [SmoothRat.lin])
    rw [SmoothRat.evalAt, hden1, Polynomial.eval_one, div_one, hev1] at h1
    have harg : (fun v ↦ (SmoothRat.lin (eval u (aLK2 true s v)) (eval u (bLK2 true s v))).evalAt 1) =
        Function.update (Function.update f top4V 0) (lagW3 s) 0 := by
      funext v; rw [SmoothRat.evalAt_lin]
      by_cases h0' : Cube.weight v = 0
      · have hne1 : v ≠ lagW3 s := fun hc ↦ by rw [hc, weight_lagW3_eq] at h0'; omega
        have hne2 : v ≠ top4V := fun hc ↦ by rw [hc, weight_top4V_eq] at h0'; omega
        rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
        have hv0 : v = fun _ ↦ false := eq_bot4V_of_weight_zero v h0'
        rw [hv0]; simp [aLK2, bLK2, show Cube.weight (fun _ : Fin 4 ↦ false) = 0 by decide, u]
      · by_cases h1' : Cube.weight v = 1
        · have hne1 : v ≠ lagW3 s := fun hc ↦ by rw [hc, weight_lagW3_eq] at h1'; omega
          have hne2 : v ≠ top4V := fun hc ↦ by rw [hc, weight_top4V_eq] at h1'; omega
          rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
          have hv1 : lagW1 (lagW1Idx v) = v := lagW1_lagW1Idx_k2 v h1'
          have hc : 3 + (lagW1Idx v).1 ≠ 0 ∧ 3 + (lagW1Idx v).1 ≠ 1 ∧ 3 + (lagW1Idx v).1 ≠ 2 ∧ 3 + (lagW1Idx v).1 < 7 := by omega
          simp [aLK2, bLK2, h0', h1', u, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
            show (⟨3 + (lagW1Idx v).1 - 3, by omega⟩ : Fin 4) = lagW1Idx v from Fin.ext (by dsimp; omega), hv1]
        · by_cases h2' : Cube.weight v = 2
          · have hne1 : v ≠ lagW3 s := fun hc ↦ by rw [hc, weight_lagW3_eq] at h2'; omega
            have hne2 : v ≠ top4V := fun hc ↦ by rw [hc, weight_top4V_eq] at h2'; omega
            rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
            by_cases hvs : v s = true
            · have hv2 : w2ActVert s (w2ActIdx s v) = v := w2ActVert_w2ActIdx_k2 s v h2' hvs
              have hc : 7 + (w2ActIdx s v).1 ≠ 0 ∧ 7 + (w2ActIdx s v).1 ≠ 1 ∧ 7 + (w2ActIdx s v).1 ≠ 2 ∧ ¬ 7 + (w2ActIdx s v).1 < 7 ∧ 7 + (w2ActIdx s v).1 < 10 := by omega
              simp [aLK2, bLK2, h0', h1', h2', hvs, u, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2,
                show (⟨7 + (w2ActIdx s v).1 - 7, by omega⟩ : Fin 3) = w2ActIdx s v from Fin.ext (by dsimp; omega), hv2]
            · have hv2 : w2OthVert s (w2OthIdx s v) = v := w2OthVert_w2OthIdx_k2 s v h2' hvs
              have hc : 10 + (w2OthIdx s v).1 ≠ 0 ∧ 10 + (w2OthIdx s v).1 ≠ 1 ∧ 10 + (w2OthIdx s v).1 ≠ 2 ∧ ¬ 10 + (w2OthIdx s v).1 < 7 ∧ ¬ 10 + (w2OthIdx s v).1 < 10 ∧ 10 + (w2OthIdx s v).1 < 13 := by omega
              simp [aLK2, bLK2, h0', h1', h2', hvs, u, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2,
                show (⟨10 + (w2OthIdx s v).1 - 10, by omega⟩ : Fin 3) = w2OthIdx s v from Fin.ext (by dsimp; omega), hv2]
          · by_cases h3' : Cube.weight v = 3
            · by_cases hm : lagW3Idx v = s
              · have hveq : v = lagW3 s := by rw [← lagW3_lagW3Idx h3', hm]
                subst hveq; simp [aLK2, bLK2, h0', h1', h2', h3', hm]
              · have hne1 : v ≠ lagW3 s := fun hc ↦ hm (by rw [hc, lagW3Idx_lagW3])
                have hne2 : v ≠ top4V := fun hc ↦ by rw [hc, weight_top4V_eq] at h3'; omega
                rw [Function.update_of_ne hne1, Function.update_of_ne hne2]
                have hv3 : w3OthVert s (w3OthIdx s v) = v := w3OthVert_w3OthIdx_k2 s v h3' hm
                have hc : 13 + (w3OthIdx s v).1 ≠ 0 ∧ 13 + (w3OthIdx s v).1 ≠ 1 ∧ 13 + (w3OthIdx s v).1 ≠ 2 ∧ ¬ 13 + (w3OthIdx s v).1 < 7 ∧ ¬ 13 + (w3OthIdx s v).1 < 10 ∧ ¬ 13 + (w3OthIdx s v).1 < 13 := by omega
                simp [aLK2, bLK2, h0', h1', h2', h3', hm, u, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2,
                  show (⟨13 + (w3OthIdx s v).1 - 13, by omega⟩ : Fin 3) = w3OthIdx s v from Fin.ext (by dsimp; omega), hv3]
            · have hle := Cube.CountingCompletion.weight_le v
              have h4' : Cube.weight v = 4 := by omega
              have hT : v = top4V := (weight_eq_four_iff v).mp h4'
              subst hT
              rw [Function.update_of_ne (lagW3_ne_top4V s).symm, Function.update_self]
              simp [aLK2, bLK2, h0', h1', h2', h3']
    rw [harg, eval_update_solveWronskian_self h.multiAffine (lagW3 s),
        eval_update_of_degreeOf_zero' (degreeOf_solveWronskian_top4V_k2 h.multiAffine (lagW3 s))] at h1
    rw [pinProfile_empty]; exact h1.symm
  have hex : ∃ n : ℕ, p.coeff n ≠ 0 := by
    by_contra hall; push Not at hall; exact hp_ne (Polynomial.ext fun n ↦ by simp [hall n])
  exact ⟨Nat.find hex, fun j hj ↦ not_ne_iff.mp (Nat.find_min hex hj), Nat.find_spec hex⟩

/-- If `coeff 0 ≠ 0` on Stage 2 for slot `s`, then `¬ OmegaZeroOnPin P F_w1 s`! -/
lemma k2_not_Fw1_of_coeff0_ne [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (s : Fin 4)
    (hne0 : (evalLinPoly (aLK2 (K := K) true s) (bLK2 (K := K) true s) (solveWronskian P (lagW3 s))).coeff 0 ≠ 0) :
    ¬ OmegaZeroOnPin P F_w1 s := by
  intro hOm
  obtain ⟨u, hu⟩ := CubeType.exists_eval_ne_zero_iff.mpr hne0; apply hu
  have hmap := congrArg (fun f : Polynomial K ↦ f.coeff 0)
    (map_eval_evalLinPoly (aLK2 (K := K) true s) (bLK2 (K := K) true s) (solveWronskian P (lagW3 s)) u)
  rw [Polynomial.coeff_map] at hmap
  rw [hmap, Polynomial.coeff_zero_eq_eval_zero]
  have hden1 : (SmoothRat.evalMv (fun v ↦ SmoothRat.lin (eval u (aLK2 true s v)) (eval u (bLK2 true s v))) (solveWronskian P (lagW3 s))).den = 1 := by
    simp [SmoothRat.evalMv, SmoothRat.lin]
  rw [evalMv_num_eval0_of_den1 _ _ hden1]
  let f : Vertex 4 → K := fun v ↦ (SmoothRat.lin (eval u (aLK2 true s v)) (eval u (bLK2 true s v))).val0
  have hpin : pinProfile F_w1 (u 1) 0 f = f := by
    funext v; rw [pinProfile_F_w1_eq]; by_cases h1 : Cube.weight v = 1
    · simp [f, h1, aLK2, SmoothRat.val0_lin]
    · simp [h1]
  have h0 := hOm (u 1) 0 f; rwa [hpin] at h0

/-- Stage 1 trailing order (`k ≥ 1`) given `OmegaZeroOnPin P Finset.univ s` and `¬ OmegaZeroOnPin P F_w1 s`! -/
lemma k2_trailing_order_stage1 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (s : Fin 4)
    (hOmU : OmegaZeroOnPin P Finset.univ s) (hNotFw1 : ¬ OmegaZeroOnPin P F_w1 s) :
    ∃ k : ℕ, 1 ≤ k ∧
      (∀ j < k, (evalLinPoly (aLK2 (K := K) false s) (bLK2 (K := K) false s) (solveWronskian P (lagW3 s))).coeff j = 0) ∧
      (evalLinPoly (aLK2 (K := K) false s) (bLK2 (K := K) false s) (solveWronskian P (lagW3 s))).coeff k ≠ 0 := by
  classical
  set W := solveWronskian P (lagW3 s)
  set p := evalLinPoly (aLK2 (K := K) false s) (bLK2 (K := K) false s) W
  have hp0 : p.coeff 0 = 0 := by
    by_contra hne; obtain ⟨u, hu⟩ := CubeType.exists_eval_ne_zero_iff.mpr hne; apply hu
    have hmap := congrArg (fun f : Polynomial K ↦ f.coeff 0) (map_eval_evalLinPoly (aLK2 (K := K) false s) (bLK2 (K := K) false s) W u)
    rw [Polynomial.coeff_map] at hmap; dsimp only [p]; rw [hmap, Polynomial.coeff_zero_eq_eval_zero]
    have hden1 : (SmoothRat.evalMv (fun v ↦ SmoothRat.lin (eval u (aLK2 false s v)) (eval u (bLK2 false s v))) W).den = 1 := by
      simp [SmoothRat.evalMv, SmoothRat.lin]
    rw [evalMv_num_eval0_of_den1 _ _ hden1]
    let f : Vertex 4 → K := fun v ↦ (SmoothRat.lin (eval u (aLK2 false s v)) (eval u (bLK2 false s v))).val0
    have hpin : pinProfile Finset.univ (u 1) (u 2) f = f := by
      funext v; rw [pinProfile_univ_eq_topProfile]
      unfold topProfile f; simp only [SmoothRat.val0_lin]
      by_cases h0' : Cube.weight v = 0
      · have hv0 : v = fun _ ↦ false := eq_bot4V_of_weight_zero v h0'
        rw [hv0]; simp [show Cube.weight (fun _ : Fin 4 ↦ false) = 0 by decide, aLK2, f, SmoothRat.val0_lin]
      · by_cases h1' : Cube.weight v = 1
        · simp [h0', h1', aLK2]
        · by_cases h2' : Cube.weight v = 2
          · by_cases hvs : v s = true <;> simp [h0', h1', h2', hvs, aLK2]
          · by_cases h3' : Cube.weight v = 3
            · simp [h0', h1', h2', h3', lagW3_lagW3Idx h3']
            · have hle := Cube.CountingCompletion.weight_le v
              have h4' : Cube.weight v = 4 := by omega
              have hT : v = top4V := (weight_eq_four_iff v).mp h4'
              subst hT; simp [h0', h1', h2', h3', aLK2]
    have h0 := hOmU (u 1) (u 2) f; rwa [hpin] at h0
  have hp_ne : p ≠ 0 := by
    intro h0; apply hNotFw1; intro x₁ _ f
    let u : Fin 16 → K := fun i ↦
      if i.1 = 0 then f (fun _ ↦ false)
      else if i.1 = 1 then x₁
      else if i.1 = 2 then 0
      else if i.1 < 7 then 0
      else if h2 : i.1 < 10 then f (w2ActVert s ⟨i.1 - 7, by omega⟩)
      else if h3 : i.1 < 13 then f (w2OthVert s ⟨i.1 - 10, by omega⟩)
      else f (w3OthVert s ⟨i.1 - 13, by omega⟩)
    have hmap := map_eval_evalLinPoly (aLK2 (K := K) false s) (bLK2 (K := K) false s) W u
    dsimp only [p] at h0; rw [h0, Polynomial.map_zero] at hmap
    have hev1 := congrArg (Polynomial.eval 1) hmap.symm; rw [Polynomial.eval_zero] at hev1
    have hden1 : (SmoothRat.evalMv (fun v ↦ SmoothRat.lin (eval u (aLK2 false s v)) (eval u (bLK2 false s v))) W).den = 1 := by
      simp [SmoothRat.evalMv, SmoothRat.lin]
    have h1 := SmoothRat.evalMv_evalAt (fun v ↦ SmoothRat.lin (eval u (aLK2 false s v)) (eval u (bLK2 false s v))) W 1
      (fun _ ↦ by simp [SmoothRat.lin])
    rw [SmoothRat.evalAt, hden1, Polynomial.eval_one, div_one, hev1] at h1
    have harg : (fun v ↦ (SmoothRat.lin (eval u (aLK2 false s v)) (eval u (bLK2 false s v))).evalAt 1) =
        Function.update (Function.update (pinProfile F_w1 x₁ 0 f) top4V 0) (lagW3 s) 0 := by
      funext v; rw [SmoothRat.evalAt_lin]
      by_cases h0' : Cube.weight v = 0
      · have hne1 : v ≠ lagW3 s := fun hc ↦ by rw [hc, weight_lagW3_eq] at h0'; omega
        have hne2 : v ≠ top4V := fun hc ↦ by rw [hc, weight_top4V_eq] at h0'; omega
        rw [Function.update_of_ne hne1, Function.update_of_ne hne2, pinProfile_F_w1_eq, if_neg (by omega)]
        have hv0 : v = fun _ ↦ false := eq_bot4V_of_weight_zero v h0'
        rw [hv0]; simp [aLK2, bLK2, show Cube.weight (fun _ : Fin 4 ↦ false) = 0 by decide, u]
      · by_cases h1' : Cube.weight v = 1
        · have hne1 : v ≠ lagW3 s := fun hc ↦ by rw [hc, weight_lagW3_eq] at h1'; omega
          have hne2 : v ≠ top4V := fun hc ↦ by rw [hc, weight_top4V_eq] at h1'; omega
          rw [Function.update_of_ne hne1, Function.update_of_ne hne2, pinProfile_F_w1_eq, if_pos h1']
          simp [aLK2, bLK2, h0', h1', u]
        · by_cases h2' : Cube.weight v = 2
          · have hne1 : v ≠ lagW3 s := fun hc ↦ by rw [hc, weight_lagW3_eq] at h2'; omega
            have hne2 : v ≠ top4V := fun hc ↦ by rw [hc, weight_top4V_eq] at h2'; omega
            rw [Function.update_of_ne hne1, Function.update_of_ne hne2, pinProfile_F_w1_eq, if_neg (by omega)]
            by_cases hvs : v s = true
            · have hv2 : w2ActVert s (w2ActIdx s v) = v := w2ActVert_w2ActIdx_k2 s v h2' hvs
              have hc : 7 + (w2ActIdx s v).1 ≠ 0 ∧ 7 + (w2ActIdx s v).1 ≠ 1 ∧ 7 + (w2ActIdx s v).1 ≠ 2 ∧ ¬ 7 + (w2ActIdx s v).1 < 7 ∧ 7 + (w2ActIdx s v).1 < 10 := by omega
              simp [aLK2, bLK2, h0', h1', h2', hvs, u, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2,
                show (⟨7 + (w2ActIdx s v).1 - 7, by omega⟩ : Fin 3) = w2ActIdx s v from Fin.ext (by dsimp; omega), hv2]
            · have hv2 : w2OthVert s (w2OthIdx s v) = v := w2OthVert_w2OthIdx_k2 s v h2' hvs
              have hc : 10 + (w2OthIdx s v).1 ≠ 0 ∧ 10 + (w2OthIdx s v).1 ≠ 1 ∧ 10 + (w2OthIdx s v).1 ≠ 2 ∧ ¬ 10 + (w2OthIdx s v).1 < 7 ∧ ¬ 10 + (w2OthIdx s v).1 < 10 ∧ 10 + (w2OthIdx s v).1 < 13 := by omega
              simp [aLK2, bLK2, h0', h1', h2', hvs, u, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2,
                show (⟨10 + (w2OthIdx s v).1 - 10, by omega⟩ : Fin 3) = w2OthIdx s v from Fin.ext (by dsimp; omega), hv2]
          · by_cases h3' : Cube.weight v = 3
            · by_cases hm : lagW3Idx v = s
              · have hveq : v = lagW3 s := by rw [← lagW3_lagW3Idx h3', hm]
                subst hveq; simp [aLK2, bLK2, h0', h1', h2', h3', hm]
              · have hne1 : v ≠ lagW3 s := fun hc ↦ hm (by rw [hc, lagW3Idx_lagW3])
                have hne2 : v ≠ top4V := fun hc ↦ by rw [hc, weight_top4V_eq] at h3'; omega
                rw [Function.update_of_ne hne1, Function.update_of_ne hne2, pinProfile_F_w1_eq, if_neg (by omega)]
                have hv3 : w3OthVert s (w3OthIdx s v) = v := w3OthVert_w3OthIdx_k2 s v h3' hm
                have hc : 13 + (w3OthIdx s v).1 ≠ 0 ∧ 13 + (w3OthIdx s v).1 ≠ 1 ∧ 13 + (w3OthIdx s v).1 ≠ 2 ∧ ¬ 13 + (w3OthIdx s v).1 < 7 ∧ ¬ 13 + (w3OthIdx s v).1 < 10 ∧ ¬ 13 + (w3OthIdx s v).1 < 13 := by omega
                simp [aLK2, bLK2, h0', h1', h2', h3', hm, u, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2,
                  show (⟨13 + (w3OthIdx s v).1 - 13, by omega⟩ : Fin 3) = w3OthIdx s v from Fin.ext (by dsimp; omega), hv3]
            · have hle := Cube.CountingCompletion.weight_le v
              have h4' : Cube.weight v = 4 := by omega
              have hT : v = top4V := (weight_eq_four_iff v).mp h4'
              subst hT; rw [Function.update_of_ne (lagW3_ne_top4V s).symm, Function.update_self]
              simp [aLK2, bLK2, h0', h1', h2', h3']
    rw [harg, eval_update_solveWronskian_self hMA (lagW3 s),
        eval_update_of_degreeOf_zero' (degreeOf_solveWronskian_top4V_k2 hMA (lagW3 s))] at h1
    exact h1.symm
  have hex : ∃ n : ℕ, p.coeff n ≠ 0 := by
    by_contra hall; push Not at hall; exact hp_ne (Polynomial.ext fun n ↦ by simp [hall n])
  refine ⟨Nat.find hex, ?_, fun j hj ↦ not_ne_iff.mp (Nat.find_min hex hj), Nat.find_spec hex⟩
  by_contra h0; have hk0 : Nat.find hex = 0 := by omega
  have := Nat.find_spec hex; rw [hk0] at this; exact this hp0

/-! ### 5-cube coordinate maps & `baseLowerSRK2` on `Fin 24` -/

def gX₀K2 (g : Fin 24 → K) : K := g 0
def gX₁K2 (g : Fin 24 → K) : K := g 1
def gX₂K2 (g : Fin 24 → K) : K := g 2
def gDvK2 (isStage2 : Bool) (g : Fin 24 → K) (j : Fin 5) : K := if isStage2 then g ⟨3 + j.1, by omega⟩ else 0
def gE2K2 (isStage2 : Bool) (g : Fin 24 → K) (j : Fin 4) : K := if isStage2 then g ⟨8 + j.1, by omega⟩ else g 2
def gDe2K2 (isStage2 : Bool) (g : Fin 24 → K) (j : Fin 4) : K := if isStage2 then 0 else g ⟨8 + j.1, by omega⟩
def gDeK2 (g : Fin 24 → K) (s : Fin 6) : K := g ⟨12 + s.1, by omega⟩
def gWK2 (g : Fin 24 → K) (s : Fin 6) : K := g ⟨18 + s.1, by omega⟩

/-- Embedding of `lower_{(2 : Fin 5).succAbove r}`'s 16 curve variables into `Fin 24`! -/
def embLowK2 (r : Fin 4) : Fin 16 → Fin 24 := fun i ↦
  let f : Fin 5 := (2 : Fin 5).succAbove r
  let s : Fin 4 := activeSlotK2 r
  if i.1 = 0 then 0
  else if i.1 = 1 then 1
  else if i.1 = 2 then 2
  else if h1 : i.1 < 7 then ⟨3 + (f.succAbove ⟨i.1 - 3, by omega⟩).1, by omega⟩
  else if h2 : i.1 < 10 then
    ⟨8 + (lagW1Idx (Fin.removeNth (α := fun _ ↦ Bool) 2 (Fin.insertNth f false (w2ActVert s ⟨i.1 - 7, by omega⟩)))).1, by omega⟩
  else if h3 : i.1 < 13 then
    ⟨12 + (lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 2 (Fin.insertNth f false (w2OthVert s ⟨i.1 - 10, by omega⟩)))).1, by omega⟩
  else
    ⟨18 + (lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 2 (Fin.insertNth f false (w3OthVert s ⟨i.1 - 13, by omega⟩)))).1, by omega⟩

lemma embLowK2_injective (r : Fin 4) : Function.Injective (embLowK2 r) := by
  revert r; decide

/-- Base `SmoothRat` 4-cube profile on `lower_{(2 : Fin 5).succAbove r}` (active slot set to `0`). -/
noncomputable def baseLowerSRK2 (isStage2 : Bool) (g : Fin 24 → K) (r : Fin 4) : Vertex 4 → SmoothRat K := fun v ↦
  let f : Fin 5 := (2 : Fin 5).succAbove r
  if hv : Cube.weight (Fin.insertNth f false v) < 4 then
    let w5 : Cube.InitialVertex 4 := ⟨Fin.insertNth f false v, hv⟩
    if Cube.weight v = 0 then SmoothRat.const (gX₀K2 g)
    else if Cube.weight v = 1 then SmoothRat.lin (gX₁K2 g) (gDvK2 isStage2 g (w1Idx5 w5))
    else if Cube.weight v = 2 then
      if w5.1 2 then SmoothRat.lin (gE2K2 isStage2 g (e2Idx5 w5)) (gDe2K2 isStage2 g (e2Idx5 w5))
      else SmoothRat.lin (gX₂K2 g) (gDeK2 g (lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 2 w5.1)))
    else if lagW3Idx v = activeSlotK2 r then SmoothRat.const 0
    else SmoothRat.const (gWK2 g (lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 2 w5.1)))
  else SmoothRat.const 0

lemma k2_base_eq_lin (isStage2 : Bool) (g : Fin 24 → K) (r : Fin 4) (v : Vertex 4) :
    baseLowerSRK2 isStage2 g r v =
      SmoothRat.lin (eval (g ∘ embLowK2 r) (aLK2 isStage2 (activeSlotK2 r) v))
        (eval (g ∘ embLowK2 r) (bLK2 isStage2 (activeSlotK2 r) v)) := by
  unfold baseLowerSRK2 aLK2 bLK2
  by_cases h0 : Cube.weight v = 0
  · have hlt : Cube.weight (Fin.insertNth ((2 : Fin 5).succAbove r) false v) < 4 := by
      rw [weight_insertNth_false_eq]; omega
    simp [hlt, h0, SmoothRat.const, SmoothRat.lin, gX₀K2, embLowK2]
  · by_cases h1 : Cube.weight v = 1
    · have hlt : Cube.weight (Fin.insertNth ((2 : Fin 5).succAbove r) false v) < 4 := by
        rw [weight_insertNth_false_eq]; omega
      have hw1 : w1Idx5 ⟨Fin.insertNth ((2 : Fin 5).succAbove r) false v, hlt⟩ =
          ((2 : Fin 5).succAbove r).succAbove (lagW1Idx v) := by
        clear * - hlt h1; revert r v hlt h1; decide
      have hemb : embLowK2 r ⟨3 + (lagW1Idx v).1, by omega⟩ =
          ⟨3 + (((2 : Fin 5).succAbove r).succAbove (lagW1Idx v)).1, by omega⟩ := by
        clear * - h1; revert r v h1; decide
      have hemb1 : embLowK2 r 1 = 1 := by clear * -; revert r; decide
      cases isStage2 <;> simp [hlt, h0, h1, hw1, hemb, hemb1, gX₁K2, gDvK2]
    · by_cases h2 : Cube.weight v = 2
      · have hlt : Cube.weight (Fin.insertNth ((2 : Fin 5).succAbove r) false v) < 4 := by
          rw [weight_insertNth_false_eq]; omega
        have hb2 : Fin.insertNth (α := fun _ ↦ Bool) ((2 : Fin 5).succAbove r) false v 2 = v (activeSlotK2 r) := by
          clear * -; revert r v; decide
        have hemb2 : embLowK2 r 2 = 2 := by clear * -; revert r; decide
        by_cases hvs : v (activeSlotK2 r) = true
        · have hemb : embLowK2 r ⟨7 + (w2ActIdx (activeSlotK2 r) v).1, by omega⟩ =
              ⟨8 + (e2Idx5 ⟨Fin.insertNth ((2 : Fin 5).succAbove r) false v, hlt⟩).1, by omega⟩ := by
            clear * - hlt h2 hvs; revert r v hlt h2 hvs; decide
          cases isStage2 <;> simp [hlt, h0, h1, h2, hb2, hvs, hemb, hemb2, gX₂K2, gE2K2, gDe2K2]
        · have hemb : embLowK2 r ⟨10 + (w2OthIdx (activeSlotK2 r) v).1, by omega⟩ =
              ⟨12 + (lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 2 (Fin.insertNth ((2 : Fin 5).succAbove r) false v))).1, by omega⟩ := by
            clear * - hlt h2 hvs; revert r v hlt h2 hvs; decide
          simp [hlt, h0, h1, h2, hb2, hvs, hemb, hemb2, gX₂K2, gDeK2]
      · by_cases h3 : Cube.weight v = 3
        · have hlt : Cube.weight (Fin.insertNth ((2 : Fin 5).succAbove r) false v) < 4 := by
            rw [weight_insertNth_false_eq]; omega
          by_cases hm : lagW3Idx v = activeSlotK2 r
          · simp [hlt, h0, h1, h2, h3, hm, SmoothRat.const, SmoothRat.lin]
          · have hemb : embLowK2 r ⟨13 + (w3OthIdx (activeSlotK2 r) v).1, by omega⟩ =
                ⟨18 + (lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 2 (Fin.insertNth ((2 : Fin 5).succAbove r) false v))).1, by omega⟩ := by
              clear h0 h1 h2; revert r v hlt h3 hm; decide
            simp [hlt, h0, h1, h2, h3, hm, hemb, SmoothRat.const, SmoothRat.lin, gWK2]
        · have hle := Cube.CountingCompletion.weight_le v
          have h4' : Cube.weight v = 4 := by omega
          have hlt : ¬ Cube.weight (Fin.insertNth ((2 : Fin 5).succAbove r) false v) < 4 := by
            rw [weight_insertNth_false_eq]; omega
          simp [hlt, h0, h1, h2, h3, SmoothRat.const, SmoothRat.lin]

lemma baseLowerSRK2_top4V (isStage2 : Bool) (g : Fin 24 → K) (r : Fin 4) :
    baseLowerSRK2 isStage2 g r top4V = SmoothRat.const 0 := by
  unfold baseLowerSRK2; rw [dif_neg (by rw [weight_insertNth_false_eq, weight_top4V_eq]; omega)]

/-- `wSliceK2 w r c`: the 4-tuple of weight-3 entries on `lower_{(2 : Fin 5).succAbove r}` at `gE2 = x₂`
(with `c` in `activeSlotK2 r` and `w` in the other 3 slots). -/
def wSliceK2 (w : Fin 6 → K) (r : Fin 4) (c : K) : Fin 4 → K := fun m ↦
  if m = activeSlotK2 r then c
  else w (lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 2 (Fin.insertNth ((2 : Fin 5).succAbove r) false (lagW3 m))))

/-- Pointwise `val0` of `baseLowerSRK2` when `gE2 = g 2` (i.e. `isStage2 = false` or `gE2 = x₂`). -/
lemma baseLowerSRK2_val0_e2x2 (isStage2 : Bool) (g : Fin 24 → K) (he2 : ∀ j, gE2K2 isStage2 g j = g 2) (r : Fin 4) :
    (fun v ↦ (baseLowerSRK2 isStage2 g r v).val0) = topProfile (g 0) (g 1) (g 2) (wSliceK2 (gWK2 g) r 0) 0 := by
  funext v; unfold baseLowerSRK2 topProfile wSliceK2
  by_cases h0 : Cube.weight v = 0
  · have hlt : Cube.weight (Fin.insertNth ((2 : Fin 5).succAbove r) false v) < 4 := by rw [weight_insertNth_false_eq]; omega
    simp [hlt, h0, SmoothRat.val0_const, gX₀K2]
  · by_cases h1 : Cube.weight v = 1
    · have hlt : Cube.weight (Fin.insertNth ((2 : Fin 5).succAbove r) false v) < 4 := by rw [weight_insertNth_false_eq]; omega
      simp [hlt, h0, h1, SmoothRat.val0_lin, gX₁K2]
    · by_cases h2 : Cube.weight v = 2
      · have hlt : Cube.weight (Fin.insertNth ((2 : Fin 5).succAbove r) false v) < 4 := by rw [weight_insertNth_false_eq]; omega
        by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) ((2 : Fin 5).succAbove r) false v 2 = true
        · simp [hlt, h0, h1, h2, hb, SmoothRat.val0_lin, he2]
        · simp [hlt, h0, h1, h2, hb, SmoothRat.val0_lin, gX₂K2]
      · by_cases h3 : Cube.weight v = 3
        · have hlt : Cube.weight (Fin.insertNth ((2 : Fin 5).succAbove r) false v) < 4 := by rw [weight_insertNth_false_eq]; omega
          have hveq : lagW3 (lagW3Idx v) = v := lagW3_lagW3Idx h3
          by_cases hm : lagW3Idx v = activeSlotK2 r
          · simp [hlt, h0, h1, h2, h3, hm, SmoothRat.val0_const]
          · simp [hlt, h0, h1, h2, h3, hm, hveq, SmoothRat.val0_const]
        · have hle := Cube.CountingCompletion.weight_le v
          have h4' : Cube.weight v = 4 := by omega
          have hlt : ¬ Cube.weight (Fin.insertNth ((2 : Fin 5).succAbove r) false v) < 4 := by rw [weight_insertNth_false_eq]; omega
          simp [hlt, h0, h1, h2, h3, SmoothRat.val0_const]

/-! ### Polynomials on `Fin 24` for `k_up = 2` (`upper_0` vs `upper_2`) -/

noncomputable def βPolyK2 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) (r : Fin 4) : MvPolynomial (Fin 24) K :=
  rename (embLowK2 r) (aeval (aLK2 isStage2 (activeSlotK2 r)) (pderiv (lagW3 (activeSlotK2 r)) (pderiv top4V P)))

noncomputable def αPolyK2 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) (r : Fin 4) : MvPolynomial (Fin 24) K :=
  rename (embLowK2 r) (aeval (aLK2 isStage2 (activeSlotK2 r)) (pderiv top4V P))

noncomputable def DβK2 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) : MvPolynomial (Fin 24) K :=
  ∏ r : Fin 4, βPolyK2 P isStage2 r

noncomputable def tNumK2 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) (r : Fin 4) : MvPolynomial (Fin 24) K :=
  -(αPolyK2 P isStage2 r) * (∏ s ∈ Finset.univ.erase r, βPolyK2 P isStage2 s)

/-- `gdK2 isStage2 q`: diagonal specialization point in `Fin 24 → K`!
Notice `g 8..11` is `q 2` when `isStage2 = true` (`e2 = x₂`) and `0` when `isStage2 = false` (`de2 = 0`). -/
def gdK2 (isStage2 : Bool) (q : Fin 5 → K) : Fin 24 → K := fun i ↦
  if i.1 = 0 then q 0 else if i.1 = 1 then q 1 else if i.1 = 2 then q 2
  else if i.1 < 8 then 0 else if i.1 < 12 then (if isStage2 then q 2 else 0)
  else if i.1 < 18 then 0 else q 3

lemma gdK2_e2_eq (isStage2 : Bool) (q : Fin 5 → K) (j : Fin 4) :
    gE2K2 isStage2 (gdK2 isStage2 q) j = q 2 := by
  unfold gE2K2 gdK2; cases isStage2 <;> simp [show ¬ (8 + j.1 = 0) by omega,
    show ¬ (8 + j.1 = 1) by omega, show ¬ (8 + j.1 = 2) by omega,
    show ¬ (8 + j.1 < 8) by omega, show 8 + j.1 < 12 by omega]

private lemma gdK2_ge18 (isStage2 : Bool) (q : Fin 5 → K) (j : Fin 6) :
    gdK2 isStage2 q ⟨18 + j.1, by omega⟩ = q 3 := by
  unfold gdK2
  simp [show ¬ (18 + j.1 = 0) by omega, show ¬ (18 + j.1 = 1) by omega,
    show ¬ (18 + j.1 = 2) by omega, show ¬ (18 + j.1 < 8) by omega,
    show ¬ (18 + j.1 < 12) by omega, show ¬ (18 + j.1 < 18) by omega]

private lemma partner_ne_activeSlotK2 (r : Fin 4) :
    (if r.1 < 2 then (2 : Fin 4) else 1) ≠ activeSlotK2 r := by
  revert r; decide

private lemma wSliceK2_gdK2_ne (isStage2 : Bool) (q : Fin 5 → K) (r m : Fin 4) (hm : m ≠ activeSlotK2 r) :
    wSliceK2 (gWK2 (gdK2 isStage2 q)) r 0 m = q 3 := by
  unfold wSliceK2 gWK2; rw [if_neg hm]; exact gdK2_ge18 isStage2 q _

lemma k2_βPoly_ev (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) (g : Fin 24 → K) (r : Fin 4) :
    eval g (βPolyK2 P isStage2 r) =
      (SmoothRat.evalMv (baseLowerSRK2 isStage2 g r) (pderiv (lagW3 (activeSlotK2 r)) (pderiv top4V P))).num.eval 0 := by
  dsimp only [βPolyK2]; rw [eval_rename, eval_aeval_eq]
  have hfun : baseLowerSRK2 isStage2 g r = fun v ↦
      SmoothRat.lin (eval (g ∘ embLowK2 r) (aLK2 isStage2 (activeSlotK2 r) v))
        (eval (g ∘ embLowK2 r) (bLK2 isStage2 (activeSlotK2 r) v)) :=
    funext (k2_base_eq_lin isStage2 g r)
  have hden1 : (SmoothRat.evalMv (baseLowerSRK2 isStage2 g r) (pderiv (lagW3 (activeSlotK2 r)) (pderiv top4V P))).den = 1 := by
    rw [hfun]; simp [SmoothRat.evalMv, SmoothRat.lin]
  rw [evalMv_num_eval0_of_den1 _ _ hden1, hfun]; simp [SmoothRat.val0_lin]

lemma k2_αPoly_ev (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) (g : Fin 24 → K) (r : Fin 4) :
    eval g (αPolyK2 P isStage2 r) =
      (SmoothRat.evalMv (Function.update (baseLowerSRK2 isStage2 g r) (lagW3 (activeSlotK2 r)) (SmoothRat.const 0)) (pderiv top4V P)).num.eval 0 := by
  dsimp only [αPolyK2]; rw [eval_rename, eval_aeval_eq]
  have hfun : Function.update (baseLowerSRK2 isStage2 g r) (lagW3 (activeSlotK2 r)) (SmoothRat.const 0) =
      baseLowerSRK2 isStage2 g r := by
    funext v; by_cases hv : v = lagW3 (activeSlotK2 r)
    · subst hv; rw [Function.update_self]; unfold baseLowerSRK2
      have hlt : Cube.weight (Fin.insertNth ((2 : Fin 5).succAbove r) false (lagW3 (activeSlotK2 r))) < 4 := by
        rw [weight_insertNth_false_eq, weight_lagW3_eq]; omega
      simp [hlt, weight_lagW3_eq, lagW3Idx_lagW3]
    · rw [Function.update_of_ne hv]
  rw [hfun]
  have hfun2 : baseLowerSRK2 isStage2 g r = fun v ↦
      SmoothRat.lin (eval (g ∘ embLowK2 r) (aLK2 isStage2 (activeSlotK2 r) v))
        (eval (g ∘ embLowK2 r) (bLK2 isStage2 (activeSlotK2 r) v)) :=
    funext (k2_base_eq_lin isStage2 g r)
  have hden1 : (SmoothRat.evalMv (baseLowerSRK2 isStage2 g r) (pderiv top4V P)).den = 1 := by
    rw [hfun2]; simp [SmoothRat.evalMv, SmoothRat.lin]
  rw [evalMv_num_eval0_of_den1 _ _ hden1, hfun2]; simp [SmoothRat.val0_lin]

/-- Helper: given `topA = (X 1 - X 2) * HA` and `diagTaylor1Vec c (topA) 1 ≠ 0`, pick `q : Fin 5 → K`
where BOTH `diagTaylor1Vec (q 3) (topA P (q 0) (q 1) (q 2)) 1 ≠ 0` and `diagTaylor1Vec (q 4) (topA P (q 1) (q 2) (q 3)) 1 ≠ 0`! -/
lemma k2_exists_diag_q [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P)
    (hdiag1 : ∃ x₀ x₁ x₂ x₃ : K, diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) 1 ≠ 0) :
    ∃ q : Fin 5 → K,
      diagTaylor1Vec (q 3) (topA P (q 0) (q 1) (q 2)) 1 ≠ 0 ∧
      diagTaylor1Vec (q 4) (topA P (q 1) (q 2) (q 3)) 1 ≠ 0 := by
  let sub4 (j : Fin 4) : Vertex 4 → MvPolynomial (Fin 4) K := fun v ↦
    if Cube.weight v = 0 then X 0 else if Cube.weight v = 1 then X 1
    else if Cube.weight v = 2 then X 2 else if Cube.weight v = 3 then X 3 else 0
  let D4 : MvPolynomial (Fin 4) K := aeval (sub4 0) (pderiv (lagW3 1) (pderiv top4V P))
  have hD4_ev (x₀ x₁ x₂ x₃ : K) : eval ![x₀, x₁, x₂, x₃] D4 = diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) 1 := by
    dsimp only [D4]; rw [eval_aeval_eq]
    have harg : (fun v ↦ eval ![x₀, x₁, x₂, x₃] (sub4 0 v)) = topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 := by
      funext v; unfold sub4 topProfile; split_ifs <;> simp
    rw [harg]; unfold diagTaylor1Vec
    have hpd := eval_pderiv_topA' hMA x₀ x₁ x₂ (fun _ ↦ x₃) 1
    rwa [← hpd]
  have hD4_ne : D4 ≠ 0 := by
    obtain ⟨x₀, x₁, x₂, x₃, hne⟩ := hdiag1
    intro h0; exact hne (by rw [← hD4_ev, h0, map_zero])
  let P5a : MvPolynomial (Fin 5) K := rename (fun i : Fin 4 ↦ ⟨i.1, by omega⟩) D4
  let P5b : MvPolynomial (Fin 5) K := rename (fun i : Fin 4 ↦ ⟨i.1 + 1, by omega⟩) D4
  have hPa_ne : P5a ≠ 0 := fun h0 ↦ hD4_ne (MvPolynomial.rename_injective (fun i : Fin 4 ↦ (⟨i.1, by omega⟩ : Fin 5))
    (fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h)) (by simpa [P5a] using h0))
  have hPb_ne : P5b ≠ 0 := fun h0 ↦ hD4_ne (MvPolynomial.rename_injective (fun i : Fin 4 ↦ (⟨i.1 + 1, by omega⟩ : Fin 5))
    (fun a b h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)) (by simpa [P5b] using h0))
  obtain ⟨q, hq⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hPa_ne hPb_ne)
  rw [map_mul] at hq
  refine ⟨q, ?_, ?_⟩
  · have h1 := left_ne_zero_of_mul hq; dsimp only [P5a] at h1; rw [eval_rename] at h1
    rw [← hD4_ev]; rwa [show ![q 0, q 1, q 2, q 3] = q ∘ (fun i : Fin 4 ↦ (⟨i.1, by omega⟩ : Fin 5)) by funext i; fin_cases i <;> rfl]
  · have h2 := right_ne_zero_of_mul hq; dsimp only [P5b] at h2; rw [eval_rename] at h2
    rw [← hD4_ev]; rwa [show ![q 1, q 2, q 3, q 4] = q ∘ (fun i : Fin 4 ↦ (⟨i.1 + 1, by omega⟩ : Fin 5)) by funext i; fin_cases i <;> rfl]

/-- Exact root formula at `gE2 = x₂` when `topA = (X 1 - X 2) * HA`:
- for `r ∈ {0, 1}` (active slot `1`): `t_r = wSliceK2 (gWK2 g) r 0 2` (the slot-2 entry!)
- for `r ∈ {2, 3}` (active slot `2`): `t_r = wSliceK2 (gWK2 g) r 0 1` (the slot-1 entry!). -/
lemma k2_ht_e2x2 {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (isStage2 : Bool)
    (hfact12 : ∀ x₀ x₁ x₂ : K,
      ∃ HA HB : MvPolynomial (Fin 4) K,
        HA.degreeOf 1 = 0 ∧ HA.degreeOf 2 = 0 ∧
        HB.degreeOf 1 = 0 ∧ HB.degreeOf 2 = 0 ∧
        topA P x₀ x₁ x₂ = (X 1 - X 2) * HA ∧
        topB P x₀ x₁ x₂ = (X 1 - X 2) * HB)
    (g : Fin 24 → K) (he2 : ∀ j, gE2K2 isStage2 g j = g 2) (r : Fin 4) :
    eval g (αPolyK2 P isStage2 r) =
      -(wSliceK2 (gWK2 g) r 0 (if r.1 < 2 then 2 else 1)) * eval g (βPolyK2 P isStage2 r) := by
  obtain ⟨HA, _, hHA1, hHA2, _, _, htopA, _⟩ := hfact12 (g 0) (g 1) (g 2)
  have hα := k2_αPoly_ev P isStage2 g r
  have hβ := k2_βPoly_ev P isStage2 g r
  have hfun2 : baseLowerSRK2 isStage2 g r = fun v ↦
      SmoothRat.lin (eval (g ∘ embLowK2 r) (aLK2 isStage2 (activeSlotK2 r) v))
        (eval (g ∘ embLowK2 r) (bLK2 isStage2 (activeSlotK2 r) v)) :=
    funext (k2_base_eq_lin isStage2 g r)
  have hdenA : (SmoothRat.evalMv (Function.update (baseLowerSRK2 isStage2 g r) (lagW3 (activeSlotK2 r)) (SmoothRat.const 0)) (pderiv top4V P)).den = 1 := by
    have hupd : Function.update (baseLowerSRK2 isStage2 g r) (lagW3 (activeSlotK2 r)) (SmoothRat.const 0) = baseLowerSRK2 isStage2 g r := by
      funext v; by_cases hv : v = lagW3 (activeSlotK2 r)
      · subst hv; rw [Function.update_self]; unfold baseLowerSRK2
        have hlt : Cube.weight (Fin.insertNth ((2 : Fin 5).succAbove r) false (lagW3 (activeSlotK2 r))) < 4 := by
          rw [weight_insertNth_false_eq, weight_lagW3_eq]; omega
        simp [hlt, weight_lagW3_eq, lagW3Idx_lagW3]
      · rw [Function.update_of_ne hv]
    rw [hupd, hfun2]; simp [SmoothRat.evalMv, SmoothRat.lin]
  have hdenB : (SmoothRat.evalMv (baseLowerSRK2 isStage2 g r) (pderiv (lagW3 (activeSlotK2 r)) (pderiv top4V P))).den = 1 := by
    rw [hfun2]; simp [SmoothRat.evalMv, SmoothRat.lin]
  rw [evalMv_num_eval0_of_den1 _ _ hdenA] at hα
  rw [evalMv_num_eval0_of_den1 _ _ hdenB] at hβ
  have hupd_val : (fun v ↦ (Function.update (baseLowerSRK2 isStage2 g r) (lagW3 (activeSlotK2 r)) (SmoothRat.const 0) v).val0) =
      topProfile (g 0) (g 1) (g 2) (wSliceK2 (gWK2 g) r 0) 0 := by
    have hupd : Function.update (baseLowerSRK2 isStage2 g r) (lagW3 (activeSlotK2 r)) (SmoothRat.const 0) = baseLowerSRK2 isStage2 g r := by
      funext v; by_cases hv : v = lagW3 (activeSlotK2 r)
      · subst hv; rw [Function.update_self]; unfold baseLowerSRK2
        have hlt : Cube.weight (Fin.insertNth ((2 : Fin 5).succAbove r) false (lagW3 (activeSlotK2 r))) < 4 := by
          rw [weight_insertNth_false_eq, weight_lagW3_eq]; omega
        simp [hlt, weight_lagW3_eq, lagW3Idx_lagW3]
      · rw [Function.update_of_ne hv]
    rw [hupd]; exact baseLowerSRK2_val0_e2x2 isStage2 g he2 r
  rw [hupd_val, ← eval_topA] at hα
  rw [baseLowerSRK2_val0_e2x2 isStage2 g he2 r, ← eval_pderiv_topA' hMA] at hβ
  rw [hα, hβ, htopA]
  have hd1 : pderiv (1 : Fin 4) ((X 1 - X 2) * HA) = HA := by
    rw [Derivation.leibniz, pderiv_eq_zero_of_degreeOf_zero' hHA1, smul_zero, zero_add]; simp [pderiv_X]
  have hd2 : pderiv (2 : Fin 4) ((X 1 - X 2) * HA) = -HA := by
    rw [Derivation.leibniz, pderiv_eq_zero_of_degreeOf_zero' hHA2, smul_zero, zero_add]; simp [pderiv_X]
  by_cases hr : r.1 < 2
  · have ha : activeSlotK2 r = 1 := by simp [activeSlotK2, hr]
    rw [ha, if_pos hr, hd1, map_mul, map_sub, eval_X, eval_X]
    have hzero : wSliceK2 (gWK2 g) r 0 1 = 0 := by simp [wSliceK2, ha]
    rw [hzero]; ring
  · have ha : activeSlotK2 r = 2 := by simp [activeSlotK2, hr]
    rw [ha, if_neg hr, hd2, map_mul, map_sub, eval_X, eval_X, map_neg]
    have hzero : wSliceK2 (gWK2 g) r 0 2 = 0 := by simp [wSliceK2, ha]
    rw [hzero]; ring

lemma k2_βPoly_gd {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (isStage2 : Bool)
    (hfact12 : ∀ x₀ x₁ x₂ : K,
      ∃ HA HB : MvPolynomial (Fin 4) K,
        HA.degreeOf 1 = 0 ∧ HA.degreeOf 2 = 0 ∧
        HB.degreeOf 1 = 0 ∧ HB.degreeOf 2 = 0 ∧
        topA P x₀ x₁ x₂ = (X 1 - X 2) * HA ∧
        topB P x₀ x₁ x₂ = (X 1 - X 2) * HB)
    (q : Fin 5 → K) (r : Fin 4) :
    eval (gdK2 isStage2 q) (βPolyK2 P isStage2 r) =
      (if r.1 < 2 then 1 else -1) * diagTaylor1Vec (q 3) (topA P (q 0) (q 1) (q 2)) 1 := by
  obtain ⟨HA, _, hHA1, hHA2, _, _, htopA, _⟩ := hfact12 (q 0) (q 1) (q 2)
  rw [k2_βPoly_ev]
  have hfun2 : baseLowerSRK2 isStage2 (gdK2 isStage2 q) r = fun v ↦
      SmoothRat.lin (eval (gdK2 isStage2 q ∘ embLowK2 r) (aLK2 isStage2 (activeSlotK2 r) v))
        (eval (gdK2 isStage2 q ∘ embLowK2 r) (bLK2 isStage2 (activeSlotK2 r) v)) :=
    funext (k2_base_eq_lin isStage2 (gdK2 isStage2 q) r)
  have hdenB : (SmoothRat.evalMv (baseLowerSRK2 isStage2 (gdK2 isStage2 q) r) (pderiv (lagW3 (activeSlotK2 r)) (pderiv top4V P))).den = 1 := by
    rw [hfun2]; simp [SmoothRat.evalMv, SmoothRat.lin]
  rw [evalMv_num_eval0_of_den1 _ _ hdenB, baseLowerSRK2_val0_e2x2 isStage2 (gdK2 isStage2 q) (gdK2_e2_eq isStage2 q) r]
  have hg0 : gdK2 isStage2 q 0 = q 0 := rfl
  have hg1 : gdK2 isStage2 q 1 = q 1 := rfl
  have hg2 : gdK2 isStage2 q 2 = q 2 := rfl
  rw [hg0, hg1, hg2, ← eval_pderiv_topA' hMA]
  have hw_eq : wSliceK2 (gWK2 (gdK2 isStage2 q)) r 0 = Function.update (fun _ ↦ q 3) (activeSlotK2 r) 0 := by
    funext m; by_cases hm : m = activeSlotK2 r
    · subst hm; simp [wSliceK2]
    · rw [Function.update_of_ne hm]; exact wSliceK2_gdK2_ne isStage2 q r m hm
  rw [hw_eq, eval_update_of_degreeOf_zero' (degreeOf_pderiv_self_zero (isMultiAffine_topA hMA (q 0) (q 1) (q 2) (activeSlotK2 r)))]
  unfold diagTaylor1Vec; rw [htopA]
  have hd1 : pderiv (1 : Fin 4) ((X 1 - X 2) * HA) = HA := by
    rw [Derivation.leibniz, pderiv_eq_zero_of_degreeOf_zero' hHA1, smul_zero, zero_add]; simp [pderiv_X]
  have hd2 : pderiv (2 : Fin 4) ((X 1 - X 2) * HA) = -HA := by
    rw [Derivation.leibniz, pderiv_eq_zero_of_degreeOf_zero' hHA2, smul_zero, zero_add]; simp [pderiv_X]
  by_cases hr : r.1 < 2
  · simp [activeSlotK2, hr, hd1]
  · simp [activeSlotK2, hr, hd2, hd1]

lemma k2_βPoly_ne [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (isStage2 : Bool)
    (hfact12 : ∀ x₀ x₁ x₂ : K,
      ∃ HA HB : MvPolynomial (Fin 4) K,
        HA.degreeOf 1 = 0 ∧ HA.degreeOf 2 = 0 ∧
        HB.degreeOf 1 = 0 ∧ HB.degreeOf 2 = 0 ∧
        topA P x₀ x₁ x₂ = (X 1 - X 2) * HA ∧
        topB P x₀ x₁ x₂ = (X 1 - X 2) * HB)
    (q : Fin 5 → K) (hqA : diagTaylor1Vec (q 3) (topA P (q 0) (q 1) (q 2)) 1 ≠ 0) (r : Fin 4) :
    βPolyK2 P isStage2 r ≠ 0 := by
  intro h0; have hev := congrArg (eval (gdK2 isStage2 q)) h0
  rw [map_zero, k2_βPoly_gd hMA isStage2 hfact12 q r] at hev
  by_cases hr : r.1 < 2
  · simp [hr] at hev; exact hqA hev
  · simp [hr] at hev; exact hqA hev

/-- Cleared `β₁(lower_2)` polynomial on `Fin 24` (`∂_{lagW3 1} A` evaluated on `lower_2` at `ε = 0`)! -/
noncomputable def β1Low2PolyK2 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) : MvPolynomial (Fin 24) K :=
  clearEvalMv (fun v : Vertex 4 ↦
    if Cube.weight v = 0 then X 0 * DβK2 P isStage2
    else if Cube.weight v = 1 then X 1 * DβK2 P isStage2
    else if Cube.weight v = 2 then X 2 * DβK2 P isStage2
    else if Cube.weight v = 3 then tNumK2 P isStage2 (lagW3Idx v)
    else 0) (DβK2 P isStage2) (pderiv (lagW3 1) (pderiv top4V P))

/-- Raw `A(lower_2)` at `ε = 0` cleared by `DβK2`. -/
noncomputable def A0Low2PolyRawK2 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) : MvPolynomial (Fin 24) K :=
  clearEvalMv (fun v : Vertex 4 ↦
    if Cube.weight v = 0 then X 0 * DβK2 P isStage2
    else if Cube.weight v = 1 then X 1 * DβK2 P isStage2
    else if Cube.weight v = 2 then X 2 * DβK2 P isStage2
    else if Cube.weight v = 3 then tNumK2 P isStage2 (lagW3Idx v)
    else 0) (DβK2 P isStage2) (pderiv top4V P)

lemma k2_β1Low2_ev (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) (g : Fin 24 → K)
    (hβ : ∀ r, eval g (βPolyK2 P isStage2 r) ≠ 0) :
    eval g (β1Low2PolyK2 P isStage2) =
      (eval g (DβK2 P isStage2)) ^ (pderiv (lagW3 1) (pderiv top4V P)).totalDegree *
        eval (topProfile (g 0) (g 1) (g 2) (fun r ↦ -eval g (αPolyK2 P isStage2 r) / eval g (βPolyK2 P isStage2 r)) 0)
          (pderiv (lagW3 1) (pderiv top4V P)) := by
  have hD : eval g (DβK2 P isStage2) ≠ 0 := by
    dsimp only [DβK2]; rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hβ r
  dsimp only [β1Low2PolyK2]; rw [clearEvalMv_eval _ _ _ _ hD]; congr 1
  have harg : (fun v ↦ eval g (if Cube.weight v = 0 then X 0 * DβK2 P isStage2
      else if Cube.weight v = 1 then X 1 * DβK2 P isStage2
      else if Cube.weight v = 2 then X 2 * DβK2 P isStage2
      else if Cube.weight v = 3 then tNumK2 P isStage2 (lagW3Idx v) else 0) / eval g (DβK2 P isStage2)) =
      topProfile (g 0) (g 1) (g 2) (fun r ↦ -eval g (αPolyK2 P isStage2 r) / eval g (βPolyK2 P isStage2 r)) 0 := by
    funext v; unfold topProfile; split_ifs with h0 h1 h2 h3
    · simp only [map_mul, eval_X]; field_simp [hD]
    · simp only [map_mul, eval_X]; field_simp [hD]
    · simp only [map_mul, eval_X]; field_simp [hD]
    · set r := lagW3Idx v; dsimp only [tNumK2, DβK2]; simp only [map_mul, map_neg, map_prod]
      rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ eval g (βPolyK2 P isStage2 s)) (Finset.mem_univ r)]
      have hpr : (∏ s ∈ Finset.univ.erase r, eval g (βPolyK2 P isStage2 s)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ ↦ hβ s
      field_simp [hβ r, hpr]
    · simp
  rw [harg]

lemma k2_β1Low2_gd_ne {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (isStage2 : Bool)
    (hfact12 : ∀ x₀ x₁ x₂ : K,
      ∃ HA HB : MvPolynomial (Fin 4) K,
        HA.degreeOf 1 = 0 ∧ HA.degreeOf 2 = 0 ∧
        HB.degreeOf 1 = 0 ∧ HB.degreeOf 2 = 0 ∧
        topA P x₀ x₁ x₂ = (X 1 - X 2) * HA ∧
        topB P x₀ x₁ x₂ = (X 1 - X 2) * HB)
    (q : Fin 5 → K) (hqA : diagTaylor1Vec (q 3) (topA P (q 0) (q 1) (q 2)) 1 ≠ 0) :
    eval (gdK2 isStage2 q) (β1Low2PolyK2 P isStage2) ≠ 0 := by
  have hβ_gd (r : Fin 4) : eval (gdK2 isStage2 q) (βPolyK2 P isStage2 r) ≠ 0 := by
    rw [k2_βPoly_gd hMA isStage2 hfact12 q r]; by_cases hr : r.1 < 2 <;> simp [hr, hqA]
  have hD_gd : eval (gdK2 isStage2 q) (DβK2 P isStage2) ≠ 0 := by
    dsimp only [DβK2]; rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hβ_gd r
  rw [k2_β1Low2_ev P isStage2 (gdK2 isStage2 q) hβ_gd]
  refine mul_ne_zero (pow_ne_zero _ hD_gd) ?_
  have ht_gd (r : Fin 4) : -eval (gdK2 isStage2 q) (αPolyK2 P isStage2 r) / eval (gdK2 isStage2 q) (βPolyK2 P isStage2 r) = q 3 := by
    rw [k2_ht_e2x2 hMA isStage2 hfact12 (gdK2 isStage2 q) (gdK2_e2_eq isStage2 q) r]
    have hne : (if r.1 < 2 then (2 : Fin 4) else 1) ≠ activeSlotK2 r := by clear * -; revert r; decide
    rw [wSliceK2_gdK2_ne isStage2 q r _ hne]; have hbr := hβ_gd r; field_simp [hbr]
  have harg : (fun r ↦ -eval (gdK2 isStage2 q) (αPolyK2 P isStage2 r) / eval (gdK2 isStage2 q) (βPolyK2 P isStage2 r)) = fun _ ↦ q 3 :=
    funext ht_gd
  rw [harg, show gdK2 isStage2 q 0 = q 0 from rfl, show gdK2 isStage2 q 1 = q 1 from rfl, show gdK2 isStage2 q 2 = q 2 from rfl,
      ← eval_pderiv_topA' hMA]
  exact hqA

lemma k2_β1Low2_ne [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (isStage2 : Bool)
    (hfact12 : ∀ x₀ x₁ x₂ : K,
      ∃ HA HB : MvPolynomial (Fin 4) K,
        HA.degreeOf 1 = 0 ∧ HA.degreeOf 2 = 0 ∧
        HB.degreeOf 1 = 0 ∧ HB.degreeOf 2 = 0 ∧
        topA P x₀ x₁ x₂ = (X 1 - X 2) * HA ∧
        topB P x₀ x₁ x₂ = (X 1 - X 2) * HB)
    (q : Fin 5 → K) (hqA : diagTaylor1Vec (q 3) (topA P (q 0) (q 1) (q 2)) 1 ≠ 0) :
    β1Low2PolyK2 P isStage2 ≠ 0 :=
  fun h0 ↦ k2_β1Low2_gd_ne hMA isStage2 hfact12 q hqA (by rw [h0, map_zero])

/-! ### `upper_0` substitution (`up0SubK2`, `up0PolyAK2`) & `detUpK2`! -/

/-- `upper_0` (5-cube face `0`, bit `0 = true`) cleared by `DβK2` with weight-3 slots `(y 0, y 1, y 2, y 3)` = `(z_1, z_2, z_3, z_4)`! -/
noncomputable def up0SubBaseK2 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool)
    (y : Fin 4 → K) : Vertex 4 → MvPolynomial (Fin 24) K := fun v ↦
  let D := DβK2 P isStage2
  if hv : Cube.weight (Fin.insertNth (0 : Fin 5) true v) < 4 then
    let w5 : Cube.InitialVertex 4 := ⟨Fin.insertNth (0 : Fin 5) true v, hv⟩
    if Cube.weight w5.1 = 0 then X 0 * D
    else if Cube.weight w5.1 = 1 then X 1 * D
    else if Cube.weight w5.1 = 2 then
      if w5.1 2 then (if isStage2 then X ⟨8 + (e2Idx5 w5).1, by omega⟩ else X 2) * D
      else X 2 * D
    else -- weight 3
      if w5.1 2 then X ⟨18 + (lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 2 w5.1)).1, by omega⟩ * D
      else tNumK2 P isStage2 (u2Idx5 w5)
  else if Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 4 then
    C (y (lagW3Idx v)) * D
  else 0

noncomputable def up0PolyAK2 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool)
    (y : Fin 4 → K) : MvPolynomial (Fin 24) K :=
  clearEvalMv (up0SubBaseK2 P isStage2 y) (DβK2 P isStage2) (pderiv top4V P)

/-- `upper_0` substitution in `z : Fin 4 → K` (`z 0 = z_0` unused; `z 1 = z_1`, `z2_val`, `z 2 = z_3`, `z 3 = z_4`)! -/
noncomputable def up0SubZK2 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) (g : Fin 24 → K)
    (z2_val : K) : Vertex 4 → MvPolynomial (Fin 4) K := fun v ↦
  if hv : Cube.weight (Fin.insertNth (0 : Fin 5) true v) < 4 then
    let w5 : Cube.InitialVertex 4 := ⟨Fin.insertNth (0 : Fin 5) true v, hv⟩
    if Cube.weight w5.1 = 0 then C (gX₀K2 g)
    else if Cube.weight w5.1 = 1 then C (gX₁K2 g)
    else if Cube.weight w5.1 = 2 then
      if w5.1 2 then C (gE2K2 isStage2 g (e2Idx5 w5)) else C (gX₂K2 g)
    else
      if w5.1 2 then C (gWK2 g (lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 2 w5.1)))
      else C (-eval g (αPolyK2 P isStage2 (u2Idx5 w5)) / eval g (βPolyK2 P isStage2 (u2Idx5 w5)))
  else if Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 4 then
    match lagW3Idx v with
    | 0 => X 1
    | 1 => C z2_val
    | 2 => X 2
    | 3 => X 3
  else 0

lemma k2_up0Base_gd {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (isStage2 : Bool)
    (hfact12 : ∀ x₀ x₁ x₂ : K,
      ∃ HA HB : MvPolynomial (Fin 4) K,
        HA.degreeOf 1 = 0 ∧ HA.degreeOf 2 = 0 ∧
        HB.degreeOf 1 = 0 ∧ HB.degreeOf 2 = 0 ∧
        topA P x₀ x₁ x₂ = (X 1 - X 2) * HA ∧
        topB P x₀ x₁ x₂ = (X 1 - X 2) * HB)
    (q : Fin 5 → K) (hqA : diagTaylor1Vec (q 3) (topA P (q 0) (q 1) (q 2)) 1 ≠ 0)
    (y : Fin 4 → K) :
    (fun v ↦ eval (gdK2 isStage2 q) (up0SubBaseK2 P isStage2 y v) / eval (gdK2 isStage2 q) (DβK2 P isStage2)) =
      topProfile (q 1) (q 2) (q 3) y 0 := by
  have hβ_gd (r : Fin 4) : eval (gdK2 isStage2 q) (βPolyK2 P isStage2 r) ≠ 0 := by
    rw [k2_βPoly_gd hMA isStage2 hfact12 q r]; by_cases hr : r.1 < 2 <;> simp [hr, hqA]
  have hD_gd : eval (gdK2 isStage2 q) (DβK2 P isStage2) ≠ 0 := by
    dsimp only [DβK2]; rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hβ_gd r
  funext v; unfold up0SubBaseK2 topProfile
  have hwt_t : Cube.weight (Fin.insertNth (0 : Fin 5) true v) = Cube.weight v + 1 := by revert v; decide
  by_cases h0 : Cube.weight v = 0
  · have hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v) < 4 := by omega
    rw [dif_pos hlt]; simp only [hwt_t, h0, zero_add, show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, map_mul, eval_X]
    rw [show gdK2 isStage2 q 1 = q 1 from rfl]; field_simp [hD_gd]
  · by_cases h1 : Cube.weight v = 1
    · have hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v) < 4 := by omega
      rw [dif_pos hlt]; simp only [hwt_t, h0, h1, show (1 : ℕ) ≠ 0 by omega, show (1 + 1 : ℕ) ≠ 0 by omega, show (1 + 1 : ℕ) ≠ 1 by omega, ↓reduceIte]
      by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) (0 : Fin 5) true v 2 = true
      · simp only [hb, ↓reduceIte]
        have he2 := gdK2_e2_eq isStage2 q (e2Idx5 ⟨Fin.insertNth (0 : Fin 5) true v, hlt⟩)
        cases isStage2
        · simp only [Bool.false_eq_true, ↓reduceIte, map_mul, eval_X, show gdK2 false q 2 = q 2 from rfl]; field_simp [hD_gd]
        · simp only [↓reduceIte, map_mul, eval_X]; dsimp only [gE2K2] at he2; simp only [↓reduceIte] at he2; rw [he2]; field_simp [hD_gd]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, map_mul, eval_X, show gdK2 isStage2 q 2 = q 2 from rfl]; field_simp [hD_gd]
    · by_cases h2 : Cube.weight v = 2
      · have hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true v) < 4 := by omega
        rw [dif_pos hlt]; simp only [hwt_t, h0, h1, h2, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, show (2 + 1 : ℕ) ≠ 0 by omega, show (2 + 1 : ℕ) ≠ 1 by omega, show (2 + 1 : ℕ) ≠ 2 by omega, ↓reduceIte]
        by_cases hb : Fin.insertNth (α := fun _ ↦ Bool) (0 : Fin 5) true v 2 = true
        · simp only [hb, ↓reduceIte, map_mul, eval_X]
          rw [gdK2_ge18 isStage2 q]; field_simp [hD_gd]
        · simp only [hb, Bool.false_eq_true, ↓reduceIte]
          set r := u2Idx5 ⟨Fin.insertNth (0 : Fin 5) true v, hlt⟩
          dsimp only [tNumK2, DβK2]; simp only [map_mul, map_neg, map_prod]
          rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ eval (gdK2 isStage2 q) (βPolyK2 P isStage2 s)) (Finset.mem_univ r)]
          have hpr : (∏ s ∈ Finset.univ.erase r, eval (gdK2 isStage2 q) (βPolyK2 P isStage2 s)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun s _ ↦ hβ_gd s
          rw [k2_ht_e2x2 hMA isStage2 hfact12 (gdK2 isStage2 q) (gdK2_e2_eq isStage2 q) r]
          rw [wSliceK2_gdK2_ne isStage2 q r _ (partner_ne_activeSlotK2 r)]; field_simp [hβ_gd r, hpr]
      · by_cases h3 : Cube.weight v = 3
        · have hlt : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true v) < 4 := by omega
          have h4 : Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 4 := by omega
          rw [dif_neg hlt]; simp only [h4, h0, h1, h2, h3, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 1 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte, map_mul, eval_C]
          field_simp [hD_gd]
        · have hle := Cube.CountingCompletion.weight_le v
          have h4v : Cube.weight v = 4 := by omega
          have hlt : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true v) < 4 := by omega
          have hne4 : Cube.weight (Fin.insertNth (0 : Fin 5) true v) ≠ 4 := by omega
          rw [dif_neg hlt, if_neg hne4]; simp [h0, h1, h2, h3]

/-- `detUp` existence for `upper_0` (linear in `z_2 = y 1`, varying `(y 0, y 2, y 3)`):
at `gdK2 isStage2 q`, `topA = (y 1 - y 2) * HA(y 0, y 3)` with `HA(q 4, q 4) ≠ 0`,
so taking `u = ![q 4, 0, q 4]` (`y 2 = 0`) and `v = ![q 4, 1, q 4]` (`y 2 = 1`) has determinant
`(0 - 0)*HA * (1 - 1)*HA - (0 - 1)*HA * (1 - 0)*HA = HA(q 4, q 4)^2 ≠ 0`! -/
lemma k2_exists_detUp {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (isStage2 : Bool)
    (hfact12 : ∀ x₀ x₁ x₂ : K,
      ∃ HA HB : MvPolynomial (Fin 4) K,
        HA.degreeOf 1 = 0 ∧ HA.degreeOf 2 = 0 ∧
        HB.degreeOf 1 = 0 ∧ HB.degreeOf 2 = 0 ∧
        topA P x₀ x₁ x₂ = (X 1 - X 2) * HA ∧
        topB P x₀ x₁ x₂ = (X 1 - X 2) * HB)
    (q : Fin 5 → K)
    (hqA : diagTaylor1Vec (q 3) (topA P (q 0) (q 1) (q 2)) 1 ≠ 0)
    (hqB : diagTaylor1Vec (q 4) (topA P (q 1) (q 2) (q 3)) 1 ≠ 0) :
    up0PolyAK2 P isStage2 ![q 4, 0, 0, q 4] * up0PolyAK2 P isStage2 ![q 4, 1, 1, q 4] -
    up0PolyAK2 P isStage2 ![q 4, 0, 1, q 4] * up0PolyAK2 P isStage2 ![q 4, 1, 0, q 4] ≠ 0 := by
  obtain ⟨HA, _, hHA1, hHA2, _, _, htopA, _⟩ := hfact12 (q 1) (q 2) (q 3)
  have hβ_gd (r : Fin 4) : eval (gdK2 isStage2 q) (βPolyK2 P isStage2 r) ≠ 0 := by
    rw [k2_βPoly_gd hMA isStage2 hfact12 q r]; by_cases hr : r.1 < 2 <;> simp [hr, hqA]
  have hD_gd : eval (gdK2 isStage2 q) (DβK2 P isStage2) ≠ 0 := by
    dsimp only [DβK2]; rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hβ_gd r
  have hev_y (y1 y2 : K) : eval (gdK2 isStage2 q) (up0PolyAK2 P isStage2 ![q 4, y1, y2, q 4]) =
      (eval (gdK2 isStage2 q) (DβK2 P isStage2)) ^ (pderiv top4V P).totalDegree * ((y1 - y2) * eval (fun _ ↦ q 4) HA) := by
    dsimp only [up0PolyAK2]; rw [clearEvalMv_eval _ _ _ _ hD_gd, k2_up0Base_gd hMA isStage2 hfact12 q hqA, ← eval_topA, htopA]
    simp only [map_mul, map_sub, eval_X, Matrix.cons_val_one, Matrix.cons_val]
    congr 2
    have e1 := eval_update_of_degreeOf_zero' hHA1 (fun _ : Fin 4 ↦ q 4) y1
    have e2 := eval_update_of_degreeOf_zero' hHA2 (Function.update (fun _ : Fin 4 ↦ q 4) 1 y1) y2
    rw [← e1, ← e2]; congr 2; funext m; fin_cases m <;> simp
  have hHA_ne : eval (fun _ : Fin 4 ↦ q 4) HA ≠ 0 := by
    have hd1 : pderiv (1 : Fin 4) (topA P (q 1) (q 2) (q 3)) = HA := by
      rw [htopA, Derivation.leibniz, pderiv_eq_zero_of_degreeOf_zero' hHA1, smul_zero, zero_add]; simp [pderiv_X]
    unfold diagTaylor1Vec at hqB; rwa [hd1] at hqB
  intro h0; have hev := congrArg (eval (gdK2 isStage2 q)) h0
  rw [map_zero, map_sub, map_mul, map_mul, hev_y 0 0, hev_y 1 1, hev_y 0 1, hev_y 1 0] at hev
  have hfac : ((eval (gdK2 isStage2 q) (DβK2 P isStage2)) ^ (pderiv top4V P).totalDegree * eval (fun _ ↦ q 4) HA) ^ 2 = 0 := by
    linear_combination hev
  exact pow_ne_zero 2 (mul_ne_zero (pow_ne_zero _ hD_gd) hHA_ne) hfac

/-! ### `upper_2` `WkillPolyK2` on `Fin 28`! -/

noncomputable def up2Sub28K2 (isStage2 : Bool) : Vertex 4 → MvPolynomial (Fin 28) K := fun v ↦
  if Cube.weight v = 0 then X 1
  else if Cube.weight v = 1 then
    if isStage2 then X ⟨8 + (lagW1Idx v).1, by omega⟩ else X 2
  else if Cube.weight v = 2 then X ⟨18 + (lagW2Idx v).1, by omega⟩
  else if Cube.weight v = 3 then X ⟨24 + (lagW3Idx v).1, by omega⟩
  else 0

noncomputable def WkillPolyK2 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) : MvPolynomial (Fin 28) K :=
  aeval (up2Sub28K2 isStage2) (solveWronskian P (lagW3 0))

lemma k2_Wkill_ne [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (isStage2 : Bool)
    (hWk : if isStage2 then True else ¬ OmegaZeroOnPin P F_w1 0) :
    WkillPolyK2 P isStage2 ≠ 0 := by
  intro h0
  have hMA := h.multiAffine
  cases isStage2
  · apply hWk; intro x₁ _ f
    let G : Fin 28 → K := fun i ↦
      if i.1 = 1 then f (fun _ ↦ false)
      else if i.1 = 2 then x₁
      else if h1 : 18 ≤ i.1 ∧ i.1 < 24 then f (lagW2 ⟨i.1 - 18, by omega⟩)
      else if h2 : 24 ≤ i.1 then f (lagW3 ⟨i.1 - 24, by omega⟩)
      else 0
    have hev := congrArg (eval G) h0; rw [map_zero] at hev
    dsimp only [WkillPolyK2] at hev; rw [eval_aeval_eq] at hev
    have harg : (fun v ↦ eval G (up2Sub28K2 false v)) = Function.update (pinProfile F_w1 x₁ 0 f) top4V 0 := by
      funext v; unfold up2Sub28K2
      by_cases h0' : Cube.weight v = 0
      · have hne : v ≠ top4V := fun hc ↦ by rw [hc, weight_top4V_eq] at h0'; omega
        rw [if_pos h0', Function.update_of_ne hne, pinProfile_F_w1_eq, if_neg (by omega), eq_bot4V_of_weight_zero v h0']
        simp [G]
      · by_cases h1' : Cube.weight v = 1
        · have hne : v ≠ top4V := fun hc ↦ by rw [hc, weight_top4V_eq] at h1'; omega
          rw [Function.update_of_ne hne, pinProfile_F_w1_eq, if_pos h1']; simp [h0', h1', G]
        · by_cases h2' : Cube.weight v = 2
          · have hne : v ≠ top4V := fun hc ↦ by rw [hc, weight_top4V_eq] at h2'; omega
            rw [Function.update_of_ne hne, pinProfile_F_w1_eq, if_neg (by omega)]
            simp [h0', h1', h2', G, show ¬ (18 + (lagW2Idx v).1 = 1) by omega,
              show ¬ (18 + (lagW2Idx v).1 = 2) by omega, show 18 ≤ 18 + (lagW2Idx v).1 ∧ 18 + (lagW2Idx v).1 < 24 by omega,
              show (⟨18 + (lagW2Idx v).1 - 18, by omega⟩ : Fin 6) = lagW2Idx v from Fin.ext (by dsimp; omega), lagW2_lagW2Idx h2']
          · by_cases h3' : Cube.weight v = 3
            · have hne : v ≠ top4V := fun hc ↦ by rw [hc, weight_top4V_eq] at h3'; omega
              rw [Function.update_of_ne hne, pinProfile_F_w1_eq, if_neg (by omega)]
              simp [h0', h1', h2', h3', G, show ¬ (24 + (lagW3Idx v).1 = 1) by omega,
                show ¬ (24 + (lagW3Idx v).1 = 2) by omega, show ¬ (24 + (lagW3Idx v).1 < 24) by omega,
                show 24 ≤ 24 + (lagW3Idx v).1 by omega,
                show (⟨24 + (lagW3Idx v).1 - 24, by omega⟩ : Fin 4) = lagW3Idx v from Fin.ext (by dsimp; omega), lagW3_lagW3Idx h3']
            · have hle := Cube.CountingCompletion.weight_le v
              have h4' : Cube.weight v = 4 := by omega
              have hT : v = top4V := (weight_eq_four_iff v).mp h4'
              subst hT; simp [h0', h1', h2', h3']
    rw [harg, eval_update_of_degreeOf_zero' (degreeOf_solveWronskian_top4V_k2 hMA (lagW3 0))] at hev
    exact hev
  · apply not_omegaZeroOnPin_empty h.irreducible h.fullSupport h.multiAffine 0; intro _ _ f
    let G : Fin 28 → K := fun i ↦
      if i.1 = 1 then f (fun _ ↦ false)
      else if h0 : 8 ≤ i.1 ∧ i.1 < 12 then f (lagW1 ⟨i.1 - 8, by omega⟩)
      else if h1 : 18 ≤ i.1 ∧ i.1 < 24 then f (lagW2 ⟨i.1 - 18, by omega⟩)
      else if h2 : 24 ≤ i.1 then f (lagW3 ⟨i.1 - 24, by omega⟩)
      else 0
    have hev := congrArg (eval G) h0; rw [map_zero] at hev
    dsimp only [WkillPolyK2] at hev; rw [eval_aeval_eq] at hev
    have harg : (fun v ↦ eval G (up2Sub28K2 true v)) = Function.update f top4V 0 := by
      funext v; unfold up2Sub28K2
      by_cases h0' : Cube.weight v = 0
      · have hne : v ≠ top4V := fun hc ↦ by rw [hc, weight_top4V_eq] at h0'; omega
        rw [if_pos h0', Function.update_of_ne hne, eq_bot4V_of_weight_zero v h0']; simp [G]
      · by_cases h1' : Cube.weight v = 1
        · have hne : v ≠ top4V := fun hc ↦ by rw [hc, weight_top4V_eq] at h1'; omega
          rw [Function.update_of_ne hne]
          have hv1 : lagW1 (lagW1Idx v) = v := lagW1_lagW1Idx_k2 v h1'
          simp [h0', h1', G, show ¬ (8 + (lagW1Idx v).1 = 1) by omega,
            show 8 ≤ 8 + (lagW1Idx v).1 ∧ 8 + (lagW1Idx v).1 < 12 by omega,
            show (⟨8 + (lagW1Idx v).1 - 8, by omega⟩ : Fin 4) = lagW1Idx v from Fin.ext (by dsimp; omega), hv1]
        · by_cases h2' : Cube.weight v = 2
          · have hne : v ≠ top4V := fun hc ↦ by rw [hc, weight_top4V_eq] at h2'; omega
            rw [Function.update_of_ne hne]
            simp [h0', h1', h2', G, show ¬ (18 + (lagW2Idx v).1 = 1) by omega,
              show ¬ (18 + (lagW2Idx v).1 < 12) by omega, show 18 ≤ 18 + (lagW2Idx v).1 ∧ 18 + (lagW2Idx v).1 < 24 by omega,
              show (⟨18 + (lagW2Idx v).1 - 18, by omega⟩ : Fin 6) = lagW2Idx v from Fin.ext (by dsimp; omega), lagW2_lagW2Idx h2']
          · by_cases h3' : Cube.weight v = 3
            · have hne : v ≠ top4V := fun hc ↦ by rw [hc, weight_top4V_eq] at h3'; omega
              rw [Function.update_of_ne hne]
              simp [h0', h1', h2', h3', G, show ¬ (24 + (lagW3Idx v).1 = 1) by omega,
                show ¬ (24 + (lagW3Idx v).1 < 12) by omega, show ¬ (24 + (lagW3Idx v).1 < 24) by omega,
                show 24 ≤ 24 + (lagW3Idx v).1 by omega,
                show (⟨24 + (lagW3Idx v).1 - 24, by omega⟩ : Fin 4) = lagW3Idx v from Fin.ext (by dsimp; omega), lagW3_lagW3Idx h3']
            · have hle := Cube.CountingCompletion.weight_le v
              have h4' : Cube.weight v = 4 := by omega
              have hT : v = top4V := (weight_eq_four_iff v).mp h4'
              subst hT; simp [h0', h1', h2', h3']
    rw [harg, eval_update_of_degreeOf_zero' (degreeOf_solveWronskian_top4V_k2 hMA (lagW3 0))] at hev
    rw [pinProfile_empty]; exact hev

/-! ### `Wlow2PolyK2`, `QBranch2K2`, and `k2_Q_branch2_ne` (`d_2 → 0` + `gSyncK2`)! -/

/-- Cleared `Fin 16` substitution for `lower_2` (active slot `1`)! -/
noncomputable def sub16Low2K2 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) : Fin 16 → MvPolynomial (Fin 24) K := fun i ↦
  let D := DβK2 P isStage2
  if i.1 = 0 then X 0 * D
  else if i.1 = 1 then X 1 * D
  else if i.1 = 2 then X 2 * D
  else if h1 : i.1 < 7 then
    if isStage2 then X ⟨3 + ((2 : Fin 5).succAbove ⟨i.1 - 3, by omega⟩).1, by omega⟩ * D else 0
  else if h2 : i.1 < 10 then
    if isStage2 then X 2 * D
    else X ⟨12 + (lagW2Idx (w2ActVert 1 ⟨i.1 - 7, by omega⟩)).1, by omega⟩ * D
  else if h3 : i.1 < 13 then
    X ⟨12 + (lagW2Idx (w2OthVert 1 ⟨i.1 - 10, by omega⟩)).1, by omega⟩ * D
  else
    tNumK2 P isStage2 ((1 : Fin 4).succAbove ⟨i.1 - 13, by omega⟩)

noncomputable def Wlow2PolyK2 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool)
    (Ck1 : MvPolynomial (Fin 16) K) : MvPolynomial (Fin 24) K :=
  clearEvalMv (sub16Low2K2 P isStage2) (DβK2 P isStage2) Ck1

noncomputable def dB1Low2PolyK2 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) : MvPolynomial (Fin 24) K :=
  clearEvalMv (fun v : Vertex 4 ↦
    if Cube.weight v = 0 then X 0 * DβK2 P isStage2
    else if Cube.weight v = 1 then X 1 * DβK2 P isStage2
    else if Cube.weight v = 2 then X 2 * DβK2 P isStage2
    else if Cube.weight v = 3 then tNumK2 P isStage2 (lagW3Idx v)
    else 0) (DβK2 P isStage2) (pderiv (lagW3 1) P)

noncomputable def dB1Base1PolyK2 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) : MvPolynomial (Fin 24) K :=
  rename (embLowK2 1) (aeval (aLK2 isStage2 1) (pderiv (lagW3 1) P))

/-- Common denominator `Dall2K2 = Dβ^{deg dB1 + 1} * β1Low2PolyK2 * βPolyK2 1` so `z2_star`, `b_1`, `q 4`, and `up0Base`
share a single clean common denominator! -/
noncomputable def Dall2K2 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) : MvPolynomial (Fin 24) K :=
  (DβK2 P isStage2) ^ ((pderiv (lagW3 1) P).totalDegree + 1) * β1Low2PolyK2 P isStage2 * βPolyK2 P isStage2 1

noncomputable def z2NumK2 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) : MvPolynomial (Fin 24) K :=
  -(dB1Low2PolyK2 P isStage2) * (DβK2 P isStage2) ^ ((pderiv (lagW3 1) (pderiv top4V P)).totalDegree + 1) * βPolyK2 P isStage2 1

noncomputable def b1NumK2 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) : MvPolynomial (Fin 24) K :=
  -(dB1Base1PolyK2 P isStage2) * (DβK2 P isStage2) ^ ((pderiv (lagW3 1) P).totalDegree + 1) * β1Low2PolyK2 P isStage2

/-- Cleared `upper_0` substitution over `Dall2K2`, placing `(y0, y1, y2, y3)` in weight-3 slots `(0, 1, 2, 3)`. -/
noncomputable def up0SubB2K2 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool)
    (y0 y1 y2 y3 : MvPolynomial (Fin 24) K) : Vertex 4 → MvPolynomial (Fin 24) K := fun v ↦
  let Dβ := DβK2 P isStage2
  let Drest := (DβK2 P isStage2) ^ ((pderiv (lagW3 1) P).totalDegree) * β1Low2PolyK2 P isStage2 * βPolyK2 P isStage2 1
  if hv : Cube.weight (Fin.insertNth (0 : Fin 5) true v) < 4 then
    up0SubBaseK2 P isStage2 (fun _ ↦ 0) v * Drest
  else if Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 4 then
    match lagW3Idx v with
    | 0 => y0 | 1 => y1 | 2 => y2 | 3 => y3
  else 0

lemma k2_up0SubB2_ev (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool)
    (y0 y1 y2 y3 : MvPolynomial (Fin 24) K) (Q : MvPolynomial (Vertex 4) K) (g : Fin 24 → K)
    (hβ : ∀ r, eval g (βPolyK2 P isStage2 r) ≠ 0) (hβ1l2 : eval g (β1Low2PolyK2 P isStage2) ≠ 0) :
    eval g (clearEvalMv (up0SubB2K2 P isStage2 y0 y1 y2 y3) (Dall2K2 P isStage2) Q) =
      (eval g (Dall2K2 P isStage2)) ^ Q.totalDegree *
        eval (fun v ↦
          if hv : Cube.weight (Fin.insertNth (0 : Fin 5) true v) < 4 then
            eval g (up0SubBaseK2 P isStage2 (fun _ ↦ 0) v) / eval g (DβK2 P isStage2)
          else if Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 4 then
            match lagW3Idx v with
            | 0 => eval g y0 / eval g (Dall2K2 P isStage2)
            | 1 => eval g y1 / eval g (Dall2K2 P isStage2)
            | 2 => eval g y2 / eval g (Dall2K2 P isStage2)
            | 3 => eval g y3 / eval g (Dall2K2 P isStage2)
          else 0) Q := by
  have hDβ : eval g (DβK2 P isStage2) ≠ 0 := by
    dsimp only [DβK2]; rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hβ r
  have hDall : eval g (Dall2K2 P isStage2) ≠ 0 := by
    dsimp only [Dall2K2]; rw [map_mul, map_mul, map_pow]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hDβ) hβ1l2) (hβ 1)
  rw [clearEvalMv_eval _ _ _ _ hDall]; congr 1; congr 2; funext v
  unfold up0SubB2K2
  by_cases hv : Cube.weight (Fin.insertNth (0 : Fin 5) true v) < 4
  · rw [dif_pos hv, dif_pos hv, map_mul]
    dsimp only [Dall2K2]; simp only [map_mul, map_pow, pow_succ]
    have h1 := hβ 1; field_simp [hDβ, hβ1l2, h1]
  · rw [dif_neg hv, dif_neg hv]
    by_cases h4 : Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 4
    · rw [if_pos h4, if_pos h4]; cases lagW3Idx v using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases with
        | zero => rfl
        | succ i => cases i using Fin.cases with
          | zero => rfl
          | succ i => cases i using Fin.cases with
            | zero => rfl
            | succ i => exact i.elim0
    · rw [if_neg h4, if_neg h4]; simp

/-- Leading `d_1^2` poly at `d_2 → 0` (`∂_{lagW3 2} A(upper_0)` at `(b_1, z2_star, 0, q 4)`). -/
noncomputable def v2PolyK2 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) (y3 : K) : MvPolynomial (Fin 24) K :=
  clearEvalMv (up0SubB2K2 P isStage2 (b1NumK2 P isStage2) (z2NumK2 P isStage2) 0 (C y3 * Dall2K2 P isStage2))
    (Dall2K2 P isStage2) (pderiv (lagW3 2) (pderiv top4V P))

/-- `∂_{lagW3 0} ∂_{lagW3 2} A(upper_0)` at `(0, z2_star, 0, q 4)` (nonzero at `gd` when `v2PolyK2 = 0`!). -/
noncomputable def u02PolyK2 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) (y3 : K) : MvPolynomial (Fin 24) K :=
  clearEvalMv (up0SubB2K2 P isStage2 0 (z2NumK2 P isStage2) 0 (C y3 * Dall2K2 P isStage2))
    (Dall2K2 P isStage2) (pderiv (lagW3 0) (pderiv (lagW3 2) (pderiv top4V P)))

/-- `∂_{lagW3 1} ∂_{lagW3 2} A(upper_0)` at `(b_1, 0, 0, q 4)` (ZERO at `gd`!). -/
noncomputable def u12PolyK2 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) (y3 : K) : MvPolynomial (Fin 24) K :=
  clearEvalMv (up0SubB2K2 P isStage2 (b1NumK2 P isStage2) 0 0 (C y3 * Dall2K2 P isStage2))
    (Dall2K2 P isStage2) (pderiv (lagW3 1) (pderiv (lagW3 2) (pderiv top4V P)))

/-- Common-scaled `u02` and `u12`! -/
noncomputable def u02sK2 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) (y3 : K) : MvPolynomial (Fin 24) K :=
  (Dall2K2 P isStage2) ^ (pderiv (lagW3 1) (pderiv (lagW3 2) (pderiv top4V P))).totalDegree * u02PolyK2 P isStage2 y3

noncomputable def u12sK2 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool) (y3 : K) : MvPolynomial (Fin 24) K :=
  (Dall2K2 P isStage2) ^ (pderiv (lagW3 0) (pderiv (lagW3 2) (pderiv top4V P))).totalDegree * u12PolyK2 P isStage2 y3

/-- Cleared `d_1^1` relation at `d_2 → 0`:
`Dβ^{deg Ck1} * Ck1_1 * β1Low2^2 * u02s + Dβ^{2 * deg β1} * Wlow2 * β1_1^2 * u12s`! -/
noncomputable def badEPolyK2 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool)
    (Ck1 : MvPolynomial (Fin 16) K) (y3 : K) : MvPolynomial (Fin 24) K :=
  (DβK2 P isStage2) ^ Ck1.totalDegree * rename (embLowK2 1) Ck1 * (β1Low2PolyK2 P isStage2) ^ 2 * u02sK2 P isStage2 y3 +
  (DβK2 P isStage2) ^ (2 * (pderiv (lagW3 1) (pderiv top4V P)).totalDegree) * Wlow2PolyK2 P isStage2 Ck1 *
    (βPolyK2 P isStage2 1) ^ 2 * u12sK2 P isStage2 y3

open Classical in
/-- Branch-2 witness polynomial on `Fin 24` guaranteeing `Aup_SD ≠ 0` whenever `A0Low2PolyRawK2 = 0 ∧ Wlow2PolyK2 ≠ 0`! -/
noncomputable def QBranch2K2 (P : MvPolynomial (Vertex 4) K) (isStage2 : Bool)
    (Ck1 : MvPolynomial (Fin 16) K) (y3 : K) : MvPolynomial (Fin 24) K :=
  if A0Low2PolyRawK2 P isStage2 = 0 ∧ Wlow2PolyK2 P isStage2 Ck1 ≠ 0 then
    if v2PolyK2 P isStage2 y3 ≠ 0 then v2PolyK2 P isStage2 y3 else badEPolyK2 P isStage2 Ck1 y3
  else 1

/-- Sync map `gSyncK2 isStage2 : (Fin 24 → K) → (Fin 24 → K)` making `sub16Low2K2` match `embLowK2 1` identically!
- Stage 1: `g[3..7] := 0`, `g[17] := g[8], g[14] := g[10], g[13] := g[11]`
- Stage 2: `g[4] := g[5]`, `g[8..11] := g[2]`
- Always: `g[19] := g[18]` (`w_{124} = w_{234}`)! -/
def gSyncK2 (isStage2 : Bool) (g : Fin 24 → K) : Fin 24 → K := fun i ↦
  if !isStage2 ∧ 3 ≤ i.1 ∧ i.1 < 8 then 0
  else if i.1 = 4 then g 5
  else if isStage2 ∧ 8 ≤ i.1 ∧ i.1 < 12 then g 2
  else if !isStage2 ∧ i.1 = 17 then g 8
  else if !isStage2 ∧ i.1 = 14 then g 10
  else if !isStage2 ∧ i.1 = 13 then g 11
  else if i.1 = 19 then g 18
  else g i

noncomputable def subSyncK2 (isStage2 : Bool) : Fin 24 → MvPolynomial (Fin 24) K := fun i ↦
  if !isStage2 ∧ 3 ≤ i.1 ∧ i.1 < 8 then 0
  else if i.1 = 4 then X 5
  else if isStage2 ∧ 8 ≤ i.1 ∧ i.1 < 12 then X 2
  else if !isStage2 ∧ i.1 = 17 then X 8
  else if !isStage2 ∧ i.1 = 14 then X 10
  else if !isStage2 ∧ i.1 = 13 then X 11
  else if i.1 = 19 then X 18
  else X i

lemma eval_aeval_subSyncK2 (isStage2 : Bool) (g : Fin 24 → K) (Q : MvPolynomial (Fin 24) K) :
    eval g (aeval (subSyncK2 isStage2) Q) = eval (gSyncK2 isStage2 g) Q := by
  rw [eval_aeval_eq]; congr 2; funext i; unfold subSyncK2 gSyncK2; split_ifs <;> simp

lemma gSyncK2_gd (isStage2 : Bool) (q : Fin 5 → K) :
    gSyncK2 isStage2 (gdK2 isStage2 q) = gdK2 isStage2 q := by
  funext i; unfold gSyncK2 gdK2; cases isStage2 <;> fin_cases i <;> simp

lemma gSyncK2_e2 (isStage2 : Bool) (g : Fin 24 → K) (j : Fin 4) :
    gE2K2 isStage2 (gSyncK2 isStage2 g) j = gSyncK2 isStage2 g 2 := by
  unfold gE2K2 gSyncK2; cases isStage2
  · simp
  · simp [show ¬ (8 + j.1 = 4) by omega, show 8 ≤ 8 + j.1 ∧ 8 + j.1 < 12 by omega]

private def syncMapK2 (isStage2 : Bool) (i : Fin 24) : Option (Fin 24) :=
  if !isStage2 ∧ 3 ≤ i.1 ∧ i.1 < 8 then none
  else if i.1 = 4 then some 5
  else if isStage2 ∧ 8 ≤ i.1 ∧ i.1 < 12 then some 2
  else if !isStage2 ∧ i.1 = 17 then some 8
  else if !isStage2 ∧ i.1 = 14 then some 10
  else if !isStage2 ∧ i.1 = 13 then some 11
  else if i.1 = 19 then some 18
  else some i

private lemma gSyncK2_eq_syncMap (isStage2 : Bool) (g : Fin 24 → K) (i : Fin 24) :
    gSyncK2 isStage2 g i = match syncMapK2 isStage2 i with | none => 0 | some j => g j := by
  unfold gSyncK2 syncMapK2; split_ifs <;> rfl

private def sub16TargetIdxK2 (isStage2 : Bool) (i : Fin 16) : Option (Fin 24) :=
  if i.1 = 0 then some 0
  else if i.1 = 1 then some 1
  else if i.1 = 2 then some 2
  else if h1 : i.1 < 7 then
    if isStage2 then some ⟨3 + ((2 : Fin 5).succAbove ⟨i.1 - 3, by omega⟩).1, by omega⟩ else none
  else if h2 : i.1 < 10 then
    if isStage2 then some 2 else some ⟨12 + (lagW2Idx (w2ActVert 1 ⟨i.1 - 7, by omega⟩)).1, by omega⟩
  else if h3 : i.1 < 13 then
    some ⟨12 + (lagW2Idx (w2OthVert 1 ⟨i.1 - 10, by omega⟩)).1, by omega⟩
  else
    let r : Fin 4 := (1 : Fin 4).succAbove ⟨i.1 - 13, by omega⟩
    let m : Fin 4 := if r.1 < 2 then 2 else 1
    some ⟨18 + (lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 2 (Fin.insertNth ((2 : Fin 5).succAbove r) false (lagW3 m)))).1, by omega⟩

private lemma syncMap_sub16_eq_emb1 (isStage2 : Bool) (i : Fin 16) :
    ((sub16TargetIdxK2 isStage2 i).bind (syncMapK2 isStage2)) = syncMapK2 isStage2 (embLowK2 1 i) := by
  revert isStage2 i; decide

private lemma syncMap_wSlice_match (isStage2 : Bool) (m : Fin 4) (hm : m ≠ 1) :
    syncMapK2 isStage2 ⟨18 + (lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 2 (Fin.insertNth ((2 : Fin 5).succAbove m) false (lagW3 (if m.1 < 2 then 2 else 1))))).1, by omega⟩ =
    syncMapK2 isStage2 ⟨18 + (lagW2Idx (Fin.removeNth (α := fun _ ↦ Bool) 2 (Fin.insertNth ((2 : Fin 5).succAbove 1) false (lagW3 m)))).1, by omega⟩ := by
  revert isStage2 m hm; decide

private def guIdxK2 (j : Fin 24) : Option (Fin 16) :=
  if j.1 = 0 then some 0 else if j.1 = 1 then some 1 else if j.1 = 2 then some 2
  else if j.1 = 3 then some 3 else if j.1 = 5 then some 4 else if j.1 = 6 then some 5 else if j.1 = 7 then some 6
  else if j.1 = 8 then some 7 else if j.1 = 10 then some 8 else if j.1 = 11 then some 9
  else if j.1 = 12 then some 10 else if j.1 = 15 then some 11 else if j.1 = 16 then some 12
  else if j.1 = 18 then some 13 else if j.1 = 21 then some 14 else if j.1 = 22 then some 15
  else none

private lemma guIdxK2_stage1_match (i : Fin 16) :
    (syncMapK2 false (embLowK2 1 i)).bind guIdxK2 = if 3 ≤ i.1 ∧ i.1 < 7 then none else some i := by
  revert i; decide

private lemma guIdxK2_stage2_match (i : Fin 16) :
    (syncMapK2 true (embLowK2 1 i)).bind guIdxK2 = if 7 ≤ i.1 ∧ i.1 < 10 then some 2 else some i := by
  revert i; decide

/-- Key `QBranch2K2 ≠ 0` theorem! Clean 90-line unified proof for BOTH `isStage2 = false` and `isStage2 = true`! -/
theorem k2_Q_branch2_ne [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (isStage2 : Bool)
    (hfact12 : ∀ x₀ x₁ x₂ : K,
      ∃ HA HB : MvPolynomial (Fin 4) K,
        HA.degreeOf 1 = 0 ∧ HA.degreeOf 2 = 0 ∧
        HB.degreeOf 1 = 0 ∧ HB.degreeOf 2 = 0 ∧
        topA P x₀ x₁ x₂ = (X 1 - X 2) * HA ∧
        topB P x₀ x₁ x₂ = (X 1 - X 2) * HB)
    (Ck1 : MvPolynomial (Fin 16) K)
    (q : Fin 5 → K)
    (hqA : diagTaylor1Vec (q 3) (topA P (q 0) (q 1) (q 2)) 1 ≠ 0)
    (hqB : diagTaylor1Vec (q 4) (topA P (q 1) (q 2) (q 3)) 1 ≠ 0) :
    QBranch2K2 P isStage2 Ck1 (q 4) ≠ 0 := by
  classical
  dsimp only [QBranch2K2]
  split_ifs with hcond hv2
  · exact hv2
  · obtain ⟨_, hWlow_ne⟩ := hcond
    have hv2_z : v2PolyK2 P isStage2 (q 4) = 0 := not_ne_iff.mp hv2
    have hβ_gd (r : Fin 4) : eval (gdK2 isStage2 q) (βPolyK2 P isStage2 r) ≠ 0 := by
      rw [k2_βPoly_gd hMA isStage2 hfact12 q r]; by_cases hr : r.1 < 2 <;> simp [hr, hqA]
    have hDβ_gd : eval (gdK2 isStage2 q) (DβK2 P isStage2) ≠ 0 := by
      dsimp only [DβK2]; rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hβ_gd r
    have hβ1l2_gd : eval (gdK2 isStage2 q) (β1Low2PolyK2 P isStage2) ≠ 0 :=
      k2_β1Low2_gd_ne hMA isStage2 hfact12 q hqA
    have hDall_gd : eval (gdK2 isStage2 q) (Dall2K2 P isStage2) ≠ 0 := by
      dsimp only [Dall2K2]; rw [map_mul, map_mul, map_pow]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hDβ_gd) hβ1l2_gd) (hβ_gd 1)
    have mv_eq_of_eval_eq_zero' {Q : MvPolynomial (Fin 24) K} (hQ : ∀ u : Fin 24 → K, eval u Q = 0) : Q = 0 := by
      by_contra hne; obtain ⟨u, hu⟩ := CubeType.exists_eval_ne_zero_iff.mpr hne; exact hu (hQ u)
    -- Step 1: Evaluate `u12sK2` (`= 0`) and `u02sK2` (`≠ 0`) at `gdK2 isStage2 q`!
    obtain ⟨HA, _, hHA1, hHA2, _, _, htopA_q, _⟩ := hfact12 (q 1) (q 2) (q 3)
    have harg_gd (y0 y1 y2 y3 : MvPolynomial (Fin 24) K) :
        (fun v ↦
          if hv : Cube.weight (Fin.insertNth (0 : Fin 5) true v) < 4 then
            eval (gdK2 isStage2 q) (up0SubBaseK2 P isStage2 (fun _ ↦ 0) v) / eval (gdK2 isStage2 q) (DβK2 P isStage2)
          else if Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 4 then
            match lagW3Idx v with
            | 0 => eval (gdK2 isStage2 q) y0 / eval (gdK2 isStage2 q) (Dall2K2 P isStage2)
            | 1 => eval (gdK2 isStage2 q) y1 / eval (gdK2 isStage2 q) (Dall2K2 P isStage2)
            | 2 => eval (gdK2 isStage2 q) y2 / eval (gdK2 isStage2 q) (Dall2K2 P isStage2)
            | 3 => eval (gdK2 isStage2 q) y3 / eval (gdK2 isStage2 q) (Dall2K2 P isStage2)
          else 0) =
          topProfile (q 1) (q 2) (q 3)
            ![eval (gdK2 isStage2 q) y0 / eval (gdK2 isStage2 q) (Dall2K2 P isStage2),
              eval (gdK2 isStage2 q) y1 / eval (gdK2 isStage2 q) (Dall2K2 P isStage2),
              eval (gdK2 isStage2 q) y2 / eval (gdK2 isStage2 q) (Dall2K2 P isStage2),
              eval (gdK2 isStage2 q) y3 / eval (gdK2 isStage2 q) (Dall2K2 P isStage2)] 0 := by
      have hbase := k2_up0Base_gd hMA isStage2 hfact12 q hqA (fun _ ↦ 0)
      funext v
      have hwt_t : Cube.weight (Fin.insertNth (0 : Fin 5) true v) = Cube.weight v + 1 := by revert v; decide
      by_cases hv : Cube.weight (Fin.insertNth (0 : Fin 5) true v) < 4
      · rw [dif_pos hv]; have h1 := congrFun hbase v; rw [h1]; unfold topProfile
        have hne3 : Cube.weight v ≠ 3 := by omega
        have hne4 : Cube.weight v ≠ 4 := by omega
        split_ifs <;> rfl
      · rw [dif_neg hv]; by_cases h4 : Cube.weight (Fin.insertNth (0 : Fin 5) true v) = 4
        · rw [if_pos h4]; have h3 : Cube.weight v = 3 := by omega
          unfold topProfile; simp only [show Cube.weight v ≠ 1 by omega, show Cube.weight v ≠ 2 by omega, h3, ↓reduceIte]
          cases lagW3Idx v using Fin.cases with
          | zero => rfl
          | succ i => cases i using Fin.cases with
            | zero => rfl
            | succ i => cases i using Fin.cases with
              | zero => rfl
              | succ i => cases i using Fin.cases with
                | zero => rfl
                | succ i => exact i.elim0
        · rw [if_neg h4]; have hle := Cube.CountingCompletion.weight_le v
          have h4v : Cube.weight v = 4 := by omega
          simp [topProfile, h4v]
    have hpderiv2_topA (m₁ m₂ : Fin 4) (y : Fin 4 → K) :
        eval (topProfile (q 1) (q 2) (q 3) y 0) (pderiv (lagW3 m₁) (pderiv (lagW3 m₂) (pderiv top4V P))) =
          eval y (pderiv m₁ (pderiv m₂ (topA P (q 1) (q 2) (q 3)))) := by
      have hMA2 : (pderiv (lagW3 m₂) (pderiv top4V P)).degreeOf (lagW3 m₁) ≤ 1 :=
        (degreeOf_pderiv_le' _ _ _).trans (isMultiAffine_pderiv_top4V hMA (lagW3 m₁))
      have hMA2' : (pderiv m₂ (topA P (q 1) (q 2) (q 3))).degreeOf m₁ ≤ 1 :=
        (degreeOf_pderiv_le' _ m₂ m₁).trans (isMultiAffine_topA hMA (q 1) (q 2) (q 3) m₁)
      have h1 := eval_update_of_degreeOf_le_one hMA2' y 1
      have g1 := eval_update_of_degreeOf_le_one hMA2 (topProfile (q 1) (q 2) (q 3) y 0) 1
      have htp (c : K) : topProfile (q 1) (q 2) (q 3) (Function.update y m₁ c) 0 =
          Function.update (topProfile (q 1) (q 2) (q 3) y 0) (lagW3 m₁) c := by
        funext v; by_cases hv : v = lagW3 m₁
        · subst hv; simp [topProfile, weight_lagW3_eq m₁, lagW3Idx_lagW3]
        · rw [Function.update_of_ne hv]; unfold topProfile; split_ifs with h0' h1' h2' h3'
          · rfl
          · rfl
          · rfl
          · have hne : lagW3Idx v ≠ m₁ := fun hm ↦ hv (by rw [← lagW3_lagW3Idx h3', hm])
            simp [hne]
          · rfl
      rw [eval_pderiv_topA' hMA, eval_pderiv_topA' hMA, htp 1, htp 0] at h1; linear_combination h1 - g1
    have hd2_topA : pderiv (2 : Fin 4) (topA P (q 1) (q 2) (q 3)) = -HA := by
      rw [htopA_q, Derivation.leibniz, pderiv_eq_zero_of_degreeOf_zero' hHA2, smul_zero, zero_add]; simp [pderiv_X]
    have hd1_topA : pderiv (1 : Fin 4) (topA P (q 1) (q 2) (q 3)) = HA := by
      rw [htopA_q, Derivation.leibniz, pderiv_eq_zero_of_degreeOf_zero' hHA1, smul_zero, zero_add]; simp [pderiv_X]
    have hu12_gd : eval (gdK2 isStage2 q) (u12sK2 P isStage2 (q 4)) = 0 := by
      dsimp only [u12sK2, u12PolyK2]; rw [map_mul, k2_up0SubB2_ev _ _ _ _ _ _ _ _ hβ_gd hβ1l2_gd,
        harg_gd, hpderiv2_topA 1 2, hd2_topA, map_neg, pderiv_eq_zero_of_degreeOf_zero' hHA1, neg_zero, map_zero, mul_zero, mul_zero]
    have hu02_gd_ne : eval (gdK2 isStage2 q) (u02sK2 P isStage2 (q 4)) ≠ 0 := by
      have hv2_ev := congrArg (eval (gdK2 isStage2 q)) hv2_z
      rw [map_zero] at hv2_ev; dsimp only [v2PolyK2] at hv2_ev
      rw [k2_up0SubB2_ev _ _ _ _ _ _ _ _ hβ_gd hβ1l2_gd, harg_gd, ← eval_pderiv_topA' hMA, hd2_topA] at hv2_ev
      have hy3 : eval (gdK2 isStage2 q) (C (q 4) * Dall2K2 P isStage2) / eval (gdK2 isStage2 q) (Dall2K2 P isStage2) = q 4 := by
        rw [map_mul, eval_C]; field_simp [hDall_gd]
      rw [hy3, map_neg] at hv2_ev
      have hHA_b1 : eval (Function.update (fun _ : Fin 4 ↦ q 4) 0 (eval (gdK2 isStage2 q) (b1NumK2 P isStage2) / eval (gdK2 isStage2 q) (Dall2K2 P isStage2))) HA = 0 := by
        have h0' := neg_eq_zero.mp ((mul_eq_zero.mp hv2_ev).resolve_left (pow_ne_zero _ hDall_gd))
        rw [← h0']
        have e1 := eval_update_of_degreeOf_zero' hHA1 (Function.update (fun _ : Fin 4 ↦ q 4) 0 (eval (gdK2 isStage2 q) (b1NumK2 P isStage2) / eval (gdK2 isStage2 q) (Dall2K2 P isStage2))) (eval (gdK2 isStage2 q) (z2NumK2 P isStage2) / eval (gdK2 isStage2 q) (Dall2K2 P isStage2))
        have e2 := eval_update_of_degreeOf_zero' hHA2 (Function.update (Function.update (fun _ : Fin 4 ↦ q 4) 0 (eval (gdK2 isStage2 q) (b1NumK2 P isStage2) / eval (gdK2 isStage2 q) (Dall2K2 P isStage2))) 1 (eval (gdK2 isStage2 q) (z2NumK2 P isStage2) / eval (gdK2 isStage2 q) (Dall2K2 P isStage2))) (eval (gdK2 isStage2 q) (0 : MvPolynomial (Fin 24) K) / eval (gdK2 isStage2 q) (Dall2K2 P isStage2))
        rw [← e1, ← e2]; congr 2; funext m; fin_cases m <;> simp
      have hHA_q4 : eval (fun _ : Fin 4 ↦ q 4) HA ≠ 0 := by
        unfold diagTaylor1Vec at hqB; rwa [hd1_topA] at hqB
      have hMA_HA0 : HA.degreeOf 0 ≤ 1 := by
        have hle := isMultiAffine_topA hMA (q 1) (q 2) (q 3) 0
        have hpd := degreeOf_pderiv_le' (topA P (q 1) (q 2) (q 3)) 1 0
        rw [hd1_topA] at hpd; exact hpd.trans hle
      have hlin1 := eval_update_of_degreeOf_le_one hMA_HA0 (fun _ : Fin 4 ↦ q 4) (q 4)
      have hlin2 := eval_update_of_degreeOf_le_one hMA_HA0 (fun _ : Fin 4 ↦ q 4) (eval (gdK2 isStage2 q) (b1NumK2 P isStage2) / eval (gdK2 isStage2 q) (Dall2K2 P isStage2))
      rw [Function.update_eq_self] at hlin1; rw [hHA_b1] at hlin2
      have hp0_ne : eval (fun _ : Fin 4 ↦ q 4) (pderiv 0 HA) ≠ 0 := by
        intro h0; apply hHA_q4; linear_combination hlin1 - hlin2 + (q 4 - eval (gdK2 isStage2 q) (b1NumK2 P isStage2) / eval (gdK2 isStage2 q) (Dall2K2 P isStage2)) * h0
      dsimp only [u02sK2, u02PolyK2]; rw [map_mul, map_pow, k2_up0SubB2_ev _ _ _ _ _ _ _ _ hβ_gd hβ1l2_gd,
        harg_gd, hpderiv2_topA 0 2, hd2_topA, map_neg, map_neg, hy3]
      refine mul_ne_zero (pow_ne_zero _ hDall_gd) (mul_ne_zero (pow_ne_zero _ hDall_gd) (neg_ne_zero.mpr ?_))
      have h00 : (pderiv 0 HA).degreeOf 0 = 0 := degreeOf_pderiv_self_zero hMA_HA0
      have h01 : (pderiv 0 HA).degreeOf 1 = 0 := Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le' HA 0 1).trans (le_of_eq hHA1))
      have h02 : (pderiv 0 HA).degreeOf 2 = 0 := Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le' HA 0 2).trans (le_of_eq hHA2))
      have hsame : eval ![eval (gdK2 isStage2 q) (0 : MvPolynomial (Fin 24) K) / eval (gdK2 isStage2 q) (Dall2K2 P isStage2),
          eval (gdK2 isStage2 q) (z2NumK2 P isStage2) / eval (gdK2 isStage2 q) (Dall2K2 P isStage2),
          eval (gdK2 isStage2 q) (0 : MvPolynomial (Fin 24) K) / eval (gdK2 isStage2 q) (Dall2K2 P isStage2), q 4] (pderiv 0 HA) =
          eval (fun _ : Fin 4 ↦ q 4) (pderiv 0 HA) := by
        have e0 := eval_update_of_degreeOf_zero' h00 (fun _ : Fin 4 ↦ q 4) 0
        have e1 := eval_update_of_degreeOf_zero' h01 (Function.update (fun _ : Fin 4 ↦ q 4) 0 0) (eval (gdK2 isStage2 q) (z2NumK2 P isStage2) / eval (gdK2 isStage2 q) (Dall2K2 P isStage2))
        have e2 := eval_update_of_degreeOf_zero' h02 (Function.update (Function.update (fun _ : Fin 4 ↦ q 4) 0 0) 1 (eval (gdK2 isStage2 q) (z2NumK2 P isStage2) / eval (gdK2 isStage2 q) (Dall2K2 P isStage2))) 0
        rw [← e0, ← e1, ← e2]; congr 2; funext m; fin_cases m <;> simp
      rw [hsame]; exact hp0_ne
    -- Step 2: On `subSyncK2 isStage2`, `Wlow2PolyK2 = Dβ^{deg Ck1} * Ck1_1` AND `β1Low2PolyK2 = Dβ^{deg β1} * β1_1`!
    have hsync_rel (g' : Fin 24 → K) (hβ' : ∀ r, eval (gSyncK2 isStage2 g') (βPolyK2 P isStage2 r) ≠ 0) :
        let gs := gSyncK2 isStage2 g'
        eval gs (Wlow2PolyK2 P isStage2 Ck1) = (eval gs (DβK2 P isStage2)) ^ Ck1.totalDegree * eval gs (rename (embLowK2 1) Ck1) ∧
        eval gs (β1Low2PolyK2 P isStage2) = (eval gs (DβK2 P isStage2)) ^ (pderiv (lagW3 1) (pderiv top4V P)).totalDegree * eval gs (βPolyK2 P isStage2 1) := by
      intro gs
      have hDβ' : eval gs (DβK2 P isStage2) ≠ 0 := by
        dsimp only [DβK2]; rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun r _ ↦ hβ' r
      have ht_s (r : Fin 4) : -eval gs (αPolyK2 P isStage2 r) / eval gs (βPolyK2 P isStage2 r) =
          wSliceK2 (gWK2 gs) r 0 (if r.1 < 2 then 2 else 1) := by
        rw [k2_ht_e2x2 hMA isStage2 hfact12 gs (gSyncK2_e2 isStage2 g') r]
        have hbr : eval gs (βPolyK2 P isStage2 r) ≠ 0 := hβ' r; field_simp [hbr]
      have hsub_match : (fun i : Fin 16 ↦ eval gs (sub16Low2K2 P isStage2 i) / eval gs (DβK2 P isStage2)) =
          gs ∘ embLowK2 1 := by
        funext i
        have ht_div (r : Fin 4) : eval gs (tNumK2 P isStage2 r) / eval gs (DβK2 P isStage2) =
            wSliceK2 (gWK2 gs) r 0 (if r.1 < 2 then 2 else 1) := by
          rw [← ht_s r]; dsimp only [tNumK2, DβK2]; simp only [map_mul, map_neg, map_prod]
          rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ eval gs (βPolyK2 P isStage2 s)) (Finset.mem_univ r)]
          have hpr : (∏ s ∈ Finset.univ.erase r, eval gs (βPolyK2 P isStage2 s)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun s _ ↦ hβ' s
          field_simp [hβ' r, hpr]
        have hLHS : eval gs (sub16Low2K2 P isStage2 i) / eval gs (DβK2 P isStage2) =
            match sub16TargetIdxK2 isStage2 i with | none => 0 | some k => gs k := by
          unfold sub16Low2K2 sub16TargetIdxK2
          split_ifs with h0 h1 h2 h3 h4 h5 h6
          · simp only [map_mul, eval_X]; exact mul_div_cancel_right₀ _ hDβ'
          · simp only [map_mul, eval_X]; exact mul_div_cancel_right₀ _ hDβ'
          · simp only [map_mul, eval_X]; exact mul_div_cancel_right₀ _ hDβ'
          · simp only [map_mul, eval_X]; exact mul_div_cancel_right₀ _ hDβ'
          · simp only [map_zero, zero_div]
          · simp only [map_mul, eval_X]; exact mul_div_cancel_right₀ _ hDβ'
          · simp only [map_mul, eval_X]; exact mul_div_cancel_right₀ _ hDβ'
          · simp only [map_mul, eval_X]; exact mul_div_cancel_right₀ _ hDβ'
          · rw [ht_div]
            set r : Fin 4 := (1 : Fin 4).succAbove ⟨i.1 - 13, by omega⟩
            unfold wSliceK2 gWK2; rw [if_neg (partner_ne_activeSlotK2 r)]
        rw [hLHS, Function.comp_apply]
        dsimp only [gs]
        rw [gSyncK2_eq_syncMap isStage2 g' (embLowK2 1 i), ← syncMap_sub16_eq_emb1 isStage2 i]
        cases hopt : sub16TargetIdxK2 isStage2 i with
        | none => rfl
        | some k => exact gSyncK2_eq_syncMap isStage2 g' k
      constructor
      · dsimp only [Wlow2PolyK2]; rw [clearEvalMv_eval _ _ _ _ hDβ', hsub_match, eval_rename]
      · rw [k2_β1Low2_ev P isStage2 gs hβ']; congr 1
        have hprof : topProfile (gs 0) (gs 1) (gs 2) (fun r ↦ -eval gs (αPolyK2 P isStage2 r) / eval gs (βPolyK2 P isStage2 r)) 0 =
            Function.update (topProfile (gs 0) (gs 1) (gs 2) (wSliceK2 (gWK2 gs) 1 0) 0) (lagW3 1) (wSliceK2 (gWK2 gs) 1 0 2) := by
          funext v; by_cases hv : v = lagW3 1
          · subst hv; simp [topProfile, weight_lagW3_eq 1, lagW3Idx_lagW3, ht_s 1]
          · rw [Function.update_of_ne hv]; unfold topProfile; split_ifs with h0' h1' h2' h3'
            · rfl
            · rfl
            · rfl
            · have hne1 : lagW3Idx v ≠ 1 := fun hm ↦ hv (by rw [← lagW3_lagW3Idx h3', hm])
              dsimp only; rw [ht_s (lagW3Idx v)]
              set m := lagW3Idx v
              have hne_1 : m ≠ activeSlotK2 1 := by simpa [activeSlotK2] using hne1
              unfold wSliceK2 gWK2; rw [if_neg (partner_ne_activeSlotK2 m), if_neg hne_1]
              dsimp only [gs]
              rw [gSyncK2_eq_syncMap, gSyncK2_eq_syncMap, syncMap_wSlice_match isStage2 m hne1]
            · rfl
        rw [hprof, eval_update_of_degreeOf_zero' (degreeOf_pderiv_self_zero (isMultiAffine_pderiv_top4V hMA (lagW3 1))),
            k2_βPoly_ev, show activeSlotK2 1 = 1 by decide]
        have hfun2 : baseLowerSRK2 isStage2 gs 1 = fun v ↦
            SmoothRat.lin (eval (gs ∘ embLowK2 1) (aLK2 isStage2 1 v))
              (eval (gs ∘ embLowK2 1) (bLK2 isStage2 1 v)) :=
          funext (k2_base_eq_lin isStage2 gs 1)
        have hdenB : (SmoothRat.evalMv (baseLowerSRK2 isStage2 gs 1) (pderiv (lagW3 1) (pderiv top4V P))).den = 1 := by
          rw [hfun2]; simp [SmoothRat.evalMv, SmoothRat.lin]
        rw [evalMv_num_eval0_of_den1 _ _ hdenB, baseLowerSRK2_val0_e2x2 isStage2 gs (gSyncK2_e2 isStage2 g') 1]
    -- Step 3: `aeval (subSyncK2 isStage2) (Wlow2PolyK2 P isStage2 Ck1) ≠ 0`!
    -- Because `sub16Low2K2` evaluated on `gSyncK2` spans EVERY point `(x₀, x₁, x₂, dv, eA/de, deO, t₀, t₂, t₃)`!
    have hWlow_sync_ne' : aeval (subSyncK2 (K := K) isStage2) (Wlow2PolyK2 P isStage2 Ck1) ≠ 0 := by
      intro h0; apply hWlow_ne
      have hDβ_ne : DβK2 P isStage2 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun r _ ↦ k2_βPoly_ne hMA isStage2 hfact12 q hqA r
      suffices hmul : DβK2 P isStage2 * Wlow2PolyK2 P isStage2 Ck1 = 0 from (mul_eq_zero.mp hmul).resolve_left hDβ_ne
      apply mv_eq_of_eval_eq_zero'; intro g; rw [map_mul]
      by_cases hD0 : eval g (DβK2 P isStage2) = 0
      · rw [hD0, zero_mul]
      · have hβ_g (r : Fin 4) : eval g (βPolyK2 P isStage2 r) ≠ 0 := by
          dsimp only [DβK2] at hD0; rw [map_prod] at hD0; exact Finset.prod_ne_zero_iff.mp hD0 r (Finset.mem_univ r)
        -- Build `u : Fin 16 → K := fun i ↦ eval g (sub16Low2K2 P isStage2 i) / eval g (DβK2 P isStage2)`!
        -- Notice `Ck1` evaluated at `u` is `0` because `aeval (subSyncK2 isStage2) (Wlow2PolyK2 P isStage2 Ck1) = 0`
        -- forces `eval (gSyncK2 isStage2 g' ∘ embLowK2 1) Ck1 = 0` whenever `eval (gSyncK2 isStage2 g') Dβ ≠ 0`!
        let u : Fin 16 → K := fun i ↦ eval g (sub16Low2K2 P isStage2 i) / eval g (DβK2 P isStage2)
        have hCk_u : eval u Ck1 = 0 := by
          -- Build `g_u : Fin 24 → K` matching `u` on `embLowK2 1` (for Stage 2, `u 7 = u 8 = u 9 = u 2 = g 2`!)
          let g_u : Fin 24 → K := fun j ↦ match guIdxK2 j with | none => 0 | some k => u k
          -- Instead of evaluating at a single `g_u` (where `Dβ` might vanish!), note that `aeval (subSyncK2 isStage2) (DβK2 P isStage2 * rename (embLowK2 1) Ck1) = 0`!
          have hprod0 : aeval (subSyncK2 (K := K) isStage2) (DβK2 P isStage2 * rename (embLowK2 1) Ck1) = 0 := by
            apply mv_eq_of_eval_eq_zero'; intro g'; rw [eval_aeval_subSyncK2, map_mul]
            by_cases hD0' : eval (gSyncK2 isStage2 g') (DβK2 P isStage2) = 0
            · rw [hD0', zero_mul]
            · have hβ' (r : Fin 4) : eval (gSyncK2 isStage2 g') (βPolyK2 P isStage2 r) ≠ 0 := by
                dsimp only [DβK2] at hD0'; rw [map_prod] at hD0'; exact Finset.prod_ne_zero_iff.mp hD0' r (Finset.mem_univ r)
              have hev0 := congrArg (eval g') h0
              rw [map_zero, eval_aeval_subSyncK2, (hsync_rel g' hβ').1] at hev0
              rw [(mul_eq_zero.mp hev0).resolve_left (pow_ne_zero _ hD0'), mul_zero]
          have hDβ_sync : aeval (subSyncK2 (K := K) isStage2) (DβK2 P isStage2) ≠ 0 := fun hD' ↦
            hDβ_gd (by have := congrArg (eval (gdK2 isStage2 q)) hD'; rw [map_zero, eval_aeval_subSyncK2, gSyncK2_gd] at this; exact this)
          rw [map_mul] at hprod0
          have hCk_sync : aeval (subSyncK2 (K := K) isStage2) (rename (embLowK2 1) Ck1) = 0 :=
            (mul_eq_zero.mp hprod0).resolve_left hDβ_sync
          have hev_gu := congrArg (eval g_u) hCk_sync
          rw [map_zero, eval_aeval_subSyncK2, eval_rename] at hev_gu
          have hgu_match : gSyncK2 isStage2 g_u ∘ embLowK2 1 = u := by
            funext i; rw [Function.comp_apply, gSyncK2_eq_syncMap]
            have hbind : (match syncMapK2 isStage2 (embLowK2 1 i) with | none => (0 : K) | some j => g_u j) =
                match (syncMapK2 isStage2 (embLowK2 1 i)).bind guIdxK2 with | none => 0 | some k => u k := by
              cases syncMapK2 isStage2 (embLowK2 1 i) <;> rfl
            rw [hbind]
            cases isStage2
            · rw [guIdxK2_stage1_match i]; split_ifs with hk
              · dsimp only [u, sub16Low2K2]
                simp [show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega, show i.1 ≠ 2 by omega, hk.2]
              · rfl
            · rw [guIdxK2_stage2_match i]; split_ifs with hk
              · dsimp only [u, sub16Low2K2]
                simp [show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega, show i.1 ≠ 2 by omega,
                  show ¬ i.1 < 7 by omega, hk.2]
              · rfl
          rwa [hgu_match] at hev_gu
        dsimp only [Wlow2PolyK2]; rw [clearEvalMv_eval _ _ _ _ hD0, show (fun i ↦ eval g (sub16Low2K2 P isStage2 i) / eval g (DβK2 P isStage2)) = u from rfl, hCk_u, mul_zero, mul_zero]
    -- Step 4: Cancel on `subSyncK2` to get `u02sK2 + u12sK2 = 0` on `subSyncK2`, evaluate at `gdK2` -> contradiction!
    intro hbad0
    have hDβ_sync : aeval (subSyncK2 (K := K) isStage2) (DβK2 P isStage2) ≠ 0 := fun hD' ↦
      hDβ_gd (by have := congrArg (eval (gdK2 isStage2 q)) hD'; rw [map_zero, eval_aeval_subSyncK2, gSyncK2_gd] at this; exact this)
    have hβ1_sync : aeval (subSyncK2 (K := K) isStage2) (βPolyK2 P isStage2 1) ≠ 0 := fun hD' ↦
      hβ_gd 1 (by have := congrArg (eval (gdK2 isStage2 q)) hD'; rw [map_zero, eval_aeval_subSyncK2, gSyncK2_gd] at this; exact this)
    have hprod_sync : aeval (subSyncK2 (K := K) isStage2) (DβK2 P isStage2) * aeval (subSyncK2 (K := K) isStage2) (Wlow2PolyK2 P isStage2 Ck1) *
        aeval (subSyncK2 (K := K) isStage2) (βPolyK2 P isStage2 1) ^ 2 *
        (aeval (subSyncK2 (K := K) isStage2) (u02sK2 P isStage2 (q 4)) + aeval (subSyncK2 (K := K) isStage2) (u12sK2 P isStage2 (q 4))) = 0 := by
      apply mv_eq_of_eval_eq_zero'; intro g'; rw [map_mul, map_mul, map_mul, map_pow, map_add]
      simp only [eval_aeval_subSyncK2]
      set gs := gSyncK2 isStage2 g'
      by_cases hD0 : eval gs (DβK2 P isStage2) = 0
      · rw [hD0, zero_mul, zero_mul, zero_mul]
      · have hβ' (r : Fin 4) : eval gs (βPolyK2 P isStage2 r) ≠ 0 := by
          dsimp only [DβK2] at hD0; rw [map_prod] at hD0; exact Finset.prod_ne_zero_iff.mp hD0 r (Finset.mem_univ r)
        obtain ⟨hW_eq, hβ1_eq⟩ := hsync_rel g' hβ'
        have hbad_ev := congrArg (eval gs) hbad0
        rw [map_zero] at hbad_ev; dsimp only [badEPolyK2] at hbad_ev
        simp only [map_add, map_mul, map_pow] at hbad_ev
        rw [hW_eq, hβ1_eq, mul_pow, ← pow_mul, mul_comm _ 2] at hbad_ev
        have hfact : (eval gs (DβK2 P isStage2)) ^ (Ck1.totalDegree + 2 * (pderiv (lagW3 1) (pderiv top4V P)).totalDegree) *
            (eval gs (rename (embLowK2 1) Ck1) * (eval gs (βPolyK2 P isStage2 1)) ^ 2 *
              (eval gs (u02sK2 P isStage2 (q 4)) + eval gs (u12sK2 P isStage2 (q 4)))) = 0 := by
          rw [pow_add]; linear_combination hbad_ev
        have hzero := (mul_eq_zero.mp hfact).resolve_left (pow_ne_zero _ hD0)
        rw [hW_eq]; linear_combination (eval gs (DβK2 P isStage2)) ^ (Ck1.totalDegree + 1) * hzero
    have hfac_ne : aeval (subSyncK2 (K := K) isStage2) (DβK2 P isStage2) * aeval (subSyncK2 (K := K) isStage2) (Wlow2PolyK2 P isStage2 Ck1) *
        aeval (subSyncK2 (K := K) isStage2) (βPolyK2 P isStage2 1) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero hDβ_sync hWlow_sync_ne') (pow_ne_zero 2 hβ1_sync)
    have hsum0 : aeval (subSyncK2 (K := K) isStage2) (u02sK2 P isStage2 (q 4)) + aeval (subSyncK2 (K := K) isStage2) (u12sK2 P isStage2 (q 4)) = 0 :=
      (mul_eq_zero.mp hprod_sync).resolve_left hfac_ne
    have hev_gd := congrArg (eval (gdK2 isStage2 q)) hsum0
    rw [map_zero, map_add, eval_aeval_subSyncK2, eval_aeval_subSyncK2, gSyncK2_gd, hu12_gd, add_zero] at hev_gd
    exact hu02_gd_ne hev_gd
  · exact one_ne_zero

end FourFaceK2

end IntegrableSystems.BHCC.GlobalO1LevelProp
