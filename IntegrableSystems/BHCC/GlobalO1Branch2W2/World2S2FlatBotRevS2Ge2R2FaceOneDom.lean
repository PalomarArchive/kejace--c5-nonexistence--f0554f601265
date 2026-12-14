module

/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2R2X0Cascade
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2R2FiveFaceModel
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2AllW3Base
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2BotTopDisc

/-!
# (D1) for face `1`: the open input `FaceOneDom` (objective LO-1)

`World2S2FlatBotRevS2Ge2R2X0Cascade` excludes DPV at `r ≥ 2` modulo two open Props,
`FourFaceRatio` (P2') and `FaceOneDom` (D1 for face `1`). This file proves `FaceOneDom R x`
from three explicit nonvanishing facts about `R` at `x`.

## The argument (LO-1, triangular substitution, done pointwise)

The 15 non-top coordinates of `F_1 = polePathVt R x η t 1` are
* the 11 slots `v` of weight `≤ 2`: `F_1(v) = η_{ins(1, v)}`, a free variable;
* the 4 slots `lagW3 k` of weight `3`, with missing coordinate `m = missCoord (ins(1, lagW3 k))`:
  `F_1(v) = T_m(η) - Dr(η⁽ᵐ⁾) / (α (α t + C_m(η)))`, which depends on `η` only through the lower
  face `η⁽ᵐ⁾ = lowEta η m` (and on `t`).

Each coordinate gets a *private* source variable: `η_{ins(1,v)}` for a free slot, `t` for the slot
`m = 0`, and `η_M` with `M = ins(1, false, lagW3 k)` (false exactly at `1` and `m`) for the slots
`m = 2, 3, 4`. In the order (`m = 4, 3, 2, 0`, then the free slots) no coordinate involves the
private variable of an earlier one (`M m' = true` for `m' ∉ {1, m}`, and the free slots do not see
`t`). The engine `dense_chain` then shows algebraic independence: varying the private variable of
coordinate `j` with the later coordinates fixed, the value of `F_j` (a ratio `N/D` of polynomials
on a line) takes infinitely many values, as soon as `N(y) D(y') ≠ N(y') D(y)` for the shifted point
`y'` (a nonzero polynomial condition). The engine is a coefficient argument with
`MvPolynomial.finSuccEquiv`; no Jacobian criterion or field theory is needed.

The nonvanishing of the separation polynomials needs exactly:
* `α(x) ≠ 0`;
* `drP R x 0 ≠ 0` (`Dr(z_0) ≢ 0`; the slot `m = 0` uses `∂_t`: its separation polynomial is
  `-α² Dr(z_0)`);
* for `k = 1, 2, 3` (`m = 2, 3, 4`): `τ_k := tauUp R b (Pi.single M 1) 1 (lagW3 k) ≠ 0`, the
  coefficient of the private variable `η_M` in the first-order upper displacement `T_m`
  (`ζ_{l_q} ≠ 0` of LO-1; it is the coefficient of `t²` in the separation polynomial, up to
  `-2 α⁴`).

## For DPV polynomials

With `R = complementPoly Q`, `tauUp_layB_lagW3_eq_w23` gives `τ_k = -G_{l_1}(X) / A(x)` for all three
`k` (`G_{l_1} = ∂_{lagW3 1} R` at the split profile), and `Dr` does not involve `X_top`, so
`drP R x 0 ≠ 0 ⇔ Dr ≠ 0`. At generic `x`: `α, A ≠ 0` always, `Dr ≠ 0` iff the order is exactly
`r = 2` (`exists_nonzero_poly_homogPartBT_globalMinOrder`), and `G_{l_1}(X) ≠ 0` iff
`clearedGradX R (lagW3 1) ≠ 0`, i.e. `1 ∈ T` for the cell `W3SuppEq Q T`. For `r ≥ 3`, `Dr = 0`
and the slot `m = 0` needs another private variable; that case is not treated here.

## Main results

* `dense_chain`: the triangular substitution engine.
* `faceOneDom_of_ne_zero`: `α(x) ≠ 0`, `drP R x 0 ≠ 0`, `τ_1, τ_2, τ_3 ≠ 0` give `FaceOneDom R x`.
* `faceOneDom_of_dpv`, `exists_generic_faceOneDom_of_dpv`: (D1) for face `1` of a DPV polynomial
  at `r = 2` with `clearedGradX R (lagW3 1) ≠ 0`, at generic `x`.
* `false_of_dpvR2_fourFaceRatio_of_gradL1`, `false_of_dpvR2_cell123_fourFaceRatio`: DPV at `r = 2`
  (in particular in the cell `W3SuppEq Q {1,2,3}`) is excluded if `FourFaceRatio` (P2') holds at
  generic `x`; `FaceOneDom` is no longer an input.
-/

@[expose] public section

noncomputable section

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

/-! ### The triangular substitution engine -/

section Engine

variable {σ : Type*} [DecidableEq σ]

/-- The restriction of `f` to the line through `y` in the direction of the variable `a`. -/
def lineRestr (f : MvPolynomial σ K) (y : σ → K) (a : σ) : Polynomial K :=
  aeval (fun b ↦ if b = a then Polynomial.X else Polynomial.C (y b)) f

theorem eval_lineRestr (f : MvPolynomial σ K) (y : σ → K) (a : σ) (u : K) :
    (lineRestr f y a).eval u = eval (update y a u) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [lineRestr]
  | add p q hp hq =>
    rw [show lineRestr (p + q) y a = lineRestr p y a + lineRestr q y a from map_add _ _ _,
      Polynomial.eval_add, hp, hq, map_add]
  | mul_X p b hp =>
    rw [show lineRestr (p * X b) y a = lineRestr p y a *
        (if b = a then Polynomial.X else Polynomial.C (y b)) by simp [lineRestr],
      Polynomial.eval_mul, hp, map_mul, eval_X]
    by_cases hb : b = a
    · subst hb; simp
    · simp [hb]

/-- Off the zero set of a nonzero line restriction, the parameters on a line form an infinite
set. -/
theorem infinite_setOf_eval_update_ne_zero [Infinite K] {E : MvPolynomial σ K} {y : σ → K}
    (hy : eval y E ≠ 0) (a : σ) : {u : K | eval (update y a u) E ≠ 0}.Infinite := by
  have hne : lineRestr E y a ≠ 0 := by
    intro h0
    apply hy
    have := eval_lineRestr E y a (y a)
    rw [h0, Polynomial.eval_zero, update_eq_self] at this
    exact this.symm
  have hfin := Polynomial.finite_setOfPred_isRoot hne
  have : {u : K | eval (update y a u) E ≠ 0} = {u | Polynomial.IsRoot (lineRestr E y a) u}ᶜ := by
    ext u
    simp [Polynomial.IsRoot, eval_lineRestr]
  rw [this]
  exact hfin.infinite_compl

/-- On a line through a separating point, a ratio `N / D` takes each value finitely often. -/
theorem finite_fiber_ratio [Infinite K] {E N D : MvPolynomial σ K} {f : (σ → K) → K} {a : σ}
    (hND : ∀ y, eval y E ≠ 0 → eval y D ≠ 0 ∧ f y = eval y N / eval y D) {y : σ → K}
    (hsep : eval y N * eval (update y a (y a + 1)) D ≠ eval (update y a (y a + 1)) N * eval y D)
    (c : K) : {u : K | eval (update y a u) E ≠ 0 ∧ f (update y a u) = c}.Finite := by
  have hq : lineRestr (N - C c * D) y a ≠ 0 := by
    intro h0
    have h1 := eval_lineRestr (N - C c * D) y a (y a)
    have h2 := eval_lineRestr (N - C c * D) y a (y a + 1)
    rw [h0, Polynomial.eval_zero] at h1 h2
    rw [update_eq_self] at h1
    simp only [map_sub, map_mul, eval_C] at h1 h2
    apply hsep
    linear_combination (eval y D) * h2 - eval (update y a (y a + 1)) D * h1
  refine (Polynomial.finite_setOfPred_isRoot hq).subset fun u hu ↦ ?_
  obtain ⟨hE, hf⟩ := hu
  obtain ⟨hD, hf'⟩ := hND _ hE
  show Polynomial.IsRoot _ u
  rw [Polynomial.IsRoot, eval_lineRestr, map_sub, map_mul, eval_C]
  rw [hf', div_eq_iff hD] at hf
  rw [hf, sub_self]

/-- **The triangular substitution engine.** Let `f j` (`j : Fin n`) be functions of the source
point `y`, each equal to a ratio `N j / D j` off the zero set of `E`, with a private variable
`x j`: no later coordinate `f i` (`i > j`) depends on `x j`, and `N j / D j` is not constant along
the `x j`-line at any point off `E = 0` (the shifted-point inequality `hsep`). Then the `f j` are
algebraically independent on `{E ≠ 0}`: a polynomial vanishing at `(f j y)_j` for every `y` with
`E(y) ≠ 0` is zero. -/
theorem dense_chain [Infinite K] (n : ℕ) (f : Fin n → (σ → K) → K)
    (N D : Fin n → MvPolynomial σ K) (x : Fin n → σ) (E : MvPolynomial σ K)
    (hE : ∃ y, eval y E ≠ 0)
    (hND : ∀ j y, eval y E ≠ 0 → eval y (D j) ≠ 0 ∧ f j y = eval y (N j) / eval y (D j))
    (hsep : ∀ j y, eval y E ≠ 0 → eval y (N j) * eval (update y (x j) (y (x j) + 1)) (D j) ≠
      eval (update y (x j) (y (x j) + 1)) (N j) * eval y (D j))
    (hind : ∀ j i, j < i → ∀ y u, f i (update y (x j) u) = f i y)
    (P : MvPolynomial (Fin n) K) (hP : ∀ y, eval y E ≠ 0 → eval (fun i ↦ f i y) P = 0) :
    P = 0 := by
  induction n with
  | zero =>
    obtain ⟨y, hy⟩ := hE
    refine MvPolynomial.funext fun z ↦ ?_
    rw [map_zero, Subsingleton.elim z (fun i ↦ f i y)]
    exact hP y hy
  | succ n ih =>
    set g : Fin n → (σ → K) → K := fun i ↦ f i.succ
    have hfy : ∀ y, (fun i ↦ f i y) = Fin.cons (f 0 y) (fun i ↦ g i y) := fun y ↦
      (Fin.cons_self_tail _).symm
    -- the restriction of `P` to the fibre of the later coordinates at `y` vanishes
    have hfib : ∀ y, eval y E ≠ 0 →
        Polynomial.map (eval fun i ↦ g i y) (finSuccEquiv K n P) = 0 := by
      intro y hy
      apply Polynomial.eq_zero_of_infinite_isRoot
      set U := {u : K | eval (update y (x 0) u) E ≠ 0}
      have hU : U.Infinite := infinite_setOf_eval_update_ne_zero hy (x 0)
      have himg : (fun u ↦ f 0 (update y (x 0) u)) '' U ⊆
          {z | Polynomial.IsRoot (Polynomial.map (eval fun i ↦ g i y) (finSuccEquiv K n P)) z} := by
        rintro _ ⟨u, hu, rfl⟩
        have hg : (fun i ↦ g i (update y (x 0) u)) = fun i ↦ g i y :=
          funext fun i ↦ hind 0 i.succ (Fin.succ_pos i) y u
        have := hP _ hu
        rw [hfy, eval_eq_eval_mv_eval', hg] at this
        exact this
      refine Set.Infinite.mono himg fun hfin ↦ hU ?_
      have hcover : U ⊆ ⋃ c ∈ (fun u ↦ f 0 (update y (x 0) u)) '' U,
          {u : K | eval (update y (x 0) u) E ≠ 0 ∧ f 0 (update y (x 0) u) = c} := by
        intro u hu
        exact Set.mem_biUnion (Set.mem_image_of_mem _ hu) ⟨hu, rfl⟩
      exact (hfin.biUnion fun c _ ↦ finite_fiber_ratio (hND 0) (hsep 0 y hy) c).subset hcover
    have hcoeff : ∀ k, (finSuccEquiv K n P).coeff k = 0 := by
      intro k
      refine ih g (fun i : Fin n ↦ N i.succ) (fun i : Fin n ↦ D i.succ) (fun i : Fin n ↦ x i.succ)
        (fun (j : Fin n) y hy ↦ hND j.succ y hy) (fun (j : Fin n) y hy ↦ hsep j.succ y hy)
        (fun (j i : Fin n) hji y u ↦ hind j.succ i.succ (Fin.succ_lt_succ_iff.mpr hji) y u) _
        fun y hy ↦ ?_
      have := congrArg (fun p : Polynomial K ↦ p.coeff k) (hfib y hy)
      simpa [Polynomial.coeff_map] using this
    have h0 : finSuccEquiv K n P = 0 := Polynomial.ext fun k ↦ by rw [hcoeff, Polynomial.coeff_zero]
    exact (finSuccEquiv K n).injective (h0.trans (map_zero _).symm)

end Engine

/-! ### Finite facts about the slots of face `1` -/

/-- The missing coordinate of the upper slot `v` of face `1`. -/
abbrev foMiss (v : Vertex 4) : Fin 5 := missCoord (Fin.insertNth 1 true v)

theorem weight_insertNth_one_lt (v : Vertex 4) (hv : v ≠ top4V) (h3 : Cube.weight v ≠ 3) :
    Cube.weight (Fin.insertNth 1 true v : Vertex 5) < 4 := by
  revert v; decide

theorem weight_insertNth_one_eq (v : Vertex 4) (h3 : Cube.weight v = 3) :
    Cube.weight (Fin.insertNth 1 true v : Vertex 5) = 4 := by
  revert v; decide

theorem exists_lagW3_of_weight (v : Vertex 4) (h3 : Cube.weight v = 3) : ∃ k, v = lagW3 k := by
  revert v; decide

/-- The private source variable of the slot `v` of face `1`: `t` for the slot `m = 0`,
`η_{ins(1, false, v)}` (false exactly at `1` and `m`) for the other weight-3 slots, and the
coordinate itself `η_{ins(1, true, v)}` for the free slots. -/
def foVar (v : Vertex 4) : PoleSrc :=
  if Cube.weight v = 3 then
    if foMiss v = 0 then none else some (Fin.insertNth 1 false v)
  else some (Fin.insertNth 1 true v)

/-- The order of the 15 coordinates: the weight-3 slots `m = 4, 3, 2, 0`, then the free slots. -/
def foOrd : Fin 15 → Vertex 4 :=
  ![lagW3 3, lagW3 2, lagW3 1, lagW3 0,
    ![false, false, false, false],
    ![true, false, false, false], ![false, true, false, false],
    ![false, false, true, false], ![false, false, false, true],
    ![true, true, false, false], ![true, false, true, false], ![true, false, false, true],
    ![false, true, true, false], ![false, true, false, true], ![false, false, true, true]]

/-- Compatibility of the private variable of `w` with the coordinate `v`: the coordinate `v` does
not involve it. -/
def foCompat (w v : Vertex 4) : Bool :=
  if Cube.weight v = 3 then
    match foVar w with
    | some S => S (foMiss v)
    | none => false
  else foVar w != some (Fin.insertNth 1 true v)

theorem foCompat_ord : ∀ j i : Fin 15, j < i → foCompat (foOrd j) (foOrd i) = true := by
  decide

theorem foOrd_ne_top : ∀ i : Fin 15, foOrd i ≠ top4V := by decide

theorem foOrd_injective : Injective foOrd := by
  intro i j h
  revert i j
  decide

theorem foOrd_surj : ∀ v : Vertex 4, v ≠ top4V → ∃ i, foOrd i = v := by decide

theorem foVar_lagW3_zero : foVar (lagW3 0) = none := by decide

theorem foVar_lagW3 (k : Fin 4) (hk : k ≠ 0) :
    foVar (lagW3 k) = some (Fin.insertNth 1 false (lagW3 k)) := by
  revert k; decide

theorem weight_lagW3 (k : Fin 4) : Cube.weight (lagW3 k) = 3 := by revert k; decide

theorem foMiss_lagW3_zero : foMiss (lagW3 0) = 0 := by decide

theorem insertNth_one_false_lagW3_foMiss (k : Fin 4) (hk : k ≠ 0) :
    (Fin.insertNth 1 false (lagW3 k) : Vertex 5) (foMiss (lagW3 k)) = false := by
  revert k; decide

/-! ### The coordinates of face `1` -/

theorem lowEta_update_of_true {η : Vertex 5 → K} {S : Vertex 5} {m : Fin 5} (hS : S m = true)
    (u : K) : lowEta (update η S u) m = lowEta η m := by
  funext w
  unfold lowEta
  split_ifs
  · rfl
  · rw [update_of_ne]
    rintro rfl
    simp at hS

theorem polePathVt_one_free (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (η : Vertex 5 → K)
    (t : K) {v : Vertex 4} (hv : v ≠ top4V) (h3 : Cube.weight v ≠ 3) :
    polePathVt R x η t 1 v = η (Fin.insertNth 1 true v) := by
  unfold polePathVt tauUp
  rw [ite_eq_left (weight_insertNth_one_lt v hv h3), ite_eq_right h3, add_zero]

/-- The `r = 2` correction term `Dr` (order-2 part of `botTopDisc R` at the mid point). -/
abbrev drForm (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : MvPolynomial (Vertex 4) K :=
  homogPartBT 2 (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))

theorem polePathVt_one_wt3 (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (η : Vertex 5 → K)
    (t : K) {v : Vertex 4} (h3 : Cube.weight v = 3) :
    polePathVt R x η t 1 v = tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η 1 v -
      eval (lowEta η (foMiss v)) (drForm R x) /
        (eval (midTriple x) (allDegAlpha R) * (eval (midTriple x) (allDegAlpha R) * t +
          poleCForm R (xShift0 R x 0) (foMiss v) η)) := by
  unfold polePathVt
  rw [ite_eq_left h3]
  ring

theorem tauUp_one_congr (R : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    {η η' : Vertex 5 → K} {v : Vertex 4} (h3 : Cube.weight v = 3)
    (h : lowEta η (missCoord (Fin.insertNth 1 true v)) =
      lowEta η' (missCoord (Fin.insertNth 1 true v))) :
    tauUp R b η 1 v = tauUp R b η' 1 v := by
  have h4 := weight_insertNth_one_eq v h3
  have h4' : ¬ Cube.weight (Fin.insertNth 1 true v : Vertex 5) < 4 := by omega
  unfold tauUp offM offN
  rw [ite_eq_right h4', ite_eq_right h4', ite_eq_left h4, ite_eq_left h4, h]

theorem poleCForm_congr (R : MvPolynomial (Vertex 4) K) (xp : Fin 4 → K) {η η' : Vertex 5 → K}
    {m : Fin 5} (h : lowEta η m = lowEta η' m) : poleCForm R xp m η = poleCForm R xp m η' := by
  unfold poleCForm
  rw [h]

theorem polePathVt_one_congr (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    {η η' : Vertex 5 → K} (t : K) {v : Vertex 4} (h3 : Cube.weight v = 3)
    (h : lowEta η (foMiss v) = lowEta η' (foMiss v)) :
    polePathVt R x η t 1 v = polePathVt R x η' t 1 v := by
  rw [polePathVt_one_wt3 R x η t h3, polePathVt_one_wt3 R x η' t h3, tauUp_one_congr R _ h3 h,
    poleCForm_congr R _ h, h]

/-! ### The ratio model and the separation polynomials -/

/-- Numerator of the slot `v` of face `1`. -/
def foN (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (v : Vertex 4) : MvPolynomial PoleSrc K :=
  if Cube.weight v = 3 then
    C (eval (midTriple x) (allDegAlpha R)) * poleLP R x (foMiss v) *
        tauUpP R (layB (x 0) (x 1) (x 2) (x 3)) 1 v - drP R x (foMiss v)
  else X (some (Fin.insertNth 1 true v))

/-- Denominator of the slot `v` of face `1`. -/
def foD (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (v : Vertex 4) : MvPolynomial PoleSrc K :=
  if Cube.weight v = 3 then C (eval (midTriple x) (allDegAlpha R)) * poleLP R x (foMiss v) else 1

/-- Shift of the source variable `a` by `1`. -/
def shiftVar (a : PoleSrc) : MvPolynomial PoleSrc K →ₐ[K] MvPolynomial PoleSrc K :=
  aeval (update X a (X a + 1))

theorem eval_shiftVar (y : PoleSrc → K) (a : PoleSrc) (f : MvPolynomial PoleSrc K) :
    eval y (shiftVar a f) = eval (update y a (y a + 1)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [shiftVar]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p b hp =>
    rw [map_mul, map_mul, hp, map_mul, eval_X]
    simp only [shiftVar, aeval_X]
    by_cases hb : b = a
    · subst hb; simp
    · simp [hb]

/-- The separation polynomial `N(y) D(y') - N(y') D(y)` (`y'`: private variable shifted by
`1`). -/
def foSep (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (v : Vertex 4) :
    MvPolynomial PoleSrc K :=
  foN R x v * shiftVar (foVar v) (foD R x v) - shiftVar (foVar v) (foN R x v) * foD R x v

/-- The genericity polynomial of the face-`1` argument. -/
def foE (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : MvPolynomial PoleSrc K :=
  fiveDen R x * ∏ k : Fin 4, foSep R x (lagW3 k)

theorem eval_foN_wt3 (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) {v : Vertex 4}
    (h3 : Cube.weight v = 3) (y : PoleSrc → K) :
    eval y (foN R x v) = eval (midTriple x) (allDegAlpha R) *
        (eval (midTriple x) (allDegAlpha R) * y none +
          poleCForm R (xShift0 R x 0) (foMiss v) (fun S ↦ y (some S))) *
        tauUp R (layB (x 0) (x 1) (x 2) (x 3)) (fun S ↦ y (some S)) 1 v -
      eval (lowEta (fun S ↦ y (some S)) (foMiss v)) (drForm R x) := by
  rw [foN, ite_eq_left h3, map_sub, map_mul, map_mul, eval_C, eval_poleLP, eval_tauUpP, eval_drP]

theorem eval_foD_wt3 (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) {v : Vertex 4}
    (h3 : Cube.weight v = 3) (y : PoleSrc → K) :
    eval y (foD R x v) = eval (midTriple x) (allDegAlpha R) *
        (eval (midTriple x) (allDegAlpha R) * y none +
          poleCForm R (xShift0 R x 0) (foMiss v) (fun S ↦ y (some S))) := by
  rw [foD, ite_eq_left h3, map_mul, eval_C, eval_poleLP]

omit [Field K] in
theorem eta_update_none (y : PoleSrc → K) (u : K) :
    (fun S ↦ update y none u (some S)) = fun S ↦ y (some S) :=
  funext fun S ↦ update_of_ne (Option.some_ne_none S) _ _

omit [Field K] in
theorem eta_update_some (y : PoleSrc → K) (S₀ : Vertex 5) (u : K) :
    (fun S ↦ update y (some S₀) u (some S)) = update (fun S ↦ y (some S)) S₀ u := by
  funext S
  by_cases h : S = S₀
  · subst h; simp
  · rw [update_of_ne h, update_of_ne (by simpa using h)]

/-- The slot `m = 0`: its separation polynomial is `-α² Dr(z_0) ≠ 0`. -/
theorem foSep_lagW3_zero_ne_zero [Infinite K] {R : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha R) ≠ 0) (hDr : drP R x 0 ≠ 0) :
    foSep R x (lagW3 0) ≠ 0 := by
  intro h0
  obtain ⟨y, hy⟩ : ∃ y, MvPolynomial.eval y (drP R x 0) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hDr (MvPolynomial.funext fun y ↦ by rw [hcon y, map_zero])
  have h := congrArg (MvPolynomial.eval y) h0
  have h3 := weight_lagW3 (0 : Fin 4)
  rw [foSep, foVar_lagW3_zero, map_zero, map_sub, map_mul, map_mul, eval_shiftVar,
    eval_shiftVar, eval_foN_wt3 R x h3, eval_foN_wt3 R x h3, eval_foD_wt3 R x h3,
    eval_foD_wt3 R x h3, eta_update_none, update_self, foMiss_lagW3_zero] at h
  rw [eval_drP] at hy
  set α := eval (midTriple x) (allDegAlpha R)
  apply hy
  have hα2 : α * α ≠ 0 := mul_ne_zero hα hα
  apply (mul_right_injective₀ hα2)
  simp only [mul_zero]
  linear_combination -h

/-- The slots `m = 2, 3, 4`: the coefficient of `t²` in the separation polynomial along
`η = 0, η_M = 0 → 1` is `-α⁴ τ_k`. -/
theorem foSep_lagW3_ne_zero [CharZero K] {R : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha R) ≠ 0) {k : Fin 4} (hk : k ≠ 0)
    (hτ : tauUp R (layB (x 0) (x 1) (x 2) (x 3)) (Pi.single (Fin.insertNth 1 false (lagW3 k)) 1)
      1 (lagW3 k) ≠ 0) :
    foSep R x (lagW3 k) ≠ 0 := by
  intro h0
  have h3 := weight_lagW3 k
  set M : Vertex 5 := Fin.insertNth 1 false (lagW3 k)
  set yt : K → PoleSrc → K := fun t o ↦ o.elim t fun _ ↦ 0
  have hη0 : ∀ t, (fun S ↦ yt t (some S)) = fun _ ↦ 0 := fun t ↦ rfl
  have hη1 : ∀ t, (fun S ↦ update (yt t) (some M) (yt t (some M) + 1) (some S)) =
      Pi.single M 1 := by
    intro t
    rw [show yt t (some M) = 0 from rfl, zero_add, eta_update_some, hη0]
    funext S
    by_cases h : S = M
    · subst h; simp
    · simp [h]
  have hnone : ∀ t, update (yt t) (some M) (yt t (some M) + 1) none = t := fun t ↦ rfl
  have hC0 : poleCForm R (xShift0 R x 0) (foMiss (lagW3 k)) (fun _ ↦ 0) = 0 := by
    simp [poleCForm, lowEta]
  have key : ∀ t : K, eval (yt t) (foSep R x (lagW3 k)) = 0 := fun t ↦ by rw [h0, map_zero]
  set α := eval (midTriple x) (allDegAlpha R)
  set τ := tauUp R (layB (x 0) (x 1) (x 2) (x 3)) (Pi.single M 1) 1 (lagW3 k)
  set π := poleCForm R (xShift0 R x 0) (foMiss (lagW3 k)) (Pi.single M 1)
  set d₀ := eval (lowEta (fun _ ↦ (0 : K)) (foMiss (lagW3 k))) (drForm R x)
  set d₁ := eval (lowEta (Pi.single M (1 : K)) (foMiss (lagW3 k))) (drForm R x)
  have hval : ∀ t : K, eval (yt t) (foSep R x (lagW3 k)) =
      (α * (α * t + 0) * 0 - d₀) * (α * (α * t + π)) -
        (α * (α * t + π) * τ - d₁) * (α * (α * t + 0)) := by
    intro t
    rw [foSep, foVar_lagW3 k hk, map_sub, map_mul, map_mul, eval_shiftVar, eval_shiftVar,
      eval_foN_wt3 R x h3, eval_foN_wt3 R x h3, eval_foD_wt3 R x h3, eval_foD_wt3 R x h3,
      hη1, hη0, hnone, hC0, tauUp_zero]
    rfl
  have e0 := (hval 0).symm.trans (key 0)
  have e1 := (hval 1).symm.trans (key 1)
  have e2 := (hval 2).symm.trans (key 2)
  have : (2 : K) * (α ^ 4 * τ) = 0 := by linear_combination -(e0 - 2 * e1 + e2)
  rcases mul_eq_zero.mp this with h2 | h2
  · exact two_ne_zero h2
  · exact hτ (by simpa [hα] using h2)

/-! ### (D1) for face `1` -/

/-- **(D1) for face `1` (LO-1).** If `α(x) ≠ 0`, `Dr(z_0) ≢ 0` (`drP R x 0 ≠ 0`) and, for
`k = 1, 2, 3`, the coefficient `τ_k` of the private variable `η_M` (`M = ins(1, false, lagW3 k)`)
in the first-order upper displacement at the slot `lagW3 k` of face `1` is nonzero, then the 15
non-top coordinates of `F_1 = polePathVt R x η t 1` are algebraically independent on the good
parameters: `FaceOneDom R x`. -/
theorem faceOneDom_of_ne_zero [CharZero K] {R : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha R) ≠ 0) (hDr : drP R x 0 ≠ 0)
    (hτ : ∀ k : Fin 4, k ≠ 0 → tauUp R (layB (x 0) (x 1) (x 2) (x 3))
      (Pi.single (Fin.insertNth 1 false (lagW3 k)) 1) 1 (lagW3 k) ≠ 0) :
    FaceOneDom R x := by
  classical
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hsep0 : ∀ k : Fin 4, foSep R x (lagW3 k) ≠ 0 := by
    intro k
    by_cases hk : k = 0
    · subst hk; exact foSep_lagW3_zero_ne_zero hα hDr
    · exact foSep_lagW3_ne_zero hα hk (hτ k hk)
  have hE : foE R x ≠ 0 :=
    mul_ne_zero (fiveDen_ne_zero hα) (Finset.prod_ne_zero_iff.2 fun k _ ↦ hsep0 k)
  have hEy : ∃ y, MvPolynomial.eval y (foE R x) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hE (MvPolynomial.funext fun y ↦ by rw [hcon y, map_zero])
  have hgood : ∀ y, MvPolynomial.eval y (foE R x) ≠ 0 → ∀ m,
      MvPolynomial.eval (midTriple x) (allDegAlpha R) * y none +
        poleCForm R (xShift0 R x 0) m (fun S ↦ y (some S)) ≠ 0 := by
    intro y hy m hm
    apply hy
    rw [← eval_poleLP] at hm
    rw [foE, map_mul, fiveDen, map_prod, Finset.prod_eq_zero (Finset.mem_univ m) hm, zero_mul]
  have hsepy : ∀ y, MvPolynomial.eval y (foE R x) ≠ 0 → ∀ k,
      MvPolynomial.eval y (foSep R x (lagW3 k)) ≠ 0 := by
    intro y hy k hk
    apply hy
    rw [foE, map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ k) hk, mul_zero]
  set f : Fin 15 → (PoleSrc → K) → K :=
    fun i y ↦ polePathVt R x (fun S ↦ y (some S)) (y none) 1 (foOrd i) with hf
  have hND : ∀ j y, MvPolynomial.eval y (foE R x) ≠ 0 →
      MvPolynomial.eval y (foD R x (foOrd j)) ≠ 0 ∧
        f j y = MvPolynomial.eval y (foN R x (foOrd j)) /
          MvPolynomial.eval y (foD R x (foOrd j)) := by
    intro j y hy
    by_cases h3 : Cube.weight (foOrd j) = 3
    · have hW := hgood y hy (foMiss (foOrd j))
      have hD : MvPolynomial.eval y (foD R x (foOrd j)) ≠ 0 := by
        rw [eval_foD_wt3 R x h3]; exact mul_ne_zero hα hW
      refine ⟨hD, ?_⟩
      rw [eq_div_iff hD, hf]
      simp only
      rw [polePathVt_one_wt3 R x _ _ h3, eval_foN_wt3 R x h3, eval_foD_wt3 R x h3]
      field_simp
    · rw [foD, foN, ite_eq_right h3, ite_eq_right h3, map_one, div_one, eval_X, hf]
      exact ⟨one_ne_zero, polePathVt_one_free R x _ _ (foOrd_ne_top j) h3⟩
  have hsep : ∀ j y, MvPolynomial.eval y (foE R x) ≠ 0 →
      MvPolynomial.eval y (foN R x (foOrd j)) *
          MvPolynomial.eval (update y (foVar (foOrd j)) (y (foVar (foOrd j)) + 1))
            (foD R x (foOrd j)) ≠
        MvPolynomial.eval (update y (foVar (foOrd j)) (y (foVar (foOrd j)) + 1))
            (foN R x (foOrd j)) * MvPolynomial.eval y (foD R x (foOrd j)) := by
    intro j y hy
    by_cases h3 : Cube.weight (foOrd j) = 3
    · obtain ⟨k, hk⟩ := exists_lagW3_of_weight _ h3
      have := hsepy y hy k
      rw [← hk, foSep, map_sub, map_mul, map_mul, eval_shiftVar, eval_shiftVar] at this
      exact sub_ne_zero.mp this
    · rw [foN, foD, foVar, ite_eq_right h3, ite_eq_right h3, ite_eq_right h3]
      simp
  have hind : ∀ j i : Fin 15, j < i → ∀ y u,
      f i (update y (foVar (foOrd j)) u) = f i y := by
    intro j i hji y u
    have hc := foCompat_ord j i hji
    unfold foCompat at hc
    rw [hf]
    simp only
    by_cases h3 : Cube.weight (foOrd i) = 3
    · rw [ite_eq_left h3] at hc
      cases hvar : foVar (foOrd j) with
      | none => rw [hvar] at hc; exact absurd hc (by simp)
      | some S =>
        rw [hvar] at hc
        rw [eta_update_some, update_of_ne (Option.some_ne_none S).symm]
        exact polePathVt_one_congr R x _ h3 (lowEta_update_of_true hc u)
    · rw [ite_eq_right h3] at hc
      have hne : foVar (foOrd j) ≠ some (Fin.insertNth 1 true (foOrd i)) := by simpa using hc
      rw [polePathVt_one_free R x _ _ (foOrd_ne_top i) h3,
        polePathVt_one_free R x _ _ (foOrd_ne_top i) h3]
      exact update_of_ne (Ne.symm hne) _ _
  have hdense := dense_chain 15 f (fun i ↦ foN R x (foOrd i)) (fun i ↦ foD R x (foOrd i))
    (fun i ↦ foVar (foOrd i)) (foE R x) hEy hND hsep hind
  intro P hP hvan
  rw [supported_eq_range_rename] at hP
  obtain ⟨P₀, hP₀'⟩ := hP
  replace hP₀' : rename ((↑) : nonTop4 → Vertex 4) P₀ = P := hP₀'
  subst hP₀'
  let e : Fin 15 ≃ nonTop4 := Equiv.ofBijective (fun i ↦ ⟨foOrd i, foOrd_ne_top i⟩)
    ⟨fun i j h ↦ foOrd_injective (congrArg Subtype.val h), fun w ↦
      let ⟨i, hi⟩ := foOrd_surj w.1 w.2; ⟨i, Subtype.ext hi⟩⟩
  have he : ∀ w, foOrd (e.symm w) = w.1 := fun w ↦ congrArg Subtype.val (e.apply_symm_apply w)
  have hQ := hdense (rename e.symm P₀) fun y hy ↦ by
    have hg : PolePathGood R x (fun S ↦ y (some S)) (y none) := hgood y hy
    have := hvan _ _ hg
    rw [eval_rename] at this ⊢
    convert this using 3
    funext w
    simp only [comp_apply, hf, he]
  have hP₀ : P₀ = rename e (rename e.symm P₀) := by
    rw [rename_rename, Equiv.self_comp_symm, rename_id_apply]
  rw [hP₀, hQ, map_zero, map_zero]

/-! ### The nonvanishing inputs for DPV polynomials -/

theorem drForm_degreeOf_top {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R)
    (x : Fin 4 → K) : (drForm R x).degreeOf top4V = 0 := by
  have hD : (botTopDisc R).degreeOf top4V = 0 := by
    unfold botTopDisc
    refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le top4V _ _).trans (max_le ?_ ?_))
    · exact (degreeOf_mul_le top4V _ _).trans
        (by rw [(botTopC11_deg_bot_top hMA).2, (botTopC00_deg_bot_top R).2])
    · exact (degreeOf_mul_le top4V _ _).trans
        (by rw [(botTopC10_deg_bot_top hMA).2, (botTopC01_deg_bot_top hMA).2])
  exact Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le _ _ _).trans
    ((degreeOf_shiftPolyBT_le _ _ _).trans hD.le))

/-- `Dr(z_0) ≢ 0` from `Dr ≢ 0`: `Dr` does not involve `X_top`, and `z_0 = lowEtaP 0` is an
injective renaming on the other variables. -/
theorem drP_zero_ne_zero {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R) {x : Fin 4 → K}
    (hne : drForm R x ≠ 0) : drP R x 0 ≠ 0 := by
  set g : Vertex 4 → PoleSrc := fun v ↦ some (Fin.insertNth 0 false v)
  have hg : Injective g := by
    intro v w h
    funext i
    have := congrFun (Option.some_injective _ h) ((0 : Fin 5).succAbove i)
    simpa [Fin.insertNth_apply_succAbove] using this
  have heq : drP R x 0 = rename g (drForm R x) := by
    rw [drP, aeval_def, eval₂_eq_of_degreeOf_zero_bt _ (drForm_degreeOf_top hMA x)
      (g := fun v ↦ X (g v)) fun w hw ↦ by simp [lowEtaP, hw, g]]
    have hren : (aeval (fun v ↦ (X (g v) : MvPolynomial PoleSrc K)) :
        MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial PoleSrc K) = rename g :=
      MvPolynomial.algHom_ext fun v ↦ by simp
    rw [← hren, aeval_def]
  rw [heq]
  exact fun h0 ↦ hne (rename_injective g hg (h0.trans (map_zero _).symm))

theorem insertNth_w2V_ne_private : ∀ k : Fin 4, k ≠ 0 → ∀ r : Fin 6,
    (Fin.insertNth ((1 : Fin 5).succAbove k) false (w2V r) : Vertex 5) ≠
      Fin.insertNth 1 false (lagW3 k) := by decide

theorem insertNth_lagW3_ne_private : ∀ k : Fin 4, k ≠ 0 → ∀ p : Fin 4, p ≠ 1 →
    (Fin.insertNth ((1 : Fin 5).succAbove k) false (lagW3 p) : Vertex 5) ≠
      Fin.insertNth 1 false (lagW3 k) := by decide

theorem insertNth_lagW3_one_eq_private : ∀ k : Fin 4, k ≠ 0 →
    (Fin.insertNth ((1 : Fin 5).succAbove k) false (lagW3 1) : Vertex 5) =
      Fin.insertNth 1 false (lagW3 k) := by decide

/-- **The private coefficients `τ_k` for DPV.** For `k = 1, 2, 3`, the coefficient of
`η_{ins(1, false, lagW3 k)}` at the slot `lagW3 k` of face `1` is `-G_{l_1}(X) / A(x)`, where
`G_{l_1}(X) = ∂_{lagW3 1} R` at the split profile (the same for all three `k`). -/
theorem tauUp_single_lagW3_layB {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hΔ : allDegDisc Q = 0)
    (hvanQ : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    {x : Fin 4 → K}
    (hαR : MvPolynomial.eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0)
    (hAR : MvPolynomial.eval x (allDegA (complementPoly Q)) ≠ 0) {k : Fin 4} (hk : k ≠ 0) :
    tauUp (complementPoly Q) (layB (x 0) (x 1) (x 2) (x 3))
        (Pi.single (Fin.insertNth 1 false (lagW3 k)) 1) 1 (lagW3 k) =
      -MvPolynomial.eval (splitProfX (complementPoly Q) x) (pderiv (lagW3 1) (complementPoly Q)) /
        MvPolynomial.eval x (allDegA (complementPoly Q)) := by
  have h := tauUp_layB_lagW3_eq_w23 hMA hΔ hvanQ hαR hAR
    (Pi.single (Fin.insertNth 1 false (lagW3 k)) 1) 1 k
  simp only at h
  rw [h, Finset.sum_eq_zero fun r _ ↦ by
      rw [Pi.single_eq_of_ne (insertNth_w2V_ne_private k hk r), mul_zero],
    zero_add, Finset.sum_eq_single (1 : Fin 4) (fun p _ hp ↦ by
      rw [Pi.single_eq_of_ne (insertNth_lagW3_ne_private k hk p hp), mul_zero])
      (fun h1 ↦ absurd (Finset.mem_univ _) h1),
    insertNth_lagW3_one_eq_private k hk, Pi.single_eq_same, mul_one]

/-- **(D1) for face `1` of a DPV polynomial at a point `x`.** With `R = complementPoly Q`:
`α(x) ≠ 0`, `A(x) ≠ 0`, `Dr ≠ 0` at `x` (order exactly `2`), and `G_{l_1}(X) ≠ 0` give
`FaceOneDom R x`. -/
theorem faceOneDom_of_dpv [IsAlgClosed K] [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (h : DoublePoleVanishData Q) {x : Fin 4 → K}
    (hαR : MvPolynomial.eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0)
    (hAR : MvPolynomial.eval x (allDegA (complementPoly Q)) ≠ 0)
    (hDr : drForm (complementPoly Q) x ≠ 0)
    (hG : MvPolynomial.eval (splitProfX (complementPoly Q) x)
      (pderiv (lagW3 1) (complementPoly Q)) ≠ 0) :
    FaceOneDom (complementPoly Q) x := by
  have hMAQ : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hMAR : IsMultiAffine (complementPoly Q) := (dpvCandR h).multiAffine
  refine faceOneDom_of_ne_zero hαR (drP_zero_ne_zero hMAR hDr) fun k hk ↦ ?_
  rw [tauUp_single_lagW3_layB hMAQ h.hΔ h.hvanQ hαR hAR hk]
  exact div_ne_zero (neg_ne_zero.mpr hG) hAR

/-- **(D1) for face `1` at generic `x`, for DPV at `r = 2` with `G_{l_1} ≢ 0`.** If
`globalMinOrderBT = 2` and `clearedGradX R (lagW3 1) ≠ 0` (`R = complementPoly Q`; this holds in
the cell `W3SuppEq Q T` whenever `1 ∈ T`), then `FaceOneDom R x` holds off the zero set of a
nonzero polynomial. -/
theorem exists_generic_faceOneDom_of_dpv [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hr : globalMinOrderBT (dpvCandR h) = 2)
    (hG : clearedGradX (complementPoly Q) (lagW3 1) ≠ 0) :
    ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, MvPolynomial.eval x F ≠ 0 →
      FaceOneDom (complementPoly Q) x := by
  classical
  set R := complementPoly Q
  obtain ⟨D, hD, hDm⟩ := exists_nonzero_poly_homogPartBT_globalMinOrder (dpvCandR h)
  have hαR : allDegAlpha R ≠ 0 := allDegAlpha_rev_ne_aw3 h.hα
  have hren : ∀ {P : MvPolynomial (Fin 3) K}, P ≠ 0 → rename Fin.succ P ≠ 0 := fun hP h0 ↦
    hP (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  refine ⟨rename Fin.succ (allDegAlpha R) * allDegA R * clearedGradX R (lagW3 1) *
      rename Fin.succ D,
    mul_ne_zero (mul_ne_zero (mul_ne_zero (hren hαR) (dpv_allDegA_ne_zero h)) hG) (hren hD),
    fun x hx ↦ ?_⟩
  have hmx : x ∘ Fin.succ = midTriple x := by funext i; fin_cases i <;> rfl
  simp only [map_mul, eval_rename, hmx, mul_ne_zero_iff] at hx
  obtain ⟨⟨⟨hαx, hAx⟩, hGx⟩, hDx⟩ := hx
  rw [eval_clearedGradX R (lagW3 1) x hαx] at hGx
  have hDr := hDm _ hDx
  rw [hr] at hDr
  exact faceOneDom_of_dpv h hαx hAx hDr (right_ne_zero_of_mul hGx)

/-- **DPV at `r = 2` with `G_{l_1} ≢ 0`, modulo FourFaceRatio only.** `FaceOneDom` is discharged
by `exists_generic_faceOneDom_of_dpv`; the only open input left in
`false_of_dpvR2_fourFaceRatio` is `FourFaceRatio` (P2') at generic `x`. -/
theorem false_of_dpvR2_fourFaceRatio_of_gradL1 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hr : globalMinOrderBT (dpvCandR h) = 2)
    (hG : clearedGradX (complementPoly Q) (lagW3 1) ≠ 0)
    (hgen : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, MvPolynomial.eval x F ≠ 0 →
      ∀ a : ℕ, IsLeadingOrderBT (oneStepProfY (complementPoly Q) x 0)
          (pderiv top4V (complementPoly Q)) a →
        FourFaceRatio (complementPoly Q) x
          (homogPartBT a (shiftPolyBT (oneStepProfY (complementPoly Q) x 0)
            (pderiv top4V (complementPoly Q)))) a) :
    False := by
  obtain ⟨F₁, hF₁, hF₁x⟩ := exists_generic_faceOneDom_of_dpv h hr hG
  obtain ⟨F₂, hF₂, hF₂x⟩ := hgen
  refine false_of_dpvR2_fourFaceRatio h hr.ge ⟨F₁ * F₂, mul_ne_zero hF₁ hF₂, fun x hx ↦ ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hx
  exact ⟨hF₁x x hx.1, hF₂x x hx.2⟩

/-- **Cell `{1,2,3}` at `r = 2`, modulo FourFaceRatio only.** In the cell `W3SuppEq Q {1,2,3}`
(`1 ∈ T`, so `G_{l_1} ≢ 0`), a DPV polynomial with `globalMinOrderBT = 2` does not exist if
`FourFaceRatio` (P2') holds at generic `x`. -/
theorem false_of_dpvR2_cell123_fourFaceRatio [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {1, 2, 3})
    (hr : globalMinOrderBT (dpvCandR h) = 2)
    (hgen : ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, MvPolynomial.eval x F ≠ 0 →
      ∀ a : ℕ, IsLeadingOrderBT (oneStepProfY (complementPoly Q) x 0)
          (pderiv top4V (complementPoly Q)) a →
        FourFaceRatio (complementPoly Q) x
          (homogPartBT a (shiftPolyBT (oneStepProfY (complementPoly Q) x 0)
            (pderiv top4V (complementPoly Q)))) a) :
    False :=
  false_of_dpvR2_fourFaceRatio_of_gradL1 h hr ((hT 1).mpr (by decide)) hgen

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
