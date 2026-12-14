/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3BottomInfinity
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2R2FaceOneDom
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2SPACells
public import IntegrableSystems.BHCC.B3aForm

/-!
# Cell `{1,2,3}`, `r ≥ 3`, bottom at infinity: dominance (LO-123-DOM) and the private-bottom
closure (LO-123-SIGMA)

Objectives LO-123-DOM and LO-123-SIGMA of `scripts/cas/o1-dpv123-r3/results/LEAN-OBJECTIVES.md`,
for the inputs `InfFaceDominant` and `InfCommonField` of Theorem C∞
(`World2S2FlatBotRevS2Ge3BottomInfinity`).

## Lower faces at infinity are `c10`, `c11`

For `Q = polyFn R` with `R` multiaffine, `lowerBInf4 Q m` and `lowerAInf4 Q m` evaluate at `a` to
`c10 = botTopC10 R` and `c11 = botTopC11 R` at the values `lowZ a m` of lower face `m`
(`eval_lowerBInf4_polyFn`, `eval_lowerAInf4_polyFn`). So `ttInf4 = -c10 / c11` on lower face `m`.

## LO-123-DOM

The coordinate of `Ψ_i` at the weight-three slot `lagW3 k` is `tt_m` with `m = i.succAbove k`. Its
private source variable is the initial value at the 5-cube vertex `ins(i, false, lagW3 k)` (zeros
exactly at `i` and `m`): it is the slot `lagW3 (spaDualIdx i k)` of lower face `m`, and it enters no
other coordinate of `Ψ_i`. Along this variable `tt_m` is a Möbius function with determinant the
Wronskian `ttWr R w = ∂_w c10 · c11 - c10 · ∂_w c11`, `w = lagW3 (spaDualIdx i k)`. At the layered
point `midProf m₀`, `ttWr R w = -α² · offPoleGrad R m₀ w` (`eval_midProf_ttWr`). The triangular
engine `dense_chain` then gives dominance (`infFaceDominant_of_offPoleGrad`). For a DPV polynomial
in the cell `W3SuppEq Q {1,2,3}` with `r ≥ 2`, `spaDualIdx i k ∈ {1,2,3}` for `i ≥ 2`, and the
off-pole gradients there are nonzero at a generic layered point
(`offPoleGrad_ne_zero_of_eval_clearedGradX_ne_zero`): `infFaceDominant_of_w3SuppEq_123`.

## LO-123-SIGMA

The 5-cube vertex `e_i = ins(i, true, ∅)` is the bottom slot of `Ψ_i`, and in a lower face `m ≠ i`
it is the vertex `sigW i m` (a weight-one vertex: `singV 3` for `i = 4`). If `ttWr R (sigW i m) = 0`
for every `m ≠ i` (the lower tops `tt_m` do not depend on `X_{sigW i m}`), varying `a(e_i)` moves
only the bottom slot of `Ψ_i` and no coordinate of `Ψ_j`, `j ≠ i`. A line argument and dominance of
`Ψ_i` (after clearing denominators, `exists_clear`) show that every common ratio `N / D` is
independent of `X_bot`: `infCommonField_of_ttWr_eq_zero`.

## The polynomial condition

`ttWr R w = 0` says that `-c10 / c11` does not depend on `X_w`. Writing `c = c|_{X_w = 0} + X_w ∂_w c`,
`ttWr_eq` gives `ttWr R w = ∂_w c10 · c11|_{X_w=0} - c10|_{X_w=0} · ∂_w c11`; in particular
`ttWr R w = 0` whenever neither `c10` nor `c11` involves `X_w` (`ttWr_eq_zero_of_degreeOf`).

## Main results

* `infFaceDominant_of_offPoleGrad`, `infFaceDominant_of_w3SuppEq_123` (**LO-123-DOM**).
* `infCommonField_of_ttWr_eq_zero` (**LO-123-SIGMA**, any face `i`).
* `false_of_dpv_cell123_ttWr_face4`, `false_of_dpv_cell123_ttWr_face2`,
  `false_of_dpv_cell123_ttWr_face3`, `false_of_dpv_cell123_ttWr_cases`: a DPV polynomial in the cell `{1,2,3}` with `r ≥ 2` whose
  lower tops do not depend on `singV 3` (resp. `singV 1, singV 2`; `singV 2, singV 3`) does not
  exist.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

variable {K : Type*} [Field K]

local notation "𝓡" => MvPolynomial (InitialVertex 4) K

/-! ### 1. Finite facts -/

theorem c123_weight_insertNth_false (m : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth m false v : Vertex 5) = Cube.weight v := by
  revert m v; decide

theorem c123_weight_insertNth_true (m : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth m true v : Vertex 5) = Cube.weight v + 1 := by
  revert m v; decide

theorem c123_insertNth_false_lt (m : Fin 5) (v : Vertex 4) (hv : v ≠ top4V) :
    Cube.weight (Fin.insertNth m false v : Vertex 5) < 4 := by
  revert m v; decide

theorem c123_insertNth_false_top (m : Fin 5) :
    ¬ Cube.weight (Fin.insertNth m false top4V : Vertex 5) < 4 := by
  revert m; decide

theorem c123_insertNth_true_lt (i : Fin 5) (v : Vertex 4) (hv : v ≠ top4V)
    (h3 : Cube.weight v ≠ 3) : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by
  revert i v; decide

theorem c123_insertNth_inj (m : Fin 5) (b : Bool) (v w : Vertex 4)
    (h : (Fin.insertNth m b v : Vertex 5) = Fin.insertNth m b w) : v = w := by
  funext q
  have := congrFun h (m.succAbove q)
  simpa [Fin.insertNth_apply_succAbove] using this

theorem c123_missCoord_lagW3 (i : Fin 5) (k : Fin 4) :
    missCoord (Fin.insertNth i true (lagW3 k) : Vertex 5) = i.succAbove k := by
  revert i k; decide

theorem c123_insertNth_spaDualIdx (i : Fin 5) (k : Fin 4) :
    (Fin.insertNth (i.succAbove k) false (lagW3 (spaDualIdx i k)) : Vertex 5) =
      Fin.insertNth i false (lagW3 k) := by
  revert i k; decide

theorem c123_lagW3_ne_bot (k : Fin 4) : lagW3 k ≠ bot4V := by revert k; decide

theorem c123_lagW3_ne_top (k : Fin 4) : lagW3 k ≠ top4V := by revert k; decide

/-! ### 2. Lower faces at infinity are `c10` and `c11` -/

/-- The values of lower face `m` at the initial data `a`: the initial values at the 15 non-top
slots, `0` at the top. -/
def lowZ (a : InitialData 4 K) (m : Fin 5) (v : Vertex 4) : K :=
  if h : Cube.weight (Fin.insertNth m false v : Vertex 5) < 4 then a ⟨_, h⟩ else 0

theorem lowZ_top (a : InitialData 4 K) (m : Fin 5) : lowZ a m top4V = 0 := by
  unfold lowZ; rw [dite_eq_right (c123_insertNth_false_top m)]

theorem lowZ_apply_of_eq (a : InitialData 4 K) {M : InitialVertex 4} {m : Fin 5} {w : Vertex 4}
    (hM : M.1 = Fin.insertNth m false w) : lowZ a m w = a M := by
  have hlt : Cube.weight (Fin.insertNth m false w : Vertex 5) < 4 := by rw [← hM]; exact M.2
  unfold lowZ
  rw [dite_eq_left hlt]
  exact congrArg a (Subtype.ext hM.symm)

theorem eval_lowerVec4_zero (a : InitialData 4 K) (m : Fin 5) (v : Vertex 4) :
    eval a (lowerVec4 (0 : 𝓡) m v) = lowZ a m v := by
  unfold lowerVec4 lowZ
  split_ifs <;> simp

theorem eval_lowerVec4_one (a : InitialData 4 K) (m : Fin 5) (v : Vertex 4) :
    eval a (lowerVec4 (1 : 𝓡) m v) = update (lowZ a m) top4V 1 v := by
  by_cases hv : v = top4V
  · subst hv
    unfold lowerVec4
    rw [dite_eq_right (c123_insertNth_false_top m), update_self, map_one]
  · rw [update_of_ne hv]
    unfold lowerVec4 lowZ
    rw [dite_eq_left (c123_insertNth_false_lt m v hv), dite_eq_left (c123_insertNth_false_lt m v hv), eval_X]

theorem c123_eval_pderiv_eq_sub {σ : Type*} [DecidableEq σ] {F : MvPolynomial σ K} {w : σ}
    (hF : F.degreeOf w ≤ 1) (z : σ → K) :
    eval z (pderiv w F) = eval (update z w 1) F - eval (update z w 0) F := by
  rw [eval_update_of_degreeOf_le_one hF z 1]
  ring

private theorem c123_update_one_bot :
    update (1 : Vertex 4 → K) bot4V 1 = 1 := by
  funext v
  by_cases hv : v = bot4V
  · subst hv; simp
  · rw [update_of_ne hv]

private theorem c123_eval_update_bot_zero (a : InitialData 4 K) :
    (fun v ↦ eval a (update (1 : Vertex 4 → 𝓡) bot4V 0 v)) = update (1 : Vertex 4 → K) bot4V 0 := by
  funext v
  by_cases hv : v = bot4V
  · subst hv; simp
  · rw [update_of_ne hv, update_of_ne hv]; simp

private theorem c123_update_lowZ_top (a : InitialData 4 K) (m : Fin 5) (t : K) :
    update (update (lowZ a m) bot4V t) top4V 0 = update (lowZ a m) bot4V t := by
  rw [update_eq_self_iff, update_of_ne (by decide : top4V ≠ bot4V), lowZ_top]

theorem eval_botTopC10_eq_sub {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R)
    (a : InitialData 4 K) (m : Fin 5) :
    eval (lowZ a m) (botTopC10 R) =
      eval (update (lowZ a m) bot4V 1) R - eval (update (lowZ a m) bot4V 0) R := by
  rw [botTopC10, c123_eval_pderiv_eq_sub
    ((GlobalO1Branch2.degreeOf_killVarBT_le top4V bot4V R).trans (hMA bot4V)),
    eval_killVarBT, eval_killVarBT, c123_update_lowZ_top, c123_update_lowZ_top]

/-- `lowerBInf4` of `polyFn R` is `c10` of `R` on lower face `m`. -/
theorem eval_lowerBInf4_polyFn {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R)
    (a : InitialData 4 K) (m : Fin 5) :
    eval a (lowerBInf4 (polyFn R) m) = eval (lowZ a m) (botTopC10 R) := by
  have hn : (fun v ↦ eval a (update (lowerVec4 (0 : 𝓡) m) bot4V 1 v)) =
      update (lowZ a m) bot4V 1 := by
    funext v
    by_cases hv : v = bot4V
    · subst hv; simp
    · rw [update_of_ne hv, update_of_ne hv, eval_lowerVec4_zero]
  have hQ := multiAffine4_polyFn hMA
  rw [lowerBInf4, eval_homog4, hn, c123_eval_update_bot_zero, homog4_update_at,
    c123_update_one_bot, homog4_one hQ, homog4_one hQ, eval_botTopC10_eq_sub hMA]
  simp only [polyFn]
  ring

/-- `lowerAInf4` of `polyFn R` is `c11` of `R` on lower face `m`. -/
theorem eval_lowerAInf4_polyFn {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R)
    (a : InitialData 4 K) (m : Fin 5) :
    eval a (lowerAInf4 (polyFn R) m) = eval (lowZ a m) (botTopC11 R) := by
  have hn : (fun v ↦ eval a (update (lowerVec4 (1 : 𝓡) m) bot4V 1 v)) =
      update (update (lowZ a m) top4V 1) bot4V 1 := by
    funext v
    by_cases hv : v = bot4V
    · subst hv; simp
    · rw [update_of_ne hv, update_of_ne hv, eval_lowerVec4_one]
  have hQ := multiAffine4_polyFn hMA
  rw [lowerAInf4, map_sub, eval_lowerBInf4_polyFn hMA, eval_homog4, hn,
    c123_eval_update_bot_zero, homog4_update_at, c123_update_one_bot, homog4_one hQ,
    homog4_one hQ, eval_botTopC10_eq_sub hMA]
  simp only [polyFn]
  have hG : (pderiv top4V R).degreeOf bot4V ≤ 1 :=
    (GlobalO1Branch2.pderiv_degreeOf_le_bt top4V bot4V R).trans (hMA bot4V)
  have e1 := c123_eval_pderiv_eq_sub hG (lowZ a m)
  have eG1 := c123_eval_pderiv_eq_sub (hMA top4V) (update (lowZ a m) bot4V 1)
  have eG0 := c123_eval_pderiv_eq_sub (hMA top4V) (update (lowZ a m) bot4V 0)
  have hc (t : K) : update (update (lowZ a m) bot4V t) top4V 1 =
      update (update (lowZ a m) top4V 1) bot4V t :=
    update_comm (by decide) _ _ _
  rw [hc, c123_update_lowZ_top] at eG1 eG0
  rw [botTopC11, e1, eG1, eG0]
  ring

/-- The lower top at infinity of `polyFn R` is `-c10 / c11` on lower face `m`. -/
theorem ttInf4_polyFn {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R) (m : Fin 5)
    (a : InitialData 4 K) :
    ttInf4 (polyFn R) m a =
      -eval (lowZ a m) (botTopC10 R) / eval (lowZ a m) (botTopC11 R) := by
  rw [ttInf4, eval_lowerBInf4_polyFn hMA, eval_lowerAInf4_polyFn hMA]

theorem infGood_polyFn_iff {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R)
    (a : InitialData 4 K) :
    InfGood (polyFn R) a ↔ ∀ m : Fin 5, eval (lowZ a m) (botTopC11 R) ≠ 0 := by
  simp only [InfGood, eval_lowerAInf4_polyFn hMA]

theorem lowZ_update_of_true (a : InitialData 4 K) {M : InitialVertex 4} {m : Fin 5}
    (hM : M.1 m = true) (u : K) : lowZ (update a M u) m = lowZ a m := by
  funext v
  unfold lowZ
  split_ifs with h
  · refine update_of_ne (fun heq ↦ ?_) _ _
    have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq
    simp [Fin.insertNth_apply_same, hM] at this
  · rfl

theorem lowZ_update_of_eq (a : InitialData 4 K) {M : InitialVertex 4} {m : Fin 5} {w : Vertex 4}
    (hM : M.1 = Fin.insertNth m false w) (u : K) :
    lowZ (update a M u) m = update (lowZ a m) w u := by
  funext v
  by_cases hv : v = w
  · subst hv
    rw [update_self, lowZ_apply_of_eq _ hM, update_self]
  · rw [update_of_ne hv]
    unfold lowZ
    split_ifs with h
    · refine update_of_ne (fun heq ↦ hv ?_) _ _
      exact c123_insertNth_inj m false v w ((congrArg Subtype.val heq).trans hM)
    · rfl

/-! ### 3. The Wronskian of the lower top -/

/-- The Wronskian of `c10` and `c11` of `R` in the variable `w`. For multiaffine `R` it vanishes iff
the lower top `-c10 / c11` does not depend on `X_w`. -/
def ttWr (R : MvPolynomial (Vertex 4) K) (w : Vertex 4) : MvPolynomial (Vertex 4) K :=
  pderiv w (botTopC10 R) * botTopC11 R - botTopC10 R * pderiv w (botTopC11 R)

theorem botTopC10_degreeOf_le {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R)
    (w : Vertex 4) : (botTopC10 R).degreeOf w ≤ 1 :=
  (GlobalO1Branch2.pderiv_degreeOf_le_bt bot4V w _).trans
    ((GlobalO1Branch2.degreeOf_killVarBT_le top4V w R).trans (hMA w))

theorem botTopC11_degreeOf_le {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R)
    (w : Vertex 4) : (botTopC11 R).degreeOf w ≤ 1 :=
  (GlobalO1Branch2.pderiv_degreeOf_le_bt bot4V w _).trans
    ((GlobalO1Branch2.pderiv_degreeOf_le_bt top4V w R).trans (hMA w))

/-- **The polynomial condition.** `ttWr R w = ∂_w c10 · c11|_{X_w=0} - c10|_{X_w=0} · ∂_w c11`. -/
theorem ttWr_eq {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R) (w : Vertex 4) :
    ttWr R w = pderiv w (botTopC10 R) * killVarBT w (botTopC11 R) -
      killVarBT w (botTopC10 R) * pderiv w (botTopC11 R) := by
  have e10 := GlobalO1Branch2.eq_killVarBT_add_X_mul_pderiv (botTopC10_degreeOf_le hMA w)
  have e11 := GlobalO1Branch2.eq_killVarBT_add_X_mul_pderiv (botTopC11_degreeOf_le hMA w)
  rw [ttWr]
  linear_combination (pderiv w (botTopC10 R)) * e11 - (pderiv w (botTopC11 R)) * e10

/-- If neither `c10` nor `c11` involves `X_w`, the Wronskian vanishes. -/
theorem ttWr_eq_zero_of_degreeOf {R : MvPolynomial (Vertex 4) K} {w : Vertex 4}
    (h10 : (botTopC10 R).degreeOf w = 0) (h11 : (botTopC11 R).degreeOf w = 0) : ttWr R w = 0 := by
  rw [ttWr, MvPolynomial.pderiv_eq_zero_of_notMem_vars
      (fun h ↦ (mem_vars_iff_degreeOf_ne_zero.mp h) h10),
    MvPolynomial.pderiv_eq_zero_of_notMem_vars
      (fun h ↦ (mem_vars_iff_degreeOf_ne_zero.mp h) h11)]
  ring

theorem c123_eval_update_add_one {σ : Type*} [DecidableEq σ] {F : MvPolynomial σ K} {w : σ}
    (hF : F.degreeOf w ≤ 1) (z : σ → K) :
    eval (update z w (z w + 1)) F = eval z F + eval z (pderiv w F) := by
  have h1 := eval_update_of_degreeOf_le_one hF z (z w + 1)
  have h0 := eval_update_of_degreeOf_le_one hF z (z w)
  rw [update_eq_self] at h0
  rw [h1, h0]
  ring

/-- The separation value of `tt = -c10/c11` along `X_w` is the Wronskian. -/
theorem sep_eq_ttWr {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R) (w : Vertex 4)
    (z : Vertex 4 → K) :
    (-eval z (botTopC10 R)) * eval (update z w (z w + 1)) (botTopC11 R) -
        (-eval (update z w (z w + 1)) (botTopC10 R)) * eval z (botTopC11 R) =
      eval z (ttWr R w) := by
  rw [c123_eval_update_add_one (botTopC10_degreeOf_le hMA w),
    c123_eval_update_add_one (botTopC11_degreeOf_le hMA w), ttWr]
  simp only [map_sub, map_mul]
  ring

/-- With vanishing Wronskian, the cross ratio of `(c10, c11)` along `X_w` is constant. -/
theorem cross_update_of_ttWr {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R)
    {w : Vertex 4} (hW : ttWr R w = 0) (z : Vertex 4 → K) (s t : K) :
    eval (update z w s) (botTopC10 R) * eval (update z w t) (botTopC11 R) =
      eval (update z w t) (botTopC10 R) * eval (update z w s) (botTopC11 R) := by
  set z0 := update z w 0
  have hz (x : K) : update z w x = update z0 w x := by simp [z0]
  have hz0 : update z0 w 0 = z0 := by simp [z0]
  have e10 (x : K) := eval_update_of_degreeOf_le_one (botTopC10_degreeOf_le hMA w) z0 x
  have e11 (x : K) := eval_update_of_degreeOf_le_one (botTopC11_degreeOf_le hMA w) z0 x
  rw [hz0] at e10 e11
  have h0 := congrArg (MvPolynomial.eval z0) hW
  rw [ttWr, map_zero] at h0
  simp only [map_sub, map_mul] at h0
  rw [hz s, hz t, e10 s, e10 t, e11 s, e11 t]
  linear_combination (s - t) * h0

/-! ### 4. The layered point -/

/-- The layered value of weight `n`. -/
def layV (m₀ : Fin 3 → K) (n : ℕ) : K :=
  if n = 1 then m₀ 0 else if n = 2 then m₀ 1 else if n = 3 then m₀ 2 else 0

theorem midProf_eq_layV (m₀ : Fin 3 → K) (v : Vertex 4) :
    midProf m₀ v = layV m₀ (Cube.weight v) := by
  have h : ∀ f : Fin 5, (![0, m₀ 0, m₀ 1, m₀ 2, 0] : Fin 5 → K) f = layV m₀ f := by
    intro f; fin_cases f <;> simp [layV]
  exact h (weightFin5 v)

/-- The layered initial data: the value of an initial vertex depends only on its weight. -/
def layA (m₀ : Fin 3 → K) : InitialData 4 K := fun M ↦ layV m₀ (Cube.weight M.1)

theorem lowZ_layA (m₀ : Fin 3 → K) (m : Fin 5) : lowZ (layA m₀) m = midProf m₀ := by
  funext v
  by_cases hv : v = top4V
  · subst hv
    rw [lowZ_top, midProf_eq_layV, (by decide : Cube.weight top4V = 4)]
    simp [layV]
  · unfold lowZ
    rw [dite_eq_left (c123_insertNth_false_lt m v hv), midProf_eq_layV, layA]
    simp only
    rw [c123_weight_insertNth_false]

theorem eval_midProf_ttWr {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R)
    {m₀ : Fin 3 → K} (hα : eval m₀ (allDegAlpha R) ≠ 0) {w : Vertex 4} (hb : w ≠ bot4V)
    (ht : w ≠ top4V) :
    eval (midProf m₀) (ttWr R w) = -(eval m₀ (allDegAlpha R) ^ 2 * offPoleGrad R m₀ w) := by
  obtain ⟨h11, h10⟩ := eval_midProf_botTopC11_C10 hMA m₀
  unfold offPoleGrad
  rw [ite_eq_right (not_or.mpr ⟨hb, ht⟩), ttWr]
  simp only [map_sub, map_mul, h11, h10]
  field_simp

/-! ### 5. LO-123-DOM -/

/-- The initial vertex of a 5-cube vertex of weight below four (`botI` otherwise). -/
def toInit (M : Vertex 5) : InitialVertex 4 := if h : Cube.weight M < 4 then ⟨M, h⟩ else botI

theorem toInit_val {M : Vertex 5} (h : Cube.weight M < 4) : (toInit M).1 = M := by
  unfold toInit; rw [dite_eq_left h]

/-- The private source vertex of the slot `v` of face `i`. -/
def domVar5 (i : Fin 5) (v : Vertex 4) : Vertex 5 :=
  if Cube.weight v = 3 then Fin.insertNth i false v else Fin.insertNth i true v

theorem domVar5_lt (i : Fin 5) (v : Vertex 4) (hv : v ≠ top4V) :
    Cube.weight (domVar5 i v) < 4 := by
  revert i v; decide

/-- Compatibility: the coordinate `v` of `Ψ_i` does not involve the private variable of `w`. -/
def domCompat (i : Fin 5) (w v : Vertex 4) : Bool :=
  if Cube.weight v = 3 then domVar5 i w (missCoord (Fin.insertNth i true v))
  else domVar5 i w != Fin.insertNth i true v

theorem domCompat_ord : ∀ (i : Fin 5) (j k : Fin 15), j < k →
    domCompat i (foOrd j) (foOrd k) = true := by
  decide

theorem psiInf_wt3 (Q : (Vertex 4 → K) → K) (a : InitialData 4 K) (i : Fin 5) {v : Vertex 4}
    (h3 : Cube.weight v = 3) :
    psiInf Q a i v = ttInf4 Q (missCoord (Fin.insertNth i true v)) a := by
  have h4 : Cube.weight (Fin.insertNth i true v : Vertex 5) = 4 := by
    rw [c123_weight_insertNth_true]; omega
  unfold psiInf
  rw [dite_eq_right (by omega), ite_eq_left h4]

theorem psiInf_free (Q : (Vertex 4 → K) → K) (a : InitialData 4 K) (i : Fin 5) {v : Vertex 4}
    (hv : v ≠ top4V) (h3 : Cube.weight v ≠ 3) :
    psiInf Q a i v = a (toInit (Fin.insertNth i true v)) := by
  have hlt := c123_insertNth_true_lt i v hv h3
  unfold psiInf toInit
  rw [dite_eq_left hlt, dite_eq_left hlt]

/-- The substitution of the values of lower face `m` (`0` at the top). -/
def lowSub (m : Fin 5) : MvPolynomial (Vertex 4) K →ₐ[K] 𝓡 :=
  aeval fun v ↦ if h : Cube.weight (Fin.insertNth m false v : Vertex 5) < 4 then X ⟨_, h⟩ else 0

theorem eval_lowSub (a : InitialData 4 K) (m : Fin 5) (F : MvPolynomial (Vertex 4) K) :
    eval a (lowSub m F) = eval (lowZ a m) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp [lowSub]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    have hX : lowSub m (X v) = (if h : Cube.weight (Fin.insertNth m false v : Vertex 5) < 4 then
        X ⟨_, h⟩ else 0 : 𝓡) := by simp [lowSub]
    rw [map_mul (lowSub m), map_mul (MvPolynomial.eval a), map_mul (MvPolynomial.eval (lowZ a m)),
      hp, hX, eval_X]
    congr 1
    unfold lowZ
    split_ifs <;> simp

variable {R : MvPolynomial (Vertex 4) K}

/-- Numerator of the slot `v` of `Ψ_i`. -/
def domN (R : MvPolynomial (Vertex 4) K) (i : Fin 5) (v : Vertex 4) : 𝓡 :=
  if Cube.weight v = 3 then -lowerBInf4 (polyFn R) (missCoord (Fin.insertNth i true v))
  else X (toInit (Fin.insertNth i true v))

/-- Denominator of the slot `v` of `Ψ_i`. -/
def domD (R : MvPolynomial (Vertex 4) K) (i : Fin 5) (v : Vertex 4) : 𝓡 :=
  if Cube.weight v = 3 then lowerAInf4 (polyFn R) (missCoord (Fin.insertNth i true v)) else 1

/-- The genericity polynomial of face `i`: all `c11` and the four Wronskians. -/
def domE (R : MvPolynomial (Vertex 4) K) (i : Fin 5) : 𝓡 :=
  (∏ m : Fin 5, lowSub m (botTopC11 R)) *
    ∏ k : Fin 4, lowSub (i.succAbove k) (ttWr R (lagW3 (spaDualIdx i k)))

/-- **LO-123-DOM, general form.** If `α(m₀) ≠ 0` and the off-pole gradients of `R` at the four
vertices `lagW3 (spaDualIdx i k)` are nonzero at `m₀`, then `Ψ_i` is dominant. -/
theorem infFaceDominant_of_offPoleGrad [Infinite K] (hMA : IsMultiAffine R) (i : Fin 5)
    {m₀ : Fin 3 → K} (hα : eval m₀ (allDegAlpha R) ≠ 0)
    (hg : ∀ k : Fin 4, offPoleGrad R m₀ (lagW3 (spaDualIdx i k)) ≠ 0) :
    InfFaceDominant (polyFn R) i := by
  classical
  have hEy : ∃ y, eval y (domE R i) ≠ 0 := by
    refine ⟨layA m₀, ?_⟩
    rw [domE, map_mul, map_prod, map_prod]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ ?_)
      (Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_)
    · rw [eval_lowSub, lowZ_layA, (eval_midProf_botTopC11_C10 hMA m₀).1]
      exact hα
    · rw [eval_lowSub, lowZ_layA, eval_midProf_ttWr hMA hα (c123_lagW3_ne_bot _)
        (c123_lagW3_ne_top _)]
      exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero _ hα) (hg k))
  have hgood : ∀ y, eval y (domE R i) ≠ 0 → ∀ m, eval (lowZ y m) (botTopC11 R) ≠ 0 := by
    intro y hy m hm
    apply hy
    rw [domE, map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ m) (by rw [eval_lowSub]; exact hm),
      zero_mul]
  have hsepy : ∀ y, eval y (domE R i) ≠ 0 → ∀ k : Fin 4,
      eval (lowZ y (i.succAbove k)) (ttWr R (lagW3 (spaDualIdx i k))) ≠ 0 := by
    intro y hy k hk
    apply hy
    rw [domE, map_mul, map_prod (MvPolynomial.eval y) _ (Finset.univ : Finset (Fin 4)),
      Finset.prod_eq_zero (Finset.mem_univ k) (by rw [eval_lowSub]; exact hk), mul_zero]
  set f : Fin 15 → (InitialVertex 4 → K) → K := fun j y ↦ psiInf (polyFn R) y i (foOrd j) with hf
  set x : Fin 15 → InitialVertex 4 := fun j ↦ toInit (domVar5 i (foOrd j)) with hx
  have hND : ∀ j y, eval y (domE R i) ≠ 0 →
      eval y (domD R i (foOrd j)) ≠ 0 ∧
        f j y = eval y (domN R i (foOrd j)) / eval y (domD R i (foOrd j)) := by
    intro j y hy
    by_cases h3 : Cube.weight (foOrd j) = 3
    · rw [domD, domN, ite_eq_left h3, ite_eq_left h3, eval_lowerAInf4_polyFn hMA]
      refine ⟨hgood y hy _, ?_⟩
      rw [hf]
      simp only
      rw [psiInf_wt3 _ _ _ h3, ttInf4_polyFn hMA, map_neg, eval_lowerBInf4_polyFn hMA]
    · rw [domD, domN, ite_eq_right h3, ite_eq_right h3, map_one, div_one, eval_X, hf]
      exact ⟨one_ne_zero, psiInf_free _ _ _ (foOrd_ne_top j) h3⟩
  have hsep : ∀ j y, eval y (domE R i) ≠ 0 →
      eval y (domN R i (foOrd j)) * eval (update y (x j) (y (x j) + 1)) (domD R i (foOrd j)) ≠
        eval (update y (x j) (y (x j) + 1)) (domN R i (foOrd j)) * eval y (domD R i (foOrd j)) := by
    intro j y hy
    by_cases h3 : Cube.weight (foOrd j) = 3
    · obtain ⟨k, hk⟩ := exists_lagW3_of_weight _ h3
      have hxv : (x j).1 = Fin.insertNth (i.succAbove k) false (lagW3 (spaDualIdx i k)) := by
        rw [hx]
        simp only
        rw [toInit_val (domVar5_lt i _ (foOrd_ne_top j)), domVar5, ite_eq_left h3, hk,
          c123_insertNth_spaDualIdx]
      have hz := lowZ_update_of_eq y hxv (y (x j) + 1)
      have hyx : y (x j) = lowZ y (i.succAbove k) (lagW3 (spaDualIdx i k)) :=
        (lowZ_apply_of_eq y hxv).symm
      rw [domD, domN, ite_eq_left h3, ite_eq_left h3, hk, c123_missCoord_lagW3]
      simp only [map_neg, eval_lowerBInf4_polyFn hMA, eval_lowerAInf4_polyFn hMA]
      rw [hz, hyx]
      intro heq
      apply hsepy y hy k
      rw [← sep_eq_ttWr hMA, heq, sub_self]
    · rw [domN, domD, ite_eq_right h3, ite_eq_right h3]
      have hxj : x j = toInit (Fin.insertNth i true (foOrd j)) := by
        rw [hx]; simp only; rw [domVar5, ite_eq_right h3]
      rw [← hxj]
      simp
  have hind : ∀ j k : Fin 15, j < k → ∀ y u, f k (update y (x j) u) = f k y := by
    intro j k hjk y u
    have hc := domCompat_ord i j k hjk
    unfold domCompat at hc
    have hxv : (x j).1 = domVar5 i (foOrd j) := by
      rw [hx]; simp only; rw [toInit_val (domVar5_lt i _ (foOrd_ne_top j))]
    rw [hf]
    simp only
    by_cases h3 : Cube.weight (foOrd k) = 3
    · rw [ite_eq_left h3, ← hxv] at hc
      rw [psiInf_wt3 _ _ _ h3, psiInf_wt3 _ _ _ h3, ttInf4_polyFn hMA, ttInf4_polyFn hMA,
        lowZ_update_of_true y hc u]
    · rw [ite_eq_right h3] at hc
      rw [psiInf_free _ _ _ (foOrd_ne_top k) h3, psiInf_free _ _ _ (foOrd_ne_top k) h3]
      refine update_of_ne (fun heq ↦ ?_) _ _
      have h1 := congrArg Subtype.val heq
      rw [toInit_val (c123_insertNth_true_lt i _ (foOrd_ne_top k) h3), hxv] at h1
      rw [h1] at hc
      simp at hc
  have hdense := dense_chain 15 f (fun j ↦ domN R i (foOrd j)) (fun j ↦ domD R i (foOrd j)) x
    (domE R i) hEy hND hsep hind
  intro P hP hvan
  rw [supported_eq_range_rename] at hP
  obtain ⟨P₀, hP₀'⟩ := hP
  replace hP₀' : rename ((↑) : nonTop4 → Vertex 4) P₀ = P := hP₀'
  subst hP₀'
  let e : Fin 15 ≃ nonTop4 := Equiv.ofBijective (fun j ↦ ⟨foOrd j, foOrd_ne_top j⟩)
    ⟨fun j j' h ↦ foOrd_injective (congrArg Subtype.val h), fun w ↦
      let ⟨j, hj⟩ := foOrd_surj w.1 w.2; ⟨j, Subtype.ext hj⟩⟩
  have he : ∀ w, foOrd (e.symm w) = w.1 := fun w ↦ congrArg Subtype.val (e.apply_symm_apply w)
  have hQ := hdense (rename e.symm P₀) fun y hy ↦ by
    have hg : InfGood (polyFn R) y := (infGood_polyFn_iff hMA y).mpr (hgood y hy)
    have := hvan y hg
    rw [eval_rename] at this ⊢
    have hfun : ((fun j ↦ f j y) ∘ e.symm) = (psiInf (polyFn R) y i ∘ Subtype.val) :=
      funext fun w ↦ by simp only [comp_apply, hf, he]
    rw [hfun]
    exact this
  have hP₀ : P₀ = rename e (rename e.symm P₀) := by
    rw [rename_rename, Equiv.self_comp_symm, rename_id_apply]
  rw [hP₀, hQ, map_zero, map_zero]

theorem spaDualIdx_mem_123 : ∀ i : Fin 5, 2 ≤ i → ∀ k : Fin 4,
    spaDualIdx i k ∈ ({1, 2, 3} : Finset (Fin 4)) := by
  decide

/-- **LO-123-DOM.** For a DPV polynomial `Q` in the cell `W3SuppEq Q {1,2,3}` with `r ≥ 2`, the
faces `i ≥ 2` of `R = complementPoly Q` at infinity are dominant. No hypothesis on `A_R`. -/
theorem infFaceDominant_of_w3SuppEq_123 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {1, 2, 3})
    (hr : 2 ≤ globalMinOrderBT (dpvCandR h)) {i : Fin 5} (hi : 2 ≤ i) :
    InfFaceDominant (polyFn (complementPoly Q)) i := by
  classical
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  set R := complementPoly Q
  have hMAR : IsMultiAffine R := (dpvCandR h).multiAffine
  have hαR : allDegAlpha R ≠ 0 := allDegAlpha_rev_ne_aw3 h.hα
  have hΔR : allDegDisc R = 0 := by rw [allDegDisc_complementPoly, h.hΔ, map_zero]
  have hren_ne {P : MvPolynomial (Fin 3) K} (hP : P ≠ 0) : rename Fin.succ P ≠ 0 := fun h0 ↦
    hP (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  let P_all : MvPolynomial (Fin 4) K :=
    rename Fin.succ (allDegAlpha R) * ∏ q ∈ ({1, 2, 3} : Finset (Fin 4)), clearedGradX R (lagW3 q)
  have hP_all : P_all ≠ 0 :=
    mul_ne_zero (hren_ne hαR) (Finset.prod_ne_zero_iff.mpr fun q hq ↦ (hT q).mpr hq)
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP_all
  have hmid : x ∘ Fin.succ = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
  simp only [P_all, map_mul, map_prod, eval_rename, hmid, mul_ne_zero_iff] at hx
  obtain ⟨hαx, hgx⟩ := hx
  have hV : homogPartBT 1 (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) = 0 :=
    homogPartBT_lt_globalMinOrderBT_eq_zero (dpvCandR h) (by omega) _
  refine infFaceDominant_of_offPoleGrad hMAR i hαx fun k ↦ ?_
  have hk := spaDualIdx_mem_123 i hi k
  exact offPoleGrad_ne_zero_of_eval_clearedGradX_ne_zero hMAR hΔR hαx hV
    (c123_lagW3_ne_bot _) (c123_lagW3_ne_top _)
    (Finset.prod_ne_zero_iff.mp hgx _ hk)

/-! ### 6. Clearing denominators -/

/-- Clearing a common denominator `L` from a polynomial in the ratios `num v / L`. -/
theorem exists_clear {σ τ : Type*} (num : τ → MvPolynomial σ K) (L : MvPolynomial σ K)
    (P : MvPolynomial τ K) : ∃ (Pc : MvPolynomial σ K) (k : ℕ), ∀ a : σ → K, eval a L ≠ 0 →
      eval a Pc = eval (fun v ↦ eval a (num v) / eval a L) P * eval a L ^ k := by
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 0, fun a _ ↦ by simp⟩
  | add p q hp hq =>
    obtain ⟨pc, kp, hpc⟩ := hp
    obtain ⟨qc, kq, hqc⟩ := hq
    refine ⟨pc * L ^ kq + qc * L ^ kp, kp + kq, fun a ha ↦ ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, hpc a ha, hqc a ha, map_add]
    ring
  | mul_X p v hp =>
    obtain ⟨pc, kp, hpc⟩ := hp
    refine ⟨pc * num v, kp + 1, fun a ha ↦ ?_⟩
    rw [map_mul, hpc a ha, map_mul, eval_X, pow_succ]
    field_simp

/-- The common denominator `∏_m c11(z_m)` of the profiles at infinity. -/
def infL (Q : (Vertex 4 → K) → K) : 𝓡 := ∏ m : Fin 5, lowerAInf4 Q m

/-- Numerator of the slot `v` of `Ψ_i` over the common denominator `infL`. -/
def psiNum (Q : (Vertex 4 → K) → K) (i : Fin 5) (v : Vertex 4) : 𝓡 :=
  if h : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 then X ⟨_, h⟩ * infL Q
  else if Cube.weight (Fin.insertNth i true v : Vertex 5) = 4 then
    -lowerBInf4 Q (missCoord (Fin.insertNth i true v)) *
      ∏ m' ∈ Finset.univ.erase (missCoord (Fin.insertNth i true v)), lowerAInf4 Q m'
  else 0

theorem eval_infL_ne_zero_iff (Q : (Vertex 4 → K) → K) (a : InitialData 4 K) :
    eval a (infL Q) ≠ 0 ↔ InfGood Q a := by
  rw [infL, map_prod, Finset.prod_ne_zero_iff]
  simp [InfGood]

theorem psiInf_eq_div (Q : (Vertex 4 → K) → K) {a : InitialData 4 K} (ha : InfGood Q a)
    (i : Fin 5) (v : Vertex 4) :
    psiInf Q a i v = eval a (psiNum Q i v) / eval a (infL Q) := by
  have hL := (eval_infL_ne_zero_iff Q a).mpr ha
  unfold psiInf psiNum
  split_ifs with h1 h2
  · rw [map_mul, eval_X, mul_div_assoc, div_self hL, mul_one]
  · set m := missCoord (Fin.insertNth i true v)
    have hP : ∏ m' ∈ Finset.univ.erase m, eval a (lowerAInf4 Q m') ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m' _ ↦ ha m'
    have hA := ha m
    rw [infL, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m), ttInf4]
    simp only [map_mul, map_neg, map_prod]
    field_simp
  · simp

/-! ### 7. LO-123-SIGMA -/

/-- The vertex of lower face `m` occupied by the 5-cube vertex `e_i = ins(i, true, ∅)`. -/
def sigW (i m : Fin 5) : Vertex 4 := fun q ↦ decide (m.succAbove q = i)

theorem insertNth_false_sigW : ∀ i m : Fin 5, m ≠ i →
    (Fin.insertNth m false (sigW i m) : Vertex 5) = Fin.insertNth i true bot4V := by
  decide

theorem insertNth_true_bot_apply : ∀ i j : Fin 5, j ≠ i →
    (Fin.insertNth i true bot4V : Vertex 5) j = false := by
  decide

theorem missCoord_ne_of_weight : ∀ (i : Fin 5) (v : Vertex 4),
    Cube.weight (Fin.insertNth i true v : Vertex 5) = 4 →
      missCoord (Fin.insertNth i true v : Vertex 5) ≠ i := by
  decide

/-- The initial vertex `e_i`. -/
def eI (i : Fin 5) : InitialVertex 4 := toInit (Fin.insertNth i true bot4V)

theorem eI_lt (i : Fin 5) : Cube.weight (Fin.insertNth i true bot4V : Vertex 5) < 4 := by
  revert i; decide

theorem eI_val (i : Fin 5) : (eI i).1 = Fin.insertNth i true bot4V := toInit_val (eI_lt i)

theorem ttInf4_update_eI (hMA : IsMultiAffine R) {i : Fin 5}
    (hindep : ∀ m : Fin 5, m ≠ i → ttWr R (sigW i m) = 0) {a : InitialData 4 K}
    (ha : InfGood (polyFn R) a) (u : K) (hu : InfGood (polyFn R) (update a (eI i) u))
    (m : Fin 5) : ttInf4 (polyFn R) m (update a (eI i) u) = ttInf4 (polyFn R) m a := by
  rw [ttInf4_polyFn hMA, ttInf4_polyFn hMA]
  by_cases hm : m = i
  · subst hm
    rw [lowZ_update_of_true a (by rw [eI_val]; simp [Fin.insertNth_apply_same]) u]
  · have hz := lowZ_update_of_eq a (M := eI i) (w := sigW i m)
      (by rw [eI_val, insertNth_false_sigW i m hm]) u
    have hA := (infGood_polyFn_iff hMA _).mp ha m
    have hAu := (infGood_polyFn_iff hMA _).mp hu m
    rw [hz] at hAu ⊢
    have hc := cross_update_of_ttWr hMA (hindep m hm) (lowZ a m) u (lowZ a m (sigW i m))
    rw [update_eq_self] at hc
    rw [div_eq_div_iff hAu hA]
    linear_combination -hc

theorem psiInf_update_eI_self (hMA : IsMultiAffine R) {i : Fin 5}
    (hindep : ∀ m : Fin 5, m ≠ i → ttWr R (sigW i m) = 0) {a : InitialData 4 K}
    (ha : InfGood (polyFn R) a) (u : K) (hu : InfGood (polyFn R) (update a (eI i) u)) :
    psiInf (polyFn R) (update a (eI i) u) i = update (psiInf (polyFn R) a i) bot4V u := by
  funext v
  by_cases hv : v = bot4V
  · subst hv
    rw [update_self]
    unfold psiInf
    rw [dite_eq_left (eI_lt i)]
    have : (⟨_, eI_lt i⟩ : InitialVertex 4) = eI i := Subtype.ext (eI_val i).symm
    rw [this, update_self]
  · rw [update_of_ne hv]
    unfold psiInf
    split_ifs with h1 h2
    · refine update_of_ne (fun heq ↦ hv ?_) _ _
      exact c123_insertNth_inj i true v bot4V ((congrArg Subtype.val heq).trans (eI_val i))
    · exact ttInf4_update_eI hMA hindep ha u hu _
    · rfl

theorem psiInf_update_eI_other (hMA : IsMultiAffine R) {i : Fin 5}
    (hindep : ∀ m : Fin 5, m ≠ i → ttWr R (sigW i m) = 0) {a : InitialData 4 K}
    (ha : InfGood (polyFn R) a) (u : K) (hu : InfGood (polyFn R) (update a (eI i) u))
    {j : Fin 5} (hji : j ≠ i) :
    psiInf (polyFn R) (update a (eI i) u) j = psiInf (polyFn R) a j := by
  funext v
  unfold psiInf
  split_ifs with h1 h2
  · refine update_of_ne (fun heq ↦ ?_) _ _
    have h := congrArg (fun x : InitialVertex 4 ↦ x.1 j) heq
    simp only [eI_val, Fin.insertNth_apply_same, insertNth_true_bot_apply i j hji] at h
    exact Bool.noConfusion h
  · exact ttInf4_update_eI hMA hindep ha u hu _
  · rfl

/-- The substitution `X_bot ↦ c`. -/
def Xsub (c : K) : MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial (Vertex 4) K :=
  aeval (update X bot4V (C c))

theorem eval_Xsub (y : Vertex 4 → K) (c : K) (F : MvPolynomial (Vertex 4) K) :
    eval y (Xsub c F) = eval (update y bot4V c) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp [Xsub]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul (Xsub c), map_mul (MvPolynomial.eval y),
      map_mul (MvPolynomial.eval (update y bot4V c)), hp, eval_X]
    congr 1
    simp only [Xsub, aeval_X]
    by_cases hv : v = bot4V
    · subst hv; simp
    · rw [update_of_ne hv, update_of_ne hv, eval_X]

theorem Xsub_mem {c : K} {F : MvPolynomial (Vertex 4) K} (hF : F ∈ supported K nonTop4) :
    Xsub c F ∈ supported K (nonTop4 \ {bot4V}) := by
  rw [supported_eq_range_rename] at hF
  obtain ⟨F₀, hF₀⟩ := hF
  replace hF₀ : rename ((↑) : nonTop4 → Vertex 4) F₀ = F := hF₀
  subst hF₀
  rw [Xsub, aeval_rename]
  induction F₀ using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C]
    exact Subalgebra.algebraMap_mem _ a
  | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
  | mul_X p v hp =>
    rw [map_mul, aeval_X]
    refine Subalgebra.mul_mem _ hp ?_
    simp only [comp_apply]
    by_cases hv : (v : Vertex 4) = bot4V
    · rw [hv, update_self, ← MvPolynomial.algebraMap_eq]
      exact Subalgebra.algebraMap_mem _ c
    · rw [update_of_ne hv]
      exact X_mem_supported.mpr ⟨v.2, by simpa using hv⟩

/-- **LO-123-SIGMA.** If `Ψ_i` is dominant and, for every lower face `m ≠ i`, the lower top does
not depend on the vertex `sigW i m` (the position of `e_i` in face `m`), then every common ratio of
`Ψ_i` and `Ψ_j` (`j ≠ i`) is free of `X_bot`: `InfCommonField {i, j} (nonTop \ {bot})`. -/
theorem infCommonField_of_ttWr_eq_zero [Infinite K] (hMA : IsMultiAffine R) {i j : Fin 5}
    (hji : j ≠ i) (hdom : InfFaceDominant (polyFn R) i)
    (hindep : ∀ m : Fin 5, m ≠ i → ttWr R (sigW i m) = 0) :
    InfCommonField (polyFn R) {i, j} (nonTop4 \ {bot4V}) := by
  classical
  intro N D hN hD hDne hcross
  set Q := polyFn R with hQdef
  obtain ⟨ai, hai, hDi⟩ := hDne i (by simp)
  obtain ⟨aj, haj, hDj⟩ := hDne j (by simp)
  have hpsi : ∀ a, InfGood Q a → ∀ i' : Fin 5,
      (fun v ↦ eval a (psiNum Q i' v) / eval a (infL Q)) = psiInf Q a i' :=
    fun a ha i' ↦ funext fun v ↦ (psiInf_eq_div Q ha i' v).symm
  have hG : ∀ c : K, N * Xsub c D - Xsub c N * D = 0 := by
    intro c
    set G := N * Xsub c D - Xsub c N * D with hGdef
    have hGs : G ∈ supported K nonTop4 :=
      Subalgebra.sub_mem _
        (Subalgebra.mul_mem _ hN (supported_mono Set.sdiff_subset (Xsub_mem hD)))
        (Subalgebra.mul_mem _ (supported_mono Set.sdiff_subset (Xsub_mem hN)) hD)
    have hA : ∀ a, InfGood Q a → eval (psiInf Q a j) D * eval (psiInf Q a i) G = 0 := by
      intro a ha
      by_cases hd : eval (psiInf Q a j) D = 0
      · rw [hd, zero_mul]
      set y := psiInf Q a i with hy
      set Nj := eval (psiInf Q a j) N
      set Dj := eval (psiInf Q a j) D
      have hline : lineRestr (C Dj * N - C Nj * D) y bot4V = 0 := by
        apply Polynomial.eq_zero_of_infinite_isRoot
        have hL : eval a (infL Q) ≠ 0 := (eval_infL_ne_zero_iff Q a).mpr ha
        refine Set.Infinite.mono (fun u hu ↦ ?_) (infinite_setOf_eval_update_ne_zero hL (eI i))
        have hgu : InfGood Q (update a (eI i) u) := (eval_infL_ne_zero_iff Q _).mp hu
        have hc := hcross i (by simp) j (by simp) _ hgu
        rw [psiInf_update_eI_self hMA hindep ha u hgu,
          psiInf_update_eI_other hMA hindep ha u hgu hji] at hc
        show Polynomial.IsRoot _ u
        rw [Polynomial.IsRoot, eval_lineRestr]
        simp only [map_sub, map_mul, eval_C]
        linear_combination hc
      have h1 := eval_lineRestr (C Dj * N - C Nj * D) y bot4V (y bot4V)
      have h2 := eval_lineRestr (C Dj * N - C Nj * D) y bot4V c
      rw [hline, Polynomial.eval_zero, update_eq_self] at h1
      rw [hline, Polynomial.eval_zero] at h2
      simp only [map_sub, map_mul, eval_C] at h1 h2
      have hGy : eval y G = eval y N * eval (update y bot4V c) D -
          eval (update y bot4V c) N * eval y D := by
        simp only [hGdef, map_sub, map_mul, eval_Xsub]
      rw [hGy]
      linear_combination (-(eval (update y bot4V c) D)) * h1 + (eval y D) * h2
    obtain ⟨Dc, k1, hDc⟩ := exists_clear (psiNum Q j) (infL Q) D
    obtain ⟨Gc, k2, hGc⟩ := exists_clear (psiNum Q i) (infL Q) G
    have hprod : Dc * Gc * infL Q = 0 := by
      refine MvPolynomial.funext fun a ↦ ?_
      rw [map_mul, map_mul, map_zero]
      by_cases hL : eval a (infL Q) = 0
      · rw [hL, mul_zero]
      · have ha := (eval_infL_ne_zero_iff Q a).mp hL
        rw [hDc a hL, hGc a hL, hpsi a ha, hpsi a ha]
        have := hA a ha
        linear_combination
          (eval a (infL Q) ^ k1 * eval a (infL Q) ^ k2 * eval a (infL Q)) * this
    have hLi := (eval_infL_ne_zero_iff Q ai).mpr hai
    have hL0 : infL Q ≠ 0 := fun h0 ↦ hLi (by rw [h0, map_zero])
    have hDc0 : Dc ≠ 0 := by
      intro h0
      have hL := (eval_infL_ne_zero_iff Q aj).mpr haj
      have := hDc aj hL
      rw [h0, map_zero, hpsi aj haj] at this
      exact mul_ne_zero hDj (pow_ne_zero _ hL) this.symm
    have hGc0 : Gc = 0 := by
      rcases mul_eq_zero.mp hprod with h | h
      · exact (mul_eq_zero.mp h).resolve_left hDc0
      · exact absurd h hL0
    refine hdom G hGs fun a ha ↦ ?_
    have hL := (eval_infL_ne_zero_iff Q a).mpr ha
    have := hGc a hL
    rw [hGc0, map_zero, hpsi a ha] at this
    exact (mul_eq_zero.mp this.symm).resolve_right (pow_ne_zero _ hL)
  set z := psiInf Q ai i
  refine ⟨Xsub (z bot4V) N, Xsub (z bot4V) D, Xsub_mem hN, Xsub_mem hD, ?_, ?_⟩
  · intro h0
    have := congrArg (MvPolynomial.eval z) h0
    rw [eval_Xsub, update_eq_self, map_zero] at this
    exact hDi this
  · linear_combination hG (z bot4V)

/-! ### 8. Assembly -/

theorem sigW_four : ∀ m : Fin 5, m ≠ 4 → sigW 4 m = singV 3 := by decide

theorem sigW_two : ∀ m : Fin 5, m ≠ 2 → sigW 2 m = singV 1 ∨ sigW 2 m = singV 2 := by decide

theorem sigW_three : ∀ m : Fin 5, m ≠ 3 → sigW 3 m = singV 2 ∨ sigW 3 m = singV 3 := by decide

theorem c123_top_not_mem : top4V ∉ nonTop4 \ ({bot4V} : Set (Vertex 4)) := fun h ↦ h.1 rfl

/-- **Cell `{1,2,3}`, the private-bottom closure on a face `i ≥ 2`.** For a DPV polynomial `Q`
in the cell `W3SuppEq Q {1,2,3}` with `r ≥ 2`, if the lower tops of `R = complementPoly Q` do not
depend on the vertices `sigW i m` (`m ≠ i`), then `False`. -/
theorem false_of_dpv_cell123_ttWr [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {1, 2, 3})
    (hr : 2 ≤ globalMinOrderBT (dpvCandR h)) {i j : Fin 5} (hi : 2 ≤ i) (hj : 2 ≤ j)
    (hji : j ≠ i)
    (hindep : ∀ m : Fin 5, m ≠ i → ttWr (complementPoly Q) (sigW i m) = 0) : False := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  have hMA : IsMultiAffine (complementPoly Q) := (dpvCandR h).multiAffine
  refine false_of_dpv_infCommonField h
    ⟨{i, j}, nonTop4 \ {bot4V}, bot4V, c123_top_not_mem, by decide, fun h ↦ h.2 rfl, ?_, ?_⟩
  · intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact infFaceDominant_of_w3SuppEq_123 h hT hr hi
    · rw [Finset.mem_singleton.mp hk]
      exact infFaceDominant_of_w3SuppEq_123 h hT hr hj
  · exact infCommonField_of_ttWr_eq_zero hMA hji (infFaceDominant_of_w3SuppEq_123 h hT hr hi)
      hindep

/-- **Face 4.** A DPV polynomial in the cell `{1,2,3}` with `r ≥ 2` whose lower top
`-c10/c11` of `R = complementPoly Q` does not depend on `singV 3` does not exist. -/
theorem false_of_dpv_cell123_ttWr_face4 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {1, 2, 3})
    (hr : 2 ≤ globalMinOrderBT (dpvCandR h)) (hW : ttWr (complementPoly Q) (singV 3) = 0) :
    False :=
  false_of_dpv_cell123_ttWr h hT hr (i := 4) (j := 3) (by decide) (by decide) (by decide)
    fun m hm ↦ by rw [sigW_four m hm]; exact hW

/-- **Face 2.** The same with `singV 1` and `singV 2`. -/
theorem false_of_dpv_cell123_ttWr_face2 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {1, 2, 3})
    (hr : 2 ≤ globalMinOrderBT (dpvCandR h)) (hW1 : ttWr (complementPoly Q) (singV 1) = 0)
    (hW2 : ttWr (complementPoly Q) (singV 2) = 0) : False :=
  false_of_dpv_cell123_ttWr h hT hr (i := 2) (j := 3) (by decide) (by decide) (by decide)
    fun m hm ↦ by rcases sigW_two m hm with h' | h' <;> rw [h'] <;> assumption

/-- **Face 3.** The same with `singV 2` and `singV 3`. -/
theorem false_of_dpv_cell123_ttWr_face3 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {1, 2, 3})
    (hr : 2 ≤ globalMinOrderBT (dpvCandR h)) (hW2 : ttWr (complementPoly Q) (singV 2) = 0)
    (hW3 : ttWr (complementPoly Q) (singV 3) = 0) : False :=
  false_of_dpv_cell123_ttWr h hT hr (i := 3) (j := 4) (by decide) (by decide) (by decide)
    fun m hm ↦ by rcases sigW_three m hm with h' | h' <;> rw [h'] <;> assumption

/-- **The sub-cases of residual A closed by LO-123-SIGMA.** A DPV polynomial in the cell `{1,2,3}`
with `r ≥ 2` does not exist if, for `R = complementPoly Q`, `ttWr R (singV 3) = 0`, or
`ttWr R (singV 1) = ttWr R (singV 2) = 0`. What remains of residual A at `r ≥ 3` is therefore
`ttWr R (singV 3) ≠ 0` together with `ttWr R (singV 1) ≠ 0 ∨ ttWr R (singV 2) ≠ 0`. -/
theorem false_of_dpv_cell123_ttWr_cases [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {1, 2, 3})
    (hr : 2 ≤ globalMinOrderBT (dpvCandR h))
    (hW : ttWr (complementPoly Q) (singV 3) = 0 ∨
      (ttWr (complementPoly Q) (singV 1) = 0 ∧ ttWr (complementPoly Q) (singV 2) = 0)) :
    False := by
  rcases hW with hW | ⟨hW1, hW2⟩
  · exact false_of_dpv_cell123_ttWr_face4 h hT hr hW
  · exact false_of_dpv_cell123_ttWr_face2 h hT hr hW1 hW2

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
