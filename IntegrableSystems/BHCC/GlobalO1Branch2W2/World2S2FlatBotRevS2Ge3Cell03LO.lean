/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3CopyClass
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2R2PolePathGeneric
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2SPACells

/-!
# The DPV cell `{0,3}`, `a = 0`: the leading-order identity at infinity and the pole path

Lean objectives 1 and 2 of `docs/conjectures/o1-dpv-cell03-inf04.md` (rounds
`docs/research/rounds/20261206-O1-cell03-inf04/` and `20261206-O1-cell03-polepath-kill/`).

## (LO): Lemma INF along a line through the degenerate upper point

Along the line `a(λ) = Λ(x) + λ η` of initial data through the layered point
(`loLine x η`), the bottom-at-infinity profiles `Ψ_i(λ)` (`S2Z.infUpSer`, `CopyClass`) start at
the degenerate upper layered point `U(x) = oneStepProfY R x 0 = (x₁; x₂; x₃; -β/α; 0)` for every
face (`coeff_zero_infUpSer_loLine`), and their first-order coefficient is the linear map
`J_i = offPoleMap R (x₁, x₂, x₃) i` (`coeff_one_infUpSer_loLine`): `η` at the slots of weight
below three, and at the slot `lagW3 q` the derivative of the lower top `-c10/c11` of the lower
face `m = i.succAbove q` in the direction `η ∘ d_m`. The coefficient of `λ^(k+a)` of
`infSeries_cross` is (LO) (`lo_cross_inf`): `H(J_i η) L(J_j η) = H(J_j η) L(J_i η)` for the
leading forms `H` of `B + cA` and `L` of `A` at `U(x)`. Only `IsMultiAffine R`,
`Consistent5 (polyFn R)` and `α(x₁, x₂, x₃) ≠ 0` are used.

In the cell (`W3SuppEq Q {0,3}`, zero `W₂` gradients, `r ≥ 2`, `A(x) ≠ 0`) the off-pole gradient
vanishes off `lagW3 0 = 0111` and `lagW3 3 = 1110` (`offPoleGrad_supp_cell03A0`, the item (C1)
of the note), so `J_i = loJ g0 g3 i` with
`θ_m = g0 η(d_m(0111)) + g3 η(d_m(1110))` (`offPoleMap_eq_loJ`), and (LO) holds with these explicit
maps (`dpvCell03A0_lo`); `g0, g3 ≠ 0` at generic `x` (`offPoleGrad_lagW3_ne_zero_cell03`).

## The pole path for the faces `0` and `4`, every `r ≥ 2`

`polePath_04_residue`: if the leading forms are `H = G αH Λ`, `L = G αL` (scenario S) or
`H = G αH`, `L = G αL Λ`, with `Λ` linear with `W₃` coefficients `(g0, 0, 0, g3)` and
`Λ ∘ J_0 = Λ ∘ J_4`, then for every class of lower faces with equal pole `poleCForm m η = c₀`,
the signed sum `∑ pole04Coef g m · D_r(z_m)` vanishes, with `pole04Coef g = (-g0, g0, 0, -g3, g3)`.
This is the partial-fraction step of section 7 of the note, for `r = 2` and `r ≥ 3`
(`polePath_partialFrac_of_P1_pair` + `partialFrac_sum_res_eq_zero`).
`dpv_polePath_04_residue` discharges every hypothesis on `R` and `x` for a DPV polynomial with
`r ≥ 2` at generic `x`. `eq_zero_of_classSums`: a face whose pole is not shared by another face
with nonzero coefficient has `pole04Coef g m · D_r(z_m) = 0`.

## Not formalized here

* the step from the residue classes to `D_r = 0` (the `W₁` coefficients of `grad bb`, the layer
  rule and the pure-`W₁` vanishing of section 7);
* Theorem LO-04 (the classification of `(H, L)` with `Φ = H/L` invariant under `M`) and the
  cascade of section 4; so the cell is **not** closed here.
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

/-! ### 1. The line through the layered point -/

/-- The line `a(λ) = Λ(x) + λ η` of initial data through the layered point `Λ(x)`
(`x_k` on the initial vertices of weight `k`, `k = 1, 2, 3`, and `0` at the bottom). -/
def loLine (x : Fin 4 → K) (η : Vertex 5 → K) : InitialVertex 4 → PowerSeries K :=
  fun M ↦ PowerSeries.C (layA (midTriple x) M) + PowerSeries.C (η M.1) * PowerSeries.X

private theorem lo_weight_ins_true (m : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth m true v : Vertex 5) = Cube.weight v + 1 := by
  revert m v; decide

private theorem lo_weight_ins_false_lt (m : Fin 5) (v : Vertex 4) (hv : v ≠ top4V) :
    Cube.weight (Fin.insertNth m false v : Vertex 5) < 4 := by
  revert m v; decide

private theorem lo_weight_ins_false_top (m : Fin 5) :
    ¬ Cube.weight (Fin.insertNth m false top4V : Vertex 5) < 4 := by
  revert m; decide

private theorem lo_missCoord (i : Fin 5) (v : Vertex 4) (hv : Cube.weight v = 3) :
    missCoord (Fin.insertNth i true v : Vertex 5) = i.succAbove (lagW3Idx v) := by
  revert i v; decide

private theorem lo_midProf_top (m₀ : Fin 3 → K) : midProf m₀ top4V = 0 := by
  rw [midProf_eq_layV, (by decide : Cube.weight top4V = 4)]
  simp [layV]

private theorem lo_pderiv_eq_zero {F : MvPolynomial (Vertex 4) K} {w : Vertex 4}
    (h : F.degreeOf w = 0) : pderiv w F = 0 :=
  MvPolynomial.pderiv_eq_zero_of_notMem_vars fun hm ↦ (mem_vars_iff_degreeOf_ne_zero.mp hm) h

/-- Along the line, the substitution of lower face `m` is the linear series at the layered
middle profile in the direction `lowEta η m`. -/
theorem eval₂_loLine_lowSub (x : Fin 4 → K) (η : Vertex 5 → K) (m : Fin 5)
    (F : MvPolynomial (Vertex 4) K) :
    eval₂ PowerSeries.C (loLine x η) (S2Z.lowSub m F) =
      eval₂ PowerSeries.C (linSer (midProf (midTriple x)) (lowEta η m)) F := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [S2Z.lowSub, aeval_C, MvPolynomial.algebraMap_eq, eval₂_C, eval₂_C]
  | add p q hp hq => rw [map_add, eval₂_add, eval₂_add, hp, hq]
  | mul_X p v hp =>
    rw [map_mul, eval₂_mul, eval₂_mul, hp]
    congr 1
    rw [S2Z.lowSub, aeval_X, eval₂_X]
    by_cases hv : v = top4V
    · subst hv
      rw [dite_eq_right (lo_weight_ins_false_top m), eval₂_zero]
      simp [linSer, lowEta, lo_midProf_top]
    · rw [dite_eq_left (lo_weight_ins_false_lt m v hv), eval₂_X]
      have hZ := congrFun (lowZ_layA (midTriple x) m) v
      rw [lowZ_apply_of_eq (layA (midTriple x))
        (M := ⟨Fin.insertNth m false v, lo_weight_ins_false_lt m v hv⟩) rfl] at hZ
      simp only [loLine, linSer, lowEta, ite_eq_right hv, hZ]

/-- `lowerAInf4` of `polyFn R` is the substitution of lower face `m` into `c11`. -/
theorem lowerAInf4_polyFn_eq_lowSub [Infinite K] {R : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine R) (m : Fin 5) :
    lowerAInf4 (polyFn R) m = S2Z.lowSub m (botTopC11 R) :=
  MvPolynomial.funext fun a ↦ by rw [eval_lowerAInf4_polyFn hMA, eval_lowSub]

/-- `lowerBInf4` of `polyFn R` is the substitution of lower face `m` into `c10`. -/
theorem lowerBInf4_polyFn_eq_lowSub [Infinite K] {R : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine R) (m : Fin 5) :
    lowerBInf4 (polyFn R) m = S2Z.lowSub m (botTopC10 R) :=
  MvPolynomial.funext fun a ↦ by rw [eval_lowerBInf4_polyFn hMA, eval_lowSub]

/-- The first-order coefficient of `-qB / qA` in `K⟦λ⟧`. -/
theorem coeff_one_neg_mul_inv (qA qB : PowerSeries K)
    (h : PowerSeries.constantCoeff qA ≠ 0) :
    PowerSeries.coeff 1 (-qB * qA⁻¹) =
      (PowerSeries.coeff 0 qB * PowerSeries.coeff 1 qA -
          PowerSeries.coeff 1 qB * PowerSeries.coeff 0 qA) / PowerSeries.coeff 0 qA ^ 2 := by
  set t := -qB * qA⁻¹
  have ht : t * qA = -qB := by
    simp only [t, mul_assoc, PowerSeries.inv_mul_cancel _ h, mul_one]
  have h0 : PowerSeries.coeff 0 qA ≠ 0 := by
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have e0 := congrArg (PowerSeries.coeff 0) ht
  have e1 := congrArg (PowerSeries.coeff 1) ht
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, map_neg] at e0
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, Finset.sum_cons,
    Finset.Nat.antidiagonal_zero, Finset.map_singleton, Finset.sum_singleton, map_neg] at e1
  simp only [Function.Embedding.coe_prodMap, Prod.map_apply, Function.Embedding.coeFn_mk,
    Nat.succ_eq_add_one, zero_add, Function.Embedding.refl_apply] at e0 e1
  field_simp
  linear_combination (PowerSeries.coeff 0 qA) * e1 - (PowerSeries.coeff 1 qA) * e0


variable {R : MvPolynomial (Vertex 4) K}

theorem eval₂_loLine_lowerAInf4 [Infinite K] (hMA : IsMultiAffine R) (x : Fin 4 → K)
    (η : Vertex 5 → K) (m : Fin 5) :
    eval₂ PowerSeries.C (loLine x η) (lowerAInf4 (polyFn R) m) =
      eval₂ PowerSeries.C (linSer (midProf (midTriple x)) (lowEta η m)) (botTopC11 R) := by
  rw [lowerAInf4_polyFn_eq_lowSub hMA, eval₂_loLine_lowSub]

theorem eval₂_loLine_lowerBInf4 [Infinite K] (hMA : IsMultiAffine R) (x : Fin 4 → K)
    (η : Vertex 5 → K) (m : Fin 5) :
    eval₂ PowerSeries.C (loLine x η) (lowerBInf4 (polyFn R) m) =
      eval₂ PowerSeries.C (linSer (midProf (midTriple x)) (lowEta η m)) (botTopC10 R) := by
  rw [lowerBInf4_polyFn_eq_lowSub hMA, eval₂_loLine_lowSub]

/-- Along the line, the lower slope at infinity has constant coefficient `α(x)`. -/
theorem constantCoeff_loLine_lowerAInf4 [Infinite K] (hMA : IsMultiAffine R) (x : Fin 4 → K)
    (η : Vertex 5 → K) (m : Fin 5) :
    PowerSeries.constantCoeff (eval₂ PowerSeries.C (loLine x η) (lowerAInf4 (polyFn R) m)) =
      eval (midTriple x) (allDegAlpha R) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, eval₂_loLine_lowerAInf4 hMA,
    coeff_zero_linSer, (eval_midProf_botTopC11_C10 hMA _).1]

private theorem lo_weight_cases (v : Vertex 4) :
    Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 ∨
      v = top4V := by
  revert v; decide

private theorem lo_weight_top_ins (i : Fin 5) :
    Cube.weight (Fin.insertNth i true top4V : Vertex 5) = 5 := by
  revert i; decide

/-- **The base point.** Along the line, every upper profile at infinity starts at the degenerate
upper layered point `U(x) = oneStepProfY R x 0 = (x₁; x₂; x₃; -β/α; 0)`. -/
theorem coeff_zero_infUpSer_loLine [Infinite K] (hMA : IsMultiAffine R) (x : Fin 4 → K)
    (η : Vertex 5 → K) (i : Fin 5)
    (v : Vertex 4) :
    PowerSeries.coeff 0 (S2Z.infUpSer (polyFn R) (loLine x η) i v) = oneStepProfY R x 0 v := by
  have hw := lo_weight_ins_true i v
  rcases lo_weight_cases v with h | h | h | h | h
  · have hlt : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
    have hf : weightFin5 v = 0 := Fin.ext h
    simp only [S2Z.infUpSer, dite_eq_left hlt, loLine, oneStepProfY, hf, layA, hw, h]
    simp [layV, midTriple]
  · have hlt : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
    have hf : weightFin5 v = 1 := Fin.ext h
    simp only [S2Z.infUpSer, dite_eq_left hlt, loLine, oneStepProfY, hf, layA, hw, h]
    simp [layV, midTriple]
  · have hlt : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
    have hf : weightFin5 v = 2 := Fin.ext h
    simp only [S2Z.infUpSer, dite_eq_left hlt, loLine, oneStepProfY, hf, layA, hw, h]
    simp [layV, midTriple]
  · have hlt : ¬ Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
    have h4 : Cube.weight (Fin.insertNth i true v : Vertex 5) = 4 := by omega
    have hf : weightFin5 v = 3 := Fin.ext h
    simp only [S2Z.infUpSer, dite_eq_right hlt, ite_eq_left h4, oneStepProfY, hf]
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_neg, PowerSeries.constantCoeff_inv,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      eval₂_loLine_lowerAInf4 hMA, eval₂_loLine_lowerBInf4 hMA, coeff_zero_linSer, coeff_zero_linSer,
      (eval_midProf_botTopC11_C10 hMA _).1, (eval_midProf_botTopC11_C10 hMA _).2]
    simp [x4Val, div_eq_mul_inv]
  · subst h
    have h5 := lo_weight_top_ins i
    have hlt : ¬ Cube.weight (Fin.insertNth i true top4V : Vertex 5) < 4 := by omega
    have h4 : ¬ Cube.weight (Fin.insertNth i true top4V : Vertex 5) = 4 := by omega
    simp only [S2Z.infUpSer, dite_eq_right hlt, ite_eq_right h4, oneStepProfY, weightFin5_top4V]
    simp

/-- The first-order coefficient of the lower top `-c10/c11` along the direction `lowEta η m`:
the off-pole gradient paired with `lowVec m η`. -/
theorem lo_first_order_sum (hMA : IsMultiAffine R) (m₀ : Fin 3 → K)
    (hα : eval m₀ (allDegAlpha R) ≠ 0) (m : Fin 5) (η : Vertex 5 → K) :
    (eval m₀ (allDegBeta R) * ∑ w, eval (midProf m₀) (pderiv w (botTopC11 R)) * lowEta η m w -
        (∑ w, eval (midProf m₀) (pderiv w (botTopC10 R)) * lowEta η m w) *
          eval m₀ (allDegAlpha R)) / eval m₀ (allDegAlpha R) ^ 2 =
      ∑ w, offPoleGrad R m₀ w * lowVec m η w := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hb : w = bot4V
  · subst hb
    rw [lo_pderiv_eq_zero (botTopC11_deg_bot_top hMA).1,
      lo_pderiv_eq_zero (botTopC10_deg_bot_top hMA).1]
    simp [offPoleGrad]
  by_cases ht : w = top4V
  · subst ht
    simp [offPoleGrad, lowEta]
  have hn : ¬ (w = bot4V ∨ w = top4V) := not_or.mpr ⟨hb, ht⟩
  simp only [offPoleGrad, lowVec, lowEta, ite_eq_right hn, ite_eq_right ht]
  field_simp
  ring

/-- **The first-order map.** Along the line, the first-order coefficient of the upper profile
`Ψ_i` at infinity is `J_i η = offPoleMap R (x₁, x₂, x₃) i η`: `η` at the slots of weight below
three, and at the slot `lagW3 q` the derivative of the lower top of face `m = i.succAbove q`,
`∑_w ∇(-c10/c11)(w) · η(d_m(w))`. -/
theorem coeff_one_infUpSer_loLine [Infinite K] (hMA : IsMultiAffine R) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha R) ≠ 0) (η : Vertex 5 → K) (i : Fin 5)
    (v : Vertex 4) :
    PowerSeries.coeff 1 (S2Z.infUpSer (polyFn R) (loLine x η) i v) =
      offPoleMap R (midTriple x) i η v := by
  have hw := lo_weight_ins_true i v
  rcases lo_weight_cases v with h | h | h | h | h
  · have hlt : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
    have h3 : Cube.weight v < 3 := by omega
    simp only [S2Z.infUpSer, dite_eq_left hlt, loLine, offPoleMap, ite_eq_left h3]
    simp
  · have hlt : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
    have h3 : Cube.weight v < 3 := by omega
    simp only [S2Z.infUpSer, dite_eq_left hlt, loLine, offPoleMap, ite_eq_left h3]
    simp
  · have hlt : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
    have h3 : Cube.weight v < 3 := by omega
    simp only [S2Z.infUpSer, dite_eq_left hlt, loLine, offPoleMap, ite_eq_left h3]
    simp
  · have hlt : ¬ Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
    have h4 : Cube.weight (Fin.insertNth i true v : Vertex 5) = 4 := by omega
    have h3 : ¬ Cube.weight v < 3 := by omega
    simp only [S2Z.infUpSer, dite_eq_right hlt, ite_eq_left h4, offPoleMap, ite_eq_right h3, ite_eq_left h]
    rw [lo_missCoord i v h]
    set m := i.succAbove (lagW3Idx v)
    have hA0 : PowerSeries.constantCoeff
        (eval₂ PowerSeries.C (loLine x η) (lowerAInf4 (polyFn R) m)) ≠ 0 := by
      rw [constantCoeff_loLine_lowerAInf4 hMA]; exact hα
    rw [coeff_one_neg_mul_inv _ _ hA0, eval₂_loLine_lowerAInf4 hMA, eval₂_loLine_lowerBInf4 hMA,
      coeff_zero_linSer, coeff_zero_linSer, coeff_one_linSer, coeff_one_linSer,
      (eval_midProf_botTopC11_C10 hMA _).1, (eval_midProf_botTopC11_C10 hMA _).2]
    exact lo_first_order_sum hMA _ hα m η
  · subst h
    have h5 := lo_weight_top_ins i
    have hlt : ¬ Cube.weight (Fin.insertNth i true top4V : Vertex 5) < 4 := by omega
    have h4 : ¬ Cube.weight (Fin.insertNth i true top4V : Vertex 5) = 4 := by omega
    have h3 : ¬ Cube.weight top4V < 3 := by decide
    have h3' : ¬ Cube.weight top4V = 3 := by decide
    simp only [S2Z.infUpSer, dite_eq_right hlt, ite_eq_right h4, offPoleMap, ite_eq_right h3, ite_eq_right h3']
    simp

/-- **(LO), the leading-order identity at infinity.** Let `R` be multiaffine with
`Consistent5 (polyFn R)` over an infinite field, and `x` with `α(x₁, x₂, x₃) ≠ 0`. Let
`U = oneStepProfY R x 0` be the degenerate upper layered point, `H` the degree-`k` part of
`B + c A` at `U` and `L` the degree-`a` part of `A` at `U` (`B = R|_{X_top = 0}`,
`A = ∂_top R`), with all lower parts zero. Then for all faces `i, j` and every direction `η`,
`H(J_i η) L(J_j η) = H(J_j η) L(J_i η)` with `J_i = offPoleMap R (x₁, x₂, x₃) i`.
Proof: the coefficient of `λ^(k+a)` of Lemma INF (`infSeries_cross`) along the line
`a(λ) = Λ(x) + λ η` (`lowestPart_degSlope_order`). -/
theorem lo_cross_inf [Infinite K] (hMA : IsMultiAffine R) (hc : Consistent5 (polyFn R))
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha R) ≠ 0) (c : K) (k a : ℕ)
    (hk : ∀ n < k, homogPartBT n (shiftPolyBT (oneStepProfY R x 0) (topAt c R)) = 0)
    (ha : ∀ n < a, homogPartBT n (shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R)) = 0)
    (η : Vertex 5 → K) (i j : Fin 5) :
    eval (offPoleMap R (midTriple x) i η)
        (homogPartBT k (shiftPolyBT (oneStepProfY R x 0) (topAt c R))) *
      eval (offPoleMap R (midTriple x) j η)
        (homogPartBT a (shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R))) =
    eval (offPoleMap R (midTriple x) j η)
        (homogPartBT k (shiftPolyBT (oneStepProfY R x 0) (topAt c R))) *
      eval (offPoleMap R (midTriple x) i η)
        (homogPartBT a (shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R))) := by
  have hq (m : Fin 5) : PowerSeries.constantCoeff
      (eval₂ PowerSeries.C (loLine x η) (lowerAInf4 (polyFn R) m)) ≠ 0 := by
    rw [constantCoeff_loLine_lowerAInf4 hMA]; exact hα
  have hcr := infSeries_cross hMA hc (loLine x η) hq i j
  have h := lowestPart_degSlope_order R c (oneStepProfY R x 0) k a hk ha _ _
    (coeff_zero_infUpSer_loLine hMA x η i) (coeff_zero_infUpSer_loLine hMA x η j) hcr
  have e1 (l : Fin 5) : (fun v ↦ PowerSeries.coeff 1 (S2Z.infUpSer (polyFn R) (loLine x η) l v)) =
      offPoleMap R (midTriple x) l η := funext (coeff_one_infUpSer_loLine hMA hα η l)
  rwa [e1 i, e1 j] at h


/-! ### 2. The first-order map in the cell `{0,3}`, `a = 0` -/

/-- With `botTopDisc P` free of degree-one terms on the layer and `A(x) ≠ 0`, the off-pole
gradient at a middle vertex is `-(∂_v P)(x_layered) / A(x)`. -/
theorem offPoleGrad_eq_neg_div_allDegA {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hΔ : allDegDisc P = 0) {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hA : eval x (allDegA P) ≠ 0)
    (hV : homogPartBT 1 (shiftPolyBT (midProf (midTriple x)) (botTopDisc P)) = 0)
    {v : Vertex 4} (hvb : v ≠ bot4V) (hvt : v ≠ top4V) :
    offPoleGrad P (midTriple x) v = -eval (splitProfX P x) (pderiv v P) / eval x (allDegA P) := by
  have hbt := botTopDisc_deg_bot_top hMA
  have hD0 : eval (splitProfX P x) (pderiv v (botTopDisc P)) = 0 := by
    rw [eval_splitProfX_eq_eval_midProf_of_degreeOf_eq_zero P x
      (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt v bot4V _).trans_eq hbt.1))
      (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt v top4V _).trans_eq hbt.2))]
    exact eval_pderiv_eq_zero_of_homogPartBT_one_eq_zero hV v
  have hL := alpha_mul_eval_splitProfX_pderiv hMA hΔ hα v
  rw [hD0, add_zero, eval_splitProfX_pderiv_pderiv_bot4V hMA hα hvb hvt] at hL
  have hs : eval (splitProfX P x) (pderiv v P) =
      -(eval x (allDegA P) * offPoleGrad P (midTriple x) v) :=
    mul_left_cancel₀ hα (by linear_combination hL)
  rw [hs]
  field_simp

/-- A zero cleared gradient gives a zero off-pole gradient (same hypotheses). -/
theorem offPoleGrad_eq_zero_of_clearedGradX_eq_zero {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha P) ≠ 0) (hA : eval x (allDegA P) ≠ 0)
    (hV : homogPartBT 1 (shiftPolyBT (midProf (midTriple x)) (botTopDisc P)) = 0)
    {v : Vertex 4} (hvb : v ≠ bot4V) (hvt : v ≠ top4V) (hg : clearedGradX P v = 0) :
    offPoleGrad P (midTriple x) v = 0 := by
  have h := eval_clearedGradX P v x hα
  rw [hg, map_zero] at h
  have hs : eval (splitProfX P x) (pderiv v P) = 0 :=
    (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hα)
  rw [offPoleGrad_eq_neg_div_allDegA hMA hΔ hα hA hV hvb hvt, hs, neg_zero, zero_div]

private theorem lo_middle_cases (w : Vertex 4) (hb : w ≠ bot4V) (ht : w ≠ top4V) :
    (∃ q : Fin 4, w = singV q) ∨ (∃ k : Fin 6, w = w2V k) ∨ ∃ q : Fin 4, w = lagW3 q := by
  revert w; decide

/-- **(C1) in Lean.** In the cell `{0,3}` with zero `W₂` gradients (`a = 0`) and `r ≥ 2`, at every
`x` with `α(x) ≠ 0` and `A(x) ≠ 0`, the off-pole gradient of `R = complementPoly Q` (the gradient of
the lower top `-c10/c11` at the layered point) vanishes off `lagW3 0` and `lagW3 3`. -/
theorem offPoleGrad_supp_cell03A0 [IsAlgClosed K] [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {0, 3})
    (hr : 2 ≤ globalMinOrderBT (dpvCandR h))
    (ha : ∀ k : Fin 6, clearedGradX (complementPoly Q) (w2V k) = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0)
    (hA : eval x (allDegA (complementPoly Q)) ≠ 0) (w : Vertex 4) (h0 : w ≠ lagW3 0)
    (h3 : w ≠ lagW3 3) : offPoleGrad (complementPoly Q) (midTriple x) w = 0 := by
  set R := complementPoly Q
  have hMAR : IsMultiAffine R := (dpvCandR h).multiAffine
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_aw3 h.hΔ
  have hV : homogPartBT 1 (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) = 0 :=
    homogPartBT_lt_globalMinOrderBT_eq_zero (dpvCandR h) (by omega) _
  by_cases hb : w = bot4V
  · subst hb; simp [offPoleGrad]
  by_cases ht : w = top4V
  · subst ht; simp [offPoleGrad]
  rcases lo_middle_cases w hb ht with ⟨q, rfl⟩ | ⟨k, rfl⟩ | ⟨q, rfl⟩
  · exact offPoleGrad_singV_eq_zero_of_hvanQ h hα q
  · exact offPoleGrad_eq_zero_of_clearedGradX_eq_zero hMAR hΔR hα hA hV hb ht (ha k)
  · refine offPoleGrad_eq_zero_of_clearedGradX_eq_zero hMAR hΔR hα hA hV hb ht ?_
    by_contra hne
    have hq := (hT q).mp hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact h0 rfl
    · exact h3 rfl

/-- The first-order map of the note for an off-pole gradient supported on `lagW3 0 = 0111` and
`lagW3 3 = 1110` with values `g0`, `g3`: `η` at the slots of weight below three, and at the slot
`lagW3 q` of face `i`, with `m = i.succAbove q`, `θ_m = g0 η(d_m(0111)) + g3 η(d_m(1110))`. -/
def loJ (g0 g3 : K) (i : Fin 5) (η : Vertex 5 → K) (v : Vertex 4) : K :=
  if Cube.weight v < 3 then η (Fin.insertNth i true v)
  else if Cube.weight v = 3 then
    g0 * η (Fin.insertNth (i.succAbove (lagW3Idx v)) false (lagW3 0)) +
      g3 * η (Fin.insertNth (i.succAbove (lagW3Idx v)) false (lagW3 3))
  else 0

private theorem lo_lagW3_ne : lagW3 0 ≠ lagW3 3 := by decide

theorem lo_lagW3_nbt (q : Fin 4) : ¬ (lagW3 q = bot4V ∨ lagW3 q = top4V) := by
  revert q; decide

/-- `offPoleMap` is `loJ` when the off-pole gradient is supported on `lagW3 0`, `lagW3 3`. -/
theorem offPoleMap_eq_loJ (P : MvPolynomial (Vertex 4) K) (m₀ : Fin 3 → K)
    (hsupp : ∀ w, w ≠ lagW3 0 → w ≠ lagW3 3 → offPoleGrad P m₀ w = 0) (i : Fin 5)
    (η : Vertex 5 → K) :
    offPoleMap P m₀ i η = loJ (offPoleGrad P m₀ (lagW3 0)) (offPoleGrad P m₀ (lagW3 3)) i η := by
  funext v
  unfold offPoleMap loJ
  split_ifs with h1 h2
  · rfl
  · rw [Finset.sum_eq_add (lagW3 0) (lagW3 3) lo_lagW3_ne
      (fun w _ hw ↦ by rw [hsupp w hw.1 hw.2, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp only [lowVec, ite_eq_right (lo_lagW3_nbt 0), ite_eq_right (lo_lagW3_nbt 3)]
  · rfl

/-- **(LO) in the cell `{0,3}`, `a = 0`, with the explicit first-order maps.** For a DPV polynomial
`Q` of the cell with `r ≥ 2`, `R = complementPoly Q`, and `x` with `α(x) ≠ 0`, `A(x) ≠ 0`: with
`g0`, `g3` the off-pole gradients of `R` at `lagW3 0`, `lagW3 3` and `U = oneStepProfY R x 0`,
the leading forms `H` of `B + c A` and `L` of `A` at `U` satisfy
`H(J_i η) L(J_j η) = H(J_j η) L(J_i η)` for all faces `i, j` and all `η`, `J_i = loJ g0 g3 i`. -/
theorem dpvCell03A0_lo [IsAlgClosed K] [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {0, 3})
    (hr : 2 ≤ globalMinOrderBT (dpvCandR h))
    (ha : ∀ k : Fin 6, clearedGradX (complementPoly Q) (w2V k) = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0)
    (hA : eval x (allDegA (complementPoly Q)) ≠ 0) (c : K) (k a : ℕ)
    (hk : ∀ n < k, homogPartBT n (shiftPolyBT (oneStepProfY (complementPoly Q) x 0)
      (topAt c (complementPoly Q))) = 0)
    (ha' : ∀ n < a, homogPartBT n (shiftPolyBT (oneStepProfY (complementPoly Q) x 0)
      (pderiv top4V (complementPoly Q))) = 0)
    (η : Vertex 5 → K) (i j : Fin 5) :
    let R := complementPoly Q
    let U := oneStepProfY R x 0
    let H := homogPartBT k (shiftPolyBT U (topAt c R))
    let L := homogPartBT a (shiftPolyBT U (pderiv top4V R))
    let g0 := offPoleGrad R (midTriple x) (lagW3 0)
    let g3 := offPoleGrad R (midTriple x) (lagW3 3)
    eval (loJ g0 g3 i η) H * eval (loJ g0 g3 j η) L =
      eval (loJ g0 g3 j η) H * eval (loJ g0 g3 i η) L := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  intro R U H L g0 g3
  have hsupp := offPoleGrad_supp_cell03A0 h hT hr ha hα hA
  have hJ (l : Fin 5) : offPoleMap R (midTriple x) l η = loJ g0 g3 l η :=
    offPoleMap_eq_loJ R (midTriple x) hsupp l η
  have hlo := lo_cross_inf (dpvCandR h).multiAffine (dpvCandR h).consistent hα c k a hk ha' η i j
  rwa [hJ i, hJ j] at hlo

/-- In the cell, `g0` and `g3` are nonzero wherever the cleared gradients of `R` at `lagW3 0`,
`lagW3 3` are (in particular at generic `x`). -/
theorem offPoleGrad_lagW3_ne_zero_cell03 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hr : 2 ≤ globalMinOrderBT (dpvCandR h)) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0) {q : Fin 4}
    (hg : eval x (clearedGradX (complementPoly Q) (lagW3 q)) ≠ 0) :
    offPoleGrad (complementPoly Q) (midTriple x) (lagW3 q) ≠ 0 :=
  offPoleGrad_ne_zero_of_eval_clearedGradX_ne_zero (dpvCandR h).multiAffine
    (allDegDisc_rev_aw3 h.hΔ) hα
    (homogPartBT_lt_globalMinOrderBT_eq_zero (dpvCandR h) (by omega) _)
    (fun hb ↦ lo_lagW3_nbt q (Or.inl hb)) (fun ht ↦ lo_lagW3_nbt q (Or.inr ht)) hg


/-! ### 3. The pole path for the faces `0` and `4`, every `r ≥ 2` -/

/-- The signed coefficients of the five lower faces in the pole-path identity of the pair
`(0, 4)` for a linear form with `W₃` coefficients `g`: face `0` contributes `g q` at the lower face
`q + 1`, face `4` contributes `-g q` at the lower face `q`; with `g 1 = g 2 = 0` this is
`(-g0, g0, 0, -g3, g3)`. -/
def pole04Coef (g : Fin 4 → K) : Fin 5 → K := ![-g 0, g 0, 0, -g 3, g 3]

/-- **The pole path for the faces `0` and `4`, every `r ≥ 2` (note, section 7).** Let the leading
forms at `U = oneStepProfY R x 0` of `B + c A` and `A` be `H = G·αH·Λ`, `L = G·αL` (scenario S,
`Λ = λ₁`), or `H = G·αH`, `L = G·αL·Λ` (the case `ord B < a`), with `Λ` linear, free of the top,
with `W₃` coefficients `g` and `g 1 = g 2 = 0`, and `Λ(J_0 η') = Λ(J_4 η')` for all `η'`. Then for
every `η` with `G(J_0 η), G(J_4 η) ≠ 0` and every value `c₀`, the signed sum of the order-`r`
parts `D_r(z_m)` of the discriminant over the lower faces `m` whose pole `poleCForm m η` equals
`c₀` vanishes:
`∑_{m : p_m = c₀} pole04Coef g m · D_r(lowEta η m) = 0`.
This is `polePath_partialFrac_of_P1_pair` (valid for `r = 2` and `r ≥ 3`) for the pair `(0, 4)`,
followed by the partial-fraction residue extraction `partialFrac_sum_res_eq_zero`. -/
theorem polePath_04_residue [Infinite K] [DecidableEq K]
    {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R) (hcons : Consistent5 (polyFn R))
    (hΔR : allDegDisc R = 0) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha R) ≠ 0) (hAx : eval x (allDegA R) ≠ 0)
    (hW0R : wronskian0 R = 0) (hA1R : clearedA1 R = 0) (hB1R : clearedB1 R = 0)
    (hvanQ_pole : ∀ v : Vertex 4, eval (poleW0 R x) (pderiv v R) = 0)
    {r : ℕ} (hr2 : 2 ≤ r)
    (hDr_van : ∀ n < r, homogPartBT n (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) = 0)
    {c : K} {k a_ord : ℕ} (hk1 : 1 ≤ k) (ha1 : 1 ≤ a_ord)
    (hk_lt : ∀ n < k, homogPartBT n (shiftPolyBT (oneStepProfY R x 0) (topAt c R)) = 0)
    (ha_lt : ∀ n < a_ord, homogPartBT n (shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R)) = 0)
    {G Λ : MvPolynomial (Vertex 4) K} {αH αL : K} (hαH : αH ≠ 0) (hαL : αL ≠ 0)
    (hG_MA : ∀ v : Vertex 4, G.degreeOf v ≤ 1) (hG_top : G.degreeOf top4V = 0)
    (hΛ_hom : Λ.IsHomogeneous 1) (hΛ_top : Λ.degreeOf top4V = 0)
    {g : Fin 4 → K} (hΛ_w3 : ∀ q : Fin 4, pderiv (lagW3 q) Λ = C (g q))
    (hg1 : g 1 = 0) (hg2 : g 2 = 0)
    (hHL : (homogPartBT k (shiftPolyBT (oneStepProfY R x 0) (topAt c R)) = G * C αH ∧
            homogPartBT a_ord (shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R)) =
              G * (C αL * Λ)) ∨
           (homogPartBT k (shiftPolyBT (oneStepProfY R x 0) (topAt c R)) = G * (C αH * Λ) ∧
            homogPartBT a_ord (shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R)) = G * C αL))
    (hΛ_04 : ∀ η' : Vertex 5 → K,
      eval (tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η' 0) Λ =
      eval (tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η' 4) Λ)
    (hinf_tau : ∀ (η' : Vertex 5 → K) (m' : Fin 5),
      (fun v ↦ PowerSeries.coeff 1 (GlobalO1Branch2.infUpSer R x (etaSer η') m' 0 v -
        PowerSeries.C (oneStepProfY R x 0 v))) = tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η' m')
    {η : Vertex 5 → K}
    (hG0 : eval (tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η 0) G ≠ 0)
    (hG4 : eval (tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η 4) G ≠ 0) (c₀ : K) :
    ∑ m ∈ Finset.univ.filter (fun m ↦ poleCForm R (xShift0 R x 0) m η = c₀),
      pole04Coef g m *
        eval (lowEta η m) (homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))) =
      0 := by
  classical
  obtain ⟨K_c, B, hvan⟩ := polePath_partialFrac_of_P1_pair hMAR hcons hΔR hαx hAx hW0R hA1R
    hB1R hvanQ_pole hr2 hDr_van hk1 ha1 hk_lt ha_lt hαH hαL hG_MA hG_top hΛ_hom hΛ_top hΛ_w3 hHL
    hΛ_04 hinf_tau hG0 hG4
  refine partialFrac_sum_res_eq_zero hαx (S := Finset.univ) (K_c := K_c) (B := B)
    (res := fun m ↦ pole04Coef g m *
      eval (lowEta η m) (homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))))
    (c_val := fun m ↦ poleCForm R (xShift0 R x 0) m η) (fun t ht hgood ↦ ?_) c₀
  have hv := hvan t ht (fun m ↦ hgood m (Finset.mem_univ m))
  have s00 : (0 : Fin 5).succAbove 0 = 1 := by decide
  have s01 : (0 : Fin 5).succAbove 1 = 2 := by decide
  have s02 : (0 : Fin 5).succAbove 2 = 3 := by decide
  have s03 : (0 : Fin 5).succAbove 3 = 4 := by decide
  have s40 : (4 : Fin 5).succAbove 0 = 0 := by decide
  have s41 : (4 : Fin 5).succAbove 1 = 1 := by decide
  have s42 : (4 : Fin 5).succAbove 2 = 2 := by decide
  have s43 : (4 : Fin 5).succAbove 3 = 3 := by decide
  simp only [Fin.sum_univ_four, s00, s01, s02, s03, s40, s41, s42, s43, hg1, hg2] at hv
  have p0 : pole04Coef g 0 = -g 0 := rfl
  have p1 : pole04Coef g 1 = g 0 := rfl
  have p2 : pole04Coef g 2 = 0 := rfl
  have p3 : pole04Coef g 3 = -g 3 := rfl
  have p4 : pole04Coef g 4 = g 3 := rfl
  simp only [Fin.sum_univ_five, p0, p1, p2, p3, p4]
  linear_combination hv

/-- **The pole path for the faces `0` and `4` for a DPV polynomial, every `r ≥ 2`.** For `Q` with
`DoublePoleVanishData Q` and `r = globalMinOrderBT (dpvCandR h) ≥ 2` there is a nonzero `F` such
that `polePath_04_residue` holds at every `x` with `F(x) ≠ 0`, with all hypotheses on `R` and `x`
discharged: only the shape of the leading forms (`hHL` and the conditions on `G`, `Λ`) and the
genericity of `η` remain. No `W3SuppEq` hypothesis is used. -/
theorem dpv_polePath_04_residue [IsAlgClosed K] [CharZero K] [DecidableEq K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hr2 : 2 ≤ globalMinOrderBT (dpvCandR h)) :
    ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
      ∀ (c : K) (k a_ord : ℕ) (G Λ : MvPolynomial (Vertex 4) K) (αH αL : K) (g : Fin 4 → K),
      1 ≤ k → 1 ≤ a_ord →
      (∀ n < k, homogPartBT n (shiftPolyBT (oneStepProfY (complementPoly Q) x 0)
        (topAt c (complementPoly Q))) = 0) →
      (∀ n < a_ord, homogPartBT n (shiftPolyBT (oneStepProfY (complementPoly Q) x 0)
        (pderiv top4V (complementPoly Q))) = 0) →
      αH ≠ 0 → αL ≠ 0 → (∀ v : Vertex 4, G.degreeOf v ≤ 1) → G.degreeOf top4V = 0 →
      Λ.IsHomogeneous 1 → Λ.degreeOf top4V = 0 → (∀ q : Fin 4, pderiv (lagW3 q) Λ = C (g q)) →
      g 1 = 0 → g 2 = 0 →
      ((homogPartBT k (shiftPolyBT (oneStepProfY (complementPoly Q) x 0)
          (topAt c (complementPoly Q))) = G * C αH ∧
        homogPartBT a_ord (shiftPolyBT (oneStepProfY (complementPoly Q) x 0)
          (pderiv top4V (complementPoly Q))) = G * (C αL * Λ)) ∨
       (homogPartBT k (shiftPolyBT (oneStepProfY (complementPoly Q) x 0)
          (topAt c (complementPoly Q))) = G * (C αH * Λ) ∧
        homogPartBT a_ord (shiftPolyBT (oneStepProfY (complementPoly Q) x 0)
          (pderiv top4V (complementPoly Q))) = G * C αL)) →
      (∀ η' : Vertex 5 → K,
        eval (tauUp (complementPoly Q) (layB (x 0) (x 1) (x 2) (x 3)) η' 0) Λ =
        eval (tauUp (complementPoly Q) (layB (x 0) (x 1) (x 2) (x 3)) η' 4) Λ) →
      ∀ η : Vertex 5 → K,
      eval (tauUp (complementPoly Q) (layB (x 0) (x 1) (x 2) (x 3)) η 0) G ≠ 0 →
      eval (tauUp (complementPoly Q) (layB (x 0) (x 1) (x 2) (x 3)) η 4) G ≠ 0 →
      ∀ c₀ : K,
      ∑ m ∈ Finset.univ.filter
          (fun m ↦ poleCForm (complementPoly Q) (xShift0 (complementPoly Q) x 0) m η = c₀),
        pole04Coef g m * eval (lowEta η m) (homogPartBT (globalMinOrderBT (dpvCandR h))
          (shiftPolyBT (midProf (midTriple x)) (botTopDisc (complementPoly Q)))) = 0 := by
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  obtain ⟨hMAR, hcons, hΔR, hW0R, hA1R, hB1R, F, hF, hFx⟩ := dpv_polePath_hyps_generic h hr2
  refine ⟨F, hF, fun x hx ↦ ?_⟩
  obtain ⟨hαx, hAx, hvanQ_pole, -, hinf_tau⟩ := hFx x hx
  intro c k a_ord G Λ αH αL g hk1 ha1 hk_lt ha_lt hαH hαL hG_MA hG_top hΛ_hom hΛ_top hΛ_w3
    hg1 hg2 hHL hΛ_04 η hG0 hG4 c₀
  exact polePath_04_residue hMAR hcons hΔR hαx hAx hW0R hA1R hB1R hvanQ_pole hr2
    (fun n hn ↦ homogPartBT_lt_globalMinOrderBT_eq_zero (dpvCandR h) hn (midTriple x))
    hk1 ha1 hk_lt ha_lt hαH hαL hG_MA hG_top hΛ_hom hΛ_top hΛ_w3 hg1 hg2 hHL hΛ_04 hinf_tau
    hG0 hG4 c₀


/-- **A singleton class.** If the signed sums over every class of equal poles vanish, a term whose
pole is shared only by terms with zero coefficient vanishes. Applied to `polePath_04_residue`:
a lower face `m` whose pole differs from the poles of the other faces with nonzero
`pole04Coef g` has `pole04Coef g m · D_r(z_m) = 0`. -/
theorem eq_zero_of_classSums {ι : Type*} [Fintype ι] [DecidableEq K] (p f : ι → K)
    (h : ∀ c₀ : K, ∑ m ∈ Finset.univ.filter (fun m ↦ p m = c₀), f m = 0) (m : ι)
    (hm : ∀ m', m' ≠ m → f m' = 0 ∨ p m' ≠ p m) : f m = 0 := by
  have h0 := h (p m)
  rw [Finset.sum_eq_single_of_mem (s := Finset.univ.filter (fun m' ↦ p m' = p m)) m
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    fun m' hm' hne ↦ (hm m' hne).resolve_right fun hp ↦ hp (Finset.mem_filter.mp hm').2] at h0
  exact h0

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
