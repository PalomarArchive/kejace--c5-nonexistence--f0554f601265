/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell03PoleKill

/-!
# The DPV cell `{0,3}`, `a = 0`: the cell is empty when `ρ = g3 / g0` is not exceptional

The cascade of `docs/conjectures/o1-dpv-cell03-inf04.md`, sections 4 and 8, for every `r ≥ 2`,
relative to Theorem LO-04 on the 4-cube.

* `Cell03LO04At g0 g3`: Theorem LO-04 for the first-order maps `loJ g0 g3 0`, `loJ g0 g3 4`: two
  nonzero multiaffine forms `H`, `L`, free of the top variable, with
  `H(J_0 η) L(J_4 η) = H(J_4 η) L(J_0 η)` are `H = c L`, `H = c λ₁ L` or `c L = λ₁ H`.
* `false_of_dpv_cell03A0_of_lo04At`: a DPV polynomial of the cell with `r ≥ 2` does not exist if
  `Cell03LO04At g0(x) g3(x)` holds at Zariski-dense `x`. Proof: (LO) (`dpvCell03A0_lo`) and
  `Cell03LO04At` give the three shapes for the leading forms of `(B + c A, A)` at the degenerate
  upper point; the two `λ₁` shapes are excluded by the pole path
  (`dpv_cell03A0_lam1_impossible`); so `H = μ L` at every top shift, which the top-shift cascade
  excludes (`not_topShiftRatio_of_allDegCandidate`).
* `cell03ExcPoly Q`: the polynomial in `x` whose vanishing says that `ρ(x) = g3(x) / g0(x)` is one
  of the nine exceptional roots of unity
  (`ρ = 1`, `ρ² + ρ + 1 = 0`, `ρ² - ρ + 1 = 0`, `ρ⁴ - ρ³ + ρ² - ρ + 1 = 0`).
* `false_of_dpv_cell03A0_of_excPoly_ne`: if `cell03ExcPoly Q ≠ 0` and `Cell03LO04At g0 g3` holds
  whenever `g3⁶ ≠ g0⁶` and `g3⁵ ≠ -g0⁵`, the cell is empty.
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

/-- **Theorem LO-04 on the 4-cube** for the first-order maps `J_0 = loJ g0 g3 0` and
`J_4 = loJ g0 g3 4`: nonzero multiaffine forms `H`, `L`, free of the top variable, with
`H(J_0 η) L(J_4 η) = H(J_4 η) L(J_0 η)` for all `η`, satisfy `H = c L`, `H = c λ₁ L` or
`c L = λ₁ H` (`λ₁ = cell03Lam g0 g3`). -/
def Cell03LO04At (g0 g3 : K) : Prop :=
  ∀ (H L : MvPolynomial (Vertex 4) K) (k a : ℕ), H.IsHomogeneous k → L.IsHomogeneous a →
    H ≠ 0 → L ≠ 0 → (∀ v, H.degreeOf v ≤ 1) → (∀ v, L.degreeOf v ≤ 1) →
    H.degreeOf top4V = 0 → L.degreeOf top4V = 0 →
    (∀ η : Vertex 5 → K, eval (loJ g0 g3 0 η) H * eval (loJ g0 g3 4 η) L =
      eval (loJ g0 g3 4 η) H * eval (loJ g0 g3 0 η) L) →
    (∃ c : K, H = C c * L) ∨ (∃ c : K, H = C c * cell03Lam g0 g3 * L) ∨
      (∃ c : K, C c * L = cell03Lam g0 g3 * H)

/-- **The cell is empty where LO-04 holds.** A DPV polynomial `Q` of the cell `{0,3}`, `a = 0`,
with `r ≥ 2` does not exist if for every nonzero `F` there is `x` with `F(x) ≠ 0` at which
`Cell03LO04At g0 g3` holds for the off-pole gradients `g0`, `g3` of `R = complementPoly Q` at
`lagW3 0`, `lagW3 3`. -/
theorem false_of_dpv_cell03A0_of_lo04At [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {0, 3})
    (hr : 2 ≤ globalMinOrderBT (dpvCandR h))
    (ha : ∀ k : Fin 6, clearedGradX (complementPoly Q) (w2V k) = 0)
    (hgen : ∀ F : MvPolynomial (Fin 4) K, F ≠ 0 → ∃ x : Fin 4 → K, eval x F ≠ 0 ∧
      Cell03LO04At (offPoleGrad (complementPoly Q) (midTriple x) (lagW3 0))
        (offPoleGrad (complementPoly Q) (midTriple x) (lagW3 3))) : False := by
  obtain ⟨F, hF, hFx⟩ := dpv_cell03A0_lam1_impossible h hT hr ha
  obtain ⟨x, hx, hLO04⟩ := hgen F hF
  obtain ⟨hαx, hAx, -, -, -, hlam⟩ := hFx x hx
  set R := complementPoly Q
  have hMAR : IsMultiAffine R := (dpvCandR h).multiAffine
  set U := oneStepProfY R x 0
  refine not_topShiftRatio_of_allDegCandidate (dpvCandR h) U fun c k a hk ha' ↦ ?_
  have hLO (η : Vertex 5 → K) := dpvCell03A0_lo h hT hr ha hαx hAx c k a hk.2 ha'.2 η 0 4
  dsimp only at hLO
  have hH_MA (v : Vertex 4) : (homogPartBT k (shiftPolyBT U (topAt c R))).degreeOf v ≤ 1 :=
    (degreeOf_homogPartBT_le k v _).trans (degreeOf_shiftPolyBT_le_aw3 U (isMultiAffine_topAt hMAR c v))
  have hH_top : (homogPartBT k (shiftPolyBT U (topAt c R))).degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le k top4V _).trans_eq
      (degreeOf_shiftPolyBT_eq_zero U (degreeOf_topAt_top4V hMAR c)))
  have hL_MA (v : Vertex 4) : (homogPartBT a (shiftPolyBT U (pderiv top4V R))).degreeOf v ≤ 1 :=
    (degreeOf_homogPartBT_le a v _).trans
      (degreeOf_shiftPolyBT_le_aw3 U ((pderiv_degreeOf_le_bt top4V v R).trans (hMAR v)))
  have hL_top : (homogPartBT a (shiftPolyBT U (pderiv top4V R))).degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le a top4V _).trans_eq
      (degreeOf_shiftPolyBT_eq_zero U (degreeOf_pderiv_self_eq_zero_bt (hMAR top4V))))
  rcases hLO04 _ _ k a (homogPartBT_isHomogeneous k _) (homogPartBT_isHomogeneous a _) hk.1 ha'.1
      hH_MA hL_MA hH_top hL_top hLO with ⟨μ, hμ⟩ | ⟨κ, hκ⟩ | ⟨κ, hκ⟩
  · exact ⟨μ, hμ⟩
  · exact absurd hκ (hlam c k a hk ha' κ).1
  · exact absurd hκ (hlam c k a hk ha' κ).2

/-! ### The exceptional values of `ρ = g3 / g0` -/

/-- `α^{N₀} G₃`: a polynomial multiple of the off-pole gradient `g3`, with the same factor as
`cell03RhoB` has for `g0`. -/
def cell03RhoA (Q : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 4) K :=
  rename Fin.succ (allDegAlpha (complementPoly Q)) ^
      (allDegLayerGrad (complementPoly Q) (lagW3 0)).totalDegree *
    clearedGradX (complementPoly Q) (lagW3 3)

/-- `α^{N₃} G₀`: a polynomial multiple of the off-pole gradient `g0`. -/
def cell03RhoB (Q : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 4) K :=
  rename Fin.succ (allDegAlpha (complementPoly Q)) ^
      (allDegLayerGrad (complementPoly Q) (lagW3 3)).totalDegree *
    clearedGradX (complementPoly Q) (lagW3 0)

/-- The homogeneous form `(u - v)(u² + uv + v²)(u² - uv + v²)(u⁴ - u³v + u²v² - uv³ + v⁴)` whose
zeros are `u = ρ₀ v` with `ρ₀` one of the nine exceptional roots of unity. -/
def excForm {A : Type*} [CommRing A] (u v : A) : A :=
  (u - v) * (u ^ 2 + u * v + v ^ 2) * (u ^ 2 - u * v + v ^ 2) *
    (u ^ 4 - u ^ 3 * v + u ^ 2 * v ^ 2 - u * v ^ 3 + v ^ 4)

/-- **The exceptional polynomial of the cell.** `cell03ExcPoly Q = 0` says that
`ρ(x) = g3(x) / g0(x)` is, at every `x`, one of the nine exceptional roots of unity. -/
def cell03ExcPoly (Q : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 4) K :=
  excForm (cell03RhoA Q) (cell03RhoB Q)

private theorem gen_lagW3_ne (q : Fin 4) : lagW3 q ≠ bot4V ∧ lagW3 q ≠ top4V := by
  revert q; decide

/-- At `x` with `α(x) ≠ 0`, `A(x) ≠ 0` (and `r ≥ 2`), `cell03RhoA`, `cell03RhoB` are the off-pole
gradients `g3`, `g0` times the common nonzero factor `-α^{N₀+N₃} A(x)`. -/
theorem eval_cell03Rho [IsAlgClosed K] [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (h : DoublePoleVanishData Q) (hr : 2 ≤ globalMinOrderBT (dpvCandR h)) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0)
    (hA : eval x (allDegA (complementPoly Q)) ≠ 0) :
    ∃ t : K, t ≠ 0 ∧
      eval x (cell03RhoA Q) = t * offPoleGrad (complementPoly Q) (midTriple x) (lagW3 3) ∧
      eval x (cell03RhoB Q) = t * offPoleGrad (complementPoly Q) (midTriple x) (lagW3 0) := by
  set R := complementPoly Q
  have hMAR : IsMultiAffine R := (dpvCandR h).multiAffine
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_aw3 h.hΔ
  have hV : homogPartBT 1 (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) = 0 :=
    homogPartBT_lt_globalMinOrderBT_eq_zero (dpvCandR h) (by omega) _
  have hmx : x ∘ Fin.succ = midTriple x := by funext i; fin_cases i <;> rfl
  have e (q : Fin 4) : eval (splitProfX R x) (pderiv (lagW3 q) R) =
      -(eval x (allDegA R) * offPoleGrad R (midTriple x) (lagW3 q)) := by
    rw [offPoleGrad_eq_neg_div_allDegA hMAR hΔR hα hA hV (gen_lagW3_ne q).1 (gen_lagW3_ne q).2]
    field_simp
  refine ⟨-(eval (midTriple x) (allDegAlpha R) ^ (allDegLayerGrad R (lagW3 0)).totalDegree *
      eval (midTriple x) (allDegAlpha R) ^ (allDegLayerGrad R (lagW3 3)).totalDegree *
      eval x (allDegA R)),
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hα) (pow_ne_zero _ hα)) hA), ?_, ?_⟩
  · unfold cell03RhoA
    rw [map_mul, map_pow, eval_rename, hmx, eval_clearedGradX R (lagW3 3) x hα, e 3]
    ring
  · unfold cell03RhoB
    rw [map_mul, map_pow, eval_rename, hmx, eval_clearedGradX R (lagW3 0) x hα, e 0]
    ring

theorem excForm_smul {A : Type*} [CommRing A] (t u v : A) :
    excForm (t * u) (t * v) = t ^ 9 * excForm u v := by
  unfold excForm; ring

/-- If `u + v ≠ 0` and `excForm u v ≠ 0` in a field, then `u⁶ ≠ v⁶` and `u⁵ ≠ -v⁵`. -/
theorem pow_ne_of_excForm_ne_zero {u v : K} (huv : u + v ≠ 0) (hE : excForm u v ≠ 0) :
    u ^ 6 ≠ v ^ 6 ∧ u ^ 5 ≠ -v ^ 5 := by
  constructor
  · intro h6
    apply hE
    have : (u + v) * excForm u v = 0 := by
      unfold excForm
      linear_combination (u ^ 4 - u ^ 3 * v + u ^ 2 * v ^ 2 - u * v ^ 3 + v ^ 4) * h6
    exact (mul_eq_zero.mp this).resolve_left huv
  · intro h5
    apply hE
    have : (u + v) * excForm u v = 0 := by
      unfold excForm
      linear_combination (u - v) * (u ^ 2 + u * v + v ^ 2) * (u ^ 2 - u * v + v ^ 2) * h5
    exact (mul_eq_zero.mp this).resolve_left huv

/-- **The cell is empty unless `ρ` is exceptional, relative to LO-04.** If `cell03ExcPoly Q ≠ 0`
(so `ρ(x) = g3 / g0` is not identically one of the nine exceptional roots of unity) and Theorem
LO-04 on the 4-cube holds for every pair `(g0, g3)` with `g3⁶ ≠ g0⁶` and `g3⁵ ≠ -g0⁵`, then a DPV
polynomial of the cell `{0,3}`, `a = 0`, with `r ≥ 2` does not exist. -/
theorem false_of_dpv_cell03A0_of_excPoly_ne [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q) (hT : W3SuppEq Q {0, 3})
    (hr : 2 ≤ globalMinOrderBT (dpvCandR h))
    (ha : ∀ k : Fin 6, clearedGradX (complementPoly Q) (w2V k) = 0)
    (hexc : cell03ExcPoly Q ≠ 0)
    (hLO04 : ∀ g0 g3 : K, g0 ≠ 0 → g3 ≠ 0 → g3 ^ 6 ≠ g0 ^ 6 → g3 ^ 5 ≠ -g0 ^ 5 →
      Cell03LO04At g0 g3) : False := by
  obtain ⟨F₀, hF₀, hF₀x⟩ := dpv_cell03A0_lam1_impossible h hT hr ha
  refine false_of_dpv_cell03A0_of_lo04At h hT hr ha fun F hF ↦ ?_
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero hF hF₀) hexc)
  rw [map_mul, map_mul] at hx
  have hxF : eval x F ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have hxE : eval x (cell03ExcPoly Q) ≠ 0 := right_ne_zero_of_mul hx
  obtain ⟨hαx, hAx, hg0, hg3, hsum, -⟩ := hF₀x x (right_ne_zero_of_mul (left_ne_zero_of_mul hx))
  obtain ⟨t, ht, hA', hB'⟩ := eval_cell03Rho h hr hαx hAx
  have hE : excForm (offPoleGrad (complementPoly Q) (midTriple x) (lagW3 3))
      (offPoleGrad (complementPoly Q) (midTriple x) (lagW3 0)) ≠ 0 := by
    intro h0
    apply hxE
    have hev : eval x (cell03ExcPoly Q) = excForm (eval x (cell03RhoA Q)) (eval x (cell03RhoB Q)) := by
      unfold cell03ExcPoly excForm
      simp only [map_mul, map_sub, map_add, map_pow]
    rw [hev, hA', hB', excForm_smul, h0, mul_zero]
  obtain ⟨h6, h5⟩ := pow_ne_of_excForm_ne_zero (by rw [add_comm]; exact hsum) hE
  exact ⟨x, hxF, hLO04 _ _ hg0 hg3 h6 h5⟩

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
