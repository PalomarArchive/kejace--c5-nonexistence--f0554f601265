module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2VOffPairRank
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZReduction

/-!
# World II, S2, case (T) pole lines: `a⁰(s)` geometry, unequal-limit rescaled transfer, and strictly narrower residual (`World2S2VOffMain`)

Completes the `a⁰(s)` geometric setup of `docs/conjectures/o1-s2-poleline-s2v.md` §4 Item 2(a),
upgrades `World2S2VOffPairRank` to arbitrary **unequal** lower limits `(ζ₀, ζ₁, ζ₂, ζ₃, ζ₄)` by
row rescaling when `∂_v(B + f A) = 0` on `W` and `∂_v(B + f' A) = 0` on `W'` for `v ∈ {bot, singV}`,
and connects `S2ZClosureBlocked` into a strictly narrower reduction of `HypWorldIIS2FifthTopPoleLine`:

1. **`poleLineShiftInit x s` (`a⁰(s)`):** shifts only weight-1 vertex `{0}` by `s`; proves
   `lower4_poleLineShiftInit_zero`, `lower4_poleLineShiftInit_ne_zero`,
   `offInd_poleLineShiftInit_of_poleLine0`, and `eval_killVarBT_poleLineShiftInit_of_poleLine0`.
2. **`exists_pairDir_offPoleLine_unequal` and `homogPart_upLimB_eq_zero_of_poleLineDet_unequal`:**
   handles arbitrary unequal `(ζ₀, …, ζ₄)` (`ζ₀ ≠ f`, `ζ_m ≠ f'`) by dividing row `0` by `ζ₀ − f`
   and rows `1..4` by `ζ_m − f'`, reducing directly to `exists_solve_faces_poleLine_with_extra`.
3. **`HypWorldIIS2FifthTopPoleLineNarrow` and `hypWorldIIS2_of_all_narrow`:** strictly narrower
   reduction of `HypWorldIIS2FifthTopPoleLine` (adding `S2ZClosureBlocked Q`, ruling out every
   Case `(T)` pole-line polynomial whose layered first-order data have `E_∞(S) = 15` or full-support
   codimension-1 `E_∞(S) = 14`), assembled with `World2S2ZReduction` into `HypWorldIIS2 K`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

variable {K : Type*} [Field K]

/-! ### 1. The shifted base data `a⁰(s)` (`poleLineShiftInit`) -/

/-- The weight-1 vertex `{0}` of the 5-cube. -/
def v5Sing0 : Vertex 5 := fun j ↦ decide (j = 0)

/-- The shifted base data `a⁰(s)`: layered at `(x 0, x 1, x 2, x 3)` except at the weight-1
vertex `{0}`, which is shifted to `x 1 + s`. -/
def poleLineShiftInit (x : Fin 4 → K) (s : K) : InitialData 4 K :=
  fun S ↦
    if S.1 = v5Sing0 then x 1 + s
    else if Cube.weight S.1 = 0 then x 0
    else if Cube.weight S.1 = 1 then x 1
    else if Cube.weight S.1 = 2 then x 2
    else x 3

private theorem ins_false_eq_v5Sing0_iff : ∀ (m : Fin 5) (v : Vertex 4),
    (Fin.insertNth m false v : Vertex 5) = v5Sing0 ↔ m ≠ 0 ∧ v = singV 0 := by decide

private theorem wt_ins_false_pl (m : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth m false v : Vertex 5) = Cube.weight v := by
  revert m v; decide

theorem poleLineShiftInit_weight_two (x : Fin 4 → K) (s : K)
    (S : InitialVertex 4) (hS : Cube.weight S.1 = 2) :
    poleLineShiftInit x s S = x 2 := by
  unfold poleLineShiftInit
  have hne : S.1 ≠ v5Sing0 := fun h ↦ by
    rw [h] at hS; exact absurd hS (by decide)
  rw [ite_eq_right hne, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hS]

theorem poleLineShiftInit_weight_three (x : Fin 4 → K) (s : K)
    (S : InitialVertex 4) (hS : Cube.weight S.1 = 3) :
    poleLineShiftInit x s S = x 3 := by
  unfold poleLineShiftInit
  have hne : S.1 ≠ v5Sing0 := fun h ↦ by
    rw [h] at hS; exact absurd hS (by decide)
  rw [ite_eq_right hne, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

theorem lower4_poleLineShiftInit_zero (x : Fin 4 → K) (s : K) :
    lower4 (poleLineShiftInit x s) 0 = poleZ x := by
  funext v
  unfold lower4 ext0 poleZ
  by_cases hv : v = top4V
  · subst hv
    have hw : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) false top4V : Vertex 5) < 4 := by decide
    rw [dite_eq_right hw]; rfl
  · have hlt : Cube.weight (Fin.insertNth (0 : Fin 5) false v : Vertex 5) < 4 := by
      revert v hv; decide
    rw [dite_eq_left hlt]
    unfold poleLineShiftInit
    have hne : (Fin.insertNth (0 : Fin 5) false v : Vertex 5) ≠ v5Sing0 := by
      intro h; exact ((ins_false_eq_v5Sing0_iff 0 v).mp h).1 rfl
    rw [ite_eq_right hne, wt_ins_false_pl]
    have hcase : (Cube.weight v = 0 ∧ weightFin5 v = 0) ∨
        (Cube.weight v = 1 ∧ weightFin5 v = 1) ∨
        (Cube.weight v = 2 ∧ weightFin5 v = 2) ∨
        (Cube.weight v = 3 ∧ weightFin5 v = 3) := by revert v hv; decide
    rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

theorem lower4_poleLineShiftInit_ne_zero (x : Fin 4 → K) (s : K) {m : Fin 5} (hm : m ≠ 0) :
    lower4 (poleLineShiftInit x s) m = update (poleZ x) (singV 0) (x 1 + s) := by
  funext v
  by_cases hv0 : v = singV 0
  · subst hv0
    rw [update_self]
    have hlt : Cube.weight (Fin.insertNth m false (singV 0) : Vertex 5) < 4 := by
      revert m; decide
    unfold lower4 ext0
    rw [dite_eq_left hlt]
    unfold poleLineShiftInit
    rw [ite_eq_left ((ins_false_eq_v5Sing0_iff m (singV 0)).mpr ⟨hm, rfl⟩)]
  · rw [update_of_ne hv0]
    unfold lower4 ext0 poleZ
    by_cases hv : v = top4V
    · subst hv
      have hw : ¬ Cube.weight (Fin.insertNth m false top4V : Vertex 5) < 4 := by revert m; decide
      rw [dite_eq_right hw]; rfl
    · have hlt : Cube.weight (Fin.insertNth m false v : Vertex 5) < 4 := by
        revert m v hv; decide
      rw [dite_eq_left hlt]
      unfold poleLineShiftInit
      have hne : (Fin.insertNth m false v : Vertex 5) ≠ v5Sing0 := by
        intro h; exact hv0 ((ins_false_eq_v5Sing0_iff m v).mp h).2
      rw [ite_eq_right hne, wt_ins_false_pl]
      have hcase : (Cube.weight v = 0 ∧ weightFin5 v = 0) ∨
          (Cube.weight v = 1 ∧ weightFin5 v = 1) ∨
          (Cube.weight v = 2 ∧ weightFin5 v = 2) ∨
          (Cube.weight v = 3 ∧ weightFin5 v = 3) :=
        (by decide : ∀ u : Vertex 4, u ≠ top4V →
          (Cube.weight u = 0 ∧ weightFin5 u = 0) ∨
          (Cube.weight u = 1 ∧ weightFin5 u = 1) ∨
          (Cube.weight u = 2 ∧ weightFin5 u = 2) ∨
          (Cube.weight u = 3 ∧ weightFin5 u = 3)) v hv
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]

/-- On a pole line in direction `0` (`∂_{singV 0} A(poleZ x) = 0`), every lower face of `a⁰(s)`
is indeterminate for every `s : K`. -/
theorem offInd_poleLineShiftInit_of_poleLine0 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (x : Fin 4 → K) (s : K)
    (hA0 : eval (poleZ x) (pderiv top4V Q) = 0)
    (hδ0 : eval (poleZ x) (pderiv (singV 0) (pderiv top4V Q)) = 0) (m : Fin 5) :
    offInd Q (poleLineShiftInit x s) m := by
  unfold offInd
  by_cases hm : m = 0
  · subst hm; rw [lower4_poleLineShiftInit_zero]; exact hA0
  · rw [lower4_poleLineShiftInit_ne_zero x s hm]
    have hdeg : (pderiv top4V Q).degreeOf (singV 0) ≤ 1 := by
      have hle : (pderiv top4V Q).degreeOf (singV 0) ≤ Q.degreeOf (singV 0) := by
        rw [degreeOf_eq_sup]; refine Finset.sup_le fun d hd ↦ ?_
        rw [mem_support_iff, coeff_pderiv] at hd
        have hne : Q.coeff (d + Finsupp.single top4V 1) ≠ 0 := left_ne_zero_of_mul hd
        have h1 := monomial_le_degreeOf (singV 0) (mem_support_iff.mpr hne)
        simp only [Finsupp.add_apply] at h1
        omega
      exact hle.trans (hMA (singV 0))
    have h1 := eval_update_of_degreeOf_le_one hdeg (poleZ x) (x 1 + s)
    have h2 := eval_update_of_degreeOf_le_one hdeg (poleZ x) (x 1)
    have hself : update (poleZ x) (singV 0) (x 1) = poleZ x := by
      have : poleZ x (singV 0) = x 1 := rfl
      rw [← this, update_eq_self]
    rw [hself] at h2
    rw [h1, hδ0, mul_zero, zero_add]
    rw [hδ0, mul_zero, zero_add] at h2
    rw [← h2, hA0]

/-- Similarly, if `B(poleZ x) = 0` and `∂_{singV 0} B(poleZ x) = 0`, then `B(lower4 a⁰(s) m) = 0`
for all `m : Fin 5` and `s : K`. -/
theorem eval_killVarBT_poleLineShiftInit_of_poleLine0 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (x : Fin 4 → K) (s : K)
    (hB0 : eval (poleZ x) (killVarBT top4V Q) = 0)
    (hBδ0 : eval (poleZ x) (pderiv (singV 0) (killVarBT top4V Q)) = 0) (m : Fin 5) :
    eval (lower4 (poleLineShiftInit x s) m) (killVarBT top4V Q) = 0 := by
  by_cases hm : m = 0
  · subst hm; rw [lower4_poleLineShiftInit_zero]; exact hB0
  · rw [lower4_poleLineShiftInit_ne_zero x s hm]
    have hdeg : (killVarBT top4V Q).degreeOf (singV 0) ≤ 1 := by
      have hle : (killVarBT top4V Q).degreeOf (singV 0) ≤ Q.degreeOf (singV 0) := by
        rw [degreeOf_eq_sup]; refine Finset.sup_le fun d hd ↦ ?_
        have hmem : d ∈ Q.support := by
          rw [mem_support_iff, killVarBT] at hd
          by_contra hnot
          have h0 : (eval₂ C (update X top4V 0) Q).coeff d = 0 := by
            rw [Q.as_sum, eval₂_sum, coeff_sum]
            refine Finset.sum_eq_zero fun m hmQ ↦ ?_
            rw [eval₂_monomial]
            by_cases hmt : m top4V = 0
            · have hprod : (m.prod fun k e ↦ (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) top4V 0 k) ^ e) =
                  monomial m (1 : K) := by
                rw [monomial_eq, map_one, one_mul, Finsupp.prod, Finsupp.prod]
                refine Finset.prod_congr rfl fun k hk ↦ ?_
                have hne : k ≠ top4V := fun hkt ↦ by subst hkt; exact (Finsupp.mem_support_iff.mp hk) hmt
                rw [update_of_ne hne]
              rw [hprod, C_mul_monomial, mul_one, coeff_monomial]
              refine ite_eq_right fun hmd ↦ ?_
              subst hmd; exact hnot hmQ
            · have hmt_mem : top4V ∈ m.support := Finsupp.mem_support_iff.mpr hmt
              have hprod0 : (m.prod fun k e ↦ (update (X : Vertex 4 → MvPolynomial (Vertex 4) K) top4V 0 k) ^ e) = 0 := by
                rw [Finsupp.prod, ← Finset.mul_prod_erase _ _ hmt_mem, update_self, zero_pow hmt, zero_mul]
              rw [hprod0, mul_zero]; simp
          exact hd h0
        exact monomial_le_degreeOf (singV 0) hmem
      exact hle.trans (hMA (singV 0))
    have h1 := eval_update_of_degreeOf_le_one hdeg (poleZ x) (x 1 + s)
    have h2 := eval_update_of_degreeOf_le_one hdeg (poleZ x) (x 1)
    have hself : update (poleZ x) (singV 0) (x 1) = poleZ x := by
      have : poleZ x (singV 0) = x 1 := rfl
      rw [← this, update_eq_self]
    rw [hself] at h2
    rw [h1, hBδ0, mul_zero, zero_add]
    rw [hBδ0, mul_zero, zero_add] at h2
    rw [← h2, hB0]

/-! ### 2. Unequal-limit rescaled `5 × 5` pole-line rank lemma & transfer -/

/-- Rescaled `5 × 5` determinant for arbitrary unequal limits `ζ : Fin 5 → K`, dividing row `0`
by `ζ 0 - f` and rows `m ≠ 0` by `ζ m - f'`. -/
def poleLineOffDetRescaled (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (f f' : K) (ζ : Fin 5 → K) (S : Vertex 5) : K :=
  poleLinePairDet
    (eval (lower4 b 0) (pderiv bot4V (pderiv top4V Q)))
    (eval (lower4 b 1) (pderiv bot4V (pderiv top4V Q)))
    (fun n ↦ eval (lower4 b 0) (pderiv (singV n) (pderiv top4V Q)))
    (fun n ↦ eval (lower4 b 1) (pderiv (singV n) (pderiv top4V Q)))
    (fun m ↦ offCoefV5 Q b (ζ m) m S / (if m = 0 then ζ 0 - f else ζ m - f'))

/-- Two upper faces `j, l` are rescaled-adjacent if some pair/triple vertex `S` avoiding `j` and
`l` has nonzero rescaled `5 × 5` pole-line determinant. -/
def poleLineAdjRescaled (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (f f' : K) (ζ : Fin 5 → K) (j l : Fin 5) : Prop :=
  ∃ S : Vertex 5, 2 ≤ Cube.weight S ∧ Cube.weight S < 4 ∧
    S j = false ∧ S l = false ∧ poleLineOffDetRescaled Q b f f' ζ S ≠ 0

/-- **Pair-coordinate solvability for arbitrary unequal limits `(ζ₀, …, ζ₄)`** when lower faces
`1..4` share one base point (`lower4 b m = lower4 b 1`), `∂_v B = -f ∂_v A` on face `0` and
`∂_v B = -f' ∂_v A` on face `1` for `v ∈ {bot, singV 0..3}`, `ζ 0 ≠ f`, and `ζ m ≠ f'` (`m ≠ 0`). -/
theorem exists_pairDir_offPoleLine_unequal (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (f f' : K) (ζ : Fin 5 → K)
    (hsame : ∀ m : Fin 5, m ≠ 0 → lower4 b m = lower4 b 1)
    (hEb0 : eval (lower4 b 0) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (lower4 b 0) (pderiv bot4V (pderiv top4V Q)))
    (hE10 : ∀ n : Fin 4, eval (lower4 b 0) (pderiv (singV n) (killVarBT top4V Q)) =
      -f * eval (lower4 b 0) (pderiv (singV n) (pderiv top4V Q)))
    (hEb1 : eval (lower4 b 1) (pderiv bot4V (killVarBT top4V Q)) =
      -f' * eval (lower4 b 1) (pderiv bot4V (pderiv top4V Q)))
    (hE11 : ∀ n : Fin 4, eval (lower4 b 1) (pderiv (singV n) (killVarBT top4V Q)) =
      -f' * eval (lower4 b 1) (pderiv (singV n) (pderiv top4V Q)))
    (hζ0 : ζ 0 ≠ f) (hζm : ∀ m : Fin 5, m ≠ 0 → ζ m ≠ f')
    (hδ0 : eval (lower4 b 0) (pderiv (singV 0) (pderiv top4V Q)) = 0)
    (hγ1 : eval (lower4 b 1) (pderiv (singV 1) (pderiv top4V Q)) ≠ 0)
    (hγ2 : eval (lower4 b 1) (pderiv (singV 2) (pderiv top4V Q)) ≠ 0)
    (hγ3 : eval (lower4 b 1) (pderiv (singV 3) (pderiv top4V Q)) ≠ 0)
    {j l : Fin 5} (hadj : poleLineAdjRescaled Q b f f' ζ j l) (T : Fin 5 → K) :
    ∃ ρ : Vertex 5 → K,
      (∀ V : Vertex 5, 2 ≤ Cube.weight V → (V j = true ∨ V l = true) → ρ V = 0) ∧
      ∀ m : Fin 5, offM Q b ρ m + ζ m * offN Q b ρ m = T m := by
  obtain ⟨S, -, -, hSj, hSl, hdet⟩ := hadj
  let d : Fin 5 → K := fun m ↦ if m = 0 then ζ 0 - f else ζ m - f'
  have hd_ne : ∀ m : Fin 5, d m ≠ 0 := by
    intro m; dsimp only [d]; split_ifs with hm
    · exact sub_ne_zero.mpr hζ0
    · exact sub_ne_zero.mpr (hζm m hm)
  obtain ⟨r₀, p, r, -, h0, hm⟩ := exists_solve_faces_poleLine_with_extra
    (eval (lower4 b 0) (pderiv bot4V (pderiv top4V Q)))
    (eval (lower4 b 1) (pderiv bot4V (pderiv top4V Q)))
    (fun n ↦ eval (lower4 b 0) (pderiv (singV n) (pderiv top4V Q)))
    (fun n ↦ eval (lower4 b 1) (pderiv (singV n) (pderiv top4V Q)))
    (fun m ↦ offCoefV5 Q b (ζ m) m S / d m)
    hδ0 hγ1 hγ2 hγ3 hdet (fun m ↦ T m / d m)
  refine ⟨lowPlusDir r₀ r S p,
    fun V hV hseen ↦ lowPlusDir_zero_of_seen r₀ r S p j l hSj hSl V hV hseen, fun m ↦ ?_⟩
  rw [offCons_lowPlusDir]
  by_cases hm0 : m = 0
  · subst hm0
    have hdm : d 0 = ζ 0 - f := rfl
    have hc_bot : offCoef Q b (ζ 0) 0 bot4V = d 0 * eval (lower4 b 0) (pderiv bot4V (pderiv top4V Q)) := by
      unfold offCoef; rw [hEb0, hdm]; ring
    have hc_sing (n : Fin 4) : offCoef Q b (ζ 0) 0 (singV n) =
        d 0 * eval (lower4 b 0) (pderiv (singV n) (pderiv top4V Q)) := by
      unfold offCoef; rw [hE10 n, hdm]; ring
    rw [hc_bot]
    simp_rw [hc_sing]
    have hmul := congrArg (d 0 * ·) h0
    rw [mul_div_cancel₀ _ (hd_ne 0)] at hmul
    have hlast : d 0 * (offCoefV5 Q b (ζ 0) 0 S / d 0 * p) = offCoefV5 Q b (ζ 0) 0 S * p := by
      rw [← mul_assoc, mul_div_cancel₀ _ (hd_ne 0)]
    rw [← hmul, mul_add, mul_add, Finset.mul_sum, hlast]
    have hterm : ∀ n : Fin 4,
        d 0 * (eval (lower4 b 0) (pderiv (singV n) (pderiv top4V Q)) * r ((0 : Fin 5).succAbove n)) =
          d 0 * eval (lower4 b 0) (pderiv (singV n) (pderiv top4V Q)) * r ((0 : Fin 5).succAbove n) :=
      fun _ ↦ by ring
    simp_rw [hterm]
    ring
  · have hdm : d m = ζ m - f' := by dsimp only [d]; rw [ite_eq_right hm0]
    have hc_bot : offCoef Q b (ζ m) m bot4V = d m * eval (lower4 b 1) (pderiv bot4V (pderiv top4V Q)) := by
      unfold offCoef; rw [hsame m hm0, hEb1, hdm]; ring
    have hc_sing (n : Fin 4) : offCoef Q b (ζ m) m (singV n) =
        d m * eval (lower4 b 1) (pderiv (singV n) (pderiv top4V Q)) := by
      unfold offCoef; rw [hsame m hm0, hE11 n, hdm]; ring
    rw [hc_bot]
    simp_rw [hc_sing]
    have hmul := congrArg (d m * ·) (hm m hm0)
    rw [mul_div_cancel₀ _ (hd_ne m)] at hmul
    have hlast : d m * (offCoefV5 Q b (ζ m) m S / d m * p) = offCoefV5 Q b (ζ m) m S * p := by
      rw [← mul_assoc, mul_div_cancel₀ _ (hd_ne m)]
    rw [← hmul, mul_add, mul_add, Finset.mul_sum, hlast]
    have hterm : ∀ n : Fin 4,
        d m * (eval (lower4 b 1) (pderiv (singV n) (pderiv top4V Q)) * r (m.succAbove n)) =
          d m * eval (lower4 b 1) (pderiv (singV n) (pderiv top4V Q)) * r (m.succAbove n) :=
      fun _ ↦ by ring
    simp_rw [hterm]
    ring

/-- **Unequal-limit direct transfer theorem on a pole line via rescaled pair/triple determinants.** -/
theorem homogPart_upLimB_eq_zero_of_poleLineDet_unequal [CharZero K] [Infinite K]
    {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0)
    (b : InitialData 4 K) (q r : K)
    (hb2 : ∀ S : InitialVertex 4, Cube.weight S.1 = 2 → b S = q)
    (hb3 : ∀ S : InitialVertex 4, Cube.weight S.1 = 3 → b S = r)
    (hB0 : ∀ m, offInd Q b m → eval (lower4 b m) (killVarBT top4V Q) = 0)
    (c : K) (k : ℕ) (hk : 1 ≤ k)
    (hOrd : ∀ P : Vertex 4 → K, (∀ v, Cube.weight v = 1 → P v = q) →
      (∀ v, Cube.weight v = 2 → P v = r) →
        ∀ m < k, homogPartBT m (shiftPolyBT P (topAt c Q)) = 0)
    (η : Vertex 5 → K) (hN : ∀ m : Fin 5, offInd Q b m → offN Q b η m ≠ 0)
    (hreg : ∀ k' : Fin 5, eval (upLimB b (offLim Q b η) k') (pderiv top4V Q) ≠ 0)
    (f f' : K)
    (hsame : ∀ m : Fin 5, m ≠ 0 → lower4 b m = lower4 b 1)
    (hEb0 : eval (lower4 b 0) (pderiv bot4V (killVarBT top4V Q)) =
      -f * eval (lower4 b 0) (pderiv bot4V (pderiv top4V Q)))
    (hE10 : ∀ n : Fin 4, eval (lower4 b 0) (pderiv (singV n) (killVarBT top4V Q)) =
      -f * eval (lower4 b 0) (pderiv (singV n) (pderiv top4V Q)))
    (hEb1 : eval (lower4 b 1) (pderiv bot4V (killVarBT top4V Q)) =
      -f' * eval (lower4 b 1) (pderiv bot4V (pderiv top4V Q)))
    (hE11 : ∀ n : Fin 4, eval (lower4 b 1) (pderiv (singV n) (killVarBT top4V Q)) =
      -f' * eval (lower4 b 1) (pderiv (singV n) (pderiv top4V Q)))
    (hζ0 : offLim Q b η 0 ≠ f) (hζm : ∀ m : Fin 5, m ≠ 0 → offLim Q b η m ≠ f')
    (hδ0 : eval (lower4 b 0) (pderiv (singV 0) (pderiv top4V Q)) = 0)
    (hγ1 : eval (lower4 b 1) (pderiv (singV 1) (pderiv top4V Q)) ≠ 0)
    (hγ2 : eval (lower4 b 1) (pderiv (singV 2) (pderiv top4V Q)) ≠ 0)
    (hγ3 : eval (lower4 b 1) (pderiv (singV 3) (pderiv top4V Q)) ≠ 0)
    (hconn : ∀ j l : Fin 5,
      Relation.ReflTransGen (poleLineAdjRescaled Q b f f' (offLim Q b η)) j l)
    (i : Fin 5) :
    homogPartBT k (shiftPolyBT (upLimB b (offLim Q b η) i) (topAt c Q)) = 0 := by
  refine homogPart_upLimB_eq_zero hMA hcross b q r hb2 hb3 hB0 c k hk hOrd η hN hreg
    (poleLineAdjRescaled Q b f f' (offLim Q b η)) ?_ hconn i
  intro j l hadj Δ
  obtain ⟨ρ, hρ0, hρeq⟩ := exists_pairDir_offPoleLine_unequal Q b f f' (offLim Q b η)
    hsame hEb0 hE10 hEb1 hE11 hζ0 hζm hδ0 hγ1 hγ2 hγ3 hadj
    (fun m ↦ offM Q b Δ m + offLim Q b η m * offN Q b Δ m)
  exact ⟨ρ, hρ0, fun m _ ↦ hρeq m⟩

/-! ### 3. Strictly narrower pole-line residual and combined S2 reduction -/

/-- **Strictly narrower S2 residual (T) on pole lines:** `HypWorldIIS2FifthTopPoleLine` with the
extra hypothesis `S2ZClosureBlocked Q` (ruling out every Case `(T)` pole-line polynomial whose
layered first-order data have `E_∞(S) = 15` or full-support codimension-1 `E_∞(S) = 14`, including
all `57/57` `g₂` supports whenever `H_{w1}` has full support, and the `9/57` `SURJ_all` `g₂`
supports even when `H_{w1} = 0`). -/
def HypWorldIIS2FifthTopPoleLineNarrow (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 →
    (∀ p q r : K, TopPropAt Q p q r) → wronskian2 Q = 0 →
    ¬ (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0) →
    (∃ n : Fin 4, ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      layeredGradA Q x₀ x₁ x₂ x₃ (singV n) = 0) →
    S2ZClosureBlocked Q →
    False

theorem hypWorldIIS2FifthTopPoleLine_of_narrow [IsAlgClosed K] [CharZero K]
    (h : HypWorldIIS2FifthTopPoleLineNarrow K) : HypWorldIIS2FifthTopPoleLine K := by
  intro Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hT hW2 hnotG hline
  exact h Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hT hW2 hnotG hline
    (s2ZClosureBlocked_of_S2 (allDegCandidate_of_isBHCCPoly hQ).1 hΔ hA1 hB1)

/-- **Combined strictly narrower S2 reduction:** `HypWorldIIS2` reduced to the three
`S2ZClosureBlocked`-narrowed residuals `(G)`, `(T)-poleLine`, and `(A)-flatPropBot`. -/
theorem hypWorldIIS2_of_all_narrow [IsAlgClosed K] [CharZero K]
    (hG : HypWorldIIS2FifthSingNarrow K)
    (hPL : HypWorldIIS2FifthTopPoleLineNarrow K)
    (hR : HypWorldIIS2FifthFlatPropBotNarrow K) : HypWorldIIS2 K :=
  hypWorldIIS2_of_narrow hG (hypWorldIIS2FifthTopPoleLine_of_narrow hPL) hR

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
