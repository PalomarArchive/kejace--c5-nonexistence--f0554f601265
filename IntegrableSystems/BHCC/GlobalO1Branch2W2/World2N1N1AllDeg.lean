module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2Main

/-!
# World II, stratum `|N(Q)| = 1 ∧ |N(REV Q)| = 1`: reduction of `HypWorldIIN11`

`HypWorldIIN11` (`World2Main`) is the open stratum of World II in which `N(Q) = {n₀}` and
`N(REV Q) = {n₀'}`. By `botTopDisc_weight2_pair_of_N1_and_rev_N1`, `n₀ ≠ n₀'`, and at a split-regular
point the lowest homogeneous part `D_P` of `botTopDisc Q` at the middle profile is nonzero and
depends only on the two weight-2 vertices `v` with `v n₀ = false`, `v n₀' = true`.

This module proves (kernel-checked):

* `false_of_botTopDisc_eq_zero_of_wtOneEq`: in the `(1,1)` stratum, `botTopDisc Q` cannot vanish
  on all middle profiles whose four weight-1 values are equal. (The middle profile lies in this
  linear subspace, and `D_P` depends only on two weight-2 coordinates, which are free in it.)
* `hypWorldIIN11_of_wtOneEqVanish_of_inner`: `HypWorldIIN11` follows from two named statements,
  - `HypN11WtOneEqVanish` (for `n₀ ∈ {0, 3}`, `botTopDisc Q` vanishes on the weight-1-equal
    subspace), and
  - `HypN11Inner` (the case `(n₀, n₀') = (1, 2)`).
  The cases `n₀' ∈ {0, 3}` and `(n₀, n₀') = (2, 1)` are moved to the first two by `REV`, which
  swaps `n₀` and `n₀'`.

Both named statements are OPEN. `docs/conjectures/o1-branch2-world2.md` (§8) gives an informal
proof of `HypN11WtOneEqVanish` from `HypN11BotInfFacet` (also defined here, also OPEN): the
5-cube with the bottom value at infinity, weight-1 and weight-2 data layered and weight-3 data
free. That step is not formalized.

`HypN11DoubleResidual` (also OPEN, also unused) is the residual case of the informal all-orders jet argument of §10
of that document: the first-order data at the lower split profile are pure-lag for `Q` and for `REV Q`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2

section World2N1N1Sec

variable {K : Type*} [Field K]

/-- A vertex labelling whose four weight-1 values are equal. -/
def WtOneEq (M : Vertex 4 → K) : Prop :=
  ∀ v w : Vertex 4, weight v = 1 → weight w = 1 → M v = M w

/-- The profile `Π(x₁, x₂, u)`: weight-1 values `x₁`, weight-2 values `x₂`, weight-3 value `u n`
at `lagW3 n`, and `0` at the bottom and the top. -/
def piProf (x₁ x₂ : K) (u : Fin 4 → K) : Vertex 4 → K := fun v ↦
  if weight v = 1 then x₁ else if weight v = 2 then x₂ else
    ∑ n : Fin 4, if v = lagW3 n then u n else 0

/-- **OPEN (lower-face facet statement at bottom value `∞`).** In the `(1,1)` stratum, the top root
`t* = -c₁₀/c₁₁` of `∂_bot Q` on the profiles `Π(x₁, x₂, u)` depends only on `u n₀` (written as a
cross identity, so no division occurs). On the layered profiles `t* = φ(x₃)`, so this says
`t* = φ(u n₀)` on all of `Π`. Evidence: exact order-2 jet computation
(`scripts/cas/o1-branch2-w2/l4o_order2full.py`). Not used in any proof below. -/
def HypN11BotInfFacet (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    splitRegPoly Q ≠ 0 → splitRegPoly (complementPoly Q) ≠ 0 →
    ∀ n₀ n₀' : Fin 4,
      clearedGradY Q (lagW3 n₀) ≠ 0 →
      (∀ n : Fin 4, n ≠ n₀ → clearedGradY Q (lagW3 n) = 0) →
      clearedGradY (complementPoly Q) (lagW3 n₀') ≠ 0 →
      (∀ n : Fin 4, n ≠ n₀' → clearedGradY (complementPoly Q) (lagW3 n) = 0) →
      ∀ (x₁ x₂ x₁' x₂' : K) (u u' : Fin 4 → K), u n₀ = u' n₀ →
        eval (piProf x₁ x₂ u) (botTopC10 Q) * eval (piProf x₁' x₂' u') (botTopC11 Q) =
          eval (piProf x₁' x₂' u') (botTopC10 Q) * eval (piProf x₁ x₂ u) (botTopC11 Q)

/-- **OPEN.** In the `(1,1)` stratum with `n₀ ∈ {0, 3}`, `botTopDisc Q` vanishes on every middle
profile whose weight-1 values are equal. (Informal proof from `HypN11BotInfFacet`:
`docs/conjectures/o1-branch2-world2.md`, §8.) -/
def HypN11WtOneEqVanish (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    splitRegPoly Q ≠ 0 → splitRegPoly (complementPoly Q) ≠ 0 →
    ∀ n₀ n₀' : Fin 4,
      clearedGradY Q (lagW3 n₀) ≠ 0 →
      (∀ n : Fin 4, n ≠ n₀ → clearedGradY Q (lagW3 n) = 0) →
      clearedGradY (complementPoly Q) (lagW3 n₀') ≠ 0 →
      (∀ n : Fin 4, n ≠ n₀' → clearedGradY (complementPoly Q) (lagW3 n) = 0) →
      (n₀ = 0 ∨ n₀ = 3) →
      ∀ M : Vertex 4 → K, WtOneEq M → eval M (botTopDisc Q) = 0

/-- **OPEN.** `HypWorldIIN11` in the case `(n₀, n₀') = (1, 2)`. -/
def HypN11Inner (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    splitRegPoly Q ≠ 0 → splitRegPoly (complementPoly Q) ≠ 0 →
    clearedGradY Q (lagW3 1) ≠ 0 →
    (∀ n : Fin 4, n ≠ 1 → clearedGradY Q (lagW3 n) = 0) →
    clearedGradY (complementPoly Q) (lagW3 2) ≠ 0 →
    (∀ n : Fin 4, n ≠ 2 → clearedGradY (complementPoly Q) (lagW3 n) = 0) → False

/-- **OPEN (the double pure-lag residual of `docs/conjectures/o1-branch2-world2.md`, §10.6).** The `(1,1)`
stratum in which, in addition, the first-order data of the upper solve are pure-lag at the lower split profile, both
for `Q` (support `{lagW3 n₀, top}`) and for `REV Q` (support `{lagW3 n₀', top}`). §10 gives an informal all-orders jet
argument (not formalized) that reduces `HypWorldIIN11` to this statement together with the exceptional sub-loci listed
in §10.5. Not used in any proof below. -/
def HypN11DoubleResidual (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    splitRegPoly Q ≠ 0 → splitRegPoly (complementPoly Q) ≠ 0 →
    ∀ n₀ n₀' : Fin 4,
      clearedGradY Q (lagW3 n₀) ≠ 0 →
      (∀ n : Fin 4, n ≠ n₀ → clearedGradY Q (lagW3 n) = 0) →
      clearedGradY (complementPoly Q) (lagW3 n₀') ≠ 0 →
      (∀ n : Fin 4, n ≠ n₀' → clearedGradY (complementPoly Q) (lagW3 n) = 0) →
      (∀ v : Vertex 4, v ≠ lagW3 n₀ → v ≠ top4V → clearedGradX Q v = 0) →
      (∀ v : Vertex 4, v ≠ lagW3 n₀' → v ≠ top4V → clearedGradX (complementPoly Q) v = 0) → False

/-- Evaluation only sees the variables of positive degree. -/
private theorem eval_eq_of_degreeOf_zero_outside {σ : Type*} [DecidableEq σ]
    {Q : MvPolynomial σ K} {S : Set σ} (hdeg : ∀ w, w ∉ S → Q.degreeOf w = 0)
    {f g : σ → K} (hfg : ∀ w ∈ S, f w = g w) : eval f Q = eval g Q := by
  classical
  conv_lhs => rw [Q.as_sum]
  conv_rhs => rw [Q.as_sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [eval_monomial, eval_monomial]
  congr 1
  refine Finsupp.prod_congr fun w hw ↦ ?_
  by_cases hwS : w ∈ S
  · rw [hfg w hwS]
  · exfalso
    have h0 : s w = 0 :=
      Nat.eq_zero_of_le_zero ((monomial_le_degreeOf w hs).trans_eq (hdeg w hwS))
    exact Finsupp.mem_support_iff.mp hw h0

/-- If `Q` vanishes on the line `base + t • y` and the shifted polynomial has no homogeneous
part below order `r`, then the order-`r` part vanishes at `y`. -/
private theorem eval_homogPartBT_eq_zero_of_line [Infinite K] {σ : Type*} [Fintype σ]
    [DecidableEq σ] {Q : MvPolynomial σ K} {base y : σ → K} {r : ℕ}
    (hvan : ∀ k < r, homogPartBT k (shiftPolyBT base Q) = 0)
    (hline : ∀ t : K, eval (fun v ↦ base v + y v * t) Q = 0) :
    eval y (homogPartBT r (shiftPolyBT base Q)) = 0 := by
  let δ : σ → PowerSeries K := fun v ↦ PowerSeries.C (y v) * PowerSeries.X
  have hδ0 : ∀ v, PowerSeries.coeff 0 (δ v) = 0 := fun v ↦ by simp [δ]
  have hδ1 : (fun v ↦ PowerSeries.coeff 1 (δ v)) = y := by
    funext v; simp [δ]
  have hr := (coeff_eval₂_PS_of_minOrder hvan hδ0).2
  rw [hδ1] at hr
  rw [← hr, ← eval₂_PS_eq_shiftPolyBT]
  -- The power series is the image of a polynomial in one variable that vanishes everywhere.
  let G : Polynomial K := eval₂ Polynomial.C
    (fun v ↦ Polynomial.C (base v) + Polynomial.C (y v) * Polynomial.X) Q
  have hG : G = 0 := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_zero]
    have h := MvPolynomial.eval₂_comp_left (Polynomial.evalRingHom t) Polynomial.C
      (fun v ↦ Polynomial.C (base v) + Polynomial.C (y v) * Polynomial.X) Q
    have hc : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by
      ext a; simp
    rw [hc] at h
    change Polynomial.eval t G = 0
    rw [show Polynomial.eval t G = Polynomial.evalRingHom t G from rfl, h]
    have hfun : ((Polynomial.evalRingHom t) ∘
        fun v ↦ Polynomial.C (base v) + Polynomial.C (y v) * Polynomial.X) =
        fun v ↦ base v + y v * t := by
      funext v; simp
    rw [hfun]
    exact hline t
  have hPS := MvPolynomial.eval₂_comp_left (Polynomial.coeToPowerSeries.ringHom (R := K))
    Polynomial.C (fun v ↦ Polynomial.C (base v) + Polynomial.C (y v) * Polynomial.X) Q
  have hc : (Polynomial.coeToPowerSeries.ringHom (R := K)).comp Polynomial.C = PowerSeries.C := by
    ext a; simp [Polynomial.coeToPowerSeries.ringHom, Polynomial.coe_C]
  have hfun : ((Polynomial.coeToPowerSeries.ringHom (R := K)) ∘
      fun v ↦ Polynomial.C (base v) + Polynomial.C (y v) * Polynomial.X) =
      fun v ↦ PowerSeries.C (base v) + δ v := by
    funext v
    simp [δ, Polynomial.coeToPowerSeries.ringHom, Polynomial.coe_add, Polynomial.coe_mul,
      Polynomial.coe_C, Polynomial.coe_X]
  rw [hc, hfun] at hPS
  rw [← hPS]
  change PowerSeries.coeff r ((Polynomial.coeToPowerSeries.ringHom (R := K)) G) = 0
  rw [hG, map_zero, map_zero]

private theorem midProf_wt1 (m : Fin 3 → K) {v : Vertex 4} (hv : weight v = 1) :
    midProf m v = m 0 := by
  have h1 : weightFin5 v = 1 := Fin.ext hv
  simp [midProf, h1]

/-- **Kernel-checked.** In the `(1,1)` stratum, `botTopDisc P` does not vanish on the whole
weight-1-equal subspace. -/
theorem false_of_botTopDisc_eq_zero_of_wtOneEq [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hR : AllDegCandidate (complementPoly P))
    (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0)
    (hregP : splitRegPoly P ≠ 0) (hregR : splitRegPoly (complementPoly P) ≠ 0)
    {n₀ n₀' : Fin 4}
    (hn₀ : clearedGradY P (lagW3 n₀) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ n₀ → clearedGradY P (lagW3 n) = 0)
    (hn₀' : clearedGradY (complementPoly P) (lagW3 n₀') ≠ 0)
    (hother' : ∀ n : Fin 4, n ≠ n₀' → clearedGradY (complementPoly P) (lagW3 n) = 0)
    (hvan : ∀ M : Vertex 4 → K, WtOneEq M → eval M (botTopDisc P) = 0) : False := by
  classical
  obtain ⟨_, x, _, hrest⟩ :=
    botTopDisc_weight2_pair_of_N1_and_rev_N1 h hR hα hΔ hregP hregR hn₀ hother hn₀' hother'
  obtain ⟨hDne, hsupp⟩ := hrest
  apply hDne
  apply MvPolynomial.funext
  intro y
  rw [map_zero]
  let S : Set (Vertex 4) := {v | weight v = 2 ∧ v n₀ = false ∧ v n₀' = true}
  let y' : Vertex 4 → K := fun v ↦ if weight v = 2 ∧ v n₀ = false ∧ v n₀' = true then y v else 0
  have hyy : ∀ w ∈ S, y w = y' w := fun w hw ↦ by
    have hw' : weight w = 2 ∧ w n₀ = false ∧ w n₀' = true := hw
    simp only [y', hw', and_self, ite_true]
  rw [eval_eq_of_degreeOf_zero_outside (S := S) (fun w hw ↦ hsupp w hw) hyy]
  refine eval_homogPartBT_eq_zero_of_line
    (fun k hk ↦ homogPartBT_lt_globalMinOrderBT_eq_zero h hk _) fun t ↦ hvan _ ?_
  intro v w hv hw
  have hv2 : ¬ (weight v = 2 ∧ v n₀ = false ∧ v n₀' = true) := fun h' ↦ by omega
  have hw2 : ¬ (weight w = 2 ∧ w n₀ = false ∧ w n₀' = true) := fun h' ↦ by omega
  simp only [y', hv2, hw2, ite_false, midProf_wt1 _ hv, midProf_wt1 _ hw]

private theorem allDegAlpha_complementPoly_ne_zero_n11 {P : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha P ≠ 0) : allDegAlpha (complementPoly P) ≠ 0 := by
  intro h0
  rw [allDegAlpha_complementPoly] at h0
  exact hα (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))

private theorem allDegDisc_complementPoly_eq_zero_n11 {P : MvPolynomial (Vertex 4) K}
    (hΔ : allDegDisc P = 0) : allDegDisc (complementPoly P) = 0 := by
  unfold allDegDisc at hΔ ⊢
  rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
    allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
  have hcomm : allDegAlpha P * allDegDelta P - allDegGamma P * allDegBeta P = 0 := by
    linear_combination hΔ
  rw [hcomm, map_zero]

/-- The `(1,1)` hypotheses, as one predicate of `(Q, n₀, n₀')`. -/
private def N11Data (Q : MvPolynomial (Vertex 4) K) (n₀ n₀' : Fin 4) : Prop :=
  IsBHCCPoly Q ∧ allDegAlpha Q ≠ 0 ∧ allDegDisc Q = 0 ∧ wronskian0 Q = 0 ∧
    wronskian0 (complementPoly Q) = 0 ∧ splitRegPoly Q ≠ 0 ∧
    splitRegPoly (complementPoly Q) ≠ 0 ∧ clearedGradY Q (lagW3 n₀) ≠ 0 ∧
    (∀ n : Fin 4, n ≠ n₀ → clearedGradY Q (lagW3 n) = 0) ∧
    clearedGradY (complementPoly Q) (lagW3 n₀') ≠ 0 ∧
    (∀ n : Fin 4, n ≠ n₀' → clearedGradY (complementPoly Q) (lagW3 n) = 0)

/-- `REV` maps the `(1,1)` data of `(Q, n₀, n₀')` to those of `(REV Q, n₀', n₀)`. -/
private theorem n11Data_complementPoly [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} {n₀ n₀' : Fin 4} (hd : N11Data Q n₀ n₀') :
    N11Data (complementPoly Q) n₀' n₀ := by
  obtain ⟨hQ, hα, hΔ, hW, hWR, hreg, hregR, hn₀, hother, hn₀', hother'⟩ := hd
  refine ⟨isBHCCPoly_complementPoly_iff.mpr hQ, allDegAlpha_complementPoly_ne_zero_n11 hα,
    allDegDisc_complementPoly_eq_zero_n11 hΔ, hWR, ?_, hregR, ?_, hn₀', hother', ?_, ?_⟩
  · rw [complementPoly_involutive]; exact hW
  · rw [complementPoly_involutive]; exact hreg
  · rw [complementPoly_involutive]; exact hn₀
  · rw [complementPoly_involutive]; exact hother

/-- In the `(1,1)` stratum with `botTopDisc` vanishing on the weight-1-equal subspace: `False`. -/
private theorem false_of_n11Data_of_vanish [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} {n₀ n₀' : Fin 4} (hd : N11Data Q n₀ n₀')
    (hvan : ∀ M : Vertex 4 → K, WtOneEq M → eval M (botTopDisc Q) = 0) : False := by
  obtain ⟨hQ, hα, hΔ, _, _, hreg, hregR, hn₀, hother, hn₀', hother'⟩ := hd
  have hR : IsBHCCPoly (complementPoly Q) := isBHCCPoly_complementPoly_iff.mpr hQ
  exact false_of_botTopDisc_eq_zero_of_wtOneEq (allDegCandidate_of_isBHCCPoly hQ).1
    (allDegCandidate_of_isBHCCPoly hR).1 hα hΔ hreg hregR hn₀ hother hn₀' hother' hvan

private theorem n₀_ne_n₀'_of_n11Data [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} {n₀ n₀' : Fin 4} (hd : N11Data Q n₀ n₀') : n₀ ≠ n₀' := by
  obtain ⟨hQ, hα, hΔ, _, _, hreg, hregR, hn₀, hother, hn₀', hother'⟩ := hd
  have hR : IsBHCCPoly (complementPoly Q) := isBHCCPoly_complementPoly_iff.mpr hQ
  exact (botTopDisc_weight2_pair_of_N1_and_rev_N1 (allDegCandidate_of_isBHCCPoly hQ).1
    (allDegCandidate_of_isBHCCPoly hR).1 hα hΔ hreg hregR hn₀ hother hn₀' hother').1

/-- **Kernel-checked reduction.** `HypWorldIIN11` follows from the two OPEN statements
`HypN11WtOneEqVanish` (the cases `n₀ ∈ {0,3}` and, by `REV`, `n₀' ∈ {0,3}`) and `HypN11Inner`
(the case `(1,2)` and, by `REV`, `(2,1)`). -/
theorem hypWorldIIN11_of_wtOneEqVanish_of_inner [IsAlgClosed K] [CharZero K]
    (hV : HypN11WtOneEqVanish K) (hI : HypN11Inner K) : HypWorldIIN11 K := by
  intro Q hQ hα hΔ hW hWR hreg hregR n₀ n₀' hn₀ hother hn₀' hother'
  have hd : N11Data Q n₀ n₀' := ⟨hQ, hα, hΔ, hW, hWR, hreg, hregR, hn₀, hother, hn₀', hother'⟩
  have hdR := n11Data_complementPoly hd
  have hne := n₀_ne_n₀'_of_n11Data hd
  -- `n₀ ∈ {0,3}`
  by_cases h03 : n₀ = 0 ∨ n₀ = 3
  · exact false_of_n11Data_of_vanish hd
      (hV Q hQ hα hΔ hW hWR hreg hregR n₀ n₀' hn₀ hother hn₀' hother' h03)
  -- `n₀' ∈ {0,3}`: apply the same to `REV Q`.
  by_cases h03' : n₀' = 0 ∨ n₀' = 3
  · obtain ⟨hQR, hαR, hΔR, hWR', hWRR, hregR', hregRR, hn₀R, hotherR, hn₀'R, hother'R⟩ := hdR
    exact false_of_n11Data_of_vanish (n11Data_complementPoly hd)
      (hV _ hQR hαR hΔR hWR' hWRR hregR' hregRR n₀' n₀ hn₀R hotherR hn₀'R hother'R h03')
  -- `{n₀, n₀'} = {1, 2}`.
  have key : ∀ a b : Fin 4, a ≠ b → ¬ (a = 0 ∨ a = 3) → ¬ (b = 0 ∨ b = 3) →
      (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) := by decide
  have hcase := key n₀ n₀' hne h03 h03'
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hI Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'
  · obtain ⟨hQR, hαR, hΔR, hWR', hWRR, hregR', hregRR, hn₀R, hotherR, hn₀'R, hother'R⟩ := hdR
    exact hI _ hQR hαR hΔR hWR' hWRR hregR' hregRR hn₀R hotherR hn₀'R hother'R

end World2N1N1Sec

end IntegrableSystems.BHCC.GlobalO1Branch2W2
