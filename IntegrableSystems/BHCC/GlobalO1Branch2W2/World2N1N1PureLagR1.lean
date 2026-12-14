module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1PureLagTheta
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1Good12Zero

/-!
# World II, stratum `(1,1)`, pair `(1,2)`: pure lag when `botTopDisc` has order 1 (lane N11J)

`defY_eq_zero_of_shape` (kernel-checked): let `x` be a layered point with `α(x₁, x₂, x₃) ≠ 0` and
`A(Y) ≠ 0` at the upper base profile `Y = oneStepProfY P x 0`, and suppose the gradient of
`botTopDisc P` at `midProf (x₁, x₂, x₃)` is `c (e_{v₁} − e_{v₂})` with `c ≠ 0`, `v₁ = {0,2}`,
`v₂ = {2,3}` (the shape (F2) of `docs/conjectures/o1-branch2-world2.md` with `r = 1` at the pair
`(1,2)`). Then the pure-lag defect `Ξ` of the top solve at `Y` in the coordinate `q = lagW3 1`
vanishes identically.

Proof (the order-by-order induction of §13.4 replaced by one lowest-order argument). If `Ξ ≠ 0`,
let `H` be its lowest homogeneous part (degree `k`). Along the bottom parameter `x_s = xShift0 P x s`
the upper base profile `Y` does not move, and `defect_identity_generic` gives
`H(M̃_j(η; s)) = H(M̃_l(η; s))` for same-group faces, where the lag slots carry
`θ_m = L₀(η⁽ᵐ⁾) + s⁻¹ L₁(η⁽ᵐ⁾)` (`theta1_xShift0`). Both sides are polynomials in `λ = s⁻¹`, so
their top coefficients in `λ` agree: for the top part `H_D` of `H` in the four lag slots,
`H_D(M̃_j) = H_D(M̃_l)` at the shape `θ_m = κ N_m`, `κ = −c/α² ≠ 0` (`alpha_mul_pderiv_W0`), and by
homogeneity in the lag slots at the shape `λ N_m` for every `λ`. `rigid12_lam` (Lemma 13.2 at the
linear shape, λ free) gives that `H_D` depends only on `y_q`; `H_D` vanishes on the `q`-line
(`barMap_wPart_homogPart_defect`), so `H_D = 0`, against `H ≠ 0`.

`botTopDisc_eq_zero_of_defY` (kernel-checked): `Ξ = 0` at a profile with `A(Y) ≠ 0` forces
`botTopDisc P = 0`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.PoleJetGood

variable {K : Type*} [Field K]

/-! ### Helpers -/

theorem poly_eval_eval₂ {σ : Type*} (g : σ → Polynomial K) (F : MvPolynomial σ K) (t : K) :
    (eval₂ Polynomial.C g F).eval t = MvPolynomial.eval (fun v ↦ (g v).eval t) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hr]
  | mul_X p v ih => simp only [eval₂_mul, Polynomial.eval_mul, map_mul, ih, eval₂_X, eval_X]

theorem eval_wPart_scale {σ : Type*} [DecidableEq σ] (W : Finset σ) (D : ℕ)
    (F : MvPolynomial σ K) (t : K) (y : σ → K) :
    MvPolynomial.eval (fun v ↦ if v ∈ W then t * y v else y v) (wPart W D F) =
      t ^ D * MvPolynomial.eval y (wPart W D F) := by
  classical
  unfold wPart
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hD : wDegS W s = D := (Finset.mem_filter.mp hs).2
  rw [eval_monomial, eval_monomial]
  have hprod : (s.prod fun v e ↦ (if v ∈ W then t * y v else y v) ^ e) =
      t ^ wDegS W s * s.prod fun v e ↦ y v ^ e := by
    unfold Finsupp.prod wDegS Finsupp.sum
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    dsimp only
    split_ifs
    · rw [mul_pow]
    · simp
  rw [hprod, hD]
  ring

theorem degreeOf_le_of_coeff {σ : Type*} {F G : MvPolynomial σ K} (v : σ)
    (h : ∀ s, F.coeff s ≠ 0 → G.coeff s ≠ 0) : F.degreeOf v ≤ G.degreeOf v := by
  classical
  rw [degreeOf_eq_sup, degreeOf_eq_sup]
  exact Finset.sup_mono fun s hs ↦ mem_support_iff.mpr (h s (mem_support_iff.mp hs))

private theorem wt3_lagW3_one : Cube.weight (lagW3 1) = 3 := by decide

private theorem V12q_eq : V12.q = lagW3 1 := by decide

/-- The lag slots: the four weight-3 vertices. -/
def lagSlots : Finset (Vertex 4) := Finset.univ.filter fun v ↦ Cube.weight v = 3

private theorem lagW3_ne_top (n : Fin 4) : lagW3 n ≠ top4V := by revert n; decide

private theorem lagW3_ne_bot (n : Fin 4) : lagW3 n ≠ bot4V := by revert n; decide

theorem eval_aeval_gen {σ : Type*} (g : σ → MvPolynomial σ K) (F : MvPolynomial σ K)
    (M : σ → K) : MvPolynomial.eval M (aeval g F) = MvPolynomial.eval (fun v ↦ MvPolynomial.eval M (g v)) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp only [map_add, hp, hr]
  | mul_X p v ih => simp only [map_mul, ih, aeval_X, eval_X]

theorem degreeOf_top_defY {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (Y : Vertex 4 → K) (n : Fin 4) : (defY P Y (lagW3 n)).degreeOf top4V = 0 := by
  have hB : (bsY P Y).degreeOf top4V = 0 :=
    degreeOf_shiftPolyBT_eq_zero Y (degreeOf_killVarBT_self top4V P)
  have hA : (asY P Y).degreeOf top4V = 0 :=
    degreeOf_shiftPolyBT_eq_zero Y (degreeOf_pderiv_self_eq_zero_bt (hMA top4V))
  have hbar : ∀ F : MvPolynomial (Vertex 4) K, F.degreeOf top4V = 0 →
      (barMap (lagW3 n) F).degreeOf top4V = 0 := fun F hF ↦ by
    refine Nat.eq_zero_of_le_zero ((degreeOf_le_of_coeff top4V fun s hs ↦ ?_).trans_eq hF)
    rw [coeff_barMap] at hs
    split_ifs at hs
    · exact hs
    · exact absurd rfl hs
  unfold defY defectPoly
  refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le _ _ _).trans (max_le ?_ ?_))
  · exact (degreeOf_mul_le _ _ _).trans (by rw [hbar _ hB, hA])
  · exact (degreeOf_mul_le _ _ _).trans (by rw [hbar _ hA, hB])

/-! ### `Ξ = 0` forces `botTopDisc = 0` -/

/-- **Kernel-checked.** If the pure-lag defect of the top solve at a profile `Y` with `A(Y) ≠ 0`
vanishes, then `botTopDisc P = 0`. -/
theorem botTopDisc_eq_zero_of_defY [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (Y : Vertex 4 → K) (n : Fin 4)
    (hAY : MvPolynomial.eval Y (pderiv top4V P) ≠ 0) (hΞ : defY P Y (lagW3 n) = 0) :
    botTopDisc P = 0 := by
  classical
  set q := lagW3 n with hq
  have hqb : q ≠ bot4V := by rw [hq]; exact lagW3_ne_bot n
  -- the cross identity through the `q`-line at `Y`
  have hcr : ∀ f : Vertex 4 → K,
      MvPolynomial.eval (update Y q (f q)) (killVarBT top4V P) *
          MvPolynomial.eval f (pderiv top4V P) =
        MvPolynomial.eval f (killVarBT top4V P) *
          MvPolynomial.eval (update Y q (f q)) (pderiv top4V P) := by
    intro f
    have h := congrArg (MvPolynomial.eval (fun v ↦ f v - Y v)) hΞ
    rw [map_zero, defY, eval_defectPoly, bsY, asY, eval_shiftPolyBT_eq, eval_shiftPolyBT_eq,
      eval_shiftPolyBT_eq, eval_shiftPolyBT_eq] at h
    have h1 : (fun v ↦ barPt q (fun v ↦ f v - Y v) v + Y v) = update Y q (f q) := by
      funext v; by_cases hv : v = q
      · subst hv; simp [barPt]
      · simp [barPt, hv, update_of_ne hv]
    have h2 : (fun v ↦ f v - Y v + Y v) = f := by funext v; ring
    rw [h1, h2] at h
    linear_combination h
  -- the slope polynomial along the `q`-line
  let Aq : MvPolynomial (Vertex 4) K :=
    aeval (fun v ↦ if v = q then X q else C (Y v)) (pderiv top4V P)
  have hAq : ∀ M, MvPolynomial.eval M Aq = MvPolynomial.eval (update Y q (M q)) (pderiv top4V P) := by
    intro M
    simp only [Aq, eval_aeval_gen]
    refine congrArg (fun z ↦ MvPolynomial.eval z (pderiv top4V P)) (funext fun v ↦ ?_)
    by_cases hv : v = q
    · subst hv; simp
    · simp [hv, update_of_ne hv]
  have hAq0 : Aq ≠ 0 := by
    intro h0
    have := hAq Y
    rw [h0, map_zero, update_eq_self] at this
    exact hAY this.symm
  have hprod : Aq * botTopDisc P = 0 := by
    apply MvPolynomial.funext
    intro M
    rw [map_mul, map_zero, hAq]
    have c1 := hcr (update M bot4V 1)
    have c0 := hcr (update M bot4V 0)
    simp only [update_of_ne hqb] at c1 c0
    rw [killVarBT_top4V_eq_botTop hMA, pderiv_top4V_eq_botTop hMA] at c1 c0
    have hev (R : MvPolynomial (Vertex 4) K) (hR : R.degreeOf bot4V = 0) (c : K) :
        MvPolynomial.eval (update M bot4V c) R = MvPolynomial.eval M R := by
      rw [← eval₂_id, ← eval₂_id]
      exact eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hR fun w hw ↦ update_of_ne hw c M
    simp only [map_add, map_mul, eval_X, update_self,
      hev _ (botTopC11_deg_bot_top hMA).1, hev _ (botTopC10_deg_bot_top hMA).1,
      hev _ (botTopC01_deg_bot_top hMA).1, hev _ (botTopC00_deg_bot_top P).1] at c1 c0
    unfold botTopDisc
    rw [map_sub, map_mul, map_mul]
    rw [pderiv_top4V_eq_botTop hMA]
    simp only [map_add, map_mul, eval_X]
    linear_combination (MvPolynomial.eval M (botTopC01 P)) * (c1 - c0) -
      (MvPolynomial.eval M (botTopC11 P)) * c0
  rcases mul_eq_zero.mp hprod with h | h
  · exact absurd h hAq0
  · exact h

/-! ### The case `r = 1` at the pair `(1,2)` -/

private theorem wt_v1 : Cube.weight (vx4 [0,2]) = 2 := by decide
private theorem v1_ne_v2 : vx4 [0,2] ≠ vx4 [2,3] := by decide
private theorem v1_ne_top : vx4 [0,2] ≠ top4V := by decide
private theorem v2_ne_top : vx4 [2,3] ≠ top4V := by decide

private theorem mem_lagSlots {v : Vertex 4} : v ∈ lagSlots ↔ Cube.weight v = 3 := by
  simp [lagSlots]

private theorem ne_top_of_wt3 {v : Vertex 4} (h : Cube.weight v = 3) : v ≠ PoleJetGood.top4 := by
  rintro rfl; revert h; decide

/-- **Pure lag at the pair `(1,2)` when the gradient of `botTopDisc` has the shape `c (e_{v₁} − e_{v₂})`.** -/
theorem defY_eq_zero_of_shape [Infinite K] [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P)) (hΔ : allDegDisc P = 0)
    {x : Fin 4 → K} (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hAY : MvPolynomial.eval (oneStepProfY P x 0) (pderiv top4V P) ≠ 0)
    (c : K) (hc0 : c ≠ 0)
    (hgrad : ∀ v, v ≠ top4V → MvPolynomial.eval (midProf (midTriple x)) (pderiv v (botTopDisc P)) =
      if v = vx4 [0,2] then c else if v = vx4 [2,3] then -c else 0) :
    defY P (oneStepProfY P x 0) (lagW3 1) = 0 := by
  classical
  by_contra hne
  set Y := oneStepProfY P x 0 with hY
  set Ξ := defY P Y (lagW3 1) with hΞ
  have hex : ∃ k, homogPartBT k Ξ ≠ 0 := exists_homogPartBT_ne_zero hne
  set k := Nat.find hex with hkdef
  have hH : homogPartBT k Ξ ≠ 0 := Nat.find_spec hex
  have hk : ∀ m < k, homogPartBT m Ξ = 0 := fun m hm ↦ by
    by_contra h; exact Nat.find_min hex hm h
  set H := homogPartBT k Ξ with hHdef
  set W := (lagSlots : Finset (Vertex 4))
  set D := wDeg W H
  set HD := wPart W D H with hHDdef
  have hHD : HD ≠ 0 := wPart_wDeg_ne_zero W hH
  set α := MvPolynomial.eval (midTriple x) (allDegAlpha P) with hαdef
  set L0 : Vertex 4 → K := fun w ↦
    -(MvPolynomial.eval (poleW0 P x) (pderiv bot4V (pderiv w P))) / α
  set L1 : Vertex 4 → K := fun w ↦ -(MvPolynomial.eval (poleW0 P x) (pderiv w P)) / α
  set κ : K := -c / α ^ 2 with hκ
  have hκ0 : κ ≠ 0 := by rw [hκ]; exact div_ne_zero (neg_ne_zero.mpr hc0) (pow_ne_zero 2 hα)
  -- the two linear forms of a lower face
  let lin (L : Vertex 4 → K) (η : Vertex 5 → K) (m : Fin 5) : K :=
    ∑ w : Vertex 4, if w = top4V then 0 else L w * η (Fin.insertNth m false w)
  have hL1 : ∀ η m, lin L1 η m = κ * nn2 V12 m η := by
    intro η m
    have hw : ∀ w : Vertex 4, w ≠ top4V → L1 w =
        -(if w = vx4 [0,2] then c else if w = vx4 [2,3] then -c else 0) / α ^ 2 := by
      intro w hwt
      have h := alpha_mul_pderiv_W0 hMA hΔ hα w
      rw [hgrad w hwt] at h
      simp only [L1]
      field_simp
      linear_combination -h
    simp only [lin]
    rw [Finset.sum_eq_add (s := Finset.univ)
      (f := fun w ↦ if w = top4V then (0 : K) else L1 w * η (Fin.insertNth m false w))
      (vx4 [0,2]) (vx4 [2,3]) v1_ne_v2]
    · rw [if_neg v1_ne_top, if_neg v2_ne_top, hw _ v1_ne_top, hw _ v2_ne_top, if_pos rfl,
        if_neg (Ne.symm v1_ne_v2), if_pos rfl, nn2, hκ]
      simp only [V12, PoleJetGood.lo]
      field_simp
      ring
    · intro w _ hw2
      by_cases hwt : w = top4V
      · rw [if_pos hwt]
      · rw [if_neg hwt, hw w hwt, if_neg hw2.1, if_neg hw2.2]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  -- the polynomials in `λ = s⁻¹`
  let cv (j : Fin 5) (η : Vertex 5 → K) (v : Vertex 4) : K :=
    if v = PoleJetGood.top4 then 0 else η (PoleJetGood.up j v)
  let av (L : Vertex 4 → K) (j : Fin 5) (η : Vertex 5 → K) (v : Vertex 4) : K :=
    lin L η (j.succAbove (PoleJetGood.lagIdx v))
  let pj (j : Fin 5) (η : Vertex 5 → K) : Polynomial K :=
    eval₂ Polynomial.C (affSub W (av L0 j η) (av L1 j η) (cv j η)) H
  have hpj : ∀ j η (s : K), s ≠ 0 → (pj j η).eval s⁻¹ =
      MvPolynomial.eval (PoleJetGood.mt (fun e ↦ e) (fun m e ↦ theta1 P (xShift0 P x s) e m) j η) H := by
    intro j η s hs
    simp only [pj]
    rw [poly_eval_eval₂]
    refine congrArg (fun z ↦ MvPolynomial.eval z H) (funext fun v ↦ ?_)
    simp only [affSub, PoleJetGood.mt]
    by_cases hv3 : Cube.weight v = 3
    · rw [if_pos (mem_lagSlots.mpr hv3), if_neg (ne_top_of_wt3 hv3), if_pos hv3,
        theta1_xShift0 hMA hΔ hα hs]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        av, lin]
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      split_ifs <;> ring
    · rw [if_neg (fun h ↦ hv3 (mem_lagSlots.mp h))]
      simp only [Polynomial.eval_C, cv]
      split_ifs <;> rfl
  -- the identity for every `η` and same-group faces
  have hident : ∀ (η : Vertex 5 → K) (j l : Fin 5), j.succAbove 1 = l.succAbove 1 →
      MvPolynomial.eval (PoleJetGood.phiL V12 κ j η) HD =
        MvPolynomial.eval (PoleJetGood.phiL V12 κ l η) HD := by
    intro η j l hjl
    have hpoly : pj j η = pj l η := by
      apply Polynomial.eq_of_infinite_eval_eq
      have hinf : ({0}ᶜ : Set K).Infinite := (Set.finite_singleton 0).infinite_compl
      refine hinf.mono fun t ht ↦ ?_
      have ht0 : t ≠ 0 := ht
      have hs : t⁻¹ ≠ 0 := inv_ne_zero ht0
      simp only [Set.mem_setOf_eq]
      have e1 := hpj j η t⁻¹ hs
      have e2 := hpj l η t⁻¹ hs
      rw [inv_inv] at e1 e2
      rw [e1, e2]
      have hαs : MvPolynomial.eval (midTriple (xShift0 P x t⁻¹)) (allDegAlpha P) ≠ 0 := by
        rwa [midTriple_xShift0]
      have hAs : MvPolynomial.eval (xShift0 P x t⁻¹) (allDegA P) ≠ 0 := by
        rw [eval_allDegA_xShift0 P hα]; exact mul_ne_zero hα hs
      have hAYs : MvPolynomial.eval (oneStepProfY P (xShift0 P x t⁻¹) 0) (pderiv top4V P) ≠ 0 := by
        rwa [oneStepProfY_xShift0]
      have hks : ∀ m < k, homogPartBT m (defY P (oneStepProfY P (xShift0 P x t⁻¹) 0) (lagW3 1)) = 0 := by
        rw [oneStepProfY_xShift0]; exact hk
      have h := defect_identity_generic hMA hc hΔ hαs hAs hAYs 1 k hks η j l hjl
      rw [oneStepProfY_xShift0] at h
      exact h
    have hcoef := congrArg (fun p : Polynomial K ↦ p.coeff D) hpoly
    simp only [pj] at hcoef
    rw [coeff_wDeg_eval₂, coeff_wDeg_eval₂] at hcoef
    have htopPt : ∀ i, topPt W (av L1 i η) (cv i η) = PoleJetGood.phiL V12 κ i η := by
      intro i
      funext v
      simp only [topPt, PoleJetGood.phiL, PoleJetGood.mt, av, cv]
      by_cases hv3 : Cube.weight v = 3
      · rw [if_pos (mem_lagSlots.mpr hv3), if_neg (ne_top_of_wt3 hv3), if_pos hv3, hL1]
        rfl
      · rw [if_neg (fun h ↦ hv3 (mem_lagSlots.mp h))]
        split_ifs <;> rfl
    rw [htopPt, htopPt] at hcoef
    exact hcoef
  -- every `λ`, by homogeneity in the lag slots
  have hlam : ∀ (lam : K) (η : Vertex 5 → K) (j : Fin 5),
      MvPolynomial.eval (PoleJetGood.phiL V12 lam j η) HD =
        (lam / κ) ^ D * MvPolynomial.eval (PoleJetGood.phiL V12 κ j η) HD := by
    intro lam η j
    rw [← eval_wPart_scale]
    refine congrArg (fun z ↦ MvPolynomial.eval z HD) (funext fun v ↦ ?_)
    simp only [PoleJetGood.phiL, PoleJetGood.mt, PoleJetGood.thL]
    by_cases hv3 : Cube.weight v = 3
    · have hvW : v ∈ W := mem_lagSlots.mpr hv3
      simp only [hvW, ite_true, ne_top_of_wt3 hv3, ite_false, hv3]
      field_simp
    · have hvW : v ∉ W := fun h ↦ hv3 (mem_lagSlots.mp h)
      simp only [hvW, ite_false, hv3]
  have hinv : ∀ (lam : K) (η : Vertex 5 → K) (j j' : Fin 5), j.succAbove 1 = j'.succAbove 1 →
      MvPolynomial.eval (PoleJetGood.phiL V12 lam j η) HD =
        MvPolynomial.eval (PoleJetGood.phiL V12 lam j' η) HD := by
    intro lam η j j' hjj
    rw [hlam lam η j, hlam lam η j', hident η j j' hjj]
  -- `HD` does not involve the top vertex
  have hdegTop : HD.degreeOf top4V = 0 := by
    refine Nat.eq_zero_of_le_zero ((degreeOf_le_of_coeff top4V fun s hs ↦ ?_).trans_eq
      (degreeOf_top_defY hMA Y 1))
    rw [hHDdef, coeff_wPart, hHdef, coeff_homogPartBT] at hs
    split_ifs at hs with h1 h2
    · exact hs
    · exact absurd rfl hs
    · exact absurd rfl hs
  have htop : PoleJetGood.DepOn HD {v | v ≠ PoleJetGood.top4} := by
    intro y y' hyy
    rw [← eval₂_id, ← eval₂_id]
    exact eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hdegTop fun w hw ↦ hyy w hw
  have hdep := PoleJetGood.rigid12_lam HD htop hinv
  rw [V12q_eq] at hdep
  have hzero := eq_zero_of_depOn_q_of_barMap (lagW3 1) HD
    (fun y y' hyy ↦ hdep y y' fun v hv ↦ by rw [Set.mem_singleton_iff.mp hv]; exact hyy)
    (barMap_wPart_homogPart_defect (lagW3 1) _ _ W D k)
  exact hHD hzero

end IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
