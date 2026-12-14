module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing0N01CaseIIb1

/-!
# Theorem N01 — Case (ii-b) Part 2: Case (ii-b-2) (`F3_{s₀} ≠ 0`) and Unconditional `not_van01`

This module finishes Theorem N01 unconditionally:
1. Proves `algIndep_revRoot_of_algIndep`: if `u : Fin 15 → K(n)` is algebraically independent over `K`,
   replacing slot `p` by `revRoot(u, u p)` preserves algebraic independence over `K`.
2. Closes **Case (ii-b-2)** (`false_of_caseIIb_Fs0_ne_zero`, Astra §5.5 repair):
   - From `hFs0 ≠ 0` and `hH_id`, proves `H_l ≠ 0`, `H_a ≠ 0`, `H_b ≠ 0` and solves
     `H(y02, y12, y012, z₁) = H(y03, y13, y013, z₁)` linearly for `y12` (using `deg_{s₁} ≤ 1`).
   - Constructs the 24-variable chart `𝒞` (`Fin 26 \ {10=y12, 24=y134}`), proves `X^(1)` free,
     `X^(0)` dominant via the `2×2` block `∂(H3, y12)/∂(y034, y02)` (`det = -h_{3,l} h_{2,a} t_{1,l1} / h_{2,b} ≠ 0`),
     `X^(2)` dominant (`y124`), `X^(3)` dominant (`y13`), and the `X^(4)` dichotomy (`∂_{y034} y12 ≠ 0`
     vs hypersurface `H4` + `H4 ∩ H*` giving pivot `v ∈ {y01, y1, y0}`).
   - Proves both `Ψ₂|𝒞` and `Ψ₃|𝒞` have rank 14 onto `H*` via strictly lower-triangular `14×14`
     Jacobians (in the single chart `𝒞`!), deduces `F3(y02, y012, z₁) = F3(y03, y013, z₁)`, and
     contradicts `hFs0` via the `5×5` lower-triangular `(y02, y012, y03, y013, z₁)`.
3. Assembles **`theorem not_van01`** unconditionally combining `Step0` + `CaseI` + `CaseIIa` +
   `CaseIIb1` + `CaseIIb2`!
-/

@[expose] public section

set_option maxHeartbeats 6400000
noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing0N01

open MvPolynomial Matrix Function
open IntegrableSystems.Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.UnitLinks
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap

variable {K : Type*} [Field K]

/-! ## Section 1: Reusable Helpers for Chart `𝒞` (`Fin 24`) -/

private theorem eval_eq_aeval_b2 {σ : Type*} (f : σ → K) (P : MvPolynomial σ K) :
    eval f P = aeval f P := rfl

private theorem pderiv_eq_zero_of_deg0 {σ : Type*} [DecidableEq σ] {v : σ} {P : MvPolynomial σ K}
    (h : P.degreeOf v = 0) : pderiv v P = 0 :=
  pderiv_eq_zero_of_notMem_vars fun hm ↦ mem_vars_iff_degreeOf_ne_zero.mp hm h

section ChartCHelpers

/-- If `u : Fin 15 → K(n)` is algebraically independent over `K`, then replacing slot `p` by
`revRoot(u)` (`aeval u (revRootNum Q p) / aeval u (revRootDen Q p)`) preserves algebraic independence! -/
theorem algIndep_revRoot_of_algIndep [CharZero K] [Infinite K] {n : ℕ}
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hI : Irreducible Q)
    (hFull : ∀ v : Vertex 4, Q.degreeOf v = 1) (p : Fin 15)
    (u : Fin 15 → FractionRing (MvPolynomial (Fin n) K))
    (hu : ∀ F : MvPolynomial (Fin 15) K, aeval u F = 0 → F = 0) :
    ∀ F : MvPolynomial (Fin 15) K,
      aeval (update u p (aeval u (revRootNum Q p) / aeval u (revRootDen Q p))) F = 0 → F = 0 := by
  let emb := liftAlgHomOfAlgIndep u hu
  let w : Fin 15 → FractionRing (MvPolynomial (Fin 15) K) :=
    update (fun r : Fin 15 ↦ Xfrac (K := K) r) p (revRootFrac Q p)
  have hcomp : emb.comp (aeval w) =
      aeval (update u p (aeval u (revRootNum Q p) / aeval u (revRootDen Q p))) := by
    apply MvPolynomial.algHom_ext; intro r
    simp only [AlgHom.comp_apply, aeval_X]
    by_cases hr : r = p
    · subst hr
      simp only [w, update_self, revRootFrac, map_div₀, emb, liftAlgHomOfAlgIndep_algebraMap]
    · simp only [w, Function.update_of_ne hr, Xfrac, emb, liftAlgHomOfAlgIndep_algebraMap, aeval_X]
  -- Show `w` is algebraically independent in `K(15)` via a diagonal `15×15` Jacobian!
  -- Wait: `fracDeriv p (revRootFrac Q p) ≠ 0` because `revRootFrac Q p = -(X p * A₀ + B₀) / (X p * A₁ + B₁)`
  -- has numerator of `∂_p` equal to `B₀ * A₁ - A₀ * B₁ = polyDerivNum (-n01B15 Q) (n01A15 Q) p ≠ 0`!
  have hdp_ne : fracDeriv p (revRootFrac Q p) ≠ 0 := by
    have hden_ne : revRootDen Q p ≠ 0 := revRootDen_ne_zero hMA hFull p
    have hmD : algebraMap (MvPolynomial (Fin 15) K) (FractionRing (MvPolynomial (Fin 15) K))
        (revRootDen Q p) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hden_ne)
    rw [revRootFrac, fracDeriv_div_field p _ _ hmD, fracDeriv_algebraMap, fracDeriv_algebraMap]
    refine div_ne_zero ?_ (pow_ne_zero 2 hmD)
    rw [← map_mul, ← map_mul, ← map_sub]
    have hnum_eq : pderiv p (revRootNum Q p) * revRootDen Q p -
        revRootNum Q p * pderiv p (revRootDen Q p) = polyDerivNum (-n01B15 Q) (n01A15 Q) p := by
      have hlinA := eq_killVarBT_add_X_mul_pderiv (v := p) (n01A15_degreeOf_le_one hMA p)
      have hlinB := eq_killVarBT_add_X_mul_pderiv (v := p) (n01B15_degreeOf_le_one hMA p)
      have hA0 : pderiv p (killVarBT p (n01A15 Q)) = 0 :=
        pderiv_eq_zero_of_deg0 (degreeOf_killVarBT_self p _)
      have hB0 : pderiv p (killVarBT p (n01B15 Q)) = 0 :=
        pderiv_eq_zero_of_deg0 (degreeOf_killVarBT_self p _)
      have hA1 : pderiv p (pderiv p (n01A15 Q)) = 0 :=
        pderiv_eq_zero_of_deg0 (degreeOf_pderiv_self_eq_zero_bt (n01A15_degreeOf_le_one hMA p))
      have hB1 : pderiv p (pderiv p (n01B15 Q)) = 0 :=
        pderiv_eq_zero_of_deg0 (degreeOf_pderiv_self_eq_zero_bt (n01B15_degreeOf_le_one hMA p))
      have hpN : pderiv p (revRootNum Q p) = -killVarBT p (n01A15 Q) := by
        simp [revRootNum, hA0, hB0]
      have hpD : pderiv p (revRootDen Q p) = pderiv p (n01A15 Q) := by
        simp [revRootDen, hA1, hB1]
      rw [hpN, hpD, revRootNum, revRootDen, polyDerivNum, map_neg]
      generalize hA' : pderiv p (n01A15 Q) = dA
      generalize hB' : pderiv p (n01B15 Q) = dB
      generalize hK0A : killVarBT p (n01A15 Q) = kA
      generalize hK0B : killVarBT p (n01B15 Q) = kB
      rw [hlinA, hlinB, hA', hB', hK0A, hK0B]
      ring
    rw [hnum_eq]
    have htau_ne := fracDeriv_n01Tau_ne_zero hMA hI hFull p
    have ht : top4V ∈ Q.vars := by rw [mem_vars_iff_degreeOf_ne_zero, hFull top4V]; exact one_ne_zero
    have hmA : algebraMap (MvPolynomial (Fin 15) K) (FractionRing (MvPolynomial (Fin 15) K))
        (n01A15 Q) ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
        (mem_nonZeroDivisors_of_ne_zero (n01A15_ne_zero hMA ht))
    intro h0; apply htau_ne
    rw [n01Tau, fracDeriv_div_field p _ _ hmA, fracDeriv_algebraMap, fracDeriv_algebraMap,
      ← map_mul, ← map_mul, ← map_sub]
    change algebraMap _ _ (polyDerivNum (-n01B15 Q) (n01A15 Q) p) / _ = 0
    rw [h0, zero_div]
  have hw_indep : ∀ F : MvPolynomial (Fin 15) K, aeval w F = 0 → F = 0 := by
    let eP : Fin 15 ≃ Fin 15 := Equiv.swap p (Fin.last 14)
    let J : Matrix (Fin 15) (Fin 15) (FractionRing (MvPolynomial (Fin 15) K)) :=
      Matrix.of fun i j ↦ fracDeriv (eP j) (w (eP i))
    have htri : J.BlockTriangular OrderDual.toDual := by
      intro i j hij
      have hlt : i < j := hij
      have hi_ne : i ≠ Fin.last 14 := ne_of_lt (lt_of_lt_of_le hlt (Fin.le_last j))
      have hePi : eP i ≠ p := fun h ↦ hi_ne (eP.injective (h.trans (Equiv.swap_apply_right p (Fin.last 14)).symm))
      simp only [J, Matrix.of_apply, w, Function.update_of_ne hePi, Xfrac, fracDeriv_algebraMap, pderiv_X]
      rw [Pi.single_eq_of_ne (eP.injective.ne (ne_of_lt hlt)), map_zero]
    have hdet : J.det ≠ 0 := by
      rw [Matrix.det_of_isLowerTriangular J htri]
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
      by_cases hi : i = Fin.last 14
      · subst hi
        have heP : eP (Fin.last 14) = p := Equiv.swap_apply_right p (Fin.last 14)
        rw [show J (Fin.last 14) (Fin.last 14) = fracDeriv (eP (Fin.last 14)) (w (eP (Fin.last 14))) from rfl, heP]
        simpa [w] using hdp_ne
      · have hePi : eP i ≠ p := fun h ↦ hi (eP.injective (h.trans (Equiv.swap_apply_right p (Fin.last 14)).symm))
        simp [J, w, Function.update_of_ne hePi, Xfrac, fracDeriv_algebraMap, pderiv_X]
    intro F hF
    have hF' : aeval (w ∘ eP) (rename eP.symm F) = 0 := by
      rw [aeval_rename]
      have hc : (w ∘ eP) ∘ eP.symm = w := funext fun r ↦ congrArg w (eP.apply_symm_apply r)
      rw [hc]; exact hF
    have h0 := algIndep_of_jacobian_det_ne_zero (w ∘ eP) eP hdet _ hF'
    exact rename_injective eP.symm eP.symm.injective (h0.trans (map_zero _).symm)
  intro F hF
  rw [← hcomp, AlgHom.comp_apply] at hF
  exact hw_indep F (emb.toRingHom.injective (hF.trans (map_zero _).symm))

/-- Index map of the 24 free coordinates of `𝒞` (`Fin 26 \ {10=y12, 24=y134}`) inside `Fin 24`. -/
def idxC (c : Fin 26) : Option (Fin 24) :=
  if h1 : c.1 < 10 then some ⟨c.1, by omega⟩
  else if c.1 = 10 then none
  else if h2 : c.1 < 24 then some ⟨c.1 - 1, by omega⟩
  else if c.1 = 24 then none
  else some 23

/-- Inverse embedding `Fin 24 → Fin 26` of the 24 free coordinates of `𝒞`. -/
def freeC (j : Fin 24) : Fin 26 :=
  if h1 : j.1 < 10 then ⟨j.1, by omega⟩
  else if h2 : j.1 < 23 then ⟨j.1 + 1, by omega⟩
  else 25

theorem idxC_freeC (j : Fin 24) : idxC (freeC j) = some j := by
  fin_cases j <;> decide

theorem freeC_injective : Function.Injective freeC := by decide

/-- Helper: `idxC` is `some` on all `c ∉ {10, 24}`, giving `c = freeC j`. -/
theorem idxC_spec : ∀ c : Fin 26,
    (c = 10 ∧ idxC c = none) ∨ (c = 24 ∧ idxC c = none) ∨
    (∃ j : Fin 24, idxC c = some j ∧ freeC j = c) := by decide

/-- Linear solve identity for `H = (R0 + X 1 * R1) / (S0 + X 1 * S1)` (`deg_{X 1} ≤ 1`). -/
theorem linear_solve_evalH {E : Type*} [Field E] [Algebra K E]
    (RH SH : MvPolynomial (Fin 4) K) (hdegR : RH.degreeOf 1 ≤ 1) (hdegS : SH.degreeOf 1 ≤ 1)
    (a w l t : E)
    (hd : aeval ![a, 0, w, l] (pderiv 1 RH) - t * aeval ![a, 0, w, l] (pderiv 1 SH) ≠ 0)
    (hwH : aeval ![a, 0, w, l] (pderiv 1 RH) * aeval ![a, 0, w, l] (killVarBT 1 SH) -
      aeval ![a, 0, w, l] (killVarBT 1 RH) * aeval ![a, 0, w, l] (pderiv 1 SH) ≠ 0) :
    let b := (t * aeval ![a, 0, w, l] (killVarBT 1 SH) - aeval ![a, 0, w, l] (killVarBT 1 RH)) /
      (aeval ![a, 0, w, l] (pderiv 1 RH) - t * aeval ![a, 0, w, l] (pderiv 1 SH))
    aeval ![a, b, w, l] SH ≠ 0 ∧ evalH RH SH a b w l = t := by
  intro b
  have hlinR := congrArg (aeval ![a, b, w, l]) (eq_killVarBT_add_X_mul_pderiv (v := (1 : Fin 4)) hdegR)
  have hlinS := congrArg (aeval ![a, b, w, l]) (eq_killVarBT_add_X_mul_pderiv (v := (1 : Fin 4)) hdegS)
  rw [map_add, map_mul, aeval_X, show (![a, b, w, l] : Fin 4 → E) 1 = b from rfl] at hlinR hlinS
  have hdrop (G : MvPolynomial (Fin 4) K) (h0 : G.degreeOf 1 = 0) :
      aeval ![a, b, w, l] G = aeval ![a, 0, w, l] G :=
    eval₂_eq_of_degreeOf_zero_bt (algebraMap K E) h0 fun i hi ↦ by
      fin_cases i <;> first | exact (hi rfl).elim | rfl
  rw [hdrop _ (degreeOf_killVarBT_self 1 RH),
    hdrop _ (degreeOf_pderiv_self_eq_zero_bt hdegR)] at hlinR
  rw [hdrop _ (degreeOf_killVarBT_self 1 SH),
    hdrop _ (degreeOf_pderiv_self_eq_zero_bt hdegS)] at hlinS
  have hSH_eq : aeval ![a, b, w, l] SH =
      (aeval ![a, 0, w, l] (pderiv 1 RH) * aeval ![a, 0, w, l] (killVarBT 1 SH) -
       aeval ![a, 0, w, l] (killVarBT 1 RH) * aeval ![a, 0, w, l] (pderiv 1 SH)) /
      (aeval ![a, 0, w, l] (pderiv 1 RH) - t * aeval ![a, 0, w, l] (pderiv 1 SH)) := by
    rw [hlinS]; dsimp only [b]; field_simp [hd]; ring
  have hSH_ne : aeval ![a, b, w, l] SH ≠ 0 := by rw [hSH_eq]; exact div_ne_zero hwH hd
  refine ⟨hSH_ne, ?_⟩
  rw [evalH, div_eq_iff hSH_ne, hlinR, hlinS]
  dsimp only [b]; field_simp [hd]; ring

/-- Nonzero polynomial on `H*` (`Fin 14`, omitting slot 11 = `l₀`) via specialization at `layered14 x`:
if `u : Fin 15 → E` has `u 11 = evalH RH SH (u 1) (u 2) (u 10) (u 12)` and its 14 slots `r ≠ 11` are
algebraically independent over `K`, then `A₁₅(u) ≠ 0`, `SF3(u 1, u 10, u 12) ≠ 0`, `SH(u 1, u 2, u 10, u 12) ≠ 0`,
and `(-B₁₅(u)) / A₁₅(u) = evalF3 RF3 SF3 (u 1) (u 10) (u 12)`! -/
theorem hstar_eval_of_rank14 [Infinite K] {n : ℕ}
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0)
    {RF3 SF3 : MvPolynomial (Fin 3) K} (hSF3_eval : eval ![x 1, x 2, x 3] SF3 ≠ 0)
    {RH SH : MvPolynomial (Fin 4) K}
    (hSH_eval : eval ![x 1, x 1, x 2, x 3] SH ≠ 0)
    (hRH_eval : eval ![x 1, x 1, x 2, x 3] RH / eval ![x 1, x 1, x 2, x 3] SH = x 3)
    (hcross4_14 : lamStarNum14 Q RF3 SF3 * rename surv4In14 SH =
      rename surv4In14 RH * lamStarDen14 Q RF3 SF3)
    (u : Fin 15 → FractionRing (MvPolynomial (Fin n) K))
    (hind : ∀ F : MvPolynomial (Fin 14) K, aeval (fun i : Fin 14 ↦ u ((11 : Fin 15).succAbove i)) F = 0 → F = 0)
    (hl0 : u 11 = evalH RH SH (u 1) (u 2) (u 10) (u 12)) :
    aeval u (n01A15 Q) ≠ 0 ∧
    (-aeval u (n01B15 Q)) / aeval u (n01A15 Q) = evalF3 RF3 SF3 (u 1) (u 10) (u 12) := by
  let u14 : Fin 14 → FractionRing (MvPolynomial (Fin n) K) := fun i ↦ u ((11 : Fin 15).succAbove i)
  have hSH_ne : SH ≠ 0 := fun h0 ↦ hSH_eval (by rw [h0, map_zero])
  have hSF3_ne : SF3 ≠ 0 := fun h0 ↦ hSF3_eval (by rw [h0, map_zero])
  have hSH_u : aeval ![u 1, u 2, u 10, u 12] SH ≠ 0 := by
    intro h0
    have hren : aeval ![u 1, u 2, u 10, u 12] SH = aeval u14 (rename surv4In14 SH) := by
      rw [aeval_rename]; exact congrArg (fun f ↦ aeval (R := K) f SH) (by funext i; fin_cases i <;> rfl)
    rw [hren] at h0
    exact hSH_ne (rename_injective surv4In14 (by decide) ((hind _ h0).trans (map_zero _).symm))
  have hSF3_u : aeval ![u 1, u 10, u 12] SF3 ≠ 0 := by
    intro h0
    have hren : aeval ![u 1, u 10, u 12] SF3 = aeval u14 (rename f3In14 SF3) := by
      rw [aeval_rename]; exact congrArg (fun f ↦ aeval (R := K) f SF3) (by funext i; fin_cases i <;> rfl)
    rw [hren] at h0
    exact hSF3_ne (rename_injective f3In14 (by decide) ((hind _ h0).trans (map_zero _).symm))
  -- Clear `SH` from `aeval u (n01A15 Q)` into a polynomial `A_clr : MvPolynomial (Fin 14) K`!
  let A_clr : MvPolynomial (Fin 14) K :=
    drop11 (n01A15 Q) * rename surv4In14 SH + drop11 (pderiv 11 (n01A15 Q)) * rename surv4In14 RH
  have hA_eq : aeval u14 A_clr = aeval ![u 1, u 2, u 10, u 12] SH * aeval u (n01A15 Q) := by
    have hlin := congrArg (aeval u) (eq_killVarBT_add_X_mul_pderiv (v := (11 : Fin 15))
      (n01A15_degreeOf_le_one hMA 11))
    rw [map_add, map_mul, aeval_X, hl0, evalH] at hlin
    have hdrop (G : MvPolynomial (Fin 15) K) (h0 : G.degreeOf 11 = 0) :
        aeval u14 (drop11 G) = aeval u G := by
      rw [drop11, ← AlgHom.comp_apply, comp_aeval]
      refine eval₂_eq_of_degreeOf_zero_bt (algebraMap K _) h0 fun r hr ↦ ?_
      fin_cases r <;> first | exact (hr rfl).elim | (simp [invSkip11, u14]; try (apply congrArg u; decide))
    have hdropA : aeval u14 (drop11 (n01A15 Q)) = aeval u (killVarBT 11 (n01A15 Q)) := by
      have h1 : drop11 (n01A15 Q) = drop11 (killVarBT 11 (n01A15 Q)) := by
        conv_lhs => rw [eq_killVarBT_add_X_mul_pderiv (v := (11 : Fin 15)) (n01A15_degreeOf_le_one hMA 11)]
        simp [drop11, invSkip11]
      rw [h1, hdrop _ (degreeOf_killVarBT_self 11 _)]
    have hdropPd : aeval u14 (drop11 (pderiv 11 (n01A15 Q))) = aeval u (pderiv 11 (n01A15 Q)) :=
      hdrop _ (degreeOf_pderiv_self_eq_zero_bt (n01A15_degreeOf_le_one hMA 11))
    have hren (P : MvPolynomial (Fin 4) K) : aeval u14 (rename surv4In14 P) = aeval ![u 1, u 2, u 10, u 12] P := by
      rw [aeval_rename]; exact congrArg (fun f ↦ aeval (R := K) f P) (by funext i; fin_cases i <;> rfl)
    simp only [A_clr, map_add, map_mul, hdropA, hdropPd, hren SH, hren RH]
    rw [hlin]; field_simp [hSH_u]
  have hA_clr_ne : A_clr ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval (layered14 x)) h0
    rw [map_zero] at hev
    let pt0 : Fin 15 → K := fun r ↦ baseInit26 x (low26Col 0 r)
    have hlin := congrArg (MvPolynomial.eval pt0)
      (eq_killVarBT_add_X_mul_pderiv (v := (11 : Fin 15)) (n01A15_degreeOf_le_one hMA 11))
    rw [map_add, map_mul, eval_X] at hlin
    have hpt11 : pt0 11 = x 3 := by simp [pt0, baseInit26_eq_wt]; rfl
    have hdrop (G : MvPolynomial (Fin 15) K) (h0 : G.degreeOf 11 = 0) :
        eval (layered14 x) (drop11 G) = eval pt0 G := by
      rw [drop11, eval_eq_aeval_b2, ← AlgHom.comp_apply, comp_aeval]
      refine eval₂_eq_of_degreeOf_zero_bt (algebraMap K K) h0 fun r hr ↦ ?_
      fin_cases r <;> first | exact (hr rfl).elim | (simp [invSkip11, layered14, pt0, baseInit26_eq_wt]; rfl)
    have hdropA : eval (layered14 x) (drop11 (n01A15 Q)) = eval pt0 (killVarBT 11 (n01A15 Q)) := by
      have h1 : drop11 (n01A15 Q) = drop11 (killVarBT 11 (n01A15 Q)) := by
        conv_lhs => rw [eq_killVarBT_add_X_mul_pderiv (v := (11 : Fin 15)) (n01A15_degreeOf_le_one hMA 11)]
        simp [drop11, invSkip11]
      rw [h1, hdrop _ (degreeOf_killVarBT_self 11 _)]
    have hdropPd : eval (layered14 x) (drop11 (pderiv 11 (n01A15 Q))) = eval pt0 (pderiv 11 (n01A15 Q)) :=
      hdrop _ (degreeOf_pderiv_self_eq_zero_bt (n01A15_degreeOf_le_one hMA 11))
    have hren (P : MvPolynomial (Fin 4) K) :
        eval (layered14 x) (rename surv4In14 P) = eval ![x 1, x 1, x 2, x 3] P := by
      rw [eval_rename]; exact congrArg (fun f ↦ eval f P) (by funext i; fin_cases i <;> rfl)
    simp only [A_clr, map_add, map_mul, hdropA, hdropPd, hren SH, hren RH] at hev
    have hRH_eq : eval ![x 1, x 1, x 2, x 3] RH = x 3 * eval ![x 1, x 1, x 2, x 3] SH :=
      (div_eq_iff hSH_eval).mp hRH_eval
    rw [hRH_eq] at hev
    have hA_pt0 : eval pt0 (n01A15 Q) = eval x (allDegA Q) := by
      rw [eval_eq_aeval_b2, ← initPull_lowerA4 hMA, ← eval_baseInit_eq_initPull, eval_baseInit_lowerA4 hMA]
    have hprod : eval ![x 1, x 1, x 2, x 3] SH * eval x (allDegA Q) = 0 := by
      rw [← hA_pt0, hlin, hpt11]; linear_combination hev
    exact mul_ne_zero hSH_eval hA hprod
  have hAu : aeval u (n01A15 Q) ≠ 0 := by
    intro h0; apply hA_clr_ne; apply hind; rw [hA_eq, h0, mul_zero]
  have hlin := hstar_linear_eq hMA hcross4_14 u hSH_u hSF3_u hl0
  exact ⟨hAu, by rw [div_eq_iff hAu]; linear_combination -hlin⟩

end ChartCHelpers

/-! ## Section 2: Unconditional Exclusion of Case (ii-b-2) (`F3_{s₀} ≠ 0`, Astra §5.5 Repair) -/

section CaseIIb2

private def low1CDef : Fin 15 → Fin 24 := ![0, 1, 3, 4, 5, 14, 13, 12, 9, 8, 7, 23, 20, 19, 18]

private theorem low1CDef_inj : Function.Injective low1CDef := by decide

private theorem idxC_low26Col_1 (r : Fin 15) : idxC (low26Col 1 r) = some (low1CDef r) := by
  fin_cases r <;> decide

private def low0CCol : Fin 15 → Fin 24 := ![0, 2, 3, 4, 5, 14, 13, 12, 11, 10, 0, 23, 0, 22, 21]

private theorem idxC_low26Col_0 (r : Fin 15) (h10 : r ≠ 10) (h12 : r ≠ 12) :
    idxC (low26Col 0 r) = some (low0CCol r) := by
  revert r h10 h12; decide

private def skip7Idx (r : Fin 15) : Fin 14 :=
  if h : r.1 < 7 then ⟨r.1, by omega⟩ else ⟨r.1 - 1, by omega⟩

private def skip7_11Idx (r : Fin 15) : Fin 13 :=
  if h1 : r.1 < 7 then ⟨r.1, by omega⟩
  else if h2 : r.1 < 11 then ⟨r.1 - 1, by omega⟩
  else ⟨r.1 - 2, by omega⟩

private def skip10Idx (i : Fin 14) : Fin 13 :=
  if h : i.1 < 10 then ⟨i.1, by omega⟩ else ⟨i.1 - 1, by omega⟩

private theorem low26Col4_inj : Function.Injective (low26Col 4) := by decide

/-- **Case (ii-b-2) (`F3_{s₀} ≠ 0`, Astra §5.5 complete repair):**
unconditionally excludes `F3_{s₀} ≠ 0` using the single 24-variable chart `𝒞` (`y12, y134`),
the exact `2×2` minor for `X^(0)` dominance, the `X^(4)` dichotomy (`H4` + `H4 ∩ H*`),
and strictly lower-triangular `14×14` Jacobians for `Ψ₂|𝒞` and `Ψ₃|𝒞` onto `H*`! -/
theorem false_of_caseIIb_Fs0_ne_zero [CharZero K] [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hI : Irreducible Q)
    (hFull : ∀ v : Vertex 4, Q.degreeOf v = 1) (_hΔ : allDegDisc Q = 0)
    {x : Fin 4 → K} (_hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0)
    {N D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : ∀ i, hatA Q i = G i * D) (hfacB : ∀ i, hatB Q i = -G i * N)
    {RF3 SF3 : MvPolynomial (Fin 3) K}
    (hSF3_eval : eval ![x 1, x 2, x 3] SF3 ≠ 0)
    (hFl3 : fracDeriv 2
      (algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) RF3 /
       algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) SF3) ≠ 0)
    (hFs0 : fracDeriv 0
      (algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) RF3 /
       algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) SF3) ≠ 0)
    {RH SH : MvPolynomial (Fin 4) K}
    (hSH_eval : eval ![x 1, x 1, x 2, x 3] SH ≠ 0)
    (hRH_eval : eval ![x 1, x 1, x 2, x 3] RH / eval ![x 1, x 1, x 2, x 3] SH = x 3)
    (hdegRH : RH.degreeOf 1 ≤ 1) (hdegSH : SH.degreeOf 1 ≤ 1)
    (hdiagH : rename (update (id : Fin 4 → Fin 4) 1 0) RH =
      X 3 * rename (update (id : Fin 4 → Fin 4) 1 0) SH)
    (hcross4_14 : lamStarNum14 Q RF3 SF3 * rename surv4In14 SH =
      rename surv4In14 RH * lamStarDen14 Q RF3 SF3)
    (hSF3_H4_ne : aeval ![Xfrac (K := K) (1 : Fin 4), Xfrac (K := K) (2 : Fin 4), hFrac RH SH] SF3 ≠ 0)
    (hH_id : evalF3 RF3 SF3 (Xfrac (K := K) (1 : Fin 4)) (Xfrac (K := K) (2 : Fin 4)) (hFrac RH SH) =
      evalF3 RF3 SF3 (Xfrac (K := K) (0 : Fin 4)) (Xfrac (K := K) (2 : Fin 4)) (Xfrac (K := K) (3 : Fin 4))) :
    False := by
  have hSF3_ne : SF3 ≠ 0 := fun h0 ↦ hSF3_eval (by rw [h0, map_zero])
  have hSH_ne : SH ≠ 0 := fun h0 ↦ hSH_eval (by rw [h0, map_zero])
  have htop4V : top4V ∈ Q.vars := by rw [mem_vars_iff_degreeOf_ne_zero, hFull top4V]; exact one_ne_zero
  -- ===========================================================================
  -- Step 1: Nonvanishing of `H_l`, `H_a`, `H_b` in `K(4)`!
  -- ===========================================================================
  have hren_rhs : evalF3 RF3 SF3 (Xfrac (K := K) (0 : Fin 4)) (Xfrac (K := K) (2 : Fin 4))
        (Xfrac (K := K) (3 : Fin 4)) =
      algebraMap (MvPolynomial (Fin 4) K) _ (rename ![0, 2, 3] RF3) /
        algebraMap (MvPolynomial (Fin 4) K) _ (rename ![0, 2, 3] SF3) := by
    rw [evalF3, algebraMap_rename_eq_aeval, algebraMap_rename_eq_aeval]
    have hfn : (fun i : Fin 3 ↦ Xfrac (K := K) ((![0, 2, 3] : Fin 3 → Fin 4) i)) =
        ![Xfrac (K := K) (0 : Fin 4), Xfrac (K := K) (2 : Fin 4), Xfrac (K := K) (3 : Fin 4)] := by
      funext i; fin_cases i <;> rfl
    rw [hfn]
  have hfdX4 (a b : Fin 4) : fracDeriv b (Xfrac (K := K) a) = if a = b then 1 else 0 := by
    rw [Xfrac, fracDeriv_algebraMap, pderiv_X]; by_cases h : a = b <;> simp [h]
  have hd3_eq : evalRatDeriv RF3 SF3 2
        ![Xfrac (K := K) (1 : Fin 4), Xfrac (K := K) (2 : Fin 4), hFrac RH SH] *
      fracDeriv (3 : Fin 4) (hFrac RH SH) ≠ 0 := by
    have hd3 := congrArg (fracDeriv (3 : Fin 4)) hH_id
    rw [evalF3, fracDeriv_div_aeval RF3 SF3 _ hSF3_H4_ne 3, Fin.sum_univ_three] at hd3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hfdX4, show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide,
      ↓reduceIte, mul_zero, zero_add] at hd3
    rw [hd3, hren_rhs]; intro hz
    exact hFl3 ((fracDeriv_rename_frac_eq_zero_iff (![0, 2, 3] : Fin 3 → Fin 4) (by decide) hSF3_ne 2).mp hz)
  have hF3l_H4_ne : evalRatDeriv RF3 SF3 2
      ![Xfrac (K := K) (1 : Fin 4), Xfrac (K := K) (2 : Fin 4), hFrac RH SH] ≠ 0 :=
    left_ne_zero_of_mul hd3_eq
  have hHl_ne : fracDeriv (3 : Fin 4) (hFrac RH SH) ≠ 0 := right_ne_zero_of_mul hd3_eq
  have hHa_ne : fracDeriv (0 : Fin 4) (hFrac RH SH) ≠ 0 := by
    have hd0 := congrArg (fracDeriv (0 : Fin 4)) hH_id
    rw [evalF3, fracDeriv_div_aeval RF3 SF3 _ hSF3_H4_ne 0, Fin.sum_univ_three] at hd0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hfdX4, show (1 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 0 by decide,
      ↓reduceIte, mul_zero, zero_add] at hd0
    intro h0; rw [h0, mul_zero, hren_rhs] at hd0
    exact hFs0 ((fracDeriv_rename_frac_eq_zero_iff (![0, 2, 3] : Fin 3 → Fin 4) (by decide) hSF3_ne 0).mp hd0.symm)
  have hHb_ne : fracDeriv (1 : Fin 4) (hFrac RH SH) ≠ 0 := by
    -- `(Xfrac 1, Xfrac 2, hFrac RH SH)` are algebraically independent in `K(4)` (`3×3` in `(1, 2, 3)`)!
    let w3 : Fin 3 → FractionRing (MvPolynomial (Fin 4) K) :=
      ![Xfrac (K := K) (1 : Fin 4), Xfrac (K := K) (2 : Fin 4), hFrac RH SH]
    let c3 : Fin 3 → Fin 4 := ![1, 2, 3]
    have hw3_ind : ∀ F : MvPolynomial (Fin 3) K, aeval w3 F = 0 → F = 0 := by
      let J3 : Matrix (Fin 3) (Fin 3) (FractionRing (MvPolynomial (Fin 4) K)) :=
        Matrix.of fun i j ↦ fracDeriv (c3 j) (w3 i)
      have htri : J3.BlockTriangular OrderDual.toDual := by
        intro i j hij; have hlt : i.1 < j.1 := hij
        fin_cases i <;> fin_cases j <;> first | (dsimp only at hlt; omega) | simp [J3, w3, c3, hfdX4]
      have hdet : J3.det ≠ 0 := by
        rw [Matrix.det_of_isLowerTriangular J3 htri, Fin.prod_univ_three]
        simp [J3, w3, c3, hfdX4, hHl_ne]
      exact algIndep_of_jacobian_det_ne_zero w3 c3 hdet
    have hF3s0_ne : evalRatDeriv RF3 SF3 0 w3 ≠ 0 :=
      evalRatDeriv_ne_zero_of_algIndep hSF3_ne w3 hw3_ind 0 hFs0
    have hd1 := congrArg (fracDeriv (1 : Fin 4)) hH_id
    rw [evalF3, fracDeriv_div_aeval RF3 SF3 _ hSF3_H4_ne 1, Fin.sum_univ_three] at hd1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, hfdX4, show (2 : Fin 4) ≠ 1 by decide, ↓reduceIte, mul_one, mul_zero, add_zero] at hd1
    have hrhs0 : fracDeriv (1 : Fin 4) (evalF3 RF3 SF3 (Xfrac (K := K) (0 : Fin 4))
        (Xfrac (K := K) (2 : Fin 4)) (Xfrac (K := K) (3 : Fin 4))) = 0 := by
      rw [hren_rhs]
      have hS_ne : rename (![0, 2, 3] : Fin 3 → Fin 4) SF3 ≠ 0 := fun h0 ↦
        hSF3_ne (rename_injective _ (by decide) (h0.trans (map_zero _).symm))
      exact fracDeriv_rename_frac_eq_zero_of_notMem _ hS_ne 1 fun t ↦ by fin_cases t <;> decide
    rw [hrhs0] at hd1
    intro h0; rw [h0, mul_zero, add_zero] at hd1; exact hF3s0_ne hd1
  -- Wronskian `W_H = R1 * S0 - R0 * S1` has `degreeOf 1 = 0` and equals `polyDerivNum RH SH 1 ≠ 0`!
  let R0 := killVarBT 1 RH
  let R1 := pderiv 1 RH
  let S0 := killVarBT 1 SH
  let S1 := pderiv 1 SH
  let WH := R1 * S0 - R0 * S1
  have hWH_eq : WH = polyDerivNum RH SH 1 := by
    rw [polyDerivNum]
    have hR := eq_killVarBT_add_X_mul_pderiv (v := (1 : Fin 4)) hdegRH
    have hS := eq_killVarBT_add_X_mul_pderiv (v := (1 : Fin 4)) hdegSH
    conv_rhs => rw [hR, hS]
    change R1 * S0 - R0 * S1 = pderiv 1 (R0 + X 1 * R1) * (S0 + X 1 * S1) -
      (R0 + X 1 * R1) * pderiv 1 (S0 + X 1 * S1)
    have hR0 : pderiv 1 R0 = 0 := pderiv_eq_zero_of_deg0 (degreeOf_killVarBT_self 1 RH)
    have hS0 : pderiv 1 S0 = 0 := pderiv_eq_zero_of_deg0 (degreeOf_killVarBT_self 1 SH)
    have hR1 : pderiv 1 R1 = 0 := pderiv_eq_zero_of_deg0 (degreeOf_pderiv_self_eq_zero_bt hdegRH)
    have hS1 : pderiv 1 S1 = 0 := pderiv_eq_zero_of_deg0 (degreeOf_pderiv_self_eq_zero_bt hdegSH)
    simp only [map_add, pderiv_mul, pderiv_X_self, hR0, hS0, hR1, hS1]; ring
  have hWH_ne : WH ≠ 0 := by
    intro h0; apply hHb_ne
    have hmSH : algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K)) SH ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hSH_ne)
    rw [hFrac, fracDeriv_div_field 1 _ _ hmSH, fracDeriv_algebraMap, fracDeriv_algebraMap, ← map_mul,
      ← map_mul, ← map_sub]
    change algebraMap _ _ (polyDerivNum RH SH 1) / _ = 0
    rw [← hWH_eq, h0, map_zero, zero_div]
  -- ===========================================================================
  -- Step 2: Build Chart `𝒞` on `Fin 24`: `X^(1)` free → `z₁` → `H₃` → `y12` → `y134`!
  -- ===========================================================================
  let low1C : Fin 15 → Fin 24 := low1CDef
  have hlow1C_inj : Function.Injective low1C := low1CDef_inj
  let xLow1 : Fin 15 → FractionRing (MvPolynomial (Fin 24) K) := fun r ↦ Xfrac (K := K) (low1C r)
  have hind_low1 : ∀ F : MvPolynomial (Fin 15) K, aeval xLow1 F = 0 → F = 0 := by
    intro F hF
    rw [show xLow1 = fun r ↦ Xfrac (K := K) (low1C r) from rfl, ← algebraMap_rename_eq_aeval] at hF
    exact rename_injective low1C hlow1C_inj
      (by rw [map_zero]; exact IsFractionRing.injective _ _ (hF.trans (map_zero _).symm))
  have hA1_ne : aeval xLow1 (n01A15 Q) ≠ 0 := fun h0 ↦ n01A15_ne_zero hMA htop4V (hind_low1 _ h0)
  have ht1 (r : Fin 15) : evalTauDeriv Q r xLow1 ≠ 0 :=
    evalRatDeriv_ne_zero_of_algIndep (n01A15_ne_zero hMA htop4V) xLow1 hind_low1 r
      (fracDeriv_n01Tau_ne_zero hMA hI hFull r)
  let z1 : FractionRing (MvPolynomial (Fin 24) K) := (-aeval xLow1 (n01B15 Q)) / aeval xLow1 (n01A15 Q)
  have hfd_z1 (v : Fin 24) :
      fracDeriv v z1 = ∑ r : Fin 15, evalTauDeriv Q r xLow1 * (if low1C r = v then 1 else 0) := by
    rw [fracDeriv_tau_aeval Q xLow1 hA1_ne v]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [xLow1, Xfrac, fracDeriv_algebraMap, pderiv_X]
    by_cases h : low1C r = v
    · subst h; simp
    · rw [Pi.single_eq_of_ne h, map_zero]; simp [h]
  have hfd_z1_single (r0 : Fin 15) (v : Fin 24) (hv : low1C r0 = v) :
      fracDeriv v z1 = evalTauDeriv Q r0 xLow1 := by
    rw [hfd_z1 v, Finset.sum_eq_single r0]
    · simp [hv]
    · intro r _ hr; simp [show low1C r ≠ v from fun h ↦ hr (hlow1C_inj (h.trans hv.symm))]
    · intro h; exact (h (Finset.mem_univ r0)).elim
  have hfd_z1_zero (v : Fin 24) (hv : ∀ r : Fin 15, low1C r ≠ v) : fracDeriv v z1 = 0 := by
    rw [hfd_z1 v]; exact Finset.sum_eq_zero fun r _ ↦ by simp [hv r]
  have hfdX24 (a v : Fin 24) : fracDeriv v (Xfrac (K := K) a) = if a = v then 1 else 0 := by
    rw [Xfrac, fracDeriv_algebraMap, pderiv_X]; by_cases h : a = v <;> simp [h]
  -- `uH3 = ![X 8, X 10, X 16, z1]` (`y03, y13, y013, z1`) is algebraically independent (`4×4` in `(8, 10, 16, 23)`)!
  let uH3 : Fin 4 → FractionRing (MvPolynomial (Fin 24) K) :=
    ![Xfrac (K := K) (8 : Fin 24), Xfrac (K := K) (10 : Fin 24), Xfrac (K := K) (16 : Fin 24), z1]
  have huH3_ind : ∀ F : MvPolynomial (Fin 4) K, aeval uH3 F = 0 → F = 0 := by
    let c4 : Fin 4 → Fin 24 := ![8, 10, 16, 23]
    let J4 : Matrix (Fin 4) (Fin 4) (FractionRing (MvPolynomial (Fin 24) K)) :=
      Matrix.of fun i j ↦ fracDeriv (c4 j) (uH3 i)
    have htri : J4.BlockTriangular OrderDual.toDual := by
      intro i j hij; have hlt : i.1 < j.1 := hij
      fin_cases i <;> fin_cases j <;> first | (dsimp only at hlt; omega) | simp [J4, uH3, c4, hfdX24]
    have hdet : J4.det ≠ 0 := by
      rw [Matrix.det_of_isLowerTriangular J4 htri, Fin.prod_univ_four]
      have h23 : fracDeriv (23 : Fin 24) z1 = evalTauDeriv Q 11 xLow1 := hfd_z1_single 11 23 (by decide)
      simp [J4, uH3, c4, hfdX24, h23, ht1 11]
    exact algIndep_of_jacobian_det_ne_zero uH3 c4 hdet
  have hSH3_ne : aeval uH3 SH ≠ 0 := fun h0 ↦ hSH_ne (huH3_ind SH h0)
  let H3 : FractionRing (MvPolynomial (Fin 24) K) := aeval uH3 RH / aeval uH3 SH
  have hh3_a : evalRatDeriv RH SH 0 uH3 ≠ 0 := evalRatDeriv_ne_zero_of_algIndep hSH_ne uH3 huH3_ind 0 hHa_ne
  have hh3_b : evalRatDeriv RH SH 1 uH3 ≠ 0 := evalRatDeriv_ne_zero_of_algIndep hSH_ne uH3 huH3_ind 1 hHb_ne
  have hh3_l : evalRatDeriv RH SH 3 uH3 ≠ 0 := evalRatDeriv_ne_zero_of_algIndep hSH_ne uH3 huH3_ind 3 hHl_ne
  have hfd_H3 (v : Fin 24) :
      fracDeriv v H3 =
        evalRatDeriv RH SH 0 uH3 * (if (8 : Fin 24) = v then 1 else 0) +
        evalRatDeriv RH SH 1 uH3 * (if (10 : Fin 24) = v then 1 else 0) +
        evalRatDeriv RH SH 2 uH3 * (if (16 : Fin 24) = v then 1 else 0) +
        evalRatDeriv RH SH 3 uH3 * fracDeriv v z1 := by
    rw [fracDeriv_div_aeval RH SH uH3 hSH3_ne v, Fin.sum_univ_four]
    simp only [uH3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, hfdX24]
  -- `u2_0 = ![X 7, 0, X 15, z1]`: `(X 7, X 15, z1)` are algebraically independent (`3×3` in `(7, 15, 23)`), so `WH ≠ 0`!
  let u2_0 : Fin 4 → FractionRing (MvPolynomial (Fin 24) K) :=
    ![Xfrac (K := K) (7 : Fin 24), 0, Xfrac (K := K) (15 : Fin 24), z1]
  have hWH2_ne : aeval u2_0 WH ≠ 0 := by
    let u3_2 : Fin 3 → FractionRing (MvPolynomial (Fin 24) K) :=
      ![Xfrac (K := K) (7 : Fin 24), Xfrac (K := K) (15 : Fin 24), z1]
    have hu3_2_ind : ∀ F : MvPolynomial (Fin 3) K, aeval u3_2 F = 0 → F = 0 := by
      let c3 : Fin 3 → Fin 24 := ![7, 15, 23]
      let J3 : Matrix (Fin 3) (Fin 3) (FractionRing (MvPolynomial (Fin 24) K)) :=
        Matrix.of fun i j ↦ fracDeriv (c3 j) (u3_2 i)
      have htri : J3.BlockTriangular OrderDual.toDual := by
        intro i j hij; have hlt : i.1 < j.1 := hij
        fin_cases i <;> fin_cases j <;> first | (dsimp only at hlt; omega) | simp [J3, u3_2, c3, hfdX24]
      have hdet : J3.det ≠ 0 := by
        rw [Matrix.det_of_isLowerTriangular J3 htri, Fin.prod_univ_three]
        have h23 : fracDeriv (23 : Fin 24) z1 = evalTauDeriv Q 11 xLow1 := hfd_z1_single 11 23 (by decide)
        simp [J3, u3_2, c3, hfdX24, h23, ht1 11]
      exact algIndep_of_jacobian_det_ne_zero u3_2 c3 hdet
    have hWH_deg1 : WH.degreeOf 1 = 0 := by
      have h0 : R1.degreeOf 1 = 0 := degreeOf_pderiv_self_eq_zero_bt hdegRH
      have h1 : S0.degreeOf 1 = 0 := degreeOf_killVarBT_self 1 SH
      have h2 : R0.degreeOf 1 = 0 := degreeOf_killVarBT_self 1 RH
      have h3 : S1.degreeOf 1 = 0 := degreeOf_pderiv_self_eq_zero_bt hdegSH
      exact Nat.le_zero.mp ((degreeOf_sub_le 1 _ _).trans (max_le
        ((degreeOf_mul_le 1 _ _).trans (by rw [h0, h1]))
        ((degreeOf_mul_le 1 _ _).trans (by rw [h2, h3]))))
    let f3 : Fin 4 → Option (Fin 3) := ![some 0, none, some 1, some 2]
    let WH3 : MvPolynomial (Fin 3) K := projectPoly ![0, 2, 3] f3 (fun _ ↦ 0) WH
    have hren : rename (![0, 2, 3] : Fin 3 → Fin 4) WH3 = WH := by
      have hspec : ∀ j : Fin 4, (j ∈ ({0, 2, 3} : Finset (Fin 4)) ∧ ∃ i : Fin 3, f3 j = some i ∧
          (![0, 2, 3] : Fin 3 → Fin 4) i = j) ∨ (j ∉ ({0, 2, 3} : Finset (Fin 4)) ∧ f3 j = none) := by decide
      rw [rename_projectPoly_eq_evalKeep {0, 2, 3} ![0, 2, 3] f3 hspec (fun _ ↦ 0) WH, evalKeep]
      conv_rhs => rw [← aeval_X_left_apply WH]
      exact eval₂_eq_of_degreeOf_zero_bt (algebraMap K (MvPolynomial (Fin 4) K)) hWH_deg1 fun j hj ↦ by
        fin_cases j <;> first | exact (hj rfl).elim | simp
    intro h0
    have hWH3_0 : aeval u3_2 WH3 = 0 := by
      rw [← h0, ← hren, aeval_rename]
      exact congrArg (fun f ↦ aeval (R := K) f WH3) (by funext i; fin_cases i <;> rfl)
    have hWH3_z := hu3_2_ind WH3 hWH3_0
    exact hWH_ne (by rw [← hren, hWH3_z, map_zero])
  -- Prove `D_inv = R1(u2_0) - H3 * S1(u2_0) ≠ 0` using `fracDeriv 10` (`y13`)!
  let D_inv : FractionRing (MvPolynomial (Fin 24) K) := aeval u2_0 R1 - H3 * aeval u2_0 S1
  have hD_inv_ne : D_inv ≠ 0 := by
    intro h0
    by_cases hS1 : aeval u2_0 S1 = 0
    · have hR1 : aeval u2_0 R1 = 0 := by linear_combination h0 + H3 * hS1
      apply hWH2_ne
      simp only [WH, map_sub, map_mul, hR1, hS1, zero_mul, mul_zero, sub_self]
    · have hH3_eq : H3 = aeval u2_0 R1 / aeval u2_0 S1 := by
        rw [eq_div_iff hS1]; linear_combination -h0
      have hd10 := congrArg (fracDeriv (10 : Fin 24)) hH3_eq
      have hz1_10 : fracDeriv (10 : Fin 24) z1 = 0 := hfd_z1_zero 10 (fun r ↦ by fin_cases r <;> decide)
      have hlhs : fracDeriv (10 : Fin 24) H3 = evalRatDeriv RH SH 1 uH3 := by
        rw [hfd_H3 10, hz1_10]; simp
      have hrhs : fracDeriv (10 : Fin 24) (aeval u2_0 R1 / aeval u2_0 S1) = 0 := by
        rw [fracDeriv_div_aeval R1 S1 u2_0 hS1 10, Fin.sum_univ_four]
        have h0_fd : fracDeriv (10 : Fin 24) (0 : FractionRing (MvPolynomial (Fin 24) K)) = 0 := by
          rw [← map_zero (algebraMap (MvPolynomial (Fin 24) K) _), fracDeriv_algebraMap, map_zero, map_zero]
        simp [u2_0, Xfrac, fracDeriv_algebraMap, pderiv_X, h0_fd, hz1_10]
      rw [hlhs, hrhs] at hd10
      exact hh3_b hd10
  -- Define `y12` and verify `SH(uH2) ≠ 0`, `evalH RH SH (X 7) y12 (X 15) z1 = H3`, and `uH2` algIndep!
  let y12 : FractionRing (MvPolynomial (Fin 24) K) :=
    (H3 * aeval u2_0 S0 - aeval u2_0 R0) / D_inv
  have hlin_y12 := linear_solve_evalH RH SH hdegRH hdegSH
    (Xfrac (K := K) (7 : Fin 24)) (Xfrac (K := K) (15 : Fin 24)) z1 H3 hD_inv_ne
    (by simpa only [WH, map_sub, map_mul] using hWH2_ne)
  let uH2 : Fin 4 → FractionRing (MvPolynomial (Fin 24) K) :=
    ![Xfrac (K := K) (7 : Fin 24), y12, Xfrac (K := K) (15 : Fin 24), z1]
  have hSH2_ne : aeval uH2 SH ≠ 0 := hlin_y12.1
  have hH2_eq_H3 : aeval uH2 RH / aeval uH2 SH = H3 := hlin_y12.2
  have hfd_H2_eq_H3 (v : Fin 24) :
      evalRatDeriv RH SH 0 uH2 * (if (7 : Fin 24) = v then 1 else 0) +
      evalRatDeriv RH SH 1 uH2 * fracDeriv v y12 +
      evalRatDeriv RH SH 2 uH2 * (if (15 : Fin 24) = v then 1 else 0) +
      evalRatDeriv RH SH 3 uH2 * fracDeriv v z1 = fracDeriv v H3 := by
    have h1 := congrArg (fracDeriv v) hH2_eq_H3
    rw [fracDeriv_div_aeval RH SH uH2 hSH2_ne v, Fin.sum_univ_four] at h1
    simp only [uH2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, hfdX24] at h1
    linear_combination h1
  have h10_y12 : evalRatDeriv RH SH 1 uH2 * fracDeriv (10 : Fin 24) y12 = evalRatDeriv RH SH 1 uH3 := by
    have h1 := hfd_H2_eq_H3 10
    have hz10 : fracDeriv (10 : Fin 24) z1 = 0 := hfd_z1_zero 10 (fun r ↦ by fin_cases r <;> decide)
    rw [hfd_H3 10, hz10] at h1
    simp only [show (7 : Fin 24) ≠ 10 by decide, show (15 : Fin 24) ≠ 10 by decide,
      show (8 : Fin 24) ≠ 10 by decide, show (16 : Fin 24) ≠ 10 by decide, ↓reduceIte,
      mul_zero, zero_add, add_zero] at h1
    simpa only [mul_one] using h1
  have hh2_b : evalRatDeriv RH SH 1 uH2 ≠ 0 := left_ne_zero_of_mul (h10_y12.symm ▸ hh3_b)
  have hfd10_y12 : fracDeriv (10 : Fin 24) y12 ≠ 0 := right_ne_zero_of_mul (h10_y12.symm ▸ hh3_b)
  have huH2_ind : ∀ F : MvPolynomial (Fin 4) K, aeval uH2 F = 0 → F = 0 := by
    let p4 : Fin 4 → Fin 4 := ![0, 2, 3, 1]
    let c4 : Fin 4 → Fin 24 := ![7, 15, 23, 10]
    let J4 : Matrix (Fin 4) (Fin 4) (FractionRing (MvPolynomial (Fin 24) K)) :=
      Matrix.of fun i j ↦ fracDeriv (c4 j) (uH2 (p4 i))
    have hz10 : fracDeriv (10 : Fin 24) z1 = 0 := hfd_z1_zero 10 (fun r ↦ by fin_cases r <;> decide)
    have htri : J4.BlockTriangular OrderDual.toDual := by
      intro i j hij; have hlt : i.1 < j.1 := hij
      fin_cases i <;> fin_cases j <;> first | (dsimp only at hlt; omega) | simp [J4, uH2, p4, c4, hfdX24, hz10]
    have hdet : J4.det ≠ 0 := by
      rw [Matrix.det_of_isLowerTriangular J4 htri, Fin.prod_univ_four]
      have h23 : fracDeriv (23 : Fin 24) z1 = evalTauDeriv Q 11 xLow1 := hfd_z1_single 11 23 (by decide)
      have h00 : J4 0 0 = 1 := by simp [J4, uH2, p4, c4, hfdX24]
      have h11 : J4 1 1 = 1 := by simp [J4, uH2, p4, c4, hfdX24]
      have h22 : J4 2 2 = evalTauDeriv Q 11 xLow1 := by simp [J4, uH2, p4, c4, h23]
      have h33 : J4 3 3 = fracDeriv (10 : Fin 24) y12 := by simp [J4, uH2, p4, c4]
      rw [h00, h11, h22, h33, one_mul, one_mul]
      exact mul_ne_zero (ht1 11) hfd10_y12
    intro F hF
    let e4 : Fin 4 ≃ Fin 4 := Equiv.ofBijective p4 ((Finite.injective_iff_bijective).mp (by decide))
    have hF' : aeval (uH2 ∘ p4) (rename e4.symm F) = 0 := by
      rw [aeval_rename]
      have hc : (uH2 ∘ p4) ∘ e4.symm = uH2 := funext fun i ↦ congrArg uH2 (e4.apply_symm_apply i)
      rw [hc]; exact hF
    have h0 := algIndep_of_jacobian_det_ne_zero (uH2 ∘ p4) c4 hdet _ hF'
    exact rename_injective e4.symm e4.symm.injective (h0.trans (map_zero _).symm)
  have hh2_a : evalRatDeriv RH SH 0 uH2 ≠ 0 := evalRatDeriv_ne_zero_of_algIndep hSH_ne uH2 huH2_ind 0 hHa_ne
  -- ===========================================================================
  -- Step 3: `X^(0)` dominance via `det_id_block2` on `(H3, y12)` wrt `(20=y034, 7=y02)` → define `y134`!
  -- ===========================================================================
  let u0Pre : Fin 15 → FractionRing (MvPolynomial (Fin 24) K) := fun r ↦
    if r = 10 then y12
    else if r = 12 then H3
    else Xfrac (K := K) (low0CCol r)
  have hu0Pre_ind : ∀ F : MvPolynomial (Fin 15) K, aeval u0Pre F = 0 → F = 0 := by
    let p0 : Fin 15 → Fin 15 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 13, 14, 12, 10]
    have hp0_inj : Function.Injective p0 := by decide
    let c0 : Fin 15 → Fin 24 := ![0, 2, 3, 4, 5, 14, 13, 12, 11, 10, 23, 22, 21, 20, 7]
    have hc0_inj : Function.Injective c0 := by decide
    let J0 : Matrix (Fin 15) (Fin 15) (FractionRing (MvPolynomial (Fin 24) K)) :=
      Matrix.of fun i j ↦ fracDeriv (c0 j) (u0Pre (p0 i))
    have hI13 : ∀ (i : Fin 13) (j : Fin 15), J0 ⟨i.1, by omega⟩ j = if j.1 = i.1 then 1 else 0 := by
      intro i j
      have hu : u0Pre (p0 ⟨i.1, by omega⟩) = Xfrac (K := K) (c0 ⟨i.1, by omega⟩) := by
        fin_cases i <;> simp [u0Pre, p0, c0, low0CCol]
      simp only [J0, Matrix.of_apply, hu, hfdX24]
      by_cases hij : j.1 = i.1
      · rw [show j = ⟨i.1, Nat.lt_trans i.isLt (by decide)⟩ from Fin.ext hij]; simp
      · have hne : c0 ⟨i.1, by omega⟩ ≠ c0 j := hc0_inj.ne (fun h ↦ hij (congrArg (Fin.val : Fin 15 → ℕ) h).symm)
        simp [hne, hij]
    have hdet : J0.det ≠ 0 := by
      rw [det_id_block2 J0 hI13]
      have h20_z1 : fracDeriv (20 : Fin 24) z1 = evalTauDeriv Q 12 xLow1 := hfd_z1_single 12 20 (by decide)
      have h7_z1 : fracDeriv (7 : Fin 24) z1 = evalTauDeriv Q 10 xLow1 := hfd_z1_single 10 7 (by decide)
      have h20_H3 : fracDeriv (20 : Fin 24) H3 = evalRatDeriv RH SH 3 uH3 * evalTauDeriv Q 12 xLow1 := by
        rw [hfd_H3 20, h20_z1]; simp
      have h7_H3 : fracDeriv (7 : Fin 24) H3 = evalRatDeriv RH SH 3 uH3 * evalTauDeriv Q 10 xLow1 := by
        rw [hfd_H3 7, h7_z1]; simp
      have h20_y12 : evalRatDeriv RH SH 1 uH2 * fracDeriv (20 : Fin 24) y12 =
          (evalRatDeriv RH SH 3 uH3 - evalRatDeriv RH SH 3 uH2) * evalTauDeriv Q 12 xLow1 := by
        have h1 := hfd_H2_eq_H3 20
        rw [h20_H3, h20_z1] at h1
        simp only [show (7 : Fin 24) ≠ 20 by decide, show (15 : Fin 24) ≠ 20 by decide, ↓reduceIte,
          mul_zero, zero_add, add_zero] at h1
        rw [sub_mul]; exact eq_sub_of_add_eq h1
      have h7_y12 : evalRatDeriv RH SH 1 uH2 * fracDeriv (7 : Fin 24) y12 =
          (evalRatDeriv RH SH 3 uH3 - evalRatDeriv RH SH 3 uH2) * evalTauDeriv Q 10 xLow1 -
          evalRatDeriv RH SH 0 uH2 := by
        have h1 := hfd_H2_eq_H3 7
        rw [h7_H3, h7_z1] at h1
        simp only [show (15 : Fin 24) ≠ 7 by decide, ↓reduceIte,
          mul_one, mul_zero, add_zero] at h1
        generalize evalRatDeriv RH SH 0 uH2 = a0 at h1 ⊢
        generalize evalRatDeriv RH SH 1 uH2 = a1 at h1 ⊢
        generalize evalRatDeriv RH SH 3 uH2 = a2 at h1 ⊢
        generalize evalRatDeriv RH SH 3 uH3 = a3 at h1 ⊢
        generalize evalTauDeriv Q 10 xLow1 = t10 at h1 ⊢
        generalize fracDeriv (7 : Fin 24) y12 = dy7 at h1 ⊢
        linear_combination h1
      have hJ13_13 : J0 13 13 = fracDeriv (20 : Fin 24) H3 := by simp [J0, c0, p0, u0Pre]
      have hJ13_14 : J0 13 14 = fracDeriv (7 : Fin 24) H3 := by simp [J0, c0, p0, u0Pre]
      have hJ14_13 : J0 14 13 = fracDeriv (20 : Fin 24) y12 := by simp [J0, c0, p0, u0Pre]
      have hJ14_14 : J0 14 14 = fracDeriv (7 : Fin 24) y12 := by simp [J0, c0, p0, u0Pre]
      change J0 13 13 * J0 14 14 - J0 13 14 * J0 14 13 ≠ 0
      rw [hJ13_13, hJ13_14, hJ14_13, hJ14_14]
      intro h0
      have hm : evalRatDeriv RH SH 1 uH2 *
          (fracDeriv (20 : Fin 24) H3 * fracDeriv (7 : Fin 24) y12 -
           fracDeriv (7 : Fin 24) H3 * fracDeriv (20 : Fin 24) y12) = 0 := by rw [h0, mul_zero]
      have hcalc : -(evalRatDeriv RH SH 3 uH3 * evalRatDeriv RH SH 0 uH2 * evalTauDeriv Q 12 xLow1) = 0 := by
        generalize fracDeriv (20 : Fin 24) H3 = dH20 at hm h20_H3 h20_y12 h7_y12
        generalize fracDeriv (7 : Fin 24) H3 = dH7 at hm h7_H3 h20_y12 h7_y12
        generalize fracDeriv (20 : Fin 24) y12 = dy20 at hm h20_y12
        generalize fracDeriv (7 : Fin 24) y12 = dy7 at hm h7_y12
        generalize evalRatDeriv RH SH 3 uH3 = h3l at hm h20_H3 h7_H3 h20_y12 h7_y12 ⊢
        generalize evalRatDeriv RH SH 3 uH2 = h2l at h20_y12 h7_y12
        generalize evalRatDeriv RH SH 0 uH2 = h2a at h7_y12 ⊢
        generalize evalRatDeriv RH SH 1 uH2 = h2b at hm h20_y12 h7_y12
        generalize evalTauDeriv Q 12 xLow1 = t12 at h20_H3 h20_y12 ⊢
        generalize evalTauDeriv Q 10 xLow1 = t10 at h7_H3 h7_y12
        linear_combination hm - dH20 * h7_y12 + dH7 * h20_y12 -
          ((h3l - h2l) * t10 - h2a) * h20_H3 + ((h3l - h2l) * t12) * h7_H3
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hh3_l hh2_a) (ht1 12)) hcalc
    intro F hF
    let e15 : Fin 15 ≃ Fin 15 := Equiv.ofBijective p0 ((Finite.injective_iff_bijective).mp hp0_inj)
    have hF' : aeval (u0Pre ∘ p0) (rename e15.symm F) = 0 := by
      rw [aeval_rename]
      have hc : (u0Pre ∘ p0) ∘ e15.symm = u0Pre := funext fun r ↦ congrArg u0Pre (e15.apply_symm_apply r)
      rw [hc]; exact hF
    have h0 := algIndep_of_jacobian_det_ne_zero (u0Pre ∘ p0) c0 hdet _ hF'
    exact rename_injective e15.symm e15.symm.injective (h0.trans (map_zero _).symm)
  have hden0_ne : aeval u0Pre (revRootDen Q 12) ≠ 0 :=
    fun h0 ↦ revRootDen_ne_zero hMA hFull 12 (hu0Pre_ind _ h0)
  let y134 : FractionRing (MvPolynomial (Fin 24) K) :=
    aeval u0Pre (revRootNum Q 12) / aeval u0Pre (revRootDen Q 12)
  -- Define `yC : Fin 26 → K(24)`!
  let yC : Fin 26 → FractionRing (MvPolynomial (Fin 24) K) := fun c ↦
    match idxC c with
    | some j => Xfrac (K := K) j
    | none => if c = 10 then y12 else y134
  let xLow (m : Fin 5) : Fin 15 → FractionRing (MvPolynomial (Fin 24) K) := fun r ↦ yC (low26Col m r)
  have hxLow1_eq : xLow 1 = xLow1 := by
    funext r; simp only [xLow, xLow1, yC, low1C, idxC_low26Col_1]
  have hxLow0_eq : xLow 0 = update u0Pre 12 y134 := by
    funext r
    by_cases hr12 : r = 12
    · subst hr12; simp [xLow, yC, show low26Col 0 12 = 24 by decide, show idxC 24 = none by decide]
    · by_cases hr10 : r = 10
      · subst hr10; simp [xLow, yC, u0Pre, show low26Col 0 10 = 10 by decide, show idxC 10 = none by decide]
      · simp only [Function.update_of_ne hr12, u0Pre, hr10, hr12, ↓reduceIte, xLow, yC,
          idxC_low26Col_0 r hr10 hr12]
  have hind_low0 : ∀ F : MvPolynomial (Fin 15) K, aeval (xLow 0) F = 0 → F = 0 := by
    rw [hxLow0_eq]; exact algIndep_revRoot_of_algIndep hMA hI hFull 12 u0Pre hu0Pre_ind
  have hA0_ne : aeval (xLow 0) (n01A15 Q) ≠ 0 := fun h0 ↦ n01A15_ne_zero hMA htop4V (hind_low0 _ h0)
  have ht0 (r : Fin 15) : evalTauDeriv Q r (xLow 0) ≠ 0 :=
    evalRatDeriv_ne_zero_of_algIndep (n01A15_ne_zero hMA htop4V) (xLow 0) hind_low0 r
      (fracDeriv_n01Tau_ne_zero hMA hI hFull r)
  have hlin0 : aeval (xLow 0) (n01A15 Q) * H3 + aeval (xLow 0) (n01B15 Q) = 0 := by
    have hupd : update u0Pre 12 H3 = u0Pre := by
      funext r; by_cases hr : r = 12
      · subst hr; simp [u0Pre]
      · simp [Function.update_of_ne hr]
    have hl := revRoot_linear_eq hMA 12 u0Pre H3 (by rwa [hupd])
    dsimp only at hl
    rw [hupd] at hl
    rw [hxLow0_eq]; exact hl
  have hz0_eq_H3 : (-aeval (xLow 0) (n01B15 Q)) / aeval (xLow 0) (n01A15 Q) = H3 := by
    rw [div_eq_iff hA0_ne]; linear_combination -hlin0
  -- Helper: `fracDeriv v y12 = 0` when `v ∉ {7, 8, 10, 15, 16}` and `fracDeriv v z1 = 0`!
  have hfd_y12_zero (v : Fin 24) (hv : v ≠ 7 ∧ v ≠ 8 ∧ v ≠ 10 ∧ v ≠ 15 ∧ v ≠ 16)
      (hz : fracDeriv v z1 = 0) : fracDeriv v y12 = 0 := by
    have h1 := hfd_H2_eq_H3 v
    rw [hfd_H3 v, hz] at h1
    simp only [hv.1.symm, hv.2.1.symm, hv.2.2.1.symm, hv.2.2.2.1.symm, hv.2.2.2.2.symm,
      ↓reduceIte, mul_zero, zero_add, add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hh2_b
  -- Compute `fracDeriv 22 y134 = -t_{0, l2} / t_{0, l1} ≠ 0` (`22` = `23=y124` in `Fin 26`, `l₂` of `X^(0)`)!
  have hfd22_z1 : fracDeriv (22 : Fin 24) z1 = 0 := hfd_z1_zero 22 (fun r ↦ by fin_cases r <;> decide)
  have hfd22_H3 : fracDeriv (22 : Fin 24) H3 = 0 := by rw [hfd_H3 22, hfd22_z1]; simp
  have hfd22_y12 : fracDeriv (22 : Fin 24) y12 = 0 := hfd_y12_zero 22 (by decide) hfd22_z1
  have hfd22_y134 : fracDeriv (22 : Fin 24) y134 ≠ 0 := by
    have hsum := evalTauDeriv_mul_fracDeriv_of_linear Q (xLow 0) H3 hA0_ne hlin0 22
    rw [hfd22_H3, ← Finset.add_sum_erase _ _ (Finset.mem_univ (12 : Fin 15)),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ (13 : Fin 15)⟩)] at hsum
    have h12 : xLow 0 12 = y134 := by simp [hxLow0_eq]
    have h13 : fracDeriv (22 : Fin 24) (xLow 0 13) = 1 := by
      have hx13 : xLow 0 13 = Xfrac (K := K) (22 : Fin 24) := by
        simp [xLow, yC, show low26Col 0 13 = 23 by decide, show idxC 23 = some 22 by decide]
      rw [hx13, Xfrac, fracDeriv_algebraMap, pderiv_X]; simp
    have hrest : ∑ r ∈ (Finset.univ.erase (12 : Fin 15)).erase (13 : Fin 15),
        evalTauDeriv Q r (xLow 0) * fracDeriv (22 : Fin 24) (xLow 0 r) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr13 : r ≠ 13 := (Finset.mem_erase.mp hr).1
      have hr12 : r ≠ 12 := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
      by_cases hr10 : r = 10
      · subst hr10; simp [hxLow0_eq, u0Pre, hfd22_y12]
      · have hfr : fracDeriv (22 : Fin 24) (xLow 0 r) = 0 := by
          have hopt : ∃ j : Fin 24, idxC (low26Col 0 r) = some j ∧ j ≠ 22 := by
            fin_cases r <;> first | exact (hr10 rfl).elim | exact (hr12 rfl).elim | exact (hr13 rfl).elim | decide
          obtain ⟨j, hj, hne⟩ := hopt
          simp only [xLow, yC, hj, Xfrac, fracDeriv_algebraMap, pderiv_X, Pi.single_eq_of_ne hne, map_zero]
        rw [hfr, mul_zero]
    rw [h12, h13, mul_one, hrest, add_zero] at hsum
    intro h0; rw [h0, mul_zero, zero_add] at hsum; exact ht0 13 hsum
  -- ===========================================================================
  -- Step 4: Dominance of `X^(2)` (via `22=y124`) and `X^(3)` (via `10=y13`)!
  -- ===========================================================================
  have hind_low2 : ∀ F : MvPolynomial (Fin 15) K, aeval (xLow 2) F = 0 → F = 0 := by
    let p2 : Fin 15 → Fin 15 := ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 11]
    have hp2_inj : Function.Injective p2 := by decide
    let c2 : Fin 15 → Fin 24 := ![0, 1, 2, 4, 5, 14, 11, 10, 9, 8, 6, 20, 17, 16, 22]
    have hc2_inj : Function.Injective c2 := by decide
    let J2 : Matrix (Fin 15) (Fin 15) (FractionRing (MvPolynomial (Fin 24) K)) :=
      Matrix.of fun i j ↦ fracDeriv (c2 j) (xLow 2 (p2 i))
    have htri : J2.BlockTriangular OrderDual.toDual := by
      intro i j hij
      have hlt : i < j := hij
      have hi14 : i.1 < 14 := by have := j.isLt; omega
      have hxi : xLow 2 (p2 i) = Xfrac (K := K) (c2 i) := by
        fin_cases i <;> first | (dsimp only at hi14; omega) | rfl
      simp only [J2, Matrix.of_apply, hxi, Xfrac, fracDeriv_algebraMap, pderiv_X]
      rw [Pi.single_eq_of_ne (hc2_inj.ne (ne_of_lt hlt)), map_zero]
    have hdet : J2.det ≠ 0 := by
      rw [Matrix.det_of_isLowerTriangular J2 htri]
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
      by_cases hi14 : i.1 < 14
      · have hxi : xLow 2 (p2 i) = Xfrac (K := K) (c2 i) := by
          fin_cases i <;> first | (dsimp only at hi14; omega) | rfl
        simp [J2, hxi, Xfrac, fracDeriv_algebraMap, pderiv_X]
      · have hi : i = 14 := by ext; omega
        subst hi
        have h11 : xLow 2 (p2 14) = y134 := by
          simp [xLow, p2, yC, show low26Col 2 11 = 24 by decide, show idxC 24 = none by decide]
        simpa [J2, c2, h11] using hfd22_y134
    intro F hF
    let e15 : Fin 15 ≃ Fin 15 := Equiv.ofBijective p2 ((Finite.injective_iff_bijective).mp hp2_inj)
    have hF' : aeval (xLow 2 ∘ p2) (rename e15.symm F) = 0 := by
      rw [aeval_rename]
      have hc : (xLow 2 ∘ p2) ∘ e15.symm = xLow 2 := funext fun r ↦ congrArg (xLow 2) (e15.apply_symm_apply r)
      rw [hc]; exact hF
    have h0 := algIndep_of_jacobian_det_ne_zero (xLow 2 ∘ p2) c2 hdet _ hF'
    exact rename_injective e15.symm e15.symm.injective (h0.trans (map_zero _).symm)
  have hA2_ne : aeval (xLow 2) (n01A15 Q) ≠ 0 := fun h0 ↦ n01A15_ne_zero hMA htop4V (hind_low2 _ h0)
  have ht2 (r : Fin 15) : evalTauDeriv Q r (xLow 2) ≠ 0 :=
    evalRatDeriv_ne_zero_of_algIndep (n01A15_ne_zero hMA htop4V) (xLow 2) hind_low2 r
      (fracDeriv_n01Tau_ne_zero hMA hI hFull r)
  have hind_low3 : ∀ F : MvPolynomial (Fin 15) K, aeval (xLow 3) F = 0 → F = 0 := by
    let p3 : Fin 15 → Fin 15 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 7]
    have hp3_inj : Function.Injective p3 := by decide
    let c3 : Fin 15 → Fin 24 := ![0, 1, 2, 3, 5, 13, 11, 9, 7, 6, 22, 19, 17, 15, 10]
    have hc3_inj : Function.Injective c3 := by decide
    let J3 : Matrix (Fin 15) (Fin 15) (FractionRing (MvPolynomial (Fin 24) K)) :=
      Matrix.of fun i j ↦ fracDeriv (c3 j) (xLow 3 (p3 i))
    have htri : J3.BlockTriangular OrderDual.toDual := by
      intro i j hij
      have hlt : i < j := hij
      have hi14 : i.1 < 14 := by have := j.isLt; omega
      have hxi : xLow 3 (p3 i) = Xfrac (K := K) (c3 i) := by
        fin_cases i <;> first | (dsimp only at hi14; omega) | rfl
      simp only [J3, Matrix.of_apply, hxi, Xfrac, fracDeriv_algebraMap, pderiv_X]
      rw [Pi.single_eq_of_ne (hc3_inj.ne (ne_of_lt hlt)), map_zero]
    have hdet : J3.det ≠ 0 := by
      rw [Matrix.det_of_isLowerTriangular J3 htri]
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
      by_cases hi14 : i.1 < 14
      · have hxi : xLow 3 (p3 i) = Xfrac (K := K) (c3 i) := by
          fin_cases i <;> first | (dsimp only at hi14; omega) | rfl
        simp [J3, hxi, Xfrac, fracDeriv_algebraMap, pderiv_X]
      · have hi : i = 14 := by ext; omega
        subst hi
        have h7 : xLow 3 (p3 14) = y12 := by
          simp [xLow, p3, yC, show low26Col 3 7 = 10 by decide, show idxC 10 = none by decide]
        simpa [J3, c3, h7] using hfd10_y12
    intro F hF
    let e15 : Fin 15 ≃ Fin 15 := Equiv.ofBijective p3 ((Finite.injective_iff_bijective).mp hp3_inj)
    have hF' : aeval (xLow 3 ∘ p3) (rename e15.symm F) = 0 := by
      rw [aeval_rename]
      have hc : (xLow 3 ∘ p3) ∘ e15.symm = xLow 3 := funext fun r ↦ congrArg (xLow 3) (e15.apply_symm_apply r)
      rw [hc]; exact hF
    have h0 := algIndep_of_jacobian_det_ne_zero (xLow 3 ∘ p3) c3 hdet _ hF'
    exact rename_injective e15.symm e15.symm.injective (h0.trans (map_zero _).symm)
  have hA3_ne : aeval (xLow 3) (n01A15 Q) ≠ 0 := fun h0 ↦ n01A15_ne_zero hMA htop4V (hind_low3 _ h0)
  have ht3 (r : Fin 15) : evalTauDeriv Q r (xLow 3) ≠ 0 :=
    evalRatDeriv_ne_zero_of_algIndep (n01A15_ne_zero hMA htop4V) (xLow 3) hind_low3 r
      (fracDeriv_n01Tau_ne_zero hMA hI hFull r)
  -- ===========================================================================
  -- Step 5: `X^(4)` dichotomy → `A₁₅(xLow 4) ≠ 0` and an exact pivot `v ∈ {6=y01, 2=y1, 1=y0}`!
  -- Specifically, prove:
  --   `A₁₅(xLow 4) ≠ 0` AND
  --   `((evalTauDeriv Q 10 (xLow 4) ≠ 0) ∨ (evalTauDeriv Q 2 (xLow 4) ≠ 0) ∨
  --     (evalTauDeriv Q 1 (xLow 4) ≠ 0 ∧ ∀ v : Fin 24, v ∉ ({7, 8, 10, 15, 16} : Finset (Fin 24)) → fracDeriv v y12 = 0))`!
  -- ===========================================================================
  have hX4_dichot : aeval (xLow 4) (n01A15 Q) ≠ 0 ∧
      (evalTauDeriv Q 10 (xLow 4) ≠ 0 ∨
       evalTauDeriv Q 2 (xLow 4) ≠ 0 ∨
       (evalTauDeriv Q 1 (xLow 4) ≠ 0 ∧
        ∀ v : Fin 24, v ∉ ({7, 8, 10, 15, 16} : Finset (Fin 24)) → fracDeriv v y12 = 0)) := by
    by_cases h20 : fracDeriv (20 : Fin 24) y12 ≠ 0
    · -- Branch 1 (`X^(4)` is dominant!): 14 free coords + col 20 (`y034`) moving `y12`!
      have hind_low4 : ∀ F : MvPolynomial (Fin 15) K, aeval (xLow 4) F = 0 → F = 0 := by
        let p4 : Fin 15 → Fin 15 := ![0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11, 12, 13, 14, 7]
        have hp4_inj : Function.Injective p4 := by decide
        let c4 : Fin 15 → Fin 24 := ![0, 1, 2, 3, 4, 12, 10, 8, 7, 6, 21, 18, 16, 15, 20]
        have hc4_inj : Function.Injective c4 := by decide
        let J4 : Matrix (Fin 15) (Fin 15) (FractionRing (MvPolynomial (Fin 24) K)) :=
          Matrix.of fun i j ↦ fracDeriv (c4 j) (xLow 4 (p4 i))
        have htri : J4.BlockTriangular OrderDual.toDual := by
          intro i j hij
          have hlt : i < j := hij
          have hi14 : i.1 < 14 := by have := j.isLt; omega
          have hxi : xLow 4 (p4 i) = Xfrac (K := K) (c4 i) := by
            fin_cases i <;> first | (dsimp only at hi14; omega) | rfl
          simp only [J4, Matrix.of_apply, hxi, Xfrac, fracDeriv_algebraMap, pderiv_X]
          rw [Pi.single_eq_of_ne (hc4_inj.ne (ne_of_lt hlt)), map_zero]
        have hdet : J4.det ≠ 0 := by
          rw [Matrix.det_of_isLowerTriangular J4 htri]
          refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
          by_cases hi14 : i.1 < 14
          · have hxi : xLow 4 (p4 i) = Xfrac (K := K) (c4 i) := by
              fin_cases i <;> first | (dsimp only at hi14; omega) | rfl
            simp [J4, hxi, Xfrac, fracDeriv_algebraMap, pderiv_X]
          · have hi : i = 14 := by ext; omega
            subst hi
            have h7 : xLow 4 (p4 14) = y12 := by
              simp [xLow, p4, yC, show low26Col 4 7 = 10 by decide, show idxC 10 = none by decide]
            simpa [J4, c4, h7] using h20
        intro F hF
        let e15 : Fin 15 ≃ Fin 15 := Equiv.ofBijective p4 ((Finite.injective_iff_bijective).mp hp4_inj)
        have hF' : aeval (xLow 4 ∘ p4) (rename e15.symm F) = 0 := by
          rw [aeval_rename]
          have hc : (xLow 4 ∘ p4) ∘ e15.symm = xLow 4 := funext fun r ↦ congrArg (xLow 4) (e15.apply_symm_apply r)
          rw [hc]; exact hF
        have h0 := algIndep_of_jacobian_det_ne_zero (xLow 4 ∘ p4) c4 hdet _ hF'
        exact rename_injective e15.symm e15.symm.injective (h0.trans (map_zero _).symm)
      have hA4_ne : aeval (xLow 4) (n01A15 Q) ≠ 0 := fun h0 ↦ n01A15_ne_zero hMA htop4V (hind_low4 _ h0)
      have ht4_10 : evalTauDeriv Q 10 (xLow 4) ≠ 0 :=
        evalRatDeriv_ne_zero_of_algIndep (n01A15_ne_zero hMA htop4V) (xLow 4) hind_low4 10
          (fracDeriv_n01Tau_ne_zero hMA hI hFull 10)
      exact ⟨hA4_ne, Or.inl ht4_10⟩
    · -- Branch 2 (`fracDeriv 20 y12 = 0` ⇒ `y12 = P(y02, y03, y13, y012, y013)` on hypersurface `H4`!)
      push Not at h20
      have hh2l_eq_h3l : evalRatDeriv RH SH 3 uH2 = evalRatDeriv RH SH 3 uH3 := by
        have h1 := hfd_H2_eq_H3 20
        have h20_z1 : fracDeriv (20 : Fin 24) z1 = evalTauDeriv Q 12 xLow1 := hfd_z1_single 12 20 (by decide)
        rw [h20, hfd_H3 20, h20_z1] at h1
        simp only [show (7 : Fin 24) ≠ 20 by decide, show (15 : Fin 24) ≠ 20 by decide,
          show (8 : Fin 24) ≠ 20 by decide, show (10 : Fin 24) ≠ 20 by decide,
          show (16 : Fin 24) ≠ 20 by decide, ↓reduceIte, mul_zero, zero_add, add_zero] at h1
        exact mul_right_cancel₀ (ht1 12) h1
      have hy12_only5 : ∀ v : Fin 24, v ∉ ({7, 8, 10, 15, 16} : Finset (Fin 24)) → fracDeriv v y12 = 0 := by
        intro v hv
        have h1 := hfd_H2_eq_H3 v
        rw [hfd_H3 v, hh2l_eq_h3l] at h1
        have hv7 : (7 : Fin 24) ≠ v := fun h ↦ hv (by subst h; decide)
        have hv8 : (8 : Fin 24) ≠ v := fun h ↦ hv (by subst h; decide)
        have hv10 : (10 : Fin 24) ≠ v := fun h ↦ hv (by subst h; decide)
        have hv15 : (15 : Fin 24) ≠ v := fun h ↦ hv (by subst h; decide)
        have hv16 : (16 : Fin 24) ≠ v := fun h ↦ hv (by subst h; decide)
        simp only [hv7, hv8, hv10, hv15, hv16, ↓reduceIte, mul_zero, zero_add, add_zero] at h1
        have hmul0 : evalRatDeriv RH SH 1 uH2 * fracDeriv v y12 = 0 :=
          add_right_cancel (by simpa only [zero_add] using h1)
        exact (mul_eq_zero.mp hmul0).resolve_left hh2_b
      -- Build the 5-variable rational function `P = RP / SP` (`0=a2, 1=a3, 2=b3, 3=w2, 4=w3`) from the
      -- 6-variable cleared linear solve `P6_num / P6_den` (`5 = l`), which has `fracDeriv 5 = 0`!
      let emb6To24_args : Fin 6 → FractionRing (MvPolynomial (Fin 24) K) :=
        ![Xfrac (K := K) (7 : Fin 24), Xfrac (K := K) (8 : Fin 24), Xfrac (K := K) (10 : Fin 24),
          Xfrac (K := K) (15 : Fin 24), Xfrac (K := K) (16 : Fin 24), z1]
      have hemb6_ind : ∀ F : MvPolynomial (Fin 6) K, aeval emb6To24_args F = 0 → F = 0 := by
        let c6 : Fin 6 → Fin 24 := ![7, 8, 10, 15, 16, 23]
        let J6 : Matrix (Fin 6) (Fin 6) (FractionRing (MvPolynomial (Fin 24) K)) :=
          Matrix.of fun i j ↦ fracDeriv (c6 j) (emb6To24_args i)
        have htri : J6.BlockTriangular OrderDual.toDual := by
          intro i j hij; have hlt : i.1 < j.1 := hij
          fin_cases i <;> fin_cases j <;> first | (dsimp only at hlt; omega) | simp [J6, emb6To24_args, c6, hfdX24]
        have hdet : J6.det ≠ 0 := by
          rw [Matrix.det_of_isLowerTriangular J6 htri]
          have h23 : fracDeriv (23 : Fin 24) z1 = evalTauDeriv Q 11 xLow1 := hfd_z1_single 11 23 (by decide)
          refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
          fin_cases i <;> simp [J6, emb6To24_args, c6, hfdX24, h23, ht1 11]
        exact algIndep_of_jacobian_det_ne_zero emb6To24_args c6 hdet
      -- Cleared 6-variable numerator & denominator of `y12`:
      -- `P6_num = RH(1,2,4,5) * S0(0,0,3,5) - SH(1,2,4,5) * R0(0,0,3,5)`
      -- `P6_den = SH(1,2,4,5) * R1(0,0,3,5) - RH(1,2,4,5) * S1(0,0,3,5)`
      -- (using `rename ![0, 0, 3, 5]` on `R0, R1, S0, S1`, which have `degreeOf 1 = 0`!)
      let f3_6 : Fin 4 → Fin 6 := ![1, 2, 4, 5]
      let f2_6 : Fin 4 → Fin 6 := ![0, 0, 3, 5]
      let P6_num : MvPolynomial (Fin 6) K :=
        rename f3_6 RH * rename f2_6 S0 - rename f3_6 SH * rename f2_6 R0
      let P6_den : MvPolynomial (Fin 6) K :=
        rename f3_6 SH * rename f2_6 R1 - rename f3_6 RH * rename f2_6 S1
      have hP6_eval_y12 : aeval emb6To24_args P6_den ≠ 0 ∧
          y12 = aeval emb6To24_args P6_num / aeval emb6To24_args P6_den := by
        have hren3 (G : MvPolynomial (Fin 4) K) : aeval emb6To24_args (rename f3_6 G) = aeval uH3 G := by
          rw [aeval_rename]
          exact congrArg (fun f ↦ aeval (R := K) f G) (by funext i; fin_cases i <;> rfl)
        have hren2 (G : MvPolynomial (Fin 4) K) (h0 : G.degreeOf 1 = 0) :
            aeval emb6To24_args (rename f2_6 G) = aeval u2_0 G := by
          rw [aeval_rename]
          exact eval₂_eq_of_degreeOf_zero_bt (algebraMap K _) h0 fun i hi ↦ by
            fin_cases i <;> first | exact (hi rfl).elim | rfl
        have hD_eq : aeval emb6To24_args P6_den = aeval uH3 SH * D_inv := by
          simp only [P6_den, map_sub, map_mul, hren3 SH, hren3 RH,
            hren2 R1 (degreeOf_pderiv_self_eq_zero_bt hdegRH),
            hren2 S1 (degreeOf_pderiv_self_eq_zero_bt hdegSH), D_inv, H3]
          field_simp [hSH3_ne]
        have hN_eq : aeval emb6To24_args P6_num = aeval uH3 SH * (H3 * aeval u2_0 S0 - aeval u2_0 R0) := by
          simp only [P6_num, map_sub, map_mul, hren3 SH, hren3 RH,
            hren2 S0 (degreeOf_killVarBT_self 1 SH),
            hren2 R0 (degreeOf_killVarBT_self 1 RH), H3]
          field_simp [hSH3_ne]
        have hD6 : aeval emb6To24_args P6_den ≠ 0 := by rw [hD_eq]; exact mul_ne_zero hSH3_ne hD_inv_ne
        refine ⟨hD6, ?_⟩
        rw [hN_eq, hD_eq, mul_div_mul_left _ _ hSH3_ne]
      have hP6_den_ne : P6_den ≠ 0 := fun h0 ↦ hP6_eval_y12.1 (by rw [h0, map_zero])
      -- Show `fracDeriv 5 (P6_num / P6_den) = 0` in `K(6)` (since `fracDeriv 23 y12 = 0` and `fracDeriv 23 z1 ≠ 0`)!
      have hP6_fd5 : fracDeriv (5 : Fin 6)
          (algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K)) P6_num /
           algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K)) P6_den) = 0 := by
        have h23_y12 : fracDeriv (23 : Fin 24) y12 = 0 := hy12_only5 23 (by decide)
        rw [hP6_eval_y12.2, fracDeriv_div_aeval P6_num P6_den emb6To24_args hP6_eval_y12.1 23] at h23_y12
        have h23_z1 : fracDeriv (23 : Fin 24) z1 = evalTauDeriv Q 11 xLow1 := hfd_z1_single 11 23 (by decide)
        rw [Finset.sum_eq_single (5 : Fin 6)] at h23_y12
        · rw [show emb6To24_args 5 = z1 from rfl, h23_z1] at h23_y12
          have hder5_0 : evalRatDeriv P6_num P6_den 5 emb6To24_args = 0 :=
            (mul_eq_zero.mp h23_y12).resolve_right (ht1 11)
          have hnum_0 : polyDerivNum P6_num P6_den 5 = 0 := by
            unfold evalRatDeriv at hder5_0
            exact hemb6_ind _ ((div_eq_zero_iff.mp hder5_0).resolve_right (pow_ne_zero 2 hP6_eval_y12.1))
          have hmD6 : algebraMap (MvPolynomial (Fin 6) K) (FractionRing (MvPolynomial (Fin 6) K)) P6_den ≠ 0 :=
            IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hP6_den_ne)
          rw [fracDeriv_div_field 5 _ _ hmD6, fracDeriv_algebraMap, fracDeriv_algebraMap, ← map_mul, ← map_mul,
            ← map_sub]
          change algebraMap _ _ (polyDerivNum P6_num P6_den 5) / _ = 0
          rw [hnum_0, map_zero, zero_div]
        · intro i _ hi
          have h0 : fracDeriv (23 : Fin 24) (emb6To24_args i) = 0 := by
            fin_cases i <;> first | exact (hi rfl).elim | simp [emb6To24_args, hfdX24]
          rw [h0, mul_zero]
        · intro h; exact (h (Finset.mem_univ (5 : Fin 6))).elim
      -- Evaluate `P6_den` and `P6_num` on the diagonal `diag6 : Fin 6 → Fin 3 := ![0, 0, 0, 1, 1, 2]` (`a, a, a, w, w, l`)!
      let diag6 : Fin 6 → Fin 3 := ![0, 0, 0, 1, 1, 2]
      have hP6_den_diag : rename diag6 P6_den = rename (![0, 0, 1, 2] : Fin 4 → Fin 3) WH := by
        have hSH_diag : rename (diag6 ∘ f3_6) SH = rename (![0, 0, 1, 2] : Fin 4 → Fin 3) (S0 + X 1 * S1) := by
          rw [← eq_killVarBT_add_X_mul_pderiv (v := (1 : Fin 4)) hdegSH]
          exact congrArg (fun f ↦ rename f SH) (by funext i; fin_cases i <;> rfl)
        have hRH_diag : rename (diag6 ∘ f3_6) RH = X 2 * rename (diag6 ∘ f3_6) SH := by
          have hcomp : diag6 ∘ f3_6 = (![0, 0, 1, 2] : Fin 4 → Fin 3) ∘ update (id : Fin 4 → Fin 4) 1 0 := by
            funext i; fin_cases i <;> rfl
          rw [hcomp, ← rename_rename, hdiagH, map_mul, rename_X, rename_rename, ← hcomp]; rfl
        have hcomp2 : diag6 ∘ f2_6 = ![0, 0, 1, 2] := by funext i; fin_cases i <;> rfl
        have hRH_lin : rename (![0, 0, 1, 2] : Fin 4 → Fin 3) (R0 + X 1 * R1) =
            X 2 * rename (![0, 0, 1, 2] : Fin 4 → Fin 3) (S0 + X 1 * S1) := by
          rw [← eq_killVarBT_add_X_mul_pderiv (v := (1 : Fin 4)) hdegRH, ← hSH_diag, ← hRH_diag]
          exact congrArg (fun f ↦ rename f RH) (by funext i; fin_cases i <;> rfl)
        simp only [P6_den, WH, map_sub, map_mul, rename_rename, hRH_diag, hSH_diag, hcomp2]
        simp only [map_add, map_mul, rename_X, show (![0, 0, 1, 2] : Fin 4 → Fin 3) 1 = 0 from rfl] at hRH_lin ⊢
        linear_combination rename (![0, 0, 1, 2] : Fin 4 → Fin 3) S1 * hRH_lin
      have hP6_num_diag : rename diag6 P6_num = X 0 * rename diag6 P6_den := by
        have hSH_diag : rename (diag6 ∘ f3_6) SH = rename (![0, 0, 1, 2] : Fin 4 → Fin 3) (S0 + X 1 * S1) := by
          rw [← eq_killVarBT_add_X_mul_pderiv (v := (1 : Fin 4)) hdegSH]
          exact congrArg (fun f ↦ rename f SH) (by funext i; fin_cases i <;> rfl)
        have hRH_diag : rename (diag6 ∘ f3_6) RH = X 2 * rename (diag6 ∘ f3_6) SH := by
          have hcomp : diag6 ∘ f3_6 = (![0, 0, 1, 2] : Fin 4 → Fin 3) ∘ update (id : Fin 4 → Fin 4) 1 0 := by
            funext i; fin_cases i <;> rfl
          rw [hcomp, ← rename_rename, hdiagH, map_mul, rename_X, rename_rename, ← hcomp]; rfl
        have hcomp2 : diag6 ∘ f2_6 = ![0, 0, 1, 2] := by funext i; fin_cases i <;> rfl
        have hRH_lin : rename (![0, 0, 1, 2] : Fin 4 → Fin 3) (R0 + X 1 * R1) =
            X 2 * rename (![0, 0, 1, 2] : Fin 4 → Fin 3) (S0 + X 1 * S1) := by
          rw [← eq_killVarBT_add_X_mul_pderiv (v := (1 : Fin 4)) hdegRH, ← hSH_diag, ← hRH_diag]
          exact congrArg (fun f ↦ rename f RH) (by funext i; fin_cases i <;> rfl)
        rw [hP6_den_diag]
        simp only [P6_num, WH, map_sub, map_mul, rename_rename, hRH_diag, hSH_diag, hcomp2]
        simp only [map_add, map_mul, rename_X, show (![0, 0, 1, 2] : Fin 4 → Fin 3) 1 = 0 from rfl] at hRH_lin ⊢
        linear_combination -rename (![0, 0, 1, 2] : Fin 4 → Fin 3) S0 * hRH_lin
      have hWH_diag_ne : rename (![0, 0, 1, 2] : Fin 4 → Fin 3) WH ≠ 0 := by
        have hWH_deg1 : WH.degreeOf 1 = 0 := by
          have h0 : R1.degreeOf 1 = 0 := degreeOf_pderiv_self_eq_zero_bt hdegRH
          have h1 : S0.degreeOf 1 = 0 := degreeOf_killVarBT_self 1 SH
          have h2 : R0.degreeOf 1 = 0 := degreeOf_killVarBT_self 1 RH
          have h3 : S1.degreeOf 1 = 0 := degreeOf_pderiv_self_eq_zero_bt hdegSH
          exact Nat.le_zero.mp ((degreeOf_sub_le 1 _ _).trans (max_le
            ((degreeOf_mul_le 1 _ _).trans (by rw [h0, h1]))
            ((degreeOf_mul_le 1 _ _).trans (by rw [h2, h3]))))
        intro h0; apply hWH_ne
        have hback := congrArg (rename (![0, 2, 3] : Fin 3 → Fin 4)) h0
        rw [map_zero, rename_rename] at hback
        have heq : rename ((![0, 2, 3] : Fin 3 → Fin 4) ∘ ![0, 0, 1, 2]) WH = WH := by
          rw [rename_eq_aeval]; conv_rhs => rw [← aeval_X_left_apply WH]
          exact eval₂_eq_of_degreeOf_zero_bt (algebraMap K (MvPolynomial (Fin 4) K)) hWH_deg1 fun i hi ↦ by
            fin_cases i <;> first | exact (hi rfl).elim | rfl
        exact heq ▸ hback
      -- Pick `(a₀, w₀, l₀) ∈ K³` with `eval ![a₀, w₀, l₀] (rename diag6 P6_den) ≠ 0`, and project to 5 vars `(RP, SP)`!
      obtain ⟨pt3, hpt3⟩ := exists_eval_ne_zero_of_ne_zero (hP6_den_diag.symm ▸ hWH_diag_ne)
      let pt6 : Fin 6 → K := pt3 ∘ diag6
      have hP6_pt6 : eval pt6 P6_den ≠ 0 := by rwa [← eval_rename]
      let keep5 : Finset (Fin 6) := {0, 1, 2, 3, 4}
      let inv5 : Fin 6 → Option (Fin 5) := ![some 0, some 1, some 2, some 3, some 4, none]
      have hspec5 : ∀ j : Fin 6, (j ∈ keep5 ∧ ∃ i : Fin 5, inv5 j = some i ∧ Fin.castSucc i = j) ∨
          (j ∉ keep5 ∧ inv5 j = none) := by decide
      let RP : MvPolynomial (Fin 5) K := projectPoly Fin.castSucc inv5 pt6 P6_num
      let SP : MvPolynomial (Fin 5) K := projectPoly Fin.castSucc inv5 pt6 P6_den
      have hRP_ren : rename Fin.castSucc RP = evalKeep keep5 pt6 P6_num :=
        rename_projectPoly_eq_evalKeep keep5 Fin.castSucc inv5 hspec5 pt6 P6_num
      have hSP_ren : rename Fin.castSucc SP = evalKeep keep5 pt6 P6_den :=
        rename_projectPoly_eq_evalKeep keep5 Fin.castSucc inv5 hspec5 pt6 P6_den
      have hcross56 : P6_num * rename Fin.castSucc SP = rename Fin.castSucc RP * P6_den := by
        rw [hRP_ren, hSP_ren]
        refine evalKeep_cross_eq keep5 pt6 P6_num P6_den hP6_den_ne fun j hj ↦ ?_
        have hj5 : j = 5 := by fin_cases j <;> first | exact (hj (by decide)).elim | rfl
        subst hj5; exact hP6_fd5
      have hSP_pt5 : eval ![pt3 0, pt3 0, pt3 0, pt3 1, pt3 1] SP ≠ 0 := by
        have hcomp : pt6 ∘ Fin.castSucc = ![pt3 0, pt3 0, pt3 0, pt3 1, pt3 1] := by
          funext i; fin_cases i <;> rfl
        rw [← hcomp, ← eval_rename, hSP_ren, eval_evalKeep_self]; exact hP6_pt6
      have hSP_ne : SP ≠ 0 := fun h0 ↦ hSP_pt5 (by rw [h0, map_zero])
      have hP5_diag : rename (![0, 0, 0, 1, 1] : Fin 5 → Fin 2) RP =
          X 0 * rename (![0, 0, 0, 1, 1] : Fin 5 → Fin 2) SP := by
        have hren := congrArg (rename diag6) hcross56
        rw [map_mul, map_mul, hP6_num_diag, rename_rename, rename_rename] at hren
        have hP6d_ne : rename diag6 P6_den ≠ 0 := fun h0 ↦ hpt3 (by rw [h0, map_zero])
        have h3 : rename (diag6 ∘ Fin.castSucc) RP = X 0 * rename (diag6 ∘ Fin.castSucc) SP :=
          mul_right_cancel₀ hP6d_ne (by linear_combination -hren)
        have hcomp : diag6 ∘ Fin.castSucc = Fin.castSucc ∘ (![0, 0, 0, 1, 1] : Fin 5 → Fin 2) := by
          funext i; fin_cases i <;> rfl
        rw [hcomp, ← rename_rename, ← rename_rename] at h3
        have hX0 : (X 0 : MvPolynomial (Fin 3) K) = rename Fin.castSucc (X 0 : MvPolynomial (Fin 2) K) := by
          rw [rename_X]; rfl
        rw [hX0, ← map_mul] at h3
        exact rename_injective Fin.castSucc (Fin.castSucc_injective 2) h3
      have hSP_diag_ne : rename (![0, 0, 0, 1, 1] : Fin 5 → Fin 2) SP ≠ 0 := by
        intro h0
        have hev := congrArg (MvPolynomial.eval ![pt3 0, pt3 1]) h0
        rw [eval_rename, map_zero] at hev
        have hc : (![pt3 0, pt3 1] : Fin 2 → K) ∘ ![0, 0, 0, 1, 1] =
            ![pt3 0, pt3 0, pt3 0, pt3 1, pt3 1] := by funext i; fin_cases i <;> rfl
        rw [hc] at hev; exact hSP_pt5 hev
      -- On `𝒞`, `y12 = RP(X 7, X 8, X 10, X 15, X 16) / SP(X 7, X 8, X 10, X 15, X 16)`!
      let args5C : Fin 5 → FractionRing (MvPolynomial (Fin 24) K) :=
        ![Xfrac (K := K) (7 : Fin 24), Xfrac (K := K) (8 : Fin 24), Xfrac (K := K) (10 : Fin 24),
          Xfrac (K := K) (15 : Fin 24), Xfrac (K := K) (16 : Fin 24)]
      have hSP_C_ne : aeval args5C SP ≠ 0 := by
        have hren : aeval args5C SP = algebraMap (MvPolynomial (Fin 24) K) _ (rename ![7, 8, 10, 15, 16] SP) := by
          rw [algebraMap_rename_eq_aeval]
          exact congrArg (fun f ↦ aeval (R := K) f SP) (by funext i; fin_cases i <;> rfl)
        rw [hren]
        exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero fun h0 ↦
          hSP_ne (rename_injective (![7, 8, 10, 15, 16] : Fin 5 → Fin 24) (by decide) (h0.trans (map_zero _).symm)))
      have hy12_eq_P5 : y12 = aeval args5C RP / aeval args5C SP := by
        rw [hP6_eval_y12.2, div_eq_div_iff hP6_eval_y12.1 hSP_C_ne]
        have hev := congrArg (aeval emb6To24_args) hcross56
        have hren (G : MvPolynomial (Fin 5) K) :
            aeval emb6To24_args (rename Fin.castSucc G) = aeval args5C G := by
          rw [aeval_rename]
          exact congrArg (fun f ↦ aeval (R := K) f G) (by funext i; fin_cases i <;> rfl)
        simpa only [map_mul, hren SP, hren RP] using hev
      -- Now define `uH4 : Fin 15 → K(14)` (`Fin 14` = `Fin 15` omitting slot 7 = `w12`, where slot 7 = `RP(w02,w03,w13,l3,l2)/SP`)!
      -- Notice slots of `Fin 15` via `Fin.succAbove 7`:
      --   0=b, 1=s0, 2=s1, 3=s2, 4=s3, 5=w23, 6=w13, [skip 7=w12], 7=w03(8), 8=w02(9), 9=w01(10), 10=l0(11), 11=l1(12), 12=l2(13), 13=l3(14)!
      -- Check `X^(4)` slots for `(y02=7, y03=8, y13=10, y012=15, y013=16)` in `Fin 15`:
      --   `low26Col 4 9 = 7 (y02)`, `low26Col 4 8 = 8 (y03)`, `low26Col 4 6 = 11 (y13)`,
      --   `low26Col 4 14 = 16 (y012)`, `low26Col 4 13 = 17 (y013)`!
      -- Inside `Fin 14` (skipping 7): `(9→8, 8→7, 6→6, 14→13, 13→12)` = `![8, 7, 6, 13, 12]`!
      let p5In14 : Fin 5 → Fin 14 := ![8, 7, 6, 13, 12]
      have hp5In14_inj : Function.Injective p5In14 := by decide
      let uH4 : Fin 15 → FractionRing (MvPolynomial (Fin 14) K) := fun r ↦
        if r = 7 then
          algebraMap (MvPolynomial (Fin 14) K) _ (rename p5In14 RP) /
            algebraMap (MvPolynomial (Fin 14) K) _ (rename p5In14 SP)
        else Xfrac (K := K) (skip7Idx r)
      have hSP_14_ne : rename p5In14 SP ≠ 0 := fun h0 ↦
        hSP_ne (rename_injective p5In14 hp5In14_inj (h0.trans (map_zero _).symm))
      -- Helper: clear `rename p5In14 SP` from `aeval uH4 (n01A15 Q)` into `MvPolynomial (Fin 14) K` and show it is nonzero!
      let drop7 : MvPolynomial (Fin 15) K →ₐ[K] MvPolynomial (Fin 14) K :=
        aeval fun r : Fin 15 ↦
          if r = 7 then 0 else X (skip7Idx r)
      let A_H4_clr : MvPolynomial (Fin 14) K :=
        drop7 (n01A15 Q) * rename p5In14 SP + drop7 (pderiv 7 (n01A15 Q)) * rename p5In14 RP
      have hA_H4_eq : algebraMap (MvPolynomial (Fin 14) K) (FractionRing (MvPolynomial (Fin 14) K)) A_H4_clr =
          algebraMap (MvPolynomial (Fin 14) K) _ (rename p5In14 SP) * aeval uH4 (n01A15 Q) := by
        have hlin := congrArg (aeval uH4) (eq_killVarBT_add_X_mul_pderiv (v := (7 : Fin 15))
          (n01A15_degreeOf_le_one hMA 7))
        rw [map_add, map_mul, aeval_X] at hlin
        have hdrop (G : MvPolynomial (Fin 15) K) (h0 : G.degreeOf 7 = 0) :
            algebraMap (MvPolynomial (Fin 14) K) (FractionRing (MvPolynomial (Fin 14) K)) (drop7 G) = aeval uH4 G := by
          have h1 : algebraMap (MvPolynomial (Fin 14) K) (FractionRing (MvPolynomial (Fin 14) K)) (drop7 G) =
              aeval (fun r : Fin 15 ↦
                if r = 7 then 0 else Xfrac (K := K) (skip7Idx r)) G := by
            dsimp only [drop7]
            change ((IsScalarTower.toAlgHom K (MvPolynomial (Fin 14) K)
              (FractionRing (MvPolynomial (Fin 14) K))).comp _) G = _
            rw [comp_aeval]
            congr 1; apply MvPolynomial.algHom_ext; intro r
            by_cases hr : r = 7 <;> simp [hr, Xfrac]
          rw [h1]
          exact eval₂_eq_of_degreeOf_zero_bt (algebraMap K _) h0 fun r hr ↦ by simp [uH4, hr]
        have hdropA : algebraMap (MvPolynomial (Fin 14) K) (FractionRing (MvPolynomial (Fin 14) K))
            (drop7 (n01A15 Q)) = aeval uH4 (killVarBT 7 (n01A15 Q)) := by
          have h1 : drop7 (n01A15 Q) = drop7 (killVarBT 7 (n01A15 Q)) := by
            conv_lhs => rw [eq_killVarBT_add_X_mul_pderiv (v := (7 : Fin 15)) (n01A15_degreeOf_le_one hMA 7)]
            simp [drop7]
          rw [h1, hdrop _ (degreeOf_killVarBT_self 7 _)]
        have hdropPd : algebraMap (MvPolynomial (Fin 14) K) (FractionRing (MvPolynomial (Fin 14) K))
            (drop7 (pderiv 7 (n01A15 Q))) = aeval uH4 (pderiv 7 (n01A15 Q)) :=
          hdrop _ (degreeOf_pderiv_self_eq_zero_bt (n01A15_degreeOf_le_one hMA 7))
        have hmSP : algebraMap (MvPolynomial (Fin 14) K) (FractionRing (MvPolynomial (Fin 14) K))
            (rename p5In14 SP) ≠ 0 :=
          IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hSP_14_ne)
        simp only [A_H4_clr, map_add, map_mul, hdropA, hdropPd]
        rw [hlin, show uH4 7 = algebraMap _ _ (rename p5In14 RP) / algebraMap _ _ (rename p5In14 SP) by simp [uH4]]
        field_simp [hmSP]
      -- Prove `A_H4_clr ≠ 0` by restricting `Fin 14` to `Fin 11` (`6,7,8 ↦ a`, `12,13 ↦ w`) and evaluating at `x`!
      have hA_H4_clr_ne : A_H4_clr ≠ 0 := by
        let rest14 : Fin 14 → Fin 11 := ![0, 1, 2, 3, 4, 5, 6, 6, 6, 7, 8, 9, 10, 10]
        intro h0
        have hren := congrArg (rename rest14) h0
        rw [map_zero] at hren
        have hcomp5 : rest14 ∘ p5In14 = (![6, 10] : Fin 2 → Fin 11) ∘ ![0, 0, 0, 1, 1] := by
          funext i; fin_cases i <;> rfl
        have hRP_rest : rename rest14 (rename p5In14 RP) =
            X 6 * rename rest14 (rename p5In14 SP) := by
          rw [rename_rename, rename_rename, hcomp5, ← rename_rename, ← rename_rename, hP5_diag,
            map_mul, rename_X]; rfl
        simp only [A_H4_clr, map_add, map_mul, hRP_rest] at hren
        have hSP_rest_ne : rename rest14 (rename p5In14 SP) ≠ 0 := by
          rw [rename_rename, hcomp5, ← rename_rename]
          exact fun hz ↦ hSP_diag_ne (rename_injective (![6, 10] : Fin 2 → Fin 11) (by decide)
            (hz.trans (map_zero _).symm))
        have hfac : (rename rest14 (drop7 (n01A15 Q)) + X 6 * rename rest14 (drop7 (pderiv 7 (n01A15 Q)))) *
            rename rest14 (rename p5In14 SP) = 0 := by linear_combination hren
        have hsum0 : rename rest14 (drop7 (n01A15 Q)) + X 6 * rename rest14 (drop7 (pderiv 7 (n01A15 Q))) = 0 :=
          mul_right_cancel₀ hSP_rest_ne (by rw [hfac, zero_mul])
        -- Evaluate `hsum0` at `pt11 := ![x 0, x 1, x 1, x 1, x 1, x 2, x 2, x 2, x 3, x 3, x 3]` → `eval x (allDegA Q) ≠ 0`!
        let pt11 : Fin 11 → K := ![x 0, x 1, x 1, x 1, x 1, x 2, x 2, x 2, x 3, x 3, x 3]
        let pt0 : Fin 15 → K := fun r ↦ baseInit26 x (low26Col 0 r)
        have hdrop_pt (G : MvPolynomial (Fin 15) K) (h0 : G.degreeOf 7 = 0) :
            eval pt11 (rename rest14 (drop7 G)) = eval pt0 G := by
          dsimp only [drop7]
          rw [eval_rename, eval_eq_aeval_b2, ← AlgHom.comp_apply, comp_aeval]
          refine eval₂_eq_of_degreeOf_zero_bt (algebraMap K K) h0 fun r hr ↦ ?_
          fin_cases r <;> first | exact (hr rfl).elim | (simp [skip7Idx, rest14, pt11, pt0, baseInit26_eq_wt]; rfl)
        have hdropA : eval pt11 (rename rest14 (drop7 (n01A15 Q))) = eval pt0 (killVarBT 7 (n01A15 Q)) := by
          have h1 : drop7 (n01A15 Q) = drop7 (killVarBT 7 (n01A15 Q)) := by
            conv_lhs => rw [eq_killVarBT_add_X_mul_pderiv (v := (7 : Fin 15)) (n01A15_degreeOf_le_one hMA 7)]
            simp [drop7]
          rw [h1, hdrop_pt _ (degreeOf_killVarBT_self 7 _)]
        have hdropPd : eval pt11 (rename rest14 (drop7 (pderiv 7 (n01A15 Q)))) = eval pt0 (pderiv 7 (n01A15 Q)) :=
          hdrop_pt _ (degreeOf_pderiv_self_eq_zero_bt (n01A15_degreeOf_le_one hMA 7))
        have hev := congrArg (MvPolynomial.eval pt11) hsum0
        rw [map_add, map_mul, eval_X, hdropA, hdropPd, map_zero, show pt11 6 = x 2 from rfl] at hev
        have hlin := congrArg (MvPolynomial.eval pt0)
          (eq_killVarBT_add_X_mul_pderiv (v := (7 : Fin 15)) (n01A15_degreeOf_le_one hMA 7))
        rw [map_add, map_mul, eval_X, show pt0 7 = x 2 by simp [pt0, baseInit26_eq_wt]; rfl] at hlin
        rw [← hlin, eval_eq_aeval_b2, ← initPull_lowerA4 hMA, ← eval_baseInit_eq_initPull, eval_baseInit_lowerA4 hMA] at hev
        exact hA hev
      have hA_H4_ne : aeval uH4 (n01A15 Q) ≠ 0 := by
        intro h0
        have hm0 : algebraMap (MvPolynomial (Fin 14) K) (FractionRing (MvPolynomial (Fin 14) K)) A_H4_clr = 0 := by
          rw [hA_H4_eq, h0, mul_zero]
        exact hA_H4_clr_ne (IsFractionRing.injective _ _ (hm0.trans (map_zero _).symm))
      -- Lift `uH4` into `K(24)` via the 14 free coordinates of `xLow 4` (`r ≠ 7`), proving `A₁₅(xLow 4) ≠ 0`!
      let x4Free : Fin 14 → Fin 24 := ![0, 1, 2, 3, 4, 12, 10, 8, 7, 6, 21, 18, 16, 15]
      have hx4Free_inj : Function.Injective x4Free := by decide
      let embH4 := liftAlgHomOfAlgIndep (fun i : Fin 14 ↦ Xfrac (K := K) (x4Free i)) (fun F hF ↦ by
        rw [← algebraMap_rename_eq_aeval] at hF
        exact rename_injective x4Free hx4Free_inj
          (by rw [map_zero]; exact IsFractionRing.injective _ _ (hF.trans (map_zero _).symm)))
      have hembH4_u : (fun r : Fin 15 ↦ embH4 (uH4 r)) = xLow 4 := by
        funext r
        by_cases hr : r = 7
        · subst hr
          simp only [uH4, ↓reduceIte, map_div₀, embH4, liftAlgHomOfAlgIndep_algebraMap, aeval_rename,
            xLow, yC, show low26Col 4 7 = 10 by decide, show idxC 10 = none by decide, hy12_eq_P5]
          have hfn : (fun i : Fin 14 ↦ Xfrac (K := K) (x4Free i)) ∘ p5In14 = args5C := by
            funext i; fin_cases i <;> rfl
          rw [hfn]
        · have hx : xLow 4 r = Xfrac (K := K) (x4Free (skip7Idx r)) := by
            fin_cases r <;> first | exact (hr rfl).elim | rfl
          simp only [uH4, hr, ↓reduceIte, Xfrac, embH4, liftAlgHomOfAlgIndep_algebraMap, aeval_X, hx]
      have hA4_ne : aeval (xLow 4) (n01A15 Q) ≠ 0 := by
        have ha : embH4 (aeval uH4 (n01A15 Q)) = aeval (xLow 4) (n01A15 Q) := by
          rw [← AlgHom.comp_apply, comp_aeval]
          exact congrArg (fun f ↦ aeval (R := K) f _) hembH4_u
        rw [← ha]; exact fun h0 ↦ hA_H4_ne (embH4.toRingHom.injective (h0.trans (map_zero _).symm))
      -- Now prove `evalTauDeriv Q 1 uH4 ≠ 0 ∨ evalTauDeriv Q 2 uH4 ≠ 0` by restricting to `H4 ∩ H*` (`Fin 13`)!
      have ht4_s0_or_s1 : evalTauDeriv Q 1 uH4 ≠ 0 ∨ evalTauDeriv Q 2 uH4 ≠ 0 := by
        by_contra hboth
        push Not at hboth
        obtain ⟨ht4_1, ht4_2⟩ := hboth
        -- Build `uH4Hstar : Fin 15 → K(13)` (`Fin 13` = `Fin 14` omitting slot 10 = `l0`, where `l0 = H(s0, s1, w01, l1)`)!
        -- In `Fin 14`: `0=b, 1=s0, 2=s1, 3=s2, 4=s3, 5=w23, 6=w13, 7=w03, 8=w02, 9=w01, 10=l0, 11=l1, 12=l2, 13=l3`.
        -- Skipping `10 = l0` gives `Fin 13`: `0..9 ↦ 0..9`, `10=l1(11), 11=l2(12), 12=l3(13)`!
        let p5In13 : Fin 5 → Fin 13 := ![8, 7, 6, 12, 11]
        have hp5In13_inj : Function.Injective p5In13 := by decide
        let h4In13 : Fin 4 → Fin 13 := ![1, 2, 9, 10]
        have hh4In13_inj : Function.Injective h4In13 := by decide
        let f3In13 : Fin 3 → Fin 13 := ![1, 9, 10]
        have hf3In13_inj : Function.Injective f3In13 := by decide
        let u13 : Fin 15 → FractionRing (MvPolynomial (Fin 13) K) := fun r ↦
          if r = 7 then
            algebraMap (MvPolynomial (Fin 13) K) _ (rename p5In13 RP) /
              algebraMap (MvPolynomial (Fin 13) K) _ (rename p5In13 SP)
          else if r = 11 then
            algebraMap (MvPolynomial (Fin 13) K) _ (rename h4In13 RH) /
              algebraMap (MvPolynomial (Fin 13) K) _ (rename h4In13 SH)
          else Xfrac (K := K) (skip7_11Idx r)
        -- Specialize `Fin 14 → LocalHom σ13` (`slot 10 ↦ H(1, 2, 9, 10)`) to show `A₁₅(u13) ≠ 0`,
        -- `evalTauDeriv Q 1 u13 = 0`, and `evalTauDeriv Q 2 u13 = 0`!
        let H13 : FractionRing (MvPolynomial (Fin 13) K) :=
          algebraMap (MvPolynomial (Fin 13) K) _ (rename h4In13 RH) /
            algebraMap (MvPolynomial (Fin 13) K) _ (rename h4In13 SH)
        have hSH13_ne : rename h4In13 SH ≠ 0 := fun h0 ↦
          hSH_ne (rename_injective h4In13 hh4In13_inj (h0.trans (map_zero _).symm))
        have hSF3_13_ne : rename f3In13 SF3 ≠ 0 := fun h0 ↦
          hSF3_ne (rename_injective f3In13 hf3In13_inj (h0.trans (map_zero _).symm))
        have hSP13_ne : rename p5In13 SP ≠ 0 := fun h0 ↦
          hSP_ne (rename_injective p5In13 hp5In13_inj (h0.trans (map_zero _).symm))
        let σ13 : MvPolynomial (Fin 14) K →ₐ[K] FractionRing (MvPolynomial (Fin 13) K) :=
          aeval fun i : Fin 14 ↦
            if i = 10 then H13 else Xfrac (K := K) (skip10Idx i)
        -- Show `σ13 A_H4_clr ≠ 0` by restricting `Fin 13 → Fin 9` (`s1 ↦ s0`, `6,7,8 ↦ a`, `11,12 ↦ w`) and evaluating at `x`!
        have hA13_ne : aeval u13 (n01A15 Q) ≠ 0 := by
          -- Clear `SP` and `SH` from `A_H4_clr`: `σ13 A_H4_clr = rename p5In13 SP * aeval u13 (n01A15 Q)`!
          have hσ13_eq : σ13 A_H4_clr =
              algebraMap (MvPolynomial (Fin 13) K) _ (rename p5In13 SP) * aeval u13 (n01A15 Q) := by
            have hlin := congrArg (aeval u13) (eq_killVarBT_add_X_mul_pderiv (v := (7 : Fin 15))
              (n01A15_degreeOf_le_one hMA 7))
            rw [map_add, map_mul, aeval_X] at hlin
            have hdrop (G : MvPolynomial (Fin 15) K) (h0 : G.degreeOf 7 = 0) :
                σ13 (drop7 G) = aeval u13 G := by
              dsimp only [drop7]
              rw [← AlgHom.comp_apply, comp_aeval]
              exact eval₂_eq_of_degreeOf_zero_bt (algebraMap K _) h0 fun r hr ↦ by
                fin_cases r <;> first | exact (hr rfl).elim | simp [σ13, u13, H13, skip7Idx, skip10Idx, skip7_11Idx]
            have hdropA : σ13 (drop7 (n01A15 Q)) = aeval u13 (killVarBT 7 (n01A15 Q)) := by
              have h1 : drop7 (n01A15 Q) = drop7 (killVarBT 7 (n01A15 Q)) := by
                conv_lhs => rw [eq_killVarBT_add_X_mul_pderiv (v := (7 : Fin 15)) (n01A15_degreeOf_le_one hMA 7)]
                simp [drop7]
              rw [h1, hdrop _ (degreeOf_killVarBT_self 7 _)]
            have hdropPd : σ13 (drop7 (pderiv 7 (n01A15 Q))) = aeval u13 (pderiv 7 (n01A15 Q)) :=
              hdrop _ (degreeOf_pderiv_self_eq_zero_bt (n01A15_degreeOf_le_one hMA 7))
            have hren5 (G : MvPolynomial (Fin 5) K) :
                σ13 (rename p5In14 G) = algebraMap (MvPolynomial (Fin 13) K) _ (rename p5In13 G) := by
              rw [aeval_rename, algebraMap_rename_eq_aeval]
              exact congrArg (fun f ↦ aeval (R := K) f G) (by funext i; fin_cases i <;> simp [p5In14, p5In13, skip10Idx])
            have hmSP13 : algebraMap (MvPolynomial (Fin 13) K) (FractionRing (MvPolynomial (Fin 13) K))
                (rename p5In13 SP) ≠ 0 :=
              IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hSP13_ne)
            simp only [A_H4_clr, map_add, map_mul, hdropA, hdropPd, hren5 SP, hren5 RP]
            rw [hlin, show u13 7 = algebraMap _ _ (rename p5In13 RP) / algebraMap _ _ (rename p5In13 SP) by simp [u13]]
            field_simp [hmSP13]
          -- Clear `SH` from `σ13 A_H4_clr` via `A_H4_clr.degreeOf 10 ≤ 1`!
          have hdeg_aeval_zero : ∀ {m k : ℕ} (f : Fin m → MvPolynomial (Fin k) K) (v : Fin k)
              (G : MvPolynomial (Fin m) K), (∀ r ∈ G.vars, (f r).degreeOf v = 0) →
              (aeval f G).degreeOf v = 0 := by
            intro m k f v G hG
            rw [G.as_sum, map_sum]
            refine Nat.le_zero.mp ((degreeOf_sum_le v _ _).trans (Finset.sup_le fun d hd ↦ ?_))
            rw [monomial_eq, map_mul, aeval_C, MvPolynomial.algebraMap_eq, map_finsuppProd]
            have hprod0 : (d.prod fun r e ↦ aeval f ((X r : MvPolynomial (Fin m) K) ^ e)).degreeOf v = 0 := by
              rw [Finsupp.prod]
              refine Nat.le_zero.mp ((degreeOf_prod_le v _ _).trans ?_)
              rw [Finset.sum_eq_zero]; intro r hr
              rw [map_pow, aeval_X]
              have hrv : r ∈ G.vars := (MvPolynomial.mem_vars_iff_mem_support r).mpr ⟨d, hd, hr⟩
              exact Nat.le_zero.mp ((degreeOf_pow_le v _ _).trans (by rw [hG r hrv, mul_zero]))
            exact (degreeOf_mul_le v _ _).trans (by rw [degreeOf_C, hprod0])
          have hdeg10 : A_H4_clr.degreeOf 10 ≤ 1 := by
            have hd_ren (G : MvPolynomial (Fin 5) K) : (rename p5In14 G).degreeOf 10 = 0 := by
              rw [rename_eq_aeval]
              exact hdeg_aeval_zero _ 10 G fun i _ ↦ degreeOf_X_of_ne (by fin_cases i <;> decide)
            have hd0 (G : MvPolynomial (Fin 15) K) (hG : G.degreeOf 11 = 0) : (drop7 G).degreeOf 10 = 0 := by
              refine hdeg_aeval_zero _ 10 G fun r hr ↦ ?_
              have hr11 : r ≠ 11 := fun h ↦ by
                rw [h, mem_vars_iff_degreeOf_ne_zero] at hr; exact hr hG
              by_cases hr7 : r = 7
              · subst hr7; simp
              · simp only [hr7, ↓reduceIte]
                exact degreeOf_X_of_ne (by fin_cases r <;> first | exact (hr7 rfl).elim | exact (hr11 rfl).elim | decide)
            have hd_drop (P : MvPolynomial (Fin 15) K) (h11 : P.degreeOf 11 ≤ 1) : (drop7 P).degreeOf 10 ≤ 1 := by
              rw [eq_killVarBT_add_X_mul_pderiv (v := (11 : Fin 15)) h11, map_add, map_mul]
              exact (degreeOf_add_le 10 _ _).trans (max_le ((hd0 _ (degreeOf_killVarBT_self 11 P)).le.trans (by omega))
                ((degreeOf_mul_le 10 _ _).trans (by
                  rw [show drop7 (X 11) = X 10 by simp [drop7, skip7Idx], degreeOf_X,
                    hd0 _ (degreeOf_pderiv_self_eq_zero_bt h11)]; simp)))
            exact (degreeOf_add_le 10 _ _).trans (max_le
              ((degreeOf_mul_le 10 _ _).trans (by rw [hd_ren SP]; exact hd_drop _ (n01A15_degreeOf_le_one hMA 11)))
              ((degreeOf_mul_le 10 _ _).trans (by
                rw [hd_ren RP]; exact hd_drop _ ((pderiv_degreeOf_le_bt 7 11 _).trans (n01A15_degreeOf_le_one hMA 11)))))
          let drop10 : MvPolynomial (Fin 14) K →ₐ[K] MvPolynomial (Fin 13) K :=
            aeval fun i : Fin 14 ↦
              if i = 10 then 0 else X (skip10Idx i)
          let A13_clr : MvPolynomial (Fin 13) K :=
            drop10 (killVarBT 10 A_H4_clr) * rename h4In13 SH +
            drop10 (pderiv 10 A_H4_clr) * rename h4In13 RH
          have hA13_clr_eq : algebraMap (MvPolynomial (Fin 13) K) (FractionRing (MvPolynomial (Fin 13) K)) A13_clr =
              algebraMap (MvPolynomial (Fin 13) K) _ (rename h4In13 SH) * σ13 A_H4_clr := by
            have hlin := congrArg σ13 (eq_killVarBT_add_X_mul_pderiv (v := (10 : Fin 14)) hdeg10)
            conv_rhs at hlin => rw [map_add, map_mul, show σ13 (X 10) = H13 by simp [σ13]]
            have hdrop (G : MvPolynomial (Fin 14) K) (h0 : G.degreeOf 10 = 0) :
                algebraMap (MvPolynomial (Fin 13) K) (FractionRing (MvPolynomial (Fin 13) K)) (drop10 G) = σ13 G := by
              have h1 : algebraMap (MvPolynomial (Fin 13) K) (FractionRing (MvPolynomial (Fin 13) K)) (drop10 G) =
                  aeval (fun i : Fin 14 ↦ if i = 10 then 0 else Xfrac (K := K) (skip10Idx i)) G := by
                dsimp only [drop10]
                change ((IsScalarTower.toAlgHom K (MvPolynomial (Fin 13) K)
                  (FractionRing (MvPolynomial (Fin 13) K))).comp _) G = _
                rw [comp_aeval]
                congr 1; apply MvPolynomial.algHom_ext; intro i
                by_cases hi : i = 10 <;> simp [hi, Xfrac]
              rw [h1]
              exact eval₂_eq_of_degreeOf_zero_bt (algebraMap K _) h0 fun i hi ↦ by simp [hi]
            have hmSH13 : algebraMap (MvPolynomial (Fin 13) K) (FractionRing (MvPolynomial (Fin 13) K))
                (rename h4In13 SH) ≠ 0 :=
              IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hSH13_ne)
            simp only [A13_clr, map_add, map_mul, hdrop _ (degreeOf_killVarBT_self 10 _),
              hdrop _ (degreeOf_pderiv_self_eq_zero_bt hdeg10)]
            rw [hlin, show H13 = algebraMap _ _ (rename h4In13 RH) / algebraMap _ _ (rename h4In13 SH) from rfl]
            field_simp [hmSH13]
          -- Restrict `A13_clr` along `rest13 : Fin 13 → Fin 9` (`s1↦s0`, `6,7,8↦a`, `11,12↦w`)!
          have hA13_clr_ne : A13_clr ≠ 0 := by
            let rest13 : Fin 13 → Fin 9 := ![0, 1, 1, 2, 3, 4, 5, 5, 5, 6, 7, 8, 8]
            intro h0
            have hren := congrArg (rename rest13) h0
            rw [map_zero] at hren
            have hcompH : rest13 ∘ h4In13 = (![1, 6, 7] : Fin 3 → Fin 9) ∘
                (![0, 0, 1, 2] : Fin 4 → Fin 3) := by funext i; fin_cases i <;> rfl
            have hcompH_diag : rest13 ∘ h4In13 = (rest13 ∘ h4In13) ∘ update (id : Fin 4 → Fin 4) 1 0 := by
              funext i; fin_cases i <;> rfl
            have hRH_rest : rename rest13 (rename h4In13 RH) = X 7 * rename rest13 (rename h4In13 SH) := by
              rw [rename_rename, rename_rename, hcompH_diag, ← rename_rename, hdiagH, map_mul,
                rename_X, rename_rename, ← hcompH_diag]; rfl
            have hSH_rest_ne : rename rest13 (rename h4In13 SH) ≠ 0 := by
              intro hz
              have hev := congrArg (MvPolynomial.eval ![x 0, x 1, x 1, x 1, x 2, x 2, x 2, x 3, x 3]) hz
              rw [eval_rename, eval_rename, map_zero] at hev
              have hpt : (![x 0, x 1, x 1, x 1, x 2, x 2, x 2, x 3, x 3] : Fin 9 → K) ∘ rest13 ∘ h4In13 =
                  ![x 1, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
              rw [Function.comp_assoc, hpt] at hev; exact hSH_eval hev
            simp only [A13_clr, map_add, map_mul, hRH_rest] at hren
            have hsum1 : rename rest13 (drop10 (killVarBT 10 A_H4_clr)) +
                X 7 * rename rest13 (drop10 (pderiv 10 A_H4_clr)) = 0 :=
              mul_right_cancel₀ hSH_rest_ne (by linear_combination hren)
            -- Notice `rename rest13 (drop10 (killVarBT 10 G)) + X 7 * rename rest13 (drop10 (pderiv 10 G))`
            -- IS literally `rename rest14_to_9 G` where `rest14_to_9` sends `10 ↦ 7` (`l0 ↦ l1`)!
            let rest14_9 : Fin 14 → Fin 9 := ![0, 1, 1, 2, 3, 4, 5, 5, 5, 6, 7, 7, 8, 8]
            have hcomb_eq : rename rest14_9 A_H4_clr =
                rename rest13 (drop10 (killVarBT 10 A_H4_clr)) +
                X 7 * rename rest13 (drop10 (pderiv 10 A_H4_clr)) := by
              conv_lhs => rw [eq_killVarBT_add_X_mul_pderiv (v := (10 : Fin 14)) hdeg10]
              rw [map_add, map_mul, rename_X]
              have hd_eq (G : MvPolynomial (Fin 14) K) (hG0 : G.degreeOf 10 = 0) :
                  rename rest14_9 G = rename rest13 (drop10 G) := by
                dsimp only [drop10]
                rw [rename_eq_aeval, rename_eq_aeval, ← AlgHom.comp_apply, comp_aeval]
                refine eval₂_eq_of_degreeOf_zero_bt (algebraMap K _) hG0 fun i hi ↦ ?_
                fin_cases i <;> first | exact (hi rfl).elim | simp [rest14_9, rest13, skip10Idx]
              rw [hd_eq _ (degreeOf_killVarBT_self 10 _), hd_eq _ (degreeOf_pderiv_self_eq_zero_bt hdeg10)]
              rfl
            rw [← hcomb_eq] at hsum1
            -- Now factor out `rename rest14_9 (rename p5In14 SP) ≠ 0` and evaluate at `pt9`!
            have hcomp5_9 : rest14_9 ∘ p5In14 = (![5, 8] : Fin 2 → Fin 9) ∘ ![0, 0, 0, 1, 1] := by
              funext i; fin_cases i <;> rfl
            have hRP_9 : rename rest14_9 (rename p5In14 RP) = X 5 * rename rest14_9 (rename p5In14 SP) := by
              rw [rename_rename, rename_rename, hcomp5_9, ← rename_rename, ← rename_rename, hP5_diag,
                map_mul, rename_X]; rfl
            have hSP_9_ne : rename rest14_9 (rename p5In14 SP) ≠ 0 := by
              rw [rename_rename, hcomp5_9, ← rename_rename]
              exact fun hz ↦ hSP_diag_ne (rename_injective (![5, 8] : Fin 2 → Fin 9) (by decide)
                (hz.trans (map_zero _).symm))
            simp only [A_H4_clr, map_add, map_mul, hRP_9] at hsum1
            have hsum2 : rename rest14_9 (drop7 (n01A15 Q)) + X 5 * rename rest14_9 (drop7 (pderiv 7 (n01A15 Q))) = 0 :=
              mul_right_cancel₀ hSP_9_ne (by linear_combination hsum1)
            let pt9 : Fin 9 → K := ![x 0, x 1, x 1, x 1, x 2, x 2, x 2, x 3, x 3]
            let pt0 : Fin 15 → K := fun r ↦ baseInit26 x (low26Col 0 r)
            have hdrop_pt (G : MvPolynomial (Fin 15) K) (h0 : G.degreeOf 7 = 0) :
                eval pt9 (rename rest14_9 (drop7 G)) = eval pt0 G := by
              dsimp only [drop7]
              rw [eval_rename, eval_eq_aeval_b2, ← AlgHom.comp_apply, comp_aeval]
              refine eval₂_eq_of_degreeOf_zero_bt (algebraMap K K) h0 fun r hr ↦ ?_
              fin_cases r <;> first | exact (hr rfl).elim | (simp [skip7Idx, rest14_9, pt9, pt0, baseInit26_eq_wt]; rfl)
            have hdropA : eval pt9 (rename rest14_9 (drop7 (n01A15 Q))) = eval pt0 (killVarBT 7 (n01A15 Q)) := by
              have h1 : drop7 (n01A15 Q) = drop7 (killVarBT 7 (n01A15 Q)) := by
                conv_lhs => rw [eq_killVarBT_add_X_mul_pderiv (v := (7 : Fin 15)) (n01A15_degreeOf_le_one hMA 7)]
                simp [drop7]
              rw [h1, hdrop_pt _ (degreeOf_killVarBT_self 7 _)]
            have hdropPd : eval pt9 (rename rest14_9 (drop7 (pderiv 7 (n01A15 Q)))) = eval pt0 (pderiv 7 (n01A15 Q)) :=
              hdrop_pt _ (degreeOf_pderiv_self_eq_zero_bt (n01A15_degreeOf_le_one hMA 7))
            have hev := congrArg (MvPolynomial.eval pt9) hsum2
            rw [map_add, map_mul, eval_X, hdropA, hdropPd, map_zero, show pt9 5 = x 2 from rfl] at hev
            have hlin := congrArg (MvPolynomial.eval pt0)
              (eq_killVarBT_add_X_mul_pderiv (v := (7 : Fin 15)) (n01A15_degreeOf_le_one hMA 7))
            rw [map_add, map_mul, eval_X, show pt0 7 = x 2 by simp [pt0, baseInit26_eq_wt]; rfl] at hlin
            rw [← hlin, eval_eq_aeval_b2, ← initPull_lowerA4 hMA, ← eval_baseInit_eq_initPull, eval_baseInit_lowerA4 hMA] at hev
            exact hA hev
          intro h0
          have hm0 : algebraMap (MvPolynomial (Fin 13) K) (FractionRing (MvPolynomial (Fin 13) K)) A13_clr = 0 := by
            rw [hA13_clr_eq, hσ13_eq, h0, mul_zero, mul_zero]
          exact hA13_clr_ne (IsFractionRing.injective _ _ (hm0.trans (map_zero _).symm))
        -- Use `hstar_linear_eq` on `u13` to get `tau(u13) = F3(X 1, X 9, X 10)` and differentiate in `X 2` (`s₁`) and `X 1` (`s₀`)!
        have hSH13_u : aeval ![u13 1, u13 2, u13 10, u13 12] SH ≠ 0 := by
          have hren : aeval ![u13 1, u13 2, u13 10, u13 12] SH =
              algebraMap (MvPolynomial (Fin 13) K) _ (rename h4In13 SH) := by
            rw [algebraMap_rename_eq_aeval]
            exact congrArg (fun f ↦ aeval (R := K) f SH) (by funext i; fin_cases i <;> rfl)
          rw [hren]
          exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hSH13_ne)
        have hSF3_13_u : aeval ![u13 1, u13 10, u13 12] SF3 ≠ 0 := by
          have hren : aeval ![u13 1, u13 10, u13 12] SF3 =
              algebraMap (MvPolynomial (Fin 13) K) _ (rename f3In13 SF3) := by
            rw [algebraMap_rename_eq_aeval]
            exact congrArg (fun f ↦ aeval (R := K) f SF3) (by funext i; fin_cases i <;> rfl)
          rw [hren]
          exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hSF3_13_ne)
        have hl0_13 : u13 11 = evalH RH SH (u13 1) (u13 2) (u13 10) (u13 12) := by
          simp only [u13, show (11 : Fin 15) ≠ 7 by decide, ↓reduceIte, evalH, algebraMap_rename_eq_aeval]
          congr 1 <;> exact congrArg (fun f ↦ aeval (R := K) f _) (by funext i; fin_cases i <;> rfl)
        have htau13 : (-aeval u13 (n01B15 Q)) / aeval u13 (n01A15 Q) =
            algebraMap (MvPolynomial (Fin 13) K) _ (rename f3In13 RF3) /
              algebraMap (MvPolynomial (Fin 13) K) _ (rename f3In13 SF3) := by
          have hlin := hstar_linear_eq hMA hcross4_14 u13 hSH13_u hSF3_13_u hl0_13
          rw [div_eq_iff hA13_ne]
          have hevF : evalF3 RF3 SF3 (u13 1) (u13 10) (u13 12) =
              algebraMap (MvPolynomial (Fin 13) K) _ (rename f3In13 RF3) /
                algebraMap (MvPolynomial (Fin 13) K) _ (rename f3In13 SF3) := by
            rw [evalF3, algebraMap_rename_eq_aeval, algebraMap_rename_eq_aeval]
            congr 1 <;> exact congrArg (fun f ↦ aeval (R := K) f _) (by funext i; fin_cases i <;> rfl)
          rw [← hevF]; linear_combination -hlin
        -- Transfer `ht4_1 : evalTauDeriv Q 1 uH4 = 0` and `ht4_2 : evalTauDeriv Q 2 uH4 = 0` to `u13` via `LocalHom σ13`!
        have ht13_zero (s : Fin 15) (hs : evalTauDeriv Q s uH4 = 0) : evalTauDeriv Q s u13 = 0 := by
          have hnum_uH4 : aeval uH4 (polyDerivNum (-n01B15 Q) (n01A15 Q) s) = 0 :=
            (div_eq_zero_iff.mp hs).resolve_right (pow_ne_zero 2 hA_H4_ne)
          have hSP_σ13 : σ13 (rename p5In14 SP) ≠ 0 := by
            have hren5 : σ13 (rename p5In14 SP) = algebraMap (MvPolynomial (Fin 13) K) _ (rename p5In13 SP) := by
              rw [aeval_rename, algebraMap_rename_eq_aeval]
              exact congrArg (fun f ↦ aeval (R := K) f SP) (by funext i; fin_cases i <;> simp [p5In14, p5In13, skip10Idx])
            rw [hren5]
            exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hSP13_ne)
          let uH4L : Fin 15 → LocalHom σ13 := fun r ↦
            if r = 7 then mkLocal σ13 (rename p5In14 RP) (rename p5In14 SP) hSP_σ13
            else algebraMap (MvPolynomial (Fin 14) K) (LocalHom σ13) (X (skip7Idx r))
          have hto : (fun r ↦ toFracHom σ13 (uH4L r)) = uH4 := by
            funext r; by_cases hr : r = 7
            · subst hr; simp [uH4L, uH4, toFracHom_mkLocal]
            · simp [uH4L, uH4, hr, Xfrac]
          have hsp : (fun r ↦ specHom σ13 (uH4L r)) = u13 := by
            funext r; by_cases hr : r = 7
            · subst hr
              have hren5 (G : MvPolynomial (Fin 5) K) :
                  σ13 (rename p5In14 G) = algebraMap (MvPolynomial (Fin 13) K) _ (rename p5In13 G) := by
                rw [aeval_rename, algebraMap_rename_eq_aeval]
                exact congrArg (fun f ↦ aeval (R := K) f G) (by funext i; fin_cases i <;> simp [p5In14, p5In13, skip10Idx])
              simp [uH4L, u13, specHom_mkLocal, hren5]
            · have hr7' : uH4L r = algebraMap (MvPolynomial (Fin 14) K) (LocalHom σ13) (X (skip7Idx r)) := by
                simp [uH4L, hr]
              rw [hr7', specHom_algebraMap]
              fin_cases r <;> first | exact (hr rfl).elim | simp [σ13, u13, H13, skip7Idx, skip10Idx, skip7_11Idx]
          have hloc0 : aeval uH4L (polyDerivNum (-n01B15 Q) (n01A15 Q) s) = 0 := by
            apply toFracHom_injective σ13
            rw [map_zero, ← AlgHom.comp_apply, comp_aeval]
            rw [show (fun i ↦ toFracHom σ13 (uH4L i)) = uH4 from hto]
            exact hnum_uH4
          have hnum_u13 : aeval u13 (polyDerivNum (-n01B15 Q) (n01A15 Q) s) = 0 := by
            have := congrArg (specHom σ13) hloc0
            rw [map_zero, ← AlgHom.comp_apply, comp_aeval] at this
            rw [show (fun i ↦ specHom σ13 (uH4L i)) = u13 from hsp] at this
            exact this
          simp only [evalTauDeriv, evalRatDeriv, hnum_u13, zero_div]
        have ht13_1 := ht13_zero 1 ht4_1
        have ht13_2 := ht13_zero 2 ht4_2
        -- Differentiate `htau13` in `2` (`s₁`) ⇒ `evalTauDeriv Q 11 u13 * H_b = 0` ⇒ `evalTauDeriv Q 11 u13 = 0`!
        have hd2 := congrArg (fracDeriv (2 : Fin 13)) htau13
        rw [fracDeriv_tau_aeval Q u13 hA13_ne 2,
          fracDeriv_rename_frac_eq_zero_of_notMem f3In13 hSF3_13_ne 2 (fun i ↦ by fin_cases i <;> decide)] at hd2
        have hsum2 : ∑ r : Fin 15, evalTauDeriv Q r u13 * fracDeriv (2 : Fin 13) (u13 r) =
            evalTauDeriv Q 11 u13 * fracDeriv (2 : Fin 13) H13 := by
          rw [Finset.sum_eq_single 11]
          · rfl
          · intro r _ hr11
            by_cases hr2 : r = 2
            · subst hr2; rw [ht13_2, zero_mul]
            · by_cases hr7 : r = 7
              · subst hr7
                rw [show u13 7 = algebraMap _ _ (rename p5In13 RP) / algebraMap _ _ (rename p5In13 SP) by simp [u13],
                  fracDeriv_rename_frac_eq_zero_of_notMem p5In13 hSP13_ne 2 (fun i ↦ by fin_cases i <;> decide), mul_zero]
              · have hne2 : skip7_11Idx r ≠ 2 := by
                  fin_cases r <;> first | exact (hr2 rfl).elim | exact (hr7 rfl).elim | exact (hr11 rfl).elim | decide
                simp [u13, hr7, hr11, Xfrac, fracDeriv_algebraMap, pderiv_X, Pi.single_eq_of_ne hne2]
          · intro h; exact (h (Finset.mem_univ 11)).elim
        rw [hsum2] at hd2
        have hHb13_ne : fracDeriv (2 : Fin 13) H13 ≠ 0 := fun h0 ↦
          hHb_ne ((fracDeriv_rename_frac_eq_zero_iff h4In13 hh4In13_inj hSH_ne 1).mp h0)
        have ht13_11 : evalTauDeriv Q 11 u13 = 0 := (mul_eq_zero.mp hd2).resolve_right hHb13_ne
        -- Now differentiate `htau13` in `1` (`s₀`) ⇒ `0 = F3_{s₀} ≠ 0`, contradiction!
        have hd1 := congrArg (fracDeriv (1 : Fin 13)) htau13
        rw [fracDeriv_tau_aeval Q u13 hA13_ne 1] at hd1
        have hsum1 : ∑ r : Fin 15, evalTauDeriv Q r u13 * fracDeriv (1 : Fin 13) (u13 r) = 0 := by
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          by_cases hr1 : r = 1
          · subst hr1; rw [ht13_1, zero_mul]
          · by_cases hr11 : r = 11
            · subst hr11; rw [ht13_11, zero_mul]
            · by_cases hr7 : r = 7
              · subst hr7
                rw [show u13 7 = algebraMap _ _ (rename p5In13 RP) / algebraMap _ _ (rename p5In13 SP) by simp [u13],
                  fracDeriv_rename_frac_eq_zero_of_notMem p5In13 hSP13_ne 1 (fun i ↦ by fin_cases i <;> decide), mul_zero]
              · have hne1 : skip7_11Idx r ≠ 1 := by
                  fin_cases r <;> first | exact (hr1 rfl).elim | exact (hr7 rfl).elim | exact (hr11 rfl).elim | decide
                simp [u13, hr7, hr11, Xfrac, fracDeriv_algebraMap, pderiv_X, Pi.single_eq_of_ne hne1]
        rw [hsum1] at hd1
        exact hFs0 ((fracDeriv_rename_frac_eq_zero_iff f3In13 hf3In13_inj hSF3_ne 0).mp hd1.symm)
      -- Transfer `ht4_s0_or_s1` from `uH4` to `xLow 4` via `embH4`!
      have htr_tau (r : Fin 15) : embH4 (evalTauDeriv Q r uH4) = evalTauDeriv Q r (xLow 4) := by
        simp only [evalTauDeriv, evalRatDeriv, map_div₀, map_pow]
        have ha (P : MvPolynomial (Fin 15) K) : embH4 (aeval uH4 P) = aeval (xLow 4) P := by
          rw [← AlgHom.comp_apply, comp_aeval]
          exact congrArg (fun f ↦ aeval (R := K) f P) hembH4_u
        rw [ha, ha]
      rcases ht4_s0_or_s1 with ht1_H4 | ht2_H4
      · refine ⟨hA4_ne, Or.inr (Or.inr ⟨fun h0 ↦ ht1_H4 (embH4.toRingHom.injective (by
          change embH4 _ = embH4 _; rw [htr_tau, h0, map_zero])), hy12_only5⟩)⟩
      · refine ⟨hA4_ne, Or.inr (Or.inl fun h0 ↦ ht2_H4 (embH4.toRingHom.injective (by
          change embH4 _ = embH4 _; rw [htr_tau, h0, map_zero])))⟩
  obtain ⟨hA4_ne, hpivot⟩ := hX4_dichot
  -- All 5 lower slopes `initPull yC (lowerA4 m) ≠ 0`!
  have hA_low (m : Fin 5) : initPull (K := K) yC (lowerA4 (polyFn Q) m) ≠ 0 := by
    rw [initPull_lowerA4 hMA]
    fin_cases m
    · exact hA0_ne
    · change aeval (xLow 1) (n01A15 Q) ≠ 0; rw [hxLow1_eq]; exact hA1_ne
    · exact hA2_ne
    · exact hA3_ne
    · exact hA4_ne
  -- ===========================================================================
  -- Step 6: `Ψ₂|𝒞` and `Ψ₃|𝒞` both have strictly lower-triangular `14×14` Jacobians onto `H*`!
  -- ===========================================================================
  let zC (m : Fin 5) : FractionRing (MvPolynomial (Fin 24) K) :=
    (-aeval (xLow m) (n01B15 Q)) / aeval (xLow m) (n01A15 Q)
  have hzC_eq (m : Fin 5) :
      (-initPull (K := K) yC (lowerB4 (polyFn Q) m)) / initPull (K := K) yC (lowerA4 (polyFn Q) m) = zC m := by
    rw [initPull_lowerA4 hMA, initPull_lowerB4 hMA]
  have hzC1_eq : zC 1 = z1 := by simp only [zC, hxLow1_eq, z1]
  have hzC0_eq : zC 0 = H3 := hz0_eq_H3
  -- Helper derivative formulas for `zC 2`, `zC 3`, `zC 4` in specific columns:
  have hfd_z3_17 : fracDeriv (17 : Fin 24) (zC 3) = evalTauDeriv Q 13 (xLow 3) := by
    rw [fracDeriv_tau_aeval Q (xLow 3) hA3_ne 17, Finset.sum_eq_single 13]
    · have h13 : xLow 3 13 = Xfrac (K := K) (17 : Fin 24) := by
        simp [xLow, yC, show low26Col 3 13 = 18 by decide, show idxC 18 = some 17 by decide]
      rw [h13, Xfrac, fracDeriv_algebraMap, pderiv_X]; simp
    · intro r _ hr13
      by_cases hr7 : r = 7
      · subst hr7
        have h7 : xLow 3 7 = y12 := by simp [xLow, yC, show low26Col 3 7 = 10 by decide, show idxC 10 = none by decide]
        rw [h7, hfd_y12_zero 17 (by decide) (hfd_z1_zero 17 (fun s ↦ by fin_cases s <;> decide)), mul_zero]
      · have hopt : ∃ j : Fin 24, idxC (low26Col 3 r) = some j ∧ j ≠ 17 := by
          fin_cases r <;> first | exact (hr7 rfl).elim | exact (hr13 rfl).elim | decide
        obtain ⟨j, hj, hne⟩ := hopt
        simp [xLow, yC, hj, Xfrac, fracDeriv_algebraMap, pderiv_X, Pi.single_eq_of_ne hne]
    · intro h; exact (h (Finset.mem_univ 13)).elim
  have hfd_z2_17 : fracDeriv (17 : Fin 24) (zC 2) = evalTauDeriv Q 13 (xLow 2) := by
    rw [fracDeriv_tau_aeval Q (xLow 2) hA2_ne 17, Finset.sum_eq_single 13]
    · have h13 : xLow 2 13 = Xfrac (K := K) (17 : Fin 24) := by
        simp [xLow, yC, show low26Col 2 13 = 18 by decide, show idxC 18 = some 17 by decide]
      rw [h13, Xfrac, fracDeriv_algebraMap, pderiv_X]; simp
    · intro r _ hr13
      by_cases hr11 : r = 11
      · subst hr11
        have h11 : xLow 2 11 = y134 := by
          simp [xLow, yC, show low26Col 2 11 = 24 by decide, show idxC 24 = none by decide]
        have h17_y134 : fracDeriv (17 : Fin 24) y134 = 0 := by
          have hsum := evalTauDeriv_mul_fracDeriv_of_linear Q (xLow 0) H3 hA0_ne hlin0 17
          have h17_z1 : fracDeriv (17 : Fin 24) z1 = 0 := hfd_z1_zero 17 (fun s ↦ by fin_cases s <;> decide)
          have h17_H3 : fracDeriv (17 : Fin 24) H3 = 0 := by rw [hfd_H3 17, h17_z1]; simp
          have h17_y12 : fracDeriv (17 : Fin 24) y12 = 0 := hfd_y12_zero 17 (by decide) h17_z1
          rw [h17_H3, Finset.sum_eq_single 12] at hsum
          · rw [show xLow 0 12 = y134 by simp [hxLow0_eq]] at hsum
            exact (mul_eq_zero.mp hsum).resolve_left (ht0 12)
          · intro s _ hs12
            by_cases hs10 : s = 10
            · subst hs10; simp [hxLow0_eq, u0Pre, h17_y12]
            · have hopt : ∃ j : Fin 24, idxC (low26Col 0 s) = some j ∧ j ≠ 17 := by
                fin_cases s <;> first | exact (hs10 rfl).elim | exact (hs12 rfl).elim | decide
              obtain ⟨j, hj, hne⟩ := hopt
              simp [xLow, yC, hj, Xfrac, fracDeriv_algebraMap, pderiv_X, Pi.single_eq_of_ne hne]
          · intro h; exact (h (Finset.mem_univ 12)).elim
        rw [h11, h17_y134, mul_zero]
      · have hopt : ∃ j : Fin 24, idxC (low26Col 2 r) = some j ∧ j ≠ 17 := by
          fin_cases r <;> first | exact (hr11 rfl).elim | exact (hr13 rfl).elim | decide
        obtain ⟨j, hj, hne⟩ := hopt
        simp [xLow, yC, hj, Xfrac, fracDeriv_algebraMap, pderiv_X, Pi.single_eq_of_ne hne]
    · intro h; exact (h (Finset.mem_univ 13)).elim
  have hfd_z4_zero (v : Fin 24) (hv4 : ∀ r : Fin 15, r ≠ 7 → idxC (low26Col 4 r) ≠ some v)
      (hvy12 : fracDeriv v y12 = 0) : fracDeriv v (zC 4) = 0 := by
    rw [fracDeriv_tau_aeval Q (xLow 4) hA4_ne v]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases hr7 : r = 7
    · subst hr7
      rw [show xLow 4 7 = y12 by simp [xLow, yC, show low26Col 4 7 = 10 by decide, show idxC 10 = none by decide],
        hvy12, mul_zero]
    · have hopt : ∃ j : Fin 24, idxC (low26Col 4 r) = some j := by
        fin_cases r <;> first | exact (hr7 rfl).elim | decide
      obtain ⟨j, hj⟩ := hopt
      have hne : j ≠ v := fun h ↦ hv4 r hr7 (h ▸ hj)
      simp [xLow, yC, hj, Xfrac, fracDeriv_algebraMap, pderiv_X, Pi.single_eq_of_ne hne]
  have hfd_z4_single (r0 : Fin 15) (hr0 : r0 ≠ 7) (v : Fin 24) (hv : idxC (low26Col 4 r0) = some v)
      (hvy12 : fracDeriv v y12 = 0) : fracDeriv v (zC 4) = evalTauDeriv Q r0 (xLow 4) := by
    rw [fracDeriv_tau_aeval Q (xLow 4) hA4_ne v, Finset.sum_eq_single r0]
    · simp [xLow, yC, hv, Xfrac, fracDeriv_algebraMap, pderiv_X]
    · intro r _ hrr0
      by_cases hr7 : r = 7
      · subst hr7
        rw [show xLow 4 7 = y12 by simp [xLow, yC, show low26Col 4 7 = 10 by decide, show idxC 10 = none by decide],
          hvy12, mul_zero]
      · have hopt : ∃ j : Fin 24, idxC (low26Col 4 r) = some j := by
          fin_cases r <;> first | exact (hr7 rfl).elim | decide
        obtain ⟨j, hj⟩ := hopt
        have hne : j ≠ v := by
          intro h; apply hrr0
          have hc : low26Col 4 r = low26Col 4 r0 := by
            have := idxC_spec (low26Col 4 r); have := idxC_spec (low26Col 4 r0)
            rcases idxC_spec (low26Col 4 r) with ⟨_, h1⟩ | ⟨_, h1⟩ | ⟨j1, hj1, hf1⟩
            · simp [hj] at h1
            · simp [hj] at h1
            · rcases idxC_spec (low26Col 4 r0) with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨j2, hj2, hf2⟩
              · simp [hv] at h2
              · simp [hv] at h2
              · have hj12 : j1 = j2 := Option.some.inj (hj1.symm.trans (hj.trans ((h.trans rfl) ▸ hv.symm.trans hj2)))
                rw [← hf1, ← hf2, hj12]
          exact low26Col4_inj hc
        simp [xLow, yC, hj, Xfrac, fracDeriv_algebraMap, pderiv_X, Pi.single_eq_of_ne hne]
    · intro h; exact (h (Finset.mem_univ r0)).elim
  have hfd_y134_zero (v : Fin 24) (hv0 : ∀ r : Fin 15, r ≠ 10 → r ≠ 12 → idxC (low26Col 0 r) ≠ some v)
      (hvy12 : fracDeriv v y12 = 0) (hvH3 : fracDeriv v H3 = 0) : fracDeriv v y134 = 0 := by
    have hsum := evalTauDeriv_mul_fracDeriv_of_linear Q (xLow 0) H3 hA0_ne hlin0 v
    rw [hvH3, Finset.sum_eq_single 12] at hsum
    · rw [show xLow 0 12 = y134 by simp [hxLow0_eq]] at hsum
      exact (mul_eq_zero.mp hsum).resolve_left (ht0 12)
    · intro r _ hr12
      by_cases hr10 : r = 10
      · subst hr10; simp [hxLow0_eq, u0Pre, hvy12]
      · have hopt : ∃ j : Fin 24, idxC (low26Col 0 r) = some j := by
          fin_cases r <;> first | exact (hr10 rfl).elim | exact (hr12 rfl).elim | decide
        obtain ⟨j, hj⟩ := hopt
        have hne : j ≠ v := fun h ↦ hv0 r hr10 hr12 (h ▸ hj)
        simp [xLow, yC, hj, Xfrac, fracDeriv_algebraMap, pderiv_X, Pi.single_eq_of_ne hne]
    · intro h; exact (h (Finset.mem_univ 12)).elim
  -- Prove rank 14 of `Ψ₂|𝒞` (slots `r ≠ 11`) and `Ψ₃|𝒞` (slots `r ≠ 11`) uniformly across the 3 pivot cases!
  let psi2 := upperFaceCoord (K := K) Q yC 2
  let psi3 := upperFaceCoord (K := K) Q yC 3
  have hpsi2_rank14 : ∀ F : MvPolynomial (Fin 14) K,
      aeval (fun i : Fin 14 ↦ psi2 ((11 : Fin 15).succAbove i)) F = 0 → F = 0 := by
    let u2_14 : Fin 14 → FractionRing (MvPolynomial (Fin 24) K) := fun i ↦ psi2 ((11 : Fin 15).succAbove i)
    -- 10 free direct coords of `Ψ₂`: indices `![0, 1, 3, 4, 5, 6, 7, 8, 9, 10]` in `Fin 14`,
    -- columns `![3, 7, 12, 13, 23, 22, 21, 19, 18, 15]` in `Fin 24`!
    -- Remaining 4 indices in `Fin 14`: `2 (y12)`, `11 (z₁)`, `12 (z₃)`, `13 (z₄)`!
    have hfree10 : ∀ (i : Fin 10),
        u2_14 ((![0, 1, 3, 4, 5, 6, 7, 8, 9, 10] : Fin 10 → Fin 14) i) =
          Xfrac (K := K) ((![3, 7, 12, 13, 23, 22, 21, 19, 18, 15] : Fin 10 → Fin 24) i) := by
      intro i; fin_cases i <;> rfl
    have hu2_2 : u2_14 2 = y12 := by
      simp only [u2_14, psi2, upperFaceCoord, show ((11 : Fin 15).succAbove 2).1 < 11 by decide, ↓reduceDIte]
      rfl
    have hu2_11 : u2_14 11 = z1 := by
      simp only [u2_14, psi2, upperFaceCoord, show ¬ (((11 : Fin 15).succAbove 11).1 < 11) by decide, ↓reduceDIte]
      exact (hzC_eq 1).trans hzC1_eq
    have hu2_12 : u2_14 12 = zC 3 := by
      simp only [u2_14, psi2, upperFaceCoord, show ¬ (((11 : Fin 15).succAbove 12).1 < 11) by decide, ↓reduceDIte]
      exact hzC_eq 3
    have hu2_13 : u2_14 13 = zC 4 := by
      simp only [u2_14, psi2, upperFaceCoord, show ¬ (((11 : Fin 15).succAbove 13).1 < 11) by decide, ↓reduceDIte]
      exact hzC_eq 4
    rcases hpivot with ht4_10 | ht4_2 | ⟨ht4_1, hy12_5⟩
    · -- Pivot `v = 6` (`y01`, slot 10 of `X^(4)`): order `(free10, z₁, y12, z₄, z₃)` vs `(free10, 20, 10, 6, 17)`!
      let p : Fin 14 → Fin 14 := ![0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 2, 13, 12]
      let c : Fin 14 → Fin 24 := ![3, 7, 12, 13, 23, 22, 21, 19, 18, 15, 20, 10, 6, 17]
      have hp_inj : Function.Injective p := by decide
      have hc_inj : Function.Injective c := by decide
      have hpc (i : Fin 14) (hi10 : i.1 < 10) : u2_14 (p i) = Xfrac (K := K) (c i) := by
        rw [show p i = (![0, 1, 3, 4, 5, 6, 7, 8, 9, 10] : Fin 10 → Fin 14) ⟨i.1, hi10⟩ by
              fin_cases i <;> first | (dsimp only at hi10; omega) | rfl,
            show c i = (![3, 7, 12, 13, 23, 22, 21, 19, 18, 15] : Fin 10 → Fin 24) ⟨i.1, hi10⟩ by
              fin_cases i <;> first | (dsimp only at hi10; omega) | rfl]
        exact hfree10 ⟨i.1, hi10⟩
      let J : Matrix (Fin 14) (Fin 14) (FractionRing (MvPolynomial (Fin 24) K)) :=
        Matrix.of fun i j ↦ fracDeriv (c j) (u2_14 (p i))
      have htri : J.BlockTriangular OrderDual.toDual := by
        intro i j hij; have hlt : i < j := hij
        by_cases hi10 : i.1 < 10
        · have hu : u2_14 (p i) = Xfrac (K := K) (c i) := hpc i hi10
          simp only [J, Matrix.of_apply, hu, Xfrac, fracDeriv_algebraMap, pderiv_X]
          rw [Pi.single_eq_of_ne (hc_inj.ne (ne_of_lt hlt)), map_zero]
        · have hic : i = 10 ∨ i = 11 ∨ i = 12 := by have := j.isLt; omega
          rcases hic with rfl | rfl | rfl
          · have hjc : j = 11 ∨ j = 12 ∨ j = 13 := by omega
            rw [show J 10 j = fracDeriv (c j) (u2_14 11) from rfl, hu2_11]
            exact hfd_z1_zero (c j) fun r ↦ by rcases hjc with rfl | rfl | rfl <;> (fin_cases r <;> decide)
          · have hjc : j = 12 ∨ j = 13 := by omega
            rw [show J 11 j = fracDeriv (c j) (u2_14 2) from rfl, hu2_2]
            rcases hjc with rfl | rfl
            · exact hfd_y12_zero 6 (by decide) (hfd_z1_zero 6 (fun r ↦ by fin_cases r <;> decide))
            · exact hfd_y12_zero 17 (by decide) (hfd_z1_zero 17 (fun r ↦ by fin_cases r <;> decide))
          · have hj : j = 13 := by ext; omega
            subst hj
            rw [show J 12 13 = fracDeriv (17 : Fin 24) (u2_14 13) from rfl, hu2_13]
            exact hfd_z4_zero 17 (fun r hr ↦ by fin_cases r <;> first | exact (hr rfl).elim | decide)
              (hfd_y12_zero 17 (by decide) (hfd_z1_zero 17 (fun r ↦ by fin_cases r <;> decide)))
      have hdet : J.det ≠ 0 := by
        rw [Matrix.det_of_isLowerTriangular J htri]
        refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
        by_cases hi10 : i.1 < 10
        · have hu : u2_14 (p i) = Xfrac (K := K) (c i) := hpc i hi10
          simp [J, hu, Xfrac, fracDeriv_algebraMap, pderiv_X]
        · have hic : i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
          rcases hic with rfl | rfl | rfl | rfl
          · rw [show J 10 10 = fracDeriv (20 : Fin 24) (u2_14 11) from rfl, hu2_11, hfd_z1_single 12 20 (by decide)]
            exact ht1 12
          · rw [show J 11 11 = fracDeriv (10 : Fin 24) (u2_14 2) from rfl, hu2_2]; exact hfd10_y12
          · rw [show J 12 12 = fracDeriv (6 : Fin 24) (u2_14 13) from rfl, hu2_13,
              hfd_z4_single 10 (by decide) 6 (by decide)
                (hfd_y12_zero 6 (by decide) (hfd_z1_zero 6 (fun r ↦ by fin_cases r <;> decide)))]
            exact ht4_10
          · rw [show J 13 13 = fracDeriv (17 : Fin 24) (u2_14 12) from rfl, hu2_12, hfd_z3_17]; exact ht3 13
      intro F hF
      let e14 : Fin 14 ≃ Fin 14 := Equiv.ofBijective p ((Finite.injective_iff_bijective).mp hp_inj)
      have hF' : aeval (u2_14 ∘ p) (rename e14.symm F) = 0 := by
        rw [aeval_rename]
        have hc : (u2_14 ∘ p) ∘ e14.symm = u2_14 := funext fun r ↦ congrArg u2_14 (e14.apply_symm_apply r)
        rw [hc]; exact hF
      have h0 := algIndep_of_jacobian_det_ne_zero (u2_14 ∘ p) c hdet _ hF'
      exact rename_injective e14.symm e14.symm.injective (h0.trans (map_zero _).symm)
    · -- Pivot `v = 2` (`y1`, slot 2 of `X^(4)`): order `(free10, z₁, y12, z₄, z₃)` vs `(free10, 20, 10, 2, 17)`!
      let p : Fin 14 → Fin 14 := ![0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11, 2, 13, 12]
      let c : Fin 14 → Fin 24 := ![3, 7, 12, 13, 23, 22, 21, 19, 18, 15, 20, 10, 2, 17]
      have hp_inj : Function.Injective p := by decide
      have hc_inj : Function.Injective c := by decide
      have hpc (i : Fin 14) (hi10 : i.1 < 10) : u2_14 (p i) = Xfrac (K := K) (c i) := by
        rw [show p i = (![0, 1, 3, 4, 5, 6, 7, 8, 9, 10] : Fin 10 → Fin 14) ⟨i.1, hi10⟩ by
              fin_cases i <;> first | (dsimp only at hi10; omega) | rfl,
            show c i = (![3, 7, 12, 13, 23, 22, 21, 19, 18, 15] : Fin 10 → Fin 24) ⟨i.1, hi10⟩ by
              fin_cases i <;> first | (dsimp only at hi10; omega) | rfl]
        exact hfree10 ⟨i.1, hi10⟩
      let J : Matrix (Fin 14) (Fin 14) (FractionRing (MvPolynomial (Fin 24) K)) :=
        Matrix.of fun i j ↦ fracDeriv (c j) (u2_14 (p i))
      have htri : J.BlockTriangular OrderDual.toDual := by
        intro i j hij; have hlt : i < j := hij
        by_cases hi10 : i.1 < 10
        · have hu : u2_14 (p i) = Xfrac (K := K) (c i) := hpc i hi10
          simp only [J, Matrix.of_apply, hu, Xfrac, fracDeriv_algebraMap, pderiv_X]
          rw [Pi.single_eq_of_ne (hc_inj.ne (ne_of_lt hlt)), map_zero]
        · have hic : i = 10 ∨ i = 11 ∨ i = 12 := by have := j.isLt; omega
          rcases hic with rfl | rfl | rfl
          · have hjc : j = 11 ∨ j = 12 ∨ j = 13 := by omega
            rw [show J 10 j = fracDeriv (c j) (u2_14 11) from rfl, hu2_11]
            exact hfd_z1_zero (c j) fun r ↦ by rcases hjc with rfl | rfl | rfl <;> (fin_cases r <;> decide)
          · have hjc : j = 12 ∨ j = 13 := by omega
            rw [show J 11 j = fracDeriv (c j) (u2_14 2) from rfl, hu2_2]
            rcases hjc with rfl | rfl
            · exact hfd_y12_zero 2 (by decide) (hfd_z1_zero 2 (fun r ↦ by fin_cases r <;> decide))
            · exact hfd_y12_zero 17 (by decide) (hfd_z1_zero 17 (fun r ↦ by fin_cases r <;> decide))
          · have hj : j = 13 := by ext; omega
            subst hj
            rw [show J 12 13 = fracDeriv (17 : Fin 24) (u2_14 13) from rfl, hu2_13]
            exact hfd_z4_zero 17 (fun r hr ↦ by fin_cases r <;> first | exact (hr rfl).elim | decide)
              (hfd_y12_zero 17 (by decide) (hfd_z1_zero 17 (fun r ↦ by fin_cases r <;> decide)))
      have hdet : J.det ≠ 0 := by
        rw [Matrix.det_of_isLowerTriangular J htri]
        refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
        by_cases hi10 : i.1 < 10
        · have hu : u2_14 (p i) = Xfrac (K := K) (c i) := hpc i hi10
          simp [J, hu, Xfrac, fracDeriv_algebraMap, pderiv_X]
        · have hic : i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
          rcases hic with rfl | rfl | rfl | rfl
          · rw [show J 10 10 = fracDeriv (20 : Fin 24) (u2_14 11) from rfl, hu2_11, hfd_z1_single 12 20 (by decide)]
            exact ht1 12
          · rw [show J 11 11 = fracDeriv (10 : Fin 24) (u2_14 2) from rfl, hu2_2]; exact hfd10_y12
          · rw [show J 12 12 = fracDeriv (2 : Fin 24) (u2_14 13) from rfl, hu2_13,
              hfd_z4_single 2 (by decide) 2 (by decide)
                (hfd_y12_zero 2 (by decide) (hfd_z1_zero 2 (fun r ↦ by fin_cases r <;> decide)))]
            exact ht4_2
          · rw [show J 13 13 = fracDeriv (17 : Fin 24) (u2_14 12) from rfl, hu2_12, hfd_z3_17]; exact ht3 13
      intro F hF
      let e14 : Fin 14 ≃ Fin 14 := Equiv.ofBijective p ((Finite.injective_iff_bijective).mp hp_inj)
      have hF' : aeval (u2_14 ∘ p) (rename e14.symm F) = 0 := by
        rw [aeval_rename]
        have hc : (u2_14 ∘ p) ∘ e14.symm = u2_14 := funext fun r ↦ congrArg u2_14 (e14.apply_symm_apply r)
        rw [hc]; exact hF
      have h0 := algIndep_of_jacobian_det_ne_zero (u2_14 ∘ p) c hdet _ hF'
      exact rename_injective e14.symm e14.symm.injective (h0.trans (map_zero _).symm)
    · -- Pivot `v = 1` (`y0`, slot 1 of `X^(4)`), with `hy12_5`: order `(free10, y12, z₄, z₁, z₃)` vs `(free10, 10, 1, 20, 17)`!
      let p : Fin 14 → Fin 14 := ![0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 2, 13, 11, 12]
      let c : Fin 14 → Fin 24 := ![3, 7, 12, 13, 23, 22, 21, 19, 18, 15, 10, 1, 20, 17]
      have hp_inj : Function.Injective p := by decide
      have hc_inj : Function.Injective c := by decide
      have hpc (i : Fin 14) (hi10 : i.1 < 10) : u2_14 (p i) = Xfrac (K := K) (c i) := by
        rw [show p i = (![0, 1, 3, 4, 5, 6, 7, 8, 9, 10] : Fin 10 → Fin 14) ⟨i.1, hi10⟩ by
              fin_cases i <;> first | (dsimp only at hi10; omega) | rfl,
            show c i = (![3, 7, 12, 13, 23, 22, 21, 19, 18, 15] : Fin 10 → Fin 24) ⟨i.1, hi10⟩ by
              fin_cases i <;> first | (dsimp only at hi10; omega) | rfl]
        exact hfree10 ⟨i.1, hi10⟩
      let J : Matrix (Fin 14) (Fin 14) (FractionRing (MvPolynomial (Fin 24) K)) :=
        Matrix.of fun i j ↦ fracDeriv (c j) (u2_14 (p i))
      have htri : J.BlockTriangular OrderDual.toDual := by
        intro i j hij; have hlt : i < j := hij
        by_cases hi10 : i.1 < 10
        · have hu : u2_14 (p i) = Xfrac (K := K) (c i) := hpc i hi10
          simp only [J, Matrix.of_apply, hu, Xfrac, fracDeriv_algebraMap, pderiv_X]
          rw [Pi.single_eq_of_ne (hc_inj.ne (ne_of_lt hlt)), map_zero]
        · have hic : i = 10 ∨ i = 11 ∨ i = 12 := by have := j.isLt; omega
          rcases hic with rfl | rfl | rfl
          · have hjc : j = 11 ∨ j = 12 ∨ j = 13 := by omega
            rw [show J 10 j = fracDeriv (c j) (u2_14 2) from rfl, hu2_2]
            exact hy12_5 (c j) (by rcases hjc with rfl | rfl | rfl <;> decide)
          · have hjc : j = 12 ∨ j = 13 := by omega
            rw [show J 11 j = fracDeriv (c j) (u2_14 13) from rfl, hu2_13]
            exact hfd_z4_zero (c j)
              (fun r hr ↦ by rcases hjc with rfl | rfl <;> (fin_cases r <;> first | exact (hr rfl).elim | decide))
              (hy12_5 (c j) (by rcases hjc with rfl | rfl <;> decide))
          · have hj : j = 13 := by ext; omega
            subst hj
            rw [show J 12 13 = fracDeriv (17 : Fin 24) (u2_14 11) from rfl, hu2_11]
            exact hfd_z1_zero 17 (fun r ↦ by fin_cases r <;> decide)
      have hdet : J.det ≠ 0 := by
        rw [Matrix.det_of_isLowerTriangular J htri]
        refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
        by_cases hi10 : i.1 < 10
        · have hu : u2_14 (p i) = Xfrac (K := K) (c i) := hpc i hi10
          simp [J, hu, Xfrac, fracDeriv_algebraMap, pderiv_X]
        · have hic : i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
          rcases hic with rfl | rfl | rfl | rfl
          · rw [show J 10 10 = fracDeriv (10 : Fin 24) (u2_14 2) from rfl, hu2_2]; exact hfd10_y12
          · rw [show J 11 11 = fracDeriv (1 : Fin 24) (u2_14 13) from rfl, hu2_13,
              hfd_z4_single 1 (by decide) 1 (by decide) (hy12_5 1 (by decide))]
            exact ht4_1
          · rw [show J 12 12 = fracDeriv (20 : Fin 24) (u2_14 11) from rfl, hu2_11, hfd_z1_single 12 20 (by decide)]
            exact ht1 12
          · rw [show J 13 13 = fracDeriv (17 : Fin 24) (u2_14 12) from rfl, hu2_12, hfd_z3_17]; exact ht3 13
      intro F hF
      let e14 : Fin 14 ≃ Fin 14 := Equiv.ofBijective p ((Finite.injective_iff_bijective).mp hp_inj)
      have hF' : aeval (u2_14 ∘ p) (rename e14.symm F) = 0 := by
        rw [aeval_rename]
        have hc : (u2_14 ∘ p) ∘ e14.symm = u2_14 := funext fun r ↦ congrArg u2_14 (e14.apply_symm_apply r)
        rw [hc]; exact hF
      have h0 := algIndep_of_jacobian_det_ne_zero (u2_14 ∘ p) c hdet _ hF'
      exact rename_injective e14.symm e14.symm.injective (h0.trans (map_zero _).symm)
  have hpsi3_rank14 : ∀ F : MvPolynomial (Fin 14) K,
      aeval (fun i : Fin 14 ↦ psi3 ((11 : Fin 15).succAbove i)) F = 0 → F = 0 := by
    let u3_14 : Fin 14 → FractionRing (MvPolynomial (Fin 24) K) := fun i ↦ psi3 ((11 : Fin 15).succAbove i)
    -- 10 free direct coords of `Ψ₃`: indices `![0, 1, 2, 3, 4, 5, 7, 8, 9, 10]` in `Fin 14` (omitting `6 = y134`),
    -- columns `![4, 8, 10, 12, 14, 23, 21, 20, 18, 16]` in `Fin 24`!
    -- Remaining 4 indices in `Fin 14`: `6 (y134)`, `11 (z₁)`, `12 (z₂)`, `13 (z₄)`!
    have hfree10 : ∀ (i : Fin 10),
        u3_14 ((![0, 1, 2, 3, 4, 5, 7, 8, 9, 10] : Fin 10 → Fin 14) i) =
          Xfrac (K := K) ((![4, 8, 10, 12, 14, 23, 21, 20, 18, 16] : Fin 10 → Fin 24) i) := by
      intro i; fin_cases i <;> rfl
    have hu3_6 : u3_14 6 = y134 := by
      simp only [u3_14, psi3, upperFaceCoord, show ((11 : Fin 15).succAbove 6).1 < 11 by decide, ↓reduceDIte]
      rfl
    have hu3_11 : u3_14 11 = z1 := by
      simp only [u3_14, psi3, upperFaceCoord, show ¬ (((11 : Fin 15).succAbove 11).1 < 11) by decide, ↓reduceDIte]
      exact (hzC_eq 1).trans hzC1_eq
    have hu3_12 : u3_14 12 = zC 2 := by
      simp only [u3_14, psi3, upperFaceCoord, show ¬ (((11 : Fin 15).succAbove 12).1 < 11) by decide, ↓reduceDIte]
      exact hzC_eq 2
    have hu3_13 : u3_14 13 = zC 4 := by
      simp only [u3_14, psi3, upperFaceCoord, show ¬ (((11 : Fin 15).succAbove 13).1 < 11) by decide, ↓reduceDIte]
      exact hzC_eq 4
    rcases hpivot with ht4_10 | ht4_2 | ⟨ht4_1, hy12_5⟩
    · -- Pivot `v = 6` (`y01`): order `(free10, z₁, z₄, y134, z₂)` vs `(free10, 19, 6, 22, 17)`!
      let p : Fin 14 → Fin 14 := ![0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 6, 12]
      let c : Fin 14 → Fin 24 := ![4, 8, 10, 12, 14, 23, 21, 20, 18, 16, 19, 6, 22, 17]
      have hp_inj : Function.Injective p := by decide
      have hc_inj : Function.Injective c := by decide
      have hpc (i : Fin 14) (hi10 : i.1 < 10) : u3_14 (p i) = Xfrac (K := K) (c i) := by
        rw [show p i = (![0, 1, 2, 3, 4, 5, 7, 8, 9, 10] : Fin 10 → Fin 14) ⟨i.1, hi10⟩ by
              fin_cases i <;> first | (dsimp only at hi10; omega) | rfl,
            show c i = (![4, 8, 10, 12, 14, 23, 21, 20, 18, 16] : Fin 10 → Fin 24) ⟨i.1, hi10⟩ by
              fin_cases i <;> first | (dsimp only at hi10; omega) | rfl]
        exact hfree10 ⟨i.1, hi10⟩
      let J : Matrix (Fin 14) (Fin 14) (FractionRing (MvPolynomial (Fin 24) K)) :=
        Matrix.of fun i j ↦ fracDeriv (c j) (u3_14 (p i))
      have htri : J.BlockTriangular OrderDual.toDual := by
        intro i j hij; have hlt : i < j := hij
        by_cases hi10 : i.1 < 10
        · have hu : u3_14 (p i) = Xfrac (K := K) (c i) := hpc i hi10
          simp only [J, Matrix.of_apply, hu, Xfrac, fracDeriv_algebraMap, pderiv_X]
          rw [Pi.single_eq_of_ne (hc_inj.ne (ne_of_lt hlt)), map_zero]
        · have hic : i = 10 ∨ i = 11 ∨ i = 12 := by have := j.isLt; omega
          rcases hic with rfl | rfl | rfl
          · have hjc : j = 11 ∨ j = 12 ∨ j = 13 := by omega
            rw [show J 10 j = fracDeriv (c j) (u3_14 11) from rfl, hu3_11]
            exact hfd_z1_zero (c j) fun r ↦ by rcases hjc with rfl | rfl | rfl <;> (fin_cases r <;> decide)
          · have hjc : j = 12 ∨ j = 13 := by omega
            rw [show J 11 j = fracDeriv (c j) (u3_14 13) from rfl, hu3_13]
            rcases hjc with rfl | rfl
            · exact hfd_z4_zero 22 (fun r hr ↦ by fin_cases r <;> first | exact (hr rfl).elim | decide) hfd22_y12
            · exact hfd_z4_zero 17 (fun r hr ↦ by fin_cases r <;> first | exact (hr rfl).elim | decide)
                (hfd_y12_zero 17 (by decide) (hfd_z1_zero 17 (fun r ↦ by fin_cases r <;> decide)))
          · have hj : j = 13 := by ext; omega
            subst hj
            rw [show J 12 13 = fracDeriv (17 : Fin 24) (u3_14 6) from rfl, hu3_6]
            have h17_z1 := hfd_z1_zero 17 (fun r ↦ by fin_cases r <;> decide)
            exact hfd_y134_zero 17
              (fun r h10 h12 ↦ by fin_cases r <;> first | exact (h10 rfl).elim | exact (h12 rfl).elim | decide)
              (hfd_y12_zero 17 (by decide) h17_z1) (by rw [hfd_H3 17, h17_z1]; simp)
      have hdet : J.det ≠ 0 := by
        rw [Matrix.det_of_isLowerTriangular J htri]
        refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
        by_cases hi10 : i.1 < 10
        · have hu : u3_14 (p i) = Xfrac (K := K) (c i) := hpc i hi10
          simp [J, hu, Xfrac, fracDeriv_algebraMap, pderiv_X]
        · have hic : i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
          rcases hic with rfl | rfl | rfl | rfl
          · rw [show J 10 10 = fracDeriv (19 : Fin 24) (u3_14 11) from rfl, hu3_11, hfd_z1_single 13 19 (by decide)]
            exact ht1 13
          · rw [show J 11 11 = fracDeriv (6 : Fin 24) (u3_14 13) from rfl, hu3_13,
              hfd_z4_single 10 (by decide) 6 (by decide)
                (hfd_y12_zero 6 (by decide) (hfd_z1_zero 6 (fun r ↦ by fin_cases r <;> decide)))]
            exact ht4_10
          · rw [show J 12 12 = fracDeriv (22 : Fin 24) (u3_14 6) from rfl, hu3_6]; exact hfd22_y134
          · rw [show J 13 13 = fracDeriv (17 : Fin 24) (u3_14 12) from rfl, hu3_12, hfd_z2_17]; exact ht2 13
      intro F hF
      let e14 : Fin 14 ≃ Fin 14 := Equiv.ofBijective p ((Finite.injective_iff_bijective).mp hp_inj)
      have hF' : aeval (u3_14 ∘ p) (rename e14.symm F) = 0 := by
        rw [aeval_rename]
        have hc : (u3_14 ∘ p) ∘ e14.symm = u3_14 := funext fun r ↦ congrArg u3_14 (e14.apply_symm_apply r)
        rw [hc]; exact hF
      have h0 := algIndep_of_jacobian_det_ne_zero (u3_14 ∘ p) c hdet _ hF'
      exact rename_injective e14.symm e14.symm.injective (h0.trans (map_zero _).symm)
    · -- Pivot `v = 2` (`y1`): order `(free10, z₁, z₄, y134, z₂)` vs `(free10, 19, 2, 22, 17)`!
      let p : Fin 14 → Fin 14 := ![0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13, 6, 12]
      let c : Fin 14 → Fin 24 := ![4, 8, 10, 12, 14, 23, 21, 20, 18, 16, 19, 2, 22, 17]
      have hp_inj : Function.Injective p := by decide
      have hc_inj : Function.Injective c := by decide
      have hpc (i : Fin 14) (hi10 : i.1 < 10) : u3_14 (p i) = Xfrac (K := K) (c i) := by
        rw [show p i = (![0, 1, 2, 3, 4, 5, 7, 8, 9, 10] : Fin 10 → Fin 14) ⟨i.1, hi10⟩ by
              fin_cases i <;> first | (dsimp only at hi10; omega) | rfl,
            show c i = (![4, 8, 10, 12, 14, 23, 21, 20, 18, 16] : Fin 10 → Fin 24) ⟨i.1, hi10⟩ by
              fin_cases i <;> first | (dsimp only at hi10; omega) | rfl]
        exact hfree10 ⟨i.1, hi10⟩
      let J : Matrix (Fin 14) (Fin 14) (FractionRing (MvPolynomial (Fin 24) K)) :=
        Matrix.of fun i j ↦ fracDeriv (c j) (u3_14 (p i))
      have htri : J.BlockTriangular OrderDual.toDual := by
        intro i j hij; have hlt : i < j := hij
        by_cases hi10 : i.1 < 10
        · have hu : u3_14 (p i) = Xfrac (K := K) (c i) := hpc i hi10
          simp only [J, Matrix.of_apply, hu, Xfrac, fracDeriv_algebraMap, pderiv_X]
          rw [Pi.single_eq_of_ne (hc_inj.ne (ne_of_lt hlt)), map_zero]
        · have hic : i = 10 ∨ i = 11 ∨ i = 12 := by have := j.isLt; omega
          rcases hic with rfl | rfl | rfl
          · have hjc : j = 11 ∨ j = 12 ∨ j = 13 := by omega
            rw [show J 10 j = fracDeriv (c j) (u3_14 11) from rfl, hu3_11]
            exact hfd_z1_zero (c j) fun r ↦ by rcases hjc with rfl | rfl | rfl <;> (fin_cases r <;> decide)
          · have hjc : j = 12 ∨ j = 13 := by omega
            rw [show J 11 j = fracDeriv (c j) (u3_14 13) from rfl, hu3_13]
            rcases hjc with rfl | rfl
            · exact hfd_z4_zero 22 (fun r hr ↦ by fin_cases r <;> first | exact (hr rfl).elim | decide) hfd22_y12
            · exact hfd_z4_zero 17 (fun r hr ↦ by fin_cases r <;> first | exact (hr rfl).elim | decide)
                (hfd_y12_zero 17 (by decide) (hfd_z1_zero 17 (fun r ↦ by fin_cases r <;> decide)))
          · have hj : j = 13 := by ext; omega
            subst hj
            rw [show J 12 13 = fracDeriv (17 : Fin 24) (u3_14 6) from rfl, hu3_6]
            have h17_z1 := hfd_z1_zero 17 (fun r ↦ by fin_cases r <;> decide)
            exact hfd_y134_zero 17
              (fun r h10 h12 ↦ by fin_cases r <;> first | exact (h10 rfl).elim | exact (h12 rfl).elim | decide)
              (hfd_y12_zero 17 (by decide) h17_z1) (by rw [hfd_H3 17, h17_z1]; simp)
      have hdet : J.det ≠ 0 := by
        rw [Matrix.det_of_isLowerTriangular J htri]
        refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
        by_cases hi10 : i.1 < 10
        · have hu : u3_14 (p i) = Xfrac (K := K) (c i) := hpc i hi10
          simp [J, hu, Xfrac, fracDeriv_algebraMap, pderiv_X]
        · have hic : i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
          rcases hic with rfl | rfl | rfl | rfl
          · rw [show J 10 10 = fracDeriv (19 : Fin 24) (u3_14 11) from rfl, hu3_11, hfd_z1_single 13 19 (by decide)]
            exact ht1 13
          · rw [show J 11 11 = fracDeriv (2 : Fin 24) (u3_14 13) from rfl, hu3_13,
              hfd_z4_single 2 (by decide) 2 (by decide)
                (hfd_y12_zero 2 (by decide) (hfd_z1_zero 2 (fun r ↦ by fin_cases r <;> decide)))]
            exact ht4_2
          · rw [show J 12 12 = fracDeriv (22 : Fin 24) (u3_14 6) from rfl, hu3_6]; exact hfd22_y134
          · rw [show J 13 13 = fracDeriv (17 : Fin 24) (u3_14 12) from rfl, hu3_12, hfd_z2_17]; exact ht2 13
      intro F hF
      let e14 : Fin 14 ≃ Fin 14 := Equiv.ofBijective p ((Finite.injective_iff_bijective).mp hp_inj)
      have hF' : aeval (u3_14 ∘ p) (rename e14.symm F) = 0 := by
        rw [aeval_rename]
        have hc : (u3_14 ∘ p) ∘ e14.symm = u3_14 := funext fun r ↦ congrArg u3_14 (e14.apply_symm_apply r)
        rw [hc]; exact hF
      have h0 := algIndep_of_jacobian_det_ne_zero (u3_14 ∘ p) c hdet _ hF'
      exact rename_injective e14.symm e14.symm.injective (h0.trans (map_zero _).symm)
    · -- Pivot `v = 1` (`y0`), with `hy12_5`: order `(free10, z₄, z₁, y134, z₂)` vs `(free10, 1, 19, 22, 17)`!
      let p : Fin 14 → Fin 14 := ![0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 13, 11, 6, 12]
      let c : Fin 14 → Fin 24 := ![4, 8, 10, 12, 14, 23, 21, 20, 18, 16, 1, 19, 22, 17]
      have hp_inj : Function.Injective p := by decide
      have hc_inj : Function.Injective c := by decide
      have hpc (i : Fin 14) (hi10 : i.1 < 10) : u3_14 (p i) = Xfrac (K := K) (c i) := by
        rw [show p i = (![0, 1, 2, 3, 4, 5, 7, 8, 9, 10] : Fin 10 → Fin 14) ⟨i.1, hi10⟩ by
              fin_cases i <;> first | (dsimp only at hi10; omega) | rfl,
            show c i = (![4, 8, 10, 12, 14, 23, 21, 20, 18, 16] : Fin 10 → Fin 24) ⟨i.1, hi10⟩ by
              fin_cases i <;> first | (dsimp only at hi10; omega) | rfl]
        exact hfree10 ⟨i.1, hi10⟩
      let J : Matrix (Fin 14) (Fin 14) (FractionRing (MvPolynomial (Fin 24) K)) :=
        Matrix.of fun i j ↦ fracDeriv (c j) (u3_14 (p i))
      have htri : J.BlockTriangular OrderDual.toDual := by
        intro i j hij; have hlt : i < j := hij
        by_cases hi10 : i.1 < 10
        · have hu : u3_14 (p i) = Xfrac (K := K) (c i) := hpc i hi10
          simp only [J, Matrix.of_apply, hu, Xfrac, fracDeriv_algebraMap, pderiv_X]
          rw [Pi.single_eq_of_ne (hc_inj.ne (ne_of_lt hlt)), map_zero]
        · have hic : i = 10 ∨ i = 11 ∨ i = 12 := by have := j.isLt; omega
          rcases hic with rfl | rfl | rfl
          · have hjc : j = 11 ∨ j = 12 ∨ j = 13 := by omega
            rw [show J 10 j = fracDeriv (c j) (u3_14 13) from rfl, hu3_13]
            exact hfd_z4_zero (c j)
              (fun r hr ↦ by rcases hjc with rfl | rfl | rfl <;> (fin_cases r <;> first | exact (hr rfl).elim | decide))
              (hy12_5 (c j) (by rcases hjc with rfl | rfl | rfl <;> decide))
          · have hjc : j = 12 ∨ j = 13 := by omega
            rw [show J 11 j = fracDeriv (c j) (u3_14 11) from rfl, hu3_11]
            exact hfd_z1_zero (c j) fun r ↦ by rcases hjc with rfl | rfl <;> (fin_cases r <;> decide)
          · have hj : j = 13 := by ext; omega
            subst hj
            rw [show J 12 13 = fracDeriv (17 : Fin 24) (u3_14 6) from rfl, hu3_6]
            have h17_z1 := hfd_z1_zero 17 (fun r ↦ by fin_cases r <;> decide)
            exact hfd_y134_zero 17
              (fun r h10 h12 ↦ by fin_cases r <;> first | exact (h10 rfl).elim | exact (h12 rfl).elim | decide)
              (hfd_y12_zero 17 (by decide) h17_z1) (by rw [hfd_H3 17, h17_z1]; simp)
      have hdet : J.det ≠ 0 := by
        rw [Matrix.det_of_isLowerTriangular J htri]
        refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
        by_cases hi10 : i.1 < 10
        · have hu : u3_14 (p i) = Xfrac (K := K) (c i) := hpc i hi10
          simp [J, hu, Xfrac, fracDeriv_algebraMap, pderiv_X]
        · have hic : i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 := by omega
          rcases hic with rfl | rfl | rfl | rfl
          · rw [show J 10 10 = fracDeriv (1 : Fin 24) (u3_14 13) from rfl, hu3_13,
              hfd_z4_single 1 (by decide) 1 (by decide) (hy12_5 1 (by decide))]
            exact ht4_1
          · rw [show J 11 11 = fracDeriv (19 : Fin 24) (u3_14 11) from rfl, hu3_11, hfd_z1_single 13 19 (by decide)]
            exact ht1 13
          · rw [show J 12 12 = fracDeriv (22 : Fin 24) (u3_14 6) from rfl, hu3_6]; exact hfd22_y134
          · rw [show J 13 13 = fracDeriv (17 : Fin 24) (u3_14 12) from rfl, hu3_12, hfd_z2_17]; exact ht2 13
      intro F hF
      let e14 : Fin 14 ≃ Fin 14 := Equiv.ofBijective p ((Finite.injective_iff_bijective).mp hp_inj)
      have hF' : aeval (u3_14 ∘ p) (rename e14.symm F) = 0 := by
        rw [aeval_rename]
        have hc : (u3_14 ∘ p) ∘ e14.symm = u3_14 := funext fun r ↦ congrArg u3_14 (e14.apply_symm_apply r)
        rw [hc]; exact hF
      have h0 := algIndep_of_jacobian_det_ne_zero (u3_14 ∘ p) c hdet _ hF'
      exact rename_injective e14.symm e14.symm.injective (h0.trans (map_zero _).symm)
  -- ===========================================================================
  -- Step 7: Transfer `F3(y02, y012, z1) = tau(Ψ₂) = tau(Ψ₃) = F3(y03, y013, z1)` → contradict `hFs0`!
  -- ===========================================================================
  have hpsi2_l0 : psi2 11 = evalH RH SH (psi2 1) (psi2 2) (psi2 10) (psi2 12) := by
    have h11 : psi2 11 = H3 := by
      simp only [psi2, upperFaceCoord, show ¬ ((11 : Fin 15).1 < 11) by decide, ↓reduceDIte]
      exact (hzC_eq 0).trans hzC0_eq
    have h1 : psi2 1 = Xfrac (K := K) (7 : Fin 24) := rfl
    have h2 : psi2 2 = y12 := by
      simp only [psi2, upperFaceCoord, show (2 : Fin 15).1 < 11 by decide, ↓reduceDIte]
      rfl
    have h10 : psi2 10 = Xfrac (K := K) (15 : Fin 24) := rfl
    have h12 : psi2 12 = z1 := by
      simp only [psi2, upperFaceCoord, show ¬ ((12 : Fin 15).1 < 11) by decide, ↓reduceDIte]
      exact (hzC_eq 1).trans hzC1_eq
    rw [h11, h1, h2, h10, h12, evalH]; exact hH2_eq_H3.symm
  have hpsi3_l0 : psi3 11 = evalH RH SH (psi3 1) (psi3 2) (psi3 10) (psi3 12) := by
    have h11 : psi3 11 = H3 := by
      simp only [psi3, upperFaceCoord, show ¬ ((11 : Fin 15).1 < 11) by decide, ↓reduceDIte]
      exact (hzC_eq 0).trans hzC0_eq
    have h1 : psi3 1 = Xfrac (K := K) (8 : Fin 24) := rfl
    have h2 : psi3 2 = Xfrac (K := K) (10 : Fin 24) := rfl
    have h10 : psi3 10 = Xfrac (K := K) (16 : Fin 24) := rfl
    have h12 : psi3 12 = z1 := by
      simp only [psi3, upperFaceCoord, show ¬ ((12 : Fin 15).1 < 11) by decide, ↓reduceDIte]
      exact (hzC_eq 1).trans hzC1_eq
    rw [h11, h1, h2, h10, h12, evalH]
  obtain ⟨hA_psi2, htau_psi2⟩ := hstar_eval_of_rank14 hMA hA hSF3_eval hSH_eval hRH_eval hcross4_14
    psi2 hpsi2_rank14 hpsi2_l0
  obtain ⟨hA_psi3, htau_psi3⟩ := hstar_eval_of_rank14 hMA hA hSF3_eval hSH_eval hRH_eval hcross4_14
    psi3 hpsi3_rank14 hpsi3_l0
  have hF3_eq : evalF3 RF3 SF3 (Xfrac (K := K) (7 : Fin 24)) (Xfrac (K := K) (15 : Fin 24)) z1 =
      evalF3 RF3 SF3 (Xfrac (K := K) (8 : Fin 24)) (Xfrac (K := K) (16 : Fin 24)) z1 := by
    have hcons := upperTau_eq_of_consistent hMA hfacA hfacB yC 2 3 hA_low hA_psi2 hA_psi3
    rw [htau_psi2, htau_psi3] at hcons
    have h12_2 : psi2 12 = z1 := by
      simp only [psi2, upperFaceCoord, show ¬ ((12 : Fin 15).1 < 11) by decide, ↓reduceDIte]
      exact (hzC_eq 1).trans hzC1_eq
    have h12_3 : psi3 12 = z1 := by
      simp only [psi3, upperFaceCoord, show ¬ ((12 : Fin 15).1 < 11) by decide, ↓reduceDIte]
      exact (hzC_eq 1).trans hzC1_eq
    simpa only [show psi2 1 = Xfrac (K := K) (7 : Fin 24) from rfl,
      show psi2 10 = Xfrac (K := K) (15 : Fin 24) from rfl, h12_2,
      show psi3 1 = Xfrac (K := K) (8 : Fin 24) from rfl,
      show psi3 10 = Xfrac (K := K) (16 : Fin 24) from rfl, h12_3] using hcons
  -- Lift `hF3_eq` along the `5×5` strictly lower-triangular `(X 7, X 15, X 8, X 16, z1)` into `K(5)`!
  let w5 : Fin 5 → FractionRing (MvPolynomial (Fin 24) K) :=
    ![Xfrac (K := K) (7 : Fin 24), Xfrac (K := K) (15 : Fin 24), Xfrac (K := K) (8 : Fin 24),
      Xfrac (K := K) (16 : Fin 24), z1]
  have hw5_ind : ∀ F : MvPolynomial (Fin 5) K, aeval w5 F = 0 → F = 0 := by
    let c5 : Fin 5 → Fin 24 := ![7, 15, 8, 16, 23]
    let J5 : Matrix (Fin 5) (Fin 5) (FractionRing (MvPolynomial (Fin 24) K)) :=
      Matrix.of fun i j ↦ fracDeriv (c5 j) (w5 i)
    have htri : J5.BlockTriangular OrderDual.toDual := by
      intro i j hij; have hlt : i.1 < j.1 := hij
      fin_cases i <;> fin_cases j <;> first | (dsimp only at hlt; omega) | simp [J5, w5, c5, hfdX24]
    have hdet : J5.det ≠ 0 := by
      rw [Matrix.det_of_isLowerTriangular J5 htri]
      have h23 : fracDeriv (23 : Fin 24) z1 = evalTauDeriv Q 11 xLow1 := hfd_z1_single 11 23 (by decide)
      refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
      fin_cases i <;> simp [J5, w5, c5, hfdX24, h23, ht1 11]
    exact algIndep_of_jacobian_det_ne_zero w5 c5 hdet
  let emb5 := liftAlgHomOfAlgIndep w5 hw5_ind
  have hF3_K5 :
      algebraMap (MvPolynomial (Fin 5) K) (FractionRing (MvPolynomial (Fin 5) K)) (rename ![0, 1, 4] RF3) /
        algebraMap (MvPolynomial (Fin 5) K) (FractionRing (MvPolynomial (Fin 5) K)) (rename ![0, 1, 4] SF3) =
      algebraMap (MvPolynomial (Fin 5) K) (FractionRing (MvPolynomial (Fin 5) K)) (rename ![2, 3, 4] RF3) /
        algebraMap (MvPolynomial (Fin 5) K) (FractionRing (MvPolynomial (Fin 5) K)) (rename ![2, 3, 4] SF3) := by
    apply emb5.toRingHom.injective
    change emb5 _ = emb5 _
    rw [map_div₀, map_div₀, liftAlgHomOfAlgIndep_algebraMap, liftAlgHomOfAlgIndep_algebraMap,
      liftAlgHomOfAlgIndep_algebraMap, liftAlgHomOfAlgIndep_algebraMap,
      aeval_rename, aeval_rename, aeval_rename, aeval_rename]
    have h1 : w5 ∘ (![0, 1, 4] : Fin 3 → Fin 5) = ![Xfrac (K := K) (7 : Fin 24), Xfrac (K := K) (15 : Fin 24), z1] := by
      funext i; fin_cases i <;> rfl
    have h2 : w5 ∘ (![2, 3, 4] : Fin 3 → Fin 5) = ![Xfrac (K := K) (8 : Fin 24), Xfrac (K := K) (16 : Fin 24), z1] := by
      funext i; fin_cases i <;> rfl
    rw [h1, h2]; exact hF3_eq
  have hd0 := congrArg (fracDeriv (0 : Fin 5)) hF3_K5
  have hSF3_rhs_ne : rename (![2, 3, 4] : Fin 3 → Fin 5) SF3 ≠ 0 := fun h0 ↦
    hSF3_ne (rename_injective (![2, 3, 4] : Fin 3 → Fin 5) (by decide) (h0.trans (map_zero _).symm))
  rw [fracDeriv_rename_frac_eq_zero_of_notMem (![2, 3, 4] : Fin 3 → Fin 5) hSF3_rhs_ne 0
    (fun i ↦ by fin_cases i <;> decide)] at hd0
  exact hFs0 ((fracDeriv_rename_frac_eq_zero_iff (![0, 1, 4] : Fin 3 → Fin 5) (by decide) hSF3_ne 0).mp hd0)

end CaseIIb2

/-! ## Section 3: Unconditional Theorem N01 (`not_van01`) -/

section NotVan01

/-- **Theorem N01 (Unconditional):**
given multiaffine irreducible full-support `Q` with `allDegDisc Q = 0`, a layered point `x` with
`allDegAlpha(midTriple x) ≠ 0`, `allDegA(x) ≠ 0`, `normG Q x 0 ≠ 0`, and a reduced factorization
`hatA Q i = G i * D`, `hatB Q i = -G i * N`, the `(0, 1)`-diagonal vanishing condition
`deltaMap 0 N = 0 ∧ deltaMap 0 D = 0` is impossible! -/
theorem not_van01 [CharZero K] [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hI : Irreducible Q)
    (hFull : ∀ v : Vertex 4, Q.degreeOf v = 1) (hΔ : allDegDisc Q = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0) (hg0 : normG Q x 0 ≠ 0)
    (hg01 : normG Q x 0 + normG Q x 1 ≠ 0)
    {N D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : ∀ i, hatA Q i = G i * D) (hfacB : ∀ i, hatB Q i = -G i * N) :
    ¬ (deltaMap 0 N = 0 ∧ deltaMap 0 D = 0) := by
  intro hvan
  obtain ⟨RF, SF, hSF0, _hrel, hcross, hSF_eval, hFl4⟩ :=
    lemma0_sigma01_four_vars hMA hI hFull hΔ hα hA hg01 hfacA hfacB hvan
  by_cases hFb0 : fracDeriv 0
      (algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K)) RF /
       algebraMap (MvPolynomial (Fin 4) K) (FractionRing (MvPolynomial (Fin 4) K)) SF) = 0
  · obtain ⟨RF3, SF3, R9, S9, hSF3_eval, hF3_eval, _hcross3, hFl3, hS9_eval, hR9_eval,
        hdegR, hdegS, hdiag9, hcross9, _hb, hdet2⟩ :=
      caseII_rank0_reduction hMA hI hFull hΔ hα hA hg0 hfacA hfacB hvan hcross hSF_eval hFl4 hFb0
    obtain ⟨RH, SH, hSH_eval, hRH_eval, hdegRH, hdegSH, hdiagH, hcross4_14, hSF3_H4_ne, hH_id⟩ :=
      exists_H4_of_rank0 hSF3_eval hFl3 hS9_eval hR9_eval hdegR hdegS hdiag9 hcross9 hdet2
    by_cases hFs0 : fracDeriv 0
        (algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) RF3 /
         algebraMap (MvPolynomial (Fin 3) K) (FractionRing (MvPolynomial (Fin 3) K)) SF3) = 0
    · exact false_of_caseIIb_Fs0_eq_zero hMA hI hFull hΔ hα hA hg0 hfacA hfacB
        hSF3_eval hF3_eval hFl3 hFs0 hSH_eval hdiagH hcross4_14 hSF3_H4_ne hH_id
    · exact false_of_caseIIb_Fs0_ne_zero hMA hI hFull hΔ hα hA hfacA hfacB
        hSF3_eval hFl3 hFs0 hSH_eval hRH_eval hdegRH hdegSH hdiagH hcross4_14 hSF3_H4_ne hH_id
  · exact false_of_van01_Fb_ne_zero hMA hI hFull hΔ hα hA hg0 hfacA hfacB hvan hSF0
      hcross hSF_eval hFl4 hFb0

end NotVan01

#print axioms algIndep_revRoot_of_algIndep
#print axioms hstar_eval_of_rank14
#print axioms false_of_caseIIb_Fs0_ne_zero
#print axioms not_van01

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing0N01
