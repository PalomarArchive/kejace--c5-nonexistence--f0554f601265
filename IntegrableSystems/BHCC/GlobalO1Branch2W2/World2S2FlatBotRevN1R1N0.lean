module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevN1BotTop
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryR1
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryFacet
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryR2
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2SmallNSetup

/-!
# World II, Subcase S2, `FlatPropBotPoleVanishRevN1`: Exclusion of `r = 1` at `n₀ = 0` and `n₀ = 3` (`World2S2FlatBotRevN1R1N0`)

Closes the order-1 (`r = 1`) branch of `FlatPropBotPoleVanishRevN1` for the boundary slots
`n₀ = 0` and `n₀ = 3` over any algebraically closed field `K` of characteristic `0`:

1. **`false_of_revN1_botTopDisc_wtOneEq_r1`:** in `FlatPropBotPoleVanishRevN1` at `r = 1`,
   `botTopDisc (REV Q)` cannot vanish on all profiles with equal weight-1 values (`WtOneEq`).
   (10-line univariate derivative along `update (midProf m) v t` for `Cube.weight v = 2`.)
2. **`false_of_revN1_n0_zero_r1`:** when `n₀ = 0` and `globalMinOrderBT hR = 1`, the 3-term
   zero-sum law (`homogPartBT_one_botTopDisc_w2_zeroSum_of_revN1`) forces at least two of
   `pairV 1 2, pairV 1 3, pairV 2 3` to have nonzero `layeredGradG R` on `GenericPoleTriple R`,
   which yields `PiFacetSlot R 0` via `piFacet_zeroOne_of_weight2` / `piFacet_zeroThree_of_weight2` /
   `piFacet_zeroTwo_of_weight2`, hence `WtOneEq`-vanishing via `botTopDisc_eq_zero_of_wtOneEq_of_piFacet`
   (using `clearedGradX R (lagW3 0) ≠ 0` from `wronskian1_zero_and_wronskian2_ne_zero_of_revN1`),
   contradicting `false_of_revN1_botTopDisc_wtOneEq_r1`.
3. **`revDirPoly` transport + `false_of_revN1_n0_three_r1`:** `revDirPoly` preserves every
   hypothesis of `FlatPropBotPoleVanishRevN1` and swaps `n₀ ↔ n₀.rev`, reducing `n₀ = 3, r = 1`
   directly to `n₀ = 0, r = 1`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2

variable {K : Type*} [Field K]

/-! ### 1. Univariate line derivative and `WtOneEq` exclusion at `r = 1` -/

theorem eval_linePoly_r1n0 (F : MvPolynomial (Vertex 4) K) (base : Vertex 4 → K)
    (v : Vertex 4) (t : K) :
    (eval₂ Polynomial.C (fun u ↦ if u = v then Polynomial.X else Polynomial.C (base u)) F).eval t =
      MvPolynomial.eval (update base v t) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
  | mul_X p u ih =>
    simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, map_mul, eval_X, ih]
    congr 1
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv]

private theorem deriv_linePoly_r1n0 (F : MvPolynomial (Vertex 4) K) (base : Vertex 4 → K)
    (v : Vertex 4) :
    (eval₂ Polynomial.C (fun u ↦ if u = v then Polynomial.X else Polynomial.C (base u)) F).derivative.eval
        (base v) = MvPolynomial.eval base (pderiv v F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
  | mul_X p u ih =>
    simp only [eval₂_mul, eval₂_X, Polynomial.derivative_mul, Polynomial.eval_add,
      Polynomial.eval_mul, Derivation.leibniz, map_add, map_mul, smul_eq_mul, eval_X,
      eval_linePoly_r1n0, update_eq_self, ih]
    by_cases huv : u = v
    · subst huv
      simp
      ring
    · simp [huv]; ring

theorem eval_pderiv_eq_zero_of_line_zero [Infinite K]
    {F : MvPolynomial (Vertex 4) K} {base : Vertex 4 → K} {v : Vertex 4}
    (hline : ∀ t : K, MvPolynomial.eval (update base v t) F = 0) :
    MvPolynomial.eval base (pderiv v F) = 0 := by
  let p : Polynomial K :=
    eval₂ Polynomial.C (fun u ↦ if u = v then Polynomial.X else Polynomial.C (base u)) F
  have hp0 : p = 0 := Polynomial.funext fun t ↦ by
    dsimp only [p]; rw [eval_linePoly_r1n0, hline t, Polynomial.eval_zero]
  rw [← deriv_linePoly_r1n0]
  change p.derivative.eval (base v) = 0
  rw [hp0, Polynomial.derivative_zero, Polynomial.eval_zero]

private theorem eq_single_of_sum_eq_one_r1n0 {s : Vertex 4 →₀ ℕ}
    (hs : s.sum (fun _ e ↦ e) = 1) : ∃ v : Vertex 4, s = Finsupp.single v 1 := by
  classical
  have hsne : s ≠ 0 := fun h0 ↦ by rw [h0] at hs; simp at hs
  obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hsne
  have hvpos : 0 < s v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
  have hvle : s v ≤ 1 := by
    rw [← hs, Finsupp.sum]
    exact Finset.single_le_sum (f := fun w ↦ s w) (fun _ _ ↦ Nat.zero_le _) hv
  refine ⟨v, Finsupp.ext fun w ↦ ?_⟩
  by_cases hw : w = v
  · subst hw; rw [Finsupp.single_eq_same]; omega
  · rw [Finsupp.single_apply, ite_eq_right (Ne.symm hw)]
    by_contra hne
    have hws : w ∈ s.support := Finsupp.mem_support_iff.mpr hne
    have hsub : ({v, w} : Finset (Vertex 4)) ⊆ s.support := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hv
      · rw [Finset.mem_singleton.mp hy]; exact hws
    have h2 := Finset.sum_le_sum_of_subset (f := fun y ↦ s y) hsub
    rw [Finset.sum_pair (Ne.symm hw)] at h2
    have hsum : s.sum (fun _ e ↦ e) = ∑ y ∈ s.support, s y := rfl
    omega

private theorem wt5_eq_wt_r1n0 (v : Vertex 4) : (weightFin5 v : ℕ) = Cube.weight v := by
  revert v; decide

private theorem eq_top4V_of_wt4_r1n0 (v : Vertex 4) (h4 : Cube.weight v = 4) : v = top4V := by
  revert v h4; decide

private theorem not_w2_n0_disj_r1n0 (n₀ : Fin 4) (v : Vertex 4)
    (hv : ¬ (Cube.weight v = 2 ∧ v n₀ = false)) :
    Cube.weight v ≤ 1 ∨ v n₀ = true ∨ Cube.weight v = 3 ∨ v = top4V := by
  by_cases h2 : Cube.weight v = 2
  · refine Or.inr (Or.inl ?_)
    cases hvn : v n₀
    · exact absurd ⟨h2, hvn⟩ hv
    · rfl
  · have hle := Cube.CountingCompletion.weight_le v
    rcases show Cube.weight v ≤ 1 ∨ Cube.weight v = 3 ∨ Cube.weight v = 4 by omega with h1 | h3 | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inr (Or.inl h3))
    · exact Or.inr (Or.inr (Or.inr (eq_top4V_of_wt4_r1n0 v h4)))

/-- At `r = 1` in `FlatPropBotPoleVanishRevN1`, `botTopDisc (REV Q)` cannot vanish on every
profile with equal weight-1 values (`WtOneEq`). -/
theorem false_of_revN1_botTopDisc_wtOneEq_r1 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hα1 : clearedAlpha1 Q = 0) (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    (htopAB : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    (hregR : splitRegPoly (complementPoly Q) ≠ 0)
    {n₀ : Fin 4}
    (hn₀ : clearedGradY (complementPoly Q) (lagW3 n₀) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ n₀ → clearedGradY (complementPoly Q) (lagW3 n) = 0)
    (hr1 : globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1 = 1)
    (hvan : ∀ M : Vertex 4 → K, WtOneEq M → MvPolynomial.eval M (botTopDisc (complementPoly Q)) = 0) :
    False := by
  classical
  set R := complementPoly Q
  have hR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
  obtain ⟨Dp, hDp0, hDp⟩ := exists_nonzero_poly_homogPartBT_globalMinOrder hR
  obtain ⟨m, hm⟩ : ∃ m : Fin 3 → K, MvPolynomial.eval m Dp ≠ 0 := by
    by_contra hcon; push Not at hcon
    exact hDp0 (MvPolynomial.funext fun y ↦ by rw [hcon y, map_zero])
  have hDne := hDp m hm
  rw [hr1] at hDne
  apply hDne
  ext s
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, coeff_homogPartBT]
  split_ifs with hs1
  · obtain ⟨v, rfl⟩ := eq_single_of_sum_eq_one_r1n0 hs1
    rw [coeff_single_shiftPolyBT]
    by_cases hv : Cube.weight v = 2 ∧ v n₀ = false
    · refine eval_pderiv_eq_zero_of_line_zero fun t ↦ hvan _ fun u w hu hw ↦ ?_
      have huv : u ≠ v := fun h ↦ by rw [h, hv.1] at hu; omega
      have hwv : w ≠ v := fun h ↦ by rw [h, hv.1] at hw; omega
      rw [update_of_ne huv, update_of_ne hwv]
      unfold midProf
      have hu1 : weightFin5 u = 1 := Fin.ext (by rw [wt5_eq_wt_r1n0]; exact hu)
      have hw1 : weightFin5 w = 1 := Fin.ext (by rw [wt5_eq_wt_r1n0]; exact hw)
      rw [hu1, hw1]
    · exact pderiv_botTopDisc_midProf_eq_zero_of_revN1 hQ hα hΔ hW0 hW0R hα1 hA1 hB1
        htopAB hregR hn₀ hother m v (not_w2_n0_disj_r1n0 n₀ v hv)
  · rfl

/-! ### 2. Exclusion of `n₀ = 0, r = 1` via `piFacet_zero{One,Two,Three}_of_weight2` -/

private theorem allDegAlpha_rev_ne_r1n0 {Q : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha Q ≠ 0) : allDegAlpha (complementPoly Q) ≠ 0 := by
  rw [allDegAlpha_complementPoly]
  intro h0
  exact hα (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))

private theorem allDegDisc_rev_r1n0 {Q : MvPolynomial (Vertex 4) K}
    (hΔ : allDegDisc Q = 0) : allDegDisc (complementPoly Q) = 0 := by
  unfold allDegDisc at hΔ ⊢
  rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
    allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
  have hcomm : allDegAlpha Q * allDegDelta Q - allDegGamma Q * allDegBeta Q = 0 := by
    linear_combination hΔ
  rw [hcomm, map_zero]

private theorem w2_n0_zero_filter :
    Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2 ∧ v (0 : Fin 4) = false) =
      {pairV 1 2, pairV 1 3, pairV 2 3} := by
  decide

private theorem eval_pderiv_botTopDisc_eq_zero_of_layeredGradG_zero [IsAlgClosed K] [CharZero K]
    {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R)
    (hαR : allDegAlpha R ≠ 0) (hΔR : allDegDisc R = 0)
    (hW0RR : wronskian0 (complementPoly R) = 0)
    {v : Vertex 4}
    (hG : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple R x₀ x₁ x₂ → layeredGradG R x₀ x₁ x₂ x₃ v = 0)
    (m : Fin 3 → K) :
    MvPolynomial.eval (midProf m) (pderiv v (botTopDisc R)) = 0 := by
  -- Use `exists_coeffPoly_shiftPolyBT_midProf` (or direct `aeval` on `midProf`) for Zariski density!
  let midSub : Vertex 4 → MvPolynomial (Fin 3) K := fun u ↦
    (![0, X 0, X 1, X 2, 0] : Fin 5 → MvPolynomial (Fin 3) K) (weightFin5 u)
  have heval_mid (F : MvPolynomial (Vertex 4) K) (y : Fin 3 → K) :
      MvPolynomial.eval y (aeval midSub F) = MvPolynomial.eval (midProf y) F := by
    induction F using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p u ih =>
      simp only [map_mul, aeval_X, eval_X, ih]
      congr 1
      dsimp only [midSub]; unfold midProf
      generalize weightFin5 u = k; fin_cases k <;> simp
  have hpoly0 : aeval midSub (pderiv v (botTopDisc R)) = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hαR fun y hy ↦ ?_
    rw [heval_mid]
    set x₀ : K := -MvPolynomial.eval y (allDegGamma R) / MvPolynomial.eval y (allDegAlpha R)
    have hy_vec : (![y 0, y 1, y 2] : Fin 3 → K) = y := by funext i; fin_cases i <;> rfl
    have hg : GenericPoleTriple R x₀ (y 0) (y 1) := by
      refine ⟨y 2, by rwa [hy_vec], ?_⟩
      rw [hy_vec]; dsimp only [x₀]; field_simp [hy]; ring
    have hpole := poleTriple_of_genericPoleTriple hMA hΔR hW0RR hg
    have hA0 : MvPolynomial.eval (topProfile x₀ (y 0) (y 1) (fun _ ↦ y 2) 0) (pderiv top4V R) = 0 := by
      rw [← eval_topA]; exact hpole.1 (y 2)
    have hB0 : MvPolynomial.eval (topProfile x₀ (y 0) (y 1) (fun _ ↦ y 2) 0) R = 0 := by
      rw [← eval_topB]; exact hpole.2 (y 2)
    have hGeq := layeredGradG_eq_eval_pderiv_botTopDisc_midProf hMA x₀ (y 0) (y 1) (y 2) hA0 hB0 v
    rw [hy_vec] at hGeq
    rw [← hGeq]
    exact hG x₀ (y 0) (y 1) (y 2) hg
  rw [← heval_mid, hpoly0, map_zero]

/-- **Kernel-checked:** In `FlatPropBotPoleVanishRevN1`, `n₀ = 0` and `globalMinOrderBT hR = 1` is
impossible! -/
theorem false_of_revN1_n0_zero_r1 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hα1 : clearedAlpha1 Q = 0) (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    (htopAB : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    (hregR : splitRegPoly (complementPoly Q) ≠ 0)
    (hn₀ : clearedGradY (complementPoly Q) (lagW3 0) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ 0 → clearedGradY (complementPoly Q) (lagW3 n) = 0)
    (hr1 : globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1 = 1) :
    False := by
  set R := complementPoly Q
  have hR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
  have hMA := hR.multiAffine
  have hcross : ∀ i j : Fin 5, crossPoly4 (polyFn R) i j = 0 :=
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hR.consistent
  have hαR := allDegAlpha_rev_ne_r1n0 hα
  have hΔR := allDegDisc_rev_r1n0 hΔ
  have hW0RR : wronskian0 (complementPoly R) = 0 := by
    dsimp only [R]; rw [complementPoly_involutive]; exact hW0
  have hX0 : clearedGradX R (lagW3 0) ≠ 0 :=
    (wronskian1_zero_and_wronskian2_ne_zero_of_revN1 hQ hΔ hregR hn₀ hother).2.2.1
  -- Show `PiFacetSlot R 0` by checking which two of `{pairV 1 2, pairV 1 3, pairV 2 3}` are nonzero!
  have hPi : PiFacetSlot R 0 := by
    by_cases h12 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple R x₀ x₁ x₂ →
        layeredGradG R x₀ x₁ x₂ x₃ (pairV 1 2) = 0
    · by_cases h13 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple R x₀ x₁ x₂ →
          layeredGradG R x₀ x₁ x₂ x₃ (pairV 1 3) = 0
      · -- Both `12` and `13` vanish on all `GenericPoleTriple R`, so by zero-sum `23` also vanishes!
        exfalso
        obtain ⟨Dp, hDp0, hDp⟩ := exists_nonzero_poly_homogPartBT_globalMinOrder hR
        obtain ⟨m, hm⟩ : ∃ m : Fin 3 → K, MvPolynomial.eval m Dp ≠ 0 := by
          by_contra hcon; push Not at hcon
          exact hDp0 (MvPolynomial.funext fun y ↦ by rw [hcon y, map_zero])
        have hDne := hDp m hm
        rw [hr1] at hDne
        apply hDne
        ext s
        rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, coeff_homogPartBT]
        split_ifs with hs1
        · obtain ⟨v, rfl⟩ := eq_single_of_sum_eq_one_r1n0 hs1
          rw [coeff_single_shiftPolyBT]
          have h12m := eval_pderiv_botTopDisc_eq_zero_of_layeredGradG_zero hMA hαR hΔR hW0RR h12 m
          have h13m := eval_pderiv_botTopDisc_eq_zero_of_layeredGradG_zero hMA hαR hΔR hW0RR h13 m
          have hsum := homogPartBT_one_botTopDisc_w2_zeroSum_of_revN1 hQ hα hΔ hW0 hW0R hα1 hA1
            hB1 htopAB hregR hn₀ hother m
          rw [w2_n0_zero_filter] at hsum
          simp only [Finset.sum_insert (by decide : pairV 1 2 ∉ ({pairV 1 3, pairV 2 3} : Finset (Vertex 4))),
            Finset.sum_pair (by decide : pairV 1 3 ≠ pairV 2 3)] at hsum
          have h23m : MvPolynomial.eval (midProf m) (pderiv (pairV 2 3) (botTopDisc R)) = 0 := by
            linear_combination hsum - h12m - h13m
          by_cases hv : Cube.weight v = 2 ∧ v (0 : Fin 4) = false
          · have hmem : v ∈ ({pairV 1 2, pairV 1 3, pairV 2 3} : Finset (Vertex 4)) := by
              rw [← w2_n0_zero_filter]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl
            · exact h12m
            · exact h13m
            · exact h23m
          · exact pderiv_botTopDisc_midProf_eq_zero_of_revN1 hQ hα hΔ hW0 hW0R hα1 hA1 hB1
              htopAB hregR hn₀ hother m v (not_w2_n0_disj_r1n0 0 v hv)
        · rfl
      · by_cases h23 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple R x₀ x₁ x₂ →
            layeredGradG R x₀ x₁ x₂ x₃ (pairV 2 3) = 0
        · exfalso
          have h12m := eval_pderiv_botTopDisc_eq_zero_of_layeredGradG_zero hMA hαR hΔR hW0RR h12
          have h23m := eval_pderiv_botTopDisc_eq_zero_of_layeredGradG_zero hMA hαR hΔR hW0RR h23
          apply h13
          intro x₀ x₁ x₂ x₃ hg
          have hpole := poleTriple_of_genericPoleTriple hMA hΔR hW0RR hg
          rw [layeredGradG_eq_eval_pderiv_botTopDisc_midProf hMA x₀ x₁ x₂ x₃
            (by rw [← eval_topA]; exact hpole.1 x₃) (by rw [← eval_topB]; exact hpole.2 x₃)]
          have hsum := homogPartBT_one_botTopDisc_w2_zeroSum_of_revN1 hQ hα hΔ hW0 hW0R hα1 hA1
            hB1 htopAB hregR hn₀ hother ![x₁, x₂, x₃]
          rw [w2_n0_zero_filter] at hsum
          simp only [Finset.sum_insert (by decide : pairV 1 2 ∉ ({pairV 1 3, pairV 2 3} : Finset (Vertex 4))),
            Finset.sum_pair (by decide : pairV 1 3 ≠ pairV 2 3)] at hsum
          linear_combination hsum - h12m ![x₁, x₂, x₃] - h23m ![x₁, x₂, x₃]
        · exact piFacet_zeroThree_of_weight2 hMA hcross hαR hΔR hW0RR hregR hn₀ h13 h23
    · by_cases h13 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple R x₀ x₁ x₂ →
          layeredGradG R x₀ x₁ x₂ x₃ (pairV 1 3) = 0
      · by_cases h23 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple R x₀ x₁ x₂ →
            layeredGradG R x₀ x₁ x₂ x₃ (pairV 2 3) = 0
        · exfalso
          have h13m := eval_pderiv_botTopDisc_eq_zero_of_layeredGradG_zero hMA hαR hΔR hW0RR h13
          have h23m := eval_pderiv_botTopDisc_eq_zero_of_layeredGradG_zero hMA hαR hΔR hW0RR h23
          apply h12
          intro x₀ x₁ x₂ x₃ hg
          have hpole := poleTriple_of_genericPoleTriple hMA hΔR hW0RR hg
          rw [layeredGradG_eq_eval_pderiv_botTopDisc_midProf hMA x₀ x₁ x₂ x₃
            (by rw [← eval_topA]; exact hpole.1 x₃) (by rw [← eval_topB]; exact hpole.2 x₃)]
          have hsum := homogPartBT_one_botTopDisc_w2_zeroSum_of_revN1 hQ hα hΔ hW0 hW0R hα1 hA1
            hB1 htopAB hregR hn₀ hother ![x₁, x₂, x₃]
          rw [w2_n0_zero_filter] at hsum
          simp only [Finset.sum_insert (by decide : pairV 1 2 ∉ ({pairV 1 3, pairV 2 3} : Finset (Vertex 4))),
            Finset.sum_pair (by decide : pairV 1 3 ≠ pairV 2 3)] at hsum
          linear_combination hsum - h13m ![x₁, x₂, x₃] - h23m ![x₁, x₂, x₃]
        · exact piFacet_zeroTwo_of_weight2 hMA hcross hαR hΔR hW0RR hregR hn₀ h12 h23
      · exact piFacet_zeroOne_of_weight2 hMA hcross hαR hΔR hW0RR hregR hn₀ h12 h13
  have hvan := botTopDisc_eq_zero_of_wtOneEq_of_piFacet (Or.inl rfl) hMA hcross hαR hΔR
    (mul_ne_zero hregR hX0) hPi
  exact false_of_revN1_botTopDisc_wtOneEq_r1 hQ hα hΔ hW0 hW0R hα1 hA1 hB1 htopAB
    hregR hn₀ hother hr1 hvan

/-! ### 3. `revDirPoly` transport for `FlatPropBotPoleVanishRevN1` and exclusion of `n₀ = 3, r = 1` -/

theorem clearedAlpha1_revDirPoly (Q : MvPolynomial (Vertex 4) K) :
    clearedAlpha1 (revDirPoly Q) = clearedAlpha1 Q := by
  unfold clearedAlpha1
  rw [allDegAlpha_revDirPoly, allDegBeta_revDirPoly]

theorem clearedA1_revDirPoly (Q : MvPolynomial (Vertex 4) K) :
    clearedA1 (revDirPoly Q) = clearedA1 Q := by
  unfold clearedA1
  rw [allDegAlpha_revDirPoly, allDegBeta_revDirPoly, allDegA_revDirPoly]

theorem clearedB1_revDirPoly (Q : MvPolynomial (Vertex 4) K) :
    clearedB1 (revDirPoly Q) = clearedB1 Q := by
  unfold clearedB1
  rw [allDegAlpha_revDirPoly, allDegBeta_revDirPoly, allDegB_revDirPoly]

theorem wronskian2_revDirPoly (Q : MvPolynomial (Vertex 4) K) :
    wronskian2 (revDirPoly Q) = wronskian2 Q := by
  unfold wronskian2
  rw [allDegAlpha_revDirPoly, allDegBeta_revDirPoly]

theorem genericPoleTriple_revDirPoly_iff (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ : K) :
    GenericPoleTriple (revDirPoly Q) x₀ x₁ x₂ ↔ GenericPoleTriple Q x₀ x₁ x₂ := by
  unfold GenericPoleTriple
  rw [allDegAlpha_revDirPoly, allDegGamma_revDirPoly]

private theorem revVertex_top4V : revVertex (top4V : Vertex 4) = top4V := by decide
private theorem revVertex_bot4V : revVertex (bot4V : Vertex 4) = bot4V := by decide

private theorem revVertex_lagW3 (n : Fin 4) : revVertex (lagW3 n) = lagW3 n.rev := by
  revert n; decide

private theorem revVertex_inj : Function.Injective (revVertex (n := 4)) :=
  Function.Involutive.injective (fun v ↦ revVertex_involutive v)

private theorem revVertex_bij : Function.Bijective (revVertex (n := 4)) :=
  Function.Involutive.bijective (fun v ↦ revVertex_involutive v)

private theorem weight_revVertex (v : Vertex 4) : Cube.weight (revVertex v) = Cube.weight v := by
  revert v; decide

private theorem eq_lagW3_of_wt3_r1n0 (v : Vertex 4) (h3 : Cube.weight v = 3) :
    v = lagW3 (GlobalO1LevelIdeal.lagW3Idx v) := by revert v h3; decide

private theorem lagW3Idx_lagW3_r1n0 (q : Fin 4) : GlobalO1LevelIdeal.lagW3Idx (lagW3 q) = q := by
  revert q; decide

private theorem topProfile_revVertex (x₀ x₁ x₂ : K) (y : Fin 4 → K) (z : K) (v : Vertex 4) :
    topProfile x₀ x₁ x₂ y z (revVertex v) = topProfile x₀ x₁ x₂ (y ∘ Fin.rev) z v := by
  unfold topProfile
  rw [weight_revVertex]
  by_cases h0 : Cube.weight v = 0
  · simp [h0]
  · by_cases h1 : Cube.weight v = 1
    · simp [h0, h1]
    · by_cases h2 : Cube.weight v = 2
      · simp [h0, h1, h2]
      · by_cases h3 : Cube.weight v = 3
        · simp only [h0, h1, h2, h3, ↓reduceIte, Function.comp_apply]
          have hv := eq_lagW3_of_wt3_r1n0 v h3
          have hrv : revVertex v = lagW3 (GlobalO1LevelIdeal.lagW3Idx v).rev := by
            conv_lhs => rw [hv]
            rw [revVertex_lagW3]
          rw [hrv, lagW3Idx_lagW3_r1n0, hv, lagW3Idx_lagW3_r1n0]
        · simp [h0, h1, h2, h3]

theorem topA_revDirPoly [Infinite K] (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ : K) :
    topA (revDirPoly Q) x₀ x₁ x₂ = rename Fin.rev (topA Q x₀ x₁ x₂) := by
  refine MvPolynomial.funext fun y ↦ ?_
  rw [eval_topA, eval_rename, eval_topA]
  unfold revDirPoly
  rw [← revVertex_top4V, pderiv_rename revVertex_inj, eval_rename]
  refine congrArg (fun f ↦ MvPolynomial.eval f (pderiv top4V Q)) (funext fun v ↦ ?_)
  exact topProfile_revVertex x₀ x₁ x₂ y 0 v

theorem topB_revDirPoly [Infinite K] (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ : K) :
    topB (revDirPoly Q) x₀ x₁ x₂ = rename Fin.rev (topB Q x₀ x₁ x₂) := by
  refine MvPolynomial.funext fun y ↦ ?_
  rw [eval_topB, eval_rename, eval_topB]
  unfold revDirPoly
  rw [eval_rename]
  refine congrArg (fun f ↦ MvPolynomial.eval f Q) (funext fun v ↦ ?_)
  exact topProfile_revVertex x₀ x₁ x₂ y 0 v

theorem layeredGradA_revDirPoly (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K) (v : Vertex 4) :
    layeredGradA (revDirPoly Q) x₀ x₁ x₂ x₃ v = layeredGradA Q x₀ x₁ x₂ x₃ (revVertex v) := by
  unfold layeredGradA revDirPoly
  conv_lhs =>
    rw [← revVertex_top4V, pderiv_rename revVertex_inj,
      ← revVertex_involutive v, pderiv_rename revVertex_inj, eval_rename]
  refine congrArg (fun f ↦ MvPolynomial.eval f (pderiv (revVertex v) (pderiv top4V Q))) (funext fun u ↦ ?_)
  exact topProfile_revVertex x₀ x₁ x₂ (fun _ ↦ x₃) 0 u

theorem layeredGradB_revDirPoly (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K) (v : Vertex 4) :
    layeredGradB (revDirPoly Q) x₀ x₁ x₂ x₃ v = layeredGradB Q x₀ x₁ x₂ x₃ (revVertex v) := by
  unfold layeredGradB revDirPoly
  conv_lhs =>
    rw [← revVertex_involutive v, pderiv_rename revVertex_inj, eval_rename]
  refine congrArg (fun f ↦ MvPolynomial.eval f (pderiv (revVertex v) Q)) (funext fun u ↦ ?_)
  exact topProfile_revVertex x₀ x₁ x₂ (fun _ ↦ x₃) 0 u

private theorem killVarBT_rename_revVertex (u : Vertex 4) (P : MvPolynomial (Vertex 4) K) :
    killVarBT (revVertex u) (rename revVertex P) = rename revVertex (killVarBT u P) := by
  unfold killVarBT
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, eval₂_add, hp, hq]
  | mul_X p w ih =>
    simp only [map_mul, eval₂_mul, rename_X, eval₂_X, ih]
    congr 1
    by_cases hwu : w = u
    · subst hwu; simp
    · have hne : revVertex w ≠ revVertex u := fun h ↦ hwu (revVertex_inj h)
      simp [hwu, hne]

theorem botTopDisc_revDirPoly (P : MvPolynomial (Vertex 4) K) :
    botTopDisc (revDirPoly P) = rename revVertex (botTopDisc P) := by
  unfold botTopDisc botTopC11 botTopC10 botTopC01 botTopC00 revDirPoly
  conv_lhs => rw [← revVertex_top4V, ← revVertex_bot4V]
  simp only [pderiv_rename revVertex_inj, killVarBT_rename_revVertex,
    map_sub, map_mul]

private theorem midProf_revVertex (m : Fin 3 → K) (v : Vertex 4) :
    midProf m (revVertex v) = midProf m v := by
  unfold midProf
  have h1 : weightFin5 (revVertex v) = weightFin5 v :=
    Fin.ext (by rw [wt5_eq_wt_r1n0, wt5_eq_wt_r1n0, weight_revVertex])
  rw [h1]

private theorem shiftPolyBT_midProf_rename_revVertex (m : Fin 3 → K)
    (F : MvPolynomial (Vertex 4) K) :
    shiftPolyBT (midProf m) (rename revVertex F) =
      rename revVertex (shiftPolyBT (midProf m) F) := by
  unfold shiftPolyBT
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, eval₂_add, hp, hq]
  | mul_X p v ih =>
    simp only [map_mul, eval₂_mul, rename_X, eval₂_X, map_add, rename_C, ih, midProf_revVertex]

private theorem homogPartBT_rename_revVertex (k : ℕ) (F : MvPolynomial (Vertex 4) K) :
    homogPartBT k (rename revVertex F) = rename revVertex (homogPartBT k F) := by
  classical
  ext s
  have hcoeff_ren (G : MvPolynomial (Vertex 4) K) (t : Vertex 4 →₀ ℕ) :
      (rename revVertex G).coeff t = G.coeff (t.comapDomain revVertex revVertex_inj.injOn) := by
    have ht : (t.comapDomain revVertex revVertex_inj.injOn).mapDomain revVertex = t :=
      Finsupp.mapDomain_comapDomain revVertex revVertex_inj t
        (fun v _ ↦ ⟨revVertex v, revVertex_involutive v⟩)
    conv_lhs => rw [← ht]
    exact coeff_rename_mapDomain revVertex revVertex_inj G _
  rw [coeff_homogPartBT, hcoeff_ren, hcoeff_ren, coeff_homogPartBT]
  have hsum : (s.comapDomain revVertex revVertex_inj.injOn).sum (fun _ e ↦ e) =
      s.sum (fun _ e ↦ e) := by
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    exact Equiv.sum_comp (Equiv.ofBijective revVertex revVertex_bij) (fun v ↦ s v)
  rw [hsum]

theorem globalMinOrderBT_congr [Infinite K] {P Q : MvPolynomial (Vertex 4) K}
    (hPQ : P = Q) (hP : AllDegCandidate P) (hQ : AllDegCandidate Q) :
    globalMinOrderBT hP = globalMinOrderBT hQ := by subst hPQ; rfl

theorem globalMinOrderBT_revDirPoly [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) :
    globalMinOrderBT (allDegCandidate_revDirPoly h) = globalMinOrderBT h := by
  classical
  have hiff (k : ℕ) :
      (∃ m : Fin 3 → K, homogPartBT k (shiftPolyBT (midProf m) (botTopDisc (revDirPoly P))) ≠ 0) ↔
        (∃ m : Fin 3 → K, homogPartBT k (shiftPolyBT (midProf m) (botTopDisc P)) ≠ 0) :=
    ⟨fun ⟨m, hm⟩ ↦ ⟨m, fun h0 ↦ hm (by
        rw [botTopDisc_revDirPoly, shiftPolyBT_midProf_rename_revVertex, homogPartBT_rename_revVertex,
          h0, map_zero])⟩,
     fun ⟨m, hm⟩ ↦ ⟨m, fun h0 ↦ hm (by
        rw [botTopDisc_revDirPoly, shiftPolyBT_midProf_rename_revVertex,
          homogPartBT_rename_revVertex] at h0
        exact MvPolynomial.rename_injective revVertex revVertex_inj
          (h0.trans (map_zero _).symm))⟩⟩
  unfold globalMinOrderBT
  exact le_antisymm
    (Nat.find_min' _ ((hiff _).mpr (Nat.find_spec (exists_globalMinOrderBT h))))
    (Nat.find_min' _ ((hiff _).mp (Nat.find_spec (exists_globalMinOrderBT (allDegCandidate_revDirPoly h)))))

/-- **Kernel-checked:** In `FlatPropBotPoleVanishRevN1`, `n₀ = 3` and `globalMinOrderBT hR = 1` is
impossible (by `revDirPoly` transport to `n₀ = 0, r = 1`). -/
theorem false_of_revN1_n0_three_r1 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hα1 : clearedAlpha1 Q = 0) (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    (htopAB : ∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0)
    (hregR : splitRegPoly (complementPoly Q) ≠ 0)
    (hn₀ : clearedGradY (complementPoly Q) (lagW3 3) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ 3 → clearedGradY (complementPoly Q) (lagW3 n) = 0)
    (hr1 : globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1 = 1) :
    False := by
  have hQ' : IsBHCCPoly (revDirPoly Q) := isBHCCPoly_revDirPoly hQ
  have hα' : allDegAlpha (revDirPoly Q) ≠ 0 := by rwa [allDegAlpha_revDirPoly]
  have hΔ' : allDegDisc (revDirPoly Q) = 0 := by rw [allDegDisc_revDirPoly, hΔ]
  have hW0' : wronskian0 (revDirPoly Q) = 0 := by rw [wronskian0_revDirPoly, hW0]
  have hW0R' : wronskian0 (complementPoly (revDirPoly Q)) = 0 := by
    rw [wronskian0_complementPoly_revDirPoly, hW0R]
  have hα1' : clearedAlpha1 (revDirPoly Q) = 0 := by rw [clearedAlpha1_revDirPoly, hα1]
  have hA1' : clearedA1 (revDirPoly Q) = 0 := by rw [clearedA1_revDirPoly, hA1]
  have hB1' : clearedB1 (revDirPoly Q) = 0 := by rw [clearedB1_revDirPoly, hB1]
  have htopAB' : ∀ x₀ x₁ x₂ : K, GenericPoleTriple (revDirPoly Q) x₀ x₁ x₂ →
      topA (revDirPoly Q) x₀ x₁ x₂ = 0 ∧ topB (revDirPoly Q) x₀ x₁ x₂ = 0 := by
    intro x₀ x₁ x₂ hg
    rw [genericPoleTriple_revDirPoly_iff] at hg
    simp only [topA_revDirPoly, topB_revDirPoly, (htopAB x₀ x₁ x₂ hg).1, (htopAB x₀ x₁ x₂ hg).2,
      map_zero, and_self]
  have hregR' : splitRegPoly (complementPoly (revDirPoly Q)) ≠ 0 := by
    rw [complementPoly_revDirPoly, splitRegPoly_revDirPoly]; exact hregR
  have hn₀' : clearedGradY (complementPoly (revDirPoly Q)) (lagW3 0) ≠ 0 := by
    rw [complementPoly_revDirPoly, clearedGradY_revDirPoly, revVertex_lagW3]
    exact hn₀
  have hother' : ∀ n : Fin 4, n ≠ 0 → clearedGradY (complementPoly (revDirPoly Q)) (lagW3 n) = 0 := by
    intro n hn
    rw [complementPoly_revDirPoly, clearedGradY_revDirPoly, revVertex_lagW3]
    refine hother n.rev fun heq ↦ hn ?_
    have := congrArg Fin.rev heq
    simpa using this
  have hr1' : globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ')).1 = 1 := by
    have hR_cand := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
    have hR'_cand := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ')).1
    have heq : complementPoly (revDirPoly Q) = revDirPoly (complementPoly Q) :=
      complementPoly_revDirPoly Q
    have hgm : globalMinOrderBT hR'_cand = globalMinOrderBT (allDegCandidate_revDirPoly hR_cand) :=
      globalMinOrderBT_congr heq hR'_cand (allDegCandidate_revDirPoly hR_cand)
    rw [hgm, globalMinOrderBT_revDirPoly hR_cand, hr1]
  exact false_of_revN1_n0_zero_r1 hQ' hα' hΔ' hW0' hW0R' hα1' hA1' hB1' htopAB'
    hregR' hn₀' hother' hr1'

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
