module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevN1GradY
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryR2Hess
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1PureLagTheta

/-!
# World II, Subcase S2, `FlatPropBotPoleVanishRevN1`: `botTopDisc (REV Q)` Support & Order-1 Zero-Sum Law (`World2S2FlatBotRevN1BotTop`)

Combines `World2S2FlatBotRevN1GradY` (`clearedGradY_eq_zero_of_ne_lagW3_of_revN1`,
`eval_splitProfX_pderiv_eq_zero_of_revN1`) with `World2BotTopDisc` (`botTopDisc_degreeOf_eq_zero_of_N1`,
`homogPartBT_globalMinOrder_layer_deriv_zero`) and `World2N1N1PureLagTheta` (`alpha_mul_pderiv_W0`)
to pin down the exact structure of `botTopDisc R` (`R := complementPoly Q`) along `midProf m`:

1. **`botTopDisc_degreeOf_eq_zero_of_revN1`**: at `r := globalMinOrderBT hR` (`1 ≤ r`), for EVERY
   `m : Fin 3 → K`, `homogPartBT r (shiftPolyBT (midProf m) (botTopDisc R))` is independent of all
   10 vertices `v` satisfying `v n₀ = true ∨ Cube.weight v = 3 ∨ v = bot4V ∨ v = top4V`.
2. **`pderiv_botTopDisc_midProf_eq_zero_of_revN1`**: at EVERY `m : Fin 3 → K`,
   `eval (midProf m) (pderiv v (botTopDisc R)) = 0` for ALL 13 vertices `v` outside the three
   weight-2 vertices `{v | Cube.weight v = 2 ∧ v n₀ = false}`.
3. **`homogPartBT_one_botTopDisc_w2_zeroSum_of_revN1`**: at EVERY `m : Fin 3 → K`,
   `homogPartBT 1 (shiftPolyBT (midProf m) (botTopDisc R))` is a linear form supported exclusively
   on the three weight-2 vertices `{v | Cube.weight v = 2 ∧ v n₀ = false}` whose three coefficients
   sum to `0`!
4. **`eval_poleW0_pderiv_eq_zero_of_revN1_r2`**: when `2 ≤ globalMinOrderBT hR`, the entire pole
   gradient `eval (poleW0 R x) (pderiv v R)` vanishes for ALL `v : Vertex 4`!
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
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

private theorem allDegAlpha_rev_ne_bt {Q : MvPolynomial (Vertex 4) K} (hα : allDegAlpha Q ≠ 0) :
    allDegAlpha (complementPoly Q) ≠ 0 := by
  intro h0
  rw [allDegAlpha_complementPoly] at h0
  exact hα (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))

private theorem allDegDisc_rev_bt {Q : MvPolynomial (Vertex 4) K} (hΔ : allDegDisc Q = 0) :
    allDegDisc (complementPoly Q) = 0 := by
  unfold allDegDisc at hΔ ⊢
  rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
    allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
  have hc : allDegAlpha Q * allDegDelta Q - allDegGamma Q * allDegBeta Q = 0 := by
    linear_combination hΔ
  rw [hc, map_zero]

private theorem coeff_single_shiftPolyBT_eq_pderiv {σ : Type*} [DecidableEq σ]
    (base : σ → K) (F : MvPolynomial σ K) (v : σ) :
    (shiftPolyBT base F).coeff (Finsupp.single v 1) = eval base (pderiv v F) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp only [shiftPolyBT, eval₂_C, coeff_C, pderiv_C, map_zero]
    rw [ite_eq_right (Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero))]
  | add p q hp hq =>
    simp only [shiftPolyBT, eval₂_add, MvPolynomial.coeff_add, map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p u ih =>
    have hsh : shiftPolyBT base (p * X u) = shiftPolyBT base p * (X u + C (base u)) := by
      unfold shiftPolyBT; simp only [eval₂_mul, eval₂_X]
    have h0 (G : MvPolynomial σ K) : (shiftPolyBT base G).coeff 0 = eval base G := by
      rw [← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero]
      induction G using MvPolynomial.induction_on with
      | C a => simp [shiftPolyBT]
      | add a b ha hb => simp only [shiftPolyBT, eval₂_add, map_add] at ha hb ⊢; rw [ha, hb]
      | mul_X a w ha =>
        simp only [shiftPolyBT, eval₂_mul, eval₂_X, map_mul, map_add, eval_X, eval_C,
          Pi.zero_apply, zero_add] at ha ⊢
        rw [ha]
    rw [hsh, mul_add, MvPolynomial.coeff_add, coeff_mul_X',
      mul_comm (shiftPolyBT base p) (C (base u)), coeff_C_mul, pderiv_mul, map_add,
      map_mul, map_mul, pderiv_X, eval_X, ih]
    by_cases huv : u = v
    · subst huv
      simp only [Finsupp.mem_support_iff, Finsupp.single_eq_same, ne_eq, one_ne_zero,
        not_false_eq_true, ↓reduceIte, tsub_self, h0, Pi.single_eq_same, map_one, mul_one]
      ring
    · simp only [Finsupp.mem_support_iff, Finsupp.single_eq_of_ne huv, ne_eq, not_true_eq_false,
        ↓reduceIte, zero_add, Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial σ K) huv, map_zero,
        mul_zero, add_zero]
      ring

private theorem eval_pderiv_homogPartBT_one {F : MvPolynomial (Vertex 4) K} (v : Vertex 4) :
    pderiv v (homogPartBT 1 F) = C (F.coeff (Finsupp.single v 1)) := by
  ext s
  rw [coeff_pderiv, coeff_homogPartBT, coeff_C]
  by_cases hs : s = 0
  · subst hs
    simp only [zero_add, Finsupp.sum_single_index, Finsupp.zero_apply,
      Nat.cast_zero, mul_one]
  · rw [ite_eq_right (Ne.symm hs)]
    have hsum_ne : (s + Finsupp.single v 1).sum (fun _ e ↦ e) ≠ 1 := by
      obtain ⟨w, hw⟩ := Finsupp.support_nonempty_iff.mpr hs
      have hwpos : 1 ≤ s w := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hw)
      have h1 : (s + Finsupp.single v 1).sum (fun _ e ↦ e) =
          s.sum (fun _ e ↦ e) + (Finsupp.single v 1).sum (fun _ e ↦ e) :=
        Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
      have h2 : 1 ≤ s.sum (fun _ e ↦ e) := by
        rw [Finsupp.sum]
        exact hwpos.trans (Finset.single_le_sum (f := fun x ↦ s x) (fun _ _ ↦ Nat.zero_le _) hw)
      rw [h1, Finsupp.sum_single_index rfl]
      omega
    rw [ite_eq_right hsum_ne, zero_mul]

/-- **Minimal-Order Support of `botTopDisc (REV Q)` in `FlatPropBotPoleVanishRevN1`:**
at EVERY `m : Fin 3 → K`, `homogPartBT (globalMinOrderBT hR) (shiftPolyBT (midProf m) (botTopDisc R))`
is independent of all 10 vertices `v` satisfying `v n₀ = true ∨ Cube.weight v = 3 ∨ v = bot4V ∨ v = top4V`. -/
theorem botTopDisc_degreeOf_eq_zero_of_revN1 [IsAlgClosed K] [CharZero K]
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
    (m : Fin 3 → K) (v : Vertex 4)
    (hv : v n₀ = true ∨ Cube.weight v = 3 ∨ v = bot4V ∨ v = top4V) :
    (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1)
      (shiftPolyBT (midProf m) (botTopDisc (complementPoly Q)))).degreeOf v = 0 := by
  classical
  set R := complementPoly Q
  have hR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
  have hαR := allDegAlpha_rev_ne_bt hα
  have hΔR := allDegDisc_rev_bt hΔ
  set r := globalMinOrderBT hR
  suffices hc : ∀ s : Vertex 4 →₀ ℕ, s v ≠ 0 →
      (homogPartBT r (shiftPolyBT (midProf m) (botTopDisc R))).coeff s = 0 by
    rw [degreeOf_eq_sup]
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s hs ↦ ?_)
    by_contra hpos
    exact mem_support_iff.mp hs (hc s (by omega))
  intro s hsv
  rw [coeff_homogPartBT]
  split_ifs with hsr
  swap; · rfl
  obtain ⟨D, hD⟩ := exists_coeffPoly_shiftPolyBT_midProf (botTopDisc R) s
  rw [hD m]
  suffices hD0 : D = 0 by rw [hD0, map_zero]
  have hren0 : rename Fin.succ D = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hregR hn₀) fun x hx ↦ ?_
    simp only [map_mul, mul_ne_zero_iff] at hx
    have hsrR := (eval_splitRegPoly_ne_zero_iff R x).mp hx.1
    have hgn0 : eval (splitProfY R x) (pderiv (lagW3 n₀) R) ≠ 0 := by
      have h1 := hx.2
      rw [eval_clearedGradY R (lagW3 n₀) x hsrR.1 hsrR.2.1] at h1
      exact right_ne_zero_of_mul h1
    have hdeg := botTopDisc_degreeOf_eq_zero_of_N1 hR hαR hΔR hregR hother hsrR hgn0 v hv
    have hmid : x ∘ Fin.succ = midTriple x := funext fun k ↦ by fin_cases k <;> rfl
    rw [eval_rename, hmid, ← hD (midTriple x)]
    by_contra hne
    have hcoef : (homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))).coeff s ≠ 0 := by
      rw [coeff_homogPartBT, ite_eq_left hsr]; exact hne
    have hle := monomial_le_degreeOf v (mem_support_iff.mpr hcoef)
    rw [hdeg] at hle
    omega
  exact MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (hren0.trans (map_zero _).symm)

/-- **Order-1 Gradient Vanishing of `botTopDisc (REV Q)` in `FlatPropBotPoleVanishRevN1`:**
at EVERY `m : Fin 3 → K`, `eval (midProf m) (pderiv v (botTopDisc R)) = 0` for all 13 vertices `v`
outside the three weight-2 vertices `{v | Cube.weight v = 2 ∧ v n₀ = false}`! -/
theorem pderiv_botTopDisc_midProf_eq_zero_of_revN1 [IsAlgClosed K] [CharZero K]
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
    (m : Fin 3 → K) (v : Vertex 4)
    (hv : Cube.weight v ≤ 1 ∨ v n₀ = true ∨ Cube.weight v = 3 ∨ v = top4V) :
    eval (midProf m) (pderiv v (botTopDisc (complementPoly Q))) = 0 := by
  classical
  set R := complementPoly Q
  have hR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
  have hαR := allDegAlpha_rev_ne_bt hα
  have hΔR := allDegDisc_rev_bt hΔ
  have hr_pos : 1 ≤ globalMinOrderBT hR := globalMinOrderBT_pos hR hαR hΔR
  -- If `2 ≤ globalMinOrderBT hR`, then `homogPartBT 1` vanishes identically!
  by_cases hr2 : 2 ≤ globalMinOrderBT hR
  · have h10 : homogPartBT 1 (shiftPolyBT (midProf m) (botTopDisc R)) = 0 :=
      homogPartBT_lt_globalMinOrderBT_eq_zero hR (by omega) m
    have hcoeff := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff (Finsupp.single v 1)) h10
    rw [coeff_homogPartBT, ite_eq_left (by simp), coeff_single_shiftPolyBT_eq_pderiv,
      MvPolynomial.coeff_zero] at hcoeff
    exact hcoeff
  · have hr1 : globalMinOrderBT hR = 1 := by omega
    rcases hv with hle1 | hrest
    · -- `Cube.weight v ≤ 1`: use `alpha_mul_pderiv_W0` + `eval_splitProfX_pderiv_eq_zero_of_revN1`!
      obtain ⟨D, hD⟩ := exists_coeffPoly_shiftPolyBT_midProf (botTopDisc R) (Finsupp.single v 1)
      rw [← coeff_single_shiftPolyBT_eq_pderiv, hD m]
      suffices hD0 : D = 0 by rw [hD0, map_zero]
      have hren0 : rename Fin.succ D = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hregR hn₀) fun x hx ↦ ?_
        rw [map_mul] at hx
        have hx_reg : eval x (splitRegPoly R) ≠ 0 := left_ne_zero_of_mul hx
        have hsr := (eval_splitRegPoly_ne_zero_iff R x).mp hx_reg
        have hmid : x ∘ Fin.succ = midTriple x := funext fun k ↦ by fin_cases k <;> rfl
        rw [eval_rename, hmid, ← hD (midTriple x), coeff_single_shiftPolyBT_eq_pderiv]
        rw [← alpha_mul_pderiv_W0 hR.multiAffine hΔR hsr.1 v]
        -- Show `eval (poleW0 R x) (pderiv v R) = 0` by polynomial continuity in `s`!
        let q : Polynomial K :=
          eval₂ Polynomial.C (fun w ↦
            if w = bot4V then Polynomial.C (poleW0 R x bot4V) + Polynomial.X
            else Polynomial.C (poleW0 R x w)) (pderiv v R)
        have hq_eval (s : K) : q.eval s = eval (splitProfX R (xShift0 R x s)) (pderiv v R) := by
          have hgen (F : MvPolynomial (Vertex 4) K) :
              (eval₂ Polynomial.C (fun w ↦
                if w = bot4V then Polynomial.C (poleW0 R x bot4V) + Polynomial.X
                else Polynomial.C (poleW0 R x w)) F).eval s =
                eval (update (poleW0 R x) bot4V (poleW0 R x bot4V + s)) F := by
            induction F using MvPolynomial.induction_on with
            | C a => simp
            | add p r hp hr => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hr]
            | mul_X p w ih =>
              simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, map_mul, eval_X, ih]
              congr 1
              by_cases hw : w = bot4V
              · subst hw; simp [update_self]
              · simp [hw]
          rw [splitProfX_xShift0]; exact hgen (pderiv v R)
        have hq0 : q = 0 := by
          by_contra hq_ne
          -- For all `s` avoiding the roots of `(splitRegPoly R * clearedGradY R (lagW3 n₀)) (xShift0 R x s)`, `q.eval s = 0`!
          let regP : Polynomial K :=
            eval₂ Polynomial.C (fun i : Fin 4 ↦
              if i = 0 then Polynomial.X - Polynomial.C (MvPolynomial.eval (midTriple x) (allDegGamma R) / MvPolynomial.eval (midTriple x) (allDegAlpha R))
              else Polynomial.C (x i)) (splitRegPoly R * clearedGradY R (lagW3 n₀))
          have hregP_eval (s : K) : regP.eval s = eval (xShift0 R x s) (splitRegPoly R * clearedGradY R (lagW3 n₀)) := by
            have hgen (F : MvPolynomial (Fin 4) K) :
                (eval₂ Polynomial.C (fun i : Fin 4 ↦
                  if i = 0 then Polynomial.X - Polynomial.C (MvPolynomial.eval (midTriple x) (allDegGamma R) / MvPolynomial.eval (midTriple x) (allDegAlpha R))
                  else Polynomial.C (x i)) F).eval s = eval (xShift0 R x s) F := by
              induction F using MvPolynomial.induction_on with
              | C a => simp
              | add p r hp hr => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hr]
              | mul_X p i ih =>
                simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, map_mul, eval_X, ih]
                congr 1
                by_cases hi : i = 0
                · subst hi; simp [xShift0]
                · simp [hi, xShift0]
            exact hgen (splitRegPoly R * clearedGradY R (lagW3 n₀))
          have hregP_ne : regP ≠ 0 := by
            intro h0
            have hs0 : xShift0 R x (x 0 + MvPolynomial.eval (midTriple x) (allDegGamma R) / MvPolynomial.eval (midTriple x) (allDegAlpha R)) = x := by
              funext i; fin_cases i <;> simp [xShift0]
            have h1 := congrArg (Polynomial.eval (x 0 + MvPolynomial.eval (midTriple x) (allDegGamma R) / MvPolynomial.eval (midTriple x) (allDegAlpha R))) h0
            rw [Polynomial.eval_zero, hregP_eval, hs0, map_mul] at h1
            exact hx h1
          let bad : Finset K := q.roots.toFinset ∪ regP.roots.toFinset
          obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset bad
          have hs_prod : eval (xShift0 R x s) (splitRegPoly R * clearedGradY R (lagW3 n₀)) ≠ 0 := by
            rw [← hregP_eval]
            intro h0
            exact hs (Finset.mem_union_right _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hregP_ne).mpr h0)))
          rw [map_mul] at hs_prod
          have hsr_s : IsSplitRegular R (xShift0 R x s) :=
            (eval_splitRegPoly_ne_zero_iff R _).mp (left_ne_zero_of_mul hs_prod)
          have hgn0_s : eval (splitProfY R (xShift0 R x s)) (pderiv (lagW3 n₀) R) ≠ 0 := by
            have hc := right_ne_zero_of_mul hs_prod
            rw [eval_clearedGradY R (lagW3 n₀) (xShift0 R x s) hsr_s.1 hsr_s.2.1] at hc
            exact right_ne_zero_of_mul hc
          have hvtop : v ≠ top4V := by
            intro h; subst h; exact absurd hle1 (by decide)
          have hs_q : q.eval s = 0 := by
            rw [hq_eval]
            exact eval_splitProfX_pderiv_eq_zero_of_revN1 hQ hΔ hW0R htopAB hregR hother
              hsr_s hgn0_s hvtop (Or.inl hle1)
          exact hs (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne).mpr hs_q)))
        have hW0_zero : eval (poleW0 R x) (pderiv v R) = 0 := by
          have h1 := congrArg (Polynomial.eval 0) hq0
          rw [Polynomial.eval_zero, hq_eval] at h1
          exact h1
        rw [hW0_zero, mul_zero]
      exact MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (hren0.trans (map_zero _).symm)
    · -- `v n₀ = true ∨ Cube.weight v = 3 ∨ v = top4V`: directly from `botTopDisc_degreeOf_eq_zero_of_revN1`!
      have hv' : v n₀ = true ∨ Cube.weight v = 3 ∨ v = bot4V ∨ v = top4V := by
        rcases hrest with h1 | h2 | h3
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inr h3))
      have hdeg := botTopDisc_degreeOf_eq_zero_of_revN1 hQ hα hΔ hW0 hW0R hα1 hA1 hB1
        htopAB hregR hn₀ hother m v hv'
      rw [hr1] at hdeg
      by_contra hne
      have hcoef : (homogPartBT 1 (shiftPolyBT (midProf m) (botTopDisc R))).coeff (Finsupp.single v 1) ≠ 0 := by
        rw [coeff_homogPartBT, ite_eq_left (by simp), coeff_single_shiftPolyBT_eq_pderiv]
        exact hne
      have hle := monomial_le_degreeOf v (mem_support_iff.mpr hcoef)
      rw [hdeg] at hle
      simp at hle

/-- **Order-1 Three-Term Zero-Sum Law on `{v | Cube.weight v = 2 ∧ v n₀ = false}`:**
at EVERY `m : Fin 3 → K`, the three weight-2 entries of `∇(botTopDisc (REV Q))(midProf m)` with
`v n₀ = false` sum to `0`! -/
theorem homogPartBT_one_botTopDisc_w2_zeroSum_of_revN1 [IsAlgClosed K] [CharZero K]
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
    (m : Fin 3 → K) :
    ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2 ∧ v n₀ = false),
      eval (midProf m) (pderiv v (botTopDisc (complementPoly Q))) = 0 := by
  classical
  set R := complementPoly Q
  have hR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
  have hαR := allDegAlpha_rev_ne_bt hα
  have hΔR := allDegDisc_rev_bt hΔ
  have hr_pos : 1 ≤ globalMinOrderBT hR := globalMinOrderBT_pos hR hαR hΔR
  by_cases hr2 : 2 ≤ globalMinOrderBT hR
  · refine Finset.sum_eq_zero fun v _ ↦ ?_
    have h10 : homogPartBT 1 (shiftPolyBT (midProf m) (botTopDisc R)) = 0 :=
      homogPartBT_lt_globalMinOrderBT_eq_zero hR (by omega) m
    have hcoeff := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff (Finsupp.single v 1)) h10
    rw [coeff_homogPartBT, ite_eq_left (by simp), coeff_single_shiftPolyBT_eq_pderiv,
      MvPolynomial.coeff_zero] at hcoeff
    exact hcoeff
  · have hr1 : globalMinOrderBT hR = 1 := by omega
    have hlay := homogPartBT_globalMinOrder_layer_deriv_zero hR hαR hΔR 1 m
    rw [hr1] at hlay
    have hsum_all := congrArg (MvPolynomial.eval 0) hlay
    rw [map_sum, map_zero] at hsum_all
    have hterm (v : Vertex 4) :
        eval 0 (pderiv v (homogPartBT 1 (shiftPolyBT (midProf m) (botTopDisc R)))) =
          eval (midProf m) (pderiv v (botTopDisc R)) := by
      rw [eval_pderiv_homogPartBT_one, eval_C, coeff_single_shiftPolyBT_eq_pderiv]
    have hsum_w2 : ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2),
        eval (midProf m) (pderiv v (botTopDisc R)) = 0 := by
      rw [← hsum_all]
      exact Finset.sum_congr rfl fun v _ ↦ (hterm v).symm
    have hsub : Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2 ∧ v n₀ = false) ⊆
        Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2) := by
      intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; exact hv.1
    rw [← Finset.sum_sdiff hsub] at hsum_w2
    have hsdiff0 : ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2) \
        Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 2 ∧ v n₀ = false),
        eval (midProf m) (pderiv v (botTopDisc R)) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      rw [Finset.mem_sdiff] at hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have htrue : v n₀ = true := by cases h : v n₀ <;> [exact absurd ⟨hv.1, h⟩ hv.2; rfl]
      exact pderiv_botTopDisc_midProf_eq_zero_of_revN1 hQ hα hΔ hW0 hW0R hα1 hA1 hB1
        htopAB hregR hn₀ hother m v (Or.inr (Or.inl htrue))
    rw [hsdiff0, zero_add] at hsum_w2
    exact hsum_w2

/-- **When `2 ≤ globalMinOrderBT hR` in `FlatPropBotPoleVanishRevN1`, the entire pole gradient
`eval (poleW0 R x) (pderiv v R)` vanishes for ALL `v : Vertex 4`!** -/
theorem eval_poleW0_pderiv_eq_zero_of_revN1_r2 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hΔ : allDegDisc Q = 0)
    (hr2 : 2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1)
    {x : Fin 4 → K} (hαR_x : eval (midTriple x) (allDegAlpha (complementPoly Q)) ≠ 0)
    (v : Vertex 4) :
    eval (poleW0 (complementPoly Q) x) (pderiv v (complementPoly Q)) = 0 := by
  set R := complementPoly Q
  have hR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
  have hΔR := allDegDisc_rev_bt hΔ
  have h10 : homogPartBT 1 (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) = 0 :=
    homogPartBT_lt_globalMinOrderBT_eq_zero hR (by omega) (midTriple x)
  have hcoeff := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff (Finsupp.single v 1)) h10
  rw [coeff_homogPartBT, ite_eq_left (by simp), coeff_single_shiftPolyBT_eq_pderiv,
    MvPolynomial.coeff_zero] at hcoeff
  have hmul := alpha_mul_pderiv_W0 hR.multiAffine hΔR hαR_x v
  rw [hcoeff] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left hαR_x

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
