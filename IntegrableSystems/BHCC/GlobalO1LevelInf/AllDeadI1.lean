module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.RegimeI1CruxY0

/-!
# Regime `I₁`: the `Block3(0)` wall forces `P ≡ 0` on `T₀` (`AllDeadI1`, lane L8y)

This module does **not** prove that Regime `I₁` is empty, and it does **not** exclude the all-dead
case on `T₀ = {u₁ = u₂ = u₃}`. It proves that the two existing kernel-checked results

* `tripleDead_y0_of_inRegimeI1` (lane L8v): in Regime `I₁` the slot `y₀` is dead on `T₀`, and
* `branch3B_dep_y_of_block3_wronskian` (`RegimeI1Delta`): given the `Block3(0)` wall, a nonzero
  `a1Poly P m` has a ratio `b1Poly P m / a1Poly P m` that depends on every `y_s`,

are incompatible unless `a1Poly P 0 = 0`. In Regime `I₁`, `P|_{T₀} = (u₀ - t) · R` with `R` free of
`u₀`, and `(a1Poly P 0, b1Poly P 0)` are the coefficients of `R`. So:

* `a1Poly_zero_yWronskian_eq_zero`: if `y_s` is dead on `T₀`, the `y_s`-Wronskian of
  `(a1Poly P 0, b1Poly P 0)` vanishes.
* `a1Poly_zero_eq_zero_of_wall`: an `AllDegCandidate` in Regime `I₁` that satisfies the wall has
  `a1Poly P 0 = 0`.
* `rename_tripleCollapse_topASub_eq_zero_of_wall`, `tripleAllDead_of_wall`: such a `P` has
  `topASub P ≡ 0` on `T₀`, so it is all-dead on `T₀` (`TripleAllDead P`).
* `tripleZero_of_hypBlock3WallZero`: under `HypBlock3WallZero K`, every `AllDegCandidate` in Regime
  `I₁` vanishes identically on `T₀` (`TripleZero P`).
* `gapRegimeI1_of_hypBlock3WallZero_of_hypTripleNotZero`:
  `HypBlock3WallZero K → HypTripleNotZero K → GapRegimeI1 K`. So `HypRegimeI1Branch3B K` is not
  needed for Regime `I₁`.
* `gapRegimeI1_of_hypBlock3WallZero_of_hypRegimeI1AllDead`: the wall and the exclusion of the
  all-dead case in Regime `I₁` give `GapRegimeI1 K`.

Open statements named here: `HypTripleNotZero K` (no `AllDegCandidate` vanishes identically on `T₀`)
and `HypRegimeI1AllDead K` (no `AllDegCandidate` in Regime `I₁` is all-dead on `T₀`).
`HypBlock3WallZero K` (module `Block3Wall`) is open as well. Section 6 names three statements that
have paper proofs only (`HypBlock3DeadY0B`, `HypBlock3DeadBU1`, `HypTripleDeadY0Split`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

noncomputable section

section AllDeadI1

variable {K : Type*} [Field K]

/-! ## 1. Profiles on `D` and on `T₀` -/

/-- Changing `y_s` in a `D`-profile is an update at the vertex `w3Sub s`. -/
private theorem w1DiagProfile_update_y (x₀ x₁ : K) (w : Fin 6 → K) (y : Fin 4 → K) (s : Fin 4)
    (c : K) :
    w1DiagProfile x₀ x₁ w (update y s c) = update (w1DiagProfile x₀ x₁ w y) (w3Sub s) c := by
  have h3 : ∀ v : NonTop4, Cube.weight v.1 ≠ 0 → Cube.weight v.1 ≠ 1 → Cube.weight v.1 ≠ 2 →
      w3Sub (lagW3Idx v.1) = v := by decide
  have hs : ∀ s : Fin 4, Cube.weight (w3Sub s).1 ≠ 0 ∧ Cube.weight (w3Sub s).1 ≠ 1 ∧
      Cube.weight (w3Sub s).1 ≠ 2 ∧ lagW3Idx (w3Sub s).1 = s := by decide
  funext v
  by_cases hv : v = w3Sub s
  · subst hv
    obtain ⟨a, b, c', d⟩ := hs s
    rw [update_self]
    simp only [w1DiagProfile, a, b, c', d, if_false, update_self]
  · rw [update_of_ne hv]
    dsimp only [w1DiagProfile]
    split_ifs with ha hb hc
    · rfl
    · rfl
    · rfl
    · have hne : lagW3Idx v.1 ≠ s := fun heq ↦ hv (by rw [← h3 v ha hb hc, heq])
      rw [update_of_ne hne]

/-- A `D`-profile with `u₀` moved lies on `T₀`. -/
private theorem update_w1Diag_comp_tripleCollapse (x₀ x₁ : K) (w : Fin 6 → K) (y : Fin 4 → K)
    (a : K) :
    update (w1DiagProfile x₀ x₁ w y) (w1Sub 0) a ∘ tripleCollapse =
      update (w1DiagProfile x₀ x₁ w y) (w1Sub 0) a := by
  have hc : ∀ v : NonTop4, tripleCollapse v = v ∨
      (v ≠ w1Sub 0 ∧ tripleCollapse v = w1Sub 1 ∧ Cube.weight v.1 = 1) := by decide
  have h1 : (w1Sub 1 : NonTop4) ≠ w1Sub 0 ∧ Cube.weight (w1Sub 1).1 = 1 := by decide
  funext v
  rcases hc v with h | ⟨hne, htc, hw⟩
  · rw [Function.comp_apply, h]
  · rw [Function.comp_apply, htc, update_of_ne h1.1, update_of_ne hne]
    simp [w1DiagProfile, hw, h1.2]

private theorem update_comp_fixed {c : NonTop4 → NonTop4} {v : NonTop4}
    (hcv : ∀ y, c y = v ↔ y = v) (f : NonTop4 → K) (t : K) :
    update f v t ∘ c = update (f ∘ c) v t := by
  classical
  funext y
  simp only [Function.comp_apply]
  by_cases hy : y = v
  · subst hy; rw [(hcv y).mpr rfl, update_self, update_self]
  · rw [update_of_ne hy, update_of_ne (fun h ↦ hy ((hcv y).mp h))]; rfl

/-- In Regime `I₁`, moving `u₀` off a `D`-profile by `1` evaluates `∂_{u₀}` of `A` and `B`. -/
private theorem eval_update_w1Diag_eq_pderiv {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hI1 : InRegimeI1 P) (x₀ x₁ : K) (w : Fin 6 → K) (y : Fin 4 → K) :
    eval (update (w1DiagProfile x₀ x₁ w y) (w1Sub 0) (x₁ + 1)) (topASub P) =
        eval (w1DiagProfile x₀ x₁ w y) (pderiv (w1Sub 0) (topASub P)) ∧
      eval (update (w1DiagProfile x₀ x₁ w y) (w1Sub 0) (x₁ + 1)) (topBSub P) =
        eval (w1DiagProfile x₀ x₁ w y) (pderiv (w1Sub 0) (topBSub P)) := by
  have hAdeg : (topASub P).degreeOf (w1Sub 0) ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) _
  have hBdeg : (topBSub P).degreeOf (w1Sub 0) ≤ 1 := degreeOf_restrictNonTop_le hMA _
  obtain ⟨d, hd⟩ : ∃ d : NonTop4 → K, d = w1DiagProfile x₀ x₁ w y := ⟨_, rfl⟩
  rw [← hd]
  have hd0 : d (w1Sub 0) = x₁ := by
    have hw : Cube.weight (w1Sub 0).1 = 1 := by decide
    rw [hd]; simp [w1DiagProfile, hw]
  have hform : (fun v : NonTop4 ↦ if Cube.weight v.1 = 1 then x₁ else d v) = d := by
    funext v
    by_cases h1 : Cube.weight v.1 = 1
    · rw [if_pos h1, hd]; simp [w1DiagProfile, h1]
    · rw [if_neg h1]
  obtain ⟨hA0, hB0⟩ := eval_topABSub_w1Const_eq_zero_of_inRegimeI1 hMA hI1 x₁ d
  rw [hform] at hA0 hB0
  have eA1 := eval_update_of_degreeOf_le_one hAdeg d (x₁ + 1)
  have eA0 := eval_update_of_degreeOf_le_one hAdeg d (d (w1Sub 0))
  have eB1 := eval_update_of_degreeOf_le_one hBdeg d (x₁ + 1)
  have eB0 := eval_update_of_degreeOf_le_one hBdeg d (d (w1Sub 0))
  rw [update_eq_self, hd0] at eA0 eB0
  constructor
  · linear_combination eA1 - eA0 + hA0
  · linear_combination eB1 - eB0 + hB0

/-! ## 2. A dead `y_s` on `T₀` and the pair `(a1Poly P 0, b1Poly P 0)` -/

/-- If `y_s` is dead on `T₀`, then `(∂_{u₀} A, ∂_{u₀} B)` on `D` is proportional before and after
a change of `y_s`. -/
theorem w1Diag_pderiv_prop_of_tripleDead {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hI1 : InRegimeI1 P) {s : Fin 4} (hdead : TripleDead P (w3Sub s))
    (x₀ x₁ : K) (w : Fin 6 → K) (y : Fin 4 → K) (c : K) :
    eval (w1DiagProfile x₀ x₁ w (update y s c)) (pderiv (w1Sub 0) (topBSub P)) *
        eval (w1DiagProfile x₀ x₁ w y) (pderiv (w1Sub 0) (topASub P)) =
      eval (w1DiagProfile x₀ x₁ w y) (pderiv (w1Sub 0) (topBSub P)) *
        eval (w1DiagProfile x₀ x₁ w (update y s c)) (pderiv (w1Sub 0) (topASub P)) := by
  obtain ⟨hA, hB⟩ := eval_update_w1Diag_eq_pderiv hMA hI1 x₀ x₁ w y
  obtain ⟨hA', hB'⟩ := eval_update_w1Diag_eq_pderiv hMA hI1 x₀ x₁ w (update y s c)
  have hne : (w3Sub s : NonTop4) ≠ w1Sub 0 :=
    (by decide : ∀ s : Fin 4, (w3Sub s : NonTop4) ≠ w1Sub 0) s
  have hf' : update (w1DiagProfile x₀ x₁ w (update y s c)) (w1Sub 0) (x₁ + 1) =
      update (update (w1DiagProfile x₀ x₁ w y) (w1Sub 0) (x₁ + 1)) (w3Sub s) c := by
    rw [w1DiagProfile_update_y]
    exact Function.update_comm hne _ _ _
  have key := collapse_indep_of_wronskian_zero hMA (tripleFreeSlot_w3Sub s) hdead
    (update (w1DiagProfile x₀ x₁ w y) (w1Sub 0) (x₁ + 1)) c
  rw [update_comp_fixed (tripleFreeSlot_w3Sub s), update_w1Diag_comp_tripleCollapse] at key
  rw [← hA, ← hB, ← hA', ← hB', hf']
  exact key

/-- `aeval w1DiagMap` keeps degree at most one in `y_s`. -/
private theorem degreeOf_aeval_w1DiagMap_le [Infinite K] (s : Fin 4) (Q : MvPolynomial NonTop4 K)
    (hQ : ∀ v : NonTop4, Q.degreeOf v ≤ 1) :
    (aeval (w1DiagMap (K := K)) Q).degreeOf (Sum.inr (Sum.inr s)) ≤ 1 := by
  classical
  have hQ1 : Q.degreeOf ⟨lagW3 s, lagW3_ne_top4V s⟩ ≤ 1 := hQ _
  have hnot (R : MvPolynomial NonTop4 K) (hR : ⟨lagW3 s, lagW3_ne_top4V s⟩ ∉ R.vars) :
      (aeval (w1DiagMap (K := K)) R).degreeOf (Sum.inr (Sum.inr s)) = 0 := by
    have hmap_deg (v : NonTop4) (hne : v ≠ ⟨lagW3 s, lagW3_ne_top4V s⟩) :
        (w1DiagMap (K := K) v).degreeOf (Sum.inr (Sum.inr s)) = 0 := by
      dsimp only [w1DiagMap]
      split_ifs with h0 h1 h2
      · exact MvPolynomial.degreeOf_X_of_ne (fun h ↦ by cases h)
      · exact MvPolynomial.degreeOf_X_of_ne (fun h ↦ by cases h)
      · exact MvPolynomial.degreeOf_X_of_ne (fun h ↦ by cases h)
      · have hw3 : Cube.weight v.1 = 3 := by
          have hle := Cube.CountingCompletion.weight_le v.1
          have hne4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
          omega
        have hidx_ne : lagW3Idx v.1 ≠ s := fun heq ↦ hne (Subtype.ext (by
          have := (by decide : ∀ w : Vertex 4, Cube.weight w = 3 → lagW3 (lagW3Idx w) = w) v.1 hw3
          rw [← this, heq]))
        exact MvPolynomial.degreeOf_X_of_ne (fun h ↦ hidx_ne (Sum.inr.inj (Sum.inr.inj h)).symm)
    rw [R.as_sum, map_sum]
    refine Nat.eq_zero_of_le_zero ((degreeOf_sum_le _ _ _).trans (Finset.sup_le fun d hd ↦ ?_))
    rw [aeval_monomial, algebraMap_eq]
    refine (degreeOf_mul_le _ _ _).trans ?_
    rw [degreeOf_C, zero_add]
    have hprod_deg : (d.prod fun v e ↦ (w1DiagMap (K := K) v) ^ e).degreeOf (Sum.inr (Sum.inr s)) ≤
        ∑ v ∈ d.support, ((w1DiagMap (K := K) v) ^ d v).degreeOf (Sum.inr (Sum.inr s)) :=
      degreeOf_prod_le _ _ _
    have hsum0 : (∑ v ∈ d.support, ((w1DiagMap (K := K) v) ^ d v).degreeOf (Sum.inr (Sum.inr s))) = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by
        have hne : v ≠ ⟨lagW3 s, lagW3_ne_top4V s⟩ := fun heq ↦
          hR ((mem_vars_iff_mem_support _).mpr ⟨d, hd, heq ▸ hv⟩)
        exact Nat.eq_zero_of_le_zero ((degreeOf_pow_le _ _ _).trans (by rw [hmap_deg v hne, mul_zero]))
    rw [hsum0] at hprod_deg; exact hprod_deg
  have hsplit := eq_X_mul_pderiv_add_evalZeroVar hQ1
  conv_lhs => rw [hsplit]
  rw [map_add, map_mul]
  have hX : aeval (w1DiagMap (K := K)) (X (R := K) ⟨lagW3 s, lagW3_ne_top4V s⟩) =
      X (Sum.inr (Sum.inr s)) := by
    have hw3 : Cube.weight (lagW3 s) = 3 := weight_lagW3 s
    have hidx : lagW3Idx (lagW3 s) = s :=
      (by decide : ∀ s : Fin 4, lagW3Idx (lagW3 s) = s) s
    simp [w1DiagMap, hw3, hidx]
  rw [hX]
  refine (degreeOf_add_le _ _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_mul_le _ _ _).trans ?_
    rw [degreeOf_X_self, hnot _ (notMem_vars_pderiv_of_degreeOf_le_one hQ1)]
  · rw [hnot _ (notMem_vars_evalZeroVar _ Q)]; exact Nat.zero_le 1

/-- **If `y_s` is dead on `T₀` in Regime `I₁`, the `y_s`-Wronskian of `(a1Poly P 0, b1Poly P 0)`
vanishes.** -/
theorem a1Poly_zero_yWronskian_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hI1 : InRegimeI1 P) {s : Fin 4} (hdead : TripleDead P (w3Sub s)) :
    pderiv (Sum.inr (Sum.inr s)) (b1Poly P 0) * a1Poly P 0 -
      b1Poly P 0 * pderiv (Sum.inr (Sum.inr s)) (a1Poly P 0) = 0 := by
  have hAdeg : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (hMA u)) v
  have hBdeg : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le hMA v
  have ha_deg : (a1Poly P 0).degreeOf (Sum.inr (Sum.inr s)) ≤ 1 :=
    degreeOf_aeval_w1DiagMap_le s _ (fun v ↦ (degreeOf_pderiv_le' (w1Sub 0) v _).trans (hAdeg v))
  have hb_deg : (b1Poly P 0).degreeOf (Sum.inr (Sum.inr s)) ≤ 1 :=
    degreeOf_aeval_w1DiagMap_le s _ (fun v ↦ (degreeOf_pderiv_le' (w1Sub 0) v _).trans (hBdeg v))
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (one_ne_zero : (1 : MvPolynomial (Fin 2 ⊕ Fin 6 ⊕ Fin 4) K) ≠ 0) fun pt _ ↦ ?_
  obtain ⟨t, ht⟩ : ∃ t : K, t = pt (Sum.inr (Sum.inr s)) + 1 := ⟨_, rfl⟩
  have hpt : w1DiagPt (pt (Sum.inl 0)) (pt (Sum.inl 1)) (fun i ↦ pt (Sum.inr (Sum.inl i)))
      (fun i ↦ pt (Sum.inr (Sum.inr i))) = pt := by
    funext z
    rcases z with i | i | i
    · fin_cases i <;> rfl
    · rfl
    · rfl
  have hupd : w1DiagPt (pt (Sum.inl 0)) (pt (Sum.inl 1)) (fun i ↦ pt (Sum.inr (Sum.inl i)))
      (update (fun i ↦ pt (Sum.inr (Sum.inr i))) s t) = update pt (Sum.inr (Sum.inr s)) t := by
    funext z
    rcases z with i | i | i
    · rw [update_of_ne (by simp)]; exact congrFun hpt (Sum.inl i)
    · rw [update_of_ne (by simp)]; exact congrFun hpt (Sum.inr (Sum.inl i))
    · by_cases his : i = s
      · subst his
        rw [update_self]
        show update (fun j ↦ pt (Sum.inr (Sum.inr j))) i t i = t
        rw [update_self]
      · have hne' : (Sum.inr (Sum.inr i) : Fin 2 ⊕ Fin 6 ⊕ Fin 4) ≠ Sum.inr (Sum.inr s) :=
          fun h ↦ his (Sum.inr.inj (Sum.inr.inj h))
        rw [update_of_ne hne']
        show update (fun j ↦ pt (Sum.inr (Sum.inr j))) s t i = pt (Sum.inr (Sum.inr i))
        rw [update_of_ne his]
  have ea := eval_a1Poly P 0 (pt (Sum.inl 0)) (pt (Sum.inl 1)) (fun i ↦ pt (Sum.inr (Sum.inl i)))
    (fun i ↦ pt (Sum.inr (Sum.inr i)))
  have eb := eval_b1Poly P 0 (pt (Sum.inl 0)) (pt (Sum.inl 1)) (fun i ↦ pt (Sum.inr (Sum.inl i)))
    (fun i ↦ pt (Sum.inr (Sum.inr i)))
  have ea' := eval_a1Poly P 0 (pt (Sum.inl 0)) (pt (Sum.inl 1)) (fun i ↦ pt (Sum.inr (Sum.inl i)))
    (update (fun i ↦ pt (Sum.inr (Sum.inr i))) s t)
  have eb' := eval_b1Poly P 0 (pt (Sum.inl 0)) (pt (Sum.inl 1)) (fun i ↦ pt (Sum.inr (Sum.inl i)))
    (update (fun i ↦ pt (Sum.inr (Sum.inr i))) s t)
  rw [hpt] at ea eb
  rw [hupd] at ea' eb'
  have hprop := w1Diag_pderiv_prop_of_tripleDead hMA hI1 hdead (pt (Sum.inl 0)) (pt (Sum.inl 1))
    (fun i ↦ pt (Sum.inr (Sum.inl i))) (fun i ↦ pt (Sum.inr (Sum.inr i))) t
  rw [← ea, ← eb, ← ea', ← eb'] at hprop
  have hA1 := eval_update_of_degreeOf_le_one ha_deg pt t
  have hA0 := eval_update_of_degreeOf_le_one ha_deg pt (pt (Sum.inr (Sum.inr s)))
  have hB1 := eval_update_of_degreeOf_le_one hb_deg pt t
  have hB0 := eval_update_of_degreeOf_le_one hb_deg pt (pt (Sum.inr (Sum.inr s)))
  rw [update_eq_self] at hA0 hB0
  rw [ht] at hA1 hB1 hprop
  rw [map_sub, map_mul, map_mul]
  linear_combination hprop - eval pt (a1Poly P 0) * (hB1 - hB0) +
    eval pt (b1Poly P 0) * (hA1 - hA0)

/-! ## 3. The wall forces `a1Poly P 0 = 0` -/

/-- **Under the `Block3(0)` wall, a dead `y_s` on `T₀` forces `a1Poly P 0 = 0`.** -/
theorem a1Poly_zero_eq_zero_of_wall_of_tripleDead [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hI1 : InRegimeI1 P)
    (hWall : ∀ s : Fin 4, ∃ (x₁' : K) (f : NonTop4 → K),
      eval (block3Profile 0 x₁' f) (wronskianSub P ⟨lagW3 s, lagW3_ne_top4V s⟩) ≠ 0)
    {s : Fin 4} (hdead : TripleDead P (w3Sub s)) : a1Poly P 0 = 0 := by
  by_contra hne
  have hdep := branch3B_dep_y_of_block3_wronskian h hI1 hWall (i := (0 : Fin 5).succAbove s)
    (Fin.succAbove_ne 0 s) 0 hne
  rw [dIdx_succAbove 0 s] at hdep
  exact hdep (a1Poly_zero_yWronskian_eq_zero h.multiAffine hI1 hdead)

/-- **Under the `Block3(0)` wall, an `AllDegCandidate` in Regime `I₁` has `a1Poly P 0 = 0`.** -/
theorem a1Poly_zero_eq_zero_of_wall [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hI1 : InRegimeI1 P)
    (hWall : ∀ s : Fin 4, ∃ (x₁' : K) (f : NonTop4 → K),
      eval (block3Profile 0 x₁' f) (wronskianSub P ⟨lagW3 s, lagW3_ne_top4V s⟩) ≠ 0) :
    a1Poly P 0 = 0 :=
  a1Poly_zero_eq_zero_of_wall_of_tripleDead h hI1 hWall (tripleDead_y0_of_inRegimeI1 h hI1)

/-! ## 4. From `∂_{u₀}` on `D` to vanishing on `T₀` -/

private theorem tripleCollapse_diagCollapse_cases' (v : NonTop4) :
    (v = w1Sub 0 ∧ diagCollapse v = w1Sub 0) ∨
    (v ≠ w1Sub 0 ∧ tripleCollapse v = w1Sub 1 ∧ diagCollapse v = w1Sub 0) ∨
    (v ≠ w1Sub 0 ∧ tripleCollapse v = v ∧ diagCollapse v = v) := by
  revert v; decide

/-- A polynomial of degree at most one in `u₀` that vanishes on `D` together with its
`u₀`-derivative vanishes on `T₀`. -/
theorem rename_tripleCollapse_eq_zero_of_diag [Infinite K] {R : MvPolynomial NonTop4 K}
    (hdeg : R.degreeOf (w1Sub 0) ≤ 1)
    (hR0 : ∀ g : NonTop4 → K, eval (fun v : NonTop4 ↦ g (diagCollapse v)) R = 0)
    (hR1 : aeval (w1DiagMap (K := K)) (pderiv (w1Sub 0) R) = 0) :
    rename tripleCollapse R = 0 := by
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun g _ ↦ ?_
  rw [eval_rename]
  obtain ⟨f, hf⟩ : ∃ f : NonTop4 → K, f = g ∘ tripleCollapse := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : K, t = g (w1Sub 1) := ⟨_, rfl⟩
  rw [← hf]
  have hD : update f (w1Sub 0) t =
      fun v : NonTop4 ↦ (update g (w1Sub 0) t) (diagCollapse v) := by
    funext v
    rcases tripleCollapse_diagCollapse_cases' v with ⟨rfl, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [update_self, h2, update_self]
    · rw [update_of_ne h1, h3, update_self, hf, Function.comp_apply, h2, ht]
    · rw [update_of_ne h1, h3, update_of_ne h1, hf, Function.comp_apply, h2]
  have hRd : eval (update f (w1Sub 0) t) R = 0 := by rw [hD]; exact hR0 _
  have hdR : eval (update f (w1Sub 0) t) (pderiv (w1Sub 0) R) = 0 := by
    have hcomp : (fun v : NonTop4 ↦ (update g (w1Sub 0) t) (diagCollapse v)) =
        update g (w1Sub 0) t ∘ diagCollapse := rfl
    rw [hD, hcomp, comp_diagCollapse_eq, ← eval_w1DiagMap_eq, hR1, map_zero]
  have eF := eval_update_of_degreeOf_le_one hdeg f (f (w1Sub 0))
  rw [update_eq_self] at eF
  have eD := eval_update_of_degreeOf_le_one hdeg f t
  have eD1 := eval_update_of_degreeOf_le_one hdeg f (t + 1)
  have eDd0 := eval_update_of_degreeOf_le_one hdeg (update f (w1Sub 0) t) t
  have eDd1 := eval_update_of_degreeOf_le_one hdeg (update f (w1Sub 0) t) (t + 1)
  simp only [Function.update_idem] at eDd0 eDd1
  linear_combination eF + f (w1Sub 0) * ((eDd1 - eD1) - (eDd0 - eD) + hdR) - eDd0 + hRd - t * hdR

/-- `P` vanishes identically on `T₀`. -/
def TripleZero (P : MvPolynomial (Vertex 4) K) : Prop :=
  rename tripleCollapse (topASub P) = 0 ∧ rename tripleCollapse (topBSub P) = 0

/-- A polynomial that vanishes on `T₀` is all-dead on `T₀`. -/
theorem tripleAllDead_of_tripleZero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hZ : TripleZero P) : TripleAllDead P :=
  tripleAllDead_of_topA_eq_zero hMA hZ.1

/-- In Regime `I₁`, `a1Poly P 0 = 0` gives `topASub P ≡ 0` on `T₀`. -/
theorem rename_tripleCollapse_topASub_eq_zero_of_a1Poly [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (hI1 : InRegimeI1 P)
    (ha : a1Poly P 0 = 0) : rename tripleCollapse (topASub P) = 0 :=
  rename_tripleCollapse_eq_zero_of_diag
    (degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) _)
    (fun g ↦ (eval_topAB_diagCollapse_eq_zero_of_inRegimeI1 hMA hI1 g).1) ha

/-- In Regime `I₁`, `b1Poly P 0 = 0` gives `topBSub P ≡ 0` on `T₀`. -/
theorem rename_tripleCollapse_topBSub_eq_zero_of_b1Poly [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (hI1 : InRegimeI1 P)
    (hb : b1Poly P 0 = 0) : rename tripleCollapse (topBSub P) = 0 :=
  rename_tripleCollapse_eq_zero_of_diag (degreeOf_restrictNonTop_le hMA _)
    (fun g ↦ (eval_topAB_diagCollapse_eq_zero_of_inRegimeI1 hMA hI1 g).2) hb

/-- **Under the `Block3(0)` wall, an `AllDegCandidate` in Regime `I₁` has `topASub P ≡ 0` on
`T₀`.** -/
theorem rename_tripleCollapse_topASub_eq_zero_of_wall [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) (hI1 : InRegimeI1 P)
    (hWall : ∀ s : Fin 4, ∃ (x₁' : K) (f : NonTop4 → K),
      eval (block3Profile 0 x₁' f) (wronskianSub P ⟨lagW3 s, lagW3_ne_top4V s⟩) ≠ 0) :
    rename tripleCollapse (topASub P) = 0 :=
  rename_tripleCollapse_topASub_eq_zero_of_a1Poly h.multiAffine hI1
    (a1Poly_zero_eq_zero_of_wall h hI1 hWall)

/-- **Under the `Block3(0)` wall, an `AllDegCandidate` in Regime `I₁` is all-dead on `T₀`.** -/
theorem tripleAllDead_of_wall [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hI1 : InRegimeI1 P)
    (hWall : ∀ s : Fin 4, ∃ (x₁' : K) (f : NonTop4 → K),
      eval (block3Profile 0 x₁' f) (wronskianSub P ⟨lagW3 s, lagW3_ne_top4V s⟩) ≠ 0) :
    TripleAllDead P :=
  tripleAllDead_of_topA_eq_zero h.multiAffine
    (rename_tripleCollapse_topASub_eq_zero_of_wall h hI1 hWall)

/-! ## 5. Statements for all candidates -/

/-- **Under `HypBlock3WallZero K`, every `AllDegCandidate` in Regime `I₁` vanishes on `T₀`.** -/
theorem tripleZero_of_hypBlock3WallZero [Infinite K] (H : HypBlock3WallZero K)
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) (hI1 : InRegimeI1 P) :
    TripleZero P := by
  have hW := hypBlock3Wall_of_zero H
  have hI1' := inRegimeI1_invertPoly h.multiAffine hI1
  have h' := allDegCandidate_invertPoly h
  have ha : a1Poly P 0 = 0 := a1Poly_zero_eq_zero_of_wall h hI1 (hW P h hI1)
  have ha' : a1Poly (invertPoly P) 0 = 0 :=
    a1Poly_zero_eq_zero_of_wall h' hI1' (hW _ h' hI1')
  have hb : b1Poly P 0 = 0 := by
    by_contra hb
    exact a1Poly_invertPoly_ne_zero_of_b1Poly_ne_zero h.multiAffine hI1 hb ha'
  exact ⟨rename_tripleCollapse_topASub_eq_zero_of_a1Poly h.multiAffine hI1 ha,
    rename_tripleCollapse_topBSub_eq_zero_of_b1Poly h.multiAffine hI1 hb⟩

/-- **Open statement.** No `AllDegCandidate` vanishes identically on `T₀`. -/
def HypTripleNotZero (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P → ¬ TripleZero P

/-- **Open statement (the all-dead case of Regime `I₁`).** No `AllDegCandidate` in Regime `I₁` is
all-dead on `T₀`. -/
def HypRegimeI1AllDead (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P → InRegimeI1 P → ¬ TripleAllDead P

theorem hypTripleNotZero_of_hypTripleAliveT0 [Infinite K] (H : HypTripleAliveT0 K) :
    HypTripleNotZero K :=
  fun P h hZ ↦ H P h (tripleAllDead_of_tripleZero h.multiAffine hZ)

theorem hypRegimeI1AllDead_of_gapRegimeI1 (H : GapRegimeI1 K) : HypRegimeI1AllDead K :=
  fun P h hI1 _ ↦ H P h hI1

/-- **Conditional closure of Regime `I₁` without Branch 3B.** -/
theorem gapRegimeI1_of_hypBlock3WallZero_of_hypTripleNotZero [Infinite K]
    (H : HypBlock3WallZero K) (HZ : HypTripleNotZero K) : GapRegimeI1 K :=
  fun P h hI1 ↦ HZ P h (tripleZero_of_hypBlock3WallZero H h hI1)

/-- **The wall and the exclusion of the all-dead case close Regime `I₁`.** -/
theorem gapRegimeI1_of_hypBlock3WallZero_of_hypRegimeI1AllDead [Infinite K]
    (H : HypBlock3WallZero K) (HD : HypRegimeI1AllDead K) : GapRegimeI1 K :=
  fun P h hI1 ↦ HD P h hI1
    (tripleAllDead_of_wall h hI1 (hypBlock3Wall_of_zero H P h hI1))

/-- **Exact form for one candidate.** An `AllDegCandidate` in Regime `I₁` either has
`topASub P ≡ 0` on `T₀`, or `W_{lagW3 0}(P)` vanishes at every point of `Block3(0)`. -/
theorem topASub_eq_zero_or_wall_fails [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hI1 : InRegimeI1 P) :
    rename tripleCollapse (topASub P) = 0 ∨
      ∀ (x₁' : K) (f : NonTop4 → K),
        eval (block3Profile 0 x₁' f) (wronskianSub P ⟨lagW3 0, lagW3_ne_top4V 0⟩) = 0 := by
  by_cases hW0 : ∃ (x₁' : K) (f : NonTop4 → K),
      eval (block3Profile 0 x₁' f) (wronskianSub P ⟨lagW3 0, lagW3_ne_top4V 0⟩) ≠ 0
  · refine Or.inl (rename_tripleCollapse_topASub_eq_zero_of_wall h hI1 fun s ↦ ?_)
    by_cases hs : s = 0
    · subst hs; exact hW0
    · exact exists_block3Profile_wronskian_ne h s hs
  · refine Or.inr fun x₁' f ↦ ?_
    by_contra hne
    exact hW0 ⟨x₁', f, hne⟩

/-! ## 6. Statements with paper proofs only (dossier `o1-level-inf-l8y.md`, Theorems A⁺ and D)

These are **open** in Lean. Each has a paper proof in the dossier, submitted to an informal round.
They are named so that later lanes can formalize them or use them as explicit hypotheses. -/

/-- **Open in Lean (paper: Theorem D.2).** On `Block3(0)` the slots `y₀` and `b` are not both dead. -/
def HypBlock3DeadY0B (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P →
    rename blk0 (wronskianSub P (w3Sub 0)) = 0 → rename blk0 (wronskianSub P bSub) = 0 → False

/-- **Open in Lean (paper: Theorem D.1).** On `Block3(0)` the slots `b` and `u₁` are not both
dead. -/
def HypBlock3DeadBU1 (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P →
    rename blk0 (wronskianSub P bSub) = 0 → rename blk0 (wronskianSub P (w1Sub 1)) = 0 → False

/-- **Open in Lean (paper: Theorem A⁺).** If `y₀` is dead on `T₀`, then `P ≡ 0` on `T₀` or `y₀` is
dead on `N₀ = {w₀₂ = w₀₃}`. -/
def HypTripleDeadY0Split (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P → TripleDead P (w3Sub 0) →
    TripleZero P ∨
      WronskianZeroOnPair P (w2Sub 0 2 (by decide)) (w2Sub 0 3 (by decide)) (w3Sub 0)

/-- Under `HypTripleDeadY0Split K`, every `AllDegCandidate` in Regime `I₁` vanishes on `T₀` or has
`y₀` dead on `N₀`. -/
theorem tripleZero_or_pairDead_of_inRegimeI1 [Infinite K] (H : HypTripleDeadY0Split K)
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) (hI1 : InRegimeI1 P) :
    TripleZero P ∨
      WronskianZeroOnPair P (w2Sub 0 2 (by decide)) (w2Sub 0 3 (by decide)) (w3Sub 0) :=
  H P h (tripleDead_y0_of_inRegimeI1 h hI1)

/-- **Open in Lean (paper: Theorem E).** The shared-index slot `y₀` is alive on
`N₀ = {w₀₂ = w₀₃}`. The analogous statement for `{w₀₁ = w₀₂}` is `HypN3SharedNV K`
(module `Block3WallZero`). -/
def HypN0SharedNV (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P →
    ¬ WronskianZeroOnPair P (w2Sub 0 2 (by decide)) (w2Sub 0 3 (by decide)) (w3Sub 0)

/-- **Open in Lean (paper: Theorem A⁺⁺).** If `y₀` is dead on `T₀`, then `P ≡ 0` on `T₀`. -/
def HypTripleDeadY0Zero (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P → TripleDead P (w3Sub 0) → TripleZero P

/-- Theorem A⁺ and Theorem E give Theorem A⁺⁺. -/
theorem hypTripleDeadY0Zero_of_split_of_n0 (HS : HypTripleDeadY0Split K) (HN : HypN0SharedNV K) :
    HypTripleDeadY0Zero K :=
  fun P h hd ↦ (HS P h hd).resolve_right (HN P h)

/-- Under `HypTripleDeadY0Zero K`, every `AllDegCandidate` in Regime `I₁` vanishes on `T₀`. -/
theorem tripleZero_of_inRegimeI1_of_hypTripleDeadY0Zero [Infinite K] (H : HypTripleDeadY0Zero K)
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) (hI1 : InRegimeI1 P) : TripleZero P :=
  H P h (tripleDead_y0_of_inRegimeI1 h hI1)

/-- **Regime `I₁` from two statements about `T₀`, without the wall.** -/
theorem gapRegimeI1_of_hypTripleDeadY0Zero_of_hypTripleNotZero [Infinite K]
    (H : HypTripleDeadY0Zero K) (HZ : HypTripleNotZero K) : GapRegimeI1 K :=
  fun P h hI1 ↦ HZ P h (tripleZero_of_inRegimeI1_of_hypTripleDeadY0Zero H h hI1)

/-- Under `HypTripleDeadY0Zero K` and `HypTripleNotZero K`, the slot `y₀` is alive on `T₀` for
every `AllDegCandidate` (`HypTripleNV0 K`). -/
theorem hypTripleNV0_of_hypTripleDeadY0Zero_of_hypTripleNotZero
    (H : HypTripleDeadY0Zero K) (HZ : HypTripleNotZero K) : HypTripleNV0 K :=
  fun P h hd ↦ HZ P h (H P h hd)

end AllDeadI1

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
