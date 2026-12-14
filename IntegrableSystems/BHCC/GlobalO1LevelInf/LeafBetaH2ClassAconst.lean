module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2Omega6Kill
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafAlphaDischarge

/-!
# Leaf `(β)`, Hypothesis `H₂`, Class `(A-const)`: Normalization, `φ₁` Split, and `(I-trans)` Kill (`LeafBetaH2ClassAconst`)

Pure-kernel reductions for **Target 2.2, Class `(A-const)`** (`GapLeafBetaClassAconst K` of
`LeafBetaH2Split`) over **every infinite field `K` of arbitrary characteristic**:

1. **Exact Normalization to `P|_{S₁} = h · x` (`gapLeafBetaClassAconst_of_zero`):**
   - `levelInfStratum5c_commonTranslate`, `levelInfStratum5c_invertPoly`,
     `inRegimeI1_commonTranslate_iff`, `vanishFourS1Blocks_commonTranslate_iff`.
   - Every Class `(A-const)` candidate (finite `c ∈ K` via `commonTranslate c`, or `c = ∞` via
     `invertPoly`) normalizes cleanly to `c = 0`:
     `rename s1Collapse4 (topASub P) ≠ 0 ∧ rename s1Collapse4 (topBSub P) = 0`.
2. **Proposition A5 on `φ₁` (`phi1_branchI_or_branchII_const`):**
   For any normalized `AllDegCandidate P` (`rename s1Collapse4 (topASub P) ≠ 0`,
   `rename s1Collapse4 (topBSub P) = 0`), placement `φ₁` (`phi1Collapse5`) forces an exact
   dichotomy:
   - **Branch `(I)` (`Λ₂₃(0)`):** `A = B = 0` identically on `H₂₃ ∩ {y₀ = y₁ = 0}`:
     `rename pairCollapse23 (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) R)) = 0` for
     `R ∈ {topASub P, topBSub P}`;
   - **Branch `(II')` (constant solve on `{y₀ = 0}`):** `W_{y₁}|_{y₀=0} = W_{y₂}|_{y₀=0} = W_{y₃}|_{y₀=0} = 0`
     and `P|_{y₀ = 0}` has constant solve `c' ∈ K ∪ {∞}`:
     either `∃ c' : K, evalZeroVar (w3Sub 0) (topBSub P) = -(C c' * evalZeroVar (w3Sub 0) (topASub P)) ∧ evalZeroVar (w3Sub 0) (topASub P) ≠ 0`
     or `evalZeroVar (w3Sub 0) (topASub P) = 0 ∧ evalZeroVar (w3Sub 0) (topBSub P) ≠ 0`.
3. **Complete Elimination of Branch `(I-trans)` (`branchI_implies_dead_slot`):**
   In Branch `(I)`, assuming all five `(I-dead)` Wronskians are nonzero
   (`W_{y₀}|_{y₁=0} ≠ 0`, `W_{y₂}|_{y₁=0} ≠ 0`, `W_{y₀}|_{y₂=0} ≠ 0`, `W_{y₃}|_{y₂=0} ≠ 0`,
   `W_{y₀}|_{y₃=0} ≠ 0`), unified transfers on `φ₂`, `φ₃`, `φ₄ = zc4Collapse5` deduce
   `rename s1c1 (topBSub P) = 0`, `Λ₁₃(0)`, `rename s1c2 (topBSub P) = 0`, `Λ₁₂(0)`, and
   `rename s1c3 (topBSub P) = 0`, contradicting **`not_four_s1_blocks_topB_zero`**
   (`LeafBetaH2Omega6Kill`)!
4. **Strictly Narrower Reduction (`GapLeafBetaClassAconstNarrow`, `gapLeafBetaClassAconst_of_narrow`):**
   Reduces `GapLeafBetaClassAconst K` to normalized `P|_{S₁} = h · x` lying in **either**
   `(I-dead)` (one of the 5 degenerate codimension-1 Wronskians) **or** Branch `(II')`.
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

section LeafBetaH2ClassAconst

variable {K : Type*} [Field K]

/-! ## 1. Exact normalization of `GapLeafBetaClassAconst K` to `P|_{S₁} = h · x` (`c = 0`) -/

theorem commonTranslate_neg [Infinite K] (c : K) (P : MvPolynomial (Vertex 4) K) :
    commonTranslate (-c) (commonTranslate c P) = P := by
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial (Vertex 4) K)) one_ne_zero fun f _ ↦ ?_)
  rw [map_sub, commonTranslate, commonTranslate, AffineCubeConjugacy.eval_substitute,
    AffineCubeConjugacy.eval_substitute]
  have hfn : (fun v : Vertex 4 ↦ 1 * (1 * f v + -c) + c) = f := funext fun v ↦ by ring
  rw [hfn, sub_self]

private theorem invertPoly_invol [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) : invertPoly (invertPoly P) = P := by
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := ∏ v : Vertex 4, (X v : MvPolynomial (Vertex 4) K))
    (Finset.prod_ne_zero_iff.mpr fun v _ ↦ X_ne_zero v) fun f hf ↦ ?_)
  rw [map_prod, Finset.prod_ne_zero_iff] at hf
  have hfnz : ∀ v : Vertex 4, f v ≠ 0 := fun v ↦ by simpa using hf v (Finset.mem_univ v)
  have hinv_nz : ∀ v : Vertex 4, (f v)⁻¹ ≠ 0 := fun v ↦ inv_ne_zero (hfnz v)
  rw [map_sub, eval_invertPoly (isMultiAffine_invertPoly P) f hfnz,
    eval_invertPoly hMA (fun v ↦ (f v)⁻¹) hinv_nz]
  have hprod : (∏ v : Vertex 4, f v) * (∏ v : Vertex 4, (f v)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun v _ ↦ mul_inv_cancel₀ (hfnz v)
  have hinv2 : (fun v : Vertex 4 ↦ ((f v)⁻¹)⁻¹) = f := funext fun v ↦ inv_inv (f v)
  rw [hinv2, ← mul_assoc, hprod, one_mul, sub_self]

/-- `commonTranslate c` preserves `LevelInfStratum5c`. -/
theorem levelInfStratum5c_commonTranslate [Infinite K] (c : K) {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (h5c : LevelInfStratum5c P) :
    LevelInfStratum5c (commonTranslate c P) := by
  refine ⟨?_, ?_, ?_⟩
  · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial (Fin 5) K))
      one_ne_zero fun x _ ↦ ?_
    rw [eval_layerPoly_commonTranslate, h5c.1, map_zero]
  · intro x₀ x₁ x₂
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial (Fin 4) K))
      one_ne_zero fun y _ ↦ ?_
    rw [eval_topA]
    have hA_eq (R : MvPolynomial (Vertex 4) K) (hR : IsMultiAffine R) (a₀ a₁ a₂ : K) (w : Fin 4 → K) :
        eval (topProfile a₀ a₁ a₂ w 0) (pderiv top4V R) =
          eval (fun v : NonTop4 ↦ topProfile a₀ a₁ a₂ w 0 v.1) (topASub R) := by
      rw [topASub, eval_restrictNonTop]
      refine eval_congr_vars fun v hv ↦ ?_
      have hne : v ≠ top4V := fun he ↦ notMem_vars_pderiv_of_degreeOf_le_one (hR top4V) (he ▸ hv)
      simp [extTop4, hne]
    have hQMA : IsMultiAffine (commonTranslate c P) := fun v ↦ by
      rw [commonTranslate, degreeOf_substitute_eq_allDeg (fun _ ↦ 1) (fun _ ↦ c) (fun _ ↦ one_ne_zero)]
      exact hMA v
    rw [hA_eq _ hQMA, (eval_topABSub_commonTranslate c hMA _).1]
    have hshift : (fun v : NonTop4 ↦ topProfile x₀ x₁ x₂ y 0 v.1 + c) =
        fun v : NonTop4 ↦ topProfile (x₀ + c) (x₁ + c) (x₂ + c) (fun m ↦ y m + c) 0 v.1 := by
      funext v
      have hwt : Cube.weight v.1 = 0 ∨ Cube.weight v.1 = 1 ∨ Cube.weight v.1 = 2 ∨ Cube.weight v.1 = 3 :=
        (by decide : ∀ u : NonTop4, Cube.weight u.1 = 0 ∨ Cube.weight u.1 = 1 ∨ Cube.weight u.1 = 2 ∨ Cube.weight u.1 = 3) v
      rcases hwt with hw | hw | hw | hw <;> simp [topProfile, hw]
    rw [hshift, ← hA_eq P hMA, ← eval_topA, h5c.2.1, map_zero]
  · intro x₀ x₁ x₂
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial (Fin 4) K))
      one_ne_zero fun y _ ↦ ?_
    rw [eval_topB]
    have hB_eq (R : MvPolynomial (Vertex 4) K) (a₀ a₁ a₂ : K) (w : Fin 4 → K) :
        eval (topProfile a₀ a₁ a₂ w 0) R =
          eval (fun v : NonTop4 ↦ topProfile a₀ a₁ a₂ w 0 v.1) (topBSub R) := by
      rw [topBSub, eval_restrictNonTop]
      refine congrArg (fun g ↦ MvPolynomial.eval g R) (funext fun v ↦ ?_)
      by_cases hv : v = top4V
      · subst hv; simp [extTop4, topProfile, show Cube.weight top4V = 4 by decide]
      · simp [extTop4, hv]
    have hA_eq (R : MvPolynomial (Vertex 4) K) (hR : IsMultiAffine R) (a₀ a₁ a₂ : K) (w : Fin 4 → K) :
        eval (topProfile a₀ a₁ a₂ w 0) (pderiv top4V R) =
          eval (fun v : NonTop4 ↦ topProfile a₀ a₁ a₂ w 0 v.1) (topASub R) := by
      rw [topASub, eval_restrictNonTop]
      refine eval_congr_vars fun v hv ↦ ?_
      have hne : v ≠ top4V := fun he ↦ notMem_vars_pderiv_of_degreeOf_le_one (hR top4V) (he ▸ hv)
      simp [extTop4, hne]
    rw [hB_eq, (eval_topABSub_commonTranslate c hMA _).2]
    have hshift : (fun v : NonTop4 ↦ topProfile x₀ x₁ x₂ y 0 v.1 + c) =
        fun v : NonTop4 ↦ topProfile (x₀ + c) (x₁ + c) (x₂ + c) (fun m ↦ y m + c) 0 v.1 := by
      funext v
      have hwt : Cube.weight v.1 = 0 ∨ Cube.weight v.1 = 1 ∨ Cube.weight v.1 = 2 ∨ Cube.weight v.1 = 3 :=
        (by decide : ∀ u : NonTop4, Cube.weight u.1 = 0 ∨ Cube.weight u.1 = 1 ∨ Cube.weight u.1 = 2 ∨ Cube.weight u.1 = 3) v
      rcases hwt with hw | hw | hw | hw <;> simp [topProfile, hw]
    rw [hshift, ← hB_eq P, ← hA_eq P hMA, ← eval_topB, ← eval_topA, h5c.2.2, h5c.2.1,
      map_zero, mul_zero, add_zero]

/-- `invertPoly` preserves `LevelInfStratum5c`. -/
theorem levelInfStratum5c_invertPoly [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (h5c : LevelInfStratum5c P) :
    LevelInfStratum5c (invertPoly P) :=
  ⟨layerPoly_invertPoly_eq_zero hMA h5c.1,
    (topA_invertPoly_eq_zero_iff hMA).mpr h5c.2.2,
    (topB_invertPoly_eq_zero_iff hMA).mpr h5c.2.1⟩

/-- `commonTranslate c` preserves `InRegimeI1`. -/
theorem inRegimeI1_commonTranslate [Infinite K] (c : K) {P : MvPolynomial (Vertex 4) K}
    (hI1 : InRegimeI1 P) : InRegimeI1 (commonTranslate c P) := by
  intro x hx
  rw [commonTranslate, AffineCubeConjugacy.eval_substitute]
  refine hI1 (fun v ↦ 1 * x v + c) fun v hv ↦ ?_
  rw [hx v hv]

theorem inRegimeI1_commonTranslate_iff [Infinite K] (c : K) {P : MvPolynomial (Vertex 4) K} :
    InRegimeI1 (commonTranslate c P) ↔ InRegimeI1 P :=
  ⟨fun h ↦ by simpa only [commonTranslate_neg c P] using inRegimeI1_commonTranslate (-c) h,
   inRegimeI1_commonTranslate c⟩

/-- `commonTranslate c` preserves `VanishFourS1Blocks`. -/
theorem vanishFourS1Blocks_commonTranslate [Infinite K] (c : K) {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (h4 : VanishFourS1Blocks P) :
    VanishFourS1Blocks (commonTranslate c P) := by
  have hshift (x₀ x₁ : K) (w : Fin 6 → K) (y : Fin 4 → K) :
      (fun v : NonTop4 ↦ w1DiagProfile x₀ x₁ w y v + c) =
        w1DiagProfile (x₀ + c) (x₁ + c) (fun i ↦ w i + c) (fun m ↦ y m + c) := by
    funext v; unfold w1DiagProfile; split_ifs <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x₀ x₁ t w3 w4 w5 y
    have hAB := h4.1 (x₀ + c) (x₁ + c) (t + c) (w3 + c) (w4 + c) (w5 + c) (fun m ↦ y m + c)
    have hw : (fun i : Fin 6 ↦ (![t, t, t, w3, w4, w5] : Fin 6 → K) i + c) =
        ![t + c, t + c, t + c, w3 + c, w4 + c, w5 + c] := by funext i; fin_cases i <;> rfl
    rw [(eval_topABSub_commonTranslate c hMA _).1, (eval_topABSub_commonTranslate c hMA _).2,
      hshift, hw, hAB.1, hAB.2, mul_zero, add_zero]
    exact ⟨rfl, rfl⟩
  · intro x₀ x₁ t w1 w2 w5 y
    have hAB := h4.2.1 (x₀ + c) (x₁ + c) (t + c) (w1 + c) (w2 + c) (w5 + c) (fun m ↦ y m + c)
    have hw : (fun i : Fin 6 ↦ (![t, w1, w2, t, t, w5] : Fin 6 → K) i + c) =
        ![t + c, w1 + c, w2 + c, t + c, t + c, w5 + c] := by funext i; fin_cases i <;> rfl
    rw [(eval_topABSub_commonTranslate c hMA _).1, (eval_topABSub_commonTranslate c hMA _).2,
      hshift, hw, hAB.1, hAB.2, mul_zero, add_zero]
    exact ⟨rfl, rfl⟩
  · intro x₀ x₁ t w0 w2 w4 y
    have hAB := h4.2.2.1 (x₀ + c) (x₁ + c) (t + c) (w0 + c) (w2 + c) (w4 + c) (fun m ↦ y m + c)
    have hw : (fun i : Fin 6 ↦ (![w0, t, w2, t, w4, t] : Fin 6 → K) i + c) =
        ![w0 + c, t + c, w2 + c, t + c, w4 + c, t + c] := by funext i; fin_cases i <;> rfl
    rw [(eval_topABSub_commonTranslate c hMA _).1, (eval_topABSub_commonTranslate c hMA _).2,
      hshift, hw, hAB.1, hAB.2, mul_zero, add_zero]
    exact ⟨rfl, rfl⟩
  · intro x₀ x₁ t w0 w1 w3 y
    have hAB := h4.2.2.2 (x₀ + c) (x₁ + c) (t + c) (w0 + c) (w1 + c) (w3 + c) (fun m ↦ y m + c)
    have hw : (fun i : Fin 6 ↦ (![w0, w1, t, w3, t, t] : Fin 6 → K) i + c) =
        ![w0 + c, w1 + c, t + c, w3 + c, t + c, t + c] := by funext i; fin_cases i <;> rfl
    rw [(eval_topABSub_commonTranslate c hMA _).1, (eval_topABSub_commonTranslate c hMA _).2,
      hshift, hw, hAB.1, hAB.2, mul_zero, add_zero]
    exact ⟨rfl, rfl⟩

theorem vanishFourS1Blocks_commonTranslate_iff [Infinite K] (c : K) {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) :
    VanishFourS1Blocks (commonTranslate c P) ↔ VanishFourS1Blocks P := by
  have hQMA : IsMultiAffine (commonTranslate c P) := fun v ↦ by
    rw [commonTranslate, degreeOf_substitute_eq_allDeg (fun _ ↦ 1) (fun _ ↦ c) (fun _ ↦ one_ne_zero)]
    exact hMA v
  exact ⟨fun h ↦ by simpa only [commonTranslate_neg c P] using vanishFourS1Blocks_commonTranslate (-c) hQMA h,
    vanishFourS1Blocks_commonTranslate c hMA⟩

/-- **Normalization of `GapLeafBetaClassAconst K` to `c = 0` (`P|_{S₁} = h · x`):**
Both finite constant solves `c ∈ K` (via `commonTranslate c`) and `c = ∞` (via `invertPoly`)
reduce to `rename s1Collapse4 (topASub P) ≠ 0 ∧ rename s1Collapse4 (topBSub P) = 0`. -/
theorem gapLeafBetaClassAconst_of_zero [Infinite K]
    (hZero : ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P → LevelInfStratum5c P →
      ¬ InRegimeI1 P → ¬ VanishFourS1Blocks P →
      rename s1Collapse4 (topASub P) ≠ 0 →
      rename s1Collapse4 (topBSub P) = 0 → False) :
    GapLeafBetaClassAconst K := by
  intro P h h5c hnI1 hn4 _ hcases
  have hMA := h.multiAffine
  rcases hcases with ⟨hAs1, c, hBs1⟩ | ⟨hAs1, hBs1⟩
  · -- Finite constant solve `c ∈ K`: set `Q := commonTranslate c P`.
    set Q := commonTranslate c P
    have hQ : AllDegCandidate Q := allDegCandidate_commonTranslate c h
    have hQ5c : LevelInfStratum5c Q := levelInfStratum5c_commonTranslate c hMA h5c
    have hQnI1 : ¬ InRegimeI1 Q := fun hI ↦ hnI1 ((inRegimeI1_commonTranslate_iff c).mp hI)
    have hQn4 : ¬ VanishFourS1Blocks Q := fun h4 ↦ hn4 ((vanishFourS1Blocks_commonTranslate_iff c hMA).mp h4)
    have hQAs1 : rename s1Collapse4 (topASub Q) ≠ 0 := by
      intro h0
      apply hAs1
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K))
        one_ne_zero fun g _ ↦ ?_
      have hev := congrArg (MvPolynomial.eval (fun v ↦ g v - c)) h0
      rw [map_zero, eval_rename, (eval_topABSub_commonTranslate c hMA _).1] at hev
      have hfn : (fun v : NonTop4 ↦ ((fun w ↦ g w - c) ∘ s1Collapse4) v + c) = g ∘ s1Collapse4 := by
        funext v; simp [Function.comp_apply]
      rwa [hfn, ← eval_rename] at hev
    have hQBs1 : rename s1Collapse4 (topBSub Q) = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K))
        one_ne_zero fun g _ ↦ ?_
      rw [eval_rename, (eval_topABSub_commonTranslate c hMA _).2]
      have hfn : (fun v : NonTop4 ↦ (g ∘ s1Collapse4) v + c) = (fun v ↦ g v + c) ∘ s1Collapse4 := rfl
      rw [hfn, ← eval_rename, ← eval_rename, hBs1, map_neg, map_mul, eval_C]
      ring
    exact hZero Q hQ hQ5c hQnI1 hQn4 hQAs1 hQBs1
  · -- Infinite constant solve `c = ∞` (`A|_{S₁} = 0 ∧ B|_{S₁} ≠ 0`): set `Q := invertPoly P`.
    set Q := invertPoly P
    have hQ : AllDegCandidate Q := allDegCandidate_invertPoly h
    have hQ5c : LevelInfStratum5c Q := levelInfStratum5c_invertPoly hMA h5c
    have hQnI1 : ¬ InRegimeI1 Q := fun hI ↦ hnI1 (by
      simpa only [Q, invertPoly_invol hMA] using inRegimeI1_invertPoly hQ.multiAffine hI)
    have hQn4 : ¬ VanishFourS1Blocks Q := fun h4 ↦ hn4 (by
      simpa only [Q, invertPoly_invol hMA] using vanishFourS1Blocks_invertPoly hQ.multiAffine h4)
    have hQAs1 : rename s1Collapse4 (topASub Q) ≠ 0 := by
      intro h0
      exact rename_topASub_invertPoly_ne hMA hBs1 h0
    have hQBs1 : rename s1Collapse4 (topBSub Q) = 0 := by
      have hprod_ne : (∏ v : NonTop4, (X v : MvPolynomial NonTop4 K)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun v _ ↦ X_ne_zero v
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod_ne fun g hg ↦ ?_
      rw [map_prod, Finset.prod_ne_zero_iff] at hg
      have hgnz : ∀ v : NonTop4, g v ≠ 0 := fun v ↦ by simpa using hg v (Finset.mem_univ v)
      have hcnz : ∀ v : NonTop4, (g ∘ s1Collapse4) v ≠ 0 := fun v ↦ hgnz (s1Collapse4 v)
      rw [eval_rename, (eval_topABSub_invertPoly hMA (g ∘ s1Collapse4) hcnz).2]
      have hinv : (fun v : NonTop4 ↦ ((g ∘ s1Collapse4) v)⁻¹) = (fun v ↦ (g v)⁻¹) ∘ s1Collapse4 := rfl
      rw [hinv, ← eval_rename, hAs1, map_zero, mul_zero]
    exact hZero Q hQ hQ5c hQnI1 hQn4 hQAs1 hQBs1

/-! ## 2. Reusable zero-slot sweep & degeneracy engines -/

/-- Two-point Wronskian identity for a multiaffine polynomial in slot `σ`. -/
private theorem eval_wronskianSub_two_point_diff' {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (σ : NonTop4) (p : NonTop4 → K) (t₁ t₂ : K) :
    eval (update p σ t₁) (topASub P) * eval (update p σ t₂) (topBSub P) -
      eval (update p σ t₂) (topASub P) * eval (update p σ t₁) (topBSub P) =
      (t₁ - t₂) * eval p (wronskianSub P σ) := by
  have hA : (topASub P).degreeOf σ ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) σ
  have hB : (topBSub P).degreeOf σ ≤ 1 := degreeOf_restrictNonTop_le hMA σ
  have hA1 := eval_update_of_degreeOf_le_one hA p t₁
  have hA2 := eval_update_of_degreeOf_le_one hA p t₂
  have hB1 := eval_update_of_degreeOf_le_one hB p t₁
  have hB2 := eval_update_of_degreeOf_le_one hB p t₂
  have hAp := eval_update_of_degreeOf_le_one hA p (p σ)
  have hBp := eval_update_of_degreeOf_le_one hB p (p σ)
  rw [update_eq_self] at hAp hBp
  rw [wronskianSub, map_sub, map_mul, map_mul, hA1, hA2, hB1, hB2, hAp, hBp]
  ring

/-- `evalZeroVar σ F` is invariant under updating slot `σ`. -/
private theorem eval_update_evalZeroVar {σ : Type*} [DecidableEq σ] (w₀ : σ)
    (F : MvPolynomial σ K) (g : σ → K) (c : K) :
    eval (update g w₀ c) (evalZeroVar w₀ F) = eval g (evalZeroVar w₀ F) := by
  rw [eval_evalZeroVar, eval_evalZeroVar, update_idem]

/-- `evalZeroVar σ₁ (evalZeroVar σ₂ F)` vanishes at `g` iff `F` vanishes at `update (update g σ₂ 0) σ₁ 0`. -/
private theorem eval_evalZeroVar2 {σ : Type*} [DecidableEq σ] (w₁ w₂ : σ)
    (F : MvPolynomial σ K) (g : σ → K) :
    eval g (evalZeroVar w₁ (evalZeroVar w₂ F)) = eval (update (update g w₁ 0) w₂ 0) F := by
  rw [eval_evalZeroVar, eval_evalZeroVar]

/-- **Generic Engine 1 (`clearedUpperW0_ne_zero_of_zeroSlot`):**
On any placement `φ` where upper `0` has all 11 direct coords uncollapsed (`hc_fac` with `c = id`),
lower `mS ≠ 0` has `A_{mS} ≠ 0, B_{mS} = 0` (`Z_{mS} = 0`), and the two lowers `k : Fin 2 → Fin 5`
(disjoint from `{0, mS, mSkip}`) sweep their slots via `v : Fin 2 → InitialVertex 4`:
`evalZeroVar (upSlot 0 mS) (wronskianSub P (upSlot 0 mSkip)) ≠ 0` implies
`clearedUpperW P φ 0 (upSlot 0 mSkip) ≠ 0`! -/
private theorem clearedUpperW0_ne_zero_of_zeroSlot [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (φ : InitialVertex 4 → InitialVertex 4)
    (mS mSkip : Fin 5) (hmS0 : mS ≠ 0) (hmSk0 : mSkip ≠ 0) (hmNe : mS ≠ mSkip)
    (k : Fin 2 → Fin 5) (hk_inj : Injective k) (hk_ne0 : ∀ j, k j ≠ 0)
    (hunswept : ∀ m : Fin 5, m ≠ 0 → (∀ j, k j ≠ m) → m = mS ∨ m = mSkip)
    (v : Fin 2 → InitialVertex 4)
    (hv_not_up : ∀ (j : Fin 2) (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
      φ ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ v j)
    (hv_tri : ∀ i j : Fin 2, i < j → ∀ u : NonTop4, φ (lowerInitSub (k i) u) ≠ v j)
    (hup0_inj : ∀ (u u' : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4)
      (hw' : Cube.weight (Fin.insertNth (0 : Fin 5) true u'.1) < 4),
      φ ⟨Fin.insertNth 0 true u.1, hw⟩ = φ ⟨Fin.insertNth 0 true u'.1, hw'⟩ → u = u')
    (s : Fin 2 → NonTop4)
    (hv_slot : ∀ (j : Fin 2) (u : NonTop4), φ (lowerInitSub (k j) u) = v j ↔ u = s j)
    (hA_succ : ∀ m : Fin 5, m ≠ 0 → rename φ (lowerA4 (polyFn P) m) ≠ 0)
    (hBmS : rename φ (lowerB4 (polyFn P) mS) = 0)
    (hWk : ∀ j : Fin 2, rename (φ ∘ lowerInitSub (k j)) (wronskianSub P (s j)) ≠ 0)
    (hW_ne : evalZeroVar (upSlot 0 mS) (wronskianSub P (upSlot 0 mSkip)) ≠ 0) :
    clearedUpperW P φ 0 (upSlot 0 mSkip) ≠ 0 := by
  classical
  have hMA := h.multiAffine
  intro hW0
  apply hW_ne
  suffices h0 : rename id (evalZeroVar (upSlot 0 mS) (wronskianSub P (upSlot 0 mSkip))) = 0 by
    simpa [MvPolynomial.rename_id] using h0
  have hNC (j : Fin 2) : lowerNC P φ (k j) (v j) 0 1 ≠ 0 := by
    rw [lowerNC_eq hMA φ (k j) (v j) (s j) (hv_slot j) 0 1]
    exact mul_ne_zero (by rw [sub_zero, ne_eq, C_eq_zero]; exact one_ne_zero) (hWk j)
  set Gopen : MvPolynomial (InitialVertex 4) K :=
    ∏ m ∈ Finset.univ.erase (0 : Fin 5), rename φ (lowerA4 (polyFn P) m)
  have hGopen : Gopen ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m hm ↦ hA_succ m (Finset.mem_erase.mp hm).1
  have hM : Gopen * (∏ j, rename φ (lowerA4 (polyFn P) (k j))) *
      (∏ j, lowerNC P φ (k j) (v j) ((fun _ ↦ 0 : Fin 2 → K) j) ((fun _ ↦ 1 : Fin 2 → K) j)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hGopen
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA_succ (k j) (hk_ne0 j)))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hNC j)
  refine rename_eq_zero_of_sweepN_collapse hMA φ 0 k hk_inj hk_ne0 v hv_not_up hv_tri id
    hup0_inj (fun _ _ ↦ rfl) Gopen (fun _ ↦ 0) (fun _ ↦ 1) hM _ ?_ ?_
  · intro m hm hmk g c
    rcases hunswept m hm hmk with rfl | rfl
    · exact eval_update_evalZeroVar _ _ g c
    · rw [eval_evalZeroVar, eval_evalZeroVar,
        update_comm (fun he ↦ hmNe (upSlot_injective 0 hmS0 hmSk0 he.symm)),
        eval_update_wronskianSub_self hMA]
  · intro a ha _
    have hlow (m : Fin 5) (hm : m ≠ 0) : eval (a ∘ φ) (lowerA4 (polyFn P) m) ≠ 0 := by
      dsimp only [Gopen] at ha
      rw [map_prod, Finset.prod_ne_zero_iff] at ha
      have h1 := ha m (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ m⟩)
      rwa [eval_rename] at h1
    have hZmS : collapseUpperProf P φ a 0 (upSlot 0 mS) = 0 := by
      unfold collapseUpperProf
      rw [dif_neg (not_lt_upSlot hmS0), missCoord_upSlot hmS0]
      have hB0 : eval (a ∘ φ) (lowerB4 (polyFn P) mS) = 0 := by
        have := congrArg (MvPolynomial.eval a) hBmS; rwa [eval_rename, map_zero] at this
      rw [hB0, neg_zero, zero_div]
    rw [eval_evalZeroVar]
    conv_lhs => rw [← hZmS, update_eq_self]
    have hev := congrArg (MvPolynomial.eval a) hW0
    rw [map_zero, eval_clearedUpperW hMA φ 0 (upSlot 0 mSkip) a hlow] at hev
    have hprod_ne : (∏ m ∈ Finset.univ.erase (0 : Fin 5), eval (a ∘ φ) (lowerA4 (polyFn P) m)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun m hm ↦ hlow m (Finset.mem_erase.mp hm).1)
    exact (mul_eq_zero.mp hev).resolve_left hprod_ne

/-- Shared cross-consistency identity on `collapseUpperProf P φ b r₁` and `collapseUpperProf P φ b r₂`. -/
private theorem cross_collapseUpperProf [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (φ : InitialVertex 4 → InitialVertex 4)
    (b : InitialData 4 K) (r₁ r₂ : Fin 5)
    (hAb : ∀ m : Fin 5, eval (b ∘ φ) (lowerA4 (polyFn P) m) ≠ 0) :
    eval (collapseUpperProf P φ b r₁) (topBSub P) *
        eval (collapseUpperProf P φ b r₂) (topASub P) =
      eval (collapseUpperProf P φ b r₂) (topBSub P) *
        eval (collapseUpperProf P φ b r₁) (topASub P) := by
  have hMA := h.multiAffine
  have hc := congrArg (MvPolynomial.eval (b ∘ φ))
    (crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) h.consistent r₁ r₂)
  rw [map_zero, crossPoly4, map_sub, map_mul, map_mul] at hc
  have hEA1 := eval_upperA4_of_lowerA4_ne_zero hMA (b ∘ φ) r₁ (fun m _ ↦ hAb m)
  have hEB1 := eval_upperB4_of_lowerA4_ne_zero hMA (b ∘ φ) r₁ (fun m _ ↦ hAb m)
  have hEA2 := eval_upperA4_of_lowerA4_ne_zero hMA (b ∘ φ) r₂ (fun m _ ↦ hAb m)
  have hEB2 := eval_upperB4_of_lowerA4_ne_zero hMA (b ∘ φ) r₂ (fun m _ ↦ hAb m)
  dsimp only at hEA1 hEB1 hEA2 hEB2
  change eval (b ∘ φ) (upperA4 (polyFn P) r₁) =
    (∏ j ∈ Finset.univ.erase r₁, eval (b ∘ φ) (lowerA4 (polyFn P) j)) *
      eval (collapseUpperProf P φ b r₁) (topASub P) at hEA1
  change eval (b ∘ φ) (upperB4 (polyFn P) r₁) =
    (∏ j ∈ Finset.univ.erase r₁, eval (b ∘ φ) (lowerA4 (polyFn P) j)) *
      eval (collapseUpperProf P φ b r₁) (topBSub P) at hEB1
  change eval (b ∘ φ) (upperA4 (polyFn P) r₂) =
    (∏ j ∈ Finset.univ.erase r₂, eval (b ∘ φ) (lowerA4 (polyFn P) j)) *
      eval (collapseUpperProf P φ b r₂) (topASub P) at hEA2
  change eval (b ∘ φ) (upperB4 (polyFn P) r₂) =
    (∏ j ∈ Finset.univ.erase r₂, eval (b ∘ φ) (lowerA4 (polyFn P) j)) *
      eval (collapseUpperProf P φ b r₂) (topBSub P) at hEB2
  rw [hEA1, hEB1, hEA2, hEB2] at hc
  have hs1 : (∏ m ∈ Finset.univ.erase r₁, eval (b ∘ φ) (lowerA4 (polyFn P) m)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m _ ↦ hAb m
  have hs2 : (∏ m ∈ Finset.univ.erase r₂, eval (b ∘ φ) (lowerA4 (polyFn P) m)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m _ ↦ hAb m
  have hfac : (∏ m ∈ Finset.univ.erase r₁, eval (b ∘ φ) (lowerA4 (polyFn P) m)) *
      (∏ m ∈ Finset.univ.erase r₂, eval (b ∘ φ) (lowerA4 (polyFn P) m)) *
      (eval (collapseUpperProf P φ b r₁) (topBSub P) *
          eval (collapseUpperProf P φ b r₂) (topASub P) -
        eval (collapseUpperProf P φ b r₂) (topBSub P) *
          eval (collapseUpperProf P φ b r₁) (topASub P)) = 0 := by
    linear_combination hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hs1 hs2))

set_option maxHeartbeats 800000 in
/-- **Generic Engine 2 (`lambda_zero_of_two_zero_lowers`):**
When lower `mZero0` and lower `mZeroS` of `φ` both have `B = 0` (`Z = 0`), moving `e = edgeY5 0 rU`
(in lower `rU` and at most in `mZero0`/`mZeroS` whose `Z = 0` is constant!) keeps upper `rU`
fixed while moving upper `0` only at `upSlot 0 rU`. When `clearedUpperW P φ 0 (upSlot 0 rU) ≠ 0`,
upper `rU` is degenerate, and sweeping its two remaining slots via `k : Fin 2 → Fin 5` yields
`rename cU (evalZeroVar (upSlot rU mZero0) (evalZeroVar (upSlot rU mZeroS) R)) = 0` for
`R ∈ {topASub P, topBSub P}`! -/
private theorem lambda_zero_of_two_zero_lowers [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (φ : InitialVertex 4 → InitialVertex 4)
    (mZero0 mZeroS rU : Fin 5) (hrU0 : rU ≠ 0) (hm0r : mZero0 ≠ rU) (hmSr : mZeroS ≠ rU)
    (hm0S : mZero0 ≠ mZeroS)
    (e : InitialVertex 4)
    (he_up0 : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
      φ ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ e)
    (he_upR : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth rU true u.1) < 4),
      φ ⟨Fin.insertNth rU true u.1, hw⟩ ≠ e)
    (he_other : ∀ m : Fin 5, m ≠ rU → m ≠ mZero0 → m ≠ mZeroS →
      ∀ u : NonTop4, φ (lowerInitSub m u) ≠ e)
    (se : NonTop4) (he_slot : ∀ u : NonTop4, φ (lowerInitSub rU u) = e ↔ u = se)
    (k : Fin 2 → Fin 5) (hk_inj : Injective k) (hk_neR : ∀ j, k j ≠ rU)
    (hunswept : ∀ m : Fin 5, m ≠ rU → (∀ j, k j ≠ m) → m = mZero0 ∨ m = mZeroS)
    (v : Fin 2 → InitialVertex 4)
    (hv_not_up : ∀ (j : Fin 2) (u : NonTop4) (hw : Cube.weight (Fin.insertNth rU true u.1) < 4),
      φ ⟨Fin.insertNth rU true u.1, hw⟩ ≠ v j)
    (hv_tri : ∀ i j : Fin 2, i < j → ∀ u : NonTop4, φ (lowerInitSub (k i) u) ≠ v j)
    (cU : NonTop4 → NonTop4)
    (hc_fac : ∀ (u u' : NonTop4) (hw : Cube.weight (Fin.insertNth rU true u.1) < 4)
      (hw' : Cube.weight (Fin.insertNth rU true u'.1) < 4),
      φ ⟨Fin.insertNth rU true u.1, hw⟩ = φ ⟨Fin.insertNth rU true u'.1, hw'⟩ → cU u = cU u')
    (hc_fix : ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth rU true u.1) < 4 → cU u = u)
    (sk : Fin 2 → NonTop4)
    (hv_slot : ∀ (j : Fin 2) (u : NonTop4), φ (lowerInitSub (k j) u) = v j ↔ u = sk j)
    (hA_all : ∀ m : Fin 5, rename φ (lowerA4 (polyFn P) m) ≠ 0)
    (hBm0 : rename φ (lowerB4 (polyFn P) mZero0) = 0)
    (hBmS : rename φ (lowerB4 (polyFn P) mZeroS) = 0)
    (hWe : rename (φ ∘ lowerInitSub rU) (wronskianSub P se) ≠ 0)
    (hWk : ∀ j : Fin 2, rename (φ ∘ lowerInitSub (k j)) (wronskianSub P (sk j)) ≠ 0)
    (hWup0 : clearedUpperW P φ 0 (upSlot 0 rU) ≠ 0) :
    rename cU (evalZeroVar (upSlot rU mZero0) (evalZeroVar (upSlot rU mZeroS) (topASub P))) = 0 ∧
    rename cU (evalZeroVar (upSlot rU mZero0) (evalZeroVar (upSlot rU mZeroS) (topBSub P))) = 0 := by
  classical
  have hMA := h.multiAffine
  have hAdeg (u : NonTop4) : (topASub P).degreeOf u ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) u
  have hBdeg (u : NonTop4) : (topBSub P).degreeOf u ≤ 1 := degreeOf_restrictNonTop_le hMA u
  have hB_eval_0 (m : Fin 5) (hBm : rename φ (lowerB4 (polyFn P) m) = 0) (b : InitialData 4 K) :
      eval (b ∘ φ) (lowerB4 (polyFn P) m) = 0 := by
    have := congrArg (MvPolynomial.eval b) hBm; rwa [eval_rename, map_zero] at this
  -- Step 1: On the nonempty open locus `Gdeg`, upper `rU` is degenerate (`A(U_rU) = B(U_rU) = 0`).
  set Gdeg : MvPolynomial (InitialVertex 4) K :=
    (∏ m : Fin 5, rename φ (lowerA4 (polyFn P) m)) *
      rename (φ ∘ lowerInitSub rU) (wronskianSub P se) *
      clearedUpperW P φ 0 (upSlot 0 rU)
  have hGdeg_ne : Gdeg ≠ 0 := mul_ne_zero (mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_all m) hWe) hWup0
  have hdeg_open (a : InitialData 4 K) (ha : eval a Gdeg ≠ 0) :
      eval (collapseUpperProf P φ a rU) (topASub P) = 0 ∧
      eval (collapseUpperProf P φ a rU) (topBSub P) = 0 := by
    dsimp only [Gdeg] at ha
    rw [map_mul, map_mul, map_prod] at ha
    have hlow (m : Fin 5) : eval (a ∘ φ) (lowerA4 (polyFn P) m) ≠ 0 := by
      have h1 := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1 m (Finset.mem_univ m)
      rwa [eval_rename] at h1
    have hWrU : eval (a ∘ φ ∘ lowerInitSub rU) (wronskianSub P se) ≠ 0 := by
      have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
      rwa [eval_rename] at h1
    have hW0a : eval (collapseUpperProf P φ a 0) (wronskianSub P (upSlot 0 rU)) ≠ 0 := by
      have h1 := (mul_ne_zero_iff.mp ha).2
      rw [eval_clearedUpperW hMA φ 0 (upSlot 0 rU) a (fun m _ ↦ hlow m)] at h1
      exact right_ne_zero_of_mul h1
    -- Pick `t₂ ≠ a e` keeping all 5 `lowerA4` nonzero!
    set Pprod : MvPolynomial (InitialVertex 4) K := ∏ m : Fin 5, rename φ (lowerA4 (polyFn P) m)
    have hPprod_a : eval a Pprod ≠ 0 := by
      dsimp only [Pprod]
      rw [map_prod, Finset.prod_ne_zero_iff]; intro m _; rw [eval_rename]; exact hlow m
    have huni_ne : uniSlice e a Pprod ≠ 0 := fun h0 ↦
      hPprod_a (by rw [← update_eq_self (f := a) (a := e), ← uniSlice_eval, h0, Polynomial.eval_zero])
    obtain ⟨t₂, ht₂⟩ := Infinite.exists_notMem_finset ({a e} ∪ (uniSlice e a Pprod).roots.toFinset)
    have ht₂_ne : t₂ ≠ a e := fun he ↦ ht₂ (by simp [he])
    have hlow2 (m : Fin 5) : eval (update a e t₂ ∘ φ) (lowerA4 (polyFn P) m) ≠ 0 := by
      have hnr : t₂ ∉ (uniSlice e a Pprod).roots.toFinset := fun hm ↦ ht₂ (by simp [hm])
      have hnz : Polynomial.eval t₂ (uniSlice e a Pprod) ≠ 0 := fun h0 ↦
        hnr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots huni_ne).mpr h0))
      rw [uniSlice_eval, map_prod, Finset.prod_ne_zero_iff] at hnz
      have h1 := hnz m (Finset.mem_univ m)
      rwa [eval_rename] at h1
    set a₂ : InitialData 4 K := update a e t₂
    have hZ_eq (m : Fin 5) (hmr : m ≠ rU) : lowerZ P φ a₂ m = lowerZ P φ a m := by
      by_cases hm0 : m = mZero0
      · rw [hm0]; unfold lowerZ
        rw [hB_eval_0 mZero0 hBm0 a₂, hB_eval_0 mZero0 hBm0 a, neg_zero, zero_div, zero_div]
      · by_cases hmS : m = mZeroS
        · rw [hmS]; unfold lowerZ
          rw [hB_eval_0 mZeroS hBmS a₂, hB_eval_0 mZeroS hBmS a, neg_zero, zero_div, zero_div]
        · exact lowerZ_update_of_not_mem hMA φ a m e t₂ (he_other m hmr hm0 hmS)
    have hprofR_eq : collapseUpperProf P φ a₂ rU = collapseUpperProf P φ a rU := by
      funext u; unfold collapseUpperProf
      split_ifs with hw
      · exact update_of_ne (he_upR u hw) _ _
      · exact hZ_eq _ (eq_upSlot_of_not_lt rU u hw).2
    have hprof0_eq : collapseUpperProf P φ a₂ 0 =
        update (collapseUpperProf P φ a 0) (upSlot 0 rU) (lowerZ P φ a₂ rU) := by
      funext u
      by_cases hu : u = upSlot 0 rU
      · subst hu; rw [update_self]
        unfold collapseUpperProf lowerZ
        rw [dif_neg (not_lt_upSlot hrU0), missCoord_upSlot hrU0]
      · rw [update_of_ne hu]; unfold collapseUpperProf
        split_ifs with hw
        · exact update_of_ne (he_up0 u hw) _ _
        · have hne : missCoord (Fin.insertNth (0 : Fin 5) true u.1) ≠ rU := by
            intro he
            have h2 := (eq_upSlot_of_not_lt 0 u hw).1
            rw [he] at h2; exact hu h2
          exact hZ_eq _ hne
    -- Apply `crossPoly4` between `0` and `rU` at `a` and `a₂`:
    have hc1 := (cross_collapseUpperProf h φ a 0 rU hlow).symm
    have hc2 := (cross_collapseUpperProf h φ a₂ 0 rU hlow2).symm
    rw [hprofR_eq, hprof0_eq] at hc2
    -- `lowerZ P φ a rU ≠ lowerZ P φ a₂ rU` because `W_{se}(L_rU) ≠ 0` and `t₂ ≠ a e`:
    have hZ_ne : lowerZ P φ a rU ≠ lowerZ P φ a₂ rU := by
      intro heq
      have hcomp (t : K) : (update a e t ∘ φ) ∘ lowerInitSub rU =
          update (a ∘ φ ∘ lowerInitSub rU) se t := by
        funext u; simp only [Function.comp_apply]
        by_cases hu : u = se
        · subst hu; rw [update_self, (he_slot _).mpr rfl, update_self]
        · rw [update_of_ne hu, update_of_ne (fun h' ↦ hu ((he_slot u).mp h'))]; rfl
      have hmul : (-eval (a ∘ φ) (lowerB4 (polyFn P) rU)) * eval (a₂ ∘ φ) (lowerA4 (polyFn P) rU) =
          (-eval (a₂ ∘ φ) (lowerB4 (polyFn P) rU)) * eval (a ∘ φ) (lowerA4 (polyFn P) rU) :=
        (div_eq_div_iff (hlow rU) (hlow2 rU)).mp heq
      have hcross_r : eval (update (a ∘ φ ∘ lowerInitSub rU) se (a e)) (topASub P) *
            eval (update (a ∘ φ ∘ lowerInitSub rU) se t₂) (topBSub P) -
          eval (update (a ∘ φ ∘ lowerInitSub rU) se t₂) (topASub P) *
            eval (update (a ∘ φ ∘ lowerInitSub rU) se (a e)) (topBSub P) = 0 := by
        have ha_self : update a e (a e) = a := update_eq_self e a
        have h1 := hcomp (a e); rw [ha_self] at h1
        have h2 := hcomp t₂
        dsimp only [a₂] at hmul
        simp only [lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA, eval_rename] at hmul
        rw [← h1, ← h2]
        linear_combination hmul
      rw [eval_wronskianSub_two_point_diff' hMA se (a ∘ φ ∘ lowerInitSub rU)] at hcross_r
      exact mul_ne_zero (sub_ne_zero.mpr ht₂_ne.symm) hWrU hcross_r
    have hp0_val : collapseUpperProf P φ a 0 (upSlot 0 rU) = lowerZ P φ a rU := by
      unfold collapseUpperProf lowerZ
      rw [dif_neg (not_lt_upSlot hrU0), missCoord_upSlot hrU0]
    have hdet : eval (collapseUpperProf P φ a 0) (topASub P) *
          eval (update (collapseUpperProf P φ a 0) (upSlot 0 rU) (lowerZ P φ a₂ rU)) (topBSub P) -
        eval (update (collapseUpperProf P φ a 0) (upSlot 0 rU) (lowerZ P φ a₂ rU)) (topASub P) *
          eval (collapseUpperProf P φ a 0) (topBSub P) ≠ 0 := by
      have hself : update (collapseUpperProf P φ a 0) (upSlot 0 rU) (lowerZ P φ a rU) =
          collapseUpperProf P φ a 0 := by rw [← hp0_val, update_eq_self]
      have hdiff := eval_wronskianSub_two_point_diff' hMA (upSlot 0 rU) (collapseUpperProf P φ a 0)
        (lowerZ P φ a rU) (lowerZ P φ a₂ rU)
      rw [hself] at hdiff
      rw [hdiff]
      exact mul_ne_zero (sub_ne_zero.mpr hZ_ne) hW0a
    exact eq_zero_of_two_point hc1 hc2 hdet
  -- Step 2: Sweep `k` (`Fin 2`) on upper `rU` to pull back `A(U_rU) = B(U_rU) = 0` to `cU ∩ {y_m0 = y_mS = 0}`!
  have hNC (j : Fin 2) : lowerNC P φ (k j) (v j) 0 1 ≠ 0 := by
    rw [lowerNC_eq hMA φ (k j) (v j) (sk j) (hv_slot j) 0 1]
    exact mul_ne_zero (by rw [sub_zero, ne_eq, C_eq_zero]; exact one_ne_zero) (hWk j)
  have hM : Gdeg * (∏ j, rename φ (lowerA4 (polyFn P) (k j))) *
      (∏ j, lowerNC P φ (k j) (v j) ((fun _ ↦ 0 : Fin 2 → K) j) ((fun _ ↦ 1 : Fin 2 → K) j)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hGdeg_ne (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA_all (k j)))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hNC j)
  have hpull (R : MvPolynomial NonTop4 K) (hR : ∀ a, eval a Gdeg ≠ 0 → eval (collapseUpperProf P φ a rU) R = 0) :
      rename cU (evalZeroVar (upSlot rU mZero0) (evalZeroVar (upSlot rU mZeroS) R)) = 0 := by
    refine rename_eq_zero_of_sweepN_collapse hMA φ rU k hk_inj hk_neR v hv_not_up hv_tri cU
      hc_fac hc_fix Gdeg (fun _ ↦ 0) (fun _ ↦ 1) hM _ ?_ ?_
    · intro m hm hmk g c
      rcases hunswept m hm hmk with rfl | rfl
      · exact eval_update_evalZeroVar _ _ g c
      · rw [eval_evalZeroVar2, eval_evalZeroVar2,
          update_comm (fun he ↦ hm0S (upSlot_injective rU hm0r hmSr he.symm)), update_idem,
          update_comm (fun he ↦ hm0S (upSlot_injective rU hm0r hmSr he))]
    · intro a ha _
      have hZ0 : collapseUpperProf P φ a rU (upSlot rU mZero0) = 0 := by
        unfold collapseUpperProf
        rw [dif_neg (not_lt_upSlot hm0r), missCoord_upSlot hm0r, hB_eval_0 mZero0 hBm0 a,
          neg_zero, zero_div]
      have hZS : collapseUpperProf P φ a rU (upSlot rU mZeroS) = 0 := by
        unfold collapseUpperProf
        rw [dif_neg (not_lt_upSlot hmSr), missCoord_upSlot hmSr, hB_eval_0 mZeroS hBmS a,
          neg_zero, zero_div]
      rw [eval_evalZeroVar2]
      have hu : update (update (collapseUpperProf P φ a rU) (upSlot rU mZero0) 0) (upSlot rU mZeroS) 0 =
          collapseUpperProf P φ a rU := by
        funext u
        by_cases hS : u = upSlot rU mZeroS
        · subst hS; rw [update_self, hZS]
        · rw [update_of_ne hS]
          by_cases h0 : u = upSlot rU mZero0
          · subst h0; rw [update_self, hZ0]
          · rw [update_of_ne h0]
      rw [hu]
      exact hR a ha
  exact ⟨hpull (topASub P) (fun a ha ↦ (hdeg_open a ha).1),
    hpull (topBSub P) (fun a ha ↦ (hdeg_open a ha).2)⟩

/-- **Generic Engine 3 (`transfer_s1c_topB_zero`):**
Unified `φ₂ / φ₃ / φ₄` transfer! Given a placement `φ` where:
- lower `0` sits on `s1c` (`s1c1`, `s1c2`, or `s1c3`),
- lower `mS ∈ {2, 3, 4}` sits on `S₁` (`A_{mS} ≠ 0, B_{mS} = 0`),
- upper `1` has direct coords on `cU` (`pairCollapse23`, `h13Collapse`, `h12Collapse`),
  `upSlot 1 0 = w3Sub 0`, `upSlot 1 mS = slotS`, and `Λ_{mS}(0)` holds on `cU ∩ {y₀ = y_{slotS} = 0}`,
- `cU` is alive at `slotS` (`pairAlive_y1`, `h13Alive_y2`, `h12Alive_y3`),
- `clearedUpperW P φ 0 (w3Sub 0) ≠ 0`,
then **`rename s1c (topASub P) ≠ 0 ∧ rename s1c (topBSub P) = 0`**! -/
private theorem transfer_s1c_topB_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (φ : InitialVertex 4 → InitialVertex 4)
    (mS : Fin 5) (hmS0 : mS ≠ 0) (hmS1 : mS ≠ 1)
    (s1c cU : NonTop4 → NonTop4)
    (hfac0 : ∀ u : NonTop4, φ (lowerInitSub 0 u) = collEmb φ s1c 0 (s1c u))
    (hinj0 : Injective (collEmb φ s1c 0))
    (he01_up0 : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
      φ ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ edgeY5 0 1 (by decide))
    (he01_up1 : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4),
      φ ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ edgeY5 0 1 (by decide))
    (he01_other : ∀ m : Fin 5, m ≠ 0 → m ≠ 1 → ∀ u : NonTop4, φ (lowerInitSub m u) ≠ edgeY5 0 1 (by decide))
    (he01_slot1 : ∀ u : NonTop4, φ (lowerInitSub 1 u) = edgeY5 0 1 (by decide) ↔ u = w3Sub 0)
    (k : Fin 2 → Fin 5) (hk_inj : Injective k) (hk_ne0 : ∀ j, k j ≠ 0) (hk_ne1 : ∀ j, k j ≠ 1)
    (hunswept : ∀ m : Fin 5, m ≠ 1 → (∀ j, k j ≠ m) → m = 0 ∨ m = mS)
    (v : Fin 2 → InitialVertex 4)
    (hv_not_up1 : ∀ (j : Fin 2) (u : NonTop4) (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4),
      φ ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ v j)
    (hv_tri : ∀ i j : Fin 2, i < j → ∀ u : NonTop4, φ (lowerInitSub (k i) u) ≠ v j)
    (hcU_fac : ∀ (u u' : NonTop4) (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4)
      (hw' : Cube.weight (Fin.insertNth (1 : Fin 5) true u'.1) < 4),
      φ ⟨Fin.insertNth 1 true u.1, hw⟩ = φ ⟨Fin.insertNth 1 true u'.1, hw'⟩ → cU u = cU u')
    (hcU_eq : ∀ (u u' : NonTop4) (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4)
      (hw' : Cube.weight (Fin.insertNth (1 : Fin 5) true u'.1) < 4),
      cU u = cU u' → φ ⟨Fin.insertNth 1 true u.1, hw⟩ = φ ⟨Fin.insertNth 1 true u'.1, hw'⟩)
    (hcU_lt : ∀ u : NonTop4, Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 →
      Cube.weight (Fin.insertNth (1 : Fin 5) true (cU u).1) < 4)
    (hcU_fix : ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 → cU u = u)
    (sk : Fin 2 → NonTop4)
    (hv_slot : ∀ (j : Fin 2) (u : NonTop4), φ (lowerInitSub (k j) u) = v j ↔ u = sk j)
    (hA_succ : ∀ m : Fin 5, m ≠ 0 → rename φ (lowerA4 (polyFn P) m) ≠ 0)
    (hBmS : rename φ (lowerB4 (polyFn P) mS) = 0)
    (hW1 : rename (φ ∘ lowerInitSub 1) (wronskianSub P (w3Sub 0)) ≠ 0)
    (hWk : ∀ j : Fin 2, rename (φ ∘ lowerInitSub (k j)) (wronskianSub P (sk j)) ≠ 0)
    (hWup0 : clearedUpperW P φ 0 (upSlot 0 1) ≠ 0)
    (hAlive : rename cU (wronskianSub P (upSlot 1 mS)) ≠ 0)
    (hLamA : rename cU (evalZeroVar (w3Sub 0) (evalZeroVar (upSlot 1 mS) (topASub P))) = 0)
    (hLamB : rename cU (evalZeroVar (w3Sub 0) (evalZeroVar (upSlot 1 mS) (topBSub P))) = 0) :
    rename s1c (topASub P) ≠ 0 ∧ rename s1c (topBSub P) = 0 := by
  classical
  have hMA := h.multiAffine
  have hAdeg (u : NonTop4) : (topASub P).degreeOf u ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) u
  have hBdeg (u : NonTop4) : (topBSub P).degreeOf u ≤ 1 := degreeOf_restrictNonTop_le hMA u
  have hup10 : upSlot 1 0 = w3Sub 0 := by decide
  have hslot_ne : upSlot 1 mS ≠ w3Sub 0 := by
    rw [← hup10]; exact fun he ↦ hmS0 (upSlot_injective 1 hmS1 (by decide) he)
  have hBmS_eval (a : InitialData 4 K) : eval (a ∘ φ) (lowerB4 (polyFn P) mS) = 0 := by
    have := congrArg (MvPolynomial.eval a) hBmS; rwa [eval_rename, map_zero] at this
  -- Fact 1: At EVERY `a`, `update (collapseUpperProf P φ a 1) (w3Sub 0) 0` is a common zero of `(A, B)`!
  have hzero_y0 (a : InitialData 4 K) :
      eval (update (collapseUpperProf P φ a 1) (w3Sub 0) 0) (topASub P) = 0 ∧
      eval (update (collapseUpperProf P φ a 1) (w3Sub 0) 0) (topBSub P) = 0 := by
    let g : NonTop4 → K := fun w ↦
      if hex : ∃ u : NonTop4, Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 ∧ cU u = w then
        a (φ ⟨Fin.insertNth 1 true hex.choose.1, hex.choose_spec.1⟩)
      else collapseUpperProf P φ a 1 w
    have hcomp : update (update (g ∘ cU) (w3Sub 0) 0) (upSlot 1 mS) 0 =
        update (collapseUpperProf P φ a 1) (w3Sub 0) 0 := by
      funext u
      by_cases huS : u = upSlot 1 mS
      · subst huS; rw [update_self, update_of_ne hslot_ne]
        unfold collapseUpperProf
        rw [dif_neg (not_lt_upSlot hmS1), missCoord_upSlot hmS1, hBmS_eval a, neg_zero, zero_div]
      · rw [update_of_ne huS]
        by_cases hu0 : u = w3Sub 0
        · subst hu0; rw [update_self, update_self]
        · rw [update_of_ne hu0, update_of_ne hu0]
          by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4
          · have hex : ∃ u' : NonTop4, Cube.weight (Fin.insertNth (1 : Fin 5) true u'.1) < 4 ∧ cU u' = cU u :=
              ⟨u, hw, rfl⟩
            simp only [Function.comp_apply, g, dif_pos hex, collapseUpperProf, dif_pos hw]
            exact congrArg a (hcU_eq hex.choose u hex.choose_spec.1 hw hex.choose_spec.2)
          · have hno : ¬ ∃ u' : NonTop4, Cube.weight (Fin.insertNth (1 : Fin 5) true u'.1) < 4 ∧ cU u' = cU u := by
              rintro ⟨u', hu'w, hu'e⟩
              rw [hcU_fix u hw] at hu'e
              exact hw (hu'e ▸ hcU_lt u' hu'w)
            simp only [Function.comp_apply, g]
            rw [dif_neg hno, hcU_fix u hw]
    have hA := congrArg (MvPolynomial.eval g) hLamA
    have hB := congrArg (MvPolynomial.eval g) hLamB
    rw [map_zero, eval_rename, eval_evalZeroVar2, hcomp] at hA hB
    exact ⟨hA, hB⟩
  -- Fact 2: Line-zero on upper `1` contradicts `hAlive`!
  have hnot_line (Gopen : MvPolynomial (InitialVertex 4) K) (hGopen : Gopen ≠ 0)
      (hline : ∀ a : InitialData 4 K, eval a Gopen ≠ 0 → ∀ c : K,
        eval (update (collapseUpperProf P φ a 1) (w3Sub 0) c) (topASub P) = 0 ∧
        eval (update (collapseUpperProf P φ a 1) (w3Sub 0) c) (topBSub P) = 0) : False := by
    have hNC (j : Fin 2) : lowerNC P φ (k j) (v j) 0 1 ≠ 0 := by
      rw [lowerNC_eq hMA φ (k j) (v j) (sk j) (hv_slot j) 0 1]
      exact mul_ne_zero (by rw [sub_zero, ne_eq, C_eq_zero]; exact one_ne_zero) (hWk j)
    have hM : Gopen * (∏ j, rename φ (lowerA4 (polyFn P) (k j))) *
        (∏ j, lowerNC P φ (k j) (v j) ((fun _ ↦ 0 : Fin 2 → K) j) ((fun _ ↦ 1 : Fin 2 → K) j)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hGopen
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA_succ (k j) (hk_ne0 j)))
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hNC j)
    have hFc (c : K) : rename cU (aeval (subSlot (w3Sub 0) c) (wronskianSub P (upSlot 1 mS))) = 0 := by
      refine rename_eq_zero_of_sweepN_collapse hMA φ 1 k hk_inj hk_ne1 v hv_not_up1 hv_tri cU
        hcU_fac hcU_fix Gopen (fun _ ↦ 0) (fun _ ↦ 1) hM _ ?_ ?_
      · intro m hm hmk g c'
        rw [eval_subSlot, eval_subSlot]
        rcases hunswept m hm hmk with rfl | rfl
        · rw [hup10, update_idem]
        · rw [update_comm hslot_ne, eval_update_wronskianSub_self hMA]
      · intro a ha _
        rw [eval_subSlot]
        obtain ⟨hAc, hBc⟩ := hline a ha c
        refine eval_wronskianSub_eq_zero_of_common_root hMA (upSlot 1 mS) _
          (update (collapseUpperProf P φ a 1) (w3Sub 0) c (upSlot 1 mS)) ?_ ?_
        · rw [update_eq_self]; exact hAc
        · rw [update_eq_self]; exact hBc
    apply hAlive
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K))
      one_ne_zero fun g _ ↦ ?_
    have h1 := congrArg (MvPolynomial.eval g) (hFc ((g ∘ cU) (w3Sub 0)))
    rw [eval_rename, eval_subSlot, update_eq_self, map_zero] at h1
    rw [eval_rename]
    exact h1
  -- Step 3: Prove `rename φ (lowerA4 (polyFn P) 0) ≠ 0`.
  have hprof1_indep (a : InitialData 4 K) (t : K) (u : NonTop4) (hu : u ≠ w3Sub 0) :
      collapseUpperProf P φ (update a (edgeY5 0 1 (by decide)) t) 1 u =
        collapseUpperProf P φ a 1 u := by
    unfold collapseUpperProf
    split_ifs with hw
    · exact update_of_ne (he01_up1 u hw) _ _
    · have hne0 : missCoord (Fin.insertNth (1 : Fin 5) true u.1) ≠ 0 := by
        intro hm
        have h2 := (eq_upSlot_of_not_lt 1 u hw).1
        rw [hm, hup10] at h2; exact hu h2
      have hne1 : missCoord (Fin.insertNth (1 : Fin 5) true u.1) ≠ 1 := by
        have : ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 →
            missCoord (Fin.insertNth (1 : Fin 5) true u.1) ≠ 1 := by decide
        exact this u hw
      exact lowerZ_update_of_not_mem hMA φ a _ (edgeY5 0 1 (by decide)) t
        (he01_other _ hne0 hne1)
  have hA0_ne : rename φ (lowerA4 (polyFn P) 0) ≠ 0 := by
    intro hA0
    have hA0_eval (a : InitialData 4 K) : eval (a ∘ φ) (lowerA4 (polyFn P) 0) = 0 := by
      have := congrArg (MvPolynomial.eval a) hA0; rwa [eval_rename, map_zero] at this
    set Gbase : MvPolynomial (InitialVertex 4) K :=
      (∏ j : Fin 4, rename φ (lowerA4 (polyFn P) j.succ)) *
        rename (φ ∘ lowerInitSub 1) (wronskianSub P (w3Sub 0)) *
        clearedUpperW P φ 0 (upSlot 0 1)
    have hGbase_ne : Gbase ≠ 0 := mul_ne_zero (mul_ne_zero
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA_succ j.succ (Fin.succ_ne_zero j)) hW1) hWup0
    have hsplit (a : InitialData 4 K) (ha : eval a Gbase ≠ 0) :
        (∀ m : Fin 5, m ≠ 0 → eval (a ∘ φ) (lowerA4 (polyFn P) m) ≠ 0) ∧
        eval (a ∘ φ ∘ lowerInitSub 1) (wronskianSub P (w3Sub 0)) ≠ 0 ∧
        eval (collapseUpperProf P φ a 0) (wronskianSub P (upSlot 0 1)) ≠ 0 := by
      dsimp only [Gbase] at ha; rw [map_mul, map_mul, map_prod] at ha
      have hlow (m : Fin 5) (hm0 : m ≠ 0) : eval (a ∘ φ) (lowerA4 (polyFn P) m) ≠ 0 := by
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hm0
        have h1 := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1 j (Finset.mem_univ j)
        rwa [eval_rename] at h1
      refine ⟨hlow, by have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2; rwa [eval_rename] at h1, ?_⟩
      have h1 := (mul_ne_zero_iff.mp ha).2
      rw [eval_clearedUpperW hMA φ 0 (upSlot 0 1) a hlow] at h1
      exact right_ne_zero_of_mul h1
    by_cases hB0 : rename φ (lowerB4 (polyFn P) 0) = 0
    · have hB0_eval (a : InitialData 4 K) : eval (a ∘ φ) (lowerB4 (polyFn P) 0) = 0 := by
        have := congrArg (MvPolynomial.eval a) hB0; rwa [eval_rename, map_zero] at this
      refine hnot_line Gbase hGbase_ne fun a ha c ↦ ?_
      obtain ⟨hlow_a, hW1a, hWup0a⟩ := hsplit a ha
      refine eq_zero_of_parallel_upper_mover hMA φ (r₁ := 0) (m := 1) (by decide)
        (edgeY5 0 1 (by decide)) he01_up0 (fun m hm0 hm1 ↦ he01_other m hm0 hm1)
        (w3Sub 0) he01_slot1 (1 : MvPolynomial (InitialVertex 4) K) a (by simp)
        hlow_a hW1a hWup0a _ _ ?_
      intro t _ hlow_t
      have hc0 := c0_identity_collapse h φ (j₀ := 0) (i := 1) (by decide)
        (update a (edgeY5 0 1 (by decide)) t) (hA0_eval _) (hB0_eval _) (fun j hj0 _ ↦ hlow_t j hj0) c
      rw [hup10] at hc0
      have hupd : update (collapseUpperProf P φ (update a (edgeY5 0 1 (by decide)) t) 1) (w3Sub 0) c =
          update (collapseUpperProf P φ a 1) (w3Sub 0) c := by
        funext u; by_cases hu : u = w3Sub 0
        · subst hu; rw [update_self, update_self]
        · rw [update_of_ne hu, update_of_ne hu, hprof1_indep a t u hu]
      rw [hupd] at hc0
      have hEA := eval_upperA4_of_lowerA4_ne_zero hMA (update a (edgeY5 0 1 (by decide)) t ∘ φ) 0 hlow_t
      have hEB := eval_upperB4_of_lowerA4_ne_zero hMA (update a (edgeY5 0 1 (by decide)) t ∘ φ) 0 hlow_t
      dsimp only at hEA hEB
      change eval (update a (edgeY5 0 1 (by decide)) t ∘ φ) (upperA4 (polyFn P) 0) =
        (∏ j ∈ Finset.univ.erase (0 : Fin 5), eval (update a (edgeY5 0 1 (by decide)) t ∘ φ) (lowerA4 (polyFn P) j)) *
          eval (collapseUpperProf P φ (update a (edgeY5 0 1 (by decide)) t) 0) (topASub P) at hEA
      change eval (update a (edgeY5 0 1 (by decide)) t ∘ φ) (upperB4 (polyFn P) 0) =
        (∏ j ∈ Finset.univ.erase (0 : Fin 5), eval (update a (edgeY5 0 1 (by decide)) t ∘ φ) (lowerA4 (polyFn P) j)) *
          eval (collapseUpperProf P φ (update a (edgeY5 0 1 (by decide)) t) 0) (topBSub P) at hEB
      rw [hEA, hEB] at hc0
      have hprod_ne : (∏ j ∈ Finset.univ.erase (0 : Fin 5),
          eval (update a (edgeY5 0 1 (by decide)) t ∘ φ) (lowerA4 (polyFn P) j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j hj ↦ hlow_t j (Finset.mem_erase.mp hj).1
      refine mul_left_cancel₀ hprod_ne ?_
      linear_combination hc0
    · set Gopen : MvPolynomial (InitialVertex 4) K := Gbase * rename φ (lowerB4 (polyFn P) 0)
      have hGopen_ne : Gopen ≠ 0 := mul_ne_zero hGbase_ne hB0
      refine hnot_line Gopen hGopen_ne fun a ha c ↦ ?_
      dsimp only [Gopen] at ha; rw [map_mul, eval_rename] at ha
      obtain ⟨hlow_a, hW1a, hWup0a⟩ := hsplit a (mul_ne_zero_iff.mp ha).1
      have hB0a : eval (a ∘ φ) (lowerB4 (polyFn P) 0) ≠ 0 := (mul_ne_zero_iff.mp ha).2
      have hpderiv :
          eval (collapseUpperProf P φ a 1) (pderiv (w3Sub 0) (topASub P)) = 0 ∧
          eval (collapseUpperProf P φ a 1) (pderiv (w3Sub 0) (topBSub P)) = 0 := by
        refine eq_zero_of_parallel_upper_mover hMA φ (r₁ := 0) (m := 1) (by decide)
          (edgeY5 0 1 (by decide)) he01_up0 (fun m hm0 hm1 ↦ he01_other m hm0 hm1)
          (w3Sub 0) he01_slot1 (rename φ (lowerB4 (polyFn P) 0)) a (by rwa [eval_rename])
          hlow_a hW1a hWup0a _ _ ?_
        intro t hB0t hlow_t
        rw [eval_rename] at hB0t
        have hcross := congrArg (MvPolynomial.eval (update a (edgeY5 0 1 (by decide)) t ∘ φ))
          (crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) h.consistent 0 1)
        rw [crossPoly4, map_sub, map_mul, map_mul, map_zero] at hcross
        have hEA0 := eval_upperA4_of_lowerA4_ne_zero hMA (update a (edgeY5 0 1 (by decide)) t ∘ φ) 0 hlow_t
        have hEB0 := eval_upperB4_of_lowerA4_ne_zero hMA (update a (edgeY5 0 1 (by decide)) t ∘ φ) 0 hlow_t
        dsimp only at hEA0 hEB0
        change eval (update a (edgeY5 0 1 (by decide)) t ∘ φ) (upperA4 (polyFn P) 0) =
          (∏ j ∈ Finset.univ.erase (0 : Fin 5), eval (update a (edgeY5 0 1 (by decide)) t ∘ φ) (lowerA4 (polyFn P) j)) *
            eval (collapseUpperProf P φ (update a (edgeY5 0 1 (by decide)) t) 0) (topASub P) at hEA0
        change eval (update a (edgeY5 0 1 (by decide)) t ∘ φ) (upperB4 (polyFn P) 0) =
          (∏ j ∈ Finset.univ.erase (0 : Fin 5), eval (update a (edgeY5 0 1 (by decide)) t ∘ φ) (lowerA4 (polyFn P) j)) *
            eval (collapseUpperProf P φ (update a (edgeY5 0 1 (by decide)) t) 0) (topBSub P) at hEB0
        have hEA1 : eval (update a (edgeY5 0 1 (by decide)) t ∘ φ) (upperA4 (polyFn P) 1) =
            (-eval (update a (edgeY5 0 1 (by decide)) t ∘ φ) (lowerB4 (polyFn P) 0)) *
              (∏ m ∈ (Finset.univ.erase (1 : Fin 5)).erase 0,
                eval (update a (edgeY5 0 1 (by decide)) t ∘ φ) (lowerA4 (polyFn P) m)) *
              eval (collapseUpperProf P φ (update a (edgeY5 0 1 (by decide)) t) 1)
                (pderiv (w3Sub 0) (topASub P)) := by
          rw [← eval_rename, ← clearedCollapseUpper_eq_rename_upperA4 h φ 1, ← hup10]
          exact eval_clearedCollapseUpper_of_lowerA_zero φ (r := 1) (j₀ := 0) (by decide)
            (topASub P) hAdeg _ (hA0_eval _) (fun m _ hm0 ↦ hlow_t m hm0)
        have hEB1 : eval (update a (edgeY5 0 1 (by decide)) t ∘ φ) (upperB4 (polyFn P) 1) =
            (-eval (update a (edgeY5 0 1 (by decide)) t ∘ φ) (lowerB4 (polyFn P) 0)) *
              (∏ m ∈ (Finset.univ.erase (1 : Fin 5)).erase 0,
                eval (update a (edgeY5 0 1 (by decide)) t ∘ φ) (lowerA4 (polyFn P) m)) *
              eval (collapseUpperProf P φ (update a (edgeY5 0 1 (by decide)) t) 1)
                (pderiv (w3Sub 0) (topBSub P)) := by
          rw [← eval_rename, ← clearedCollapseUpper_eq_rename_upperB4 h φ 1, ← hup10]
          exact eval_clearedCollapseUpper_of_lowerA_zero φ (r := 1) (j₀ := 0) (by decide)
            (topBSub P) hBdeg _ (hA0_eval _) (fun m _ hm0 ↦ hlow_t m hm0)
        have hpd_indep (R : MvPolynomial NonTop4 K) (hR : R.degreeOf (w3Sub 0) ≤ 1) :
            eval (collapseUpperProf P φ (update a (edgeY5 0 1 (by decide)) t) 1) (pderiv (w3Sub 0) R) =
              eval (collapseUpperProf P φ a 1) (pderiv (w3Sub 0) R) := by
          have hEq : collapseUpperProf P φ (update a (edgeY5 0 1 (by decide)) t) 1 =
              update (collapseUpperProf P φ a 1) (w3Sub 0)
                (collapseUpperProf P φ (update a (edgeY5 0 1 (by decide)) t) 1 (w3Sub 0)) := by
            funext u; by_cases hu : u = w3Sub 0
            · subst hu; rw [update_self]
            · rw [update_of_ne hu]; exact hprof1_indep a t u hu
          rw [hEq]; exact eval_update_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one hR) _ _
        rw [hpd_indep _ (hAdeg _)] at hEA1; rw [hpd_indep _ (hBdeg _)] at hEB1
        rw [hEA0, hEB0, hEA1, hEB1] at hcross
        have hprod0_ne : (∏ j ∈ Finset.univ.erase (0 : Fin 5),
            eval (update a (edgeY5 0 1 (by decide)) t ∘ φ) (lowerA4 (polyFn P) j)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun j hj ↦ hlow_t j (Finset.mem_erase.mp hj).1
        have hprod1_ne : (∏ m ∈ (Finset.univ.erase (1 : Fin 5)).erase 0,
            eval (update a (edgeY5 0 1 (by decide)) t ∘ φ) (lowerA4 (polyFn P) m)) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun m hm ↦ hlow_t m (Finset.mem_erase.mp hm).1
        have hfac_ne := mul_ne_zero hprod0_ne (mul_ne_zero (neg_ne_zero.mpr hB0t) hprod1_ne)
        refine sub_eq_zero.mp ((mul_eq_zero.mp ?_).resolve_left hfac_ne)
        linear_combination -hcross
      obtain ⟨hA0_u, hB0_u⟩ := hzero_y0 a
      exact ⟨eval_update_eq_zero_of_pderiv_zero_and_zero (hAdeg _) _ 0 hA0_u hpderiv.1 c,
        eval_update_eq_zero_of_pderiv_zero_and_zero (hBdeg _) _ 0 hB0_u hpderiv.2 c⟩
  -- Step 4: Upper `1` is degenerate by `clearedCollapseUpper_eq_zero_of_dead_direction_generic`.
  have hA_all (m : Fin 5) : rename φ (lowerA4 (polyFn P) m) ≠ 0 := by
    by_cases hm : m = 0
    · subst hm; exact hA0_ne
    · exact hA_succ m hm
  have hU1_deg : clearedCollapseUpper P φ 1 (topASub P) = 0 ∧
      clearedCollapseUpper P φ 1 (topBSub P) = 0 := by
    refine clearedCollapseUpper_eq_zero_of_dead_direction_generic h φ (m₀ := 1) (r₁ := 0) (by decide)
      (edgeY5 0 1 (by decide)) he01_up0 he01_up1 (fun m hm1 hm0 ↦ he01_other m hm0 hm1)
      (w3Sub 0) he01_slot1 (1 : MvPolynomial (InitialVertex 4) K) one_ne_zero
      (fun a _ x ↦ by
        rw [hup10]
        have hWy0 : eval (collapseUpperProf P φ a 1) (wronskianSub P (w3Sub 0)) = 0 :=
          eval_wronskianSub_eq_zero_of_common_root hMA (w3Sub 0) _ 0 (hzero_y0 a).1 (hzero_y0 a).2
        exact cross_update_of_wronskian_eq_zero hMA (w3Sub 0) _ hWy0 x)
      hA_all hW1 hWup0
  -- Step 5: If `rename φ (lowerB4 (polyFn P) 0) ≠ 0`, `Z₀ ≠ 0` gives two zeros on `U₁`, contradicting `hnot_line`!
  have hB0_zero : rename φ (lowerB4 (polyFn P) 0) = 0 := by
    by_contra hB0_ne
    set Gopen : MvPolynomial (InitialVertex 4) K :=
      (∏ m : Fin 5, rename φ (lowerA4 (polyFn P) m)) * rename φ (lowerB4 (polyFn P) 0)
    have hGopen_ne : Gopen ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_all m) hB0_ne
    refine hnot_line Gopen hGopen_ne fun a ha c ↦ ?_
    dsimp only [Gopen] at ha; rw [map_mul, map_prod] at ha
    have hlow (m : Fin 5) : eval (a ∘ φ) (lowerA4 (polyFn P) m) ≠ 0 := by
      have h1 := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1 m (Finset.mem_univ m)
      rwa [eval_rename] at h1
    have hB0a : eval (a ∘ φ) (lowerB4 (polyFn P) 0) ≠ 0 := by
      have h1 := (mul_ne_zero_iff.mp ha).2; rwa [eval_rename] at h1
    have hZ0_ne : collapseUpperProf P φ a 1 (w3Sub 0) ≠ 0 := by
      unfold collapseUpperProf
      have hnw : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 0).1) < 4 := by decide
      have hmc : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 0).1) = 0 := by decide
      rw [dif_neg hnw, hmc]
      exact div_ne_zero (neg_ne_zero.mpr hB0a) (hlow 0)
    have hU1_A : eval (collapseUpperProf P φ a 1) (topASub P) = 0 := by
      have h1 := congrArg (MvPolynomial.eval a) hU1_deg.1
      rw [map_zero, eval_clearedCollapseUpper_erase φ 1 (topASub P) hAdeg a (fun m _ ↦ hlow m)] at h1
      exact (mul_eq_zero.mp h1).resolve_left
        (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hlow m)
    have hU1_B : eval (collapseUpperProf P φ a 1) (topBSub P) = 0 := by
      have h1 := congrArg (MvPolynomial.eval a) hU1_deg.2
      rw [map_zero, eval_clearedCollapseUpper_erase φ 1 (topBSub P) hBdeg a (fun m _ ↦ hlow m)] at h1
      exact (mul_eq_zero.mp h1).resolve_left
        (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hlow m)
    have hselfA : eval (update (collapseUpperProf P φ a 1) (w3Sub 0) (collapseUpperProf P φ a 1 (w3Sub 0)))
        (topASub P) = 0 := by rw [update_eq_self]; exact hU1_A
    have hselfB : eval (update (collapseUpperProf P φ a 1) (w3Sub 0) (collapseUpperProf P φ a 1 (w3Sub 0)))
        (topBSub P) = 0 := by rw [update_eq_self]; exact hU1_B
    exact topAB_eq_zero_of_two_zeros hMA (w3Sub 0) (collapseUpperProf P φ a 1)
      hZ0_ne ⟨hselfA, hselfB⟩ (hzero_y0 a) c
  -- Pull back `hA0_ne` and `hB0_zero` along `hfac0` / `hinj0` to `s1c`:
  refine ⟨?_, ?_⟩
  · intro hA_s1c
    apply hA0_ne
    rw [rename_lowerA4_eq hMA]
    exact eval_rename_eq_zero_of_fac hfac0 hA_s1c
  · rw [lowerB4_eq_rename_topBSub hMA, rename_rename] at hB0_zero
    have hf : φ ∘ lowerInitSub 0 = collEmb φ s1c 0 ∘ s1c := funext hfac0
    rw [hf, ← rename_rename] at hB0_zero
    exact (map_eq_zero_iff _ (rename_injective _ hinj0)).mp hB0_zero

/-! ## 3. Proposition A5 on `φ₁`: Branch `(I)` (`Λ₂₃(0)`) vs Branch `(II')` (constant solve on `{y₀ = 0}`) -/

/-- If `evalZeroVar (w3Sub 0) (wronskianSub P v) = 0` for every `v ≠ w3Sub 0`, then
`evalZeroVar (w3Sub 0) (topASub P)` and `evalZeroVar (w3Sub 0) (topBSub P)` are scalar multiples
(constant solve `c' ∈ K ∪ {∞}` on `{y₀ = 0}`) over EVERY field `K` (arbitrary characteristic). -/
private theorem const_solve_of_all_wronskian_zero_on_y0 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hWall : ∀ v : NonTop4, v ≠ w3Sub 0 → evalZeroVar (w3Sub 0) (wronskianSub P v) = 0) :
    (evalZeroVar (w3Sub 0) (topASub P) ≠ 0 ∧
      ∃ c' : K, evalZeroVar (w3Sub 0) (topBSub P) = -(C c' * evalZeroVar (w3Sub 0) (topASub P))) ∨
    (evalZeroVar (w3Sub 0) (topASub P) = 0 ∧ evalZeroVar (w3Sub 0) (topBSub P) ≠ 0) := by
  classical
  have hMA := h.multiAffine
  have hAdeg (v : NonTop4) : (topASub P).degreeOf v ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v
  have hBdeg (v : NonTop4) : (topBSub P).degreeOf v ≤ 1 := degreeOf_restrictNonTop_le hMA v
  set A0 := evalZeroVar (w3Sub 0) (topASub P)
  set B0 := evalZeroVar (w3Sub 0) (topBSub P)
  -- `A0` and `B0` cannot both vanish (`coprime_topABSub`).
  have hnot_both : ¬ (A0 = 0 ∧ B0 = 0) := by
    rintro ⟨hA0, hB0⟩
    dsimp only [A0] at hA0
    dsimp only [B0] at hB0
    have hX_A : X (w3Sub 0) ∣ topASub P := ⟨pderiv (w3Sub 0) (topASub P), by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hAdeg (w3Sub 0)); rwa [hA0, add_zero] at h1⟩
    have hX_B : X (w3Sub 0) ∣ topBSub P := ⟨pderiv (w3Sub 0) (topBSub P), by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hBdeg (w3Sub 0)); rwa [hB0, add_zero] at h1⟩
    have hunit : IsUnit (X (w3Sub 0) : MvPolynomial NonTop4 K) :=
      (coprime_topABSub h.irreducible h.fullSupport hMA).2.2 (X (w3Sub 0)) hX_A hX_B
    obtain ⟨u, hu⟩ := hunit.exists_right_inv
    have h01 := congrArg (MvPolynomial.eval (0 : NonTop4 → K)) hu
    simp only [map_mul, eval_X, map_one, Pi.zero_apply, zero_mul] at h01
    exact zero_ne_one h01
  by_cases hA0_zero : A0 = 0
  · exact Or.inr ⟨hA0_zero, fun hB0 ↦ hnot_both ⟨hA0_zero, hB0⟩⟩
  · left
    -- For every `g : NonTop4 → K`, `v : NonTop4`, `t : K`: `A0(update g v t) * B0(g) = A0(g) * B0(update g v t)`.
    have hstep (g : NonTop4 → K) (v : NonTop4) (t : K) :
        eval (update g v t) A0 * eval g B0 = eval g A0 * eval (update g v t) B0 := by
      by_cases hv : v = w3Sub 0
      · subst hv; rw [eval_update_evalZeroVar, eval_update_evalZeroVar]
      · have hW0 : eval (update g (w3Sub 0) 0) (wronskianSub P v) = 0 := by
          have := congrArg (MvPolynomial.eval g) (hWall v hv)
          rwa [map_zero, eval_evalZeroVar] at this
        have hdiff := eval_wronskianSub_two_point_diff' hMA v (update g (w3Sub 0) 0) t (g v)
        rw [hW0, mul_zero] at hdiff
        have hu1 : update (update g (w3Sub 0) 0) v t = update (update g v t) (w3Sub 0) 0 :=
          (update_comm hv _ _ _).symm
        have hu2 : update (update g (w3Sub 0) 0) v (g v) = update g (w3Sub 0) 0 := by
          rw [update_comm (Ne.symm hv), update_eq_self]
        rw [hu1, hu2] at hdiff
        simp only [A0, B0, eval_evalZeroVar]
        linear_combination hdiff
    -- Pick a basepoint `g₀` with `eval g₀ A0 ≠ 0`:
    obtain ⟨g₀, hg₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hA0_zero
    set c' : K := -eval g₀ B0 / eval g₀ A0
    have hratio (g : NonTop4 → K) : eval g B0 = -c' * eval g A0 := by
      -- Walk from `g₀` to `g` coordinate by coordinate via a Zariski-dense intermediate point!
      -- Even cleaner: prove `eval g₁ A0 * eval g₂ B0 = eval g₂ A0 * eval g₁ B0` whenever `eval g₁ A0 ≠ 0`
      -- and `g₁, g₂` differ in a Finset `S`, by induction on `S`? Wait: intermediate steps could hit `A0 = 0`!
      -- Avoid hitting `A0 = 0` by picking ONE generic intermediate point `h` via `Infinite K`!
      -- Actually, even simpler: fix `g₁ = g₀` and prove `B0 + C c' * A0 = 0` directly by `pderiv v (B0 + C c' * A0)`?
      -- Wait: `eval g (A0 * B0(g₀) - B0 * A0(g₀)) = 0`!
      -- Let `D := C (eval g₀ A0) * B0 - C (eval g₀ B0) * A0`. We want `D = 0`!
      -- Step-by-step on `Finset`: for any `S : Finset NonTop4`, if `eval (g_S) A0 ≠ 0` at every prefix, `D(g_S) = 0`!
      -- Since `A0` is multiaffine and nonzero, on the Zariski-open locus where ALL 15 prefixes along a fixed order
      -- of `NonTop4` have `A0 ≠ 0`, `eval g D = 0`!
      have hD0 : C (eval g₀ A0) * B0 - C (eval g₀ B0) * A0 = 0 := by
        -- Order the 15 elements of `NonTop4` via `Fintype.equivFin NonTop4`:
        let eN : Fin (Fintype.card NonTop4) ≃ NonTop4 := (Fintype.equivFin NonTop4).symm
        let pref (k : ℕ) (a : NonTop4 → K) : NonTop4 → K :=
          fun v ↦ if (eN.symm v).val < k then a v else g₀ v
        let prefPoly (k : ℕ) : MvPolynomial NonTop4 K :=
          aeval (fun v ↦ if (eN.symm v).val < k then X v else C (g₀ v)) A0
        have hev_pref (k : ℕ) (a : NonTop4 → K) : eval a (prefPoly k) = eval (pref k a) A0 := by
          dsimp only [prefPoly, pref]; rw [eval_aeval_eq]
          refine congrArg (fun f ↦ eval f A0) (funext fun v ↦ ?_)
          split_ifs <;> simp
        have hpref_ne (k : ℕ) : prefPoly k ≠ 0 := by
          intro h0
          have hev := congrArg (MvPolynomial.eval g₀) h0
          rw [map_zero, hev_pref] at hev
          have hpg : pref k g₀ = g₀ := funext fun v ↦ by simp [pref]
          rw [hpg] at hev; exact hg₀ hev
        set Gprod : MvPolynomial NonTop4 K := ∏ k : Fin (Fintype.card NonTop4 + 1), prefPoly k.val
        have hGprod_ne : Gprod ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hpref_ne k.val
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGprod_ne fun a ha ↦ ?_
        dsimp only [Gprod] at ha
        rw [map_prod, Finset.prod_ne_zero_iff] at ha
        have hAk (k : ℕ) (hk : k ≤ Fintype.card NonTop4) : eval (pref k a) A0 ≠ 0 := by
          have h1 := ha ⟨k, Nat.lt_succ_of_le hk⟩ (Finset.mem_univ _)
          rwa [hev_pref] at h1
        have hind : ∀ k : ℕ, k ≤ Fintype.card NonTop4 →
            eval g₀ A0 * eval (pref k a) B0 = eval g₀ B0 * eval (pref k a) A0 := by
          intro k
          induction k with
          | zero =>
            intro _
            have hp0 : pref 0 a = g₀ := funext fun v ↦ by simp [pref]
            rw [hp0]; ring
          | succ k ih =>
            intro hk
            have ihk := ih (Nat.le_of_succ_le hk)
            have hAk0 : eval (pref k a) A0 ≠ 0 := hAk k (Nat.le_of_succ_le hk)
            have hupd : pref (k + 1) a = update (pref k a) (eN ⟨k, hk⟩) (a (eN ⟨k, hk⟩)) := by
              funext v
              by_cases hv : v = eN ⟨k, hk⟩
              · subst hv; simp [pref, Nat.lt_succ_self]
              · rw [update_of_ne hv]; dsimp only [pref]
                have hne : (eN.symm v).val ≠ k := fun he ↦ hv (by
                  have hfin : eN.symm v = ⟨k, hk⟩ := Fin.ext he
                  exact (eN.symm_apply_eq.mp hfin))
                have hiff : (eN.symm v).val < k + 1 ↔ (eN.symm v).val < k := by omega
                simp [hiff]
            have hst := hstep (pref k a) (eN ⟨k, hk⟩) (a (eN ⟨k, hk⟩))
            rw [← hupd] at hst
            refine mul_left_cancel₀ hAk0 ?_
            linear_combination eval (pref (k + 1) a) A0 * ihk + eval g₀ A0 * hst.symm
        have hfull : pref (Fintype.card NonTop4) a = a := funext fun v ↦ if_pos (eN.symm v).isLt
        have hfin := hind (Fintype.card NonTop4) le_rfl
        rw [hfull] at hfin
        rw [map_sub, map_mul, map_mul, eval_C, eval_C]
        linear_combination hfin
      have hev := congrArg (MvPolynomial.eval g) hD0
      rw [map_zero, map_sub, map_mul, map_mul, eval_C, eval_C] at hev
      dsimp only [c']; field_simp [hg₀]; linear_combination hev
    refine ⟨hA0_zero, c', ?_⟩
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_)
    rw [map_sub, map_neg, map_mul, eval_C, hratio g]; ring

set_option maxHeartbeats 1200000 in
/-- Helper for `phi1_branchI_or_branchII_const`: on `phi1Collapse5`, when `¬ Λ₂₃(0)`, every upper
cube `r : Fin 5` is nondegenerate (either `topASub P` or `topBSub P` has nonzero cleared upper
polynomial). -/
private theorem phi1_upper_nondeg [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hA_all : ∀ m : Fin 5, rename phi1Collapse5 (lowerA4 (polyFn P) m) ≠ 0)
    (hB0 : rename phi1Collapse5 (lowerB4 (polyFn P) 0) = 0)
    (hB1 : rename phi1Collapse5 (lowerB4 (polyFn P) 1) = 0)
    (hLam : ¬ (rename pairCollapse23 (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub P))) = 0 ∧
      rename pairCollapse23 (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topBSub P))) = 0))
    (r : Fin 5) :
    ∃ Rr : MvPolynomial NonTop4 K, (Rr = topASub P ∨ Rr = topBSub P) ∧
      clearedCollapseUpper P phi1Collapse5 r Rr ≠ 0 := by
  have hMA := h.multiAffine
  have hAdeg (v : NonTop4) : (topASub P).degreeOf v ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v
  have hBdeg (v : NonTop4) : (topBSub P).degreeOf v ≤ 1 := degreeOf_restrictNonTop_le hMA v
  by_contra hboth
  push Not at hboth
  have hA_r : clearedCollapseUpper P phi1Collapse5 r (topASub P) = 0 := hboth _ (Or.inl rfl)
  have hB_r : clearedCollapseUpper P phi1Collapse5 r (topBSub P) = 0 := hboth _ (Or.inr rfl)
  have hB0_ev (a : InitialData 4 K) : eval (a ∘ phi1Collapse5) (lowerB4 (polyFn P) 0) = 0 := by
    have := congrArg (MvPolynomial.eval a) hB0; rwa [eval_rename, map_zero] at this
  have hB1_ev (a : InitialData 4 K) : eval (a ∘ phi1Collapse5) (lowerB4 (polyFn P) 1) = 0 := by
    have := congrArg (MvPolynomial.eval a) hB1; rwa [eval_rename, map_zero] at this
  set Gall : MvPolynomial (InitialVertex 4) K := ∏ m : Fin 5, rename phi1Collapse5 (lowerA4 (polyFn P) m)
  have hGall_ne : Gall ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_all m
  have hUr_ev (r' : Fin 5) (R : MvPolynomial NonTop4 K) (hRd : ∀ u, R.degreeOf u ≤ 1)
      (hR0 : clearedCollapseUpper P phi1Collapse5 r' R = 0) (a : InitialData 4 K)
      (ha : eval a Gall ≠ 0) : eval (collapseUpperProf P phi1Collapse5 a r') R = 0 := by
    dsimp only [Gall] at ha
    rw [map_prod, Finset.prod_ne_zero_iff] at ha
    have hlow (m : Fin 5) : eval (a ∘ phi1Collapse5) (lowerA4 (polyFn P) m) ≠ 0 := by
      have h1 := ha m (Finset.mem_univ m); rwa [eval_rename] at h1
    have h1 := congrArg (MvPolynomial.eval a) hR0
    rw [map_zero, eval_clearedCollapseUpper_erase phi1Collapse5 r' R hRd a (fun m _ ↦ hlow m)] at h1
    exact (mul_eq_zero.mp h1).resolve_left (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hlow m)
  have hkill_y0 (hA0 : evalZeroVar (w3Sub 0) (topASub P) = 0)
      (hB0' : evalZeroVar (w3Sub 0) (topBSub P) = 0) : False := by
    have hX_A : X (w3Sub 0) ∣ topASub P := ⟨pderiv (w3Sub 0) (topASub P), by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hAdeg (w3Sub 0)); rwa [hA0, add_zero] at h1⟩
    have hX_B : X (w3Sub 0) ∣ topBSub P := ⟨pderiv (w3Sub 0) (topBSub P), by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hBdeg (w3Sub 0)); rwa [hB0', add_zero] at h1⟩
    have hunit : IsUnit (X (w3Sub 0) : MvPolynomial NonTop4 K) :=
      (coprime_topABSub h.irreducible h.fullSupport hMA).2.2 (X (w3Sub 0)) hX_A hX_B
    obtain ⟨u, hu⟩ := hunit.exists_right_inv
    have h01 := congrArg (MvPolynomial.eval (0 : NonTop4 → K)) hu
    simp only [map_mul, eval_X, map_one, Pi.zero_apply, zero_mul] at h01
    exact zero_ne_one h01
  have hpull23 (rU : Fin 5) (hrU0 : rU ≠ 0) (hrU1 : rU ≠ 1)
      (k2 : Fin 2 → Fin 5) (hk_inj : Injective k2) (hk_ne : ∀ j, k2 j ≠ rU)
      (huns : ∀ m : Fin 5, m ≠ rU → (∀ j, k2 j ≠ m) → m = 0 ∨ m = 1)
      (v2 : Fin 2 → InitialVertex 4)
      (hv_up : ∀ (j : Fin 2) (u : NonTop4) (hw : Cube.weight (Fin.insertNth rU true u.1) < 4),
        phi1Collapse5 ⟨Fin.insertNth rU true u.1, hw⟩ ≠ v2 j)
      (hv_tri : ∀ i j : Fin 2, i < j → ∀ u : NonTop4, phi1Collapse5 (lowerInitSub (k2 i) u) ≠ v2 j)
      (hcf : ∀ (u u' : NonTop4) (hw : Cube.weight (Fin.insertNth rU true u.1) < 4)
        (hw' : Cube.weight (Fin.insertNth rU true u'.1) < 4),
        phi1Collapse5 ⟨Fin.insertNth rU true u.1, hw⟩ = phi1Collapse5 ⟨Fin.insertNth rU true u'.1, hw'⟩ →
        pairCollapse23 u = pairCollapse23 u')
      (hfx : ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth rU true u.1) < 4 → pairCollapse23 u = u)
      (hNC : ∀ j : Fin 2, lowerNC P phi1Collapse5 (k2 j) (v2 j) 0 1 ≠ 0)
      (hu0 : upSlot rU 0 = w3Sub 0) (hu1 : upSlot rU 1 = w3Sub 1)
      (hArU : clearedCollapseUpper P phi1Collapse5 rU (topASub P) = 0)
      (hBrU : clearedCollapseUpper P phi1Collapse5 rU (topBSub P) = 0) : False := by
    have hM2 : Gall * (∏ j : Fin 2, rename phi1Collapse5 (lowerA4 (polyFn P) (k2 j))) *
        (∏ j : Fin 2, lowerNC P phi1Collapse5 (k2 j) (v2 j) ((fun _ ↦ 0 : Fin 2 → K) j) ((fun _ ↦ 1 : Fin 2 → K) j)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hGall_ne (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA_all (k2 j)))
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hNC j)
    have h1 (R : MvPolynomial NonTop4 K) (hRd : ∀ u, R.degreeOf u ≤ 1)
        (hR0 : clearedCollapseUpper P phi1Collapse5 rU R = 0) :
        rename pairCollapse23 (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) R)) = 0 := by
      refine rename_eq_zero_of_sweepN_collapse hMA phi1Collapse5 rU k2 hk_inj hk_ne v2
        hv_up hv_tri pairCollapse23 hcf hfx Gall (fun _ ↦ 0) (fun _ ↦ 1) hM2 _ ?_ ?_
      · intro m hm hmk g c
        rcases huns m hm hmk with rfl | rfl
        · rw [hu0]; exact eval_update_evalZeroVar _ _ g c
        · rw [hu1, eval_evalZeroVar2, eval_evalZeroVar2,
            update_comm (by decide : w3Sub 1 ≠ w3Sub 0), update_idem,
            update_comm (by decide : w3Sub 0 ≠ w3Sub 1)]
      · intro a ha _
        have hZ0 : collapseUpperProf P phi1Collapse5 a rU (w3Sub 0) = 0 := by
          rw [← hu0]; unfold collapseUpperProf
          rw [dif_neg (not_lt_upSlot hrU0.symm), missCoord_upSlot hrU0.symm,
            hB0_ev a, neg_zero, zero_div]
        have hZ1 : collapseUpperProf P phi1Collapse5 a rU (w3Sub 1) = 0 := by
          rw [← hu1]; unfold collapseUpperProf
          rw [dif_neg (not_lt_upSlot hrU1.symm), missCoord_upSlot hrU1.symm,
            hB1_ev a, neg_zero, zero_div]
        rw [eval_evalZeroVar2]
        have hu : update (update (collapseUpperProf P phi1Collapse5 a rU) (w3Sub 0) 0) (w3Sub 1) 0 =
            collapseUpperProf P phi1Collapse5 a rU := by
          funext u
          by_cases h1' : u = w3Sub 1
          · subst h1'; rw [update_self, hZ1]
          · rw [update_of_ne h1']
            by_cases h0 : u = w3Sub 0
            · subst h0; rw [update_self, hZ0]
            · rw [update_of_ne h0]
        rw [hu]
        exact hUr_ev rU R hRd hR0 a ha
    exact hLam ⟨h1 (topASub P) hAdeg hArU, h1 (topBSub P) hBdeg hBrU⟩
  fin_cases r
  · have hpull0 (R : MvPolynomial NonTop4 K) (hRd : ∀ u, R.degreeOf u ≤ 1)
        (hR0 : clearedCollapseUpper P phi1Collapse5 0 R = 0) : evalZeroVar (w3Sub 0) R = 0 := by
      suffices h0 : rename id (evalZeroVar (w3Sub 0) R) = 0 by simpa [MvPolynomial.rename_id] using h0
      set k0 : Fin 3 → Fin 5 := ![2, 3, 4]
      set v0 : Fin 3 → InitialVertex 4 := ![edgeY5 0 2 (by decide), edgeY5 0 3 (by decide), edgeY5 0 4 (by decide)]
      have hNC0 (j : Fin 3) : lowerNC P phi1Collapse5 (k0 j) (v0 j) 0 1 ≠ 0 := by
        have hiff : ∀ (j : Fin 3) (u : NonTop4), phi1Collapse5 (lowerInitSub (k0 j) u) = v0 j ↔ u = w3Sub 0 := by
          decide
        rw [lowerNC_eq hMA phi1Collapse5 (k0 j) (v0 j) (w3Sub 0) (hiff j) 0 1]
        refine mul_ne_zero (by rw [sub_zero, ne_eq, C_eq_zero]; exact one_ne_zero) ?_
        fin_cases j
        · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 2 (by decide)) (collEmb_phi1P_injective 2 (by decide)) (pairAlive_y0 h)
        · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 3 (by decide)) (collEmb_phi1P_injective 3 (by decide)) (pairAlive_y0 h)
        · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 4 (by decide)) (collEmb_phi1P_injective 4 (by decide)) (pairAlive_y0 h)
      have hM0 : Gall * (∏ j : Fin 3, rename phi1Collapse5 (lowerA4 (polyFn P) (k0 j))) *
          (∏ j : Fin 3, lowerNC P phi1Collapse5 (k0 j) (v0 j) ((fun _ ↦ 0 : Fin 3 → K) j) ((fun _ ↦ 1 : Fin 3 → K) j)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hGall_ne (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA_all (k0 j)))
          (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hNC0 j)
      refine rename_eq_zero_of_sweepN_collapse hMA phi1Collapse5 0 k0 (by decide) (by decide) v0
        (by decide) (by decide) id (by decide) (fun _ _ ↦ rfl) Gall (fun _ ↦ 0) (fun _ ↦ 1) hM0 _ ?_ ?_
      · intro m hm hmk g c
        have hm1 : m = 1 := by
          fin_cases m
          · exact absurd rfl hm
          · rfl
          · exact absurd rfl (hmk 0)
          · exact absurd rfl (hmk 1)
          · exact absurd rfl (hmk 2)
        subst hm1; have hus : upSlot 0 1 = w3Sub 0 := by decide
        rw [hus]; exact eval_update_evalZeroVar _ _ g c
      · intro a ha _
        have hZ1 : collapseUpperProf P phi1Collapse5 a 0 (w3Sub 0) = 0 := by
          unfold collapseUpperProf
          have hnw : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true (w3Sub 0).1) < 4 := by decide
          have hmc : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 0).1) = 1 := by decide
          rw [dif_neg hnw, hmc, hB1_ev a, neg_zero, zero_div]
        rw [eval_evalZeroVar]
        conv_lhs => rw [← hZ1, update_eq_self]
        exact hUr_ev 0 R hRd hR0 a ha
    exact hkill_y0 (hpull0 (topASub P) hAdeg hA_r) (hpull0 (topBSub P) hBdeg hB_r)
  · have hpull1 (R : MvPolynomial NonTop4 K) (hRd : ∀ u, R.degreeOf u ≤ 1)
        (hR0 : clearedCollapseUpper P phi1Collapse5 1 R = 0) : evalZeroVar (w3Sub 0) R = 0 := by
      suffices h0 : rename id (evalZeroVar (w3Sub 0) R) = 0 by simpa [MvPolynomial.rename_id] using h0
      set k1 : Fin 3 → Fin 5 := ![2, 3, 4]
      set v1 : Fin 3 → InitialVertex 4 := ![edgeY5 1 2 (by decide), edgeY5 1 3 (by decide), edgeY5 1 4 (by decide)]
      have hNC1 (j : Fin 3) : lowerNC P phi1Collapse5 (k1 j) (v1 j) 0 1 ≠ 0 := by
        have hiff : ∀ (j : Fin 3) (u : NonTop4), phi1Collapse5 (lowerInitSub (k1 j) u) = v1 j ↔ u = w3Sub 1 := by
          decide
        rw [lowerNC_eq hMA phi1Collapse5 (k1 j) (v1 j) (w3Sub 1) (hiff j) 0 1]
        refine mul_ne_zero (by rw [sub_zero, ne_eq, C_eq_zero]; exact one_ne_zero) ?_
        fin_cases j
        · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 2 (by decide)) (collEmb_phi1P_injective 2 (by decide)) (pairAlive_y1 h)
        · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 3 (by decide)) (collEmb_phi1P_injective 3 (by decide)) (pairAlive_y1 h)
        · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 4 (by decide)) (collEmb_phi1P_injective 4 (by decide)) (pairAlive_y1 h)
      have hM1 : Gall * (∏ j : Fin 3, rename phi1Collapse5 (lowerA4 (polyFn P) (k1 j))) *
          (∏ j : Fin 3, lowerNC P phi1Collapse5 (k1 j) (v1 j) ((fun _ ↦ 0 : Fin 3 → K) j) ((fun _ ↦ 1 : Fin 3 → K) j)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hGall_ne (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA_all (k1 j)))
          (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hNC1 j)
      refine rename_eq_zero_of_sweepN_collapse hMA phi1Collapse5 1 k1 (by decide) (by decide) v1
        (by decide) (by decide) id (by decide) (fun _ _ ↦ rfl) Gall (fun _ ↦ 0) (fun _ ↦ 1) hM1 _ ?_ ?_
      · intro m hm hmk g c
        have hm0 : m = 0 := by
          fin_cases m
          · rfl
          · exact absurd rfl hm
          · exact absurd rfl (hmk 0)
          · exact absurd rfl (hmk 1)
          · exact absurd rfl (hmk 2)
        subst hm0; have hus : upSlot 1 0 = w3Sub 0 := by decide
        rw [hus]; exact eval_update_evalZeroVar _ _ g c
      · intro a ha _
        have hZ0 : collapseUpperProf P phi1Collapse5 a 1 (w3Sub 0) = 0 := by
          unfold collapseUpperProf
          have hnw : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 0).1) < 4 := by decide
          have hmc : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 0).1) = 0 := by decide
          rw [dif_neg hnw, hmc, hB0_ev a, neg_zero, zero_div]
        rw [eval_evalZeroVar]
        conv_lhs => rw [← hZ0, update_eq_self]
        exact hUr_ev 1 R hRd hR0 a ha
    exact hkill_y0 (hpull1 (topASub P) hAdeg hA_r) (hpull1 (topBSub P) hBdeg hB_r)
  · have hNC (j : Fin 2) : lowerNC P phi1Collapse5 ((![3, 4] : Fin 2 → Fin 5) j)
        ((![edgeY5 2 3 (by decide), edgeY5 2 4 (by decide)] : Fin 2 → InitialVertex 4) j) 0 1 ≠ 0 := by
      have hiff : ∀ (j : Fin 2) (u : NonTop4),
          phi1Collapse5 (lowerInitSub ((![3, 4] : Fin 2 → Fin 5) j) u) =
            (![edgeY5 2 3 (by decide), edgeY5 2 4 (by decide)] : Fin 2 → InitialVertex 4) j ↔
          u = w3Sub 2 := by decide
      rw [lowerNC_eq hMA phi1Collapse5 _ _ (w3Sub 2) (hiff j) 0 1]
      refine mul_ne_zero (by rw [sub_zero, ne_eq, C_eq_zero]; exact one_ne_zero) ?_
      fin_cases j
      · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 3 (by decide)) (collEmb_phi1P_injective 3 (by decide)) (pairAlive_y2 h)
      · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 4 (by decide)) (collEmb_phi1P_injective 4 (by decide)) (pairAlive_y2 h)
    exact hpull23 2 (by decide) (by decide) ![3, 4] (by decide) (by decide) (by decide)
      ![edgeY5 2 3 (by decide), edgeY5 2 4 (by decide)] (by decide) (by decide) (by decide)
      (by decide) hNC (by decide) (by decide) hA_r hB_r
  · have hNC (j : Fin 2) : lowerNC P phi1Collapse5 ((![2, 4] : Fin 2 → Fin 5) j)
        ((![edgeY5 3 2 (by decide), edgeY5 3 4 (by decide)] : Fin 2 → InitialVertex 4) j) 0 1 ≠ 0 := by
      have hiff : ∀ (j : Fin 2) (u : NonTop4),
          phi1Collapse5 (lowerInitSub ((![2, 4] : Fin 2 → Fin 5) j) u) =
            (![edgeY5 3 2 (by decide), edgeY5 3 4 (by decide)] : Fin 2 → InitialVertex 4) j ↔
          u = (![w3Sub 2, w3Sub 3] : Fin 2 → NonTop4) j := by decide
      rw [lowerNC_eq hMA phi1Collapse5 _ _ _ (hiff j) 0 1]
      refine mul_ne_zero (by rw [sub_zero, ne_eq, C_eq_zero]; exact one_ne_zero) ?_
      fin_cases j
      · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 2 (by decide)) (collEmb_phi1P_injective 2 (by decide)) (pairAlive_y2 h)
      · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 4 (by decide)) (collEmb_phi1P_injective 4 (by decide)) (pairAlive_y3 h)
    exact hpull23 3 (by decide) (by decide) ![2, 4] (by decide) (by decide) (by decide)
      ![edgeY5 3 2 (by decide), edgeY5 3 4 (by decide)] (by decide) (by decide) (by decide)
      (by decide) hNC (by decide) (by decide) hA_r hB_r
  · have hNC (j : Fin 2) : lowerNC P phi1Collapse5 ((![2, 3] : Fin 2 → Fin 5) j)
        ((![edgeY5 4 2 (by decide), edgeY5 4 3 (by decide)] : Fin 2 → InitialVertex 4) j) 0 1 ≠ 0 := by
      have hiff : ∀ (j : Fin 2) (u : NonTop4),
          phi1Collapse5 (lowerInitSub ((![2, 3] : Fin 2 → Fin 5) j) u) =
            (![edgeY5 4 2 (by decide), edgeY5 4 3 (by decide)] : Fin 2 → InitialVertex 4) j ↔
          u = w3Sub 3 := by decide
      rw [lowerNC_eq hMA phi1Collapse5 _ _ (w3Sub 3) (hiff j) 0 1]
      refine mul_ne_zero (by rw [sub_zero, ne_eq, C_eq_zero]; exact one_ne_zero) ?_
      fin_cases j
      · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 2 (by decide)) (collEmb_phi1P_injective 2 (by decide)) (pairAlive_y3 h)
      · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 3 (by decide)) (collEmb_phi1P_injective 3 (by decide)) (pairAlive_y3 h)
    exact hpull23 4 (by decide) (by decide) ![2, 3] (by decide) (by decide) (by decide)
      ![edgeY5 4 2 (by decide), edgeY5 4 3 (by decide)] (by decide) (by decide) (by decide)
      (by decide) hNC (by decide) (by decide) hA_r hB_r

set_option maxHeartbeats 800000 in
/-- Helper for `phi1_branchI_or_branchII_const`: when `W_{y₁}|_{y₀=0} = W_{y₂}|_{y₀=0} = W_{y₃}|_{y₀=0} = 0`
and `¬ Λ₂₃(0)`, every other Wronskian `W_v|_{y₀=0}` (`v ≠ w3Sub 0`) also vanishes! -/
private theorem phi1_wronskian_zero_of_all_w3_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hA_all : ∀ m : Fin 5, rename phi1Collapse5 (lowerA4 (polyFn P) m) ≠ 0)
    (hB0 : rename phi1Collapse5 (lowerB4 (polyFn P) 0) = 0)
    (hB1 : rename phi1Collapse5 (lowerB4 (polyFn P) 1) = 0)
    (hW1 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 1)) = 0)
    (hW2 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 2)) = 0)
    (hW3 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 3)) = 0)
    (hLam : ¬ (rename pairCollapse23 (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub P))) = 0 ∧
      rename pairCollapse23 (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topBSub P))) = 0))
    (v : NonTop4) (hv0 : v ≠ w3Sub 0) :
    evalZeroVar (w3Sub 0) (wronskianSub P v) = 0 := by
  have hMA := h.multiAffine
  have hAdeg (u : NonTop4) : (topASub P).degreeOf u ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) u
  have hBdeg (u : NonTop4) : (topBSub P).degreeOf u ≤ 1 := degreeOf_restrictNonTop_le hMA u
  by_cases hv1 : v = w3Sub 1; · subst hv1; exact hW1
  by_cases hv2 : v = w3Sub 2; · subst hv2; exact hW2
  by_cases hv3 : v = w3Sub 3; · subst hv3; exact hW3
  have hv_lt3 : Cube.weight v.1 < 3 := by
    have hall : ∀ u : NonTop4, u = w3Sub 0 ∨ u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3 ∨
        Cube.weight u.1 < 3 := by decide
    rcases hall v with h0 | h1 | h2 | h3 | hlt
    · exact absurd h0 hv0
    · exact absurd h1 hv1
    · exact absurd h2 hv2
    · exact absurd h3 hv3
    · exact hlt
  have hvw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 :=
    (by decide : ∀ u : NonTop4, Cube.weight u.1 < 3 →
      Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4) v hv_lt3
  set wv : InitialVertex 4 := ⟨Fin.insertNth (0 : Fin 5) true v.1, hvw⟩
  have hexR : ∃ r : Fin 5, r ≠ 0 ∧ wv.1 r = false :=
    (by decide : ∀ u : NonTop4, Cube.weight u.1 < 3 →
      ∃ r : Fin 5, r ≠ 0 ∧ (Fin.insertNth (α := fun _ ↦ Bool) (0 : Fin 5) true u.1) r = false) v hv_lt3
  obtain ⟨r, hr0, hwr_false⟩ := hexR
  have hφ1_wv : phi1Collapse5 wv = wv := by
    have : ∀ w : InitialVertex 4, w.1 0 = true → phi1Collapse5 w = w := by decide
    exact this wv (by simp [wv])
  have hφ1_upR_ne (u : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4) :
      phi1Collapse5 ⟨Fin.insertNth r true u.1, hw⟩ ≠ wv := by
    intro heq
    have hbit_all : ∀ (r' : Fin 5) (w : InitialVertex 4),
        (r' ≠ 0 ∧ w.1 r' = true ∧ (phi1Collapse5 w).1 0 = true) →
        (phi1Collapse5 w).1 r' = true := by decide
    have hbit : (phi1Collapse5 ⟨Fin.insertNth r true u.1, hw⟩).1 r = true :=
      hbit_all r ⟨Fin.insertNth r true u.1, hw⟩ ⟨hr0, by simp, by rw [heq]; simp [wv]⟩
    rw [heq, hwr_false] at hbit; exact Bool.false_ne_true hbit
  have hφ1_up0_iff (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4) :
      phi1Collapse5 ⟨Fin.insertNth 0 true u.1, hw⟩ = wv ↔ u = v := by
    have hfix : ∀ w : InitialVertex 4, w.1 0 = true → phi1Collapse5 w = w := by decide
    rw [hfix _ (by simp)]
    constructor
    · intro hsub
      have h1 := congrArg Subtype.val hsub
      exact Subtype.ext (funext fun i ↦ by
        simpa [wv, Fin.insertNth_apply_succAbove] using congrFun h1 ((0 : Fin 5).succAbove i))
    · rintro rfl; rfl
  obtain ⟨Rr, hRr_mem, hRr_ne⟩ := phi1_upper_nondeg h hA_all hB0 hB1 hLam r
  obtain ⟨R0, hR0_mem, hR0_ne⟩ := phi1_upper_nondeg h hA_all hB0 hB1 hLam 0
  have hRr_deg (u : NonTop4) : Rr.degreeOf u ≤ 1 := by
    rcases hRr_mem with rfl | rfl; exact hAdeg u; exact hBdeg u
  have hR0_deg (u : NonTop4) : R0.degreeOf u ≤ 1 := by
    rcases hR0_mem with rfl | rfl; exact hAdeg u; exact hBdeg u
  set Gv : MvPolynomial (InitialVertex 4) K :=
    (∏ m : Fin 5, rename phi1Collapse5 (lowerA4 (polyFn P) m)) *
      clearedCollapseUpper P phi1Collapse5 r Rr * clearedCollapseUpper P phi1Collapse5 0 R0
  have hGv_ne : Gv ≠ 0 := mul_ne_zero (mul_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hA_all m) hRr_ne) hR0_ne
  have hW_on_Gv (a : InitialData 4 K) (ha : eval a Gv ≠ 0) :
      eval (collapseUpperProf P phi1Collapse5 a 0) (wronskianSub P v) = 0 := by
    letI := Classical.decEq K
    dsimp only [Gv] at ha; rw [map_mul, map_mul, map_prod] at ha
    have hlow (m : Fin 5) : eval (a ∘ phi1Collapse5) (lowerA4 (polyFn P) m) ≠ 0 := by
      have h1 := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1 m (Finset.mem_univ m)
      rwa [eval_rename] at h1
    have hUr_a : eval (collapseUpperProf P phi1Collapse5 a r) Rr ≠ 0 := by
      have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
      rw [eval_clearedCollapseUpper_erase phi1Collapse5 r Rr hRr_deg a (fun m _ ↦ hlow m)] at h1
      exact (mul_ne_zero_iff.mp h1).2
    have hU0_a : eval (collapseUpperProf P phi1Collapse5 a 0) R0 ≠ 0 := by
      have h1 := (mul_ne_zero_iff.mp ha).2
      rw [eval_clearedCollapseUpper_erase phi1Collapse5 0 R0 hR0_deg a (fun m _ ↦ hlow m)] at h1
      exact (mul_ne_zero_iff.mp h1).2
    -- Helper: for any `p, q` with `p (w3Sub 0) = 0`, `q (w3Sub 0) = 0`, agreeing off `{w3Sub 1, w3Sub 2, w3Sub 3}`,
    -- if `R ∈ {A, B}` is nonzero at `p`, `p₁`, `p₂`, then `A(p) B(q) = B(p) A(q)`!
    have hchain {R : MvPolynomial NonTop4 K} (hR : R = topASub P ∨ R = topBSub P)
        (p q : NonTop4 → K) (hp0 : p (w3Sub 0) = 0)
        (hag : ∀ u, u ≠ w3Sub 1 → u ≠ w3Sub 2 → u ≠ w3Sub 3 → q u = p u)
        (hRp : eval p R ≠ 0)
        (hRp1 : eval (update p (w3Sub 1) (q (w3Sub 1))) R ≠ 0)
        (hRp2 : eval (update (update p (w3Sub 1) (q (w3Sub 1))) (w3Sub 2) (q (w3Sub 2))) R ≠ 0) :
        eval p (topASub P) * eval q (topBSub P) = eval p (topBSub P) * eval q (topASub P) := by
      set p1 := update p (w3Sub 1) (q (w3Sub 1))
      set p2 := update p1 (w3Sub 2) (q (w3Sub 2))
      have hp3 : update p2 (w3Sub 3) (q (w3Sub 3)) = q := by
        funext u
        by_cases h3 : u = w3Sub 3; · subst h3; simp [p2]
        rw [update_of_ne h3]
        by_cases h2 : u = w3Sub 2; · subst h2; simp [p2]
        simp only [p2, update_of_ne h2]
        by_cases h1 : u = w3Sub 1; · subst h1; simp [p1]
        simp only [p1, update_of_ne h1]; exact (hag u h1 h2 h3).symm
      have hW_at (m : Fin 4) (hm : m = 1 ∨ m = 2 ∨ m = 3) (g : NonTop4 → K) (hg0 : g (w3Sub 0) = 0) :
          eval g (wronskianSub P (w3Sub m)) = 0 := by
        have hWm : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub m)) = 0 := by
          rcases hm with rfl | rfl | rfl; exact hW1; exact hW2; exact hW3
        have h1 := congrArg (MvPolynomial.eval g) hWm
        rw [map_zero, eval_evalZeroVar] at h1
        conv at h1 => lhs; rw [← hg0, update_eq_self]
        exact h1
      have h1 := cross_update_of_wronskian_eq_zero hMA (w3Sub 1) p
        (hW_at 1 (Or.inl rfl) p hp0) (q (w3Sub 1))
      have hp10 : p1 (w3Sub 0) = 0 := by
        simp only [p1, update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1), hp0]
      have h2 := cross_update_of_wronskian_eq_zero hMA (w3Sub 2) p1
        (hW_at 2 (Or.inr (Or.inl rfl)) p1 hp10) (q (w3Sub 2))
      have hp20 : p2 (w3Sub 0) = 0 := by
        simp only [p2, update_of_ne (by decide : w3Sub 0 ≠ w3Sub 2), hp10]
      have h3 := cross_update_of_wronskian_eq_zero hMA (w3Sub 3) p2
        (hW_at 3 (Or.inr (Or.inr rfl)) p2 hp20) (q (w3Sub 3))
      rw [hp3] at h3
      have htrans {x1 y1 x2 y2 x3 y3 : K} (h12 : x1 * y2 = y1 * x2) (h23 : x2 * y3 = y2 * x3)
          (hne : x2 ≠ 0 ∨ y2 ≠ 0) : x1 * y3 = y1 * x3 := by
        rcases hne with hx2 | hy2
        · refine mul_left_cancel₀ hx2 ?_; linear_combination x3 * h12 + x1 * h23
        · refine mul_left_cancel₀ hy2 ?_; linear_combination y3 * h12 + y1 * h23
      have hne1 : eval p1 (topASub P) ≠ 0 ∨ eval p1 (topBSub P) ≠ 0 := by
        rcases hR with rfl | rfl; exact Or.inl hRp1; exact Or.inr hRp1
      have hne2 : eval p2 (topASub P) ≠ 0 ∨ eval p2 (topBSub P) ≠ 0 := by
        rcases hR with rfl | rfl; exact Or.inl hRp2; exact Or.inr hRp2
      have h12 : eval p (topASub P) * eval p2 (topBSub P) = eval p (topBSub P) * eval p2 (topASub P) :=
        htrans (by linear_combination h1) (by linear_combination h2) hne1
      exact htrans h12 (by linear_combination h3) hne2
    -- Build univariate polynomials in `t` (`wv := t`) for the 4 intermediate nonvanishings + `∏ A_m` + `U_r(t)`:
    -- Each `Z_m(t) = -N_m(t) / D_m(t)` where `D_m = uniSlice wv a (rename phi1Collapse5 (lowerA4 m))`,
    -- `N_m = uniSlice wv a (rename phi1Collapse5 (lowerB4 m))`!
    let Dm (m : Fin 5) : Polynomial K := uniSlice wv a (rename phi1Collapse5 (lowerA4 (polyFn P) m))
    let Nm (m : Fin 5) : Polynomial K := uniSlice wv a (rename phi1Collapse5 (lowerB4 (polyFn P) m))
    have hDm_ev (m : Fin 5) (t : K) : Polynomial.eval t (Dm m) =
        eval (update a wv t ∘ phi1Collapse5) (lowerA4 (polyFn P) m) := by
      rw [uniSlice_eval, eval_rename]
    have hNm_ev (m : Fin 5) (t : K) : Polynomial.eval t (Nm m) =
        eval (update a wv t ∘ phi1Collapse5) (lowerB4 (polyFn P) m) := by
      rw [uniSlice_eval, eval_rename]
    -- Univariate cleared evaluation of `R` at `update (update p s1 Z_{m1}(t)) s2 Z_{m2}(t)`:
    let poly1 (R : MvPolynomial NonTop4 K) (p : NonTop4 → K) (s1 : NonTop4) (m1 : Fin 5) : Polynomial K :=
      Polynomial.C (eval (update p s1 0) R) * Dm m1 - Polynomial.C (eval p (pderiv s1 R)) * Nm m1
    have hpoly1_ev (R : MvPolynomial NonTop4 K) (hR : ∀ u, R.degreeOf u ≤ 1)
        (p : NonTop4 → K) (s1 : NonTop4) (m1 : Fin 5) (t : K)
        (hD : eval (update a wv t ∘ phi1Collapse5) (lowerA4 (polyFn P) m1) ≠ 0) :
        Polynomial.eval t (poly1 R p s1 m1) =
          eval (update a wv t ∘ phi1Collapse5) (lowerA4 (polyFn P) m1) *
            eval (update p s1 (lowerZ P phi1Collapse5 (update a wv t) m1)) R := by
      rw [eval_update_of_degreeOf_le_one (hR s1) p]
      simp only [poly1, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        hDm_ev, hNm_ev, lowerZ]
      field_simp [hD]; ring
    let poly2 (R : MvPolynomial NonTop4 K) (p : NonTop4 → K) (s1 s2 : NonTop4) (m1 m2 : Fin 5) : Polynomial K :=
      Polynomial.C (eval (update (update p s1 0) s2 0) R) * Dm m1 * Dm m2
      - Polynomial.C (eval (update p s2 0) (pderiv s1 R)) * Nm m1 * Dm m2
      - Polynomial.C (eval (update p s1 0) (pderiv s2 R)) * Dm m1 * Nm m2
      + Polynomial.C (eval p (pderiv s2 (pderiv s1 R))) * Nm m1 * Nm m2
    have hpoly2_ev (R : MvPolynomial NonTop4 K) (hR : ∀ u, R.degreeOf u ≤ 1)
        (p : NonTop4 → K) {s1 s2 : NonTop4} (hs : s1 ≠ s2) (m1 m2 : Fin 5) (t : K)
        (hD1 : eval (update a wv t ∘ phi1Collapse5) (lowerA4 (polyFn P) m1) ≠ 0)
        (hD2 : eval (update a wv t ∘ phi1Collapse5) (lowerA4 (polyFn P) m2) ≠ 0) :
        Polynomial.eval t (poly2 R p s1 s2 m1 m2) =
          eval (update a wv t ∘ phi1Collapse5) (lowerA4 (polyFn P) m1) *
            eval (update a wv t ∘ phi1Collapse5) (lowerA4 (polyFn P) m2) *
            eval (update (update p s1 (lowerZ P phi1Collapse5 (update a wv t) m1)) s2
              (lowerZ P phi1Collapse5 (update a wv t) m2)) R := by
      have hpd_deg : (pderiv s1 R).degreeOf s2 ≤ 1 := (degreeOf_pderiv_le' s1 s2 R).trans (hR s2)
      have hev2 := eval_update_of_degreeOf_le_one (hR s2)
        (update p s1 (lowerZ P phi1Collapse5 (update a wv t) m1))
        (lowerZ P phi1Collapse5 (update a wv t) m2)
      have hev2a : eval (update (update p s1 (lowerZ P phi1Collapse5 (update a wv t) m1)) s2 0) R =
          lowerZ P phi1Collapse5 (update a wv t) m1 * eval (update p s2 0) (pderiv s1 R) +
            eval (update (update p s1 0) s2 0) R := by
        rw [update_comm hs, eval_update_of_degreeOf_le_one (hR s1) (update p s2 0), update_comm hs]
      have hev2b : eval (update p s1 (lowerZ P phi1Collapse5 (update a wv t) m1)) (pderiv s2 R) =
          lowerZ P phi1Collapse5 (update a wv t) m1 * eval p (pderiv s2 (pderiv s1 R)) +
            eval (update p s1 0) (pderiv s2 R) := by
        have h1 := eval_update_of_degreeOf_le_one ((degreeOf_pderiv_le' s2 s1 R).trans (hR s1)) p
          (lowerZ P phi1Collapse5 (update a wv t) m1)
        have hpc : pderiv s1 (pderiv s2 R) = pderiv s2 (pderiv s1 R) := by
          ext d
          rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv, add_right_comm]
          simp [Finsupp.add_apply, Finsupp.single_apply, hs, hs.symm]
          ring
        rwa [hpc] at h1
      rw [hev2, hev2a, hev2b]
      simp only [poly2, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_C, hDm_ev, hNm_ev, lowerZ]
      field_simp [hD1, hD2]; ring
    -- Collect the finite bad `t` set (roots of `Dm m`, `uniSlice wv a (clearedCollapseUpper r Rr)`,
    -- and the 4 `poly1`/`poly2` polynomials for `U_r` and `U_0`, plus `a wv`):
    set pR := collapseUpperProf P phi1Collapse5 a r
    set p0 := collapseUpperProf P phi1Collapse5 a 0
    set mr1 : Fin 5 := missCoord (Fin.insertNth r true (w3Sub 1).1)
    set mr2 : Fin 5 := missCoord (Fin.insertNth r true (w3Sub 2).1)
    set Q_all : Polynomial K :=
      (∏ m : Fin 5, Dm m) *
      uniSlice wv a (clearedCollapseUpper P phi1Collapse5 r Rr) *
      poly1 Rr pR (w3Sub 1) mr1 *
      poly2 Rr pR (w3Sub 1) (w3Sub 2) mr1 mr2 *
      poly1 R0 p0 (w3Sub 1) 2 *
      poly2 R0 p0 (w3Sub 1) (w3Sub 2) 2 3
    have hnw_all : ∀ (r' : Fin 5) (m : Fin 4),
        ¬ Cube.weight (Fin.insertNth r' true (w3Sub m).1) < 4 := by decide
    have hmc_r0 : ∀ r' : Fin 5, r' ≠ 0 →
        missCoord (Fin.insertNth r' true (w3Sub 0).1) = 0 := by decide
    have hlt_all : ∀ u : NonTop4,
        u = w3Sub 0 ∨ u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3 ∨
        (∀ r' : Fin 5, Cube.weight (Fin.insertNth r' true u.1) < 4) := by decide
    have hmr1_val : pR (w3Sub 1) = lowerZ P phi1Collapse5 a mr1 := by
      dsimp only [pR]; unfold collapseUpperProf lowerZ
      rw [dif_neg (hnw_all r 1)]
    have hmr2_val : pR (w3Sub 2) = lowerZ P phi1Collapse5 a mr2 := by
      dsimp only [pR]; unfold collapseUpperProf lowerZ
      rw [dif_neg (hnw_all r 2)]
    have hp01_val : p0 (w3Sub 1) = lowerZ P phi1Collapse5 a 2 := by
      dsimp only [p0]; unfold collapseUpperProf lowerZ
      have hmc : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 1).1) = 2 := by decide
      rw [dif_neg (hnw_all 0 1), hmc]
    have hp02_val : p0 (w3Sub 2) = lowerZ P phi1Collapse5 a 3 := by
      dsimp only [p0]; unfold collapseUpperProf lowerZ
      have hmc : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 2).1) = 3 := by decide
      rw [dif_neg (hnw_all 0 2), hmc]
    have hQ_at_a : Polynomial.eval (a wv) Q_all ≠ 0 := by
      have hself : update a wv (a wv) = a := update_eq_self wv a
      simp only [Q_all, Polynomial.eval_mul, Polynomial.eval_prod, hDm_ev, hself,
        uniSlice_eval]
      have hcl_r : eval a (clearedCollapseUpper P phi1Collapse5 r Rr) ≠ 0 := by
        rw [eval_clearedCollapseUpper_erase phi1Collapse5 r Rr hRr_deg a (fun m _ ↦ hlow m)]
        exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hlow m) hUr_a
      have hp1r : Polynomial.eval (a wv) (poly1 Rr pR (w3Sub 1) mr1) ≠ 0 := by
        rw [hpoly1_ev Rr hRr_deg pR (w3Sub 1) mr1 (a wv) (by rw [hself]; exact hlow mr1),
          hself, ← hmr1_val, update_eq_self]
        exact mul_ne_zero (hlow mr1) hUr_a
      have hp2r : Polynomial.eval (a wv) (poly2 Rr pR (w3Sub 1) (w3Sub 2) mr1 mr2) ≠ 0 := by
        rw [hpoly2_ev Rr hRr_deg pR (by decide) mr1 mr2 (a wv)
          (by rw [hself]; exact hlow mr1) (by rw [hself]; exact hlow mr2),
          hself, ← hmr1_val, update_eq_self, ← hmr2_val, update_eq_self]
        exact mul_ne_zero (mul_ne_zero (hlow mr1) (hlow mr2)) hUr_a
      have hp10 : Polynomial.eval (a wv) (poly1 R0 p0 (w3Sub 1) 2) ≠ 0 := by
        rw [hpoly1_ev R0 hR0_deg p0 (w3Sub 1) 2 (a wv) (by rw [hself]; exact hlow 2),
          hself, ← hp01_val, update_eq_self]
        exact mul_ne_zero (hlow 2) hU0_a
      have hp20 : Polynomial.eval (a wv) (poly2 R0 p0 (w3Sub 1) (w3Sub 2) 2 3) ≠ 0 := by
        rw [hpoly2_ev R0 hR0_deg p0 (by decide) 2 3 (a wv)
          (by rw [hself]; exact hlow 2) (by rw [hself]; exact hlow 3),
          hself, ← hp01_val, update_eq_self, ← hp02_val, update_eq_self]
        exact mul_ne_zero (mul_ne_zero (hlow 2) (hlow 3)) hU0_a
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hlow m) hcl_r) hp1r) hp2r) hp10) hp20
    have hQ_ne : Q_all ≠ 0 := fun h0 ↦ hQ_at_a (by rw [h0, Polynomial.eval_zero])
    -- For EVERY `t ∉ {a wv} ∪ Q_all.roots.toFinset`, `uniSlice wv a (clearedUpperW P phi1Collapse5 0 v)` vanishes at `t`!
    set W_uni : Polynomial K := uniSlice wv a (clearedUpperW P phi1Collapse5 0 v)
    have hW_uni_zero_for (t : K) (ht_ne : t ≠ a wv) (hQt : Polynomial.eval t Q_all ≠ 0) :
        Polynomial.eval t W_uni = 0 := by
      simp only [Q_all, Polynomial.eval_mul, Polynomial.eval_prod] at hQt
      have hlow_t (m : Fin 5) : eval (update a wv t ∘ phi1Collapse5) (lowerA4 (polyFn P) m) ≠ 0 := by
        have h1 := Finset.prod_ne_zero_iff.mp
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hQt).1).1).1).1).1 m (Finset.mem_univ m)
        rwa [hDm_ev] at h1
      have hUr_t : eval (collapseUpperProf P phi1Collapse5 (update a wv t) r) Rr ≠ 0 := by
        have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hQt).1).1).1).1).2
        rw [uniSlice_eval, eval_clearedCollapseUpper_erase phi1Collapse5 r Rr hRr_deg _ (fun m _ ↦ hlow_t m)] at h1
        exact (mul_ne_zero_iff.mp h1).2
      have hp1r_t : eval (update pR (w3Sub 1) (collapseUpperProf P phi1Collapse5 (update a wv t) r (w3Sub 1))) Rr ≠ 0 := by
        have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hQt).1).1).1).2
        rw [hpoly1_ev Rr hRr_deg pR (w3Sub 1) mr1 t (hlow_t mr1)] at h1
        have hval : collapseUpperProf P phi1Collapse5 (update a wv t) r (w3Sub 1) =
            lowerZ P phi1Collapse5 (update a wv t) mr1 := by
          unfold collapseUpperProf lowerZ
          rw [dif_neg (hnw_all r 1)]
        rw [hval]; exact (mul_ne_zero_iff.mp h1).2
      have hp2r_t : eval (update (update pR (w3Sub 1) (collapseUpperProf P phi1Collapse5 (update a wv t) r (w3Sub 1)))
          (w3Sub 2) (collapseUpperProf P phi1Collapse5 (update a wv t) r (w3Sub 2))) Rr ≠ 0 := by
        have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hQt).1).1).2
        rw [hpoly2_ev Rr hRr_deg pR (by decide) mr1 mr2 t (hlow_t mr1) (hlow_t mr2)] at h1
        have hv1 : collapseUpperProf P phi1Collapse5 (update a wv t) r (w3Sub 1) =
            lowerZ P phi1Collapse5 (update a wv t) mr1 := by
          unfold collapseUpperProf lowerZ
          rw [dif_neg (hnw_all r 1)]
        have hv2 : collapseUpperProf P phi1Collapse5 (update a wv t) r (w3Sub 2) =
            lowerZ P phi1Collapse5 (update a wv t) mr2 := by
          unfold collapseUpperProf lowerZ
          rw [dif_neg (hnw_all r 2)]
        rw [hv1, hv2]; exact (mul_ne_zero_iff.mp h1).2
      have hp10_t : eval (update p0 (w3Sub 1) (collapseUpperProf P phi1Collapse5 (update a wv t) 0 (w3Sub 1))) R0 ≠ 0 := by
        have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hQt).1).2
        rw [hpoly1_ev R0 hR0_deg p0 (w3Sub 1) 2 t (hlow_t 2)] at h1
        have hv1 : collapseUpperProf P phi1Collapse5 (update a wv t) 0 (w3Sub 1) =
            lowerZ P phi1Collapse5 (update a wv t) 2 := by
          unfold collapseUpperProf lowerZ
          have hnw : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true (w3Sub 1).1) < 4 := by decide
          have hmc : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 1).1) = 2 := by decide
          rw [dif_neg hnw, hmc]
        rw [hv1]; exact (mul_ne_zero_iff.mp h1).2
      have hp20_t : eval (update (update p0 (w3Sub 1) (collapseUpperProf P phi1Collapse5 (update a wv t) 0 (w3Sub 1)))
          (w3Sub 2) (collapseUpperProf P phi1Collapse5 (update a wv t) 0 (w3Sub 2))) R0 ≠ 0 := by
        have h1 := (mul_ne_zero_iff.mp hQt).2
        rw [hpoly2_ev R0 hR0_deg p0 (by decide) 2 3 t (hlow_t 2) (hlow_t 3)] at h1
        have hv1 : collapseUpperProf P phi1Collapse5 (update a wv t) 0 (w3Sub 1) =
            lowerZ P phi1Collapse5 (update a wv t) 2 := by
          unfold collapseUpperProf lowerZ
          have hnw : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true (w3Sub 1).1) < 4 := by decide
          have hmc : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 1).1) = 2 := by decide
          rw [dif_neg hnw, hmc]
        have hv2 : collapseUpperProf P phi1Collapse5 (update a wv t) 0 (w3Sub 2) =
            lowerZ P phi1Collapse5 (update a wv t) 3 := by
          unfold collapseUpperProf lowerZ
          have hnw : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true (w3Sub 2).1) < 4 := by decide
          have hmc : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 2).1) = 3 := by decide
          rw [dif_neg hnw, hmc]
        rw [hv1, hv2]; exact (mul_ne_zero_iff.mp h1).2
      have hcross_at (b : InitialData 4 K) (hAb : ∀ m, eval (b ∘ phi1Collapse5) (lowerA4 (polyFn P) m) ≠ 0) :
          eval (collapseUpperProf P phi1Collapse5 b 0) (topASub P) *
              eval (collapseUpperProf P phi1Collapse5 b r) (topBSub P) =
            eval (collapseUpperProf P phi1Collapse5 b 0) (topBSub P) *
              eval (collapseUpperProf P phi1Collapse5 b r) (topASub P) := by
        have hc := cross_collapseUpperProf h phi1Collapse5 b 0 r hAb
        linear_combination -hc
      have hB0_ev (b : InitialData 4 K) : eval (b ∘ phi1Collapse5) (lowerB4 (polyFn P) 0) = 0 := by
        have := congrArg (MvPolynomial.eval b) hB0; rwa [eval_rename, map_zero] at this
      have hB1_ev (b : InitialData 4 K) : eval (b ∘ phi1Collapse5) (lowerB4 (polyFn P) 1) = 0 := by
        have := congrArg (MvPolynomial.eval b) hB1; rwa [eval_rename, map_zero] at this
      have hpR0 : pR (w3Sub 0) = 0 := by
        dsimp only [pR]; unfold collapseUpperProf
        rw [dif_neg (hnw_all r 0), hmc_r0 r hr0, hB0_ev a, neg_zero, zero_div]
      have hp00 : p0 (w3Sub 0) = 0 := by
        dsimp only [p0]; unfold collapseUpperProf
        have hmc : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 0).1) = 1 := by decide
        rw [dif_neg (hnw_all 0 0), hmc, hB1_ev a, neg_zero, zero_div]
      have hcrR := hchain hRr_mem pR (collapseUpperProf P phi1Collapse5 (update a wv t) r) hpR0
        (fun u hu1 hu2 hu3 ↦ by
          by_cases hu0 : u = w3Sub 0
          · subst hu0; rw [hpR0]; unfold collapseUpperProf
            rw [dif_neg (hnw_all r 0), hmc_r0 r hr0, hB0_ev _, neg_zero, zero_div]
          · have hwu : Cube.weight (Fin.insertNth r true u.1) < 4 := by
              rcases hlt_all u with h0 | h1 | h2 | h3 | hlt
              · exact absurd h0 hu0
              · exact absurd h1 hu1
              · exact absurd h2 hu2
              · exact absurd h3 hu3
              · exact hlt r
            simp only [pR, collapseUpperProf, dif_pos hwu, Function.comp_apply]
            exact update_of_ne (hφ1_upR_ne u hwu) _ _)
        hUr_a hp1r_t hp2r_t
      have hc_a := hcross_at a hlow
      have hc_t := hcross_at (update a wv t) hlow_t
      have htrans {x1 y1 x2 y2 x3 y3 : K} (h12 : x1 * y2 = y1 * x2) (h23 : x2 * y3 = y2 * x3)
          (hne : x2 ≠ 0 ∨ y2 ≠ 0) : x1 * y3 = y1 * x3 := by
        rcases hne with hx2 | hy2
        · refine mul_left_cancel₀ hx2 ?_; linear_combination x3 * h12 + x1 * h23
        · refine mul_left_cancel₀ hy2 ?_; linear_combination y3 * h12 + y1 * h23
      have hne_Ra : eval pR (topASub P) ≠ 0 ∨ eval pR (topBSub P) ≠ 0 := by
        rcases hRr_mem with rfl | rfl; exact Or.inl hUr_a; exact Or.inr hUr_a
      have hne_Rt : eval (collapseUpperProf P phi1Collapse5 (update a wv t) r) (topASub P) ≠ 0 ∨
          eval (collapseUpperProf P phi1Collapse5 (update a wv t) r) (topBSub P) ≠ 0 := by
        rcases hRr_mem with rfl | rfl; exact Or.inl hUr_t; exact Or.inr hUr_t
      have h0_to_0t : eval p0 (topASub P) *
            eval (collapseUpperProf P phi1Collapse5 (update a wv t) 0) (topBSub P) =
          eval p0 (topBSub P) *
            eval (collapseUpperProf P phi1Collapse5 (update a wv t) 0) (topASub P) :=
        htrans (htrans hc_a hcrR hne_Ra) (by linear_combination -hc_t) hne_Rt
      set q0 := update (collapseUpperProf P phi1Collapse5 (update a wv t) 0) v (p0 v)
      have hq0_ag : ∀ u, u ≠ w3Sub 1 → u ≠ w3Sub 2 → u ≠ w3Sub 3 → q0 u = p0 u := by
        intro u hu1 hu2 hu3
        by_cases huv : u = v
        · subst huv; simp [q0]
        · rw [show q0 u = collapseUpperProf P phi1Collapse5 (update a wv t) 0 u from update_of_ne huv _ _]
          by_cases hu0 : u = w3Sub 0
          · subst hu0; rw [hp00]; unfold collapseUpperProf
            have hmc : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 0).1) = 1 := by decide
            rw [dif_neg (hnw_all 0 0), hmc, hB1_ev _, neg_zero, zero_div]
          · have hwu : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 := by
              rcases hlt_all u with h0 | h1 | h2 | h3 | hlt
              · exact absurd h0 hu0
              · exact absurd h1 hu1
              · exact absurd h2 hu2
              · exact absurd h3 hu3
              · exact hlt 0
            simp only [p0, collapseUpperProf, dif_pos hwu, Function.comp_apply]
            exact update_of_ne (fun he ↦ huv ((hφ1_up0_iff u hwu).mp he)) _ _
      have hq0_eq_0t : collapseUpperProf P phi1Collapse5 (update a wv t) 0 = update q0 v t := by
        funext u; by_cases huv : u = v
        · rw [huv, update_self]
          simp only [collapseUpperProf, dif_pos hvw]
          rw [(hφ1_up0_iff v hvw).mpr rfl, update_self]
        · rw [update_of_ne huv]; exact (update_of_ne huv _ _).symm
      have hp10_q : eval (update p0 (w3Sub 1) (q0 (w3Sub 1))) R0 ≠ 0 := by
        have h1 : q0 (w3Sub 1) = collapseUpperProf P phi1Collapse5 (update a wv t) 0 (w3Sub 1) :=
          update_of_ne (Ne.symm hv1) _ _
        rw [h1]; exact hp10_t
      have hp20_q : eval (update (update p0 (w3Sub 1) (q0 (w3Sub 1))) (w3Sub 2) (q0 (w3Sub 2))) R0 ≠ 0 := by
        have h1 : q0 (w3Sub 1) = collapseUpperProf P phi1Collapse5 (update a wv t) 0 (w3Sub 1) :=
          update_of_ne (Ne.symm hv1) _ _
        have h2 : q0 (w3Sub 2) = collapseUpperProf P phi1Collapse5 (update a wv t) 0 (w3Sub 2) :=
          update_of_ne (Ne.symm hv2) _ _
        rw [h1, h2]; exact hp20_t
      have hcr0 := hchain hR0_mem p0 q0 hp00 hq0_ag hU0_a hp10_q hp20_q
      have hne_0a : eval p0 (topASub P) ≠ 0 ∨ eval p0 (topBSub P) ≠ 0 := by
        rcases hR0_mem with rfl | rfl; exact Or.inl hU0_a; exact Or.inr hU0_a
      have hq0_cross : eval q0 (topASub P) * eval (update q0 v t) (topBSub P) =
          eval q0 (topBSub P) * eval (update q0 v t) (topASub P) := by
        rw [← hq0_eq_0t]; exact htrans (by linear_combination -hcr0) h0_to_0t hne_0a
      have hq0_v : q0 v = a wv := by
        simp only [q0, update_self, p0, collapseUpperProf, dif_pos hvw, Function.comp_apply,
          (hφ1_up0_iff v hvw).mpr rfl]
      have hW_q0 : eval q0 (wronskianSub P v) = 0 := by
        have hdiff := eval_wronskianSub_two_point_diff' hMA v q0 (a wv) t
        conv at hdiff => lhs; rw [← hq0_v, update_eq_self]
        have h0 : (a wv - t) * eval q0 (wronskianSub P v) = 0 := by linear_combination -hdiff + hq0_cross
        exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr ht_ne.symm)
      rw [show eval q0 (wronskianSub P v) =
          eval (collapseUpperProf P phi1Collapse5 (update a wv t) 0) (wronskianSub P v) from
        eval_update_wronskianSub_self hMA v _ _] at hW_q0
      dsimp only [W_uni]
      rw [uniSlice_eval, eval_clearedUpperW hMA phi1Collapse5 0 v (update a wv t) (fun m _ ↦ hlow_t m),
        hW_q0, mul_zero]
    -- Since `W_uni` vanishes outside a finite set over `[Infinite K]`, `W_uni = 0` identically!
    have hW_uni_0 : W_uni = 0 := by
      by_contra hW_ne
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ({a wv} ∪ Q_all.roots.toFinset ∪ W_uni.roots.toFinset)
      have ht_ne : t ≠ a wv := fun he ↦ ht (by simp [he])
      have hQt : Polynomial.eval t Q_all ≠ 0 := fun h0 ↦
        ht (by simp [Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ_ne).mpr h0)])
      have hWt : Polynomial.eval t W_uni ≠ 0 := fun h0 ↦
        ht (by simp [Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hW_ne).mpr h0)])
      exact hWt (hW_uni_zero_for t ht_ne hQt)
    have hev_a := congrArg (Polynomial.eval (a wv)) hW_uni_0
    dsimp only [W_uni] at hev_a
    rw [Polynomial.eval_zero, uniSlice_eval, update_eq_self,
      eval_clearedUpperW hMA phi1Collapse5 0 v a (fun m _ ↦ hlow m)] at hev_a
    have hprod_ne : (∏ m ∈ Finset.univ.erase (0 : Fin 5), eval (a ∘ phi1Collapse5) (lowerA4 (polyFn P) m)) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hlow m)
    exact (mul_eq_zero.mp hev_a).resolve_left hprod_ne
  -- Sweep `(y₁, y₂, y₃)` via `L₂, L₃, L₄` on upper `0` to deduce `evalZeroVar (w3Sub 0) (wronskianSub P v) = 0`!
  suffices h0 : rename id (evalZeroVar (w3Sub 0) (wronskianSub P v)) = 0 by
    simpa [MvPolynomial.rename_id] using h0
  set k0 : Fin 3 → Fin 5 := ![2, 3, 4]
  set v0 : Fin 3 → InitialVertex 4 := ![edgeY5 0 2 (by decide), edgeY5 0 3 (by decide), edgeY5 0 4 (by decide)]
  have hNC0 (j : Fin 3) : lowerNC P phi1Collapse5 (k0 j) (v0 j) 0 1 ≠ 0 := by
    have hiff : ∀ (j : Fin 3) (u : NonTop4), phi1Collapse5 (lowerInitSub (k0 j) u) = v0 j ↔ u = w3Sub 0 := by
      decide
    rw [lowerNC_eq hMA phi1Collapse5 (k0 j) (v0 j) (w3Sub 0) (hiff j) 0 1]
    refine mul_ne_zero (by rw [sub_zero, ne_eq, C_eq_zero]; exact one_ne_zero) ?_
    fin_cases j
    · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 2 (by decide)) (collEmb_phi1P_injective 2 (by decide)) (pairAlive_y0 h)
    · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 3 (by decide)) (collEmb_phi1P_injective 3 (by decide)) (pairAlive_y0 h)
    · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 4 (by decide)) (collEmb_phi1P_injective 4 (by decide)) (pairAlive_y0 h)
  have hM0 : Gv * (∏ j : Fin 3, rename phi1Collapse5 (lowerA4 (polyFn P) (k0 j))) *
      (∏ j : Fin 3, lowerNC P phi1Collapse5 (k0 j) (v0 j) ((fun _ ↦ 0 : Fin 3 → K) j) ((fun _ ↦ 1 : Fin 3 → K) j)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hGv_ne (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA_all (k0 j)))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hNC0 j)
  refine rename_eq_zero_of_sweepN_collapse hMA phi1Collapse5 0 k0 (by decide) (by decide) v0
    (by decide) (by decide) id (by decide) (fun _ _ ↦ rfl) Gv (fun _ ↦ 0) (fun _ ↦ 1) hM0 _ ?_ ?_
  · intro m hm hmk g c
    have hm1 : m = 1 := by
      fin_cases m
      · exact absurd rfl hm
      · rfl
      · exact absurd rfl (hmk 0)
      · exact absurd rfl (hmk 1)
      · exact absurd rfl (hmk 2)
    subst hm1; have hus : upSlot 0 1 = w3Sub 0 := by decide
    rw [hus]; exact eval_update_evalZeroVar _ _ g c
  · intro a ha _
    have hZ1 : collapseUpperProf P phi1Collapse5 a 0 (w3Sub 0) = 0 := by
      unfold collapseUpperProf
      have hnw : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true (w3Sub 0).1) < 4 := by decide
      have hmc : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 0).1) = 1 := by decide
      have hB1_ev : eval (a ∘ phi1Collapse5) (lowerB4 (polyFn P) 1) = 0 := by
        have := congrArg (MvPolynomial.eval a) hB1; rwa [eval_rename, map_zero] at this
      rw [dif_neg hnw, hmc, hB1_ev, neg_zero, zero_div]
    rw [eval_evalZeroVar]
    conv_lhs => rw [← hZ1, update_eq_self]
    exact hW_on_Gv a ha

set_option maxHeartbeats 400000 in
/-- **Proposition A5 on `φ₁` (`phi1_branchI_or_branchII_const`):**
For every normalized `AllDegCandidate P` (`rename s1Collapse4 (topASub P) ≠ 0`,
`rename s1Collapse4 (topBSub P) = 0`), placement `φ₁` (`phi1Collapse5`) forces:
- **Branch `(I)` (`Λ₂₃(0)`):** `rename pairCollapse23 (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) R)) = 0`
  for both `R = topASub P` and `R = topBSub P`; OR
- **Branch `(II')`:** `W_{y₁}|_{y₀=0} = W_{y₂}|_{y₀=0} = W_{y₃}|_{y₀=0} = 0` AND constant solve
  `c' ∈ K ∪ {∞}` on `{y₀ = 0}`! -/
theorem phi1_branchI_or_branchII_const [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hAs1 : rename s1Collapse4 (topASub P) ≠ 0)
    (hBs1 : rename s1Collapse4 (topBSub P) = 0) :
    (rename pairCollapse23 (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub P))) = 0 ∧
      rename pairCollapse23 (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topBSub P))) = 0) ∨
    ((evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 1)) = 0 ∧
      evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 2)) = 0 ∧
      evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 3)) = 0) ∧
      ((evalZeroVar (w3Sub 0) (topASub P) ≠ 0 ∧
        ∃ c' : K, evalZeroVar (w3Sub 0) (topBSub P) = -(C c' * evalZeroVar (w3Sub 0) (topASub P))) ∨
       (evalZeroVar (w3Sub 0) (topASub P) = 0 ∧ evalZeroVar (w3Sub 0) (topBSub P) ≠ 0))) := by
  have hMA := h.multiAffine
  have hAP : rename pairCollapse23 (topASub P) ≠ 0 :=
    pair_topASub_ne_zero_of_pairAlive hMA (by decide) (pairAlive_y0 h)
  have hA_all (m : Fin 5) : rename phi1Collapse5 (lowerA4 (polyFn P) m) ≠ 0 := by
    rw [rename_lowerA4_eq hMA]
    fin_cases m
    · exact lower_rename_ne_zero_of_fac (phi1_lower_facS 0 (by decide)) (collEmb_phi1S_injective 0 (by decide)) hAs1
    · exact lower_rename_ne_zero_of_fac (phi1_lower_facS 1 (by decide)) (collEmb_phi1S_injective 1 (by decide)) hAs1
    · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 2 (by decide)) (collEmb_phi1P_injective 2 (by decide)) hAP
    · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 3 (by decide)) (collEmb_phi1P_injective 3 (by decide)) hAP
    · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 4 (by decide)) (collEmb_phi1P_injective 4 (by decide)) hAP
  have hB0 : rename phi1Collapse5 (lowerB4 (polyFn P) 0) = 0 := by
    rw [lowerB4_eq_rename_topBSub hMA, rename_rename]
    exact eval_rename_eq_zero_of_fac (phi1_lower_facS 0 (by decide)) hBs1
  have hB1 : rename phi1Collapse5 (lowerB4 (polyFn P) 1) = 0 := by
    rw [lowerB4_eq_rename_topBSub hMA, rename_rename]
    exact eval_rename_eq_zero_of_fac (phi1_lower_facS 1 (by decide)) hBs1
  by_cases hW1 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 1)) = 0
  · by_cases hW2 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 2)) = 0
    · by_cases hW3 : evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 3)) = 0
      · by_cases hLam :
            rename pairCollapse23 (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub P))) = 0 ∧
            rename pairCollapse23 (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topBSub P))) = 0
        · exact Or.inl hLam
        · exact Or.inr ⟨⟨hW1, hW2, hW3⟩, const_solve_of_all_wronskian_zero_on_y0 h
            (phi1_wronskian_zero_of_all_w3_zero h hA_all hB0 hB1 hW1 hW2 hW3 hLam)⟩
      · -- `W_{y₃}|_{y₀=0} ≠ 0`: `clearedUpperW P phi1Collapse5 0 (upSlot 0 4) ≠ 0`, so `lambda_zero_of_two_zero_lowers` gives Branch `(I)`!
        left
        have hWup0 : clearedUpperW P phi1Collapse5 0 (upSlot 0 4) ≠ 0 := by
          refine clearedUpperW0_ne_zero_of_zeroSlot h phi1Collapse5 1 4 (by decide) (by decide) (by decide)
            ![2, 3] (by decide) (by decide) (by intro m hm hmk; fin_cases m <;> simp_all)
            ![edgeY5 0 2 (by decide), edgeY5 0 3 (by decide)] (by decide) (by decide) (by decide)
            ![w3Sub 0, w3Sub 0] (by decide) (fun m _ ↦ hA_all m) hB1
            (fun j ↦ by
              fin_cases j
              · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 2 (by decide)) (collEmb_phi1P_injective 2 (by decide)) (pairAlive_y0 h)
              · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 3 (by decide)) (collEmb_phi1P_injective 3 (by decide)) (pairAlive_y0 h))
            (by simpa [show upSlot 0 1 = w3Sub 0 by decide, show upSlot 0 4 = w3Sub 3 by decide] using hW3)
        have hL := lambda_zero_of_two_zero_lowers h phi1Collapse5 0 1 4 (by decide) (by decide) (by decide) (by decide)
          (edgeY5 0 4 (by decide)) (by decide) (by decide) (by intro m hm4 hm0 hm1; fin_cases m <;> simp_all <;> decide)
          (w3Sub 0) (by decide) ![2, 3] (by decide) (by decide) (by intro m hm hmk; fin_cases m <;> simp_all)
          ![edgeY5 4 2 (by decide), edgeY5 4 3 (by decide)] (by decide) (by decide) pairCollapse23
          (by decide) (by decide) ![w3Sub 3, w3Sub 3] (by decide) hA_all hB0 hB1
          (lower_rename_ne_zero_of_fac (phi1_lower_facP 4 (by decide)) (collEmb_phi1P_injective 4 (by decide)) (pairAlive_y0 h))
          (fun j ↦ by
            fin_cases j
            · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 2 (by decide)) (collEmb_phi1P_injective 2 (by decide)) (pairAlive_y3 h)
            · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 3 (by decide)) (collEmb_phi1P_injective 3 (by decide)) (pairAlive_y3 h))
          hWup0
        simpa only [show upSlot 4 0 = w3Sub 0 by decide, show upSlot 4 1 = w3Sub 1 by decide] using hL
    · -- `W_{y₂}|_{y₀=0} ≠ 0`: Branch `(I)` via `rU = 3`!
      left
      have hWup0 : clearedUpperW P phi1Collapse5 0 (upSlot 0 3) ≠ 0 := by
        refine clearedUpperW0_ne_zero_of_zeroSlot h phi1Collapse5 1 3 (by decide) (by decide) (by decide)
          ![2, 4] (by decide) (by decide) (by intro m hm hmk; fin_cases m <;> simp_all)
          ![edgeY5 0 2 (by decide), edgeY5 0 4 (by decide)] (by decide) (by decide) (by decide)
          ![w3Sub 0, w3Sub 0] (by decide) (fun m _ ↦ hA_all m) hB1
          (fun j ↦ by
            fin_cases j
            · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 2 (by decide)) (collEmb_phi1P_injective 2 (by decide)) (pairAlive_y0 h)
            · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 4 (by decide)) (collEmb_phi1P_injective 4 (by decide)) (pairAlive_y0 h))
          (by simpa [show upSlot 0 1 = w3Sub 0 by decide, show upSlot 0 3 = w3Sub 2 by decide] using hW2)
      have hL := lambda_zero_of_two_zero_lowers h phi1Collapse5 0 1 3 (by decide) (by decide) (by decide) (by decide)
        (edgeY5 0 3 (by decide)) (by decide) (by decide) (by intro m hm3 hm0 hm1; fin_cases m <;> simp_all <;> decide)
        (w3Sub 0) (by decide) ![2, 4] (by decide) (by decide) (by intro m hm hmk; fin_cases m <;> simp_all)
        ![edgeY5 3 2 (by decide), edgeY5 3 4 (by decide)] (by decide) (by decide) pairCollapse23
        (by decide) (by decide) ![w3Sub 2, w3Sub 3] (by decide) hA_all hB0 hB1
        (lower_rename_ne_zero_of_fac (phi1_lower_facP 3 (by decide)) (collEmb_phi1P_injective 3 (by decide)) (pairAlive_y0 h))
        (fun j ↦ by
          fin_cases j
          · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 2 (by decide)) (collEmb_phi1P_injective 2 (by decide)) (pairAlive_y2 h)
          · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 4 (by decide)) (collEmb_phi1P_injective 4 (by decide)) (pairAlive_y3 h))
        hWup0
      simpa only [show upSlot 3 0 = w3Sub 0 by decide, show upSlot 3 1 = w3Sub 1 by decide] using hL
  · -- `W_{y₁}|_{y₀=0} ≠ 0`: Branch `(I)` via `rU = 2`!
    left
    have hWup0 : clearedUpperW P phi1Collapse5 0 (upSlot 0 2) ≠ 0 := by
      refine clearedUpperW0_ne_zero_of_zeroSlot h phi1Collapse5 1 2 (by decide) (by decide) (by decide)
        ![3, 4] (by decide) (by decide) (by intro m hm hmk; fin_cases m <;> simp_all)
        ![edgeY5 0 3 (by decide), edgeY5 0 4 (by decide)] (by decide) (by decide) (by decide)
        ![w3Sub 0, w3Sub 0] (by decide) (fun m _ ↦ hA_all m) hB1
        (fun j ↦ by
          fin_cases j
          · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 3 (by decide)) (collEmb_phi1P_injective 3 (by decide)) (pairAlive_y0 h)
          · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 4 (by decide)) (collEmb_phi1P_injective 4 (by decide)) (pairAlive_y0 h))
        (by simpa [show upSlot 0 1 = w3Sub 0 by decide, show upSlot 0 2 = w3Sub 1 by decide] using hW1)
    have hL := lambda_zero_of_two_zero_lowers h phi1Collapse5 0 1 2 (by decide) (by decide) (by decide) (by decide)
      (edgeY5 0 2 (by decide)) (by decide) (by decide) (by intro m hm2 hm0 hm1; fin_cases m <;> simp_all <;> decide)
      (w3Sub 0) (by decide) ![3, 4] (by decide) (by decide) (by intro m hm hmk; fin_cases m <;> simp_all)
      ![edgeY5 2 3 (by decide), edgeY5 2 4 (by decide)] (by decide) (by decide) pairCollapse23
      (by decide) (by decide) ![w3Sub 2, w3Sub 2] (by decide) hA_all hB0 hB1
      (lower_rename_ne_zero_of_fac (phi1_lower_facP 2 (by decide)) (collEmb_phi1P_injective 2 (by decide)) (pairAlive_y0 h))
      (fun j ↦ by
        fin_cases j
        · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 3 (by decide)) (collEmb_phi1P_injective 3 (by decide)) (pairAlive_y2 h)
        · exact lower_rename_ne_zero_of_fac (phi1_lower_facP 4 (by decide)) (collEmb_phi1P_injective 4 (by decide)) (pairAlive_y2 h))
      hWup0
    simpa only [show upSlot 2 0 = w3Sub 0 by decide, show upSlot 2 1 = w3Sub 1 by decide] using hL

/-! ## 4. Complete elimination of Branch `(I-trans)` via `φ₂`, `φ₃`, `φ₄` and `not_four_s1_blocks_topB_zero` -/

set_option maxHeartbeats 1200000 in
/-- **Branch `(I-trans)` Kill (`branchI_implies_dead_slot`):**
In Branch `(I)` (`P|_{S₁} = h · x` and `Λ₂₃(0)`), at least one of the five codimension-1
Wronskians `W_{y₀}|_{y₁=0}`, `W_{y₂}|_{y₁=0}`, `W_{y₀}|_{y₂=0}`, `W_{y₃}|_{y₂=0}`, `W_{y₀}|_{y₃=0}`
must vanish identically! Otherwise `φ₂`, `φ₃`, `φ₄` transfer `B = 0` to `S₁^{(1)}`, `S₁^{(2)}`,
`S₁^{(3)}`, contradicting `not_four_s1_blocks_topB_zero`. -/
theorem branchI_implies_dead_slot [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hAs1 : rename s1Collapse4 (topASub P) ≠ 0)
    (hBs1 : rename s1Collapse4 (topBSub P) = 0)
    (hLam23A : rename pairCollapse23 (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub P))) = 0)
    (hLam23B : rename pairCollapse23 (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topBSub P))) = 0) :
    evalZeroVar (w3Sub 1) (wronskianSub P (w3Sub 0)) = 0 ∨
    evalZeroVar (w3Sub 1) (wronskianSub P (w3Sub 2)) = 0 ∨
    evalZeroVar (w3Sub 2) (wronskianSub P (w3Sub 0)) = 0 ∨
    evalZeroVar (w3Sub 2) (wronskianSub P (w3Sub 3)) = 0 ∨
    evalZeroVar (w3Sub 3) (wronskianSub P (w3Sub 0)) = 0 := by
  by_contra hnone
  push Not at hnone
  obtain ⟨hW0_y1, hW2_y1, hW0_y2, hW3_y2, hW0_y3⟩ := hnone
  have hMA := h.multiAffine
  have hAP : rename pairCollapse23 (topASub P) ≠ 0 :=
    pair_topASub_ne_zero_of_pairAlive hMA (by decide) (pairAlive_y0 h)
  have hA13 : rename h13Collapse (topASub P) ≠ 0 := h13_topASub_ne_zero h
  have hA12 : rename h12Collapse (topASub P) ≠ 0 := h12_topASub_ne_zero h
  -- Step 1: Placement `φ₂` (`phi2Collapse5`) -> `rename s1c1 (topBSub P) = 0` and `Λ₁₃(0)`.
  have hphi2_A_succ (m : Fin 5) (hm : m ≠ 0) : rename phi2Collapse5 (lowerA4 (polyFn P) m) ≠ 0 := by
    rw [rename_lowerA4_eq hMA]
    fin_cases m
    · exact absurd rfl hm
    · exact lower_rename_ne_zero_of_fac phi2_lower_facP1 collEmb_phi2P1_injective hAP
    · exact lower_rename_ne_zero_of_fac (by decide : ∀ u, phi2Collapse5 (lowerInitSub 2 u) =
        collEmb phi2Collapse5 s1Collapse4 2 (s1Collapse4 u)) (by decide) hAs1
    · exact lower_rename_ne_zero_of_fac (phi2_lower_fac13 3 (by decide)) (collEmb_phi2_13_injective 3 (by decide)) hA13
    · exact lower_rename_ne_zero_of_fac (phi2_lower_fac13 4 (by decide)) (collEmb_phi2_13_injective 4 (by decide)) hA13
  have hphi2_B2 : rename phi2Collapse5 (lowerB4 (polyFn P) 2) = 0 := by
    rw [lowerB4_eq_rename_topBSub hMA, rename_rename]
    exact eval_rename_eq_zero_of_fac (by decide : ∀ u, phi2Collapse5 (lowerInitSub 2 u) =
      collEmb phi2Collapse5 s1Collapse4 2 (s1Collapse4 u)) hBs1
  have hphi2_W0_y0 : clearedUpperW P phi2Collapse5 0 (upSlot 0 1) ≠ 0 :=
    clearedUpperW0_ne_zero_of_zeroSlot h phi2Collapse5 2 1 (by decide) (by decide) (by decide)
      ![3, 4] (by decide) (by decide) (by intro m hm hmk; fin_cases m <;> simp_all)
      ![edgeY5 0 3 (by decide), edgeY5 0 4 (by decide)] (by decide) (by decide) (by decide)
      ![w3Sub 0, w3Sub 0] (by decide) hphi2_A_succ hphi2_B2
      (fun j ↦ by
        fin_cases j
        · exact lower_rename_ne_zero_of_fac (phi2_lower_fac13 3 (by decide)) (collEmb_phi2_13_injective 3 (by decide)) (h13Alive_y0 h)
        · exact lower_rename_ne_zero_of_fac (phi2_lower_fac13 4 (by decide)) (collEmb_phi2_13_injective 4 (by decide)) (h13Alive_y0 h))
      (by simpa [show upSlot 0 2 = w3Sub 1 by decide, show upSlot 0 1 = w3Sub 0 by decide] using hW0_y1)
  have hphi2_W0_y2 : clearedUpperW P phi2Collapse5 0 (upSlot 0 3) ≠ 0 :=
    clearedUpperW0_ne_zero_of_zeroSlot h phi2Collapse5 2 3 (by decide) (by decide) (by decide)
      ![1, 4] (by decide) (by decide) (by intro m hm hmk; fin_cases m <;> simp_all)
      ![edgeY5 0 1 (by decide), edgeY5 0 4 (by decide)] (by decide) (by decide) (by decide)
      ![w3Sub 0, w3Sub 0] (by decide) hphi2_A_succ hphi2_B2
      (fun j ↦ by
        fin_cases j
        · exact lower_rename_ne_zero_of_fac phi2_lower_facP1 collEmb_phi2P1_injective (pairAlive_y0 h)
        · exact lower_rename_ne_zero_of_fac (phi2_lower_fac13 4 (by decide)) (collEmb_phi2_13_injective 4 (by decide)) (h13Alive_y0 h))
      (by simpa [show upSlot 0 2 = w3Sub 1 by decide, show upSlot 0 3 = w3Sub 2 by decide] using hW2_y1)
  obtain ⟨hAs1c1, hBs1c1⟩ := transfer_s1c_topB_zero h phi2Collapse5 2 (by decide) (by decide)
    s1c1 pairCollapse23 (by decide) (by decide) (by decide) (by decide)
    (by intro m hm0 hm1; fin_cases m <;> simp_all <;> decide) (by decide)
    ![3, 4] (by decide) (by decide) (by decide) (by intro m hm hmk; fin_cases m <;> simp_all)
    ![edgeY5 1 3 (by decide), edgeY5 1 4 (by decide)] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ![w3Sub 1, w3Sub 1] (by decide)
    hphi2_A_succ hphi2_B2
    (lower_rename_ne_zero_of_fac phi2_lower_facP1 collEmb_phi2P1_injective (pairAlive_y0 h))
    (fun j ↦ by
      fin_cases j
      · exact lower_rename_ne_zero_of_fac (phi2_lower_fac13 3 (by decide)) (collEmb_phi2_13_injective 3 (by decide)) (h13Alive_y1 h)
      · exact lower_rename_ne_zero_of_fac (phi2_lower_fac13 4 (by decide)) (collEmb_phi2_13_injective 4 (by decide)) (h13Alive_y1 h))
    hphi2_W0_y0 (by simpa [PairAlive, show upSlot 1 2 = w3Sub 1 by decide] using pairAlive_y1 h)
    (by simpa [show upSlot 1 2 = w3Sub 1 by decide] using hLam23A)
    (by simpa [show upSlot 1 2 = w3Sub 1 by decide] using hLam23B)
  have hphi2_A_all (m : Fin 5) : rename phi2Collapse5 (lowerA4 (polyFn P) m) ≠ 0 := by
    by_cases hm : m = 0
    · subst hm; rw [rename_lowerA4_eq hMA]
      exact lower_rename_ne_zero_of_fac (by decide : ∀ u, phi2Collapse5 (lowerInitSub 0 u) =
        collEmb phi2Collapse5 s1c1 0 (s1c1 u)) (by decide) hAs1c1
    · exact hphi2_A_succ m hm
  have hphi2_B0 : rename phi2Collapse5 (lowerB4 (polyFn P) 0) = 0 := by
    rw [lowerB4_eq_rename_topBSub hMA, rename_rename]
    exact eval_rename_eq_zero_of_fac (by decide : ∀ u, phi2Collapse5 (lowerInitSub 0 u) =
      collEmb phi2Collapse5 s1c1 0 (s1c1 u)) hBs1c1
  obtain ⟨hLam13A, hLam13B⟩ := lambda_zero_of_two_zero_lowers h phi2Collapse5 0 2 3
    (by decide) (by decide) (by decide) (by decide)
    (edgeY5 0 3 (by decide)) (by decide) (by decide) (by intro m hm3 hm0 hm2; fin_cases m <;> simp_all <;> decide)
    (w3Sub 0) (by decide) ![1, 4] (by decide) (by decide) (by intro m hm hmk; fin_cases m <;> simp_all)
    ![edgeY5 3 1 (by decide), edgeY5 3 4 (by decide)] (by decide) (by decide) h13Collapse
    (by decide) (by decide) ![w3Sub 2, w3Sub 3] (by decide) hphi2_A_all hphi2_B0 hphi2_B2
    (lower_rename_ne_zero_of_fac (phi2_lower_fac13 3 (by decide)) (collEmb_phi2_13_injective 3 (by decide)) (h13Alive_y0 h))
    (fun j ↦ by
      fin_cases j
      · exact lower_rename_ne_zero_of_fac phi2_lower_facP1 collEmb_phi2P1_injective (pairAlive_y2 h)
      · exact lower_rename_ne_zero_of_fac (phi2_lower_fac13 4 (by decide)) (collEmb_phi2_13_injective 4 (by decide)) (h13Alive_y3 h))
    hphi2_W0_y2
  have hLam13A' : rename h13Collapse (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 2) (topASub P))) = 0 := by
    simpa [show upSlot 3 0 = w3Sub 0 by decide, show upSlot 3 2 = w3Sub 2 by decide] using hLam13A
  have hLam13B' : rename h13Collapse (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 2) (topBSub P))) = 0 := by
    simpa [show upSlot 3 0 = w3Sub 0 by decide, show upSlot 3 2 = w3Sub 2 by decide] using hLam13B
  -- Step 2: Placement `φ₃` (`phi3Collapse5`) -> `rename s1c2 (topBSub P) = 0` and `Λ₁₂(0)`.
  have hphi3_A_succ (m : Fin 5) (hm : m ≠ 0) : rename phi3Collapse5 (lowerA4 (polyFn P) m) ≠ 0 := by
    rw [rename_lowerA4_eq hMA]
    fin_cases m
    · exact absurd rfl hm
    · exact lower_rename_ne_zero_of_fac (phi3_lower_fac13 1 (Or.inl rfl)) (collEmb_phi3_13_injective 1 (Or.inl rfl)) hA13
    · exact lower_rename_ne_zero_of_fac (phi3_lower_fac13 2 (Or.inr rfl)) (collEmb_phi3_13_injective 2 (Or.inr rfl)) hA13
    · exact lower_rename_ne_zero_of_fac phi3_lower_facS3 collEmb_phi3_S3_injective hAs1
    · exact lower_rename_ne_zero_of_fac phi3_lower_fac12 collEmb_phi3_12_injective hA12
  have hphi3_B3 : rename phi3Collapse5 (lowerB4 (polyFn P) 3) = 0 := by
    rw [lowerB4_eq_rename_topBSub hMA, rename_rename]
    exact eval_rename_eq_zero_of_fac phi3_lower_facS3 hBs1
  have hphi3_W0_y0 : clearedUpperW P phi3Collapse5 0 (upSlot 0 1) ≠ 0 :=
    clearedUpperW0_ne_zero_of_zeroSlot h phi3Collapse5 3 1 (by decide) (by decide) (by decide)
      ![2, 4] (by decide) (by decide) (by intro m hm hmk; fin_cases m <;> simp_all)
      ![edgeY5 0 2 (by decide), edgeY5 0 4 (by decide)] (by decide) (by decide) (by decide)
      ![w3Sub 0, w3Sub 0] (by decide) hphi3_A_succ hphi3_B3
      (fun j ↦ by
        fin_cases j
        · exact lower_rename_ne_zero_of_fac (phi3_lower_fac13 2 (Or.inr rfl)) (collEmb_phi3_13_injective 2 (Or.inr rfl)) (h13Alive_y0 h)
        · exact lower_rename_ne_zero_of_fac phi3_lower_fac12 collEmb_phi3_12_injective (h12Alive_y0 h))
      (by simpa [show upSlot 0 3 = w3Sub 2 by decide, show upSlot 0 1 = w3Sub 0 by decide] using hW0_y2)
  have hphi3_W0_y3 : clearedUpperW P phi3Collapse5 0 (upSlot 0 4) ≠ 0 :=
    clearedUpperW0_ne_zero_of_zeroSlot h phi3Collapse5 3 4 (by decide) (by decide) (by decide)
      ![1, 2] (by decide) (by decide) (by intro m hm hmk; fin_cases m <;> simp_all)
      ![edgeY5 0 1 (by decide), edgeY5 0 2 (by decide)] (by decide) (by decide) (by decide)
      ![w3Sub 0, w3Sub 0] (by decide) hphi3_A_succ hphi3_B3
      (fun j ↦ by
        fin_cases j
        · exact lower_rename_ne_zero_of_fac (phi3_lower_fac13 1 (Or.inl rfl)) (collEmb_phi3_13_injective 1 (Or.inl rfl)) (h13Alive_y0 h)
        · exact lower_rename_ne_zero_of_fac (phi3_lower_fac13 2 (Or.inr rfl)) (collEmb_phi3_13_injective 2 (Or.inr rfl)) (h13Alive_y0 h))
      (by simpa [show upSlot 0 3 = w3Sub 2 by decide, show upSlot 0 4 = w3Sub 3 by decide] using hW3_y2)
  obtain ⟨hAs1c2, hBs1c2⟩ := transfer_s1c_topB_zero h phi3Collapse5 3 (by decide) (by decide)
    s1c2 h13Collapse (by decide) (by decide) (by decide) (by decide)
    (by intro m hm0 hm1; fin_cases m <;> simp_all <;> decide) (by decide)
    ![2, 4] (by decide) (by decide) (by decide) (by intro m hm hmk; fin_cases m <;> simp_all)
    ![edgeY5 1 2 (by decide), edgeY5 1 4 (by decide)] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ![w3Sub 1, w3Sub 1] (by decide)
    hphi3_A_succ hphi3_B3
    (lower_rename_ne_zero_of_fac (phi3_lower_fac13 1 (Or.inl rfl)) (collEmb_phi3_13_injective 1 (Or.inl rfl)) (h13Alive_y0 h))
    (fun j ↦ by
      fin_cases j
      · exact lower_rename_ne_zero_of_fac (phi3_lower_fac13 2 (Or.inr rfl)) (collEmb_phi3_13_injective 2 (Or.inr rfl)) (h13Alive_y1 h)
      · exact lower_rename_ne_zero_of_fac phi3_lower_fac12 collEmb_phi3_12_injective (h12Alive_y1 h))
    hphi3_W0_y0 (by simpa [show upSlot 1 3 = w3Sub 2 by decide] using h13Alive_y2 h)
    (by simpa [show upSlot 1 3 = w3Sub 2 by decide] using hLam13A')
    (by simpa [show upSlot 1 3 = w3Sub 2 by decide] using hLam13B')
  have hphi3_A_all (m : Fin 5) : rename phi3Collapse5 (lowerA4 (polyFn P) m) ≠ 0 := by
    by_cases hm : m = 0
    · subst hm; rw [rename_lowerA4_eq hMA]
      exact lower_rename_ne_zero_of_fac (by decide : ∀ u, phi3Collapse5 (lowerInitSub 0 u) =
        collEmb phi3Collapse5 s1c2 0 (s1c2 u)) (by decide) hAs1c2
    · exact hphi3_A_succ m hm
  have hphi3_B0 : rename phi3Collapse5 (lowerB4 (polyFn P) 0) = 0 := by
    rw [lowerB4_eq_rename_topBSub hMA, rename_rename]
    exact eval_rename_eq_zero_of_fac (by decide : ∀ u, phi3Collapse5 (lowerInitSub 0 u) =
      collEmb phi3Collapse5 s1c2 0 (s1c2 u)) hBs1c2
  obtain ⟨hLam12A, hLam12B⟩ := lambda_zero_of_two_zero_lowers h phi3Collapse5 0 3 4
    (by decide) (by decide) (by decide) (by decide)
    (edgeY5 0 4 (by decide)) (by decide) (by decide) (by intro m hm4 hm0 hm3; fin_cases m <;> simp_all <;> decide)
    (w3Sub 0) (by decide) ![1, 2] (by decide) (by decide) (by intro m hm hmk; fin_cases m <;> simp_all)
    ![edgeY5 4 1 (by decide), edgeY5 4 2 (by decide)] (by decide) (by decide) h12Collapse
    (by decide) (by decide) ![w3Sub 3, w3Sub 3] (by decide) hphi3_A_all hphi3_B0 hphi3_B3
    (lower_rename_ne_zero_of_fac phi3_lower_fac12 collEmb_phi3_12_injective (h12Alive_y0 h))
    (fun j ↦ by
      fin_cases j
      · exact lower_rename_ne_zero_of_fac (phi3_lower_fac13 1 (Or.inl rfl)) (collEmb_phi3_13_injective 1 (Or.inl rfl)) (h13Alive_y3 h)
      · exact lower_rename_ne_zero_of_fac (phi3_lower_fac13 2 (Or.inr rfl)) (collEmb_phi3_13_injective 2 (Or.inr rfl)) (h13Alive_y3 h))
    hphi3_W0_y3
  have hLam12A' : rename h12Collapse (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 3) (topASub P))) = 0 := by
    simpa [show upSlot 4 0 = w3Sub 0 by decide, show upSlot 4 3 = w3Sub 3 by decide] using hLam12A
  have hLam12B' : rename h12Collapse (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 3) (topBSub P))) = 0 := by
    simpa [show upSlot 4 0 = w3Sub 0 by decide, show upSlot 4 3 = w3Sub 3 by decide] using hLam12B
  -- Step 3: Placement `φ₄` (`zc4Collapse5`) -> `rename s1c3 (topBSub P) = 0`.
  have hzc4_A_succ (m : Fin 5) (hm : m ≠ 0) : rename zc4Collapse5 (lowerA4 (polyFn P) m) ≠ 0 := by
    rw [rename_lowerA4_eq hMA]
    fin_cases m
    · exact absurd rfl hm
    · exact lower_rename_ne_zero_of_fac (zc4_fac 1 (Or.inl rfl)) (zc4_inj 1 (Or.inl rfl)) hA12
    · exact lower_rename_ne_zero_of_fac (zc4_fac 2 (Or.inr (Or.inl rfl))) (zc4_inj 2 (Or.inr (Or.inl rfl))) hA12
    · exact lower_rename_ne_zero_of_fac (zc4_fac 3 (Or.inr (Or.inr rfl))) (zc4_inj 3 (Or.inr (Or.inr rfl))) hA12
    · exact lower_rename_ne_zero_of_fac zc4_fac4 (by decide) hAs1
  have hzc4_B4 : rename zc4Collapse5 (lowerB4 (polyFn P) 4) = 0 := by
    rw [lowerB4_eq_rename_topBSub hMA, rename_rename]
    exact eval_rename_eq_zero_of_fac zc4_fac4 hBs1
  have hzc4_W0_y0 : clearedUpperW P zc4Collapse5 0 (upSlot 0 1) ≠ 0 :=
    clearedUpperW0_ne_zero_of_zeroSlot h zc4Collapse5 4 1 (by decide) (by decide) (by decide)
      ![2, 3] (by decide) (by decide) (by intro m hm hmk; fin_cases m <;> simp_all)
      ![edgeY5 0 2 (by decide), edgeY5 0 3 (by decide)] (by decide) (by decide) (by decide)
      ![w3Sub 0, w3Sub 0] (by decide) hzc4_A_succ hzc4_B4
      (fun j ↦ by
        fin_cases j
        · exact lower_rename_ne_zero_of_fac (zc4_fac 2 (Or.inr (Or.inl rfl))) (zc4_inj 2 (Or.inr (Or.inl rfl))) (h12Alive_y0 h)
        · exact lower_rename_ne_zero_of_fac (zc4_fac 3 (Or.inr (Or.inr rfl))) (zc4_inj 3 (Or.inr (Or.inr rfl))) (h12Alive_y0 h))
      (by simpa [show upSlot 0 4 = w3Sub 3 by decide, show upSlot 0 1 = w3Sub 0 by decide] using hW0_y3)
  obtain ⟨_, hBs1c3⟩ := transfer_s1c_topB_zero h zc4Collapse5 4 (by decide) (by decide)
    s1c3 h12Collapse zc4_fac0 zc4_inj0 (by decide) (by decide)
    (by intro m hm0 hm1; fin_cases m <;> simp_all <;> decide) (by decide)
    ![2, 3] (by decide) (by decide) (by decide) (by intro m hm hmk; fin_cases m <;> simp_all)
    ![edgeY5 1 2 (by decide), edgeY5 1 3 (by decide)] (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) ![w3Sub 1, w3Sub 1] (by decide)
    hzc4_A_succ hzc4_B4
    (lower_rename_ne_zero_of_fac (zc4_fac 1 (Or.inl rfl)) (zc4_inj 1 (Or.inl rfl)) (h12Alive_y0 h))
    (fun j ↦ by
      fin_cases j
      · exact lower_rename_ne_zero_of_fac (zc4_fac 2 (Or.inr (Or.inl rfl))) (zc4_inj 2 (Or.inr (Or.inl rfl))) (h12Alive_y1 h)
      · exact lower_rename_ne_zero_of_fac (zc4_fac 3 (Or.inr (Or.inr rfl))) (zc4_inj 3 (Or.inr (Or.inr rfl))) (h12Alive_y1 h))
    hzc4_W0_y0 (by simpa [show upSlot 1 4 = w3Sub 3 by decide] using h12Alive_y3 h)
    (by simpa [show upSlot 1 4 = w3Sub 3 by decide] using hLam12A')
    (by simpa [show upSlot 1 4 = w3Sub 3 by decide] using hLam12B')
  -- Step 4: Contradiction with unconditional `not_four_s1_blocks_topB_zero`!
  exact not_four_s1_blocks_topB_zero h hBs1 hBs1c1 hBs1c2 hBs1c3

/-! ## 5. Strictly narrower reduction `GapLeafBetaClassAconstNarrow` -/

/-- **Strictly narrower Class `(A-const)` gap (`GapLeafBetaClassAconstNarrow`):**
Normalized `P|_{S₁} = h · x` (`rename s1Collapse4 (topASub P) ≠ 0`, `rename s1Collapse4 (topBSub P) = 0`)
in Stratum 5c, outside Regime `I₁` and `VanishFourS1Blocks`, lying in **either**:
- **Branch `(I-dead)`:** `Λ₂₃(0)` holds AND at least one of the 5 codimension-1 Wronskians
  `W_{y₀}|_{y₁=0}`, `W_{y₂}|_{y₁=0}`, `W_{y₀}|_{y₂=0}`, `W_{y₃}|_{y₂=0}`, `W_{y₀}|_{y₃=0}` vanishes; OR
- **Branch `(II')`:** `W_{y₁}|_{y₀=0} = W_{y₂}|_{y₀=0} = W_{y₃}|_{y₀=0} = 0` AND `P|_{y₀ = 0}` has
  constant solve `c' ∈ K ∪ {∞}`. -/
def GapLeafBetaClassAconstNarrow (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P → LevelInfStratum5c P →
    ¬ InRegimeI1 P → ¬ VanishFourS1Blocks P →
    rename s1Collapse4 (topASub P) ≠ 0 →
    rename s1Collapse4 (topBSub P) = 0 →
    (((rename pairCollapse23 (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub P))) = 0 ∧
        rename pairCollapse23 (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topBSub P))) = 0) ∧
      (evalZeroVar (w3Sub 1) (wronskianSub P (w3Sub 0)) = 0 ∨
        evalZeroVar (w3Sub 1) (wronskianSub P (w3Sub 2)) = 0 ∨
        evalZeroVar (w3Sub 2) (wronskianSub P (w3Sub 0)) = 0 ∨
        evalZeroVar (w3Sub 2) (wronskianSub P (w3Sub 3)) = 0 ∨
        evalZeroVar (w3Sub 3) (wronskianSub P (w3Sub 0)) = 0)) ∨
     ((evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 1)) = 0 ∧
        evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 2)) = 0 ∧
        evalZeroVar (w3Sub 0) (wronskianSub P (w3Sub 3)) = 0) ∧
      ((evalZeroVar (w3Sub 0) (topASub P) ≠ 0 ∧
          ∃ c' : K, evalZeroVar (w3Sub 0) (topBSub P) = -(C c' * evalZeroVar (w3Sub 0) (topASub P))) ∨
        (evalZeroVar (w3Sub 0) (topASub P) = 0 ∧ evalZeroVar (w3Sub 0) (topBSub P) ≠ 0)))) →
    False

/-- **Strictly narrower reduction of `GapLeafBetaClassAconst K` to `GapLeafBetaClassAconstNarrow K`.** -/
theorem gapLeafBetaClassAconst_of_narrow [Infinite K]
    (hNarrow : GapLeafBetaClassAconstNarrow K) : GapLeafBetaClassAconst K := by
  refine gapLeafBetaClassAconst_of_zero fun P h h5c hnI1 hn4 hAs1 hBs1 ↦ ?_
  rcases phi1_branchI_or_branchII_const h hAs1 hBs1 with ⟨hLamA, hLamB⟩ | hII
  · exact hNarrow P h h5c hnI1 hn4 hAs1 hBs1
      (Or.inl ⟨⟨hLamA, hLamB⟩, branchI_implies_dead_slot h hAs1 hBs1 hLamA hLamB⟩)
  · exact hNarrow P h h5c hnI1 hn4 hAs1 hBs1 (Or.inr hII)

end LeafBetaH2ClassAconst

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
