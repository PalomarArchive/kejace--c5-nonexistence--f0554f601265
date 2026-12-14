module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafAlphaKill
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafGammaAndI1

/-!
# Pure-Kernel Leaf `(α)` Cross-Cancellation & Wronskian Collapse (`d ≤ 16`)

This module builds on `LeafAlphaKill` and `LeafGammaAndI1` to establish:

1. **`leafAlpha_W1_const_cross`:**
   Setting `W₁ = x₁⁵` on the 5-cube `Q₅` and cancelling `∏_{k : Fin 5} Ω₆(w_{-k})`, every pair
   `i ≠ j` in `Fin 5` satisfies the exact polynomial cross-identity
   ```
   eval (leafAlphaUpperProf P x₀ x₁ a i) (topASub P) *
     eval (leafAlphaUpperProf P x₀ x₁ a j) (topBSub P) =
   eval (leafAlphaUpperProf P x₀ x₁ a i) (topBSub P) *
     eval (leafAlphaUpperProf P x₀ x₁ a j) (topASub P)
   ```
   at EVERY `(x₀, x₁)` and EVERY `a : InitialData 4 K` where `∀ k, α(x₀, x₁, y_{-k}) ≠ 0`,
   with ALL 10 5D weight-2 variables completely unrestricted!
2. **`leafAlpha_W1_const_wronskian_w1`:**
   For any `i ≠ j` in `Fin 5` and any `W₁`-vertex `w` of `upper i` NOT lying in `upper j`,
   `eval (leafAlphaUpperProf P x₀ x₁ a i) (wronskianSub P w) * eval (leafAlphaUpperProf P x₀ x₁ a j) (topASub P) = 0`!
3. **`w1DiagBeta_eq_C_mul_w1DiagAlpha_of_wronskian_zero`:**
   Whenever `∀ m : Fin 4, wronskianAlphaBeta P m = 0`, at every `(x₀, x₁)` with `α(x₀, x₁, ·) ≠ 0`,
   there exists a scalar `c : K` such that `β(x₀, x₁, y) = -c · α(x₀, x₁, y)` identically in `y`.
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

section W1ConstCross

variable {K : Type*} [Field K]

/-- Weight-1 constant 5-cube initial data: sets weight-0 to `x₀`, all 5 weight-1 vertices to `x₁`,
and keeps all 10 weight-2 and 10 weight-3 vertices from `a`. -/
def w1ConstOf (x₀ x₁ : K) (a : InitialData 4 K) (v : InitialVertex 4) : K :=
  if Cube.weight v.1 = 0 then x₀
  else if Cube.weight v.1 = 1 then x₁
  else a v

/-- Weight-2 6-tuple of lower face `j` extracted from `a : InitialData 4 K`. -/
def lowerW2 (a : InitialData 4 K) (j : Fin 5) (s : Fin 6) : K :=
  a (lowerInitSub j (lagW2Sub s))

/-- Weight-3 4-tuple of lower face `j` extracted from `a : InitialData 4 K`. -/
def lowerW3 (a : InitialData 4 K) (j : Fin 5) (m : Fin 4) : K :=
  a (lowerInitSub j ⟨lagW3 m, lagW3_ne_top4V m⟩)

private theorem weight_lagW2_eq_two (s : Fin 6) : Cube.weight (lagW2 s) = 2 := by
  revert s; decide

private theorem lagW2_lagW2Idx {v : Vertex 4} (hv : Cube.weight v = 2) :
    lagW2 (lagW2Idx v) = v := by
  revert v hv; decide

private theorem lagW3_lagW3Idx {v : Vertex 4} (hv : Cube.weight v = 3) :
    lagW3 (lagW3Idx v) = v := by
  revert v hv; decide

private theorem weight_lowerInitSub (j : Fin 5) (v : NonTop4) :
    Cube.weight (lowerInitSub j v).1 = Cube.weight v.1 := by
  simp [lowerInitSub, lowerInit, Cube.CountingCompletion.weight_insertNth]

private theorem lower4_w1ConstOf (x₀ x₁ : K) (a : InitialData 4 K) (j : Fin 5) :
    (fun v : NonTop4 ↦ lower4 (w1ConstOf x₀ x₁ a) j v.1) =
      w1DiagProfile x₀ x₁ (lowerW2 a j) (lowerW3 a j) := by
  funext v
  have hlt := lower4_of_ne_top j v.2
  simp only [lower4, ext0, hlt, dite_true, w1ConstOf, w1DiagProfile]
  have hw_eq : Cube.weight (Fin.insertNth j false v.1) = Cube.weight v.1 := by
    simp [Cube.CountingCompletion.weight_insertNth]
  simp only [hw_eq]
  by_cases h0 : Cube.weight v.1 = 0
  · simp [h0]
  · by_cases h1 : Cube.weight v.1 = 1
    · simp [h1]
    · by_cases h2 : Cube.weight v.1 = 2
      · simp only [h2, Nat.reduceEqDiff, ↓reduceIte, lowerW2, lowerInitSub, lowerInit, lagW2Sub]
        congr 1; apply Subtype.ext; dsimp only; rw [lagW2_lagW2Idx h2]
      · have h3 : Cube.weight v.1 = 3 := by
          have hle := Cube.CountingCompletion.weight_le v.1
          have hne4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
          omega
        simp only [h3, Nat.reduceEqDiff, ↓reduceIte, lowerW3, lowerInitSub, lowerInit]
        congr 1; apply Subtype.ext; dsimp only; rw [lagW3_lagW3Idx h3]

/-- `lowerA4` and `lowerB4` on `w1ConstOf x₀ x₁ a` factor as `α_j * Ω₆(w_j)` and `β_j * Ω₆(w_j)`. -/
theorem eval_lowerAB_w1ConstOf [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P)
    (hS0 : ∀ x₀ x₁ t w3 w4 w5 y,
      eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) (topBSub P) = 0)
    (hS1 : ∀ x₀ x₁ t w1 w2 w5 y,
      eval (w1DiagProfile x₀ x₁ ![t, w1, w2, t, t, w5] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![t, w1, w2, t, t, w5] y) (topBSub P) = 0)
    (hS2 : ∀ x₀ x₁ t w0 w2 w4 y,
      eval (w1DiagProfile x₀ x₁ ![w0, t, w2, t, w4, t] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![w0, t, w2, t, w4, t] y) (topBSub P) = 0)
    (hS3 : ∀ x₀ x₁ t w0 w1 w3 y,
      eval (w1DiagProfile x₀ x₁ ![w0, w1, t, w3, t, t] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![w0, w1, t, w3, t, t] y) (topBSub P) = 0)
    (x₀ x₁ : K) (a : InitialData 4 K) (j : Fin 5) :
    eval (w1ConstOf x₀ x₁ a) (lowerA4 (polyFn P) j) =
      eval (Sum.elim ![x₀, x₁] (lowerW3 a j)) (w1DiagAlpha P) * eval (lowerW2 a j) omega6Poly ∧
    eval (w1ConstOf x₀ x₁ a) (lowerB4 (polyFn P) j) =
      eval (Sum.elim ![x₀, x₁] (lowerW3 a j)) (w1DiagBeta P) * eval (lowerW2 a j) omega6Poly := by
  have hA1 : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (hMA u)) v
  have hB1 : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le hMA v
  rw [lowerA4_eq_rename_topASub hMA j, lowerB4_eq_rename_topBSub hMA j,
    eval_rename_lowerInitSub, eval_rename_lowerInitSub, lower4_w1ConstOf]
  constructor
  · rw [eval_w1DiagAlpha]
    exact w1Diag_eq_mul_omega6 hA1 x₀ x₁ (lowerW3 a j)
      (fun t w3 w4 w5 ↦ (hS0 x₀ x₁ t w3 w4 w5 _).1)
      (fun t w1 w2 w5 ↦ (hS1 x₀ x₁ t w1 w2 w5 _).1)
      (fun t w0 w2 w4 ↦ (hS2 x₀ x₁ t w0 w2 w4 _).1)
      (fun t w0 w1 w3 ↦ (hS3 x₀ x₁ t w0 w1 w3 _).1) (lowerW2 a j)
  · rw [eval_w1DiagBeta]
    exact w1Diag_eq_mul_omega6 hB1 x₀ x₁ (lowerW3 a j)
      (fun t w3 w4 w5 ↦ (hS0 x₀ x₁ t w3 w4 w5 _).2)
      (fun t w1 w2 w5 ↦ (hS1 x₀ x₁ t w1 w2 w5 _).2)
      (fun t w0 w2 w4 ↦ (hS2 x₀ x₁ t w0 w2 w4 _).2)
      (fun t w0 w1 w3 ↦ (hS3 x₀ x₁ t w0 w1 w3 _).2) (lowerW2 a j)

/-- The `Ω₆`-cancelled upper-face `i` profile at `W₁ = x₁⁵`. -/
noncomputable def leafAlphaUpperProf (P : MvPolynomial (Vertex 4) K)
    (x₀ x₁ : K) (a : InitialData 4 K) (i : Fin 5) (v : NonTop4) : K :=
  if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then w1ConstOf x₀ x₁ a ⟨_, hw⟩
  else
    -eval (Sum.elim ![x₀, x₁] (lowerW3 a (missCoord (Fin.insertNth i true v.1)))) (w1DiagBeta P) /
      eval (Sum.elim ![x₀, x₁] (lowerW3 a (missCoord (Fin.insertNth i true v.1)))) (w1DiagAlpha P)

/-- **Exact `W₁ = x₁⁵` Cross-Cancellation Identity (`leafAlpha_W1_const_cross`):**
For EVERY `AllDegCandidate P` vanishing on all four `S₁`-blocks of `{W₁ = x₁⁴}`,
for EVERY `i j : Fin 5`, EVERY `x₀ x₁ : K`, and EVERY `a : InitialData 4 K` with
`∀ k : Fin 5, eval (Sum.elim ![x₀, x₁] (lowerW3 a k)) (w1DiagAlpha P) ≠ 0`,
the `Ω₆`-cancelled upper profiles satisfy:
```
eval (leafAlphaUpperProf P x₀ x₁ a i) (topASub P) * eval (leafAlphaUpperProf P x₀ x₁ a j) (topBSub P) =
eval (leafAlphaUpperProf P x₀ x₁ a i) (topBSub P) * eval (leafAlphaUpperProf P x₀ x₁ a j) (topASub P)
```
with ALL 10 5D weight-2 vertices of `a` completely unrestricted! -/
theorem leafAlpha_W1_const_cross [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hS0 : ∀ x₀ x₁ t w3 w4 w5 y,
      eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) (topBSub P) = 0)
    (hS1 : ∀ x₀ x₁ t w1 w2 w5 y,
      eval (w1DiagProfile x₀ x₁ ![t, w1, w2, t, t, w5] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![t, w1, w2, t, t, w5] y) (topBSub P) = 0)
    (hS2 : ∀ x₀ x₁ t w0 w2 w4 y,
      eval (w1DiagProfile x₀ x₁ ![w0, t, w2, t, w4, t] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![w0, t, w2, t, w4, t] y) (topBSub P) = 0)
    (hS3 : ∀ x₀ x₁ t w0 w1 w3 y,
      eval (w1DiagProfile x₀ x₁ ![w0, w1, t, w3, t, t] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![w0, w1, t, w3, t, t] y) (topBSub P) = 0)
    (i j : Fin 5) (x₀ x₁ : K) (a : InitialData 4 K)
    (hα : ∀ k : Fin 5, eval (Sum.elim ![x₀, x₁] (lowerW3 a k)) (w1DiagAlpha P) ≠ 0) :
    eval (leafAlphaUpperProf P x₀ x₁ a i) (topASub P) *
      eval (leafAlphaUpperProf P x₀ x₁ a j) (topBSub P) =
    eval (leafAlphaUpperProf P x₀ x₁ a i) (topBSub P) *
      eval (leafAlphaUpperProf P x₀ x₁ a j) (topASub P) := by
  let subUp (l : Fin 5) : NonTop4 → MvPolynomial (InitialVertex 4) K := fun v ↦
    if hw : Cube.weight (Fin.insertNth l true v.1) < 4 then
      let w5 : InitialVertex 4 := ⟨Fin.insertNth l true v.1, hw⟩
      if Cube.weight w5.1 = 0 then C x₀
      else if Cube.weight w5.1 = 1 then C x₁
      else if Cube.weight w5.1 = 2 then X w5
      else C (a w5)
    else
      let k := missCoord (Fin.insertNth l true v.1)
      C (-eval (Sum.elim ![x₀, x₁] (lowerW3 a k)) (w1DiagBeta P) /
          eval (Sum.elim ![x₀, x₁] (lowerW3 a k)) (w1DiagAlpha P))
  let F : MvPolynomial (InitialVertex 4) K :=
    aeval (subUp i) (topASub P) * aeval (subUp j) (topBSub P) -
    aeval (subUp i) (topBSub P) * aeval (subUp j) (topASub P)
  let G : MvPolynomial (InitialVertex 4) K :=
    ∏ k : Fin 5, rename (lowerInitSub k ∘ lagW2Sub) omega6Poly
  have hG_ne : G ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ by
    intro h0
    have hinj : Function.Injective (lowerInitSub k ∘ lagW2Sub) :=
      (lowerInitSub_injective k).comp lagW2Sub_injective
    exact omega6Poly_ne_zero (rename_injective _ hinj (by rw [h0, map_zero]))
  have hF0 : F = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_ne fun b hbG ↦ ?_
    rw [map_prod, Finset.prod_ne_zero_iff] at hbG
    let c : InitialData 4 K := fun w ↦ if Cube.weight w.1 = 2 then b w else a w
    have hlow3_c (k : Fin 5) : lowerW3 c k = lowerW3 a k := by
      funext m
      have hw3 : Cube.weight (lowerInitSub k ⟨lagW3 m, lagW3_ne_top4V m⟩).1 = 3 := by
        rw [weight_lowerInitSub]; exact weight_lagW3 m
      simp [lowerW3, c, hw3]
    have hlow2_c (k : Fin 5) : lowerW2 c k = lowerW2 b k := by
      funext s
      have hw2 : Cube.weight (lowerInitSub k (lagW2Sub s)).1 = 2 := by
        rw [weight_lowerInitSub]; exact weight_lagW2_eq_two s
      simp [lowerW2, c, hw2]
    have hom_ne (k : Fin 5) : eval (lowerW2 c k) omega6Poly ≠ 0 := by
      rw [hlow2_c k]
      have hk := hbG k (Finset.mem_univ k)
      rw [eval_rename] at hk
      exact hk
    have hlowA_ne (k : Fin 5) : eval (w1ConstOf x₀ x₁ c) (lowerA4 (polyFn P) k) ≠ 0 := by
      rw [(eval_lowerAB_w1ConstOf h.multiAffine hS0 hS1 hS2 hS3 x₀ x₁ c k).1, hlow3_c k]
      exact mul_ne_zero (hα k) (hom_ne k)
    have hcross := congrArg (MvPolynomial.eval (w1ConstOf x₀ x₁ c))
      (crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn h.multiAffine) h.consistent i j)
    rw [map_zero, crossPoly4, map_sub, map_mul, map_mul,
      eval_upperA4_of_lowerA4_ne_zero h.multiAffine _ i (fun k _ ↦ hlowA_ne k),
      eval_upperB4_of_lowerA4_ne_zero h.multiAffine _ i (fun k _ ↦ hlowA_ne k),
      eval_upperA4_of_lowerA4_ne_zero h.multiAffine _ j (fun k _ ↦ hlowA_ne k),
      eval_upperB4_of_lowerA4_ne_zero h.multiAffine _ j (fun k _ ↦ hlowA_ne k)] at hcross
    have hprof_eq (l : Fin 5) :
        (fun v : NonTop4 ↦
          if hw : Cube.weight (Fin.insertNth l true v.1) < 4 then w1ConstOf x₀ x₁ c ⟨_, hw⟩
          else -eval (w1ConstOf x₀ x₁ c) (lowerB4 (polyFn P) (missCoord (Fin.insertNth l true v.1))) /
                eval (w1ConstOf x₀ x₁ c) (lowerA4 (polyFn P) (missCoord (Fin.insertNth l true v.1)))) =
        fun v : NonTop4 ↦ eval b (subUp l v) := by
      funext v
      dsimp only [subUp]
      by_cases hw : Cube.weight (Fin.insertNth l true v.1) < 4
      · simp only [hw, ↓reduceDIte, w1ConstOf, c]
        split_ifs <;> simp
      · simp only [hw, ↓reduceDIte, eval_C]
        set k := missCoord (Fin.insertNth l true v.1)
        rw [(eval_lowerAB_w1ConstOf h.multiAffine hS0 hS1 hS2 hS3 x₀ x₁ c k).1,
          (eval_lowerAB_w1ConstOf h.multiAffine hS0 hS1 hS2 hS3 x₀ x₁ c k).2, hlow3_c k]
        have ho := hom_ne k
        rw [← neg_mul, mul_div_mul_right _ _ ho]
    rw [hprof_eq i, hprof_eq j] at hcross
    have hp_i : (∏ k ∈ Finset.univ.erase i, eval (w1ConstOf x₀ x₁ c) (lowerA4 (polyFn P) k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ hlowA_ne k
    have hp_j : (∏ k ∈ Finset.univ.erase j, eval (w1ConstOf x₀ x₁ c) (lowerA4 (polyFn P) k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ ↦ hlowA_ne k
    have hfac : (∏ k ∈ Finset.univ.erase i, eval (w1ConstOf x₀ x₁ c) (lowerA4 (polyFn P) k)) *
        (∏ k ∈ Finset.univ.erase j, eval (w1ConstOf x₀ x₁ c) (lowerA4 (polyFn P) k)) *
        eval b F = 0 := by
      dsimp only [F]
      simp only [map_sub, map_mul, eval_aeval_eq]
      linear_combination -hcross
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hp_i hp_j)
  have hev := congrArg (MvPolynomial.eval a) hF0
  rw [map_zero] at hev
  dsimp only [F] at hev
  simp only [map_sub, map_mul, eval_aeval_eq] at hev
  have hsub_a (l : Fin 5) : (fun v : NonTop4 ↦ eval a (subUp l v)) = leafAlphaUpperProf P x₀ x₁ a l := by
    funext v
    dsimp only [subUp, leafAlphaUpperProf]
    by_cases hw : Cube.weight (Fin.insertNth l true v.1) < 4
    · simp only [hw, ↓reduceDIte, w1ConstOf]
      split_ifs <;> simp
    · simp only [hw, ↓reduceDIte, eval_C]
  rw [hsub_a i, hsub_a j] at hev
  exact sub_eq_zero.mp hev

/-- **Exact `W₁`-Wronskian Consequence of `leafAlpha_W1_const_cross`:**
For any `i ≠ j` in `Fin 5` and any weight-1 vertex `u₀ : NonTop4` (`Cube.weight u₀.1 = 1`) such that
the 5D vertex `Fin.insertNth i true u₀.1` has bit `j` equal to `false` (hence does NOT appear in
`upper j`), varying that 5D weight-2 vertex leaves `upper j` completely fixed and forces:
```
eval (leafAlphaUpperProf P x₀ x₁ a i) (wronskianSub P u₀) *
  eval (leafAlphaUpperProf P x₀ x₁ a j) (topASub P) = 0
```
and similarly with `topBSub P`! -/
theorem leafAlpha_W1_const_wronskian_w1 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hS0 : ∀ x₀ x₁ t w3 w4 w5 y,
      eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![t, t, t, w3, w4, w5] y) (topBSub P) = 0)
    (hS1 : ∀ x₀ x₁ t w1 w2 w5 y,
      eval (w1DiagProfile x₀ x₁ ![t, w1, w2, t, t, w5] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![t, w1, w2, t, t, w5] y) (topBSub P) = 0)
    (hS2 : ∀ x₀ x₁ t w0 w2 w4 y,
      eval (w1DiagProfile x₀ x₁ ![w0, t, w2, t, w4, t] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![w0, t, w2, t, w4, t] y) (topBSub P) = 0)
    (hS3 : ∀ x₀ x₁ t w0 w1 w3 y,
      eval (w1DiagProfile x₀ x₁ ![w0, w1, t, w3, t, t] y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ ![w0, w1, t, w3, t, t] y) (topBSub P) = 0)
    {i j : Fin 5} (u₀ : NonTop4) (hu1 : Cube.weight u₀.1 = 1)
    (hbitj : Fin.insertNth (α := fun _ ↦ Bool) i true u₀.1 j = false)
    (x₀ x₁ : K) (a : InitialData 4 K)
    (hα : ∀ k : Fin 5, eval (Sum.elim ![x₀, x₁] (lowerW3 a k)) (w1DiagAlpha P) ≠ 0) :
    eval (leafAlphaUpperProf P x₀ x₁ a i) (wronskianSub P u₀) *
      eval (leafAlphaUpperProf P x₀ x₁ a j) (topASub P) = 0 ∧
    eval (leafAlphaUpperProf P x₀ x₁ a i) (wronskianSub P u₀) *
      eval (leafAlphaUpperProf P x₀ x₁ a j) (topBSub P) = 0 := by
  have hw2_5 : Cube.weight (Fin.insertNth i true u₀.1) = 2 := by
    have hwi := Cube.CountingCompletion.weight_insertNth i true u₀.1
    simp only [↓reduceIte] at hwi; omega
  have hlt_u0 : Cube.weight (Fin.insertNth i true u₀.1) < 4 := by omega
  let e : InitialVertex 4 := ⟨Fin.insertNth i true u₀.1, hlt_u0⟩
  have he_not_w3 (k : Fin 5) : lowerW3 (update a e 0) k = lowerW3 a k ∧
      lowerW3 (update a e 1) k = lowerW3 a k := by
    have hne (m : Fin 4) : lowerInitSub k ⟨lagW3 m, lagW3_ne_top4V m⟩ ≠ e := by
      intro heq
      have h1 := congrArg (fun w : InitialVertex 4 ↦ Cube.weight w.1) heq
      rw [weight_lowerInitSub, weight_lagW3] at h1
      change 3 = Cube.weight (Fin.insertNth i true u₀.1) at h1
      omega
    exact ⟨funext fun m ↦ update_of_ne (hne m) _ _, funext fun m ↦ update_of_ne (hne m) _ _⟩
  have hup_j (t : K) :
      leafAlphaUpperProf P x₀ x₁ (update a e t) j = leafAlphaUpperProf P x₀ x₁ a j := by
    funext v
    dsimp only [leafAlphaUpperProf]
    by_cases hw : Cube.weight (Fin.insertNth j true v.1) < 4
    · simp only [hw, ↓reduceDIte, w1ConstOf]
      split_ifs with h0 h1
      · rfl
      · rfl
      · have hne : (⟨Fin.insertNth j true v.1, hw⟩ : InitialVertex 4) ≠ e := by
          intro heq
          have hj1 := congrArg (fun w : InitialVertex 4 ↦ w.1 j) heq
          simp only [Fin.insertNth_apply_same] at hj1
          exact Bool.false_ne_true (hbitj.symm.trans hj1.symm)
        exact update_of_ne hne t a
    · simp only [hw, ↓reduceDIte]
      have hlow3_t (k : Fin 5) : lowerW3 (update a e t) k = lowerW3 a k := by
        funext m
        have hne : lowerInitSub k ⟨lagW3 m, lagW3_ne_top4V m⟩ ≠ e := by
          intro heq
          have h1 := congrArg (fun w : InitialVertex 4 ↦ Cube.weight w.1) heq
          rw [weight_lowerInitSub, weight_lagW3] at h1
          change 3 = Cube.weight (Fin.insertNth i true u₀.1) at h1
          omega
        exact update_of_ne hne t a
      rw [hlow3_t]
  have hup_i (t : K) :
      leafAlphaUpperProf P x₀ x₁ (update a e t) i =
        update (leafAlphaUpperProf P x₀ x₁ a i) u₀ t := by
    funext v
    by_cases hv : v = u₀
    · subst hv
      rw [update_self]
      dsimp only [leafAlphaUpperProf]
      simp only [hlt_u0, ↓reduceDIte, w1ConstOf, hw2_5]
      change update a e t e = t
      exact update_self e t a
    · rw [update_of_ne hv]
      dsimp only [leafAlphaUpperProf]
      by_cases hw : Cube.weight (Fin.insertNth i true v.1) < 4
      · simp only [hw, ↓reduceDIte, w1ConstOf]
        split_ifs with h0 h1
        · rfl
        · rfl
        · have hne : (⟨Fin.insertNth i true v.1, hw⟩ : InitialVertex 4) ≠ e := by
            intro heq
            have hv1 : Fin.insertNth (α := fun _ ↦ Bool) i true v.1 =
                Fin.insertNth (α := fun _ ↦ Bool) i true u₀.1 := congrArg Subtype.val heq
            have heqv : v.1 = u₀.1 := funext fun k ↦ by
              have hk := congrFun hv1 (i.succAbove k); simpa using hk
            exact hv (Subtype.ext heqv)
          exact update_of_ne hne t a
      · simp only [hw, ↓reduceDIte]
        have hlow3_t (k : Fin 5) : lowerW3 (update a e t) k = lowerW3 a k := by
          funext m
          have hne : lowerInitSub k ⟨lagW3 m, lagW3_ne_top4V m⟩ ≠ e := by
            intro heq
            have h1 := congrArg (fun w : InitialVertex 4 ↦ Cube.weight w.1) heq
            rw [weight_lowerInitSub, weight_lagW3] at h1
            change 3 = Cube.weight (Fin.insertNth i true u₀.1) at h1
            omega
          exact update_of_ne hne t a
        rw [hlow3_t]
  have hc0 := leafAlpha_W1_const_cross h hS0 hS1 hS2 hS3 i j x₀ x₁ (update a e 0)
    (fun k ↦ by rw [(he_not_w3 k).1]; exact hα k)
  have hc1 := leafAlpha_W1_const_cross h hS0 hS1 hS2 hS3 i j x₀ x₁ (update a e 1)
    (fun k ↦ by rw [(he_not_w3 k).2]; exact hα k)
  rw [hup_i 0, hup_j 0] at hc0
  rw [hup_i 1, hup_j 1] at hc1
  let f := leafAlphaUpperProf P x₀ x₁ a i
  have hA1 : (topASub P).degreeOf u₀ ≤ 1 :=
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (h.multiAffine u)) u₀
  have hB1 : (topBSub P).degreeOf u₀ ≤ 1 := degreeOf_restrictNonTop_le h.multiAffine u₀
  have hlinA1 := eval_update_of_degreeOf_le_one hA1 f 1
  have hlinB1 := eval_update_of_degreeOf_le_one hB1 f 1
  have hlinAf := eval_update_of_degreeOf_le_one hA1 f (f u₀)
  have hlinBf := eval_update_of_degreeOf_le_one hB1 f (f u₀)
  rw [update_eq_self] at hlinAf hlinBf
  rw [wronskianSub, map_sub, map_mul, map_mul]
  change (eval f (pderiv u₀ (topASub P)) * eval f (topBSub P) -
      eval f (topASub P) * eval f (pderiv u₀ (topBSub P))) *
      eval (leafAlphaUpperProf P x₀ x₁ a j) (topASub P) = 0 ∧
    (eval f (pderiv u₀ (topASub P)) * eval f (topBSub P) -
      eval f (topASub P) * eval f (pderiv u₀ (topBSub P))) *
      eval (leafAlphaUpperProf P x₀ x₁ a j) (topBSub P) = 0
  have hd : eval f (pderiv u₀ (topASub P)) * eval (leafAlphaUpperProf P x₀ x₁ a j) (topBSub P) =
      eval f (pderiv u₀ (topBSub P)) * eval (leafAlphaUpperProf P x₀ x₁ a j) (topASub P) := by
    linear_combination hc1 - hc0 - eval (leafAlphaUpperProf P x₀ x₁ a j) (topBSub P) * hlinA1 +
      eval (leafAlphaUpperProf P x₀ x₁ a j) (topASub P) * hlinB1
  constructor
  · linear_combination eval f (pderiv u₀ (topASub P)) * (-hc0) + eval (update f u₀ 0) (topASub P) * hd +
      eval f (pderiv u₀ (topASub P)) * eval (leafAlphaUpperProf P x₀ x₁ a j) (topASub P) * hlinBf -
      eval f (pderiv u₀ (topBSub P)) * eval (leafAlphaUpperProf P x₀ x₁ a j) (topASub P) * hlinAf
  · linear_combination eval f (pderiv u₀ (topBSub P)) * (-hc0) + eval (update f u₀ 0) (topBSub P) * hd +
      eval f (pderiv u₀ (topASub P)) * eval (leafAlphaUpperProf P x₀ x₁ a j) (topBSub P) * hlinBf -
      eval f (pderiv u₀ (topBSub P)) * eval (leafAlphaUpperProf P x₀ x₁ a j) (topBSub P) * hlinAf

end W1ConstCross

section WronskianAlphaBeta

variable {K : Type*} [Field K]

/-- The `m`-th weight-3 Wronskian of `(w1DiagAlpha P, w1DiagBeta P)`. -/
noncomputable def wronskianAlphaBeta (P : MvPolynomial (Vertex 4) K) (m : Fin 4) :
    MvPolynomial (Fin 2 ⊕ Fin 4) K :=
  pderiv (Sum.inr m) (w1DiagAlpha P) * w1DiagBeta P -
  w1DiagAlpha P * pderiv (Sum.inr m) (w1DiagBeta P)

private theorem degreeOf_w1Diag_le_one [Infinite K] {F : MvPolynomial NonTop4 K}
    (hMA : ∀ v : NonTop4, F.degreeOf v ≤ 1) (m : Fin 4) :
    (aeval (fun v : NonTop4 ↦
      if Cube.weight v.1 = 0 then (X (Sum.inl 0) : MvPolynomial (Fin 2 ⊕ Fin 4) K)
      else if Cube.weight v.1 = 1 then X (Sum.inl 1)
      else if Cube.weight v.1 = 2 then C ((![1, 1, 0, 0, 1, 0] : Fin 6 → K) (lagW2Idx v.1))
      else X (Sum.inr (lagW3Idx v.1))) F).degreeOf (Sum.inr m) ≤ 1 := by
  let φ : NonTop4 → MvPolynomial (Fin 2 ⊕ Fin 4) K := fun v ↦
    if Cube.weight v.1 = 0 then X (Sum.inl 0)
    else if Cube.weight v.1 = 1 then X (Sum.inl 1)
    else if Cube.weight v.1 = 2 then C ((![1, 1, 0, 0, 1, 0] : Fin 6 → K) (lagW2Idx v.1))
    else X (Sum.inr (lagW3Idx v.1))
  let wm : NonTop4 := ⟨lagW3 m, lagW3_ne_top4V m⟩
  have hnot_deg (q : MvPolynomial NonTop4 K) (hq : wm ∉ q.vars) :
      (aeval φ q).degreeOf (Sum.inr m) = 0 := by
    have hmon (d : NonTop4 →₀ ℕ) (hd : d ∈ q.support) :
        (aeval φ (monomial d (q.coeff d))).degreeOf (Sum.inr m) = 0 := by
      rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, Finsupp.prod, map_prod]
      simp_rw [map_pow]
      refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le (Sum.inr m) (C (q.coeff d)) _).trans ?_)
      rw [degreeOf_C, zero_add]
      have hprod0 (s : Finset NonTop4) (hs : ∀ v ∈ s, v ≠ wm) :
          (∏ v ∈ s, (aeval φ (X v : MvPolynomial NonTop4 K)) ^ d v).degreeOf (Sum.inr m) = 0 := by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, aeval_X]
          refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le (Sum.inr m) ((φ a) ^ d a) _).trans ?_)
          have hne : a ≠ wm := hs a (Finset.mem_insert_self a s)
          have ha0 : (φ a).degreeOf (Sum.inr m) = 0 := by
            dsimp only [φ]
            split_ifs with h0 h1 h2
            · exact MvPolynomial.degreeOf_X_of_ne (by simp)
            · exact MvPolynomial.degreeOf_X_of_ne (by simp)
            · simp
            · have h3 : Cube.weight a.1 = 3 := by
                have := Cube.CountingCompletion.weight_le a.1
                have h4 : Cube.weight a.1 ≠ 4 := fun h4 ↦ a.2 ((weight_eq_four_iff a.1).mp h4)
                omega
              have hidx_ne : lagW3Idx a.1 ≠ m := fun heq ↦ hne (Subtype.ext (by
                have := lagW3_lagW3Idx h3; rw [heq] at this; exact this.symm))
              exact MvPolynomial.degreeOf_X_of_ne (by simp [hidx_ne.symm])
          have hpow0 (k : ℕ) : ((φ a) ^ k).degreeOf (Sum.inr m) = 0 := by
            induction k with
            | zero => simp
            | succ k ihk =>
              rw [pow_succ]
              refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le (Sum.inr m) ((φ a) ^ k) (φ a)).trans ?_)
              rw [ihk, ha0]
          rw [hpow0 (d a), ih fun v hv ↦ hs v (Finset.mem_insert_of_mem hv)]
      exact (hprod0 d.support fun v hv heq ↦ hq ((mem_vars_iff_mem_support _).mpr ⟨d, hd, heq ▸ hv⟩)).le
    conv_lhs => rw [q.as_sum, map_sum]
    have hsum0 (s : Finset (NonTop4 →₀ ℕ)) (hs : ∀ d ∈ s, (aeval φ (monomial d (q.coeff d))).degreeOf (Sum.inr m) = 0) :
        (∑ d ∈ s, aeval φ (monomial d (q.coeff d))).degreeOf (Sum.inr m) = 0 := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        refine Nat.eq_zero_of_le_zero ((degreeOf_add_le (Sum.inr m) _ _).trans ?_)
        rw [hs a (Finset.mem_insert_self a s), ih fun d hd ↦ hs d (Finset.mem_insert_of_mem hd)]
        simp
    exact hsum0 q.support hmon
  have hF1 := eq_X_mul_pderiv_add_evalZeroVar (hMA wm)
  change (aeval φ F).degreeOf (Sum.inr m) ≤ 1
  conv_lhs => rw [hF1]
  rw [map_add, map_mul, aeval_X]
  have hX : φ wm = X (Sum.inr m) := by
    have hw3 : Cube.weight (lagW3 m) = 3 := weight_lagW3 m
    have hidx : lagW3Idx (lagW3 m) = m := by
      have h : ∀ k : Fin 4, lagW3Idx (lagW3 k) = k := by decide
      exact h m
    simp [φ, wm, hw3, hidx]
  rw [hX]
  have hd1 := hnot_deg (pderiv wm F) (notMem_vars_pderiv_of_degreeOf_le_one (hMA wm))
  have hd0 := hnot_deg (evalZeroVar wm F) (notMem_vars_evalZeroVar wm F)
  refine (degreeOf_add_le (Sum.inr m) _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_mul_le (Sum.inr m) (X (Sum.inr m) : MvPolynomial (Fin 2 ⊕ Fin 4) K) _).trans ?_
    rw [degreeOf_X_self, hd1]
  · rw [hd0]; exact Nat.zero_le 1

theorem degreeOf_w1DiagAlpha_le_one [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (m : Fin 4) : (w1DiagAlpha P).degreeOf (Sum.inr m) ≤ 1 :=
  degreeOf_w1Diag_le_one
    (fun v ↦ degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (hMA u)) v) m

theorem degreeOf_w1DiagBeta_le_one [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (m : Fin 4) : (w1DiagBeta P).degreeOf (Sum.inr m) ≤ 1 :=
  degreeOf_w1Diag_le_one (fun v ↦ degreeOf_restrictNonTop_le hMA v) m

/-- **4-Variable Multiaffine Proportionality from Vanishing Wronskians:**
If `A, B : MvPolynomial (Fin 4) K` are multiaffine over an infinite field `K` and
`pderiv m A * B = A * pderiv m B` for all `m : Fin 4`, then
`eval y A * eval y' B = eval y B * eval y' A` for ALL `y, y' : Fin 4 → K`! -/
theorem multiaffine_proportional_of_wronskians_zero [Infinite K] {A B : MvPolynomial (Fin 4) K}
    (hA : ∀ m : Fin 4, A.degreeOf m ≤ 1) (hB : ∀ m : Fin 4, B.degreeOf m ≤ 1)
    (hW : ∀ m : Fin 4, pderiv m A * B = A * pderiv m B) :
    ∀ y y' : Fin 4 → K, eval y A * eval y' B = eval y B * eval y' A := by
  by_cases hA0 : A = 0
  · subst hA0; intro y y'; simp
  have hstep (m : Fin 4) (y : Fin 4 → K) (t : K) :
      eval (update y m t) A * eval y B = eval (update y m t) B * eval y A := by
    have h1 := eval_update_of_degreeOf_le_one (hA m) y t
    have h2 := eval_update_of_degreeOf_le_one (hB m) y t
    have h1y := eval_update_of_degreeOf_le_one (hA m) y (y m)
    have h2y := eval_update_of_degreeOf_le_one (hB m) y (y m)
    rw [update_eq_self] at h1y h2y
    have hWm := congrArg (MvPolynomial.eval y) (hW m)
    simp only [map_mul] at hWm
    linear_combination (eval y B) * h1 - (eval y A) * h2 - (eval y B) * h1y + (eval y A) * h2y +
      (t - y m) * hWm
  let φ0 : Fin 4 → Fin 4 ⊕ Fin 4 := Sum.inl
  let φ1 : Fin 4 → Fin 4 ⊕ Fin 4 := fun m ↦ if m = 0 then Sum.inr 0 else Sum.inl m
  let φ2 : Fin 4 → Fin 4 ⊕ Fin 4 := fun m ↦ if m = 0 ∨ m = 1 then Sum.inr m else Sum.inl m
  let φ3 : Fin 4 → Fin 4 ⊕ Fin 4 := fun m ↦ if m = 3 then Sum.inl 3 else Sum.inr m
  have hinj (φ : Fin 4 → Fin 4 ⊕ Fin 4) (h : Function.Injective φ) : rename φ A ≠ 0 :=
    fun h0 ↦ hA0 (rename_injective φ h (by rw [h0, map_zero]))
  let G : MvPolynomial (Fin 4 ⊕ Fin 4) K :=
    rename φ0 A * rename φ1 A * rename φ2 A * rename φ3 A
  have hG_ne : G ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
    · exact hinj φ0 Sum.inl_injective
    · exact hinj φ1 (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [φ1])
    · exact hinj φ2 (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [φ2])
    · exact hinj φ3 (by intro a b h; fin_cases a <;> fin_cases b <;> simp_all [φ3])
  let F : MvPolynomial (Fin 4 ⊕ Fin 4) K :=
    rename Sum.inl A * rename Sum.inr B - rename Sum.inl B * rename Sum.inr A
  have hF0 : F = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_ne fun z hz ↦ ?_
    let y : Fin 4 → K := fun m ↦ z (Sum.inl m)
    let y' : Fin 4 → K := fun m ↦ z (Sum.inr m)
    let y1 : Fin 4 → K := update y 0 (y' 0)
    let y2 : Fin 4 → K := update y1 1 (y' 1)
    let y3 : Fin 4 → K := update y2 2 (y' 2)
    have hy4 : update y3 3 (y' 3) = y' := by funext m; fin_cases m <;> simp [y3, y2, y1]
    have hz' : eval z (rename φ0 A) ≠ 0 ∧ eval z (rename φ1 A) ≠ 0 ∧
        eval z (rename φ2 A) ≠ 0 ∧ eval z (rename φ3 A) ≠ 0 := by
      have h1 : ((eval z (rename φ0 A) ≠ 0 ∧ eval z (rename φ1 A) ≠ 0) ∧
          eval z (rename φ2 A) ≠ 0) ∧ eval z (rename φ3 A) ≠ 0 := by
        simpa [G] using hz
      exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩
    have h0_ne : eval y A ≠ 0 := by
      have h := hz'.1; rwa [eval_rename] at h
    have h1_ne : eval y1 A ≠ 0 := by
      have h := hz'.2.1; rw [eval_rename] at h
      have heq : z ∘ φ1 = y1 := by funext m; fin_cases m <;> simp [φ1, y1, y, y']
      rwa [heq] at h
    have h2_ne : eval y2 A ≠ 0 := by
      have h := hz'.2.2.1; rw [eval_rename] at h
      have heq : z ∘ φ2 = y2 := by funext m; fin_cases m <;> simp [φ2, y2, y1, y, y']
      rwa [heq] at h
    have h3_ne : eval y3 A ≠ 0 := by
      have h := hz'.2.2.2; rw [eval_rename] at h
      have heq : z ∘ φ3 = y3 := by funext m; fin_cases m <;> simp [φ3, y3, y2, y1, y, y']
      rwa [heq] at h
    have hs1 : eval y1 A * eval y B = eval y1 B * eval y A := hstep 0 y (y' 0)
    have hs2 : eval y2 A * eval y1 B = eval y2 B * eval y1 A := hstep 1 y1 (y' 1)
    have hs3 : eval y3 A * eval y2 B = eval y3 B * eval y2 A := hstep 2 y2 (y' 2)
    have hs4 : eval y' A * eval y3 B = eval y' B * eval y3 A := by
      rw [← hy4]; exact hstep 3 y3 (y' 3)
    have hc12 : eval y2 A * eval y B = eval y2 B * eval y A := by
      have : eval y1 A * (eval y2 A * eval y B - eval y2 B * eval y A) = 0 := by
        linear_combination eval y2 A * hs1 + eval y A * hs2
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h1_ne)
    have hc13 : eval y3 A * eval y B = eval y3 B * eval y A := by
      have : eval y2 A * (eval y3 A * eval y B - eval y3 B * eval y A) = 0 := by
        linear_combination eval y3 A * hc12 + eval y A * hs3
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h2_ne)
    have hc14 : eval y' A * eval y B = eval y' B * eval y A := by
      have : eval y3 A * (eval y' A * eval y B - eval y' B * eval y A) = 0 := by
        linear_combination eval y' A * hc13 + eval y A * hs4
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left h3_ne)
    dsimp only [F]
    simp only [map_sub, map_mul, eval_rename]
    change eval y A * eval y' B - eval y B * eval y' A = 0
    linear_combination -hc14
  intro y y'
  have hev := congrArg (MvPolynomial.eval (Sum.elim y y')) hF0
  rw [map_zero] at hev
  dsimp only [F] at hev
  simp only [map_sub, map_mul, eval_rename] at hev
  have hl : Sum.elim y y' ∘ Sum.inl = y := funext fun _ ↦ rfl
  have hr : Sum.elim y y' ∘ Sum.inr = y' := funext fun _ ↦ rfl
  rw [hl, hr] at hev
  exact sub_eq_zero.mp hev

/-- Whenever all four weight-3 Wronskians `wronskianAlphaBeta P m` vanish, at every `(x₀, x₁)`
where `w1DiagAlpha P` does not vanish identically in `y`, there exists `c : K` such that
`β(x₀, x₁, y) = -c * α(x₀, x₁, y)` for ALL `y : Fin 4 → K`! -/
theorem exists_ratio_of_wronskianAlphaBeta_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P)
    (hW : ∀ m : Fin 4, wronskianAlphaBeta P m = 0)
    (x₀ x₁ : K) (y₀ : Fin 4 → K)
    (hα0 : eval (Sum.elim ![x₀, x₁] y₀) (w1DiagAlpha P) ≠ 0) :
    ∃ c : K, ∀ y : Fin 4 → K,
      eval (Sum.elim ![x₀, x₁] y) (w1DiagBeta P) =
        -c * eval (Sum.elim ![x₀, x₁] y) (w1DiagAlpha P) := by
  let spec : MvPolynomial (Fin 2 ⊕ Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K :=
    aeval (Sum.elim (fun i ↦ C (![x₀, x₁] i)) X)
  let A : MvPolynomial (Fin 4) K := spec (w1DiagAlpha P)
  let B : MvPolynomial (Fin 4) K := spec (w1DiagBeta P)
  have hspec_eval (q : MvPolynomial (Fin 2 ⊕ Fin 4) K) (y : Fin 4 → K) :
      eval y (spec q) = eval (Sum.elim ![x₀, x₁] y) q := by
    dsimp only [spec]; rw [eval_aeval_eq]
    refine congrArg (fun g ↦ MvPolynomial.eval g q) (funext fun v ↦ ?_)
    cases v <;> simp
  have hspec_pderiv (q : MvPolynomial (Fin 2 ⊕ Fin 4) K) (m : Fin 4) :
      pderiv m (spec q) = spec (pderiv (Sum.inr m) q) := by
    induction q using MvPolynomial.induction_on with
    | C c => simp [spec]
    | add f g hf hg => simp [map_add, hf, hg]
    | mul_X f v ih =>
      simp only [map_mul, Derivation.leibniz, ih, smul_eq_mul]
      cases v with
      | inl i =>
        have h1 : pderiv (Sum.inr m) (X (Sum.inl i) : MvPolynomial (Fin 2 ⊕ Fin 4) K) = 0 := by
          rw [pderiv_X]; simp
        have h2 : spec (X (Sum.inl i) : MvPolynomial (Fin 2 ⊕ Fin 4) K) = C (![x₀, x₁] i) := by
          simp [spec]
        rw [h1, h2, pderiv_C, mul_zero, zero_add, mul_zero, zero_add, map_mul, h2]
      | inr k =>
        have h2 : spec (X (Sum.inr k) : MvPolynomial (Fin 2 ⊕ Fin 4) K) = X k := by simp [spec]
        rw [h2, pderiv_X, pderiv_X]
        by_cases hkm : k = m
        · subst hkm; simp [h2]
        · simp [hkm, h2]
  have hdeg (q : MvPolynomial (Fin 2 ⊕ Fin 4) K) (m : Fin 4) (hq : q.degreeOf (Sum.inr m) ≤ 1) :
      (spec q).degreeOf m ≤ 1 := by
    have hq1 := eq_X_mul_pderiv_add_evalZeroVar hq
    have hnot (r : MvPolynomial (Fin 2 ⊕ Fin 4) K) (hr : Sum.inr m ∉ r.vars) :
        (spec r).degreeOf m = 0 := by
      have hmon (d : (Fin 2 ⊕ Fin 4) →₀ ℕ) (hd : d ∈ r.support) :
          (spec (monomial d (r.coeff d))).degreeOf m = 0 := by
        rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, Finsupp.prod, map_prod]
        simp_rw [map_pow]
        refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le m (C (r.coeff d)) _).trans ?_)
        rw [degreeOf_C, zero_add]
        have hprod0 (s : Finset (Fin 2 ⊕ Fin 4)) (hs : ∀ v ∈ s, v ≠ Sum.inr m) :
            (∏ v ∈ s, (spec (X v)) ^ d v).degreeOf m = 0 := by
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha]
            refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le m ((spec (X a)) ^ d a) _).trans ?_)
            have ha0 : (spec (X a)).degreeOf m = 0 := by
              have hne := hs a (Finset.mem_insert_self a s)
              cases a with
              | inl i => simp [spec]
              | inr k =>
                simp only [spec, aeval_X, Sum.elim_inr]
                exact MvPolynomial.degreeOf_X_of_ne (fun h ↦ hne (congrArg Sum.inr h.symm))
            have hpow0 (k : ℕ) : ((spec (X a)) ^ k).degreeOf m = 0 := by
              induction k with
              | zero => simp
              | succ k ihk =>
                rw [pow_succ]
                refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le m ((spec (X a)) ^ k) (spec (X a))).trans ?_)
                rw [ihk, ha0]
            rw [hpow0 (d a), ih fun v hv ↦ hs v (Finset.mem_insert_of_mem hv)]
        exact (hprod0 d.support fun v hv heq ↦ hr ((mem_vars_iff_mem_support _).mpr ⟨d, hd, heq ▸ hv⟩)).le
      conv_lhs => rw [r.as_sum, map_sum]
      have hsum0 (s : Finset ((Fin 2 ⊕ Fin 4) →₀ ℕ))
          (hs : ∀ d ∈ s, (spec (monomial d (r.coeff d))).degreeOf m = 0) :
          (∑ d ∈ s, spec (monomial d (r.coeff d))).degreeOf m = 0 := by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          refine Nat.eq_zero_of_le_zero ((degreeOf_add_le m _ _).trans ?_)
          rw [hs a (Finset.mem_insert_self a s), ih fun d hd ↦ hs d (Finset.mem_insert_of_mem hd)]
          simp
      exact hsum0 r.support hmon
    conv_lhs => rw [hq1]
    rw [map_add, map_mul]
    have hX : spec (X (Sum.inr m)) = X m := by simp [spec]
    rw [hX]
    have hd1 := hnot (pderiv (Sum.inr m) q) (notMem_vars_pderiv_of_degreeOf_le_one hq)
    have hd0 := hnot (evalZeroVar (Sum.inr m) q) (notMem_vars_evalZeroVar (Sum.inr m) q)
    refine (degreeOf_add_le m _ _).trans (max_le ?_ ?_)
    · refine (degreeOf_mul_le m (X m : MvPolynomial (Fin 4) K) _).trans ?_
      rw [degreeOf_X_self, hd1]
    · rw [hd0]; exact Nat.zero_le 1
  have hW_AB (m : Fin 4) : pderiv m A * B = A * pderiv m B := by
    have h0 := congrArg spec (hW m)
    rw [wronskianAlphaBeta, map_sub, map_mul, map_mul, map_zero] at h0
    rw [← hspec_pderiv, ← hspec_pderiv] at h0
    exact sub_eq_zero.mp h0
  have hprop := multiaffine_proportional_of_wronskians_zero
    (fun m ↦ hdeg _ m (degreeOf_w1DiagAlpha_le_one hMA m))
    (fun m ↦ hdeg _ m (degreeOf_w1DiagBeta_le_one hMA m)) hW_AB
  refine ⟨-eval (Sum.elim ![x₀, x₁] y₀) (w1DiagBeta P) / eval (Sum.elim ![x₀, x₁] y₀) (w1DiagAlpha P),
    fun y ↦ ?_⟩
  have hp := hprop y₀ y
  rw [hspec_eval, hspec_eval, hspec_eval, hspec_eval] at hp
  field_simp [hα0]
  linear_combination hp

end WronskianAlphaBeta

end IntegrableSystems.BHCC.GlobalO1LevelInf
