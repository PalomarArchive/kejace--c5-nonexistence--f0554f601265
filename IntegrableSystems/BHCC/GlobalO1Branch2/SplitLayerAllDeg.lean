module

public import IntegrableSystems.BHCC.GlobalO1Branch2.InvertPolyPreserve

/-!
# All-degree split-layer analysis (`allDegAlpha P ≠ 0 ∧ allDegDisc P = 0`, ALL degrees `d ≤ 16`)

This module generalizes `Quadric/SplitLayer.lean` to **arbitrary total degree `d ≤ 16`**
(ZERO `IsQuadric` hypothesis!) for **Subcase II.3b** (`allDegAlpha P ≠ 0 ∧ allDegDisc P = 0`):

1. **Exact all-degree split-layer factorization and rational recurrence (`φ = -β/α`):**
   - `eval_splitProfX_eq_zero`, `eval_splitProfY_eq_zero`: `P(X) = 0` and `P(Y) = 0` on
     `X = (x₀, x₁, x₂, x₃, x₄)` and `Y = (x₁, x₂, x₃, x₄, x₅)` where `x₄ = -β(x₁,x₂,x₃)/α(x₁,x₂,x₃)`;
   - `eval_pderiv_bot4V_splitProfX_eq_zero`, `eval_pderiv_bot4V_splitProfY_eq_zero`:
     `G_∅(X) = 0` and `G_∅(Y) = 0` identically (independent of `x₀`!).
2. **All-degree `mixed_first_jet_split` (`allDeg_mixed_first_jet_split`):**
   At every split-regular point `x : Fin 4 → K` (`α(x₁,x₂,x₃) ≠ 0`, `α(x₂,x₃,x₄) ≠ 0`,
   `A₀(x) ≠ 0`, `A₁(x) ≠ 0`), for ANY multiaffine `Consistent5 (polyFn P)` of arbitrary degree
   `d ≤ 16` with `allDegDisc P = 0`:
   `A₀(x) * G_v(Y) = G_{lagW3 n}(Y) * G_{update v n true}(X)` (`v n = false`).
3. **Cleared-denominator polynomial shift & All-Degree Strict Facet-Collapse Theorem
   (`allDeg_splitLayer_strict_facet_collapse`):**
   Whenever there exists a split-regular point `x : Fin 4 → K` (equivalently `α(x₂,x₃,φ) ≠ 0`
   and `A₁ ≠ 0` generically), the active weight-3 set `N = {n : G_{lagW3 n}(Y) ≠ 0}` CANNOT be
   all of `Fin 4`! That is, there exists a direction `m₀ : Fin 4` such that for EVERY vertex `v`
   on the 3D facet `{v : v m₀ = false}`, `G_v(Y) = 0` identically on the split-layer locus!
4. **Zero-active-set constant-`φ` theorem (`allDeg_splitLayer_zero_N_const_phi`):**
   If `N = ∅` (all four `G_{lagW3 n}(Y) = 0`), then EVERY non-top derivative `G_v(Y) = 0`
   (`v ≠ top4V`), forcing `∂_{x₁} φ = ∂_{x₂} φ = ∂_{x₃} φ = 0` and hence (in characteristic zero)
   `φ` is a constant `c ∈ K` (`allDegBeta P = -(C c) * allDegAlpha P`).
5. **All-degree 1-step shifted-product dichotomy (`allDeg_splitLayer_dichotomy`):**
   Every `AllDegCandidate P` (of ANY degree `d ≤ 16`) with `allDegAlpha P ≠ 0 ∧ allDegDisc P = 0`
   falls into one of three exhaustive strata:
   - (Pole collapse) `α(x₂, x₃, φ(x₁, x₂, x₃)) = 0` identically;
   - (All-degree 1-step shifted product) `α(x₂, x₃, φ) ≠ 0` generically and `A₁ = 0` identically;
   - (Active strict facet collapse) `∃ m₀ : Fin 4`, `G_v(Y) = 0` identically for all `v` with
     `v m₀ = false` (and in particular if `N = ∅`, `φ` is constant!).
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1

section SplitCombinatorics

private theorem weight_insertNth_castSucc_lt' (n : Fin 4) (v : Vertex 4) (hv : weight v ≤ 2) :
    weight (Fin.insertNth n.castSucc true v : Vertex 5) < 4 := by
  revert n v; decide

private theorem insertNth_succ_false_eq' (n : Fin 4) (v w : Vertex 4) (hvn : v n = false) :
    (Fin.insertNth n.succ false w : Vertex 5) = Fin.insertNth n.castSucc true v ↔
      w = update v n true := by
  revert n v w; decide

private theorem insertNth_castSucc_false_ne' (n : Fin 4) (v w : Vertex 4) :
    (Fin.insertNth n.castSucc false w : Vertex 5) ≠ Fin.insertNth n.castSucc true v := by
  revert n v w; decide

private theorem insertNth_succ_true_ne' (n : Fin 4) (v w : Vertex 4) (hvn : v n = false) :
    (Fin.insertNth n.succ true w : Vertex 5) ≠ Fin.insertNth n.castSucc true v := by
  revert n v w; decide

private theorem insertNth_castSucc_true_eq_iff' (n : Fin 4) (v w : Vertex 4) :
    (Fin.insertNth n.castSucc true w : Vertex 5) = Fin.insertNth n.castSucc true v ↔ w = v := by
  revert n v w; decide

private theorem update_true_ne_top4V' (n : Fin 4) (v : Vertex 4) (hv : weight v ≤ 2) :
    update v n true ≠ top4V := by
  revert n v; decide

private theorem lagW3_castSucc_eq' (n : Fin 4) :
    (Fin.insertNth n.castSucc true (lagW3 n) : Vertex 5) = Fin.insertNth n.succ false top4V := by
  revert n; decide

private theorem lagW3_succ_eq' (n : Fin 4) :
    (Fin.insertNth n.succ true (lagW3 n) : Vertex 5) = Fin.insertNth n.castSucc false top4V := by
  revert n; decide

private theorem insertNth_eq_of_weight_three_ne_lagW3' (n : Fin 4) (w : Vertex 4)
    (hw : weight w = 3) (hne : w ≠ lagW3 n) :
    (Fin.insertNth n.castSucc true w : Vertex 5) = Fin.insertNth n.succ true w := by
  revert n w; decide

private theorem ne_lagW3_of_weight_le_two' (n : Fin 4) (v : Vertex 4) (hv : weight v ≤ 2) :
    v ≠ lagW3 n := by
  revert n v; decide

private theorem top4V_ne_lagW3' (n : Fin 4) : top4V ≠ lagW3 n := by
  revert n; decide

private theorem eq_lagW3_of_not_le_two' (n : Fin 4) (v : Vertex 4)
    (hvn : v n = false) (hv : ¬ weight v ≤ 2) :
    v = lagW3 n ∧ update v n true = top4V := by
  revert n v; decide

end SplitCombinatorics

section SplitSetupAllDeg

variable {K : Type*} [Field K]

/-- Middle triple `(x 1, x 2, x 3)` of a 4-tuple `x : Fin 4 → K`. -/
def midTriple (x : Fin 4 → K) : Fin 3 → K := ![x 1, x 2, x 3]

/-- Rational split-layer forward solve `x₄ = -β(x₁,x₂,x₃) / α(x₁,x₂,x₃)` at `x : Fin 4 → K`. -/
def x4Val (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : K :=
  -(eval (midTriple x) (allDegBeta P)) / eval (midTriple x) (allDegAlpha P)

/-- Shifted 4-tuple `(x₁, x₂, x₃, x₄)`. -/
def shift4Val (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : Fin 4 → K :=
  ![x 1, x 2, x 3, x4Val P x]

/-- Rational split-layer second solve `x₅ = x₄(shift4Val P x)`. -/
def x5Val (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : K :=
  x4Val P (shift4Val P x)

/-- The 6-level layered sequence `(x₀, x₁, x₂, x₃, x₄, x₅)`. -/
def splitTuple (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : Fin 6 → K :=
  ![x 0, x 1, x 2, x 3, x4Val P x, x5Val P x]

/-- Lower layered profile `X = (x₀, x₁, x₂, x₃, x₄)` on `Vertex 4`. -/
def splitProfX (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : Vertex 4 → K :=
  layerProfileLower (splitTuple P x)

/-- Upper layered profile `Y = (x₁, x₂, x₃, x₄, x₅)` on `Vertex 4`. -/
def splitProfY (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : Vertex 4 → K :=
  layerProfileUpper (splitTuple P x)

/-- A 4-tuple `x : Fin 4 → K` is split-regular for `P` if `α(x₁,x₂,x₃) ≠ 0`,
`α(x₂,x₃,x₄) ≠ 0`, `A₀(x) ≠ 0`, and `A₁(x) ≠ 0`. -/
def IsSplitRegular (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : Prop :=
  eval (midTriple x) (allDegAlpha P) ≠ 0 ∧
  eval (midTriple (shift4Val P x)) (allDegAlpha P) ≠ 0 ∧
  eval x (allDegA P) ≠ 0 ∧
  eval (shift4Val P x) (allDegA P) ≠ 0

theorem splitProfX_eq_weightFin5 (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :
    splitProfX P x = fun v ↦ (![x 0, x 1, x 2, x 3, x4Val P x] : Fin 5 → K) (weightFin5 v) := by
  funext v
  simp only [splitProfX, layerProfileLower, splitTuple]
  have hv : (⟨weight v, by have := Cube.CountingCompletion.weight_le v; omega⟩ : Fin 6) =
      (weightFin5 v).castSucc := Fin.ext rfl
  rw [hv]
  generalize weightFin5 v = k; fin_cases k <;> rfl

theorem splitProfY_eq_weightFin5 (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :
    splitProfY P x = fun v ↦ (![x 1, x 2, x 3, x4Val P x, x5Val P x] : Fin 5 → K) (weightFin5 v) := by
  funext v
  simp only [splitProfY, layerProfileUpper, splitTuple]
  have hv : (⟨weight v + 1, by have := Cube.CountingCompletion.weight_le v; omega⟩ : Fin 6) =
      (weightFin5 v).succ := Fin.ext rfl
  rw [hv]
  generalize weightFin5 v = k; fin_cases k <;> rfl

theorem splitProfY_eq_splitProfX_shift (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :
    splitProfY P x = splitProfX P (shift4Val P x) := by
  rw [splitProfY_eq_weightFin5, splitProfX_eq_weightFin5]
  funext v
  generalize weightFin5 v = k; fin_cases k <;> rfl

theorem eval_splitProfX_eq_zero {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hΔ : allDegDisc P = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha P) ≠ 0) :
    eval (splitProfX P x) P = 0 := by
  rw [splitProfX_eq_weightFin5, ← eval_layerPoly, layerPoly_eq_allDegDecomp hMA]
  simp only [map_add, map_mul, eval_rename, eval_X]
  have hmid : (![x 0, x 1, x 2, x 3, x4Val P x] ∘ midToFin5) = midTriple x := by
    funext i; fin_cases i <;> rfl
  rw [hmid]
  have hdisc : eval (midTriple x) (allDegAlpha P) * eval (midTriple x) (allDegDelta P) -
      eval (midTriple x) (allDegBeta P) * eval (midTriple x) (allDegGamma P) = 0 := by
    have h0 := congrArg (MvPolynomial.eval (midTriple x)) hΔ
    simpa [allDegDisc] using h0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_four, x4Val]
  have hmul : eval (midTriple x) (allDegAlpha P) *
      (eval (midTriple x) (allDegAlpha P) * x 0 *
          (-(eval (midTriple x) (allDegBeta P)) / eval (midTriple x) (allDegAlpha P)) +
        eval (midTriple x) (allDegBeta P) * x 0 +
        eval (midTriple x) (allDegGamma P) *
          (-(eval (midTriple x) (allDegBeta P)) / eval (midTriple x) (allDegAlpha P)) +
        eval (midTriple x) (allDegDelta P)) = 0 := by
    field_simp [hα]
    linear_combination hdisc
  exact (mul_eq_zero.mp hmul).resolve_left hα

theorem eval_splitProfY_eq_zero {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hΔ : allDegDisc P = 0) {x : Fin 4 → K}
    (hα1 : eval (midTriple (shift4Val P x)) (allDegAlpha P) ≠ 0) :
    eval (splitProfY P x) P = 0 := by
  rw [splitProfY_eq_splitProfX_shift]
  exact eval_splitProfX_eq_zero hMA hΔ hα1

theorem eval_pderiv_bot4V_splitProfX_eq_zero {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha P) ≠ 0) :
    eval (splitProfX P x) (pderiv bot4V P) = 0 := by
  rw [splitProfX_eq_weightFin5, ← eval_allDegLayerGrad, allDegLayerGrad_bot4V hMA]
  simp only [map_add, map_mul, eval_rename, eval_X]
  have hmid : (![x 0, x 1, x 2, x 3, x4Val P x] ∘ midToFin5) = midTriple x := by
    funext i; fin_cases i <;> rfl
  rw [hmid]
  have h4 : (![x 0, x 1, x 2, x 3, x4Val P x] : Fin 5 → K) 4 = x4Val P x := rfl
  rw [h4]
  simp only [x4Val]
  field_simp [hα]
  ring

theorem eval_pderiv_bot4V_splitProfY_eq_zero {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {x : Fin 4 → K}
    (hα1 : eval (midTriple (shift4Val P x)) (allDegAlpha P) ≠ 0) :
    eval (splitProfY P x) (pderiv bot4V P) = 0 := by
  rw [splitProfY_eq_splitProfX_shift]
  exact eval_pderiv_bot4V_splitProfX_eq_zero hMA hα1

theorem eval_pderiv_top4V_splitProfX {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x : Fin 4 → K) :
    eval (splitProfX P x) (pderiv top4V P) = eval x (allDegA P) := by
  rw [splitProfX_eq_weightFin5, eval_pderiv_top4V_layer_allDeg hMA]
  exact congrArg (fun f ↦ eval f (allDegA P)) (funext fun i ↦ by fin_cases i <;> rfl)

theorem eval_pderiv_top4V_splitProfY {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x : Fin 4 → K) :
    eval (splitProfY P x) (pderiv top4V P) = eval (shift4Val P x) (allDegA P) := by
  rw [splitProfY_eq_splitProfX_shift]
  exact eval_pderiv_top4V_splitProfX hMA (shift4Val P x)

private theorem jetPrefix_one_eq_C' {σ : Type*} (y : σ → PowerSeries K) (w : σ) :
    PolynomialJetTower.jetPrefix 1 y w = PowerSeries.C (PowerSeries.constantCoeff (y w)) := by
  ext k
  rw [PolynomialJetTower.coeff_prefix]
  cases k with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ k => simp

private theorem eval₂_C_comp_C' {σ : Type*} (P : MvPolynomial σ K) (c : σ → K) :
    eval₂ PowerSeries.C (fun w ↦ PowerSeries.C (c w)) P = PowerSeries.C (eval c P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p w ih => simp [ih]

private theorem faceJetForcing_one_eq_zero' (P : MvPolynomial (Vertex 4) K)
    (x : Vertex 5 → PowerSeries K) (i : Fin 5) (b : Bool) :
    faceJetForcing P 1 x i b = 0 := by
  unfold faceJetForcing
  have hpref : PolynomialJetTower.jetPrefix 1 (fun v ↦ x (Fin.insertNth i b v)) =
      fun v ↦ PowerSeries.C (PowerSeries.constantCoeff (x (Fin.insertNth i b v))) :=
    funext fun v ↦ jetPrefix_one_eq_C' _ v
  rw [hpref, eval₂_C_comp_C']
  simp

private theorem slope4_eq_eval_pderiv_top4V_allDeg {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (f : Vertex 4 → K) :
    slope4 (polyFn P) f = eval f (pderiv top4V P) := by
  unfold slope4 polyFn
  have h1 := eval_update_of_degreeOf_le_one (hMA top4V) f 1
  linear_combination h1

/-- **All-degree mixed first-jet identity on the split-layer branch (`d ≤ 16`)**:
for ANY multiaffine `Consistent5 (polyFn P)` of arbitrary degree `d ≤ 16` over an infinite field
with `allDegDisc P = 0`, at every split-regular point `x : Fin 4 → K`:
`A₀(x) * G_v(Y) = G_{lagW3 n}(Y) * G_{update v n true}(X)` (`v n = false`). -/
theorem allDeg_mixed_first_jet_split [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0) {x : Fin 4 → K} (hreg : IsSplitRegular P x)
    (v : Vertex 4) (n : Fin 4) (hvn : v n = false) :
    eval x (allDegA P) * eval (splitProfY P x) (pderiv v P) =
      eval (splitProfY P x) (pderiv (lagW3 n) P) *
        eval (splitProfX P x) (pderiv (update v n true) P) := by
  rcases hreg with ⟨hα0, hα1, hA0x, hA1x⟩
  by_cases hv : weight v ≤ 2
  swap
  · obtain ⟨rfl, hupd⟩ := eq_lagW3_of_not_le_two' n v hvn hv
    rw [hupd, eval_pderiv_top4V_splitProfX hMA, mul_comm]
  let u : ℕ → K := fun k ↦
    match k with
    | 0 => x 0
    | 1 => x 1
    | 2 => x 2
    | 3 => x 3
    | 4 => x4Val P x
    | _ => x5Val P x
  have hupd_low (y : K) :
      update (LayeredBackground.lowerProfile u) top4V y =
        fun w ↦ (![x 0, x 1, x 2, x 3, y] : Fin 5 → K) (weightFin5 w) := by
    funext w
    by_cases hw : w = top4V
    · subst hw; simp
    · rw [update_of_ne hw]
      have hlt : weight w < 4 := Cube.CountingCompletion.weight_lt_of_ne_top w hw
      simp only [LayeredBackground.lowerProfile, hlt, ite_true]
      have hne4 : weightFin5 w ≠ 4 := fun h4 ↦ hw ((weightFin5_eq_four_iff w).mp h4)
      have hval : (weightFin5 w).val = weight w := rfl
      generalize hk : weightFin5 w = k at hne4 hval
      rw [← hval]
      fin_cases k <;> first | rfl | exact absurd rfl hne4
  have hl_eq : slope4 (polyFn P) (LayeredBackground.lowerProfile u) = eval x (allDegA P) := by
    have h0 : slope4 (polyFn P) (LayeredBackground.lowerProfile u) =
        eval (update (LayeredBackground.lowerProfile u) top4V 0) (pderiv top4V P) := by
      have hs := slope4_eq_eval_pderiv_top4V_allDeg hMA (update (LayeredBackground.lowerProfile u) top4V 0)
      simpa [slope4] using hs
    rw [h0, hupd_low 0, eval_pderiv_top4V_layer_allDeg hMA]
    exact congrArg (fun f ↦ eval f (allDegA P)) (funext fun i ↦ by fin_cases i <;> rfl)
  have hl : slope4 (polyFn P) (LayeredBackground.lowerProfile u) ≠ 0 := by rw [hl_eq]; exact hA0x
  have hsolve_low : solve4 (polyFn P) (LayeredBackground.lowerProfile u) = x4Val P x := by
    symm
    rw [← solve4_spec (multiAffine4_polyFn hMA) (LayeredBackground.lowerProfile u) hl]
    change eval (update (LayeredBackground.lowerProfile u) top4V (x4Val P x)) P = 0
    rw [hupd_low (x4Val P x), ← splitProfX_eq_weightFin5]
    exact eval_splitProfX_eq_zero hMA hΔ hα0
  have hupd_up (y : K) :
      update (LayeredBackground.upperProfile (polyFn P) u) top4V y =
        fun w ↦ (![x 1, x 2, x 3, x4Val P x, y] : Fin 5 → K) (weightFin5 w) := by
    funext w
    by_cases hw : w = top4V
    · subst hw; simp
    · rw [update_of_ne hw]
      have hne4 : weightFin5 w ≠ 4 := fun h4 ↦ hw ((weightFin5_eq_four_iff w).mp h4)
      have hval : (weightFin5 w).val = weight w := rfl
      simp only [LayeredBackground.upperProfile, hsolve_low]
      generalize hk : weightFin5 w = k at hne4 hval
      rw [← hval]
      fin_cases k <;> first | rfl | exact absurd rfl hne4
  have hu_eq : slope4 (polyFn P) (LayeredBackground.upperProfile (polyFn P) u) =
      eval (shift4Val P x) (allDegA P) := by
    have h0 : slope4 (polyFn P) (LayeredBackground.upperProfile (polyFn P) u) =
        eval (update (LayeredBackground.upperProfile (polyFn P) u) top4V 0) (pderiv top4V P) := by
      have hs := slope4_eq_eval_pderiv_top4V_allDeg hMA
        (update (LayeredBackground.upperProfile (polyFn P) u) top4V 0)
      simpa [slope4] using hs
    rw [h0, hupd_up 0, eval_pderiv_top4V_layer_allDeg hMA]
    exact congrArg (fun f ↦ eval f (allDegA P)) (funext fun i ↦ by fin_cases i <;> rfl)
  have hu : slope4 (polyFn P) (LayeredBackground.upperProfile (polyFn P) u) ≠ 0 := by
    rw [hu_eq]; exact hA1x
  have hsolve_up : solve4 (polyFn P) (LayeredBackground.upperProfile (polyFn P) u) = x5Val P x := by
    symm
    rw [← solve4_spec (multiAffine4_polyFn hMA) (LayeredBackground.upperProfile (polyFn P) u) hu]
    change eval (update (LayeredBackground.upperProfile (polyFn P) u) top4V (x5Val P x)) P = 0
    rw [hupd_up (x5Val P x), ← splitProfY_eq_weightFin5]
    exact eval_splitProfY_eq_zero hMA hΔ hα1
  let bg : Vertex 5 → K := fill4 (polyFn P) (LayeredBackground.initial u)
  have hbg_low (j : Fin 5) : (fun w ↦ bg (Fin.insertNth j false w)) = splitProfX P x := by
    have hface := lowerFace_eq (a := LayeredBackground.initial u)
      (fill4_extends (polyFn P) (LayeredBackground.initial u)) j
    have htop_val : fill4 (polyFn P) (LayeredBackground.initial u) (Fin.insertNth j false top4V) =
        x4Val P x := by
      have hne : (Fin.insertNth j false top4V : Vertex 5) ≠ top5V := fun h5 ↦ by
        have := (insertNth_eq_top5_iff j false top4V).mp h5; exact Bool.noConfusion this.1
      simp only [fill4, update_of_ne hne, ext1_lowerTop, lowerVal4,
        LayeredBackground.lower4_initial, hsolve_low]
    change (fun w ↦ fill4 (polyFn P) (LayeredBackground.initial u) (Fin.insertNth j false w)) = _
    rw [hface, LayeredBackground.lower4_initial, htop_val, hupd_low (x4Val P x), ← splitProfX_eq_weightFin5]
  have hbg_up (i : Fin 5) : (fun w ↦ bg (Fin.insertNth i true w)) = splitProfY P x := by
    have hface := upperFace_eq (f := fill4 (polyFn P) (LayeredBackground.initial u))
      (Q := polyFn P) (a := LayeredBackground.initial u)
      (fun z hz ↦ by simp only [fill4, update_of_ne hz]) i
    have htop_val : fill4 (polyFn P) (LayeredBackground.initial u) top5V = x5Val P x := by
      simp only [fill4, update_self, top4, LayeredBackground.upper4_initial, hsolve_up]
    change (fun w ↦ fill4 (polyFn P) (LayeredBackground.initial u) (Fin.insertNth i true w)) = _
    rw [hface, LayeredBackground.upper4_initial, htop_val, hupd_up (x5Val P x), ← splitProfY_eq_weightFin5]
  let M : Cube.InitialVertex 4 :=
    ⟨Fin.insertNth n.castSucc true v, weight_insertNth_castSucc_lt' n v hv⟩
  let a : Cube.InitialData 4 (PowerSeries K) :=
    fun w ↦ PowerSeries.C (u (weight w.val)) + if w = M then PowerSeries.X else 0
  have ha : ∀ w : Cube.InitialVertex 4, PowerSeries.constantCoeff (a w) = u (weight w.val) := by
    intro w; by_cases hw : w = M <;> simp [a, hw]
  obtain ⟨x_ser, hx_init, _, hx_jet⟩ :=
    LayeredBackground.exists_jet_tower hMA hc u hl hu a ha
  let w_tan : Vertex 5 → K := fun z ↦ PowerSeries.coeff 1 (x_ser z)
  have hw_init (z : Vertex 5) (hz : weight z < 4) : w_tan z = if z = M.val then 1 else 0 := by
    have h1 := congrArg (PowerSeries.coeff 1) (hx_init ⟨z, hz⟩)
    change w_tan z = PowerSeries.coeff 1 (a ⟨z, hz⟩) at h1
    rw [h1]
    by_cases hzm : z = M.val
    · have heq : (⟨z, hz⟩ : Cube.InitialVertex 4) = M := Subtype.ext hzm
      simp [a, hzm, PowerSeries.coeff_X]
    · have hne : (⟨z, hz⟩ : Cube.InitialVertex 4) ≠ M := fun heq ↦ hzm (congrArg Subtype.val heq)
      simp [a, hne, hzm]
  have hjet_low (j : Fin 5) :
      ∑ w : Vertex 4, eval (splitProfX P x) (pderiv w P) * w_tan (Fin.insertNth j false w) = 0 := by
    have h1 := hx_jet 1 zero_lt_one j false
    rw [faceJetForcing_one_eq_zero', zero_add] at h1
    simpa only [bg, hbg_low j] using h1
  have hjet_up (i : Fin 5) :
      ∑ w : Vertex 4, eval (splitProfY P x) (pderiv w P) * w_tan (Fin.insertNth i true w) = 0 := by
    have h1 := hx_jet 1 zero_lt_one i true
    rw [faceJetForcing_one_eq_zero', zero_add] at h1
    simpa only [bg, hbg_up i] using h1
  have hw_low_castSucc : w_tan (Fin.insertNth n.castSucc false top4V) = 0 := by
    have h1 := hjet_low n.castSucc
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V), eval_pderiv_top4V_splitProfX hMA] at h1
    have hrest :
        ∑ w ∈ Finset.univ.erase top4V,
          eval (splitProfX P x) (pderiv w P) * w_tan (Fin.insertNth n.castSucc false w) = 0 := by
      apply Finset.sum_eq_zero
      intro w hw
      have hlt := lower4_of_ne_top n.castSucc (Finset.ne_of_mem_erase hw)
      rw [hw_init _ hlt, ite_eq_right (insertNth_castSucc_false_ne' n v w), mul_zero]
    rw [hrest, add_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left hA0x
  have hw_low_succ :
      eval x (allDegA P) * w_tan (Fin.insertNth n.succ false top4V) +
        eval (splitProfX P x) (pderiv (update v n true) P) = 0 := by
    have h1 := hjet_low n.succ
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V), eval_pderiv_top4V_splitProfX hMA] at h1
    have hrest :
        ∑ w ∈ Finset.univ.erase top4V,
          eval (splitProfX P x) (pderiv w P) * w_tan (Fin.insertNth n.succ false w) =
        eval (splitProfX P x) (pderiv (update v n true) P) := by
      rw [Finset.sum_eq_single (update v n true)]
      · have hlt := lower4_of_ne_top n.succ (update_true_ne_top4V' n v hv)
        rw [hw_init _ hlt, ite_eq_left ((insertNth_succ_false_eq' n v (update v n true) hvn).mpr rfl),
          mul_one]
      · intro w hw hne
        have hlt := lower4_of_ne_top n.succ (Finset.ne_of_mem_erase hw)
        rw [hw_init _ hlt, ite_eq_right (mt (insertNth_succ_false_eq' n v w hvn).mp hne), mul_zero]
      · intro hnot
        exact absurd (Finset.mem_erase.mpr ⟨update_true_ne_top4V' n v hv, Finset.mem_univ _⟩) hnot
    rw [hrest] at h1
    exact h1
  have hdiff_sum :
      ∑ w : Vertex 4,
        eval (splitProfY P x) (pderiv w P) *
          (w_tan (Fin.insertNth n.castSucc true w) - w_tan (Fin.insertNth n.succ true w)) = 0 := by
    have hsub := sub_eq_zero.mpr ((hjet_up n.castSucc).trans (hjet_up n.succ).symm)
    rw [← Finset.sum_sub_distrib] at hsub
    simpa only [mul_sub] using hsub
  have hpt (w : Vertex 4) :
      w_tan (Fin.insertNth n.castSucc true w) - w_tan (Fin.insertNth n.succ true w) =
        (if w = v then 1 else 0) +
          (if w = lagW3 n then w_tan (Fin.insertNth n.succ false top4V) else 0) := by
    by_cases hw_top : w = top4V
    · subst hw_top
      have h1 : (Fin.insertNth n.castSucc true top4V : Vertex 5) = top5V :=
        (insertNth_eq_top5_iff n.castSucc true top4V).mpr ⟨rfl, rfl⟩
      have h2 : (Fin.insertNth n.succ true top4V : Vertex 5) = top5V :=
        (insertNth_eq_top5_iff n.succ true top4V).mpr ⟨rfl, rfl⟩
      have hv_ne : top4V ≠ v := fun hEq ↦ by
        have h4 : weight top4V = 4 := by decide
        rw [hEq] at h4; omega
      rw [h1, h2, sub_self, ite_eq_right hv_ne, ite_eq_right (top4V_ne_lagW3' n), add_zero]
    · by_cases hw_lag : w = lagW3 n
      · subst hw_lag
        have hne_v : lagW3 n ≠ v := (ne_lagW3_of_weight_le_two' n v hv).symm
        rw [lagW3_castSucc_eq', lagW3_succ_eq', hw_low_castSucc, sub_zero,
          ite_eq_right hne_v, ite_eq_left rfl, zero_add]
      · rw [ite_eq_right hw_lag, add_zero]
        by_cases hw3 : weight w = 3
        · have hne_v : w ≠ v := fun hEq ↦ by rw [hEq] at hw3; omega
          rw [insertNth_eq_of_weight_three_ne_lagW3' n w hw3 hw_lag, sub_self, ite_eq_right hne_v]
        · have hw_le2 : weight w ≤ 2 := by
            have hlt4 := Cube.CountingCompletion.weight_lt_of_ne_top w hw_top; omega
          have hlt1 : weight (Fin.insertNth n.castSucc true w : Vertex 5) < 4 := by
            rw [Cube.CountingCompletion.weight_insertNth]; simp; omega
          have hlt2 : weight (Fin.insertNth n.succ true w : Vertex 5) < 4 := by
            rw [Cube.CountingCompletion.weight_insertNth]; simp; omega
          rw [hw_init _ hlt1, hw_init _ hlt2,
            ite_eq_right (insertNth_succ_true_ne' n v w hvn), sub_zero]
          exact if_congr (insertNth_castSucc_true_eq_iff' n v w) rfl rfl
  simp only [hpt, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hdiff_sum
  linear_combination eval x (allDegA P) * hdiff_sum -
    eval (splitProfY P x) (pderiv (lagW3 n) P) * hw_low_succ

end SplitSetupAllDeg

/-! ## Cleared-denominator polynomial identities, strict facet collapse, and constant-`φ` theorem -/

section FacetCollapseAllDeg

variable {K : Type*} [Field K]

/-- Cleared-denominator numerator in `R4 K = MvPolynomial (Fin 4) K` for any `MvPolynomial (Fin 5) K`
evaluated at `(X 0, X 1, X 2, X 3, -β/α)`:
`clearX4 α β F = α^N * F(X 0, X 1, X 2, X 3, -β/α)` where `N = F.totalDegree`. -/
def clearX4 (α β : MvPolynomial (Fin 3) K) (F : MvPolynomial (Fin 5) K) :
    MvPolynomial (Fin 4) K :=
  let α4 : MvPolynomial (Fin 4) K := rename Fin.succ α
  let β4 : MvPolynomial (Fin 4) K := rename Fin.succ β
  ∑ m ∈ F.support,
    C (F.coeff m) * (X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2 * X 3 ^ m 3 *
      (-β4) ^ m 4 * α4 ^ (F.totalDegree - m 4))

theorem eval_clearX4 (α β : MvPolynomial (Fin 3) K) (F : MvPolynomial (Fin 5) K)
    (x : Fin 4 → K) (hα : eval (midTriple x) α ≠ 0) :
    eval x (clearX4 α β F) =
      eval (midTriple x) α ^ F.totalDegree *
        eval ![x 0, x 1, x 2, x 3, -(eval (midTriple x) β) / eval (midTriple x) α] F := by
  classical
  have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by
    funext i; fin_cases i <;> rfl
  have hfas : F = ∑ m ∈ F.support, monomial m (F.coeff m) := F.as_sum
  conv_rhs => arg 2; rw [hfas]
  simp only [clearX4, map_sum, map_mul, eval_C, map_pow, map_neg, eval_X, eval_rename, hmid,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [eval_monomial, Finsupp.prod_fintype m _ (fun _ ↦ pow_zero _), Fin.prod_univ_five]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons]
  have hm4 : m 4 ≤ F.totalDegree := by
    calc m 4 ≤ m.sum (fun _ e ↦ e) := by
          by_cases h4 : (4 : Fin 5) ∈ m.support
          · exact Finset.single_le_sum (f := fun u ↦ m u) (fun _ _ ↦ Nat.zero_le _) h4
          · simp [Finsupp.notMem_support_iff.mp h4]
      _ ≤ F.totalDegree := le_totalDegree hm
  have hpow : eval (midTriple x) α ^ F.totalDegree *
      (-(eval (midTriple x) β) / eval (midTriple x) α) ^ m 4 =
      (-eval (midTriple x) β) ^ m 4 * eval (midTriple x) α ^ (F.totalDegree - m 4) := by
    rw [div_pow]
    have hsplit : eval (midTriple x) α ^ F.totalDegree =
        eval (midTriple x) α ^ (F.totalDegree - m 4) * eval (midTriple x) α ^ m 4 := by
      rw [← pow_add, Nat.sub_add_cancel hm4]
    rw [hsplit]
    have hαm : eval (midTriple x) α ^ m 4 ≠ 0 := pow_ne_zero _ hα
    field_simp [hαm]
  linear_combination (F.coeff m * x 0 ^ m 0 * x 1 ^ m 1 * x 2 ^ m 2 * x 3 ^ m 3) * hpow.symm

/-- Cleared-denominator polynomial for `α(x₂, x₃, x₄)` in `K[x₁, x₂, x₃]` (embedded in `Fin 4`). -/
def clearedAlpha1 (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 4) K :=
  clearX4 (allDegAlpha P) (allDegBeta P) (rename (fun i : Fin 3 ↦ (⟨i.val + 2, by omega⟩ : Fin 5)) (allDegAlpha P))

theorem eval_clearedAlpha1 (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (hα : eval (midTriple x) (allDegAlpha P) ≠ 0) :
    eval x (clearedAlpha1 P) =
      eval (midTriple x) (allDegAlpha P) ^
        (rename (fun i : Fin 3 ↦ (⟨i.val + 2, by omega⟩ : Fin 5)) (allDegAlpha P)).totalDegree *
      eval (midTriple (shift4Val P x)) (allDegAlpha P) := by
  unfold clearedAlpha1
  rw [eval_clearX4 _ _ _ x hα, eval_rename]
  exact congrArg (_ * ·) (congrArg (fun f ↦ eval f (allDegAlpha P)) (funext fun i ↦ by fin_cases i <;> rfl))

/-- Cleared-denominator polynomial for `A₁ = A(x₁, x₂, x₃, x₄)` in `MvPolynomial (Fin 4) K`. -/
def clearedA1 (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 4) K :=
  clearX4 (allDegAlpha P) (allDegBeta P) (rename Fin.succ (allDegA P))

theorem eval_clearedA1 (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (hα : eval (midTriple x) (allDegAlpha P) ≠ 0) :
    eval x (clearedA1 P) =
      eval (midTriple x) (allDegAlpha P) ^ (rename Fin.succ (allDegA P)).totalDegree *
      eval (shift4Val P x) (allDegA P) := by
  unfold clearedA1
  rw [eval_clearX4 _ _ _ x hα, eval_rename]
  exact congrArg (_ * ·) (congrArg (fun f ↦ eval f (allDegA P)) (funext fun i ↦ by fin_cases i <;> rfl))

/-- Cleared-denominator polynomial for `G_v(X) = (∂_v P)(x₀, x₁, x₂, x₃, x₄)` in `Fin 4`. -/
def clearedGradX (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) : MvPolynomial (Fin 4) K :=
  clearX4 (allDegAlpha P) (allDegBeta P) (allDegLayerGrad P v)

theorem eval_clearedGradX (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) (x : Fin 4 → K)
    (hα : eval (midTriple x) (allDegAlpha P) ≠ 0) :
    eval x (clearedGradX P v) =
      eval (midTriple x) (allDegAlpha P) ^ (allDegLayerGrad P v).totalDegree *
      eval (splitProfX P x) (pderiv v P) := by
  unfold clearedGradX
  rw [eval_clearX4 _ _ _ x hα, eval_allDegLayerGrad]
  exact congrArg (_ * ·) (congrArg (fun f ↦ eval f (pderiv v P)) (splitProfX_eq_weightFin5 P x).symm)

/-- The combined split-regularity locus polynomial in `MvPolynomial (Fin 4) K`:
`eval x (splitRegPoly P) ≠ 0 ↔ IsSplitRegular P x`! -/
def splitRegPoly (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 4) K :=
  rename Fin.succ (allDegAlpha P) * clearedAlpha1 P * allDegA P * clearedA1 P

theorem eval_splitRegPoly_ne_zero_iff (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :
    eval x (splitRegPoly P) ≠ 0 ↔ IsSplitRegular P x := by
  have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by
    funext i; fin_cases i <;> rfl
  constructor
  · intro h
    simp only [splitRegPoly, map_mul, eval_rename, hmid] at h
    have hα0 : eval (midTriple x) (allDegAlpha P) ≠ 0 :=
      left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h))
    have hα1c : eval x (clearedAlpha1 P) ≠ 0 :=
      right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h))
    have hA0 : eval x (allDegA P) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul h)
    have hA1c : eval x (clearedA1 P) ≠ 0 := right_ne_zero_of_mul h
    rw [eval_clearedAlpha1 P x hα0] at hα1c
    rw [eval_clearedA1 P x hα0] at hA1c
    exact ⟨hα0, right_ne_zero_of_mul hα1c, hA0, right_ne_zero_of_mul hA1c⟩
  · rintro ⟨hα0, hα1, hA0, hA1⟩
    simp only [splitRegPoly, map_mul, eval_rename, hmid, eval_clearedAlpha1 P x hα0,
      eval_clearedA1 P x hα0]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hα0 (mul_ne_zero (pow_ne_zero _ hα0) hα1)) hA0)
      (mul_ne_zero (pow_ne_zero _ hα0) hA1)

/-- Cleared-denominator polynomial for `G_v(Y) = (∂_v P)(x₁, x₂, x₃, x₄, x₅)` in `Fin 4`:
using `clearedGradX P v` evaluated at `(x₁, x₂, x₃, x₄)` and cleared by `α(x₁,x₂,x₃)^N`! -/
def clearedGradY (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) : MvPolynomial (Fin 4) K :=
  clearX4 (allDegAlpha P) (allDegBeta P) (rename Fin.succ (clearedGradX P v))

theorem eval_clearedGradY (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) (x : Fin 4 → K)
    (hα0 : eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hα1 : eval (midTriple (shift4Val P x)) (allDegAlpha P) ≠ 0) :
    eval x (clearedGradY P v) =
      eval (midTriple x) (allDegAlpha P) ^ (rename Fin.succ (clearedGradX P v)).totalDegree *
      eval (midTriple (shift4Val P x)) (allDegAlpha P) ^ (allDegLayerGrad P v).totalDegree *
      eval (splitProfY P x) (pderiv v P) := by
  unfold clearedGradY
  rw [eval_clearX4 _ _ _ x hα0, eval_rename]
  have hvec : (![x 0, x 1, x 2, x 3, -(eval (midTriple x) (allDegBeta P)) /
      eval (midTriple x) (allDegAlpha P)] ∘ (Fin.succ : Fin 4 → Fin 5)) = shift4Val P x := by
    funext i; fin_cases i <;> rfl
  rw [hvec, eval_clearedGradX P v (shift4Val P x) hα1, ← splitProfY_eq_splitProfX_shift]
  ring

theorem clearedGradY_eq_zero_of_clearedGradX_eq_zero {P : MvPolynomial (Vertex 4) K} {v : Vertex 4}
    (h : clearedGradX P v = 0) : clearedGradY P v = 0 := by
  simp [clearedGradY, h, clearX4]

theorem clearedGradX_eq_zero_iff_eval_split [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hreg : splitRegPoly P ≠ 0) (v : Vertex 4) :
    clearedGradX P v = 0 ↔
      ∀ x : Fin 4 → K, IsSplitRegular P x → eval (splitProfX P x) (pderiv v P) = 0 := by
  constructor
  · intro h0 x hx
    have hev := congrArg (MvPolynomial.eval x) h0
    rw [eval_clearedGradX P v x hx.1, map_zero] at hev
    exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hx.1)
  · intro hall
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hreg fun x hx ↦ ?_
    have hsr := (eval_splitRegPoly_ne_zero_iff P x).mp hx
    rw [eval_clearedGradX P v x hsr.1, hall x hsr, mul_zero]

theorem clearedGradY_eq_zero_iff_eval_split [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hreg : splitRegPoly P ≠ 0) (v : Vertex 4) :
    clearedGradY P v = 0 ↔
      ∀ x : Fin 4 → K, IsSplitRegular P x → eval (splitProfY P x) (pderiv v P) = 0 := by
  constructor
  · intro h0 x hx
    have hev := congrArg (MvPolynomial.eval x) h0
    rw [eval_clearedGradY P v x hx.1 hx.2.1, map_zero] at hev
    exact (mul_eq_zero.mp hev).resolve_left
      (mul_ne_zero (pow_ne_zero _ hx.1) (pow_ne_zero _ hx.2.1))
  · intro hall
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hreg fun x hx ↦ ?_
    have hsr := (eval_splitRegPoly_ne_zero_iff P x).mp hx
    rw [eval_clearedGradY P v x hsr.1 hsr.2.1, hall x hsr, mul_zero]

/-- **All-degree Strict Facet-Collapse Theorem (Subcase II.3b, ALL degrees `d ≤ 16`)**:
for ANY multiaffine `Consistent5 (polyFn P)` polynomial of arbitrary degree `d ≤ 16` over an
infinite field `K` with `allDegDisc P = 0` and nonempty split-regular locus `splitRegPoly P ≠ 0`,
it is IMPOSSIBLE that all four weight-3 shifted derivatives `G_{lagW3 n}(Y)` are nonzero!
Consequently, there exists a coordinate direction `m₀ : Fin 4` such that **every** vertex `v`
on the opposite 3D facet `{v : v m₀ = false}` has vanishing shifted derivative `G_v(Y) = 0`
identically on the split-layer locus! -/
theorem allDeg_splitLayer_strict_facet_collapse [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0) (hreg : splitRegPoly P ≠ 0) :
    ∃ m₀ : Fin 4, ∀ v : Vertex 4, v m₀ = false → clearedGradY P v = 0 := by
  have hex_zero : ∃ m₀ : Fin 4, clearedGradY P (lagW3 m₀) = 0 := by
    by_contra hall
    push Not at hall
    -- Induct on `k = weight v` to show `clearedGradX P v = 0` for all `v : Vertex 4`!
    have hind : ∀ k : ℕ, ∀ v : Vertex 4, weight v = k → clearedGradX P v = 0 := by
      intro k
      induction k with
      | zero =>
        intro v hv
        have hv0 : v = bot4V := by revert v hv; decide
        subst hv0
        exact (clearedGradX_eq_zero_iff_eval_split hreg bot4V).mpr
          fun x hx ↦ eval_pderiv_bot4V_splitProfX_eq_zero hMA hx.1
      | succ k ih =>
        intro v hv
        have hne : ∃ n : Fin 4, v n = true := by
          by_contra hnone
          push Not at hnone
          have hv0 : v = bot4V := by
            funext i; cases hvi : v i
            · rfl
            · exact absurd hvi (hnone i)
          rw [hv0] at hv
          have h0 : weight bot4V = 0 := by decide
          omega
        obtain ⟨n, hvn⟩ := hne
        let u : Vertex 4 := update v n false
        have hun : u n = false := by simp [u]
        have hupd : update u n true = v := by
          funext i; by_cases hi : i = n
          · subst hi; simp [u, hvn]
          · simp [u, hi]
        have hu_wt : weight u = k := by
          have hstep : weight v = weight u + 1 := by
            unfold weight u
            have hfilt : (Finset.univ.filter fun i : Fin 4 ↦ v i = true) =
                insert n (Finset.univ.filter fun i : Fin 4 ↦ update v n false i = true) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
              by_cases hi : i = n
              · subst hi; simp [hvn]
              · simp [hi]
            have hnot : n ∉ Finset.univ.filter (fun i : Fin 4 ↦ update v n false i = true) := by
              simp
            rw [hfilt, Finset.card_insert_of_notMem hnot]
          omega
        have huX : clearedGradX P u = 0 := ih u hu_wt
        have huY : clearedGradY P u = 0 := clearedGradY_eq_zero_of_clearedGradX_eq_zero huX
        have hprod0 : clearedGradY P (lagW3 n) * clearedGradX P v = 0 := by
          refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hreg fun x hx ↦ ?_
          have hsr := (eval_splitRegPoly_ne_zero_iff P x).mp hx
          have hmix := allDeg_mixed_first_jet_split hMA hc hΔ hsr u n hun
          rw [hupd] at hmix
          have hGuY : eval (splitProfY P x) (pderiv u P) = 0 :=
            (clearedGradY_eq_zero_iff_eval_split hreg u).mp huY x hsr
          rw [hGuY, mul_zero] at hmix
          rw [map_mul, eval_clearedGradY P (lagW3 n) x hsr.1 hsr.2.1,
            eval_clearedGradX P v x hsr.1]
          linear_combination
            -(eval (midTriple x) (allDegAlpha P) ^
                (rename Fin.succ (clearedGradX P (lagW3 n))).totalDegree *
              eval (midTriple (shift4Val P x)) (allDegAlpha P) ^
                (allDegLayerGrad P (lagW3 n)).totalDegree *
              eval (midTriple x) (allDegAlpha P) ^ (allDegLayerGrad P v).totalDegree) * hmix
        exact (mul_eq_zero.mp hprod0).resolve_left (hall n)
    have htop0 : clearedGradX P top4V = 0 := hind 4 top4V (by decide)
    obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hreg
    have hsr := (eval_splitRegPoly_ne_zero_iff P x).mp hx
    have h0 := (clearedGradX_eq_zero_iff_eval_split hreg top4V).mp htop0 x hsr
    rw [eval_pderiv_top4V_splitProfX hMA] at h0
    exact hsr.2.2.1 h0
  obtain ⟨m₀, hm₀⟩ := hex_zero
  refine ⟨m₀, fun v hvm₀ ↦ ?_⟩
  refine (clearedGradY_eq_zero_iff_eval_split hreg v).mpr fun x hsr ↦ ?_
  have hmix := allDeg_mixed_first_jet_split hMA hc hΔ hsr v m₀ hvm₀
  have hlag0 : eval (splitProfY P x) (pderiv (lagW3 m₀) P) = 0 :=
    (clearedGradY_eq_zero_iff_eval_split hreg (lagW3 m₀)).mp hm₀ x hsr
  rw [hlag0, zero_mul] at hmix
  exact (mul_eq_zero.mp hmix).resolve_left hsr.2.2.1

/-- **Zero-active-set consequence (ALL degrees `d ≤ 16`)**:
if all four weight-3 shifted derivatives vanish (`∀ n, clearedGradY P (lagW3 n) = 0`), then
EVERY non-top shifted derivative `G_v(Y)` (`v ≠ top4V`) vanishes identically on the split-layer
locus! -/
theorem allDeg_splitLayer_all_nontop_zero_of_zero_N [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0) (hreg : splitRegPoly P ≠ 0)
    (hN0 : ∀ n : Fin 4, clearedGradY P (lagW3 n) = 0) :
    ∀ v : Vertex 4, v ≠ top4V → clearedGradY P v = 0 := by
  intro v hv
  have hex : ∃ n : Fin 4, v n = false := by
    by_contra hall
    push Not at hall
    apply hv
    funext i
    cases hvi : v i
    · exact absurd hvi (hall i)
    · rfl
  obtain ⟨n, hvn⟩ := hex
  refine (clearedGradY_eq_zero_iff_eval_split hreg v).mpr fun x hsr ↦ ?_
  have hmix := allDeg_mixed_first_jet_split hMA hc hΔ hsr v n hvn
  have hlag0 : eval (splitProfY P x) (pderiv (lagW3 n) P) = 0 :=
    (clearedGradY_eq_zero_iff_eval_split hreg (lagW3 n)).mp (hN0 n) x hsr
  rw [hlag0, zero_mul] at hmix
  exact (mul_eq_zero.mp hmix).resolve_left hsr.2.2.1

/-- **All-degree Subcase II.3b Master Trichotomy (`d ≤ 16`)**:
every `AllDegCandidate P` of arbitrary degree `d ≤ 16` over an infinite field `K` with
`allDegAlpha P ≠ 0` and `allDegDisc P = 0` satisfies ONE of three exhaustive structural regimes:
1. **(Pole collapse):** `clearedAlpha1 P = 0` (i.e. `α(x₂, x₃, φ(x₁, x₂, x₃)) = 0` identically);
2. **(All-degree 1-step shifted product):** `clearedAlpha1 P ≠ 0` and `clearedA1 P = 0`
   (i.e. `A(x₁, x₂, x₃, φ(x₁, x₂, x₃)) = 0` identically, so `x₄ = φ(x₁, x₂, x₃)` is inverted by
   `x₁ = ψ(x₂, x₃, x₄)`!);
3. **(Active strict facet collapse):** `splitRegPoly P ≠ 0`, and there exists `m₀ : Fin 4` such
   that `clearedGradY P v = 0` for ALL 8 vertices `v` on the opposite 3D facet `{v : v m₀ = false}`
   (and if all four `lagW3 n` vanish, then ALL 15 non-top shifted derivatives vanish!). -/
theorem allDeg_splitLayer_trichotomy [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0) :
    clearedAlpha1 P = 0 ∨
    (clearedAlpha1 P ≠ 0 ∧ clearedA1 P = 0) ∨
    (splitRegPoly P ≠ 0 ∧
      ∃ m₀ : Fin 4, ∀ v : Vertex 4, v m₀ = false → clearedGradY P v = 0) := by
  by_cases hα1 : clearedAlpha1 P = 0
  · exact Or.inl hα1
  by_cases hA1 : clearedA1 P = 0
  · exact Or.inr (Or.inl ⟨hα1, hA1⟩)
  right; right
  have hα4 : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha P) ≠ 0 := fun h0 ↦
    hα ((MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3)) (by simpa using h0))
  have hA0 : allDegA P ≠ 0 := by
    intro h0
    have hpd := congrArg (pderiv (0 : Fin 4)) h0
    have hnot0 (G : MvPolynomial (Fin 3) K) : pderiv (0 : Fin 4) (rename Fin.succ G) = 0 := by
      induction G using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i ih =>
        simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih]; simp
    simp only [allDegA, map_add, Derivation.leibniz, pderiv_X, smul_eq_mul, hnot0,
      Pi.single_eq_same, map_zero, mul_zero, mul_one, add_zero] at hpd
    exact hα4 hpd
  have hreg : splitRegPoly P ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hα4 hα1) hA0) hA1
  exact ⟨hreg, allDeg_splitLayer_strict_facet_collapse h.multiAffine h.consistent hΔ hreg⟩

end FacetCollapseAllDeg

end IntegrableSystems.BHCC.GlobalO1Branch2