module

public import IntegrableSystems.BHCC.GlobalO1Branch2.OneStepJetAllDeg
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# All-Degree World I Layer-Sum Identities & Rank-≥ 2 Full-Singular Factorization (`d ≤ 16`)

This module advances the arbitrary-degree (`d ≤ 16`) analysis of the unified 1-step shifted-product
branch (`allDegAlpha P ≠ 0 ∧ allDegDisc P = 0 ∧ clearedA1 P = 0 ∧ clearedB1 P = 0`, in particular
all of **World I** `wronskian0 P ≠ 0`):

1. **Exact Layer-Sum & Wronskian Identities (`WorldILayerSums`):**
   - `eval_pderiv_bot4V_splitProfX_eq_zero`: `g bot4V = 0` identically on the split layer;
   - `sum_layer_pderiv_splitProfX_eq_wronskian`: for EVERY `k : Fin 3`,
     `(α(midTriple x)) ^ 2 * ∑_{weightFin5 v = midToFin5 k} ∂_v P(splitProfX P x) =
       A(x) * (α ∂_k β - β ∂_k α)(midTriple x)`;
   - `sum_w1_g_ne_zero_of_wronskian0_ne_zero`: in World I (`wronskian0 P ≠ 0`), `∑ k, g (singV k) ≠ 0`
     at every generic `x`;
   - `wronskian2_eq_zero_of_all_w3_g_zero`: if all 4 weight-3 lower partials vanish on the split
     layer, then `wronskian2 P := α ∂_2 β - β ∂_2 α = 0` (`φ(x₁, x₂, x₃)` is independent of `x₃`).
2. **All-Degree Rank-≥ 2 Full-Singular & Order-`ε³` Quadratic Factorization (`AllDegRank2Factor`):**
   - `LFormK_eq_zero_w3_or_all_zero`: from `∀ i : Fin 5, LFormK g h i = 0`, evaluating on all 16
     `(q, q') ∈ Fin 4 × Fin 4` pairs via `coeff_LFormK_wStarInitK` forces EITHER
     `∀ q : Fin 4, g (lagW3 q) = 0` OR `∀ v ≠ top4V, h v = 0`!
   - `coeff_two_eval₂_PS_of_isMultiAffine_singular`: for ANY multiaffine `P` of degree `d ≤ 16`
     whose first partials all vanish at `f₀`, `PowerSeries.coeff 2 (eval₂ C f P)` equals the pure
     degree-2 multiaffine Hessian evaluation `eval (coeff 1 ∘ f) (hessPoly P f₀)` (zero `CharZero`
     or `1/2` needed, and ALL second-order lower corrections `z2_r` drop out identically!).
   - `allDeg_oneStep_rank2_fullSingular_and_factor`: in Rank ≥ 2 (`¬ ∃ L₀ s, ∀ i, L_i = C (s i) * L₀`),
     there exists `c : K` such that EITHER `∀ q, g (lagW3 q) = 0`, OR:
     (a) `Y_{-c} = oneStepProfY P x (-c)` is a **full singular point** of `P`
         (`∀ v : Vertex 4, eval (oneStepProfY P x (-c)) (pderiv v P) = 0`), AND
     (b) there exists a single homogeneous linear form `F ∈ K[InitialVertex 4]` such that
         `hessFormK P (oneStepProfY P x (-c)) g i = LFormK g h1 i * F` for ALL `i : Fin 5`!
3. **All-Degree Right-Inverse Divisibility (`AllDegRightInverseDivisibility`):**
   - `exists_rightInv_of_not_hasLeftKernelK`: whenever the `4 × 14` private block of `g` on face `i`
     has no nonzero left kernel (`¬ HasLeftKernelK g i`), the 15 linear forms `UFormK g i v`
     (`v ≠ top4V`) admit an exact `K`-linear right inverse;
   - `hessPoly_dvd_of_not_hasLeftKernelK`: consequently, if `¬ HasLeftKernelK g i`, the degree-2
     Taylor jet `hessPoly P (oneStepProfY P x (-c))` is **divisible in `K[Vertex 4]` by the linear
     form `A1_Y(X) = ∑_{v ≠ top4V} C (h1 v) * X v`**, with a quotient `F̃(X) = ∑_{v ≠ top4V} C (f v) * X v`
     satisfying `LFormK g f j = F` for every face `j : Fin 5` with `LFormK g h1 j ≠ 0`!
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1

/-! ## 1. Exact Layer-Sum & Wronskian Identities on `splitProfX` -/

section WorldILayerSums

variable {K : Type*} [Field K]

/-- The `x₃`-Wronskian `W₂(P) := α ∂₂ β - β ∂₂ α` in `K[Fin 3]`. -/
def wronskian2 (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 3) K :=
  allDegAlpha P * pderiv 2 (allDegBeta P) - allDegBeta P * pderiv 2 (allDegAlpha P)

/-- **Unified Exact Layer-Sum Wronskian Identity (ALL degrees `d ≤ 16`, `k : Fin 3`):**
`(α(midTriple x)) ^ 2 * ∑_{weightFin5 v = midToFin5 k} ∂_v P(splitProfX P x) =
  A(x) * (α ∂_k β - β ∂_k α)(midTriple x)`. -/
theorem sum_layer_pderiv_splitProfX_eq_wronskian {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0)
    (k : Fin 3) {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha P) ≠ 0) :
    (eval (midTriple x) (allDegAlpha P)) ^ 2 *
        (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = midToFin5 k),
          eval (splitProfX P x) (pderiv v P)) =
      eval x (allDegA P) *
        eval (midTriple x)
          (allDegAlpha P * pderiv k (allDegBeta P) - allDegBeta P * pderiv k (allDegAlpha P)) := by
  let y : Fin 5 → K := ![x 0, x 1, x 2, x 3, x4Val P x]
  have hy_mid : (y ∘ midToFin5) = midTriple x := by funext i; fin_cases i <;> rfl
  have hsum_eq : (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = midToFin5 k),
      eval (splitProfX P x) (pderiv v P)) = eval y (pderiv (midToFin5 k) (layerPoly P)) := by
    rw [pderiv_midToFin5_layerPoly, map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [eval_allDegLayerGrad, splitProfX_eq_weightFin5]
  rw [hsum_eq]
  have hpd_ren (G : MvPolynomial (Fin 3) K) :
      pderiv (midToFin5 k) (rename midToFin5 G) = rename midToFin5 (pderiv k G) := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p j ih =>
      simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih]
      have hinj : Function.Injective midToFin5 := fun a b h ↦ by
        fin_cases a <;> fin_cases b <;> simp [midToFin5] at h ⊢
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : midToFin5 j ≠ midToFin5 k := fun h ↦ hjk (hinj h)
        simp [Pi.single_eq_of_ne hjk, Pi.single_eq_of_ne hne]
  have hne0 : (0 : Fin 5) ≠ midToFin5 k := by fin_cases k <;> decide
  have hne4 : (4 : Fin 5) ≠ midToFin5 k := by fin_cases k <;> decide
  have hpd_exp : eval y (pderiv (midToFin5 k) (layerPoly P)) =
      eval (midTriple x) (pderiv k (allDegAlpha P)) * x 0 * x4Val P x +
      eval (midTriple x) (pderiv k (allDegBeta P)) * x 0 +
      eval (midTriple x) (pderiv k (allDegGamma P)) * x4Val P x +
      eval (midTriple x) (pderiv k (allDegDelta P)) := by
    rw [layerPoly_eq_allDegDecomp hMA]
    simp only [map_add, Derivation.leibniz, hpd_ren, pderiv_X, Pi.single_eq_of_ne hne0,
      Pi.single_eq_of_ne hne4, smul_eq_mul, mul_zero, zero_add, map_mul, eval_rename,
      eval_X, hy_mid]
    have hy0 : y 0 = x 0 := rfl
    have hy4 : y 4 = x4Val P x := rfl
    rw [hy0, hy4]; ring
  have hdisc_d :
      eval (midTriple x) (pderiv k (allDegAlpha P)) * eval (midTriple x) (allDegDelta P) +
        eval (midTriple x) (allDegAlpha P) * eval (midTriple x) (pderiv k (allDegDelta P)) -
      (eval (midTriple x) (pderiv k (allDegBeta P)) * eval (midTriple x) (allDegGamma P) +
        eval (midTriple x) (allDegBeta P) * eval (midTriple x) (pderiv k (allDegGamma P))) = 0 := by
    have h0 := congrArg (MvPolynomial.eval (midTriple x) ∘ pderiv k) hΔ
    simp only [Function.comp_apply, allDegDisc, map_sub, Derivation.leibniz, smul_eq_mul,
      map_add, map_mul, map_zero] at h0
    linear_combination h0
  have hdisc0 :
      eval (midTriple x) (allDegAlpha P) * eval (midTriple x) (allDegDelta P) -
        eval (midTriple x) (allDegBeta P) * eval (midTriple x) (allDegGamma P) = 0 := by
    have h0 := congrArg (MvPolynomial.eval (midTriple x)) hΔ
    simpa [allDegDisc] using h0
  have hx4 : eval (midTriple x) (allDegAlpha P) * x4Val P x + eval (midTriple x) (allDegBeta P) = 0 := by
    unfold x4Val; field_simp [hα]; ring
  have hA_exp : eval x (allDegA P) =
      eval (midTriple x) (allDegAlpha P) * x 0 + eval (midTriple x) (allDegGamma P) := by
    have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
    simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hmid]
  rw [hpd_exp, hA_exp]
  simp only [map_sub, map_mul]
  linear_combination
    eval (midTriple x) (allDegAlpha P) * hdisc_d +
    (eval (midTriple x) (pderiv k (allDegAlpha P)) * x 0 +
      eval (midTriple x) (pderiv k (allDegGamma P))) * eval (midTriple x) (allDegAlpha P) * hx4 -
    eval (midTriple x) (pderiv k (allDegAlpha P)) * hdisc0

/-- **Exact Weight-1 Layer Sum (`singV` sum ↔ `wronskian0 P`):** -/
theorem sum_w1_pderiv_splitProfX_eq_wronskian0 {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha P) ≠ 0) :
    (eval (midTriple x) (allDegAlpha P)) ^ 2 *
        (∑ k : Fin 4, eval (splitProfX P x) (pderiv (singV k) P)) =
      eval x (allDegA P) * eval (midTriple x) (wronskian0 P) := by
  have hfilt : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = midToFin5 0) =
      Finset.univ.image singV := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    revert v; decide
  have hinj : ∀ a ∈ (Finset.univ : Finset (Fin 4)), ∀ b ∈ (Finset.univ : Finset (Fin 4)),
      singV a = singV b → a = b := fun a _ b _ h ↦ by revert a b h; decide
  have h1 := sum_layer_pderiv_splitProfX_eq_wronskian hMA hΔ 0 hα
  rwa [hfilt, Finset.sum_image hinj] at h1

/-- **Exact Weight-3 Layer Sum (`lagW3` sum ↔ `wronskian2 P`):** -/
theorem sum_w3_pderiv_splitProfX_eq_wronskian2 {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha P) ≠ 0) :
    (eval (midTriple x) (allDegAlpha P)) ^ 2 *
        (∑ q : Fin 4, eval (splitProfX P x) (pderiv (lagW3 q) P)) =
      eval x (allDegA P) * eval (midTriple x) (wronskian2 P) := by
  have hfilt : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = midToFin5 2) =
      Finset.univ.image lagW3 := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    revert v; decide
  have hinj : ∀ a ∈ (Finset.univ : Finset (Fin 4)), ∀ b ∈ (Finset.univ : Finset (Fin 4)),
      lagW3 a = lagW3 b → a = b := fun a _ b _ h ↦ by revert a b h; decide
  have h1 := sum_layer_pderiv_splitProfX_eq_wronskian hMA hΔ 2 hα
  rwa [hfilt, Finset.sum_image hinj] at h1

/-- **World I Weight-1 Nonvanishing:** whenever `α(midTriple x) ≠ 0`, `A(x) ≠ 0`, and
`W₀(midTriple x) ≠ 0`, the sum of the 4 normalized weight-1 lower gradients is NONZERO! -/
theorem sum_w1_g_ne_zero_of_wronskian0_ne_zero {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hA : eval x (allDegA P) ≠ 0) (hW0 : eval (midTriple x) (wronskian0 P) ≠ 0) :
    (∑ k : Fin 4, eval (splitProfX P x) (pderiv (singV k) P) / eval x (allDegA P)) ≠ 0 := by
  intro h0
  have hsum0 : (∑ k : Fin 4, eval (splitProfX P x) (pderiv (singV k) P)) = 0 := by
    have h1 : (∑ k : Fin 4, eval (splitProfX P x) (pderiv (singV k) P)) / eval x (allDegA P) = 0 := by
      rw [Finset.sum_div]; exact h0
    exact (div_eq_zero_iff.mp h1).resolve_right hA
  have hw := sum_w1_pderiv_splitProfX_eq_wronskian0 hMA hΔ hα
  rw [hsum0, mul_zero] at hw
  exact mul_ne_zero hA hW0 hw.symm

/-- **Weight-3 Vanishing Forces `W₂(P) = 0` (`φ` independent of `x₃`):** -/
theorem wronskian2_eq_zero_of_all_w3_g_zero {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hΔ : allDegDisc P = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hA : eval x (allDegA P) ≠ 0)
    (hw3 : ∀ q : Fin 4, eval (splitProfX P x) (pderiv (lagW3 q) P) / eval x (allDegA P) = 0) :
    eval (midTriple x) (wronskian2 P) = 0 := by
  have hsum0 : (∑ q : Fin 4, eval (splitProfX P x) (pderiv (lagW3 q) P)) = 0 := by
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    exact (div_eq_zero_iff.mp (hw3 q)).resolve_right hA
  have hw := sum_w3_pderiv_splitProfX_eq_wronskian2 hMA hΔ hα
  rw [hsum0, mul_zero] at hw
  exact (mul_eq_zero.mp hw.symm).resolve_left hA

end WorldILayerSums

/-! ## 2. All-Degree Rank-≥ 2 Full-Singular Dichotomy & Pure-Hessian Factorization -/

section AllDegRank2Factor

variable {K : Type*} [Field K]

private theorem exists_ab_of_qq' (q q' : Fin 4) :
    ∃ a : Fin 5, (a.succAbove q).succAbove q' = a := by
  revert q q'; decide

private theorem weight_insertNth_true_lt4 (i : Fin 5) {v : Vertex 4} (hv : weight v ≤ 2) :
    weight (Fin.insertNth i true v : Vertex 5) < 4 := by
  have hw : weight (Fin.insertNth i true v : Vertex 5) = weight v + 1 := by revert i v; decide
  omega

private theorem insertNth_true_inj (i : Fin 5) {v₁ v₂ : Vertex 4}
    (h : (Fin.insertNth i true v₁ : Vertex 5) = Fin.insertNth i true v₂) : v₁ = v₂ := by
  have := congrArg (Fin.removeNth i) h
  simpa using this

/-- **All-Degree `wStar` Collapse Dichotomy (`LFormK g h i = 0` for all `i : Fin 5`):**
if ALL FIVE linear forms `LFormK g h i` vanish, then EITHER all four weight-3 entries of `g`
vanish (`∀ q, g (lagW3 q) = 0`), OR ALL 15 entries of `h` vanish (`∀ v ≠ top4V, h v = 0`)! -/
theorem LFormK_eq_zero_w3_or_all_zero (g h : Vertex 4 → K)
    (hL0 : ∀ i : Fin 5, LFormK g h i = 0) :
    (∀ q : Fin 4, g (lagW3 q) = 0) ∨ (∀ v : Vertex 4, v ≠ top4V → h v = 0) := by
  classical
  have hprod0 (q q' : Fin 4) : g (lagW3 q') * h (lagW3 q) = 0 := by
    obtain ⟨a, ha⟩ := exists_ab_of_qq' q q'
    have hc := coeff_LFormK_wStarInitK g h a q q' ha
    rw [hL0 a] at hc
    simp only [AddMonoidAlgebra.coeff_zero] at hc
    have h0 : -g (lagW3 q') * h (lagW3 q) = 0 := hc.symm
    linear_combination -h0
  by_cases hg0 : ∀ q' : Fin 4, g (lagW3 q') = 0
  · exact Or.inl hg0
  · right
    push Not at hg0
    obtain ⟨q₀', hq₀'⟩ := hg0
    have hw3_zero : ∀ q : Fin 4, h (lagW3 q) = 0 := fun q ↦
      (mul_eq_zero.mp (hprod0 q q₀')).resolve_left hq₀'
    intro v hvt
    have hle := Cube.CountingCompletion.weight_le v
    have hne4 : weight v ≠ 4 := fun h4 ↦ hvt ((Cube.CountingCompletion.weight_eq_dimension v).mp h4)
    by_cases hw3 : weight v = 3
    · have hex_q : ∃ q : Fin 4, v = lagW3 q := by revert v hw3; decide
      obtain ⟨q, rfl⟩ := hex_q
      exact hw3_zero q
    · have hw2 : weight v ≤ 2 := by omega
      let M₀ : Cube.InitialVertex 4 := ⟨Fin.insertNth 0 true v, weight_insertNth_true_lt4 0 hw2⟩
      have hev := congrArg (MvPolynomial.eval (Pi.single M₀ 1)) (hL0 0)
      rw [eval_LFormK, map_zero] at hev
      have hz0 : (∑ q : Fin 4, h (lagW3 q) *
          eval (Pi.single M₀ 1) (ZFormK g ((0 : Fin 5).succAbove q))) = 0 :=
        Finset.sum_eq_zero fun q _ ↦ by rw [hw3_zero q, zero_mul]
      rw [hz0, add_zero, Finset.sum_eq_single v] at hev
      · rw [dite_eq_left hw2] at hev
        have hMeq : (⟨Fin.insertNth 0 true v, _⟩ : Cube.InitialVertex 4) = M₀ := rfl
        rw [hMeq, Pi.single_eq_same, mul_one] at hev
        exact hev
      · intro w _ hwv
        split_ifs with hw2'
        · have hne : ∀ hlt : weight (Fin.insertNth 0 true w : Vertex 5) < 4,
              (⟨Fin.insertNth 0 true w, hlt⟩ : Cube.InitialVertex 4) ≠ M₀ := by
            intro _ heq
            exact hwv (insertNth_true_inj 0 (congrArg Subtype.val heq))
          rw [Pi.single_eq_of_ne (hne _), mul_zero]
        · rfl
      · intro hv'; exact absurd (Finset.mem_univ v) hv'

/-- Linear upper-face input form `UFormK g i v ∈ K[InitialVertex 4]` for `v : Vertex 4`. -/
def UFormK (g : Vertex 4 → K) (i : Fin 5) (v : Vertex 4) : MvPolynomial (Cube.InitialVertex 4) K :=
  if h : weight (Fin.insertNth i true v : Vertex 5) < 4 then
    X ⟨Fin.insertNth i true v, h⟩
  else if weight (Fin.insertNth i true v : Vertex 5) = 4 then
    ZFormK g (missCoord (Fin.insertNth i true v))
  else 0

theorem UFormK_isLinear (g : Vertex 4 → K) (i : Fin 5) (v : Vertex 4) :
    IsLinearInitForm (UFormK g i v) := by
  unfold UFormK
  split_ifs
  · simpa using isLinearInitForm_C_mul_X (1 : K) ⟨Fin.insertNth i true v, ‹_›⟩
  · exact ZFormK_isLinear g _
  · exact ⟨fun _ ↦ 0, by simp⟩

theorem LFormK_eq_sum_UFormK (g h : Vertex 4 → K) (i : Fin 5) :
    LFormK g h i = ∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
      C (h v) * UFormK g i v := by
  classical
  unfold LFormK
  have hpart : (Finset.univ : Finset (Vertex 4)).erase top4V =
      Finset.univ.filter (fun v : Vertex 4 ↦ weight v ≤ 2) ∪ Finset.univ.image lagW3 := by
    ext v; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, true_and, Finset.mem_image]
    revert v; decide
  have hdisj : Disjoint (Finset.univ.filter (fun v : Vertex 4 ↦ weight v ≤ 2))
      (Finset.univ.image lagW3) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    rw [Finset.mem_filter] at hv1; rw [Finset.mem_image] at hv2
    obtain ⟨q, _, rfl⟩ := hv2
    have hw3 : weight (lagW3 q) = 3 := by revert q; decide
    omega
  rw [hpart, Finset.sum_union hdisj]
  apply congrArg₂ (· + ·)
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with hv
    · unfold UFormK; rw [dite_eq_left (weight_insertNth_true_lt4 i hv)]
    · rfl
  · rw [Finset.sum_image (fun a _ b _ h ↦ by revert a b h; decide)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    congr 1; unfold UFormK
    have hw4 : weight (Fin.insertNth i true (lagW3 q) : Vertex 5) = 4 := by revert i q; decide
    have hmiss : missCoord (Fin.insertNth i true (lagW3 q) : Vertex 5) = i.succAbove q := by
      revert i q; decide
    rw [dite_eq_right (by omega), ite_eq_left hw4, hmiss]

/-- Strict linear order key on `Vertex 4` for unambiguous unordered pairs `u < v`. -/
def _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey (v : Vertex 4) : Fin 16 := Fintype.equivFin (Vertex 4) v

/-- **Multiaffine Degree-2 Taylor Jet Polynomial `hessPoly P y ∈ K[Vertex 4]`**
(on `Vertex 4 \ {top4V}`): `∑_{u < v, u,v ≠ top4V} (∂_u ∂_v P)(y) · X_u X_v`. -/
def hessPoly (P : MvPolynomial (Vertex 4) K) (y : Vertex 4 → K) : MvPolynomial (Vertex 4) K :=
  ∑ u ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
    ∑ v ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey u < _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey v),
      C (eval y (pderiv u (pderiv v P))) * X u * X v

/-- **Upper-Face Degree-2 Hessian Form `hessFormK P y g i ∈ K[InitialVertex 4]`**:
pullback of `hessPoly P y` along `UFormK g i`. -/
def hessFormK (P : MvPolynomial (Vertex 4) K) (y : Vertex 4 → K) (g : Vertex 4 → K) (i : Fin 5) :
    MvPolynomial (Cube.InitialVertex 4) K :=
  eval₂ C (UFormK g i) (hessPoly P y)

private theorem weight_insertNth_true_top4V (i : Fin 5) :
    weight (Fin.insertNth i true top4V : Vertex 5) = 5 := by
  revert i; decide

theorem hessFormK_isHomogQuad (P : MvPolynomial (Vertex 4) K) (y : Vertex 4 → K)
    (g : Vertex 4 → K) (i : Fin 5) :
    ∃ q : Cube.InitialVertex 4 → Cube.InitialVertex 4 → K,
      hessFormK P y g i = ∑ M : Cube.InitialVertex 4, ∑ N : Cube.InitialVertex 4,
        C (q M N) * X M * X N := by
  classical
  have hU := fun v ↦ UFormK_isLinear g i v
  choose c hc using hU
  let S1 : Finset (Vertex 4) := (Finset.univ : Finset (Vertex 4)).erase top4V
  let S2 : Vertex 4 → Finset (Vertex 4) := fun u ↦ S1.filter (fun v ↦ _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey u < _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey v)
  let hcoeff : Vertex 4 → Vertex 4 → K := fun u v ↦ MvPolynomial.eval y (pderiv u (pderiv v P))
  refine ⟨fun M N ↦ ∑ u ∈ S1, ∑ v ∈ S2 u, hcoeff u v * c u M * c v N, ?_⟩
  have hterm (u v : Vertex 4) :
      C (hcoeff u v) * UFormK g i u * UFormK g i v =
        ∑ M : Cube.InitialVertex 4, ∑ N : Cube.InitialVertex 4,
          C (hcoeff u v * c u M * c v N) * X M * X N := by
    rw [hc u, hc v]
    calc C (hcoeff u v) * (∑ M, C (c u M) * X M) * (∑ N, C (c v N) * X N)
        = (∑ M, C (hcoeff u v * c u M) * X M) * (∑ N, C (c v N) * X N) := by
            congr 1; rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun M _ ↦ by rw [← mul_assoc, ← map_mul]
      _ = ∑ M, (C (hcoeff u v * c u M) * X M) * (∑ N, C (c v N) * X N) :=
            Finset.sum_mul _ _ _
      _ = ∑ M, ∑ N, C (hcoeff u v * c u M * c v N) * X M * X N := by
            refine Finset.sum_congr rfl fun M _ ↦ ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun N _ ↦ by simp only [map_mul]; ring
  have hbase : hessFormK P y g i =
      ∑ u ∈ S1, ∑ v ∈ S2 u, C (hcoeff u v) * UFormK g i u * UFormK g i v := by
    unfold hessFormK hessPoly
    rw [eval₂_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [eval₂_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [eval₂_mul, eval₂_mul, eval₂_C, eval₂_X, eval₂_X]
  rw [hbase]
  simp_rw [hterm]
  have hswap :
      (∑ u ∈ S1, ∑ v ∈ S2 u, ∑ M : Cube.InitialVertex 4, ∑ N : Cube.InitialVertex 4,
        C (hcoeff u v * c u M * c v N) * X M * X N) =
      ∑ M : Cube.InitialVertex 4, ∑ N : Cube.InitialVertex 4, ∑ u ∈ S1, ∑ v ∈ S2 u,
        C (hcoeff u v * c u M * c v N) * X M * X N := by
    have hs1 : ∀ u ∈ S1,
        (∑ v ∈ S2 u, ∑ M : Cube.InitialVertex 4, ∑ N : Cube.InitialVertex 4,
          C (hcoeff u v * c u M * c v N) * X M * X N) =
        ∑ M : Cube.InitialVertex 4, ∑ N : Cube.InitialVertex 4, ∑ v ∈ S2 u,
          C (hcoeff u v * c u M * c v N) * X M * X N := by
      intro u _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun M _ ↦ Finset.sum_comm
    rw [Finset.sum_congr rfl hs1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun M _ ↦ Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun M _ ↦ Finset.sum_congr rfl fun N _ ↦ ?_
  simp only [map_sum, Finset.sum_mul]

/-- Exact `[t^2]` formula for a squarefree product `∏ v ∈ S, f v` in `PowerSeries K`
(zero `CharZero` or division by 2 required!). -/
private theorem coeff_two_prod_PS (S : Finset (Vertex 4)) (f : Vertex 4 → PowerSeries K) :
    PowerSeries.coeff 2 (∏ v ∈ S, f v) =
      (∑ v ∈ S, (∏ u ∈ S.erase v, PowerSeries.coeff 0 (f u)) * PowerSeries.coeff 2 (f v)) +
      (∑ v ∈ S, ∑ w ∈ S.filter (fun w ↦ _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey v < _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey w),
        (∏ u ∈ (S.erase v).erase w, PowerSeries.coeff 0 (f u)) *
          PowerSeries.coeff 1 (f v) * PowerSeries.coeff 1 (f w)) := by
  classical
  have hmul2 (F G : PowerSeries K) :
      PowerSeries.coeff 2 (F * G) =
        PowerSeries.coeff 0 F * PowerSeries.coeff 2 G +
        PowerSeries.coeff 1 F * PowerSeries.coeff 1 G +
        PowerSeries.coeff 2 F * PowerSeries.coeff 0 G := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
    simp; ring
  have hmul1 (F G : PowerSeries K) :
      PowerSeries.coeff 1 (F * G) =
        PowerSeries.coeff 0 F * PowerSeries.coeff 1 G +
        PowerSeries.coeff 1 F * PowerSeries.coeff 0 G := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ]
    simp
  have hc0 (T : Finset (Vertex 4)) :
      PowerSeries.coeff 0 (∏ v ∈ T, f v) = ∏ v ∈ T, PowerSeries.coeff 0 (f v) := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, map_prod]
  have hc1 (T : Finset (Vertex 4)) :
      PowerSeries.coeff 1 (∏ v ∈ T, f v) =
        ∑ v ∈ T, (∏ u ∈ T.erase v, PowerSeries.coeff 0 (f u)) * PowerSeries.coeff 1 (f v) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      rw [Finset.prod_insert ha, hmul1, hc0, ih, Finset.sum_insert ha, Finset.erase_insert ha]
      have hterm : (∑ v ∈ T, (∏ u ∈ (insert a T).erase v, PowerSeries.coeff 0 (f u)) *
          PowerSeries.coeff 1 (f v)) =
          PowerSeries.coeff 0 (f a) * ∑ v ∈ T, (∏ u ∈ T.erase v, PowerSeries.coeff 0 (f u)) *
            PowerSeries.coeff 1 (f v) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        have hav : a ≠ v := fun h ↦ ha (h ▸ hv)
        rw [Finset.erase_insert_of_ne hav, Finset.prod_insert (by simp [ha])]; ring
      rw [hterm]; ring
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, hmul2, hc0, hc1, ih]
    rw [Finset.sum_insert ha, Finset.erase_insert ha]
    have hlin : (∑ v ∈ S, (∏ u ∈ (insert a S).erase v, PowerSeries.coeff 0 (f u)) *
        PowerSeries.coeff 2 (f v)) =
        PowerSeries.coeff 0 (f a) * ∑ v ∈ S, (∏ u ∈ S.erase v, PowerSeries.coeff 0 (f u)) *
          PowerSeries.coeff 2 (f v) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hav : a ≠ v := fun h ↦ ha (h ▸ hv)
      rw [Finset.erase_insert_of_ne hav, Finset.prod_insert (by simp [ha])]; ring
    rw [hlin, Finset.sum_insert ha]
    have hfilt_a : (insert a S).filter (fun w ↦ _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey a < _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey w) =
        S.filter (fun w ↦ _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey a < _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey w) := by
      ext w; simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hw, hlt⟩
        · exact absurd hlt (lt_irrefl _)
        · exact ⟨hw, hlt⟩
      · rintro ⟨hw, hlt⟩; exact ⟨Or.inr hw, hlt⟩
    rw [hfilt_a, Finset.erase_insert ha]
    have hrest : (∑ v ∈ S, ∑ w ∈ (insert a S).filter (fun w ↦ _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey v < _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey w),
        (∏ u ∈ ((insert a S).erase v).erase w, PowerSeries.coeff 0 (f u)) *
          PowerSeries.coeff 1 (f v) * PowerSeries.coeff 1 (f w)) =
        (∑ v ∈ S.filter (fun v ↦ _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey v < _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey a),
          (∏ u ∈ S.erase v, PowerSeries.coeff 0 (f u)) *
            PowerSeries.coeff 1 (f v) * PowerSeries.coeff 1 (f a)) +
        PowerSeries.coeff 0 (f a) *
          (∑ v ∈ S, ∑ w ∈ S.filter (fun w ↦ _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey v < _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey w),
            (∏ u ∈ (S.erase v).erase w, PowerSeries.coeff 0 (f u)) *
              PowerSeries.coeff 1 (f v) * PowerSeries.coeff 1 (f w)) := by
      rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hav : a ≠ v := fun h ↦ ha (h ▸ hv)
      by_cases hlt : _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey v < _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey a
      · have hfins : (insert a S).filter (fun w ↦ _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey v < _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey w) =
            insert a (S.filter (fun w ↦ _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey v < _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey w)) := by
          ext w; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hw, h⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hw, h⟩
          · rintro (rfl | ⟨hw, h⟩)
            · exact ⟨Or.inl rfl, hlt⟩
            · exact ⟨Or.inr hw, h⟩
        rw [hfins, Finset.sum_insert (by simp [ha]), ite_eq_left hlt, Finset.erase_insert_of_ne hav,
          Finset.erase_insert (by simp [ha])]
        congr 1; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have haw : a ≠ w := fun h ↦ ha (h ▸ (Finset.mem_filter.mp hw).1)
        rw [Finset.erase_insert_of_ne haw, Finset.prod_insert (by simp [ha])]; ring
      · have hfins : (insert a S).filter (fun w ↦ _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey v < _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey w) =
            S.filter (fun w ↦ _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey v < _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey w) := by
          ext w; simp only [Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hw, h⟩
            · exact absurd h hlt
            · exact ⟨hw, h⟩
          · rintro ⟨hw, h⟩; exact ⟨Or.inr hw, h⟩
        rw [hfins, ite_eq_right hlt, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        have haw : a ≠ w := fun h ↦ ha (h ▸ (Finset.mem_filter.mp hw).1)
        rw [Finset.erase_insert_of_ne hav, Finset.erase_insert_of_ne haw,
          Finset.prod_insert (by simp [ha])]; ring
    rw [hrest]
    have hsplit_S : (∑ v ∈ S, (∏ u ∈ S.erase v, PowerSeries.coeff 0 (f u)) *
        PowerSeries.coeff 1 (f v)) =
        (∑ v ∈ S.filter (fun v ↦ _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey v < _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey a),
          (∏ u ∈ S.erase v, PowerSeries.coeff 0 (f u)) * PowerSeries.coeff 1 (f v)) +
        (∑ v ∈ S.filter (fun v ↦ _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey a < _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey v),
          (∏ u ∈ S.erase v, PowerSeries.coeff 0 (f u)) * PowerSeries.coeff 1 (f v)) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun v ↦ _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey v < _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey a)]
      congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext v; simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hv, hnot⟩
        have hne : _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey v ≠ _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey a := fun h ↦ ha ((Fintype.equivFin (Vertex 4)).injective h ▸ hv)
        exact ⟨hv, lt_of_le_of_ne (not_lt.mp hnot) hne.symm⟩
      · rintro ⟨hv, hgt⟩; exact ⟨hv, not_lt.mpr (le_of_lt hgt)⟩
    have hmul_a : PowerSeries.coeff 1 (f a) *
        (∑ v ∈ S, (∏ u ∈ S.erase v, PowerSeries.coeff 0 (f u)) * PowerSeries.coeff 1 (f v)) =
        (∑ v ∈ S.filter (fun v ↦ _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey v < _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey a),
          (∏ u ∈ S.erase v, PowerSeries.coeff 0 (f u)) *
            PowerSeries.coeff 1 (f v) * PowerSeries.coeff 1 (f a)) +
        (∑ w ∈ S.filter (fun w ↦ _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey a < _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey w),
          (∏ u ∈ S.erase w, PowerSeries.coeff 0 (f u)) *
            PowerSeries.coeff 1 (f a) * PowerSeries.coeff 1 (f w)) := by
      rw [hsplit_S, mul_add, Finset.mul_sum, Finset.mul_sum]
      apply congrArg₂ (· + ·)
      · refine Finset.sum_congr rfl fun v _ ↦ by ring
      · refine Finset.sum_congr rfl fun w _ ↦ by ring
    linear_combination hmul_a

private theorem eval_pderiv_prod_X {S : Finset (Vertex 4)} (v : Vertex 4) (y : Vertex 4 → K) :
    eval y (pderiv v (∏ u ∈ S, (X u : MvPolynomial (Vertex 4) K))) =
      if v ∈ S then ∏ u ∈ S.erase v, y u else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul,
      map_add, map_mul, map_mul, eval_X, ih, map_prod]
    by_cases hva : v = a
    · subst hva
      simp only [Pi.single_eq_same, map_one, Finset.mem_insert_self, ite_true,
        Finset.erase_insert ha, ha, ite_false, mul_zero, zero_add]
      rw [mul_one]
      exact Finset.prod_congr rfl fun u _ ↦ eval_X u
    · simp only [Pi.single_eq_of_ne (Ne.symm hva), map_zero, mul_zero, add_zero,
        Finset.mem_insert, hva, false_or]
      split_ifs with hvS
      · rw [Finset.erase_insert_of_ne (Ne.symm hva), Finset.prod_insert (by simp [ha])]
      · ring

private theorem eval_pderiv_pderiv_prod_X {S : Finset (Vertex 4)} {v w : Vertex 4} (hvw : v ≠ w)
    (y : Vertex 4 → K) :
    eval y (pderiv v (pderiv w (∏ u ∈ S, (X u : MvPolynomial (Vertex 4) K)))) =
      if v ∈ S ∧ w ∈ S then ∏ u ∈ (S.erase v).erase w, y u else 0 := by
  classical
  have hp1 : pderiv w (∏ u ∈ S, (X u : MvPolynomial (Vertex 4) K)) =
      if w ∈ S then ∏ u ∈ S.erase w, (X u : MvPolynomial (Vertex 4) K) else 0 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha, Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, ih]
      by_cases hwa : w = a
      · subst hwa; simp [ha, Finset.erase_insert ha]
      · simp only [Pi.single_eq_of_ne (Ne.symm hwa), mul_zero, add_zero, Finset.mem_insert, hwa, false_or]
        split_ifs with hwS
        · rw [Finset.erase_insert_of_ne (Ne.symm hwa), Finset.prod_insert (by simp [ha])]
        · ring
  rw [hp1]
  by_cases hwS : w ∈ S
  · rw [ite_eq_left hwS, eval_pderiv_prod_X]
    by_cases hvS : v ∈ S
    · rw [ite_eq_left (Finset.mem_erase.mpr ⟨hvw, hvS⟩), ite_eq_left ⟨hvS, hwS⟩, Finset.erase_right_comm]
    · have hvnot : v ∉ S.erase w := fun h ↦ hvS (Finset.mem_of_mem_erase h)
      rw [ite_eq_right hvnot, ite_eq_right (fun h ↦ hvS h.1)]
  · rw [ite_eq_right hwS, map_zero, map_zero, ite_eq_right (fun h ↦ hwS h.2)]

private theorem coeff_two_eval₂_PS_of_sum_gen {P : MvPolynomial (Vertex 4) K}
    (T : Finset (Finset (Vertex 4))) (c : Finset (Vertex 4) → K)
    (hPsum : P = ∑ S ∈ T, C (c S) * ∏ u ∈ S, X u) (f : Vertex 4 → PowerSeries K) :
    PowerSeries.coeff 2 (eval₂ PowerSeries.C f P) =
      (∑ v : Vertex 4, eval (fun w ↦ PowerSeries.coeff 0 (f w)) (pderiv v P) * PowerSeries.coeff 2 (f v)) +
      (∑ v : Vertex 4, ∑ w ∈ Finset.univ.filter (fun w ↦ _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey v < _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey w),
        eval (fun w ↦ PowerSeries.coeff 0 (f w)) (pderiv v (pderiv w P)) * PowerSeries.coeff 1 (f v) * PowerSeries.coeff 1 (f w)) := by
  classical
  let f0 : Vertex 4 → K := fun w ↦ PowerSeries.coeff 0 (f w)
  let f1 : Vertex 4 → K := fun w ↦ PowerSeries.coeff 1 (f w)
  let f2 : Vertex 4 → K := fun w ↦ PowerSeries.coeff 2 (f w)
  conv_lhs => rw [hPsum]
  rw [eval₂_sum, map_sum]
  have hterm (S : Finset (Vertex 4)) :
      PowerSeries.coeff 2 (eval₂ PowerSeries.C f (C (c S) * ∏ u ∈ S, X u)) =
        c S * PowerSeries.coeff 2 (∏ u ∈ S, f u) := by
    rw [eval₂_mul, eval₂_C, eval₂_prod]
    have hpr : (∏ u ∈ S, eval₂ PowerSeries.C f (X u)) = ∏ u ∈ S, f u :=
      Finset.prod_congr rfl fun u _ ↦ eval₂_X _ _ _
    rw [hpr, PowerSeries.coeff_C_mul]
  simp_rw [hterm, coeff_two_prod_PS, mul_add, Finset.sum_add_distrib]
  apply congrArg₂ (· + ·)
  · have h1 : (∑ S ∈ T, c S *
        ∑ v ∈ S, (∏ u ∈ S.erase v, f0 u) * f2 v) =
        ∑ S ∈ T, ∑ v : Vertex 4,
          c S * (if v ∈ S then ∏ u ∈ S.erase v, f0 u else 0) * f2 v := by
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ S) (fun v _ hv ↦ by simp [hv])]
      refine Finset.sum_congr rfl fun v hv ↦ by simp [hv, mul_assoc]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    conv_rhs => rw [hPsum, map_sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [pderiv_C_mul, map_mul, eval_C, eval_pderiv_prod_X]
  · have h2 : (∑ S ∈ T, c S *
        ∑ v ∈ S, ∑ w ∈ S.filter (fun w ↦ _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey v < _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey w),
          (∏ u ∈ (S.erase v).erase w, f0 u) * f1 v * f1 w) =
        ∑ S ∈ T, ∑ v : Vertex 4,
          ∑ w ∈ Finset.univ.filter (fun w ↦ _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey v < _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey w),
            c S * (if v ∈ S ∧ w ∈ S then ∏ u ∈ (S.erase v).erase w, f0 u else 0) * f1 v * f1 w := by
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun v _ hv ↦ Finset.sum_eq_zero fun w _ ↦ by simp [hv])]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [Finset.mul_sum]
      have hsub : S.filter (fun w ↦ _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey v < _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey w) ⊆ Finset.univ.filter (fun w ↦ _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey v < _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey w) :=
        Finset.filter_subset_filter _ (Finset.subset_univ S)
      rw [← Finset.sum_subset hsub (fun w hw hwS ↦ by
        have hw' : w ∉ S := fun h ↦ hwS (Finset.mem_filter.mpr ⟨h, (Finset.mem_filter.mp hw).2⟩)
        simp [hw'])]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hwS : w ∈ S := (Finset.mem_filter.mp hw).1
      simp [hv, hwS, mul_assoc]
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w hw ↦ ?_
    have hvw : v ≠ w := fun h ↦ by subst h; exact lt_irrefl _ (Finset.mem_filter.mp hw).2
    conv_rhs => rw [hPsum, map_sum, map_sum, map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [pderiv_C_mul, pderiv_C_mul, map_mul, eval_C, eval_pderiv_pderiv_prod_X hvw]

/-- **Exact Order-`ε²` Multiaffine Singular-Point Formula (ALL degrees `d ≤ 16`):**
if `P` is multiaffine and ALL 16 partial derivatives of `P` vanish at `f₀ := coeff 0 ∘ f`
and `coeff 1 (f top4V) = 0`, then `PowerSeries.coeff 2 (eval₂ C f P)` equals the pure
degree-2 Hessian evaluation `eval (coeff 1 ∘ f) (hessPoly P f₀)`! -/
theorem coeff_two_eval₂_PS_of_isMultiAffine_singular {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (f : Vertex 4 → PowerSeries K)
    (hsing : ∀ v : Vertex 4, eval (fun w ↦ PowerSeries.coeff 0 (f w)) (pderiv v P) = 0)
    (htop1 : PowerSeries.coeff 1 (f top4V) = 0) :
    PowerSeries.coeff 2 (eval₂ PowerSeries.C f P) =
      eval (fun v ↦ PowerSeries.coeff 1 (f v))
        (hessPoly P (fun w ↦ PowerSeries.coeff 0 (f w))) := by
  classical
  let f0 : Vertex 4 → K := fun w ↦ PowerSeries.coeff 0 (f w)
  let f1 : Vertex 4 → K := fun w ↦ PowerSeries.coeff 1 (f w)
  let f2 : Vertex 4 → K := fun w ↦ PowerSeries.coeff 2 (f w)
  have hlhs : PowerSeries.coeff 2 (eval₂ PowerSeries.C f P) =
      (∑ v : Vertex 4, eval f0 (pderiv v P) * f2 v) +
      (∑ v : Vertex 4, ∑ w ∈ Finset.univ.filter (fun w ↦ _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey v < _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey w),
        eval f0 (pderiv v (pderiv w P)) * f1 v * f1 w) :=
    coeff_two_eval₂_PS_of_sum_gen Finset.univ (fun S ↦ P.coeff (sqExp S))
      (eq_sum_sqExp_of_multiaffine hMA) f
  rw [hlhs]
  have h1zero : (∑ v : Vertex 4, eval f0 (pderiv v P) * f2 v) = 0 :=
    Finset.sum_eq_zero fun v _ ↦ by rw [hsing v, zero_mul]
  rw [h1zero, zero_add]
  unfold hessPoly
  simp only [map_sum, map_mul, eval_C, eval_X]
  -- Drop `top4V` from both outer and inner sums using `htop1 : f1 top4V = 0`!
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V)]
  have htop_out : (∑ w ∈ Finset.univ.filter (fun w ↦ _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey top4V < _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey w),
      eval f0 (pderiv top4V (pderiv w P)) * f1 top4V * f1 w) = 0 :=
    Finset.sum_eq_zero fun w _ ↦ by simp [f1, htop1]
  rw [htop_out, zero_add]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hlt : _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey v < _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey top4V
  · have hmem : top4V ∈ Finset.univ.filter (fun w ↦ _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey v < _p_GlobalO1Branch2_OneStepRank2AllDeg_vtxKey w) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    rw [← Finset.add_sum_erase _ _ hmem]
    have htop_in : eval f0 (pderiv v (pderiv top4V P)) * f1 v * f1 top4V = 0 := by
      simp [f1, htop1]
    rw [htop_in, zero_add]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext w; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
  · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · intro hw; exact ⟨fun h ↦ hlt (h ▸ hw), hw⟩
    · exact And.right

/-- Elementary UFD-free linear-divides-quadratic lemma in `K[InitialVertex 4]`:
if `L₁, L₂` are linearly independent homogeneous linear forms, `Q₁` is homogeneous quadratic,
and `L₁ * Q₂ = L₂ * Q₁`, then `Q₁ = L₁ * F` for a homogeneous linear form `F`. -/
theorem linearInit_dvd_quadInit_of_cross
    {L₁ L₂ Q₁ Q₂ : MvPolynomial (Cube.InitialVertex 4) K}
    (hL₁ : IsLinearInitForm L₁) (hL₂ : IsLinearInitForm L₂)
    {q₁ : Cube.InitialVertex 4 → Cube.InitialVertex 4 → K}
    (hQ₁ : Q₁ = ∑ M, ∑ N, C (q₁ M N) * X M * X N)
    (hL₁_ne : L₁ ≠ 0) (h_indep : ∀ t : K, L₂ ≠ C t * L₁)
    (hcross : L₁ * Q₂ = L₂ * Q₁) :
    ∃ F : MvPolynomial (Cube.InitialVertex 4) K, IsLinearInitForm F ∧ Q₁ = L₁ * F := by
  classical
  obtain ⟨c₁, hc₁⟩ := hL₁
  obtain ⟨c₂, hc₂⟩ := hL₂
  have hex : ∃ M₀ : Cube.InitialVertex 4, c₁ M₀ ≠ 0 := by
    by_contra hall; push Not at hall; apply hL₁_ne; rw [hc₁]; simp [hall]
  obtain ⟨M₀, hM₀⟩ := hex
  set r : Cube.InitialVertex 4 → K := fun M ↦ if M = M₀ then 0 else -(c₁ M / c₁ M₀)
  set R : MvPolynomial (Cube.InitialVertex 4) K := ∑ M, C (r M) * X M
  have hL1_fac : L₁ = C (c₁ M₀) * (X M₀ - R) := by
    have hR : R = ∑ M ∈ Finset.univ.erase M₀, C (-(c₁ M / c₁ M₀)) * X M := by
      dsimp only [R]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ M₀)]
      simp only [r, ite_true, map_zero, zero_mul, zero_add]
      exact Finset.sum_congr rfl fun M hM ↦ by simp [Finset.ne_of_mem_erase hM]
    rw [hc₁, ← Finset.add_sum_erase _ _ (Finset.mem_univ M₀), hR, mul_sub, Finset.mul_sum]
    have hsum : -(∑ M ∈ Finset.univ.erase M₀, C (c₁ M₀) * (C (-(c₁ M / c₁ M₀)) * X M)) =
        ∑ M ∈ Finset.univ.erase M₀, C (c₁ M) * X M := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      rw [← mul_assoc, ← map_mul, mul_neg, mul_div_cancel₀ _ hM₀, map_neg, neg_mul, neg_neg]
    rw [sub_eq_add_neg, hsum]
  set φ : MvPolynomial (Cube.InitialVertex 4) K →+* MvPolynomial (Cube.InitialVertex 4) K :=
    eval₂Hom C (update X M₀ R)
  have hφR : φ R = R := by
    simp only [φ, R, map_sum, map_mul, eval₂Hom_C, eval₂Hom_X']
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    by_cases hM : M = M₀
    · subst hM; simp [r]
    · rw [update_of_ne hM]
  have hφ_L1 : φ L₁ = 0 := by
    rw [hL1_fac, map_mul, map_sub, show φ (C (c₁ M₀)) = C (c₁ M₀) by simp [φ],
      show φ (X M₀) = R by simp [φ], hφR, sub_self, mul_zero]
  have hφ_L2_ne : φ L₂ ≠ 0 := by
    intro h0
    have hL2_sub : L₂ - C (c₂ M₀ / c₁ M₀) * L₁ = φ L₂ := by
      rw [hc₂, hL1_fac, map_sum]
      simp only [φ, map_mul, eval₂Hom_C, eval₂Hom_X']
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ M₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ M₀)]
      have herase : (∑ M ∈ Finset.univ.erase M₀, C (c₂ M) * update X M₀ R M) =
          ∑ M ∈ Finset.univ.erase M₀, C (c₂ M) * X M :=
        Finset.sum_congr rfl fun M hM ↦ by rw [update_of_ne (Finset.ne_of_mem_erase hM)]
      rw [herase, update_self, ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hM₀]
      ring
    rw [h0] at hL2_sub
    exact h_indep (c₂ M₀ / c₁ M₀) (sub_eq_zero.mp hL2_sub)
  have hφ_Q1 : φ Q₁ = 0 := by
    have h := congrArg φ hcross
    rw [map_mul, map_mul, hφ_L1, zero_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hφ_L2_ne
  set F : MvPolynomial (Cube.InitialVertex 4) K :=
    C (c₁ M₀)⁻¹ * (C (q₁ M₀ M₀) * (X M₀ + R) +
      ∑ N ∈ Finset.univ.erase M₀, C (q₁ M₀ N + q₁ N M₀) * X N)
  have hF_lin : IsLinearInitForm F := by
    have hR_lin : IsLinearInitForm R := ⟨r, rfl⟩
    have hXM0 : IsLinearInitForm (X M₀ : MvPolynomial (Cube.InitialVertex 4) K) := by
      simpa using isLinearInitForm_C_mul_X (1 : K) M₀
    have h1 := (hXM0.add hR_lin).C_mul (q₁ M₀ M₀)
    have h2 := isLinearInitForm_sum (Finset.univ.erase M₀) _ fun N _ ↦
      isLinearInitForm_C_mul_X (q₁ M₀ N + q₁ N M₀) N
    exact (h1.add h2).C_mul (c₁ M₀)⁻¹
  refine ⟨F, hF_lin, ?_⟩
  have hQ1_sub : Q₁ - L₁ * F = φ Q₁ := by
    have hLF : L₁ * F = (X M₀ - R) * (C (q₁ M₀ M₀) * (X M₀ + R) +
        ∑ N ∈ Finset.univ.erase M₀, C (q₁ M₀ N + q₁ N M₀) * X N) := by
      rw [hL1_fac]; dsimp only [F]
      have hmul : C (c₁ M₀) * (X M₀ - R) * (C (c₁ M₀)⁻¹ *
          (C (q₁ M₀ M₀) * (X M₀ + R) + ∑ N ∈ Finset.univ.erase M₀, C (q₁ M₀ N + q₁ N M₀) * X N)) =
          (C (c₁ M₀) * C (c₁ M₀)⁻¹) * ((X M₀ - R) *
          (C (q₁ M₀ M₀) * (X M₀ + R) + ∑ N ∈ Finset.univ.erase M₀, C (q₁ M₀ N + q₁ N M₀) * X N)) := by ring
      rw [hmul, ← map_mul, mul_inv_cancel₀ hM₀, map_one, one_mul]
    rw [hLF, hQ₁]
    have hsplit (f : Cube.InitialVertex 4 → MvPolynomial (Cube.InitialVertex 4) K) :
        (∑ M, ∑ N, C (q₁ M N) * f M * f N) =
          C (q₁ M₀ M₀) * f M₀ * f M₀ +
          (∑ N ∈ Finset.univ.erase M₀, C (q₁ M₀ N + q₁ N M₀) * f M₀ * f N) +
          ∑ M ∈ Finset.univ.erase M₀, ∑ N ∈ Finset.univ.erase M₀, C (q₁ M N) * f M * f N := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ M₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ M₀)]
      have hs2 : (∑ M ∈ Finset.univ.erase M₀, ∑ N : Cube.InitialVertex 4, C (q₁ M N) * f M * f N) =
          (∑ M ∈ Finset.univ.erase M₀, C (q₁ M M₀) * f M * f M₀) +
          ∑ M ∈ Finset.univ.erase M₀, ∑ N ∈ Finset.univ.erase M₀, C (q₁ M N) * f M * f N := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun M _ ↦ (Finset.add_sum_erase _ _ (Finset.mem_univ M₀)).symm
      rw [hs2]
      have hcomb : (∑ N ∈ Finset.univ.erase M₀, C (q₁ M₀ N) * f M₀ * f N) +
          (∑ M ∈ Finset.univ.erase M₀, C (q₁ M M₀) * f M * f M₀) =
          ∑ N ∈ Finset.univ.erase M₀, C (q₁ M₀ N + q₁ N M₀) * f M₀ * f N := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun N _ ↦ by rw [map_add]; ring
      linear_combination hcomb
    have hφ_eval : φ (∑ M, ∑ N, C (q₁ M N) * X M * X N) =
        ∑ M, ∑ N, C (q₁ M N) * (update X M₀ R M) * (update X M₀ R N) := by
      simp only [φ, map_sum, map_mul, eval₂Hom_C, eval₂Hom_X']
    rw [hφ_eval, hsplit X, hsplit (update X M₀ R), update_self]
    have he1 : (∑ N ∈ Finset.univ.erase M₀, C (q₁ M₀ N + q₁ N M₀) * R * update X M₀ R N) =
        ∑ N ∈ Finset.univ.erase M₀, C (q₁ M₀ N + q₁ N M₀) * R * X N :=
      Finset.sum_congr rfl fun N hN ↦ by rw [update_of_ne (Finset.ne_of_mem_erase hN)]
    have he2 : (∑ M ∈ Finset.univ.erase M₀, ∑ N ∈ Finset.univ.erase M₀,
        C (q₁ M N) * update X M₀ R M * update X M₀ R N) =
        ∑ M ∈ Finset.univ.erase M₀, ∑ N ∈ Finset.univ.erase M₀, C (q₁ M N) * X M * X N :=
      Finset.sum_congr rfl fun M hM ↦ Finset.sum_congr rfl fun N hN ↦ by
        rw [update_of_ne (Finset.ne_of_mem_erase hM), update_of_ne (Finset.ne_of_mem_erase hN)]
    rw [he1, he2]
    have hfac2 : (X M₀ - R) * (∑ N ∈ Finset.univ.erase M₀, C (q₁ M₀ N + q₁ N M₀) * X N) =
        (∑ N ∈ Finset.univ.erase M₀, C (q₁ M₀ N + q₁ N M₀) * X M₀ * X N) -
        (∑ N ∈ Finset.univ.erase M₀, C (q₁ M₀ N + q₁ N M₀) * R * X N) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun N _ ↦ by ring
    linear_combination -hfac2
  rw [hφ_Q1] at hQ1_sub
  exact sub_eq_zero.mp hQ1_sub

/-- **All-Degree Rank-≥ 2 Full-Singular & Pure-Hessian Factorization Theorem (`d ≤ 16`):**
for ANY multiaffine `Consistent5 (polyFn P)` over `[Infinite K]` with `allDegDisc P = 0`,
`clearedA1 P = 0`, `clearedB1 P = 0`, at EVERY `x : Fin 4 → K` with `α(midTriple x) ≠ 0`,
`A(x) ≠ 0`, and `rank(LFormK g h1) ≥ 2`:
there exists `c : K` such that EITHER:
1. **(Weight-3 Lower Collapse):** `∀ q : Fin 4, g (lagW3 q) = 0` (forcing `wronskian2 P = 0` at `x`), OR
2. **(Full Singular Point + Pure-Hessian Order-`ε³` Factorization):**
   - ALL 16 partial derivatives of `P` vanish at `Y_{-c} := oneStepProfY P x (-c)`, AND
   - there exists a single homogeneous linear form `F ∈ K[InitialVertex 4]` such that
     `hessFormK P (oneStepProfY P x (-c)) g i = LFormK g h1 i * F` for ALL `i : Fin 5`! -/
theorem allDeg_oneStep_rank2_fullSingular_and_factor [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0) (hA1 : clearedA1 P = 0) (hB1 : clearedB1 P = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha P) ≠ 0) (hA : eval x (allDegA P) ≠ 0)
    (hrank2 : ¬ ∃ (L₀ : MvPolynomial (Cube.InitialVertex 4) K) (s : Fin 5 → K),
      ∀ i : Fin 5, LFormK (fun v ↦ eval (splitProfX P x) (pderiv v P) / eval x (allDegA P))
        (fun v ↦ eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))) i = C (s i) * L₀) :
    let g : Vertex 4 → K := fun v ↦ eval (splitProfX P x) (pderiv v P) / eval x (allDegA P)
    let h1 : Vertex 4 → K := fun v ↦ eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))
    ∃ c : K,
      (∀ q : Fin 4, g (lagW3 q) = 0) ∨
      ((∀ v : Vertex 4, eval (oneStepProfY P x (-c)) (pderiv v P) = 0) ∧
        ∃ F : MvPolynomial (Cube.InitialVertex 4) K, IsLinearInitForm F ∧
          ∀ i : Fin 5, hessFormK P (oneStepProfY P x (-c)) g i = LFormK g h1 i * F) := by
  intro g h1
  rcases allDeg_oneStep_rank_dichotomy hMA hc hΔ hA1 hB1 hα hA with ⟨c, hL0, hord3⟩ | ⟨hrk1, _⟩
  · refine ⟨c, ?_⟩
    rcases LFormK_eq_zero_w3_or_all_zero g
        (fun v ↦ eval (oneStepProfY P x (-c)) (pderiv v P)) hL0 with hw3 | hall_nt
    · exact Or.inl hw3
    · right
      have hAx1 : eval (shift4Val P x) (allDegA P) = 0 := by
        have h0' := congrArg (MvPolynomial.eval x) hA1
        rw [eval_clearedA1 P x hα, map_zero] at h0'
        exact (mul_eq_zero.mp h0').resolve_left (pow_ne_zero _ hα)
      have hall : ∀ v : Vertex 4, eval (oneStepProfY P x (-c)) (pderiv v P) = 0 := by
        intro v
        by_cases hv : v = top4V
        · subst hv; rw [eval_pderiv_top4V_oneStepProfY hMA, hAx1]
        · exact hall_nt v hv
      refine ⟨hall, ?_⟩
      -- Identify `coeff 2 (oneStepUpBSer P x u i (-c))` with `eval u (hessFormK P (oneStepProfY P x (-c)) g i)`!
      have hc2_eq (u : Cube.InitialData 4 K) (i : Fin 5) :
          PowerSeries.coeff 2 (oneStepUpBSer P x u i (-c)) =
            eval u (hessFormK P (oneStepProfY P x (-c)) g i) := by
        unfold oneStepUpBSer
        have hf0 := coeff_zero_oneStepUpSer hMA hΔ hα hA u i (-c)
        have htop1 : PowerSeries.coeff 1 (oneStepUpSer P x u i (-c) top4V) = 0 := by
          unfold oneStepUpSer
          have hw5 := weight_insertNth_true_top4V i
          simp [hw5]
        rw [coeff_two_eval₂_PS_of_isMultiAffine_singular hMA _ (by rw [hf0]; exact hall) htop1, hf0]
        unfold hessFormK
        have hcomp : ∀ Q : MvPolynomial (Vertex 4) K,
            MvPolynomial.eval u (eval₂ C (UFormK g i) Q) =
              MvPolynomial.eval (fun v ↦ MvPolynomial.eval u (UFormK g i v)) Q := fun Q ↦ by
          rw [eval_eval₂]; have hid : (MvPolynomial.eval u).comp C = RingHom.id K := by ext a; simp
          rw [hid]; rfl
        rw [hcomp]
        have hf1 : (fun v : Vertex 4 ↦ PowerSeries.coeff 1 (oneStepUpSer P x u i (-c) v)) =
            fun v ↦ eval u (UFormK g i v) := by
          funext v; unfold oneStepUpSer UFormK
          split_ifs with h1' h2'
          · simp [oneStepCur]
          · exact coeff_one_oneStepLowerZ hMA hΔ hα hA u _
          · simp
        rw [hf1]
      -- From `hord3`, get polynomial cross identity `hessFormK i * L_l = hessFormK l * L_i`!
      have hcrossQ (i l : Fin 5) :
          hessFormK P (oneStepProfY P x (-c)) g i * LFormK g h1 l =
          hessFormK P (oneStepProfY P x (-c)) g l * LFormK g h1 i := by
        refine MvPolynomial.funext fun u ↦ ?_
        rw [map_mul, map_mul, ← hc2_eq u i, ← hc2_eq u l]
        exact hord3 u i l
      -- Extract `i₁, i₂` with `L_{i₁} ≠ 0` and `∀ s, L_{i₂} ≠ C s * L_{i₁}`!
      have hex_i1 : ∃ i₁ : Fin 5, LFormK g h1 i₁ ≠ 0 := by
        by_contra hall'; push Not at hall'
        exact hrank2 ⟨0, fun _ ↦ 0, fun i ↦ by rw [hall' i]; simp⟩
      obtain ⟨i₁, hi₁⟩ := hex_i1
      have hex_i2 : ∃ i₂ : Fin 5, ∀ s : K, LFormK g h1 i₂ ≠ C s * LFormK g h1 i₁ := by
        by_contra hall'; push Not at hall'
        choose s hs using hall'
        exact hrank2 ⟨LFormK g h1 i₁, s, hs⟩
      obtain ⟨i₂, hi₂⟩ := hex_i2
      obtain ⟨q₁, hq₁⟩ := hessFormK_isHomogQuad P (oneStepProfY P x (-c)) g i₁
      have hcr12 : LFormK g h1 i₁ * hessFormK P (oneStepProfY P x (-c)) g i₂ =
          LFormK g h1 i₂ * hessFormK P (oneStepProfY P x (-c)) g i₁ := by
        linear_combination -(hcrossQ i₁ i₂)
      obtain ⟨F, hF_lin, hFi1⟩ := linearInit_dvd_quadInit_of_cross
        (LFormK_isLinear g h1 i₁) (LFormK_isLinear g h1 i₂) hq₁ hi₁ hi₂ hcr12
      refine ⟨F, hF_lin, fun i ↦ ?_⟩
      have hmul0 : LFormK g h1 i₁ *
          (hessFormK P (oneStepProfY P x (-c)) g i - LFormK g h1 i * F) = 0 := by
        linear_combination -(hcrossQ i₁ i) + LFormK g h1 i * hFi1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left hi₁)
  · exact absurd hrk1 hrank2

end AllDegRank2Factor

/-! ## 3. All-Degree Right-Inverse Divisibility (`¬ HasLeftKernelK g i → A1_Y ∣ hessPoly`) -/

section AllDegRightInverseDivisibility

variable {K : Type*} [Field K]

/-- Existence of a nonzero left kernel vector for the `4 × 14` private block `W_i` of `g` over `K`. -/
def HasLeftKernelK (g : Vertex 4 → K) (i : Fin 5) : Prop :=
  ∃ c : Fin 5 → K, c i = 0 ∧ c ≠ 0 ∧
    ∀ M : Cube.InitialVertex 4, M.val i = false →
      ∑ j : Fin 5, c j * (if M.val j = false then g (Fin.removeNth j M.val) else 0) = 0

/-- Exact `K`-valued coefficient matrix of `UFormK g i` on `{v ≠ top4V} × InitialVertex 4`. -/
def uCoeffK (g : Vertex 4 → K) (i : Fin 5)
    (v : {v : Vertex 4 // v ≠ top4V}) (M : Cube.InitialVertex 4) : K :=
  if h : weight (Fin.insertNth i true v.val : Vertex 5) < 4 then
    if M = ⟨Fin.insertNth i true v.val, h⟩ then 1 else 0
  else
    if M.val (missCoord (Fin.insertNth i true v.val)) = false then
      -g (Fin.removeNth (missCoord (Fin.insertNth i true v.val)) M.val)
    else 0

private theorem weight_insertNth_false_lt4' (j : Fin 5) {v : Vertex 4} (hv : v ≠ top4V) :
    weight (Fin.insertNth j false v : Vertex 5) < 4 := by
  have hlt := Cube.CountingCompletion.weight_lt_of_ne_top v hv
  have hw : weight (Fin.insertNth j false v : Vertex 5) = weight v := by revert j v; decide
  omega

private theorem removeNth_ne_top4V (M : Cube.InitialVertex 4) (j : Fin 5) (hMj : M.val j = false) :
    (Fin.removeNth j M.val : Vertex 4) ≠ top4V := by
  intro ht
  have hw : weight (Fin.insertNth j false (Fin.removeNth j M.val) : Vertex 5) = weight (Fin.removeNth j M.val) := by
    revert j M; decide
  rw [← hMj, Fin.insertNth_self_removeNth, ht] at hw
  have h4 : weight (top4V : Vertex 4) = 4 := by decide
  have hlt := M.prop
  omega

private theorem ZFormK_eq_sum_init [Infinite K] (g : Vertex 4 → K) (j : Fin 5) :
    ZFormK g j =
      ∑ M : Cube.InitialVertex 4,
        C (if M.val j = false then -g (Fin.removeNth j M.val) else 0) * X M := by
  classical
  refine MvPolynomial.funext fun u ↦ ?_
  rw [eval_ZFormK, map_sum, ← Finset.sum_neg_distrib]
  have hrhs : (∑ M : Cube.InitialVertex 4,
      eval u (C (if M.val j = false then -g (Fin.removeNth j M.val) else 0) * X M)) =
      ∑ M ∈ Finset.univ.filter (fun M : Cube.InitialVertex 4 ↦ M.val j = false),
        -(g (Fin.removeNth j M.val) * u M) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    split_ifs <;> simp
  rw [hrhs]
  have hlhs : (∑ v : Vertex 4, -(if hv : v ≠ top4V then
      g v * u ⟨Fin.insertNth j false v, weight_insertNth_false_lt4' j hv⟩ else 0)) =
      ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ v ≠ top4V),
        if hv : v ≠ top4V then -(g v * u ⟨Fin.insertNth j false v, weight_insertNth_false_lt4' j hv⟩) else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> simp
  change (∑ v : Vertex 4, -(if hv : v ≠ top4V then
      g v * u ⟨Fin.insertNth j false v, weight_insertNth_false_lt4' j hv⟩ else 0)) = _
  rw [hlhs]
  refine Finset.sum_bij
    (fun v hv ↦ ⟨Fin.insertNth j false v, weight_insertNth_false_lt4' j (Finset.mem_filter.mp hv).2⟩)
    (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
    (fun v₁ _ v₂ _ heq ↦ by
      have h' := congrArg (Fin.removeNth j) (congrArg Subtype.val heq)
      simpa using h')
    (fun M hM ↦ by
      have hMj := (Finset.mem_filter.mp hM).2
      refine ⟨Fin.removeNth j M.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, removeNth_ne_top4V M j hMj⟩, Subtype.ext ?_⟩
      show (Fin.insertNth j false (Fin.removeNth j M.val) : Vertex 5) = M.val
      rw [← hMj, Fin.insertNth_self_removeNth])
    (fun v hv ↦ by
      have hvt := (Finset.mem_filter.mp hv).2
      simp [hvt])

private theorem UFormK_eq_sum_uCoeffK [Infinite K] (g : Vertex 4 → K) (i : Fin 5)
    (v : {v : Vertex 4 // v ≠ top4V}) :
    UFormK g i v.val = ∑ M : Cube.InitialVertex 4, C (uCoeffK g i v M) * X M := by
  classical
  unfold UFormK uCoeffK
  by_cases hw : weight (Fin.insertNth i true v.val : Vertex 5) < 4
  · rw [dite_eq_left hw]
    simp only [dite_eq_left hw]
    rw [Finset.sum_eq_single ⟨Fin.insertNth i true v.val, hw⟩]
    · simp
    · intro M _ hM; simp [hM]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · have hw4 : weight (Fin.insertNth i true v.val : Vertex 5) = 4 := by
      have hlt := Cube.CountingCompletion.weight_lt_of_ne_top v.val v.prop
      have hw' : weight (Fin.insertNth i true v.val : Vertex 5) = weight v.val + 1 := by
        revert i; exact fun i ↦ by cases v with | mk vv _ => revert i vv; decide
      omega
    rw [dite_eq_right hw, ite_eq_left hw4]
    simp only [dite_eq_right hw]
    exact ZFormK_eq_sum_init g (missCoord (Fin.insertNth i true v.val))

private theorem lagW3_ne_top4V_rk2 (q : Fin 4) : lagW3 q ≠ top4V := by revert q; decide

private theorem weight_lagW3_rk2 (q : Fin 4) : weight (lagW3 q) = 3 := by revert q; decide

private theorem exists_lagW3_of_weight3 (v : Vertex 4) (hv : weight v = 3) :
    ∃ q : Fin 4, lagW3 q = v := by revert v hv; decide

private theorem missCoord_insertNth_true_lagW3_rk2 (i : Fin 5) (q : Fin 4) :
    missCoord (Fin.insertNth i true (lagW3 q) : Vertex 5) = i.succAbove q := by revert i q; decide

private theorem weight_insertNth_true_lagW3_rk2 (i : Fin 5) (q : Fin 4) :
    weight (Fin.insertNth i true (lagW3 q) : Vertex 5) = 4 := by revert i q; decide

/-- **All-Degree Right-Inverse Theorem (`¬ HasLeftKernelK g i`):**
whenever the `4 × 14` private block `W_i` of `g` has no nonzero left kernel vector, the 15 rows
of `uCoeffK g i` are linearly independent and admit an exact right inverse `y : InitialVertex 4 → K`
for every `u : {v : Vertex 4 // v ≠ top4V}`! -/
theorem exists_rightInv_of_not_hasLeftKernelK {g : Vertex 4 → K} {i : Fin 5}
    (hno : ¬ HasLeftKernelK g i) :
    ∀ u : {v : Vertex 4 // v ≠ top4V},
      ∃ y : Cube.InitialVertex 4 → K,
        ∀ v : {v : Vertex 4 // v ≠ top4V},
          ∑ M : Cube.InitialVertex 4, uCoeffK g i v M * y M = if v = u then 1 else 0 := by
  classical
  have hrow_indep : ∀ α : {v : Vertex 4 // v ≠ top4V} → K,
      (∀ M : Cube.InitialVertex 4, ∑ v : {v : Vertex 4 // v ≠ top4V}, α v * uCoeffK g i v M = 0) →
      α = 0 := by
    intro α hα
    let c : Fin 5 → K := fun j ↦
      if h : j = i then 0
      else -α ⟨lagW3 (Fin.exists_succAbove_eq h).choose, lagW3_ne_top4V_rk2 _⟩
    have hc_zero : c = 0 := by
      by_contra hcnz
      apply hno
      refine ⟨c, by simp [c], hcnz, fun M hMi ↦ ?_⟩
      have hM := hα M
      have hsplit : (Finset.univ : Finset {v : Vertex 4 // v ≠ top4V}) =
          Finset.univ.filter (fun v : {v : Vertex 4 // v ≠ top4V} ↦ weight v.val ≤ 2) ∪
          Finset.univ.filter (fun v : {v : Vertex 4 // v ≠ top4V} ↦ weight v.val = 3) := by
        ext v; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
        have hle := Cube.CountingCompletion.weight_le v.val
        have hne : weight v.val ≠ 4 := fun h4 ↦
          v.prop ((Cube.CountingCompletion.weight_eq_dimension v.val).mp h4)
        omega
      have hdisj : Disjoint
          (Finset.univ.filter (fun v : {v : Vertex 4 // v ≠ top4V} ↦ weight v.val ≤ 2))
          (Finset.univ.filter (fun v : {v : Vertex 4 // v ≠ top4V} ↦ weight v.val = 3)) := by
        rw [Finset.disjoint_filter]; intro v _ h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj] at hM
      have h1zero : (∑ v ∈ Finset.univ.filter (fun v : {v : Vertex 4 // v ≠ top4V} ↦ weight v.val ≤ 2),
          α v * uCoeffK g i v M) = 0 := by
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        have hw := weight_insertNth_true_lt4 i (Finset.mem_filter.mp hv).2
        have hne : M ≠ ⟨Fin.insertNth i true v.val, hw⟩ := fun he ↦ by
          have := congrArg (fun x : Cube.InitialVertex 4 ↦ x.val i) he
          simp [hMi] at this
        simp [uCoeffK, hw, hne]
      rw [h1zero, zero_add] at hM
      have hbij : (∑ v ∈ Finset.univ.filter (fun v : {v : Vertex 4 // v ≠ top4V} ↦ weight v.val = 3),
          α v * uCoeffK g i v M) =
          ∑ j : Fin 5, c j * (if M.val j = false then g (Fin.removeNth j M.val) else 0) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [c, dite_eq_left rfl, zero_mul, zero_add]
        have hfilt3 : Finset.univ.filter (fun v : {v : Vertex 4 // v ≠ top4V} ↦ weight v.val = 3) =
            Finset.univ.image (fun q : Fin 4 ↦ (⟨lagW3 q, lagW3_ne_top4V_rk2 q⟩ : {v : Vertex 4 // v ≠ top4V})) := by
          ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hw3; obtain ⟨q, hq⟩ := exists_lagW3_of_weight3 v.val hw3
            exact ⟨q, Subtype.ext hq⟩
          · rintro ⟨q, rfl⟩; exact weight_lagW3_rk2 q
        rw [hfilt3, Finset.sum_image (fun a _ b _ h ↦ by
          have := congrArg Subtype.val h; revert a b this; decide)]
        refine Finset.sum_bij (fun q _ ↦ i.succAbove q)
          (fun q _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne i q, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
          (fun j hj ↦ by
            have hji : j ≠ i := Finset.ne_of_mem_erase hj
            exact ⟨(Fin.exists_succAbove_eq hji).choose, Finset.mem_univ _,
              (Fin.exists_succAbove_eq hji).choose_spec⟩)
          (fun q _ ↦ ?_)
        have hne : i.succAbove q ≠ i := Fin.succAbove_ne i q
        have hch : (Fin.exists_succAbove_eq hne).choose = q :=
          Fin.succAbove_right_injective (Fin.exists_succAbove_eq hne).choose_spec
        have hw4 := weight_insertNth_true_lagW3_rk2 i q
        have hmiss := missCoord_insertNth_true_lagW3_rk2 i q
        simp only [uCoeffK, show ¬ weight (Fin.insertNth i true (lagW3 q) : Vertex 5) < 4 by omega,
          dite_false, hmiss, dite_eq_right hne, hch]
        split_ifs <;> ring
      rw [← hbij]; exact hM
    have hα_w3 : ∀ q : Fin 4, α ⟨lagW3 q, lagW3_ne_top4V_rk2 q⟩ = 0 := by
      intro q
      have hne : i.succAbove q ≠ i := Fin.succAbove_ne i q
      have hk := congrFun hc_zero (i.succAbove q)
      have hch : (Fin.exists_succAbove_eq hne).choose = q :=
        Fin.succAbove_right_injective (Fin.exists_succAbove_eq hne).choose_spec
      simp only [c, dite_eq_right hne, hch, Pi.zero_apply, neg_eq_zero] at hk
      exact hk
    funext v
    have hle := Cube.CountingCompletion.weight_le v.val
    have hne4 : weight v.val ≠ 4 := fun h4 ↦
      v.prop ((Cube.CountingCompletion.weight_eq_dimension v.val).mp h4)
    by_cases hw3 : weight v.val = 3
    · obtain ⟨q, hq⟩ := exists_lagW3_of_weight3 v.val hw3
      have hv_eq : v = ⟨lagW3 q, lagW3_ne_top4V_rk2 q⟩ := Subtype.ext hq.symm
      rw [hv_eq]; exact hα_w3 q
    · have hw2 : weight v.val ≤ 2 := by omega
      have hlt := weight_insertNth_true_lt4 i hw2
      let M₀ : Cube.InitialVertex 4 := ⟨Fin.insertNth i true v.val, hlt⟩
      have hM0 := hα M₀
      rw [Finset.sum_eq_single v] at hM0
      · simp [uCoeffK, hlt, M₀] at hM0; exact hM0
      · intro w _ hwv
        by_cases hw3' : weight w.val = 3
        · obtain ⟨q, hq⟩ := exists_lagW3_of_weight3 w.val hw3'
          have hw_eq : w = ⟨lagW3 q, lagW3_ne_top4V_rk2 q⟩ := Subtype.ext hq.symm
          rw [hw_eq, hα_w3]; simp
        · have hle' := Cube.CountingCompletion.weight_le w.val
          have hne4' : weight w.val ≠ 4 := fun h4 ↦
            w.prop ((Cube.CountingCompletion.weight_eq_dimension w.val).mp h4)
          have hlt' := weight_insertNth_true_lt4 i (v := w.val) (by omega)
          have hneM : M₀ ≠ ⟨Fin.insertNth i true w.val, hlt'⟩ := fun he ↦
            hwv (Subtype.ext (insertNth_true_inj i (congrArg Subtype.val he)).symm)
          simp [uCoeffK, hlt', hneM]
      · intro hv; exact absurd (Finset.mem_univ v) hv
  set f : (Cube.InitialVertex 4 → K) →ₗ[K] ({v : Vertex 4 // v ≠ top4V} → K) :=
    Matrix.mulVecLin (uCoeffK g i)
  have hsurj : LinearMap.range f = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ0, hker⟩ := (LinearMap.range f).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne)
    let α : {v : Vertex 4 // v ≠ top4V} → K := fun v ↦ φ (Pi.single v 1)
    have hα0 : α = 0 := by
      apply hrow_indep
      intro M
      have h0 : φ (f (Pi.single M 1)) = 0 := LinearMap.mem_ker.mp (hker ⟨Pi.single M 1, rfl⟩)
      have hvec : f (Pi.single M 1) = ∑ v : {v : Vertex 4 // v ≠ top4V},
          uCoeffK g i v M • Pi.single v (1 : K) := by
        ext v
        change Matrix.mulVec (uCoeffK g i) (Pi.single M 1) v =
          (∑ w : {v : Vertex 4 // v ≠ top4V}, uCoeffK g i w M • Pi.single w (1 : K)) v
        simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply]
      rw [hvec, map_sum] at h0
      simp only [map_smul, smul_eq_mul] at h0
      simpa [α, mul_comm] using h0
    apply hφ0
    refine LinearMap.ext fun x ↦ ?_
    have hx : x = ∑ v : {v : Vertex 4 // v ≠ top4V}, x v • Pi.single v (1 : K) := by
      ext v; simp [Finset.sum_apply, Pi.single_apply]
    rw [hx, map_sum]
    simp only [map_smul, smul_eq_mul, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    have hαv := congrFun hα0 v
    simp [α] at hαv; simp [hαv]
  intro u
  have hmem : Pi.single u (1 : K) ∈ LinearMap.range f := by rw [hsurj]; trivial
  obtain ⟨y, hy⟩ := hmem
  refine ⟨y, fun v ↦ ?_⟩
  have hv : f y v = (Pi.single u (1 : K) : {v : Vertex 4 // v ≠ top4V} → K) v := congrFun hy v
  change Matrix.mulVec (uCoeffK g i) y v = _ at hv
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply] at hv
  simpa [eq_comm] using hv

/-- **All-Degree Right-Inverse Divisibility Theorem (`¬ HasLeftKernelK g i → A1_Y ∣ hessPoly`):**
if `hessFormK P y g i = LFormK g h1 i * F` for a homogeneous linear form `F` and `¬ HasLeftKernelK g i`,
then pulling back along the linear right inverse of `UFormK g i` proves that the degree-2 Taylor
jet `hessPoly P y` factors in `K[Vertex 4]` as
`hessPoly P y = (∑_{v ≠ top4V} C (h1 v) * X v) * (∑_{v ≠ top4V} C (f v) * X v)`!
Moreover, if `hessFormK P y g j = LFormK g h1 j * F` holds for ALL `j : Fin 5`, then `LFormK g f j = F`
for EVERY face `j` with `LFormK g h1 j ≠ 0`! -/
theorem hessPoly_dvd_of_not_hasLeftKernelK [Infinite K]
    {P : MvPolynomial (Vertex 4) K} {y g h1 : Vertex 4 → K}
    {F : MvPolynomial (Cube.InitialVertex 4) K} (hF : IsLinearInitForm F)
    {i : Fin 5} (hno : ¬ HasLeftKernelK g i)
    (hfac : ∀ j : Fin 5, hessFormK P y g j = LFormK g h1 j * F) :
    ∃ f : Vertex 4 → K,
      hessPoly P y =
        (∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V, C (h1 v) * X v) *
        (∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V, C (f v) * X v) ∧
      (∀ j : Fin 5, LFormK g h1 j ≠ 0 → LFormK g f j = F) := by
  classical
  have hri := exists_rightInv_of_not_hasLeftKernelK hno
  choose yInv hyInv using hri
  obtain ⟨cF, rfl⟩ := hF
  -- Define linear pullback `ψ : K[InitialVertex 4] →+* K[Vertex 4]` sending `X M ↦ ∑ u ≠ top4V, C (yInv u M) * X u`!
  let imgM : Cube.InitialVertex 4 → MvPolynomial (Vertex 4) K := fun M ↦
    ∑ u : {v : Vertex 4 // v ≠ top4V}, C (yInv u M) * X u.val
  let ψ : MvPolynomial (Cube.InitialVertex 4) K →+* MvPolynomial (Vertex 4) K := eval₂Hom C imgM
  -- Show `ψ (UFormK g i v) = X v` for every `v ≠ top4V`!
  have hψU (v : {v : Vertex 4 // v ≠ top4V}) : ψ (UFormK g i v.val) = X v.val := by
    rw [UFormK_eq_sum_uCoeffK g i v, map_sum]
    simp only [map_mul, ψ, eval₂Hom_C, eval₂Hom_X', imgM, Finset.mul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single v]
    · have hsum : (∑ M : Cube.InitialVertex 4, C (uCoeffK g i v M) * (C (yInv v M) * X v.val)) =
          C (∑ M : Cube.InitialVertex 4, uCoeffK g i v M * yInv v M) * X v.val := by
        rw [map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun M _ ↦ by rw [map_mul, mul_assoc]
      rw [hsum, hyInv v v, ite_eq_left rfl, map_one, one_mul]
    · intro u _ huv
      have hsum : (∑ M : Cube.InitialVertex 4, C (uCoeffK g i v M) * (C (yInv u M) * X u.val)) =
          C (∑ M : Cube.InitialVertex 4, uCoeffK g i v M * yInv u M) * X u.val := by
        rw [map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun M _ ↦ by rw [map_mul, mul_assoc]
      rw [hsum, hyInv u v, ite_eq_right (Ne.symm huv), map_zero, zero_mul]
    · intro hv; exact absurd (Finset.mem_univ v) hv
  -- Define `f v := ∑ M, cF M * yInv v M` for `v ≠ top4V` (and `0` at `top4V`)!
  let f : Vertex 4 → K := fun v ↦
    if hv : v = top4V then 0 else ∑ M : Cube.InitialVertex 4, cF M * yInv ⟨v, hv⟩ M
  have hψF : ψ (∑ M : Cube.InitialVertex 4, C (cF M) * X M) =
      ∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V, C (f v) * X v := by
    rw [map_sum]
    simp only [map_mul, ψ, eval₂Hom_C, eval₂Hom_X', imgM, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_bij (fun (u : {v : Vertex 4 // v ≠ top4V}) _ ↦ u.val)
      (fun u _ ↦ Finset.mem_erase.mpr ⟨u.prop, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, Finset.ne_of_mem_erase hv⟩, Finset.mem_univ _, rfl⟩)
      (fun u _ ↦ ?_)
    simp only [f, dite_eq_right u.prop, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun M _ ↦ by rw [map_mul, mul_assoc]
  have hψL : ψ (LFormK g h1 i) =
      ∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V, C (h1 v) * X v := by
    rw [LFormK_eq_sum_UFormK, map_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvt : v ≠ top4V := Finset.ne_of_mem_erase hv
    rw [map_mul, show ψ (C (h1 v)) = C (h1 v) by simp [ψ], hψU ⟨v, hvt⟩]
  have hψH : ψ (hessFormK P y g i) = hessPoly P y := by
    unfold hessFormK hessPoly
    rw [eval₂_sum, map_sum]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    have hut : u ≠ top4V := Finset.ne_of_mem_erase hu
    rw [eval₂_sum, map_sum]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvt : v ≠ top4V := Finset.ne_of_mem_erase (Finset.mem_filter.mp hv).1
    rw [eval₂_mul, eval₂_mul, eval₂_C, eval₂_X, eval₂_X, map_mul, map_mul,
      show ψ (C (eval y (pderiv u (pderiv v P)))) = C (eval y (pderiv u (pderiv v P))) by simp [ψ],
      hψU ⟨u, hut⟩, hψU ⟨v, hvt⟩]
  have hfac_hess : hessPoly P y =
      (∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V, C (h1 v) * X v) *
      (∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V, C (f v) * X v) := by
    have h1 := congrArg ψ (hfac i)
    rwa [hψH, map_mul, hψL, hψF] at h1
  refine ⟨f, hfac_hess, fun j hj ↦ ?_⟩
  have hpull : hessFormK P y g j = LFormK g h1 j * LFormK g f j := by
    unfold hessFormK
    rw [hfac_hess, eval₂_mul]
    have hl : ∀ w : Vertex 4 → K,
        eval₂ C (UFormK g j) (∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V, C (w v) * X v) =
        LFormK g w j := fun w ↦ by
      rw [LFormK_eq_sum_UFormK, eval₂_sum]
      exact Finset.sum_congr rfl fun v _ ↦ by simp
    rw [hl h1, hl f]
  have heq : LFormK g h1 j * (LFormK g f j - ∑ M, C (cF M) * X M) = 0 := by
    linear_combination -hpull + hfac j
  exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_left hj)

/-- **Disjoint Support Corollary for Multiaffine Hessian Factorization:**
because `hessPoly P y` has zero diagonal (`u < v`, no `X v ^ 2` terms), any factorization
`hessPoly P y = (∑_{v ≠ top4V} C (h1 v) * X v) * (∑_{v ≠ top4V} C (f v) * X v)` immediately
forces `h1 v * f v = 0` for EVERY `v ≠ top4V`! -/
theorem disjoint_support_of_hessPoly_factor
    {P : MvPolynomial (Vertex 4) K} {y h1 f : Vertex 4 → K}
    (hfac : hessPoly P y =
      (∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V, C (h1 v) * X v) *
      (∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V, C (f v) * X v))
    {v : Vertex 4} (hvt : v ≠ top4V) :
    h1 v * f v = 0 := by
  classical
  have h0 := congrArg (fun Q : MvPolynomial (Vertex 4) K ↦ Q.coeff (Finsupp.single v 2)) hfac
  have hlhs : (hessPoly P y).coeff (Finsupp.single v 2) = 0 := by
    unfold hessPoly
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun u _ ↦ ?_
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have huw : u ≠ w := fun h ↦ by subst h; exact lt_irrefl _ (Finset.mem_filter.mp hw).2
    have hmon : C (MvPolynomial.eval y (pderiv u (pderiv w P))) * X u * X w =
        monomial (Finsupp.single u 1 + Finsupp.single w 1)
          (MvPolynomial.eval y (pderiv u (pderiv w P))) := by
      rw [mul_assoc, X, X, monomial_mul_monomial, mul_one, C_mul_monomial, mul_one]
    rw [hmon, coeff_monomial]
    have hne : Finsupp.single u (1 : ℕ) + Finsupp.single w 1 ≠ Finsupp.single v 2 := fun h ↦ by
      have hv' := congrArg (fun m : Vertex 4 →₀ ℕ ↦ m v) h
      by_cases huv : u = v
      · subst huv; simp [huw.symm] at hv'
      · by_cases hwv : w = v
        · subst hwv; simp [huv] at hv'
        · simp [huv, hwv] at hv'
    simp [hne]
  have hrhs : ((∑ u ∈ (Finset.univ : Finset (Vertex 4)).erase top4V, C (h1 u) * X u) *
      (∑ w ∈ (Finset.univ : Finset (Vertex 4)).erase top4V, C (f w) * X w)).coeff
        (Finsupp.single v 2) = h1 v * f v := by
    rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; simp only [coeff_sum]
    rw [Finset.sum_eq_single v]
    · rw [Finset.sum_eq_single v]
      · have hmon : (C (h1 v) * X v) * (C (f v) * X v : MvPolynomial (Vertex 4) K) =
            monomial (Finsupp.single v 2) (h1 v * f v) := by
          rw [show (C (h1 v) * X v) * (C (f v) * X v : MvPolynomial (Vertex 4) K) =
                C (h1 v * f v) * (X v * X v) by rw [map_mul]; ring,
            X, monomial_mul_monomial, mul_one, ← Finsupp.single_add, C_mul_monomial, mul_one]
        rw [hmon, coeff_monomial]; simp
      · intro w _ hwv
        have hmon : (C (h1 v) * X v) * (C (f w) * X w : MvPolynomial (Vertex 4) K) =
            monomial (Finsupp.single v 1 + Finsupp.single w 1) (h1 v * f w) := by
          rw [show (C (h1 v) * X v) * (C (f w) * X w : MvPolynomial (Vertex 4) K) =
                C (h1 v * f w) * (X v * X w) by rw [map_mul]; ring,
            X, X, monomial_mul_monomial, mul_one, C_mul_monomial, mul_one]
        rw [hmon, coeff_monomial]
        have hne : Finsupp.single v (1 : ℕ) + Finsupp.single w 1 ≠ Finsupp.single v 2 := fun h ↦ by
          have hw' := congrArg (fun m : Vertex 4 →₀ ℕ ↦ m w) h
          simp [hwv.symm] at hw'
        simp [hne]
      · intro hv'; exact absurd (Finset.mem_erase.mpr ⟨hvt, Finset.mem_univ v⟩) hv'
    · intro u _ huv
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      have hmon : (C (h1 u) * X u) * (C (f w) * X w : MvPolynomial (Vertex 4) K) =
          monomial (Finsupp.single u 1 + Finsupp.single w 1) (h1 u * f w) := by
        rw [show (C (h1 u) * X u) * (C (f w) * X w : MvPolynomial (Vertex 4) K) =
              C (h1 u * f w) * (X u * X w) by rw [map_mul]; ring,
          X, X, monomial_mul_monomial, mul_one, C_mul_monomial, mul_one]
      rw [hmon, coeff_monomial]
      have hne : Finsupp.single u (1 : ℕ) + Finsupp.single w 1 ≠ Finsupp.single v 2 := fun h ↦ by
        have hu' := congrArg (fun m : Vertex 4 →₀ ℕ ↦ m u) h
        simp [huv] at hu'
      simp [hne]
    · intro hv'; exact absurd (Finset.mem_erase.mpr ⟨hvt, Finset.mem_univ v⟩) hv'
  rw [hlhs, hrhs] at h0
  exact h0.symm

end AllDegRightInverseDivisibility

end IntegrableSystems.BHCC.GlobalO1Branch2
