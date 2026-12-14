module

public import IntegrableSystems.BHCC.GlobalO1Branch2.InvertPolyPreserve
public import IntegrableSystems.BHCC.Quadric.ZeroLayerBase

/-!
# All-degree zero-top-layer pole blowup & top-5 rigidity (`allDegA P = 0 ∧ allDegB P ≠ 0`, `d ≤ 16`)

This module attacks **Subcase II.2** (`allDegA P = 0 ∧ allDegB P ≠ 0`) of Branch II in
**arbitrary total degree `d ≤ 16`** via the exact 4-variable pole-blowup slice on the 5-cube:

1. **Exact all-degree top-5 decomposition (`topACoeff`, `topBCoeff`, `eval_top5Prof`):**
   Decomposes ANY multiaffine polynomial `P` (`d ≤ 16`) evaluated at layered low vertices
   `m = (x₀, x₁, x₂)` and arbitrary top-5 variables `(W₀, W₁, W₂, W₃, Z)` into its 16 top-slope
   coefficients `topACoeff P S ∈ K[x₀, x₁, x₂]` and 16 top-free coefficients `topBCoeff P S`.
   Proves `allDegA P = 0 → ∀ s ≤ 4, ∑_{|S|=s} topACoeff P S = 0`, in particular
   `topACoeff P Finset.univ = 0` and `topACoeff P ∅ = 0` in ALL degrees `d ≤ 16`!
2. **Active pole slot & exact 2D characterization of `r = 0`:**
   - `topAWeight3Deriv P n`: the diagonal weight-3 derivative `r_n(x₀, x₁, x₂, x₃)` with
     `∑ n, topAWeight3Deriv P n = 0`;
   - `exists_active_pole_slot`: for ANY nonzero `r : Fin 4 → E` with `∑ n, r n = 0`, there
     exists `k ∈ {0, 4, 2}` such that ALL FOUR `r (dIdx j k)` (`j ≠ k`) are nonzero!
   - `topACoeff_eq_zero_of_rVec_zero`: in characteristic zero, if `allDegA P = 0` and
     `∀ n, topAWeight3Deriv P n = 0`, then `topACoeff P S = 0` for ALL `|S| ≠ 2` (so the
     top-weight slope polynomial `Abar_x(W)` lies in the 2-dimensional quadratic space
     `span{(W₀-W₁)(W₂-W₃), (W₀-W₂)(W₁-W₃)}`!).
3. **Exact all-degree univariate pole-blowup identity (`allDeg_leading_pole_identity`):**
   Using a pure `Polynomial K` specialization `a_ε` on the 4-variable slice around an active
   pole slot `k` (`u_{a,b} = x₃` for `a,b ≠ k`, `u_{k,j} = x₃ + ε t_j` with `∑ r_n t_{k.succAbove n} = 0`),
   every lower slope `L_j` (`j ≠ k`) is an EXACT linear monomial `c_j * ε` while `L_k` is
   divisible by `ε²`. Extracting the `ε^{8 - sA - sB}` coefficient of `crossPoly4 (polyFn P) i k = 0`
   yields the universal all-degree leading-pole identity:
   `homogForm b sB (y ∘ k.succAbove) * homogDeriv a sA m₀ (y ∘ i.succAbove) =`
   `homogDeriv b sB m₀ (y ∘ i.succAbove) * homogForm a sA (y ∘ k.succAbove)`.
4. **Unconstrained 3-variable reduction & All-Degree `b_{[4]} = 0` / `sA = 1` Exclusions:**
   - `leading_pole_k0_unconstrained`: at `k = 0`, the `i = 1` identity cancels `y₁` identically,
     yielding the unconstrained 3-variable identity `B_*(u) A_0(u) = B_0(u) A_*(u)`!
   - `leading_pole_k0_b4_eq_zero`: proves `b_{[4]} = 0` (`deg_{x₃}(B) ≤ 3` ALWAYS) whenever
     `r 0 ≠ 0` (and symmetrically `r 3 ≠ 0` via `k = 4`, and `r 0 = r 3 = 0` via `k = 2`)!
   - `leading_pole_sA1_rigidity`: when `sA = 1` (all degrees `d ≤ 16` where `Abar_x(W)` is
     linear in `W`!), forces `b^{(4)} = b^{(3)} = b^{(2)} = 0` AND `b^{(1)} = c • a^{(1)}`
     (hence `∑_{|S|=1} b_S = 0` and `deg_{x₃}(B) = 0`)!
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1

section Top5Decomp

variable {K : Type*} [Field K]

/-- Weight of a low vertex (`weight v ≤ 2`) as `Fin 3` (returns `0` for `weight v ≥ 3`). -/
def lowWt3 (v : Vertex 4) : Fin 3 :=
  if h : weight v ≤ 2 then ⟨weight v, by omega⟩ else 0

/-- The subset of `Fin 4` indexing weight-3 vertices `lagW3 n` lying in `U : Finset (Vertex 4)`. -/
def w3Mask (U : Finset (Vertex 4)) : Finset (Fin 4) :=
  Finset.univ.filter fun n : Fin 4 ↦ lagW3 n ∈ U

/-- Low-vertex part of `U : Finset (Vertex 4)`: vertices of weight `≤ 2` in `U`. -/
def lowPartSet (U : Finset (Vertex 4)) : Finset (Vertex 4) :=
  U.filter fun v : Vertex 4 ↦ weight v ≤ 2

/-- Top-5 layered profile on `Vertex 4`: low vertices `|v| ≤ 2` take `m (lowWt3 v)`,
weight-3 vertices `lagW3 n` take `W n`, and `top4V` takes `Z`. -/
def top5Prof (m : Fin 3 → K) (W : Fin 4 → K) (Z : K) : Vertex 4 → K := fun v ↦
  if weight v ≤ 2 then m (lowWt3 v)
  else if v = top4V then Z
  else ∑ n : Fin 4, if v = lagW3 n then W n else 0

theorem top5Prof_of_le_two (m : Fin 3 → K) (W : Fin 4 → K) (Z : K)
    {v : Vertex 4} (hv : weight v ≤ 2) :
    top5Prof m W Z v = m (lowWt3 v) := by
  simp [top5Prof, hv]

theorem top5Prof_top4V (m : Fin 3 → K) (W : Fin 4 → K) (Z : K) :
    top5Prof m W Z top4V = Z := by
  have h4 : ¬ weight top4V ≤ 2 := by decide
  simp [top5Prof, h4]

theorem top5Prof_lagW3 (m : Fin 3 → K) (W : Fin 4 → K) (Z : K) (n : Fin 4) :
    top5Prof m W Z (lagW3 n) = W n := by
  have h3 : ¬ weight (lagW3 n) ≤ 2 := by revert n; decide
  have hne : lagW3 n ≠ top4V := by revert n; decide
  simp only [top5Prof, h3, ite_false, hne]
  rw [Finset.sum_eq_single n]
  · simp
  · intro k _ hkn
    have hneq : lagW3 n ≠ lagW3 k := fun h ↦ hkn (lagW3_injective h).symm
    simp [hneq]
  · intro h; exact absurd (Finset.mem_univ n) h

theorem top5Prof_layer (m : Fin 3 → K) (x₃ x₄ : K) :
    top5Prof m (fun _ ↦ x₃) x₄ = fun v ↦ (![m 0, m 1, m 2, x₃, x₄] : Fin 5 → K) (weightFin5 v) := by
  funext v
  rcases vertex4_cases v with hle | ⟨n, rfl⟩ | rfl
  · rw [top5Prof_of_le_two m _ x₄ hle]
    have hw : weight v = 0 ∨ weight v = 1 ∨ weight v = 2 := by omega
    rcases hw with h0 | h1 | h2
    · have hwf : weightFin5 v = 0 := Fin.ext h0
      have hlw : lowWt3 v = 0 := by simp [lowWt3, h0]
      rw [hwf, hlw]; rfl
    · have hwf : weightFin5 v = 1 := Fin.ext h1
      have hlw : lowWt3 v = 1 := by simp [lowWt3, h1]
      rw [hwf, hlw]; rfl
    · have hwf : weightFin5 v = 2 := Fin.ext h2
      have hlw : lowWt3 v = 2 := by simp [lowWt3, h2]
      rw [hwf, hlw]; rfl
  · rw [top5Prof_lagW3]
    have hwf : weightFin5 (lagW3 n) = 3 := by revert n; decide
    rw [hwf]; rfl
  · rw [top5Prof_top4V, weightFin5_top4V]; rfl

/-- The top-slope layer coefficient `a_S(x₀, x₁, x₂) ∈ K[x₀, x₁, x₂]` of `X_T * ∏_{n ∈ S} X_{lagW3 n}`. -/
def topACoeff (P : MvPolynomial (Vertex 4) K) (S : Finset (Fin 4)) : MvPolynomial (Fin 3) K :=
  ∑ U ∈ Finset.univ.filter (fun U : Finset (Vertex 4) ↦ top4V ∈ U ∧ w3Mask U = S),
    C (P.coeff (sqExp U)) * ∏ v ∈ lowPartSet U, X (lowWt3 v)

/-- The top-free layer coefficient `b_S(x₀, x₁, x₂) ∈ K[x₀, x₁, x₂]` of `∏_{n ∈ S} X_{lagW3 n}`. -/
def topBCoeff (P : MvPolynomial (Vertex 4) K) (S : Finset (Fin 4)) : MvPolynomial (Fin 3) K :=
  ∑ U ∈ Finset.univ.filter (fun U : Finset (Vertex 4) ↦ top4V ∉ U ∧ w3Mask U = S),
    C (P.coeff (sqExp U)) * ∏ v ∈ lowPartSet U, X (lowWt3 v)

private theorem weight_lagW3_eq_three (n : Fin 4) : weight (lagW3 n) = 3 := by
  revert n; decide

private theorem prod_top5Prof_split (m : Fin 3 → K) (W : Fin 4 → K) (Z : K)
    (U : Finset (Vertex 4)) :
    ∏ v ∈ U, top5Prof m W Z v =
      (if top4V ∈ U then Z else 1) *
        (∏ n ∈ w3Mask U, W n) *
        (∏ v ∈ lowPartSet U, m (lowWt3 v)) := by
  classical
  have hpart : U = (U.filter (fun v ↦ v = top4V)) ∪
      ((U.filter (fun v ↦ weight v = 3)) ∪ lowPartSet U) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, lowPartSet]
    constructor
    · intro hv
      rcases vertex4_cases v with hle | ⟨n, rfl⟩ | rfl
      · exact Or.inr (Or.inr ⟨hv, hle⟩)
      · exact Or.inr (Or.inl ⟨hv, weight_lagW3_eq_three n⟩)
      · exact Or.inl ⟨hv, rfl⟩
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
  have hdisj1 : Disjoint (U.filter (fun v ↦ v = top4V))
      ((U.filter (fun v ↦ weight v = 3)) ∪ lowPartSet U) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have hvt : v = top4V := (Finset.mem_filter.mp hv1).2
    subst hvt
    rcases Finset.mem_union.mp hv2 with h3 | h2
    · have : weight top4V = 3 := (Finset.mem_filter.mp h3).2
      have : weight top4V = 4 := by decide
      omega
    · have : weight top4V ≤ 2 := (Finset.mem_filter.mp h2).2
      have : weight top4V = 4 := by decide
      omega
  have hdisj2 : Disjoint (U.filter (fun v ↦ weight v = 3)) (lowPartSet U) := by
    rw [Finset.disjoint_left]
    intro v h3 h2
    have := (Finset.mem_filter.mp h3).2
    have := (Finset.mem_filter.mp h2).2
    omega
  conv_lhs => rw [hpart]
  rw [Finset.prod_union hdisj1, Finset.prod_union hdisj2]
  have hp_top : ∏ v ∈ U.filter (fun v ↦ v = top4V), top5Prof m W Z v =
      if top4V ∈ U then Z else 1 := by
    by_cases ht : top4V ∈ U
    · have hfilt : U.filter (fun v ↦ v = top4V) = {top4V} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ ht, h⟩⟩
      rw [hfilt, Finset.prod_singleton, top5Prof_top4V, ite_eq_left ht]
    · have hfilt : U.filter (fun v ↦ v = top4V) = ∅ := by
        ext v; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hv heq; exact ht (heq ▸ hv)
      rw [hfilt, Finset.prod_empty, ite_eq_right ht]
  have hp_w3 : ∏ v ∈ U.filter (fun v ↦ weight v = 3), top5Prof m W Z v =
      ∏ n ∈ w3Mask U, W n := by
    symm
    refine Finset.prod_bij (fun n _ ↦ lagW3 n) (fun n hn ↦ ?_)
      (fun a _ b _ h ↦ lagW3_injective h) (fun v hv ↦ ?_) (fun n _ ↦ (top5Prof_lagW3 m W Z n).symm)
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).2, weight_lagW3_eq_three n⟩
    · rcases vertex4_cases v with hle | ⟨n, rfl⟩ | rfl
      · have := (Finset.mem_filter.mp hv).2; omega
      · exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ n, (Finset.mem_filter.mp hv).1⟩, rfl⟩
      · have h3 := (Finset.mem_filter.mp hv).2
        have h4 : weight top4V = 4 := by decide
        omega
  have hp_low : ∏ v ∈ lowPartSet U, top5Prof m W Z v = ∏ v ∈ lowPartSet U, m (lowWt3 v) :=
    Finset.prod_congr rfl fun v hv ↦ top5Prof_of_le_two m W Z (Finset.mem_filter.mp hv).2
  rw [hp_top, hp_w3, hp_low, mul_assoc]

/-- **Exact all-degree top-5 evaluation identity**:
`P(top5Prof m W Z) = Z * ∑ S, a_S(m) W^S + ∑ S, b_S(m) W^S`. -/
theorem eval_top5Prof {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (m : Fin 3 → K) (W : Fin 4 → K) (Z : K) :
    eval (top5Prof m W Z) P =
      Z * (∑ S : Finset (Fin 4), eval m (topACoeff P S) * ∏ n ∈ S, W n) +
      (∑ S : Finset (Fin 4), eval m (topBCoeff P S) * ∏ n ∈ S, W n) := by
  classical
  conv_lhs => rw [eq_sum_sqExp_of_multiaffine hMA]
  simp only [map_sum, map_mul, eval_C, map_prod, eval_X, prod_top5Prof_split]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun U : Finset (Vertex 4) ↦ top4V ∈ U)]
  congr 1
  · rw [Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := w3Mask) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [topACoeff, map_sum, map_mul, eval_C, map_prod, eval_X, Finset.sum_mul, Finset.mul_sum]
    have hfilt : (Finset.univ.filter fun U : Finset (Vertex 4) ↦ top4V ∈ U).filter (fun U ↦ w3Mask U = S) =
        Finset.univ.filter fun U : Finset (Vertex 4) ↦ top4V ∈ U ∧ w3Mask U = S := by
      ext U; simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    obtain ⟨ht, hmask⟩ := (Finset.mem_filter.mp hU).2
    rw [ite_eq_left ht, hmask]; ring
  · rw [← Finset.sum_fiberwise_of_maps_to (g := w3Mask) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [topBCoeff, map_sum, map_mul, eval_C, map_prod, eval_X, Finset.sum_mul]
    have hfilt : (Finset.univ.filter fun U : Finset (Vertex 4) ↦ top4V ∉ U).filter (fun U ↦ w3Mask U = S) =
        Finset.univ.filter fun U : Finset (Vertex 4) ↦ top4V ∉ U ∧ w3Mask U = S := by
      ext U; simp
    rw [hfilt]
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    obtain ⟨ht, hmask⟩ := (Finset.mem_filter.mp hU).2
    rw [ite_eq_right ht, hmask]; ring

theorem eval_top5Prof_pderiv_top4V {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (m : Fin 3 → K) (W : Fin 4 → K) (Z : K) :
    eval (top5Prof m W Z) (pderiv top4V P) =
      ∑ S : Finset (Fin 4), eval m (topACoeff P S) * ∏ n ∈ S, W n := by
  have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (top5Prof m W Z) 1
  have hdiff : eval (top5Prof m W Z) (pderiv top4V P) =
      eval (update (top5Prof m W Z) top4V 1) P - eval (update (top5Prof m W Z) top4V 0) P := by
    linear_combination -h1
  have hupd (y : K) : update (top5Prof m W Z) top4V y = top5Prof m W y := by
    funext v
    by_cases hv : v = top4V
    · subst hv; simp [top5Prof_top4V]
    · rw [update_of_ne hv]
      rcases vertex4_cases v with hle | ⟨n, rfl⟩ | rfl
      · simp [top5Prof_of_le_two _ _ _ hle]
      · simp [top5Prof_lagW3]
      · exact absurd rfl hv
  rw [hdiff, hupd 1, hupd 0, eval_top5Prof hMA, eval_top5Prof hMA]
  ring

theorem eval_allDegA_eq_sum_topACoeff {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (m : Fin 3 → K) (x₃ : K) :
    eval ![m 0, m 1, m 2, x₃] (allDegA P) =
      ∑ s ∈ Finset.range 5,
        (∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin 4)), eval m (topACoeff P S)) * x₃ ^ s := by
  have h1 := eval_top5Prof_pderiv_top4V hMA m (fun _ ↦ x₃) 0
  rw [top5Prof_layer, eval_pderiv_top4V_layer_allDeg hMA] at h1
  have hvec : (![ (![m 0, m 1, m 2, x₃, 0] : Fin 5 → K) 0,
      (![m 0, m 1, m 2, x₃, 0] : Fin 5 → K) 1,
      (![m 0, m 1, m 2, x₃, 0] : Fin 5 → K) 2,
      (![m 0, m 1, m 2, x₃, 0] : Fin 5 → K) 3 ] : Fin 4 → K) = ![m 0, m 1, m 2, x₃] := by
    funext i; fin_cases i <;> rfl
  rw [hvec] at h1
  rw [h1]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range 5)
    (fun (S : Finset (Fin 4)) _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (show S.card ≤ 4 from Finset.card_le_univ S)))]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_mul]
  have hfilt : (Finset.univ : Finset (Finset (Fin 4))).filter (fun S ↦ S.card = s) =
      Finset.powersetCard s Finset.univ := by
    ext S; simp [Finset.mem_powersetCard]
  rw [hfilt]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.prod_const, (Finset.mem_powersetCard.mp hS).2]

theorem eval_allDegB_eq_sum_topBCoeff {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (m : Fin 3 → K) (x₃ : K) :
    eval ![m 0, m 1, m 2, x₃] (allDegB P) =
      ∑ s ∈ Finset.range 5,
        (∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin 4)), eval m (topBCoeff P S)) * x₃ ^ s := by
  have h1 := eval_top5Prof hMA m (fun _ ↦ x₃) 0
  rw [top5Prof_layer, ← eval_layerPoly, layerPoly_eq_allDegA_B hMA] at h1
  simp only [map_add, map_mul, eval_rename, eval_X, zero_mul, zero_add] at h1
  have h4 : (![m 0, m 1, m 2, x₃, 0] : Fin 5 → K) 4 = 0 := rfl
  have hcs : (![m 0, m 1, m 2, x₃, 0] ∘ (Fin.castSucc : Fin 4 → Fin 5)) = ![m 0, m 1, m 2, x₃] := by
    funext i; fin_cases i <;> rfl
  rw [h4, hcs, mul_zero, zero_add] at h1
  rw [h1]
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range 5)
    (fun (S : Finset (Fin 4)) _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (show S.card ≤ 4 from Finset.card_le_univ S)))]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_mul]
  have hfilt : (Finset.univ : Finset (Finset (Fin 4))).filter (fun S ↦ S.card = s) =
      Finset.powersetCard s Finset.univ := by
    ext S; simp [Finset.mem_powersetCard]
  rw [hfilt]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [Finset.prod_const, (Finset.mem_powersetCard.mp hS).2]

/-- Over an infinite field, `allDegA P = 0` forces `∑_{|S|=s} topACoeff P S = 0` for every
`s ∈ {0, 1, 2, 3, 4}`! In particular `topACoeff P Finset.univ = 0` and `topACoeff P ∅ = 0`
in ALL degrees `d ≤ 16`! -/
theorem sum_topACoeff_eq_zero_of_allDegA_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hA : allDegA P = 0) {s : ℕ} (hs : s < 5) :
    ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin 4)), topACoeff P S = 0 := by
  classical
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial (Fin 3) K)) one_ne_zero fun m _ ↦ ?_
  let q : Polynomial K := ∑ k ∈ Finset.range 5,
    Polynomial.C (∑ S ∈ Finset.powersetCard k (Finset.univ : Finset (Fin 4)), eval m (topACoeff P S)) *
      Polynomial.X ^ k
  have hq0 : q = 0 := by
    by_contra hne
    have hinf : (Set.univ : Set K).Infinite := Set.infinite_univ
    have hsub : (Set.univ : Set K) ⊆ (q.roots.toFinset : Set K) := fun x₃ _ ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
      simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, ← eval_allDegA_eq_sum_topACoeff hMA m x₃,
        hA, map_zero]
    exact hinf ((q.roots.toFinset.finite_toSet).subset hsub)
  have hc := congrArg (fun p : Polynomial K ↦ p.coeff s) hq0
  simp only [q, Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow] at hc
  rw [Finset.sum_eq_single s] at hc
  · simpa [map_sum] using hc
  · intro k _ hks; simp [Ne.symm hks]
  · intro hnot; exact absurd (Finset.mem_range.mpr hs) hnot

theorem topACoeff_univ_eq_zero_of_allDegA_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hA : allDegA P = 0) :
    topACoeff P Finset.univ = 0 := by
  have h := sum_topACoeff_eq_zero_of_allDegA_eq_zero hMA hA (s := 4) (by omega)
  have h4 : Finset.powersetCard 4 (Finset.univ : Finset (Fin 4)) = {Finset.univ} := by decide
  rw [h4, Finset.sum_singleton] at h
  exact h

theorem topACoeff_empty_eq_zero_of_allDegA_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hA : allDegA P = 0) :
    topACoeff P ∅ = 0 := by
  have h := sum_topACoeff_eq_zero_of_allDegA_eq_zero hMA hA (s := 0) (by omega)
  have h0 : Finset.powersetCard 0 (Finset.univ : Finset (Fin 4)) = {∅} := by decide
  rw [h0, Finset.sum_singleton] at h
  exact h

end Top5Decomp

/-! ## Active pole slot & 2D diagonal-order-2 characterization -/

section ActivePoleSlot

variable {K : Type*} [Field K]

/-- Diagonal weight-3 partial derivative `r_n(x₀, x₁, x₂, x₃) = (∂_{W_n} Abar)(x₃, x₃, x₃, x₃)`. -/
def topAWeight3Deriv (P : MvPolynomial (Vertex 4) K) (n : Fin 4) : MvPolynomial (Fin 4) K :=
  ∑ S ∈ (Finset.univ : Finset (Finset (Fin 4))).filter (n ∈ ·),
    rename Fin.castSucc (topACoeff P S) * X 3 ^ (S.card - 1)

theorem sum_topAWeight3Deriv_eq_zero_of_allDegA_eq_zero [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (hA : allDegA P = 0) :
    ∑ n : Fin 4, topAWeight3Deriv P n = 0 := by
  classical
  have hswap : ∑ n : Fin 4, topAWeight3Deriv P n =
      ∑ s ∈ Finset.range 5,
        (C (s : K) * ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin 4)),
          rename Fin.castSucc (topACoeff P S)) * X 3 ^ (s - 1) := by
    simp only [topAWeight3Deriv]
    -- Rewrite using indicator `if n ∈ S`
    have h1 : (∑ n : Fin 4, ∑ S ∈ (Finset.univ : Finset (Finset (Fin 4))).filter (n ∈ ·),
        rename Fin.castSucc (topACoeff P S) * X 3 ^ (S.card - 1)) =
      ∑ S : Finset (Fin 4),
        (C (S.card : K) * rename Fin.castSucc (topACoeff P S)) * X 3 ^ (S.card - 1) := by
      trans (∑ n : Fin 4, ∑ S : Finset (Fin 4),
          if n ∈ S then rename Fin.castSucc (topACoeff P S) * X 3 ^ (S.card - 1) else 0)
      · refine Finset.sum_congr rfl fun n _ ↦ by rw [Finset.sum_filter]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [← Finset.sum_filter]
        have hfilt : (Finset.univ : Finset (Fin 4)).filter (· ∈ S) = S := by ext n; simp
        rw [hfilt, Finset.sum_const, nsmul_eq_mul, ← map_natCast C, mul_assoc]
    rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range 5)
      (fun (S : Finset (Fin 4)) _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (show S.card ≤ 4 from Finset.card_le_univ S)))]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hfilt : (Finset.univ : Finset (Finset (Fin 4))).filter (fun S ↦ S.card = s) =
        Finset.powersetCard s Finset.univ := by ext S; simp [Finset.mem_powersetCard]
    rw [hfilt, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [(Finset.mem_powersetCard.mp hS).2]
  rw [hswap]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  rw [← map_sum, sum_topACoeff_eq_zero_of_allDegA_eq_zero hMA hA (Finset.mem_range.mp hs),
    map_zero, mul_zero, zero_mul]

/-- **Universal Active Pole Slot Lemma**: for ANY nonzero vector `r : Fin 4 → K` summing to zero,
there exists `k ∈ {0, 4, 2}` such that ALL FOUR `r (dIdx j k)` (`j ≠ k`) are nonzero! -/
theorem exists_active_pole_slot {r : Fin 4 → K}
    (hr_ne : ∃ n : Fin 4, r n ≠ 0) (hr_sum : ∑ n : Fin 4, r n = 0) :
    ∃ k : Fin 5, (k = 0 ∨ k = 4 ∨ k = 2) ∧ ∀ j : Fin 5, j ≠ k → r (dIdx j k) ≠ 0 := by
  by_cases h0 : r 0 ≠ 0
  · refine ⟨0, Or.inl rfl, fun j hj ↦ ?_⟩
    have hd : dIdx j 0 = 0 := by revert j hj; decide
    rwa [hd]
  · push Not at h0
    by_cases h3 : r 3 ≠ 0
    · refine ⟨4, Or.inr (Or.inl rfl), fun j hj ↦ ?_⟩
      have hd : dIdx j 4 = 3 := by revert j hj; decide
      rwa [hd]
    · push Not at h3
      rw [Fin.sum_univ_four, h0, h3, zero_add, add_zero] at hr_sum
      have h1 : r 1 ≠ 0 := by
        intro h10
        have h20 : r 2 = 0 := by linear_combination hr_sum - h10
        obtain ⟨n, hn⟩ := hr_ne
        fin_cases n <;> simp_all
      have h2 : r 2 ≠ 0 := fun h20 ↦ h1 (by linear_combination hr_sum - h20)
      refine ⟨2, Or.inr (Or.inr rfl), fun j hj ↦ ?_⟩
      fin_cases j
      · simpa [dIdx] using h1
      · simpa [dIdx] using h1
      · exact absurd rfl hj
      · simpa [dIdx] using h2
      · simpa [dIdx] using h2

/-- **Exact 2D quadratic characterization of `r = 0`**:
if `allDegA P = 0` and ALL FOUR diagonal weight-3 derivatives `topAWeight3Deriv P n = 0`,
then `topACoeff P S = 0` for EVERY `S` with `S.card ≠ 2`, and `∑_{n ∈ S, |S|=2} topACoeff P S = 0`
for all `n : Fin 4` (forcing `Abar_x(W)` into the 2D space `span{(W₀-W₁)(W₂-W₃), (W₀-W₂)(W₁-W₃)}`)! -/
theorem topACoeff_vanish_of_rVec_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hA : allDegA P = 0)
    (hr0 : ∀ n : Fin 4, topAWeight3Deriv P n = 0) :
    (∀ S : Finset (Fin 4), S.card ≠ 2 → topACoeff P S = 0) ∧
    (∀ n : Fin 4, ∑ S ∈ (Finset.powersetCard 2 Finset.univ).filter (n ∈ ·), topACoeff P S = 0) := by
  classical
  -- For each `n` and each `s ∈ {1, 2, 3}`, extract coefficient of `X 3 ^ (s - 1)` in `topAWeight3Deriv P n = 0`!
  have hsum_deg : ∀ (n : Fin 4) (s : ℕ), 1 ≤ s → s ≤ 3 →
      ∑ S ∈ (Finset.powersetCard s Finset.univ).filter (n ∈ ·), topACoeff P S = 0 := by
    intro n s hs1 hs3
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (g := (1 : MvPolynomial (Fin 3) K)) one_ne_zero fun m _ ↦ ?_
    let q : Polynomial K := ∑ k ∈ Finset.Ico 1 4,
      Polynomial.C (∑ S ∈ (Finset.powersetCard k Finset.univ).filter (n ∈ ·), eval m (topACoeff P S)) *
        Polynomial.X ^ (k - 1)
    have hq0 : q = 0 := by
      by_contra hne
      have hinf : (Set.univ : Set K).Infinite := Set.infinite_univ
      have hsub : (Set.univ : Set K) ⊆ (q.roots.toFinset : Set K) := fun x₃ _ ↦ by
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
        have h0 := congrArg (MvPolynomial.eval ![m 0, m 1, m 2, x₃]) (hr0 n)
        rw [map_zero] at h0
        simp only [topAWeight3Deriv, map_sum, map_mul, eval_rename, map_pow, eval_X] at h0
        have hcs3 : (![m 0, m 1, m 2, x₃] ∘ (Fin.castSucc : Fin 3 → Fin 4)) = m := by
          funext i; fin_cases i <;> rfl
        have h3 : (![m 0, m 1, m 2, x₃] : Fin 4 → K) 3 = x₃ := rfl
        simp only [hcs3, h3] at h0
        rw [← h0]
        simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
        -- Group `(univ.filter (n ∈ ·))` by `S.card` (noting `S.card = 0` impossible since `n ∈ S`,
        -- and `S.card = 4` has `topACoeff P univ = 0`!)
        rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Ico 1 5)
          (fun S hS ↦ Finset.mem_Ico.mpr ⟨Finset.card_pos.mpr ⟨n, (Finset.mem_filter.mp hS).2⟩,
            Nat.lt_succ_of_le (show S.card ≤ 4 from Finset.card_le_univ S)⟩)]
        have hsplit : Finset.Ico 1 5 = insert 4 (Finset.Ico 1 4) := by decide
        rw [hsplit, Finset.sum_insert (by decide)]
        have h4zero : ∑ S ∈ ((Finset.univ : Finset (Finset (Fin 4))).filter (n ∈ ·)).filter (fun S ↦ S.card = 4),
            eval m (topACoeff P S) * x₃ ^ (S.card - 1) = 0 := by
          refine Finset.sum_eq_zero fun S hS ↦ ?_
          have hc4 : S.card = 4 := (Finset.mem_filter.mp hS).2
          have hSu : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hc4)
          rw [hSu, topACoeff_univ_eq_zero_of_allDegA_eq_zero hMA hA, map_zero, zero_mul]
        rw [h4zero, zero_add]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hfilt : ((Finset.univ : Finset (Finset (Fin 4))).filter (n ∈ ·)).filter (fun S ↦ S.card = k) =
            (Finset.powersetCard k Finset.univ).filter (n ∈ ·) := by
          ext S; simp [Finset.mem_powersetCard, and_comm]
        rw [hfilt]
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        rw [(Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2]
      exact hinf ((q.roots.toFinset.finite_toSet).subset hsub)
    have hc := congrArg (fun p : Polynomial K ↦ p.coeff (s - 1)) hq0
    simp only [q, Polynomial.coeff_zero, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow] at hc
    rw [Finset.sum_eq_single s] at hc
    · simpa [map_sum] using hc
    · intro k hk hks
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hneq : s - 1 ≠ k - 1 := by omega
      simp [hneq]
    · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨hs1, by omega⟩) hnot
  refine ⟨fun S hcard ↦ ?_, fun n ↦ hsum_deg n 2 (by omega) (by omega)⟩
  have hle : S.card ≤ 4 := Finset.card_le_univ S
  have hcases : S.card = 0 ∨ S.card = 1 ∨ S.card = 3 ∨ S.card = 4 := by omega
  rcases hcases with h0 | h1 | h3 | h4
  · rw [Finset.card_eq_zero.mp h0]; exact topACoeff_empty_eq_zero_of_allDegA_eq_zero hMA hA
  · obtain ⟨n, rfl⟩ := Finset.card_eq_one.mp h1
    have h := hsum_deg n 1 le_rfl (by omega)
    have hfilt : (Finset.powersetCard 1 (Finset.univ : Finset (Fin 4))).filter (n ∈ ·) = {{n}} := by
      ext T; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hc1, hnT⟩
        obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hc1
        rw [Finset.mem_singleton.mp hnT]
      · rintro rfl; simp
    rwa [hfilt, Finset.sum_singleton] at h
  · -- For `S.card = 3`, `S = univ.erase n` for unique `n`, and `∑_{n ∈ T, |T|=3} a_T = ∑_{|T|=3} a_T - a_{univ.erase n} = -a_S = 0`!
    obtain ⟨n, hnS⟩ : ∃ n : Fin 4, n ∉ S := by
      by_contra hall; push Not at hall
      have := Finset.eq_univ_iff_forall.mpr hall
      rw [this, Finset.card_univ, Fintype.card_fin] at h3; omega
    have hSe : S = Finset.univ.erase n := by
      refine Finset.eq_of_subset_of_card_le (fun m hm ↦ Finset.mem_erase.mpr ⟨fun hmn ↦ hnS (hmn ▸ hm), Finset.mem_univ m⟩) ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ n), Finset.card_univ, Fintype.card_fin]; omega
    have hsum3 := sum_topACoeff_eq_zero_of_allDegA_eq_zero hMA hA (s := 3) (by omega)
    have hsum_in := hsum_deg n 3 (by omega) le_rfl
    have hpart : (Finset.powersetCard 3 (Finset.univ : Finset (Fin 4))) =
        insert S ((Finset.powersetCard 3 (Finset.univ : Finset (Fin 4))).filter (n ∈ ·)) := by
      ext T
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and]
      constructor
      · intro hT3
        by_cases hnT : n ∈ T
        · exact Or.inr ⟨hT3, hnT⟩
        · left
          rw [hSe]
          refine Finset.eq_of_subset_of_card_le
            (fun m hm ↦ Finset.mem_erase.mpr ⟨fun hmn ↦ hnT (hmn ▸ hm), Finset.mem_univ m⟩) ?_
          rw [Finset.card_erase_of_mem (Finset.mem_univ n), Finset.card_univ, Fintype.card_fin]; omega
      · rintro (rfl | ⟨hT3, _⟩)
        · exact h3
        · exact hT3
    have hnot : S ∉ (Finset.powersetCard 3 (Finset.univ : Finset (Fin 4))).filter (n ∈ ·) := by
      simp [hnS]
    rw [hpart, Finset.sum_insert hnot, hsum_in, add_zero] at hsum3
    exact hsum3
  · rw [Finset.eq_univ_of_card S (by simpa using h4)]
    exact topACoeff_univ_eq_zero_of_allDegA_eq_zero hMA hA

end ActivePoleSlot

/-! ## All-degree leading-pole blowup identity & top-degree rigidity (`k = 0, 4, 2`) -/

section LeadingPoleAllDeg

variable {K : Type*} [Field K]

/-- Homogeneous degree-`s` multiaffine form on `Fin 4`. -/
def homogForm (c : Finset (Fin 4) → K) (s : ℕ) (W : Fin 4 → K) : K :=
  ∑ S ∈ Finset.powersetCard s (Finset.univ : Finset (Fin 4)), c S * ∏ n ∈ S, W n

/-- Partial derivative of `homogForm c s` with respect to `m₀ : Fin 4`. -/
def homogDeriv (c : Finset (Fin 4) → K) (s : ℕ) (m₀ : Fin 4) (W : Fin 4 → K) : K :=
  ∑ S ∈ (Finset.powersetCard s (Finset.univ : Finset (Fin 4))).filter (m₀ ∈ ·),
    c S * ∏ n ∈ S.erase m₀, W n

/-- For `k = 0`, the `i = 1` leading-pole identity cancels `y₁` completely and yields the
unconstrained 3-variable identity `B_*(u) * A_0(u) = B_0(u) * A_*(u)` for ALL `u : Fin 3 → K`! -/
theorem leading_pole_k0_unconstrained [Infinite K]
    {a b : Finset (Fin 4) → K} {sA sB : ℕ} {r : Fin 4 → K}
    (hr0 : r 0 ≠ 0) (hr_sum : ∑ n : Fin 4, r n = 0)
    (hpole : ∀ t : Fin 5 → K, (∀ j : Fin 5, j ≠ 0 → t j ≠ 0) →
      (∑ n : Fin 4, r n * t ((0 : Fin 5).succAbove n) = 0) →
      let y : Fin 5 → K := fun j ↦ (r 0 * t j)⁻¹
      homogForm b sB (y ∘ (0 : Fin 5).succAbove) *
        homogDeriv a sA 0 (y ∘ (1 : Fin 5).succAbove) =
      homogDeriv b sB 0 (y ∘ (1 : Fin 5).succAbove) *
        homogForm a sA (y ∘ (0 : Fin 5).succAbove)) :
    ∀ u : Fin 3 → K,
      let W : Fin 4 → K := ![0, u 0, u 1, u 2]
      homogForm b sB W * homogDeriv a sA 0 W = homogDeriv b sB 0 W * homogForm a sA W := by
  classical
  let Wpoly : Fin 4 → MvPolynomial (Fin 3) K := ![0, X 0, X 1, X 2]
  let AstarP : MvPolynomial (Fin 3) K :=
    ∑ S ∈ Finset.powersetCard sA (Finset.univ : Finset (Fin 4)), C (a S) * ∏ n ∈ S, Wpoly n
  let BstarP : MvPolynomial (Fin 3) K :=
    ∑ S ∈ Finset.powersetCard sB (Finset.univ : Finset (Fin 4)), C (b S) * ∏ n ∈ S, Wpoly n
  let A0P : MvPolynomial (Fin 3) K :=
    ∑ S ∈ (Finset.powersetCard sA (Finset.univ : Finset (Fin 4))).filter ((0 : Fin 4) ∈ ·),
      C (a S) * ∏ n ∈ S.erase 0, Wpoly n
  let B0P : MvPolynomial (Fin 3) K :=
    ∑ S ∈ (Finset.powersetCard sB (Finset.univ : Finset (Fin 4))).filter ((0 : Fin 4) ∈ ·),
      C (b S) * ∏ n ∈ S.erase 0, Wpoly n
  have hev (u : Fin 3 → K) :
      eval u (BstarP * A0P - B0P * AstarP) =
        homogForm b sB ![0, u 0, u 1, u 2] * homogDeriv a sA 0 ![0, u 0, u 1, u 2] -
        homogDeriv b sB 0 ![0, u 0, u 1, u 2] * homogForm a sA ![0, u 0, u 1, u 2] := by
    have hW (n : Fin 4) : eval u (Wpoly n) = (![0, u 0, u 1, u 2] : Fin 4 → K) n := by
      fin_cases n <;> simp [Wpoly]
    simp only [BstarP, A0P, B0P, AstarP, homogForm, homogDeriv, map_sub, map_mul, map_sum,
      eval_C, map_prod, hW]
  -- Nonzero locus polynomial `G(u) = u₀ u₁ u₂ (r₁ u₁ u₂ + r₂ u₀ u₂ + r₃ u₀ u₁)`!
  let LinP : MvPolynomial (Fin 3) K :=
    C (r 1) * X 1 * X 2 + C (r 2) * X 0 * X 2 + C (r 3) * X 0 * X 1
  have hLin_ne : LinP ≠ 0 := by
    intro h0
    have h1 : eval ![0, 1, 1] LinP = 0 := by rw [h0, map_zero]
    have h2 : eval ![1, 0, 1] LinP = 0 := by rw [h0, map_zero]
    have h3 : eval ![1, 1, 0] LinP = 0 := by rw [h0, map_zero]
    have h1' : r 1 = 0 := by simpa [LinP] using h1
    have h2' : r 2 = 0 := by simpa [LinP] using h2
    have h3' : r 3 = 0 := by simpa [LinP] using h3
    rw [Fin.sum_univ_four, h1', h2', h3', add_zero, add_zero, add_zero] at hr_sum
    exact hr0 hr_sum
  let G : MvPolynomial (Fin 3) K := X 0 * X 1 * X 2 * LinP
  have hG_ne : G ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) (X_ne_zero 2)) hLin_ne
  -- Helper: split `homogForm c s ![y₁, u₀, u₁, u₂] = y₁ * homogDeriv c s 0 ![0, u₀, u₁, u₂] + homogForm c s ![0, u₀, u₁, u₂]`!
  have hsplit_form (c : Finset (Fin 4) → K) (s : ℕ) (y₁ : K) (u : Fin 3 → K) :
      homogForm c s ![y₁, u 0, u 1, u 2] =
        y₁ * homogDeriv c s 0 ![0, u 0, u 1, u 2] + homogForm c s ![0, u 0, u 1, u 2] := by
    unfold homogForm homogDeriv
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.powersetCard s Finset.univ) ((0 : Fin 4) ∈ ·)]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have h0S : (0 : Fin 4) ∈ S := (Finset.mem_filter.mp hS).2
      rw [← Finset.mul_prod_erase S _ h0S]
      have hprod : ∏ n ∈ S.erase 0, (![y₁, u 0, u 1, u 2] : Fin 4 → K) n =
          ∏ n ∈ S.erase 0, (![0, u 0, u 1, u 2] : Fin 4 → K) n := by
        refine Finset.prod_congr rfl fun n hn ↦ ?_
        have hn0 : n ≠ 0 := (Finset.mem_erase.mp hn).1
        fin_cases n <;> first | exact absurd rfl hn0 | rfl
      rw [hprod]
      have hval0 : (![y₁, u 0, u 1, u 2] : Fin 4 → K) 0 = y₁ := rfl
      rw [hval0]; ring
    · symm
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.powersetCard s Finset.univ) ((0 : Fin 4) ∈ ·)]
      have hzero : ∑ S ∈ (Finset.powersetCard s Finset.univ).filter ((0 : Fin 4) ∈ ·),
          c S * ∏ n ∈ S, (![0, u 0, u 1, u 2] : Fin 4 → K) n = 0 :=
        Finset.sum_eq_zero fun S hS ↦ by
          rw [Finset.prod_eq_zero (Finset.mem_filter.mp hS).2 (by rfl), mul_zero]
      rw [hzero, zero_add]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      congr 1
      refine Finset.prod_congr rfl fun n hn ↦ ?_
      have hn0 : n ≠ 0 := fun h0 ↦ (Finset.mem_filter.mp hS).2 (h0 ▸ hn)
      fin_cases n <;> first | exact absurd rfl hn0 | rfl
  have hpoly0 : BstarP * A0P - B0P * AstarP = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_ne fun u hu ↦ ?_
    simp only [G, LinP, map_mul, map_add, eval_X, eval_C] at hu
    have hu0 : u 0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hu))
    have hu1 : u 1 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hu))
    have hu2 : u 2 ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hu)
    have hlin : r 1 * u 1 * u 2 + r 2 * u 0 * u 2 + r 3 * u 0 * u 1 ≠ 0 := right_ne_zero_of_mul hu
    let t₂ : K := (r 0 * u 0)⁻¹
    let t₃ : K := (r 0 * u 1)⁻¹
    let t₄ : K := (r 0 * u 2)⁻¹
    let t₁ : K := -(r 1 * t₂ + r 2 * t₃ + r 3 * t₄) / r 0
    let t : Fin 5 → K := ![0, t₁, t₂, t₃, t₄]
    have ht1_ne : t₁ ≠ 0 := by
      have hnum : r 1 * t₂ + r 2 * t₃ + r 3 * t₄ =
          (r 1 * u 1 * u 2 + r 2 * u 0 * u 2 + r 3 * u 0 * u 1) / (r 0 * u 0 * u 1 * u 2) := by
        simp only [t₂, t₃, t₄]
        field_simp [hr0, hu0, hu1, hu2]
      have hnum_ne : r 1 * t₂ + r 2 * t₃ + r 3 * t₄ ≠ 0 := by
        rw [hnum]
        exact div_ne_zero hlin (mul_ne_zero (mul_ne_zero (mul_ne_zero hr0 hu0) hu1) hu2)
      exact div_ne_zero (neg_ne_zero.mpr hnum_ne) hr0
    have ht_ne : ∀ j : Fin 5, j ≠ 0 → t j ≠ 0 := by
      intro j hj
      fin_cases j
      · exact absurd rfl hj
      · exact ht1_ne
      · exact inv_ne_zero (mul_ne_zero hr0 hu0)
      · exact inv_ne_zero (mul_ne_zero hr0 hu1)
      · exact inv_ne_zero (mul_ne_zero hr0 hu2)
    have ht_tan : ∑ n : Fin 4, r n * t ((0 : Fin 5).succAbove n) = 0 := by
      rw [Fin.sum_univ_four]
      have s0 : t ((0 : Fin 5).succAbove 0) = t₁ := rfl
      have s1 : t ((0 : Fin 5).succAbove 1) = t₂ := rfl
      have s2 : t ((0 : Fin 5).succAbove 2) = t₃ := rfl
      have s3 : t ((0 : Fin 5).succAbove 3) = t₄ := rfl
      rw [s0, s1, s2, s3]
      simp only [t₁]
      field_simp [hr0]
      ring
    have hp := hpole t ht_ne ht_tan
    dsimp only at hp
    let y : Fin 5 → K := fun j ↦ (r 0 * t j)⁻¹
    have hy2 : y 2 = u 0 := by
      change (r 0 * (r 0 * u 0)⁻¹)⁻¹ = u 0
      field_simp [hr0, hu0]
    have hy3 : y 3 = u 1 := by
      change (r 0 * (r 0 * u 1)⁻¹)⁻¹ = u 1
      field_simp [hr0, hu1]
    have hy4 : y 4 = u 2 := by
      change (r 0 * (r 0 * u 2)⁻¹)⁻¹ = u 2
      field_simp [hr0, hu2]
    have hvec0 : (y ∘ (0 : Fin 5).succAbove) = ![y 1, u 0, u 1, u 2] := by
      funext n; fin_cases n
      · rfl
      · exact hy2
      · exact hy3
      · exact hy4
    have hderiv_eq (c : Finset (Fin 4) → K) (s : ℕ) :
        homogDeriv c s 0 (y ∘ (1 : Fin 5).succAbove) = homogDeriv c s 0 ![0, u 0, u 1, u 2] := by
      unfold homogDeriv
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      congr 1
      refine Finset.prod_congr rfl fun n hn ↦ ?_
      have hn0 : n ≠ 0 := (Finset.mem_erase.mp hn).1
      fin_cases n
      · exact absurd rfl hn0
      · exact hy2
      · exact hy3
      · exact hy4
    rw [hvec0, hderiv_eq a sA, hderiv_eq b sB, hsplit_form b sB (y 1) u,
      hsplit_form a sA (y 1) u] at hp
    rw [hev u]
    linear_combination hp
  intro u
  have h0 := congrArg (MvPolynomial.eval u) hpoly0
  rw [hev u, map_zero, sub_eq_zero] at h0
  exact h0

/-- **All-degree `b_{[4]} = 0` killing lemma at `k = 0`**:
from the unconstrained 3-variable identity `B_*(u) A_0(u) = B_0(u) A_*(u)` at `sB = 4`,
whenever `A_*(u) ≠ 0` (i.e. some `S ⊆ {1, 2, 3}` of size `sA` has `a S ≠ 0`), we immediately
get `b Finset.univ = 0`! -/
theorem leading_pole_k0_b4_eq_zero [Infinite K] {a b : Finset (Fin 4) → K} {sA : ℕ}
    (hAstar : ∃ u : Fin 3 → K, homogForm a sA ![0, u 0, u 1, u 2] ≠ 0)
    (huncon : ∀ u : Fin 3 → K,
      homogForm b 4 ![0, u 0, u 1, u 2] * homogDeriv a sA 0 ![0, u 0, u 1, u 2] =
      homogDeriv b 4 0 ![0, u 0, u 1, u 2] * homogForm a sA ![0, u 0, u 1, u 2]) :
    b Finset.univ = 0 := by
  classical
  let Wpoly : Fin 4 → MvPolynomial (Fin 3) K := ![0, X 0, X 1, X 2]
  let AstarP : MvPolynomial (Fin 3) K :=
    ∑ S ∈ Finset.powersetCard sA (Finset.univ : Finset (Fin 4)), C (a S) * ∏ n ∈ S, Wpoly n
  have hevA (u : Fin 3 → K) : eval u AstarP = homogForm a sA ![0, u 0, u 1, u 2] := by
    have hW (n : Fin 4) : eval u (Wpoly n) = (![0, u 0, u 1, u 2] : Fin 4 → K) n := by
      fin_cases n <;> simp [Wpoly]
    simp only [AstarP, homogForm, map_sum, map_mul, eval_C, map_prod, hW]
  have hAstarP_ne : AstarP ≠ 0 := by
    obtain ⟨u, hu⟩ := hAstar
    intro h0
    have h1 := congrArg (MvPolynomial.eval u) h0
    rw [hevA u, map_zero] at h1
    exact hu h1
  have hprod_ne : X 0 * X 1 * X 2 * AstarP ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)) (X_ne_zero 2)) hAstarP_ne
  obtain ⟨u, hu⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod_ne
  simp only [map_mul, eval_X, hevA u] at hu
  have hBstar0 : homogForm b 4 ![0, u 0, u 1, u 2] = 0 := by
    unfold homogForm
    have h4 : Finset.powersetCard 4 (Finset.univ : Finset (Fin 4)) = {Finset.univ} := by decide
    rw [h4, Finset.sum_singleton, Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 4)) (by rfl), mul_zero]
  have hB0 : homogDeriv b 4 0 ![0, u 0, u 1, u 2] = b Finset.univ * (u 0 * u 1 * u 2) := by
    unfold homogDeriv
    have h4 : (Finset.powersetCard 4 (Finset.univ : Finset (Fin 4))).filter ((0 : Fin 4) ∈ ·) =
        {Finset.univ} := by decide
    rw [h4, Finset.sum_singleton]
    have herase : (Finset.univ : Finset (Fin 4)).erase 0 = {1, 2, 3} := by decide
    rw [herase]
    simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
      show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 3 by decide,
      or_self, not_false_eq_true]
    change b Finset.univ * (u 0 * (u 1 * u 2)) = b Finset.univ * (u 0 * u 1 * u 2)
    ring
  have hEq := huncon u
  rw [hBstar0, zero_mul, hB0] at hEq
  have hfac : b Finset.univ * (u 0 * u 1 * u 2 * homogForm a sA ![0, u 0, u 1, u 2]) = 0 := by
    linear_combination -hEq
  exact (mul_eq_zero.mp hfac).resolve_right hu

/-- **All-degree `sA = 1` proportionality & `b_0 = 0` killing lemma at `k = 0`**:
when `sA = 1` and `a {0} ≠ 0` (with `∑ n, a {n} = 0`), the unconstrained 3-variable identity
`B_*(u) * A_0(u) = B_0(u) * A_*(u)` IMMEDIATELY forces:
- for `sB = 0`: `b ∅ = 0`!
- for `sB = 1`: `b {n} = (b {0} / a {0}) * a {n}` for ALL `n : Fin 4` (hence `∑ n, b {n} = 0`)! -/
theorem leading_pole_k0_sA1_sB0 {a b : Finset (Fin 4) → K}
    (ha0 : a {0} ≠ 0)
    (huncon : ∀ u : Fin 3 → K,
      homogForm b 0 ![0, u 0, u 1, u 2] * homogDeriv a 1 0 ![0, u 0, u 1, u 2] =
      homogDeriv b 0 0 ![0, u 0, u 1, u 2] * homogForm a 1 ![0, u 0, u 1, u 2]) :
    b ∅ = 0 := by
  have h := huncon 0
  have hB0 : homogForm b 0 ![0, 0, 0, 0] = b ∅ := by
    unfold homogForm
    have h0 : Finset.powersetCard 0 (Finset.univ : Finset (Fin 4)) = {∅} := by decide
    rw [h0]; simp
  have hBd : homogDeriv b 0 0 ![0, 0, 0, 0] = 0 := by
    unfold homogDeriv
    have h0 : (Finset.powersetCard 0 (Finset.univ : Finset (Fin 4))).filter ((0 : Fin 4) ∈ ·) = ∅ := by decide
    rw [h0]; simp
  have hAd : homogDeriv a 1 0 ![0, 0, 0, 0] = a {0} := by
    unfold homogDeriv
    have h1 : (Finset.powersetCard 1 (Finset.univ : Finset (Fin 4))).filter ((0 : Fin 4) ∈ ·) = {{0}} := by decide
    rw [h1]; simp
  rw [show (0 : Fin 3 → K) 0 = 0 from rfl, show (0 : Fin 3 → K) 1 = 0 from rfl,
    show (0 : Fin 3 → K) 2 = 0 from rfl, hB0, hBd, hAd, zero_mul] at h
  exact (mul_eq_zero.mp h).resolve_right ha0

theorem leading_pole_k0_sA1_sB1 {a b : Finset (Fin 4) → K}
    (huncon : ∀ u : Fin 3 → K,
      homogForm b 1 ![0, u 0, u 1, u 2] * homogDeriv a 1 0 ![0, u 0, u 1, u 2] =
      homogDeriv b 1 0 ![0, u 0, u 1, u 2] * homogForm a 1 ![0, u 0, u 1, u 2]) :
    ∀ n : Fin 4, b {n} * a {0} = b {0} * a {n} := by
  have hA1 (c : Finset (Fin 4) → K) (u : Fin 3 → K) :
      homogForm c 1 ![0, u 0, u 1, u 2] = c {1} * u 0 + c {2} * u 1 + c {3} * u 2 := by
    unfold homogForm
    have h1 : Finset.powersetCard 1 (Finset.univ : Finset (Fin 4)) = {{0}, {1}, {2}, {3}} := by decide
    rw [h1]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Finset.prod_singleton,
      show ({0} : Finset (Fin 4)) ≠ {1} by decide, show ({0} : Finset (Fin 4)) ≠ {2} by decide,
      show ({0} : Finset (Fin 4)) ≠ {3} by decide, show ({1} : Finset (Fin 4)) ≠ {2} by decide,
      show ({1} : Finset (Fin 4)) ≠ {3} by decide, show ({2} : Finset (Fin 4)) ≠ {3} by decide,
      or_self, not_false_eq_true]
    change c {0} * 0 + (c {1} * u 0 + (c {2} * u 1 + c {3} * u 2)) = _
    ring
  have hD1 (c : Finset (Fin 4) → K) (u : Fin 3 → K) :
      homogDeriv c 1 0 ![0, u 0, u 1, u 2] = c {0} := by
    unfold homogDeriv
    have h1 : (Finset.powersetCard 1 (Finset.univ : Finset (Fin 4))).filter ((0 : Fin 4) ∈ ·) = {{0}} := by decide
    rw [h1]; simp
  intro n
  fin_cases n
  · rfl
  · have h := huncon ![1, 0, 0]
    rw [hA1 b, hA1 a, hD1 a, hD1 b] at h
    simpa using h
  · have h := huncon ![0, 1, 0]
    rw [hA1 b, hA1 a, hD1 a, hD1 b] at h
    simpa using h
  · have h := huncon ![0, 0, 1]
    rw [hA1 b, hA1 a, hD1 a, hD1 b] at h
    simpa using h

/-- **All-degree `sA = 1` + `deg_{W} = 1` complete leading-pole collapse**:
combining `leading_pole_k0_sA1_sB1` with `∑ n, a {n} = 0` immediately forces `∑ n, b {n} = 0`,
i.e., the linear `x₃`-coefficient of `B` vanishes identically! -/
theorem leading_pole_k0_sA1_sum_b1_eq_zero {a b : Finset (Fin 4) → K}
    (ha0 : a {0} ≠ 0)
    (hasum : ∑ S ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin 4)), a S = 0)
    (huncon : ∀ u : Fin 3 → K,
      homogForm b 1 ![0, u 0, u 1, u 2] * homogDeriv a 1 0 ![0, u 0, u 1, u 2] =
      homogDeriv b 1 0 ![0, u 0, u 1, u 2] * homogForm a 1 ![0, u 0, u 1, u 2]) :
    ∑ S ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin 4)), b S = 0 := by
  have hprop := leading_pole_k0_sA1_sB1 huncon
  have h1 : Finset.powersetCard 1 (Finset.univ : Finset (Fin 4)) = {{0}, {1}, {2}, {3}} := by decide
  rw [h1] at hasum ⊢
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    show ({0} : Finset (Fin 4)) ≠ {1} by decide, show ({0} : Finset (Fin 4)) ≠ {2} by decide,
    show ({0} : Finset (Fin 4)) ≠ {3} by decide, show ({1} : Finset (Fin 4)) ≠ {2} by decide,
    show ({1} : Finset (Fin 4)) ≠ {3} by decide, show ({2} : Finset (Fin 4)) ≠ {3} by decide,
    or_self, not_false_eq_true] at hasum ⊢
  have hmul : (b {0} + (b {1} + (b {2} + b {3}))) * a {0} = 0 := by
    linear_combination hprop 0 + hprop 1 + hprop 2 + hprop 3 + b {0} * hasum
  exact (mul_eq_zero.mp hmul).resolve_right ha0

end LeadingPoleAllDeg

/-! ## 5-Cube to Leading-Pole Bridge (`Consistent5` → unconstrained 3-variable identity at `k = 0`) -/

section FiveCubeLeadingPoleBridge

open MvPolynomial
open Cube (Vertex InitialVertex InitialData weight)
open BHCC (Consistent5 MultiAffine4 multiAffine4_polyFn polyFn slope4 lower4 upper4 lowerVal4
  upperA4 upperB4 upperScale4 crossPoly4 eval_upperA4 eval_upperB4 crossPoly4_eq_zero_of_consistent5)

variable {K : Type*} [Field K]

/-- Weight-3 degree bound on the top-slope `∂_T P` (`≤ sA`) and top-free part `P|_{X_T=0}` (`≤ sB`).
Note: for `sB = 4`, the second condition is vacuously true for ALL polynomials of ANY degree `d ≤ 16`. -/
def HasTopW3DegLe (P : MvPolynomial (Vertex 4) K) (sA sB : ℕ) : Prop :=
  (∀ U : Finset (Vertex 4), top4V ∈ U → sA < (w3Mask U).card → P.coeff (sqExp U) = 0) ∧
  (∀ U : Finset (Vertex 4), top4V ∉ U → sB < (w3Mask U).card → P.coeff (sqExp U) = 0)

/-- The weight-3 vertex in the 5-cube with `false` at coordinate `0` and coordinate `j` (`j ≠ 0`). -/
def w3Of0 (j : Fin 5) : Vertex 5 := fun a ↦ (a != 0) && (a != j)

private theorem weight_w3Of0 {j : Fin 5} (hj : j ≠ 0) : weight (w3Of0 j) = 3 := by
  revert j hj; decide

private theorem w3Of0_inj {j₁ j₂ : Fin 5} (h₁ : j₁ ≠ 0) (h₂ : j₂ ≠ 0)
    (h : w3Of0 j₁ = w3Of0 j₂) : j₁ = j₂ := by
  revert j₁ j₂ h₁ h₂ h; decide

private theorem insertNth_zero_false_lagW3 (n : Fin 4) :
    Fin.insertNth (0 : Fin 5) false (lagW3 n) = w3Of0 n.succ := by
  revert n; decide

private theorem insertNth_ne_zero_false_lagW3_zero {j : Fin 5} (hj : j ≠ 0) :
    Fin.insertNth j false (lagW3 0) = w3Of0 j := by
  revert j hj; decide

private theorem insertNth_ne_zero_false_lagW3_ne_zero {j : Fin 5} (hj : j ≠ 0)
    {n : Fin 4} (hn : n ≠ 0) {k : Fin 5} (hk : k ≠ 0) :
    Fin.insertNth j false (lagW3 n) ≠ w3Of0 k := by
  revert j hj n hn k hk; decide

private theorem insertNth_false_ne_w3Of0_of_le_two (j : Fin 5) {v : Vertex 4}
    (hv : weight v ≤ 2) {k : Fin 5} (hk : k ≠ 0) :
    Fin.insertNth j false v ≠ w3Of0 k := by
  intro h
  have hw := congrArg weight h
  rw [Cube.CountingCompletion.weight_insertNth, weight_w3Of0 hk] at hw
  simp at hw; omega

private theorem insertNth_zero_true_ne_w3Of0 (v : Vertex 4) {k : Fin 5} (_hk : k ≠ 0) :
    Fin.insertNth (0 : Fin 5) true v ≠ w3Of0 k := by
  intro h
  have h0 := congrFun h 0
  simp [w3Of0] at h0

private theorem weight_insertNth_true_lt_four {v : Vertex 4} (hv : weight v ≤ 2) (i : Fin 5) :
    weight (Fin.insertNth i true v : Vertex 5) < 4 := by
  rw [Cube.CountingCompletion.weight_insertNth]; simp; omega

private theorem weight_insertNth_false_lt_four {v : Vertex 4} (hv : v ≠ top4V) (j : Fin 5) :
    weight (Fin.insertNth j false v : Vertex 5) < 4 := by
  have hlt := Cube.CountingCompletion.weight_lt_of_ne_top v hv
  rw [Cube.CountingCompletion.weight_insertNth]; simp; omega

/-- 1-parameter polynomial initial data `aEpsPoly x t lam` perturbing ONLY the 4 weight-3
vertices `w3Of0 1, ..., w3Of0 4` along the tangent direction `t` with quadratic kick `lam` at `w3Of0 1`. -/
def aEpsPoly (x : Fin 4 → K) (t : Fin 5 → K) (lam : K) (w : InitialVertex 4) : Polynomial K :=
  if w.val = w3Of0 1 then
    Polynomial.C (x 3) + Polynomial.C (t 1) * Polynomial.X + Polynomial.C lam * Polynomial.X ^ 2
  else if w.val = w3Of0 2 then Polynomial.C (x 3) + Polynomial.C (t 2) * Polynomial.X
  else if w.val = w3Of0 3 then Polynomial.C (x 3) + Polynomial.C (t 3) * Polynomial.X
  else if w.val = w3Of0 4 then Polynomial.C (x 3) + Polynomial.C (t 4) * Polynomial.X
  else Polynomial.C (x ⟨weight w.val, w.prop⟩)

private theorem missCoord_insertNth_true_lagW3 (i : Fin 5) (n : Fin 4) :
    BHCC.missCoord (Fin.insertNth i true (lagW3 n)) = i.succAbove n := by
  revert i n; decide

private theorem fin4_eq_three_of_weight {w : InitialVertex 4} {j : Fin 5} (hj : j ≠ 0)
    (hw : w.val = w3Of0 j) : (⟨weight w.val, w.prop⟩ : Fin 4) = 3 :=
  Fin.ext (by change weight w.val = 3; rw [hw, weight_w3Of0 hj])

private theorem aEpsPoly_eval_zero (x : Fin 4 → K) (t : Fin 5 → K) (lam : K)
    (w : InitialVertex 4) :
    (aEpsPoly x t lam w).eval 0 = x ⟨weight w.val, w.prop⟩ := by
  unfold aEpsPoly
  by_cases h1 : w.val = w3Of0 1
  · rw [ite_eq_left h1, fin4_eq_three_of_weight (by decide) h1]; simp
  · rw [ite_eq_right h1]
    by_cases h2 : w.val = w3Of0 2
    · rw [ite_eq_left h2, fin4_eq_three_of_weight (by decide) h2]; simp
    · rw [ite_eq_right h2]
      by_cases h3 : w.val = w3Of0 3
      · rw [ite_eq_left h3, fin4_eq_three_of_weight (by decide) h3]; simp
      · rw [ite_eq_right h3]
        by_cases h4 : w.val = w3Of0 4
        · rw [ite_eq_left h4, fin4_eq_three_of_weight (by decide) h4]; simp
        · rw [ite_eq_right h4]; simp

private theorem aEpsPoly_w3Of0 (x : Fin 4 → K) (t : Fin 5 → K) (lam : K)
    (j : Fin 5) (hj : j ≠ 0) :
    aEpsPoly x t lam ⟨w3Of0 j, by rw [weight_w3Of0 hj]; omega⟩ =
      Polynomial.C (x 3) + Polynomial.C (t j) * Polynomial.X +
        (if j = 1 then Polynomial.C lam * Polynomial.X ^ 2 else 0) := by
  fin_cases j
  · exact absurd rfl hj
  · simp [aEpsPoly]
  · simp [aEpsPoly, show w3Of0 2 ≠ w3Of0 1 by decide]
  · simp [aEpsPoly, show w3Of0 3 ≠ w3Of0 1 by decide, show w3Of0 3 ≠ w3Of0 2 by decide]
  · simp [aEpsPoly, show w3Of0 4 ≠ w3Of0 1 by decide, show w3Of0 4 ≠ w3Of0 2 by decide,
      show w3Of0 4 ≠ w3Of0 3 by decide]

private theorem coeff_mul_lt_of_vanish {p q : Polynomial K} {d₁ d₂ : ℕ}
    (hp : ∀ k < d₁, p.coeff k = 0) (hq : ∀ k < d₂, q.coeff k = 0) :
    (∀ k < d₁ + d₂, (p * q).coeff k = 0) ∧
    (p * q).coeff (d₁ + d₂) = p.coeff d₁ * q.coeff d₂ := by
  constructor
  · intro k hk
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    have hsum : ab.1 + ab.2 = k := Finset.mem_antidiagonal.mp hab
    by_cases h1 : ab.1 < d₁
    · rw [hp ab.1 h1, zero_mul]
    · have h2 : ab.2 < d₂ := by omega
      rw [hq ab.2 h2, mul_zero]
  · rw [Polynomial.coeff_mul]
    rw [Finset.sum_eq_single (d₁, d₂)]
    · intro ab hab hne
      have hsum : ab.1 + ab.2 = d₁ + d₂ := Finset.mem_antidiagonal.mp hab
      by_cases h1 : ab.1 < d₁
      · rw [hp ab.1 h1, zero_mul]
      · by_cases h2 : ab.2 < d₂
        · rw [hq ab.2 h2, mul_zero]
        · exact absurd (Prod.ext (by omega) (by omega)) hne
    · intro hnot
      exact absurd (Finset.mem_antidiagonal (a := (d₁, d₂)).mpr rfl) hnot

private theorem coeff_prod_ge {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → Polynomial K) (d : ι → ℕ)
    (hf : ∀ a ∈ s, ∀ k < d a, (f a).coeff k = 0) :
    (∀ k < ∑ a ∈ s, d a, (∏ a ∈ s, f a).coeff k = 0) ∧
    (∏ a ∈ s, f a).coeff (∑ a ∈ s, d a) = ∏ a ∈ s, (f a).coeff (d a) := by
  induction s using Finset.induction with
  | empty =>
    refine ⟨fun k hk ↦ by simp at hk, by simp⟩
  | @insert a s ha ih =>
    have hih := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
    have hmul := coeff_mul_lt_of_vanish (hf a (Finset.mem_insert_self a s)) hih.1
    rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha]
    exact ⟨hmul.1, by rw [hmul.2, hih.2]⟩

private theorem eval_eval₂_poly {σ : Type*} (P : MvPolynomial σ K) (g : σ → Polynomial K) (ε : K) :
    (eval₂ Polynomial.C g P).eval ε = eval (fun v ↦ (g v).eval ε) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v ih => simp [ih]

private theorem coeff_prod_linear_one {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (c : ι → K) (f : ι → Polynomial K) (h0 : ∀ a ∈ s, (f a).coeff 0 = c a) :
    (∏ a ∈ s, f a).coeff 0 = ∏ a ∈ s, c a := by
  have h := (coeff_prod_ge s f (fun _ ↦ 0) (fun _ _ _ hk ↦ absurd hk (Nat.not_lt_zero _))).2
  simp only [Finset.sum_const_zero] at h
  rw [h]
  exact Finset.prod_congr rfl fun a ha ↦ h0 a ha

private theorem coeff_one_prod_linear {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a₀ : K) (g : ι → Polynomial K) (hg0 : ∀ a ∈ s, (g a).coeff 0 = a₀) :
    (∏ a ∈ s, g a).coeff 1 = ∑ a ∈ s, (g a).coeff 1 * a₀ ^ (s.card - 1) := by
  induction s using Finset.induction with
  | empty => simp [Polynomial.coeff_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
      Nat.add_sub_cancel]
    have hprod0 : (∏ b ∈ s, g b).coeff 0 = a₀ ^ s.card := by
      rw [coeff_prod_linear_one s (fun _ ↦ a₀) g (fun b hb ↦ hg0 b (Finset.mem_insert_of_mem hb)),
        Finset.prod_const]
    have hmul : (g a * ∏ b ∈ s, g b).coeff 1 =
        (g a).coeff 0 * (∏ b ∈ s, g b).coeff 1 + (g a).coeff 1 * (∏ b ∈ s, g b).coeff 0 := by
      rw [Polynomial.coeff_mul]
      have h1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
      rw [h1, Finset.sum_pair (by decide)]
    rw [hmul, hg0 a (Finset.mem_insert_self a s), hprod0,
      ih (fun b hb ↦ hg0 b (Finset.mem_insert_of_mem hb)), Finset.mul_sum]
    have hsum_eq : ∑ b ∈ s, a₀ * ((g b).coeff 1 * a₀ ^ (s.card - 1)) =
        ∑ b ∈ s, (g b).coeff 1 * a₀ ^ s.card := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      have hpos : 1 ≤ s.card := Finset.card_pos.mpr ⟨b, hb⟩
      have hpow : a₀ * a₀ ^ (s.card - 1) = a₀ ^ s.card := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      linear_combination (g b).coeff 1 * hpow
    rw [hsum_eq, add_comm]

private def poleLowerW (x : Fin 4 → K) (t : Fin 5 → K) (lam : K) (j : Fin 5) (n : Fin 4) :
    Polynomial K :=
  if hj0 : j = 0 then aEpsPoly x t lam ⟨w3Of0 n.succ, by rw [weight_w3Of0 (Fin.succ_ne_zero n)]; omega⟩
  else if n = 0 then aEpsPoly x t lam ⟨w3Of0 j, by rw [weight_w3Of0 hj0]; omega⟩
  else Polynomial.C (x 3)

private def poleLowerProf (x : Fin 4 → K) (t : Fin 5 → K) (lam : K) (j : Fin 5) (v : Vertex 4) :
    Polynomial K :=
  if hv : v = top4V then 0
  else aEpsPoly x t lam ⟨Fin.insertNth j false v, weight_insertNth_false_lt_four hv j⟩

private def poleL (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (t : Fin 5 → K) (lam : K)
    (j : Fin 5) : Polynomial K :=
  eval₂ Polynomial.C (poleLowerProf x t lam j) (pderiv top4V P)

private def poleN (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (t : Fin 5 → K) (lam : K)
    (j : Fin 5) : Polynomial K :=
  -(eval₂ Polynomial.C (poleLowerProf x t lam j) P)

private def poleUpperLow (x : Fin 4 → K) (t : Fin 5 → K) (lam : K) (i : Fin 5) (v : Vertex 4) :
    Polynomial K :=
  if hv : weight v ≤ 2 then
    aEpsPoly x t lam ⟨Fin.insertNth i true v, weight_insertNth_true_lt_four hv i⟩
  else 0

private def poleCleared (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (t : Fin 5 → K) (lam : K)
    (i : Fin 5) (isTop : Bool) : Polynomial K :=
  ∑ U ∈ Finset.univ.filter (fun U : Finset (Vertex 4) ↦ decide (top4V ∈ U) = isTop),
    Polynomial.C (P.coeff (sqExp U)) *
      (∏ v ∈ lowPartSet U, poleUpperLow x t lam i v) *
      (∏ n ∈ w3Mask U, poleN P x t lam (i.succAbove n)) *
      (∏ n ∈ (w3Mask U)ᶜ, poleL P x t lam (i.succAbove n))

private theorem poleLowerProf_eval_eq (x : Fin 4 → K) (t : Fin 5 → K) (lam : K)
    (j : Fin 5) (ε : K) :
    (fun v ↦ (poleLowerProf x t lam j v).eval ε) =
      top5Prof ![x 0, x 1, x 2] (fun n ↦ (poleLowerW x t lam j n).eval ε) 0 := by
  funext v
  rcases vertex4_cases v with hle | ⟨n, rfl⟩ | rfl
  · have hne : v ≠ top4V := fun h ↦ by subst h; exact absurd hle (by decide)
    rw [top5Prof_of_le_two ![x 0, x 1, x 2] _ 0 hle]
    simp only [poleLowerProf, dite_eq_right hne, aEpsPoly]
    have h1 := insertNth_false_ne_w3Of0_of_le_two j hle (k := 1) (by decide)
    have h2 := insertNth_false_ne_w3Of0_of_le_two j hle (k := 2) (by decide)
    have h3 := insertNth_false_ne_w3Of0_of_le_two j hle (k := 3) (by decide)
    have h4 := insertNth_false_ne_w3Of0_of_le_two j hle (k := 4) (by decide)
    simp only [h1, h2, h3, h4, ite_false, Polynomial.eval_C]
    have hw : weight (Fin.insertNth j false v : Vertex 5) = weight v := by
      rw [Cube.CountingCompletion.weight_insertNth]; simp
    have hw2 : weight v = 0 ∨ weight v = 1 ∨ weight v = 2 := by omega
    rcases hw2 with hw0 | hw1 | hw2
    · have hidx : (⟨weight (Fin.insertNth j false v : Vertex 5),
          weight_insertNth_false_lt_four hne j⟩ : Fin 4) = 0 := Fin.ext (by dsimp; omega)
      have hlw : lowWt3 v = 0 := by simp [lowWt3, hw0]
      rw [hidx, hlw]; rfl
    · have hidx : (⟨weight (Fin.insertNth j false v : Vertex 5),
          weight_insertNth_false_lt_four hne j⟩ : Fin 4) = 1 := Fin.ext (by dsimp; omega)
      have hlw : lowWt3 v = 1 := by simp [lowWt3, hw1]
      rw [hidx, hlw]; rfl
    · have hidx : (⟨weight (Fin.insertNth j false v : Vertex 5),
          weight_insertNth_false_lt_four hne j⟩ : Fin 4) = 2 := Fin.ext (by dsimp; omega)
      have hlw : lowWt3 v = 2 := by simp [lowWt3, hw2]
      rw [hidx, hlw]; rfl
  · have hne : lagW3 n ≠ top4V := by revert n; decide
    rw [top5Prof_lagW3]
    simp only [poleLowerProf, dite_eq_right hne, poleLowerW]
    by_cases hj0 : j = 0
    · subst hj0
      congr 1; apply congrArg (aEpsPoly x t lam); exact Subtype.ext (insertNth_zero_false_lagW3 n)
    · simp only [dite_eq_right hj0]
      by_cases hn0 : n = 0
      · subst hn0
        simp only [ite_true]
        congr 1; apply congrArg (aEpsPoly x t lam); exact Subtype.ext (insertNth_ne_zero_false_lagW3_zero hj0)
      · simp only [hn0, ite_false]
        have h1 := insertNth_ne_zero_false_lagW3_ne_zero hj0 hn0 (k := 1) (by decide)
        have h2 := insertNth_ne_zero_false_lagW3_ne_zero hj0 hn0 (k := 2) (by decide)
        have h3 := insertNth_ne_zero_false_lagW3_ne_zero hj0 hn0 (k := 3) (by decide)
        have h4 := insertNth_ne_zero_false_lagW3_ne_zero hj0 hn0 (k := 4) (by decide)
        have hidx : (⟨weight (Fin.insertNth j false (lagW3 n) : Vertex 5),
            weight_insertNth_false_lt_four hne j⟩ : Fin 4) = 3 := Fin.ext (by
          change weight (Fin.insertNth j false (lagW3 n) : Vertex 5) = 3
          rw [Cube.CountingCompletion.weight_insertNth, weight_lagW3_eq_three]; simp)
        simp [aEpsPoly, h1, h2, h3, h4, hidx]
  · simp [poleLowerProf, top5Prof_top4V]

private theorem poleL_eq_sum [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x : Fin 4 → K) (t : Fin 5 → K) (lam : K) (j : Fin 5) :
    poleL P x t lam j = ∑ S : Finset (Fin 4),
      Polynomial.C (MvPolynomial.eval ![x 0, x 1, x 2] (topACoeff P S)) *
        ∏ n ∈ S, poleLowerW x t lam j n := by
  apply Polynomial.funext; intro ε
  rw [poleL, eval_eval₂_poly, poleLowerProf_eval_eq, eval_top5Prof_pderiv_top4V hMA]
  simp [Polynomial.eval_finsetSum, Polynomial.eval_prod]

private theorem poleN_coeff_zero {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x : Fin 4 → K) (t : Fin 5 → K) (lam : K) (j : Fin 5) :
    (poleN P x t lam j).coeff 0 = -MvPolynomial.eval x (allDegB P) := by
  rw [Polynomial.coeff_zero_eq_eval_zero, poleN, Polynomial.eval_neg, eval_eval₂_poly]
  have h0 : (fun v ↦ (poleLowerProf x t lam j v).eval 0) =
      top5Prof ![x 0, x 1, x 2] (fun _ ↦ x 3) 0 := by
    rw [poleLowerProf_eval_eq]
    congr 1; funext n
    simp only [poleLowerW]
    split_ifs with h1 h2
    · rw [aEpsPoly_eval_zero]; congr 1
      exact Fin.ext (by change weight (w3Of0 n.succ) = 3; exact weight_w3Of0 (Fin.succ_ne_zero n))
    · rw [aEpsPoly_eval_zero]; congr 1
      exact Fin.ext (by change weight (w3Of0 j) = 3; exact weight_w3Of0 h1)
    · simp
  rw [h0, top5Prof_layer, ← eval_layerPoly, layerPoly_eq_allDegA_B hMA]
  simp only [map_add, map_mul, eval_rename, eval_X]
  have h4 : (![x 0, x 1, x 2, x 3, 0] : Fin 5 → K) 4 = 0 := rfl
  have hcs : (![x 0, x 1, x 2, x 3, 0] ∘ (Fin.castSucc : Fin 4 → Fin 5)) = x := by
    funext i; fin_cases i <;> rfl
  have hveq : (![ (![x 0, x 1, x 2] : Fin 3 → K) 0, (![x 0, x 1, x 2] : Fin 3 → K) 1,
      (![x 0, x 1, x 2] : Fin 3 → K) 2, x 3, 0 ] : Fin 5 → K) = ![x 0, x 1, x 2, x 3, 0] := by
    funext i; fin_cases i <;> rfl
  rw [hveq, h4, hcs, mul_zero, zero_add]

private theorem poleUpperLow_coeff_zero (x : Fin 4 → K) (t : Fin 5 → K) (lam : K)
    (i : Fin 5) {v : Vertex 4} (hv : weight v ≤ 2) :
    (poleUpperLow x t lam i v).coeff 0 = (![x 1, x 2, x 3] : Fin 3 → K) (lowWt3 v) := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp only [poleUpperLow, dite_eq_left hv]
  rw [aEpsPoly_eval_zero]
  have hw : weight (Fin.insertNth i true v : Vertex 5) = weight v + 1 := by
    rw [Cube.CountingCompletion.weight_insertNth]; simp; omega
  have hw2 : weight v = 0 ∨ weight v = 1 ∨ weight v = 2 := by omega
  rcases hw2 with hw0 | hw1 | hw2
  · have hidx : (⟨weight (Fin.insertNth i true v : Vertex 5),
        weight_insertNth_true_lt_four hv i⟩ : Fin 4) = 1 := Fin.ext (by dsimp; omega)
    have hlw : lowWt3 v = 0 := by simp [lowWt3, hw0]
    rw [hidx, hlw]; rfl
  · have hidx : (⟨weight (Fin.insertNth i true v : Vertex 5),
        weight_insertNth_true_lt_four hv i⟩ : Fin 4) = 2 := Fin.ext (by dsimp; omega)
    have hlw : lowWt3 v = 1 := by simp [lowWt3, hw1]
    rw [hidx, hlw]; rfl
  · have hidx : (⟨weight (Fin.insertNth i true v : Vertex 5),
        weight_insertNth_true_lt_four hv i⟩ : Fin 4) = 3 := Fin.ext (by dsimp; omega)
    have hlw : lowWt3 v = 2 := by simp [lowWt3, hw2]
    rw [hidx, hlw]; rfl

private theorem poleL_ne0_formula [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hA : allDegA P = 0)
    (x : Fin 4 → K) (t : Fin 5 → K) (lam : K) {j : Fin 5} (hj : j ≠ 0) :
    poleL P x t lam j =
      Polynomial.C (MvPolynomial.eval x (topAWeight3Deriv P 0) * t j) * Polynomial.X +
        (if j = 1 then Polynomial.C (MvPolynomial.eval x (topAWeight3Deriv P 0) * lam) * Polynomial.X ^ 2 else 0) := by
  classical
  let m : Fin 3 → K := ![x 0, x 1, x 2]
  have hA0_eval : ∑ S : Finset (Fin 4), MvPolynomial.eval m (topACoeff P S) * x 3 ^ S.card = 0 := by
    have h1 := eval_top5Prof_pderiv_top4V hMA m (fun _ ↦ x 3) 0
    rw [top5Prof_layer, eval_pderiv_top4V_layer_allDeg hMA] at h1
    have hvec : (![ (![m 0, m 1, m 2, x 3, 0] : Fin 5 → K) 0,
        (![m 0, m 1, m 2, x 3, 0] : Fin 5 → K) 1,
        (![m 0, m 1, m 2, x 3, 0] : Fin 5 → K) 2,
        (![m 0, m 1, m 2, x 3, 0] : Fin 5 → K) 3 ] : Fin 4 → K) = x := by
      funext i; fin_cases i <;> rfl
    rw [hvec, hA, map_zero] at h1
    simpa [Finset.prod_const] using h1.symm
  have hr0_formula : MvPolynomial.eval x (topAWeight3Deriv P 0) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin 4))).filter ((0 : Fin 4) ∈ ·),
        MvPolynomial.eval m (topACoeff P S) * x 3 ^ (S.card - 1) := by
    simp only [topAWeight3Deriv, map_sum, map_mul, eval_rename, map_pow, eval_X]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    congr 1
    exact congrArg (fun f ↦ MvPolynomial.eval f (topACoeff P S)) (funext fun i ↦ by fin_cases i <;> rfl)
  rw [poleL_eq_sum hMA]
  have hW (n : Fin 4) : poleLowerW x t lam j n =
      if n = 0 then Polynomial.C (x 3) + Polynomial.C (t j) * Polynomial.X +
        (if j = 1 then Polynomial.C lam * Polynomial.X ^ 2 else 0)
      else Polynomial.C (x 3) := by
    simp only [poleLowerW, dite_eq_right hj]
    by_cases hn0 : n = 0
    · simp only [hn0, ite_true]
      exact aEpsPoly_w3Of0 x t lam j hj
    · simp only [hn0, ite_false]
  let Δ : Polynomial K := Polynomial.C (t j) * Polynomial.X +
    (if j = 1 then Polynomial.C lam * Polynomial.X ^ 2 else 0)
  have hsplit : (∑ S : Finset (Fin 4), Polynomial.C (MvPolynomial.eval m (topACoeff P S)) *
        ∏ n ∈ S, poleLowerW x t lam j n) =
      Polynomial.C (∑ S : Finset (Fin 4), MvPolynomial.eval m (topACoeff P S) * x 3 ^ S.card) +
      Polynomial.C (∑ S ∈ (Finset.univ : Finset (Finset (Fin 4))).filter ((0 : Fin 4) ∈ ·),
        MvPolynomial.eval m (topACoeff P S) * x 3 ^ (S.card - 1)) * Δ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ ((0 : Fin 4) ∈ ·)]
    have hnot0 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ (0 : Fin 4) ∉ S),
        Polynomial.C (MvPolynomial.eval m (topACoeff P S)) * ∏ n ∈ S, poleLowerW x t lam j n =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ (0 : Fin 4) ∉ S),
          Polynomial.C (MvPolynomial.eval m (topACoeff P S) * x 3 ^ S.card) := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have h0S : (0 : Fin 4) ∉ S := (Finset.mem_filter.mp hS).2
      have hp : ∏ n ∈ S, poleLowerW x t lam j n = Polynomial.C (x 3 ^ S.card) := by
        trans ∏ _n ∈ S, Polynomial.C (x 3)
        · refine Finset.prod_congr rfl fun n hn ↦ ?_
          have hn0 : n ≠ 0 := fun h ↦ h0S (h ▸ hn)
          rw [hW n, ite_eq_right hn0]
        · rw [Finset.prod_const, ← map_pow]
      rw [hp, ← map_mul]
    have hin0 : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ (0 : Fin 4) ∈ S),
        Polynomial.C (MvPolynomial.eval m (topACoeff P S)) * ∏ n ∈ S, poleLowerW x t lam j n =
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ (0 : Fin 4) ∈ S),
          Polynomial.C (MvPolynomial.eval m (topACoeff P S) * x 3 ^ S.card)) +
        Polynomial.C (∑ S ∈ Finset.univ.filter ((0 : Fin 4) ∈ ·),
          MvPolynomial.eval m (topACoeff P S) * x 3 ^ (S.card - 1)) * Δ := by
      simp only [map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have h0S : (0 : Fin 4) ∈ S := (Finset.mem_filter.mp hS).2
      rw [← Finset.mul_prod_erase S _ h0S, hW 0, ite_eq_left rfl]
      have hp : ∏ n ∈ S.erase 0, poleLowerW x t lam j n = Polynomial.C (x 3 ^ (S.card - 1)) := by
        trans ∏ _n ∈ S.erase 0, Polynomial.C (x 3)
        · refine Finset.prod_congr rfl fun n hn ↦ ?_
          rw [hW n, ite_eq_right (Finset.mem_erase.mp hn).1]
        · rw [Finset.prod_const, Finset.card_erase_of_mem h0S, ← map_pow]
      rw [hp]
      have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0S⟩
      have hpow : x 3 * x 3 ^ (S.card - 1) = x 3 ^ S.card := by
        rw [← pow_succ', Nat.sub_add_cancel hpos]
      rw [← hpow, map_mul, map_mul, map_mul]
      simp only [Δ]; ring
    rw [hin0, hnot0]
    have htot : (∑ S ∈ Finset.univ.filter ((0 : Fin 4) ∈ ·),
          Polynomial.C (MvPolynomial.eval m (topACoeff P S) * x 3 ^ S.card)) +
        (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ (0 : Fin 4) ∉ S),
          Polynomial.C (MvPolynomial.eval m (topACoeff P S) * x 3 ^ S.card)) =
        Polynomial.C (∑ S : Finset (Fin 4), MvPolynomial.eval m (topACoeff P S) * x 3 ^ S.card) := by
      rw [map_sum, Finset.sum_filter_add_sum_filter_not]
    linear_combination htot
  rw [hsplit, hA0_eval, ← hr0_formula, map_zero, zero_add]
  simp only [Δ, mul_add]
  by_cases hj1 : j = 1
  · simp only [hj1, ite_true, ← mul_assoc, ← map_mul]
  · simp only [hj1, ite_false, mul_zero, add_zero, ← mul_assoc, ← map_mul]

private theorem poleL0_coeffs [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hA : allDegA P = 0)
    (x : Fin 4 → K) (t : Fin 5 → K)
    (ht_tan : ∑ n : Fin 4, MvPolynomial.eval x (topAWeight3Deriv P n) * t ((0 : Fin 5).succAbove n) = 0) :
    (∀ lam : K, (poleL P x t lam 0).coeff 0 = 0) ∧
    (∀ lam : K, (poleL P x t lam 0).coeff 1 = 0) ∧
    (poleL P x t 1 0 - poleL P x t 0 0).coeff 2 = MvPolynomial.eval x (topAWeight3Deriv P 0) := by
  classical
  let m : Fin 3 → K := ![x 0, x 1, x 2]
  have hr_formula (n : Fin 4) : MvPolynomial.eval x (topAWeight3Deriv P n) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin 4))).filter (n ∈ ·),
        MvPolynomial.eval m (topACoeff P S) * x 3 ^ (S.card - 1) := by
    simp only [topAWeight3Deriv, map_sum, map_mul, eval_rename, map_pow, eval_X]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    congr 1
    exact congrArg (fun f ↦ MvPolynomial.eval f (topACoeff P S)) (funext fun i ↦ by fin_cases i <;> rfl)
  have hA0_eval : ∑ S : Finset (Fin 4), MvPolynomial.eval m (topACoeff P S) * x 3 ^ S.card = 0 := by
    have h1 := eval_top5Prof_pderiv_top4V hMA m (fun _ ↦ x 3) 0
    rw [top5Prof_layer, eval_pderiv_top4V_layer_allDeg hMA] at h1
    have hvec : (![ (![m 0, m 1, m 2, x 3, 0] : Fin 5 → K) 0,
        (![m 0, m 1, m 2, x 3, 0] : Fin 5 → K) 1,
        (![m 0, m 1, m 2, x 3, 0] : Fin 5 → K) 2,
        (![m 0, m 1, m 2, x 3, 0] : Fin 5 → K) 3 ] : Fin 4 → K) = x := by
      funext i; fin_cases i <;> rfl
    rw [hvec, hA, map_zero] at h1
    simpa [Finset.prod_const] using h1.symm
  refine ⟨fun lam ↦ ?_, fun lam ↦ ?_, ?_⟩
  · rw [Polynomial.coeff_zero_eq_eval_zero, poleL, eval_eval₂_poly]
    have h0 : (fun v ↦ (poleLowerProf x t lam 0 v).eval 0) = top5Prof m (fun _ ↦ x 3) 0 := by
      rw [poleLowerProf_eval_eq]
      refine congrArg (fun W ↦ top5Prof m W 0) (funext fun n ↦ ?_)
      simp only [poleLowerW, dite_true]
      rw [aEpsPoly_eval_zero]; congr 1
      exact Fin.ext (by change weight (w3Of0 n.succ) = 3; exact weight_w3Of0 (Fin.succ_ne_zero n))
    rw [h0, eval_top5Prof_pderiv_top4V hMA]
    simpa [Finset.prod_const] using hA0_eval
  · rw [poleL_eq_sum hMA, Polynomial.finsetSum_coeff]
    have hW0 (n : Fin 4) : (poleLowerW x t lam 0 n).coeff 0 = x 3 := by
      simp only [poleLowerW, aEpsPoly_w3Of0 x t lam n.succ (Fin.succ_ne_zero n)]
      split_ifs <;> simp [Polynomial.coeff_X_pow]
    have hW1 (n : Fin 4) : (poleLowerW x t lam 0 n).coeff 1 = t n.succ := by
      simp only [poleLowerW, aEpsPoly_w3Of0 x t lam n.succ (Fin.succ_ne_zero n)]
      split_ifs <;> simp [Polynomial.coeff_X_pow]
    have hterm (S : Finset (Fin 4)) :
        (Polynomial.C (MvPolynomial.eval m (topACoeff P S)) * ∏ n ∈ S, poleLowerW x t lam 0 n).coeff 1 =
          ∑ n ∈ S, MvPolynomial.eval m (topACoeff P S) * x 3 ^ (S.card - 1) * t n.succ := by
      rw [Polynomial.coeff_C_mul, coeff_one_prod_linear S (x 3) (poleLowerW x t lam 0) (fun n _ ↦ hW0 n),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hW1 n]; ring
    rw [Finset.sum_congr rfl fun S _ ↦ hterm S]
    trans ∑ S : Finset (Fin 4), ∑ n : Fin 4,
        if n ∈ S then MvPolynomial.eval m (topACoeff P S) * x 3 ^ (S.card - 1) * t n.succ else 0
    · refine Finset.sum_congr rfl fun S _ ↦ by rw [← Finset.sum_filter]; simp
    · rw [Finset.sum_comm]
      have hre : (∑ n : Fin 4, ∑ S : Finset (Fin 4),
            if n ∈ S then MvPolynomial.eval m (topACoeff P S) * x 3 ^ (S.card - 1) * t n.succ else 0) =
          ∑ n : Fin 4, MvPolynomial.eval x (topAWeight3Deriv P n) * t ((0 : Fin 5).succAbove n) := by
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [← Finset.sum_filter, ← Finset.sum_mul, ← hr_formula n]; rfl
      rw [hre, ht_tan]
  · rw [poleL_eq_sum hMA, poleL_eq_sum hMA, ← Finset.sum_sub_distrib, Polynomial.finsetSum_coeff]
    have hW_eq (n : Fin 4) (hn : n ≠ 0) : poleLowerW x t 1 0 n = poleLowerW x t 0 0 n := by
      simp only [poleLowerW, aEpsPoly_w3Of0 x t _ n.succ (Fin.succ_ne_zero n)]
      have hsne : n.succ ≠ 1 := fun h ↦ hn (Fin.succ_inj.mp h)
      simp [hsne]
    have hW0_diff : poleLowerW x t 1 0 0 - poleLowerW x t 0 0 0 = Polynomial.X ^ 2 := by
      have h1 : poleLowerW x t 1 0 0 =
          Polynomial.C (x 3) + Polynomial.C (t 1) * Polynomial.X + Polynomial.C 1 * Polynomial.X ^ 2 := by
        simpa [poleLowerW] using aEpsPoly_w3Of0 x t 1 (1 : Fin 5) (by decide)
      have h0 : poleLowerW x t 0 0 0 =
          Polynomial.C (x 3) + Polynomial.C (t 1) * Polynomial.X + Polynomial.C 0 * Polynomial.X ^ 2 := by
        simpa [poleLowerW] using aEpsPoly_w3Of0 x t 0 (1 : Fin 5) (by decide)
      rw [h1, h0]; simp
    have hdiff_term (S : Finset (Fin 4)) :
        (Polynomial.C (MvPolynomial.eval m (topACoeff P S)) * ∏ n ∈ S, poleLowerW x t 1 0 n -
          Polynomial.C (MvPolynomial.eval m (topACoeff P S)) * ∏ n ∈ S, poleLowerW x t 0 0 n).coeff 2 =
        if (0 : Fin 4) ∈ S then MvPolynomial.eval m (topACoeff P S) * x 3 ^ (S.card - 1) else 0 := by
      by_cases h0S : (0 : Fin 4) ∈ S
      · rw [ite_eq_left h0S]
        have hpeq : ∏ n ∈ S.erase 0, poleLowerW x t 1 0 n = ∏ n ∈ S.erase 0, poleLowerW x t 0 0 n :=
          Finset.prod_congr rfl fun n hn ↦ hW_eq n (Finset.mem_erase.mp hn).1
        have hfac : Polynomial.C (MvPolynomial.eval m (topACoeff P S)) * ∏ n ∈ S, poleLowerW x t 1 0 n -
            Polynomial.C (MvPolynomial.eval m (topACoeff P S)) * ∏ n ∈ S, poleLowerW x t 0 0 n =
            (Polynomial.X : Polynomial K) ^ 2 *
              (Polynomial.C (MvPolynomial.eval m (topACoeff P S)) * ∏ n ∈ S.erase 0, poleLowerW x t 0 0 n) := by
          rw [← Finset.mul_prod_erase S (poleLowerW x t 1 0) h0S,
            ← Finset.mul_prod_erase S (poleLowerW x t 0 0) h0S, hpeq]
          linear_combination Polynomial.C (MvPolynomial.eval m (topACoeff P S)) *
            (∏ n ∈ S.erase 0, poleLowerW x t 0 0 n) * hW0_diff
        have hc2 : ((Polynomial.X : Polynomial K) ^ 2 *
            (Polynomial.C (MvPolynomial.eval m (topACoeff P S)) *
              ∏ n ∈ S.erase 0, poleLowerW x t 0 0 n)).coeff (2 + 0) =
            (Polynomial.C (MvPolynomial.eval m (topACoeff P S)) *
              ∏ n ∈ S.erase 0, poleLowerW x t 0 0 n).coeff 0 :=
          Polynomial.coeff_X_pow_mul _ 2 0
        rw [hfac, show (2 : ℕ) = 2 + 0 from rfl, hc2, Polynomial.coeff_C_mul]
        have hW0 (n : Fin 4) : (poleLowerW x t 0 0 n).coeff 0 = x 3 := by
          simp only [poleLowerW, aEpsPoly_w3Of0 x t 0 n.succ (Fin.succ_ne_zero n)]
          split_ifs <;> simp
        rw [coeff_prod_linear_one (S.erase 0) (fun _ ↦ x 3) (poleLowerW x t 0 0) (fun n _ ↦ hW0 n),
          Finset.prod_const, Finset.card_erase_of_mem h0S]
      · rw [ite_eq_right h0S]
        have hpeq : ∏ n ∈ S, poleLowerW x t 1 0 n = ∏ n ∈ S, poleLowerW x t 0 0 n :=
          Finset.prod_congr rfl fun n hn ↦ hW_eq n (fun h ↦ h0S (h ▸ hn))
        rw [hpeq, sub_self, Polynomial.coeff_zero]
    rw [Finset.sum_congr rfl fun S _ ↦ hdiff_term S]
    rw [← Finset.sum_filter, hr_formula 0]

private theorem pole_cleared_eval {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x : Fin 4 → K) (t : Fin 5 → K) (lam : K) (i : Fin 5) (ε : K)
    (hreg : ∀ j : Fin 5, (poleL P x t lam j).eval ε ≠ 0) :
    (poleCleared P x t lam i true).eval ε =
      MvPolynomial.eval (fun w ↦ (aEpsPoly x t lam w).eval ε) (upperA4 (polyFn P) i) ∧
    (poleCleared P x t lam i false).eval ε =
      MvPolynomial.eval (fun w ↦ (aEpsPoly x t lam w).eval ε) (upperB4 (polyFn P) i) := by
  classical
  let a : InitialData 4 K := fun w ↦ (aEpsPoly x t lam w).eval ε
  have hlow_eq (j : Fin 5) : lower4 a j = fun v ↦ (poleLowerProf x t lam j v).eval ε := by
    funext v
    by_cases hv : v = top4V
    · subst hv
      have hw4 : ¬ weight (Fin.insertNth j false top4V : Vertex 5) < 4 := by
        rw [Cube.CountingCompletion.weight_insertNth]; decide
      simp [lower4, BHCC.ext0, hw4, poleLowerProf]
    · have hw4 : weight (Fin.insertNth j false v : Vertex 5) < 4 :=
        weight_insertNth_false_lt_four hv j
      simp [lower4, BHCC.ext0, hw4, hv, poleLowerProf, a]
  have hslope_eq (j : Fin 5) : slope4 (polyFn P) (lower4 a j) = (poleL P x t lam j).eval ε := by
    rw [hlow_eq j, poleL, eval_eval₂_poly]
    unfold slope4 polyFn
    have h1 := eval_update_of_degreeOf_le_one (hMA top4V) (fun v ↦ (poleLowerProf x t lam j v).eval ε) 1
    linear_combination h1
  have hlow_reg : ∀ j : Fin 5, slope4 (polyFn P) (lower4 a j) ≠ 0 := fun j ↦ by
    rw [hslope_eq j]; exact hreg j
  have hlowerVal_eq (j : Fin 5) :
      lowerVal4 (polyFn P) a j = (poleN P x t lam j).eval ε / (poleL P x t lam j).eval ε := by
    unfold lowerVal4 BHCC.solve4
    rw [hslope_eq j, hlow_eq j]
    simp only [poleN, Polynomial.eval_neg, eval_eval₂_poly, polyFn]
    have htop0 : update (fun v ↦ (poleLowerProf x t lam j v).eval ε) top4V 0 =
        fun v ↦ (poleLowerProf x t lam j v).eval ε := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [poleLowerProf]
      · rw [update_of_ne hv]
    rw [htop0]
  have hscale : upperScale4 (polyFn P) a i = ∏ n : Fin 4, (poleL P x t lam (i.succAbove n)).eval ε := by
    unfold upperScale4
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : Vertex 4 ↦ weight v = 3)]
    have hone : ∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weight v ≠ 3),
        MvPolynomial.eval a (BHCC.upperD4 (polyFn P) 1 i v) = 1 := by
      refine Finset.prod_eq_one fun v hv ↦ ?_
      have hne3 : weight v ≠ 3 := (Finset.mem_filter.mp hv).2
      rcases vertex4_cases v with hle | ⟨n, rfl⟩ | rfl
      · have hlt4 := weight_insertNth_true_lt_four hle i
        simp [BHCC.upperD4, hlt4]
      · exact absurd (weight_lagW3_eq_three n) hne3
      · have h5 : weight (Fin.insertNth i true top4V : Vertex 5) = 5 := by
          rw [Cube.CountingCompletion.weight_insertNth]; decide
        simp [BHCC.upperD4, h5]
    rw [hone, mul_one]
    symm
    refine Finset.prod_bij (fun n _ ↦ lagW3 n)
      (fun n _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, weight_lagW3_eq_three n⟩)
      (fun a _ b _ h ↦ lagW3_injective h)
      (fun v hv ↦ ?_)
      (fun n _ ↦ ?_)
    · rcases vertex4_cases v with hle | ⟨n, rfl⟩ | rfl
      · have := (Finset.mem_filter.mp hv).2; omega
      · exact ⟨n, Finset.mem_univ n, rfl⟩
      · exact absurd (Finset.mem_filter.mp hv).2 (by decide)
    · have hw4 : weight (Fin.insertNth i true (lagW3 n) : Vertex 5) = 4 := by
        rw [Cube.CountingCompletion.weight_insertNth, weight_lagW3_eq_three]; simp
      simp only [BHCC.upperD4, hw4, lt_self_iff_false, ite_false, ite_true,
        missCoord_insertNth_true_lagW3 i n]
      rw [BHCC.eval_lowerA4 (multiAffine4_polyFn hMA), hslope_eq]
  have hup_prod (U : Finset (Vertex 4)) (hnt : top4V ∉ U) :
      (∏ n : Fin 4, (poleL P x t lam (i.succAbove n)).eval ε) * (∏ v ∈ U, upper4 (polyFn P) a i v) =
        (∏ v ∈ lowPartSet U, (poleUpperLow x t lam i v).eval ε) *
        (∏ n ∈ w3Mask U, (poleN P x t lam (i.succAbove n)).eval ε) *
        (∏ n ∈ (w3Mask U)ᶜ, (poleL P x t lam (i.succAbove n)).eval ε) := by
    have hpart : U = (U.filter (fun v ↦ weight v = 3)) ∪ lowPartSet U := by
      ext v; simp only [Finset.mem_union, Finset.mem_filter, lowPartSet]
      constructor
      · intro hv
        rcases vertex4_cases v with hle | ⟨n, rfl⟩ | rfl
        · exact Or.inr ⟨hv, hle⟩
        · exact Or.inl ⟨hv, weight_lagW3_eq_three n⟩
        · exact absurd hv hnt
      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    have hdisj : Disjoint (U.filter (fun v ↦ weight v = 3)) (lowPartSet U) := by
      rw [Finset.disjoint_left]; intro v h3 h2
      have := (Finset.mem_filter.mp h3).2; have := (Finset.mem_filter.mp h2).2; omega
    conv_lhs => rw [hpart, Finset.prod_union hdisj]
    have hplow : ∏ v ∈ lowPartSet U, upper4 (polyFn P) a i v =
        ∏ v ∈ lowPartSet U, (poleUpperLow x t lam i v).eval ε := by
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hle : weight v ≤ 2 := (Finset.mem_filter.mp hv).2
      have hlt4 := weight_insertNth_true_lt_four hle i
      simp [upper4, BHCC.ext1, hlt4, poleUpperLow, hle, a]
    have hpw3 : ∏ v ∈ U.filter (fun v ↦ weight v = 3), upper4 (polyFn P) a i v =
        ∏ n ∈ w3Mask U, ((poleN P x t lam (i.succAbove n)).eval ε /
          (poleL P x t lam (i.succAbove n)).eval ε) := by
      symm
      refine Finset.prod_bij (fun n _ ↦ lagW3 n) (fun n hn ↦ ?_)
        (fun a _ b _ h ↦ lagW3_injective h) (fun v hv ↦ ?_) (fun n _ ↦ ?_)
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).2, weight_lagW3_eq_three n⟩
      · rcases vertex4_cases v with hle | ⟨n, rfl⟩ | rfl
        · have := (Finset.mem_filter.mp hv).2; omega
        · exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_univ n, (Finset.mem_filter.mp hv).1⟩, rfl⟩
        · exact absurd (Finset.mem_filter.mp hv).1 hnt
      · have hw4 : weight (Fin.insertNth i true (lagW3 n) : Vertex 5) = 4 := by
          rw [Cube.CountingCompletion.weight_insertNth, weight_lagW3_eq_three]; simp
        simp [upper4, BHCC.ext1, hw4, missCoord_insertNth_true_lagW3 i n, hlowerVal_eq]
    rw [hplow, hpw3, ← Finset.prod_mul_prod_compl (w3Mask U) (fun n ↦ (poleL P x t lam (i.succAbove n)).eval ε)]
    have hcancel : (∏ n ∈ w3Mask U, (poleL P x t lam (i.succAbove n)).eval ε) *
        (∏ n ∈ w3Mask U, ((poleN P x t lam (i.succAbove n)).eval ε /
          (poleL P x t lam (i.succAbove n)).eval ε)) =
        ∏ n ∈ w3Mask U, (poleN P x t lam (i.succAbove n)).eval ε := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun n _ ↦ mul_div_cancel₀ _ (hreg (i.succAbove n))
    rw [← hcancel]; ring
  have hfiltT : Finset.univ.filter (fun U : Finset (Vertex 4) ↦ decide (top4V ∈ U) = true) =
      Finset.univ.filter (fun U : Finset (Vertex 4) ↦ top4V ∈ U) := by ext U; simp
  have hfiltF : Finset.univ.filter (fun U : Finset (Vertex 4) ↦ decide (top4V ∈ U) = false) =
      Finset.univ.filter (fun U : Finset (Vertex 4) ↦ top4V ∉ U) := by ext U; simp
  constructor
  · rw [eval_upperA4 (multiAffine4_polyFn hMA) a hlow_reg, hscale]
    let fup : Vertex 4 → K := upper4 (polyFn P) a i
    have htop_eq : slope4 (polyFn P) fup =
        ∑ U ∈ Finset.univ.filter (fun U : Finset (Vertex 4) ↦ top4V ∈ U),
          P.coeff (sqExp U) * ∏ v ∈ U.erase top4V, fup v := by
      unfold slope4 polyFn
      conv_lhs => rw [eq_sum_sqExp_of_multiaffine hMA]
      simp only [map_sum, map_mul, eval_C, map_prod, eval_X, ← Finset.sum_sub_distrib]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun U : Finset (Vertex 4) ↦ top4V ∈ U)]
      have hzero : ∑ U ∈ Finset.univ.filter (fun U : Finset (Vertex 4) ↦ top4V ∉ U),
          (P.coeff (sqExp U) * ∏ v ∈ U, update fup top4V 1 v -
            P.coeff (sqExp U) * ∏ v ∈ U, update fup top4V 0 v) = 0 := by
        refine Finset.sum_eq_zero fun U hU ↦ ?_
        have hnt : top4V ∉ U := (Finset.mem_filter.mp hU).2
        have hp : ∏ v ∈ U, update fup top4V 1 v = ∏ v ∈ U, update fup top4V 0 v :=
          Finset.prod_congr rfl fun v hv ↦ by
            have hne : v ≠ top4V := fun h ↦ hnt (h ▸ hv)
            rw [update_of_ne hne, update_of_ne hne]
        rw [hp, sub_self]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun U hU ↦ ?_
      have ht : top4V ∈ U := (Finset.mem_filter.mp hU).2
      rw [← Finset.mul_prod_erase U _ ht, ← Finset.mul_prod_erase U _ ht, update_self, update_self,
        one_mul, zero_mul, mul_zero, sub_zero]
      congr 1
      exact Finset.prod_congr rfl fun v hv ↦ update_of_ne (Finset.mem_erase.mp hv).1 1 fup
    change _ = (∏ n : Fin 4, (poleL P x t lam (i.succAbove n)).eval ε) * slope4 (polyFn P) fup
    rw [htop_eq, Finset.mul_sum]
    simp only [poleCleared, hfiltT, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    have hnt : top4V ∉ U.erase top4V := Finset.notMem_erase top4V U
    have hmask : w3Mask (U.erase top4V) = w3Mask U := by
      ext n; simp [w3Mask, show lagW3 n ≠ top4V by revert n; decide]
    have hlowp : lowPartSet (U.erase top4V) = lowPartSet U := by
      ext v; simp only [lowPartSet, Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨fun heq ↦ by subst heq; exact absurd h.2 (by decide), h.1⟩, h.2⟩⟩
    have hup := hup_prod (U.erase top4V) hnt
    rw [hmask, hlowp] at hup
    linear_combination -P.coeff (sqExp U) * hup
  · rw [eval_upperB4 (multiAffine4_polyFn hMA) a hlow_reg, hscale]
    unfold polyFn
    let fup : Vertex 4 → K := upper4 (polyFn P) a i
    have htop_val : fup top4V = 0 := by
      have h5 : weight (Fin.insertNth i true top4V : Vertex 5) = 5 := by
        rw [Cube.CountingCompletion.weight_insertNth]; decide
      simp [fup, upper4, BHCC.ext1, h5]
    have hB_eq : MvPolynomial.eval fup P =
        ∑ U ∈ Finset.univ.filter (fun U : Finset (Vertex 4) ↦ top4V ∉ U),
          P.coeff (sqExp U) * ∏ v ∈ U, fup v := by
      conv_lhs => rw [eq_sum_sqExp_of_multiaffine hMA]
      simp only [map_sum, map_mul, eval_C, map_prod, eval_X]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun U : Finset (Vertex 4) ↦ top4V ∈ U)]
      have hzero : ∑ U ∈ Finset.univ.filter (fun U : Finset (Vertex 4) ↦ top4V ∈ U),
          P.coeff (sqExp U) * ∏ v ∈ U, fup v = 0 :=
        Finset.sum_eq_zero fun U hU ↦ by
          rw [Finset.prod_eq_zero (Finset.mem_filter.mp hU).2 htop_val, mul_zero]
      rw [hzero, zero_add]
    change _ = (∏ n : Fin 4, (poleL P x t lam (i.succAbove n)).eval ε) * MvPolynomial.eval fup P
    rw [hB_eq, Finset.mul_sum]
    simp only [poleCleared, hfiltF, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_prod]
    refine Finset.sum_congr rfl fun U hU ↦ ?_
    have hup := hup_prod U (Finset.mem_filter.mp hU).2
    linear_combination -P.coeff (sqExp U) * hup

private theorem pole_val_i0 {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x : Fin 4 → K) (t : Fin 5 → K) (lam : K)
    (hr0 : MvPolynomial.eval x (topAWeight3Deriv P 0) ≠ 0)
    (ht_ne : ∀ j : Fin 5, j ≠ 0 → t j ≠ 0)
    (hL_c0 : ∀ j : Fin 5, (poleL P x t lam j).coeff 0 = 0)
    (hL_c1 : ∀ {j : Fin 5}, j ≠ 0 → (poleL P x t lam j).coeff 1 =
      MvPolynomial.eval x (topAWeight3Deriv P 0) * t j)
    (isTop : Bool) (s : ℕ) (hs : s ≤ 4)
    (hdegS : ∀ U : Finset (Vertex 4), (decide (top4V ∈ U) = isTop) → s < (w3Mask U).card →
      P.coeff (sqExp U) = 0) :
    (∀ k < 4 - s, (poleCleared P x t lam 0 isTop).coeff k = 0) ∧
    (poleCleared P x t lam 0 isTop).coeff (4 - s) =
      (-MvPolynomial.eval x (allDegB P)) ^ s *
        (∏ n : Fin 4, MvPolynomial.eval x (topAWeight3Deriv P 0) * t ((0 : Fin 5).succAbove n)) *
        homogForm (fun S ↦ MvPolynomial.eval ![x 1, x 2, x 3]
            (if isTop then topACoeff P S else topBCoeff P S)) s
          ((fun j ↦ (MvPolynomial.eval x (topAWeight3Deriv P 0) * t j)⁻¹) ∘ (0 : Fin 5).succAbove) := by
  classical
  let m' : Fin 3 → K := ![x 1, x 2, x 3]
  let r0 : K := MvPolynomial.eval x (topAWeight3Deriv P 0)
  let y : Fin 5 → K := fun j ↦ (r0 * t j)⁻¹
  let P0 : K := ∏ n : Fin 4, r0 * t ((0 : Fin 5).succAbove n)
  have hterm (U : Finset (Vertex 4)) (hU : decide (top4V ∈ U) = isTop) :
      (∀ k < 4 - s, (Polynomial.C (P.coeff (sqExp U)) *
        (∏ v ∈ lowPartSet U, poleUpperLow x t lam 0 v) *
        (∏ n ∈ w3Mask U, poleN P x t lam ((0 : Fin 5).succAbove n)) *
        (∏ n ∈ (w3Mask U)ᶜ, poleL P x t lam ((0 : Fin 5).succAbove n))).coeff k = 0) ∧
      (Polynomial.C (P.coeff (sqExp U)) *
        (∏ v ∈ lowPartSet U, poleUpperLow x t lam 0 v) *
        (∏ n ∈ w3Mask U, poleN P x t lam ((0 : Fin 5).succAbove n)) *
        (∏ n ∈ (w3Mask U)ᶜ, poleL P x t lam ((0 : Fin 5).succAbove n))).coeff (4 - s) =
        if (w3Mask U).card = s then
          P.coeff (sqExp U) * (∏ v ∈ lowPartSet U, m' (lowWt3 v)) *
            (-MvPolynomial.eval x (allDegB P)) ^ s * P0 * ∏ n ∈ w3Mask U, y ((0 : Fin 5).succAbove n)
        else 0 := by
    by_cases hgt : s < (w3Mask U).card
    · rw [hdegS U hU hgt, map_zero, zero_mul, zero_mul, zero_mul]
      refine ⟨fun k _ ↦ Polynomial.coeff_zero k, ?_⟩
      rw [Polynomial.coeff_zero, ite_eq_right (by omega)]
    · have hle : (w3Mask U).card ≤ s := Nat.le_of_not_lt hgt
      have hcomp_card : (w3Mask U)ᶜ.card = 4 - (w3Mask U).card := by
        rw [Finset.card_compl, Fintype.card_fin]
      have hLprod := coeff_prod_ge (w3Mask U)ᶜ (fun n ↦ poleL P x t lam ((0 : Fin 5).succAbove n))
        (fun _ ↦ 1) (fun n _ k hk ↦ by
          have hk0 : k = 0 := by omega
          rw [hk0]; exact hL_c0 _)
      simp only [Finset.sum_const, smul_eq_mul, mul_one, hcomp_card] at hLprod
      have hpre0 : (Polynomial.C (P.coeff (sqExp U)) *
          (∏ v ∈ lowPartSet U, poleUpperLow x t lam 0 v) *
          (∏ n ∈ w3Mask U, poleN P x t lam ((0 : Fin 5).succAbove n))).coeff 0 =
          P.coeff (sqExp U) * (∏ v ∈ lowPartSet U, m' (lowWt3 v)) *
            (-MvPolynomial.eval x (allDegB P)) ^ (w3Mask U).card := by
        rw [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero,
          coeff_prod_linear_one (lowPartSet U) (fun v ↦ m' (lowWt3 v)) (poleUpperLow x t lam 0)
            (fun v hv ↦ poleUpperLow_coeff_zero x t lam 0 (Finset.mem_filter.mp hv).2),
          coeff_prod_linear_one (w3Mask U) (fun _ ↦ -MvPolynomial.eval x (allDegB P))
            (fun n ↦ poleN P x t lam ((0 : Fin 5).succAbove n)) (fun n _ ↦ poleN_coeff_zero hMA x t lam _),
          Finset.prod_const]
      have hmul := coeff_mul_lt_of_vanish
        (p := Polynomial.C (P.coeff (sqExp U)) * (∏ v ∈ lowPartSet U, poleUpperLow x t lam 0 v) *
          (∏ n ∈ w3Mask U, poleN P x t lam ((0 : Fin 5).succAbove n)))
        (d₁ := 0) (d₂ := 4 - (w3Mask U).card)
        (fun _ hk ↦ absurd hk (Nat.not_lt_zero _)) hLprod.1
      rw [zero_add] at hmul
      refine ⟨fun k hk ↦ hmul.1 k (by omega), ?_⟩
      by_cases heq : (w3Mask U).card = s
      · rw [ite_eq_left heq, ← heq, hmul.2, hpre0, hLprod.2]
        have hL1 : ∏ n ∈ (w3Mask U)ᶜ, (poleL P x t lam ((0 : Fin 5).succAbove n)).coeff 1 =
            P0 * ∏ n ∈ w3Mask U, y ((0 : Fin 5).succAbove n) := by
          have hP0_split : P0 = (∏ n ∈ w3Mask U, r0 * t ((0 : Fin 5).succAbove n)) *
              (∏ n ∈ (w3Mask U)ᶜ, r0 * t ((0 : Fin 5).succAbove n)) :=
            (Finset.prod_mul_prod_compl (w3Mask U) (fun n ↦ r0 * t ((0 : Fin 5).succAbove n))).symm
          rw [hP0_split]
          have hinv : (∏ n ∈ w3Mask U, r0 * t ((0 : Fin 5).succAbove n)) *
              (∏ n ∈ w3Mask U, y ((0 : Fin 5).succAbove n)) = 1 := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_eq_one fun n _ ↦ ?_
            exact mul_inv_cancel₀ (mul_ne_zero hr0 (ht_ne _ (Fin.succAbove_ne 0 n)))
          have heqc : ∏ n ∈ (w3Mask U)ᶜ, (poleL P x t lam ((0 : Fin 5).succAbove n)).coeff 1 =
              ∏ n ∈ (w3Mask U)ᶜ, r0 * t ((0 : Fin 5).succAbove n) :=
            Finset.prod_congr rfl fun n _ ↦ hL_c1 (Fin.succAbove_ne 0 n)
          rw [heqc]
          linear_combination -(∏ n ∈ (w3Mask U)ᶜ, r0 * t ((0 : Fin 5).succAbove n)) * hinv
        rw [hL1]; ring
      · rw [ite_eq_right heq]
        exact hmul.1 (4 - s) (by omega)
  constructor
  · intro k hk
    rw [poleCleared, Polynomial.finsetSum_coeff]
    exact Finset.sum_eq_zero fun U hU ↦ (hterm U (Finset.mem_filter.mp hU).2).1 k hk
  · rw [poleCleared, Polynomial.finsetSum_coeff]
    trans ∑ U ∈ Finset.univ.filter (fun U : Finset (Vertex 4) ↦ decide (top4V ∈ U) = isTop),
        if (w3Mask U).card = s then
          P.coeff (sqExp U) * (∏ v ∈ lowPartSet U, m' (lowWt3 v)) *
            (-MvPolynomial.eval x (allDegB P)) ^ s * P0 * ∏ n ∈ w3Mask U, y ((0 : Fin 5).succAbove n)
        else 0
    · exact Finset.sum_congr rfl fun U hU ↦ (hterm U (Finset.mem_filter.mp hU).2).2
    · rw [← Finset.sum_filter,
        ← Finset.sum_fiberwise_of_maps_to (g := w3Mask) (t := Finset.powersetCard s Finset.univ)
          (fun U hU ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hU).2⟩)]
      unfold homogForm
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hSc : S.card = s := (Finset.mem_powersetCard.mp hS).2
      have hfilt_eq :
          ((Finset.univ.filter (fun U : Finset (Vertex 4) ↦ decide (top4V ∈ U) = isTop)).filter
            (fun U ↦ (w3Mask U).card = s)).filter (fun U ↦ w3Mask U = S) =
          Finset.univ.filter (fun U : Finset (Vertex 4) ↦
            (if isTop then top4V ∈ U else top4V ∉ U) ∧ w3Mask U = S) := by
        ext U
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases isTop
        · constructor
          · rintro ⟨⟨ht, _⟩, hEq⟩; exact ⟨of_decide_eq_false ht, hEq⟩
          · rintro ⟨ht, hEq⟩; exact ⟨⟨decide_eq_false ht, hEq.symm ▸ hSc⟩, hEq⟩
        · constructor
          · rintro ⟨⟨ht, _⟩, hEq⟩; exact ⟨of_decide_eq_true ht, hEq⟩
          · rintro ⟨ht, hEq⟩; exact ⟨⟨decide_eq_true ht, hEq.symm ▸ hSc⟩, hEq⟩
      rw [hfilt_eq]
      dsimp only
      have hcoeff_eq : MvPolynomial.eval m' (if isTop then topACoeff P S else topBCoeff P S) =
          ∑ U ∈ Finset.univ.filter (fun U : Finset (Vertex 4) ↦
            (if isTop then top4V ∈ U else top4V ∉ U) ∧ w3Mask U = S),
            P.coeff (sqExp U) * ∏ v ∈ lowPartSet U, m' (lowWt3 v) := by
        cases isTop <;> simp [topACoeff, topBCoeff, map_sum, map_mul, eval_C, map_prod, eval_X]
      rw [hcoeff_eq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun U hU ↦ ?_
      rw [(Finset.mem_filter.mp hU).2.2]; dsimp only [Function.comp, P0, y, r0]; ring

private theorem pole_val_i1 {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (x : Fin 4 → K) (t : Fin 5 → K) (lam : K)
    (hr0 : MvPolynomial.eval x (topAWeight3Deriv P 0) ≠ 0)
    (ht_ne : ∀ j : Fin 5, j ≠ 0 → t j ≠ 0)
    (hL_c0 : ∀ j : Fin 5, (poleL P x t lam j).coeff 0 = 0)
    (hL0_c1 : (poleL P x t lam 0).coeff 1 = 0)
    (hL_c1 : ∀ {j : Fin 5}, j ≠ 0 → (poleL P x t lam j).coeff 1 =
      MvPolynomial.eval x (topAWeight3Deriv P 0) * t j)
    (isTop : Bool) (s : ℕ) (hs : s ≤ 4)
    (hdegS : ∀ U : Finset (Vertex 4), (decide (top4V ∈ U) = isTop) → s < (w3Mask U).card →
      P.coeff (sqExp U) = 0) :
    (∀ k < 4 - s, (poleCleared P x t lam 1 isTop).coeff k = 0) ∧
    (poleCleared P x t lam 1 isTop).coeff (4 - s) =
      (-MvPolynomial.eval x (allDegB P)) ^ s *
        (∏ n ∈ (Finset.univ : Finset (Fin 4)).erase 0,
          MvPolynomial.eval x (topAWeight3Deriv P 0) * t ((1 : Fin 5).succAbove n)) *
        homogDeriv (fun S ↦ MvPolynomial.eval ![x 1, x 2, x 3]
            (if isTop then topACoeff P S else topBCoeff P S)) s 0
          ((fun j ↦ (MvPolynomial.eval x (topAWeight3Deriv P 0) * t j)⁻¹) ∘ (1 : Fin 5).succAbove) := by
  classical
  let m' : Fin 3 → K := ![x 1, x 2, x 3]
  let r0 : K := MvPolynomial.eval x (topAWeight3Deriv P 0)
  let y : Fin 5 → K := fun j ↦ (r0 * t j)⁻¹
  let P1 : K := ∏ n ∈ (Finset.univ : Finset (Fin 4)).erase 0, r0 * t ((1 : Fin 5).succAbove n)
  have hterm (U : Finset (Vertex 4)) (hU : decide (top4V ∈ U) = isTop) :
      (∀ k < 4 - s, (Polynomial.C (P.coeff (sqExp U)) *
        (∏ v ∈ lowPartSet U, poleUpperLow x t lam 1 v) *
        (∏ n ∈ w3Mask U, poleN P x t lam ((1 : Fin 5).succAbove n)) *
        (∏ n ∈ (w3Mask U)ᶜ, poleL P x t lam ((1 : Fin 5).succAbove n))).coeff k = 0) ∧
      (Polynomial.C (P.coeff (sqExp U)) *
        (∏ v ∈ lowPartSet U, poleUpperLow x t lam 1 v) *
        (∏ n ∈ w3Mask U, poleN P x t lam ((1 : Fin 5).succAbove n)) *
        (∏ n ∈ (w3Mask U)ᶜ, poleL P x t lam ((1 : Fin 5).succAbove n))).coeff (4 - s) =
        if (w3Mask U).card = s ∧ (0 : Fin 4) ∈ w3Mask U then
          P.coeff (sqExp U) * (∏ v ∈ lowPartSet U, m' (lowWt3 v)) *
            (-MvPolynomial.eval x (allDegB P)) ^ s * P1 *
            ∏ n ∈ (w3Mask U).erase 0, y ((1 : Fin 5).succAbove n)
        else 0 := by
    by_cases hgt : s < (w3Mask U).card
    · rw [hdegS U hU hgt, map_zero, zero_mul, zero_mul, zero_mul]
      refine ⟨fun k _ ↦ Polynomial.coeff_zero k, ?_⟩
      rw [Polynomial.coeff_zero, ite_eq_right (fun h ↦ by omega)]
    · have hle : (w3Mask U).card ≤ s := Nat.le_of_not_lt hgt
      have hcomp_card : (w3Mask U)ᶜ.card = 4 - (w3Mask U).card := by
        rw [Finset.card_compl, Fintype.card_fin]
      let d (n : Fin 4) : ℕ := if n = 0 then 2 else 1
      have hLprod := coeff_prod_ge (w3Mask U)ᶜ (fun n ↦ poleL P x t lam ((1 : Fin 5).succAbove n)) d
        (fun n _ k hk ↦ by
          by_cases hn0 : n = 0
          · subst hn0
            have hs0 : (1 : Fin 5).succAbove 0 = 0 := rfl
            simp only [d, ite_true, hs0] at hk ⊢
            have hk01 : k = 0 ∨ k = 1 := by omega
            rcases hk01 with rfl | rfl
            · exact hL_c0 0
            · exact hL0_c1
          · simp only [d, hn0, ite_false] at hk ⊢
            have hk0 : k = 0 := by omega
            rw [hk0]; exact hL_c0 _)
      have hdsum : ∑ n ∈ (w3Mask U)ᶜ, d n =
          (4 - (w3Mask U).card) + if (0 : Fin 4) ∈ w3Mask U then 0 else 1 := by
        by_cases h0S : (0 : Fin 4) ∈ w3Mask U
        · rw [ite_eq_left h0S, add_zero]
          have heq : ∑ n ∈ (w3Mask U)ᶜ, d n = ∑ _n ∈ (w3Mask U)ᶜ, 1 :=
            Finset.sum_congr rfl fun n hn ↦ by
              have hn0 : n ≠ 0 := fun h ↦ (Finset.mem_compl.mp hn) (h ▸ h0S)
              simp [d, hn0]
          rw [heq, Finset.sum_const, smul_eq_mul, mul_one, hcomp_card]
        · rw [ite_eq_right h0S]
          have h0c : (0 : Fin 4) ∈ (w3Mask U)ᶜ := Finset.mem_compl.mpr h0S
          rw [← Finset.add_sum_erase _ _ h0c]
          have heq : ∑ n ∈ (w3Mask U)ᶜ.erase 0, d n = ∑ _n ∈ (w3Mask U)ᶜ.erase 0, 1 :=
            Finset.sum_congr rfl fun n hn ↦ by simp [d, (Finset.mem_erase.mp hn).1]
          rw [heq, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem h0c, hcomp_card]
          have hpos : 1 ≤ 4 - (w3Mask U).card := by
            have := Finset.card_pos.mpr ⟨0, h0c⟩; omega
          simp [d]; omega
      rw [hdsum] at hLprod
      have hpre0 : (Polynomial.C (P.coeff (sqExp U)) *
          (∏ v ∈ lowPartSet U, poleUpperLow x t lam 1 v) *
          (∏ n ∈ w3Mask U, poleN P x t lam ((1 : Fin 5).succAbove n))).coeff 0 =
          P.coeff (sqExp U) * (∏ v ∈ lowPartSet U, m' (lowWt3 v)) *
            (-MvPolynomial.eval x (allDegB P)) ^ (w3Mask U).card := by
        rw [Polynomial.mul_coeff_zero, Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero,
          coeff_prod_linear_one (lowPartSet U) (fun v ↦ m' (lowWt3 v)) (poleUpperLow x t lam 1)
            (fun v hv ↦ poleUpperLow_coeff_zero x t lam 1 (Finset.mem_filter.mp hv).2),
          coeff_prod_linear_one (w3Mask U) (fun _ ↦ -MvPolynomial.eval x (allDegB P))
            (fun n ↦ poleN P x t lam ((1 : Fin 5).succAbove n)) (fun n _ ↦ poleN_coeff_zero hMA x t lam _),
          Finset.prod_const]
      have hmul := coeff_mul_lt_of_vanish
        (p := Polynomial.C (P.coeff (sqExp U)) * (∏ v ∈ lowPartSet U, poleUpperLow x t lam 1 v) *
          (∏ n ∈ w3Mask U, poleN P x t lam ((1 : Fin 5).succAbove n)))
        (d₁ := 0)
        (d₂ := (4 - (w3Mask U).card) + if (0 : Fin 4) ∈ w3Mask U then 0 else 1)
        (fun _ hk ↦ absurd hk (Nat.not_lt_zero _)) hLprod.1
      rw [zero_add] at hmul
      refine ⟨fun k hk ↦ hmul.1 k (by split_ifs <;> omega), ?_⟩
      by_cases hcond : (w3Mask U).card = s ∧ (0 : Fin 4) ∈ w3Mask U
      · rcases hcond with ⟨heq, h0S⟩
        rw [ite_eq_left ⟨heq, h0S⟩]
        have hord : (4 - (w3Mask U).card) + (if (0 : Fin 4) ∈ w3Mask U then 0 else 1) = 4 - s := by
          rw [heq, ite_eq_left h0S, add_zero]
        rw [← hord, hmul.2, hpre0, hLprod.2, heq]
        have hL1 : ∏ n ∈ (w3Mask U)ᶜ, (poleL P x t lam ((1 : Fin 5).succAbove n)).coeff (d n) =
            P1 * ∏ n ∈ (w3Mask U).erase 0, y ((1 : Fin 5).succAbove n) := by
          have hP1_split : P1 =
              (∏ n ∈ (w3Mask U).erase 0, r0 * t ((1 : Fin 5).succAbove n)) *
              (∏ n ∈ (w3Mask U)ᶜ, r0 * t ((1 : Fin 5).succAbove n)) := by
            unfold P1
            have hunion : (Finset.univ : Finset (Fin 4)).erase 0 = (w3Mask U).erase 0 ∪ (w3Mask U)ᶜ := by
              ext n; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
                Finset.mem_compl]
              exact ⟨fun hn0 ↦ by by_cases h : n ∈ w3Mask U; exact Or.inl ⟨hn0, h⟩; exact Or.inr h,
                fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 h0 ↦ h2 (h0 ▸ h0S))⟩
            have hdisj : Disjoint ((w3Mask U).erase 0) (w3Mask U)ᶜ := by
              rw [Finset.disjoint_left]; intro n h1 h2
              exact (Finset.mem_compl.mp h2) (Finset.mem_erase.mp h1).2
            rw [hunion, Finset.prod_union hdisj]
          rw [hP1_split]
          have hinv : (∏ n ∈ (w3Mask U).erase 0, r0 * t ((1 : Fin 5).succAbove n)) *
              (∏ n ∈ (w3Mask U).erase 0, y ((1 : Fin 5).succAbove n)) = 1 := by
            rw [← Finset.prod_mul_distrib]
            refine Finset.prod_eq_one fun n hn ↦ ?_
            have hne0 : (1 : Fin 5).succAbove n ≠ 0 := by
              have hn0 : n ≠ 0 := (Finset.mem_erase.mp hn).1
              fin_cases n <;> first | exact absurd rfl hn0 | decide
            exact mul_inv_cancel₀ (mul_ne_zero hr0 (ht_ne _ hne0))
          have heqc : ∏ n ∈ (w3Mask U)ᶜ, (poleL P x t lam ((1 : Fin 5).succAbove n)).coeff (d n) =
              ∏ n ∈ (w3Mask U)ᶜ, r0 * t ((1 : Fin 5).succAbove n) := by
            refine Finset.prod_congr rfl fun n hn ↦ ?_
            have hn0 : n ≠ 0 := fun h ↦ (Finset.mem_compl.mp hn) (h ▸ h0S)
            have hsne : (1 : Fin 5).succAbove n ≠ 0 := by
              fin_cases n <;> first | exact absurd rfl hn0 | decide
            simp only [d, hn0, ite_false]
            exact hL_c1 hsne
          rw [heqc]
          linear_combination -(∏ n ∈ (w3Mask U)ᶜ, r0 * t ((1 : Fin 5).succAbove n)) * hinv
        rw [hL1]; ring
      · rw [ite_eq_right hcond]
        refine hmul.1 (4 - s) ?_
        by_cases h0S : (0 : Fin 4) ∈ w3Mask U
        · rw [ite_eq_left h0S, add_zero]
          have hne : (w3Mask U).card ≠ s := fun heq ↦ hcond ⟨heq, h0S⟩
          omega
        · rw [ite_eq_right h0S]; omega
  constructor
  · intro k hk
    rw [poleCleared, Polynomial.finsetSum_coeff]
    exact Finset.sum_eq_zero fun U hU ↦ (hterm U (Finset.mem_filter.mp hU).2).1 k hk
  · rw [poleCleared, Polynomial.finsetSum_coeff]
    trans ∑ U ∈ Finset.univ.filter (fun U : Finset (Vertex 4) ↦ decide (top4V ∈ U) = isTop),
        if (w3Mask U).card = s ∧ (0 : Fin 4) ∈ w3Mask U then
          P.coeff (sqExp U) * (∏ v ∈ lowPartSet U, m' (lowWt3 v)) *
            (-MvPolynomial.eval x (allDegB P)) ^ s * P1 *
            ∏ n ∈ (w3Mask U).erase 0, y ((1 : Fin 5).succAbove n)
        else 0
    · exact Finset.sum_congr rfl fun U hU ↦ (hterm U (Finset.mem_filter.mp hU).2).2
    · rw [← Finset.sum_filter,
        ← Finset.sum_fiberwise_of_maps_to (g := w3Mask)
          (t := (Finset.powersetCard s Finset.univ).filter ((0 : Fin 4) ∈ ·))
          (fun U hU ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hU).2.1⟩,
             (Finset.mem_filter.mp hU).2.2⟩)]
      unfold homogDeriv
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hSc : S.card = s := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
      have h0S : (0 : Fin 4) ∈ S := (Finset.mem_filter.mp hS).2
      have hfilt_eq :
          ((Finset.univ.filter (fun U : Finset (Vertex 4) ↦ decide (top4V ∈ U) = isTop)).filter
            (fun U ↦ (w3Mask U).card = s ∧ (0 : Fin 4) ∈ w3Mask U)).filter (fun U ↦ w3Mask U = S) =
          Finset.univ.filter (fun U : Finset (Vertex 4) ↦
            (if isTop then top4V ∈ U else top4V ∉ U) ∧ w3Mask U = S) := by
        ext U
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        cases isTop
        · constructor
          · rintro ⟨⟨ht, _⟩, hEq⟩; exact ⟨of_decide_eq_false ht, hEq⟩
          · rintro ⟨ht, hEq⟩; exact ⟨⟨decide_eq_false ht, hEq.symm ▸ hSc, hEq.symm ▸ h0S⟩, hEq⟩
        · constructor
          · rintro ⟨⟨ht, _⟩, hEq⟩; exact ⟨of_decide_eq_true ht, hEq⟩
          · rintro ⟨ht, hEq⟩; exact ⟨⟨decide_eq_true ht, hEq.symm ▸ hSc, hEq.symm ▸ h0S⟩, hEq⟩
      rw [hfilt_eq]
      dsimp only
      have hcoeff_eq : MvPolynomial.eval m' (if isTop then topACoeff P S else topBCoeff P S) =
          ∑ U ∈ Finset.univ.filter (fun U : Finset (Vertex 4) ↦
            (if isTop then top4V ∈ U else top4V ∉ U) ∧ w3Mask U = S),
            P.coeff (sqExp U) * ∏ v ∈ lowPartSet U, m' (lowWt3 v) := by
        cases isTop <;> simp [topACoeff, topBCoeff, map_sum, map_mul, eval_C, map_prod, eval_X]
      rw [hcoeff_eq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun U hU ↦ ?_
      rw [(Finset.mem_filter.mp hU).2.2]; dsimp only [Function.comp, P1, y, r0]; ring

/-- **All-degree 5-Cube to Leading-Pole Bridge (`k = 0`)**:
For ANY multiaffine `Consistent5 (polyFn P)` polynomial of arbitrary degree `d ≤ 16` over an
infinite field `K` with `allDegA P = 0` and weight-3 degree bounds `HasTopW3DegLe P sA sB`
(`sA ≤ 4`, `sB ≤ 4`), at ANY point `x : Fin 4 → K` where `eval x (allDegB P) ≠ 0` and
`eval x (topAWeight3Deriv P 0) ≠ 0`, the shifted layer coefficients
`a_S = eval (midTriple x) (topACoeff P S)` and `b_S = eval (midTriple x) (topBCoeff P S)`
satisfy the exact unconstrained 3-variable leading-pole identity
`B_*(u) * A_0(u) = B_0(u) * A_*(u)` for ALL `u : Fin 3 → K`! -/
theorem allDeg_zeroLayer_k0_leading_pole [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hA : allDegA P = 0) {sA sB : ℕ} (hsA : sA ≤ 4) (hsB : sB ≤ 4)
    (hdeg : HasTopW3DegLe P sA sB)
    {x : Fin 4 → K}
    (hB0 : MvPolynomial.eval x (allDegB P) ≠ 0)
    (hr0 : MvPolynomial.eval x (topAWeight3Deriv P 0) ≠ 0) :
    ∀ u : Fin 3 → K,
      homogForm (fun S ↦ MvPolynomial.eval ![x 1, x 2, x 3] (topBCoeff P S)) sB ![0, u 0, u 1, u 2] *
        homogDeriv (fun S ↦ MvPolynomial.eval ![x 1, x 2, x 3] (topACoeff P S)) sA 0 ![0, u 0, u 1, u 2] =
      homogDeriv (fun S ↦ MvPolynomial.eval ![x 1, x 2, x 3] (topBCoeff P S)) sB 0 ![0, u 0, u 1, u 2] *
        homogForm (fun S ↦ MvPolynomial.eval ![x 1, x 2, x 3] (topACoeff P S)) sA ![0, u 0, u 1, u 2] := by
  classical
  let r : Fin 4 → K := fun n ↦ MvPolynomial.eval x (topAWeight3Deriv P n)
  have hr_sum : ∑ n : Fin 4, r n = 0 := by
    have h0 := congrArg (MvPolynomial.eval x) (sum_topAWeight3Deriv_eq_zero_of_allDegA_eq_zero hMA hA)
    simpa [r] using h0
  refine leading_pole_k0_unconstrained (r := r) hr0 hr_sum fun t ht_ne ht_tan ↦ ?_
  obtain ⟨hL0_c0, hL0_c1, hL0_diff2⟩ := poleL0_coeffs hMA hA x t ht_tan
  have hex_lam : ∃ lam : K, poleL P x t lam 0 ≠ 0 := by
    by_cases h0 : poleL P x t 0 0 ≠ 0
    · exact ⟨0, h0⟩
    · push Not at h0
      refine ⟨1, fun h1 ↦ hr0 ?_⟩
      rw [← hL0_diff2, h1, h0, sub_self, Polynomial.coeff_zero]
  obtain ⟨lam, hL0_ne⟩ := hex_lam
  have hL_c0 (j : Fin 5) : (poleL P x t lam j).coeff 0 = 0 := by
    by_cases hj0 : j = 0
    · exact hj0 ▸ hL0_c0 lam
    · rw [poleL_ne0_formula hMA hA x t lam hj0]
      split_ifs <;> simp [Polynomial.coeff_X_pow]
  have hL_c1 {j : Fin 5} (hj : j ≠ 0) : (poleL P x t lam j).coeff 1 = r 0 * t j := by
    rw [poleL_ne0_formula hMA hA x t lam hj]
    split_ifs
    · rw [Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C_mul,
        Polynomial.coeff_X_pow]; simp [r]
    · rw [add_zero, Polynomial.coeff_C_mul_X]; simp [r]
  have hL_ne (j : Fin 5) : poleL P x t lam j ≠ 0 := by
    by_cases hj0 : j = 0
    · exact hj0 ▸ hL0_ne
    · intro h0
      have hc1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) h0
      rw [hL_c1 hj0, Polynomial.coeff_zero] at hc1
      exact mul_ne_zero hr0 (ht_ne j hj0) hc1
  have hcross_poly : poleCleared P x t lam 0 false * poleCleared P x t lam 1 true -
      poleCleared P x t lam 1 false * poleCleared P x t lam 0 true = 0 := by
    by_contra hne
    let prodL : Polynomial K := ∏ j : Fin 5, poleL P x t lam j
    have hprodL_ne : prodL ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hL_ne j
    have hmul_ne : (poleCleared P x t lam 0 false * poleCleared P x t lam 1 true -
        poleCleared P x t lam 1 false * poleCleared P x t lam 0 true) * prodL ≠ 0 :=
      mul_ne_zero hne hprodL_ne
    have hinf : (Set.univ : Set K).Infinite := Set.infinite_univ
    have hsub : (Set.univ : Set K) ⊆ (((poleCleared P x t lam 0 false * poleCleared P x t lam 1 true -
        poleCleared P x t lam 1 false * poleCleared P x t lam 0 true) * prodL).roots.toFinset : Set K) := by
      intro ε _
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hmul_ne, Polynomial.IsRoot.def,
        Polynomial.eval_mul]
      by_cases hp0 : prodL.eval ε = 0
      · rw [hp0, mul_zero]
      · have hreg : ∀ j : Fin 5, (poleL P x t lam j).eval ε ≠ 0 := fun j ↦ by
          rw [Polynomial.eval_prod] at hp0
          exact (Finset.prod_ne_zero_iff.mp hp0) j (Finset.mem_univ j)
        have h0 := pole_cleared_eval hMA x t lam 0 ε hreg
        have h1 := pole_cleared_eval hMA x t lam 1 ε hreg
        have hc01 := congrArg (MvPolynomial.eval (fun w ↦ (aEpsPoly x t lam w).eval ε))
          (crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hc 0 1)
        simp only [crossPoly4, map_sub, map_mul, map_zero] at hc01
        have hdiff0 : (poleCleared P x t lam 0 false * poleCleared P x t lam 1 true -
            poleCleared P x t lam 1 false * poleCleared P x t lam 0 true).eval ε = 0 := by
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, h0.1, h0.2, h1.1, h1.2]
          exact hc01
        rw [hdiff0, zero_mul]
    exact hinf ((((poleCleared P x t lam 0 false * poleCleared P x t lam 1 true -
        poleCleared P x t lam 1 false * poleCleared P x t lam 0 true) * prodL).roots.toFinset.finite_toSet).subset hsub)
  have hA0 := pole_val_i0 hMA x t lam hr0 ht_ne hL_c0 hL_c1 true sA hsA
    (fun U hU ↦ hdeg.1 U (of_decide_eq_true hU))
  have hB0v := pole_val_i0 hMA x t lam hr0 ht_ne hL_c0 hL_c1 false sB hsB
    (fun U hU ↦ hdeg.2 U (of_decide_eq_false hU))
  have hA1 := pole_val_i1 hMA x t lam hr0 ht_ne hL_c0 (hL0_c1 lam) hL_c1 true sA hsA
    (fun U hU ↦ hdeg.1 U (of_decide_eq_true hU))
  have hB1 := pole_val_i1 hMA x t lam hr0 ht_ne hL_c0 (hL0_c1 lam) hL_c1 false sB hsB
    (fun U hU ↦ hdeg.2 U (of_decide_eq_false hU))
  simp only [ite_true, Bool.false_eq_true, ite_false] at hA0 hB0v hA1 hB1
  have hLHS := (coeff_mul_lt_of_vanish hB0v.1 hA1.1).2
  have hRHS := (coeff_mul_lt_of_vanish hB1.1 hA0.1).2
  have hcross_eq : poleCleared P x t lam 0 false * poleCleared P x t lam 1 true =
      poleCleared P x t lam 1 false * poleCleared P x t lam 0 true := sub_eq_zero.mp hcross_poly
  have hc := congrArg (fun p : Polynomial K ↦ p.coeff ((4 - sB) + (4 - sA))) hcross_eq
  rw [hLHS, hRHS, hB0v.2, hA1.2, hB1.2, hA0.2] at hc
  let P0 : K := ∏ n : Fin 4, r 0 * t ((0 : Fin 5).succAbove n)
  let P1 : K := ∏ n ∈ (Finset.univ : Finset (Fin 4)).erase 0, r 0 * t ((1 : Fin 5).succAbove n)
  have hP0_ne : P0 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun n _ ↦
    mul_ne_zero hr0 (ht_ne ((0 : Fin 5).succAbove n) (Fin.succAbove_ne 0 n))
  have hP1_ne : P1 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun n hn ↦
    mul_ne_zero hr0 (ht_ne ((1 : Fin 5).succAbove n) (by
      have hn0 : n ≠ 0 := (Finset.mem_erase.mp hn).1
      fin_cases n <;> first | exact absurd rfl hn0 | decide))
  have hscale_ne : (-MvPolynomial.eval x (allDegB P)) ^ sB * (-MvPolynomial.eval x (allDegB P)) ^ sA *
      P0 * P1 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hB0))
      (pow_ne_zero _ (neg_ne_zero.mpr hB0))) hP0_ne) hP1_ne
  have hfac : ((-MvPolynomial.eval x (allDegB P)) ^ sB * (-MvPolynomial.eval x (allDegB P)) ^ sA *
      P0 * P1) *
      (homogForm (fun S ↦ MvPolynomial.eval ![x 1, x 2, x 3] (topBCoeff P S)) sB
          ((fun j ↦ (r 0 * t j)⁻¹) ∘ (0 : Fin 5).succAbove) *
        homogDeriv (fun S ↦ MvPolynomial.eval ![x 1, x 2, x 3] (topACoeff P S)) sA 0
          ((fun j ↦ (r 0 * t j)⁻¹) ∘ (1 : Fin 5).succAbove) -
      homogDeriv (fun S ↦ MvPolynomial.eval ![x 1, x 2, x 3] (topBCoeff P S)) sB 0
          ((fun j ↦ (r 0 * t j)⁻¹) ∘ (1 : Fin 5).succAbove) *
        homogForm (fun S ↦ MvPolynomial.eval ![x 1, x 2, x 3] (topACoeff P S)) sA
          ((fun j ↦ (r 0 * t j)⁻¹) ∘ (0 : Fin 5).succAbove)) = 0 := by
    linear_combination hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hscale_ne)

/-- **All-degree `b_{[4]} = 0` Exclusion Theorem (Subcase II.2)**:
for ANY multiaffine `Consistent5 (polyFn P)` polynomial of arbitrary degree `d ≤ 16` over an
infinite field `K` with `allDegA P = 0`, `allDegB P ≠ 0`, `topAWeight3Deriv P 0 ≠ 0`, and
`HasTopW3DegLe P sA 4` (`sA ≤ 4`, with the second bound vacuous in ALL degrees `d ≤ 16`):
if some `S ⊆ {1, 2, 3}` of cardinality `sA` has `topACoeff P S ≠ 0`, then
`topBCoeff P Finset.univ = 0` identically in `K[x₀, x₁, x₂]`! -/
theorem allDeg_zeroLayer_topBCoeff_univ_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hA : allDegA P = 0) (hB : allDegB P ≠ 0)
    (hr0 : topAWeight3Deriv P 0 ≠ 0)
    {sA : ℕ} (hsA : sA ≤ 4) (hdegA : ∀ U : Finset (Vertex 4), top4V ∈ U → sA < (w3Mask U).card → P.coeff (sqExp U) = 0)
    {S₀ : Finset (Fin 4)} (hS₀_card : S₀.card = sA) (hS₀_0 : (0 : Fin 4) ∉ S₀)
    (hS₀_ne : topACoeff P S₀ ≠ 0) :
    topBCoeff P Finset.univ = 0 := by
  classical
  have hdeg : HasTopW3DegLe P sA 4 := ⟨hdegA, fun U _ hlt ↦
    absurd hlt (Nat.not_lt.mpr (show (w3Mask U).card ≤ 4 from Finset.card_le_univ _))⟩
  -- Build nonzero locus in `Fin 4`: `allDegB P * topAWeight3Deriv P 0 * rename Fin.succ (topACoeff P S₀) ≠ 0`!
  have hren_ne : rename (Fin.succ : Fin 3 → Fin 4) (topACoeff P S₀) ≠ 0 := by
    intro h0
    apply hS₀_ne
    exact rename_injective _ (Fin.succ_injective _) (by rwa [map_zero])
  have hloc_ne : allDegB P * topAWeight3Deriv P 0 * rename (Fin.succ : Fin 3 → Fin 4) (topACoeff P S₀) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hB hr0) hren_ne
  -- Show `rename Fin.succ (topBCoeff P Finset.univ) = 0`, hence `topBCoeff P Finset.univ = 0`!
  have hrenB0 : rename (Fin.succ : Fin 3 → Fin 4) (topBCoeff P Finset.univ) = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hloc_ne fun x hx ↦ ?_
    simp only [map_mul, eval_rename] at hx ⊢
    have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = ![x 1, x 2, x 3] := by
      funext i; fin_cases i <;> rfl
    rw [hmid] at hx ⊢
    have hBx : eval x (allDegB P) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
    have hrx : eval x (topAWeight3Deriv P 0) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
    have hS0x : eval ![x 1, x 2, x 3] (topACoeff P S₀) ≠ 0 := right_ne_zero_of_mul hx
    have huncon := allDeg_zeroLayer_k0_leading_pole hMA hc hA hsA le_rfl hdeg hBx hrx
    -- Show `A_*(u) ≠ 0` using `S₀ ⊆ {1, 2, 3}` with `eval m' (topACoeff P S₀) ≠ 0`!
    have hAstar : ∃ u : Fin 3 → K,
        homogForm (fun S ↦ eval ![x 1, x 2, x 3] (topACoeff P S)) sA ![0, u 0, u 1, u 2] ≠ 0 := by
      let Wp : Fin 4 → MvPolynomial (Fin 3) K := ![0, X 0, X 1, X 2]
      let AstarP : MvPolynomial (Fin 3) K :=
        ∑ S ∈ Finset.powersetCard sA (Finset.univ : Finset (Fin 4)),
          C (eval ![x 1, x 2, x 3] (topACoeff P S)) * ∏ n ∈ S, Wp n
      have hAstarP_ne : AstarP ≠ 0 := by
        let expOf (S : Finset (Fin 4)) : Fin 3 →₀ ℕ :=
          ∑ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ i.succ ∈ S), Finsupp.single i 1
        have hprod_X (T : Finset (Fin 3)) :
            (∏ i ∈ T, (X i : MvPolynomial (Fin 3) K)) = monomial (∑ i ∈ T, Finsupp.single i 1) 1 := by
          induction T using Finset.induction with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X, monomial_mul_monomial, one_mul]
        intro h0
        have hc0 : AstarP.coeff (expOf S₀) = 0 := by rw [h0]; simp
        simp only [AstarP, coeff_sum] at hc0
        have hterm (S : Finset (Fin 4)) (_hS : S ∈ Finset.powersetCard sA Finset.univ) :
            (C (eval ![x 1, x 2, x 3] (topACoeff P S)) * ∏ n ∈ S, Wp n).coeff (expOf S₀) =
              if S = S₀ then eval ![x 1, x 2, x 3] (topACoeff P S₀) else 0 := by
          by_cases h0S : (0 : Fin 4) ∈ S
          · have hneq : S ≠ S₀ := fun h ↦ hS₀_0 (h ▸ h0S)
            rw [ite_eq_right hneq, Finset.prod_eq_zero h0S (by rfl), mul_zero]
            simp
          · have hSbij : ∏ n ∈ S, Wp n =
                ∏ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ i.succ ∈ S), (X i : MvPolynomial (Fin 3) K) := by
              symm
              refine Finset.prod_bij (fun i _ ↦ i.succ)
                (fun i hi ↦ (Finset.mem_filter.mp hi).2)
                (fun a _ b _ h ↦ Fin.succ_injective _ h)
                (fun n hn ↦ ?_)
                (fun i _ ↦ by fin_cases i <;> rfl)
              have hn0 : n ≠ 0 := fun h ↦ h0S (h ▸ hn)
              obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hn0
              exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hn⟩, rfl⟩
            rw [hSbij, hprod_X, C_mul_monomial, mul_one, coeff_monomial]
            by_cases hEq : S = S₀
            · subst hEq; simp [expOf]
            · rw [ite_eq_right hEq]
              refine ite_eq_right fun hexp ↦ hEq ?_
              ext n
              by_cases hn0 : n = 0
              · subst hn0; exact iff_of_false h0S hS₀_0
              · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hn0
                have hci := congrArg (fun f : Fin 3 →₀ ℕ ↦ f i) hexp
                simp only [expOf, Finsupp.finsetSum_apply, Finsupp.single_apply,
                  Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and] at hci
                by_cases h1 : i.succ ∈ S <;> by_cases h2 : i.succ ∈ S₀ <;> simp_all
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hc0
        have hmem : S₀ ∈ Finset.powersetCard sA (Finset.univ : Finset (Fin 4)) :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS₀_card⟩
        rw [ite_eq_left hmem] at hc0
        exact hS0x hc0
      obtain ⟨u, hu⟩ := CubeType.exists_eval_ne_zero_iff.mpr hAstarP_ne
      refine ⟨u, ?_⟩
      have hW (n : Fin 4) : eval u (Wp n) = (![0, u 0, u 1, u 2] : Fin 4 → K) n := by
        fin_cases n <;> simp [Wp]
      simpa [AstarP, homogForm, map_sum, map_mul, eval_C, map_prod, hW] using hu
    exact leading_pole_k0_b4_eq_zero hAstar huncon
  exact rename_injective _ (Fin.succ_injective _) (by rwa [map_zero])

/-- **All-degree `sA = 1, sB = 0` Complete Exclusion Theorem (Subcase II.2)**:
no multiaffine `Consistent5 (polyFn P)` polynomial of ANY degree `d ≤ 16` over an infinite field
with `allDegA P = 0`, `topAWeight3Deriv P 0 ≠ 0`, and `HasTopW3DegLe P 1 0` can have `allDegB P ≠ 0`! -/
theorem allDeg_zeroLayer_sA1_sB0_absurd [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hA : allDegA P = 0) (hB : allDegB P ≠ 0)
    (hr0 : topAWeight3Deriv P 0 ≠ 0)
    (hdeg : HasTopW3DegLe P 1 0) :
    False := by
  -- Note `topAWeight3Deriv P 0 = rename Fin.castSucc (topACoeff P {0})` since `HasTopW3DegLe P 1 0`!
  have htopA_zero_of_gt1 : ∀ S : Finset (Fin 4), 1 < S.card → topACoeff P S = 0 := by
    intro S hS
    unfold topACoeff
    refine Finset.sum_eq_zero fun U hU ↦ ?_
    obtain ⟨ht, hmask⟩ := (Finset.mem_filter.mp hU).2
    rw [hdeg.1 U ht (by rwa [hmask]), map_zero, zero_mul]
  have htopB_zero_of_gt0 : ∀ S : Finset (Fin 4), 0 < S.card → topBCoeff P S = 0 := by
    intro S hS
    unfold topBCoeff
    refine Finset.sum_eq_zero fun U hU ↦ ?_
    obtain ⟨hnt, hmask⟩ := (Finset.mem_filter.mp hU).2
    rw [hdeg.2 U hnt (by rwa [hmask]), map_zero, zero_mul]
  have htopA0_ne : topACoeff P {0} ≠ 0 := by
    intro h0
    apply hr0
    unfold topAWeight3Deriv
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have h0S : (0 : Fin 4) ∈ S := (Finset.mem_filter.mp hS).2
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0S⟩
    by_cases hc1 : S.card = 1
    · obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hc1
      rw [Finset.mem_singleton.mp h0S] at h0
      rw [h0, map_zero, zero_mul]
    · rw [htopA_zero_of_gt1 S (by omega), map_zero, zero_mul]
  have hrenA0_ne : rename (Fin.succ : Fin 3 → Fin 4) (topACoeff P {0}) ≠ 0 := by
    intro h0; exact htopA0_ne (rename_injective _ (Fin.succ_injective _) (by rwa [map_zero]))
  have hloc_ne : allDegB P * topAWeight3Deriv P 0 * rename (Fin.succ : Fin 3 → Fin 4) (topACoeff P {0}) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hB hr0) hrenA0_ne
  have hrenB0 : rename (Fin.succ : Fin 3 → Fin 4) (topBCoeff P ∅) = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hloc_ne fun x hx ↦ ?_
    simp only [map_mul, eval_rename] at hx ⊢
    have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = ![x 1, x 2, x 3] := by
      funext i; fin_cases i <;> rfl
    rw [hmid] at hx ⊢
    exact leading_pole_k0_sA1_sB0 (right_ne_zero_of_mul hx)
      (allDeg_zeroLayer_k0_leading_pole hMA hc hA (by omega) (by omega) hdeg
        (left_ne_zero_of_mul (left_ne_zero_of_mul hx))
        (right_ne_zero_of_mul (left_ne_zero_of_mul hx)))
  have hBempty : topBCoeff P ∅ = 0 :=
    rename_injective _ (Fin.succ_injective _) (by rwa [map_zero])
  apply hB
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial (Fin 4) K)) one_ne_zero fun x _ ↦ ?_
  let m0 : Fin 3 → K := ![x 0, x 1, x 2]
  have hx : x = ![m0 0, m0 1, m0 2, x 3] := by funext i; fin_cases i <;> rfl
  rw [hx, eval_allDegB_eq_sum_topBCoeff hMA m0 (x 3)]
  refine Finset.sum_eq_zero fun s _ ↦ ?_
  rw [mul_eq_zero]; left
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  by_cases hs0 : S.card = 0
  · rw [Finset.card_eq_zero.mp hs0, hBempty, map_zero]
  · rw [htopB_zero_of_gt0 S (by omega), map_zero]

/-- **All-degree `sA = 1, sB = 1` Complete Weight-3 Linear Cancellation Theorem (Subcase II.2)**:
for ANY multiaffine `Consistent5 (polyFn P)` polynomial of arbitrary degree `d ≤ 16` over an
infinite field `K` with `allDegA P = 0`, `allDegB P ≠ 0`, `topAWeight3Deriv P 0 ≠ 0`, and
`HasTopW3DegLe P 1 1` (linear in weight-3 vertices, generalizing ALL degree-2 quadrics!):
1. `topBCoeff P {n} * topACoeff P {0} = topBCoeff P {0} * topACoeff P {n}` for ALL `n : Fin 4`, AND
2. `∑ S ∈ powersetCard 1 univ, topBCoeff P S = 0` (killing the `x₃`-coefficient of `allDegB P`!). -/
theorem allDeg_zeroLayer_sA1_sB1_prop_and_sum [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hA : allDegA P = 0) (hB : allDegB P ≠ 0)
    (hr0 : topAWeight3Deriv P 0 ≠ 0)
    (hdeg : HasTopW3DegLe P 1 1) :
    (∀ n : Fin 4, topBCoeff P {n} * topACoeff P {0} = topBCoeff P {0} * topACoeff P {n}) ∧
    ∑ S ∈ Finset.powersetCard 1 (Finset.univ : Finset (Fin 4)), topBCoeff P S = 0 := by
  have htopA_zero_of_gt1 : ∀ S : Finset (Fin 4), 1 < S.card → topACoeff P S = 0 := by
    intro S hS; unfold topACoeff
    refine Finset.sum_eq_zero fun U hU ↦ ?_
    obtain ⟨ht, hmask⟩ := (Finset.mem_filter.mp hU).2
    rw [hdeg.1 U ht (by rwa [hmask]), map_zero, zero_mul]
  have htopA0_ne : topACoeff P {0} ≠ 0 := by
    intro h0; apply hr0; unfold topAWeight3Deriv
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    have h0S : (0 : Fin 4) ∈ S := (Finset.mem_filter.mp hS).2
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0S⟩
    by_cases hc1 : S.card = 1
    · obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hc1
      rw [Finset.mem_singleton.mp h0S] at h0; rw [h0, map_zero, zero_mul]
    · rw [htopA_zero_of_gt1 S (by omega), map_zero, zero_mul]
  have hrenA0_ne : rename (Fin.succ : Fin 3 → Fin 4) (topACoeff P {0}) ≠ 0 := fun h0 ↦
    htopA0_ne (rename_injective _ (Fin.succ_injective _) (by rwa [map_zero]))
  have hloc_ne : allDegB P * topAWeight3Deriv P 0 * rename (Fin.succ : Fin 3 → Fin 4) (topACoeff P {0}) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hB hr0) hrenA0_ne
  have hprop : ∀ n : Fin 4, topBCoeff P {n} * topACoeff P {0} = topBCoeff P {0} * topACoeff P {n} := by
    intro n
    have hren0 : rename (Fin.succ : Fin 3 → Fin 4)
        (topBCoeff P {n} * topACoeff P {0} - topBCoeff P {0} * topACoeff P {n}) = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hloc_ne fun x hx ↦ ?_
      simp only [map_sub, map_mul, eval_rename] at hx ⊢
      have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = ![x 1, x 2, x 3] := by
        funext i; fin_cases i <;> rfl
      rw [hmid] at hx ⊢
      exact sub_eq_zero.mpr (leading_pole_k0_sA1_sB1
        (allDeg_zeroLayer_k0_leading_pole hMA hc hA (by omega) (by omega) hdeg
          (left_ne_zero_of_mul (left_ne_zero_of_mul hx))
          (right_ne_zero_of_mul (left_ne_zero_of_mul hx))) n)
    exact sub_eq_zero.mp (rename_injective _ (Fin.succ_injective _) (by rwa [map_zero]))
  refine ⟨hprop, ?_⟩
  have hasum := sum_topACoeff_eq_zero_of_allDegA_eq_zero hMA hA (s := 1) (by omega)
  have h1 : Finset.powersetCard 1 (Finset.univ : Finset (Fin 4)) = {{0}, {1}, {2}, {3}} := by decide
  rw [h1] at hasum ⊢
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    show ({0} : Finset (Fin 4)) ≠ {1} by decide, show ({0} : Finset (Fin 4)) ≠ {2} by decide,
    show ({0} : Finset (Fin 4)) ≠ {3} by decide, show ({1} : Finset (Fin 4)) ≠ {2} by decide,
    show ({1} : Finset (Fin 4)) ≠ {3} by decide, show ({2} : Finset (Fin 4)) ≠ {3} by decide,
    or_self, not_false_eq_true] at hasum ⊢
  have hmul : (topBCoeff P {0} + (topBCoeff P {1} + (topBCoeff P {2} + topBCoeff P {3}))) *
      topACoeff P {0} = 0 := by
    linear_combination hprop 0 + hprop 1 + hprop 2 + hprop 3 + topBCoeff P {0} * hasum
  exact (mul_eq_zero.mp hmul).resolve_right htopA0_ne

end FiveCubeLeadingPoleBridge

end IntegrableSystems.BHCC.GlobalO1Branch2