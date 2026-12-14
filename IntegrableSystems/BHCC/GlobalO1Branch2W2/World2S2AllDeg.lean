module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2RevPoleAllDeg

/-!
# World II Subcase S2: reduction to three first-order residual strata (lane L7)

**Subcase S2 is OPEN.** This module does not prove `HypWorldIIS2`. It splits it, using only
kernel-checked results, into three named residual statements, one for each first-order stratum of
the one-step jet at a layered point.

Notation. `Q` is `IsBHCCPoly` with the S2 hypotheses of `HypWorldIIS2`. At `x : Fin 4 → K` with
`α(x₁,x₂,x₃) ≠ 0` and `A(x) ≠ 0`:
* `g v = (∂_v Q)(X) / A(x)` is the normalized gradient at the lower layered point
  `X = splitProfX Q x`;
* `Y_c = oneStepProfY Q x c` is the upper layered point with top value `c`; in S2 it solves `Q`
  for every `c`;
* `LFormK g h i` is the first-order upper form of the face `i` of the 5-cube.

The strata.
* `S2RankLEOne Q x`: the five forms `LFormK g h₁ i` (`h₁ = ∇(∂_top Q)(Y_0)`) lie on one line.
* Otherwise `allDeg_oneStep_rank_dichotomy` gives `c` with `LFormK g (∇Q(Y_{-c})) i = 0` for all
  `i`, and `hasLeftKernelK_of_allDeg_rank2` gives `∀ i, HasLeftKernelK g i`. By
  `LFormK_eq_zero_w3_or_all_zero`, either `Y_{-c}` is a singular point of `Q`, or `g` vanishes on
  the four weight-3 vertices.

Main result: `hypWorldIIS2_of_s2_residuals`.
See `docs/conjectures/o1-branch2-world2.md`, section 7.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2

section S2Residuals

variable {K : Type*} [Field K]

/-- The five first-order upper forms `LFormK g h₁ i` at `x` lie on one line. -/
def S2RankLEOne (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : Prop :=
  ∃ (L₀ : MvPolynomial (Cube.InitialVertex 4) K) (s : Fin 5 → K), ∀ i : Fin 5,
    LFormK (fun v ↦ eval (splitProfX Q x) (pderiv v Q) / eval x (allDegA Q))
      (fun v ↦ eval (oneStepProfY Q x 0) (pderiv v (pderiv top4V Q))) i = C (s i) * L₀

/-- **OPEN residual of S2 (singular stratum).** At a regular `x` that is not of rank `≤ 1`, every
private block of `g` has a left kernel and the upper layered point `Y_{-c}` is a singular point
of `Q`. -/
def HypWorldIIS2KernelSingular (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 →
    ∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha Q) ≠ 0 → eval x (allDegA Q) ≠ 0 →
      ¬ S2RankLEOne Q x →
      (∀ i : Fin 5, HasLeftKernelK
        (fun v ↦ eval (splitProfX Q x) (pderiv v Q) / eval x (allDegA Q)) i) →
      ∀ c : K, (∀ v : Vertex 4, v ≠ top4V → eval (oneStepProfY Q x (-c)) (pderiv v Q) = 0) →
      False

/-- **OPEN residual of S2 (weight-3 stratum).** At a regular `x` that is not of rank `≤ 1`, every
private block of `g` has a left kernel, `g` vanishes on the four weight-3 vertices, and the five
first-order upper forms vanish at `Y_{-c}`. -/
def HypWorldIIS2KernelW3Zero (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 →
    ∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha Q) ≠ 0 → eval x (allDegA Q) ≠ 0 →
      ¬ S2RankLEOne Q x →
      (∀ i : Fin 5, HasLeftKernelK
        (fun v ↦ eval (splitProfX Q x) (pderiv v Q) / eval x (allDegA Q)) i) →
      (∀ q : Fin 4, eval (splitProfX Q x) (pderiv (lagW3 q) Q) / eval x (allDegA Q) = 0) →
      ∀ c : K, (∀ i : Fin 5,
        LFormK (fun v ↦ eval (splitProfX Q x) (pderiv v Q) / eval x (allDegA Q))
          (fun v ↦ eval (oneStepProfY Q x (-c)) (pderiv v Q)) i = 0) →
      False

/-- **OPEN residual of S2 (rank `≤ 1` stratum).** Every regular `x` is of rank `≤ 1`. -/
def HypWorldIIS2RankOne (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 →
    (∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha Q) ≠ 0 → eval x (allDegA Q) ≠ 0 →
      S2RankLEOne Q x) → False

/-- Weight-3 sparsity of `g` in the two kernel strata: the entries at `lagW3 0` and `lagW3 3`
vanish, and so does one of the entries at `lagW3 1`, `lagW3 2`. -/
theorem s2_lowerGrad_w3_sparse_of_hasLeftKernelK {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (hker : ∀ i : Fin 5, HasLeftKernelK
      (fun v ↦ eval (splitProfX Q x) (pderiv v Q) / eval x (allDegA Q)) i) :
    eval (splitProfX Q x) (pderiv (lagW3 0) Q) / eval x (allDegA Q) = 0 ∧
    eval (splitProfX Q x) (pderiv (lagW3 3) Q) / eval x (allDegA Q) = 0 ∧
    (eval (splitProfX Q x) (pderiv (lagW3 1) Q) / eval x (allDegA Q) = 0 ∨
      eval (splitProfX Q x) (pderiv (lagW3 2) Q) / eval x (allDegA Q) = 0) :=
  hasLeftKernelK_w3_endpoints_zero_and_at_most_one_mid hker

/-- **Conditional S2.** `HypWorldIIS2` follows from the three residual statements. The split
uses `allDeg_oneStep_rank_dichotomy`, `hasLeftKernelK_of_allDeg_rank2` and
`LFormK_eq_zero_w3_or_all_zero`. -/
theorem hypWorldIIS2_of_s2_residuals [IsAlgClosed K] [CharZero K]
    (hS : HypWorldIIS2KernelSingular K) (hW : HypWorldIIS2KernelW3Zero K)
    (hR : HypWorldIIS2RankOne K) : HypWorldIIS2 K := by
  intro Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1
  by_cases hall : ∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha Q) ≠ 0 →
      eval x (allDegA Q) ≠ 0 → S2RankLEOne Q x
  · exact hR Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hall
  · obtain ⟨x, hx⟩ := not_forall.mp hall
    obtain ⟨hαx, hx⟩ := Classical.not_imp.mp hx
    obtain ⟨hAx, hrk⟩ := Classical.not_imp.mp hx
    have hC : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
    have hker := hasLeftKernelK_of_allDeg_rank2 hC hΔ hA1 hB1 hαx hAx hrk
    rcases allDeg_oneStep_rank_dichotomy hC.multiAffine hC.consistent hΔ hA1 hB1 hαx hAx with
      ⟨c, hL0, _⟩ | ⟨hrk1, _⟩
    · rcases LFormK_eq_zero_w3_or_all_zero _ _ hL0 with hg3 | hsing
      · exact hW Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 x hαx hAx hrk hker hg3 c hL0
      · exact hS Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 x hαx hAx hrk hker c hsing
    · exact absurd hrk1 hrk

end S2Residuals

section S2RevSplit

variable {K : Type*} [Field K]

/-! ### Second split of S2: the split-layer trichotomy applied to `REV Q`

For `Q` in S2, `R = REV Q` is again World II. The trichotomy `allDeg_splitLayer_trichotomy` for `R`
leaves three cases: `R` is in S2 as well; `R` is in the active shift (excluded, it forces
`W₀(R) ≠ 0`); or `R` is in the facet case, where `|N(R)| = 0` is excluded by
`not_worldII_N0_of_isBHCCPoly`. So S2 is open exactly at the three statements below. -/

private theorem allDegAlpha_complementPoly_ne_zero_s2r {P : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha P ≠ 0) : allDegAlpha (complementPoly P) ≠ 0 := by
  intro h0
  rw [allDegAlpha_complementPoly] at h0
  exact hα (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))

private theorem allDegDisc_complementPoly_eq_zero_s2r {P : MvPolynomial (Vertex 4) K}
    (hΔ : allDegDisc P = 0) : allDegDisc (complementPoly P) = 0 := by
  unfold allDegDisc at hΔ ⊢
  rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
    allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
  have hcomm : allDegAlpha P * allDegDelta P - allDegGamma P * allDegBeta P = 0 := by
    linear_combination hΔ
  rw [hcomm, map_zero]

/-- **OPEN residual of S2 (double S2).** `Q` and `REV Q` both satisfy the hypotheses of S2. -/
def HypWorldIIS2Double (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 →
    clearedAlpha1 (complementPoly Q) = 0 → clearedA1 (complementPoly Q) = 0 →
    clearedB1 (complementPoly Q) = 0 → False

/-- **OPEN residual of S2 (`REV Q` in the facet case, `|N(REV Q)| = 1`).** -/
def HypWorldIIS2RevN1 (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 →
    splitRegPoly (complementPoly Q) ≠ 0 →
    ∀ n₀ : Fin 4, clearedGradY (complementPoly Q) (lagW3 n₀) ≠ 0 →
      (∀ n : Fin 4, n ≠ n₀ → clearedGradY (complementPoly Q) (lagW3 n) = 0) → False

/-- **OPEN residual of S2 (`REV Q` in the facet case, `|N(REV Q)| = 2`).** -/
def HypWorldIIS2RevN2 (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 →
    splitRegPoly (complementPoly Q) ≠ 0 →
    ∀ n₀ n₁ : Fin 4, n₀ < n₁ →
      clearedGradY (complementPoly Q) (lagW3 n₀) ≠ 0 →
      clearedGradY (complementPoly Q) (lagW3 n₁) ≠ 0 →
      (∀ n : Fin 4, n ≠ n₀ → n ≠ n₁ → clearedGradY (complementPoly Q) (lagW3 n) = 0) → False

/-- **Conditional S2, second split.** `HypWorldIIS2` follows from the double-S2 case and the two
facet cases `|N(REV Q)| ∈ {1, 2}`. The cases `|N(REV Q)| = 0` and the active shift of `REV Q`
are excluded unconditionally. -/
theorem hypWorldIIS2_of_rev_split [IsAlgClosed K] [CharZero K]
    (hD : HypWorldIIS2Double K) (h1 : HypWorldIIS2RevN1 K) (h2 : HypWorldIIS2RevN2 K) :
    HypWorldIIS2 K := by
  intro Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1
  have hR : IsBHCCPoly (complementPoly Q) := isBHCCPoly_complementPoly_iff.mpr hQ
  have hCR : AllDegCandidate (complementPoly Q) := (allDegCandidate_of_isBHCCPoly hR).1
  have hαR := allDegAlpha_complementPoly_ne_zero_s2r hα
  have hΔR := allDegDisc_complementPoly_eq_zero_s2r hΔ
  have hW0RR : wronskian0 (complementPoly (complementPoly Q)) = 0 := by
    rw [complementPoly_involutive]; exact hW0
  rcases allDeg_splitLayer_trichotomy hCR hαR hΔR with hα1R | ⟨hα1R, hA1R⟩ | ⟨hregR, _⟩
  · obtain ⟨hA1R, hB1R⟩ := clearedA1_clearedB1_eq_zero_of_clearedAlpha1_eq_zero hαR hΔR hW0RR hα1R
    exact hD Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hα1R hA1R hB1R
  · exact wronskian0_ne_zero_of_clearedAlpha1_ne_zero_clearedA1_eq_zero hαR hα1R hA1R hW0R
  · obtain ⟨m₀, m₁, hne, hfac0, hfac1⟩ := exists_two_facet_collapse_of_splitReg hCR hΔR hregR
    rcases card_N_trichotomy_of_two_facet_collapse hne hfac0 hfac1 with
      hN0 | ⟨n₀, hn₀, hother⟩ | ⟨n₀, n₁, hlt, hn₀, hn₁, hother⟩
    · exact not_worldII_N0_of_isBHCCPoly hR hΔR hregR hN0
    · exact h1 Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hregR n₀ hn₀ hother
    · exact h2 Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hregR n₀ n₁ hlt hn₀ hn₁ hother

end S2RevSplit

end IntegrableSystems.BHCC.GlobalO1Branch2W2
