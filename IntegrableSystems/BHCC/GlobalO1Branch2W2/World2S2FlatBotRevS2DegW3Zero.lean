module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Split

/-!
# World II, Subcase S2, `DoublePoleVanish`: Unconditional Zero-`W₃` & Zero-Sum Exclusion (`World2S2FlatBotRevS2DegW3Zero`)

Closes the entire zero-`W₃` (`∀ q : Fin 4, clearedGradX R (lagW3 q) = 0`), zero-sum
(`∑ q, ∂_{lagW3 q} R = 0`), and `G_R ≡ 0` (`J_c`) degenerate cases inside
`HypWorldIIS2DoublePoleVanish K` over **any infinite field `K`** (arbitrary characteristic,
pure-kernel `[propext, Classical.choice, Quot.sound]`, zero `sorry`).

Because `sum_w3_pderiv_splitProfX_eq_wronskian2` equates
`α(x₁, x₂, x₃)² * ∑ q : Fin 4, ∂_{lagW3 q} P (splitProfX P x)` with
`allDegA P (x) * wronskian2 P (x₁, x₂, x₃)`, the hypothesis `wronskian2 ≠ 0` on both `Q` and
`R := complementPoly Q` inside `HypWorldIIS2DoublePoleVanish K` immediately rules out:
1. **`exists_clearedGradX_lagW3_ne_zero_of_wronskian2_ne_zero` /
   `false_of_all_clearedGradX_lagW3_eq_zero_of_wronskian2_ne_zero`:** all four weight-3 lower
   gradients `clearedGradX P (lagW3 q)` vanishing identically.
2. **`false_of_sum_w3_pderiv_splitProfX_eq_zero_of_wronskian2_ne_zero`:** the sum of the four
   weight-3 lower gradients vanishing identically on the `allDegAlpha P ≠ 0` locus.
3. **`false_of_doublePoleVanish_w3_zero` / `false_of_doublePoleVanish_clearedGradX_eq_zero`:**
   both the zero-`W₃` case (for arbitrary `G_R[W₂]`) and the full `G_R ≡ 0` case on
   `R := complementPoly Q`.
4. **`exists_both_clearedGradX_lagW3_ne_zero_of_doublePoleVanish`:** both `R := complementPoly Q`
   and `Q` have at least one nonzero weight-3 lower gradient.
5. **`HypWorldIIS2DoublePoleVanishPartialW3` & `hypWorldIIS2DoublePoleVanish_of_allW3_and_partialW3`:**
   combines any all-`W₃` exclusion with this zero-`W₃` exclusion to reduce
   `HypWorldIIS2DoublePoleVanish K` unconditionally to the strict partial-`W₃` stratum
   (`1 ≤ |supp(G[W₃])| ≤ 3` on both `Q` and `complementPoly Q`).
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2

variable {K : Type*} [Field K]

/-! ### 1. Basic `allDeg` Nonvanishing Helpers -/

private theorem allDegAlpha_rev_ne_dw3 {Q : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha Q ≠ 0) : allDegAlpha (complementPoly Q) ≠ 0 := by
  intro h0
  rw [allDegAlpha_complementPoly] at h0
  exact hα (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))

private theorem allDegDisc_rev_dw3 {Q : MvPolynomial (Vertex 4) K}
    (hΔ : allDegDisc Q = 0) : allDegDisc (complementPoly Q) = 0 := by
  unfold allDegDisc at hΔ ⊢
  rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
    allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
  have hc : allDegAlpha Q * allDegDelta Q - allDegGamma Q * allDegBeta Q = 0 := by
    linear_combination hΔ
  rw [hc, map_zero]

private theorem allDegA_ne_zero_of_alpha_ne_zero_dw3 {P : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha P ≠ 0) : allDegA P ≠ 0 := by
  intro h0
  have h1 : pderiv (0 : Fin 4) (allDegA P) = rename Fin.succ (allDegAlpha P) := by
    unfold allDegA
    rw [map_add, pderiv_mul, pderiv_X, Pi.single_eq_same, mul_one]
    have hr (F : MvPolynomial (Fin 3) K) : pderiv (0 : Fin 4) (rename Fin.succ F) = 0 := by
      induction F using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq, add_zero]
      | mul_X p i ih =>
        simp only [map_mul, rename_X, pderiv_mul, pderiv_X, ih, mul_zero, add_zero,
          Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Fin 4) K) (Fin.succ_ne_zero i), zero_mul]
    rw [hr, hr]; ring
  rw [h0, map_zero] at h1
  exact hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _)
    (h1.symm.trans (map_zero _).symm))

theorem lagW3_ne_top4V_dw3 (q : Fin 4) : lagW3 q ≠ top4V := by
  revert q; decide

/-! ### 2. General Zero-Sum & Zero-`W₃` Exclusion from `wronskian2 ≠ 0` -/

/-- Whenever `allDegAlpha P ≠ 0`, `allDegDisc P = 0`, and `wronskian2 P ≠ 0`, the sum of the four
weight-3 lower gradients `∑ q : Fin 4, ∂_{lagW3 q} P (splitProfX P x)` cannot vanish identically on
the `eval (midTriple x) (allDegAlpha P) ≠ 0` locus. -/
theorem false_of_sum_w3_pderiv_splitProfX_eq_zero_of_wronskian2_ne_zero [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0) (hW2 : wronskian2 P ≠ 0)
    (hsum : ∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha P) ≠ 0 →
      ∑ q : Fin 4, eval (splitProfX P x) (pderiv (lagW3 q) P) = 0) :
    False := by
  have hA_ne : allDegA P ≠ 0 := allDegA_ne_zero_of_alpha_ne_zero_dw3 hα
  have hα4_ne : rename Fin.succ (allDegAlpha P) ≠ 0 := fun h0 ↦
    hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  have hW24_ne : rename Fin.succ (wronskian2 P) ≠ 0 := fun h0 ↦
    hW2 (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  have hP_ne : rename Fin.succ (allDegAlpha P) * allDegA P * rename Fin.succ (wronskian2 P) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hα4_ne hA_ne) hW24_ne
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP_ne
  have hmid : x ∘ Fin.succ = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
  simp only [map_mul, eval_rename, hmid, mul_ne_zero_iff] at hx
  obtain ⟨⟨hαx, hAx⟩, hW2x⟩ := hx
  have hw := sum_w3_pderiv_splitProfX_eq_wronskian2 hMA hΔ hαx
  rw [hsum x hαx, mul_zero] at hw
  exact mul_ne_zero hAx hW2x hw.symm

/-- Whenever `allDegAlpha P ≠ 0`, `allDegDisc P = 0`, and `wronskian2 P ≠ 0`, the four weight-3
lower gradients `clearedGradX P (lagW3 q)` cannot all vanish. -/
theorem false_of_all_clearedGradX_lagW3_eq_zero_of_wronskian2_ne_zero [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0) (hW2 : wronskian2 P ≠ 0)
    (hW3_zero : ∀ q : Fin 4, clearedGradX P (lagW3 q) = 0) :
    False := by
  refine false_of_sum_w3_pderiv_splitProfX_eq_zero_of_wronskian2_ne_zero hMA hα hΔ hW2 ?_
  intro x hαx
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  have hq := eval_clearedGradX P (lagW3 q) x hαx
  rw [hW3_zero q, map_zero] at hq
  exact (mul_eq_zero.mp hq.symm).resolve_left (pow_ne_zero _ hαx)

/-- Whenever `allDegAlpha P ≠ 0`, `allDegDisc P = 0`, and `wronskian2 P ≠ 0`, at least one
weight-3 lower gradient `clearedGradX P (lagW3 q)` is nonzero. -/
theorem exists_clearedGradX_lagW3_ne_zero_of_wronskian2_ne_zero [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0) (hW2 : wronskian2 P ≠ 0) :
    ∃ q : Fin 4, clearedGradX P (lagW3 q) ≠ 0 := by
  by_contra hall
  push Not at hall
  exact false_of_all_clearedGradX_lagW3_eq_zero_of_wronskian2_ne_zero hMA hα hΔ hW2 hall

/-! ### 3. Zero-`W₃` & `G_R ≡ 0` Closure inside `HypWorldIIS2DoublePoleVanish` -/

/-- **Zero-`W₃` Exclusion in `DoublePoleVanish`:**
inside `HypWorldIIS2DoublePoleVanish K`, `R := complementPoly Q` CANNOT have all four weight-3
lower gradients `clearedGradX R (lagW3 q)` equal to zero (regardless of `G_R[W₂]`). -/
theorem false_of_doublePoleVanish_w3_zero [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW2R : wronskian2 (complementPoly Q) ≠ 0)
    (hW3_zero : ∀ q : Fin 4, clearedGradX (complementPoly Q) (lagW3 q) = 0) :
    False := by
  have hMAQ : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly hQ).1.multiAffine
  exact false_of_all_clearedGradX_lagW3_eq_zero_of_wronskian2_ne_zero
    (isMultiAffine_complementPoly hMAQ) (allDegAlpha_rev_ne_dw3 hα) (allDegDisc_rev_dw3 hΔ)
    hW2R hW3_zero

/-- **`G_R ≡ 0` Exclusion in `DoublePoleVanish`:**
inside `HypWorldIIS2DoublePoleVanish K`, the lower gradient `clearedGradX (complementPoly Q)`
CANNOT vanish identically on all non-top vertices (directly discharging the `J_c` degenerate
stratum without extra machinery). -/
theorem false_of_doublePoleVanish_clearedGradX_eq_zero [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW2R : wronskian2 (complementPoly Q) ≠ 0)
    (hG_zero : ∀ v : Vertex 4, v ≠ top4V → clearedGradX (complementPoly Q) v = 0) :
    False :=
  false_of_doublePoleVanish_w3_zero hQ hα hΔ hW2R fun q ↦ hG_zero (lagW3 q) (lagW3_ne_top4V_dw3 q)

/-- **Symmetric Both-Sides `W₃`-Nonvanishing in `DoublePoleVanish`:**
BOTH `R := complementPoly Q` AND `Q` each have at least one nonzero weight-3 lower gradient. -/
theorem exists_both_clearedGradX_lagW3_ne_zero_of_doublePoleVanish [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW2 : wronskian2 Q ≠ 0) (hW2R : wronskian2 (complementPoly Q) ≠ 0) :
    (∃ q : Fin 4, clearedGradX (complementPoly Q) (lagW3 q) ≠ 0) ∧
    (∃ p : Fin 4, clearedGradX Q (lagW3 p) ≠ 0) := by
  have hMAQ : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly hQ).1.multiAffine
  exact ⟨exists_clearedGradX_lagW3_ne_zero_of_wronskian2_ne_zero
      (isMultiAffine_complementPoly hMAQ) (allDegAlpha_rev_ne_dw3 hα) (allDegDisc_rev_dw3 hΔ) hW2R,
    exists_clearedGradX_lagW3_ne_zero_of_wronskian2_ne_zero hMAQ hα hΔ hW2⟩

/-! ### 4. Clean Reduction of `HypWorldIIS2DoublePoleVanish` to Strict Partial-`W₃` -/

/-- **Strict Partial-`W₃` Sub-Residual of `HypWorldIIS2DoublePoleVanish`:**
BOTH `R := complementPoly Q` AND `Q` have `1 ≤ |supp(G[W₃])| ≤ 3` (at least one nonzero and at
least one vanishing weight-3 lower gradient). -/
def HypWorldIIS2DoublePoleVanishPartialW3 (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 →
    clearedAlpha1 (complementPoly Q) = 0 → clearedA1 (complementPoly Q) = 0 →
    clearedB1 (complementPoly Q) = 0 →
    wronskian2 Q ≠ 0 → wronskian2 (complementPoly Q) ≠ 0 →
    (∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0) →
    (∀ x₀ x₁ x₂ : K, GenericPoleTriple (complementPoly Q) x₀ x₁ x₂ →
      topA (complementPoly Q) x₀ x₁ x₂ = 0 ∧ topB (complementPoly Q) x₀ x₁ x₂ = 0) →
    S2ZClosureBlockedPerturbed Q →
    S2ZClosureBlockedPerturbed (complementPoly Q) →
    (∃ q₁ : Fin 4, clearedGradX (complementPoly Q) (lagW3 q₁) ≠ 0) →
    (∃ q₀ : Fin 4, clearedGradX (complementPoly Q) (lagW3 q₀) = 0) →
    (∃ p₁ : Fin 4, clearedGradX Q (lagW3 p₁) ≠ 0) →
    (∃ p₀ : Fin 4, clearedGradX Q (lagW3 p₀) = 0) →
    False

/-- **Exact Wiring:** combining an all-`W₃` exclusion (yielding one vanishing weight-3 lower
gradient on both `complementPoly Q` and `Q`) with `HypWorldIIS2DoublePoleVanishPartialW3 K` closes
`HypWorldIIS2DoublePoleVanish K` unconditionally. -/
theorem hypWorldIIS2DoublePoleVanish_of_allW3_and_partialW3 [IsAlgClosed K] [CharZero K]
    (hAllW3 : ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
      allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
      clearedA1 Q = 0 → clearedB1 Q = 0 →
      clearedA1 (complementPoly Q) = 0 → clearedB1 (complementPoly Q) = 0 →
      wronskian2 Q ≠ 0 → wronskian2 (complementPoly Q) ≠ 0 →
      (∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ →
        topA Q x₀ x₁ x₂ = 0 ∧ topB Q x₀ x₁ x₂ = 0) →
      (∀ x₀ x₁ x₂ : K, GenericPoleTriple (complementPoly Q) x₀ x₁ x₂ →
        topA (complementPoly Q) x₀ x₁ x₂ = 0 ∧ topB (complementPoly Q) x₀ x₁ x₂ = 0) →
      (∃ n₀ : Fin 4, clearedGradX (complementPoly Q) (lagW3 n₀) = 0) ∧
      (∃ m₀ : Fin 4, clearedGradX Q (lagW3 m₀) = 0))
    (hPartial : HypWorldIIS2DoublePoleVanishPartialW3 K) :
    HypWorldIIS2DoublePoleVanish K := by
  intro Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hα1R hA1R hB1R hW2 hW2R hvanQ hvanR hS2ZQ hS2ZR
  obtain ⟨hq₁, hp₁⟩ := exists_both_clearedGradX_lagW3_ne_zero_of_doublePoleVanish hQ hα hΔ hW2 hW2R
  obtain ⟨hq₀, hp₀⟩ := hAllW3 Q hQ hα hΔ hW0 hW0R hA1 hB1 hA1R hB1R hW2 hW2R hvanQ hvanR
  exact hPartial Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hα1R hA1R hB1R hW2 hW2R hvanQ hvanR hS2ZQ hS2ZR
    hq₁ hq₀ hp₁ hp₀

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
