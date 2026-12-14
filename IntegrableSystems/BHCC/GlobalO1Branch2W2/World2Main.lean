module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2BotTopDisc
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N0Complete

/-!
# World II (`W₀(Q) = 0 ∧ W₀(REV Q) = 0`) — Conditional Master Assembly (`d ≤ 16`)

This module assembles everything proved about **World II** of Branch II into the exact hypothesis
shapes `hWorldII_Facet` and `hWorldII_S2` consumed by
`GlobalO1Branch2.allDegDisc_ne_zero_of_isBHCCPoly_of_worldII_level`.

**This is a CONDITIONAL scaffold.** It proves no new mathematics about the open strata; it reduces
`hWorldII_Facet` and `hWorldII_S2` to three explicitly named hypotheses which are **OPEN** (no
general proof is known, see `docs/conjectures/o1-branch2-world2.md`):

1. `HypWorldIIN11` — the stratum `|N(Q)| = 1 ∧ |N(REV Q)| = 1` (with both split-regular loci
   nonempty). Known: `n₀ ≠ n₀'` and `D_Q = c·(X_{v₁} - X_{v₂})^r`
   (`botTopDisc_weight2_pair_of_N1_and_rev_N1`), but no contradiction has been derived.
2. `HypWorldIIS2` — Subcase S2 (`clearedAlpha1 = clearedA1 = clearedB1 = 0`); this is literally the
   Branch2Main shape `hWorldII_S2`.
3. `HypWorldIIRevPole` — the REV pole-escape residue: `Q` in the facet case with `|N(Q)| ≥ 1` but
   `clearedAlpha1 (REV Q) = 0` and NOT (`clearedA1 (REV Q) = 0 ∧ clearedB1 (REV Q) = 0`).
   (When `clearedA1 (REV Q) = clearedB1 (REV Q) = 0`, `REV Q` lies in S2 and is closed by
   `HypWorldIIS2`; the Möbius escape of `PoleEscapeAllDeg` changes the polynomial and so cannot be
   used to transport the `N(Q)` structure.)

Everything else is proved unconditionally:
* `|N(Q)| = 0`: `not_worldII_N0_of_isBHCCPoly` (applied to `Q`, and to `REV Q`);
* `(|N|, |N(REV)|) ∈ {(2,2), (2,1), (1,2)}`: `not_N2_and_rev_N2`, `not_N2_and_rev_N1`,
  `not_N1_and_rev_N2`;
* `REV Q` in the active shift `clearedAlpha1 ≠ 0 ∧ clearedA1 = 0`: excluded because it forces
  `W₀(REV Q) ≠ 0` (`wronskian0_ne_zero_of_clearedAlpha1_ne_zero_clearedA1_eq_zero`).

Main exports:
* `not_worldII_facet_of_isBHCCPoly_of_open` (shape `hWorldII_Facet`, from the three hypotheses),
* `not_worldII_S2_of_isBHCCPoly_of_open` (shape `hWorldII_S2`, from `HypWorldIIS2`),
* `allDegDisc_ne_zero_of_isBHCCPoly_of_level_and_worldII_open` (plugged into Branch2Main).
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2

section World2MainSec

variable {K : Type*} [Field K]

/-- **OPEN hypothesis (World II, `|N(Q)| = 1 ∧ |N(REV Q)| = 1`).** No general proof is known. -/
def HypWorldIIN11 (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    splitRegPoly Q ≠ 0 → splitRegPoly (complementPoly Q) ≠ 0 →
    ∀ n₀ n₀' : Fin 4,
      clearedGradY Q (lagW3 n₀) ≠ 0 →
      (∀ n : Fin 4, n ≠ n₀ → clearedGradY Q (lagW3 n) = 0) →
      clearedGradY (complementPoly Q) (lagW3 n₀') ≠ 0 →
      (∀ n : Fin 4, n ≠ n₀' → clearedGradY (complementPoly Q) (lagW3 n) = 0) → False

/-- **OPEN hypothesis (World II, Subcase S2).** Exactly the `hWorldII_S2` shape of `Branch2Main`. -/
def HypWorldIIS2 (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 → False

/-- **OPEN hypothesis (World II, REV pole-escape residue).** `Q` is in the facet case with
`|N(Q)| ≥ 1`, while `REV Q` is in pole collapse `clearedAlpha1 (REV Q) = 0` without the
vanishing `clearedA1 (REV Q) = clearedB1 (REV Q) = 0`. No general proof is known. -/
def HypWorldIIRevPole (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    splitRegPoly Q ≠ 0 →
    (∃ n₀ : Fin 4, clearedGradY Q (lagW3 n₀) ≠ 0) →
    clearedAlpha1 (complementPoly Q) = 0 →
    ¬ (clearedA1 (complementPoly Q) = 0 ∧ clearedB1 (complementPoly Q) = 0) → False

private theorem allDegAlpha_complementPoly_ne_zero_w2m {P : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha P ≠ 0) : allDegAlpha (complementPoly P) ≠ 0 := by
  intro h0
  rw [allDegAlpha_complementPoly] at h0
  exact hα (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))

private theorem allDegDisc_complementPoly_eq_zero_w2m {P : MvPolynomial (Vertex 4) K}
    (hΔ : allDegDisc P = 0) : allDegDisc (complementPoly P) = 0 := by
  unfold allDegDisc at hΔ ⊢
  rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
    allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
  have hcomm : allDegAlpha P * allDegDelta P - allDegGamma P * allDegBeta P = 0 := by
    linear_combination hΔ
  rw [hcomm, map_zero]

/-- `|N| ∈ {1, 2}` data of a polynomial (used for `Q` and `REV Q`). -/
private def SmallNPos (P : MvPolynomial (Vertex 4) K) : Prop :=
  (∃ n₀ : Fin 4, clearedGradY P (lagW3 n₀) ≠ 0 ∧
      ∀ n : Fin 4, n ≠ n₀ → clearedGradY P (lagW3 n) = 0) ∨
  (∃ n₀ n₁ : Fin 4, n₀ < n₁ ∧
      clearedGradY P (lagW3 n₀) ≠ 0 ∧ clearedGradY P (lagW3 n₁) ≠ 0 ∧
      ∀ n : Fin 4, n ≠ n₀ → n ≠ n₁ → clearedGradY P (lagW3 n) = 0)

private theorem exists_ne_of_smallNPos {P : MvPolynomial (Vertex 4) K} (h : SmallNPos P) :
    ∃ n₀ : Fin 4, clearedGradY P (lagW3 n₀) ≠ 0 := by
  rcases h with ⟨n₀, hn₀, _⟩ | ⟨n₀, _, _, hn₀, _, _⟩ <;> exact ⟨n₀, hn₀⟩

/-- **Conditional `hWorldII_Facet` (exact Branch2Main shape)** from the three OPEN hypotheses
`HypWorldIIN11`, `HypWorldIIS2`, `HypWorldIIRevPole`. All other strata are closed unconditionally. -/
theorem not_worldII_facet_of_isBHCCPoly_of_open [IsAlgClosed K] [CharZero K]
    (hN11 : HypWorldIIN11 K) (hS2 : HypWorldIIS2 K) (hRevPole : HypWorldIIRevPole K) :
    ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
      allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
      splitRegPoly Q ≠ 0 →
      (∃ m₀ m₁ : Fin 4, m₀ ≠ m₁ ∧
        (∀ v : Vertex 4, v m₀ = false → clearedGradY Q v = 0) ∧
        (∀ v : Vertex 4, v m₁ = false → clearedGradY Q v = 0)) → False := by
  intro Q hQ hα hΔ hW0 hW0R hreg ⟨m₀, m₁, hne, hfac0, hfac1⟩
  rcases card_N_trichotomy_of_two_facet_collapse hne hfac0 hfac1 with hN0 | hpos0
  · exact not_worldII_N0_of_isBHCCPoly hQ hΔ hreg hN0
  -- `|N(Q)| ∈ {1, 2}`: classify `R := REV Q`.
  have hpos : SmallNPos Q := hpos0
  clear hpos0
  · let R := complementPoly Q
    have hR : IsBHCCPoly R := isBHCCPoly_complementPoly_iff.mpr hQ
    have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
    have hCR : AllDegCandidate R := (allDegCandidate_of_isBHCCPoly hR).1
    have hαR : allDegAlpha R ≠ 0 := allDegAlpha_complementPoly_ne_zero_w2m hα
    have hΔR : allDegDisc R = 0 := allDegDisc_complementPoly_eq_zero_w2m hΔ
    have hW0RR : wronskian0 (complementPoly R) = 0 := by
      show wronskian0 (complementPoly (complementPoly Q)) = 0
      rw [complementPoly_involutive]; exact hW0
    rcases allDeg_splitLayer_trichotomy hCR hαR hΔR with hα1R | ⟨hα1R, hA1R⟩ | ⟨hregR, _⟩
    · -- Pole collapse of `REV Q`: either `REV Q ∈ S2`, or the OPEN pole-escape residue.
      by_cases hAB : clearedA1 R = 0 ∧ clearedB1 R = 0
      · exact hS2 R hR hαR hΔR hW0R hW0RR hα1R hAB.1 hAB.2
      · exact hRevPole Q hQ hα hΔ hW0 hW0R hreg (exists_ne_of_smallNPos hpos) hα1R hAB
    · -- Active shift of `REV Q` forces `W₀(REV Q) ≠ 0`.
      exact wronskian0_ne_zero_of_clearedAlpha1_ne_zero_clearedA1_eq_zero hαR hα1R hA1R hW0R
    · obtain ⟨m₀', m₁', hne', hfac0', hfac1'⟩ := exists_two_facet_collapse_of_splitReg hCR hΔR hregR
      rcases card_N_trichotomy_of_two_facet_collapse hne' hfac0' hfac1' with hN0R | hN1R | hN2R
      · exact not_worldII_N0_of_isBHCCPoly hR hΔR hregR hN0R
      · obtain ⟨n₀', hn₀', hother'⟩ := hN1R
        rcases hpos with ⟨n₀, hn₀, hother⟩ | ⟨n₀, n₁, hlt, hn₀, hn₁, hother⟩
        · exact hN11 Q hQ hα hΔ hW0 hW0R hreg hregR n₀ n₀' hn₀ hother hn₀' hother'
        · exact not_N2_and_rev_N1 hCQ hCR hα hΔ hreg hregR hlt hn₀ hn₁ hother hn₀' hother'
      · obtain ⟨n₀', n₁', hlt', hn₀', hn₁', hother'⟩ := hN2R
        rcases hpos with ⟨n₀, hn₀, hother⟩ | ⟨n₀, n₁, hlt, hn₀, hn₁, hother⟩
        · exact not_N1_and_rev_N2 hCQ hCR hα hΔ hreg hregR hn₀ hother hlt' hn₀' hn₁' hother'
        · exact not_N2_and_rev_N2 hCQ hCR hα hΔ hreg hregR hlt hn₀ hn₁ hother hlt' hn₀' hn₁' hother'

/-- **Conditional `hWorldII_S2` (exact Branch2Main shape)** from the OPEN hypothesis
`HypWorldIIS2` (which is literally this statement; recorded for a uniform interface). -/
theorem not_worldII_S2_of_isBHCCPoly_of_open (hS2 : HypWorldIIS2 K) :
    ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
      allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
      clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 → False :=
  hS2

/-- **Branch II closure, conditional on `hLevel` and the three OPEN World II hypotheses**
(plug-in check against `allDegDisc_ne_zero_of_isBHCCPoly_of_worldII_level`). -/
theorem allDegDisc_ne_zero_of_isBHCCPoly_of_level_and_worldII_open [IsAlgClosed K] [CharZero K]
    (hLevel : ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → layerPoly Q = 0 → False)
    (hN11 : HypWorldIIN11 K) (hS2 : HypWorldIIS2 K) (hRevPole : HypWorldIIRevPole K)
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) :
    allDegDisc P ≠ 0 :=
  allDegDisc_ne_zero_of_isBHCCPoly_of_worldII_level hLevel
    (not_worldII_facet_of_isBHCCPoly_of_open hN11 hS2 hRevPole)
    (not_worldII_S2_of_isBHCCPoly_of_open hS2) h

end World2MainSec

end IntegrableSystems.BHCC.GlobalO1Branch2W2
