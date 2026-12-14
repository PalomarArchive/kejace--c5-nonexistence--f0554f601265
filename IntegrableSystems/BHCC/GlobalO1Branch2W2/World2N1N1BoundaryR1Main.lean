module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryR1
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryFacet

/-!
# World II, stratum `(1,1)`: the boundary Π-facets off the second-order residual (lane N11F)

`HypN11PiFacetAt K n₀ n₀'` at the boundary pairs `(0,1)`, `(0,3)`, `(3,2)` is reduced to its
second-order residual `HypN11PiFacetDegAt K n₀ n₀'`: the same statement with the extra hypothesis
that `G = layeredGradG Q` vanishes on the whole generic pole family at one of the two weight-2
vertices `v` with `v n₀ = false`, `v n₀' = true` (the vertices of the lowest-order part of
`botTopDisc Q`, `botTopDisc_weight2_pair_of_N1_and_rev_N1`). In the notation of §15 of
`docs/conjectures/o1-branch2-world2.md` this residual contains the case `r = 2` (first-order part
of `botTopDisc` zero at the layered pole points); the case `r = 1` is kernel-checked here by the
slot principle of §15.10 (`piFacet_zeroOne_of_weight2`, `piFacet_zeroThree_of_weight2`,
`piFacet_threeTwo_of_weight2` in `World2N1N1BoundaryR1`).

* `HypN11PiFacetDegAt` (OPEN): the second-order residual at one pair. Strictly weaker than
  `HypN11PiFacetAt` (one more hypothesis).
* `hypN11PiFacetAt_zero_one_of_deg`, `hypN11PiFacetAt_zero_three_of_deg`,
  `hypN11PiFacetAt_three_two_of_deg` (kernel-checked).
* `hypWorldIIN11_of_goodPureLag_of_boundaryDeg` (kernel-checked): `HypWorldIIN11` from the three
  good-pair statements and the three second-order residuals.
* `hypN11PiFacetAt_zero_two_of_deg`, `hypN11PiFacetAt_three_one_of_deg` and
  **`hypWorldIIN11_of_pureLag12_of_deg`** (kernel-checked): the same route at the good pairs
  `(0,2)`, `(3,1)` (whose `REV` images are `(2,0)`, `(1,3)`), so `HypWorldIIN11` follows from
  `HypN11UpperPureLagAt K 1 2` and `HypN11PiFacetDegAt` at `(0,1)`, `(0,3)`, `(3,2)`, `(0,2)`, `(3,1)`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (pairV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal

section R1Main

variable {K : Type*} [Field K]

/-- **OPEN (second-order residual of Theorem 15.5 of `docs/conjectures/o1-branch2-world2.md`).**
`HypN11PiFacetAt K n₀ n₀'` under the extra hypothesis that `G = layeredGradG Q` vanishes on the
generic pole family at a weight-2 vertex `v` with `v n₀ = false` and `v n₀' = true`. -/
def HypN11PiFacetDegAt (K : Type*) [Field K] (n₀ n₀' : Fin 4) : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    splitRegPoly Q ≠ 0 → splitRegPoly (complementPoly Q) ≠ 0 →
    clearedGradY Q (lagW3 n₀) ≠ 0 →
    (∀ n : Fin 4, n ≠ n₀ → clearedGradY Q (lagW3 n) = 0) →
    clearedGradY (complementPoly Q) (lagW3 n₀') ≠ 0 →
    (∀ n : Fin 4, n ≠ n₀' → clearedGradY (complementPoly Q) (lagW3 n) = 0) →
    (∃ v : Vertex 4, Cube.weight v = 2 ∧ v n₀ = false ∧ v n₀' = true ∧
      ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → layeredGradG Q x₀ x₁ x₂ x₃ v = 0) →
    ∀ (b x₁ x₂ : K) (u u' : Fin 4 → K), u n₀ = u' n₀ →
      eval u (topB Q b x₁ x₂) * eval u' (topA Q b x₁ x₂) =
        eval u' (topB Q b x₁ x₂) * eval u (topA Q b x₁ x₂)

private theorem cand_r1m [IsAlgClosed K] [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hQ : IsBHCCPoly Q) :
    IsMultiAffine Q ∧ ∀ i j : Fin 5, crossPoly4 (polyFn Q) i j = 0 := by
  obtain ⟨h, _⟩ := allDegCandidate_of_isBHCCPoly hQ
  exact ⟨h.multiAffine,
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn h.multiAffine) h.consistent⟩

/-- **Kernel-checked.** The pair `(0,1)`: `HypN11PiFacetAt` from its second-order residual. -/
theorem hypN11PiFacetAt_zero_one_of_deg [IsAlgClosed K] [CharZero K]
    (hD : HypN11PiFacetDegAt K 0 1) : HypN11PiFacetAt K 0 1 := by
  intro Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'
  obtain ⟨hMA, hcross⟩ := cand_r1m hQ
  by_cases h12 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      layeredGradG Q x₀ x₁ x₂ x₃ (pairV 1 2) = 0
  · exact hD Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'
      ⟨pairV 1 2, by decide, by decide, by decide, h12⟩
  by_cases h13 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      layeredGradG Q x₀ x₁ x₂ x₃ (pairV 1 3) = 0
  · exact hD Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'
      ⟨pairV 1 3, by decide, by decide, by decide, h13⟩
  exact piFacet_zeroOne_of_weight2 hMA hcross hα hΔ hWR hreg hn₀ h12 h13

/-- **Kernel-checked.** The pair `(0,3)`: `HypN11PiFacetAt` from its second-order residual. -/
theorem hypN11PiFacetAt_zero_three_of_deg [IsAlgClosed K] [CharZero K]
    (hD : HypN11PiFacetDegAt K 0 3) : HypN11PiFacetAt K 0 3 := by
  intro Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'
  obtain ⟨hMA, hcross⟩ := cand_r1m hQ
  by_cases h13 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      layeredGradG Q x₀ x₁ x₂ x₃ (pairV 1 3) = 0
  · exact hD Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'
      ⟨pairV 1 3, by decide, by decide, by decide, h13⟩
  by_cases h23 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      layeredGradG Q x₀ x₁ x₂ x₃ (pairV 2 3) = 0
  · exact hD Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'
      ⟨pairV 2 3, by decide, by decide, by decide, h23⟩
  exact piFacet_zeroThree_of_weight2 hMA hcross hα hΔ hWR hreg hn₀ h13 h23

/-- **Kernel-checked.** The pair `(3,2)`: `HypN11PiFacetAt` from its second-order residual. -/
theorem hypN11PiFacetAt_three_two_of_deg [IsAlgClosed K] [CharZero K]
    (hD : HypN11PiFacetDegAt K 3 2) : HypN11PiFacetAt K 3 2 := by
  intro Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'
  obtain ⟨hMA, hcross⟩ := cand_r1m hQ
  by_cases h02 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      layeredGradG Q x₀ x₁ x₂ x₃ (pairV 0 2) = 0
  · exact hD Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'
      ⟨pairV 0 2, by decide, by decide, by decide, h02⟩
  by_cases h12 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      layeredGradG Q x₀ x₁ x₂ x₃ (pairV 1 2) = 0
  · exact hD Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'
      ⟨pairV 1 2, by decide, by decide, by decide, h12⟩
  exact piFacet_threeTwo_of_weight2 hMA hcross hα hΔ hWR hreg hn₀ h02 h12

/-- **Kernel-checked: the residual of `HypWorldIIN11` after lane N11F.** `HypWorldIIN11` follows
from `HypN11UpperPureLagAt` at `(1,2)`, `(1,3)`, `(2,0)` and the second-order residuals
`HypN11PiFacetDegAt` at the boundary pairs `(0,1)`, `(0,3)`, `(3,2)`. -/
theorem hypWorldIIN11_of_goodPureLag_of_boundaryDeg [IsAlgClosed K] [CharZero K]
    (h12 : HypN11UpperPureLagAt K 1 2) (h13 : HypN11UpperPureLagAt K 1 3)
    (h20 : HypN11UpperPureLagAt K 2 0)
    (hD01 : HypN11PiFacetDegAt K 0 1) (hD03 : HypN11PiFacetDegAt K 0 3)
    (hD32 : HypN11PiFacetDegAt K 3 2) : HypWorldIIN11 K :=
  hypWorldIIN11_of_goodPureLag_of_boundaryPiFacetAt h12 h13 h20
    (hypN11PiFacetAt_zero_one_of_deg hD01) (hypN11PiFacetAt_zero_three_of_deg hD03)
    (hypN11PiFacetAt_three_two_of_deg hD32)

/-- **Kernel-checked.** The pair `(0,2)`: `HypN11PiFacetAt` from its second-order residual. -/
theorem hypN11PiFacetAt_zero_two_of_deg [IsAlgClosed K] [CharZero K]
    (hD : HypN11PiFacetDegAt K 0 2) : HypN11PiFacetAt K 0 2 := by
  intro Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'
  obtain ⟨hMA, hcross⟩ := cand_r1m hQ
  by_cases h12 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      layeredGradG Q x₀ x₁ x₂ x₃ (pairV 1 2) = 0
  · exact hD Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'
      ⟨pairV 1 2, by decide, by decide, by decide, h12⟩
  by_cases h23 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      layeredGradG Q x₀ x₁ x₂ x₃ (pairV 2 3) = 0
  · exact hD Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'
      ⟨pairV 2 3, by decide, by decide, by decide, h23⟩
  exact piFacet_zeroTwo_of_weight2 hMA hcross hα hΔ hWR hreg hn₀ h12 h23

/-- **Kernel-checked.** The pair `(3,1)`: `HypN11PiFacetAt` from its second-order residual. -/
theorem hypN11PiFacetAt_three_one_of_deg [IsAlgClosed K] [CharZero K]
    (hD : HypN11PiFacetDegAt K 3 1) : HypN11PiFacetAt K 3 1 := by
  intro Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'
  obtain ⟨hMA, hcross⟩ := cand_r1m hQ
  by_cases h01 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      layeredGradG Q x₀ x₁ x₂ x₃ (pairV 0 1) = 0
  · exact hD Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'
      ⟨pairV 0 1, by decide, by decide, by decide, h01⟩
  by_cases h12 : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ →
      layeredGradG Q x₀ x₁ x₂ x₃ (pairV 1 2) = 0
  · exact hD Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'
      ⟨pairV 1 2, by decide, by decide, by decide, h12⟩
  exact piFacet_threeOne_of_weight2 hMA hcross hα hΔ hWR hreg hn₀ h01 h12

/-- **Kernel-checked: `HypWorldIIN11` with one good-pair input.** `HypWorldIIN11` follows from
`HypN11UpperPureLagAt K 1 2` and the second-order residuals `HypN11PiFacetDegAt` at
`(0,1)`, `(0,3)`, `(3,2)`, `(0,2)`, `(3,1)`. The good pairs `(1,3)` and `(2,0)` are the `REV`
images of `(3,1)` and `(0,2)`, where the Π-facet at slot `3` resp. `0` excludes the stratum
(Theorem 15.6, remark of §15.7 of the dossier). -/
theorem hypWorldIIN11_of_pureLag12_of_deg [IsAlgClosed K] [CharZero K]
    (h12 : HypN11UpperPureLagAt K 1 2)
    (hD01 : HypN11PiFacetDegAt K 0 1) (hD03 : HypN11PiFacetDegAt K 0 3)
    (hD32 : HypN11PiFacetDegAt K 3 2) (hD02 : HypN11PiFacetDegAt K 0 2)
    (hD31 : HypN11PiFacetDegAt K 3 1) : HypWorldIIN11 K :=
  hypWorldIIN11_of_six_pairs (n11PairHyp_of_upperPureLagAt h12)
    (n11PairHyp_rev (n11PairHyp_three_of_piFacetAt (hypN11PiFacetAt_three_one_of_deg hD31)))
    (n11PairHyp_rev (n11PairHyp_zero_of_piFacetAt (hypN11PiFacetAt_zero_two_of_deg hD02)))
    (n11PairHyp_zero_of_piFacetAt (hypN11PiFacetAt_zero_one_of_deg hD01))
    (n11PairHyp_zero_of_piFacetAt (hypN11PiFacetAt_zero_three_of_deg hD03))
    (n11PairHyp_three_of_piFacetAt (hypN11PiFacetAt_three_two_of_deg hD32))

end R1Main

end IntegrableSystems.BHCC.GlobalO1Branch2W2
