module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1PureLagR1Main
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryR2Main

/-!
# World II, stratum `(1,1)`: the residual of `HypWorldIIN11` after lane N11J

Lane N11J kernel-checked the case `r = 1` of the last pair `(1,2)` (`n11Pair12_false_of_order_one`,
`World2N1N1PureLagR1Main`): `r = globalMinOrderBT` is the order of `botTopDisc Q` along the middle
layer family, and `r ≥ 1`. The exact residual is the case `r ≥ 2` (informally `r = 2`, §13.1 (F2) of
`docs/conjectures/o1-branch2-world2.md`):

* `HypN11Pair12R2 K` (**OPEN**): the `(1,1)` stratum at `(1,2)` with `2 ≤ r` is empty. This is a
  strictly weaker statement than `N11PairHyp K 1 2` (it carries the extra hypothesis `2 ≤ r`).
* `n11PairHyp_one_two_of_r2 : HypN11Pair12R2 K → N11PairHyp K 1 2` (kernel-checked),
* `hypN11UpperPureLagAt_one_two_of_r2 : HypN11Pair12R2 K → HypN11UpperPureLagAt K 1 2`,
* `hypWorldIIN11_of_r2 : HypN11Pair12R2 K → HypWorldIIN11 K` (with lane N11H's
  `hypWorldIIN11_of_pureLag12`).

The route for the residual (§15.13 of the dossier): the same defect argument at a base point on the
pole `x₀ = ψ(x₁)` (`poleSeries_cross`, `World2N1N1PoleSeries`), where the first-order lower solves
have the shape `th2` and `rigid12` (`World2N1N1Good12`) applies; missing in Lean: the first-order
coefficient of the pole lower solves in the shape `th2`, which needs (R1) for `∇t*` (the gradient
of `∂_bot Q` at the pole point; (R1) for `∇b*` is `layeredGradA_R1_shape_of_degHyp`) and the
general Hessian identity at the pole point.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1Branch2

variable {K : Type*} [Field K]

/-- **OPEN.** The `(1,1)` stratum at the pair `(1,2)` with `botTopDisc` of order `≥ 2` along the
middle layer family is empty. -/
def HypN11Pair12R2 (K : Type*) [Field K] [IsAlgClosed K] [CharZero K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, ∀ hQ : IsBHCCPoly Q, allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    splitRegPoly Q ≠ 0 → splitRegPoly (complementPoly Q) ≠ 0 →
    clearedGradY Q (lagW3 1) ≠ 0 →
    (∀ n : Fin 4, n ≠ 1 → clearedGradY Q (lagW3 n) = 0) →
    clearedGradY (complementPoly Q) (lagW3 2) ≠ 0 →
    (∀ n : Fin 4, n ≠ 2 → clearedGradY (complementPoly Q) (lagW3 n) = 0) →
    2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1 → False

/-- **Kernel-checked.** The pair `(1,2)` from its case `r ≥ 2`. -/
theorem n11PairHyp_one_two_of_r2 [IsAlgClosed K] [CharZero K] (h : HypN11Pair12R2 K) :
    N11PairHyp K 1 2 := by
  intro Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'
  have hpos := globalMinOrderBT_pos (allDegCandidate_of_isBHCCPoly hQ).1 hα hΔ
  rcases Nat.lt_or_ge (globalMinOrderBT (allDegCandidate_of_isBHCCPoly hQ).1) 2 with hlt | hge
  · exact N11Defect.n11Pair12_false_of_order_one hQ hα hΔ hreg hregR hn₀ hother hn₀' hother'
      (by omega)
  · exact h Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother' hge

/-- **Kernel-checked.** `HypN11UpperPureLagAt K 1 2` from the case `r ≥ 2` (its hypotheses are
then contradictory). -/
theorem hypN11UpperPureLagAt_one_two_of_r2 [IsAlgClosed K] [CharZero K]
    (h : HypN11Pair12R2 K) : HypN11UpperPureLagAt K 1 2 := by
  intro Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'
  exact (n11PairHyp_one_two_of_r2 h Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother').elim

/-- **Kernel-checked.** `HypWorldIIN11` from the single residual `HypN11Pair12R2`. -/
theorem hypWorldIIN11_of_r2 [IsAlgClosed K] [CharZero K] (h : HypN11Pair12R2 K) :
    HypWorldIIN11 K :=
  hypWorldIIN11_of_pureLag12 (hypN11UpperPureLagAt_one_two_of_r2 h)

end IntegrableSystems.BHCC.GlobalO1Branch2W2
