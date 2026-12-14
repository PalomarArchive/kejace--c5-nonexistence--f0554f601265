module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1AllDeg
public import IntegrableSystems.BHCC.GlobalO1LevelIdeal.TopDiagOrder

/-!
# World II, stratum `(1,1)`: the statements delivered by the pole-based arguments (lane L4r)

**`HypWorldIIN11` is OPEN in Lean.** This module proves no new exclusion. It records, as exact named
statements, the two conclusions of the informal arguments of
`docs/conjectures/o1-branch2-world2.md`, §13, and proves (kernel-checked) that they imply
`HypWorldIIN11`.

* `HypN11UpperPureLag` (OPEN): in the `(1,1)` stratum the top solve of `Q` depends only on the
  variable `X_{lagW3 n₀}`. Written as a cross identity between the constant term
  `killVarBT top4V Q` and the slope `pderiv top4V Q` in the top variable, so no division occurs.
  §13 derives it by induction on the order of the Taylor expansion of the top solve at the upper
  split profile, with 5-cube initial data based at a layered point on the pole `x₀ = ψ(x₁)` of the
  lower solve (informal; the induction step is certified by exact computation only for
  `(n₀, n₀') ∈ {(1,2), (1,3), (2,0), (2,1)}`).
* `HypN11InnerUpperPureLag` (OPEN): the same statement for `(n₀, n₀') = (1, 2)` only.
* `HypN11PiFacet` (OPEN, not used in a proof here): on the profiles "bottom `b`, weight 1 `x₁`,
  weight 2 `x₂`, weight 3 free", the top solve depends only on the weight-3 value at `lagW3 n₀`.
  §13.7 sketches a derivation (NOT verified, and only for `botTopDisc` of order 2 with `β' = 0`) from
  the limit of the cross identity along a path into a layered pole point (`crossPoly4_path_limit` of
  lane L7g is the Lean tool for that limit). It implies `HypN11BotInfFacet`-type statements
  (informal).

Kernel-checked here:

* `botTopDisc_eq_zero_of_bot_cross`: if the top solve of a multiaffine `P` does not depend on the
  bottom variable (cross identity for all pairs of profiles that differ only at `bot4V`), then
  `botTopDisc P = 0`.
* `hypWorldIIN11_of_upperPureLag : HypN11UpperPureLag K → HypWorldIIN11 K`
  (`botTopDisc Q ≠ 0` for every `AllDegCandidate`, `botTopDisc_ne_zero`).
* `hypN11Inner_of_innerUpperPureLag : HypN11InnerUpperPureLag K → HypN11Inner K`.
* `hypWorldIIN11_of_wtOneEqVanish_of_innerUpperPureLag :
    HypN11WtOneEqVanish K → HypN11InnerUpperPureLag K → HypWorldIIN11 K`.
* `N11PairHyp K n₀ n₀'` (`HypWorldIIN11` at one pair), `n11PairHyp_rev` (`REV` exchanges `(n₀, n₀')` and
  `(n₀', n₀)`), `hypWorldIIN11_of_six_pairs`, and the exact residual after lane L4r,
  `hypWorldIIN11_of_goodPureLag_of_boundary`: `HypWorldIIN11` from `HypN11UpperPureLagAt` at the pairs
  `(1,2)`, `(1,3)`, `(2,0)` (informally proved in §13) and `N11PairHyp` at the boundary pairs `(0,1)`,
  `(0,3)`, `(3,2)` (open).
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2

section World2N1N1PoleJetSec

variable {K : Type*} [Field K]

/-- **OPEN (conclusion of the pole-based jet induction, `docs/conjectures/o1-branch2-world2.md`, §13).**
In the `(1,1)` stratum the top solve of `Q` depends only on `X_{lagW3 n₀}`: for two profiles `f`,
`g` with the same value at `lagW3 n₀`, the pairs (constant term, slope) of `Q` in the top variable
are proportional. -/
def HypN11UpperPureLag (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    splitRegPoly Q ≠ 0 → splitRegPoly (complementPoly Q) ≠ 0 →
    ∀ n₀ n₀' : Fin 4,
      clearedGradY Q (lagW3 n₀) ≠ 0 →
      (∀ n : Fin 4, n ≠ n₀ → clearedGradY Q (lagW3 n) = 0) →
      clearedGradY (complementPoly Q) (lagW3 n₀') ≠ 0 →
      (∀ n : Fin 4, n ≠ n₀' → clearedGradY (complementPoly Q) (lagW3 n) = 0) →
      ∀ f g : Vertex 4 → K, f (lagW3 n₀) = g (lagW3 n₀) →
        eval f (killVarBT top4V Q) * eval g (pderiv top4V Q) =
          eval g (killVarBT top4V Q) * eval f (pderiv top4V Q)

/-- **OPEN.** `HypN11UpperPureLag` for `(n₀, n₀') = (1, 2)` only. -/
def HypN11InnerUpperPureLag (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    splitRegPoly Q ≠ 0 → splitRegPoly (complementPoly Q) ≠ 0 →
    clearedGradY Q (lagW3 1) ≠ 0 →
    (∀ n : Fin 4, n ≠ 1 → clearedGradY Q (lagW3 n) = 0) →
    clearedGradY (complementPoly Q) (lagW3 2) ≠ 0 →
    (∀ n : Fin 4, n ≠ 2 → clearedGradY (complementPoly Q) (lagW3 n) = 0) →
    ∀ f g : Vertex 4 → K, f (lagW3 1) = g (lagW3 1) →
      eval f (killVarBT top4V Q) * eval g (pderiv top4V Q) =
        eval g (killVarBT top4V Q) * eval f (pderiv top4V Q)

/-- **OPEN (target of the limit at layered pole points, `docs/conjectures/o1-branch2-world2.md`,
§13.7; only a sketch exists).** In the `(1,1)` stratum, on the profiles "bottom `b`, weight 1 `x₁`, weight 2 `x₂`,
weight 3 free" the top solve depends only on the weight-3 value at `lagW3 n₀`. Not used in a proof
below. -/
def HypN11PiFacet (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    splitRegPoly Q ≠ 0 → splitRegPoly (complementPoly Q) ≠ 0 →
    ∀ n₀ n₀' : Fin 4,
      clearedGradY Q (lagW3 n₀) ≠ 0 →
      (∀ n : Fin 4, n ≠ n₀ → clearedGradY Q (lagW3 n) = 0) →
      clearedGradY (complementPoly Q) (lagW3 n₀') ≠ 0 →
      (∀ n : Fin 4, n ≠ n₀' → clearedGradY (complementPoly Q) (lagW3 n) = 0) →
      ∀ (b x₁ x₂ : K) (u u' : Fin 4 → K), u n₀ = u' n₀ →
        eval u (GlobalO1LevelIdeal.topB Q b x₁ x₂) * eval u' (GlobalO1LevelIdeal.topA Q b x₁ x₂) =
          eval u' (GlobalO1LevelIdeal.topB Q b x₁ x₂) * eval u (GlobalO1LevelIdeal.topA Q b x₁ x₂)

private theorem eval_update_bot_of_degreeOf_zero_pj {R : MvPolynomial (Vertex 4) K}
    (hdeg : R.degreeOf bot4V = 0) (M : Vertex 4 → K) (c : K) :
    eval (update M bot4V c) R = eval M R := by
  rw [← eval₂_id, ← eval₂_id]
  exact eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hdeg fun w hw ↦ update_of_ne hw c M

/-- **Kernel-checked.** If the pair (constant term, slope) of a multiaffine `P` in the top variable
is proportional at any two profiles that differ only at the bottom vertex, then `botTopDisc P = 0`. -/
theorem botTopDisc_eq_zero_of_bot_cross [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P)
    (hcross : ∀ f g : Vertex 4 → K, (∀ v, v ≠ bot4V → f v = g v) →
      eval f (killVarBT top4V P) * eval g (pderiv top4V P) =
        eval g (killVarBT top4V P) * eval f (pderiv top4V P)) :
    botTopDisc P = 0 := by
  apply MvPolynomial.funext
  intro M
  rw [map_zero]
  have h := hcross (update M bot4V 1) (update M bot4V 0)
    (fun v hv ↦ by rw [update_of_ne hv, update_of_ne hv])
  rw [killVarBT_top4V_eq_botTop hMA, pderiv_top4V_eq_botTop hMA] at h
  simp only [map_add, map_mul, eval_X, update_self,
    eval_update_bot_of_degreeOf_zero_pj (botTopC11_deg_bot_top hMA).1,
    eval_update_bot_of_degreeOf_zero_pj (botTopC10_deg_bot_top hMA).1,
    eval_update_bot_of_degreeOf_zero_pj (botTopC01_deg_bot_top hMA).1,
    eval_update_bot_of_degreeOf_zero_pj (botTopC00_deg_bot_top P).1] at h
  unfold botTopDisc
  rw [map_sub, map_mul, map_mul]
  linear_combination -h

private theorem lagW3_ne_bot4V_pj (n : Fin 4) : lagW3 n ≠ bot4V := by
  revert n; decide

/-- **Kernel-checked reduction.** `HypWorldIIN11` follows from the OPEN statement
`HypN11UpperPureLag`: a top solve that depends only on `X_{lagW3 n₀}` does not depend on the bottom
variable, so `botTopDisc Q = 0`, which no `AllDegCandidate` satisfies. -/
theorem hypWorldIIN11_of_upperPureLag [IsAlgClosed K] [CharZero K]
    (h : HypN11UpperPureLag K) : HypWorldIIN11 K := by
  intro Q hQ hα hΔ hW hWR hreg hregR n₀ n₀' hn₀ hother hn₀' hother'
  have hcand := (allDegCandidate_of_isBHCCPoly hQ).1
  refine botTopDisc_ne_zero hcand (botTopDisc_eq_zero_of_bot_cross hcand.multiAffine ?_)
  intro f g hfg
  exact h Q hQ hα hΔ hW hWR hreg hregR n₀ n₀' hn₀ hother hn₀' hother' f g
    (hfg _ (lagW3_ne_bot4V_pj n₀))

/-- **Kernel-checked reduction.** `HypN11Inner` follows from `HypN11InnerUpperPureLag`. -/
theorem hypN11Inner_of_innerUpperPureLag [IsAlgClosed K] [CharZero K]
    (h : HypN11InnerUpperPureLag K) : HypN11Inner K := by
  intro Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'
  have hcand := (allDegCandidate_of_isBHCCPoly hQ).1
  refine botTopDisc_ne_zero hcand (botTopDisc_eq_zero_of_bot_cross hcand.multiAffine ?_)
  intro f g hfg
  exact h Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother' f g
    (hfg _ (lagW3_ne_bot4V_pj 1))

/-- **Kernel-checked reduction.** `HypWorldIIN11` follows from the two OPEN statements
`HypN11WtOneEqVanish` (the cases `n₀ ∈ {0,3}` and, by `REV`, `n₀' ∈ {0,3}`) and
`HypN11InnerUpperPureLag` (the case `(1,2)` and, by `REV`, `(2,1)`). -/
theorem hypWorldIIN11_of_wtOneEqVanish_of_innerUpperPureLag [IsAlgClosed K] [CharZero K]
    (hV : HypN11WtOneEqVanish K) (hI : HypN11InnerUpperPureLag K) : HypWorldIIN11 K :=
  hypWorldIIN11_of_wtOneEqVanish_of_inner hV (hypN11Inner_of_innerUpperPureLag hI)

/-! ### The twelve pairs `(n₀, n₀')`, `REV`, and the exact residual after lane L4r -/

/-- `HypWorldIIN11` at one fixed pair `(n₀, n₀')`. -/
def N11PairHyp (K : Type*) [Field K] (n₀ n₀' : Fin 4) : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    splitRegPoly Q ≠ 0 → splitRegPoly (complementPoly Q) ≠ 0 →
    clearedGradY Q (lagW3 n₀) ≠ 0 →
    (∀ n : Fin 4, n ≠ n₀ → clearedGradY Q (lagW3 n) = 0) →
    clearedGradY (complementPoly Q) (lagW3 n₀') ≠ 0 →
    (∀ n : Fin 4, n ≠ n₀' → clearedGradY (complementPoly Q) (lagW3 n) = 0) → False

/-- `HypN11UpperPureLag` at one fixed pair `(n₀, n₀')`. **OPEN in Lean** for every pair; derived
informally (with exact certificates for the induction step) for the pairs `(1,2)`, `(1,3)`, `(2,0)`,
`(2,1)` in `docs/conjectures/o1-branch2-world2.md`, §13. -/
def HypN11UpperPureLagAt (K : Type*) [Field K] (n₀ n₀' : Fin 4) : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    splitRegPoly Q ≠ 0 → splitRegPoly (complementPoly Q) ≠ 0 →
    clearedGradY Q (lagW3 n₀) ≠ 0 →
    (∀ n : Fin 4, n ≠ n₀ → clearedGradY Q (lagW3 n) = 0) →
    clearedGradY (complementPoly Q) (lagW3 n₀') ≠ 0 →
    (∀ n : Fin 4, n ≠ n₀' → clearedGradY (complementPoly Q) (lagW3 n) = 0) →
    ∀ f g : Vertex 4 → K, f (lagW3 n₀) = g (lagW3 n₀) →
      eval f (killVarBT top4V Q) * eval g (pderiv top4V Q) =
        eval g (killVarBT top4V Q) * eval f (pderiv top4V Q)

/-- **Kernel-checked.** A top solve that depends only on `X_{lagW3 n₀}` excludes the pair. -/
theorem n11PairHyp_of_upperPureLagAt [IsAlgClosed K] [CharZero K] {n₀ n₀' : Fin 4}
    (h : HypN11UpperPureLagAt K n₀ n₀') : N11PairHyp K n₀ n₀' := by
  intro Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'
  have hcand := (allDegCandidate_of_isBHCCPoly hQ).1
  refine botTopDisc_ne_zero hcand (botTopDisc_eq_zero_of_bot_cross hcand.multiAffine ?_)
  intro f g hfg
  exact h Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother' f g
    (hfg _ (lagW3_ne_bot4V_pj n₀))

private theorem allDegAlpha_complementPoly_ne_zero_pj {P : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha P ≠ 0) : allDegAlpha (complementPoly P) ≠ 0 := by
  intro h0
  rw [allDegAlpha_complementPoly] at h0
  exact hα (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))

private theorem allDegDisc_complementPoly_eq_zero_pj {P : MvPolynomial (Vertex 4) K}
    (hΔ : allDegDisc P = 0) : allDegDisc (complementPoly P) = 0 := by
  unfold allDegDisc at hΔ ⊢
  rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
    allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
  have hcomm : allDegAlpha P * allDegDelta P - allDegGamma P * allDegBeta P = 0 := by
    linear_combination hΔ
  rw [hcomm, map_zero]

/-- **Kernel-checked.** `REV` exchanges the pairs `(n₀, n₀')` and `(n₀', n₀)`. -/
theorem n11PairHyp_rev [IsAlgClosed K] [CharZero K] {n₀ n₀' : Fin 4}
    (h : N11PairHyp K n₀ n₀') : N11PairHyp K n₀' n₀ := by
  intro Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'
  refine h (complementPoly Q) (isBHCCPoly_complementPoly_iff.mpr hQ)
    (allDegAlpha_complementPoly_ne_zero_pj hα) (allDegDisc_complementPoly_eq_zero_pj hΔ) hWR
    ?_ hregR ?_ hn₀' hother' ?_ ?_
  · rw [complementPoly_involutive]; exact hW
  · rw [complementPoly_involutive]; exact hreg
  · rw [complementPoly_involutive]; exact hn₀
  · rw [complementPoly_involutive]; exact hother

/-- **Kernel-checked.** `HypWorldIIN11` from the six pairs `(1,2)`, `(1,3)`, `(2,0)`, `(0,1)`,
`(0,3)`, `(3,2)`; the other six pairs with `n₀ ≠ n₀'` are their `REV` images, and `n₀ = n₀'` is
excluded by `botTopDisc_weight2_pair_of_N1_and_rev_N1`. -/
theorem hypWorldIIN11_of_six_pairs [IsAlgClosed K] [CharZero K]
    (h12 : N11PairHyp K 1 2) (h13 : N11PairHyp K 1 3) (h20 : N11PairHyp K 2 0)
    (h01 : N11PairHyp K 0 1) (h03 : N11PairHyp K 0 3) (h32 : N11PairHyp K 3 2) :
    HypWorldIIN11 K := by
  intro Q hQ hα hΔ hW hWR hreg hregR n₀ n₀' hn₀ hother hn₀' hother'
  have hR : IsBHCCPoly (complementPoly Q) := isBHCCPoly_complementPoly_iff.mpr hQ
  have hne : n₀ ≠ n₀' :=
    (botTopDisc_weight2_pair_of_N1_and_rev_N1 (allDegCandidate_of_isBHCCPoly hQ).1
      (allDegCandidate_of_isBHCCPoly hR).1 hα hΔ hreg hregR hn₀ hother hn₀' hother').1
  have key : ∀ a b : Fin 4, a ≠ b →
      (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) ∨
      (a = 2 ∧ b = 0) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
      (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨ (a = 3 ∧ b = 2) ∨ (a = 2 ∧ b = 3) := by decide
  rcases key n₀ n₀' hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h12 Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'
  · exact n11PairHyp_rev h12 Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'
  · exact h13 Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'
  · exact n11PairHyp_rev h13 Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'
  · exact h20 Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'
  · exact n11PairHyp_rev h20 Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'
  · exact h01 Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'
  · exact n11PairHyp_rev h01 Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'
  · exact h03 Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'
  · exact n11PairHyp_rev h03 Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'
  · exact h32 Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'
  · exact n11PairHyp_rev h32 Q hQ hα hΔ hW hWR hreg hregR hn₀ hother hn₀' hother'

/-- **Kernel-checked: the exact residual after lane L4r.** `HypWorldIIN11` follows from
* `HypN11UpperPureLagAt K 1 2`, `HypN11UpperPureLagAt K 1 3`, `HypN11UpperPureLagAt K 2 0`
  (OPEN in Lean; informal proof with exact certificates in §13 of the dossier), and
* the three boundary pairs `N11PairHyp K 0 1`, `N11PairHyp K 0 3`, `N11PairHyp K 3 2`
  (OPEN; no informal proof). -/
theorem hypWorldIIN11_of_goodPureLag_of_boundary [IsAlgClosed K] [CharZero K]
    (h12 : HypN11UpperPureLagAt K 1 2) (h13 : HypN11UpperPureLagAt K 1 3)
    (h20 : HypN11UpperPureLagAt K 2 0)
    (h01 : N11PairHyp K 0 1) (h03 : N11PairHyp K 0 3) (h32 : N11PairHyp K 3 2) :
    HypWorldIIN11 K :=
  hypWorldIIN11_of_six_pairs (n11PairHyp_of_upperPureLagAt h12) (n11PairHyp_of_upperPureLagAt h13)
    (n11PairHyp_of_upperPureLagAt h20) h01 h03 h32

end World2N1N1PoleJetSec

end IntegrableSystems.BHCC.GlobalO1Branch2W2
