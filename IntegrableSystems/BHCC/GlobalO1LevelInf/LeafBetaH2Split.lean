module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2PhiS0

/-!
# Leaf `(β)`, Hypothesis `H₂` (`y₀` dead on `S₁`): Strictly Narrower Split into `(A-nc)` with `Λ₂₃`, `(A-const)`, and `A|_{S₁} = 0` (`LeafBetaH2Split`)

Wires our kernel-checked `LeafBetaCaseBEmpty.gapLeafBeta_of_y0Dead`,
`LeafBetaH2PhiS0.exists_s1_classA_factor`, and
`LeafBetaH2PhiS0.s1_lambda23_clearTwoSlots_of_classAnc` into a clean, strictly narrower reduction
of `GapLeafBeta K` over any infinite field `K`:

1. **`GapLeafBetaClassAnc K`**: Stratum 5c, `y₀` dead on `S₁`, `P|_{S₁} = hS * (α x + β)` with
   `hS ≠ 0`, `α ≠ 0`, `(α, β)` coprime, `α.vars, β.vars ⊆ {w1Sub 1, w2Sub 1 2}`,
   `α.vars.Nonempty ∨ β.vars.Nonempty`, **AND** `P` vanishes identically on `Λ₂₃`
   (`clearTwoSlots pairCollapse23 (w3Sub 0) (w3Sub 1) α₂₃ β₂₃ R = 0` for `R ∈ {topASub P, topBSub P}`).
2. **`GapLeafBetaClassAconst K`**: Stratum 5c, `y₀` dead on `S₁`, and the `S₁` solve is constant
   (either `∃ c : K, rename s1Collapse4 (topBSub P) = -(C c * rename s1Collapse4 (topASub P))` with
   `rename s1Collapse4 (topASub P) ≠ 0`, OR `rename s1Collapse4 (topASub P) = 0 ∧ rename s1Collapse4 (topBSub P) ≠ 0`,
   i.e., constant solve `c ∈ K ∪ {∞}`).
3. **`gapLeafBeta_of_classAnc_of_classAconst`**: `GapLeafBetaClassAnc K → GapLeafBetaClassAconst K → GapLeafBeta K`.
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

noncomputable section

section LeafBetaH2Split

variable {K : Type*} [Field K]

/-- **Class `(A-nc)` of Leaf `(β)` `H₂` with `Λ₂₃` vanishing supplied:**
`P` is an `AllDegCandidate` in Stratum 5c (outside Regime `I₁` and `VanishFourS1Blocks`),
all 9 uncollapsed slots are dead on `S₁`, `P|_{S₁} = hS * (α x + β)` with `(α, β)` coprime in
`{U, W}` (`{w1Sub 1, w2Sub 1 2}`), `α` or `β` is nonconstant, and `P` vanishes identically on
`Λ₂₃ = H₂₃ ∩ {y₀ = y₁ = f(b, u₂)}`. -/
def GapLeafBetaClassAnc (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P → LevelInfStratum5c P →
    ¬ InRegimeI1 P → ¬ VanishFourS1Blocks P →
    rename s1Collapse4 (wronskianSub P (w3Sub 0)) = 0 →
    ∀ hS α β : MvPolynomial NonTop4 K,
      hS ≠ 0 → α ≠ 0 →
      (∀ q : MvPolynomial NonTop4 K, q ∣ α → q ∣ β → IsUnit q) →
      α.vars ⊆ ({w1Sub 1, w2Sub 1 2 (by decide)} : Finset NonTop4) →
      β.vars ⊆ ({w1Sub 1, w2Sub 1 2 (by decide)} : Finset NonTop4) →
      (α.vars.Nonempty ∨ β.vars.Nonempty) →
      rename s1Collapse4 (topASub P) = hS * α →
      rename s1Collapse4 (topBSub P) = hS * β →
      clearTwoSlots pairCollapse23 (w3Sub 0) (w3Sub 1)
        (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topASub P) = 0 →
      clearTwoSlots pairCollapse23 (w3Sub 0) (w3Sub 1)
        (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topBSub P) = 0 →
      False

/-- **Class `(A-const)` of Leaf `(β)` `H₂` (constant solve `c ∈ K ∪ {∞}` on `S₁`):**
`P` is an `AllDegCandidate` in Stratum 5c (outside Regime `I₁` and `VanishFourS1Blocks`),
`y₀` is dead on `S₁`, `P ≢ 0` on `S₁`, and either `B|_{S₁} = -c · A|_{S₁}` (`A|_{S₁} ≠ 0`) or
`A|_{S₁} = 0 ∧ B|_{S₁} ≠ 0`. -/
def GapLeafBetaClassAconst (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P → LevelInfStratum5c P →
    ¬ InRegimeI1 P → ¬ VanishFourS1Blocks P →
    rename s1Collapse4 (wronskianSub P (w3Sub 0)) = 0 →
    ((rename s1Collapse4 (topASub P) ≠ 0 ∧
        ∃ c : K, rename s1Collapse4 (topBSub P) = -(C c * rename s1Collapse4 (topASub P))) ∨
      (rename s1Collapse4 (topASub P) = 0 ∧ rename s1Collapse4 (topBSub P) ≠ 0)) →
    False

private theorem eq_C_of_vars_empty {σ : Type*} {f : MvPolynomial σ K} (hv : f.vars = ∅) :
    f = C (f.coeff 0) := by
  classical
  ext d
  rw [coeff_C]
  by_cases hd : d = 0
  · subst hd; simp
  · rw [ite_eq_right (Ne.symm hd)]
    by_contra hne
    obtain ⟨v, hv_supp⟩ := Finsupp.support_nonempty_iff.mpr hd
    have hmem : v ∈ f.vars := by
      rw [MvPolynomial.mem_vars_iff_mem_support]
      exact ⟨d, mem_support_iff.mpr hne, hv_supp⟩
    rw [hv] at hmem
    exact Finset.notMem_empty v hmem

/-- **Strictly narrower reduction of `GapLeafBeta K` to Class `(A-nc)` (with `Λ₂₃`) and Class `(A-const)`.** -/
theorem gapLeafBeta_of_classAnc_of_classAconst [Infinite K]
    (hAnc : GapLeafBetaClassAnc K) (hAconst : GapLeafBetaClassAconst K) :
    GapLeafBeta K := by
  refine gapLeafBeta_of_y0Dead fun P h h5c hnI1 hn4 hy0 _ hnotZ ↦ ?_
  by_cases hAs1 : rename s1Collapse4 (topASub P) = 0
  · have hBs1 : rename s1Collapse4 (topBSub P) ≠ 0 := fun hB0 ↦ hnotZ ⟨hAs1, hB0⟩
    exact hAconst P h h5c hnI1 hn4 hy0 (Or.inr ⟨hAs1, hBs1⟩)
  · obtain ⟨hS, α, β, hhS, hα, hAeq, hBeq, hcop, hα_sub, hβ_sub⟩ :=
      exists_s1_classA_factor h hy0 hAs1
    by_cases hnc : α.vars.Nonempty ∨ β.vars.Nonempty
    · obtain ⟨hL23A, hL23B⟩ :=
        s1_lambda23_clearTwoSlots_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
      exact hAnc P h h5c hnI1 hn4 hy0 hS α β hhS hα hcop hα_sub hβ_sub hnc hAeq hBeq hL23A hL23B
    · push Not at hnc
      set a0 := α.coeff 0
      set b0 := β.coeff 0
      have hαC : α = C a0 := eq_C_of_vars_empty hnc.1
      have hβC : β = C b0 := eq_C_of_vars_empty hnc.2
      have ha0 : a0 ≠ 0 := fun h0 ↦ hα (by rw [hαC, h0, map_zero])
      refine hAconst P h h5c hnI1 hn4 hy0 (Or.inl ⟨hAs1, -(b0 / a0), ?_⟩)
      rw [hAeq, hBeq, hαC, hβC]
      have hc : -(C (-(b0 / a0)) * (hS * C a0)) = hS * C ((b0 / a0) * a0) := by
        simp only [map_neg, map_mul]; ring
      rw [hc, div_mul_cancel₀ _ ha0]

end LeafBetaH2Split

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
