module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.Branch3BTripleNV

/-!
# Leaf `(β)` and Stratum 5c from Wronskian nonvanishing on `S₁` (`LeafBetaS1NV`)

This module does **not** prove that Leaf `(β)` is empty. It records the exact nonvanishing statement
on the locus `S₁ = {u₁ = u₂ = u₃, w₁₂ = w₁₃ = w₂₃}` (`collapseS1`: the weight-1 and the weight-2
vertices without bit `0` identified) that excludes Leaf `(β)`, and in fact all of Stratum 5c:

* `S1NV P`: `W_{lagW3 0}(P) ≢ 0` on `S₁`, and `W_{lagW3 1}(P) ≢ 0` or `W_{lagW3 3}(P) ≢ 0` on `S₁`.
* `not_levelInfStratum5c_of_S1NV`: an `AllDegCandidate P` in Stratum 5c with `S1NV P` does not exist.
  Only `P` itself is used; the Leaf `(β)` hypotheses `¬ InRegimeI1 P` and `¬ VanishFourS1Blocks P` are
  not needed.
* `HypS1NV K` (every `AllDegCandidate` satisfies `S1NV`) gives `GapLeafBeta K`
  (`gapLeafBeta_of_hypS1NV`) and excludes Stratum 5c on its own
  (`allDegCandidate_not_levelInf_of_hypS1NV`, `not_layerPoly_eq_zero_of_isBHCCPoly_of_hypS1NV`).

`HypS1NV K` is open. Since `S₁ ⊂ T₀ = {u₁ = u₂ = u₃}`, nonvanishing on `S₁` at the slots `0` and `1`
implies `TripleNV P` (not formalized here), so that version of `HypS1NV` is stronger than `HypTripleNV`.

Proof: the kernel-checked `wronskian_S1_dir1_dir3_of_dir0_ne_zero` (module `LeafGammaAndI1`; the `c₀`
lemma with `S₀` on lower `0`, lowers `1, …, 4` on `S₁`) says that in Stratum 5c, `W_{lagW3 0} ≢ 0` on
`S₁` forces `W_{lagW3 1} ≡ 0` and `W_{lagW3 3} ≡ 0` on `S₁`.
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

section LeafBetaS1NV

variable {K : Type*} [Field K]

/-- `W_{lagW3 s}(P)` does not vanish identically on `S₁`. -/
def NVS1 (P : MvPolynomial (Vertex 4) K) (s : Fin 4) : Prop :=
  ∃ y : Vertex 4 → K,
    eval (fun v : NonTop4 ↦ y (collapseS1 v)) (wronskianSub P ⟨lagW3 s, lagW3_ne_top4V s⟩) ≠ 0

/-- Nonvanishing on `S₁` of `W_{lagW3 0}` and of `W_{lagW3 1}` or `W_{lagW3 3}`. -/
def S1NV (P : MvPolynomial (Vertex 4) K) : Prop :=
  NVS1 P 0 ∧ (NVS1 P 1 ∨ NVS1 P 3)

/-- **Open statement (`S₁` locus).** Every `AllDegCandidate` satisfies `S1NV`. -/
def HypS1NV (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P → S1NV P

/-- **Stratum 5c from `S₁`.** An `AllDegCandidate P` in Stratum 5c with `S1NV P` does not exist. -/
theorem not_levelInfStratum5c_of_S1NV [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P) (hS : S1NV P) : False := by
  obtain ⟨-, hA, hB⟩ := h5c
  obtain ⟨h1, h3⟩ := wronskian_S1_dir1_dir3_of_dir0_ne_zero h hA hB hS.1
  rcases hS.2 with ⟨y, hy⟩ | ⟨y, hy⟩
  · exact hy (h1 y)
  · exact hy (h3 y)

/-- `HypS1NV K` closes Leaf `(β)`. -/
theorem gapLeafBeta_of_hypS1NV [Infinite K] (H : HypS1NV K) : GapLeafBeta K :=
  fun P h h5c _ _ ↦ not_levelInfStratum5c_of_S1NV h h5c (H P h)

/-- `HypS1NV K` alone excludes Stratum 5c for every `AllDegCandidate`. -/
theorem allDegCandidate_not_levelInf_of_hypS1NV [Infinite K] (H : HypS1NV K)
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P) (h5c : LevelInfStratum5c P) : False :=
  not_levelInfStratum5c_of_S1NV h h5c (H P h)

/-- The `hLevel` form: given `HypS1NV K`, no `IsBHCCPoly Q` has `layerPoly Q = 0`. -/
theorem not_layerPoly_eq_zero_of_isBHCCPoly_of_hypS1NV [IsAlgClosed K] [CharZero K]
    (H : HypS1NV K) :
    ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → layerPoly Q = 0 → False := by
  intro Q h hL
  obtain ⟨hA, hB⟩ := GlobalO1LevelProp.isBHCCPoly_levelIdeal_implies_stratum5c h hL
  exact allDegCandidate_not_levelInf_of_hypS1NV H (allDegCandidate_of_isBHCCPoly h).1 ⟨hL, hA, hB⟩

end LeafBetaS1NV

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
