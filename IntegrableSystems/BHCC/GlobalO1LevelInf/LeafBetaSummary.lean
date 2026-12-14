module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaY2
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaS1NV

/-!
# Stratum 5c on `S₁`: what is kernel-checked (`LeafBetaSummary`, O1 lane BETA)

The results of lane BETA in the vocabulary of `LeafBetaS1NV` (`NVS1 P s`: `W_{y_s}(P)` does not
vanish on `S₁`).

* `nvS1_iff_rename_s1Collapse4`: `NVS1 P s` is `rename s1Collapse4 (wronskianSub P (w3Sub s)) ≠ 0`.
* `stratum5c_y_dead_of_nvS1_zero`: for every `AllDegCandidate` in Stratum 5c, if `y₀` is alive on
  `S₁`, then `y₁`, `y₂`, `y₃` are dead on `S₁`. (`y₁`, `y₃`:
  `wronskian_S1_dir1_dir3_of_dir0_ne_zero`; `y₂`: `stratum5c_y2_dead_of_y0_alive`.)
* `stratum5c_caseB_factor'`: `stratum5c_caseB_factor` with the dead-slot hypothesis reduced to the
  two slots `u₀`, `w₀₃` (the slots `w₀₁`, `w₀₂` are dead by `LeafBetaY2`).

`GapLeafBeta K` is not proved.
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

section LeafBetaSummary

variable {K : Type*} [Field K]

theorem collapseS1_fac_s1Collapse4 : ∀ u u' : NonTop4,
    collapseS1 u = collapseS1 u' → s1Collapse4 u = s1Collapse4 u' := by decide

theorem collapseS1_comp_s1Collapse4 : ∀ u : NonTop4,
    collapseS1 (s1Collapse4 u) = collapseS1 u := by decide

/-- Vanishing on `S₁` in the two encodings: evaluation through `collapseS1`, and
`rename s1Collapse4`. -/
theorem forall_eval_collapseS1_eq_zero_iff [Infinite K] (F : MvPolynomial NonTop4 K) :
    (∀ y : Vertex 4 → K, eval (fun v : NonTop4 ↦ y (collapseS1 v)) F = 0) ↔
      rename s1Collapse4 F = 0 := by
  constructor
  · intro h0
    refine rename_eq_zero_of_rename_eq_zero_of_fac (e := collapseS1) collapseS1_fac_s1Collapse4 ?_
    refine MvPolynomial.funext fun y ↦ ?_
    rw [eval_rename, map_zero]
    exact h0 y
  · intro h0 y
    have hfun : (fun v : NonTop4 ↦ y (collapseS1 v)) =
        (fun v : NonTop4 ↦ y (collapseS1 v)) ∘ s1Collapse4 := by
      funext v
      simp only [Function.comp_apply, collapseS1_comp_s1Collapse4]
    rw [hfun, ← eval_rename, h0, map_zero]

/-- `NVS1 P s` in the encoding of lane BETA. -/
theorem nvS1_iff_rename_s1Collapse4 [Infinite K] (P : MvPolynomial (Vertex 4) K) (s : Fin 4) :
    NVS1 P s ↔ rename s1Collapse4 (wronskianSub P (w3Sub s)) ≠ 0 := by
  rw [← not_iff_not, not_not, ← forall_eval_collapseS1_eq_zero_iff]
  unfold NVS1
  push Not
  rfl

/-- **Stratum 5c: if `y₀` is alive on `S₁`, then `y₁`, `y₂`, `y₃` are dead on `S₁`.** -/
theorem stratum5c_y_dead_of_nvS1_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P) (h0 : NVS1 P 0) :
    ¬ NVS1 P 1 ∧ ¬ NVS1 P 2 ∧ ¬ NVS1 P 3 := by
  obtain ⟨h1, h3⟩ := wronskian_S1_dir1_dir3_of_dir0_ne_zero h h5c.2.1 h5c.2.2 h0
  refine ⟨fun ⟨y, hy⟩ ↦ hy (h1 y), ?_, fun ⟨y, hy⟩ ↦ hy (h3 y)⟩
  rw [nvS1_iff_rename_s1Collapse4, not_not]
  exact stratum5c_y2_dead_of_y0_alive h h5c ((nvS1_iff_rename_s1Collapse4 P 0).mp h0)

/-- **Stratum 5c, case (B), with two dead-slot hypotheses.** If `y₀` is alive on `S₁` and `u₀`,
`w₀₃` are dead on `S₁`, then `(A, B)` on `S₁` has an irreducible common factor `γ` that vanishes on
`Σ` and, placed on lower `0` of `φ₁`, divides `W_{y₁}(P)` on `H₂₃` in the coordinates of one of the
lowers `2, 3, 4`. -/
theorem stratum5c_caseB_factor' [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P)
    (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0)
    (hu0 : rename s1Collapse4 (wronskianSub P (w1Sub 0)) = 0)
    (hw03 : rename s1Collapse4 (wronskianSub P (w2Sub 0 3 (by decide))) = 0) :
    ∃ (γ : MvPolynomial NonTop4 K) (v : NonTop4), Irreducible γ ∧ sigmaCollapse4 v ≠ v ∧
      γ.degreeOf v = 1 ∧ γ ∣ rename s1Collapse4 (topASub P) ∧
      γ ∣ rename s1Collapse4 (topBSub P) ∧ rename sigmaCollapse4 γ = 0 ∧
      ∃ j : Fin 3, rename iota0 γ ∣
        rename (phi1Collapse5 ∘ lowerInitSub (![2, 3, 4] j)) (wronskianSub P (w3Sub 1)) := by
  refine stratum5c_caseB_factor h h5c hy0S fun v hmoved ↦ ?_
  rcases sigmaCollapse4_moved v hmoved with rfl | rfl | rfl | rfl
  · exact hu0
  · exact stratum5c_w01_dead_of_y0_alive h h5c hy0S
  · exact stratum5c_w02_dead_of_y0_alive h h5c hy0S
  · exact hw03

end LeafBetaSummary

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
