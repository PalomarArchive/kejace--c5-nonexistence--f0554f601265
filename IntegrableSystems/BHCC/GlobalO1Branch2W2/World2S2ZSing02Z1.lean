/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1.O1OpenAssembly02SingF1
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZUnitLinksFinal
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02Z1Cert

/-!
# Z1: cascade consumer with concrete E2 geometry

Source-inspected, not compiled. The unconditional theorem bodies below use the concrete
chart and pair-01 lift in World2S2ZUnitLinksFinal.lean. They have not been kernel-checked.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial IntegrableSystems.Cube Matrix
open Function hiding eval
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.RegCascade (Ser linForm)
open UnitLinks

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- The generated dual certificate converted to precisely the primal closure input of R. -/
theorem rlZ1_regClosure {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    {a1 g0 g2 : K}
    (hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) =
      tauMat (fun _ ↦ rl02Nu 0 0 0 0 0 a1 0 0 0 0 g0 g2) i *ᵥ restrictV5 η)
    (hg0 : g0 ≠ 0) (hg2 : g2 ≠ 0) :
    ∀ T : Submodule K (Fin 15 → K),
      (∀ i ∈ ({0} : Set (Fin 5)), ∀ j ∈ (Set.univ : Set (Fin 5)),
        ∀ n : Vertex 5 → K, RegCascade.act (regM Q (baseInit x) j) n ∈ T →
          RegCascade.act (regM Q (baseInit x) i) n ∈ T) →
      ∀ e : Fin 15 → K, ∑ v, rlZ1Lam g0 g2 v * e v = 0 → e ∈ T := by
  classical
  intro T hT e he
  obtain ⟨W, hW1, hW2⟩ := reg_closure_dual hG {0} Finset.univ T
    (fun i hi j _ n hn ↦ hT i (by simpa using hi) j (Set.mem_univ _) n hn)
  refine hW2 e fun U hU ↦ ?_
  obtain ⟨t, rfl⟩ := rlZ1_clos a1 g0 g2 hg0 hg2 W hW1 U hU
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, he, mul_zero]

/-- The Z1 contradiction with an explicit E2 point certificate. It handles either ordering
of the orders of A and B and requires no order-two hypothesis. -/
theorem rlZ1_core_of_pointData {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0) {a1 g0 g2 : K}
    (hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) =
      tauMat (fun _ ↦ rl02Nu 0 0 0 0 0 a1 0 0 0 0 g0 g2) i *ᵥ restrictV5 η)
    (hg0 : g0 ≠ 0) (hg2 : g2 ≠ 0) (data : PointData Q x) : False := by
  classical
  obtain ⟨hcop, hA0, hB0, -, -, hF0, hF1, hcr⟩ := sing_reg_setup h hαx hAx
  have honto0 : Function.Surjective (RegCascade.act (regM Q (baseInit x) 0)) :=
    regM_onto hG (rlZ1_onto0 a1 g0 g2 hg0 hg2)
  have honto : ∀ i ∈ ({0} : Set (Fin 5)),
      Function.Surjective (RegCascade.act (regM Q (baseInit x) i)) := by
    intro i hi
    have hi0 : i = 0 := Set.mem_singleton_iff.mp hi
    subst i
    exact honto0
  have hA : centerA Q x ≠ 0 :=
    RegCascade.ne_zero_of_isRelPrime_of_eval_zero hcop hB0
  have hB : centerB Q x ≠ 0 :=
    RegCascade.ne_zero_of_isRelPrime_of_eval_zero hcop.symm hA0
  obtain ⟨a, hAa, hLa, -⟩ := RegCascade.exists_order hA
  obtain ⟨b, hBb, hLb, -⟩ := RegCascade.exists_order hB
  rcases le_total a b with hab | hba
  · exact RegCascade.reg_false_of_order
      (regF Q (baseInit x) (upperPoint Q x)) hF0 (regM Q (baseInit x)) hF1
      hcop hA0 a hAa (Ideal.pow_le_pow_right hab hBb) hLa {0} Set.univ
      (fun _ _ ↦ Set.mem_univ _) (fun i _ j _ ↦ hcr i j) honto
      (usableA_of_pointData data hF0 hF1 honto0 hAa hLa)
      (rlZ1Lam g0 g2) (rlZ1_regClosure hG hg0 hg2)
  · exact RegCascade.reg_false_of_order
      (regF Q (baseInit x) (upperPoint Q x)) hF0 (regM Q (baseInit x)) hF1
      hcop.symm hB0 b hBb (Ideal.pow_le_pow_right hba hAa) hLb {0} Set.univ
      (fun _ _ ↦ Set.mem_univ _) (fun i _ j _ ↦ by linear_combination hcr j i) honto
      (usableB_of_pointData data hF0 hF1 honto0 hBb hLb)
      (rlZ1Lam g0 g2) (rlZ1_regClosure hG hg0 hg2)

/-- The exact `rl02_F1_pt` pattern, with the missing E2 point certificate explicit. -/
theorem rlZ1_pt_of_pointData {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hT : SingW3SuppEq Q {0, 2}) {x : Fin 4 → K} (hx : NondegOnW3 Q {0, 2} x)
    (hF : S02F1 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
      (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5))
    (ha0 : normA Q x 0 = 0) (data : PointData Q x) : False := by
  obtain ⟨hG, hg0, hg2⟩ := rl02_hG h hT hx
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := hF
  rw [e0, e1, e2, e3, e4, e5, e6, e7, ha0] at hG
  exact rlZ1_core_of_pointData h hx.1 hx.2.1 hG hg0 hg2 data

/-- The point-data interface for Z1, supplied below from the concrete geometric draft. -/
def Z1PointDataAvailable (K : Type*) [Field K] : Prop :=
  ∀ (Q : MvPolynomial (Vertex 4) K), SingData Q → SingW3SuppEq Q {0, 2} →
    ∀ (x : Fin 4 → K), NondegOnW3 Q {0, 2} x →
      S02F1 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
        (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) →
      normA Q x 0 = 0 → Nonempty (PointData Q x)

/-- The geometric interface between reduced factors and the Z1 consumer.
`z1ChartGeometryAvailable` supplies a source-only construction below. -/
def Z1ChartGeometryAvailable (K : Type*) [Field K] : Prop :=
  ∀ (Q : MvPolynomial (Vertex 4) K), SingData Q → SingW3SuppEq Q {0, 2} →
    ∀ (x : Fin 4 → K), NondegOnW3 Q {0, 2} x →
      S02F1 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
        (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5) →
      normA Q x 0 = 0 →
      ∃ (N D : InitRing K) (G : Fin 5 → InitRing K),
        D ≠ 0 ∧ IsRelPrime N D ∧
        (∀ i, hatA Q i = G i * D) ∧ (∀ i, hatB Q i = -G i * N) ∧
        eval (baseInit x) (G 0) ≠ 0 ∧
        ∀ c : Fin 4, ∃ d : Fin 5,
          deltaMap c (hatA Q d) ≠ 0 ∨ deltaMap c (hatB Q d) ≠ 0

/-- The three nonlinear L3 bridges leave only the pair-01 helper to construct. -/
theorem z1_helpers_of_delta01 {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hT : SingW3SuppEq Q {0, 2}) {x : Fin 4 → K} (hx : NondegOnW3 Q {0, 2} x)
    (hF : S02F1 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
      (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5))
    (ha0 : normA Q x 0 = 0) (h01 : deltaMap 0 (hatA Q 2) ≠ 0) :
    ∀ c : Fin 4, ∃ d : Fin 5, deltaMap c (hatA Q d) ≠ 0 ∨ deltaMap c (hatB Q d) ≠ 0 := by
  obtain ⟨hG, hg0, hg2⟩ := rl02_hG h hT hx
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7⟩ := hF
  rw [e0, e1, e2, e3, e4, e5, e6, e7, ha0] at hG
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hnv := geo_l3_hatA_nonzero hMA h.hΔ hx.1 hx.2.1 (fun η ↦ hG η 0) hg0
  intro c
  fin_cases c
  · exact ⟨2, Or.inl h01⟩
  · exact ⟨0, Or.inl (hnv 0)⟩
  · exact ⟨0, Or.inl (hnv 1)⟩
  · exact ⟨0, Or.inl (hnv 2)⟩

/-- Concrete reduced factors, the regular anchor chart, and all four symmetric helpers. -/
theorem z1ChartGeometryAvailable : Z1ChartGeometryAvailable K := by
  intro Q h hT x hx hF ha0
  have hcan := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have ht : top4V ∈ Q.vars := by
    rw [mem_vars_iff_degreeOf_ne_zero, h.hQ.degreeOf_eq_one top4V]
    exact Nat.one_ne_zero
  have hA0 := hatA_ne_zero hcan.multiAffine hcan.irreducible ht (0 : Fin 5)
  obtain ⟨N, D, G, hD, hcop, hfacA, hfacB⟩ :=
    cleared_reduced hcan.multiAffine hcan.consistent hA0
  obtain ⟨-, hg0, hg2⟩ := rl02_hG h hT hx
  have hanchor := anchor_unit_zero hcan.multiAffine hcan.irreducible h.hΔ
    hx.1 hx.2.1 hg0 (hfacA 0) (hfacB 0)
  have h01 := delta01_hatA2_ne_zero h hx.1 hx.2.1 hg2
  exact ⟨N, D, G, hD, hcop, hfacA, hfacB, hanchor,
    z1_helpers_of_delta01 h hT hx hF ha0 h01⟩

/-- Taylor clearing no longer needs to be supplied by a caller. -/
theorem z1PointDataAvailable_of_chartGeometry (hgeo : Z1ChartGeometryAvailable K) :
    Z1PointDataAvailable K := by
  intro Q h hT x hx hF ha0
  obtain ⟨N, D, G, hD, hcop, hfacA, hfacB, hanchor, hhelper⟩ :=
    hgeo Q h hT x hx hF ha0
  exact ⟨pointData_of_factors h hx.1 hx.2.1 N D G hD hcop hfacA hfacB hanchor hhelper⟩

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

namespace IntegrableSystems.BHCC.GlobalO1

open MvPolynomial IntegrableSystems.Cube
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- Conditional assembly only: the E2 construction remains an explicit hypothesis. -/
theorem o1Sing02Z1_of_pointData (hdata : Z1PointDataAvailable K) : O1Sing02Z1 K := by
  intro Q h hT hall
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr (s02NPoly_ne_zero h hT)
  have hnx : NondegOnW3 Q {0, 2} x := s02_nondeg_of_eval hx
  obtain ⟨hF, ha0⟩ := hall x hnx
  obtain ⟨data⟩ := hdata Q h hT x hnx hF ha0
  exact rlZ1_pt_of_pointData h hT hnx hF ha0 data

/-- Conditional closure of the cell, reusing the existing assembly theorem unchanged. -/
theorem o1SingCell02_of_pointData (hdata : Z1PointDataAvailable K) : O1SingCell02 K :=
  o1SingCell02_of_Z1 (o1Sing02Z1_of_pointData hdata)

/-- Conditional assembly with the Taylor construction discharged. -/
theorem o1Sing02Z1_of_chartGeometry (hgeo : Z1ChartGeometryAvailable K) : O1Sing02Z1 K :=
  o1Sing02Z1_of_pointData (z1PointDataAvailable_of_chartGeometry hgeo)

/-- The cell follows once the two remaining geometric constructions are available. -/
theorem o1SingCell02_of_chartGeometry (hgeo : Z1ChartGeometryAvailable K) : O1SingCell02 K :=
  o1SingCell02_of_Z1 (o1Sing02Z1_of_chartGeometry hgeo)

/-- The Z1 consumer with its concrete geometric construction supplied. Uncompiled draft. -/
theorem o1Sing02Z1 : O1Sing02Z1 K :=
  o1Sing02Z1_of_chartGeometry z1ChartGeometryAvailable

/-- The Sing {0,2} cell with no additional geometric availability hypothesis. -/
theorem o1SingCell02 : O1SingCell02 K := o1SingCell02_of_Z1 o1Sing02Z1

end IntegrableSystems.BHCC.GlobalO1

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

/-- The unconditional cell theorem exposed in the Z1 construction namespace. -/
theorem o1SingCell02 {K : Type*} [Field K] [IsAlgClosed K] [CharZero K] :
    GlobalO1.O1SingCell02 K := GlobalO1.o1SingCell02

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
