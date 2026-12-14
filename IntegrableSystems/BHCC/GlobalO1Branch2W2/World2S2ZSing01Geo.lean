/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing01US
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing01GeoChart1
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing01GeoL3

/-! # Unconditional two-anchor geometry for singular support `{0,1}`

The reduced common family has units on faces zero and one. The three required
nonlinear symmetric helper links use face zero and invert only `normG Q x 0`.
-/

@[expose] public section

noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
open MvPolynomial IntegrableSystems.Cube
open Function hiding eval
open IntegrableSystems.BHCC IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1 IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open UnitLinks

/-- Two regular anchors and the three required helper links exist unconditionally. -/
theorem sing01GeometryAvailable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] :
    Sing01GeometryAvailable K := by
  intro Q h hT x hx
  have hcan := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have ht : top4V ∈ Q.vars := by
    rw [mem_vars_iff_degreeOf_ne_zero, h.hQ.degreeOf_eq_one top4V]
    exact Nat.one_ne_zero
  have hA0 := hatA_ne_zero hcan.multiAffine hcan.irreducible ht (0 : Fin 5)
  obtain ⟨N, D, G, hD, hcop, hfacA, hfacB⟩ :=
    cleared_reduced hcan.multiAffine hcan.consistent hA0
  obtain ⟨hG, hg0, hg1⟩ := s01_hG h hT hx
  have hanchor0 := anchor_unit_zero hcan.multiAffine hcan.irreducible h.hΔ
    hx.1 hx.2.1 hg0 (hfacA 0) (hfacB 0)
  have hchart1 := sing01_eval_initChartDen_one_ne_zero hcan.multiAffine h.hΔ
    hx.1 hx.2.1 hg0 hg1
  have hanchor1 := sing01_anchor_unit_of_regular hcan.multiAffine hcan.irreducible
    hx.2.1 1 hchart1 (hfacA 1) (hfacB 1)
  have hhelper := sing01_geo_l3_hatA_nonzero hcan.multiAffine h.hΔ hx.1 hx.2.1
    (fun η ↦ hG η 0) hg0
  refine ⟨⟨N, D, G, hD, hcop, hfacA, hfacB, hanchor0, hanchor1, ?_⟩⟩
  intro c hc
  fin_cases c
  · exact (hc rfl).elim
  · exact ⟨0, Or.inl (hhelper 0)⟩
  · exact ⟨0, Or.inl (hhelper 1)⟩
  · exact ⟨0, Or.inl (hhelper 2)⟩

#print axioms IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.sing01GeometryAvailable
end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
