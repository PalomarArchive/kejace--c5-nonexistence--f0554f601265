/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreLinear

/-!
# Dimensions and exact coordinate annihilators of the two closures
-/

@[expose] public section

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
open Matrix MvPolynomial
variable {K : Type*} [Field K]

/-- The annihilator of a coordinate zero space consists exactly of covectors
supported on its defining coordinate set. -/
theorem coordinate_annihilator (W : Finset (Fin 15)) (U : Fin 15 → K) :
    (∀ y ∈ coordinateKernel W, ∑ r, U r * y r = 0) ↔ ∀ r ∉ W, U r = 0 := by
  classical
  constructor
  · intro h r hr
    have hy : Pi.single r (1 : K) ∈ coordinateKernel W := by
      intro i hi
      have hir : i ≠ r := fun he ↦ hr (he ▸ hi)
      simp [Pi.single_apply, hir, Ne.symm hir]
    have hh := h (Pi.single r 1) hy
    simpa [Pi.single_apply] using hh
  · intro h y hy
    apply Finset.sum_eq_zero
    intro r _
    by_cases hr : r ∈ W
    · rw [hy r hr, mul_zero]
    · rw [h r hr, zero_mul]

def closureSlots012 : Fin 6 → Fin 15 := ![7,6,5,12,13,14]

def closureProjection012 : (Fin 15 → K) →ₗ[K] (Fin 6 → K) where
  toFun := fun y i ↦ y (closureSlots012 i)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem closureProjection012_onto : Function.Surjective (closureProjection012 (K := K)) := by
  intro y
  refine ⟨![0, 0, 0, 0, 0, y 2, y 1, y 0, 0, 0, 0, 0, y 3, y 4, y 5], ?_⟩
  funext i
  fin_cases i <;> rfl

theorem closureProjection012_ker :
    LinearMap.ker (closureProjection012 (K := K)) = coordinateKernel W012 := by
  ext y
  simp [LinearMap.mem_ker, closureProjection012, closureSlots012,
    coordinateKernel, W012, funext_iff, Fin.forall_fin_succ]

theorem closure_dimension012 :
    Module.finrank K (coordinateKernel (K := K) (W012 : Finset (Fin 15))) = 9 := by
  have hh := (closureProjection012 (K := K)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr closureProjection012_onto, closureProjection012_ker] at hh
  simp only [finrank_top, Module.finrank_pi, Fintype.card_fin] at hh
  omega

def closureSlots234 : Fin 6 → Fin 15 := ![10,9,7,11,12,13]

def closureProjection234 : (Fin 15 → K) →ₗ[K] (Fin 6 → K) where
  toFun := fun y i ↦ y (closureSlots234 i)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem closureProjection234_onto : Function.Surjective (closureProjection234 (K := K)) := by
  intro y
  refine ⟨![0, 0, 0, 0, 0, 0, 0, y 2, 0, y 1, y 0, y 3, y 4, y 5, 0], ?_⟩
  funext i
  fin_cases i <;> rfl

theorem closureProjection234_ker :
    LinearMap.ker (closureProjection234 (K := K)) = coordinateKernel W234 := by
  ext y
  simp [LinearMap.mem_ker, closureProjection234, closureSlots234,
    coordinateKernel, W234, funext_iff, Fin.forall_fin_succ]

theorem closure_dimension234 :
    Module.finrank K (coordinateKernel (K := K) (W234 : Finset (Fin 15))) = 9 := by
  have hh := (closureProjection234 (K := K)).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr closureProjection234_onto, closureProjection234_ker] at hh
  simp only [finrank_top, Module.finrank_pi, Fintype.card_fin] at hh
  omega


#print axioms coordinate_annihilator
#print axioms closure_dimension012
#print axioms closure_dimension234
end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
