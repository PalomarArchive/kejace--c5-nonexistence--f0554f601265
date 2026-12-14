module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreSixBasis
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreClosureDimension

/-! Coordinate descent of arbitrary supported multiaffine homogeneous forms. -/

@[expose] public section

noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
open MvPolynomial
variable {K : Type*} [Field K]

/-- The coordinate identification defining the tangent of the symmetric locus Sigma12. -/
def sigma12Slot : Fin 15 → Fin 15 := ![0,1,2,2,4,6,6,7,8,10,10,11,12,12,14]

theorem closureSlots012_injective : Function.Injective closureSlots012 := by decide

/-- Coordinate descent preserves both homogeneity and multiaffinity. -/
theorem ma_coordinates012 {r : ℕ} {P : MvPolynomial (Fin 15) K}
    (h : MA W012 r P) :
    ∃ Q : MvPolynomial (Fin 6) K, P = rename closureSlots012 Q ∧
      Q.IsHomogeneous r ∧ ∀ i, Q.degreeOf i ≤ 1 := by
  have hs : (↑P.vars : Set (Fin 15)) ⊆ Set.range closureSlots012 := by
    intro v hv
    have hw := h.2.2 hv
    fin_cases v
    all_goals first
      | exact ⟨0, rfl⟩
      | exact ⟨1, rfl⟩
      | exact ⟨2, rfl⟩
      | exact ⟨3, rfl⟩
      | exact ⟨4, rfl⟩
      | exact ⟨5, rfl⟩
      | simp [W012] at hw
  obtain ⟨Q, hQ⟩ := exists_rename_eq_of_vars_subset_range P closureSlots012
    closureSlots012_injective hs
  refine ⟨Q, hQ.symm, ?_, ?_⟩
  · apply (IsHomogeneous.rename_isHomogeneous_iff closureSlots012_injective).mp
    rw [hQ]
    exact h.1
  · intro i
    rw [← degreeOf_rename_of_injective closureSlots012_injective i, hQ]
    exact h.2.1 _

#print axioms closureSlots012_injective
#print axioms ma_coordinates012

theorem closureSlots234_injective : Function.Injective closureSlots234 := by decide

/-- Coordinate descent preserves both homogeneity and multiaffinity. -/
theorem ma_coordinates234 {r : ℕ} {P : MvPolynomial (Fin 15) K}
    (h : MA W234 r P) :
    ∃ Q : MvPolynomial (Fin 6) K, P = rename closureSlots234 Q ∧
      Q.IsHomogeneous r ∧ ∀ i, Q.degreeOf i ≤ 1 := by
  have hs : (↑P.vars : Set (Fin 15)) ⊆ Set.range closureSlots234 := by
    intro v hv
    have hw := h.2.2 hv
    fin_cases v
    all_goals first
      | exact ⟨0, rfl⟩
      | exact ⟨1, rfl⟩
      | exact ⟨2, rfl⟩
      | exact ⟨3, rfl⟩
      | exact ⟨4, rfl⟩
      | exact ⟨5, rfl⟩
      | simp [W234] at hw
  obtain ⟨Q, hQ⟩ := exists_rename_eq_of_vars_subset_range P closureSlots234
    closureSlots234_injective hs
  refine ⟨Q, hQ.symm, ?_, ?_⟩
  · apply (IsHomogeneous.rename_isHomogeneous_iff closureSlots234_injective).mp
    rw [hQ]
    exact h.1
  · intro i
    rw [← degreeOf_rename_of_injective closureSlots234_injective i, hQ]
    exact h.2.1 _

#print axioms closureSlots234_injective
#print axioms ma_coordinates234

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
