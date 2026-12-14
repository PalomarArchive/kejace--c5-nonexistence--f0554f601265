module

public import IntegrableSystems.BHCC.QuadricCert.ZeroCharts.AllZeroCorner
public import IntegrableSystems.BHCC.QuadricCert.ZeroCharts.BottomObstructions
public import IntegrableSystems.BHCC.QuadricCert.ZeroCharts.ChartsZ1A
public import IntegrableSystems.BHCC.QuadricCert.ZeroCharts.ChartsZ1B
public import IntegrableSystems.BHCC.QuadricCert.ZeroCharts.ChartsZ2A
public import IntegrableSystems.BHCC.QuadricCert.ZeroCharts.ChartsZ2B
public import IntegrableSystems.BHCC.QuadricCert.ZeroCharts.ChartsZ2C
public import IntegrableSystems.BHCC.QuadricCert.ZeroCharts.ChartsZ3

/-!
# Main zero-gradient quadric exclusions (`all_zero_corner_false` and `proper_zero_chart_false`)

Combines:
* `all_zero_corner_false`: 3-stage pure-kernel jet tower at `r = (0, 0, 0, 0)`;
* `proper_zero_chart_false`: 26 closed proper-zero guarded SLP chart certificates +
  14 single-monomial third-jet bottom obstructions.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.QuadricCert.ZeroCharts

open Cube MvPolynomial Function ConstantGradient IntegrableSystems.BHCC.QuadricCert

/-- **Proper-zero chart exclusion**: every consistent normalized multiaffine quadric with at least
one zero ratio, at least one ratio outside `{0, -1}`, and not lying on the two exceptional lines
`(0, -1, t, -1)` or `(-1, t, -1, 0)` fails `Irreducible ∧ FullSupport`. -/
theorem proper_zero_chart_false {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (hhasZero : ∃ i : Fin 4, r i = 0)
    (hnotLineLeft : ¬ (r 0 = 0 ∧ r 1 = -1 ∧ r 3 = -1))
    (hnotLineRight : ¬ (r 0 = -1 ∧ r 2 = -1 ∧ r 3 = 0))
    (hhasNonMinus : ∃ i : Fin 4, r i ≠ 0 ∧ r i ≠ -1)
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (hirr : Irreducible (quadPoly r h))
    (hsupp : ∀ v : Cube.Vertex 4, v ∈ (quadPoly r h).vars) :
    False := by
  by_cases h0 : r 0 = 0 <;> by_cases h1 : r 1 = 0 <;> by_cases h2 : r 2 = 0 <;> by_cases h3 : r 3 = 0
  · -- all four ratios zero: impossible by hhasNonMinus
    obtain ⟨i, hi0, _⟩ := hhasNonMinus
    fin_cases i <;> contradiction
  · -- Z = {0,1,2}
    have hZ0 : ∀ i : Fin 4, (fun | 0 => true | 1 => true | 2 => true | 3 => false) i = true → r i = 0 := by
      intro i hi; fin_cases i <;> simp_all
    have hZne : ∀ i : Fin 4, (fun | 0 => true | 1 => true | 2 => true | 3 => false) i = false → r i ≠ 0 := by
      intro i hi; fin_cases i <;> simp_all
    obtain ⟨i, hi0, him1⟩ := hhasNonMinus
    fin_cases i
    · exact absurd h0 hi0
    · exact absurd h1 hi0
    · exact absurd h2 hi0
    · have hp : r 3 + 1 ≠ 0 := fun h' ↦ him1 (eq_neg_of_add_eq_zero_left h')
      obtain ⟨a, κ, ha, hh⟩ := chart_hKnown_z012_a3 hZ0 hZne hp hc
      exact bottom_false_012 hZ0 hZne hp hc hirr hsupp a κ ha hh
  · -- Z = {0,1,3}
    have hZ0 : ∀ i : Fin 4, (fun | 0 => true | 1 => true | 2 => false | 3 => true) i = true → r i = 0 := by
      intro i hi; fin_cases i <;> simp_all
    have hZne : ∀ i : Fin 4, (fun | 0 => true | 1 => true | 2 => false | 3 => true) i = false → r i ≠ 0 := by
      intro i hi; fin_cases i <;> simp_all
    obtain ⟨i, hi0, him1⟩ := hhasNonMinus
    fin_cases i
    · exact absurd h0 hi0
    · exact absurd h1 hi0
    · have hp : r 2 + 1 ≠ 0 := fun h' ↦ him1 (eq_neg_of_add_eq_zero_left h')
      obtain ⟨a, κ, ha, hh⟩ := chart_hKnown_z013_a2 hZ0 hZne hp hc
      exact bottom_false_013 hZ0 hZne hp hc hirr hsupp a κ ha hh
    · exact absurd h3 hi0
  · -- Z = {0,1}
    have hZ0 : ∀ i : Fin 4, (fun | 0 => true | 1 => true | 2 => false | 3 => false) i = true → r i = 0 := by
      intro i hi; fin_cases i <;> simp_all
    have hZne : ∀ i : Fin 4, (fun | 0 => true | 1 => true | 2 => false | 3 => false) i = false → r i ≠ 0 := by
      intro i hi; fin_cases i <;> simp_all
    obtain ⟨i, hi0, him1⟩ := hhasNonMinus
    fin_cases i
    · exact absurd h0 hi0
    · exact absurd h1 hi0
    · have hp : r 2 + 1 ≠ 0 := fun h' ↦ him1 (eq_neg_of_add_eq_zero_left h')
      obtain ⟨a, κ, ha, hh⟩ := chart_hKnown_z01_a2 hZ0 hZne hp hc
      exact bottom_false_01 hZ0 hZne hc hirr hsupp a κ ha hh
    · have hp : r 3 + 1 ≠ 0 := fun h' ↦ him1 (eq_neg_of_add_eq_zero_left h')
      obtain ⟨a, κ, ha, hh⟩ := chart_hKnown_z01_a3 hZ0 hZne hp hc
      exact bottom_false_01 hZ0 hZne hc hirr hsupp a κ ha hh
  · -- Z = {0,2,3}
    have hZ0 : ∀ i : Fin 4, (fun | 0 => true | 1 => false | 2 => true | 3 => true) i = true → r i = 0 := by
      intro i hi; fin_cases i <;> simp_all
    have hZne : ∀ i : Fin 4, (fun | 0 => true | 1 => false | 2 => true | 3 => true) i = false → r i ≠ 0 := by
      intro i hi; fin_cases i <;> simp_all
    obtain ⟨i, hi0, him1⟩ := hhasNonMinus
    fin_cases i
    · exact absurd h0 hi0
    · have hp : r 1 + 1 ≠ 0 := fun h' ↦ him1 (eq_neg_of_add_eq_zero_left h')
      obtain ⟨a, κ, ha, hh⟩ := chart_hKnown_z023_a1 hZ0 hZne hp hc
      exact bottom_false_023 hZ0 hZne hp hc hirr hsupp a κ ha hh
    · exact absurd h2 hi0
    · exact absurd h3 hi0
  · -- Z = {0,2}
    have hZ0 : ∀ i : Fin 4, (fun | 0 => true | 1 => false | 2 => true | 3 => false) i = true → r i = 0 := by
      intro i hi; fin_cases i <;> simp_all
    have hZne : ∀ i : Fin 4, (fun | 0 => true | 1 => false | 2 => true | 3 => false) i = false → r i ≠ 0 := by
      intro i hi; fin_cases i <;> simp_all
    obtain ⟨i, hi0, him1⟩ := hhasNonMinus
    fin_cases i
    · exact absurd h0 hi0
    · have hp : r 1 + 1 ≠ 0 := fun h' ↦ him1 (eq_neg_of_add_eq_zero_left h')
      obtain ⟨a, κ, ha, hh⟩ := chart_hKnown_z02_a1 hZ0 hZne hp hc
      exact bottom_false_02 hZ0 hZne hc hirr hsupp a κ ha hh
    · exact absurd h2 hi0
    · have hp : r 3 + 1 ≠ 0 := fun h' ↦ him1 (eq_neg_of_add_eq_zero_left h')
      obtain ⟨a, κ, ha, hh⟩ := chart_hKnown_z02_a3 hZ0 hZne hp hc
      exact bottom_false_02 hZ0 hZne hc hirr hsupp a κ ha hh
  · -- Z = {0,3}
    have hZ0 : ∀ i : Fin 4, (fun | 0 => true | 1 => false | 2 => false | 3 => true) i = true → r i = 0 := by
      intro i hi; fin_cases i <;> simp_all
    have hZne : ∀ i : Fin 4, (fun | 0 => true | 1 => false | 2 => false | 3 => true) i = false → r i ≠ 0 := by
      intro i hi; fin_cases i <;> simp_all
    obtain ⟨i, hi0, him1⟩ := hhasNonMinus
    fin_cases i
    · exact absurd h0 hi0
    · have hp : r 1 + 1 ≠ 0 := fun h' ↦ him1 (eq_neg_of_add_eq_zero_left h')
      obtain ⟨a, κ, ha, hh⟩ := chart_hKnown_z03_a1 hZ0 hZne hp hc
      exact bottom_false_03 hZ0 hZne hc hirr hsupp a κ ha hh
    · have hp : r 2 + 1 ≠ 0 := fun h' ↦ him1 (eq_neg_of_add_eq_zero_left h')
      obtain ⟨a, κ, ha, hh⟩ := chart_hKnown_z03_a2 hZ0 hZne hp hc
      exact bottom_false_03 hZ0 hZne hc hirr hsupp a κ ha hh
    · exact absurd h3 hi0
  · -- Z = {0}
    have hZ0 : ∀ i : Fin 4, (fun | 0 => true | 1 => false | 2 => false | 3 => false) i = true → r i = 0 := by
      intro i hi; fin_cases i <;> simp_all
    have hZne : ∀ i : Fin 4, (fun | 0 => true | 1 => false | 2 => false | 3 => false) i = false → r i ≠ 0 := by
      intro i hi; fin_cases i <;> simp_all
    by_cases hm1 : r 1 = -1
    · have hm3 : r 3 ≠ -1 := fun h3m ↦ hnotLineLeft ⟨h0, hm1, h3m⟩
      have hp3 : r 3 + 1 ≠ 0 := fun hp ↦ hm3 (eq_neg_of_add_eq_zero_left hp)
      obtain ⟨a, κ, ha, hh⟩ := chart_hKnown_z0_a3 hZ0 hZne hp3 hc
      exact bottom_false_0 hZ0 hZne hc hirr hsupp a κ ha hh
    · have hp1 : r 1 + 1 ≠ 0 := fun hp ↦ hm1 (eq_neg_of_add_eq_zero_left hp)
      obtain ⟨a, κ, ha, hh⟩ := chart_hKnown_z0_a1 hZ0 hZne hp1 hc
      exact bottom_false_0 hZ0 hZne hc hirr hsupp a κ ha hh
  · -- Z = {1,2,3}
    have hZ0 : ∀ i : Fin 4, (fun | 0 => false | 1 => true | 2 => true | 3 => true) i = true → r i = 0 := by
      intro i hi; fin_cases i <;> simp_all
    have hZne : ∀ i : Fin 4, (fun | 0 => false | 1 => true | 2 => true | 3 => true) i = false → r i ≠ 0 := by
      intro i hi; fin_cases i <;> simp_all
    obtain ⟨i, hi0, him1⟩ := hhasNonMinus
    fin_cases i
    · have hp : r 0 + 1 ≠ 0 := fun h' ↦ him1 (eq_neg_of_add_eq_zero_left h')
      obtain ⟨a, κ, ha, hh⟩ := chart_hKnown_z123_a0 hZ0 hZne hp hc
      exact bottom_false_123 hZ0 hZne hp hc hirr hsupp a κ ha hh
    · exact absurd h1 hi0
    · exact absurd h2 hi0
    · exact absurd h3 hi0
  · -- Z = {1,2}
    have hZ0 : ∀ i : Fin 4, (fun | 0 => false | 1 => true | 2 => true | 3 => false) i = true → r i = 0 := by
      intro i hi; fin_cases i <;> simp_all
    have hZne : ∀ i : Fin 4, (fun | 0 => false | 1 => true | 2 => true | 3 => false) i = false → r i ≠ 0 := by
      intro i hi; fin_cases i <;> simp_all
    obtain ⟨i, hi0, him1⟩ := hhasNonMinus
    fin_cases i
    · have hp : r 0 + 1 ≠ 0 := fun h' ↦ him1 (eq_neg_of_add_eq_zero_left h')
      obtain ⟨a, κ, ha, hh⟩ := chart_hKnown_z12_a0 hZ0 hZne hp hc
      exact bottom_false_12 hZ0 hZne hc hirr hsupp a κ ha hh
    · exact absurd h1 hi0
    · exact absurd h2 hi0
    · have hp : r 3 + 1 ≠ 0 := fun h' ↦ him1 (eq_neg_of_add_eq_zero_left h')
      obtain ⟨a, κ, ha, hh⟩ := chart_hKnown_z12_a3 hZ0 hZne hp hc
      exact bottom_false_12 hZ0 hZne hc hirr hsupp a κ ha hh
  · -- Z = {1,3}
    have hZ0 : ∀ i : Fin 4, (fun | 0 => false | 1 => true | 2 => false | 3 => true) i = true → r i = 0 := by
      intro i hi; fin_cases i <;> simp_all
    have hZne : ∀ i : Fin 4, (fun | 0 => false | 1 => true | 2 => false | 3 => true) i = false → r i ≠ 0 := by
      intro i hi; fin_cases i <;> simp_all
    obtain ⟨i, hi0, him1⟩ := hhasNonMinus
    fin_cases i
    · have hp : r 0 + 1 ≠ 0 := fun h' ↦ him1 (eq_neg_of_add_eq_zero_left h')
      obtain ⟨a, κ, ha, hh⟩ := chart_hKnown_z13_a0 hZ0 hZne hp hc
      exact bottom_false_13 hZ0 hZne hc hirr hsupp a κ ha hh
    · exact absurd h1 hi0
    · have hp : r 2 + 1 ≠ 0 := fun h' ↦ him1 (eq_neg_of_add_eq_zero_left h')
      obtain ⟨a, κ, ha, hh⟩ := chart_hKnown_z13_a2 hZ0 hZne hp hc
      exact bottom_false_13 hZ0 hZne hc hirr hsupp a κ ha hh
    · exact absurd h3 hi0
  · -- Z = {1}
    have hZ0 : ∀ i : Fin 4, (fun | 0 => false | 1 => true | 2 => false | 3 => false) i = true → r i = 0 := by
      intro i hi; fin_cases i <;> simp_all
    have hZne : ∀ i : Fin 4, (fun | 0 => false | 1 => true | 2 => false | 3 => false) i = false → r i ≠ 0 := by
      intro i hi; fin_cases i <;> simp_all
    obtain ⟨i, hi0, him1⟩ := hhasNonMinus
    fin_cases i
    · have hp : r 0 + 1 ≠ 0 := fun h' ↦ him1 (eq_neg_of_add_eq_zero_left h')
      obtain ⟨a, κ, ha, hh⟩ := chart_hKnown_z1_a0 hZ0 hZne hp hc
      exact bottom_false_1 hZ0 hZne hc hirr hsupp a κ ha hh
    · exact absurd h1 hi0
    · have hp : r 2 + 1 ≠ 0 := fun h' ↦ him1 (eq_neg_of_add_eq_zero_left h')
      obtain ⟨a, κ, ha, hh⟩ := chart_hKnown_z1_a2 hZ0 hZne hp hc
      exact bottom_false_1 hZ0 hZne hc hirr hsupp a κ ha hh
    · have hp : r 3 + 1 ≠ 0 := fun h' ↦ him1 (eq_neg_of_add_eq_zero_left h')
      obtain ⟨a, κ, ha, hh⟩ := chart_hKnown_z1_a3 hZ0 hZne hp hc
      exact bottom_false_1 hZ0 hZne hc hirr hsupp a κ ha hh
  · -- Z = {2,3}
    have hZ0 : ∀ i : Fin 4, (fun | 0 => false | 1 => false | 2 => true | 3 => true) i = true → r i = 0 := by
      intro i hi; fin_cases i <;> simp_all
    have hZne : ∀ i : Fin 4, (fun | 0 => false | 1 => false | 2 => true | 3 => true) i = false → r i ≠ 0 := by
      intro i hi; fin_cases i <;> simp_all
    obtain ⟨i, hi0, him1⟩ := hhasNonMinus
    fin_cases i
    · have hp : r 0 + 1 ≠ 0 := fun h' ↦ him1 (eq_neg_of_add_eq_zero_left h')
      obtain ⟨a, κ, ha, hh⟩ := chart_hKnown_z23_a0 hZ0 hZne hp hc
      exact bottom_false_23 hZ0 hZne hc hirr hsupp a κ ha hh
    · have hp : r 1 + 1 ≠ 0 := fun h' ↦ him1 (eq_neg_of_add_eq_zero_left h')
      obtain ⟨a, κ, ha, hh⟩ := chart_hKnown_z23_a1 hZ0 hZne hp hc
      exact bottom_false_23 hZ0 hZne hc hirr hsupp a κ ha hh
    · exact absurd h2 hi0
    · exact absurd h3 hi0
  · -- Z = {2}
    have hZ0 : ∀ i : Fin 4, (fun | 0 => false | 1 => false | 2 => true | 3 => false) i = true → r i = 0 := by
      intro i hi; fin_cases i <;> simp_all
    have hZne : ∀ i : Fin 4, (fun | 0 => false | 1 => false | 2 => true | 3 => false) i = false → r i ≠ 0 := by
      intro i hi; fin_cases i <;> simp_all
    obtain ⟨i, hi0, him1⟩ := hhasNonMinus
    fin_cases i
    · have hp : r 0 + 1 ≠ 0 := fun h' ↦ him1 (eq_neg_of_add_eq_zero_left h')
      obtain ⟨a, κ, ha, hh⟩ := chart_hKnown_z2_a0 hZ0 hZne hp hc
      exact bottom_false_2 hZ0 hZne hc hirr hsupp a κ ha hh
    · have hp : r 1 + 1 ≠ 0 := fun h' ↦ him1 (eq_neg_of_add_eq_zero_left h')
      obtain ⟨a, κ, ha, hh⟩ := chart_hKnown_z2_a1 hZ0 hZne hp hc
      exact bottom_false_2 hZ0 hZne hc hirr hsupp a κ ha hh
    · exact absurd h2 hi0
    · have hp : r 3 + 1 ≠ 0 := fun h' ↦ him1 (eq_neg_of_add_eq_zero_left h')
      obtain ⟨a, κ, ha, hh⟩ := chart_hKnown_z2_a3 hZ0 hZne hp hc
      exact bottom_false_2 hZ0 hZne hc hirr hsupp a κ ha hh
  · -- Z = {3}
    have hZ0 : ∀ i : Fin 4, (fun | 0 => false | 1 => false | 2 => false | 3 => true) i = true → r i = 0 := by
      intro i hi; fin_cases i <;> simp_all
    have hZne : ∀ i : Fin 4, (fun | 0 => false | 1 => false | 2 => false | 3 => true) i = false → r i ≠ 0 := by
      intro i hi; fin_cases i <;> simp_all
    by_cases hm0 : r 0 = -1
    · have hm2 : r 2 ≠ -1 := fun h2m ↦ hnotLineRight ⟨hm0, h2m, h3⟩
      have hp2 : r 2 + 1 ≠ 0 := fun hp ↦ hm2 (eq_neg_of_add_eq_zero_left hp)
      obtain ⟨a, κ, ha, hh⟩ := chart_hKnown_z3_a2 hZ0 hZne hp2 hc
      exact bottom_false_3 hZ0 hZne hc hirr hsupp a κ ha hh
    · have hp0 : r 0 + 1 ≠ 0 := fun hp ↦ hm0 (eq_neg_of_add_eq_zero_left hp)
      obtain ⟨a, κ, ha, hh⟩ := chart_hKnown_z3_a0 hZ0 hZne hp0 hc
      exact bottom_false_3 hZ0 hZne hc hirr hsupp a κ ha hh
  · -- no ratio zero: impossible by hhasZero
    obtain ⟨i, hi0⟩ := hhasZero
    fin_cases i <;> contradiction

end IntegrableSystems.BHCC.QuadricCert.ZeroCharts
