module

public import IntegrableSystems.Classification.OppositeVertex4
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# The pair-plus-linear support family

A second explicit support family in the 4-cube multiaffine ansatz: one opposite
pair together with all sixteen linear terms,

`Q(u) = c₀ · u₀ · u₁₅ + ∑_m d_m · u_m`.

The bounded classification here concerns the local solvability hypothesis of
the completion API (`EverySiteSolvable`): at the top vertex the pivot
coefficient is `c₀ · u₀ + d₁₅`, which depends on the corner value. Over a field
with `c₀ ≠ 0`, the corner value `u₀ = -d₁₅/c₀` with all other inputs zero
(`pivotData`) kills the pivot coefficient; the residual is then the constant
`d₀ · (-d₁₅/c₀)` in the missing value (`residual_pivot`), so unique completion
fails at the top vertex. Hence no member of this family with `c₀ ≠ 0` is
every-site-solvable, for every `d` (`not_every_site_solvable`). The hypothesis
`d₁₅ ≠ 0` is needed only for `pivotData_zero_ne`: the corner value is then
nonzero, so the failing datum is not degenerate.

Scope: this file proves a necessary condition at the pivot site only; nothing
here is a claim about BHCC. The other vertices are handled in
`IntegrableSystems.Classification.LinearAugmentedClassification`
(`every_site_solvable_iff`): the family is `EverySiteSolvable` exactly when
`c₀ = 0` and every `d_v ≠ 0`. Consistency on the forward chart is classified by
`LinearAugmentedConsistency.consistent_iff_full` in
`IntegrableSystems.Classification.LinearAugmentedLinear`: over a field with some
`b ∉ {0, 1}`, the family is consistent iff either `c₀ ≠ 0` and `d m = 0` for
`m ≠ 0`, or `c₀ = 0`, `d 15 ≠ 0` and `d` is rank one. Both classes are
degenerate; that is a bounded exclusion for this explicit family on this chart,
and the `𝔽₂` example there shows the field hypothesis is needed.
-/

@[expose] public section

namespace IntegrableSystems.LinearAugmentedPair

open Cube
open scoped BigOperators

variable {K : Type*} [Field K]

/-- The pair-plus-linear residual on a 4-cube. -/
def residual (c₀ : K) (d : Vertex 4 → K) (f : Vertex 4 → K) : K :=
  c₀ * f (OppositeVertex4.vertex (n := 4) 0) * f (OppositeVertex4.vertex (n := 4) 15) +
    ∑ m : Vertex 4, d m * f m

/-- The pivot datum: the corner input is `-d₁₅ / c₀` and every other input is
zero. When `c₀ ≠ 0` this corner value kills the pivot coefficient
`c₀ · u₀ + d₁₅` (see `residual_pivot`, which assumes `c₀ ≠ 0`); for `c₀ = 0`
the corner value is `0` (as `x / 0 = 0`) and the pivot coefficient is `d₁₅`. -/
def pivotData (c₀ : K) (d : Vertex 4 → K) :
    SingleSite.InputSite (OppositeVertex4.vertex (n := 4) 15) → K :=
  fun w ↦ if w.val = OppositeVertex4.vertex (n := 4) 0 then
    -d (OppositeVertex4.vertex (n := 4) 15) / c₀ else 0

theorem pivotData_zero (c₀ : K) (d : Vertex 4 → K) :
    pivotData c₀ d ⟨OppositeVertex4.vertex (n := 4) 0, by decide⟩ =
      -d (OppositeVertex4.vertex (n := 4) 15) / c₀ := by
  simp [pivotData]

theorem pivotData_ne_zero (c₀ : K) (d : Vertex 4 → K)
    (w : SingleSite.InputSite (OppositeVertex4.vertex (n := 4) 15))
    (hw : w.val ≠ OppositeVertex4.vertex (n := 4) 0) : pivotData c₀ d w = 0 := by
  simp [pivotData, hw]

/-- The linear part splits at the missing top site. -/
theorem sum_linear (d : Vertex 4 → K)
    (a : SingleSite.InputSite (OppositeVertex4.vertex (n := 4) 15) → K) (y : K)
    (h0 : ∀ w : SingleSite.InputSite (OppositeVertex4.vertex (n := 4) 15),
      w.val ≠ OppositeVertex4.vertex (n := 4) 0 → a w = 0) :
    ∑ m : Vertex 4, d m * SingleSite.fill a y m
      = d (OppositeVertex4.vertex (n := 4) 15) * y +
        d (OppositeVertex4.vertex (n := 4) 0) *
          a ⟨OppositeVertex4.vertex (n := 4) 0, by decide⟩ := by
  classical
  have hterm : ∀ m : Vertex 4, d m * SingleSite.fill a y m
      = (if m = OppositeVertex4.vertex (n := 4) 15 then d m * y else 0) +
        (if m = OppositeVertex4.vertex (n := 4) 0 then
          d m * a ⟨OppositeVertex4.vertex (n := 4) 0, by decide⟩ else 0) := by
    intro m
    by_cases hm15 : m = OppositeVertex4.vertex (n := 4) 15
    · subst hm15
      rw [SingleSite.fill_at]
      have hne : OppositeVertex4.vertex (n := 4) 15 ≠ OppositeVertex4.vertex (n := 4) 0 := by
        decide
      simp [hne]
    · by_cases hm0 : m = OppositeVertex4.vertex (n := 4) 0
      · subst hm0
        rw [SingleSite.fill_other a y ⟨OppositeVertex4.vertex (n := 4) 0, by decide⟩]
        have hne : OppositeVertex4.vertex (n := 4) 0 ≠ OppositeVertex4.vertex (n := 4) 15 := by
          decide
        simp [hne]
      · rw [SingleSite.fill_other a y ⟨m, hm15⟩]
        rw [h0 ⟨m, hm15⟩ hm0]
        simp [hm15, hm0]
  rw [Finset.sum_congr rfl fun m _ ↦ hterm m, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq' Finset.univ (OppositeVertex4.vertex (n := 4) 15)
    (fun m ↦ d m * y)]
  rw [if_pos (Finset.mem_univ _)]
  rw [Finset.sum_ite_eq' Finset.univ (OppositeVertex4.vertex (n := 4) 0)
    (fun m ↦ d m * a ⟨OppositeVertex4.vertex (n := 4) 0, by decide⟩)]
  rw [if_pos (Finset.mem_univ _)]

/-- The residual at the pivot datum is independent of the missing value. -/
theorem residual_pivot (c₀ : K) (d : Vertex 4 → K) (hc₀ : c₀ ≠ 0) (y : K) :
    residual c₀ d (SingleSite.fill (pivotData c₀ d) y)
      = d (OppositeVertex4.vertex (n := 4) 0) *
        (-d (OppositeVertex4.vertex (n := 4) 15) / c₀) := by
  unfold residual
  rw [sum_linear d (pivotData c₀ d) y (fun w hw ↦ pivotData_ne_zero c₀ d w hw)]
  rw [SingleSite.fill_at (v := OppositeVertex4.vertex (n := 4) 15) (pivotData c₀ d) y]
  rw [show SingleSite.fill (pivotData c₀ d) y (OppositeVertex4.vertex (n := 4) 0)
      = -d (OppositeVertex4.vertex (n := 4) 15) / c₀ from by
    rw [SingleSite.fill_other (pivotData c₀ d) y
      ⟨OppositeVertex4.vertex (n := 4) 0, by decide⟩, pivotData_zero]]
  rw [pivotData_zero]
  field_simp
  ring

/-- The pivot datum has no unique completion: the residual is constant in the
missing value. -/
theorem pivot_not_unique_completion (c₀ : K) (d : Vertex 4 → K) (hc₀ : c₀ ≠ 0) :
    ¬ ∃! y : K, residual c₀ d (SingleSite.fill (pivotData c₀ d) y) = 0 := by
  rintro ⟨y, hy, hyu⟩
  have hconst := residual_pivot c₀ d hc₀ y
  have hy' : residual c₀ d (SingleSite.fill (pivotData c₀ d) (y + 1)) = 0 := by
    rw [residual_pivot c₀ d hc₀ (y + 1), ← hconst]
    exact hy
  have heq : y + 1 = y := hyu (y + 1) hy'
  have hone : (1 : K) = 0 := by linear_combination heq
  exact one_ne_zero hone

/-- **The pair term breaks unrestricted every-site solvability.** The pair term
`c₀ u₀ u₁₅` with `c₀ ≠ 0` breaks every-site solvability at the top vertex, for
every `d`. -/
theorem not_every_site_solvable (c₀ : K) (d : Vertex 4 → K) (hc₀ : c₀ ≠ 0) :
    ¬ ∀ a : SingleSite.InputSite (OppositeVertex4.vertex (n := 4) 15) → K,
      ∃! y, residual c₀ d (SingleSite.fill a y) = 0 := by
  intro h
  exact pivot_not_unique_completion c₀ d hc₀ (h (pivotData c₀ d))

/-- The pivot datum's corner value is nonzero when `d₁₅ ≠ 0`, so the failure is
not an artifact of a degenerate datum. -/
theorem pivotData_zero_ne (c₀ : K) (d : Vertex 4 → K) (hc₀ : c₀ ≠ 0)
    (h15 : d (OppositeVertex4.vertex (n := 4) 15) ≠ 0) :
    pivotData c₀ d ⟨OppositeVertex4.vertex (n := 4) 0, by decide⟩ ≠ 0 := by
  rw [pivotData_zero]
  intro h
  apply h15
  have h' := h
  rw [div_eq_zero_iff] at h'
  rcases h' with h' | h'
  · simpa using h'
  · exact absurd h' hc₀

/-- **Chart-refined failure.** With `c₀ ≠ 0` and a nonzero pivot linear
coefficient, the failure occurs at a datum whose corner value is nonzero. -/
theorem forward_chart_failure (c₀ : K) (d : Vertex 4 → K) (hc₀ : c₀ ≠ 0)
    (h15 : d (OppositeVertex4.vertex (n := 4) 15) ≠ 0) :
    pivotData c₀ d ⟨OppositeVertex4.vertex (n := 4) 0, by decide⟩ ≠ 0 ∧
      ¬ ∃! y : K, residual c₀ d (SingleSite.fill (pivotData c₀ d) y) = 0 :=
  ⟨pivotData_zero_ne c₀ d hc₀ h15, pivot_not_unique_completion c₀ d hc₀⟩

end IntegrableSystems.LinearAugmentedPair
