module

public import IntegrableSystems.Classification.LinearAugmentedPair
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Local solvability of the pair-plus-linear family: the complete classification

The pair-plus-linear 4-cube family is `Q(u) = c₀ · u₀ · u₁₅ + ∑_m d_m · u_m`.
Its local (every-site) solvability is classified exactly:

* at the two opposite-pair vertices `0` and `15` the pivot coefficient is
  `c₀ · u_{v̄} + d_v`, which varies with the opposite value; any `c₀ ≠ 0`
  admits a datum where it vanishes, and when `c₀ = 0` nonvanishing `d_v ≠ 0`
  is required. Solvability at these sites is equivalent to
  `c₀ = 0 ∧ d_v ≠ 0`;
* at every other vertex the coefficient is the constant `d_v`, so solvability
  is equivalent to `d_v ≠ 0`.

Consequently the whole family is every-site solvable exactly when `c₀ = 0`
and every `d_v ≠ 0` — i.e. precisely the linear control case: the pair term
is never compatible with unrestricted local solvability.

Scope: exact classification of the `EverySiteSolvable` predicate for this
support family over fields, with explicit data. Consistency of the family on
the forward chart is a separate question, classified by
`LinearAugmentedConsistency.consistent_iff_full` in
`IntegrableSystems.Classification.LinearAugmentedLinear` (not imported here):
over a field with some `b ∉ {0, 1}`, the family is consistent iff either
`c₀ ≠ 0` and `d m = 0` for `m ≠ 0`, or `c₀ = 0`, `d 15 ≠ 0` and `d` is rank
one. Both classes are degenerate; this is a bounded exclusion for this explicit
family on this chart, not a BHCC statement, and the `𝔽₂` example there shows
the field hypothesis is needed.
-/

@[expose] public section

namespace IntegrableSystems.LinearAugmentedPair

open Cube
open scoped BigOperators

variable {K : Type*} [Field K]

/-- Splitting the linear part at a filled site. -/
theorem sum_linear_fill (d : Vertex 4 → K) (w : Vertex 4)
    (a : SingleSite.InputSite w → K) (y : K) :
    ∑ m : Vertex 4, d m * SingleSite.fill a y m
      = d w * y + ∑ x : SingleSite.InputSite w, d x.val * a x := by
  classical
  rw [← Finset.sum_erase_add (Finset.univ : Finset (Vertex 4))
    (fun m ↦ d m * SingleSite.fill a y m) (Finset.mem_univ w)]
  rw [SingleSite.fill_at (v := w) (a := a) (y := y)]
  rw [Finset.sum_subtype (s := (Finset.univ : Finset (Vertex 4)).erase w)
    (p := fun m : Vertex 4 ↦ m ≠ w)
    (by intro x; simp [Finset.mem_erase])
    (f := fun m : Vertex 4 ↦ d m * SingleSite.fill a y m)]
  rw [add_comm]
  congr 1
  exact Finset.sum_congr rfl fun x _ ↦ by rw [SingleSite.fill_other]

/-- The residual at a filled field away from the pair vertices. -/
theorem residual_fill_other (c₀ : K) (d : Vertex 4 → K) {v : Vertex 4}
    (hv0 : v ≠ OppositeVertex4.vertex (n := 4) 0)
    (hv15 : v ≠ OppositeVertex4.vertex (n := 4) 15)
    (a : SingleSite.InputSite v → K) (y : K) :
    residual c₀ d (SingleSite.fill a y)
      = (c₀ * a ⟨OppositeVertex4.vertex (n := 4) 0, Ne.symm hv0⟩ *
            a ⟨OppositeVertex4.vertex (n := 4) 15, Ne.symm hv15⟩
          + ∑ x : SingleSite.InputSite v, d x.val * a x) + d v * y := by
  unfold residual
  rw [sum_linear_fill d v a y]
  rw [show SingleSite.fill a y (OppositeVertex4.vertex (n := 4) 0)
      = a ⟨OppositeVertex4.vertex (n := 4) 0, Ne.symm hv0⟩ from
    by rw [SingleSite.fill_other (a := a) (y := y)
      ⟨OppositeVertex4.vertex (n := 4) 0, Ne.symm hv0⟩]]
  rw [show SingleSite.fill a y (OppositeVertex4.vertex (n := 4) 15)
      = a ⟨OppositeVertex4.vertex (n := 4) 15, Ne.symm hv15⟩ from
    by rw [SingleSite.fill_other (a := a) (y := y)
      ⟨OppositeVertex4.vertex (n := 4) 15, Ne.symm hv15⟩]]
  ring

/-- The residual at a filled top vertex. -/
theorem residual_pair_fill (c₀ : K) (d : Vertex 4 → K)
    (a : SingleSite.InputSite (OppositeVertex4.vertex (n := 4) 15) → K) (y : K) :
    residual c₀ d (SingleSite.fill a y)
      = (c₀ * a ⟨OppositeVertex4.vertex (n := 4) 0, by decide⟩
          + d (OppositeVertex4.vertex (n := 4) 15)) * y
        + ∑ x : SingleSite.InputSite (OppositeVertex4.vertex (n := 4) 15),
            d x.val * a x := by
  unfold residual
  rw [sum_linear_fill d (OppositeVertex4.vertex (n := 4) 15) a y]
  rw [SingleSite.fill_at (v := OppositeVertex4.vertex (n := 4) 15) a y]
  rw [show SingleSite.fill a y (OppositeVertex4.vertex (n := 4) 0)
      = a ⟨OppositeVertex4.vertex (n := 4) 0, by decide⟩ from
    by rw [SingleSite.fill_other (a := a) (y := y)
      ⟨OppositeVertex4.vertex (n := 4) 0, by decide⟩]]
  ring

/-- The residual at a filled corner vertex. -/
theorem residual_pair_fill_zero (c₀ : K) (d : Vertex 4 → K)
    (a : SingleSite.InputSite (OppositeVertex4.vertex (n := 4) 0) → K) (y : K) :
    residual c₀ d (SingleSite.fill a y)
      = (c₀ * a ⟨OppositeVertex4.vertex (n := 4) 15, by decide⟩
          + d (OppositeVertex4.vertex (n := 4) 0)) * y
        + ∑ x : SingleSite.InputSite (OppositeVertex4.vertex (n := 4) 0),
            d x.val * a x := by
  unfold residual
  rw [sum_linear_fill d (OppositeVertex4.vertex (n := 4) 0) a y]
  rw [SingleSite.fill_at (v := OppositeVertex4.vertex (n := 4) 0) a y]
  rw [show SingleSite.fill a y (OppositeVertex4.vertex (n := 4) 15)
      = a ⟨OppositeVertex4.vertex (n := 4) 15, by decide⟩ from
    by rw [SingleSite.fill_other (a := a) (y := y)
      ⟨OppositeVertex4.vertex (n := 4) 15, by decide⟩]]
  ring

/-- Solvability at a non-pair vertex is equivalent to `d v ≠ 0`. -/
theorem solvable_other_iff (c₀ : K) (d : Vertex 4 → K) {v : Vertex 4}
    (hv0 : v ≠ OppositeVertex4.vertex (n := 4) 0)
    (hv15 : v ≠ OppositeVertex4.vertex (n := 4) 15) :
    (∀ a : SingleSite.InputSite v → K, ∃! y, residual c₀ d (SingleSite.fill a y) = 0)
      ↔ d v ≠ 0 := by
  constructor
  · intro h
    by_contra hd
    have hd0 : d v = 0 := hd
    obtain ⟨y, hy, hyu⟩ := h (fun _ ↦ 0)
    have hy' : residual c₀ d (SingleSite.fill (v := v) (fun _ ↦ (0 : K)) (y + 1)) = 0 := by
      rw [residual_fill_other c₀ d hv0 hv15]
      simp [hd0]
    have heq : y + 1 = y := hyu (y + 1) hy'
    have hone : (1 : K) = 0 := by linear_combination heq
    exact one_ne_zero hone
  · intro hd a
    set C : K := c₀ * a ⟨OppositeVertex4.vertex (n := 4) 0, Ne.symm hv0⟩ *
            a ⟨OppositeVertex4.vertex (n := 4) 15, Ne.symm hv15⟩
          + ∑ x : SingleSite.InputSite v, d x.val * a x with hC
    have key : ∀ y, residual c₀ d (SingleSite.fill a y) = C + d v * y := by
      intro y
      rw [residual_fill_other c₀ d hv0 hv15]
    refine ⟨-C / d v, ?_, ?_⟩
    · change residual c₀ d (SingleSite.fill a (-C / d v)) = 0
      rw [key]
      field_simp
      ring
    · intro y hy
      rw [key] at hy
      rw [eq_div_iff hd]
      linear_combination hy

/-- Solvability at the top pair vertex is equivalent to `c₀ = 0 ∧ d 15 ≠ 0`. -/
theorem solvable_top_iff (c₀ : K) (d : Vertex 4 → K) :
    (∀ a : SingleSite.InputSite (OppositeVertex4.vertex (n := 4) 15) → K,
      ∃! y, residual c₀ d (SingleSite.fill a y) = 0)
      ↔ c₀ = 0 ∧ d (OppositeVertex4.vertex (n := 4) 15) ≠ 0 := by
  constructor
  · intro h
    classical
    have hc0 : c₀ = 0 := by
      by_contra hc
      let a : SingleSite.InputSite (OppositeVertex4.vertex (n := 4) 15) → K :=
        fun w ↦ if h : w.val = OppositeVertex4.vertex (n := 4) 0 then
          (if d (OppositeVertex4.vertex (n := 4) 15) = 0 then 0
            else -d (OppositeVertex4.vertex (n := 4) 15) / c₀) else 0
      have ha0 : a ⟨OppositeVertex4.vertex (n := 4) 0, by decide⟩ =
          (if d (OppositeVertex4.vertex (n := 4) 15) = 0 then 0
            else -d (OppositeVertex4.vertex (n := 4) 15) / c₀) := by
        simp [a]
      have hzero : c₀ * a ⟨OppositeVertex4.vertex (n := 4) 0, by decide⟩
          + d (OppositeVertex4.vertex (n := 4) 15) = 0 := by
        rw [ha0]
        by_cases hd15 : d (OppositeVertex4.vertex (n := 4) 15) = 0
        · simp [hd15]
        · simp [hd15]
          field_simp
          ring
      obtain ⟨y, hy, hyu⟩ := h a
      have hy' : residual c₀ d (SingleSite.fill a (y + 1)) = 0 := by
        rw [residual_pair_fill c₀ d a (y + 1), hzero, zero_mul, zero_add]
        have hy0 := hy
        rw [residual_pair_fill c₀ d a y, hzero, zero_mul, zero_add] at hy0
        exact hy0
      have heq : y + 1 = y := hyu (y + 1) hy'
      have hone : (1 : K) = 0 := by linear_combination heq
      exact one_ne_zero hone
    refine ⟨hc0, ?_⟩
    intro hd15
    obtain ⟨y, hy, hyu⟩ := h (fun _ ↦ (0 : K))
    have hy' : residual c₀ d (SingleSite.fill (v := OppositeVertex4.vertex (n := 4) 15) (fun _ ↦ (0 : K)) (y + 1)) = 0 := by
      rw [residual_pair_fill c₀ d (fun _ ↦ (0 : K)) (y + 1), hc0, hd15]
      simp
    have heq : y + 1 = y := hyu (y + 1) hy'
    have hone : (1 : K) = 0 := by linear_combination heq
    exact one_ne_zero hone
  · rintro ⟨hc0, hd15⟩ a
    set S : K := ∑ x : SingleSite.InputSite (OppositeVertex4.vertex (n := 4) 15),
        d x.val * a x with hS
    have key : ∀ y, residual c₀ d (SingleSite.fill a y)
        = (c₀ * a ⟨OppositeVertex4.vertex (n := 4) 0, by decide⟩
            + d (OppositeVertex4.vertex (n := 4) 15)) * y + S := by
      intro y
      rw [residual_pair_fill c₀ d a y]
    refine ⟨-S / d (OppositeVertex4.vertex (n := 4) 15), ?_, ?_⟩
    · change residual c₀ d (SingleSite.fill a (-S / d (OppositeVertex4.vertex (n := 4) 15))) = 0
      rw [key, hc0]
      field_simp
      ring
    · intro y hy
      rw [key, hc0] at hy
      rw [eq_div_iff hd15]
      linear_combination hy

/-- Solvability at the corner pair vertex is equivalent to `c₀ = 0 ∧ d 0 ≠ 0`. -/
theorem solvable_zero_iff (c₀ : K) (d : Vertex 4 → K) :
    (∀ a : SingleSite.InputSite (OppositeVertex4.vertex (n := 4) 0) → K,
      ∃! y, residual c₀ d (SingleSite.fill a y) = 0)
      ↔ c₀ = 0 ∧ d (OppositeVertex4.vertex (n := 4) 0) ≠ 0 := by
  constructor
  · intro h
    classical
    have hc0 : c₀ = 0 := by
      by_contra hc
      let a : SingleSite.InputSite (OppositeVertex4.vertex (n := 4) 0) → K :=
        fun w ↦ if h : w.val = OppositeVertex4.vertex (n := 4) 15 then
          (if d (OppositeVertex4.vertex (n := 4) 0) = 0 then 0
            else -d (OppositeVertex4.vertex (n := 4) 0) / c₀) else 0
      have ha15 : a ⟨OppositeVertex4.vertex (n := 4) 15, by decide⟩ =
          (if d (OppositeVertex4.vertex (n := 4) 0) = 0 then 0
            else -d (OppositeVertex4.vertex (n := 4) 0) / c₀) := by
        simp [a]
      have hzero : c₀ * a ⟨OppositeVertex4.vertex (n := 4) 15, by decide⟩
          + d (OppositeVertex4.vertex (n := 4) 0) = 0 := by
        rw [ha15]
        by_cases hd0 : d (OppositeVertex4.vertex (n := 4) 0) = 0
        · simp [hd0]
        · simp [hd0]
          field_simp
          ring
      obtain ⟨y, hy, hyu⟩ := h a
      have hy' : residual c₀ d (SingleSite.fill a (y + 1)) = 0 := by
        rw [residual_pair_fill_zero c₀ d a (y + 1), hzero, zero_mul, zero_add]
        have hy0 := hy
        rw [residual_pair_fill_zero c₀ d a y, hzero, zero_mul, zero_add] at hy0
        exact hy0
      have heq : y + 1 = y := hyu (y + 1) hy'
      have hone : (1 : K) = 0 := by linear_combination heq
      exact one_ne_zero hone
    refine ⟨hc0, ?_⟩
    intro hd0
    obtain ⟨y, hy, hyu⟩ := h (fun _ ↦ (0 : K))
    have hy' : residual c₀ d (SingleSite.fill (v := OppositeVertex4.vertex (n := 4) 0) (fun _ ↦ (0 : K)) (y + 1)) = 0 := by
      rw [residual_pair_fill_zero c₀ d (fun _ ↦ (0 : K)) (y + 1), hc0, hd0]
      simp
    have heq : y + 1 = y := hyu (y + 1) hy'
    have hone : (1 : K) = 0 := by linear_combination heq
    exact one_ne_zero hone
  · rintro ⟨hc0, hd0⟩ a
    set S : K := ∑ x : SingleSite.InputSite (OppositeVertex4.vertex (n := 4) 0),
        d x.val * a x with hS
    have key : ∀ y, residual c₀ d (SingleSite.fill a y)
        = (c₀ * a ⟨OppositeVertex4.vertex (n := 4) 15, by decide⟩
            + d (OppositeVertex4.vertex (n := 4) 0)) * y + S := by
      intro y
      rw [residual_pair_fill_zero c₀ d a y]
    refine ⟨-S / d (OppositeVertex4.vertex (n := 4) 0), ?_, ?_⟩
    · change residual c₀ d (SingleSite.fill a (-S / d (OppositeVertex4.vertex (n := 4) 0))) = 0
      rw [key, hc0]
      field_simp
      ring
    · intro y hy
      rw [key, hc0] at hy
      rw [eq_div_iff hd0]
      linear_combination hy

/-- **The classification.** The pair-plus-linear family is every-site solvable
exactly when the pair coefficient vanishes and every linear coefficient is
nonzero — the linear control case. -/
theorem every_site_solvable_iff (c₀ : K) (d : Vertex 4 → K) :
    (∀ (v : Vertex 4) (a : SingleSite.InputSite v → K),
      ∃! y, residual c₀ d (SingleSite.fill a y) = 0)
      ↔ c₀ = 0 ∧ ∀ v : Vertex 4, d v ≠ 0 := by
  constructor
  · intro h
    have htop := solvable_top_iff c₀ d |>.mp (h (OppositeVertex4.vertex (n := 4) 15))
    refine ⟨htop.1, ?_⟩
    intro v
    by_cases hv0 : v = OppositeVertex4.vertex (n := 4) 0
    · subst hv0
      exact (solvable_zero_iff c₀ d |>.mp (h _)).2
    · by_cases hv15 : v = OppositeVertex4.vertex (n := 4) 15
      · subst hv15
        exact htop.2
      · exact solvable_other_iff c₀ d hv0 hv15 |>.mp (h v)
  · rintro ⟨hc0, hd⟩ v a
    by_cases hv0 : v = OppositeVertex4.vertex (n := 4) 0
    · subst hv0
      exact solvable_zero_iff c₀ d |>.mpr ⟨hc0, hd _⟩ a
    · by_cases hv15 : v = OppositeVertex4.vertex (n := 4) 15
      · subst hv15
        exact solvable_top_iff c₀ d |>.mpr ⟨hc0, hd _⟩ a
      · exact solvable_other_iff c₀ d hv0 hv15 |>.mpr (hd v) a

end IntegrableSystems.LinearAugmentedPair
