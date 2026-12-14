module

public import IntegrableSystems.Classification.LinearAugmentedClassification

/-!
# Consistency of the pair-plus-linear family: a bounded exclusion

The pair-plus-linear 4-cube family `Q(u) = c₀ · u₀ · u₁₅ + ∑_m d_m · u_m` is
placed on all ten faces of the 5-cube forward completion test. If the top
coefficient `d 15` is nonzero and `c₀ ≠ 0`, the family is **not consistent**:
the forward datum with every weight-`≤1` value equal to `-d₁₅/c₀` makes the
top's coefficient vanish in all five upper faces, so any completion stays a
completion when the top value alone is changed — contradicting uniqueness.

Hence, for `c₀ ≠ 0`, `d 15 = 0` is necessary for consistency
(`d15_eq_zero_of_consistent`). For `c₀ ≠ 0` the pure-pair member (`d = 0`) is
consistent: it is `consistent_shifted_pair` at `d₀ = 0` (`shiftedPair 0` is
pointwise zero). Without `c₀ ≠ 0` neither statement holds: for `c₀ = 0` a
consistent member has `d 15 ≠ 0`, so in particular `d = 0` is not consistent
(`not_consistent_linear_of_top` in `Classification/LinearAugmentedLinear`).
The remaining coefficients for `c₀ ≠ 0` are classified later in this file
(`consistent_iff`, which also assumes a field element `b` with `b ≠ 0 ∧ b ≠ 1`:
consistency iff `d m = 0` for every `m ≠ vertex 0`); the linear branch `c₀ = 0` is classified
downstream in `Classification/LinearAugmentedLinear` (`consistent_linear_iff`,
`consistent_iff_full`).

Scope: a bounded exclusion with an explicit datum. No claim about BHCC.
-/

@[expose] public section

namespace IntegrableSystems.LinearAugmentedConsistency

open Cube
open scoped BigOperators

variable {K : Type*} [Field K]

/-- The 5-cube top vertex (all five coordinates true). -/
abbrev top : Vertex 5 := OppositeVertex4.vertex (n := 5) 31

/-- The pair-plus-linear face equation on face `(i, side)`. -/
def faceEq (c₀ : K) (d : Vertex 4 → K) (f : Vertex 5 → K) (i : Fin 5) (side : Bool) : Prop :=
  LinearAugmentedPair.residual c₀ d (fun v : Vertex 4 ↦ f (Fin.insertNth i side v)) = 0

/-- A full field extending the datum and satisfying the ten faces. -/
def Completes (c₀ : K) (d : Vertex 4 → K) (a : InitialData 4 K) (f : Vertex 5 → K) : Prop :=
  OppositeVertex4.Extends a f ∧ ∀ (i : Fin 5) (side : Bool), faceEq c₀ d f i side

/-- Full consistency on the forward chart. -/
def Consistent (c₀ : K) (d : Vertex 4 → K) : Prop :=
  ∀ a : InitialData 4 K, OppositeVertex4.ForwardRegular (fun _ ↦ ()) a →
    ∃! f : Vertex 5 → K, Completes c₀ d a f

/-- The pivot datum: value `-d₁₅/c₀` on every vertex of weight `≤ 1`, and `0` elsewhere.
When `c₀ ≠ 0` it kills the top coefficient `c₀ · u₀ + d₁₅` in every upper face
(`residual_top_update`, used in `not_consistent_of_top`); at `c₀ = 0` Lean's division
makes it the zero datum and the top coefficient stays `d₁₅`. Its forward regularity
(`pivotData5_regular`) needs `c₀ ≠ 0` and `d₁₅ ≠ 0`. -/
def pivotData5 (c₀ : K) (d : Vertex 4 → K) : InitialData 4 K :=
  fun v ↦ if weight v.val ≤ 1 then -d (OppositeVertex4.vertex (n := 4) 15) / c₀ else 0

theorem pivotData5_regular (c₀ : K) (d : Vertex 4 → K) (hc₀ : c₀ ≠ 0)
    (hd : d (OppositeVertex4.vertex (n := 4) 15) ≠ 0) :
    OppositeVertex4.ForwardRegular (fun _ ↦ ()) (pivotData5 c₀ d) := by
  intro v hv
  simp only [pivotData5, hv, if_true]
  exact div_ne_zero (neg_ne_zero.mpr hd) hc₀

/-- The top vertex is not on a lower face. -/
theorem top_not_lower (i : Fin 5) (v : Vertex 4) :
    Fin.insertNth i false v ≠ top := by
  have h : ∀ (i : Fin 5) (v : Vertex 4), Fin.insertNth i false v ≠ top := by decide
  exact h i v

/-- The top vertex is the insertion of the local top, and only of it. -/
theorem insertNth_true_eq_top (i : Fin 5) (v : Vertex 4) :
    Fin.insertNth i true v = top ↔ v = OppositeVertex4.vertex (n := 4) 15 := by
  have h : ∀ (i : Fin 5) (v : Vertex 4), Fin.insertNth i true v = top ↔
      v = OppositeVertex4.vertex (n := 4) 15 := by decide
  exact h i v

/-- The local corner inserts to the singleton in that direction. -/
theorem insertNth_true_zero (i : Fin 5) :
    Fin.insertNth i true (OppositeVertex4.vertex (n := 4) 0) =
      OppositeVertex4.vertex (n := 5) (2 ^ i.val) := by
  have h : ∀ i : Fin 5, Fin.insertNth i true (OppositeVertex4.vertex (n := 4) 0) =
      OppositeVertex4.vertex (n := 5) (2 ^ i.val) := by decide
  exact h i

/-- The singleton is not the top. -/
theorem two_pow_ne_top (i : Fin 5) :
    OppositeVertex4.vertex (n := 5) (2 ^ i.val) ≠ top := by
  have h : ∀ i : Fin 5, OppositeVertex4.vertex (n := 5) (2 ^ i.val) ≠ top := by decide
  exact h i

/-- The residual only depends on the field pointwise. -/
theorem residual_congr (c₀ : K) (d : Vertex 4 → K) {F G : Vertex 4 → K}
    (h : ∀ m, F m = G m) :
    LinearAugmentedPair.residual c₀ d F = LinearAugmentedPair.residual c₀ d G := by
  unfold LinearAugmentedPair.residual
  rw [h (OppositeVertex4.vertex (n := 4) 0), h (OppositeVertex4.vertex (n := 4) 15)]
  congr 1
  exact Finset.sum_congr rfl fun m _ ↦ by rw [h m]

/-- A field changed only at the local top has residual linear in the new value. -/
theorem residual_vertex15 (c₀ : K) (d : Vertex 4 → K) (F : Vertex 4 → K) (y : K) :
    LinearAugmentedPair.residual c₀ d
        (Function.update F (OppositeVertex4.vertex (n := 4) 15) y) =
      (c₀ * F (OppositeVertex4.vertex (n := 4) 0)
          + d (OppositeVertex4.vertex (n := 4) 15)) * y
        + ∑ m ∈ (Finset.univ : Finset (Vertex 4)).erase (OppositeVertex4.vertex (n := 4) 15),
            d m * F m := by
  unfold LinearAugmentedPair.residual
  rw [Function.update_self]
  rw [Function.update_of_ne (by decide : OppositeVertex4.vertex (n := 4) 0 ≠
    OppositeVertex4.vertex (n := 4) 15)]
  rw [← Finset.sum_erase_add (Finset.univ : Finset (Vertex 4))
    (fun m ↦ d m * Function.update F (OppositeVertex4.vertex (n := 4) 15) y m)
    (Finset.mem_univ _)]
  rw [Function.update_self]
  have hsum : ∑ m ∈ (Finset.univ : Finset (Vertex 4)).erase (OppositeVertex4.vertex (n := 4) 15),
      d m * Function.update F (OppositeVertex4.vertex (n := 4) 15) y m
      = ∑ m ∈ (Finset.univ : Finset (Vertex 4)).erase (OppositeVertex4.vertex (n := 4) 15),
          d m * F m := by
    exact Finset.sum_congr rfl fun m hm ↦ by
      rw [Function.update_of_ne (Finset.mem_erase.mp hm).1]
  rw [hsum]
  ring

/-- **Changing the top value does not change any face residual** when the top
coefficient vanishes in that face. -/
theorem residual_top_update (c₀ : K) (d : Vertex 4 → K) (hc₀ : c₀ ≠ 0)
    (f : Vertex 5 → K) (i : Fin 5) (side : Bool) (y : K)
    (hs : f (OppositeVertex4.vertex (n := 5) (2 ^ i.val)) =
      -d (OppositeVertex4.vertex (n := 4) 15) / c₀) :
    LinearAugmentedPair.residual c₀ d
        (fun v : Vertex 4 ↦ Function.update f top y (Fin.insertNth i side v)) =
      LinearAugmentedPair.residual c₀ d
        (fun v : Vertex 4 ↦ f (Fin.insertNth i side v)) := by
  cases side
  · -- lower face: the top is not on it.
    apply residual_congr
    intro m
    exact Function.update_of_ne (top_not_lower i m) y f
  · -- upper face: only the local top changes, with vanishing coefficient.
    set G : Vertex 4 → K := fun m ↦ Function.update f top (f top)
      (Fin.insertNth i true m) with hG
    have hbase : (fun v : Vertex 4 ↦ f (Fin.insertNth i true v)) = G := by
      rw [hG, Function.update_eq_self]
    rw [hbase]
    have hEq : (fun v : Vertex 4 ↦ Function.update f top y (Fin.insertNth i true v))
        = Function.update G (OppositeVertex4.vertex (n := 4) 15) y := by
      funext v
      by_cases hv : v = OppositeVertex4.vertex (n := 4) 15
      · subst hv
        rw [show Fin.insertNth i true (OppositeVertex4.vertex (n := 4) 15) = top from
          (insertNth_true_eq_top i _).mpr rfl]
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hv]
        have hvtop : Fin.insertNth i true v ≠ top :=
          fun h ↦ hv ((insertNth_true_eq_top i v).mp h)
        rw [Function.update_of_ne hvtop]
        rw [hG]
        exact (congrFun (Function.update_eq_self top f) (Fin.insertNth i true v)).symm
    rw [hEq, residual_vertex15]
    have hbase' : LinearAugmentedPair.residual c₀ d G
        = (c₀ * G (OppositeVertex4.vertex (n := 4) 0)
            + d (OppositeVertex4.vertex (n := 4) 15)) * G (OppositeVertex4.vertex (n := 4) 15)
          + ∑ m ∈ (Finset.univ : Finset (Vertex 4)).erase (OppositeVertex4.vertex (n := 4) 15),
              d m * G m := by
      have h := residual_vertex15 c₀ d G (G (OppositeVertex4.vertex (n := 4) 15))
      rw [Function.update_eq_self] at h
      exact h
    rw [hbase']
    have hG15 : G (OppositeVertex4.vertex (n := 4) 15) = f top := by
      change Function.update f top (f top)
        (Fin.insertNth i true (OppositeVertex4.vertex (n := 4) 15)) = f top
      rw [show Fin.insertNth i true (OppositeVertex4.vertex (n := 4) 15) = top from
        (insertNth_true_eq_top i _).mpr rfl]
      exact Function.update_self _ _ _
    have hG0 : G (OppositeVertex4.vertex (n := 4) 0) =
        f (OppositeVertex4.vertex (n := 5) (2 ^ i.val)) := by
      change Function.update f top (f top)
        (Fin.insertNth i true (OppositeVertex4.vertex (n := 4) 0)) =
          f (OppositeVertex4.vertex (n := 5) (2 ^ i.val))
      rw [insertNth_true_zero i]
      exact Function.update_of_ne (two_pow_ne_top i) (f top) f
    rw [hG15, hG0]
    have hcoef : c₀ * f (OppositeVertex4.vertex (n := 5) (2 ^ i.val))
        + d (OppositeVertex4.vertex (n := 4) 15) = 0 := by
      rw [hs]
      have hmul : c₀ * (-d (OppositeVertex4.vertex (n := 4) 15) / c₀) =
          -d (OppositeVertex4.vertex (n := 4) 15) := by
        field_simp
      rw [hmul]
      ring
    rw [hcoef]
    ring

/-- **A nonzero top coefficient breaks consistency.** -/
theorem not_consistent_of_top (c₀ : K) (d : Vertex 4 → K) (hc₀ : c₀ ≠ 0)
    (hd : d (OppositeVertex4.vertex (n := 4) 15) ≠ 0) : ¬ Consistent c₀ d := by
  intro hcons
  obtain ⟨f, hf, hu⟩ := hcons (pivotData5 c₀ d) (pivotData5_regular c₀ d hc₀ hd)
  -- The datum's singletons are `-d₁₅/c₀`.
  have hsing : ∀ i : Fin 5, f (OppositeVertex4.vertex (n := 5) (2 ^ i.val)) =
      -d (OppositeVertex4.vertex (n := 4) 15) / c₀ := by
    intro i
    have hw1 : weight (OppositeVertex4.vertex (n := 5) (2 ^ i.val)) = 1 := by
      have h : ∀ i : Fin 5, weight (OppositeVertex4.vertex (n := 5) (2 ^ i.val)) = 1 := by
        decide
      exact h i
    have h := hf.1 ⟨OppositeVertex4.vertex (n := 5) (2 ^ i.val), by omega⟩
    simpa [pivotData5, hw1] using h
  -- The updated field is another completion.
  have hg : Completes c₀ d (pivotData5 c₀ d)
      (Function.update f top (f top + 1)) := by
    constructor
    · -- still extends the datum
      intro v
      have hv : v.val ≠ top := by
        intro h
        have : weight v.val = 5 := by rw [h]; decide
        omega
      rw [Function.update_of_ne hv]
      exact hf.1 v
    · intro i side
      show LinearAugmentedPair.residual c₀ d
        (fun v : Vertex 4 ↦ Function.update f top (f top + 1) (Fin.insertNth i side v)) = 0
      rw [residual_top_update c₀ d hc₀ f i side (f top + 1) (hsing i)]
      exact hf.2 i side
  -- Uniqueness fails.
  have hEq : Function.update f top (f top + 1) = f := hu _ hg
  have htop := congrFun hEq top
  rw [Function.update_self] at htop
  have : (1 : K) = 0 := by linear_combination htop
  exact one_ne_zero this

end IntegrableSystems.LinearAugmentedConsistency

/-!
## The consistent class: the shifted corner pair

A CAS elimination (scripts/cas/RESULTS.md, Track B2 rows; candidate data, not a
proof) suggested that, given `d 15 = 0` and nonzero pivot, exactly one shape of the
pair-plus-linear family survives: `c₀ u₀ u₁₅ + d₀ u₀`, i.e. `u₀ (c₀ u₁₅ + d₀)`. This
section proves it consistent on the forward chart (`c₀ ≠ 0`) with an explicit
completion. The Lean necessity proof for the remaining linear coefficients
(`c₀ ≠ 0`) is the probe section below (`d_eq_zero_of_consistent`, `consistent_iff`).
-/

namespace IntegrableSystems.LinearAugmentedConsistency

open Cube
open scoped BigOperators

variable {K : Type*} [Field K]

/-- The shifted corner pair: `Q = c₀ u₀ u₁₅ + d₀ u₀`. -/
def shiftedPair (d₀ : K) : Vertex 4 → K :=
  fun m ↦ if m = OppositeVertex4.vertex (n := 4) 0 then d₀ else 0

theorem residual_shiftedPair (c₀ d₀ : K) (F : Vertex 4 → K) :
    LinearAugmentedPair.residual c₀ (shiftedPair d₀) F
      = F (OppositeVertex4.vertex (n := 4) 0) *
        (c₀ * F (OppositeVertex4.vertex (n := 4) 15) + d₀) := by
  unfold LinearAugmentedPair.residual shiftedPair
  have hsum : ∑ m : Vertex 4,
      (if m = OppositeVertex4.vertex (n := 4) 0 then d₀ else 0) * F m
      = d₀ * F (OppositeVertex4.vertex (n := 4) 0) := by
    rw [Finset.sum_eq_single (OppositeVertex4.vertex (n := 4) 0)]
    · simp
    · intro m _ hm
      simp [hm]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hsum]
  ring

/-- The explicit completion: the datum on the prescribed sites, `-d₀/c₀` elsewhere. -/
def shiftedCompletion (c₀ d₀ : K) (a : InitialData 4 K) : Vertex 5 → K :=
  fun v ↦ if h : weight v < 4 then a ⟨v, h⟩ else -d₀ / c₀

theorem shiftedCompletion_extends (c₀ d₀ : K) (a : InitialData 4 K) :
    OppositeVertex4.Extends a (shiftedCompletion c₀ d₀ a) := by
  intro v
  simp [shiftedCompletion, v.property]

/-- The local corner of a face is a prescribed site with weight at most one. -/
theorem face_corner_weight (i : Fin 5) (side : Bool) :
    weight (Fin.insertNth i side (OppositeVertex4.vertex (n := 4) 0)) =
      if side then 1 else 0 := by
  have h : ∀ (i : Fin 5) (side : Bool),
      weight (Fin.insertNth i side (OppositeVertex4.vertex (n := 4) 0)) =
        if side then 1 else 0 := by decide
  exact h i side

/-- The local far vertex of a face has weight four or five. -/
theorem face_far_weight (i : Fin 5) (side : Bool) :
    weight (Fin.insertNth i side (OppositeVertex4.vertex (n := 4) 15)) =
      if side then 5 else 4 := by
  have h : ∀ (i : Fin 5) (side : Bool),
      weight (Fin.insertNth i side (OppositeVertex4.vertex (n := 4) 15)) =
        if side then 5 else 4 := by decide
  exact h i side

theorem face_far_not_lt (i : Fin 5) (side : Bool) :
    ¬ weight (Fin.insertNth i side (OppositeVertex4.vertex (n := 4) 15)) < 4 := by
  rw [face_far_weight i side]
  split <;> omega

theorem shiftedCompletion_faces (c₀ d₀ : K) (hc₀ : c₀ ≠ 0) (a : InitialData 4 K)
    (i : Fin 5) (side : Bool) : faceEq c₀ (shiftedPair d₀) (shiftedCompletion c₀ d₀ a) i side := by
  show LinearAugmentedPair.residual c₀ (shiftedPair d₀)
    (fun v : Vertex 4 ↦ shiftedCompletion c₀ d₀ a (Fin.insertNth i side v)) = 0
  rw [residual_shiftedPair]
  change shiftedCompletion c₀ d₀ a (Fin.insertNth i side (OppositeVertex4.vertex (n := 4) 0)) *
      (c₀ * shiftedCompletion c₀ d₀ a (Fin.insertNth i side (OppositeVertex4.vertex (n := 4) 15)) + d₀) = 0
  have hfar : shiftedCompletion c₀ d₀ a (Fin.insertNth i side (OppositeVertex4.vertex (n := 4) 15))
      = -d₀ / c₀ := by
    simp [shiftedCompletion, face_far_not_lt i side]
  rw [hfar]
  have hzero : c₀ * (-d₀ / c₀) + d₀ = 0 := by field_simp; ring
  rw [hzero, mul_zero]

/-- Uniqueness: every weight four or five vertex is the far vertex of some face. -/
theorem face_far_cover (v : Vertex 5) (hv : 4 ≤ weight v) :
    (∃ i : Fin 5, Fin.insertNth i false (OppositeVertex4.vertex (n := 4) 15) = v) ∨
      v = top := by
  have h : ∀ v : Vertex 5, 4 ≤ weight v →
      (∃ i : Fin 5, Fin.insertNth i false (OppositeVertex4.vertex (n := 4) 15) = v) ∨
        v = top := by decide
  exact h v hv

/-- **The shifted corner pair is consistent.** -/
theorem consistent_shifted_pair (c₀ d₀ : K) (hc₀ : c₀ ≠ 0) :
    Consistent c₀ (shiftedPair d₀) := by
  intro a ha
  refine ⟨shiftedCompletion c₀ d₀ a, ⟨shiftedCompletion_extends c₀ d₀ a, ?_⟩, ?_⟩
  · exact shiftedCompletion_faces c₀ d₀ hc₀ a
  · intro g hg
    funext v
    by_cases hv : weight v < 4
    · have := hg.1 ⟨v, hv⟩
      simp only [shiftedCompletion, hv, dif_pos]
      exact this
    · -- the weight is four or five: one face determines the value
      have h45 : 4 ≤ weight v := by omega
      rcases face_far_cover v h45 with ⟨i, hi⟩ | htop
      · -- from the lower face i
        subst hi
        have hface := hg.2 i false
        have hfar : g (Fin.insertNth i false (OppositeVertex4.vertex (n := 4) 0)) =
            g (OppositeVertex4.vertex (n := 5) 0) := by
          have h0 : Fin.insertNth i false (OppositeVertex4.vertex (n := 4) 0) =
              OppositeVertex4.vertex (n := 5) 0 := by
            have h : ∀ i : Fin 5, Fin.insertNth i false (OppositeVertex4.vertex (n := 4) 0) =
                OppositeVertex4.vertex (n := 5) 0 := by decide
            exact h i
          rw [h0]
        have hcorner_ne : g (OppositeVertex4.vertex (n := 5) 0) ≠ 0 := by
          have := hg.1 ⟨OppositeVertex4.vertex (n := 5) 0, by decide⟩
          rw [this]
          exact ha ⟨OppositeVertex4.vertex (n := 5) 0, by decide⟩ (by decide)
        have hvalue : g (Fin.insertNth i false (OppositeVertex4.vertex (n := 4) 15)) = -d₀ / c₀ := by
          have h : LinearAugmentedPair.residual c₀ (shiftedPair d₀)
              (fun w : Vertex 4 ↦ g (Fin.insertNth i false w)) = 0 := hface
          rw [residual_shiftedPair] at h
          rw [hfar] at h
          rcases mul_eq_zero.mp h with h | h
          · exact absurd h hcorner_ne
          · field_simp at h ⊢
            linear_combination h
        rw [hvalue]
        simp [shiftedCompletion, hv]
      · subst htop
        -- from the upper face 0
        have hface := hg.2 0 true
        have hfar : g (Fin.insertNth (0 : Fin 5) true (OppositeVertex4.vertex (n := 4) 0)) =
            g (OppositeVertex4.vertex (n := 5) 1) := by
          have h0 : Fin.insertNth (0 : Fin 5) true (OppositeVertex4.vertex (n := 4) 0) =
              OppositeVertex4.vertex (n := 5) 1 := by decide
          rw [h0]
        have hcorner_ne : g (OppositeVertex4.vertex (n := 5) 1) ≠ 0 := by
          have := hg.1 ⟨OppositeVertex4.vertex (n := 5) 1, by decide⟩
          rw [this]
          exact ha ⟨OppositeVertex4.vertex (n := 5) 1, by decide⟩ (by decide)
        have hvalue : g top = -d₀ / c₀ := by
          have h : LinearAugmentedPair.residual c₀ (shiftedPair d₀)
              (fun w : Vertex 4 ↦ g (Fin.insertNth 0 true w)) = 0 := hface
          rw [residual_shiftedPair] at h
          rw [hfar] at h
          rw [show Fin.insertNth (0 : Fin 5) true (OppositeVertex4.vertex (n := 4) 15) = top from
            by decide] at h
          rcases mul_eq_zero.mp h with h | h
          · exact absurd h hcorner_ne
          · field_simp at h ⊢
            linear_combination h
        rw [hvalue]
        simp [shiftedCompletion, hv]

end IntegrableSystems.LinearAugmentedConsistency

/-!
## The classification for `c₀ ≠ 0`: necessity by probes

With `c₀ ≠ 0` and `d 15 = 0` (necessary by `not_consistent_of_top`), take a completion
of an explicit forward-regular probe. The local macro `expand_probe` expands its upper
faces `0,…,3` and lower faces `0,…,4` into raw polynomial equations (through `faceEq_iff`
and `eq_probeExt`), and each `unit_probe_*` / `square_probe_*` lemma closes by a
`linear_combination` of those equations (of two probes for the square ones), with no
division. Heuristically, the relations express equality of the five solved upper tops.
This gives polynomial relations among the coefficients (`unit_probe_relations`,
`square_probe_relations`);
with an element `b ∉ {0, 1}` of the field they force every `d m` with `m ≠ 0` to vanish
(`d_eq_zero_of_consistent`). Together with `consistent_shifted_pair` this gives
`consistent_iff`.

Scope: a bounded named-class exclusion inside the pair-plus-linear family with
`c₀ ≠ 0`. The linear branch `c₀ = 0` is classified downstream in
`Classification/LinearAugmentedLinear` (`consistent_linear_iff`: over a field with an
element `b ∉ {0, 1}`, consistency iff `d 15 ≠ 0` and `RankOne d`; `consistent_iff_full`
combines both branches on the forward chart); nothing here is a BHCC statement.
-/

namespace IntegrableSystems.LinearAugmentedConsistency

open Cube
open scoped BigOperators
open OppositeVertex4 (vertex insertedIndex insert_vertex weight_vertex5 weightLabel vertex5_eq)

variable {K : Type*} [Field K]

/-- Reindex a sum over the 4-cube vertices by binary labels `0, …, 15`. -/
theorem sum_vertex4 {M : Type*} [AddCommMonoid M] (F : Vertex 4 → M) :
    ∑ m : Vertex 4, F m = ∑ m ∈ Finset.range 16, F (vertex m) := by
  have huniv : (Finset.univ : Finset (Vertex 4)) =
      (Finset.range 16).image (vertex (n := 4)) := by decide
  rw [huniv, Finset.sum_image]
  intro x hx y hy hxy
  have h : ∀ a b : Fin 16, vertex (n := 4) a.val = vertex b.val → a.val = b.val := by decide
  exact h ⟨x, by simpa using hx⟩ ⟨y, by simpa using hy⟩ hxy

/-- The face equation written with binary labels of the 5-cube. -/
theorem faceEq_iff (c₀ : K) (d : Vertex 4 → K) (f : Vertex 5 → K) (i : Fin 5) (side : Bool) :
    faceEq c₀ d f i side ↔
      c₀ * f (vertex (insertedIndex i side 0)) * f (vertex (insertedIndex i side 15)) +
        ∑ m ∈ Finset.range 16, d (vertex m) * f (vertex (insertedIndex i side m)) = 0 := by
  unfold faceEq LinearAugmentedPair.residual
  rw [sum_vertex4]
  beta_reduce
  rw [insert_vertex i side 0 (by norm_num), insert_vertex i side 15 (by norm_num),
    Finset.sum_congr rfl (fun m hm ↦ by rw [insert_vertex i side m (Finset.mem_range.mp hm)])]

/-- **Lower face, top isolated.** On the lower face `j` (base the empty set, top the
weight-four vertex missing `j`): the face equation with `d 15 = 0`, rearranged so the pair
term `c₀ · x_∅ · x_top` stands alone; it determines the top value only when `c₀` and the
base value `x_∅` are nonzero (neither is assumed here). -/
theorem lower_top_eq (c₀ : K) (d : Vertex 4 → K) (hd15 : d (vertex 15) = 0)
    (a : InitialData 4 K) (f : Vertex 5 → K) (hf : Completes c₀ d a f) (j : Fin 5) :
    c₀ * f (vertex 0) * f (Fin.insertNth j false (vertex (n := 4) 15)) =
      -∑ m ∈ Finset.range 15, d (vertex m) * f (Fin.insertNth j false (vertex (n := 4) m)) := by
  have h := hf.2 j false
  unfold faceEq LinearAugmentedPair.residual at h
  rw [sum_vertex4, Finset.sum_range_succ, hd15] at h
  have h0 : Fin.insertNth j false (vertex (n := 4) 0) = vertex (n := 5) 0 := by
    have h' : ∀ j : Fin 5, Fin.insertNth j false (vertex (n := 4) 0) = vertex (n := 5) 0 := by
      decide
    exact h' j
  simp only [h0] at h
  linear_combination h

/-- **Upper face, top isolated.** On the upper face `i` (base the singleton `{i}`, top the
5-cube top): the face equation with `d 15 = 0`, rearranged so the pair term
`c₀ · x_{i} · x_top` stands alone; it determines the top value only when `c₀` and the base
value `x_{i}` are nonzero (neither is assumed here). -/
theorem upper_top_eq (c₀ : K) (d : Vertex 4 → K) (hd15 : d (vertex 15) = 0)
    (a : InitialData 4 K) (f : Vertex 5 → K) (hf : Completes c₀ d a f) (i : Fin 5) :
    c₀ * f (vertex (2 ^ i.val)) * f top =
      -∑ m ∈ Finset.range 15, d (vertex m) * f (Fin.insertNth i true (vertex (n := 4) m)) := by
  have h := hf.2 i true
  unfold faceEq LinearAugmentedPair.residual at h
  rw [sum_vertex4, Finset.sum_range_succ, hd15] at h
  simp only [insertNth_true_zero i,
    (insertNth_true_eq_top i (vertex (n := 4) 15)).mpr rfl] at h
  linear_combination h

/-- Probe data: base value `1`, singleton `{0}` equal to `b`, the other singletons `1`,
the value `1` at the extra label `s`, and `0` at every other prescribed site. -/
def probeVal (b : K) (s : ℕ) (v : Vertex 5) : K :=
  if v = vertex 1 then b else
    if weight v ≤ 1 ∨ v = vertex s then 1 else 0

/-- The probe as initial data on the twenty-six prescribed sites. -/
def probeData (b : K) (s : ℕ) : InitialData 4 K := fun v ↦ probeVal b s v.val

theorem probeData_regular (b : K) (hb : b ≠ 0) (s : ℕ) :
    OppositeVertex4.ForwardRegular (fun _ ↦ ()) (probeData b s) := by
  intro v hv
  unfold probeData probeVal
  split_ifs with h
  · exact hb
  · exact one_ne_zero
  · exact absurd (Or.inl hv) ‹_›

/-- The field that agrees with the probe on the prescribed sites and with `f` elsewhere. -/
def probeExt (b : K) (s : ℕ) (f : Vertex 5 → K) : Vertex 5 → K :=
  fun v ↦ if weight v < 4 then probeVal b s v else f v

theorem eq_probeExt (b : K) (s : ℕ) (f : Vertex 5 → K)
    (hi : OppositeVertex4.Extends (probeData b s) f) : f = probeExt b s f := by
  funext v
  by_cases hv : weight v < 4
  · simpa [probeExt, probeData, hv] using hi ⟨v, hv⟩
  · simp [probeExt, hv]

/-- Expand the faces `0,…,3` (upper) and `0,…,4` (lower) of a completion `f` (proof `hf`) of
`probeData b s` into explicit polynomial equations in the coefficients and the six unknown
values `x_S`, `|S| ≥ 4`, using `hd : d (vertex 15) = 0`. -/
local macro "expand_probe " f:ident hf:ident hd:ident b:term:max s:term:max " as "
    u0:ident u1:ident u2:ident u3:ident l0:ident l1:ident l2:ident l3:ident l4:ident :
    tactic => `(tactic| (
  have $u0 := (faceEq_iff _ _ $f 0 true).1 (And.right $hf 0 true)
  have $u1 := (faceEq_iff _ _ $f 1 true).1 (And.right $hf 1 true)
  have $u2 := (faceEq_iff _ _ $f 2 true).1 (And.right $hf 2 true)
  have $u3 := (faceEq_iff _ _ $f 3 true).1 (And.right $hf 3 true)
  have $l0 := (faceEq_iff _ _ $f 0 false).1 (And.right $hf 0 false)
  have $l1 := (faceEq_iff _ _ $f 1 false).1 (And.right $hf 1 false)
  have $l2 := (faceEq_iff _ _ $f 2 false).1 (And.right $hf 2 false)
  have $l3 := (faceEq_iff _ _ $f 3 false).1 (And.right $hf 3 false)
  have $l4 := (faceEq_iff _ _ $f 4 false).1 (And.right $hf 4 false)
  rw [eq_probeExt $b $s $f (And.left $hf)] at $u0 $u1 $u2 $u3 $l0 $l1 $l2 $l3 $l4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at $u0 $u1 $u2 $u3 $l0 $l1 $l2 $l3 $l4
  norm_num [insertedIndex, probeExt, probeVal, weight_vertex5, weightLabel, vertex5_eq, $hd:ident]
    at $u0 $u1 $u2 $u3 $l0 $l1 $l2 $l3 $l4))

section UnitProbes

variable (c₀ : K) (d : Vertex 4 → K) (hd15 : d (vertex 15) = 0) (f : Vertex 5 → K)
include hd15

private theorem unit_probe_3 (hf : Completes c₀ d (probeData 1 7) f) :
    c₀ * d (vertex 3) = d (vertex 7) * d (vertex 11) := by
  expand_probe f hf hd15 1 7 as hU0 hU1 hU2 hU3 hL0 hL1 hL2 hL3 hL4
  linear_combination c₀ * hU0 - c₀ * hU3 + d (vertex 14) * (hL0 - hL1)
    + d (vertex 13) * (hL1 - hL2) + d (vertex 11) * (hL2 - hL3)

private theorem unit_probe_5 (hf : Completes c₀ d (probeData 1 11) f) :
    c₀ * d (vertex 5) = d (vertex 7) * d (vertex 13) := by
  expand_probe f hf hd15 1 11 as hU0 hU1 hU2 hU3 hL0 hL1 hL2 hL3 hL4
  linear_combination c₀ * hU0 - c₀ * hU2 + d (vertex 14) * (hL0 - hL1)
    + d (vertex 13) * (hL1 - hL2)

private theorem unit_probe_6 (hf : Completes c₀ d (probeData 1 14) f) :
    c₀ * d (vertex 6) = d (vertex 7) * d (vertex 14) := by
  expand_probe f hf hd15 1 14 as hU0 hU1 hU2 hU3 hL0 hL1 hL2 hL3 hL4
  linear_combination c₀ * hU1 - c₀ * hU0 - d (vertex 14) * (hL0 - hL1)

private theorem unit_probe_9 (hf : Completes c₀ d (probeData 1 19) f) :
    c₀ * d (vertex 9) = d (vertex 11) * d (vertex 13) := by
  expand_probe f hf hd15 1 19 as hU0 hU1 hU2 hU3 hL0 hL1 hL2 hL3 hL4
  linear_combination c₀ * hU0 - c₀ * hU2 + d (vertex 14) * (hL0 - hL1)
    + d (vertex 13) * (hL1 - hL2)

private theorem unit_probe_10 (hf : Completes c₀ d (probeData 1 21) f) :
    c₀ * d (vertex 10) = d (vertex 11) * d (vertex 14) := by
  expand_probe f hf hd15 1 21 as hU0 hU1 hU2 hU3 hL0 hL1 hL2 hL3 hL4
  linear_combination c₀ * hU0 - c₀ * hU1 + d (vertex 14) * (hL0 - hL1)

private theorem unit_probe_12 (hf : Completes c₀ d (probeData 1 28) f) :
    c₀ * d (vertex 12) = d (vertex 13) * d (vertex 14) := by
  expand_probe f hf hd15 1 28 as hU0 hU1 hU2 hU3 hL0 hL1 hL2 hL3 hL4
  linear_combination c₀ * hU2 - c₀ * hU0 - d (vertex 14) * (hL0 - hL1)
    - d (vertex 13) * (hL1 - hL2)

private theorem unit_probe_1 (hf : Completes c₀ d (probeData 1 3) f) :
    c₀ * d (vertex 1) = d (vertex 3) * d (vertex 13) := by
  expand_probe f hf hd15 1 3 as hU0 hU1 hU2 hU3 hL0 hL1 hL2 hL3 hL4
  linear_combination c₀ * hU0 - c₀ * hU2 + d (vertex 14) * (hL0 - hL1)
    + d (vertex 13) * (hL1 - hL2)

private theorem unit_probe_2 (hf : Completes c₀ d (probeData 1 6) f) :
    c₀ * d (vertex 2) = d (vertex 3) * d (vertex 14) := by
  expand_probe f hf hd15 1 6 as hU0 hU1 hU2 hU3 hL0 hL1 hL2 hL3 hL4
  linear_combination c₀ * hU1 - c₀ * hU0 - d (vertex 14) * (hL0 - hL1)

private theorem unit_probe_4 (hf : Completes c₀ d (probeData 1 12) f) :
    c₀ * d (vertex 4) = d (vertex 6) * d (vertex 13) := by
  expand_probe f hf hd15 1 12 as hU0 hU1 hU2 hU3 hL0 hL1 hL2 hL3 hL4
  linear_combination c₀ * hU2 - c₀ * hU0 - d (vertex 14) * (hL0 - hL1)
    - d (vertex 13) * (hL1 - hL2)

private theorem unit_probe_8 (hf : Completes c₀ d (probeData 1 24) f) :
    c₀ * d (vertex 8) = d (vertex 11) * d (vertex 12) := by
  expand_probe f hf hd15 1 24 as hU0 hU1 hU2 hU3 hL0 hL1 hL2 hL3 hL4
  linear_combination c₀ * hU3 - c₀ * hU0 - d (vertex 14) * (hL0 - hL1)
    - d (vertex 13) * (hL1 - hL2) - d (vertex 11) * (hL2 - hL3)

end UnitProbes

section SquareProbes

variable (c₀ : K) (d : Vertex 4 → K) (hd15 : d (vertex 15) = 0) (b : K) (f g : Vertex 5 → K)
include hd15

private theorem square_probe_7 (hf : Completes c₀ d (probeData b 7) f)
    (hg : Completes c₀ d (probeData b 0) g) :
    (b - 1) * (c₀ * d (vertex 3) - d (vertex 7) ^ 2 - d (vertex 7) * d (vertex 11)) = 0 := by
  expand_probe f hf hd15 b 7 as hU0 hU1 hU2 hU3 hL0 hL1 hL2 hL3 hL4
  expand_probe g hg hd15 b 0 as kU0 kU1 kU2 kU3 kL0 kL1 kL2 kL3 kL4
  linear_combination -(c₀ * hU0 - b * c₀ * hU1
      - (d (vertex 14) * hL1 + d (vertex 13) * hL2 + d (vertex 11) * hL3 + d (vertex 7) * hL4)
      + b * (d (vertex 14) * hL0 + d (vertex 13) * hL2 + d (vertex 11) * hL3
        + d (vertex 7) * hL4))
    + (c₀ * kU0 - b * c₀ * kU1
      - (d (vertex 14) * kL1 + d (vertex 13) * kL2 + d (vertex 11) * kL3 + d (vertex 7) * kL4)
      + b * (d (vertex 14) * kL0 + d (vertex 13) * kL2 + d (vertex 11) * kL3
        + d (vertex 7) * kL4))

private theorem square_probe_19 (hf : Completes c₀ d (probeData b 19) f)
    (hg : Completes c₀ d (probeData b 0) g) :
    (b - 1) * (c₀ * d (vertex 9) - d (vertex 11) ^ 2 - d (vertex 11) * d (vertex 13)) = 0 := by
  expand_probe f hf hd15 b 19 as hU0 hU1 hU2 hU3 hL0 hL1 hL2 hL3 hL4
  expand_probe g hg hd15 b 0 as kU0 kU1 kU2 kU3 kL0 kL1 kL2 kL3 kL4
  linear_combination -(c₀ * hU0 - b * c₀ * hU1
      - (d (vertex 14) * hL1 + d (vertex 13) * hL2 + d (vertex 11) * hL3 + d (vertex 7) * hL4)
      + b * (d (vertex 14) * hL0 + d (vertex 13) * hL2 + d (vertex 11) * hL3
        + d (vertex 7) * hL4))
    + (c₀ * kU0 - b * c₀ * kU1
      - (d (vertex 14) * kL1 + d (vertex 13) * kL2 + d (vertex 11) * kL3 + d (vertex 7) * kL4)
      + b * (d (vertex 14) * kL0 + d (vertex 13) * kL2 + d (vertex 11) * kL3
        + d (vertex 7) * kL4))

private theorem square_probe_25 (hf : Completes c₀ d (probeData b 25) f)
    (hg : Completes c₀ d (probeData b 0) g) :
    c₀ * d (vertex 12) - d (vertex 13) * d (vertex 14) + (b - 1) * d (vertex 13) ^ 2 = 0 := by
  expand_probe f hf hd15 b 25 as hU0 hU1 hU2 hU3 hL0 hL1 hL2 hL3 hL4
  expand_probe g hg hd15 b 0 as kU0 kU1 kU2 kU3 kL0 kL1 kL2 kL3 kL4
  linear_combination (c₀ * hU0 - b * c₀ * hU1
      - (d (vertex 14) * hL1 + d (vertex 13) * hL2 + d (vertex 11) * hL3 + d (vertex 7) * hL4)
      + b * (d (vertex 14) * hL0 + d (vertex 13) * hL2 + d (vertex 11) * hL3
        + d (vertex 7) * hL4))
    - (c₀ * kU0 - b * c₀ * kU1
      - (d (vertex 14) * kL1 + d (vertex 13) * kL2 + d (vertex 11) * kL3 + d (vertex 7) * kL4)
      + b * (d (vertex 14) * kL0 + d (vertex 13) * kL2 + d (vertex 11) * kL3
        + d (vertex 7) * kL4))

private theorem square_probe_28 (hf : Completes c₀ d (probeData b 28) f)
    (hg : Completes c₀ d (probeData b 0) g) :
    (b - 1) * d (vertex 14) ^ 2 = 0 := by
  expand_probe f hf hd15 b 28 as hU0 hU1 hU2 hU3 hL0 hL1 hL2 hL3 hL4
  expand_probe g hg hd15 b 0 as kU0 kU1 kU2 kU3 kL0 kL1 kL2 kL3 kL4
  linear_combination (c₀ * hU0 - b * c₀ * hU1
      - (d (vertex 14) * hL1 + d (vertex 13) * hL2 + d (vertex 11) * hL3 + d (vertex 7) * hL4)
      + b * (d (vertex 14) * hL0 + d (vertex 13) * hL2 + d (vertex 11) * hL3
        + d (vertex 7) * hL4))
    - (c₀ * kU0 - b * c₀ * kU1
      - (d (vertex 14) * kL1 + d (vertex 13) * kL2 + d (vertex 11) * kL3 + d (vertex 7) * kL4)
      + b * (d (vertex 14) * kL0 + d (vertex 13) * kL2 + d (vertex 11) * kL3
        + d (vertex 7) * kL4))

end SquareProbes

/-- `d 15 = 0` for a consistent member with `c₀ ≠ 0` (from `not_consistent_of_top`). -/
theorem d15_eq_zero_of_consistent (c₀ : K) (d : Vertex 4 → K) (hc₀ : c₀ ≠ 0)
    (hcons : Consistent c₀ d) : d (vertex 15) = 0 := by
  by_contra h
  exact not_consistent_of_top c₀ d hc₀ h hcons

/-- **Unit probes.** For a consistent member with `c₀ ≠ 0`, the ten forward-regular probes
with all base and singleton values `1` and one further value `1` (chapter table) give the
ten relations `c₀ d_S = d_{S'} d_{S''}`. -/
theorem unit_probe_relations (c₀ : K) (d : Vertex 4 → K) (hc₀ : c₀ ≠ 0)
    (hcons : Consistent c₀ d) :
    c₀ * d (vertex 3) = d (vertex 7) * d (vertex 11) ∧
    c₀ * d (vertex 5) = d (vertex 7) * d (vertex 13) ∧
    c₀ * d (vertex 6) = d (vertex 7) * d (vertex 14) ∧
    c₀ * d (vertex 9) = d (vertex 11) * d (vertex 13) ∧
    c₀ * d (vertex 10) = d (vertex 11) * d (vertex 14) ∧
    c₀ * d (vertex 12) = d (vertex 13) * d (vertex 14) ∧
    c₀ * d (vertex 1) = d (vertex 3) * d (vertex 13) ∧
    c₀ * d (vertex 2) = d (vertex 3) * d (vertex 14) ∧
    c₀ * d (vertex 4) = d (vertex 6) * d (vertex 13) ∧
    c₀ * d (vertex 8) = d (vertex 11) * d (vertex 12) := by
  have hd15 := d15_eq_zero_of_consistent c₀ d hc₀ hcons
  have hc (s : ℕ) : ∃ f, Completes c₀ d (probeData 1 s) f :=
    (hcons _ (probeData_regular 1 one_ne_zero s)).exists
  obtain ⟨f3, h3⟩ := hc 7
  obtain ⟨f5, h5⟩ := hc 11
  obtain ⟨f6, h6⟩ := hc 14
  obtain ⟨f9, h9⟩ := hc 19
  obtain ⟨f10, h10⟩ := hc 21
  obtain ⟨f12, h12⟩ := hc 28
  obtain ⟨f1, h1⟩ := hc 3
  obtain ⟨f2, h2⟩ := hc 6
  obtain ⟨f4, h4⟩ := hc 12
  obtain ⟨f8, h8⟩ := hc 24
  exact ⟨unit_probe_3 c₀ d hd15 f3 h3, unit_probe_5 c₀ d hd15 f5 h5,
    unit_probe_6 c₀ d hd15 f6 h6, unit_probe_9 c₀ d hd15 f9 h9,
    unit_probe_10 c₀ d hd15 f10 h10, unit_probe_12 c₀ d hd15 f12 h12,
    unit_probe_1 c₀ d hd15 f1 h1, unit_probe_2 c₀ d hd15 f2 h2,
    unit_probe_4 c₀ d hd15 f4 h4, unit_probe_8 c₀ d hd15 f8 h8⟩

/-- **Square probes.** For a consistent member with `c₀ ≠ 0` and `b ≠ 0`, comparing
completions of the probe `probeData b 0` (singleton value `x_{0} = b`, other base values `1`)
and of `probeData b s` (the same probe plus the value `1` at the weight-three vertex
`S` ∈ {{0,1,2}, {0,1,4}, {0,3,4}, {2,3,4}}, labels `s = 7, 19, 25, 28`) gives exactly the
four relations of the chapter table. `c₀ ≠ 0` is used only to get `d 15 = 0`
(`d15_eq_zero_of_consistent`); `b ≠ 0` gives forward regularity of the probes. `b ≠ 1` is
not assumed here; it is used only in `weight_three_zero`, which cancels the factor `b - 1`. -/
theorem square_probe_relations (c₀ : K) (d : Vertex 4 → K) (hc₀ : c₀ ≠ 0)
    (hcons : Consistent c₀ d) (b : K) (hb : b ≠ 0) :
    (b - 1) * (c₀ * d (vertex 3) - d (vertex 7) ^ 2 - d (vertex 7) * d (vertex 11)) = 0 ∧
    (b - 1) * (c₀ * d (vertex 9) - d (vertex 11) ^ 2 - d (vertex 11) * d (vertex 13)) = 0 ∧
    c₀ * d (vertex 12) - d (vertex 13) * d (vertex 14) + (b - 1) * d (vertex 13) ^ 2 = 0 ∧
    (b - 1) * d (vertex 14) ^ 2 = 0 := by
  have hd15 := d15_eq_zero_of_consistent c₀ d hc₀ hcons
  have hc (s : ℕ) : ∃ f, Completes c₀ d (probeData b s) f :=
    (hcons _ (probeData_regular b hb s)).exists
  obtain ⟨g, hg⟩ := hc 0
  obtain ⟨f7, h7⟩ := hc 7
  obtain ⟨f19, h19⟩ := hc 19
  obtain ⟨f25, h25⟩ := hc 25
  obtain ⟨f28, h28⟩ := hc 28
  exact ⟨square_probe_7 c₀ d hd15 b f7 g h7 hg, square_probe_19 c₀ d hd15 b f19 g h19 hg,
    square_probe_25 c₀ d hd15 b f25 g h25 hg, square_probe_28 c₀ d hd15 b f28 g h28 hg⟩

/-- **The weight-three coefficients vanish** for a consistent member with `c₀ ≠ 0`, over a
field with an element `b ∉ {0, 1}`. -/
theorem weight_three_zero (c₀ : K) (d : Vertex 4 → K) (hc₀ : c₀ ≠ 0)
    (hcons : Consistent c₀ d) (b : K) (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    d (vertex 7) = 0 ∧ d (vertex 11) = 0 ∧ d (vertex 13) = 0 ∧ d (vertex 14) = 0 := by
  obtain ⟨u3, -, -, u9, -, u12, -⟩ := unit_probe_relations c₀ d hc₀ hcons
  obtain ⟨s7, s19, s25, s28⟩ := square_probe_relations c₀ d hc₀ hcons b hb0
  have hb : b - 1 ≠ 0 := sub_ne_zero.mpr hb1
  have h14 : d (vertex 14) = 0 :=
    pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp s28).resolve_left hb)
  have h7 : d (vertex 7) ^ 2 = 0 := by
    have := (mul_eq_zero.mp s7).resolve_left hb
    linear_combination -this + u3
  have h11 : d (vertex 11) ^ 2 = 0 := by
    have := (mul_eq_zero.mp s19).resolve_left hb
    linear_combination -this + u9
  have h13 : (b - 1) * d (vertex 13) ^ 2 = 0 := by
    linear_combination s25 - u12
  exact ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h7,
    pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h11,
    pow_eq_zero_iff (n := 2) (by norm_num) |>.mp ((mul_eq_zero.mp h13).resolve_left hb), h14⟩

/-- Every 4-cube vertex has a binary label below 16. -/
theorem exists_vertex4_label (m : Vertex 4) : ∃ k : Fin 16, m = vertex k.val := by
  have h : ∀ m : Vertex 4, ∃ k : Fin 16, m = vertex k.val := by decide
  exact h m

/-- **Necessity.** A consistent pair-plus-linear member with `c₀ ≠ 0`, over a field with an
element `b ∉ {0, 1}`, has `d m = 0` for every `m ≠ 0`. -/
theorem d_eq_zero_of_consistent (c₀ : K) (d : Vertex 4 → K) (hc₀ : c₀ ≠ 0)
    (hcons : Consistent c₀ d) (b : K) (hb0 : b ≠ 0) (hb1 : b ≠ 1) :
    ∀ m : Vertex 4, m ≠ vertex 0 → d m = 0 := by
  have hd15 := d15_eq_zero_of_consistent c₀ d hc₀ hcons
  obtain ⟨u3, u5, u6, u9, u10, u12, u1, u2, u4, u8⟩ := unit_probe_relations c₀ d hc₀ hcons
  obtain ⟨h7, h11, h13, h14⟩ := weight_three_zero c₀ d hc₀ hcons b hb0 hb1
  have z (k : ℕ) (h : c₀ * d (vertex k) = 0) : d (vertex k) = 0 :=
    (mul_eq_zero.mp h).resolve_left hc₀
  have h3 := z 3 (by rw [u3, h7, zero_mul])
  have h5 := z 5 (by rw [u5, h7, zero_mul])
  have h6 := z 6 (by rw [u6, h7, zero_mul])
  have h9 := z 9 (by rw [u9, h11, zero_mul])
  have h10 := z 10 (by rw [u10, h11, zero_mul])
  have h12 := z 12 (by rw [u12, h13, zero_mul])
  have h1 := z 1 (by rw [u1, h3, zero_mul])
  have h2 := z 2 (by rw [u2, h3, zero_mul])
  have h4 := z 4 (by rw [u4, h6, zero_mul])
  have h8 := z 8 (by rw [u8, h11, zero_mul])
  intro m hm
  obtain ⟨k, rfl⟩ := exists_vertex4_label m
  fin_cases k <;> first | exact absurd rfl hm | assumption

/-- **Classification for `c₀ ≠ 0`.** Over a field with an element `b ∉ {0, 1}`, the
pair-plus-linear family with `c₀ ≠ 0` is consistent on the forward chart iff every linear
coefficient other than `d 0` vanishes, i.e. the equation is `u₀ (c₀ u₁₅ + d₀)`.
A bounded named-class exclusion; the branch `c₀ = 0` is classified downstream in
`Classification/LinearAugmentedLinear` (`consistent_linear_iff`, combined with this result in
`consistent_iff_full`); not a BHCC statement. -/
theorem consistent_iff (c₀ : K) (d : Vertex 4 → K) (hc₀ : c₀ ≠ 0)
    (hK : ∃ b : K, b ≠ 0 ∧ b ≠ 1) :
    Consistent c₀ d ↔ ∀ m : Vertex 4, m ≠ vertex 0 → d m = 0 := by
  constructor
  · intro hcons
    obtain ⟨b, hb0, hb1⟩ := hK
    exact d_eq_zero_of_consistent c₀ d hc₀ hcons b hb0 hb1
  · intro hd
    have hEq : d = shiftedPair (d (vertex 0)) := by
      funext m
      by_cases hm : m = vertex 0
      · subst hm
        simp [shiftedPair]
      · simp [shiftedPair, hm, hd m hm]
    rw [hEq]
    exact consistent_shifted_pair c₀ _ hc₀

end IntegrableSystems.LinearAugmentedConsistency
