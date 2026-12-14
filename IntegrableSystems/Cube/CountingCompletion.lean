module

public import IntegrableSystems.Cube.Basic
public import IntegrableSystems.Geometry.SingleSite
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.Pi
public import Lean.Elab.Tactic.Omega

/-!
# Conditional cube completion from indicator partition identities

The two centers are the all-false and all-true vertices. The common boundary consists
of every other vertex, and each half consists of the actual inserted faces with one
fixed bit. Partition functions use natural-number indicators, so a count of one means
exactly one center value. The completion theorem is conditional on a partition identity
for every boundary and on unrestricted local unique solvability at every missing site.
It constructs the intermediate layer from the prescribed lower layers, rather than
assuming a completed half. No equation satisfying these assumptions is constructed here.
-/

@[expose] public section

namespace IntegrableSystems.Cube.CountingCompletion

open scoped BigOperators
open scoped Classical

noncomputable section

variable {n : ℕ} {P K : Type*}

/-- The canonical constant-bit corner. -/
def corner (b : Bool) (n : ℕ) : Vertex n := fun _ ↦ b

@[simp] theorem weight_corner_true (n : ℕ) : weight (corner true n) = n := by
  simp [weight, corner]

@[simp] theorem weight_corner_false (n : ℕ) : weight (corner false n) = 0 := by
  simp [weight, corner]

theorem weight_le (v : Vertex n) : weight v ≤ n := by
  simpa [weight] using
    Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i ↦ v i = true)

theorem weight_eq_dimension (v : Vertex n) : weight v = n ↔ v = corner true n := by
  constructor
  · intro h
    have h' : ((Finset.univ : Finset (Fin n)).filter (fun i ↦ v i = true)).card =
        (Finset.univ : Finset (Fin n)).card := by simpa [weight] using h
    funext i
    exact Finset.card_filter_eq_iff.mp h' i (Finset.mem_univ i)
  · rintro rfl
    exact weight_corner_true n

theorem weight_lt_of_ne_top (v : Vertex n) (hv : v ≠ corner true n) : weight v < n := by
  have hle := weight_le v
  have hne : weight v ≠ n := fun h ↦ hv ((weight_eq_dimension v).mp h)
  omega

theorem weight_insertNth (i : Fin (n + 1)) (b : Bool) (v : Vertex n) :
    weight (Fin.insertNth i b v) = (if b then 1 else 0) + weight v := by
  have hw {m : ℕ} (v : Vertex m) : weight v = ∑ i, if v i then 1 else 0 := by
    simp [weight]
  simp only [hw]
  rw [Fin.sum_univ_succAbove _ i]
  simp

theorem corners_ne : corner false (n + 1) ≠ corner true (n + 1) := by
  intro h
  have he := congrFun h 0
  simp [corner] at he

theorem insert_corner (i : Fin (n + 1)) (b : Bool) :
    Fin.insertNth i b (corner b n) = corner b (n + 1) := by
  funext j
  obtain rfl | ⟨k, rfl⟩ := Fin.eq_self_or_eq_succAbove i j <;> simp [corner]

theorem insert_ne_opposite (i : Fin (n + 1)) (b : Bool) (v : Vertex n) :
    Fin.insertNth i b v ≠ corner (!b) (n + 1) := by
  intro h
  have he := congrFun h i
  cases b <;> simp [corner] at he

/-- All sites except the two canonical centers. -/
abbrev BoundarySite (n : ℕ) :=
  {v : Vertex (n + 1) // v ≠ corner false (n + 1) ∧ v ≠ corner true (n + 1)}

abbrev BoundaryData (n : ℕ) (K : Type*) := BoundarySite n → K

/-- Insert the two center values into a common boundary. -/
def fill (b : BoundaryData n K) (l r : K) (v : Vertex (n + 1)) : K :=
  if hl : v = corner false (n + 1) then l
  else if hr : v = corner true (n + 1) then r else b ⟨v, hl, hr⟩

@[simp] theorem fill_bottom (b : BoundaryData n K) (l r : K) :
    fill b l r (corner false (n + 1)) = l := by simp [fill]

@[simp] theorem fill_top (b : BoundaryData n K) (l r : K) :
    fill b l r (corner true (n + 1)) = r := by simp [fill, corners_ne.symm]

@[simp] theorem fill_boundary (b : BoundaryData n K) (l r : K) (v : BoundarySite n) :
    fill b l r v.val = b v := by simp [fill, v.property.1, v.property.2]

theorem fill_lower_face (b : BoundaryData n K) (l r : K) (i : Fin (n + 1)) :
    (fun v ↦ fill b l r (Fin.insertNth i false v)) =
      (fun v ↦ fill b l l (Fin.insertNth i false v)) := by
  funext v
  have ht : Fin.insertNth i false v ≠ corner true (n + 1) := insert_ne_opposite i false v
  simp [fill, ht]

theorem fill_upper_face (b : BoundaryData n K) (l r : K) (i : Fin (n + 1)) :
    (fun v ↦ fill b l r (Fin.insertNth i true v)) =
      (fun v ↦ fill b r r (Fin.insertNth i true v)) := by
  funext v
  have hb : Fin.insertNth i true v ≠ corner false (n + 1) := insert_ne_opposite i true v
  simp [fill, hb]

/-- All actual lower or upper face equations for the indicated center value. -/
def HalfCompatible (Q : Equation n P K) (p : Fin (n + 1) → P)
    (b : BoundaryData n K) (side : Bool) (c : K) : Prop :=
  ∀ i, Q (fun j ↦ p (i.succAbove j)) (fun v ↦ fill b c c (Fin.insertNth i side v))

theorem satisfiesFaces_fill_iff (Q : Equation n P K) (p : Fin (n + 1) → P)
    (b : BoundaryData n K) (l r : K) :
    SatisfiesFaces Q p (fill b l r) ↔
      HalfCompatible Q p b false l ∧ HalfCompatible Q p b true r := by
  constructor
  · intro h
    constructor
    · intro i
      simpa only [← fill_lower_face b l r i] using h i false
    · intro i
      simpa only [← fill_upper_face b l r i] using h i true
  · rintro ⟨hl, hr⟩ i side
    cases side
    · simpa only [fill_lower_face b l r i] using hl i
    · simpa only [fill_upper_face b l r i] using hr i

/-- The natural-number sum of products of actual face-equation indicators. -/
def partition [Fintype K] (Q : Equation n P K) (p : Fin (n + 1) → P)
    (b : BoundaryData n K) (side : Bool) : ℕ := by
  classical
  exact ∑ c : K, ∏ i : Fin (n + 1),
    if Q (fun j ↦ p (i.succAbove j))
      (fun v ↦ fill b c c (Fin.insertNth i side v)) then 1 else 0

theorem partition_eq_card [Fintype K] (Q : Equation n P K) (p : Fin (n + 1) → P)
    (b : BoundaryData n K) (side : Bool) :
    partition Q p b side = (Finset.univ.filter (HalfCompatible Q p b side)).card := by
  classical
  rw [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro c _
  simp only [Fintype.prod_boole, HalfCompatible]
  congr 1

theorem partition_eq_one_iff [Fintype K] (Q : Equation n P K)
    (p : Fin (n + 1) → P) (b : BoundaryData n K) (side : Bool) :
    partition Q p b side = 1 ↔ ∃! c, HalfCompatible Q p b side c := by
  classical
  rw [partition_eq_card, Finset.card_eq_one_iff_existsUnique]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Every missing vertex is uniquely solvable for every assignment to the other vertices. -/
def EverySiteSolvable (Q : Equation n P K) : Prop :=
  ∀ (q : Fin n → P) (v : Vertex n) (a : SingleSite.InputSite v → K),
    ∃! y, Q q (SingleSite.fill a y)

/-- Local unique solvability identifies any two solutions agreeing off the selected site. -/
theorem eq_of_solutions_off_site (Q : Equation n P K) (hQ : EverySiteSolvable Q)
    (q : Fin n → P) (v : Vertex n) (f g : Vertex n → K)
    (hf : Q q f) (hg : Q q g) (ho : ∀ w, w ≠ v → f w = g w) : f = g := by
  let a : SingleSite.InputSite v → K := fun w ↦ f w.val
  have he : f = SingleSite.fill a (f v) := SingleSite.eq_fill a f (fun _ ↦ rfl)
  have hg' : g = SingleSite.fill a (g v) :=
    SingleSite.eq_fill a g (fun w ↦ (ho w.val w.property).symm)
  have hu := hQ q v a
  have hv : f v = g v := hu.unique (he ▸ hf) (hg' ▸ hg)
  rw [he, hg', hv]

/-- The missing top of a lower face is one of the intermediate layer vertices. -/
def lowerTop (i : Fin (n + 1)) : Vertex (n + 1) := Fin.insertNth i false (corner true n)

@[simp] theorem weight_lowerTop (i : Fin (n + 1)) : weight (lowerTop i) = n := by
  simp [lowerTop, weight_insertNth]

theorem lowerTop_apply_ne (i j : Fin (n + 1)) (hj : j ≠ i) : lowerTop i j = true := by
  obtain ⟨k, rfl⟩ := (Fin.eq_self_or_eq_succAbove i j).resolve_left hj
  simp [lowerTop, corner]

theorem lowerTop_injective : Function.Injective (@lowerTop n) := by
  intro i j h
  by_contra hij
  have he := congrFun h i
  rw [lowerTop_apply_ne j i hij] at he
  simp [lowerTop] at he

/-- All non-top inputs of a lower face belong to the prescribed lower layers. -/
def lowerInputs (a : InitialData n K) (i : Fin (n + 1)) :
    SingleSite.InputSite (corner true n) → K := fun v ↦
  a ⟨Fin.insertNth i false v.val,
    by simpa [weight_insertNth] using weight_lt_of_ne_top v.val v.property⟩

/-- Assemble the independently chosen intermediate values. The unused top receives a
temporary value `d`; it has no effect on any lower face. -/
def lowerField (a : InitialData n K) (y : Fin (n + 1) → K) (d : K)
    (v : Vertex (n + 1)) : K :=
  if hi : weight v < n then a ⟨v, hi⟩
  else if hm : ∃ i, v = lowerTop i then y (Classical.choose hm) else d

theorem lowerField_initial (a : InitialData n K) (y : Fin (n + 1) → K) (d : K)
    (v : InitialVertex n) : lowerField a y d v.val = a v := by
  simp [lowerField, v.property]

theorem lowerField_lowerTop (a : InitialData n K) (y : Fin (n + 1) → K) (d : K)
    (i : Fin (n + 1)) : lowerField a y d (lowerTop i) = y i := by
  have hm : ∃ j, lowerTop i = lowerTop j := ⟨i, rfl⟩
  have he : Classical.choose hm = i :=
    lowerTop_injective (Classical.choose_spec hm).symm
  simp [lowerField, he]

/-- Each actual lower restriction is precisely its independent single-site completion. -/
theorem lowerField_face (a : InitialData n K) (y : Fin (n + 1) → K) (d : K)
    (i : Fin (n + 1)) :
    (fun v ↦ lowerField a y d (Fin.insertNth i false v)) =
      SingleSite.fill (lowerInputs a i) (y i) := by
  funext v
  by_cases hv : v = corner true n
  · subst v
    exact (lowerField_lowerTop a y d i).trans (SingleSite.fill_at _ _).symm
  · have hw : weight (Fin.insertNth i false v) < n :=
      by simpa [weight_insertNth] using weight_lt_of_ne_top v hv
    simp [lowerField, hw, SingleSite.fill, hv, lowerInputs]

/-- Starting only from the lower-layer data, solve the `n+1` lower faces independently. -/
theorem exists_lower_completion (hn : 0 < n) (Q : Equation n P K)
    (hQ : EverySiteSolvable Q) (p : Fin (n + 1) → P) (a : InitialData n K) :
    ∃ f : Vertex (n + 1) → K,
      (∀ v : InitialVertex n, f v.val = a v) ∧
      ∀ i, Q (fun j ↦ p (i.succAbove j)) (fun v ↦ f (Fin.insertNth i false v)) := by
  choose y hy using fun i : Fin (n + 1) ↦
    (hQ (fun j ↦ p (i.succAbove j)) (corner true n) (lowerInputs a i)).exists
  let d := a ⟨corner false (n + 1), by simpa using hn⟩
  refine ⟨lowerField a y d, lowerField_initial a y d, ?_⟩
  intro i
  rw [lowerField_face]
  exact hy i

/-- Extract exactly the common boundary, omitting only the two centers. -/
def boundaryOf (f : Vertex (n + 1) → K) : BoundaryData n K := fun v ↦ f v.val

theorem fill_boundaryOf_of_ne_top (f : Vertex (n + 1) → K) (r : K)
    (v : Vertex (n + 1)) (hv : v ≠ corner true (n + 1)) :
    fill (boundaryOf f) (f (corner false (n + 1))) r v = f v := by
  by_cases hb : v = corner false (n + 1)
  · subst v
    simp
  · simp [fill, hb, hv, boundaryOf]

theorem halfCompatible_boundaryOf_lower (Q : Equation n P K) (p : Fin (n + 1) → P)
    (f : Vertex (n + 1) → K)
    (hf : ∀ i, Q (fun j ↦ p (i.succAbove j)) (fun v ↦ f (Fin.insertNth i false v))) :
    HalfCompatible Q p (boundaryOf f) false (f (corner false (n + 1))) := by
  intro i
  have he : (fun v ↦ fill (boundaryOf f) (f (corner false (n + 1)))
      (f (corner false (n + 1))) (Fin.insertNth i false v)) =
      (fun v ↦ f (Fin.insertNth i false v)) := by
    funext v
    exact fill_boundaryOf_of_ne_top f _ _ (insert_ne_opposite i false v)
  rw [he]
  exact hf i

theorem insert_eq_same_corner_iff (i : Fin (n + 1)) (side : Bool) (v : Vertex n) :
    Fin.insertNth i side v = corner side (n + 1) ↔ v = corner side n := by
  rw [← insert_corner i side, Fin.insertNth_inj]
  simp

/-- If a lower half exists, its center is unique by solving at the bottom of one actual
lower face. This uses local single-site uniqueness, not an assumed half-completion theorem. -/
theorem lower_center_unique (Q : Equation n P K) (hQ : EverySiteSolvable Q)
    (p : Fin (n + 1) → P) (b : BoundaryData n K) (c : K)
    (hc : HalfCompatible Q p b false c) : ∃! d, HalfCompatible Q p b false d := by
  refine ⟨c, hc, ?_⟩
  intro d hd
  have he := eq_of_solutions_off_site Q hQ (fun j ↦ p ((0 : Fin (n + 1)).succAbove j))
    (corner false n)
    (fun v ↦ fill b d d (Fin.insertNth 0 false v))
    (fun v ↦ fill b c c (Fin.insertNth 0 false v)) (hd 0) (hc 0) ?_
  · simpa only [insert_corner, fill_bottom] using congrFun he (corner false n)
  · intro v hv
    have hb : Fin.insertNth (0 : Fin (n + 1)) false v ≠ corner false (n + 1) :=
      fun h ↦ hv ((insert_eq_same_corner_iff 0 false v).mp h)
    have ht : Fin.insertNth (0 : Fin (n + 1)) false v ≠ corner true (n + 1) :=
      insert_ne_opposite 0 false v
    simp only [fill, dite_eq_right hb, dite_eq_right ht]

theorem exists_false_of_ne_top (v : Vertex n) (hv : v ≠ corner true n) :
    ∃ i, v i = false := by
  by_contra hn
  apply hv
  funext i
  cases hi : v i
  · exact False.elim (hn ⟨i, hi⟩)
  · rfl

/-- Full solutions agreeing on the prescribed lower layers agree everywhere. The lower
faces determine all non-top vertices; one upper face then determines the remaining top. -/
theorem eq_of_initial_and_faces (Q : Equation n P K) (hQ : EverySiteSolvable Q)
    (p : Fin (n + 1) → P) (f g : Vertex (n + 1) → K)
    (ha : ∀ v : InitialVertex n, f v.val = g v.val)
    (hf : SatisfiesFaces Q p f) (hg : SatisfiesFaces Q p g) : f = g := by
  have hl : ∀ i : Fin (n + 1),
      (fun v ↦ f (Fin.insertNth i false v)) = (fun v ↦ g (Fin.insertNth i false v)) := by
    intro i
    apply eq_of_solutions_off_site Q hQ _ (corner true n) _ _ (hf i false) (hg i false)
    intro v hv
    exact ha ⟨Fin.insertNth i false v,
      by simpa [weight_insertNth] using weight_lt_of_ne_top v hv⟩
  have ho : ∀ v, v ≠ corner true (n + 1) → f v = g v := by
    intro v hv
    obtain ⟨i, hi⟩ := exists_false_of_ne_top v hv
    have he : v = Fin.insertNth i false (Fin.removeNth i v) :=
      Fin.eq_insertNth_iff.mpr ⟨hi, rfl⟩
    rw [he]
    exact congrFun (hl i) (Fin.removeNth i v)
  have ht : (fun v ↦ f (Fin.insertNth (0 : Fin (n + 1)) true v)) =
      (fun v ↦ g (Fin.insertNth (0 : Fin (n + 1)) true v)) := by
    apply eq_of_solutions_off_site Q hQ _ (corner true n) _ _ (hf 0 true) (hg 0 true)
    intro v hv
    exact ho _ (fun h ↦ hv ((insert_eq_same_corner_iff 0 true v).mp h))
  funext v
  by_cases hv : v = corner true (n + 1)
  · subst v
    simpa only [insert_corner] using congrFun ht (corner true n)
  · exact ho v hv

/-- Equality of the two natural indicator partition sums for every common boundary and
every assignment of direction parameters. This is a hypothesis, not a supplied model. -/
def PartitionIdentity [Fintype K] (Q : Equation n P K) : Prop :=
  ∀ (p : Fin (n + 1) → P) (b : BoundaryData n K),
    partition Q p b false = partition Q p b true

/-- Local bottom-site uniqueness makes the lower count one. The partition identity then
gives a unique upper center satisfying all upper faces simultaneously. -/
theorem unique_upper_center_of_lower [Fintype K] (Q : Equation n P K)
    (hQ : EverySiteSolvable Q) (hpartition : PartitionIdentity Q)
    (p : Fin (n + 1) → P) (b : BoundaryData n K) (c : K)
    (hc : HalfCompatible Q p b false c) : ∃! d, HalfCompatible Q p b true d := by
  apply (partition_eq_one_iff Q p b true).mp
  rw [← hpartition p b]
  exact (partition_eq_one_iff Q p b false).mpr (lower_center_unique Q hQ p b c hc)

/-- In every positive dimension, unrestricted local single-site solvability and the
indicator partition identity imply full cube consistency for every initial datum.
The intermediate layer is constructed from the data; only then is the partition identity
applied to the resulting boundary. -/
theorem consistent_of_partition [Fintype K] (hn : 0 < n) (Q : Equation n P K)
    (hQ : EverySiteSolvable Q) (hpartition : PartitionIdentity Q) :
    ConsistentOn Q (fun _ _ ↦ True) := by
  intro p a _
  obtain ⟨f, hfa, hfl⟩ := exists_lower_completion hn Q hQ p a
  have hl := halfCompatible_boundaryOf_lower Q p f hfl
  obtain ⟨r, hr, _⟩ := unique_upper_center_of_lower Q hQ hpartition p (boundaryOf f)
    (f (corner false (n + 1))) hl
  let g := fill (boundaryOf f) (f (corner false (n + 1))) r
  have hga : ∀ v : InitialVertex n, g v.val = a v := by
    intro v
    have hv : v.val ≠ corner true (n + 1) := by
      intro he
      have hw := v.property
      rw [he, weight_corner_true] at hw
      omega
    exact (fill_boundaryOf_of_ne_top f r v.val hv).trans (hfa v)
  have hgf : SatisfiesFaces Q p g :=
    (satisfiesFaces_fill_iff Q p (boundaryOf f) _ r).mpr ⟨hl, hr⟩
  refine ⟨g, ⟨hga, hgf⟩, ?_⟩
  intro g' hg'
  exact eq_of_initial_and_faces Q hQ p g' g
    (fun v ↦ (hg'.1 v).trans (hga v).symm) hg'.2 hgf

/-- There are exactly twenty-six prescribed vertices for a four-dimensional equation. -/
theorem initialSite_four_card : Fintype.card (InitialVertex 4) = 26 := by decide

/-- The two-center boundary of the five-cube has exactly thirty sites. -/
theorem boundarySite_four_card : Fintype.card (BoundarySite 4) = 30 := by decide

/-- The intermediate weight-four layer contains exactly five vertices. -/
theorem intermediateSite_four_card :
    Fintype.card {v : Vertex 5 // weight v = 4} = 5 := by decide

/-- The four-dimensional specialization: twenty-six initial values determine a unique
field satisfying all ten oriented four-face equations, under the two explicit hypotheses. -/
theorem consistent_four_of_partition [Fintype K] (Q : Equation 4 P K)
    (hQ : EverySiteSolvable Q) (hpartition : PartitionIdentity Q) :
    ConsistentOn Q (fun _ _ ↦ True) := consistent_of_partition (by decide) Q hQ hpartition

end

end IntegrableSystems.Cube.CountingCompletion
