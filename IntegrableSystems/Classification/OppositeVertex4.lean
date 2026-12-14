module

public import IntegrableSystems.Examples.MixedDifference
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# A bounded four-dimensional opposite-vertex family

This eight-term quadratic ansatz extends the opposite-vertex support of the
three-dimensional bilinear cube equation. It is not the unrestricted multiaffine
ansatz, and no cube symmetry or general BHCC nonexistence is asserted.
The coordinates use the same ordered face insertion as `Cube.SatisfiesFaces`.

Over every field, when the bottom--top coefficient is nonzero, full consistency
on the explicit forward-pivot chart is equivalent to all other coefficients
being zero. Necessity follows from seven actual sparse cube completions;
sufficiency constructs all six outputs and proves uniqueness. The remaining
degenerate equation fails arbitrary-site completion. A generic-point statement
on a smaller chart is a separate theorem, not a consequence asserted here.
-/

@[expose] public section

namespace IntegrableSystems.OppositeVertex4

open Cube

variable {K : Type*}

section Ring

variable [CommRing K]

/-- Binary labels are only notation for genuine indexed cube vertices;
coordinate zero is the least significant bit. -/
def vertex {n : ℕ} (m : ℕ) : Vertex n := fun i ↦ m.testBit i

/-- The eight opposite pairs, represented by the endpoint with last coordinate false. -/
def residual (c : Fin 8 → K) (f : Vertex 4 → K) : K :=
  c 0 * f (vertex 0) * f (vertex 15) + c 1 * f (vertex 1) * f (vertex 14) +
  c 2 * f (vertex 2) * f (vertex 13) + c 3 * f (vertex 3) * f (vertex 12) +
  c 4 * f (vertex 4) * f (vertex 11) + c 5 * f (vertex 5) * f (vertex 10) +
  c 6 * f (vertex 6) * f (vertex 9) + c 7 * f (vertex 7) * f (vertex 8)

/-- The coefficient family placed on all ten oriented four-faces. -/
def equation (c : Fin 8 → K) : Cube.Equation 4 Unit K := fun _ f ↦ residual c f = 0

/-- The six base values used as forward pivots. The coefficient `c 0 ≠ 0`
is a separate hypothesis; this domain does not demand arbitrary-site regularity. -/
def ForwardRegular (_p : Fin 5 → Unit) (a : InitialData 4 K) : Prop :=
  ∀ v : InitialVertex 4, weight v.val ≤ 1 → a v ≠ 0

/-- The base and singleton values are one; two additional prescribed sites are one,
and all remaining prescribed sites are zero. -/
def sparseData (r s : ℕ) : InitialData 4 K := fun v ↦
  if weight v.val ≤ 1 ∨ v.val = vertex r ∨ v.val = vertex s then 1 else 0

/-- Every sparse test datum lies in the full forward-pivot chart. -/
theorem sparseData_regular [Nontrivial K] (r s : ℕ) (p : Fin 5 → Unit) :
    ForwardRegular p (sparseData (K := K) r s) := by
  intro v hv
  simp [sparseData, hv]

/-- Agreement at precisely the twenty-six prescribed sites. -/
def Extends (a : InitialData 4 K) (f : Vertex 5 → K) : Prop :=
  ∀ v : InitialVertex 4, f v.val = a v

/-- Binary label of the ordered face insertion, with no coordinate permutation. -/
def insertedIndex (i : Fin 5) (b : Bool) (m : ℕ) : ℕ :=
  m % 2 ^ i.val + (if b then 2 ^ i.val else 0) +
    m / 2 ^ i.val * 2 ^ (i.val + 1)

/-- The label arithmetic agrees with actual cubical face incidence. -/
theorem insert_vertex (i : Fin 5) (b : Bool) (m : ℕ) (hm : m < 16) :
    Fin.insertNth i b (vertex m) = vertex (insertedIndex i b m) := by
  have h : ∀ (j : Fin 5) (a : Bool) (k : Fin 16),
      Fin.insertNth j a (vertex k.val) = vertex (insertedIndex j a k.val) := by decide
  exact h i b ⟨m, hm⟩

def weightLabel (m : ℕ) : ℕ :=
  if m = 0 then 0 else
  if m = 1 ∨ m = 2 ∨ m = 4 ∨ m = 8 ∨ m = 16 then 1 else
  if m = 3 ∨ m = 5 ∨ m = 6 ∨ m = 9 ∨ m = 10 ∨ m = 12 ∨ m = 17 ∨
      m = 18 ∨ m = 20 ∨ m = 24 then 2 else
  if m = 7 ∨ m = 11 ∨ m = 13 ∨ m = 14 ∨ m = 19 ∨ m = 21 ∨ m = 22 ∨
      m = 25 ∨ m = 26 ∨ m = 28 then 3 else
  if m = 15 ∨ m = 23 ∨ m = 27 ∨ m = 29 ∨ m = 30 then 4 else 5

theorem weight_vertex5 (m : ℕ) (hm : m < 32) :
    weight (vertex (n := 5) m) = weightLabel m := by
  have h : ∀ k : Fin 32, weight (vertex (n := 5) k.val) = weightLabel k.val := by decide
  exact h ⟨m, hm⟩

set_option maxRecDepth 5000 in
theorem vertex5_eq (m n : ℕ) (hm : m < 32) (hn : n < 32) :
    vertex (n := 5) m = vertex n ↔ m = n := by
  have h : ∀ a b : Fin 32, vertex (n := 5) a.val = vertex b.val ↔ a.val = b.val := by decide
  exact h ⟨m, hm⟩ ⟨n, hn⟩

def sparseExtension (r s : ℕ) (f : Vertex 5 → K) : Vertex 5 → K :=
  fun v ↦ if h : weight v < 4 then sparseData r s ⟨v, h⟩ else f v

theorem eq_sparseExtension (r s : ℕ) (f : Vertex 5 → K)
    (hi : Extends (sparseData r s) f) : f = sparseExtension r s f := by
  funext v
  by_cases hv : weight v < 4
  · simpa [sparseExtension, hv] using hi ⟨v, hv⟩
  · simp [sparseExtension, hv]

/-- The seven sparse supports used by the complete forward-chart necessity proof. -/
def probeData (t : Fin 7) : InitialData 4 K :=
  sparseData (![7, 11, 13, 3, 5, 9, 7] t) (![25, 21, 19, 28, 25, 19, 17] t)

end Ring

section Field

variable [Field K]

/-- Two actual upper faces already force the coefficient of the surviving opposite
pair to vanish at this forward-regular datum. No lower-face assumption is needed. -/
theorem sparse_middle_coefficient (c : Fin 8 → K) (f : Vertex 5 → K)
    (hi : Extends (sparseData 7 25) f)
    (hf : SatisfiesFaces (equation c) (fun _ ↦ ()) f) : c 3 = 0 := by
  have h0 := hf 0 true
  have h1 := hf 1 true
  rw [eq_sparseExtension 7 25 f hi] at h0 h1
  norm_num [equation, residual, insert_vertex, insertedIndex, sparseExtension, sparseData,
    weight_vertex5, weightLabel, vertex5_eq, Fin.ofNat_eq_cast] at h0 h1
  norm_num [vertex, funext_iff, Fin.forall_fin_succ,
    Nat.testBit_eq_decide_div_mod_eq] at h0 h1
  rcases h1 with h1 | h1 <;> simpa [h1] using h0

/-- Two actual upper faces already force the coefficient of the surviving opposite
pair to vanish at this forward-regular datum. No lower-face assumption is needed. -/
theorem sparse_middle_five (c : Fin 8 → K) (f : Vertex 5 → K)
    (hi : Extends (sparseData 11 21) f)
    (hf : SatisfiesFaces (equation c) (fun _ ↦ ()) f) : c 5 = 0 := by
  have h0 := hf 0 true
  have h1 := hf 1 true
  rw [eq_sparseExtension 11 21 f hi] at h0 h1
  norm_num [equation, residual, insert_vertex, insertedIndex, sparseExtension, sparseData,
    weight_vertex5, weightLabel, vertex5_eq, Fin.ofNat_eq_cast] at h0 h1
  norm_num [vertex, funext_iff, Fin.forall_fin_succ,
    Nat.testBit_eq_decide_div_mod_eq] at h0 h1
  rcases h1 with h1 | h1 <;> simpa [h1] using h0

/-- Two actual upper faces already force the coefficient of the surviving opposite
pair to vanish at this forward-regular datum. No lower-face assumption is needed. -/
theorem sparse_middle_six (c : Fin 8 → K) (f : Vertex 5 → K)
    (hi : Extends (sparseData 13 19) f)
    (hf : SatisfiesFaces (equation c) (fun _ ↦ ()) f) : c 6 = 0 := by
  have h0 := hf 0 true
  have h1 := hf 1 true
  rw [eq_sparseExtension 13 19 f hi] at h0 h1
  norm_num [equation, residual, insert_vertex, insertedIndex, sparseExtension, sparseData,
    weight_vertex5, weightLabel, vertex5_eq, Fin.ofNat_eq_cast] at h0 h1
  norm_num [vertex, funext_iff, Fin.forall_fin_succ,
    Nat.testBit_eq_decide_div_mod_eq] at h0 h1
  rcases h1 with h1 | h1 <;> simpa [h1] using h0

/-- The first square certificate uses one actual lower face and two upper faces. -/
theorem sparse_first_coefficient (c : Fin 8 → K) (f : Vertex 5 → K)
    (hi : Extends (sparseData 3 28) f)
    (hf : SatisfiesFaces (equation c) (fun _ ↦ ()) f) : c 1 = 0 := by
  have hl := hf 1 false
  have h0 := hf 0 true
  have h2 := hf 2 true
  rw [eq_sparseExtension 3 28 f hi] at hl h0 h2
  norm_num [equation, residual, insert_vertex, insertedIndex, sparseExtension, sparseData,
    weight_vertex5, weightLabel, vertex5_eq, Fin.ofNat_eq_cast] at hl h0 h2
  norm_num [vertex, funext_iff, Fin.forall_fin_succ,
    Nat.testBit_eq_decide_div_mod_eq] at hl h0 h2
  rcases h2 with ha | hz
  · simpa [ha] using hl
  · have hy : c 1 * f (vertex 29) = 0 := by simpa [hz] using h0
    have hb : c 1 * c 1 = 0 := by linear_combination c 1 * hl - c 0 * hy
    exact (mul_eq_zero.mp hb).elim id id

/-- The second square certificate uses one actual lower face and two upper faces. -/
theorem sparse_second_coefficient (c : Fin 8 → K) (f : Vertex 5 → K)
    (hi : Extends (sparseData 5 25) f)
    (hf : SatisfiesFaces (equation c) (fun _ ↦ ()) f) : c 2 = 0 := by
  have hl := hf 2 false
  have h0 := hf 0 true
  have h2 := hf 1 true
  rw [eq_sparseExtension 5 25 f hi] at hl h0 h2
  norm_num [equation, residual, insert_vertex, insertedIndex, sparseExtension, sparseData,
    weight_vertex5, weightLabel, vertex5_eq, Fin.ofNat_eq_cast] at hl h0 h2
  norm_num [vertex, funext_iff, Fin.forall_fin_succ,
    Nat.testBit_eq_decide_div_mod_eq] at hl h0 h2
  rcases h2 with ha | hz
  · simpa [ha] using hl
  · have hy : c 2 * f (vertex 27) = 0 := by simpa [hz] using h0
    have hb : c 2 * c 2 = 0 := by linear_combination c 2 * hl - c 0 * hy
    exact (mul_eq_zero.mp hb).elim id id

/-- The fourth square certificate uses one actual lower face and two upper faces. -/
theorem sparse_fourth_coefficient (c : Fin 8 → K) (f : Vertex 5 → K)
    (hi : Extends (sparseData 9 19) f)
    (hf : SatisfiesFaces (equation c) (fun _ ↦ ()) f) : c 4 = 0 := by
  have hl := hf 3 false
  have h0 := hf 0 true
  have h2 := hf 2 true
  rw [eq_sparseExtension 9 19 f hi] at hl h0 h2
  norm_num [equation, residual, insert_vertex, insertedIndex, sparseExtension, sparseData,
    weight_vertex5, weightLabel, vertex5_eq, Fin.ofNat_eq_cast] at hl h0 h2
  norm_num [vertex, funext_iff, Fin.forall_fin_succ,
    Nat.testBit_eq_decide_div_mod_eq] at hl h0 h2
  rcases h2 with ha | hz
  · simpa [ha] using hl
  · have hy : c 4 * f (vertex 23) = 0 := by simpa [hz] using h0
    have hb : c 4 * c 4 = 0 := by linear_combination c 4 * hl - c 0 * hy
    exact (mul_eq_zero.mp hb).elim id id

/-- The seventh square certificate uses one actual lower face and two upper faces. -/
theorem sparse_seventh_coefficient (c : Fin 8 → K) (f : Vertex 5 → K)
    (hi : Extends (sparseData 7 17) f)
    (hf : SatisfiesFaces (equation c) (fun _ ↦ ()) f) : c 7 = 0 := by
  have hl := hf 4 false
  have h0 := hf 0 true
  have h2 := hf 3 true
  rw [eq_sparseExtension 7 17 f hi] at hl h0 h2
  norm_num [equation, residual, insert_vertex, insertedIndex, sparseExtension, sparseData,
    weight_vertex5, weightLabel, vertex5_eq, Fin.ofNat_eq_cast] at hl h0 h2
  norm_num [vertex, funext_iff, Fin.forall_fin_succ,
    Nat.testBit_eq_decide_div_mod_eq] at hl h0 h2
  rcases h2 with ha | hz
  · simpa [ha] using hl
  · have hy : c 7 * f (vertex 15) = 0 := by simpa [hz] using h0
    have hb : c 7 * c 7 = 0 := by linear_combination c 7 * hl - c 0 * hy
    exact (mul_eq_zero.mp hb).elim id id

/-- Nonzero middle coefficient excludes any full all-face completion, even before
one requires the lower-face equations or any additional regularity. -/
theorem sparse_no_completion (c : Fin 8 → K) (hc : c 3 ≠ 0) :
    ¬ ∃ f : Vertex 5 → K, Extends (sparseData 7 25) f ∧
      SatisfiesFaces (equation c) (fun _ ↦ ()) f := by
  rintro ⟨f, hi, hf⟩
  exact hc (sparse_middle_coefficient c f hi hf)

/-- Alternating parity on one representative of each opposite pair. -/
def alternating : Fin 8 → K := ![1, -1, -1, 1, -1, 1, 1, -1]

/-- The literal alternating eight-term 4D equation fails full cube consistency
on the stated forward chart. This theorem does not identify that chart with
an arbitrary smaller generic domain. -/
theorem alternating_not_consistent :
    ¬ Cube.ConsistentOn (equation (alternating : Fin 8 → K)) ForwardRegular := by
  intro h
  obtain ⟨f, hf, _⟩ := h (fun _ ↦ ()) (sparseData 7 25) (sparseData_regular 7 25 _)
  exact sparse_no_completion alternating (by simp [alternating]) ⟨f, hf⟩

/-- Only seven prescribed datasets are needed to force all non-base coefficients
zero; the assertion requires existence of genuine full-face completions. -/
theorem coefficients_zero_of_probes (c : Fin 8 → K)
    (h : ∀ t : Fin 7, ∃ f : Vertex 5 → K, Extends (probeData t) f ∧
      SatisfiesFaces (equation c) (fun _ ↦ ()) f) : ∀ i : Fin 8, i ≠ 0 → c i = 0 := by
  obtain ⟨f0, hi0, hf0⟩ := h 0
  obtain ⟨f1, hi1, hf1⟩ := h 1
  obtain ⟨f2, hi2, hf2⟩ := h 2
  obtain ⟨f3, hi3, hf3⟩ := h 3
  obtain ⟨f4, hi4, hf4⟩ := h 4
  obtain ⟨f5, hi5, hf5⟩ := h 5
  obtain ⟨f6, hi6, hf6⟩ := h 6
  have h3 := sparse_middle_coefficient c f0 hi0 hf0
  have h5 := sparse_middle_five c f1 hi1 hf1
  have h6 := sparse_middle_six c f2 hi2 hf2
  have h1 := sparse_first_coefficient c f3 hi3 hf3
  have h2 := sparse_second_coefficient c f4 hi4 hf4
  have h4 := sparse_fourth_coefficient c f5 hi5 hf5
  have h7 := sparse_seventh_coefficient c f6 hi6 hf6
  intro i hi
  fin_cases i <;> simp_all

/-- Necessity for the entire explicit forward chart, with no assumption that
its special sparse members are arbitrary-site regular. -/
theorem coefficients_zero_of_consistent (c : Fin 8 → K)
    (h : Cube.ConsistentOn (equation c) ForwardRegular) :
    ∀ i : Fin 8, i ≠ 0 → c i = 0 := by
  apply coefficients_zero_of_probes c
  intro t
  obtain ⟨f, hf, _⟩ := h (fun _ ↦ ()) (probeData t) (sparseData_regular _ _ _)
  exact ⟨f, hf⟩

/-- In the sole remaining coefficient pattern, the equation sees only the two
opposite endpoint values. -/
theorem residual_of_other_zero (c : Fin 8 → K) (hc : ∀ i : Fin 8, i ≠ 0 → c i = 0)
    (f : Vertex 4 → K) : residual c f = c 0 * f (vertex 0) * f (vertex 15) := by
  simp [residual, hc]

/-- The degenerate member completes the five weight-four sites and final top by zero. -/
def zeroCompletion (a : InitialData 4 K) : Vertex 5 → K :=
  fun v ↦ if hv : weight v < 4 then a ⟨v, hv⟩ else 0

/-- The degenerate candidate preserves all twenty-six freely prescribed values. -/
theorem zeroCompletion_initial (a : InitialData 4 K) : Extends a (zeroCompletion a) := by
  intro v
  simp [zeroCompletion, v.property]

/-- Every placed face is satisfied by the actual zero-filled completion. -/
theorem zeroCompletion_faces (c : Fin 8 → K) (hc : ∀ i : Fin 8, i ≠ 0 → c i = 0)
    (p : Fin 5 → Unit) (a : InitialData 4 K) :
    SatisfiesFaces (equation c) p (zeroCompletion a) := by
  intro i b
  change residual c (fun v ↦ zeroCompletion a (Fin.insertNth i b v)) = 0
  rw [residual_of_other_zero c hc]
  have hw : ¬ weight (Fin.insertNth i b (vertex (n := 4) 15)) < 4 := by
    rw [MixedDifference.weight_insertNth]
    have h4 : weight (vertex (n := 4) 15) = 4 := by decide
    rw [h4]
    cases b <;> decide
  simp [zeroCompletion, hw]

/-- On the stated forward chart every full solution of the degenerate member
has exactly those six zero outputs. -/
theorem eq_zeroCompletion (c : Fin 8 → K) (hc0 : c 0 ≠ 0)
    (hc : ∀ i : Fin 8, i ≠ 0 → c i = 0) (p : Fin 5 → Unit)
    (a : InitialData 4 K) (ha : ForwardRegular p a) (f : Vertex 5 → K)
    (hi : Extends a f) (hf : SatisfiesFaces (equation c) p f) : f = zeroCompletion a := by
  have hbase (m : ℕ) (hm : weight (vertex (n := 5) m) ≤ 1) : f (vertex m) ≠ 0 := by
    have hm4 : weight (vertex (n := 5) m) < 4 := by omega
    rw [hi ⟨vertex m, hm4⟩]
    exact ha ⟨vertex m, hm4⟩ hm
  have hl (i : Fin 5) : f (Fin.insertNth i false (vertex (n := 4) 15)) = 0 := by
    have h := hf i false
    change residual c (fun v ↦ f (Fin.insertNth i false v)) = 0 at h
    rw [residual_of_other_zero c hc] at h
    have hb : Fin.insertNth i false (vertex (n := 4) 0) = vertex 0 := by
      fin_cases i <;> decide
    rw [hb] at h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hc0 (hbase 0 (by decide)))
  have h15 : f (vertex 15) = 0 := by
    have he : Fin.insertNth (4 : Fin 5) false (vertex (n := 4) 15) = vertex 15 := by decide
    simpa only [he] using hl 4
  have h23 : f (vertex 23) = 0 := by
    have he : Fin.insertNth (3 : Fin 5) false (vertex (n := 4) 15) = vertex 23 := by decide
    simpa only [he] using hl 3
  have h27 : f (vertex 27) = 0 := by
    have he : Fin.insertNth (2 : Fin 5) false (vertex (n := 4) 15) = vertex 27 := by decide
    simpa only [he] using hl 2
  have h29 : f (vertex 29) = 0 := by
    have he : Fin.insertNth (1 : Fin 5) false (vertex (n := 4) 15) = vertex 29 := by decide
    simpa only [he] using hl 1
  have h30 : f (vertex 30) = 0 := by
    have he : Fin.insertNth (0 : Fin 5) false (vertex (n := 4) 15) = vertex 30 := by decide
    simpa only [he] using hl 0
  have h31 : f (vertex 31) = 0 := by
    have h := hf 0 true
    change residual c (fun v ↦ f (Fin.insertNth 0 true v)) = 0 at h
    rw [residual_of_other_zero c hc] at h
    have hb : Fin.insertNth (0 : Fin 5) true (vertex (n := 4) 0) = vertex 1 := by decide
    have ht : Fin.insertNth (0 : Fin 5) true (vertex (n := 4) 15) = vertex 31 := by decide
    rw [hb, ht] at h
    exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero hc0 (hbase 1 (by decide)))
  funext v
  by_cases hv : weight v < 4
  · simpa [zeroCompletion, hv] using hi ⟨v, hv⟩
  · rw [zeroCompletion, dite_eq_right hv]
    have he : ∀ v : Vertex 5, ∃ m : Fin 32, v = vertex m.val := by decide
    obtain ⟨m, rfl⟩ := he v
    fin_cases m <;> first | exact False.elim (hv (by decide)) | assumption

/-- Exact classification on the entire explicit forward chart, over every field.
It classifies this eight-term family only; it makes no assertion about an arbitrary
smaller chart or about the unrestricted 4D multiaffine ansatz. -/
theorem consistent_iff_degenerate (c : Fin 8 → K) (hc0 : c 0 ≠ 0) :
    Cube.ConsistentOn (equation c) ForwardRegular ↔ ∀ i : Fin 8, i ≠ 0 → c i = 0 := by
  constructor
  · exact coefficients_zero_of_consistent c
  · intro hc p a ha
    refine ⟨zeroCompletion a, ⟨zeroCompletion_initial a, zeroCompletion_faces c hc p a⟩, ?_⟩
    intro f hf
    exact eq_zeroCompletion c hc0 hc p a ha f hf.1 hf.2

/-- The sole forward-consistent normalized member cannot solve for an arbitrary
missing non-endpoint: prescribing all other fields to one leaves the residual
`c 0`, independently of the missing value. -/
theorem degenerate_no_single_site_completion (c : Fin 8 → K) (hc0 : c 0 ≠ 0)
    (hc : ∀ i : Fin 8, i ≠ 0 → c i = 0) :
    ¬ ∃ y : K, equation c (fun _ ↦ ())
      (SingleSite.fill (fun _ : SingleSite.InputSite (vertex (n := 4) 1) ↦ 1) y) := by
  rintro ⟨y, hy⟩
  change residual c _ = 0 at hy
  rw [residual_of_other_zero c hc] at hy
  have h01 : vertex (n := 4) 0 ≠ vertex 1 := by decide
  have h151 : vertex (n := 4) 15 ≠ vertex 1 := by decide
  simp [SingleSite.fill, h01, h151] at hy
  exact hc0 hy

/-- When all coefficients vanish, every prescribed field has two different
full-face completions. This includes generic inputs over any extension field. -/
theorem zero_coefficients_multiple_completions (c : Fin 8 → K)
    (hc : ∀ i, c i = 0) (p : Fin 5 → Unit) (a : InitialData 4 K) :
    ∃ f g : Vertex 5 → K, f ≠ g ∧
      (Extends a f ∧ SatisfiesFaces (equation c) p f) ∧
      (Extends a g ∧ SatisfiesFaces (equation c) p g) := by
  let g := Function.update (zeroCompletion a) (vertex 31) 1
  have hz : ¬ weight (vertex (n := 5) 31) < 4 := by decide
  have hg : Extends a g := by
    intro v
    have hv : v.val ≠ vertex 31 := by
      intro he
      exact hz (he ▸ v.property)
    simp only [g, Function.update_of_ne hv]
    exact zeroCompletion_initial a v
  have hfaces (f : Vertex 5 → K) : SatisfiesFaces (equation c) p f := by
    intro i b
    simp [equation, residual, hc]
  refine ⟨zeroCompletion a, g, ?_, ⟨zeroCompletion_initial a, hfaces _⟩, ⟨hg, hfaces _⟩⟩
  intro he
  have ht := congrFun he (vertex 31)
  simp [g, zeroCompletion, hz] at ht

/-- The all-zero relation never has unique full-cube completion, even at a
single prescribed datum; the failure is uniqueness rather than existence. -/
theorem zero_coefficients_not_unique (c : Fin 8 → K) (hc : ∀ i, c i = 0)
    (p : Fin 5 → Unit) (a : InitialData 4 K) :
    ¬ ∃! f : Vertex 5 → K, Extends a f ∧ SatisfiesFaces (equation c) p f := by
  rintro ⟨f, _, hu⟩
  obtain ⟨g, h, hne, hg, hh⟩ := zero_coefficients_multiple_completions c hc p a
  exact hne ((hu g hg).trans (hu h hh).symm)

/-- Full forward-chart consistency requires a nonzero bottom--top coefficient.
The domain is nonempty independently of the coefficients. -/
theorem base_coefficient_ne_zero_of_consistent (c : Fin 8 → K)
    (h : Cube.ConsistentOn (equation c) ForwardRegular) : c 0 ≠ 0 := by
  intro hc0
  have ho := coefficients_zero_of_consistent c h
  have hc : ∀ i, c i = 0 := by
    intro i
    by_cases hi : i = 0
    · simpa [hi] using hc0
    · exact ho i hi
  exact zero_coefficients_not_unique c hc (fun _ ↦ ()) (sparseData 0 0)
    (h (fun _ ↦ ()) (sparseData 0 0) (sparseData_regular 0 0 _))

/-- Unconditional coefficient classification on the entire forward chart:
the bottom--top coefficient is nonzero and every other coefficient vanishes. -/
theorem consistent_iff (c : Fin 8 → K) :
    Cube.ConsistentOn (equation c) ForwardRegular ↔
      c 0 ≠ 0 ∧ ∀ i : Fin 8, i ≠ 0 → c i = 0 := by
  constructor
  · intro h
    exact ⟨base_coefficient_ne_zero_of_consistent c h, coefficients_zero_of_consistent c h⟩
  · rintro ⟨hc0, hc⟩
    exact (consistent_iff_degenerate c hc0).mpr hc

end Field

end IntegrableSystems.OppositeVertex4
