module

public import IntegrableSystems.BHCC.PfaffianPair4
public import IntegrableSystems.Classification.LinearAugmentedConsistency

/-!
# S2-B8: packet lift of two forward-chart classifications to `Consistent5`

The Track B exclusions B1 (autonomous opposite-vertex family) and B2 (pair-plus-linear family)
were proved for the forward-chart consistency predicates of their own files. The owner
specification uses `Consistent5`: unique completion on a nonempty principal open set of data.
Under `Consistent5`, every forward-regular datum agrees (the packet bridge
`not_consistent5_of_regular_disagree4`); for both families every datum of the old chart is
forward-regular, so the old classifications apply.

* `agree4_of_consistent5`, `consistentOn_of_consistent5`: the bridge;
* `basePoly4`, `eval_basePoly4_ne_zero_iff`: the old chart is a principal open set;
* `lower4_vertex_zero`, `upper4_vertex_zero`, `forwardRegular4_of_base`: the base chart is
  forward-regular for any `Q` with slope `c₀ f(vertex 0)`, `c₀ ≠ 0`;
* `consistent5_oppositeVertex4_iff`: B1 autonomous on the 5-cube;
* `consistent5_linearAugmented_iff`, `not_consistent5_linearAugmented`: B2, branch `d₁₅ = 0`,
  `c₀ ≠ 0`, on the 5-cube.

Scope: these two autonomous families only. The B2 branches `d₁₅ ≠ 0` and `c₀ = 0` and the
direction-dependent B1 strata are not decided; this is not a BHCC nonexistence statement
beyond these families.
-/

@[expose] public section

namespace IntegrableSystems.BHCC

open Function MvPolynomial

variable {K : Type*} [Field K]

/-! ## The bridge -/

/-- **Consistency forces agreement at forward-regular data**: over an infinite field, a
multiaffine `Consistent5` equation agrees at every forward-regular datum. -/
theorem agree4_of_consistent5 [Infinite K] {Q : (Cube.Vertex 4 → K) → K} (hQ : MultiAffine4 Q)
    (hc : Consistent5 Q) {a : Cube.InitialData 4 K} (ha : ForwardRegular4 Q a) : Agree4 Q a := by
  by_contra h
  exact not_consistent5_of_regular_disagree4 hQ ha h hc

/-- **Consistency on any forward-regular chart**: over an infinite field, a multiaffine
`Consistent5` equation is consistent on every set of forward-regular data. -/
theorem consistentOn_of_consistent5 [Infinite K] {Q : (Cube.Vertex 4 → K) → K}
    (hQ : MultiAffine4 Q) (hc : Consistent5 Q) {D : Cube.InitialData 4 K → Prop}
    (hD : ∀ a, D a → ForwardRegular4 Q a) :
    Cube.ConsistentOn (equation Q) (fun _ a ↦ D a) := by
  intro p a ha
  exact consistentOn_forwardRegular4 hQ p a ⟨hD a ha, agree4_of_consistent5 hQ hc (hD a ha)⟩

/-! ## The base chart -/

/-- The product of the initial variables of weight at most one: its non-vanishing set is the
forward chart of the B1/B2 files. -/
noncomputable def basePoly4 : MvPolynomial (Cube.InitialVertex 4) K :=
  ∏ v ∈ Finset.univ.filter (fun v : Cube.InitialVertex 4 ↦ Cube.weight v.val ≤ 1), X v

/-- The base polynomial is nonzero at a datum iff the datum lies in the old forward chart. -/
theorem eval_basePoly4_ne_zero_iff (p : Fin 5 → Unit) (a : Cube.InitialData 4 K) :
    eval a (basePoly4 (K := K)) ≠ 0 ↔ OppositeVertex4.ForwardRegular p a := by
  rw [basePoly4, map_prod, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, eval_X]
  rfl

/-- The constant datum `1` lies in the base chart. -/
theorem eval_basePoly4_one : eval (fun _ ↦ (1 : K)) (basePoly4 (K := K)) ≠ 0 :=
  (eval_basePoly4_ne_zero_iff (fun _ ↦ ()) _).mpr fun _ _ ↦ one_ne_zero

/-- The base vertex of every lower face is the global base, a prescribed site of weight
`≤ 1`. -/
theorem lower4_vertex_zero (a : Cube.InitialData 4 K) (j : Fin 5) :
    ∃ v : Cube.InitialVertex 4, Cube.weight v.val ≤ 1 ∧
      lower4 a j (OppositeVertex4.vertex 0) = a v := by
  have hw : Cube.weight (Fin.insertNth j false (OppositeVertex4.vertex (n := 4) 0) :
      Cube.Vertex 5) ≤ 1 := by revert j; decide
  exact ⟨⟨Fin.insertNth j false (OppositeVertex4.vertex 0), by omega⟩, hw,
    by simp only [lower4, ext0, (by omega : Cube.weight (Fin.insertNth j false
      (OppositeVertex4.vertex (n := 4) 0) : Cube.Vertex 5) < 4), dite_true]⟩

/-- The base vertex of every upper face is a singleton, a prescribed site of weight `≤ 1`. -/
theorem upper4_vertex_zero (Q : (Cube.Vertex 4 → K) → K) (a : Cube.InitialData 4 K)
    (i : Fin 5) :
    ∃ v : Cube.InitialVertex 4, Cube.weight v.val ≤ 1 ∧
      upper4 Q a i (OppositeVertex4.vertex 0) = a v := by
  have hw : Cube.weight (Fin.insertNth i true (OppositeVertex4.vertex (n := 4) 0) :
      Cube.Vertex 5) ≤ 1 := by revert i; decide
  exact ⟨⟨Fin.insertNth i true (OppositeVertex4.vertex 0), by omega⟩, hw,
    by simp only [upper4, ext1, (by omega : Cube.weight (Fin.insertNth i true
      (OppositeVertex4.vertex (n := 4) 0) : Cube.Vertex 5) < 4), dite_true]⟩

/-- **The base chart is forward-regular** for any `Q` whose top slope is `c₀ f(vertex 0)`
with `c₀ ≠ 0`. -/
theorem forwardRegular4_of_base {Q : (Cube.Vertex 4 → K) → K} {c₀ : K} (hc₀ : c₀ ≠ 0)
    (hslope : ∀ f, slope4 Q f = c₀ * f (OppositeVertex4.vertex 0)) {p : Fin 5 → Unit}
    {a : Cube.InitialData 4 K} (ha : OppositeVertex4.ForwardRegular p a) :
    ForwardRegular4 Q a := by
  refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨v, hv, he⟩ := lower4_vertex_zero a j
    rw [hslope, he]
    exact mul_ne_zero hc₀ (ha v hv)
  · obtain ⟨v, hv, he⟩ := upper4_vertex_zero Q a i
    rw [hslope, he]
    exact mul_ne_zero hc₀ (ha v hv)

/-! ## The opposite-vertex family (B1, autonomous) -/

/-- The opposite-vertex residual is multiaffine: every vertex occurs in exactly one product. -/
theorem multiAffine4_oppositeVertex4 (c : Fin 8 → K) :
    MultiAffine4 (OppositeVertex4.residual c) := by
  intro f v y
  obtain ⟨m, rfl⟩ := exists_vertex4 v
  simp only [OppositeVertex4.residual, update_apply]
  fin_cases m <;> simp [vertex4_eq] <;> ring

/-- The top slope of the opposite-vertex residual is `c₀ f(vertex 0)`. -/
theorem slope4_oppositeVertex4 (c : Fin 8 → K) (f : Cube.Vertex 4 → K) :
    slope4 (OppositeVertex4.residual c) f = c 0 * f (OppositeVertex4.vertex 0) := by
  rw [slope4, top4V_eq_vertex]
  simp only [OppositeVertex4.residual, update_apply]
  simp [vertex4_eq]

/-- **B1 autonomous on the 5-cube**: over an infinite field, the opposite-vertex family is
`Consistent5` iff `c₀ ≠ 0` and every other coefficient vanishes. Scope: this family only. -/
theorem consistent5_oppositeVertex4_iff [Infinite K] (c : Fin 8 → K) :
    Consistent5 (OppositeVertex4.residual c) ↔ c 0 ≠ 0 ∧ ∀ i : Fin 8, i ≠ 0 → c i = 0 := by
  have hQ := multiAffine4_oppositeVertex4 c
  constructor
  · intro hc
    have hc0 : c 0 ≠ 0 := by
      intro h0
      obtain ⟨f, hf⟩ := exists_slope4_ne_zero_of_consistent5 hQ hc
      rw [slope4_oppositeVertex4, h0, zero_mul] at hf
      exact hf rfl
    refine (OppositeVertex4.consistent_iff c).mp ?_
    have h := consistentOn_of_consistent5 hQ hc
      (D := OppositeVertex4.ForwardRegular (fun _ ↦ ()))
      (fun a ha ↦ forwardRegular4_of_base hc0 (slope4_oppositeVertex4 c) ha)
    exact fun p a ha ↦ h p a ha
  · intro h
    refine ⟨basePoly4, ⟨_, eval_basePoly4_one⟩, fun p a ha ↦ ?_⟩
    exact (OppositeVertex4.consistent_iff c).mpr h p a
      ((eval_basePoly4_ne_zero_iff p a).mp ha)

/-! ## The pair-plus-linear family (B2, branch `d₁₅ = 0`) -/

/-- The pair-plus-linear residual is multiaffine: one product of two distinct vertices plus
an affine part. -/
theorem multiAffine4_linearAugmented (c₀ : K) (d : Cube.Vertex 4 → K) :
    MultiAffine4 (LinearAugmentedPair.residual c₀ d) := by
  intro f v y
  obtain ⟨m, rfl⟩ := exists_vertex4 v
  simp only [LinearAugmentedPair.residual, LinearAugmentedConsistency.sum_vertex4,
    Finset.sum_range_succ, Finset.sum_range_zero, update_apply]
  fin_cases m <;> simp [vertex4_eq] <;> ring

/-- The top slope of the pair-plus-linear residual is `c₀ f(vertex 0) + d₁₅`. -/
theorem slope4_linearAugmented (c₀ : K) (d : Cube.Vertex 4 → K) (f : Cube.Vertex 4 → K) :
    slope4 (LinearAugmentedPair.residual c₀ d) f =
      c₀ * f (OppositeVertex4.vertex 0) + d (OppositeVertex4.vertex 15) := by
  rw [slope4, top4V_eq_vertex, LinearAugmentedConsistency.residual_vertex15,
    LinearAugmentedConsistency.residual_vertex15]
  ring

/-- The two consistency notions agree on the base chart: `ConsistentOn` of the face equation
on the old chart is `LinearAugmentedConsistency.Consistent`. -/
theorem linearAugmented_consistent_of_consistentOn (c₀ : K) (d : Cube.Vertex 4 → K) :
    Cube.ConsistentOn (equation (LinearAugmentedPair.residual c₀ d))
        (fun _ a ↦ OppositeVertex4.ForwardRegular (fun _ ↦ ()) a) ↔
      LinearAugmentedConsistency.Consistent c₀ d := by
  constructor
  · intro h a ha
    exact h (fun _ ↦ ()) a ha
  · intro h p a ha
    exact h a ha

/-- **B2, `d₁₅ = 0`, on the 5-cube**: over an infinite field, with `c₀ ≠ 0` and `d₁₅ = 0`,
the pair-plus-linear family is `Consistent5` iff every linear coefficient other than `d₀`
vanishes. Scope: this branch only; `d₁₅ ≠ 0` and `c₀ = 0` are not decided here. -/
theorem consistent5_linearAugmented_iff [Infinite K] (c₀ : K) (d : Cube.Vertex 4 → K)
    (hc₀ : c₀ ≠ 0) (hd15 : d (OppositeVertex4.vertex 15) = 0) :
    Consistent5 (LinearAugmentedPair.residual c₀ d) ↔
      ∀ m, m ≠ OppositeVertex4.vertex 0 → d m = 0 := by
  have hK : ∃ b : K, b ≠ 0 ∧ b ≠ 1 := by
    classical
    obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset K)
    exact ⟨b, fun h ↦ hb (by simp [h]), fun h ↦ hb (by simp [h])⟩
  have hQ := multiAffine4_linearAugmented c₀ d
  have hslope : ∀ f, slope4 (LinearAugmentedPair.residual c₀ d) f =
      c₀ * f (OppositeVertex4.vertex 0) := fun f ↦ by
    rw [slope4_linearAugmented, hd15, add_zero]
  constructor
  · intro hc
    refine (LinearAugmentedConsistency.consistent_iff c₀ d hc₀ hK).mp ?_
    exact (linearAugmented_consistent_of_consistentOn c₀ d).mp
      (consistentOn_of_consistent5 hQ hc (fun a ha ↦ forwardRegular4_of_base hc₀ hslope ha))
  · intro h
    have hcons := (linearAugmented_consistent_of_consistentOn c₀ d).mpr
      ((LinearAugmentedConsistency.consistent_iff c₀ d hc₀ hK).mpr h)
    refine ⟨basePoly4, ⟨_, eval_basePoly4_one⟩, fun p a ha ↦ ?_⟩
    exact hcons p a ((eval_basePoly4_ne_zero_iff p a).mp ha)

/-- **B2 exclusion on the 5-cube**: over an infinite field, with `c₀ ≠ 0` and `d₁₅ = 0`, a
nonzero linear coefficient away from the base vertex excludes `Consistent5`. -/
theorem not_consistent5_linearAugmented [Infinite K] (c₀ : K) (d : Cube.Vertex 4 → K)
    (hc₀ : c₀ ≠ 0) (hd15 : d (OppositeVertex4.vertex 15) = 0) {m : Cube.Vertex 4}
    (hm : m ≠ OppositeVertex4.vertex 0) (hdm : d m ≠ 0) :
    ¬ Consistent5 (LinearAugmentedPair.residual c₀ d) :=
  fun h ↦ hdm ((consistent5_linearAugmented_iff c₀ d hc₀ hd15).mp h m hm)

end IntegrableSystems.BHCC
