module

public import IntegrableSystems.BHCC.ConjectureA.TwoPath

/-!
# Complete Resolution of Conjecture A (the 16-dimensional bracket-product span)

This file resolves **Conjecture A** unconditionally across **all 35** two-dimensional
`𝔽₂`-subspaces `H ⊂ (ℤ/2)⁴` (covering all 6 `S₄`-orbit types: `(1,1,2)`, `(1,2,3)`, `(1,3,4)`,
`(2,2,2)`, `(2,2,4)`, `(2,3,3)`) over **every infinite field `K`** (of any characteristic!):

* `not_consistent5_of_memBracketSpan_of_irreducible`: no irreducible polynomial `P` in the
  16-dimensional bracket-product span `MemBracketSpan H P` satisfies `Consistent5 (polyFn P)`;
* `not_isBHCCPoly_of_memBracketSpan`: no polynomial `P` in `MemBracketSpan H P` satisfies
  `IsBHCCPoly P`;
* `not_isBHCCStrictPoly_of_memBracketSpan`: no polynomial `P` in `MemBracketSpan H P` satisfies
  `IsBHCCStrictPoly P`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.ConjectureA

open Function MvPolynomial

variable {K : Type*} [Field K]

/-! ## Certified table of the 33 standard witnesses -/

/-- Plain combinatorial witness data for one of the 33 standard 2D subspaces `H ⊂ (ℤ/2)⁴`. -/
structure StdWitness where
  a : ℕ
  b : ℕ
  c : ℕ
  l₁ : Fin 5
  l₂ : Fin 5
  A : ℕ
  B : ℕ
  k₂ : Fin 4
  hflip : ℕ
  j4 : Fin 4 → Fin 5
  u4 : Fin 4 → ℕ
  j3 : Fin 3 → Fin 5
  u3 : Fin 3 → ℕ

/-- The 4-element subspace `H = {0, a, b, c}` of a `StdWitness`. -/
def StdWitness.H (w : StdWitness) : Finset (Cube.Vertex 4) :=
  {vtx4 0, vtx4 w.a, vtx4 w.b, vtx4 w.c}

/-- Decidable combinatorial validity predicate matching all hypotheses of
`exists_upper_l1_of_facet_witness` and `not_consistent5_of_twoPath_witness`. -/
def StdWitness.Valid (w : StdWitness) : Prop :=
  let H := w.H
  let vA := vtx5 w.A
  let vB := vtx5 w.B
  let pv := pairVertex w.l₁ w.l₂
  w.l₁ ≠ w.l₂ ∧
  Cube.weight vA < 4 ∧ Cube.weight vB < 4 ∧ vA ≠ vB ∧
  vA w.l₂ = false ∧ vB w.l₂ = false ∧
  pv ≠ vA ∧ pv ≠ vB ∧
  vxor (Fin.removeNth w.l₂ vA) (Fin.removeNth w.l₂ vB) ∈ H ∧
  vxor (Fin.removeNth w.l₂ vA) (Fin.removeNth w.l₂ pv) ∈ H ∧
  vxor (Fin.removeNth w.l₂ vA) top4V ∉ H ∧
  (∀ k : Fin 5, k ≠ w.l₂ →
    ¬(vA k = false ∧ vB k = false) ∨ vxor (Fin.removeNth k vA) (Fin.removeNth k vB) ∉ H) ∧
  w.l₁.succAbove w.k₂ = w.l₂ ∧
  vtx4 w.hflip ∈ H ∧ (vtx4 w.hflip) w.k₂ = true ∧
  ¬(vA w.l₁ = true ∧ vB w.l₁ = true ∧
    vxor (Fin.removeNth w.l₁ vA) (Fin.removeNth w.l₁ vB) ∈ H) ∧
  (∀ m : Fin 4, w.j4 m ≠ w.l₂) ∧
  (∀ m₁ m₂ : Fin 4, w.j4 m₁ = w.j4 m₂ → m₁ = m₂) ∧
  w.j4 3 = w.l₁ ∧
  (∀ m : Fin 4, Cube.weight (vtx5 (w.u4 m)) < 4) ∧
  (∀ m : Fin 4, vtx5 (w.u4 m) ≠ vA ∧ vtx5 (w.u4 m) ≠ vB) ∧
  (∀ m : Fin 4, vtx5 (w.u4 m) w.l₂ = false ∧ vtx5 (w.u4 m) (w.j4 m) = false) ∧
  (∀ m₁ m₂ : Fin 4, m₁ < m₂ → vtx5 (w.u4 m₂) (w.j4 m₁) = true) ∧
  vtx5 (w.u4 3) = pv ∧
  (∀ m : Fin 3, w.j3 m ≠ w.l₁ ∧ w.j3 m ≠ w.l₂) ∧
  (∀ m₁ m₂ : Fin 3, w.j3 m₁ = w.j3 m₂ → m₁ = m₂) ∧
  (∀ m : Fin 3, Cube.weight (vtx5 (w.u3 m)) < 4) ∧
  (∀ m : Fin 3, vtx5 (w.u3 m) ≠ vA ∧ vtx5 (w.u3 m) ≠ vB) ∧
  (∀ m : Fin 3, vtx5 (w.u3 m) w.l₁ = false ∧ vtx5 (w.u3 m) w.l₂ = true ∧
    vtx5 (w.u3 m) (w.j3 m) = false) ∧
  (∀ m₁ m₂ : Fin 3, m₁ ≠ m₂ → vtx5 (w.u3 m₂) (w.j3 m₁) = true)

instance (w : StdWitness) : Decidable w.Valid := by
  unfold StdWitness.Valid
  dsimp only
  repeat' refine @instDecidableAnd _ _ ?_ ?_
  all_goals infer_instance

/-- The 33 standard witnesses (all 35 two-dimensional subspaces of `(ℤ/2)⁴` except the two
facet-split subspaces `H0356 = {0, 3, 5, 6}` and `H061012 = {0, 6, 10, 12}`). -/
def stdWitnesses : List StdWitness := [
  ⟨1, 2, 3, 3, 0, 20, 18, 0, 1, ![1, 2, 4, 3], ![28, 26, 14, 22], ![1, 2, 4], ![21, 19, 7]⟩,
  ⟨1, 4, 5, 1, 3, 20, 17, 2, 4, ![0, 2, 4, 1], ![22, 19, 7, 21], ![0, 2, 4], ![28, 25, 13]⟩,
  ⟨1, 6, 7, 1, 2, 24, 19, 1, 6, ![0, 3, 4, 1], ![26, 1, 11, 25], ![0, 3, 4], ![28, 21, 13]⟩,
  ⟨1, 8, 9, 1, 4, 12, 5, 3, 8, ![0, 2, 3, 1], ![14, 11, 7, 13], ![0, 2, 3], ![28, 25, 21]⟩,
  ⟨1, 10, 11, 1, 2, 24, 11, 1, 10, ![0, 3, 4, 1], ![26, 19, 9, 25], ![0, 3, 4], ![28, 21, 13]⟩,
  ⟨1, 12, 13, 1, 3, 20, 1, 2, 12, ![0, 2, 4, 1], ![22, 19, 7, 21], ![0, 2, 4], ![28, 25, 13]⟩,
  ⟨1, 14, 15, 1, 2, 24, 3, 1, 14, ![0, 3, 4, 1], ![26, 19, 11, 25], ![0, 3, 4], ![28, 21, 13]⟩,
  ⟨2, 4, 6, 0, 2, 24, 18, 1, 2, ![1, 3, 4, 0], ![25, 19, 11, 26], ![1, 3, 4], ![28, 22, 14]⟩,
  ⟨2, 5, 7, 0, 1, 24, 21, 0, 5, ![2, 3, 4, 0], ![25, 4, 13, 28], ![2, 3, 4], ![26, 22, 14]⟩,
  ⟨2, 8, 10, 0, 2, 24, 10, 1, 2, ![1, 3, 4, 0], ![25, 19, 11, 26], ![1, 3, 4], ![28, 22, 14]⟩,
  ⟨2, 9, 11, 0, 1, 24, 13, 0, 9, ![2, 3, 4, 0], ![25, 21, 12, 28], ![2, 3, 4], ![26, 22, 14]⟩,
  ⟨2, 12, 14, 0, 2, 24, 2, 1, 2, ![1, 3, 4, 0], ![25, 19, 11, 26], ![1, 3, 4], ![28, 22, 14]⟩,
  ⟨2, 13, 15, 0, 1, 24, 5, 0, 13, ![2, 3, 4, 0], ![25, 21, 13, 28], ![2, 3, 4], ![26, 22, 14]⟩,
  ⟨3, 4, 7, 0, 1, 25, 20, 0, 3, ![2, 3, 4, 0], ![0, 21, 13, 28], ![2, 3, 4], ![26, 22, 14]⟩,
  ⟨3, 8, 11, 0, 1, 25, 12, 0, 3, ![2, 3, 4, 0], ![0, 21, 13, 28], ![2, 3, 4], ![26, 22, 14]⟩,
  ⟨3, 9, 10, 0, 1, 13, 8, 0, 3, ![2, 3, 4, 0], ![25, 21, 12, 28], ![2, 3, 4], ![26, 22, 14]⟩,
  ⟨3, 12, 15, 0, 1, 25, 4, 0, 3, ![2, 3, 4, 0], ![0, 21, 13, 28], ![2, 3, 4], ![26, 22, 14]⟩,
  ⟨3, 13, 14, 0, 1, 5, 0, 0, 3, ![2, 3, 4, 0], ![25, 21, 13, 28], ![2, 3, 4], ![26, 22, 14]⟩,
  ⟨4, 8, 12, 0, 3, 18, 6, 2, 4, ![1, 2, 4, 0], ![21, 19, 7, 22], ![1, 2, 4], ![28, 26, 14]⟩,
  ⟨4, 9, 13, 0, 1, 20, 13, 0, 9, ![2, 3, 4, 0], ![25, 21, 12, 28], ![2, 3, 4], ![26, 22, 14]⟩,
  ⟨4, 10, 14, 0, 2, 18, 8, 1, 10, ![1, 3, 4, 0], ![25, 19, 11, 26], ![1, 3, 4], ![28, 22, 14]⟩,
  ⟨4, 11, 15, 0, 1, 20, 9, 0, 11, ![2, 3, 4, 0], ![25, 21, 13, 28], ![2, 3, 4], ![26, 22, 14]⟩,
  ⟨5, 8, 13, 0, 1, 21, 12, 0, 5, ![2, 3, 4, 0], ![25, 4, 13, 28], ![2, 3, 4], ![26, 22, 14]⟩,
  ⟨5, 9, 12, 0, 3, 19, 7, 2, 5, ![1, 2, 4, 0], ![21, 2, 6, 22], ![1, 2, 4], ![28, 26, 14]⟩,
  ⟨5, 10, 15, 0, 1, 21, 8, 0, 5, ![2, 3, 4, 0], ![25, 4, 13, 28], ![2, 3, 4], ![26, 22, 14]⟩,
  ⟨5, 11, 14, 0, 1, 21, 0, 0, 5, ![2, 3, 4, 0], ![25, 4, 13, 28], ![2, 3, 4], ![26, 22, 14]⟩,
  ⟨6, 8, 14, 0, 2, 16, 10, 1, 6, ![1, 3, 4, 0], ![25, 19, 11, 26], ![1, 3, 4], ![28, 22, 14]⟩,
  ⟨6, 9, 15, 0, 1, 16, 13, 0, 9, ![2, 3, 4, 0], ![25, 21, 12, 28], ![2, 3, 4], ![26, 22, 14]⟩,
  ⟨6, 11, 13, 0, 2, 9, 3, 1, 6, ![1, 3, 4, 0], ![25, 19, 11, 26], ![1, 3, 4], ![28, 22, 14]⟩,
  ⟨7, 8, 15, 0, 1, 17, 12, 0, 7, ![2, 3, 4, 0], ![25, 21, 13, 28], ![2, 3, 4], ![26, 22, 14]⟩,
  ⟨7, 9, 14, 0, 1, 13, 0, 0, 7, ![2, 3, 4, 0], ![25, 21, 12, 28], ![2, 3, 4], ![26, 22, 14]⟩,
  ⟨7, 10, 13, 0, 2, 8, 3, 1, 7, ![1, 3, 4, 0], ![25, 19, 11, 26], ![1, 3, 4], ![28, 22, 14]⟩,
  ⟨7, 11, 12, 0, 1, 17, 4, 0, 7, ![2, 3, 4, 0], ![25, 21, 13, 28], ![2, 3, 4], ![26, 22, 14]⟩
]

/-- Every entry in `stdWitnesses` satisfies `StdWitness.Valid` (kernel-checked by `decide`). -/
theorem all_stdWitnesses_valid : ∀ w ∈ stdWitnesses, w.Valid := by decide

/-- Any valid `StdWitness` excludes every irreducible polynomial in `MemBracketSpan w.H`. -/
theorem not_consistent5_of_stdWitness [Infinite K] {w : StdWitness} (hw : w.Valid)
    (hH : IsSubspace2D w.H) {P : MvPolynomial (Cube.Vertex 4) K}
    (hP : MemBracketSpan w.H P) (hirr : Irreducible P) :
    ¬ Consistent5 (polyFn P) := by
  obtain ⟨hl, hAw, hBw, hAB, hAl2, hBl2, hpvA, hpvB, hAB_cos, hAv_cos, hA_nt, hother,
    hk2, hhflip_mem, hhflip_k2, hup1_no, hj4_ne, hj4_inj, hj4_3, hu4_w, hu4_AB, hu4_l, hu4_tri,
    hu4_3, hj3_ne, hj3_inj, hu3_w, hu3_AB, hu3_l, hu3_indep⟩ := hw
  let A : Cube.InitialVertex 4 := ⟨vtx5 w.A, hAw⟩
  let B : Cube.InitialVertex 4 := ⟨vtx5 w.B, hBw⟩
  let u4 : Fin 4 → Cube.InitialVertex 4 := fun m ↦ ⟨vtx5 (w.u4 m), hu4_w m⟩
  let u3 : Fin 3 → Cube.InitialVertex 4 := fun m ↦ ⟨vtx5 (w.u3 m), hu3_w m⟩
  have hup1 := exists_upper_l1_of_facet_witness hH hP hirr hl (A := A) (B := B)
    (fun h ↦ hAB (congrArg Subtype.val h)) hAl2 hBl2 hother hk2 ⟨vtx4 w.hflip, hhflip_mem, hhflip_k2⟩
    hup1_no w.j3 (fun m ↦ (hj3_ne m).1) (fun m ↦ (hj3_ne m).2) (fun m₁ m₂ h ↦ hj3_inj m₁ m₂ h)
    u3 (fun m h ↦ (hu3_AB m).1 (congrArg Subtype.val h))
    (fun m h ↦ (hu3_AB m).2 (congrArg Subtype.val h))
    (fun m ↦ (hu3_l m).1) (fun m ↦ (hu3_l m).2.1) (fun m ↦ (hu3_l m).2.2) hu3_indep
  exact not_consistent5_of_twoPath_witness hH hP hirr hl (A := A) (B := B)
    (fun h ↦ hAB (congrArg Subtype.val h)) hAl2 hBl2
    (fun h ↦ hpvA (congrArg Subtype.val h)) (fun h ↦ hpvB (congrArg Subtype.val h))
    hAB_cos hAv_cos hA_nt hother w.j4 hj4_ne (fun m₁ m₂ h ↦ hj4_inj m₁ m₂ h) hj4_3
    u4 (fun m h ↦ (hu4_AB m).1 (congrArg Subtype.val h))
    (fun m h ↦ (hu4_AB m).2 (congrArg Subtype.val h))
    (fun m ↦ (hu4_l m).1) (fun m ↦ (hu4_l m).2) hu4_tri (Subtype.ext hu4_3) hup1

/-! ## Exhaustive coverage of all 35 two-dimensional subspaces -/

/-- Every 2D subspace `{0, a, b, a ⊕ b}` generated by two distinct nonzero vectors `a, b ∈ (ℤ/2)⁴`
is either `H0356`, `H061012`, or one of the 33 entries in `stdWitnesses` (kernel-checked over all
256 pairs `(a, b)`). -/
theorem subspace2D_pair_covered (a b : Cube.Vertex 4) (ha : a ≠ vzero) (hb : b ≠ vzero)
    (hab : a ≠ b) :
    let H : Finset (Cube.Vertex 4) := {vzero, a, b, vxor a b}
    H = H0356 ∨ H = H061012 ∨ ∃ w ∈ stdWitnesses, w.H = H := by
  revert a b; decide

/-- Every 2D subspace `H` (`IsSubspace2D H`) is either `H0356`, `H061012`, or covered by
`stdWitnesses`. -/
theorem subspace2D_covered {H : Finset (Cube.Vertex 4)} (hH : IsSubspace2D H) :
    H = H0356 ∨ H = H061012 ∨ ∃ w ∈ stdWitnesses, w.H = H := by
  obtain ⟨h0, hcl, hcard⟩ := hH
  have hgt1 : ({vzero} : Finset (Cube.Vertex 4)).card < H.card := by simp [hcard]
  obtain ⟨a, haH, ha0⟩ := Finset.exists_mem_notMem_of_card_lt_card hgt1
  simp only [Finset.mem_singleton] at ha0
  have hgt2 : ({vzero, a} : Finset (Cube.Vertex 4)).card < H.card := by
    calc ({vzero, a} : Finset (Cube.Vertex 4)).card ≤ 2 := Finset.card_le_two
      _ < 4 := by norm_num
      _ = H.card := hcard.symm
  obtain ⟨b, hbH, hb0a⟩ := Finset.exists_mem_notMem_of_card_lt_card hgt2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hb0a
  obtain ⟨hb0, hba⟩ := hb0a
  have hab : a ≠ b := Ne.symm hba
  have hab0 : vxor a b ≠ vzero := fun h ↦ hab (by
    have := congrArg (vxor a) h
    rw [vxor_cancel_left, vxor_vzero] at this
    exact this.symm)
  have hab_a : vxor a b ≠ a := fun h ↦ hb0 (by
    have := congrArg (vxor a) h
    rw [vxor_cancel_left, vxor_self] at this
    exact this)
  have hab_b : vxor a b ≠ b := fun h ↦ ha0 (by
    have := congrArg (vxor · b) h
    rw [vxor_assoc, vxor_self, vxor_vzero] at this
    exact this)
  have hsub : ({vzero, a, b, vxor a b} : Finset (Cube.Vertex 4)) ⊆ H := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact h0
    · exact haH
    · exact hbH
    · exact hcl a haH b hbH
  have hcard4 : ({vzero, a, b, vxor a b} : Finset (Cube.Vertex 4)).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [Ne.symm ha0, Ne.symm hb0, Ne.symm hab0]),
      Finset.card_insert_of_notMem (by simp [hab, Ne.symm hab_a]),
      Finset.card_insert_of_notMem (by simp [Ne.symm hab_b]),
      Finset.card_singleton]
  have hHeq : ({vzero, a, b, vxor a b} : Finset (Cube.Vertex 4)) = H :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  rw [← hHeq]
  exact subspace2D_pair_covered a b ha0 hb0 hab

/-! ## Flagship Theorems (Resolution of Conjecture A) -/

/-- **Main Theorem (Conjecture A — Irreducible Exclusion)**:
Over ANY infinite field `K` (of arbitrary characteristic) and for ALL 35 two-dimensional
`𝔽₂`-subspaces `H ⊂ (ℤ/2)⁴`, NO irreducible polynomial `P` in the 16-dimensional bracket-product
span `MemBracketSpan H P` satisfies 5-cube consistency `Consistent5 (polyFn P)`. -/
theorem not_consistent5_of_memBracketSpan_of_irreducible [Infinite K]
    {H : Finset (Cube.Vertex 4)} (hH : IsSubspace2D H)
    {P : MvPolynomial (Cube.Vertex 4) K} (hP : MemBracketSpan H P) (hirr : Irreducible P) :
    ¬ Consistent5 (polyFn P) := by
  rcases subspace2D_covered hH with rfl | rfl | ⟨w, hw_mem, rfl⟩
  · exact not_consistent5_facetSplit_0356 hP hirr
  · exact not_consistent5_facetSplit_061012 hP hirr
  · exact not_consistent5_of_stdWitness (all_stdWitnesses_valid w hw_mem) hH hP hirr

/-- Absolute irreducibility over `K` implies irreducibility over `K`. -/
theorem irreducible_of_absIrreducible {σ : Type*} {P : MvPolynomial σ K}
    (habs : AbsIrreducible P) : Irreducible P := by
  classical
  have hmap_unit : ∀ {F : MvPolynomial σ K},
      IsUnit (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) F) → IsUnit F := by
    intro F hu
    rw [isUnit_iff_eq_C_of_isReduced] at hu ⊢
    obtain ⟨r, hr, hFr⟩ := hu
    have hcoeff : ∀ d, d ≠ 0 → F.coeff d = 0 := fun d hd ↦ by
      have h0 := congrArg (fun q : MvPolynomial σ (AlgebraicClosure K) ↦ q.coeff d) hFr
      rw [coeff_map, coeff_C] at h0
      simp only [Ne.symm hd, ↓reduceIte] at h0
      exact (algebraMap K (AlgebraicClosure K)).injective (by simpa using h0)
    have hFeq : F = C (F.coeff 0) := by
      ext d
      by_cases hd : d = 0
      · subst hd; simp
      · rw [coeff_C]; simp [Ne.symm hd, hcoeff d hd]
    have hc0 : F.coeff 0 ≠ 0 := by
      intro h0
      have := congrArg (fun q : MvPolynomial σ (AlgebraicClosure K) ↦ q.coeff 0) hFr
      rw [coeff_map, h0, map_zero, coeff_C] at this
      simp only [↓reduceIte] at this
      exact hr.ne_zero this.symm
    exact ⟨F.coeff 0, isUnit_iff_ne_zero.mpr hc0, hFeq⟩
  refine ⟨fun hu ↦ habs.not_isUnit (hu.map (MvPolynomial.map (algebraMap K (AlgebraicClosure K)))),
    fun F G hFG ↦ ?_⟩
  have hmap : MvPolynomial.map (algebraMap K (AlgebraicClosure K)) P =
      MvPolynomial.map (algebraMap K (AlgebraicClosure K)) F *
        MvPolynomial.map (algebraMap K (AlgebraicClosure K)) G := by
    rw [hFG, map_mul]
  exact (habs.isUnit_or_isUnit hmap).imp hmap_unit hmap_unit

/-- **Corollary (Conjecture A — `IsBHCCPoly` Exclusion)**:
Over ANY infinite field `K` and for ALL 35 two-dimensional subspaces `H ⊂ (ℤ/2)⁴`,
NO polynomial in the 16-dimensional bracket-product span satisfies `IsBHCCPoly`. -/
theorem not_isBHCCPoly_of_memBracketSpan [Infinite K]
    {H : Finset (Cube.Vertex 4)} (hH : IsSubspace2D H)
    {P : MvPolynomial (Cube.Vertex 4) K} (hP : MemBracketSpan H P) :
    ¬ IsBHCCPoly P := by
  rintro ⟨habs, _, _, hc, _, _⟩
  exact not_consistent5_of_memBracketSpan_of_irreducible hH hP (irreducible_of_absIrreducible habs) hc

/-- **Corollary (Conjecture A — `IsBHCCStrictPoly` Exclusion)**:
Over ANY infinite field `K` and for ALL 35 two-dimensional subspaces `H ⊂ (ℤ/2)⁴`,
NO polynomial in the 16-dimensional bracket-product span satisfies `IsBHCCStrictPoly`. -/
theorem not_isBHCCStrictPoly_of_memBracketSpan [Infinite K]
    {H : Finset (Cube.Vertex 4)} (hH : IsSubspace2D H)
    {P : MvPolynomial (Cube.Vertex 4) K} (hP : MemBracketSpan H P) :
    ¬ IsBHCCStrictPoly P := fun h ↦
  not_isBHCCPoly_of_memBracketSpan hH hP h.1

end IntegrableSystems.BHCC.ConjectureA
