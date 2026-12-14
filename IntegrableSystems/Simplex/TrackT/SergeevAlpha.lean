module

public import IntegrableSystems.Simplex.GroupTetrahedronMaps
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Sergeev's triangular unique-solution class (Track T4)

Sergeev, arXiv:solv-int/9709006, §3.1, (15)–(17): the matrix `[[1,x],[0,k]]`
gives `(x,y,z) ↦ (x,k*y+x*z,z)`. The source orientation is the increasing input
product equal to the decreasing output product, opposite to `LocalUniqueness`.
All uniqueness hypotheses are explicit. No universal folklore or scalar lattice claim is made.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.SergeevAlpha

open GroupTetrahedronMaps RefactorizationPrinciple

variable {K : Type*} [CommRing K]

/-- The matrix in Sergeev §3.1, equation (15). -/
def matrix (k x : K) : Matrix (Fin 2) (Fin 2) K := !![1, x; 0, k]

/-- The local equation in the source's orientation, equation (10). -/
def LocalEquation (k : K) (q q' : Triple K) : Prop :=
  emb12 (matrix k q.1) * emb13 (matrix k q.2.1) * emb23 (matrix k q.2.2) =
    emb23 (matrix k q'.2.2) * emb13 (matrix k q'.2.1) * emb12 (matrix k q'.1)

/-- Sergeev §3.1, equation (16). -/
def map (k : K) (q : Triple K) : Triple K := (q.1, k * q.2.1 + q.1 * q.2.2, q.2.2)

/-- The three nonconstant entries of the local matrix relation, over any commutative ring. -/
theorem local_iff (k x y z u v w : K) :
    LocalEquation k (x, y, z) (u, v, w) ↔
      x = u ∧ k * y + x * z = v ∧ k * z = k * w := by
  simp [LocalEquation, matrix, emb12, emb13, emb23, mul_comm, add_comm, and_assoc]

/-- The displayed map solves the local equation even when `k` is not a unit. -/
theorem local_map (k : K) (q : Triple K) : LocalEquation k q (map k q) :=
  (local_iff k q.1 q.2.1 q.2.2 q.1 (k * q.2.1 + q.1 * q.2.2) q.2.2).mpr
    ⟨rfl, rfl, rfl⟩

/-- Unit `k` makes the local output unique among all triples. -/
theorem eq_map_of_local {k : K} (hk : IsUnit k) (q q' : Triple K)
    (he : LocalEquation k q q') : q' = map k q :=
  let h := (local_iff k q.1 q.2.1 q.2.2 q'.1 q'.2.1 q'.2.2).mp he
  Prod.ext h.1.symm (Prod.ext h.2.1.symm (hk.mul_left_cancel h.2.2).symm)

/-- Existence and uniqueness in Sergeev's triangular class, with an explicit unit pivot. -/
theorem unique_local {k : K} (hk : IsUnit k) (q : Triple K) :
    ∃! q' : Triple K, LocalEquation k q q' :=
  ⟨map k q, local_map k q, fun q' h ↦ eq_map_of_local hk q q' h⟩

/-- The tetrahedron identity for the explicit map holds without the uniqueness hypothesis. -/
theorem isTetrahedronMap (k : K) : IsTetrahedronMap (map k) := by
  intro x
  funext i
  fin_cases i
  all_goals simp [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple,
    readTriple, map]
  ring

/-- At `k=0`, any third output solves the local equation with zero input. -/
theorem zero_local (w : K) : LocalEquation 0 (0, 0, 0) (0, 0, w) := by
  simp [local_iff]

/-- The nonunit boundary `k=0` is not uniquely solvable over a nontrivial ring. -/
theorem zero_not_unique [Nontrivial K] :
    ¬ ∃! q' : Triple K, LocalEquation 0 (0, 0, 0) q' :=
  fun h ↦ zero_ne_one (congrArg (fun q : Triple K ↦ q.2.2)
    (h.unique (zero_local 0) (zero_local 1)))

/-- The full T1 diagonal correspondence is outside the globally unique-solution class. -/
theorem diag_not_globally_unique {G : Type*} [Group G] [Nontrivial G] :
    ¬ ∀ x y z : G, ∃! q : Triple G, LocalDiag x y z q.1 q.2.1 q.2.2 :=
  fun h ↦
    let ⟨x, y, z, hne, h₁, h₂, _⟩ := localDiag_not_unique (G := G)
    hne ((h x y z).unique h₁ h₂)

/-- The full T1 anti-diagonal correspondence also has nonunique local solutions. -/
theorem anti_not_globally_unique {G : Type*} [Group G] [Nontrivial G] :
    ¬ ∀ x y z : G, ∃! q : Triple G, LocalAnti x y z q.1 q.2.1 q.2.2 := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have he := congrArg (fun q : Triple G ↦ q.1)
    ((h 1 g 1).unique (localAnti_mapHat1 1 g 1) (localAnti_mapHat2 1 g 1))
  simp [mapHat1, mapHat2, hg, eq_comm] at he

end IntegrableSystems.Simplex.TrackT.SergeevAlpha
