module

public import IntegrableSystems.Simplex.RefactorizationPrinciple
public import Mathlib.Tactic.Group
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Group-valued tetrahedron maps (Igonin–Konstantinou-Rizos)

Literature formalization of Igonin–Konstantinou-Rizos, arXiv:2302.03059, Theorems 3.1, 3.2,
Remark 3.4 and Propositions 2.2, 2.3: six maps `G³ → G³` on an arbitrary (possibly noncommutative)
group `G` are tetrahedron maps, together with their local Yang–Baxter systems.

A tetrahedron map is a simplex-ladder object; nothing here is a scalar lattice equation or a
statement about BHCC.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.GroupTetrahedronMaps

open IntegrableSystems.Simplex.RefactorizationPrinciple

/-- A map `T : X³ → X³` is a tetrahedron map if the two four-flip paths agree on every state
(Igonin–Konstantinou-Rizos, arXiv:2302.03059, §2.1, eq. (1); global form). -/
def IsTetrahedronMap {X : Type*} (T : Triple X → Triple X) : Prop :=
  ∀ x : State X, leftPath T x = rightPath T x

section Maps

variable {G : Type*} [Group G]

/-- `T₁(x,y,z) = (y, x, y z x⁻¹)` (arXiv:2302.03059, Theorem 3.1, eq. (20)). -/
def mapT1 (t : Triple G) : Triple G := (t.2.1, t.1, t.2.1 * t.2.2 * t.1⁻¹)

/-- `T₂(x,y,z) = (y x z⁻¹, z, y)` (arXiv:2302.03059, Theorem 3.1, eq. (21)). -/
def mapT2 (t : Triple G) : Triple G := (t.2.1 * t.1 * t.2.2⁻¹, t.2.2, t.2.1)

/-- `T̂₁(x,y,z) = (x, x z, x⁻¹ y)` (arXiv:2302.03059, Theorem 3.2, eq. (25)). -/
def mapHat1 (t : Triple G) : Triple G := (t.1, t.1 * t.2.2, t.1⁻¹ * t.2.1)

/-- `T̂₂(x,y,z) = (y z⁻¹, x z, z)` (arXiv:2302.03059, Theorem 3.2, eq. (26)). -/
def mapHat2 (t : Triple G) : Triple G := (t.2.1 * t.2.2⁻¹, t.1 * t.2.2, t.2.2)

/-- `T̃₁(x,y,z) = (x, x z, y x⁻¹)` (arXiv:2302.03059, Remark 3.4, eq. (28)). -/
def mapTilde1 (t : Triple G) : Triple G := (t.1, t.1 * t.2.2, t.2.1 * t.1⁻¹)

/-- `T̃₂(x,y,z) = (z⁻¹ y, x z, z)` (arXiv:2302.03059, Remark 3.4, eq. (28)). -/
def mapTilde2 (t : Triple G) : Triple G := (t.2.2⁻¹ * t.2.1, t.1 * t.2.2, t.2.2)

/-- Unfold both four-flip paths coordinatewise and normalize each coordinate as a group word. -/
local macro "tetra_group " m:ident : tactic =>
  `(tactic| (intro x; funext i; fin_cases i <;>
    (simp [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
      Function.update, $m:ident]; try group)))

/-- `T₁` is a tetrahedron map on any group (arXiv:2302.03059, Theorem 3.1). -/
theorem isTetrahedronMap_mapT1 : IsTetrahedronMap (mapT1 (G := G)) := by
  tetra_group mapT1

/-- `T₂` is a tetrahedron map on any group (arXiv:2302.03059, Theorem 3.1). -/
theorem isTetrahedronMap_mapT2 : IsTetrahedronMap (mapT2 (G := G)) := by
  tetra_group mapT2

/-- `T̂₁` is a tetrahedron map on any group (arXiv:2302.03059, Theorem 3.2). -/
theorem isTetrahedronMap_mapHat1 : IsTetrahedronMap (mapHat1 (G := G)) := by
  tetra_group mapHat1

/-- `T̂₂` is a tetrahedron map on any group (arXiv:2302.03059, Theorem 3.2). -/
theorem isTetrahedronMap_mapHat2 : IsTetrahedronMap (mapHat2 (G := G)) := by
  tetra_group mapHat2

/-- `T̃₁` is a tetrahedron map on any group (arXiv:2302.03059, Remark 3.4). -/
theorem isTetrahedronMap_mapTilde1 : IsTetrahedronMap (mapTilde1 (G := G)) := by
  tetra_group mapTilde1

/-- `T̃₂` is a tetrahedron map on any group (arXiv:2302.03059, Remark 3.4). -/
theorem isTetrahedronMap_mapTilde2 : IsTetrahedronMap (mapTilde2 (G := G)) := by
  tetra_group mapTilde2

/-! ### Local Yang–Baxter systems and non-uniqueness -/

/-- The diagonal local system `u v = y x`, `u⁻¹ w = z x⁻¹`, `v⁻¹ w⁻¹ = z⁻¹ y⁻¹`
(arXiv:2302.03059, Section 3, eq. (19)). -/
def LocalDiag (x y z u v w : G) : Prop :=
  u * v = y * x ∧ u⁻¹ * w = z * x⁻¹ ∧ v⁻¹ * w⁻¹ = z⁻¹ * y⁻¹

/-- The anti-diagonal local system `u w = y`, `u⁻¹ v w⁻¹ = z y⁻¹ x`, `v⁻¹ = z⁻¹ x⁻¹`
(arXiv:2302.03059, Section 3, eq. (24)). -/
def LocalAnti (x y z u v w : G) : Prop :=
  u * w = y ∧ u⁻¹ * v * w⁻¹ = z * y⁻¹ * x ∧ v⁻¹ = z⁻¹ * x⁻¹

/-- `T₁(x,y,z)` solves the diagonal local system (arXiv:2302.03059, eq. (19)). -/
theorem localDiag_mapT1 (x y z : G) :
    LocalDiag x y z (mapT1 (x, y, z)).1 (mapT1 (x, y, z)).2.1 (mapT1 (x, y, z)).2.2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [mapT1] <;> group

/-- `T₂(x,y,z)` solves the diagonal local system (arXiv:2302.03059, eq. (19)). -/
theorem localDiag_mapT2 (x y z : G) :
    LocalDiag x y z (mapT2 (x, y, z)).1 (mapT2 (x, y, z)).2.1 (mapT2 (x, y, z)).2.2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [mapT2] <;> group

/-- `T̂₁(x,y,z)` solves the anti-diagonal local system (arXiv:2302.03059, eq. (24)). -/
theorem localAnti_mapHat1 (x y z : G) :
    LocalAnti x y z (mapHat1 (x, y, z)).1 (mapHat1 (x, y, z)).2.1 (mapHat1 (x, y, z)).2.2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [mapHat1] <;> group

/-- `T̂₂(x,y,z)` solves the anti-diagonal local system (arXiv:2302.03059, eq. (24)). -/
theorem localAnti_mapHat2 (x y z : G) :
    LocalAnti x y z (mapHat2 (x, y, z)).1 (mapHat2 (x, y, z)).2.1 (mapHat2 (x, y, z)).2.2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [mapHat2] <;> group

/-- If `x ≠ z`, the outputs of `T₁` and `T₂` differ (their middle components are `x` and `z`). -/
theorem mapT1_ne_mapT2 {x z : G} (y : G) (hxz : x ≠ z) : mapT1 (x, y, z) ≠ mapT2 (x, y, z) := by
  intro h
  exact hxz (congrArg (fun t : Triple G => t.2.1) h)

/-- The diagonal local system does not determine its solution: on any nontrivial group there are
`x, y, z` for which `T₁(x,y,z) ≠ T₂(x,y,z)` both solve it, while `T₁` and `T₂` are both
tetrahedron maps (project restatement of arXiv:2302.03059, Section 3, after eq. (19)). -/
theorem localDiag_not_unique [Nontrivial G] :
    ∃ x y z : G, mapT1 (x, y, z) ≠ mapT2 (x, y, z) ∧
      LocalDiag x y z (mapT1 (x, y, z)).1 (mapT1 (x, y, z)).2.1 (mapT1 (x, y, z)).2.2 ∧
      LocalDiag x y z (mapT2 (x, y, z)).1 (mapT2 (x, y, z)).2.1 (mapT2 (x, y, z)).2.2 ∧
      IsTetrahedronMap (mapT1 (G := G)) ∧ IsTetrahedronMap (mapT2 (G := G)) := by
  obtain ⟨z, hz⟩ := exists_ne (1 : G)
  exact ⟨1, 1, z, mapT1_ne_mapT2 1 (Ne.symm hz), localDiag_mapT1 _ _ _, localDiag_mapT2 _ _ _,
    isTetrahedronMap_mapT1, isTetrahedronMap_mapT2⟩

/-- Solution set of the diagonal local system: `u = y x v⁻¹`, `w = y z v⁻¹` and
`v x⁻¹ z = z x⁻¹ v` (arXiv:2302.03059, eq. (19); the explicit parametrization is a project
restatement). -/
theorem localDiag_iff (x y z u v w : G) :
    LocalDiag x y z u v w ↔
      u = y * x * v⁻¹ ∧ w = y * z * v⁻¹ ∧ v * x⁻¹ * z = z * x⁻¹ * v := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hu : u = y * x * v⁻¹ := by rw [← h1]; group
    have hwv : w * v = y * z := by
      have := congrArg (·⁻¹) h3
      simpa [mul_inv_rev] using this
    have hw : w = y * z * v⁻¹ := by rw [← hwv]; group
    subst hu hw
    refine ⟨rfl, rfl, ?_⟩
    calc v * x⁻¹ * z = (y * x * v⁻¹)⁻¹ * (y * z * v⁻¹) * v := by group
      _ = z * x⁻¹ * v := by rw [h2]
  · rintro ⟨rfl, rfl, hc⟩
    refine ⟨by group, ?_, by group⟩
    calc (y * x * v⁻¹)⁻¹ * (y * z * v⁻¹) = v * x⁻¹ * z * v⁻¹ := by group
      _ = z * x⁻¹ * v * v⁻¹ := by rw [hc]
      _ = z * x⁻¹ := by group

/-! ### Involutivity -/

/-- `T₁(T₁(x,y,z)) = (x, y, x y z x⁻¹ y⁻¹)` (arXiv:2302.03059, proof of Theorem 3.1). -/
theorem mapT1_mapT1 (x y z : G) : mapT1 (mapT1 (x, y, z)) = (x, y, x * y * z * x⁻¹ * y⁻¹) := by
  show (x, y, x * (y * z * x⁻¹) * y⁻¹) = (x, y, x * y * z * x⁻¹ * y⁻¹)
  exact Prod.ext rfl (Prod.ext rfl (by group))

/-- `T̂₁` is an involution (arXiv:2302.03059, Theorem 3.2). -/
theorem mapHat1_involutive : Function.Involutive (mapHat1 (G := G)) := by
  rintro ⟨x, y, z⟩
  show (x, x * (x⁻¹ * y), x⁻¹ * (x * z)) = (x, y, z)
  simp

/-- `T̂₂` is an involution (arXiv:2302.03059, Theorem 3.2). -/
theorem mapHat2_involutive : Function.Involutive (mapHat2 (G := G)) := by
  rintro ⟨x, y, z⟩
  show (x * z * z⁻¹, y * z⁻¹ * z, z) = (x, y, z)
  simp

/-- `T₁` is involutive iff `G` is commutative (arXiv:2302.03059, Theorem 3.1, last sentence;
the converse direction is elementary). -/
theorem mapT1_involutive_iff :
    Function.Involutive (mapT1 (G := G)) ↔ ∀ a b : G, a * b = b * a := by
  constructor
  · intro h a b
    have key : a * (b * 1 * a⁻¹) * b⁻¹ = 1 :=
      congrArg (fun t : Triple G => t.2.2) (h (a, b, 1))
    calc a * b = (a * (b * 1 * a⁻¹) * b⁻¹) * b * a := by group
      _ = b * a := by rw [key]; group
  · intro hc
    rintro ⟨x, y, z⟩
    show (x, y, x * (y * z * x⁻¹) * y⁻¹) = (x, y, z)
    refine Prod.ext rfl (Prod.ext rfl ?_)
    show x * (y * z * x⁻¹) * y⁻¹ = z
    rw [hc (y * z) x⁻¹, hc y z]
    group

/-- `T₂` is involutive iff `G` is commutative (arXiv:2302.03059, Theorem 3.1, last sentence;
the converse direction is elementary). -/
theorem mapT2_involutive_iff :
    Function.Involutive (mapT2 (G := G)) ↔ ∀ a b : G, a * b = b * a := by
  constructor
  · intro h a b
    have key : a * (1 * b * a⁻¹) * 1⁻¹ = b :=
      congrArg (fun t : Triple G => t.1) (h (b, 1, a))
    calc a * b = (a * (1 * b * a⁻¹) * 1⁻¹) * a := by group
      _ = b * a := by rw [key]
  · intro hc
    rintro ⟨x, y, z⟩
    show (z * (y * x * z⁻¹) * y⁻¹, y, z) = (x, y, z)
    refine Prod.ext ?_ rfl
    show z * (y * x * z⁻¹) * y⁻¹ = x
    rw [hc (y * x) z⁻¹, hc y x]
    group

/-- `T̃₁` is involutive iff `G` is commutative (arXiv:2302.03059, Remark 3.4, last sentence;
the converse direction is elementary). -/
theorem mapTilde1_involutive_iff :
    Function.Involutive (mapTilde1 (G := G)) ↔ ∀ a b : G, a * b = b * a := by
  constructor
  · intro h a b
    have key : a * (b * a⁻¹) = b :=
      congrArg (fun t : Triple G => t.2.1) (h (a, b, 1))
    calc a * b = (a * (b * a⁻¹)) * a := by group
      _ = b * a := by rw [key]
  · intro hc
    rintro ⟨x, y, z⟩
    show (x, x * (y * x⁻¹), x * z * x⁻¹) = (x, y, z)
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show x * (y * x⁻¹) = y
      rw [hc y x⁻¹]
      group
    · show x * z * x⁻¹ = z
      rw [hc x z]
      group

/-- `T̃₂` is involutive iff `G` is commutative (arXiv:2302.03059, Remark 3.4, last sentence;
the converse direction is elementary). -/
theorem mapTilde2_involutive_iff :
    Function.Involutive (mapTilde2 (G := G)) ↔ ∀ a b : G, a * b = b * a := by
  constructor
  · intro h a b
    have key : b⁻¹ * (a * b) = a :=
      congrArg (fun t : Triple G => t.1) (h (a, 1, b))
    calc a * b = b * (b⁻¹ * (a * b)) := by group
      _ = b * a := by rw [key]
  · intro hc
    rintro ⟨x, y, z⟩
    show (z⁻¹ * (x * z), z⁻¹ * y * z, z) = (x, y, z)
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · show z⁻¹ * (x * z) = x
      rw [hc x z]
      group
    · show z⁻¹ * y * z = y
      rw [hc z⁻¹ y]
      group

end Maps

/-! ### Commutative maps -/

section gtm_comm

variable {G : Type*} [CommGroup G]

/-- Unfold both paths coordinatewise; close each monomial identity in `Additive G` by `abel`. -/
local macro "tetra_comm " m:ident : tactic =>
  `(tactic| (intro x; funext i; fin_cases i <;>
    (simp [leftPath, rightPath, step₁₂₃, step₁₂₄, step₁₃₄, step₂₃₄, onTriple, readTriple,
      Function.update, $m:ident]
     try (apply Additive.ofMul.injective
          simp only [ofMul_mul, ofMul_inv, ofMul_pow]
          abel))))

/-- `T₃(x,y,z) = (x², y x⁻¹, x z)` on a commutative group (arXiv:2302.03059, Prop. 2.2, eq. (8c)). -/
def mapC3 (t : Triple G) : Triple G := (t.1 ^ 2, t.2.1 * t.1⁻¹, t.1 * t.2.2)

/-- `T₄(x,y,z) = (x z, y z⁻¹, z²)` on a commutative group (arXiv:2302.03059, Prop. 2.2, eq. (8d)). -/
def mapC4 (t : Triple G) : Triple G := (t.1 * t.2.2, t.2.1 * t.2.2⁻¹, t.2.2 ^ 2)

/-- `T̂₃(x,y,z) = (y z, x z, z⁻¹)` on a commutative group (arXiv:2302.03059, Prop. 2.3). -/
def mapHatC3 (t : Triple G) : Triple G := (t.2.1 * t.2.2, t.1 * t.2.2, t.2.2⁻¹)

/-- `T̂₄(x,y,z) = (x⁻¹, x z, x y)` on a commutative group (arXiv:2302.03059, Prop. 2.3). -/
def mapHatC4 (t : Triple G) : Triple G := (t.1⁻¹, t.1 * t.2.2, t.1 * t.2.1)

/-- `T₃` is a tetrahedron map on any commutative group (arXiv:2302.03059, Prop. 2.2). -/
theorem isTetrahedronMap_mapC3 : IsTetrahedronMap (mapC3 (G := G)) := by
  tetra_comm mapC3

/-- `T₄` is a tetrahedron map on any commutative group (arXiv:2302.03059, Prop. 2.2). -/
theorem isTetrahedronMap_mapC4 : IsTetrahedronMap (mapC4 (G := G)) := by
  tetra_comm mapC4

/-- `T̂₃` is a tetrahedron map on any commutative group (arXiv:2302.03059, Prop. 2.3). -/
theorem isTetrahedronMap_mapHatC3 : IsTetrahedronMap (mapHatC3 (G := G)) := by
  tetra_comm mapHatC3

/-- `T̂₄` is a tetrahedron map on any commutative group (arXiv:2302.03059, Prop. 2.3). -/
theorem isTetrahedronMap_mapHatC4 : IsTetrahedronMap (mapHatC4 (G := G)) := by
  tetra_comm mapHatC4

end gtm_comm

/-! ### Lax representations -/

section gtm_lax

variable {R : Type*} [Ring R]

/-- The diagonal Lax matrix `diag(a, a⁻¹)` (arXiv:2302.03059, Section 3, before eq. (19)). -/
def laxD (a : Rˣ) : Matrix (Fin 2) (Fin 2) R := !![(a : R), 0; 0, ((a⁻¹ : Rˣ) : R)]

/-- The anti-diagonal Lax matrix `[[0, a], [a⁻¹, 0]]` (arXiv:2302.03059, eq. (23)). -/
def laxA (a : Rˣ) : Matrix (Fin 2) (Fin 2) R := !![0, (a : R); ((a⁻¹ : Rˣ) : R), 0]

/-- The `3 × 3` embedding of a `2 × 2` block on rows/columns `{1,2}` (identity elsewhere). -/
def emb12 (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 3) (Fin 3) R :=
  !![M 0 0, M 0 1, 0; M 1 0, M 1 1, 0; 0, 0, 1]

/-- The `3 × 3` embedding of a `2 × 2` block on rows/columns `{1,3}` (identity elsewhere). -/
def emb13 (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 3) (Fin 3) R :=
  !![M 0 0, 0, M 0 1; 0, 1, 0; M 1 0, 0, M 1 1]

/-- The `3 × 3` embedding of a `2 × 2` block on rows/columns `{2,3}` (identity elsewhere). -/
def emb23 (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 3) (Fin 3) R :=
  !![1, 0, 0; 0, M 0 0, M 0 1; 0, M 1 0, M 1 1]

/-- Matrix Lax form of the diagonal local system: `L₁₂(u) L₁₃(v) L₂₃(w) = L₂₃(z) L₁₃(y) L₁₂(x)`
with `L = diag(a, a⁻¹)` iff `LocalDiag x y z u v w` (arXiv:2302.03059, eqs. (18)–(19)). -/
theorem laxDiag_iff (x y z u v w : Rˣ) :
    emb12 (laxD u) * emb13 (laxD v) * emb23 (laxD w) =
        emb23 (laxD z) * emb13 (laxD y) * emb12 (laxD x) ↔ LocalDiag x y z u v w := by
  rw [← Matrix.ext_iff, LocalDiag]
  simp only [← Units.val_inj, Units.val_mul]
  simp [Fin.forall_fin_succ, emb12, emb13, emb23, laxD]

/-- Matrix Lax form of the anti-diagonal local system: `L₁₂(u) L₁₃(v) L₂₃(w) = L₂₃(z) L₁₃(y) L₁₂(x)`
with `L = [[0, a], [a⁻¹, 0]]` iff `LocalAnti x y z u v w` (arXiv:2302.03059, eqs. (23)–(24)). -/
theorem laxAnti_iff (x y z u v w : Rˣ) :
    emb12 (laxA u) * emb13 (laxA v) * emb23 (laxA w) =
        emb23 (laxA z) * emb13 (laxA y) * emb12 (laxA x) ↔ LocalAnti x y z u v w := by
  rw [← Matrix.ext_iff, LocalAnti]
  simp only [← Units.val_inj, Units.val_mul]
  simp [Fin.forall_fin_succ, emb12, emb13, emb23, laxA]

end gtm_lax

end IntegrableSystems.Simplex.GroupTetrahedronMaps
