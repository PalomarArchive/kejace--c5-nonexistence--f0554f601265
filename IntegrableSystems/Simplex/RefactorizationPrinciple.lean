module

public import IntegrableSystems.Simplex.SupportedMap
public import Mathlib.Algebra.Group.Commute.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Function

/-!
# Refactorization implies the functional tetrahedron identity

The six coordinates label the planes `(12,13,23,14,24,34)`. The local relation
reverses three factors on each triangle. Factors on disjoint planes commute.
Two explicit sequences of these relations turn the reverse six-factor product into
the canonical product of the respective supported-map outputs.

Injectivity of the canonical six-factor product on a set containing both outputs
then proves the tetrahedron identity. This is the algebraic refactorization principle
behind Bobenko–Suris, §§6.14–6.16 and Exercise 6.27. Six-factor injectivity is an
independent hypothesis: the three-factor uniqueness in `Refactorization.lean` does
not establish it. All eight local-domain obligations refer to actual intermediate states.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.RefactorizationPrinciple

variable {X M : Type*} [Monoid M]

/-- Six parameters, ordered by planes `(12,13,23,14,24,34)`. -/
abbrev State (X : Type*) := Fin 6 → X

/-- The supported update on triangle `123`. -/
def step₁₂₃ (R : Triple X → Triple X) : State X → State X := onTriple R 0 1 2

/-- The supported update on triangle `124`. -/
def step₁₂₄ (R : Triple X → Triple X) : State X → State X := onTriple R 0 3 4

/-- The supported update on triangle `134`. -/
def step₁₃₄ (R : Triple X → Triple X) : State X → State X := onTriple R 1 3 5

/-- The supported update on triangle `234`. -/
def step₂₃₄ (R : Triple X → Triple X) : State X → State X := onTriple R 2 4 5

/-- The first four-flip path in equation (6.136). -/
def leftPath (R : Triple X → Triple X) (x : State X) : State X :=
  step₂₃₄ R (step₁₃₄ R (step₁₂₄ R (step₁₂₃ R x)))

/-- The second four-flip path in equation (6.136). -/
def rightPath (R : Triple X → Triple X) (x : State X) : State X :=
  step₁₂₃ R (step₁₂₄ R (step₁₃₄ R (step₂₃₄ R x)))

/-- A six-factor product in a specified order. -/
def word (L : Fin 6 → X → M) (x : State X) (a b c d e f : Fin 6) : M :=
  L a (x a) * (L b (x b) * (L c (x c) * (L d (x d) * (L e (x e) * L f (x f)))))

/-- The ordered product whose factorization is assumed unique. -/
def canonicalProduct (L : Fin 6 → X → M) (x : State X) : M :=
  word L x 0 1 2 3 4 5

/-- The initial product before either sequence of refactorizations. -/
def reverseProduct (L : Fin 6 → X → M) (x : State X) : M :=
  word L x 5 4 3 2 1 0

/-- The local three-factor relation, with the updated factors in increasing plane order. -/
def LocalRefactorization (L : Fin 6 → X → M) (R : Triple X → Triple X)
    (i j k : Fin 6) (q : Triple X) : Prop :=
  L k q.2.2 * L j q.2.1 * L i q.1 =
    L i (R q).1 * L j (R q).2.1 * L k (R q).2.2

/-- Exactly the three pairs of disjoint coordinate planes in four dimensions. -/
structure DisjointCommute (L : Fin 6 → X → M) : Prop where
  plane12_34 : ∀ a f, Commute (L 0 a) (L 5 f)
  plane13_24 : ∀ b e, Commute (L 1 b) (L 4 e)
  plane23_14 : ∀ c d, Commute (L 2 c) (L 3 d)

/-- The same triple update refactorizes the four coordinate triangles on its domain. -/
structure Refactorizes (L : Fin 6 → X → M) (R : Triple X → Triple X)
    (domain : Triple X → Prop) : Prop where
  face123 : ∀ q, domain q → LocalRefactorization L R 0 1 2 q
  face124 : ∀ q, domain q → LocalRefactorization L R 0 3 4 q
  face134 : ∀ q, domain q → LocalRefactorization L R 1 3 5 q
  face234 : ∀ q, domain q → LocalRefactorization L R 2 4 5 q

/-- The four actual inputs to the left path. -/
def leftInputs (R : Triple X → Triple X) (x : State X) : Fin 4 → Triple X :=
  ![readTriple x 0 1 2,
    readTriple (step₁₂₃ R x) 0 3 4,
    readTriple (step₁₂₄ R (step₁₂₃ R x)) 1 3 5,
    readTriple (step₁₃₄ R (step₁₂₄ R (step₁₂₃ R x))) 2 4 5]

/-- The four actual inputs to the right path. -/
def rightInputs (R : Triple X → Triple X) (x : State X) : Fin 4 → Triple X :=
  ![readTriple x 2 4 5,
    readTriple (step₂₃₄ R x) 1 3 5,
    readTriple (step₁₃₄ R (step₂₃₄ R x)) 0 3 4,
    readTriple (step₁₂₄ R (step₁₃₄ R (step₂₃₄ R x))) 0 1 2]

/-- Each of the eight actual updates lies in the local refactorization domain. -/
def PathsDomain (R : Triple X → Triple X) (domain : Triple X → Prop)
    (x : State X) : Prop :=
  ∀ i, domain (leftInputs R x i) ∧ domain (rightInputs R x i)

variable {L : Fin 6 → X → M} {R : Triple X → Triple X}

private theorem left_first (x : State X)
    (ht : LocalRefactorization L R 0 1 2 (readTriple x 0 1 2)) :
    reverseProduct L x = word L (step₁₂₃ R x) 5 4 3 0 1 2 := by
  have he := congrArg (fun z ↦ L 5 (x 5) * (L 4 (x 4) * (L 3 (x 3) * z))) ht
  simpa [LocalRefactorization, reverseProduct, word, step₁₂₃, onTriple, readTriple,
    mul_assoc] using he

private theorem left_second (x : State X)
    (ht : LocalRefactorization L R 0 3 4 (readTriple x 0 3 4)) :
    word L x 5 4 3 0 1 2 = word L (step₁₂₄ R x) 5 0 3 4 1 2 := by
  have he := congrArg (fun z ↦ L 5 (x 5) * (z * (L 1 (x 1) * L 2 (x 2)))) ht
  simpa [LocalRefactorization, word, step₁₂₄, onTriple, readTriple, mul_assoc] using he

private theorem left_third (x : State X) (hc : DisjointCommute L)
    (ht : LocalRefactorization L R 1 3 5 (readTriple x 1 3 5)) :
    word L x 5 0 3 4 1 2 = word L (step₁₃₄ R x) 0 1 3 5 4 2 := by
  have he := congrArg (fun z ↦ L 0 (x 0) * (z * (L 4 (x 4) * L 2 (x 2)))) ht
  simpa [LocalRefactorization, word, step₁₃₄, onTriple, readTriple, mul_assoc,
    (hc.plane12_34 (x 0) (x 5)).symm.left_comm,
    (hc.plane13_24 (x 1) (x 4)).symm.left_comm] using he

private theorem left_fourth (x : State X) (hc : DisjointCommute L)
    (ht : LocalRefactorization L R 2 4 5 (readTriple x 2 4 5)) :
    word L x 0 1 3 5 4 2 = canonicalProduct L (step₂₃₄ R x) := by
  have he := congrArg (fun z ↦ L 0 (x 0) * (L 1 (x 1) * (L 3 (x 3) * z))) ht
  simpa [LocalRefactorization, word, canonicalProduct, step₂₃₄, onTriple, readTriple,
    mul_assoc, (hc.plane23_14 (R (x 2, x 4, x 5)).1 (x 3)).symm.left_comm] using he

private theorem right_first (x : State X) (hc : DisjointCommute L)
    (ht : LocalRefactorization L R 2 4 5 (readTriple x 2 4 5)) :
    reverseProduct L x = word L (step₂₃₄ R x) 2 4 5 3 1 0 := by
  have he := congrArg (fun z ↦ z * (L 3 (x 3) * (L 1 (x 1) * L 0 (x 0)))) ht
  simpa [LocalRefactorization, reverseProduct, word, step₂₃₄, onTriple, readTriple,
    mul_assoc, (hc.plane23_14 (x 2) (x 3)).symm.left_comm] using he

private theorem right_second (x : State X)
    (ht : LocalRefactorization L R 1 3 5 (readTriple x 1 3 5)) :
    word L x 2 4 5 3 1 0 = word L (step₁₃₄ R x) 2 4 1 3 5 0 := by
  have he := congrArg (fun z ↦ L 2 (x 2) * (L 4 (x 4) * (z * L 0 (x 0)))) ht
  simpa [LocalRefactorization, word, step₁₃₄, onTriple, readTriple, mul_assoc] using he

private theorem right_third (x : State X) (hc : DisjointCommute L)
    (ht : LocalRefactorization L R 0 3 4 (readTriple x 0 3 4)) :
    word L x 2 4 1 3 5 0 = word L (step₁₂₄ R x) 2 1 0 3 4 5 := by
  have he := congrArg (fun z ↦ L 2 (x 2) * (L 1 (x 1) * (z * L 5 (x 5)))) ht
  simpa [LocalRefactorization, word, step₁₂₄, onTriple, readTriple, mul_assoc,
    (hc.plane12_34 (x 0) (x 5)).symm.eq,
    (hc.plane13_24 (x 1) (x 4)).symm.left_comm] using he

private theorem right_fourth (x : State X)
    (ht : LocalRefactorization L R 0 1 2 (readTriple x 0 1 2)) :
    word L x 2 1 0 3 4 5 = canonicalProduct L (step₁₂₃ R x) := by
  have he := congrArg (fun z ↦ z * (L 3 (x 3) * (L 4 (x 4) * L 5 (x 5)))) ht
  simpa [LocalRefactorization, canonicalProduct, word, step₁₂₃, onTriple, readTriple,
    mul_assoc] using he

/-- The left four-flip path refactorizes the reverse product into canonical order. -/
theorem canonicalProduct_leftPath {domain : Triple X → Prop}
    (hc : DisjointCommute L) (hf : Refactorizes L R domain) (x : State X)
    (hx : ∀ i, domain (leftInputs R x i)) :
    canonicalProduct L (leftPath R x) = reverseProduct L x := by
  have h₁ := left_first x (hf.face123 _ (hx 0))
  have h₂ := left_second (step₁₂₃ R x) (hf.face124 _ (hx 1))
  have h₃ := left_third (step₁₂₄ R (step₁₂₃ R x)) hc (hf.face134 _ (hx 2))
  have h₄ := left_fourth (step₁₃₄ R (step₁₂₄ R (step₁₂₃ R x))) hc
    (hf.face234 _ (hx 3))
  exact (h₁.trans (h₂.trans (h₃.trans h₄))).symm

/-- The reverse four-flip path refactorizes the same reverse product into canonical order. -/
theorem canonicalProduct_rightPath {domain : Triple X → Prop}
    (hc : DisjointCommute L) (hf : Refactorizes L R domain) (x : State X)
    (hx : ∀ i, domain (rightInputs R x i)) :
    canonicalProduct L (rightPath R x) = reverseProduct L x := by
  have h₁ := right_first x hc (hf.face234 _ (hx 0))
  have h₂ := right_second (step₂₃₄ R x) (hf.face134 _ (hx 1))
  have h₃ := right_third (step₁₃₄ R (step₂₃₄ R x)) hc (hf.face124 _ (hx 2))
  have h₄ := right_fourth (step₁₂₄ R (step₁₃₄ R (step₂₃₄ R x)))
    (hf.face123 _ (hx 3))
  exact (h₁.trans (h₂.trans (h₃.trans h₄))).symm

/-- Local refactorization and disjoint-plane commutation make the two output products equal.
This theorem does not assume uniqueness of factorization or equality of the output states. -/
theorem canonicalProduct_paths {domain : Triple X → Prop}
    (hc : DisjointCommute L) (hf : Refactorizes L R domain) (x : State X)
    (hx : PathsDomain R domain x) :
    canonicalProduct L (leftPath R x) = canonicalProduct L (rightPath R x) :=
  (canonicalProduct_leftPath hc hf x (fun i ↦ (hx i).1)).trans
    (canonicalProduct_rightPath hc hf x (fun i ↦ (hx i).2)).symm

/-- The refactorization principle for the functional tetrahedron equation.

All eight intermediate triple inputs must be in the local relation's domain. The two
reachable endpoints must lie in a set where the canonical six-factor product is injective.
Membership of either endpoint ensures that this factorization set is nonempty; no global
factorization or global lattice extension is assumed. -/
theorem tetrahedron_of_refactorization {domain : Triple X → Prop}
    (hc : DisjointCommute L) (hf : Refactorizes L R domain)
    (U : Set (State X)) (hU : Set.InjOn (canonicalProduct L) U)
    (x : State X) (hx : PathsDomain R domain x)
    (hleft : leftPath R x ∈ U) (hright : rightPath R x ∈ U) :
    leftPath R x = rightPath R x :=
  hU hleft hright (canonicalProduct_paths hc hf x hx)

/-- A global factorization uniqueness hypothesis removes only the endpoint-domain checks;
the eight local refactorization-domain obligations remain explicit. -/
theorem tetrahedron_of_injective {domain : Triple X → Prop}
    (hc : DisjointCommute L) (hf : Refactorizes L R domain)
    (hinj : Function.Injective (canonicalProduct L))
    (x : State X) (hx : PathsDomain R domain x) :
    leftPath R x = rightPath R x :=
  hinj (canonicalProduct_paths hc hf x hx)

end IntegrableSystems.Simplex.RefactorizationPrinciple
