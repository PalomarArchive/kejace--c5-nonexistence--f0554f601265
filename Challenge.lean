module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Comparator challenge: Problem O1 (Unconditional Non-Existence of Autonomous Scalar 4D BHCC Polynomials)

Trusted specification and target statement importing ONLY Mathlib, judged by
`lake comparator` (Lean + NanoDa + `con-ron`) against `Solution.lean`.

This file states Theorem 1.2 of `paper/o1-bhcc.tex`: over any algebraically closed
field `K` of characteristic zero, **no arbitrary polynomial** `P : MvPolynomial (Vertex 4) K`
(with no a priori degree or multiaffinity hypothesis; multiaffinity is a derived
consequence of the predicate) satisfies essential five-cube consistency (`IsBHCCPoly`,
corresponding to `EC_5` in Definitions 2.1, 2.3, and 2.4 of `paper/o1-bhcc.tex`).
-/

@[expose] public section

namespace IntegrableSystems

/-- A scalar field assignment on a set of lattice sites. -/
abbrev Configuration (Site K : Type*) := Site → K

namespace Cube

/-- The `2^n` vertices `{0, 1}^n` of the combinatorial `n`-cube. -/
abbrev Vertex (n : ℕ) := Fin n → Bool

/-- Hamming weight of a cube vertex (number of coordinates equal to `true`). -/
def weight {n : ℕ} (v : Vertex n) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun i => v i = true).card

/-- A parameterized relation on the `2^n` vertex values of an `n`-cube. -/
abbrev Equation (n : ℕ) (P K : Type*) :=
  (Fin n → P) → Configuration (Vertex n) K → Prop

/-- The initial-data vertices of the `(n + 1)`-cube, namely all vertices of Hamming weight `< n`.
For `n = 4`, these are the `26` vertices of the 5-cube excluding the five weight-4 vertices and
the top corner `(1,1,1,1,1)`. -/
abbrev InitialVertex (n : ℕ) := {v : Vertex (n + 1) // weight v < n}

/-- An assignment of values to the initial vertices of the `(n + 1)`-cube. -/
abbrev InitialData (n : ℕ) (K : Type*) := Configuration (InitialVertex n) K

/-- Predicate asserting that `f` satisfies equation `Q` on all `2(n + 1)` codimension-1 faces
(`i : Fin (n + 1)`, `b : Bool`) of the `(n + 1)`-cube. -/
def SatisfiesFaces {n : ℕ} {P K : Type*} (Q : Equation n P K)
    (p : Fin (n + 1) → P) (f : Vertex (n + 1) → K) : Prop :=
  ∀ (i : Fin (n + 1)) (b : Bool),
    Q (fun j => p (i.succAbove j)) (fun v => f (Fin.insertNth i b v))

/-- `(n + 1)`-cube consistency of `Q` on an admissible class of initial data: every admissible
initial assignment extends uniquely to the whole `(n + 1)`-cube while satisfying all `2(n + 1)`
codimension-1 face equations (`paper/o1-bhcc.tex`, Definition 2.1). -/
def ConsistentOn {n : ℕ} {P K : Type*} (Q : Equation n P K)
    (admissible : (Fin (n + 1) → P) → InitialData n K → Prop) : Prop :=
  ∀ p a, admissible p a → ∃! f : Vertex (n + 1) → K,
    (∀ v : {v : Vertex (n + 1) // weight v < n}, f v.val = a v) ∧
      SatisfiesFaces Q p f

end Cube

namespace BHCC

open Cube MvPolynomial

section Spec

variable {K : Type*} [Field K]

/-- Fractional linear (Möbius) action of `g ∈ GL_2(K)` on `K`:
`mob g x = (g₀₀ x + g₀₁) / (g₁₀ x + g₁₁)`. -/
def mob (g : GL (Fin 2) K) (x : K) : K := (g 0 0 * x + g 0 1) / (g 1 0 * x + g 1 1)

/-- Pole-avoidance condition `g₁₀ x + g₁₁ ≠ 0` ensuring `mob g x` is defined without division
by zero. -/
def NonPole (g : GL (Fin 2) K) (x : K) : Prop := g 1 0 * x + g 1 1 ≠ 0

/-- Bipartite parity-wise Möbius gauge group `GL_2(K) × GL_2(K)` acting independently on the
even-weight and odd-weight sublattices of the 4-cube (`paper/o1-bhcc.tex`, Section 2). -/
abbrev MobPair (K : Type*) [Field K] := GL (Fin 2) K × GL (Fin 2) K

/-- Select the even-parity (`false ↦ γ.1`) or odd-parity (`true ↦ γ.2`) component of a
`MobPair`. -/
def component (γ : MobPair K) (b : Bool) : GL (Fin 2) K := if b then γ.2 else γ.1

/-- A possibly parity-indexed family of relations on 4-cube configurations (`Bool` records base
vertex parity). -/
abbrev LatticeSystem (K : Type*) := Bool → (Vertex 4 → K) → Prop

/-- An autonomous scalar 4-cube equation `Q f = 0`, independent of base parity. -/
def autonomous (Q : (Vertex 4 → K) → K) : LatticeSystem K := fun _ f ↦ Q f = 0

/-- Parity of vertex `v` shifted by base parity `b`: `xor b (Odd (weight v))`. -/
def vertexParity (b : Bool) (v : Vertex 4) : Bool := xor b (decide (Odd (weight v)))

/-- Pushforward of a `LatticeSystem` under a parity-wise Möbius gauge `γ`: evaluates `S` at
the pulled-back configuration `v ↦ mob (component γ (vertexParity b v))⁻¹ (f v)`. -/
def actSystem (γ : MobPair K) (S : LatticeSystem K) : LatticeSystem K :=
  fun b f ↦ S b fun v ↦ mob (component γ (vertexParity b v))⁻¹ (f v)

/-- Pole-free locus for the inverse parity-wise Möbius pullback of `γ` at base parity `b`:
every vertex value `f v` avoids the pole of `(component γ (vertexParity b v))⁻¹`. -/
def LocalPoleFree (γ : MobPair K) (b : Bool) (f : Vertex 4 → K) : Prop :=
  ∀ v, NonPole (component γ (vertexParity b v))⁻¹ (f v)

/-- Generic unique solvability of `Q = 0` for vertex `v` witnessed by a nonzero polynomial `g`
independent of `X_v`: whenever `g(f) ≠ 0`, there is a unique `y ∈ K` with
`Q(Function.update f v y) = 0` (`paper/o1-bhcc.tex`, Definition 2.3). -/
def UniquelySolvableAt (Q : (Vertex 4 → K) → K) (v : Vertex 4)
    (g : MvPolynomial (Vertex 4) K) : Prop :=
  (∀ f y, eval (Function.update f v y) g = eval f g) ∧ (∃ f, eval f g ≠ 0) ∧
    ∀ f, eval f g ≠ 0 → ∃! y, Q (Function.update f v y) = 0

/-- An admissible family of nonvanishing witnesses certifying generic unique solvability of
`Q = 0` at every one of the 16 vertices of the 4-cube (`paper/o1-bhcc.tex`, Definition 2.3). -/
structure AdmissibleData (Q : (Vertex 4 → K) → K) where
  /-- Nonzero witness polynomial `witness v` (independent of `X_v`) for each vertex `v`. -/
  witness : Vertex 4 → MvPolynomial (Vertex 4) K
  /-- Proof that `Q = 0` is uniquely solvable at `v` whenever `witness v ≠ 0`. -/
  solvable : ∀ v, UniquelySolvableAt Q v (witness v)

/-- The open admissible domain `D_A = {f | ∀ v, eval f (A.witness v) ≠ 0}` associated to
admissible data `A` (`paper/o1-bhcc.tex`, Definition 2.3). -/
def AdmissibleData.Domain {Q : (Vertex 4 → K) → K} (A : AdmissibleData Q) :
    Set (Vertex 4 → K) :=
  {f | ∀ v, eval f (A.witness v) ≠ 0}

/-- View a scalar function `Q : (Vertex 4 → K) → K` as a parameterless 4-cube equation
`Q f = 0`. -/
def equation (Q : (Vertex 4 → K) → K) : Cube.Equation 4 Unit K := fun _ f ↦ Q f = 0

/-- Five-cube consistency (`paper/o1-bhcc.tex`, Definition 2.1): there exists a nonzero
polynomial `h` on the `26` initial vertices of the 5-cube such that every initial assignment
with `h(a) ≠ 0` extends uniquely to all `32` vertices satisfying all `10` four-cube faces. -/
def Consistent5 (Q : (Vertex 4 → K) → K) : Prop :=
  ∃ h : MvPolynomial (InitialVertex 4) K, (∃ a, eval a h ≠ 0) ∧
    Cube.ConsistentOn (equation Q) fun _ a ↦ eval a h ≠ 0

/-- Pullback of a 4-cube configuration `f` by the inverse of parity-wise Möbius gauge `γ`
at base parity `b`. -/
def pull (γ : MobPair K) (b : Bool) (f : Vertex 4 → K) : Vertex 4 → K :=
  fun v ↦ mob (component γ (vertexParity b v))⁻¹ (f v)

/-- Pole-free solution locus of the Möbius-transformed equation `actSystem γ (autonomous Q) b`
(`paper/o1-bhcc.tex`, Section 2). -/
def SolLocus (Q : (Vertex 4 → K) → K) (γ : MobPair K) (b : Bool) : Set (Vertex 4 → K) :=
  {f | LocalPoleFree γ b f ∧ actSystem γ (autonomous Q) b f}

/-- Transported admissible domain: pole-free configurations whose Möbius pullback lies in
`A.Domain` (`paper/o1-bhcc.tex`, Definition 2.4). -/
def TransDomain {Q : (Vertex 4 → K) → K} (A : AdmissibleData Q) (γ : MobPair K) (b : Bool) :
    Set (Vertex 4 → K) :=
  {f | LocalPoleFree γ b f ∧ pull γ b f ∈ A.Domain}

/-- Zariski-genericity of a subset `D` inside a locus `Z`: `Z ∩ D` is nonempty and every
polynomial nonvanishing somewhere on `Z` also does not vanish identically on `Z ∩ D`
(`paper/o1-bhcc.tex`, Definition 2.3). -/
def GenericIn (D Z : Set (Vertex 4 → K)) : Prop :=
  (Z ∩ D).Nonempty ∧
    ∀ g : MvPolynomial (Vertex 4) K, (∃ f ∈ Z, eval f g ≠ 0) → ∃ f ∈ Z ∩ D, eval f g ≠ 0

/-- A formal two-variable rational function `num / den` on an edge pair `(x, y)`. -/
structure RatFun2 (K : Type*) [Field K] where
  /-- Numerator polynomial in two variables. -/
  num : MvPolynomial (Fin 2) K
  /-- Denominator polynomial in two variables. -/
  den : MvPolynomial (Fin 2) K

/-- Evaluate a two-variable rational function `φ` at `(x, y)` as `φ.num(x, y) / φ.den(x, y)`. -/
def RatFun2.eval (φ : RatFun2 K) (x y : K) : K :=
  MvPolynomial.eval ![x, y] φ.num / MvPolynomial.eval ![x, y] φ.den

/-- Nonvanishing of the denominator `φ.den(x, y) ≠ 0`, where `φ` is regular. -/
def RatFun2.Defined (φ : RatFun2 K) (x y : K) : Prop := MvPolynomial.eval ![x, y] φ.den ≠ 0

/-- A rational edge-potential reduction of `Q` along coordinate direction `i : Fin 4` under
parity-wise Möbius gauge `(γ, b)` (`paper/o1-bhcc.tex`, Section 2): on a principal open set
`{h ≠ 0}` generic in `SolLocus Q γ b` where all maps are regular, the 16-vertex equation is
equivalent to an 8-vertex relation `R` on the eight rational edge potentials
`φ w (f (i=0, w), f (i=1, w))`. -/
def PotentialLift (Q : (Vertex 4 → K) → K) (i : Fin 4) (γ : MobPair K) (b : Bool)
    (φ : Vertex 3 → RatFun2 K) (R : (Vertex 3 → K) → Prop) (h : MvPolynomial (Vertex 4) K) :
    Prop :=
  GenericIn {f | eval f h ≠ 0} (SolLocus Q γ b) ∧ ∀ f, eval f h ≠ 0 →
    LocalPoleFree γ b f ∧
      (∀ w, (φ w).Defined (f (Fin.insertNth i false w)) (f (Fin.insertNth i true w))) ∧
      (actSystem γ (autonomous Q) b f ↔
        R fun w ↦ (φ w).eval (f (Fin.insertNth i false w)) (f (Fin.insertNth i true w)))

/-- Essentiality clause **E1-edge** (`paper/o1-bhcc.tex`, Definition 2.4): `Q` admits no
rational edge-potential reduction along any of the four coordinate directions under any
parity-wise Möbius gauge. -/
def E1Edge (Q : (Vertex 4 → K) → K) : Prop :=
  ∀ i γ b φ R h, ¬ PotentialLift Q i γ b φ R h

/-- Disguised affine-linearization predicate on a domain `D`: there exists a nonzero linear
functional `ℓ ≠ 0` and constant `c₀` such that on the pole-free part of `D` (assumed
inhabited), the Möbius-transformed equation agrees with `c₀ + ∑ v, ℓ v * f v = 0`
(`paper/o1-bhcc.tex`, Definition 2.4). -/
def LinearOn (Q : (Vertex 4 → K) → K) (γ : MobPair K) (b : Bool) (c₀ : K) (ℓ : Vertex 4 → K)
    (D : Set (Vertex 4 → K)) : Prop :=
  ℓ ≠ 0 ∧ (∃ f ∈ D, LocalPoleFree γ b f) ∧
    ∀ f ∈ D, LocalPoleFree γ b f → (actSystem γ (autonomous Q) b f ↔ c₀ + ∑ v, ℓ v * f v = 0)

/-- Essentiality clause **E3-core** (`paper/o1-bhcc.tex`, Definition 2.4): no parity-wise
Möbius gauge turns `Q` into a nonzero affine-linear relation on the transported admissible
domain `TransDomain A γ b`. (Over algebraically closed fields of characteristic zero,
`E1Edge` already implies `E3Core` on the irreducible admissible locus; see
`IntegrableSystems.BHCC.isBHCCPoly_iff_without_e3`.) -/
def E3Core (Q : (Vertex 4 → K) → K) (A : AdmissibleData Q) : Prop :=
  ∀ γ b c₀ ℓ, ¬ LinearOn Q γ b c₀ ℓ (TransDomain A γ b)

/-- Polynomial evaluation map `f ↦ eval f P` viewing `P : MvPolynomial (Vertex 4) K` as a
scalar function on 4-cube configurations. -/
def polyFn (P : MvPolynomial (Vertex 4) K) : (Vertex 4 → K) → K := fun f ↦ eval f P

/-- Absolute irreducibility of `P`: irreducibility after scalar extension to `AlgebraicClosure K`
(`paper/o1-bhcc.tex`, Definition 2.4(i)). -/
def AbsIrreducible {σ : Type*} (P : MvPolynomial σ K) : Prop :=
  Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) P)

/-- **Essential five-cube consistency (`EC_5`)** for an arbitrary autonomous scalar polynomial
`P : MvPolynomial (Vertex 4) K` (`paper/o1-bhcc.tex`, Definition 2.4):
(i) `P` is absolutely irreducible;
(ii) there exists an admissible family `A` whose domain is Zariski-generic in `{P = 0}`;
(iii) `P = 0` is five-cube consistent (`Consistent5`, Definition 2.1); and
(iv) both essentiality clauses `E1Edge` and `E3Core` hold with respect to `A`. -/
def IsBHCCPoly (P : MvPolynomial (Vertex 4) K) : Prop :=
  AbsIrreducible P ∧ ∃ A : AdmissibleData (polyFn P),
    GenericIn A.Domain (SolLocus (polyFn P) 1 false) ∧
      Consistent5 (polyFn P) ∧ E1Edge (polyFn P) ∧ E3Core (polyFn P) A

end Spec

namespace GlobalO1

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- **Main Theorem (Theorem 1.2 of `paper/o1-bhcc.tex`):** Over any algebraically closed field
`K` of characteristic zero, no polynomial `P : MvPolynomial (Vertex 4) K` (without any symmetry,
degree, multiaffinity, or regular constant-background assumption) is essentially five-cube
consistent (`IsBHCCPoly`). -/
theorem no_bhcc_poly (P : MvPolynomial (Vertex 4) K) : ¬ IsBHCCPoly P := by
  sorry

end GlobalO1

end BHCC

end IntegrableSystems
