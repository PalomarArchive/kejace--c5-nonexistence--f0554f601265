import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# Comparator challenge: Problem O1 (Non-Existence of Multiaffine 4D BHCC Polynomials)

Trusted statements importing ONLY Mathlib, judged by `lake comparator`
(Lean + NanoDa + `con-ron`) against `Solution.lean`.
-/

namespace IntegrableSystems

abbrev Configuration (Site K : Type*) := Site → K

namespace Cube

abbrev Vertex (n : ℕ) := Fin n → Bool

def weight {n : ℕ} (v : Vertex n) : ℕ :=
  ((Finset.univ : Finset (Fin n)).filter fun i => v i = true).card

abbrev Equation (n : ℕ) (P K : Type*) :=
  (Fin n → P) → Configuration (Vertex n) K → Prop

abbrev InitialVertex (n : ℕ) := {v : Vertex (n + 1) // weight v < n}

abbrev InitialData (n : ℕ) (K : Type*) := Configuration (InitialVertex n) K

def SatisfiesFaces {n : ℕ} {P K : Type*} (Q : Equation n P K)
    (p : Fin (n + 1) → P) (f : Vertex (n + 1) → K) : Prop :=
  ∀ (i : Fin (n + 1)) (b : Bool),
    Q (fun j => p (i.succAbove j)) (fun v => f (Fin.insertNth i b v))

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

def mob (g : GL (Fin 2) K) (x : K) : K := (g 0 0 * x + g 0 1) / (g 1 0 * x + g 1 1)

def NonPole (g : GL (Fin 2) K) (x : K) : Prop := g 1 0 * x + g 1 1 ≠ 0

abbrev MobPair (K : Type*) [Field K] := GL (Fin 2) K × GL (Fin 2) K

def component (γ : MobPair K) (b : Bool) : GL (Fin 2) K := if b then γ.2 else γ.1

abbrev LatticeSystem (K : Type*) := Bool → (Vertex 4 → K) → Prop

def autonomous (Q : (Vertex 4 → K) → K) : LatticeSystem K := fun _ f ↦ Q f = 0

def vertexParity (b : Bool) (v : Vertex 4) : Bool := xor b (decide (Odd (weight v)))

def actSystem (γ : MobPair K) (S : LatticeSystem K) : LatticeSystem K :=
  fun b f ↦ S b fun v ↦ mob (component γ (vertexParity b v))⁻¹ (f v)

def LocalPoleFree (γ : MobPair K) (b : Bool) (f : Vertex 4 → K) : Prop :=
  ∀ v, NonPole (component γ (vertexParity b v))⁻¹ (f v)

def UniquelySolvableAt (Q : (Vertex 4 → K) → K) (v : Vertex 4)
    (g : MvPolynomial (Vertex 4) K) : Prop :=
  (∀ f y, eval (Function.update f v y) g = eval f g) ∧ (∃ f, eval f g ≠ 0) ∧
    ∀ f, eval f g ≠ 0 → ∃! y, Q (Function.update f v y) = 0

structure AdmissibleData (Q : (Vertex 4 → K) → K) where
  witness : Vertex 4 → MvPolynomial (Vertex 4) K
  solvable : ∀ v, UniquelySolvableAt Q v (witness v)

def AdmissibleData.Domain {Q : (Vertex 4 → K) → K} (A : AdmissibleData Q) :
    Set (Vertex 4 → K) :=
  {f | ∀ v, eval f (A.witness v) ≠ 0}

def equation (Q : (Vertex 4 → K) → K) : Cube.Equation 4 Unit K := fun _ f ↦ Q f = 0

def Consistent5 (Q : (Vertex 4 → K) → K) : Prop :=
  ∃ h : MvPolynomial (InitialVertex 4) K, (∃ a, eval a h ≠ 0) ∧
    Cube.ConsistentOn (equation Q) fun _ a ↦ eval a h ≠ 0

def pull (γ : MobPair K) (b : Bool) (f : Vertex 4 → K) : Vertex 4 → K :=
  fun v ↦ mob (component γ (vertexParity b v))⁻¹ (f v)

def SolLocus (Q : (Vertex 4 → K) → K) (γ : MobPair K) (b : Bool) : Set (Vertex 4 → K) :=
  {f | LocalPoleFree γ b f ∧ actSystem γ (autonomous Q) b f}

def TransDomain {Q : (Vertex 4 → K) → K} (A : AdmissibleData Q) (γ : MobPair K) (b : Bool) :
    Set (Vertex 4 → K) :=
  {f | LocalPoleFree γ b f ∧ pull γ b f ∈ A.Domain}

def GenericIn (D Z : Set (Vertex 4 → K)) : Prop :=
  (Z ∩ D).Nonempty ∧
    ∀ g : MvPolynomial (Vertex 4) K, (∃ f ∈ Z, eval f g ≠ 0) → ∃ f ∈ Z ∩ D, eval f g ≠ 0

structure RatFun2 (K : Type*) [Field K] where
  num : MvPolynomial (Fin 2) K
  den : MvPolynomial (Fin 2) K

def RatFun2.eval (φ : RatFun2 K) (x y : K) : K :=
  MvPolynomial.eval ![x, y] φ.num / MvPolynomial.eval ![x, y] φ.den

def RatFun2.Defined (φ : RatFun2 K) (x y : K) : Prop := MvPolynomial.eval ![x, y] φ.den ≠ 0

def PotentialLift (Q : (Vertex 4 → K) → K) (i : Fin 4) (γ : MobPair K) (b : Bool)
    (φ : Vertex 3 → RatFun2 K) (R : (Vertex 3 → K) → Prop) (h : MvPolynomial (Vertex 4) K) :
    Prop :=
  GenericIn {f | eval f h ≠ 0} (SolLocus Q γ b) ∧ ∀ f, eval f h ≠ 0 →
    LocalPoleFree γ b f ∧
      (∀ w, (φ w).Defined (f (Fin.insertNth i false w)) (f (Fin.insertNth i true w))) ∧
      (actSystem γ (autonomous Q) b f ↔
        R fun w ↦ (φ w).eval (f (Fin.insertNth i false w)) (f (Fin.insertNth i true w)))

def E1Edge (Q : (Vertex 4 → K) → K) : Prop :=
  ∀ i γ b φ R h, ¬ PotentialLift Q i γ b φ R h

def LinearOn (Q : (Vertex 4 → K) → K) (γ : MobPair K) (b : Bool) (c₀ : K) (ℓ : Vertex 4 → K)
    (D : Set (Vertex 4 → K)) : Prop :=
  ℓ ≠ 0 ∧ (∃ f ∈ D, LocalPoleFree γ b f) ∧
    ∀ f ∈ D, LocalPoleFree γ b f → (actSystem γ (autonomous Q) b f ↔ c₀ + ∑ v, ℓ v * f v = 0)

def E3Core (Q : (Vertex 4 → K) → K) (A : AdmissibleData Q) : Prop :=
  ∀ γ b c₀ ℓ, ¬ LinearOn Q γ b c₀ ℓ (TransDomain A γ b)

def polyFn (P : MvPolynomial (Vertex 4) K) : (Vertex 4 → K) → K := fun f ↦ eval f P

def AbsIrreducible {σ : Type*} (P : MvPolynomial σ K) : Prop :=
  Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) P)

def IsBHCCPoly (P : MvPolynomial (Vertex 4) K) : Prop :=
  AbsIrreducible P ∧ ∃ A : AdmissibleData (polyFn P),
    GenericIn A.Domain (SolLocus (polyFn P) 1 false) ∧
      Consistent5 (polyFn P) ∧ E1Edge (polyFn P) ∧ E3Core (polyFn P) A

end Spec

namespace GlobalO1

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

theorem not_isBHCCPoly
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) : False := by
  sorry

theorem no_bhcc_poly (P : MvPolynomial (Vertex 4) K) : ¬ IsBHCCPoly P := by
  sorry

end GlobalO1

end BHCC

end IntegrableSystems
