module

public import IntegrableSystems.BHCC.GlobalO1Branch1.PairDeg2
public import IntegrableSystems.BHCC.GlobalO1Branch1.Branch1HighDegDirect

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch1.DirectBridge

open Cube MvPolynomial
open IntegrableSystems.BHCC.AllMinusAllDeg
open LayeredDerivatives
open IntegrableSystems.BHCC.QuadricCert
open IntegrableSystems.BHCC.QuadricCert.Torus

variable {K : Type*} [Field K]

theorem sum_slice_explicit (f : SliceVertex → K) :
    ∑ s, f s = f ∅ + (f {0} + (f {1} + (f {2} + (f {0, 1} +
      (f {0, 2} + (f {1, 2} + f {0, 1, 2})))))) := by
  rw [sliceVertices_explicit]
  repeat rw [Finset.sum_insert (by decide)]
  simp only [Finset.sum_singleton]

/-- The Boolean-function and finite-subset presentations of the four-cube. -/
def vertexEquivCube : Vertex 4 ≃ CubeVertex where
  toFun v := Finset.univ.filter (fun i ↦ v i = true)
  invFun s i := decide (i ∈ s)
  left_inv v := by
    funext i
    simp
  right_inv s := by
    ext i
    simp

@[simp] theorem mem_vertexEquivCube (v : Vertex 4) (i : Fin 4) :
    i ∈ vertexEquivCube v ↔ v i = true := by
  simp [vertexEquivCube]

/-- Segre-normalized coordinates, with the cube variables renamed to subsets. -/
noncomputable def normalize (r : Fin 4 → K) (F : MvPolynomial (Vertex 4) K) :
    MvPolynomial CubeVertex K :=
  rename vertexEquivCube (diagScale (fun v ↦ (segreWeight r (vertexEquivCube v))⁻¹) F)

theorem eval_normalize (r : Fin 4 → K) (F : MvPolynomial (Vertex 4) K)
    (x : CubeVertex → K) :
    eval x (normalize r F) =
      eval (fun v ↦ x (vertexEquivCube v) / segreWeight r (vertexEquivCube v)) F := by
  simp [normalize, eval_rename, eval_diagScale, div_eq_mul_inv, mul_comm]

theorem normalize_eq_zero_iff {r : Fin 4 → K} (hr : ∀ i, r i ≠ 0)
    (F : MvPolynomial (Vertex 4) K) : normalize r F = 0 ↔ F = 0 := by
  rw [normalize, ← map_zero (rename (vertexEquivCube : Vertex 4 → CubeVertex)),
    (rename_injective vertexEquivCube vertexEquivCube.injective).eq_iff]
  exact diagScale_eq_zero_iff (fun v ↦ inv_ne_zero (segreWeight_ne_zero hr _)) F

theorem homogeneous_iff {V : Type*} [Fintype V] [DecidableEq V]
    (d : ℕ) (F : MvPolynomial V K) :
    HomogeneousSquarefreeOn d F ↔ homogSqPart d F = F := by
  unfold HomogeneousSquarefreeOn homogSqPart
  simp only [squarefreeExponent, ← monomial_sqExp, C_mul_monomial, mul_one, sqExp]
  exact eq_comm

theorem normalize_homogeneous {d : ℕ} {r : Fin 4 → K}
    {F : MvPolynomial (Vertex 4) K} (hF : homogSqPart d F = F) :
    HomogeneousSquarefreeOn d (normalize r F) := by
  exact ((homogeneous_iff d _).mpr (homogSqPart_diagScale d _ hF)).highDeg_rename_equiv
    vertexEquivCube

def sliceBoolVertex (k : Fin 4) (b : Bool) (s : SliceVertex) : Vertex 4 :=
  Fin.insertNth k b (fun i ↦ decide (i ∈ s))

theorem vertexEquivCube_sliceBoolVertex (k : Fin 4) (b : Bool) (s : SliceVertex) :
    vertexEquivCube (sliceBoolVertex k b s) = cubeVertex k (b, s) := by
  revert k b s
  decide +kernel

def doubleVertex (k : Fin 4) (p : Bool × Bool × SliceVertex) : Vertex 5 :=
  Fin.insertNth k.castSucc p.1 (sliceBoolVertex k p.2.1 p.2.2)

theorem doubleVertex_bijective (k : Fin 4) : Function.Bijective (doubleVertex k) := by
  revert k
  decide +kernel

noncomputable def doubleVertexEquiv (k : Fin 4) :
    (Bool × Bool × SliceVertex) ≃ Vertex 5 :=
  Equiv.ofBijective (doubleVertex k) (doubleVertex_bijective k)

theorem doubleVertex_succ (k : Fin 4) (b c : Bool) (s : SliceVertex) :
    Fin.insertNth k.succ b (sliceBoolVertex k c s) = doubleVertex k (c, b, s) := by
  revert k b c s
  decide +kernel

def doubleParts (k : Fin 4) (v : Vertex 5) : Bool × Bool × SliceVertex :=
  (v k.castSucc, v k.succ,
    Finset.univ.filter (fun i ↦ v (k.castSucc.succAbove (k.succAbove i)) = true))

theorem doubleParts_doubleVertex (k : Fin 4) (p : Bool × Bool × SliceVertex) :
    doubleParts k (doubleVertex k p) = p := by
  revert k p
  decide +kernel

def sliceWeight (r : Fin 4 → K) (k : Fin 4) (s : SliceVertex) : K :=
  ∏ i : Fin 3, if i ∈ s then 1 else r (k.succAbove i)

theorem segreWeight_eq_prod (r : Fin 4 → K) (v : CubeVertex) :
    segreWeight r v = ∏ i : Fin 4, if i ∈ v then 1 else r i := by
  simp [segreWeight, Finset.prod_ite, Finset.sdiff_eq_filter]

theorem segreWeight_cubeVertex (r : Fin 4 → K) (k : Fin 4)
    (b : Bool) (s : SliceVertex) :
    segreWeight r (cubeVertex k (b, s)) = (if b then 1 else r k) * sliceWeight r k s := by
  rw [← vertexEquivCube_sliceBoolVertex, segreWeight_eq_prod, Fin.prod_univ_succAbove _ k]
  simp [sliceBoolVertex, sliceWeight]

def sliceData (r : Fin 4 → K) (k : Fin 4) (A B C D : Slice K)
    (p : Bool × Bool × SliceVertex) : K :=
  (if p.1 then (if p.2.1 then r k * D p.2.2 else C p.2.2)
   else (if p.2.1 then B p.2.2 else A p.2.2 / r k)) / sliceWeight r k p.2.2

def sliceAssignment (r : Fin 4 → K) (k : Fin 4) (A B C D : Slice K) :
    Vertex 5 → K :=
  fun v ↦ sliceData r k A B C D (doubleParts k v)

@[simp] theorem sliceAssignment_doubleVertex (r : Fin 4 → K) (k : Fin 4)
    (A B C D : Slice K) (p : Bool × Bool × SliceVertex) :
    sliceAssignment r k A B C D (doubleVertex k p) = sliceData r k A B C D p := by
  exact congrArg (sliceData r k A B C D) (doubleParts_doubleVertex k p)

def rawFace (r : Fin 4 → K) (x : Vertex 5 → K) (j : Fin 5) (b : Bool) : K :=
  ∑ u : Fin 16, segreGrad r u * x (Fin.insertNth j b (vtx u))

end IntegrableSystems.BHCC.GlobalO1Branch1.DirectBridge
