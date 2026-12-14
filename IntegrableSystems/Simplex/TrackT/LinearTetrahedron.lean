module

public import IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3
public import IntegrableSystems.Simplex.GroupTetrahedronMaps
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Finite matrix criterion for scalar linear tetrahedron maps (Track T5f)

This is the scalar-block matrix form of the finite linear test in
Igonin–Kolesov–Konstantinou-Rizos–Preobrazhenskaia, arXiv:2106.09130,
§3, Proposition 3.2, equations (14)–(15). The four supported updates are represented by
explicit `6 × 6` matrices. This file proves the matrix criterion directly over a commutative
ring; it does not identify a nonlinear differential with these matrices.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.LinearTetrahedron

open RefactorizationPrinciple GroupTetrahedronMaps LocalTetrahedron3x3
open Matrix

variable {K : Type*} [CommRing K]

/-- The scalar linear triple map with coefficient matrix `m`. -/
def linearMap (m : Matrix (Fin 3) (Fin 3) K) (q : Triple K) : Triple K :=
  let v := m *ᵥ ![q.1, q.2.1, q.2.2]
  (v 0, v 1, v 2)

/-- The `123` supported linear update is multiplication by the embedded matrix. -/
theorem step123_eq (m : Matrix (Fin 3) (Fin 3) K) (x : State K) :
    step₁₂₃ (linearMap m) x = emb123 m *ᵥ x := by
  funext i
  fin_cases i
  all_goals simp [step₁₂₃, onTriple, readTriple, linearMap, emb123, mulVec, dotProduct,
    Fin.sum_univ_succ]

local macro "supported_linear " s:ident e:ident : tactic =>
  `(tactic| (funext i; fin_cases i <;>
    simp [$s:ident, onTriple, readTriple, linearMap, $e:ident, mulVec, dotProduct,
      Fin.sum_univ_succ]))

/-- The `145` supported linear update is its embedded matrix. -/
theorem step145_eq (m : Matrix (Fin 3) (Fin 3) K) (x : State K) :
    step₁₂₄ (linearMap m) x = emb145 m *ᵥ x := by
  supported_linear step₁₂₄ emb145

/-- The `246` supported linear update is its embedded matrix. -/
theorem step246_eq (m : Matrix (Fin 3) (Fin 3) K) (x : State K) :
    step₁₃₄ (linearMap m) x = emb246 m *ᵥ x := by
  supported_linear step₁₃₄ emb246

/-- The `356` supported linear update is its embedded matrix. -/
theorem step356_eq (m : Matrix (Fin 3) (Fin 3) K) (x : State K) :
    step₂₃₄ (linearMap m) x = emb356 m *ᵥ x := by
  supported_linear step₂₃₄ emb356

/-- Linear tetrahedron consistency is one finite `6 × 6` matrix identity. -/
theorem isTetrahedronMap_iff (m : Matrix (Fin 3) (Fin 3) K) :
    IsTetrahedronMap (linearMap m) ↔
      emb356 m * emb246 m * emb145 m * emb123 m =
        emb123 m * emb145 m * emb246 m * emb356 m := by
  simp only [IsTetrahedronMap, leftPath, rightPath, step123_eq, step145_eq, step246_eq,
    step356_eq, mulVec_mulVec, ← Matrix.ext_iff_mulVec, mul_assoc]

/-- A polynomial triple map with coefficients in the base ring. -/
noncomputable def polynomialMap (P : Fin 3 → MvPolynomial (Fin 3) K)
    (q : Triple K) : Triple K :=
  let v := fun i ↦ MvPolynomial.eval ![q.1, q.2.1, q.2.2] (P i)
  (v 0, v 1, v 2)

/-- The evaluated formal Jacobian of the polynomial triple map. -/
noncomputable def jacobian (P : Fin 3 → MvPolynomial (Fin 3) K)
    (q : Triple K) : Matrix (Fin 3) (Fin 3) K :=
  fun i j ↦ MvPolynomial.eval ![q.1, q.2.1, q.2.2] (MvPolynomial.pderiv j (P i))

/-- The full tangent update records both the moving background and its variation. -/
noncomputable def tangentMap (P : Fin 3 → MvPolynomial (Fin 3) K)
    (q : Triple (K × K)) : Triple (K × K) :=
  let x : Triple K := (q.1.1, q.2.1.1, q.2.2.1)
  let dx : Triple K := (q.1.2, q.2.1.2, q.2.2.2)
  let y := polynomialMap P x
  let dy := linearMap (jacobian P x) dx
  ((y.1, dy.1), (y.2.1, dy.2.1), (y.2.2, dy.2.2))

/-- T5f obligation, proved in `PolynomialDifferentialTetrahedron`: polynomial identities
differentiate along their actual background paths. Infinitude prevents interpreting
identities of finite-field functions as formal
polynomial identities. This definition records the original target without changing its hypotheses. -/
def PolynomialDifferentialTetrahedronObligation (F : Type*) [Field F] [Infinite F] : Prop :=
  ∀ P : Fin 3 → MvPolynomial (Fin 3) F,
    IsTetrahedronMap (polynomialMap P) → IsTetrahedronMap (tangentMap P)

end IntegrableSystems.Simplex.TrackT.LinearTetrahedron
