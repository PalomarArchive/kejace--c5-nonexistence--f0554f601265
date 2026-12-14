module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic

/-!
# The four local-tetrahedron matrix shapes (Track T3)

Chirkov–Konstantinou-Rizos, arXiv:2403.17070, §2.2, equations (4)–(5),
and §3, Theorem 3.1, equations (8)–(12) (`matrix-forms` and `corr-A`–`corr-D`).

We check the polynomial correspondence for each displayed shape over a commutative ring.
The completeness assertion of Theorem 3.1 is not proved here; the source does not supply
an exhaustive classification argument. These are local matrix correspondences, not
4-simplex maps or scalar lattice consistency statements.
-/

@[expose] public section

namespace IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3

variable {K : Type*} [CommRing K]

/-- The block on coordinates 1, 2, 3, with the identity on the other coordinates. -/
def emb123 (m : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 6) (Fin 6) K :=
  !![m 0 0, m 0 1, m 0 2, 0, 0, 0;
     m 1 0, m 1 1, m 1 2, 0, 0, 0;
     m 2 0, m 2 1, m 2 2, 0, 0, 0;
     0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 1]

/-- The block on coordinates 1, 4, 5. -/
def emb145 (m : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 6) (Fin 6) K :=
  !![m 0 0, 0, 0, m 0 1, m 0 2, 0;
     0, 1, 0, 0, 0, 0;
     0, 0, 1, 0, 0, 0;
     m 1 0, 0, 0, m 1 1, m 1 2, 0;
     m 2 0, 0, 0, m 2 1, m 2 2, 0;
     0, 0, 0, 0, 0, 1]

/-- The block on coordinates 2, 4, 6. -/
def emb246 (m : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 6) (Fin 6) K :=
  !![1, 0, 0, 0, 0, 0;
     0, m 0 0, 0, m 0 1, 0, m 0 2;
     0, 0, 1, 0, 0, 0;
     0, m 1 0, 0, m 1 1, 0, m 1 2;
     0, 0, 0, 0, 1, 0;
     0, m 2 0, 0, m 2 1, 0, m 2 2]

/-- The block on coordinates 3, 5, 6. -/
def emb356 (m : Matrix (Fin 3) (Fin 3) K) : Matrix (Fin 6) (Fin 6) K :=
  !![1, 0, 0, 0, 0, 0;
     0, 1, 0, 0, 0, 0;
     0, 0, m 0 0, 0, m 0 1, m 0 2;
     0, 0, 0, 1, 0, 0;
     0, 0, m 1 0, 0, m 1 1, m 1 2;
     0, 0, m 2 0, 0, m 2 1, m 2 2]

/-- The local tetrahedron equation, with the source's input/output orientation. -/
def LocalEquation {X : Type*} (L : X → Matrix (Fin 3) (Fin 3) K)
    (x y z t u v w r : X) : Prop :=
  emb123 (L u) * emb145 (L v) * emb246 (L w) * emb356 (L r) =
    emb356 (L t) * emb246 (L z) * emb145 (L y) * emb123 (L x)

/-- Shape A, equation `matrix-forms`. -/
def shapeA (x : Fin 5 → K) : Matrix (Fin 3) (Fin 3) K :=
  !![x 0, x 1, 0; x 2, x 3, 0; 0, 0, x 4]

/-- Shape B, equation `matrix-forms`. -/
def shapeB (x : Fin 5 → K) : Matrix (Fin 3) (Fin 3) K :=
  !![x 0, x 1, 0; x 2, x 3, x 4; 0, 0, 0]

/-- Shape C, equation `matrix-forms`. -/
def shapeC (x : Fin 4 → K) : Matrix (Fin 3) (Fin 3) K :=
  !![0, x 0, 0; x 1, 0, x 2; 0, x 3, 0]

/-- Shape D, equation `matrix-forms`. -/
def shapeD (x : Fin 3 → K) : Matrix (Fin 3) (Fin 3) K :=
  !![0, 0, 0; x 0, 0, 0; 0, x 1, x 2]

/-- Equation `corr-D`, with zero-based coordinate indices. -/
def CorrD (x y z t _u v w r : Fin 3 → K) : Prop :=
  v 0 = x 0 * z 0 ∧ v 1 * w 0 = t 0 * x 1 ∧
  r 0 * v 2 = t 0 * x 2 ∧ w 1 = t 1 * y 1 ∧
  r 1 * w 2 = t 1 * y 2 ∧ r 2 * w 2 = t 2 * z 2

/-- Equation `corr-A`. The source typo `t_1,x_5` is read as the matrix-verified product
`t_1 x_5`; this correction is explicit rather than a literal transcription. -/
def CorrA (x y z t u v w r : Fin 5 → K) : Prop :=
  u 0 * v 0 = x 0 * y 0 ∧
  u 1 * w 0 + u 0 * v 1 * w 2 = x 1 * y 0 ∧
  u 1 * w 1 + u 0 * v 1 * w 3 = y 1 ∧
  u 2 * v 0 = x 2 * z 0 + x 0 * y 2 * z 1 ∧
  u 3 * w 0 + u 2 * v 1 * w 2 = x 3 * z 0 + x 1 * y 2 * z 1 ∧
  u 3 * w 1 + u 2 * v 1 * w 3 = y 3 * z 1 ∧
  r 0 * u 4 = t 0 * x 4 ∧ r 1 * u 4 = t 1 * y 4 ∧
  v 2 = x 2 * z 2 + x 0 * y 2 * z 3 ∧
  v 3 * w 2 = x 3 * z 2 + x 1 * y 2 * z 3 ∧
  v 3 * w 3 = y 3 * z 3 ∧
  r 2 * v 4 = t 2 * x 4 ∧ r 3 * v 4 = t 3 * y 4 ∧ r 4 * w 4 = t 4 * z 4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- Shape A's local equation is `corr-A`, with its displayed comma typo corrected. -/
theorem localEquation_shapeA_iff (x y z t u v w r : Fin 5 → K) :
    LocalEquation shapeA x y z t u v w r ↔ CorrA x y z t u v w r := by
  simp [LocalEquation, emb123, emb145, emb246, emb356, shapeA, CorrA,
    mul_comm, mul_left_comm, mul_assoc, and_comm, and_left_comm, and_assoc, add_comm]

/-- Equation `corr-B`. Neither the input `t` nor the last coordinate of `w` occurs. -/
def CorrB (x y z _t u v w r : Fin 5 → K) : Prop :=
  u 0 * v 0 = x 0 * y 0 ∧
  u 1 * w 0 + u 0 * v 1 * w 2 = x 1 * y 0 ∧
  u 1 * w 1 + u 0 * v 1 * w 3 = y 1 ∧
  u 2 * v 0 = x 2 * z 0 + x 0 * y 2 * z 1 ∧
  u 3 * w 0 + u 2 * v 1 * w 2 = x 3 * z 0 + x 1 * y 2 * z 1 ∧
  u 3 * w 1 + u 2 * v 1 * w 3 = y 3 * z 1 ∧
  r 0 * u 4 = x 4 * z 0 ∧ r 1 * u 4 = y 4 * z 1 ∧
  v 2 = x 2 * z 2 + x 0 * y 2 * z 3 ∧
  v 3 * w 2 = x 3 * z 2 + x 1 * y 2 * z 3 ∧
  v 3 * w 3 = y 3 * z 3 ∧
  r 2 * v 4 = x 4 * z 2 ∧ r 3 * v 4 = y 4 * z 3 ∧ r 4 * v 4 = z 4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- Shape B's local matrix equation is exactly `corr-B`, over any commutative ring. -/
theorem localEquation_shapeB_iff (x y z t u v w r : Fin 5 → K) :
    LocalEquation shapeB x y z t u v w r ↔ CorrB x y z t u v w r := by
  simp [LocalEquation, emb123, emb145, emb246, emb356, shapeB, CorrB,
    mul_comm, mul_left_comm, mul_assoc, and_comm, and_left_comm, and_assoc, add_comm]
  simp [funext_iff, Fin.forall_fin_succ]

/-- Equation `corr-C`, with zero-based coordinate indices. -/
def CorrC (x y z t u v w r : Fin 4 → K) : Prop :=
  u 0 * w 0 = y 0 ∧ u 1 * v 0 * w 1 = x 0 * y 1 * z 0 ∧
  r 0 * u 2 + r 3 * u 1 * v 0 * w 2 = y 2 * z 0 ∧
  u 3 * w 0 = t 0 * y 3 ∧ v 1 = x 1 * z 1 ∧
  r 1 * v 2 = x 2 * z 1 ∧ r 2 * v 2 = z 2 ∧
  v 3 * w 1 = t 1 * x 3 + t 2 * x 0 * y 1 * z 3 ∧
  r 3 * v 3 * w 2 = t 2 * y 2 * z 3 ∧ w 3 = t 3 * y 3

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- Shape C's local matrix equation is exactly `corr-C`, over any commutative ring. -/
theorem localEquation_shapeC_iff (x y z t u v w r : Fin 4 → K) :
    LocalEquation shapeC x y z t u v w r ↔ CorrC x y z t u v w r := by
  simp [LocalEquation, emb123, emb145, emb246, emb356, shapeC, CorrC,
    mul_comm, mul_left_comm, mul_assoc, and_comm, and_left_comm, and_assoc,
    add_comm]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- Shape D's local matrix equation is exactly `corr-D`, over any commutative ring. -/
theorem localEquation_shapeD_iff (x y z t u v w r : Fin 3 → K) :
    LocalEquation shapeD x y z t u v w r ↔ CorrD x y z t u v w r := by
  simp [LocalEquation, emb123, emb145, emb246, emb356, shapeD, CorrD,
    mul_comm, and_comm, and_left_comm, and_assoc]

/-- An explicit one-parameter family in A's zero-input fibre; no genericity is asserted. -/
theorem shapeA_zero_fibre (a : K) :
    LocalEquation shapeA 0 0 0 0 ![a, 0, 0, 0, 0] 0 0 0 := by
  simp [localEquation_shapeA_iff, CorrA]

/-- An explicit one-parameter family in B's zero-input fibre. -/
theorem shapeB_zero_fibre (a : K) :
    LocalEquation shapeB 0 0 0 0 ![a, 0, 0, 0, 0] 0 0 0 := by
  simp [localEquation_shapeB_iff, CorrB]

/-- An explicit one-parameter family in C's zero-input fibre. -/
theorem shapeC_zero_fibre (a : K) :
    LocalEquation shapeC 0 0 0 0 ![a, 0, 0, 0] 0 0 0 := by
  simp [localEquation_shapeC_iff, CorrC]

/-- Shape D has a solution for every input and every choice of `u`, without division. -/
theorem shapeD_solution (x y z t u : Fin 3 → K) :
    LocalEquation shapeD x y z t u ![x 0 * z 0, 1, 1]
      ![t 0 * x 1, t 1 * y 1, 1] ![t 0 * x 2, t 1 * y 2, t 2 * z 2] := by
  simp [localEquation_shapeD_iff, CorrD]

end IntegrableSystems.Simplex.TrackT.LocalTetrahedron3x3
