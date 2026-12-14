/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12OffCore11
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12Type

/-!
# Unconditional Closure of All 15 Exceptional Leaves of `Sing {1,2}`

This module combines:
* `World2S2ZSing12CoreLink` (`false_of_sing12_core`: unconditional core elimination),
* `World2S2ZSing12OffCoreBase` (`revDirPoly` transport, torus scaling, Theorem R, L1, VAN-SURJ, shear),
* `World2S2ZSing12OffCoreZ` (`Z` stratum, `ZB1.1.1`, `ZB1.1.5.7`, `ZB1.1.10.3`),
* `World2S2ZSing12OffCore4` (`ZB4a.1`, `ZB4b.1`, `ZB4c.1`, `N1`),
* `World2S2ZSing12OffCore11` (`ZB1.1.3.3`, `ZB1.1.5.8`, `ZB1.1.5.6`, `ZB1.1.8`, `N2`),

to prove all 15 maximal residual leaves of `E12` impossible (`sing12_Z4a_false` .. `sing12_Z11105_false`),
and assembles `sing12_exc_false` via `s12_singData_two12_single_type` (`World2S2ZSing12Type`).
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12OffCore

open MvPolynomial IntegrableSystems.Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

/-- **Unconditional closure of leaf `ZB5a.1` (`O1Sing12Z5a`)** via `revDirPoly` from `ZB4b.1`. -/
theorem sing12_Z5a_false
    (Q : MvPolynomial (Vertex 4) K) (h : SingData Q) (hT : SingW3SuppEq Q {1, 2})
    (hall : ∀ x : Fin 4 → K, NondegOnW3 Q {1, 2} x →
      S12Z5a (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
        (normA Q x 0) (normA Q x 1) (normA Q x 2) (normA Q x 4)) :
    False :=
  sing12Z5a_of_Z4b sing12_Z4b_false Q h hT hall

/-- **Unconditional closure of leaf `ZB5b.1` (`O1Sing12Z5b`)** via `revDirPoly` from `ZB4a.1`. -/
theorem sing12_Z5b_false
    (Q : MvPolynomial (Vertex 4) K) (h : SingData Q) (hT : SingW3SuppEq Q {1, 2})
    (hall : ∀ x : Fin 4 → K, NondegOnW3 Q {1, 2} x →
      S12Z5b (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
        (normA Q x 0) (normA Q x 1) (normA Q x 2) (normA Q x 5)) :
    False :=
  sing12Z5b_of_Z4a sing12_Z4a_false Q h hT hall

/-- **Unconditional closure of leaf `ZB5c.1` (`O1Sing12Z5c`)** via `revDirPoly` from `ZB4c.1`. -/
theorem sing12_Z5c_false
    (Q : MvPolynomial (Vertex 4) K) (h : SingData Q) (hT : SingW3SuppEq Q {1, 2})
    (hall : ∀ x : Fin 4 → K, NondegOnW3 Q {1, 2} x →
      S12Z5c (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
        (normA Q x 0) (normA Q x 1) (normA Q x 2) (normA Q x 4) (normA Q x 5)) :
    False :=
  sing12Z5c_of_Z4c sing12_Z4c_false Q h hT hall

/-- **Unconditional closure of leaf `ZB1.1.6.3` (`O1Sing12Z1163`)** via `revDirPoly` from `ZB1.1.3.3`. -/
theorem sing12_Z1163_false
    (Q : MvPolynomial (Vertex 4) K) (h : SingData Q) (hT : SingW3SuppEq Q {1, 2})
    (hall : ∀ x : Fin 4 → K, NondegOnW3 Q {1, 2} x →
      S12Z1163 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
        (normA Q x 0) (normA Q x 1) (normA Q x 2) (normA Q x 4) (normA Q x 5)
        (normG Q x 1) (normG Q x 2)) :
    False :=
  sing12Z1163_of_Z1133 sing12_Z1133_false Q h hT hall

/-- **Unconditional closure of leaf `ZB1.1.10.5` (`O1Sing12Z11105`)** via `revDirPoly` from `ZB1.1.5.7`. -/
theorem sing12_Z11105_false
    (Q : MvPolynomial (Vertex 4) K) (h : SingData Q) (hT : SingW3SuppEq Q {1, 2})
    (hall : ∀ x : Fin 4 → K, NondegOnW3 Q {1, 2} x →
      S12Z11105 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
        (normA Q x 0) (normA Q x 1) (normA Q x 2) (normA Q x 4) (normA Q x 5)
        (normG Q x 1) (normG Q x 2)) :
    False :=
  sing12Z11105_of_Z1157 sing12_Z1157_false Q h hT hall

/-- **Unconditional elimination of the entire `E12` exceptional locus (`S12ExcP`)**:
no `SingData Q` with `W₃` support `{1, 2}` can satisfy `S12ExcP` at every nondegenerate point. -/
theorem sing12_exc_false
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hT : SingW3SuppEq Q {1, 2})
    (hexc : ∀ x : Fin 4 → K, NondegOnW3 Q {1, 2} x →
      S12ExcP (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
        (normA Q x 0) (normA Q x 1) (normA Q x 2) (normA Q x 4) (normA Q x 5)
        (normG Q x 1) (normG Q x 2)) :
    False := by
  rcases s12_singData_two12_single_type h hT hexc with
    t0 | t1 | t2 | t3 | t4 | t5 | t6 | t7 | t8 | t9 | t10 | t11 | t12 | t13 | t14
  · exact sing12_Z4a_false Q h hT t0
  · exact sing12_Z4b_false Q h hT t1
  · exact sing12_Z4c_false Q h hT t2
  · exact sing12_Z5a_false Q h hT t3
  · exact sing12_Z5b_false Q h hT t4
  · exact sing12_Z5c_false Q h hT t5
  · exact sing12_Z111_false Q h hT t6
  · exact sing12_Z118_false Q h hT t7
  · exact sing12_Z1133_false Q h hT t8
  · exact sing12_Z1163_false Q h hT t9
  · exact sing12_Z1156_false Q h hT t10
  · exact sing12_Z1158_false Q h hT t11
  · exact sing12_Z1157_false Q h hT t12
  · exact sing12_Z11103_false Q h hT t13
  · exact sing12_Z11105_false Q h hT t14

#print axioms sing12_Z5a_false
#print axioms sing12_Z5b_false
#print axioms sing12_Z5c_false
#print axioms sing12_Z1163_false
#print axioms sing12_Z11105_false
#print axioms sing12_exc_false

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12OffCore
