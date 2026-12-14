module

public import IntegrableSystems.BHCC.Quadric.QuadricAssembly
public import IntegrableSystems.BHCC.QuadricCert.Main

/-!
# Unconditional Symmetry-Free Quadratic O1 Classification

Combines the structural reduction (`IntegrableSystems.BHCC.Quadric.QuadricAssembly`) with
the pure-kernel certificate discharges (`IntegrableSystems.BHCC.QuadricCert.Main`) for
`QuadricRegConstRootHyp` (`RQ`) and `QuadricTwoStepHyp` (`TWO`).

Main unconditional theorems (over any algebraically closed field of characteristic zero):
* `affine_of_consistent5_quadric`: every irreducible, full-support, multiaffine quadric
  on the ordered four-cube satisfying `Consistent5` is affine (`P.totalDegree ≤ 1`).
* `not_isBHCCPoly_of_totalDegree_le_two`: no polynomial of total degree at most two
  satisfies `IsBHCCPoly`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.Quadric

open Cube MvPolynomial

variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

/-- **Unconditional symmetry-free quadratic O1 classification**: every irreducible,
full-support, multiaffine polynomial of total degree at most two on the ordered four-cube
satisfying `Consistent5` over an algebraically closed field of characteristic zero is
affine (`P.totalDegree ≤ 1`). -/
theorem affine_of_consistent5_quadric
    {P : MvPolynomial (Vertex 4) K}
    (h : QuadricCandidate P) : IsAffine P :=
  affine_of_consistent5_quadric_of_inputs
    (QuadricCert.quadricRegConstRootHyp_proved K)
    (QuadricCert.quadricTwoStepHyp_proved K)
    h

/-- **Unconditional quadratic BHCC obstruction**: no polynomial of total degree at most two
satisfies `IsBHCCPoly` over an algebraically closed field of characteristic zero. -/
theorem not_isBHCCPoly_of_totalDegree_le_two
    {P : MvPolynomial (Vertex 4) K}
    (hdeg : P.totalDegree ≤ 2) : ¬ IsBHCCPoly P :=
  not_isBHCCPoly_of_quadric_of_inputs
    (QuadricCert.quadricRegConstRootHyp_proved K)
    (QuadricCert.quadricTwoStepHyp_proved K)
    hdeg

end IntegrableSystems.BHCC.Quadric
