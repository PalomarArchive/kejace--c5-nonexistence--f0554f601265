module

public import IntegrableSystems.BHCC.SparseJetCertificate

/-! Explicit eleven-parameter second-jet kernel at r=(-1,-1,-1,-1).
Its coverage of all consistent quadrics is a separate replay obligation. -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

/-- The exact parametrized quadratic family, normalized at the zero background. -/
def family : Family (Vertex 4) :=
  [([OppositeVertex4.vertex 0], parsePoly "1"),
   ([OppositeVertex4.vertex 1], parsePoly "-1"),
   ([OppositeVertex4.vertex 2], parsePoly "-1"),
   ([OppositeVertex4.vertex 3], parsePoly "1"),
   ([OppositeVertex4.vertex 4], parsePoly "-1"),
   ([OppositeVertex4.vertex 5], parsePoly "1"),
   ([OppositeVertex4.vertex 6], parsePoly "1"),
   ([OppositeVertex4.vertex 7], parsePoly "-1"),
   ([OppositeVertex4.vertex 8], parsePoly "-1"),
   ([OppositeVertex4.vertex 9], parsePoly "1"),
   ([OppositeVertex4.vertex 10], parsePoly "1"),
   ([OppositeVertex4.vertex 11], parsePoly "-1"),
   ([OppositeVertex4.vertex 12], parsePoly "1"),
   ([OppositeVertex4.vertex 13], parsePoly "-1"),
   ([OppositeVertex4.vertex 14], parsePoly "-1"),
   ([OppositeVertex4.vertex 15], parsePoly "1"),
   ([OppositeVertex4.vertex 0, OppositeVertex4.vertex 1], parsePoly "1 10 1"),
   ([OppositeVertex4.vertex 0, OppositeVertex4.vertex 2], parsePoly "1 9 1"),
   ([OppositeVertex4.vertex 0, OppositeVertex4.vertex 3], parsePoly "-1 8 1;-2 9 1;-2 10 1"),
   ([OppositeVertex4.vertex 0, OppositeVertex4.vertex 4], parsePoly "1 7 1"),
   ([OppositeVertex4.vertex 0, OppositeVertex4.vertex 5], parsePoly "-1 6 1;-2 7 1;-2 10 1"),
   ([OppositeVertex4.vertex 0, OppositeVertex4.vertex 6], parsePoly "-1 5 1;-2 7 1;-2 9 1"),
   ([OppositeVertex4.vertex 0, OppositeVertex4.vertex 7], parsePoly "-3 4 1;-2 5 1;-2 6 1;4 8 1;6 9 1;6 10 1"),
   ([OppositeVertex4.vertex 0, OppositeVertex4.vertex 8], parsePoly "1 3 1"),
   ([OppositeVertex4.vertex 0, OppositeVertex4.vertex 9], parsePoly "-1 2 1;-2 3 1;-2 10 1"),
   ([OppositeVertex4.vertex 0, OppositeVertex4.vertex 10], parsePoly "-1 1 1;-2 3 1;-2 9 1"),
   ([OppositeVertex4.vertex 0, OppositeVertex4.vertex 11], parsePoly "1 1 1;1 2 1;3 3 1;-3 4 1;-3 5 1;-3 6 1;-3 7 1;4 8 1;6 9 1;6 10 1"),
   ([OppositeVertex4.vertex 0, OppositeVertex4.vertex 12], parsePoly "-1 0 1;-2 3 1;-2 7 1"),
   ([OppositeVertex4.vertex 0, OppositeVertex4.vertex 13], parsePoly "1 0 1;1 2 1;3 3 1;-3 4 1;-3 5 1;-2 6 1;3 8 1;3 9 1;6 10 1"),
   ([OppositeVertex4.vertex 0, OppositeVertex4.vertex 14], parsePoly "1 0 1;1 1 1;3 3 1;-3 4 1;-2 5 1;-3 6 1;3 8 1;6 9 1;3 10 1"),
   ([OppositeVertex4.vertex 0, OppositeVertex4.vertex 15], parsePoly "-1 0 1;-1 1 1;-1 2 1;-4 3 1;5 4 1;4 5 1;4 6 1;1 7 1;-6 8 1;-9 9 1;-9 10 1"),
   ([OppositeVertex4.vertex 1, OppositeVertex4.vertex 2], parsePoly "1 8 1"),
   ([OppositeVertex4.vertex 1, OppositeVertex4.vertex 3], parsePoly "1 9 1"),
   ([OppositeVertex4.vertex 1, OppositeVertex4.vertex 4], parsePoly "1 6 1"),
   ([OppositeVertex4.vertex 1, OppositeVertex4.vertex 5], parsePoly "1 7 1"),
   ([OppositeVertex4.vertex 1, OppositeVertex4.vertex 6], parsePoly "1 4 1;2 5 1;2 7 1;-2 8 1;-2 10 1"),
   ([OppositeVertex4.vertex 1, OppositeVertex4.vertex 7], parsePoly "2 4 1;1 5 1;2 6 1;-2 8 1;-4 9 1;-2 10 1"),
   ([OppositeVertex4.vertex 1, OppositeVertex4.vertex 8], parsePoly "1 2 1"),
   ([OppositeVertex4.vertex 1, OppositeVertex4.vertex 9], parsePoly "1 3 1"),
   ([OppositeVertex4.vertex 1, OppositeVertex4.vertex 10], parsePoly "1 1 1;-1 2 1;1 3 1;1 4 1;1 5 1;1 6 1;1 7 1;-2 8 1;-2 10 1"),
   ([OppositeVertex4.vertex 1, OppositeVertex4.vertex 11], parsePoly "-1 1 1;-2 3 1;2 4 1;2 5 1;2 6 1;2 7 1;-2 8 1;-4 9 1;-2 10 1"),
   ([OppositeVertex4.vertex 1, OppositeVertex4.vertex 12], parsePoly "1 0 1;-1 2 1;1 3 1;1 4 1;1 5 1;2 7 1;-1 8 1;-1 9 1;-2 10 1"),
   ([OppositeVertex4.vertex 1, OppositeVertex4.vertex 13], parsePoly "-1 0 1;-2 3 1;2 4 1;2 5 1;2 6 1;-2 8 1;-2 9 1;-2 10 1"),
   ([OppositeVertex4.vertex 1, OppositeVertex4.vertex 14], parsePoly "-1 0 1;-1 1 1;1 2 1;-2 3 1;1 4 1;2 6 1;-1 7 1;-3 9 1;1 10 1"),
   ([OppositeVertex4.vertex 1, OppositeVertex4.vertex 15], parsePoly "1 0 1;1 1 1;3 3 1;-3 4 1;-2 5 1;-3 6 1;3 8 1;6 9 1;3 10 1"),
   ([OppositeVertex4.vertex 2, OppositeVertex4.vertex 3], parsePoly "1 10 1"),
   ([OppositeVertex4.vertex 2, OppositeVertex4.vertex 4], parsePoly "1 5 1"),
   ([OppositeVertex4.vertex 2, OppositeVertex4.vertex 5], parsePoly "1 4 1;2 6 1;2 7 1;-2 8 1;-2 9 1"),
   ([OppositeVertex4.vertex 2, OppositeVertex4.vertex 6], parsePoly "1 7 1"),
   ([OppositeVertex4.vertex 2, OppositeVertex4.vertex 7], parsePoly "2 4 1;2 5 1;1 6 1;-2 8 1;-2 9 1;-4 10 1"),
   ([OppositeVertex4.vertex 2, OppositeVertex4.vertex 8], parsePoly "1 1 1"),
   ([OppositeVertex4.vertex 2, OppositeVertex4.vertex 9], parsePoly "-1 1 1;1 2 1;1 3 1;1 4 1;1 5 1;1 6 1;1 7 1;-2 8 1;-2 9 1"),
   ([OppositeVertex4.vertex 2, OppositeVertex4.vertex 10], parsePoly "1 3 1"),
   ([OppositeVertex4.vertex 2, OppositeVertex4.vertex 11], parsePoly "-1 2 1;-2 3 1;2 4 1;2 5 1;2 6 1;2 7 1;-2 8 1;-2 9 1;-4 10 1"),
   ([OppositeVertex4.vertex 2, OppositeVertex4.vertex 12], parsePoly "1 0 1;-1 1 1;1 3 1;1 4 1;1 6 1;2 7 1;-1 8 1;-2 9 1;-1 10 1"),
   ([OppositeVertex4.vertex 2, OppositeVertex4.vertex 13], parsePoly "-1 0 1;1 1 1;-1 2 1;-2 3 1;1 4 1;2 5 1;-1 7 1;1 9 1;-3 10 1"),
   ([OppositeVertex4.vertex 2, OppositeVertex4.vertex 14], parsePoly "-1 0 1;-2 3 1;2 4 1;2 5 1;2 6 1;-2 8 1;-2 9 1;-2 10 1"),
   ([OppositeVertex4.vertex 2, OppositeVertex4.vertex 15], parsePoly "1 0 1;1 2 1;3 3 1;-3 4 1;-3 5 1;-2 6 1;3 8 1;3 9 1;6 10 1"),
   ([OppositeVertex4.vertex 3, OppositeVertex4.vertex 4], parsePoly "1 4 1"),
   ([OppositeVertex4.vertex 3, OppositeVertex4.vertex 5], parsePoly "-2 4 1;-1 5 1;-2 6 1;-2 7 1;2 8 1;2 9 1;2 10 1"),
   ([OppositeVertex4.vertex 3, OppositeVertex4.vertex 6], parsePoly "-2 4 1;-2 5 1;-1 6 1;-2 7 1;2 8 1;2 9 1;2 10 1"),
   ([OppositeVertex4.vertex 3, OppositeVertex4.vertex 7], parsePoly "1 7 1"),
   ([OppositeVertex4.vertex 3, OppositeVertex4.vertex 8], parsePoly "-1 1 1;-1 2 1;-1 3 1;1 4 1;1 5 1;1 6 1;1 7 1"),
   ([OppositeVertex4.vertex 3, OppositeVertex4.vertex 9], parsePoly "1 1 1;-2 4 1;-2 5 1;-2 6 1;-2 7 1;2 8 1;2 9 1;2 10 1"),
   ([OppositeVertex4.vertex 3, OppositeVertex4.vertex 10], parsePoly "1 2 1;-2 4 1;-2 5 1;-2 6 1;-2 7 1;2 8 1;2 9 1;2 10 1"),
   ([OppositeVertex4.vertex 3, OppositeVertex4.vertex 11], parsePoly "1 3 1"),
   ([OppositeVertex4.vertex 3, OppositeVertex4.vertex 12], parsePoly "-1 0 1;1 1 1;1 2 1;-3 4 1;-2 5 1;-2 6 1;-3 7 1;2 8 1;3 9 1;3 10 1"),
   ([OppositeVertex4.vertex 3, OppositeVertex4.vertex 13], parsePoly "1 0 1;-1 1 1;1 3 1;1 4 1;1 6 1;2 7 1;-1 8 1;-2 9 1;-1 10 1"),
   ([OppositeVertex4.vertex 3, OppositeVertex4.vertex 14], parsePoly "1 0 1;-1 2 1;1 3 1;1 4 1;1 5 1;2 7 1;-1 8 1;-1 9 1;-2 10 1"),
   ([OppositeVertex4.vertex 3, OppositeVertex4.vertex 15], parsePoly "-1 0 1;-2 3 1;-2 7 1"),
   ([OppositeVertex4.vertex 4, OppositeVertex4.vertex 5], parsePoly "1 10 1"),
   ([OppositeVertex4.vertex 4, OppositeVertex4.vertex 6], parsePoly "1 9 1"),
   ([OppositeVertex4.vertex 4, OppositeVertex4.vertex 7], parsePoly "2 4 1;2 5 1;2 6 1;2 7 1;-3 8 1;-4 9 1;-4 10 1"),
   ([OppositeVertex4.vertex 4, OppositeVertex4.vertex 8], parsePoly "1 0 1"),
   ([OppositeVertex4.vertex 4, OppositeVertex4.vertex 9], parsePoly "-1 0 1;1 2 1;1 3 1;1 4 1;1 5 1;-1 8 1;-1 9 1"),
   ([OppositeVertex4.vertex 4, OppositeVertex4.vertex 10], parsePoly "-1 0 1;1 1 1;1 3 1;1 4 1;1 6 1;-1 8 1;-1 10 1"),
   ([OppositeVertex4.vertex 4, OppositeVertex4.vertex 11], parsePoly "1 0 1;-1 1 1;-1 2 1;-2 3 1;1 4 1;2 5 1;2 6 1;3 7 1;-2 8 1;-3 9 1;-3 10 1"),
   ([OppositeVertex4.vertex 4, OppositeVertex4.vertex 12], parsePoly "1 3 1"),
   ([OppositeVertex4.vertex 4, OppositeVertex4.vertex 13], parsePoly "-1 2 1;-2 3 1;2 4 1;2 5 1;2 6 1;2 7 1;-2 8 1;-2 9 1;-4 10 1"),
   ([OppositeVertex4.vertex 4, OppositeVertex4.vertex 14], parsePoly "-1 1 1;-2 3 1;2 4 1;2 5 1;2 6 1;2 7 1;-2 8 1;-4 9 1;-2 10 1"),
   ([OppositeVertex4.vertex 4, OppositeVertex4.vertex 15], parsePoly "1 1 1;1 2 1;3 3 1;-3 4 1;-3 5 1;-3 6 1;-3 7 1;4 8 1;6 9 1;6 10 1"),
   ([OppositeVertex4.vertex 5, OppositeVertex4.vertex 6], parsePoly "-2 4 1;-2 5 1;-2 6 1;-2 7 1;3 8 1;2 9 1;2 10 1"),
   ([OppositeVertex4.vertex 5, OppositeVertex4.vertex 7], parsePoly "1 9 1"),
   ([OppositeVertex4.vertex 5, OppositeVertex4.vertex 8], parsePoly "-1 0 1;-1 2 1;-1 3 1;1 4 1;1 5 1;2 6 1;2 7 1;-1 8 1;-1 9 1"),
   ([OppositeVertex4.vertex 5, OppositeVertex4.vertex 9], parsePoly "1 0 1;-2 4 1;-2 5 1;-2 6 1;-2 7 1;2 8 1;2 9 1;2 10 1"),
   ([OppositeVertex4.vertex 5, OppositeVertex4.vertex 10], parsePoly "1 0 1;-1 1 1;1 2 1;-3 4 1;-2 5 1;-4 6 1;-3 7 1;4 8 1;3 9 1;3 10 1"),
   ([OppositeVertex4.vertex 5, OppositeVertex4.vertex 11], parsePoly "-1 0 1;1 1 1;1 3 1;1 4 1;1 6 1;-1 8 1;-1 10 1"),
   ([OppositeVertex4.vertex 5, OppositeVertex4.vertex 12], parsePoly "1 2 1;-2 4 1;-2 5 1;-2 6 1;-2 7 1;2 8 1;2 9 1;2 10 1"),
   ([OppositeVertex4.vertex 5, OppositeVertex4.vertex 13], parsePoly "1 3 1"),
   ([OppositeVertex4.vertex 5, OppositeVertex4.vertex 14], parsePoly "1 1 1;-1 2 1;1 3 1;1 4 1;1 5 1;1 6 1;1 7 1;-2 8 1;-2 10 1"),
   ([OppositeVertex4.vertex 5, OppositeVertex4.vertex 15], parsePoly "-1 1 1;-2 3 1;-2 9 1"),
   ([OppositeVertex4.vertex 6, OppositeVertex4.vertex 7], parsePoly "1 10 1"),
   ([OppositeVertex4.vertex 6, OppositeVertex4.vertex 8], parsePoly "-1 0 1;-1 1 1;-1 3 1;1 4 1;2 5 1;1 6 1;2 7 1;-1 8 1;-1 10 1"),
   ([OppositeVertex4.vertex 6, OppositeVertex4.vertex 9], parsePoly "1 0 1;1 1 1;-1 2 1;-3 4 1;-4 5 1;-2 6 1;-3 7 1;4 8 1;3 9 1;3 10 1"),
   ([OppositeVertex4.vertex 6, OppositeVertex4.vertex 10], parsePoly "1 0 1;-2 4 1;-2 5 1;-2 6 1;-2 7 1;2 8 1;2 9 1;2 10 1"),
   ([OppositeVertex4.vertex 6, OppositeVertex4.vertex 11], parsePoly "-1 0 1;1 2 1;1 3 1;1 4 1;1 5 1;-1 8 1;-1 9 1"),
   ([OppositeVertex4.vertex 6, OppositeVertex4.vertex 12], parsePoly "1 1 1;-2 4 1;-2 5 1;-2 6 1;-2 7 1;2 8 1;2 9 1;2 10 1"),
   ([OppositeVertex4.vertex 6, OppositeVertex4.vertex 13], parsePoly "-1 1 1;1 2 1;1 3 1;1 4 1;1 5 1;1 6 1;1 7 1;-2 8 1;-2 9 1"),
   ([OppositeVertex4.vertex 6, OppositeVertex4.vertex 14], parsePoly "1 3 1"),
   ([OppositeVertex4.vertex 6, OppositeVertex4.vertex 15], parsePoly "-1 2 1;-2 3 1;-2 10 1"),
   ([OppositeVertex4.vertex 7, OppositeVertex4.vertex 8], parsePoly "1 0 1;1 1 1;1 2 1;2 3 1;1 4 1;-1 7 1;-2 8 1;-3 9 1;-3 10 1"),
   ([OppositeVertex4.vertex 7, OppositeVertex4.vertex 9], parsePoly "-1 0 1;-1 1 1;-1 3 1;1 4 1;2 5 1;1 6 1;2 7 1;-1 8 1;-1 10 1"),
   ([OppositeVertex4.vertex 7, OppositeVertex4.vertex 10], parsePoly "-1 0 1;-1 2 1;-1 3 1;1 4 1;1 5 1;2 6 1;2 7 1;-1 8 1;-1 9 1"),
   ([OppositeVertex4.vertex 7, OppositeVertex4.vertex 11], parsePoly "1 0 1"),
   ([OppositeVertex4.vertex 7, OppositeVertex4.vertex 12], parsePoly "-1 1 1;-1 2 1;-1 3 1;1 4 1;1 5 1;1 6 1;1 7 1"),
   ([OppositeVertex4.vertex 7, OppositeVertex4.vertex 13], parsePoly "1 1 1"),
   ([OppositeVertex4.vertex 7, OppositeVertex4.vertex 14], parsePoly "1 2 1"),
   ([OppositeVertex4.vertex 7, OppositeVertex4.vertex 15], parsePoly "1 3 1"),
   ([OppositeVertex4.vertex 8, OppositeVertex4.vertex 9], parsePoly "1 10 1"),
   ([OppositeVertex4.vertex 8, OppositeVertex4.vertex 10], parsePoly "1 9 1"),
   ([OppositeVertex4.vertex 8, OppositeVertex4.vertex 11], parsePoly "2 4 1;2 5 1;2 6 1;2 7 1;-3 8 1;-4 9 1;-4 10 1"),
   ([OppositeVertex4.vertex 8, OppositeVertex4.vertex 12], parsePoly "1 7 1"),
   ([OppositeVertex4.vertex 8, OppositeVertex4.vertex 13], parsePoly "2 4 1;2 5 1;1 6 1;-2 8 1;-2 9 1;-4 10 1"),
   ([OppositeVertex4.vertex 8, OppositeVertex4.vertex 14], parsePoly "2 4 1;1 5 1;2 6 1;-2 8 1;-4 9 1;-2 10 1"),
   ([OppositeVertex4.vertex 8, OppositeVertex4.vertex 15], parsePoly "-3 4 1;-2 5 1;-2 6 1;4 8 1;6 9 1;6 10 1"),
   ([OppositeVertex4.vertex 9, OppositeVertex4.vertex 10], parsePoly "-2 4 1;-2 5 1;-2 6 1;-2 7 1;3 8 1;2 9 1;2 10 1"),
   ([OppositeVertex4.vertex 9, OppositeVertex4.vertex 11], parsePoly "1 9 1"),
   ([OppositeVertex4.vertex 9, OppositeVertex4.vertex 12], parsePoly "-2 4 1;-2 5 1;-1 6 1;-2 7 1;2 8 1;2 9 1;2 10 1"),
   ([OppositeVertex4.vertex 9, OppositeVertex4.vertex 13], parsePoly "1 7 1"),
   ([OppositeVertex4.vertex 9, OppositeVertex4.vertex 14], parsePoly "1 4 1;2 5 1;2 7 1;-2 8 1;-2 10 1"),
   ([OppositeVertex4.vertex 9, OppositeVertex4.vertex 15], parsePoly "-1 5 1;-2 7 1;-2 9 1"),
   ([OppositeVertex4.vertex 10, OppositeVertex4.vertex 11], parsePoly "1 10 1"),
   ([OppositeVertex4.vertex 10, OppositeVertex4.vertex 12], parsePoly "-2 4 1;-1 5 1;-2 6 1;-2 7 1;2 8 1;2 9 1;2 10 1"),
   ([OppositeVertex4.vertex 10, OppositeVertex4.vertex 13], parsePoly "1 4 1;2 6 1;2 7 1;-2 8 1;-2 9 1"),
   ([OppositeVertex4.vertex 10, OppositeVertex4.vertex 14], parsePoly "1 7 1"),
   ([OppositeVertex4.vertex 10, OppositeVertex4.vertex 15], parsePoly "-1 6 1;-2 7 1;-2 10 1"),
   ([OppositeVertex4.vertex 11, OppositeVertex4.vertex 12], parsePoly "1 4 1"),
   ([OppositeVertex4.vertex 11, OppositeVertex4.vertex 13], parsePoly "1 5 1"),
   ([OppositeVertex4.vertex 11, OppositeVertex4.vertex 14], parsePoly "1 6 1"),
   ([OppositeVertex4.vertex 11, OppositeVertex4.vertex 15], parsePoly "1 7 1"),
   ([OppositeVertex4.vertex 12, OppositeVertex4.vertex 13], parsePoly "1 10 1"),
   ([OppositeVertex4.vertex 12, OppositeVertex4.vertex 14], parsePoly "1 9 1"),
   ([OppositeVertex4.vertex 12, OppositeVertex4.vertex 15], parsePoly "-1 8 1;-2 9 1;-2 10 1"),
   ([OppositeVertex4.vertex 13, OppositeVertex4.vertex 14], parsePoly "1 8 1"),
   ([OppositeVertex4.vertex 13, OppositeVertex4.vertex 15], parsePoly "1 9 1"),
   ([OppositeVertex4.vertex 14, OppositeVertex4.vertex 15], parsePoly "1 10 1")]

/-- Actual third-order face residuals, with no primitive-content division. -/
def generators : List FPoly :=
  [parsePoly "-2 3 2",
   parsePoly "-2 3 1 7 1",
   parsePoly "-2 3 1 9 1",
   parsePoly "2 3 1 10 1",
   parsePoly "-2 7 2",
   parsePoly "-2 7 1 9 1",
   parsePoly "2 7 1 10 1",
   parsePoly "-2 9 2",
   parsePoly "2 9 1 10 1",
   parsePoly "2 10 2",
   parsePoly "-2 3 1 4 1;-2 3 1 6 1;2 3 1 7 1;2 3 1 8 1;6 3 1 9 1;2 3 1 10 1",
   parsePoly "2 3 1 4 1;2 3 1 5 1;-2 3 1 7 1;-2 3 1 8 1;-2 3 1 9 1;-6 3 1 10 1",
   parsePoly "-2 4 1 9 1;-2 6 1 9 1;2 7 1 9 1;2 8 1 9 1;6 9 2;2 9 1 10 1",
   parsePoly "-2 4 1 7 1;-2 6 1 7 1;2 7 2;2 7 1 8 1;6 7 1 9 1;2 7 1 10 1",
   parsePoly "2 4 1 10 1;2 6 1 10 1;-2 7 1 10 1;-2 8 1 10 1;-6 9 1 10 1;-2 10 2",
   parsePoly "2 4 1 7 1;2 5 1 7 1;-2 7 2;-2 7 1 8 1;-2 7 1 9 1;-6 7 1 10 1",
   parsePoly "2 4 1 10 1;2 5 1 10 1;-2 7 1 10 1;-2 8 1 10 1;-2 9 1 10 1;-6 10 2",
   parsePoly "-6 3 1 4 1;-4 3 1 5 1;-4 3 1 6 1;8 3 1 8 1;12 3 1 9 1;12 3 1 10 1",
   parsePoly "-6 4 1 10 1;-4 5 1 10 1;-4 6 1 10 1;8 8 1 10 1;12 9 1 10 1;12 10 2",
   parsePoly "-6 4 1 7 1;-4 5 1 7 1;-4 6 1 7 1;8 7 1 8 1;12 7 1 9 1;12 7 1 10 1",
   parsePoly "2 4 1 9 1;2 5 1 9 1;2 6 1 9 1;2 7 1 9 1;-4 8 1 9 1;-6 9 2;-6 9 1 10 1",
   parsePoly "2 0 1 7 1;4 3 1 7 1;-2 4 1 7 1;-2 5 1 7 1;-2 6 1 7 1;2 7 2;2 7 1 8 1;2 7 1 9 1;2 7 1 10 1",
   parsePoly "2 0 1 3 1;4 3 2;-2 3 1 4 1;-2 3 1 5 1;-2 3 1 6 1;2 3 1 7 1;2 3 1 8 1;2 3 1 9 1;2 3 1 10 1",
   parsePoly "2 0 1 9 1;4 3 1 9 1;-2 4 1 9 1;-2 5 1 9 1;-2 6 1 9 1;2 7 1 9 1;2 8 1 9 1;2 9 2;2 9 1 10 1",
   parsePoly "-2 0 1 10 1;-4 3 1 10 1;2 4 1 10 1;2 5 1 10 1;2 6 1 10 1;-2 7 1 10 1;-2 8 1 10 1;-2 9 1 10 1;-2 10 2",
   parsePoly "1 0 2;-1 0 1 2 1;3 0 1 7 1;-1 0 1 10 1;-2 2 1 7 1;-2 3 1 7 1;2 3 1 10 1;2 7 2;-2 7 1 10 1",
   parsePoly "1 2 1 8 1;2 2 1 9 1;1 3 1 8 1;2 3 1 9 1;-2 3 1 10 1;-1 8 2;-3 8 1 9 1;-2 9 2;2 9 1 10 1",
   parsePoly "1 5 2;-1 5 1 6 1;3 5 1 9 1;-1 5 1 10 1;-2 6 1 9 1;-2 7 1 9 1;2 7 1 10 1;2 9 2;-2 9 1 10 1",
   parsePoly "1 6 1 8 1;2 6 1 9 1;1 7 1 8 1;2 7 1 9 1;-2 7 1 10 1;-1 8 2;-3 8 1 9 1;-2 9 2;2 9 1 10 1",
   parsePoly "2 1 1 3 1;4 3 2;-2 3 1 4 1;-2 3 1 5 1;-2 3 1 6 1;-2 3 1 7 1;2 3 1 8 1;6 3 1 9 1;2 3 1 10 1",
   parsePoly "-1 0 1 3 1;1 0 1 7 1;1 2 1 3 1;-1 2 1 7 1;2 3 2;-3 3 1 7 1;1 3 1 10 1;1 7 2;-1 7 1 10 1",
   parsePoly "-2 2 1 3 1;-4 3 2;2 3 1 4 1;2 3 1 5 1;2 3 1 6 1;2 3 1 7 1;-2 3 1 8 1;-2 3 1 9 1;-6 3 1 10 1",
   parsePoly "2 1 1 9 1;4 3 1 9 1;-2 4 1 9 1;-2 5 1 9 1;-2 6 1 9 1;-2 7 1 9 1;2 8 1 9 1;6 9 2;2 9 1 10 1",
   parsePoly "-2 1 1 10 1;-4 3 1 10 1;2 4 1 10 1;2 5 1 10 1;2 6 1 10 1;2 7 1 10 1;-2 8 1 10 1;-6 9 1 10 1;-2 10 2",
   parsePoly "-2 2 1 10 1;-4 3 1 10 1;2 4 1 10 1;2 5 1 10 1;2 6 1 10 1;2 7 1 10 1;-2 8 1 10 1;-2 9 1 10 1;-6 10 2",
   parsePoly "1 2 1 9 1;-1 2 1 10 1;3 3 1 9 1;-3 3 1 10 1;-1 8 1 9 1;1 8 1 10 1;-1 9 2;3 9 1 10 1;-2 10 2",
   parsePoly "-1 5 1 7 1;1 5 1 9 1;1 6 1 7 1;-1 6 1 9 1;2 7 2;-3 7 1 9 1;1 7 1 10 1;1 9 2;-1 9 1 10 1",
   parsePoly "-1 0 1 9 1;1 0 1 10 1;1 1 1 3 1;-1 2 1 3 1;1 3 1 5 1;-1 3 1 6 1;1 3 1 9 1;-1 3 1 10 1;-1 7 1 9 1;1 7 1 10 1",
   parsePoly "-1 1 1 7 1;1 1 1 9 1;1 2 1 7 1;-1 2 1 9 1;2 3 1 7 1;-2 3 1 9 1;-1 7 1 9 1;1 7 1 10 1;1 9 2;-1 9 1 10 1",
   parsePoly "-1 4 1 5 1;1 4 1 6 1;2 4 1 9 1;-2 4 1 10 1;-1 5 2;1 5 1 8 1;3 5 1 9 1;1 6 2;-1 6 1 8 1;-3 6 1 10 1;4 7 1 9 1;-4 7 1 10 1;-2 8 1 9 1;2 8 1 10 1",
   parsePoly "1 4 1 5 1;-1 4 1 8 1;1 4 1 9 1;-2 4 1 10 1;2 5 2;-1 5 1 6 1;-3 5 1 8 1;2 5 1 9 1;-4 5 1 10 1;-1 6 1 9 1;-2 6 1 10 1;1 7 1 8 1;3 7 1 10 1;1 8 2;-1 8 1 9 1;4 8 1 10 1;6 10 2",
   parsePoly "-1 4 1 5 1;1 4 1 8 1;1 4 1 10 1;1 5 2;-2 5 1 6 1;1 5 1 8 1;7 5 1 9 1;-1 5 1 10 1;2 6 1 8 1;-3 6 1 9 1;2 6 1 10 1;-1 7 1 8 1;-3 7 1 9 1;-1 8 2;-2 8 1 9 1;-1 8 1 10 1;-6 9 1 10 1",
   parsePoly "-3 4 1 5 1;-6 4 1 7 1;-6 4 1 9 1;-2 5 2;-3 5 1 6 1;-4 5 1 7 1;3 5 1 8 1;2 5 1 9 1;3 5 1 10 1;-6 6 1 7 1;-6 6 1 9 1;6 7 1 8 1;12 7 1 9 1;6 7 1 10 1;6 8 1 9 1;12 9 2;6 9 1 10 1",
   parsePoly "1 1 2;2 1 1 3 1;-1 1 1 6 1;-2 1 1 7 1;3 1 1 9 1;-1 1 1 10 1;-1 2 2;-2 2 1 3 1;1 2 1 6 1;2 2 1 7 1;-1 2 1 9 1;-1 2 1 10 1;-1 6 1 9 1;1 6 1 10 1;-2 7 1 9 1;2 7 1 10 1;2 9 2;-2 9 1 10 1",
   parsePoly "-1 4 1 5 1;2 4 1 7 1;1 4 1 8 1;-2 4 1 10 1;-1 5 2;-1 5 1 6 1;1 5 1 7 1;2 5 1 8 1;2 5 1 9 1;2 6 1 7 1;1 6 1 8 1;-2 6 1 10 1;4 7 2;-2 7 1 8 1;-4 7 1 10 1;-1 8 2;-2 8 1 9 1;1 8 1 10 1",
   parsePoly "1 4 1 5 1;2 4 1 7 1;-1 4 1 8 1;-1 4 1 9 1;1 5 2;2 5 1 7 1;-1 5 1 8 1;-1 5 1 9 1;-3 5 1 10 1;2 6 1 7 1;1 6 1 8 1;1 6 1 9 1;-2 7 2;-2 7 1 8 1;-2 7 1 9 1;-7 7 1 10 1;2 8 1 10 1;2 9 1 10 1",
   parsePoly "3 4 1 8 1;6 4 1 9 1;6 4 1 10 1;3 5 1 8 1;6 5 1 9 1;6 5 1 10 1;3 6 1 8 1;6 6 1 9 1;6 6 1 10 1;3 7 1 8 1;6 7 1 9 1;6 7 1 10 1;-4 8 2;-14 8 1 9 1;-14 8 1 10 1;-12 9 2;-24 9 1 10 1;-12 10 2",
   parsePoly "-1 4 1 6 1;-2 4 1 8 1;-6 4 1 9 1;-4 4 1 10 1;-2 5 1 8 1;-8 5 1 9 1;-2 5 1 10 1;-1 6 2;-1 6 1 8 1;-3 6 1 10 1;-4 7 1 8 1;-8 7 1 9 1;-4 7 1 10 1;2 8 2;8 8 1 9 1;6 8 1 10 1;-4 9 2;20 9 1 10 1;4 10 2",
   parsePoly "1 0 1 9 1;-1 0 1 10 1;-1 1 2;1 1 1 2 1;-2 1 1 5 1;1 1 1 6 1;-5 1 1 9 1;2 1 1 10 1;1 2 1 5 1;3 2 1 9 1;3 3 1 9 1;-3 3 1 10 1;-1 5 2;1 5 1 6 1;-5 5 1 9 1;2 5 1 10 1;3 6 1 9 1;3 7 1 9 1;-3 7 1 10 1;-6 9 2;6 9 1 10 1",
   parsePoly "-1 1 1 5 1;-1 1 1 6 1;-3 1 1 7 1;-1 2 1 5 1;-1 2 1 6 1;-3 2 1 7 1;-2 3 1 5 1;-2 3 1 6 1;-6 3 1 7 1;1 3 1 8 1;3 3 1 9 1;3 3 1 10 1;1 5 2;2 5 1 6 1;5 5 1 7 1;1 6 2;5 6 1 7 1;6 7 2;-1 7 1 8 1;-3 7 1 9 1;-3 7 1 10 1",
   parsePoly "1 1 2;-1 1 1 2 1;1 1 1 3 1;-1 1 1 7 1;3 1 1 9 1;-1 1 1 10 1;-1 2 1 3 1;1 2 1 6 1;3 2 1 7 1;-3 2 1 9 1;1 2 1 10 1;1 3 1 6 1;2 3 1 7 1;-2 3 1 9 1;-1 6 2;-3 6 1 7 1;1 6 1 9 1;-1 6 1 10 1;-2 7 2;2 7 1 10 1;2 9 2;-2 9 1 10 1",
   parsePoly "-1 0 2;1 0 1 1 1;-1 0 1 6 1;-4 0 1 7 1;1 0 1 9 1;2 1 1 7 1;1 1 1 8 1;1 1 1 9 1;1 2 1 7 1;-1 2 1 9 1;3 3 1 7 1;-3 3 1 9 1;-1 6 1 7 1;-1 6 1 8 1;-2 6 1 9 1;-3 7 2;-1 7 1 8 1;3 7 1 10 1;1 8 2;4 8 1 9 1;3 9 2;-3 9 1 10 1",
   parsePoly "1 0 2;5 0 1 3 1;-3 0 1 4 1;-3 0 1 5 1;-3 0 1 6 1;2 0 1 7 1;3 0 1 8 1;3 0 1 9 1;3 0 1 10 1;6 3 2;-6 3 1 4 1;-6 3 1 5 1;-6 3 1 6 1;6 3 1 7 1;6 3 1 8 1;6 3 1 9 1;6 3 1 10 1;-6 4 1 7 1;-6 5 1 7 1;-6 6 1 7 1;6 7 1 8 1;6 7 1 9 1;6 7 1 10 1",
   parsePoly "2 4 2;3 4 1 6 1;-4 4 1 7 1;-4 4 1 8 1;-15 4 1 9 1;-6 4 1 10 1;-1 5 1 6 1;-1 5 1 10 1;1 6 2;-6 6 1 7 1;-3 6 1 8 1;-13 6 1 9 1;-5 6 1 10 1;1 7 2;3 7 1 8 1;14 7 1 9 1;3 7 1 10 1;2 8 2;16 8 1 9 1;6 8 1 10 1;27 9 2;22 9 1 10 1;4 10 2",
   parsePoly "-1 1 2;-2 1 1 3 1;-1 1 1 4 1;2 1 1 7 1;1 1 1 8 1;3 1 1 10 1;1 2 2;2 2 1 3 1;1 2 1 4 1;-2 2 1 7 1;-1 2 1 8 1;-3 2 1 9 1;-1 3 1 9 1;1 3 1 10 1;2 4 1 9 1;-2 4 1 10 1;3 5 1 9 1;-3 5 1 10 1;3 6 1 9 1;-3 6 1 10 1;5 7 1 9 1;-5 7 1 10 1;-2 8 1 9 1;2 8 1 10 1",
   parsePoly "1 1 1 4 1;1 1 1 5 1;1 1 1 6 1;1 1 1 7 1;-1 1 1 8 1;-1 1 1 9 1;-1 1 1 10 1;1 3 1 4 1;1 3 1 5 1;1 3 1 6 1;1 3 1 7 1;-1 3 1 8 1;-1 3 1 9 1;-1 3 1 10 1;-1 4 1 7 1;-1 5 1 7 1;1 5 1 9 1;-1 6 1 7 1;-1 6 1 9 1;-1 7 2;2 7 1 8 1;2 7 1 9 1;2 7 1 10 1;1 9 2;1 9 1 10 1",
   parsePoly "1 1 1 4 1;1 1 1 5 1;1 1 1 6 1;1 1 1 7 1;-1 1 1 8 1;-1 2 1 4 1;-1 2 1 5 1;-1 2 1 6 1;-1 2 1 7 1;1 2 1 8 1;-1 2 1 9 1;1 2 1 10 1;-1 3 1 9 1;1 3 1 10 1;1 4 1 9 1;-1 4 1 10 1;1 5 1 9 1;-1 5 1 10 1;1 6 1 9 1;-1 6 1 10 1;1 7 1 9 1;-1 7 1 10 1;-1 8 1 9 1;1 8 1 10 1;-1 9 1 10 1;1 10 2",
   parsePoly "1 0 1 4 1;1 0 1 5 1;1 0 1 6 1;2 0 1 7 1;-1 0 1 8 1;-1 0 1 9 1;1 1 1 7 1;-1 2 1 7 1;1 3 1 4 1;1 3 1 6 1;1 3 1 7 1;-1 3 1 8 1;-2 3 1 9 1;-1 4 1 5 1;-1 4 1 9 1;-1 5 2;-1 5 1 6 1;-1 5 1 7 1;1 5 1 8 1;1 5 1 10 1;-1 6 1 7 1;-1 6 1 9 1;-1 7 1 10 1;1 8 1 9 1;1 9 2;1 9 1 10 1",
   parsePoly "-1 1 1 4 1;-1 1 1 5 1;-1 1 1 6 1;-1 1 1 7 1;2 1 1 8 1;1 1 1 9 1;5 1 1 10 1;1 2 1 4 1;1 2 1 5 1;1 2 1 6 1;1 2 1 7 1;-2 2 1 8 1;-5 2 1 9 1;-1 2 1 10 1;-2 3 1 9 1;2 3 1 10 1;1 4 1 9 1;-1 4 1 10 1;1 5 1 9 1;-1 5 1 10 1;1 6 1 9 1;-1 6 1 10 1;1 7 1 9 1;-1 7 1 10 1;-1 9 2;1 10 2",
   parsePoly "1 1 1 9 1;1 2 1 9 1;-1 3 1 8 1;1 3 1 9 1;-1 3 1 10 1;1 4 1 5 1;1 4 1 7 1;-1 4 1 8 1;-1 4 1 10 1;1 5 2;1 5 1 6 1;2 5 1 7 1;-2 5 1 8 1;-1 5 1 9 1;-1 5 1 10 1;1 6 1 7 1;-1 6 1 8 1;-1 6 1 9 1;-1 6 1 10 1;1 7 2;-2 7 1 8 1;-2 7 1 9 1;-1 7 1 10 1;1 8 2;2 8 1 10 1;1 9 1 10 1;1 10 2",
   parsePoly "1 0 1 4 1;1 0 1 5 1;1 0 1 6 1;1 0 1 7 1;-2 0 1 8 1;-1 0 1 9 1;-1 0 1 10 1;-1 1 1 5 1;1 1 1 8 1;-1 2 1 4 1;-1 2 1 6 1;-1 2 1 7 1;1 2 1 8 1;1 2 1 9 1;1 2 1 10 1;2 4 1 7 1;-2 4 1 10 1;2 5 1 7 1;-2 5 1 9 1;2 6 1 7 1;-2 6 1 10 1;2 7 2;-4 7 1 8 1;-2 7 1 9 1;-4 7 1 10 1;2 8 1 9 1;2 8 1 10 1;2 9 1 10 1;2 10 2",
   parsePoly "1 0 1 1 1;1 0 1 8 1;3 0 1 9 1;1 1 1 3 1;-2 1 1 4 1;-2 1 1 5 1;-1 1 1 6 1;2 1 1 8 1;2 1 1 9 1;3 1 1 10 1;-1 2 1 5 1;-2 2 1 7 1;-1 2 1 9 1;-3 3 1 5 1;-6 3 1 7 1;1 3 1 8 1;-2 4 1 8 1;-6 4 1 9 1;-2 5 1 8 1;-6 5 1 9 1;-3 5 1 10 1;-1 6 1 8 1;-3 6 1 9 1;-6 7 1 10 1;2 8 2;8 8 1 9 1;3 8 1 10 1;6 9 2;6 9 1 10 1",
   parsePoly "-4 0 1 9 1;4 0 1 10 1;2 1 2;4 1 1 3 1;4 1 1 5 1;-2 1 1 6 1;12 1 1 9 1;-2 2 2;-4 2 1 3 1;-2 2 1 6 1;-4 2 1 9 1;-8 2 1 10 1;4 3 1 5 1;-4 3 1 6 1;4 4 1 9 1;-4 4 1 10 1;2 5 2;-2 5 1 6 1;16 5 1 9 1;-4 5 1 10 1;-4 6 1 9 1;-8 6 1 10 1;-4 7 1 9 1;4 7 1 10 1;-4 8 1 9 1;4 8 1 10 1;12 9 2;-8 9 1 10 1;-4 10 2",
   parsePoly "-1 1 1 2 1;-3 1 1 3 1;1 1 1 4 1;1 1 1 5 1;1 1 1 6 1;1 1 1 7 1;-1 1 1 8 1;-1 1 1 9 1;-3 1 1 10 1;-1 2 1 3 1;-1 2 1 7 1;1 2 1 8 1;1 2 1 9 1;-3 3 2;1 3 1 4 1;3 3 1 5 1;3 3 1 6 1;-1 3 1 8 1;-1 3 1 9 1;-4 3 1 10 1;1 4 1 7 1;-1 4 1 8 1;-1 4 1 9 1;1 5 1 7 1;1 6 1 7 1;1 7 2;-1 7 1 8 1;-1 7 1 9 1;-3 7 1 10 1;2 8 1 10 1;2 9 1 10 1",
   parsePoly "1 0 1 2 1;-2 0 1 7 1;1 0 1 8 1;3 0 1 10 1;-1 1 1 6 1;-1 1 1 10 1;1 2 1 3 1;-2 2 1 4 1;-1 2 1 5 1;-2 2 1 6 1;2 2 1 8 1;3 2 1 9 1;2 2 1 10 1;-3 3 1 6 1;-6 3 1 7 1;1 3 1 8 1;-2 4 1 8 1;-6 4 1 10 1;-1 5 1 8 1;-3 5 1 10 1;-2 6 1 7 1;-2 6 1 8 1;-3 6 1 9 1;-6 6 1 10 1;-6 7 2;2 7 1 8 1;2 8 2;3 8 1 9 1;8 8 1 10 1;6 9 1 10 1;6 10 2",
   parsePoly "1 0 1 5 1;3 0 1 9 1;-1 0 1 10 1;1 1 1 4 1;1 1 1 6 1;-2 1 1 7 1;-1 1 1 8 1;-3 1 1 9 1;-1 1 1 10 1;1 2 1 6 1;1 2 1 7 1;1 2 1 9 1;1 2 1 10 1;2 3 1 4 1;1 3 1 5 1;2 3 1 6 1;-4 3 1 7 1;-2 3 1 8 1;-3 3 1 9 1;-3 3 1 10 1;-1 4 1 5 1;-1 4 1 9 1;-2 5 1 6 1;1 5 1 8 1;2 5 1 9 1;-3 6 1 9 1;1 6 1 10 1;-3 7 1 9 1;2 7 1 10 1;1 8 1 9 1;1 9 2;1 10 2"]

/-- Binary site label; coordinate zero is the least significant bit. -/
def vertexCode {n : ℕ} (v : Vertex n) : ℕ :=
  (List.ofFn fun i : Fin n ↦ if v i then 2 ^ i.val else 0).sum

variable {K : Type*} [Field K]

theorem family_multiaffine (c : ℕ → K) (v : Vertex 4) :
    (polyOf c family).degreeOf v ≤ 1 := by
  exact degreeOf_polyOf_le_one c family (by decide +kernel) v

theorem family_zero (c : ℕ → K) : polyFn (polyOf c family) (fun _ ↦ 0) = 0 := by
  change MvPolynomial.eval₂ (RingHom.id K) (fun _ ↦ 0) (polyOf c family) = 0
  rw [eval₂_polyOf]
  simp [family]

theorem vertex_eq_top (m : ℕ) (hm : m < 16) :
    (OppositeVertex4.vertex m : Vertex 4) = top4V ↔ m = 15 := by
  have h : ∀ n : Fin 16, (OppositeVertex4.vertex n.val : Vertex 4) = top4V ↔ n.val = 15 := by
    decide +kernel
  exact h ⟨m, hm⟩

theorem family_slope (c : ℕ → K) :
    slope4 (polyFn (polyOf c family)) (fun _ ↦ 0) = 1 := by
  classical
  unfold slope4 polyFn
  change MvPolynomial.eval₂ (RingHom.id K) _ (polyOf c family) -
    MvPolynomial.eval₂ (RingHom.id K) _ (polyOf c family) = 1
  rw [eval₂_polyOf, eval₂_polyOf]
  norm_num [family, Function.update, vertex_eq_top, eq_comm]
  change 1 = FPoly.eval [(1, [])] c
  simp [FPoly.eval, FMono.eval]

end IntegrableSystems.BHCC.AllMinusQuadrics
