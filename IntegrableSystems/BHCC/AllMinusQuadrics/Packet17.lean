module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 17: initial direction supported at binary sites (8, 24). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet17Table : List TS :=
  [[[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "1", [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "1", parsePoly "3 4 1;2 5 1;2 6 1;-4 8 1;-6 9 1;-6 10 1", parsePoly "9 4 2;12 4 1 5 1;12 4 1 6 1;-24 4 1 8 1;-36 4 1 9 1;-36 4 1 10 1;4 5 2;8 5 1 6 1;-16 5 1 8 1;-24 5 1 9 1;-24 5 1 10 1;4 6 2;-16 6 1 8 1;-24 6 1 9 1;-24 6 1 10 1;16 8 2;48 8 1 9 1;48 8 1 10 1;36 9 2;72 9 1 10 1;36 10 2"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "1", [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], parsePoly "-1 3 1", parsePoly "1 1 1 3 1;1 2 1 3 1;3 3 2;-3 3 1 4 1;-3 3 1 5 1;-3 3 1 6 1;-3 3 1 7 1;3 3 1 8 1;4 3 1 9 1;4 3 1 10 1"],
   [[], [], [], []],
   [[], [], parsePoly "-1 3 1", parsePoly "1 1 1 3 1;1 2 1 3 1;3 3 2;-3 3 1 4 1;-3 3 1 5 1;-3 3 1 6 1;-3 3 1 7 1;3 3 1 8 1;4 3 1 9 1;4 3 1 10 1"],
   [[], [], parsePoly "-1 3 1", parsePoly "1 1 1 3 1;1 2 1 3 1;3 3 2;-3 3 1 4 1;-3 3 1 5 1;-3 3 1 6 1;-3 3 1 7 1;3 3 1 8 1;4 3 1 9 1;4 3 1 10 1"],
   [[], parsePoly "1", parsePoly "-3 3 1;3 4 1;2 5 1;2 6 1;-4 8 1;-6 9 1;-6 10 1", parsePoly "3 1 1 3 1;3 2 1 3 1;9 3 2;-12 3 1 4 1;-10 3 1 5 1;-10 3 1 6 1;-6 3 1 7 1;14 3 1 8 1;21 3 1 9 1;21 3 1 10 1;9 4 2;12 4 1 5 1;12 4 1 6 1;-24 4 1 8 1;-36 4 1 9 1;-36 4 1 10 1;4 5 2;8 5 1 6 1;-16 5 1 8 1;-24 5 1 9 1;-24 5 1 10 1;4 6 2;-16 6 1 8 1;-24 6 1 9 1;-24 6 1 10 1;16 8 2;48 8 1 9 1;48 8 1 10 1;36 9 2;72 9 1 10 1;36 10 2"]]

def packet17 (v : Vertex 5) : TS := packet17Table.getD (vertexCode v) []

theorem packet17_zero : ∀ v, pbeq ((packet17 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet17_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet17 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet17_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet17 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet17_output17 : pbeq
    ((seriesOf 3 (fun v ↦ packet17 (Fin.insertNth 3 true v)) family).getD 3 [])
    (generators.getD 17 []) = true := by
  decide +kernel

theorem jet17_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 17 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet17
    packet17_zero packet17_lower packet17_upper 3 true
  rwa [eq_of_pbeq packet17_output17] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
