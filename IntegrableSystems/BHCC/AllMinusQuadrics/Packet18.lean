module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 18: initial direction supported at binary sites (16, 17). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet18Table : List TS :=
  [[[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "1", [], []],
   [[], parsePoly "1", [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], parsePoly "-1 10 1", parsePoly "-3 4 1 10 1;-3 5 1 10 1;-2 6 1 10 1;-2 7 1 10 1;4 8 1 10 1;4 9 1 10 1;6 10 2"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], parsePoly "-1 10 1", parsePoly "-3 4 1 10 1;-3 5 1 10 1;-2 6 1 10 1;-2 7 1 10 1;4 8 1 10 1;4 9 1 10 1;6 10 2"],
   [[], [], [], []],
   [[], [], parsePoly "-1 10 1", parsePoly "-3 4 1 10 1;-3 5 1 10 1;-2 6 1 10 1;-2 7 1 10 1;4 8 1 10 1;4 9 1 10 1;6 10 2"],
   [[], parsePoly "1", parsePoly "3 4 1;2 5 1;2 6 1;-4 8 1;-6 9 1;-6 10 1", parsePoly "9 4 2;12 4 1 5 1;12 4 1 6 1;-24 4 1 8 1;-36 4 1 9 1;-36 4 1 10 1;4 5 2;8 5 1 6 1;-16 5 1 8 1;-24 5 1 9 1;-24 5 1 10 1;4 6 2;-16 6 1 8 1;-24 6 1 9 1;-24 6 1 10 1;16 8 2;48 8 1 9 1;48 8 1 10 1;36 9 2;72 9 1 10 1;36 10 2"],
   [[], parsePoly "1", parsePoly "3 4 1;2 5 1;2 6 1;-4 8 1;-6 9 1;-9 10 1", parsePoly "9 4 2;12 4 1 5 1;12 4 1 6 1;-24 4 1 8 1;-36 4 1 9 1;-48 4 1 10 1;4 5 2;8 5 1 6 1;-16 5 1 8 1;-24 5 1 9 1;-34 5 1 10 1;4 6 2;-16 6 1 8 1;-24 6 1 9 1;-31 6 1 10 1;-3 7 1 10 1;16 8 2;48 8 1 9 1;65 8 1 10 1;36 9 2;93 9 1 10 1;63 10 2"]]

def packet18 (v : Vertex 5) : TS := packet18Table.getD (vertexCode v) []

theorem packet18_zero : ∀ v, pbeq ((packet18 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet18_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet18 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet18_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet18 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet18_output18 : pbeq
    ((seriesOf 3 (fun v ↦ packet18 (Fin.insertNth 4 true v)) family).getD 3 [])
    (generators.getD 18 []) = true := by
  decide +kernel

theorem jet18_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 18 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet18
    packet18_zero packet18_lower packet18_upper 4 true
  rwa [eq_of_pbeq packet18_output18] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
