module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 22: initial direction supported at binary sites (3, 19). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet22Table : List TS :=
  [[[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "1", [], []],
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
   [[], parsePoly "-1", parsePoly "-1 0 1;-2 3 1;-2 7 1", parsePoly "-1 0 2;-4 0 1 3 1;-4 0 1 7 1;-4 3 2;-8 3 1 7 1;-4 7 2"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "1", [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], parsePoly "-1 3 1", parsePoly "-1 0 1 3 1;-2 3 2;-1 3 1 7 1"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], parsePoly "-1 3 1", parsePoly "-1 0 1 3 1;-2 3 2;-1 3 1 7 1"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 0 1;-4 3 1;-2 7 1", parsePoly "-1 0 2;-6 0 1 3 1;-4 0 1 7 1;-8 3 2;-2 3 1 4 1;-2 3 1 5 1;-2 3 1 6 1;-12 3 1 7 1;2 3 1 8 1;2 3 1 9 1;2 3 1 10 1;-4 7 2"]]

def packet22 (v : Vertex 5) : TS := packet22Table.getD (vertexCode v) []

theorem packet22_zero : ∀ v, pbeq ((packet22 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet22_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet22 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet22_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet22 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet22_output22 : pbeq
    ((seriesOf 3 (fun v ↦ packet22 (Fin.insertNth 2 true v)) family).getD 3 [])
    (generators.getD 22 []) = true := by
  decide +kernel

theorem jet22_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 22 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet22
    packet22_zero packet22_lower packet22_upper 2 true
  rwa [eq_of_pbeq packet22_output22] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
