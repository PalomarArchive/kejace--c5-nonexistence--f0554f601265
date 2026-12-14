module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 24: initial direction supported at binary sites (6, 7). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet24Table : List TS :=
  [[[], [], [], []],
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
   [[], [], [], []],
   [[], [], [], []],
   [[], [], parsePoly "-1 10 1", parsePoly "-1 2 1 10 1;-1 3 1 10 1;-2 10 2"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], parsePoly "-1 10 1", parsePoly "-1 2 1 10 1;-1 3 1 10 1;-2 10 2"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 0 1;-2 3 1;-2 7 1", parsePoly "-1 0 2;-4 0 1 3 1;-4 0 1 7 1;-4 3 2;-8 3 1 7 1;-4 7 2"],
   [[], parsePoly "-1", parsePoly "-1 0 1;-2 3 1;-2 7 1;-2 10 1", parsePoly "-1 0 2;-4 0 1 3 1;-4 0 1 7 1;-2 0 1 10 1;-2 2 1 10 1;-4 3 2;-8 3 1 7 1;-6 3 1 10 1;-4 7 2;-4 7 1 10 1;-4 10 2"]]

def packet24 (v : Vertex 5) : TS := packet24Table.getD (vertexCode v) []

theorem packet24_zero : ∀ v, pbeq ((packet24 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet24_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet24 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet24_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet24 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet24_output24 : pbeq
    ((seriesOf 3 (fun v ↦ packet24 (Fin.insertNth 1 true v)) family).getD 3 [])
    (generators.getD 24 []) = true := by
  decide +kernel

theorem jet24_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 24 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet24
    packet24_zero packet24_lower packet24_upper 1 true
  rwa [eq_of_pbeq packet24_output24] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
