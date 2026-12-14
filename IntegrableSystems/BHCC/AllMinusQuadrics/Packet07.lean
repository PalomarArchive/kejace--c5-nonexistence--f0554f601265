module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 7: initial direction supported at binary sites (25,). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet07Table : List TS :=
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
   [[], [], [], []],
   [[], parsePoly "1", parsePoly "-1 9 1", parsePoly "1 9 2"],
   [[], [], [], []],
   [[], parsePoly "1", parsePoly "-1 9 1", parsePoly "1 9 2"],
   [[], [], [], []],
   [[], parsePoly "1", parsePoly "-2 9 1", parsePoly "2 9 2"]]

def packet07 (v : Vertex 5) : TS := packet07Table.getD (vertexCode v) []

theorem packet07_zero : ∀ v, pbeq ((packet07 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet07_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet07 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet07_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet07 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet07_output7 : pbeq
    ((seriesOf 3 (fun v ↦ packet07 (Fin.insertNth 1 true v)) family).getD 3 [])
    (generators.getD 7 []) = true := by
  decide +kernel

theorem jet7_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 7 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet07
    packet07_zero packet07_lower packet07_upper 1 true
  rwa [eq_of_pbeq packet07_output7] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
