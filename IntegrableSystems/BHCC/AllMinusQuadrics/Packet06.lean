module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 6: initial direction supported at binary sites (22,). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet06Table : List TS :=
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
   [[], parsePoly "1", [], []],
   [[], parsePoly "1", parsePoly "-1 10 1", parsePoly "1 10 2"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "1", parsePoly "-1 7 1", parsePoly "1 7 2"],
   [[], parsePoly "1", parsePoly "-1 7 1;-1 10 1", parsePoly "1 7 2;2 7 1 10 1;1 10 2"]]

def packet06 (v : Vertex 5) : TS := packet06Table.getD (vertexCode v) []

theorem packet06_zero : ∀ v, pbeq ((packet06 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet06_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet06 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet06_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet06 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet06_output6 : pbeq
    ((seriesOf 3 (fun v ↦ packet06 (Fin.insertNth 1 true v)) family).getD 3 [])
    (generators.getD 6 []) = true := by
  decide +kernel

theorem jet6_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 6 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet06
    packet06_zero packet06_lower packet06_upper 1 true
  rwa [eq_of_pbeq packet06_output6] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
