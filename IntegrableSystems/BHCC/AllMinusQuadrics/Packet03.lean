module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 3: initial direction supported at binary sites (14,). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet03Table : List TS :=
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
   [[], parsePoly "1", [], []],
   [[], parsePoly "1", parsePoly "-1 10 1", parsePoly "1 10 2"],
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
   [[], parsePoly "1", parsePoly "-1 3 1", parsePoly "1 3 2"],
   [[], parsePoly "1", parsePoly "-1 3 1;-1 10 1", parsePoly "1 3 2;2 3 1 10 1;1 10 2"]]

def packet03 (v : Vertex 5) : TS := packet03Table.getD (vertexCode v) []

theorem packet03_zero : ∀ v, pbeq ((packet03 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet03_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet03 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet03_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet03 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet03_output3 : pbeq
    ((seriesOf 3 (fun v ↦ packet03 (Fin.insertNth 1 true v)) family).getD 3 [])
    (generators.getD 3 []) = true := by
  decide +kernel

theorem jet3_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 3 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet03
    packet03_zero packet03_lower packet03_upper 1 true
  rwa [eq_of_pbeq packet03_output3] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
