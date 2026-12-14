module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 8: initial direction supported at binary sites (26,). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet08Table : List TS :=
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
   [[], [], [], []],
   [[], parsePoly "1", [], []],
   [[], parsePoly "1", parsePoly "-1 10 1", parsePoly "1 10 2"],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "1", parsePoly "-1 9 1", parsePoly "1 9 2"],
   [[], parsePoly "1", parsePoly "-1 9 1;-1 10 1", parsePoly "1 9 2;2 9 1 10 1;1 10 2"]]

def packet08 (v : Vertex 5) : TS := packet08Table.getD (vertexCode v) []

theorem packet08_zero : ∀ v, pbeq ((packet08 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet08_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet08 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet08_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet08 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet08_output8 : pbeq
    ((seriesOf 3 (fun v ↦ packet08 (Fin.insertNth 1 true v)) family).getD 3 [])
    (generators.getD 8 []) = true := by
  decide +kernel

theorem jet8_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 8 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet08
    packet08_zero packet08_lower packet08_upper 1 true
  rwa [eq_of_pbeq packet08_output8] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
