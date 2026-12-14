module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 5: initial direction supported at binary sites (21,). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet05Table : List TS :=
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
   [[], parsePoly "1", [], []],
   [[], [], [], []],
   [[], parsePoly "1", parsePoly "-1 9 1", parsePoly "1 9 2"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "1", parsePoly "-1 7 1", parsePoly "1 7 2"],
   [[], [], [], []],
   [[], parsePoly "1", parsePoly "-1 7 1;-1 9 1", parsePoly "1 7 2;1 9 2"]]

def packet05 (v : Vertex 5) : TS := packet05Table.getD (vertexCode v) []

theorem packet05_zero : ∀ v, pbeq ((packet05 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet05_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet05 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet05_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet05 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet05_output5 : pbeq
    ((seriesOf 3 (fun v ↦ packet05 (Fin.insertNth 1 true v)) family).getD 3 [])
    (generators.getD 5 []) = true := by
  decide +kernel

theorem jet5_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 5 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet05
    packet05_zero packet05_lower packet05_upper 1 true
  rwa [eq_of_pbeq packet05_output5] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
