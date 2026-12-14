module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 0: initial direction supported at binary sites (7,). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet00Table : List TS :=
  [[[], [], [], []],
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
   [[], [], [], []],
   [[], parsePoly "1", parsePoly "-1 3 1", parsePoly "1 3 2"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "1", parsePoly "-1 3 1", parsePoly "1 3 2"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "1", parsePoly "-2 3 1", parsePoly "2 3 2"]]

def packet00 (v : Vertex 5) : TS := packet00Table.getD (vertexCode v) []

theorem packet00_zero : ∀ v, pbeq ((packet00 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet00_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet00 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet00_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet00 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet00_output0 : pbeq
    ((seriesOf 3 (fun v ↦ packet00 (Fin.insertNth 3 true v)) family).getD 3 [])
    (generators.getD 0 []) = true := by
  decide +kernel

theorem jet0_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 0 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet00
    packet00_zero packet00_lower packet00_upper 3 true
  rwa [eq_of_pbeq packet00_output0] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
