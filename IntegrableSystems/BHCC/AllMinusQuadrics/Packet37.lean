module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 37: initial direction supported at binary sites (7, 26). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet37Table : List TS :=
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
   [[], parsePoly "1", [], []],
   [[], parsePoly "1", parsePoly "-1 10 1", parsePoly "1 10 2"],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "1", parsePoly "-1 9 1", parsePoly "1 9 2"],
   [[], parsePoly "2", parsePoly "-2 3 1;-1 4 1;-1 5 1;-1 6 1;-1 7 1;1 8 1", parsePoly "-1 0 1 4 1;-1 0 1 5 1;-1 0 1 6 1;-1 0 1 7 1;1 0 1 8 1;1 0 1 10 1;1 1 1 3 1;3 3 2;-1 3 1 4 1;-1 3 1 6 1;1 3 1 8 1;2 3 1 9 1;1 3 1 10 1;-1 4 1 7 1;1 4 1 9 1;1 4 1 10 1;-1 5 1 7 1;1 5 1 9 1;1 5 1 10 1;-1 6 1 7 1;1 6 1 9 1;1 6 1 10 1;-1 7 2;1 7 1 8 1;1 7 1 9 1;2 7 1 10 1;-1 8 1 9 1;-1 8 1 10 1"]]

def packet37 (v : Vertex 5) : TS := packet37Table.getD (vertexCode v) []

theorem packet37_zero : ∀ v, pbeq ((packet37 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet37_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet37 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet37_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet37 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet37_output37 : pbeq
    ((seriesOf 3 (fun v ↦ packet37 (Fin.insertNth 2 true v)) family).getD 3 [])
    (generators.getD 37 []) = true := by
  decide +kernel

theorem jet37_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 37 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet37
    packet37_zero packet37_lower packet37_upper 2 true
  rwa [eq_of_pbeq packet37_output37] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
