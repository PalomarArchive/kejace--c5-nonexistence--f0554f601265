module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 15: initial direction supported at binary sites (18, 26). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet15Table : List TS :=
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
   [[], parsePoly "1", [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 6 1;-2 7 1;-2 10 1", parsePoly "-1 6 2;-4 6 1 7 1;-4 6 1 10 1;-4 7 2;-8 7 1 10 1;-4 10 2"],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "1", [], []],
   [[], [], parsePoly "-1 7 1", parsePoly "-1 6 1 7 1;-2 7 2;-1 7 1 10 1"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], parsePoly "-1 7 1", parsePoly "-1 5 1 7 1;-2 7 2;-1 7 1 9 1"],
   [[], parsePoly "-1", parsePoly "-1 6 1;-4 7 1;-2 10 1", parsePoly "-1 5 1 7 1;-1 6 2;-7 6 1 7 1;-4 6 1 10 1;-12 7 2;-1 7 1 9 1;-13 7 1 10 1;-4 10 2"]]

def packet15 (v : Vertex 5) : TS := packet15Table.getD (vertexCode v) []

theorem packet15_zero : ∀ v, pbeq ((packet15 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet15_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet15 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet15_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet15 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet15_output15 : pbeq
    ((seriesOf 3 (fun v ↦ packet15 (Fin.insertNth 1 true v)) family).getD 3 [])
    (generators.getD 15 []) = true := by
  decide +kernel

theorem jet15_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 15 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet15
    packet15_zero packet15_lower packet15_upper 1 true
  rwa [eq_of_pbeq packet15_output15] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
