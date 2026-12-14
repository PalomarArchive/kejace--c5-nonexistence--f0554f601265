module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 40: initial direction supported at binary sites (18, 28). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet40Table : List TS :=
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
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 6 1;-2 7 1;-2 10 1", parsePoly "-1 6 2;-4 6 1 7 1;-4 6 1 10 1;-4 7 2;-8 7 1 10 1;-4 10 2"],
   [[], parsePoly "1", [], []],
   [[], parsePoly "1", parsePoly "-1 10 1", parsePoly "1 10 2"],
   [[], [], parsePoly "-1 4 1;-2 5 1;-2 7 1;2 8 1;2 10 1", parsePoly "-1 4 1 5 1;-2 4 1 7 1;-2 4 1 9 1;1 4 1 10 1;-2 5 2;-6 5 1 7 1;2 5 1 8 1;-4 5 1 9 1;4 5 1 10 1;-4 7 2;4 7 1 8 1;-4 7 1 9 1;6 7 1 10 1;4 8 1 9 1;-2 8 1 10 1;4 9 1 10 1;-2 10 2"],
   [[], parsePoly "-1", parsePoly "-1 5 1;-1 6 1;-5 7 1;1 8 1;-1 9 1;-4 10 1", parsePoly "-2 5 1 6 1;-5 5 1 7 1;-1 5 1 9 1;-3 5 1 10 1;-1 6 2;-8 6 1 7 1;1 6 1 8 1;-2 6 1 9 1;-6 6 1 10 1;-15 7 2;3 7 1 8 1;-8 7 1 9 1;-17 7 1 10 1;1 8 1 9 1;-1 9 2;-5 9 1 10 1;-4 10 2"]]

def packet40 (v : Vertex 5) : TS := packet40Table.getD (vertexCode v) []

theorem packet40_zero : ∀ v, pbeq ((packet40 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet40_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet40 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet40_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet40 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet40_output40 : pbeq
    ((seriesOf 3 (fun v ↦ packet40 (Fin.insertNth 2 true v)) family).getD 3 [])
    (generators.getD 40 []) = true := by
  decide +kernel

theorem jet40_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 40 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet40
    packet40_zero packet40_lower packet40_upper 2 true
  rwa [eq_of_pbeq packet40_output40] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
