module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 23: initial direction supported at binary sites (5, 7). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet23Table : List TS :=
  [[[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "1", [], []],
   [[], [], [], []],
   [[], parsePoly "1", [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], parsePoly "-1 9 1", parsePoly "-1 1 1 9 1;-1 3 1 9 1;-2 9 2"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], parsePoly "-1 9 1", parsePoly "-1 1 1 9 1;-1 3 1 9 1;-2 9 2"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 0 1;-2 3 1;-2 7 1", parsePoly "-1 0 2;-4 0 1 3 1;-4 0 1 7 1;-4 3 2;-8 3 1 7 1;-4 7 2"],
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 0 1;-2 3 1;-2 7 1;-2 9 1", parsePoly "-1 0 2;-4 0 1 3 1;-4 0 1 7 1;-2 1 1 9 1;-4 3 2;-8 3 1 7 1;-2 3 1 9 1;-2 4 1 9 1;-2 5 1 9 1;-2 6 1 9 1;-4 7 2;-2 7 1 9 1;2 8 1 9 1;-2 9 2;2 9 1 10 1"]]

def packet23 (v : Vertex 5) : TS := packet23Table.getD (vertexCode v) []

theorem packet23_zero : ∀ v, pbeq ((packet23 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet23_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet23 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet23_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet23 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet23_output23 : pbeq
    ((seriesOf 3 (fun v ↦ packet23 (Fin.insertNth 1 true v)) family).getD 3 [])
    (generators.getD 23 []) = true := by
  decide +kernel

theorem jet23_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 23 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet23
    packet23_zero packet23_lower packet23_upper 1 true
  rwa [eq_of_pbeq packet23_output23] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
