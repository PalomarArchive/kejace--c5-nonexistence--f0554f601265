module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 33: initial direction supported at binary sites (10, 11). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet33Table : List TS :=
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
   [[], parsePoly "1", [], []],
   [[], parsePoly "1", [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], parsePoly "-1 10 1", parsePoly "-1 6 1 10 1;-1 7 1 10 1;-2 10 2"],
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
   [[], [], parsePoly "-1 10 1", parsePoly "-1 2 1 10 1;-1 3 1 10 1;-2 10 2"],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 1 1;-2 3 1;-2 9 1", parsePoly "-1 1 2;-4 1 1 3 1;-4 1 1 9 1;-4 3 2;-8 3 1 9 1;-4 9 2"],
   [[], parsePoly "-1", parsePoly "-1 1 1;-2 3 1;-2 9 1;-2 10 1", parsePoly "-1 1 2;-4 1 1 3 1;-4 1 1 9 1;-2 1 1 10 1;-1 2 1 10 1;-4 3 2;-8 3 1 9 1;-5 3 1 10 1;-1 6 1 10 1;-1 7 1 10 1;-4 9 2;-4 9 1 10 1;-4 10 2"]]

def packet33 (v : Vertex 5) : TS := packet33Table.getD (vertexCode v) []

theorem packet33_zero : ∀ v, pbeq ((packet33 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet33_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet33 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet33_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet33 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet33_output33 : pbeq
    ((seriesOf 3 (fun v ↦ packet33 (Fin.insertNth 1 true v)) family).getD 3 [])
    (generators.getD 33 []) = true := by
  decide +kernel

theorem jet33_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 33 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet33
    packet33_zero packet33_lower packet33_upper 1 true
  rwa [eq_of_pbeq packet33_output33] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
