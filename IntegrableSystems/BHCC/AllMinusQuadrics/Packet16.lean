module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 16: initial direction supported at binary sites (20, 21). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet16Table : List TS :=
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
   [[], parsePoly "1", [], []],
   [[], parsePoly "1", [], []],
   [[], [], [], []],
   [[], [], parsePoly "-1 10 1", parsePoly "-1 8 1 10 1;-1 9 1 10 1;-2 10 2"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], parsePoly "-1 10 1", parsePoly "-1 6 1 10 1;-1 7 1 10 1;-2 10 2"],
   [[], parsePoly "-1", parsePoly "-1 6 1;-2 7 1;-2 10 1", parsePoly "-1 6 2;-4 6 1 7 1;-4 6 1 10 1;-4 7 2;-8 7 1 10 1;-4 10 2"],
   [[], parsePoly "-1", parsePoly "-1 6 1;-2 7 1;-4 10 1", parsePoly "-1 6 2;-4 6 1 7 1;-7 6 1 10 1;-4 7 2;-13 7 1 10 1;-1 8 1 10 1;-1 9 1 10 1;-12 10 2"]]

def packet16 (v : Vertex 5) : TS := packet16Table.getD (vertexCode v) []

theorem packet16_zero : ∀ v, pbeq ((packet16 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet16_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet16 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet16_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet16 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet16_output16 : pbeq
    ((seriesOf 3 (fun v ↦ packet16 (Fin.insertNth 2 true v)) family).getD 3 [])
    (generators.getD 16 []) = true := by
  decide +kernel

theorem jet16_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 16 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet16
    packet16_zero packet16_lower packet16_upper 2 true
  rwa [eq_of_pbeq packet16_output16] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
