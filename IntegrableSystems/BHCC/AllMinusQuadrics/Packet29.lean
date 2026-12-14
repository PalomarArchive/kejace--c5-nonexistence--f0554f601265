module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 29: initial direction supported at binary sites (5, 21). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet29Table : List TS :=
  [[[], [], [], []],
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
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 1 1;-2 3 1;-2 9 1", parsePoly "-1 1 2;-4 1 1 3 1;-4 1 1 9 1;-4 3 2;-8 3 1 9 1;-4 9 2"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "1", [], []],
   [[], [], [], []],
   [[], [], parsePoly "-1 3 1", parsePoly "-1 1 1 3 1;-2 3 2;-1 3 1 9 1"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], parsePoly "-1 3 1", parsePoly "-1 0 1 3 1;-2 3 2;-1 3 1 7 1"],
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 1 1;-4 3 1;-2 9 1", parsePoly "-1 0 1 3 1;-1 1 2;-5 1 1 3 1;-4 1 1 9 1;-8 3 2;-2 3 1 4 1;-2 3 1 5 1;-2 3 1 6 1;-3 3 1 7 1;2 3 1 8 1;-7 3 1 9 1;2 3 1 10 1;-4 9 2"]]

def packet29 (v : Vertex 5) : TS := packet29Table.getD (vertexCode v) []

theorem packet29_zero : ∀ v, pbeq ((packet29 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet29_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet29 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet29_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet29 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet29_output29 : pbeq
    ((seriesOf 3 (fun v ↦ packet29 (Fin.insertNth 1 true v)) family).getD 3 [])
    (generators.getD 29 []) = true := by
  decide +kernel

theorem jet29_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 29 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet29
    packet29_zero packet29_lower packet29_upper 1 true
  rwa [eq_of_pbeq packet29_output29] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
