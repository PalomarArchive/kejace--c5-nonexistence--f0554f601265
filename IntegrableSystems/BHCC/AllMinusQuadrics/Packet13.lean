module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 13: initial direction supported at binary sites (17, 25). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet13Table : List TS :=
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
   [[], parsePoly "1", [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 5 1;-2 7 1;-2 9 1", parsePoly "-1 5 2;-4 5 1 7 1;-4 5 1 9 1;-4 7 2;-8 7 1 9 1;-4 9 2"],
   [[], [], [], []],
   [[], parsePoly "1", [], []],
   [[], [], [], []],
   [[], [], parsePoly "-1 7 1", parsePoly "-1 5 1 7 1;-2 7 2;-1 7 1 9 1"],
   [[], [], [], []],
   [[], [], parsePoly "-1 7 1", parsePoly "-1 5 1 7 1;-2 7 2;-1 7 1 9 1"],
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 5 1;-4 7 1;-2 9 1", parsePoly "-2 4 1 7 1;-1 5 2;-8 5 1 7 1;-4 5 1 9 1;-2 6 1 7 1;-10 7 2;2 7 1 8 1;-8 7 1 9 1;2 7 1 10 1;-4 9 2"]]

def packet13 (v : Vertex 5) : TS := packet13Table.getD (vertexCode v) []

theorem packet13_zero : ∀ v, pbeq ((packet13 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet13_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet13 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet13_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet13 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet13_output13 : pbeq
    ((seriesOf 3 (fun v ↦ packet13 (Fin.insertNth 1 true v)) family).getD 3 [])
    (generators.getD 13 []) = true := by
  decide +kernel

theorem jet13_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 13 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet13
    packet13_zero packet13_lower packet13_upper 1 true
  rwa [eq_of_pbeq packet13_output13] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
