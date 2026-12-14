module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 10: initial direction supported at binary sites (9, 25). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet10Table : List TS :=
  [[[], [], [], []],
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
   [[], [], parsePoly "-1 3 1", parsePoly "-1 1 1 3 1;-2 3 2;-1 3 1 9 1"],
   [[], [], [], []],
   [[], [], parsePoly "-1 3 1", parsePoly "-1 1 1 3 1;-2 3 2;-1 3 1 9 1"],
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-2 3 1;-1 5 1;-2 7 1;-2 9 1", parsePoly "-2 1 1 3 1;-4 3 2;-2 3 1 4 1;-2 3 1 5 1;-2 3 1 6 1;-2 3 1 7 1;2 3 1 8 1;2 3 1 10 1;-1 5 2;-4 5 1 7 1;-4 5 1 9 1;-4 7 2;-8 7 1 9 1;-4 9 2"]]

def packet10 (v : Vertex 5) : TS := packet10Table.getD (vertexCode v) []

theorem packet10_zero : ∀ v, pbeq ((packet10 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet10_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet10 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet10_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet10 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet10_output10 : pbeq
    ((seriesOf 3 (fun v ↦ packet10 (Fin.insertNth 1 true v)) family).getD 3 [])
    (generators.getD 10 []) = true := by
  decide +kernel

theorem jet10_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 10 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet10
    packet10_zero packet10_lower packet10_upper 1 true
  rwa [eq_of_pbeq packet10_output10] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
