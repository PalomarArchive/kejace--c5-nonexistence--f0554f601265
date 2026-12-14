module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 20: initial direction supported at binary sites (24, 28). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet20Table : List TS :=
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
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "1", [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 8 1;-2 9 1;-2 10 1", parsePoly "-1 8 2;-4 8 1 9 1;-4 8 1 10 1;-4 9 2;-8 9 1 10 1;-4 10 2"],
   [[], parsePoly "1", [], []],
   [[], [], parsePoly "-1 9 1", parsePoly "-1 8 1 9 1;-2 9 2;-1 9 1 10 1"],
   [[], [], parsePoly "-1 9 1", parsePoly "-1 8 1 9 1;-2 9 2;-1 9 1 10 1"],
   [[], parsePoly "-1", parsePoly "-1 8 1;-4 9 1;-2 10 1", parsePoly "-1 8 2;-8 8 1 9 1;-4 8 1 10 1;-12 9 2;-14 9 1 10 1;-4 10 2"]]

def packet20 (v : Vertex 5) : TS := packet20Table.getD (vertexCode v) []

theorem packet20_zero : ∀ v, pbeq ((packet20 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet20_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet20 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet20_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet20 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet20_output20 : pbeq
    ((seriesOf 3 (fun v ↦ packet20 (Fin.insertNth 3 true v)) family).getD 3 [])
    (generators.getD 20 []) = true := by
  decide +kernel

theorem jet20_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 20 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet20
    packet20_zero packet20_lower packet20_upper 3 true
  rwa [eq_of_pbeq packet20_output20] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
