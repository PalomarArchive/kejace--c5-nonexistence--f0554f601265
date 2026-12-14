module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 34: initial direction supported at binary sites (12, 13). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet34Table : List TS :=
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
   [[], parsePoly "1", [], []],
   [[], parsePoly "1", [], []],
   [[], [], [], []],
   [[], [], parsePoly "-1 10 1", parsePoly "-1 8 1 10 1;-1 9 1 10 1;-2 10 2"],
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
   [[], [], parsePoly "-1 10 1", parsePoly "-1 2 1 10 1;-1 3 1 10 1;-2 10 2"],
   [[], parsePoly "-1", parsePoly "-1 2 1;-2 3 1;-2 10 1", parsePoly "-1 2 2;-4 2 1 3 1;-4 2 1 10 1;-4 3 2;-8 3 1 10 1;-4 10 2"],
   [[], parsePoly "-1", parsePoly "-1 2 1;-2 3 1;-4 10 1", parsePoly "-1 2 2;-4 2 1 3 1;-7 2 1 10 1;-4 3 2;-13 3 1 10 1;-1 8 1 10 1;-1 9 1 10 1;-12 10 2"]]

def packet34 (v : Vertex 5) : TS := packet34Table.getD (vertexCode v) []

theorem packet34_zero : ∀ v, pbeq ((packet34 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet34_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet34 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet34_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet34 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet34_output34 : pbeq
    ((seriesOf 3 (fun v ↦ packet34 (Fin.insertNth 2 true v)) family).getD 3 [])
    (generators.getD 34 []) = true := by
  decide +kernel

theorem jet34_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 34 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet34
    packet34_zero packet34_lower packet34_upper 2 true
  rwa [eq_of_pbeq packet34_output34] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
