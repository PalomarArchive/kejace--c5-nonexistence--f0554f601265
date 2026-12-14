module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 35: initial direction supported at binary sites (12, 14). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet35Table : List TS :=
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
   [[], [], [], []],
   [[], parsePoly "1", [], []],
   [[], [], parsePoly "-1 9 1", parsePoly "-1 8 1 9 1;-2 9 2;-1 9 1 10 1"],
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
   [[], parsePoly "-1", parsePoly "-1 2 1;-2 3 1;-2 10 1", parsePoly "-1 2 2;-4 2 1 3 1;-4 2 1 10 1;-4 3 2;-8 3 1 10 1;-4 10 2"],
   [[], [], parsePoly "-1 10 1", parsePoly "-1 2 1 10 1;-1 3 1 10 1;-2 10 2"],
   [[], parsePoly "-1", parsePoly "-1 2 1;-2 3 1;-1 9 1;-3 10 1", parsePoly "-1 2 2;-4 2 1 3 1;-1 2 1 9 1;-6 2 1 10 1;-4 3 2;-1 3 1 9 1;-12 3 1 10 1;-1 8 1 9 1;-2 9 2;-2 9 1 10 1;-9 10 2"]]

def packet35 (v : Vertex 5) : TS := packet35Table.getD (vertexCode v) []

theorem packet35_zero : ∀ v, pbeq ((packet35 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet35_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet35 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet35_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet35 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet35_output35 : pbeq
    ((seriesOf 3 (fun v ↦ packet35 (Fin.insertNth 4 true v)) family).getD 3 [])
    (generators.getD 35 []) = true := by
  decide +kernel

theorem jet35_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 35 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet35
    packet35_zero packet35_lower packet35_upper 4 true
  rwa [eq_of_pbeq packet35_output35] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
