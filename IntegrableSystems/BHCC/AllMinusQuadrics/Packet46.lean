module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 46: initial direction supported at binary sites (24,). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet46Table : List TS :=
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
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 8 1;-2 9 1;-2 10 1", parsePoly "-1 8 2;-4 8 1 9 1;-4 8 1 10 1;-4 9 2;-8 9 1 10 1;-4 10 2"],
   [[], parsePoly "-1", parsePoly "-1 8 1;-2 9 1;-2 10 1", parsePoly "-1 8 2;-4 8 1 9 1;-4 8 1 10 1;-4 9 2;-8 9 1 10 1;-4 10 2"],
   [[], parsePoly "-2", parsePoly "-3 8 1;-6 9 1;-6 10 1", parsePoly "-4 8 2;-17 8 1 9 1;-17 8 1 10 1;-18 9 2;-36 9 1 10 1;-18 10 2"]]

def packet46 (v : Vertex 5) : TS := packet46Table.getD (vertexCode v) []

theorem packet46_zero : ∀ v, pbeq ((packet46 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet46_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet46 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet46_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet46 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet46_output46 : pbeq
    ((seriesOf 3 (fun v ↦ packet46 (Fin.insertNth 3 true v)) family).getD 3 [])
    (generators.getD 46 []) = true := by
  decide +kernel

theorem jet46_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 46 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet46
    packet46_zero packet46_lower packet46_upper 3 true
  rwa [eq_of_pbeq packet46_output46] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
