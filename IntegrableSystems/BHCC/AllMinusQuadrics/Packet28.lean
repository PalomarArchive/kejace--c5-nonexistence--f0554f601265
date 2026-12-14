module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 28: initial direction supported at binary sites (20,). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet28Table : List TS :=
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
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 8 1;-2 9 1;-2 10 1", parsePoly "-1 8 2;-4 8 1 9 1;-4 8 1 10 1;-4 9 2;-8 9 1 10 1;-4 10 2"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 6 1;-2 7 1;-2 10 1", parsePoly "-1 6 2;-4 6 1 7 1;-4 6 1 10 1;-4 7 2;-8 7 1 10 1;-4 10 2"],
   [[], parsePoly "-1", parsePoly "-1 6 1;-2 7 1;-2 10 1", parsePoly "-1 6 2;-4 6 1 7 1;-4 6 1 10 1;-4 7 2;-8 7 1 10 1;-4 10 2"],
   [[], parsePoly "-2", parsePoly "-2 6 1;-4 7 1;-1 8 1;-2 9 1;-6 10 1", parsePoly "-2 6 2;-8 6 1 7 1;-1 6 1 8 1;-2 6 1 9 1;-12 6 1 10 1;-8 7 2;-3 7 1 8 1;-6 7 1 9 1;-26 7 1 10 1;-1 8 2;-4 8 1 9 1;-5 8 1 10 1;-4 9 2;-10 9 1 10 1;-18 10 2"]]

def packet28 (v : Vertex 5) : TS := packet28Table.getD (vertexCode v) []

theorem packet28_zero : ∀ v, pbeq ((packet28 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet28_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet28 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet28_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet28 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet28_output28 : pbeq
    ((seriesOf 3 (fun v ↦ packet28 (Fin.insertNth 3 true v)) family).getD 3 [])
    (generators.getD 28 []) = true := by
  decide +kernel

theorem jet28_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 28 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet28
    packet28_zero packet28_lower packet28_upper 3 true
  rwa [eq_of_pbeq packet28_output28] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
