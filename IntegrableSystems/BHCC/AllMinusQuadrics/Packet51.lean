module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 51: initial direction supported at binary sites (3,). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet51Table : List TS :=
  [[[], [], [], []],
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
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 0 1;-2 3 1;-2 7 1", parsePoly "-1 0 2;-4 0 1 3 1;-4 0 1 7 1;-4 3 2;-8 3 1 7 1;-4 7 2"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 0 1;-2 3 1;-2 7 1", parsePoly "-1 0 2;-4 0 1 3 1;-4 0 1 7 1;-4 3 2;-8 3 1 7 1;-4 7 2"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 0 1;-2 3 1;-2 7 1", parsePoly "-1 0 2;-4 0 1 3 1;-4 0 1 7 1;-4 3 2;-8 3 1 7 1;-4 7 2"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "-2", parsePoly "-3 0 1;-6 3 1;-6 7 1", parsePoly "-3 0 2;-12 0 1 3 1;-3 0 1 4 1;-3 0 1 5 1;-3 0 1 6 1;-15 0 1 7 1;3 0 1 8 1;3 0 1 9 1;3 0 1 10 1;-12 3 2;-6 3 1 4 1;-6 3 1 5 1;-6 3 1 6 1;-30 3 1 7 1;6 3 1 8 1;6 3 1 9 1;6 3 1 10 1;-6 4 1 7 1;-6 5 1 7 1;-6 6 1 7 1;-18 7 2;6 7 1 8 1;6 7 1 9 1;6 7 1 10 1"]]

def packet51 (v : Vertex 5) : TS := packet51Table.getD (vertexCode v) []

theorem packet51_zero : ∀ v, pbeq ((packet51 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet51_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet51 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet51_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet51 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet51_output52 : pbeq
    ((seriesOf 3 (fun v ↦ packet51 (Fin.insertNth 2 true v)) family).getD 3 [])
    (generators.getD 52 []) = true := by
  decide +kernel

theorem jet52_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 52 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet51
    packet51_zero packet51_lower packet51_upper 2 true
  rwa [eq_of_pbeq packet51_output52] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
