module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 21: initial direction supported at binary sites (3, 7). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet21Table : List TS :=
  [[[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "1", [], []],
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
   [[], [], parsePoly "-1 7 1", parsePoly "-1 0 1 7 1;-1 3 1 7 1;-2 7 2"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], parsePoly "-1 7 1", parsePoly "-1 0 1 7 1;-1 3 1 7 1;-2 7 2"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 0 1;-2 3 1;-2 7 1", parsePoly "-1 0 2;-4 0 1 3 1;-4 0 1 7 1;-4 3 2;-8 3 1 7 1;-4 7 2"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 0 1;-2 3 1;-4 7 1", parsePoly "-1 0 2;-4 0 1 3 1;-6 0 1 7 1;-4 3 2;-10 3 1 7 1;-2 4 1 7 1;-2 5 1 7 1;-2 6 1 7 1;-10 7 2;2 7 1 8 1;2 7 1 9 1;2 7 1 10 1"]]

def packet21 (v : Vertex 5) : TS := packet21Table.getD (vertexCode v) []

theorem packet21_zero : ∀ v, pbeq ((packet21 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet21_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet21 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet21_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet21 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet21_output21 : pbeq
    ((seriesOf 3 (fun v ↦ packet21 (Fin.insertNth 2 true v)) family).getD 3 [])
    (generators.getD 21 []) = true := by
  decide +kernel

theorem jet21_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 21 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet21
    packet21_zero packet21_lower packet21_upper 2 true
  rwa [eq_of_pbeq packet21_output21] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
