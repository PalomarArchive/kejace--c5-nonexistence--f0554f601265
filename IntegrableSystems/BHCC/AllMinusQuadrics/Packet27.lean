module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 27: initial direction supported at binary sites (18,). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet27Table : List TS :=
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
   [[], parsePoly "1", [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 6 1;-2 7 1;-2 10 1", parsePoly "-1 6 2;-4 6 1 7 1;-4 6 1 10 1;-4 7 2;-8 7 1 10 1;-4 10 2"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 6 1;-2 7 1;-2 10 1", parsePoly "-1 6 2;-4 6 1 7 1;-4 6 1 10 1;-4 7 2;-8 7 1 10 1;-4 10 2"],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 5 1;-2 7 1;-2 9 1", parsePoly "-1 5 2;-4 5 1 7 1;-4 5 1 9 1;-4 7 2;-8 7 1 9 1;-4 9 2"],
   [[], parsePoly "-2", parsePoly "-1 5 1;-2 6 1;-6 7 1;-2 9 1;-4 10 1", parsePoly "-2 5 1 6 1;-5 5 1 7 1;-1 5 1 9 1;-4 5 1 10 1;-2 6 2;-12 6 1 7 1;-4 6 1 9 1;-8 6 1 10 1;-18 7 2;-12 7 1 9 1;-24 7 1 10 1;-2 9 2;-8 9 1 10 1;-8 10 2"]]

def packet27 (v : Vertex 5) : TS := packet27Table.getD (vertexCode v) []

theorem packet27_zero : ∀ v, pbeq ((packet27 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet27_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet27 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet27_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet27 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet27_output27 : pbeq
    ((seriesOf 3 (fun v ↦ packet27 (Fin.insertNth 2 true v)) family).getD 3 [])
    (generators.getD 27 []) = true := by
  decide +kernel

theorem jet27_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 27 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet27
    packet27_zero packet27_lower packet27_upper 2 true
  rwa [eq_of_pbeq packet27_output27] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
