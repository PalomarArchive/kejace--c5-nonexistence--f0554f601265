module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 25: initial direction supported at binary sites (6,). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet25Table : List TS :=
  [[[], [], [], []],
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
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 2 1;-2 3 1;-2 10 1", parsePoly "-1 2 2;-4 2 1 3 1;-4 2 1 10 1;-4 3 2;-8 3 1 10 1;-4 10 2"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 2 1;-2 3 1;-2 10 1", parsePoly "-1 2 2;-4 2 1 3 1;-4 2 1 10 1;-4 3 2;-8 3 1 10 1;-4 10 2"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 0 1;-2 3 1;-2 7 1", parsePoly "-1 0 2;-4 0 1 3 1;-4 0 1 7 1;-4 3 2;-8 3 1 7 1;-4 7 2"],
   [[], parsePoly "-2", parsePoly "-1 0 1;-2 2 1;-6 3 1;-2 7 1;-4 10 1", parsePoly "-2 0 1 2 1;-5 0 1 3 1;-1 0 1 7 1;-4 0 1 10 1;-2 2 2;-12 2 1 3 1;-4 2 1 7 1;-8 2 1 10 1;-18 3 2;-12 3 1 7 1;-24 3 1 10 1;-2 7 2;-8 7 1 10 1;-8 10 2"]]

def packet25 (v : Vertex 5) : TS := packet25Table.getD (vertexCode v) []

theorem packet25_zero : ∀ v, pbeq ((packet25 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet25_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet25 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet25_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet25 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet25_output25 : pbeq
    ((seriesOf 3 (fun v ↦ packet25 (Fin.insertNth 3 true v)) family).getD 3 [])
    (generators.getD 25 []) = true := by
  decide +kernel

theorem jet25_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 25 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet25
    packet25_zero packet25_lower packet25_upper 3 true
  rwa [eq_of_pbeq packet25_output25] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
