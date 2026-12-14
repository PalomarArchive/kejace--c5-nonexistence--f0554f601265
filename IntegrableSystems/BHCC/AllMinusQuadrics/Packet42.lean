module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 42: initial direction supported at binary sites (17,). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet42Table : List TS :=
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
   [[], parsePoly "-1", parsePoly "-1 5 1;-2 7 1;-2 9 1", parsePoly "-1 5 2;-4 5 1 7 1;-4 5 1 9 1;-4 7 2;-8 7 1 9 1;-4 9 2"],
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 5 1;-2 7 1;-2 9 1", parsePoly "-1 5 2;-4 5 1 7 1;-4 5 1 9 1;-4 7 2;-8 7 1 9 1;-4 9 2"],
   [[], [], [], []],
   [[], parsePoly "-2", parsePoly "-3 5 1;-6 7 1;-6 9 1", parsePoly "-3 4 1 5 1;-6 4 1 7 1;-6 4 1 9 1;-6 5 2;-3 5 1 6 1;-21 5 1 7 1;3 5 1 8 1;-15 5 1 9 1;3 5 1 10 1;-6 6 1 7 1;-6 6 1 9 1;-18 7 2;6 7 1 8 1;-24 7 1 9 1;6 7 1 10 1;6 8 1 9 1;-6 9 2;6 9 1 10 1"]]

def packet42 (v : Vertex 5) : TS := packet42Table.getD (vertexCode v) []

theorem packet42_zero : ∀ v, pbeq ((packet42 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet42_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet42 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet42_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet42 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet42_output42 : pbeq
    ((seriesOf 3 (fun v ↦ packet42 (Fin.insertNth 1 true v)) family).getD 3 [])
    (generators.getD 42 []) = true := by
  decide +kernel

theorem jet42_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 42 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet42
    packet42_zero packet42_lower packet42_upper 1 true
  rwa [eq_of_pbeq packet42_output42] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
