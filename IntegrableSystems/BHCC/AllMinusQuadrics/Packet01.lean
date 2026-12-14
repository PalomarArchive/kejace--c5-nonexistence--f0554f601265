module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 1: initial direction supported at binary sites (11,). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet01Table : List TS :=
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
   [[], parsePoly "1", [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "1", parsePoly "-1 7 1", parsePoly "1 7 2"],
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
   [[], parsePoly "1", parsePoly "-1 3 1", parsePoly "1 3 2"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "1", parsePoly "-1 3 1;-1 7 1", parsePoly "1 3 2;1 7 2"]]

def packet01 (v : Vertex 5) : TS := packet01Table.getD (vertexCode v) []

theorem packet01_zero : ∀ v, pbeq ((packet01 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet01_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet01 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet01_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet01 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet01_output1 : pbeq
    ((seriesOf 3 (fun v ↦ packet01 (Fin.insertNth 2 true v)) family).getD 3 [])
    (generators.getD 1 []) = true := by
  decide +kernel

theorem jet1_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 1 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet01
    packet01_zero packet01_lower packet01_upper 2 true
  rwa [eq_of_pbeq packet01_output1] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
