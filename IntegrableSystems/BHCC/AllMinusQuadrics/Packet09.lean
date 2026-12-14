module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 9: initial direction supported at binary sites (28,). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet09Table : List TS :=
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
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "1", [], []],
   [[], parsePoly "1", parsePoly "-1 10 1", parsePoly "1 10 2"],
   [[], parsePoly "1", parsePoly "-1 10 1", parsePoly "1 10 2"],
   [[], parsePoly "1", parsePoly "-2 10 1", parsePoly "4 10 2"]]

def packet09 (v : Vertex 5) : TS := packet09Table.getD (vertexCode v) []

theorem packet09_zero : ∀ v, pbeq ((packet09 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet09_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet09 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet09_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet09 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet09_output9 : pbeq
    ((seriesOf 3 (fun v ↦ packet09 (Fin.insertNth 2 true v)) family).getD 3 [])
    (generators.getD 9 []) = true := by
  decide +kernel

theorem jet9_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 9 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet09
    packet09_zero packet09_lower packet09_upper 2 true
  rwa [eq_of_pbeq packet09_output9] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
