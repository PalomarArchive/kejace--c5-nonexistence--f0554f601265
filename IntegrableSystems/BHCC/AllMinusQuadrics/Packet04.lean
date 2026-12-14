module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 4: initial direction supported at binary sites (19,). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet04Table : List TS :=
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
   [[], parsePoly "1", [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "1", parsePoly "-1 7 1", parsePoly "1 7 2"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "1", parsePoly "-1 7 1", parsePoly "1 7 2"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "1", parsePoly "-2 7 1", parsePoly "2 7 2"]]

def packet04 (v : Vertex 5) : TS := packet04Table.getD (vertexCode v) []

theorem packet04_zero : ∀ v, pbeq ((packet04 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet04_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet04 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet04_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet04 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet04_output4 : pbeq
    ((seriesOf 3 (fun v ↦ packet04 (Fin.insertNth 2 true v)) family).getD 3 [])
    (generators.getD 4 []) = true := by
  decide +kernel

theorem jet4_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 4 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet04
    packet04_zero packet04_lower packet04_upper 2 true
  rwa [eq_of_pbeq packet04_output4] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
