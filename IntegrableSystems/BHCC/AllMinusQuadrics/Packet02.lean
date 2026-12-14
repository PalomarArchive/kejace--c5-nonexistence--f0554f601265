module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 2: initial direction supported at binary sites (13,). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet02Table : List TS :=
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
   [[], parsePoly "1", [], []],
   [[], [], [], []],
   [[], parsePoly "1", parsePoly "-1 9 1", parsePoly "1 9 2"],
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
   [[], parsePoly "1", parsePoly "-1 3 1", parsePoly "1 3 2"],
   [[], [], [], []],
   [[], parsePoly "1", parsePoly "-1 3 1;-1 9 1", parsePoly "1 3 2;1 9 2"]]

def packet02 (v : Vertex 5) : TS := packet02Table.getD (vertexCode v) []

theorem packet02_zero : ∀ v, pbeq ((packet02 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet02_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet02 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet02_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet02 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet02_output2 : pbeq
    ((seriesOf 3 (fun v ↦ packet02 (Fin.insertNth 1 true v)) family).getD 3 [])
    (generators.getD 2 []) = true := by
  decide +kernel

theorem jet2_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 2 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet02
    packet02_zero packet02_lower packet02_upper 1 true
  rwa [eq_of_pbeq packet02_output2] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
