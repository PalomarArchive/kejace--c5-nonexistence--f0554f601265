module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 31: initial direction supported at binary sites (6, 22). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet31Table : List TS :=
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
   [[], parsePoly "1", [], []],
   [[], [], parsePoly "-1 3 1", parsePoly "-1 2 1 3 1;-2 3 2;-1 3 1 10 1"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], parsePoly "-1 3 1", parsePoly "-1 0 1 3 1;-2 3 2;-1 3 1 7 1"],
   [[], parsePoly "-1", parsePoly "-1 2 1;-4 3 1;-2 10 1", parsePoly "-1 0 1 3 1;-1 2 2;-7 2 1 3 1;-4 2 1 10 1;-12 3 2;-1 3 1 7 1;-13 3 1 10 1;-4 10 2"]]

def packet31 (v : Vertex 5) : TS := packet31Table.getD (vertexCode v) []

theorem packet31_zero : ∀ v, pbeq ((packet31 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet31_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet31 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet31_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet31 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet31_output31 : pbeq
    ((seriesOf 3 (fun v ↦ packet31 (Fin.insertNth 1 true v)) family).getD 3 [])
    (generators.getD 31 []) = true := by
  decide +kernel

theorem jet31_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 31 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet31
    packet31_zero packet31_lower packet31_upper 1 true
  rwa [eq_of_pbeq packet31_output31] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
