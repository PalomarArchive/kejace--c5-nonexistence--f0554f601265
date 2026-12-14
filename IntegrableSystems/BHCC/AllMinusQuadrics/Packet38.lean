module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 38: initial direction supported at binary sites (10, 14). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet38Table : List TS :=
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
   [[], parsePoly "1", [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "1", [], []],
   [[], [], parsePoly "-1 7 1", parsePoly "-1 6 1 7 1;-2 7 2;-1 7 1 10 1"],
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
   [[], parsePoly "-1", parsePoly "-1 2 1;-2 3 1;-2 10 1", parsePoly "-1 2 2;-4 2 1 3 1;-4 2 1 10 1;-4 3 2;-8 3 1 10 1;-4 10 2"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], parsePoly "-1 9 1", parsePoly "-1 1 1 9 1;-1 3 1 9 1;-2 9 2"],
   [[], parsePoly "-1", parsePoly "-1 2 1;-2 3 1;-1 7 1;-1 9 1;-2 10 1", parsePoly "-1 1 1 7 1;-1 2 2;-4 2 1 3 1;-2 2 1 9 1;-4 2 1 10 1;-4 3 2;-1 3 1 7 1;-4 3 1 9 1;-8 3 1 10 1;-1 6 1 7 1;-2 7 2;-1 7 1 9 1;-1 7 1 10 1;-1 9 2;-4 9 1 10 1;-4 10 2"]]

def packet38 (v : Vertex 5) : TS := packet38Table.getD (vertexCode v) []

theorem packet38_zero : ∀ v, pbeq ((packet38 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet38_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet38 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet38_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet38 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet38_output38 : pbeq
    ((seriesOf 3 (fun v ↦ packet38 (Fin.insertNth 2 true v)) family).getD 3 [])
    (generators.getD 38 []) = true := by
  decide +kernel

theorem jet38_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 38 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet38
    packet38_zero packet38_lower packet38_upper 2 true
  rwa [eq_of_pbeq packet38_output38] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
