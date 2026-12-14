module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 45: initial direction supported at binary sites (19, 20). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet45Table : List TS :=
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
   [[], parsePoly "1", [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], parsePoly "-1 4 1", parsePoly "1 4 1 7 1;-1 4 1 8 1;-2 4 1 9 1;-2 4 1 10 1"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "1", parsePoly "-1 7 1", parsePoly "1 7 2"],
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 6 1;-2 7 1;-2 10 1", parsePoly "-1 6 2;-4 6 1 7 1;-4 6 1 10 1;-4 7 2;-8 7 1 10 1;-4 10 2"],
   [[], parsePoly "-1", parsePoly "-1 6 1;-2 7 1;-2 10 1", parsePoly "-1 6 2;-4 6 1 7 1;-4 6 1 10 1;-4 7 2;-8 7 1 10 1;-4 10 2"],
   [[], parsePoly "-1", parsePoly "1 5 1;-1 6 1;-4 7 1;-1 8 1;-1 9 1;-5 10 1", parsePoly "1 4 1 5 1;2 4 1 7 1;-1 4 1 8 1;-1 4 1 9 1;1 5 2;1 5 1 6 1;2 5 1 7 1;-1 5 1 8 1;-1 6 2;-4 6 1 7 1;-1 6 1 8 1;-1 6 1 9 1;-8 6 1 10 1;-6 7 2;-5 7 1 8 1;-7 7 1 9 1;-24 7 1 10 1;-1 8 1 9 1;-3 8 1 10 1;-1 9 2;-6 9 1 10 1;-15 10 2"]]

def packet45 (v : Vertex 5) : TS := packet45Table.getD (vertexCode v) []

theorem packet45_zero : ∀ v, pbeq ((packet45 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet45_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet45 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet45_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet45 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet45_output45 : pbeq
    ((seriesOf 3 (fun v ↦ packet45 (Fin.insertNth 3 true v)) family).getD 3 [])
    (generators.getD 45 []) = true := by
  decide +kernel

theorem jet45_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 45 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet45
    packet45_zero packet45_lower packet45_upper 3 true
  rwa [eq_of_pbeq packet45_output45] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
