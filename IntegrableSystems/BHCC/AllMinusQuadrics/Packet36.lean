module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 36: initial direction supported at binary sites (18, 22). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet36Table : List TS :=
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
   [[], parsePoly "1", [], []],
   [[], [], parsePoly "-1 7 1", parsePoly "-1 6 1 7 1;-2 7 2;-1 7 1 10 1"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 6 1;-2 7 1;-2 10 1", parsePoly "-1 6 2;-4 6 1 7 1;-4 6 1 10 1;-4 7 2;-8 7 1 10 1;-4 10 2"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], parsePoly "-1 9 1", parsePoly "-1 5 1 9 1;-1 7 1 9 1;-2 9 2"],
   [[], parsePoly "-1", parsePoly "-1 6 1;-3 7 1;-1 9 1;-2 10 1", parsePoly "-1 5 1 7 1;-1 6 2;-5 6 1 7 1;-2 6 1 9 1;-4 6 1 10 1;-7 7 2;-5 7 1 9 1;-9 7 1 10 1;-1 9 2;-4 9 1 10 1;-4 10 2"]]

def packet36 (v : Vertex 5) : TS := packet36Table.getD (vertexCode v) []

theorem packet36_zero : ∀ v, pbeq ((packet36 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet36_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet36 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet36_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet36 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet36_output36 : pbeq
    ((seriesOf 3 (fun v ↦ packet36 (Fin.insertNth 2 true v)) family).getD 3 [])
    (generators.getD 36 []) = true := by
  decide +kernel

theorem jet36_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 36 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet36
    packet36_zero packet36_lower packet36_upper 2 true
  rwa [eq_of_pbeq packet36_output36] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
