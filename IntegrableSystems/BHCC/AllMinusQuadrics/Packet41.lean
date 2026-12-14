module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 41: initial direction supported at binary sites (18, 25). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet41Table : List TS :=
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
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 6 1;-2 7 1;-2 10 1", parsePoly "-1 6 2;-4 6 1 7 1;-4 6 1 10 1;-4 7 2;-8 7 1 10 1;-4 10 2"],
   [[], [], [], []],
   [[], parsePoly "1", [], []],
   [[], [], [], []],
   [[], [], parsePoly "-1 4 1;-2 6 1;-2 7 1;2 8 1;2 9 1", parsePoly "-1 4 1 6 1;-2 4 1 7 1;1 4 1 9 1;-2 4 1 10 1;-2 6 2;-6 6 1 7 1;2 6 1 8 1;4 6 1 9 1;-4 6 1 10 1;-4 7 2;4 7 1 8 1;6 7 1 9 1;-4 7 1 10 1;-2 8 1 9 1;4 8 1 10 1;-2 9 2;4 9 1 10 1"],
   [[], [], [], []],
   [[], parsePoly "1", parsePoly "-1 9 1", parsePoly "1 9 2"],
   [[], parsePoly "-1", parsePoly "-1 5 1;-2 7 1;-2 9 1", parsePoly "-1 5 2;-4 5 1 7 1;-4 5 1 9 1;-4 7 2;-8 7 1 9 1;-4 9 2"],
   [[], parsePoly "-1", parsePoly "-2 6 1;-5 7 1;1 8 1;-2 9 1;-3 10 1", parsePoly "-1 4 1 5 1;1 4 1 8 1;1 4 1 10 1;-2 5 1 6 1;-2 5 1 7 1;2 5 1 8 1;2 5 1 9 1;-2 6 2;-11 6 1 7 1;2 6 1 8 1;-3 6 1 9 1;-6 6 1 10 1;-15 7 2;2 7 1 8 1;-8 7 1 9 1;-20 7 1 10 1;-1 8 2;-2 8 1 9 1;-2 9 2;-7 9 1 10 1;-7 10 2"]]

def packet41 (v : Vertex 5) : TS := packet41Table.getD (vertexCode v) []

theorem packet41_zero : ∀ v, pbeq ((packet41 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet41_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet41 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet41_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet41 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet41_output41 : pbeq
    ((seriesOf 3 (fun v ↦ packet41 (Fin.insertNth 2 true v)) family).getD 3 [])
    (generators.getD 41 []) = true := by
  decide +kernel

theorem jet41_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 41 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet41
    packet41_zero packet41_lower packet41_upper 2 true
  rwa [eq_of_pbeq packet41_output41] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
