module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 26: initial direction supported at binary sites (12,). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet26Table : List TS :=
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
   [[], parsePoly "1", [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 8 1;-2 9 1;-2 10 1", parsePoly "-1 8 2;-4 8 1 9 1;-4 8 1 10 1;-4 9 2;-8 9 1 10 1;-4 10 2"],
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
   [[], parsePoly "-1", parsePoly "-1 2 1;-2 3 1;-2 10 1", parsePoly "-1 2 2;-4 2 1 3 1;-4 2 1 10 1;-4 3 2;-8 3 1 10 1;-4 10 2"],
   [[], parsePoly "-1", parsePoly "-1 2 1;-2 3 1;-2 10 1", parsePoly "-1 2 2;-4 2 1 3 1;-4 2 1 10 1;-4 3 2;-8 3 1 10 1;-4 10 2"],
   [[], parsePoly "-2", parsePoly "-2 2 1;-4 3 1;-1 8 1;-2 9 1;-6 10 1", parsePoly "-2 2 2;-8 2 1 3 1;-1 2 1 8 1;-2 2 1 9 1;-12 2 1 10 1;-8 3 2;-3 3 1 8 1;-6 3 1 9 1;-26 3 1 10 1;-1 8 2;-4 8 1 9 1;-5 8 1 10 1;-4 9 2;-10 9 1 10 1;-18 10 2"]]

def packet26 (v : Vertex 5) : TS := packet26Table.getD (vertexCode v) []

theorem packet26_zero : ∀ v, pbeq ((packet26 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet26_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet26 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet26_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet26 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet26_output26 : pbeq
    ((seriesOf 3 (fun v ↦ packet26 (Fin.insertNth 4 true v)) family).getD 3 [])
    (generators.getD 26 []) = true := by
  decide +kernel

theorem jet26_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 26 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet26
    packet26_zero packet26_lower packet26_upper 4 true
  rwa [eq_of_pbeq packet26_output26] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
