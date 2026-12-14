module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 30: initial direction supported at binary sites (6, 14). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet30Table : List TS :=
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
   [[], parsePoly "1", [], []],
   [[], [], parsePoly "-1 3 1", parsePoly "-1 2 1 3 1;-2 3 2;-1 3 1 10 1"],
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
   [[], [], parsePoly "-1 7 1", parsePoly "-1 0 1 7 1;-1 3 1 7 1;-2 7 2"],
   [[], parsePoly "-1", parsePoly "-1 2 1;-3 3 1;-1 7 1;-2 10 1", parsePoly "-1 0 1 3 1;-1 2 2;-5 2 1 3 1;-2 2 1 7 1;-4 2 1 10 1;-7 3 2;-5 3 1 7 1;-9 3 1 10 1;-1 7 2;-4 7 1 10 1;-4 10 2"]]

def packet30 (v : Vertex 5) : TS := packet30Table.getD (vertexCode v) []

theorem packet30_zero : ∀ v, pbeq ((packet30 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet30_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet30 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet30_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet30 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet30_output30 : pbeq
    ((seriesOf 3 (fun v ↦ packet30 (Fin.insertNth 3 true v)) family).getD 3 [])
    (generators.getD 30 []) = true := by
  decide +kernel

theorem jet30_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 30 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet30
    packet30_zero packet30_lower packet30_upper 3 true
  rwa [eq_of_pbeq packet30_output30] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
