module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 11: initial direction supported at binary sites (10, 26). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet11Table : List TS :=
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
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 6 1;-2 7 1;-2 10 1", parsePoly "-1 6 2;-4 6 1 7 1;-4 6 1 10 1;-4 7 2;-8 7 1 10 1;-4 10 2"],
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
   [[], [], parsePoly "-1 3 1", parsePoly "-1 2 1 3 1;-2 3 2;-1 3 1 10 1"],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], parsePoly "-1 3 1", parsePoly "-1 1 1 3 1;-2 3 2;-1 3 1 9 1"],
   [[], parsePoly "-1", parsePoly "-2 3 1;-1 6 1;-2 7 1;-2 10 1", parsePoly "-1 1 1 3 1;-1 2 1 3 1;-4 3 2;-2 3 1 6 1;-4 3 1 7 1;-1 3 1 9 1;-5 3 1 10 1;-1 6 2;-4 6 1 7 1;-4 6 1 10 1;-4 7 2;-8 7 1 10 1;-4 10 2"]]

def packet11 (v : Vertex 5) : TS := packet11Table.getD (vertexCode v) []

theorem packet11_zero : ∀ v, pbeq ((packet11 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet11_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet11 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet11_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet11 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet11_output11 : pbeq
    ((seriesOf 3 (fun v ↦ packet11 (Fin.insertNth 1 true v)) family).getD 3 [])
    (generators.getD 11 []) = true := by
  decide +kernel

theorem jet11_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 11 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet11
    packet11_zero packet11_lower packet11_upper 1 true
  rwa [eq_of_pbeq packet11_output11] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
