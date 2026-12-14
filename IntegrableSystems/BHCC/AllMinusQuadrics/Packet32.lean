module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 32: initial direction supported at binary sites (9, 11). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet32Table : List TS :=
  [[[], [], [], []],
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
   [[], parsePoly "1", [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], [], []],
   [[], [], parsePoly "-1 9 1", parsePoly "-1 5 1 9 1;-1 7 1 9 1;-2 9 2"],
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
   [[], [], parsePoly "-1 9 1", parsePoly "-1 1 1 9 1;-1 3 1 9 1;-2 9 2"],
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 1 1;-2 3 1;-2 9 1", parsePoly "-1 1 2;-4 1 1 3 1;-4 1 1 9 1;-4 3 2;-8 3 1 9 1;-4 9 2"],
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 1 1;-2 3 1;-4 9 1", parsePoly "-1 1 2;-4 1 1 3 1;-5 1 1 9 1;-4 3 2;-9 3 1 9 1;-2 4 1 9 1;-3 5 1 9 1;-2 6 1 9 1;-3 7 1 9 1;2 8 1 9 1;-6 9 2;2 9 1 10 1"]]

def packet32 (v : Vertex 5) : TS := packet32Table.getD (vertexCode v) []

theorem packet32_zero : ∀ v, pbeq ((packet32 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet32_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet32 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet32_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet32 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet32_output32 : pbeq
    ((seriesOf 3 (fun v ↦ packet32 (Fin.insertNth 1 true v)) family).getD 3 [])
    (generators.getD 32 []) = true := by
  decide +kernel

theorem jet32_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 32 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet32
    packet32_zero packet32_lower packet32_upper 1 true
  rwa [eq_of_pbeq packet32_output32] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
