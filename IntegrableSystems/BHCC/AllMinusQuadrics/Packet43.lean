module

public import IntegrableSystems.BHCC.AllMinusQuadrics.Data

/-! Finite packet 43: initial direction supported at binary sites (10,). -/

@[expose] public section

namespace IntegrableSystems.BHCC.AllMinusQuadrics

open Cube PolynomialJetReplay CubeType.JetCert CubeType.TropicalCross

def packet43Table : List TS :=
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
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 2 1;-2 3 1;-2 10 1", parsePoly "-1 2 2;-4 2 1 3 1;-4 2 1 10 1;-4 3 2;-8 3 1 10 1;-4 10 2"],
   [[], [], [], []],
   [[], [], [], []],
   [[], parsePoly "-1", parsePoly "-1 1 1;-2 3 1;-2 9 1", parsePoly "-1 1 2;-4 1 1 3 1;-4 1 1 9 1;-4 3 2;-8 3 1 9 1;-4 9 2"],
   [[], parsePoly "-2", parsePoly "-1 1 1;-1 2 1;-4 3 1;-1 6 1;-2 7 1;-2 9 1;-4 10 1", parsePoly "-1 1 1 2 1;-3 1 1 3 1;-1 1 1 6 1;-2 1 1 7 1;-1 1 1 9 1;-4 1 1 10 1;-1 2 2;-5 2 1 3 1;-3 2 1 9 1;-4 2 1 10 1;-8 3 2;-3 3 1 6 1;-6 3 1 7 1;-10 3 1 9 1;-16 3 1 10 1;-1 6 2;-4 6 1 7 1;-1 6 1 9 1;-4 6 1 10 1;-4 7 2;-2 7 1 9 1;-8 7 1 10 1;-2 9 2;-8 9 1 10 1;-8 10 2"]]

def packet43 (v : Vertex 5) : TS := packet43Table.getD (vertexCode v) []

theorem packet43_zero : ∀ v, pbeq ((packet43 v).getD 0 []) [] = true := by
  decide +kernel

theorem packet43_lower : ∀ i : Fin 5, vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet43 (Fin.insertNth i false v)) family) = true := by
  decide +kernel

theorem packet43_upper : vanishesThrough 3
    (seriesOf 3 (fun v ↦ packet43 (Fin.insertNth 0 true v)) family) = true := by
  decide +kernel

theorem packet43_output43 : pbeq
    ((seriesOf 3 (fun v ↦ packet43 (Fin.insertNth 2 true v)) family).getD 3 [])
    (generators.getD 43 []) = true := by
  decide +kernel

theorem jet43_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 43 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet43
    packet43_zero packet43_lower packet43_upper 2 true
  rwa [eq_of_pbeq packet43_output43] at h

theorem packet43_output50 : pbeq
    ((seriesOf 3 (fun v ↦ packet43 (Fin.insertNth 4 true v)) family).getD 3 [])
    (generators.getD 50 []) = true := by
  decide +kernel

theorem jet50_eq_zero {K : Type*} [Field K] [Infinite K] (c : ℕ → K)
    (hc : Consistent5 (polyFn (polyOf c family))) :
    FPoly.eval (generators.getD 50 []) c = 0 := by
  have h := sparse_face_jet_eq_zero_const (family_multiaffine c) hc (family_zero c)
    (by rw [family_slope]; exact one_ne_zero) 3 (by decide) packet43
    packet43_zero packet43_lower packet43_upper 4 true
  rwa [eq_of_pbeq packet43_output50] at h

end IntegrableSystems.BHCC.AllMinusQuadrics
