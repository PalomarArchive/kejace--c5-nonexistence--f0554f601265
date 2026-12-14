module

/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2S14Orb023
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2AllW3Base

/-!
# World II, Subcase S2, `DoublePoleVanishPartialW3` (`r ≥ 2`): `{0, 3}` Closures

- `surj_03_faces`, `dual_03_of_middle_face`, `dual_03_of_04_eig`
- `false_of_w3SuppEq_03_a_ne_zero_r_ge_2` (100% unconditional for ALL `r ≥ 2`, ALL `a ≠ 0`, ALL `T_Q`)
- `false_of_w3SuppEq_03_a_eq_zero_all5_r_ge_2` (`a = 0` under `all5` `hpair`)
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube Matrix
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

variable {K : Type*} [Field K]

/-! ### Section 7: `{0, 3}` `r ≥ 2` Closures (100% Unconditional for `a ≠ 0` + `a = 0` under `all5`) -/

private def tauEntryCode03 (i : Fin 5) (r : Fin 15) (col : Fin 26) : Option (Option (Fin 15)) :=
  if hr : r.1 < 11 then
    if col = tauLowCol i ⟨r.1, hr⟩ then some none else none
  else
    (tauW3Src (i.succAbove ⟨r.1 - 11, by omega⟩) col).map some

private def evalCode03 (v : Fin 15 → K) : Option (Option (Fin 15)) → K
  | none => 0
  | some none => 1
  | some (some s) => v s

private theorem tauMat_const_eq_code03 (v : Fin 15 → K) (i : Fin 5) (r : Fin 15) (col : Fin 26) :
    tauMat (fun _ ↦ v) i r col = evalCode03 v (tauEntryCode03 i r col) := by
  unfold tauMat tauEntryCode03
  dsimp only [Matrix.of_apply]
  split_ifs with hr hc
  · rfl
  · rfl
  · cases tauW3Src (i.succAbove ⟨r.1 - 11, by omega⟩) col <;> rfl

private def colSpecAux03 (i : Fin 5) (col : Fin 26) :
    List (Fin 15) → List (Fin 15 × Option (Fin 15))
  | [] => []
  | r :: rs =>
    match tauEntryCode03 i r col with
    | none => colSpecAux03 i col rs
    | some code => (r, code) :: colSpecAux03 i col rs

private def colSpec03 (i : Fin 5) (col : Fin 26) : List (Fin 15 × Option (Fin 15)) :=
  colSpecAux03 i col (List.finRange 15)

private def evalCol03 (U v : Fin 15 → K) : List (Fin 15 × Option (Fin 15)) → K
  | [] => 0
  | (r, none) :: ts => U r + evalCol03 U v ts
  | (r, some s) :: ts => U r * v s + evalCol03 U v ts

private theorem list_sum_col_eq_evalCol03 (U v : Fin 15 → K) (i : Fin 5) (col : Fin 26) :
    ∀ rs : List (Fin 15),
      (rs.map fun r ↦ U r * tauMat (fun _ ↦ v) i r col).sum =
        evalCol03 U v (colSpecAux03 i col rs)
  | [] => rfl
  | r :: rs => by
    simp only [List.map_cons, List.sum_cons, colSpecAux03,
      list_sum_col_eq_evalCol03 U v i col rs]
    rw [tauMat_const_eq_code03]
    cases tauEntryCode03 i r col with
    | none => simp [evalCode03]
    | some code =>
      cases code with
      | none => simp [evalCol03, evalCode03]
      | some s => simp [evalCol03, evalCode03]

private theorem sum_col_eq_evalCol03 (U v : Fin 15 → K) (i : Fin 5) (col : Fin 26)
    (spec : List (Fin 15 × Option (Fin 15))) (hspec : colSpec03 i col = spec) :
    ∑ r : Fin 15, U r * tauMat (fun _ ↦ v) i r col = evalCol03 U v spec := by
  rw [← hspec, colSpec03, ← list_sum_col_eq_evalCol03 U v i col (List.finRange 15)]
  rw [← Fin.sum_univ_def]

private theorem forall_col_zero_of_specs (U v : Fin 15 → K) (i : Fin 5)
    (specs : List (Fin 26 × List (Fin 15 × Option (Fin 15))))
    (hspecs : ∀ col : Fin 26, (col, colSpec03 i col) ∈ specs)
    (hzero : specs.Forall (fun p ↦ evalCol03 U v p.2 = 0)) :
    ∀ col : Fin 26, ∑ r : Fin 15, U r * tauMat (fun _ ↦ v) i r col = 0 := fun col ↦ by
  rw [sum_col_eq_evalCol03 U v i col (colSpec03 i col) rfl]
  exact List.forall_iff_forall_mem.mp hzero (col, colSpec03 i col) (hspecs col)

private theorem forall_col_eq_of_specs (U v : Fin 15 → K) (i j : Fin 5)
    (specs : List (Fin 26 × List (Fin 15 × Option (Fin 15)) × List (Fin 15 × Option (Fin 15))))
    (hspecs : ∀ col : Fin 26,
      specs.any (fun p ↦ p.1 == col && p.2.1 == colSpec03 i col && p.2.2 == colSpec03 j col) = true)
    (heq : specs.Forall (fun p ↦ evalCol03 U v p.2.1 = evalCol03 U v p.2.2)) :
    ∀ col : Fin 26, ∑ r : Fin 15, U r * tauMat (fun _ ↦ v) i r col =
      ∑ r : Fin 15, U r * tauMat (fun _ ↦ v) j r col := fun col ↦ by
  obtain ⟨p, hmem, hp⟩ := List.any_eq_true.mp (hspecs col)
  simp only [Bool.and_eq_true, beq_iff_eq] at hp
  obtain ⟨⟨_, h1⟩, h2⟩ := hp
  rw [sum_col_eq_evalCol03 U v i col p.2.1 h1.symm, sum_col_eq_evalCol03 U v j col p.2.2 h2.symm]
  exact List.forall_iff_forall_mem.mp heq p hmem

private def colSpecs03_1 : List (Fin 26 × List (Fin 15 × Option (Fin 15))) := [
  (0, [(11, some 0), (12, some 0), (13, some 0), (14, some 0)]), (1, [(12, some 1), (13, some 1), (14, some 1)]),
  (2, [(0, none), (11, some 1), (12, some 2), (13, some 2), (14, some 2)]), (3, [(11, some 2), (13, some 3), (14, some 3)]),
  (4, [(11, some 3), (12, some 3), (14, some 4)]), (5, [(11, some 4), (12, some 4), (13, some 4)]),
  (6, [(1, none), (12, some 10), (13, some 10), (14, some 10)]), (7, [(13, some 9), (14, some 9)]),
  (8, [(12, some 9), (14, some 8)]), (9, [(12, some 8), (13, some 8)]),
  (10, [(2, none), (11, some 10), (13, some 7), (14, some 7)]), (11, [(3, none), (11, some 9), (12, some 7), (14, some 6)]),
  (12, [(4, none), (11, some 8), (12, some 6), (13, some 6)]), (13, [(11, some 7), (14, some 5)]),
  (14, [(11, some 6), (13, some 5)]), (15, [(11, some 5), (12, some 5)]),
  (16, [(10, none), (13, some 14), (14, some 14)]), (17, [(9, none), (12, some 14), (14, some 13)]),
  (18, [(8, none), (12, some 13), (13, some 13)]), (19, [(14, some 12)]),
  (20, [(13, some 12)]), (21, [(12, some 12)]),
  (22, [(7, none), (11, some 14), (14, some 11)]), (23, [(6, none), (11, some 13), (13, some 11)]),
  (24, [(5, none), (11, some 12), (12, some 11)]), (25, [(11, some 11)])
]

private def colSpecs03_2 : List (Fin 26 × List (Fin 15 × Option (Fin 15))) := [
  (0, [(11, some 0), (12, some 0), (13, some 0), (14, some 0)]), (1, [(12, some 1), (13, some 1), (14, some 1)]),
  (2, [(11, some 1), (13, some 2), (14, some 2)]), (3, [(0, none), (11, some 2), (12, some 2), (13, some 3), (14, some 3)]),
  (4, [(11, some 3), (12, some 3), (14, some 4)]), (5, [(11, some 4), (12, some 4), (13, some 4)]),
  (6, [(13, some 10), (14, some 10)]), (7, [(1, none), (12, some 10), (13, some 9), (14, some 9)]),
  (8, [(12, some 9), (14, some 8)]), (9, [(12, some 8), (13, some 8)]),
  (10, [(2, none), (11, some 10), (13, some 7), (14, some 7)]), (11, [(11, some 9), (14, some 6)]),
  (12, [(11, some 8), (13, some 6)]), (13, [(3, none), (11, some 7), (12, some 7), (14, some 5)]),
  (14, [(4, none), (11, some 6), (12, some 6), (13, some 5)]), (15, [(11, some 5), (12, some 5)]),
  (16, [(10, none), (13, some 14), (14, some 14)]), (17, [(14, some 13)]),
  (18, [(13, some 13)]), (19, [(9, none), (12, some 14), (14, some 12)]),
  (20, [(8, none), (12, some 13), (13, some 12)]), (21, [(12, some 12)]),
  (22, [(7, none), (11, some 14), (14, some 11)]), (23, [(6, none), (11, some 13), (13, some 11)]),
  (24, [(11, some 12)]), (25, [(5, none), (11, some 11), (12, some 11)])
]

private def colSpecs03_3 : List (Fin 26 × List (Fin 15 × Option (Fin 15))) := [
  (0, [(11, some 0), (12, some 0), (13, some 0), (14, some 0)]), (1, [(12, some 1), (13, some 1), (14, some 1)]),
  (2, [(11, some 1), (13, some 2), (14, some 2)]), (3, [(11, some 2), (12, some 2), (14, some 3)]),
  (4, [(0, none), (11, some 3), (12, some 3), (13, some 3), (14, some 4)]), (5, [(11, some 4), (12, some 4), (13, some 4)]),
  (6, [(13, some 10), (14, some 10)]), (7, [(12, some 10), (14, some 9)]),
  (8, [(1, none), (12, some 9), (13, some 9), (14, some 8)]), (9, [(12, some 8), (13, some 8)]),
  (10, [(11, some 10), (14, some 7)]), (11, [(2, none), (11, some 9), (13, some 7), (14, some 6)]),
  (12, [(11, some 8), (13, some 6)]), (13, [(3, none), (11, some 7), (12, some 7), (14, some 5)]),
  (14, [(11, some 6), (12, some 6)]), (15, [(4, none), (11, some 5), (12, some 5), (13, some 5)]),
  (16, [(14, some 14)]), (17, [(10, none), (13, some 14), (14, some 13)]),
  (18, [(13, some 13)]), (19, [(9, none), (12, some 14), (14, some 12)]),
  (20, [(12, some 13)]), (21, [(8, none), (12, some 12), (13, some 12)]),
  (22, [(7, none), (11, some 14), (14, some 11)]), (23, [(11, some 13)]),
  (24, [(6, none), (11, some 12), (13, some 11)]), (25, [(5, none), (11, some 11), (12, some 11)])
]

private def colSpecs03_04 : List (Fin 26 × List (Fin 15 × Option (Fin 15)) × List (Fin 15 × Option (Fin 15))) := [
  (0, [(11, some 0), (12, some 0), (13, some 0), (14, some 0)], [(11, some 0), (12, some 0), (13, some 0), (14, some 0)]),
  (1, [(0, none), (11, some 1), (12, some 1), (13, some 1), (14, some 1)], [(12, some 1), (13, some 1), (14, some 1)]),
  (2, [(12, some 2), (13, some 2), (14, some 2)], [(11, some 1), (13, some 2), (14, some 2)]),
  (3, [(11, some 2), (13, some 3), (14, some 3)], [(11, some 2), (12, some 2), (14, some 3)]),
  (4, [(11, some 3), (12, some 3), (14, some 4)], [(11, some 3), (12, some 3), (13, some 3)]),
  (5, [(11, some 4), (12, some 4), (13, some 4)], [(0, none), (11, some 4), (12, some 4), (13, some 4), (14, some 4)]),
  (6, [(1, none), (12, some 10), (13, some 10), (14, some 10)], [(13, some 10), (14, some 10)]),
  (7, [(2, none), (11, some 10), (13, some 9), (14, some 9)], [(12, some 10), (14, some 9)]),
  (8, [(3, none), (11, some 9), (12, some 9), (14, some 8)], [(12, some 9), (13, some 9)]),
  (9, [(4, none), (11, some 8), (12, some 8), (13, some 8)], [(1, none), (12, some 8), (13, some 8), (14, some 8)]),
  (10, [(13, some 7), (14, some 7)], [(11, some 10), (14, some 7)]),
  (11, [(12, some 7), (14, some 6)], [(11, some 9), (13, some 7)]),
  (12, [(12, some 6), (13, some 6)], [(2, none), (11, some 8), (13, some 6), (14, some 6)]),
  (13, [(11, some 7), (14, some 5)], [(11, some 7), (12, some 7)]),
  (14, [(11, some 6), (13, some 5)], [(3, none), (11, some 6), (12, some 6), (14, some 5)]),
  (15, [(11, some 5), (12, some 5)], [(4, none), (11, some 5), (12, some 5), (13, some 5)]),
  (16, [(10, none), (13, some 14), (14, some 14)], [(14, some 14)]),
  (17, [(9, none), (12, some 14), (14, some 13)], [(13, some 14)]),
  (18, [(8, none), (12, some 13), (13, some 13)], [(10, none), (13, some 13), (14, some 13)]),
  (19, [(7, none), (11, some 14), (14, some 12)], [(12, some 14)]),
  (20, [(6, none), (11, some 13), (13, some 12)], [(9, none), (12, some 13), (14, some 12)]),
  (21, [(5, none), (11, some 12), (12, some 12)], [(8, none), (12, some 12), (13, some 12)]),
  (22, [(14, some 11)], [(11, some 14)]),
  (23, [(13, some 11)], [(7, none), (11, some 13), (14, some 11)]),
  (24, [(12, some 11)], [(6, none), (11, some 12), (13, some 11)]),
  (25, [(11, some 11)], [(5, none), (11, some 11), (12, some 11)])
]

private lemma colSpecs03_1_ok : ∀ col : Fin 26, (col, colSpec03 1 col) ∈ colSpecs03_1 := by decide
private lemma colSpecs03_2_ok : ∀ col : Fin 26, (col, colSpec03 2 col) ∈ colSpecs03_2 := by decide
private lemma colSpecs03_3_ok : ∀ col : Fin 26, (col, colSpec03 3 col) ∈ colSpecs03_3 := by decide
private lemma colSpecs03_04_ok : ∀ col : Fin 26,
    colSpecs03_04.any (fun p ↦ p.1 == col && p.2.1 == colSpec03 0 col && p.2.2 == colSpec03 4 col) = true := by decide

private lemma surjBlock4_eq_table (v : Fin 15 → K) (i : Fin 5) (cols : Fin 4 → Fin 15)
    (tbl : Fin 4 → Fin 4 → Option (Fin 15))
    (htbl : ∀ q k : Fin 4, tauW3Src (i.succAbove q) (tauW3Col i (cols k)) = tbl q k) :
    surjBlock4 (fun _ ↦ v) i cols = Matrix.of (fun q k ↦ (tbl q k).elim 0 v) := by
  ext q k; simp only [surjBlock4, Matrix.of_apply, htbl q k]

private lemma tauMat_mulVec_single_w3 (v : Fin 15 → K) (m : Fin 5) (c : Fin 26) (q : Fin 4) :
    (tauMat (fun _ ↦ v) m *ᵥ Pi.single c 1) ⟨q.1 + 11, by omega⟩ =
      (tauW3Src (m.succAbove q) c).elim 0 v := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single c]
  · simp [tauMat, show ¬ (q.1 + 11 < 11) by omega]
  · intro c' _ hc'; simp [Pi.single_eq_of_ne hc']
  · intro h; exact absurd (Finset.mem_univ c) h

/-- Exact `surjBlock4` surjectivity on `{0, 3}` (`g 1 = g 2 = 0, g 0 ≠ 0, g 3 ≠ 0`):
- Faces `0` and `4` are ALWAYS surjective (`det = g 0 ^ 4, g 3 ^ 4`);
- Face `1` is surjective whenever `a 0 ≠ 0` (`det = -a 0 ^ 3 * g 0`) OR
  `a 0 = 0 ∧ a 3 ≠ 0 ∧ a 4 ≠ 0 ∧ a 3 + a 4 ≠ 0` (`det = a 3 * a 4 * g 0 * (a 3 + a 4)`);
- Face `3` is surjective whenever `a 5 ≠ 0` (`det = a 5 ^ 3 * g 3`) OR
  `a 5 = 0 ∧ a 1 ≠ 0 ∧ a 3 ≠ 0 ∧ a 1 + a 3 ≠ 0` (`det = -a 1 * a 3 * g 3 * (a 1 + a 3)`). -/
theorem surj_03_faces {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 ≠ 0) (hg1 : g 1 = 0) (hg2 : g 2 = 0) (hg3 : g 3 ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q b η i (lagW3 q) =
        ∑ k : Fin 6, a k * η (Fin.insertNth (i.succAbove q) false (w2V k)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    (∀ i ∈ ({0, 4} : Finset (Fin 5)), ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q b η i v = w v) ∧
    ((a 0 ≠ 0 ∨ (a 0 = 0 ∧ a 3 ≠ 0 ∧ a 4 ≠ 0 ∧ a 3 + a 4 ≠ 0)) →
      ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 1 v = w v) ∧
    ((a 5 ≠ 0 ∨ (a 5 = 0 ∧ a 1 ≠ 0 ∧ a 3 ≠ 0 ∧ a 1 + a 3 ≠ 0)) →
      ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 3 v = w v) := by
  have hG : ∀ η m, restrictV4 (tauUp Q b η m) = tauMat (fun _ ↦ cagVec 0 a g) m *ᵥ restrictV5 η :=
    tauUp_eq_tauMat_of_hW123 (R := Q) (b := b) (c := 0) (a := a) (g := g)
      (fun η i q ↦ by simpa [cagVec] using hW23 η i q)
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    refine surj_of_surjBlock4_det_ne_zero hG ![11, 12, 13, 14] ?_
    have hi' : i = 0 ∨ i = 4 := by simpa using hi
    rcases hi' with rfl | rfl
    · have hdet : (surjBlock4 (fun _ ↦ cagVec 0 a g) 0 ![11, 12, 13, 14]).det = g 0 ^ 4 := by
        rw [surjBlock4_eq_table _ 0 ![11, 12, 13, 14]
          ![![some 11, none, none, none], ![none, some 11, none, none],
            ![none, none, some 11, none], ![none, none, none, some 11]] (by decide),
          det_fin_four_ce]
        simp [cagVec, hg1, hg2]; ring
      rw [hdet]; exact pow_ne_zero 4 hg0
    · have hdet : (surjBlock4 (fun _ ↦ cagVec 0 a g) 4 ![11, 12, 13, 14]).det = g 3 ^ 4 := by
        rw [surjBlock4_eq_table _ 4 ![11, 12, 13, 14]
          ![![some 14, none, none, none], ![none, some 14, none, none],
            ![none, none, some 14, none], ![none, none, none, some 14]] (by decide),
          det_fin_four_ce]
        simp [cagVec, hg1, hg2]; ring
      rw [hdet]; exact pow_ne_zero 4 hg3
  · rintro (ha0 | ⟨ha0, ha3, ha4, ha34⟩)
    · refine surj_of_surjBlock4_det_ne_zero hG ![5, 6, 7, 11] ?_
      have hdet : (surjBlock4 (fun _ ↦ cagVec 0 a g) 1 ![5, 6, 7, 11]).det = -(a 0 ^ 3 * g 0) := by
        rw [surjBlock4_eq_table _ 1 ![5, 6, 7, 11]
          ![![some 5, some 6, some 7, some 11], ![some 5, none, none, none],
            ![none, some 5, none, none], ![none, none, some 5, none]] (by decide),
          det_fin_four_ce]
        simp [cagVec, hg1, hg2]; ring
      rw [hdet]; exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 3 ha0) hg0)
    · refine surj_of_surjBlock4_det_ne_zero hG ![8, 9, 10, 11] ?_
      have hdet : (surjBlock4 (fun _ ↦ cagVec 0 a g) 1 ![8, 9, 10, 11]).det = a 3 * a 4 * g 0 * (a 3 + a 4) := by
        rw [surjBlock4_eq_table _ 1 ![8, 9, 10, 11]
          ![![none, none, none, some 11], ![some 8, some 9, none, none],
            ![some 8, none, some 9, none], ![none, some 8, some 9, none]] (by decide),
          det_fin_four_ce]
        simp [cagVec, hg1, hg2, ha0]; ring
      rw [hdet]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha3 ha4) hg0) ha34
  · rintro (ha5 | ⟨ha5, ha1, ha3, ha13⟩)
    · refine surj_of_surjBlock4_det_ne_zero hG ![7, 9, 10, 14] ?_
      have hdet : (surjBlock4 (fun _ ↦ cagVec 0 a g) 3 ![7, 9, 10, 14]).det = a 5 ^ 3 * g 3 := by
        rw [surjBlock4_eq_table _ 3 ![7, 9, 10, 14]
          ![![some 10, none, none, none], ![none, some 10, none, none],
            ![none, none, some 10, none], ![some 7, some 9, some 10, some 14]] (by decide),
          det_fin_four_ce]
        simp [cagVec, hg1, hg2]; ring
      rw [hdet]; exact mul_ne_zero (pow_ne_zero 3 ha5) hg3
    · refine surj_of_surjBlock4_det_ne_zero hG ![5, 6, 8, 14] ?_
      have hdet : (surjBlock4 (fun _ ↦ cagVec 0 a g) 3 ![5, 6, 8, 14]).det = -(a 1 * a 3 * g 3 * (a 1 + a 3)) := by
        rw [surjBlock4_eq_table _ 3 ![5, 6, 8, 14]
          ![![some 6, some 8, none, none], ![some 6, none, some 8, none],
            ![none, some 6, some 8, none], ![none, none, none, some 14]] (by decide),
          det_fin_four_ce]
        simp [cagVec, hg1, hg2, ha5]; ring
      rw [hdet]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (mul_ne_zero ha1 ha3) hg3) ha13)

/-- **Master `{0, 3}` Middle-Face Dual Kill (`dual_03_of_middle_face`):**
On `{0, 3}` (`g 1 = g 2 = 0, g 0 ≠ 0, g 3 ≠ 0`), whenever `S_out ⊇ {0, 4}` and `S_in` contains
ANY middle face `m ∈ {1, 2, 3}`:
- `m = 1` and `(a 0 ≠ 0 ∨ a 3 ≠ 0 ∨ a 4 ≠ 0)` forces `(kerImgClosureAsym S_out S_in Q b)^⊥ = {0}`;
- `m = 3` and `(a 5 ≠ 0 ∨ a 3 ≠ 0 ∨ a 1 ≠ 0)` forces `(kerImgClosureAsym S_out S_in Q b)^⊥ = {0}`;
- `m = 2` and `(a 3 ≠ 0 ∨ a 1 ≠ 0 ∨ a 4 ≠ 0)` forces `(kerImgClosureAsym S_out S_in Q b)^⊥ = {0}`. -/
theorem dual_03_of_middle_face {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 ≠ 0) (hg1 : g 1 = 0) (hg2 : g 2 = 0) (hg3 : g 3 ≠ 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q b η i (lagW3 q) =
        ∑ k : Fin 6, a k * η (Fin.insertNth (i.succAbove q) false (w2V k)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    {S_out S_in : Finset (Fin 5)}
    (h0_out : (0 : Fin 5) ∈ S_out) (h4_out : (4 : Fin 5) ∈ S_out) :
    let V : Set (Fin 15 → K) := {c | ∀ u ∈ kerImgClosureAsym S_out S_in Q b, ∑ r : Fin 15, c r * u (v4Low r) = 0}
    ((1 : Fin 5) ∈ S_in → (a 0 ≠ 0 ∨ a 3 ≠ 0 ∨ a 4 ≠ 0) → ∀ c ∈ V, c = 0) ∧
    ((3 : Fin 5) ∈ S_in → (a 5 ≠ 0 ∨ a 3 ≠ 0 ∨ a 1 ≠ 0) → ∀ c ∈ V, c = 0) ∧
    ((2 : Fin 5) ∈ S_in → (a 3 ≠ 0 ∨ a 1 ≠ 0 ∨ a 4 ≠ 0) → ∀ c ∈ V, c = 0) := by
  set G : Fin 5 → Fin 15 → K := fun _ ↦ cagVec 0 a g
  have hG : ∀ η m, restrictV4 (tauUp Q b η m) = tauMat G m *ᵥ restrictV5 η :=
    tauUp_eq_tauMat_of_hW123 (R := Q) (b := b) (c := 0) (a := a) (g := g)
      (fun η i q ↦ by simpa [cagVec] using hW23 η i q)
  set V : Set (Fin 15 → K) := {c | ∀ u ∈ kerImgClosureAsym S_out S_in Q b, ∑ r : Fin 15, c r * u (v4Low r) = 0}
  have hpush {c : Fin 15 → K} (hc : c ∈ V) {i j : Fin 5} (hi : i ∈ S_out) (hj : j ∈ S_in) :=
    exists_dual_push_of_mem_perp hG hc hi hj
  have hcol {c₁ c₂ : Fin 15 → K} {i j : Fin 5}
      (h : ∀ col : Fin 26, ∑ r : Fin 15, c₁ r * tauMat G i r col = ∑ r : Fin 15, c₂ r * tauMat G j r col)
      (col : Fin 26) (s₁ s₂ : List (Fin 15 × Option (Fin 15)))
      (h₁ : colSpec03 i col = s₁) (h₂ : colSpec03 j col = s₂) :
      evalCol03 c₁ (cagVec 0 a g) s₁ = evalCol03 c₂ (cagVec 0 a g) s₂ := by
    rw [← sum_col_eq_evalCol03 c₁ _ i col s₁ h₁, ← sum_col_eq_evalCol03 c₂ _ j col s₂ h₂]; exact h col
  refine ⟨?_, ?_, ?_⟩
  · -- **Part 1 (`1 ∈ S_in`, `a 0 ≠ 0 ∨ a 3 ≠ 0 ∨ a 4 ≠ 0`):**
    intro h1_in ha_ne
    have hstep1 {c : Fin 15 → K} (hc : c ∈ V) :
        c 0 = 0 ∧ c 5 = 0 ∧ c 6 = 0 ∧ c 8 = 0 ∧ c 9 = 0 ∧ c 12 = 0 ∧ c 7 = -(c 11 * g 3) := by
      obtain ⟨d, _, hd⟩ := hpush hc h0_out h1_in
      obtain ⟨e, _, he⟩ := hpush hc h4_out h1_in
      have d1 := hcol hd 1 [(12, some 1), (13, some 1), (14, some 1)] [(0, none), (11, some 1), (12, some 1), (13, some 1), (14, some 1)] (by decide) (by decide)
      have d19 := hcol hd 19 [(14, some 12)] [(7, none), (11, some 14), (14, some 12)] (by decide) (by decide)
      have d20 := hcol hd 20 [(13, some 12)] [(6, none), (11, some 13), (13, some 12)] (by decide) (by decide)
      have d21 := hcol hd 21 [(12, some 12)] [(5, none), (11, some 12), (12, some 12)] (by decide) (by decide)
      have e19 := hcol he 19 [(14, some 12)] [(12, some 14)] (by decide) (by decide)
      have e20 := hcol he 20 [(13, some 12)] [(9, none), (12, some 13), (14, some 12)] (by decide) (by decide)
      have e21 := hcol he 21 [(12, some 12)] [(8, none), (12, some 12), (13, some 12)] (by decide) (by decide)
      simp only [evalCol03, cagVec, Pi.zero_apply, hg1, hg2] at d1 d19 d20 d21 e19 e20 e21
      exact ⟨by linear_combination -d1, by linear_combination -d21, by linear_combination -d20,
        by linear_combination -e21, by linear_combination -e20,
        mul_right_cancel₀ hg3 (by linear_combination -e19), by linear_combination -d19⟩
    have hstep2 {c : Fin 15 → K} (hc : c ∈ V) :
        c 10 = 0 ∧ c 13 = 0 ∧ c 14 * g 0 = c 11 * g 3 := by
      obtain ⟨_, _, _, _, _, _, hc7⟩ := hstep1 hc
      obtain ⟨e, heV, he⟩ := hpush hc h4_out h1_in
      obtain ⟨_, _, he6, he8, he9, he12, _⟩ := hstep1 heV
      have e17 := hcol he 17 [(9, none), (12, some 14), (14, some 13)] [(13, some 14)] (by decide) (by decide)
      have e18 := hcol he 18 [(8, none), (12, some 13), (13, some 13)] [(10, none), (13, some 13), (14, some 13)] (by decide) (by decide)
      have e23 := hcol he 23 [(6, none), (11, some 13), (13, some 11)] [(7, none), (11, some 13), (14, some 11)] (by decide) (by decide)
      simp only [evalCol03, cagVec, hg1, hg2, he6, he8, he9, he12, hc7] at e17 e18 e23
      have hc13 : c 13 = 0 := mul_right_cancel₀ hg3 (by linear_combination -e17)
      have he13 : e 13 = 0 := by
        obtain ⟨e', he'V, he'⟩ := hpush heV h4_out h1_in
        obtain ⟨_, _, _, _, he'9, he'12, _⟩ := hstep1 he'V
        have ee17 := hcol he' 17 [(9, none), (12, some 14), (14, some 13)] [(13, some 14)] (by decide) (by decide)
        simp only [evalCol03, cagVec, hg1, hg2, he'9, he'12] at ee17
        exact mul_right_cancel₀ hg3 (by linear_combination -ee17)
      rw [he13] at e23
      exact ⟨by linear_combination -e18, hc13, by linear_combination -e23⟩
    intro c hc
    obtain ⟨hc0, hc5, hc6, hc8, hc9, hc12, hc7⟩ := hstep1 hc
    obtain ⟨hc10, hc13, hc14⟩ := hstep2 hc
    obtain ⟨d, hdV, hd⟩ := hpush hc h0_out h1_in
    obtain ⟨e, heV, he⟩ := hpush hc h4_out h1_in
    obtain ⟨hd0, hd5, hd6, hd8, hd9, hd12, hd7⟩ := hstep1 hdV
    obtain ⟨hd10, hd13, hd14⟩ := hstep2 hdV
    obtain ⟨he0, he5, he6, he8, he9, he12, he7⟩ := hstep1 heV
    obtain ⟨he10, he13, he14⟩ := hstep2 heV
    have hd25 := hcol hd 25 [(11, some 11)] [(11, some 11)] (by decide) (by decide)
    have hd8' := hcol hd 8 [(12, some 9), (14, some 8)] [(3, none), (11, some 9), (12, some 9), (14, some 8)] (by decide) (by decide)
    have hd7' := hcol hd 7 [(13, some 9), (14, some 9)] [(2, none), (11, some 10), (13, some 9), (14, some 9)] (by decide) (by decide)
    have he25 := hcol he 25 [(11, some 11)] [(5, none), (11, some 11), (12, some 11)] (by decide) (by decide)
    have he13' := hcol he 13 [(11, some 7), (14, some 5)] [(11, some 7), (12, some 7)] (by decide) (by decide)
    have he8' := hcol he 8 [(12, some 9), (14, some 8)] [(12, some 9), (13, some 9)] (by decide) (by decide)
    have he15' := hcol he 15 [(11, some 5), (12, some 5)] [(4, none), (11, some 5), (12, some 5), (13, some 5)] (by decide) (by decide)
    have he14' := hcol he 14 [(11, some 6), (13, some 5)] [(3, none), (11, some 6), (12, some 6), (14, some 5)] (by decide) (by decide)
    have he9' := hcol he 9 [(12, some 8), (13, some 8)] [(1, none), (12, some 8), (13, some 8), (14, some 8)] (by decide) (by decide)
    simp only [evalCol03, cagVec, hg1, hg2,
      hc0, hc5, hc6, hc7, hc8, hc9, hc10, hc12, hc13,
      hd0, hd5, hd6, hd7, hd8, hd9, hd10, hd12, hd13,
      he0, he5, he6, he7, he8, he9, he10, he12, he13] at hd25 hd8' hd7' he25 he13' he8' he15' he14' he9'
    have hd11 : d 11 = c 11 := mul_right_cancel₀ hg0 (by linear_combination hd25)
    have he11 : e 11 = c 11 := mul_right_cancel₀ hg0 (by linear_combination he25)
    have hd14_eq : d 14 = c 14 := mul_right_cancel₀ hg0 (by rw [hd14, hc14, hd11])
    have he14_eq : e 14 = c 14 := mul_right_cancel₀ hg0 (by rw [he14, hc14, he11])
    have hc4 : c 4 = 0 := by rw [he11] at he15'; linear_combination -he15'
    have hc11 : c 11 = 0 := by
      rcases ha_ne with ha0 | ha3 | ha4
      · have h0 : a 0 * c 11 * g 3 = 0 := by
          rw [he11, he14_eq] at he13'
          have := congrArg (g 0 * ·) he13'
          linear_combination this - a 0 * hc14
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hg3)).resolve_left ha0
      · have h0 : a 3 * c 11 * g 3 = 0 := by
          rw [he14_eq] at he8'
          have := congrArg (g 0 * ·) he8'
          linear_combination this - a 3 * hc14
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hg3)).resolve_left ha3
      · have hc3_1 : c 3 = -(a 4 * c 11) := by
          rw [hd14_eq] at hd8'; linear_combination -hd8'
        have hc3_2 : c 3 * g 0 = -(a 0 * c 11 * g 3) := by
          rw [he11] at he14'
          have := congrArg (g 0 * ·) he14'
          linear_combination -this - a 0 * hc14
        have ha0_c11 : a 0 * c 11 * g 3 = 0 := by
          rw [he11, he14_eq] at he13'
          have := congrArg (g 0 * ·) he13'
          linear_combination this - a 0 * hc14
        have h40 : a 4 * c 11 * g 0 = 0 := by
          linear_combination g 0 * hc3_1 - hc3_2 + ha0_c11
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h40).resolve_right hg0)).resolve_left ha4
    have hc14_0 : c 14 = 0 := mul_right_cancel₀ hg0 (by rw [hc11, zero_mul] at hc14; rw [zero_mul]; exact hc14)
    have hc7_0 : c 7 = 0 := by rw [hc7, hc11, zero_mul, neg_zero]
    have hc1 : c 1 = 0 := by rw [hc14_0] at he9'; linear_combination -he9'
    have hc3 : c 3 = 0 := by rw [hd14_eq, hc11] at hd8'; linear_combination -hd8'
    have hc2 : c 2 = 0 := by rw [hd14_eq, hc11] at hd7'; linear_combination -hd7'
    ext r; fin_cases r <;> assumption
  · -- **Part 2 (`3 ∈ S_in`, `a 5 ≠ 0 ∨ a 3 ≠ 0 ∨ a 1 ≠ 0`):**
    intro h3_in ha_ne
    have hstep1 {c : Fin 15 → K} (hc : c ∈ V) :
        c 0 = 0 ∧ c 6 = 0 ∧ c 8 = 0 ∧ c 9 = 0 ∧ c 10 = 0 ∧ c 13 = 0 ∧ c 7 = -(c 14 * g 0) := by
      obtain ⟨d, _, hd⟩ := hpush hc h0_out h3_in
      obtain ⟨e, _, he⟩ := hpush hc h4_out h3_in
      have d1 := hcol hd 1 [(12, some 1), (13, some 1), (14, some 1)] [(0, none), (11, some 1), (12, some 1), (13, some 1), (14, some 1)] (by decide) (by decide)
      have d18 := hcol hd 18 [(13, some 13)] [(8, none), (12, some 13), (13, some 13)] (by decide) (by decide)
      have d20 := hcol hd 20 [(12, some 13)] [(6, none), (11, some 13), (13, some 12)] (by decide) (by decide)
      have d23 := hcol hd 23 [(11, some 13)] [(13, some 11)] (by decide) (by decide)
      have e18 := hcol he 18 [(13, some 13)] [(10, none), (13, some 13), (14, some 13)] (by decide) (by decide)
      have e20 := hcol he 20 [(12, some 13)] [(9, none), (12, some 13), (14, some 12)] (by decide) (by decide)
      have e23 := hcol he 23 [(11, some 13)] [(7, none), (11, some 13), (14, some 11)] (by decide) (by decide)
      simp only [evalCol03, cagVec, Pi.zero_apply, hg1, hg2] at d1 d18 d20 d23 e18 e20 e23
      exact ⟨by linear_combination -d1, by linear_combination -d20, by linear_combination -d18,
        by linear_combination -e20, by linear_combination -e18,
        mul_right_cancel₀ hg0 (by linear_combination -d23), by linear_combination -e23⟩
    have hstep2 {c : Fin 15 → K} (hc : c ∈ V) :
        c 5 = 0 ∧ c 12 = 0 ∧ c 14 * g 0 = c 11 * g 3 := by
      obtain ⟨_, _, _, _, _, _, hc7⟩ := hstep1 hc
      obtain ⟨d, hdV, hd⟩ := hpush hc h0_out h3_in
      obtain ⟨_, hd6, hd8, hd9, hd10, hd13, _⟩ := hstep1 hdV
      have d19 := hcol hd 19 [(9, none), (12, some 14), (14, some 12)] [(7, none), (11, some 14), (14, some 12)] (by decide) (by decide)
      have d21 := hcol hd 21 [(8, none), (12, some 12), (13, some 12)] [(5, none), (11, some 12), (12, some 12)] (by decide) (by decide)
      have d24 := hcol hd 24 [(6, none), (11, some 12), (13, some 11)] [(12, some 11)] (by decide) (by decide)
      simp only [evalCol03, cagVec, hg1, hg2, hd6, hd8, hd9, hd10, hd13, hc7] at d19 d21 d24
      have hc12 : c 12 = 0 := mul_right_cancel₀ hg0 (by linear_combination -d24)
      have hd12 : d 12 = 0 := by
        obtain ⟨d', hd'V, hd'⟩ := hpush hdV h0_out h3_in
        obtain ⟨_, hd'6, _, _, _, hd'13, _⟩ := hstep1 hd'V
        have dd24 := hcol hd' 24 [(6, none), (11, some 12), (13, some 11)] [(12, some 11)] (by decide) (by decide)
        simp only [evalCol03, cagVec, hg1, hg2, hd'6, hd'13] at dd24
        exact mul_right_cancel₀ hg0 (by linear_combination -dd24)
      rw [hd12] at d19
      exact ⟨by linear_combination -d21, hc12, by linear_combination d19⟩
    intro c hc
    obtain ⟨hc0, hc6, hc8, hc9, hc10, hc13, hc7⟩ := hstep1 hc
    obtain ⟨hc5, hc12, hc14⟩ := hstep2 hc
    obtain ⟨d, hdV, hd⟩ := hpush hc h0_out h3_in
    obtain ⟨e, heV, he⟩ := hpush hc h4_out h3_in
    obtain ⟨hd0, hd6, hd8, hd9, hd10, hd13, hd7⟩ := hstep1 hdV
    obtain ⟨hd5, hd12, hd14⟩ := hstep2 hdV
    obtain ⟨he0, he6, he8, he9, he10, he13, he7⟩ := hstep1 heV
    obtain ⟨he5, he12, he14⟩ := hstep2 heV
    have hd25 := hcol hd 25 [(5, none), (11, some 11), (12, some 11)] [(11, some 11)] (by decide) (by decide)
    have hd10' := hcol hd 10 [(11, some 10), (14, some 7)] [(13, some 7), (14, some 7)] (by decide) (by decide)
    have hd12' := hcol hd 12 [(11, some 8), (13, some 6)] [(12, some 6), (13, some 6)] (by decide) (by decide)
    have hd6' := hcol hd 6 [(13, some 10), (14, some 10)] [(1, none), (12, some 10), (13, some 10), (14, some 10)] (by decide) (by decide)
    have hd7' := hcol hd 7 [(12, some 10), (14, some 9)] [(2, none), (11, some 10), (13, some 9), (14, some 9)] (by decide) (by decide)
    have hd9' := hcol hd 9 [(12, some 8), (13, some 8)] [(4, none), (11, some 8), (12, some 8), (13, some 8)] (by decide) (by decide)
    have he25 := hcol he 25 [(5, none), (11, some 11), (12, some 11)] [(5, none), (11, some 11), (12, some 11)] (by decide) (by decide)
    have he12' := hcol he 12 [(11, some 8), (13, some 6)] [(2, none), (11, some 8), (13, some 6), (14, some 6)] (by decide) (by decide)
    have he14' := hcol he 14 [(11, some 6), (12, some 6)] [(3, none), (11, some 6), (12, some 6), (14, some 5)] (by decide) (by decide)
    simp only [evalCol03, cagVec, hg1, hg2,
      hc0, hc5, hc6, hc7, hc8, hc9, hc10, hc12, hc13,
      hd0, hd5, hd6, hd7, hd8, hd9, hd10, hd12, hd13,
      he0, he5, he6, he7, he8, he9, he10, he12, he13] at hd25 hd10' hd12' hd6' hd7' hd9' he25 he12' he14'
    have hd11 : d 11 = c 11 := mul_right_cancel₀ hg0 (by linear_combination hd25)
    have he11 : e 11 = c 11 := mul_right_cancel₀ hg0 (by linear_combination he25)
    have hd14_eq : d 14 = c 14 := mul_right_cancel₀ hg0 (by rw [hd14, hc14, hd11])
    have hc11 : c 11 = 0 := by
      rcases ha_ne with ha5 | ha3 | ha1
      · have h0 : a 5 * c 11 = 0 := by rw [hd14_eq, hd11] at hd10'; linear_combination hd10'
        exact (mul_eq_zero.mp h0).resolve_left ha5
      · have h0 : a 3 * c 11 = 0 := by rw [hd11] at hd12'; linear_combination hd12'
        exact (mul_eq_zero.mp h0).resolve_left ha3
      · have ha5_c11 : a 5 * c 11 = 0 := by rw [hd14_eq, hd11] at hd10'; linear_combination hd10'
        have hc2_1 : c 2 = 0 := by rw [hd14_eq] at hd7'; linear_combination -hd7' - ha5_c11
        have h10 : a 1 * c 11 * g 3 = 0 := by
          rw [he11, hc2_1] at he12'
          have := congrArg (g 0 * ·) he12'
          linear_combination -this - a 1 * hc14
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h10).resolve_right hg3)).resolve_left ha1
    have hc14_0 : c 14 = 0 := mul_right_cancel₀ hg0 (by rw [hc11, zero_mul] at hc14; rw [zero_mul]; exact hc14)
    have hc7_0 : c 7 = 0 := by rw [hc7, hc14_0, zero_mul, neg_zero]
    have hc1 : c 1 = 0 := by rw [hd14_eq] at hd6'; linear_combination -hd6'
    have hc2 : c 2 = 0 := by rw [hd14_eq, hc11] at hd7'; linear_combination -hd7'
    have hc3 : c 3 = 0 := by rw [he11, hc14_0] at he14'; linear_combination -he14'
    have hc4 : c 4 = 0 := by rw [hc11] at hd9'; linear_combination -hd9'
    ext r; fin_cases r <;> assumption
  · -- **Part 3 (`2 ∈ S_in`, `a 3 ≠ 0 ∨ a 1 ≠ 0 ∨ a 4 ≠ 0`):**
    intro h2_in ha_ne
    have hstep1 {c : Fin 15 → K} (hc : c ∈ V) :
        c 0 = 0 ∧ c 5 = 0 ∧ c 6 = 0 ∧ c 8 = 0 ∧ c 9 = 0 ∧ c 10 = 0 ∧ c 12 = 0 ∧ c 13 = 0 := by
      obtain ⟨d, _, hd⟩ := hpush hc h0_out h2_in
      obtain ⟨e, _, he⟩ := hpush hc h4_out h2_in
      have d1 := hcol hd 1 [(12, some 1), (13, some 1), (14, some 1)] [(0, none), (11, some 1), (12, some 1), (13, some 1), (14, some 1)] (by decide) (by decide)
      have d17 := hcol hd 17 [(14, some 13)] [(9, none), (12, some 14), (14, some 13)] (by decide) (by decide)
      have d18 := hcol hd 18 [(13, some 13)] [(8, none), (12, some 13), (13, some 13)] (by decide) (by decide)
      have d21 := hcol hd 21 [(12, some 12)] [(5, none), (11, some 12), (12, some 12)] (by decide) (by decide)
      have d24 := hcol hd 24 [(11, some 12)] [(12, some 11)] (by decide) (by decide)
      have e17 := hcol he 17 [(14, some 13)] [(13, some 14)] (by decide) (by decide)
      have e18 := hcol he 18 [(13, some 13)] [(10, none), (13, some 13), (14, some 13)] (by decide) (by decide)
      have e24 := hcol he 24 [(11, some 12)] [(6, none), (11, some 12), (13, some 11)] (by decide) (by decide)
      simp only [evalCol03, cagVec, Pi.zero_apply, hg1, hg2] at d1 d17 d18 d21 d24 e17 e18 e24
      have hc12 : c 12 = 0 := mul_right_cancel₀ hg0 (by linear_combination -d24)
      have hc13 : c 13 = 0 := mul_right_cancel₀ hg3 (by linear_combination -e17)
      rw [hc12] at d17; rw [hc13] at e24
      exact ⟨by linear_combination -d1, by linear_combination -d21, by linear_combination -e24,
        by linear_combination -d18, by linear_combination -d17, by linear_combination -e18, hc12, hc13⟩
    have hstep2 {c : Fin 15 → K} (hc : c ∈ V) :
        c 7 = -(c 11 * g 3) ∧ c 14 * g 0 = c 11 * g 3 := by
      obtain ⟨d, hdV, hd⟩ := hpush hc h0_out h2_in
      obtain ⟨e, heV, he⟩ := hpush hc h4_out h2_in
      obtain ⟨_, _, _, _, hd9, _, hd12, _⟩ := hstep1 hdV
      obtain ⟨_, _, he6, _, _, _, _, he13⟩ := hstep1 heV
      have d19 := hcol hd 19 [(9, none), (12, some 14), (14, some 12)] [(7, none), (11, some 14), (14, some 12)] (by decide) (by decide)
      have e23 := hcol he 23 [(6, none), (11, some 13), (13, some 11)] [(7, none), (11, some 13), (14, some 11)] (by decide) (by decide)
      simp only [evalCol03, cagVec, Pi.zero_apply, hg1, hg2, hd9, hd12, he6, he13] at d19 e23
      have hc7 : c 7 = -(c 11 * g 3) := by linear_combination -d19
      rw [hc7] at e23
      exact ⟨hc7, by linear_combination -e23⟩
    intro c hc
    obtain ⟨hc0, hc5, hc6, hc8, hc9, hc10, hc12, hc13⟩ := hstep1 hc
    obtain ⟨hc7, hc14⟩ := hstep2 hc
    obtain ⟨d, hdV, hd⟩ := hpush hc h0_out h2_in
    obtain ⟨e, heV, he⟩ := hpush hc h4_out h2_in
    obtain ⟨hd0, hd5, hd6, hd8, hd9, hd10, hd12, hd13⟩ := hstep1 hdV
    obtain ⟨hd7, hd14⟩ := hstep2 hdV
    obtain ⟨he0, he5, he6, he8, he9, he10, he12, he13⟩ := hstep1 heV
    obtain ⟨he7, he14⟩ := hstep2 heV
    have hd25 := hcol hd 25 [(5, none), (11, some 11), (12, some 11)] [(11, some 11)] (by decide) (by decide)
    have hd12' := hcol hd 12 [(11, some 8), (13, some 6)] [(12, some 6), (13, some 6)] (by decide) (by decide)
    have hd11' := hcol hd 11 [(11, some 9), (14, some 6)] [(12, some 7), (14, some 6)] (by decide) (by decide)
    have hd6' := hcol hd 6 [(13, some 10), (14, some 10)] [(1, none), (12, some 10), (13, some 10), (14, some 10)] (by decide) (by decide)
    have hd8' := hcol hd 8 [(12, some 9), (14, some 8)] [(3, none), (11, some 9), (12, some 9), (14, some 8)] (by decide) (by decide)
    have hd9' := hcol hd 9 [(12, some 8), (13, some 8)] [(4, none), (11, some 8), (12, some 8), (13, some 8)] (by decide) (by decide)
    have he25 := hcol he 25 [(5, none), (11, some 11), (12, some 11)] [(5, none), (11, some 11), (12, some 11)] (by decide) (by decide)
    have he11' := hcol he 11 [(11, some 9), (14, some 6)] [(11, some 9), (13, some 7)] (by decide) (by decide)
    have he12' := hcol he 12 [(11, some 8), (13, some 6)] [(2, none), (11, some 8), (13, some 6), (14, some 6)] (by decide) (by decide)
    simp only [evalCol03, cagVec, hg1, hg2,
      hc0, hc5, hc6, hc7, hc8, hc9, hc10, hc12, hc13,
      hd0, hd5, hd6, hd7, hd8, hd9, hd10, hd12, hd13,
      he0, he5, he6, he7, he8, he9, he10, he12, he13] at hd25 hd12' hd11' hd6' hd8' hd9' he25 he11' he12'
    have hd11 : d 11 = c 11 := mul_right_cancel₀ hg0 (by linear_combination hd25)
    have he11 : e 11 = c 11 := mul_right_cancel₀ hg0 (by linear_combination he25)
    have hd14_eq : d 14 = c 14 := mul_right_cancel₀ hg0 (by rw [hd14, hc14, hd11])
    have he14_eq : e 14 = c 14 := mul_right_cancel₀ hg0 (by rw [he14, hc14, he11])
    have hc11 : c 11 = 0 := by
      rcases ha_ne with ha3 | ha1 | ha4
      · have h0 : a 3 * c 11 = 0 := by rw [hd11] at hd12'; linear_combination hd12'
        exact (mul_eq_zero.mp h0).resolve_left ha3
      · have h0 : a 1 * c 11 * g 3 = 0 := by
          rw [he11, he14_eq] at he11'
          have := congrArg (g 0 * ·) he11'
          linear_combination this - a 1 * hc14
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hg3)).resolve_left ha1
      · have h0 : a 4 * c 11 = 0 := by rw [hd14_eq, hd11] at hd11'; linear_combination hd11'
        exact (mul_eq_zero.mp h0).resolve_left ha4
    have hc14_0 : c 14 = 0 := mul_right_cancel₀ hg0 (by rw [hc11, zero_mul] at hc14; rw [zero_mul]; exact hc14)
    have hc7_0 : c 7 = 0 := by rw [hc7, hc11, zero_mul, neg_zero]
    have hc1 : c 1 = 0 := by rw [hd14_eq] at hd6'; linear_combination -hd6'
    have hc2 : c 2 = 0 := by rw [he11, hc14_0] at he12'; linear_combination -he12'
    have hc3 : c 3 = 0 := by rw [hd14_eq, hc11] at hd8'; linear_combination -hd8'
    have hc4 : c 4 = 0 := by rw [hc11] at hd9'; linear_combination -hd9'
    ext r; fin_cases r <;> assumption

set_option maxHeartbeats 800000 in
/-- **`{0, 3}` `{0, 4}`-Eigenvector Dual Classification (`dual_03_of_04_eig`):**
Over `[IsAlgClosed K]`, on `{0, 3}` with `g 0 ≠ 0, g 1 = 0, g 2 = 0, g 3 ≠ 0, g 0 + g 3 ≠ 0`,
`a 0 = 0, a 5 = 0`, and `a 2 ≠ 0 ∨ (a 1 ≠ a 4 ∧ a 1 + a 4 ≠ 0)`:
1. Every `c ∈ (kerImgClosure {0, 4} Q b)^⊥` is a scalar multiple of `P₁`
   (`c 0..c 6 = 0, c 8..c 10 = 0, c 12 = c 13 = 0, c 7 = -(c 11 * g 3), c 14 * g 0 = c 11 * g 3`);
2. Moreover, if `a 1 ≠ 0 ∨ a 3 ≠ 0 ∨ a 4 ≠ 0` (so `a` is not purely `[0, 0, a 2, 0, 0, 0]`) and
   `a 1 * g 3 ≠ a 4 * g 0 ∨ a 3 ≠ 0` (in particular whenever `a 1 ≠ a 4 ∧ a 1 + a 4 ≠ 0` and one of `a 1, a 4` is 0!),
   then `c = 0`! -/
theorem dual_03_of_04_eig [IsAlgClosed K] [CharZero K] {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {a : Fin 6 → K} {g : Fin 4 → K}
    (hg0 : g 0 ≠ 0) (hg1 : g 1 = 0) (hg2 : g 2 = 0) (hg3 : g 3 ≠ 0) (hg03 : g 0 + g 3 ≠ 0)
    (ha0 : a 0 = 0) (ha5 : a 5 = 0)
    (hspec : a 2 ≠ 0 ∨ (a 1 ≠ a 4 ∧ a 1 + a 4 ≠ 0 ∧ a 1 * g 3 ≠ a 4 * g 0))
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q b η i (lagW3 q) =
        ∑ k : Fin 6, a k * η (Fin.insertNth (i.succAbove q) false (w2V k)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    let S04 : Finset (Fin 5) := {0, 4}
    let V : Set (Fin 15 → K) := {c | ∀ u ∈ kerImgClosure S04 Q b, ∑ r : Fin 15, c r * u (v4Low r) = 0}
    (∀ c ∈ V,
      c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 ∧ c 4 = 0 ∧ c 5 = 0 ∧ c 6 = 0 ∧
      c 7 = -(c 11 * g 3) ∧ c 8 = 0 ∧ c 9 = 0 ∧ c 10 = 0 ∧ c 12 = 0 ∧ c 13 = 0 ∧
      c 14 * g 0 = c 11 * g 3) ∧
    ((a 1 * g 3 ≠ a 4 * g 0) → ∀ c ∈ V, c = 0) := by
  set S04 : Finset (Fin 5) := {0, 4}
  set G : Fin 5 → Fin 15 → K := fun _ ↦ cagVec 0 a g
  have hG : ∀ η m, restrictV4 (tauUp Q b η m) = tauMat G m *ᵥ restrictV5 η :=
    tauUp_eq_tauMat_of_hW123 (R := Q) (b := b) (c := 0) (a := a) (g := g)
      (fun η i q ↦ by simpa [cagVec] using hW23 η i q)
  have hcol {c₁ c₂ : Fin 15 → K} {i j : Fin 5}
      (h : ∀ col : Fin 26, ∑ r : Fin 15, c₁ r * tauMat G i r col = ∑ r : Fin 15, c₂ r * tauMat G j r col)
      (col : Fin 26) (s₁ s₂ : List (Fin 15 × Option (Fin 15)))
      (h₁ : colSpec03 i col = s₁) (h₂ : colSpec03 j col = s₂) :
      evalCol03 c₁ (cagVec 0 a g) s₁ = evalCol03 c₂ (cagVec 0 a g) s₂ := by
    rw [← sum_col_eq_evalCol03 c₁ _ i col s₁ h₁, ← sum_col_eq_evalCol03 c₂ _ j col s₂ h₂]; exact h col
  -- Submodule `Vsub` of dual vectors annihilating `kerImgClosure S04 Q b`:
  let Vsub : Submodule K (Fin 15 → K) :=
    { carrier := {c | ∀ u ∈ kerImgClosure S04 Q b, ∑ r : Fin 15, c r * u (v4Low r) = 0}
      zero_mem' := fun u _ ↦ by simp
      add_mem' := fun hc hd u hu ↦ by
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; rw [hc u hu, hd u hu, add_zero]
      smul_mem' := fun α c hc u hu ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; rw [hc u hu, mul_zero] }
  -- Face 0 and Face 4 surjectivity → `M 0` and `M 4` both have injective left-multiplication (`c^T M_i = 0 → c = 0`)!
  have hsurj04 := (surj_03_faces (Q := Q) (b := b) hg0 hg1 hg2 hg3 hW23).1
  have hM_inj (i : Fin 5) (hi : i = 0 ∨ i = 4) {c d : Fin 15 → K}
      (heq : ∀ col : Fin 26, ∑ r : Fin 15, c r * tauMat G i r col = ∑ r : Fin 15, d r * tauMat G i r col) :
      c = d := by
    ext r₀
    obtain ⟨η, hη⟩ := hsurj04 i (by rcases hi with rfl | rfl <;> decide) (Pi.single (v4Low r₀) 1)
    have hsum_eq (f : Fin 15 → K) :
        ∑ r : Fin 15, f r * (tauMat G i *ᵥ restrictV5 η) r = f r₀ := by
      have h1 (r : Fin 15) : (tauMat G i *ᵥ restrictV5 η) r = if r = r₀ then 1 else 0 := by
        have := congrFun (hG η i) r
        rw [← this, restrictV4, hη (v4Low r) (v4Low_ne_top r), Pi.single_apply]
        by_cases hrr : r = r₀
        · subst hrr; simp
        · rw [ite_eq_right hrr, ite_eq_right (fun h' ↦ hrr (v4Low_injective h'))]
      simp only [h1, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hL : ∑ r : Fin 15, c r * (tauMat G i *ᵥ restrictV5 η) r =
        ∑ r : Fin 15, d r * (tauMat G i *ᵥ restrictV5 η) r := by
      simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun col _ ↦ ?_
      have h1 : ∀ f : Fin 15 → K, ∑ r : Fin 15, f r * (tauMat G i r col * restrictV5 η col) =
          (∑ r : Fin 15, f r * tauMat G i r col) * restrictV5 η col := fun f ↦ by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ ↦ by ring
      rw [h1 c, h1 d, heq col]
    rwa [hsum_eq c, hsum_eq d] at hL
  -- Push map `P04 : Vsub →ₗ[K] Vsub` satisfying `(P04 c)^T M_4 = c^T M_0`!
  have hpush_ex (c : Vsub) : ∃ d : Vsub, ∀ col : Fin 26,
      ∑ r : Fin 15, c.1 r * tauMat G 0 r col = ∑ r : Fin 15, d.1 r * tauMat G 4 r col := by
    have hker : kerImgClosure S04 Q b = kerImgClosureAsym S04 S04 Q b := kerImgClosure_eq_asym
    have hc' : c.1 ∈ {c' | ∀ u ∈ kerImgClosureAsym S04 S04 Q b, ∑ r : Fin 15, c' r * u (v4Low r) = 0} := by
      intro u hu; exact c.2 u (hker.symm ▸ hu)
    obtain ⟨d, hd, hcd⟩ := exists_dual_push_of_mem_perp hG hc' (by decide : (0 : Fin 5) ∈ S04) (by decide : (4 : Fin 5) ∈ S04)
    exact ⟨⟨d, fun u hu ↦ hd u (hker ▸ hu)⟩, fun col ↦ (hcd col).symm⟩
  choose P04_fun hP04_spec using hpush_ex
  let P04 : Module.End K Vsub :=
    { toFun := P04_fun
      map_add' := fun x y ↦ Subtype.ext (hM_inj 4 (Or.inr rfl) fun col ↦ by
        have h1 := hP04_spec (x + y) col; have h2 := hP04_spec x col; have h3 := hP04_spec y col
        simp only [Submodule.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib] at h1 ⊢
        linear_combination -h1 + h2 + h3)
      map_smul' := fun α x ↦ Subtype.ext (hM_inj 4 (Or.inr rfl) fun col ↦ by
        have h1 := hP04_spec (α • x) col; have h2 := hP04_spec x col
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum] at h1 ⊢
        linear_combination -h1 + α * h2) }
  -- Canonical `P₁` dual vector in `Fin 15 → K`:
  let p1v : Fin 15 → K := fun r ↦
    if r = 7 then -(g 0 * g 3) else if r = 11 then g 0 else if r = 14 then g 3 else 0
  -- Key algebraic core: ANY solution `(c, λ, μ)` of `c^T M_0 = (λ • c + μ • p1v)^T M_4`
  -- with `((λ = 1 ∧ a 2 ≠ 0) ∨ μ = 0)` MUST satisfy `μ = 0` AND `c ∈ span{p1v}` (and if `a 1 * g 3 ≠ a 4 * g 0`, `c = 0`)!
  have heig_core (c : Fin 15 → K) (lam μ : K) (hlam_or : (lam = 1 ∧ a 2 ≠ 0) ∨ μ = 0)
      (hrel : ∀ col : Fin 26,
        ∑ r : Fin 15, c r * tauMat G 0 r col =
          ∑ r : Fin 15, (lam * c r + μ * p1v r) * tauMat G 4 r col) :
      μ = 0 ∧
      (c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 ∧ c 4 = 0 ∧ c 5 = 0 ∧ c 6 = 0 ∧
       c 7 = -(c 11 * g 3) ∧ c 8 = 0 ∧ c 9 = 0 ∧ c 10 = 0 ∧ c 12 = 0 ∧ c 13 = 0 ∧
       c 14 * g 0 = c 11 * g 3) ∧
      ((a 1 * g 3 ≠ a 4 * g 0) → c = 0) := by
    have e1 := hcol hrel 1 [(0, none), (11, some 1), (12, some 1), (13, some 1), (14, some 1)] [(12, some 1), (13, some 1), (14, some 1)] (by decide) (by decide)
    have e5 := hcol hrel 5 [(11, some 4), (12, some 4), (13, some 4)] [(0, none), (11, some 4), (12, some 4), (13, some 4), (14, some 4)] (by decide) (by decide)
    have e6 := hcol hrel 6 [(1, none), (12, some 10), (13, some 10), (14, some 10)] [(13, some 10), (14, some 10)] (by decide) (by decide)
    have e7 := hcol hrel 7 [(2, none), (11, some 10), (13, some 9), (14, some 9)] [(12, some 10), (14, some 9)] (by decide) (by decide)
    have e8 := hcol hrel 8 [(3, none), (11, some 9), (12, some 9), (14, some 8)] [(12, some 9), (13, some 9)] (by decide) (by decide)
    have e9 := hcol hrel 9 [(4, none), (11, some 8), (12, some 8), (13, some 8)] [(1, none), (12, some 8), (13, some 8), (14, some 8)] (by decide) (by decide)
    have e10 := hcol hrel 10 [(13, some 7), (14, some 7)] [(11, some 10), (14, some 7)] (by decide) (by decide)
    have e11 := hcol hrel 11 [(12, some 7), (14, some 6)] [(11, some 9), (13, some 7)] (by decide) (by decide)
    have e12 := hcol hrel 12 [(12, some 6), (13, some 6)] [(2, none), (11, some 8), (13, some 6), (14, some 6)] (by decide) (by decide)
    have e13 := hcol hrel 13 [(11, some 7), (14, some 5)] [(11, some 7), (12, some 7)] (by decide) (by decide)
    have e14 := hcol hrel 14 [(11, some 6), (13, some 5)] [(3, none), (11, some 6), (12, some 6), (14, some 5)] (by decide) (by decide)
    have e15 := hcol hrel 15 [(11, some 5), (12, some 5)] [(4, none), (11, some 5), (12, some 5), (13, some 5)] (by decide) (by decide)
    have e16 := hcol hrel 16 [(10, none), (13, some 14), (14, some 14)] [(14, some 14)] (by decide) (by decide)
    have e17 := hcol hrel 17 [(9, none), (12, some 14), (14, some 13)] [(13, some 14)] (by decide) (by decide)
    have e18 := hcol hrel 18 [(8, none), (12, some 13), (13, some 13)] [(10, none), (13, some 13), (14, some 13)] (by decide) (by decide)
    have e19 := hcol hrel 19 [(7, none), (11, some 14), (14, some 12)] [(12, some 14)] (by decide) (by decide)
    have e20 := hcol hrel 20 [(6, none), (11, some 13), (13, some 12)] [(9, none), (12, some 13), (14, some 12)] (by decide) (by decide)
    have e21 := hcol hrel 21 [(5, none), (11, some 12), (12, some 12)] [(8, none), (12, some 12), (13, some 12)] (by decide) (by decide)
    have e22 := hcol hrel 22 [(14, some 11)] [(11, some 14)] (by decide) (by decide)
    have e23 := hcol hrel 23 [(13, some 11)] [(7, none), (11, some 13), (14, some 11)] (by decide) (by decide)
    have e24 := hcol hrel 24 [(12, some 11)] [(6, none), (11, some 12), (13, some 11)] (by decide) (by decide)
    have e25 := hcol hrel 25 [(11, some 11)] [(5, none), (11, some 11), (12, some 11)] (by decide) (by decide)
    simp only [evalCol03, cagVec, Pi.zero_apply, p1v, Fin.reduceEq, ↓reduceIte, hg1, hg2, ha0, ha5] at e1 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25
    -- First show `μ = 0`!
    have hμ0 : μ = 0 := by
      rcases hlam_or with ⟨rfl, ha2_ne⟩ | hμ
      · have h24' : (c 12 - c 13) * (g 0 + g 3) = 0 := by linear_combination e24 + e20 + e17
        have hc1213 : c 12 = c 13 := sub_eq_zero.mp ((mul_eq_zero.mp h24').resolve_right hg03)
        have hμ_prod : a 2 * (g 0 + g 3) * μ = 0 := by linear_combination -(e10 + e13) - a 2 * hc1213
        exact (mul_eq_zero.mp hμ_prod).resolve_left (mul_ne_zero ha2_ne hg03)
      · exact hμ
    -- With `μ = 0`, solve the pure-`g` eigenvector equations `c^T M_0 = lam * c^T M_4`!
    rw [hμ0] at e1 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 e19 e20 e21 e22 e23 e24 e25
    have hc0 : c 0 = 0 := by linear_combination e1
    -- If `lam = 0`, `c^T M_0 = 0` → `c = 0`!
    by_cases hlam0 : lam = 0
    · have hc_zero : c = 0 := hM_inj 0 (Or.inl rfl) fun col ↦ by
        have h1 := hrel col; rw [hlam0, hμ0] at h1; simpa using h1
      refine ⟨hμ0, ?_, fun _ ↦ hc_zero⟩; rw [hc_zero]; simp
    -- Now `lam ≠ 0`: eliminate `c 14, c 7, c 9, c 6, c 10, c 8, c 5`!
    have hc14_eq : c 14 * g 0 = c 11 * g 3 * lam := by linear_combination e22
    have hc7_eq : c 7 = -(c 11 * g 3 - c 12 * g 3 * lam) := by linear_combination e19
    have hc9_eq : c 9 = -(c 12 * g 3 - c 13 * g 3 * lam) := by linear_combination e17
    have hc6_eq : c 6 = lam * c 9 := by linear_combination e20
    have hc10_eq : c 10 = -(c 13 * g 3 + c 14 * (1 - lam) * g 3) := by linear_combination e16
    have hc8_eq : c 8 = lam * c 10 := by linear_combination e18
    have hc5_eq : c 5 = lam * c 8 := by linear_combination e21
    -- Key factored equation from `e24`: `(c 12 - c 13 * lam) * (g 0 + g 3 * lam ^ 2) = 0`!
    have hfac24 : (c 12 - c 13 * lam) * (g 0 + g 3 * lam ^ 2) = 0 := by
      linear_combination e24 + lam * hc6_eq + lam ^ 2 * hc9_eq
    -- Eliminate `c 1, c 2, c 3, c 4` from `e6, e12, e8, e15`:
    have hc1_eq : c 1 = 0 := by linear_combination e6
    have hc4_eq : c 4 = 0 := mul_left_cancel₀ hlam0 (by linear_combination -e15)
    -- Case split on `hfac24`: Branch A (`g 0 + g 3 * lam ^ 2 = 0`) vs Branch B (`c 12 = c 13 * lam`)!
    rcases mul_eq_zero.mp hfac24 with hB | hA
    · -- **Branch B (`c 12 = c 13 * lam`):**
      have hc12_eq : c 12 = c 13 * lam := sub_eq_zero.mp hB
      -- `e23`: `c 13 * (g 0 - g 3 * lam ^ 3) = c 11 * g 3 * lam * (lam - 1)`
      have he23_B : c 13 * (g 0 - g 3 * lam ^ 3) = c 11 * g 3 * lam * (lam - 1) := by
        linear_combination e23 + lam * hc7_eq + lam * hc14_eq + g 3 * lam ^ 2 * hc12_eq
      by_cases hlam1 : lam = 1
      · -- `lam = 1`: either `g 0 = g 3` (Branch B2) or `g 0 ≠ g 3` (Branch B1 = `P₁`)!
        rw [hlam1] at he23_B hc12_eq hc14_eq hc7_eq hc9_eq hc6_eq hc10_eq hc8_eq hc5_eq
        by_cases hc13_0 : c 13 = 0
        · -- **Branch B1 (`lam = 1, c 13 = 0, c 12 = 0` → `P₁`!):**
          have hc12_0 : c 12 = 0 := by rw [hc12_eq, hc13_0, zero_mul]
          have hc9_0 : c 9 = 0 := by rw [hc9_eq, hc12_0, hc13_0]; ring
          have hc6_0 : c 6 = 0 := by rw [hc6_eq, hc9_0, mul_zero]
          have hc10_0 : c 10 = 0 := by rw [hc10_eq, hc13_0]; ring
          have hc8_0 : c 8 = 0 := by rw [hc8_eq, hc10_0, mul_zero]
          have hc5_0 : c 5 = 0 := by rw [hc5_eq, hc8_0, mul_zero]
          have hc7_0 : c 7 = -(c 11 * g 3) := by rw [hc7_eq, hc12_0]; ring
          have hc14_0 : c 14 * g 0 = c 11 * g 3 := by linear_combination hc14_eq
          have hc2_0 : c 2 = 0 := by rw [hlam1, hc12_0, hc13_0] at e7; linear_combination e7
          have hc3_0 : c 3 = 0 := by rw [hlam1, hc12_0, hc13_0] at e14; linear_combination -e14
          have h14_a : c 11 * (a 1 * g 3 - a 4 * g 0) = 0 := by
            rw [hlam1, hc12_0, hc13_0] at e11
            have := congrArg (g 0 * ·) e11
            linear_combination this - a 1 * hc14_0
          refine ⟨hμ0, ⟨hc0, hc1_eq, hc2_0, hc3_0, hc4_eq, hc5_0, hc6_0, hc7_0, hc8_0, hc9_0, hc10_0, hc12_0, hc13_0, hc14_0⟩, ?_⟩
          intro h14ne
          have hc11_0 : c 11 = 0 := (mul_eq_zero.mp h14_a).resolve_right (sub_ne_zero.mpr h14ne)
          have hc14_z : c 14 = 0 := mul_right_cancel₀ hg0 (by rw [hc11_0, zero_mul] at hc14_0; rw [zero_mul]; exact hc14_0)
          have hc7_z : c 7 = 0 := by rw [hc7_0, hc11_0, zero_mul, neg_zero]
          ext r; fin_cases r <;> assumption
        · -- **Branch B2 (`lam = 1, c 13 ≠ 0` → `g 0 = g 3`! Contradicts `hspec`!):**
          exfalso
          have hg0_eq_g3 : g 0 = g 3 := sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination he23_B)).resolve_left hc13_0)
          have hc12_13 : c 12 = c 13 := by linear_combination hc12_eq
          have hc14_11 : c 14 = c 11 := mul_right_cancel₀ hg0 (by rw [hc14_eq, hg0_eq_g3]; ring)
          simp only [hlam1, hc12_13, hc14_11, hc1_eq, hc4_eq] at e7 e8 e10 e11 e12 e13 e14
          have ha2_0 : a 2 = 0 := (mul_eq_zero.mp (by linear_combination -e13)).resolve_right hc13_0
          rcases hspec with ha2ne | ⟨h14ne, h14sum, _⟩
          · exact ha2ne ha2_0
          · have h11_14 : c 11 * (a 1 - a 4) = 0 := by linear_combination e11
            have hc11_0 : c 11 = 0 := (mul_eq_zero.mp h11_14).resolve_right (sub_ne_zero.mpr h14ne)
            rw [hc11_0] at e7 e12
            have hsum_0 : c 13 * (a 1 + a 4) = 0 := by linear_combination e7 + e12
            exact h14sum ((mul_eq_zero.mp hsum_0).resolve_left hc13_0)
      · -- `lam ≠ 1`: either `g 0 = g 3 * lam ^ 3` (Branch B4) or `g 0 ≠ g 3 * lam ^ 3` (Branch B3)!
        by_cases hg3l3 : g 0 = g 3 * lam ^ 3
        · -- **Branch B4 (`g 0 = g 3 * lam ^ 3, lam ≠ 1`):** forces `c 11 = 0` AND `c 13 = 0` → `c = 0`!
          have hc11_0 : c 11 = 0 := by
            have h0 : c 11 * (g 3 * lam * (lam - 1)) = 0 := by
              rw [hg3l3, sub_self, mul_zero] at he23_B; linear_combination -he23_B
            exact (mul_eq_zero.mp h0).resolve_right (mul_ne_zero (mul_ne_zero hg3 hlam0) (sub_ne_zero.mpr hlam1))
          have hc14_0 : c 14 = 0 := mul_right_cancel₀ hg0 (by rw [hc14_eq, hc11_0]; ring)
          have hlam_m1 : lam + 1 ≠ 0 := fun h' ↦ hg03 (by
            have hlm : lam = -1 := eq_neg_of_add_eq_zero_left h'
            rw [hg3l3, hlm]; ring)
          have hc13_0 : c 13 = 0 := by
            have h25 : c 13 * (g 3 * lam ^ 3 * (lam - 1) * (lam + 1)) = 0 := by
              have h1 := congrArg (fun x ↦ x) e25
              simp only [hc11_0, hc14_0, hc12_eq, hc5_eq, hc8_eq, hc10_eq, hg3l3] at h1
              linear_combination -h1
            exact (mul_eq_zero.mp h25).resolve_right
              (mul_ne_zero (mul_ne_zero (mul_ne_zero hg3 (pow_ne_zero 3 hlam0)) (sub_ne_zero.mpr hlam1)) hlam_m1)
          have hc12_0 : c 12 = 0 := by rw [hc12_eq, hc13_0, zero_mul]
          have hc9_0 : c 9 = 0 := by rw [hc9_eq, hc12_0, hc13_0]; ring
          have hc6_0 : c 6 = 0 := by rw [hc6_eq, hc9_0, mul_zero]
          have hc10_0 : c 10 = 0 := by rw [hc10_eq, hc13_0, hc14_0]; ring
          have hc8_0 : c 8 = 0 := by rw [hc8_eq, hc10_0, mul_zero]
          have hc5_0 : c 5 = 0 := by rw [hc5_eq, hc8_0, mul_zero]
          have hc7_0 : c 7 = 0 := by rw [hc7_eq, hc11_0, hc12_0]; ring
          have hc2_0 : c 2 = 0 := by rw [hc11_0, hc12_0, hc13_0, hc14_0] at e7; linear_combination e7
          have hc3_0 : c 3 = 0 := by rw [hc11_0, hc12_0, hc13_0, hc14_0] at e14; exact mul_left_cancel₀ hlam0 (by linear_combination -e14)
          refine ⟨hμ0, ⟨hc0, hc1_eq, hc2_0, hc3_0, hc4_eq, hc5_0, hc6_0, by rw [hc7_0, hc11_0]; ring,
            hc8_0, hc9_0, hc10_0, hc12_0, hc13_0, by rw [hc14_0, hc11_0]; ring⟩, fun _ ↦ ?_⟩
          ext r; fin_cases r <;> assumption
        · -- **Branch B3 (`lam ≠ 1, g 0 ≠ g 3 * lam ^ 3`):** if `c 11 = 0`, `c = 0`; else `a 2 = 0 ∧ a 1 * g 3 = a 4 * g 0` (contradicts `hspec`!)!
          by_cases hc11_0 : c 11 = 0
          · have hc13_0 : c 13 = 0 := (mul_eq_zero.mp (by rw [hc11_0] at he23_B; linear_combination he23_B)).resolve_right (sub_ne_zero.mpr hg3l3)
            have hc12_0 : c 12 = 0 := by rw [hc12_eq, hc13_0, zero_mul]
            have hc14_0 : c 14 = 0 := mul_right_cancel₀ hg0 (by rw [hc14_eq, hc11_0]; ring)
            have hc9_0 : c 9 = 0 := by rw [hc9_eq, hc12_0, hc13_0]; ring
            have hc6_0 : c 6 = 0 := by rw [hc6_eq, hc9_0, mul_zero]
            have hc10_0 : c 10 = 0 := by rw [hc10_eq, hc13_0, hc14_0]; ring
            have hc8_0 : c 8 = 0 := by rw [hc8_eq, hc10_0, mul_zero]
            have hc5_0 : c 5 = 0 := by rw [hc5_eq, hc8_0, mul_zero]
            have hc7_0 : c 7 = 0 := by rw [hc7_eq, hc11_0, hc12_0]; ring
            have hc2_0 : c 2 = 0 := by rw [hc11_0, hc12_0, hc13_0, hc14_0] at e7; linear_combination e7
            have hc3_0 : c 3 = 0 := by rw [hc11_0, hc12_0, hc13_0, hc14_0] at e14; exact mul_left_cancel₀ hlam0 (by linear_combination -e14)
            refine ⟨hμ0, ⟨hc0, hc1_eq, hc2_0, hc3_0, hc4_eq, hc5_0, hc6_0, by rw [hc7_0, hc11_0]; ring,
              hc8_0, hc9_0, hc10_0, hc12_0, hc13_0, by rw [hc14_0, hc11_0]; ring⟩, fun _ ↦ ?_⟩
            ext r; fin_cases r <;> assumption
          · exfalso
            have ha2_0 : a 2 = 0 := by
              rw [hc12_eq] at e13
              have h1 : a 2 * c 11 * g 0 * (1 - lam) = 0 := by
                have := congrArg (fun x ↦ (g 0 - g 3 * lam ^ 3) * x) e13
                linear_combination this + a 2 * lam ^ 2 * he23_B
              exact (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right
                (sub_ne_zero.mpr (Ne.symm hlam1)))).resolve_right hg0)).resolve_right hc11_0
            have ha14_eq : a 1 * g 3 = a 4 * g 0 := by
              rw [ha2_0, hc12_eq] at e11
              have h1 : c 11 * lam * (a 1 * g 3 - a 4 * g 0) = 0 := by
                have := congrArg (g 0 * ·) e11
                linear_combination this - a 1 * hc14_eq
              exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero hc11_0 hlam0))
            rcases hspec with ha2ne | ⟨_, _, h14g⟩
            · exact ha2ne ha2_0
            · exact h14g ha14_eq
    · -- **Branch A (`g 0 + g 3 * lam ^ 2 = 0`):** since `g 0 + g 3 ≠ 0`, `lam ≠ 1` and `c 11 = 0, c 12 = -c 13`!
      have hg0_A : g 0 = -(g 3 * lam ^ 2) := eq_neg_of_add_eq_zero_left hA
      have hlam1 : lam ≠ 1 := fun h1 ↦ hg03 (by rw [hg0_A, h1]; ring)
      have he23_A : g 3 * lam * (c 11 * (lam - 1) + (c 12 + c 13) * lam) = 0 := by
        have := congrArg (g 0 * ·) e23
        have h1 : g 0 * (c 13 * g 0 - c 14 * g 0 * lam - c 7 * lam) = 0 := by linear_combination this
        rw [hc14_eq, hc7_eq, hg0_A] at h1
        have h2 : -(g 3 * lam ^ 2) * (g 3 * lam * (c 11 * (lam - 1) + (c 12 + c 13) * lam)) = 0 := by
          linear_combination -h1
        exact (mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr (mul_ne_zero hg3 (pow_ne_zero 2 hlam0)))
      have he25_A : g 3 * lam * (2 * c 11 * (lam - 1) + (c 12 + c 13) * lam) = 0 := by
        have := congrArg (g 0 * ·) e25
        have h1 : g 0 * (c 11 * g 0 - c 11 * g 0 * lam - c 12 * g 0 * lam - c 5 * lam) = 0 := by linear_combination this
        rw [hc5_eq, hc8_eq, hc10_eq] at h1
        have h1' : g 0 * (c 11 * g 0 - c 11 * g 0 * lam - c 12 * g 0 * lam) +
            lam ^ 3 * (c 13 * g 3 * g 0 + c 14 * g 0 * (1 - lam) * g 3) = 0 := by linear_combination h1
        rw [hc14_eq, hg0_A] at h1'
        have h2 : -(g 3 * lam ^ 3) * (g 3 * lam * (2 * c 11 * (lam - 1) + (c 12 + c 13) * lam)) = 0 := by
          linear_combination h1'
        exact (mul_eq_zero.mp h2).resolve_left (neg_ne_zero.mpr (mul_ne_zero hg3 (pow_ne_zero 3 hlam0)))
      have hlin1 : c 11 * (lam - 1) + (c 12 + c 13) * lam = 0 :=
        (mul_eq_zero.mp he23_A).resolve_left (mul_ne_zero hg3 hlam0)
      have hlin2 : 2 * c 11 * (lam - 1) + (c 12 + c 13) * lam = 0 :=
        (mul_eq_zero.mp he25_A).resolve_left (mul_ne_zero hg3 hlam0)
      have hc11_0 : c 11 = 0 :=
        (mul_eq_zero.mp (by linear_combination hlin2 - hlin1)).resolve_right (sub_ne_zero.mpr hlam1)
      have hc12_m13 : c 12 = -c 13 := by
        have h0 : (c 12 + c 13) * lam = 0 := by rw [hc11_0] at hlin1; linear_combination hlin1
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h0).resolve_right hlam0)
      by_cases hc13_0 : c 13 = 0
      · have hc12_0 : c 12 = 0 := by rw [hc12_m13, hc13_0, neg_zero]
        have hc14_0 : c 14 = 0 := mul_right_cancel₀ hg0 (by rw [hc14_eq, hc11_0]; ring)
        have hc9_0 : c 9 = 0 := by rw [hc9_eq, hc12_0, hc13_0]; ring
        have hc6_0 : c 6 = 0 := by rw [hc6_eq, hc9_0, mul_zero]
        have hc10_0 : c 10 = 0 := by rw [hc10_eq, hc13_0, hc14_0]; ring
        have hc8_0 : c 8 = 0 := by rw [hc8_eq, hc10_0, mul_zero]
        have hc5_0 : c 5 = 0 := by rw [hc5_eq, hc8_0, mul_zero]
        have hc7_0 : c 7 = 0 := by rw [hc7_eq, hc11_0, hc12_0]; ring
        have hc2_0 : c 2 = 0 := by rw [hc11_0, hc12_0, hc13_0, hc14_0] at e7; linear_combination e7
        have hc3_0 : c 3 = 0 := by rw [hc11_0, hc12_0, hc13_0, hc14_0] at e14; exact mul_left_cancel₀ hlam0 (by linear_combination -e14)
        refine ⟨hμ0, ⟨hc0, hc1_eq, hc2_0, hc3_0, hc4_eq, hc5_0, hc6_0, by rw [hc7_0, hc11_0]; ring,
          hc8_0, hc9_0, hc10_0, hc12_0, hc13_0, by rw [hc14_0, hc11_0]; ring⟩, fun _ ↦ ?_⟩
        ext r; fin_cases r <;> assumption
      · exfalso
        have hc14_0 : c 14 = 0 := mul_right_cancel₀ hg0 (by rw [hc14_eq, hc11_0]; ring)
        simp only [hc11_0, hc12_m13, hc14_0] at e7 e10 e12
        have ha2_0 : a 2 = 0 := (mul_eq_zero.mp (by linear_combination e10)).resolve_right hc13_0
        have ha1_eq_4 : a 1 = a 4 := by
          have hc2_a4 : c 2 = -(a 4 * c 13) := by linear_combination e7
          have hc2_a1 : c 2 = -(a 1 * c 13) := mul_left_cancel₀ hlam0 (by linear_combination -e12)
          have h0 : (a 1 - a 4) * c 13 = 0 := by linear_combination hc2_a1 - hc2_a4
          exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hc13_0)
        rcases hspec with ha2ne | ⟨h14ne, _, _⟩
        · exact ha2ne ha2_0
        · exact h14ne ha1_eq_4
  -- Also record the extra `P₁`-existence constraints from `e8, e11, e12` when `c = t • p1v`:
  have hp1_constraints (c : Fin 15 → K) (lam : K)
      (hrel : ∀ col : Fin 26, ∑ r : Fin 15, c r * tauMat G 0 r col = ∑ r : Fin 15, (lam * c r) * tauMat G 4 r col)
      (hc_ne : c ≠ 0) :
      a 1 * g 3 = a 4 * g 0 ∧ a 3 * g 3 + a 4 * g 0 = 0 ∧ a 1 * g 3 + a 3 * g 0 = 0 := by
    obtain ⟨_, hP1, h14kill⟩ := heig_core c lam 0 (Or.inr rfl) (by simpa using hrel)
    obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc12, hc13, hc14⟩ := hP1
    have h14eq : a 1 * g 3 = a 4 * g 0 := by
      by_contra hne; exact hc_ne (h14kill hne)
    have hc11_ne : c 11 ≠ 0 := fun h11 ↦ hc_ne (by
      have hc14z : c 14 = 0 := mul_right_cancel₀ hg0 (by rw [h11, zero_mul] at hc14; rw [zero_mul]; exact hc14)
      have hc7z : c 7 = 0 := by rw [hc7, h11, zero_mul, neg_zero]
      ext r; fin_cases r <;> assumption)
    have hlam1 : lam = 1 := by
      have e22 := hcol hrel 22 [(14, some 11)] [(11, some 14)] (by decide) (by decide)
      simp only [evalCol03, cagVec, hg1, hg2] at e22
      have h0 : c 11 * g 3 * (1 - lam) = 0 := by linear_combination e22 - hc14
      have h1 : 1 - lam = 0 := (mul_eq_zero.mp h0).resolve_left (mul_ne_zero hc11_ne hg3)
      linear_combination -h1
    have e8 := hcol hrel 8 [(3, none), (11, some 9), (12, some 9), (14, some 8)] [(12, some 9), (13, some 9)] (by decide) (by decide)
    have e12 := hcol hrel 12 [(12, some 6), (13, some 6)] [(2, none), (11, some 8), (13, some 6), (14, some 6)] (by decide) (by decide)
    simp only [evalCol03, cagVec, hg1, hg2, ha0, ha5,
      hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc12, hc13, hlam1] at e8 e12
    have h_a34 : a 3 * g 3 + a 4 * g 0 = 0 := by
      have := congrArg (g 0 * ·) e8
      have h0 : c 11 * (a 3 * g 3 + a 4 * g 0) = 0 := by linear_combination this - a 3 * hc14
      exact (mul_eq_zero.mp h0).resolve_left hc11_ne
    have h_a13 : a 1 * g 3 + a 3 * g 0 = 0 := by
      have := congrArg (g 0 * ·) e12
      have h0 : c 11 * (a 1 * g 3 + a 3 * g 0) = 0 := by linear_combination -this - a 1 * hc14
      exact (mul_eq_zero.mp h0).resolve_left hc11_ne
    exact ⟨h14eq, h_a34, h_a13⟩
  -- Split on whether `P₁` satisfies `p1v^T M_0 = p1v^T M_4`:
  by_cases hp1_ok : a 1 * g 3 = a 4 * g 0 ∧ a 3 * g 3 + a 4 * g 0 = 0 ∧ a 1 * g 3 + a 3 * g 0 = 0
  · obtain ⟨h14eq, h34eq, h13eq⟩ := hp1_ok
    have hp1_id : ∀ col : Fin 26,
        ∑ r : Fin 15, p1v r * tauMat G 0 r col = ∑ r : Fin 15, p1v r * tauMat G 4 r col :=
      forall_col_eq_of_specs p1v (cagVec 0 a g) 0 4 colSpecs03_04 colSpecs03_04_ok (by
        simp only [colSpecs03_04, List.Forall, evalCol03, cagVec, Pi.zero_apply, p1v,
          Fin.reduceEq, ↓reduceIte, hg1, hg2, ha0, ha5, mul_zero, zero_mul, add_zero, zero_add,
          mul_one, one_mul, true_and, and_true]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · linear_combination h34eq
        · linear_combination h13eq - h34eq - h14eq
        · linear_combination h14eq
        · linear_combination -h13eq
        · ring
        · ring
        · ring)
    -- `P1sub := Vsub ∩ span{p1v}` is `P04`-invariant (in fact `P04 x = x` on `P1sub`!):
    let P1sub : Submodule K Vsub :=
      Submodule.comap Vsub.subtype (Submodule.span K ({p1v} : Set (Fin 15 → K)))
    have hP04_on_P1 : ∀ x ∈ P1sub, P04 x = x := fun x hx ↦ by
      rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_span_singleton] at hx
      obtain ⟨t, ht⟩ := hx
      refine Subtype.ext (hM_inj 4 (Or.inr rfl) fun col ↦ ?_)
      have h1 := hP04_spec x col
      have h2 : ∑ r : Fin 15, x.1 r * tauMat G 0 r col = ∑ r : Fin 15, x.1 r * tauMat G 4 r col := by
        rw [← ht]; simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hp1_id col]
      exact h1.symm.trans h2
    -- Prove `Vsub ≤ P1sub` (i.e., `∀ c ∈ Vsub, c ∈ span{p1v}`):
    have hV_le : ∀ x : Vsub, x ∈ P1sub := by
      by_contra hnot; push Not at hnot
      obtain ⟨x₀, hx₀⟩ := hnot
      -- Descend `P04` to the nontrivial finite-dimensional quotient `W := Vsub ⧸ P1sub`:
      let P04_Q : Module.End K (Vsub ⧸ P1sub) :=
        Submodule.mapQ P1sub P1sub P04 (fun x hx ↦ by rw [Submodule.mem_comap, hP04_on_P1 x hx]; exact hx)
      haveI : Nontrivial (Vsub ⧸ P1sub) :=
        ⟨⟨Submodule.Quotient.mk x₀, 0, fun h0 ↦ hx₀ ((Submodule.Quotient.mk_eq_zero P1sub).mp h0)⟩⟩
      obtain ⟨lam, hlam_ev⟩ := Module.End.exists_eigenvalue P04_Q
      obtain ⟨q, hq_mem, hq_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hlam_ev
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective P1sub q
      have hx_not : x ∉ P1sub := fun h' ↦ hq_ne ((Submodule.Quotient.mk_eq_zero P1sub).mpr h')
      have hq_eq : P04_Q (Submodule.Quotient.mk x) = lam • Submodule.Quotient.mk x :=
        Module.End.mem_eigenspace_iff.mp hq_mem
      have hdiff_mem : P04 x - lam • x ∈ P1sub := by
        rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul]
        exact sub_eq_zero.mpr hq_eq
      rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_span_singleton] at hdiff_mem
      obtain ⟨μ, hμ⟩ := hdiff_mem
      -- `x^T M_0 = (P04 x)^T M_4 = (lam • x + μ • p1v)^T M_4`!
      have hrel_x (col : Fin 26) :
          ∑ r : Fin 15, x.1 r * tauMat G 0 r col =
            ∑ r : Fin 15, (lam * x.1 r + μ * p1v r) * tauMat G 4 r col := by
        have h1 : ∑ r : Fin 15, x.1 r * tauMat G 0 r col = ∑ r : Fin 15, (P04 x).1 r * tauMat G 4 r col :=
          hP04_spec x col
        have h2 (r : Fin 15) : (P04 x).1 r = lam * x.1 r + μ * p1v r := by
          have hr := congrFun hμ r
          simp only [Submodule.coe_sub, SetLike.val_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hr
          linear_combination -hr
        simp only [h2] at h1; exact h1
      by_cases hlam1 : lam = 1
      · have ha2_ne : a 2 ≠ 0 := hspec.resolve_right (fun h' ↦ h'.2.2 h14eq)
        obtain ⟨_, hP1, _⟩ := heig_core x.1 lam μ (Or.inl ⟨hlam1, ha2_ne⟩) hrel_x
        obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc12, hc13, hc14⟩ := hP1
        apply hx_not
        rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_span_singleton]
        refine ⟨x.1 11 / g 0, ?_⟩
        ext r
        rcases (by decide +revert : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
          r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [p1v, Pi.smul_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte,
            mul_zero, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc8, hc9, hc10, hc12, hc13]
        · rw [hc7]; field_simp [hg0]
        · field_simp [hg0]
        · field_simp [hg0]; linear_combination -hc14
      · -- Shift `x' := x.1 + (-(μ / (1 - lam))) • p1v` to kill `μ` (using `hp1_id`)!
        let α : K := -(μ / (1 - lam))
        let c' : Fin 15 → K := fun r ↦ x.1 r + α * p1v r
        have hrel_c' (col : Fin 26) :
            ∑ r : Fin 15, c' r * tauMat G 0 r col = ∑ r : Fin 15, (lam * c' r + 0 * p1v r) * tauMat G 4 r col := by
          have h1 := hrel_x col
          have h2 := hp1_id col
          have hα : α * (1 - lam) = -μ := by dsimp only [α]; rw [neg_mul, div_mul_cancel₀ μ (sub_ne_zero.mpr (Ne.symm hlam1))]
          have hL : ∑ r : Fin 15, c' r * tauMat G 0 r col =
              (∑ r : Fin 15, x.1 r * tauMat G 0 r col) + α * (∑ r : Fin 15, p1v r * tauMat G 0 r col) := by
            simp only [c', add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
          have hR : ∑ r : Fin 15, (lam * c' r + 0 * p1v r) * tauMat G 4 r col =
              (∑ r : Fin 15, (lam * x.1 r + μ * p1v r) * tauMat G 4 r col) +
                (lam * α - μ) * (∑ r : Fin 15, p1v r * tauMat G 4 r col) := by
            simp only [c', zero_mul, add_zero, mul_add, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
            ring
          rw [hL, hR, h1, h2]; linear_combination hα * (∑ r : Fin 15, p1v r * tauMat G 4 r col)
        obtain ⟨_, hP1, _⟩ := heig_core c' lam 0 (Or.inr rfl) hrel_c'
        obtain ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc12, hc13, hc14⟩ := hP1
        apply hx_not
        rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_span_singleton]
        refine ⟨c' 11 / g 0 - α, ?_⟩
        ext r
        have hcr : c' r = (c' 11 / g 0) * p1v r := by
          rcases (by decide +revert : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨
            r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 13 ∨ r = 14) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp only [p1v, Fin.reduceEq, ↓reduceIte,
              mul_zero, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc8, hc9, hc10, hc12, hc13]
          · rw [hc7]; field_simp [hg0]
          · field_simp [hg0]
          · field_simp [hg0]; linear_combination hc14
        simp only [Pi.smul_apply, smul_eq_mul]
        have hx_eq : x.1 r = c' r - α * p1v r := by dsimp only [c']; ring
        rw [hx_eq, hcr]; ring
    refine ⟨fun c hc ↦ ?_, fun h14ne ↦ absurd h14eq h14ne⟩
    have hmem := hV_le ⟨c, hc⟩
    rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_span_singleton] at hmem
    obtain ⟨t, ht⟩ := hmem
    have hcr (r : Fin 15) : c r = t * p1v r := (congrFun ht r).symm
    simp only [hcr, p1v, Fin.reduceEq, ↓reduceIte]
    refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
      by ring, by ring, by ring, by ring, by ring, by ring⟩
  · -- `¬ hp1_ok`: `P04` has NO nonzero eigenvector in `Vsub`, so `Vsub = ⊥` (`∀ c ∈ V, c = 0`)!
    have hV_zero : ∀ c ∈ Vsub, c = 0 := fun c hc ↦ by
      by_contra hc_ne
      haveI : Nontrivial Vsub := ⟨⟨⟨c, hc⟩, 0, fun h0 ↦ hc_ne (congrArg Subtype.val h0)⟩⟩
      obtain ⟨lam, hlam_ev⟩ := Module.End.exists_eigenvalue P04
      obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hlam_ev
      have hfx : P04 x = lam • x := Module.End.mem_eigenspace_iff.mp hx_mem
      have hx1_ne : x.1 ≠ 0 := fun h0 ↦ hx_ne (Subtype.ext h0)
      have hrel_x (col : Fin 26) :
          ∑ r : Fin 15, x.1 r * tauMat G 0 r col = ∑ r : Fin 15, (lam * x.1 r) * tauMat G 4 r col := by
        have h1 : ∑ r : Fin 15, x.1 r * tauMat G 0 r col = ∑ r : Fin 15, (P04 x).1 r * tauMat G 4 r col :=
          hP04_spec x col
        have h2 (r : Fin 15) : (P04 x).1 r = lam * x.1 r := congrFun (congrArg Subtype.val hfx) r
        simp only [h2] at h1; exact h1
      exact hp1_ok (hp1_constraints x.1 lam hrel_x hx1_ne)
    refine ⟨fun c hc ↦ ?_, fun _ c hc ↦ hV_zero c hc⟩
    rw [hV_zero c hc]; simp


/-- Helper: given a `Fin 15 → K` defining linear form `ell` on face `m` (`∀ η, ∑ r, ell r * τ_m(v4Low r) = 0`)
and a 3-element subset of `W₃`-rows with explicit preimage on `tauW3Col m`, conclude `Im(τ_m) = ker(ell)`!
Here we specialize cleanly to the 4 monomial/triangular `{0, 3}` codim-1 faces:
- **A1:** Face `2`, `a 0 = a 5 = a 3 = 0, a 1 ≠ 0, a 4 ≠ 0` (`W₃`-block `(-a 1 / a 4, 0, 0, 1)`);
- **B1:** Face `2`, `a 0 = a 5 = a 1 = a 4 = 0, a 3 ≠ 0` (`W₃`-block `(0, -1, 1, 0)`);
- **B4-1:** Face `1`, `a 0 = a 5 = 0, a 1 = a 4 = -a 3, a 3 ≠ 0` (`W₃`-block `(0, 1, -1, 1)`);
- **B4-3:** Face `3`, `a 0 = a 5 = 0, a 1 = a 4 = -a 3, a 3 ≠ 0` (`W₃`-block `(1, -1, 1, 0)`). -/
private theorem codim1_03_faces {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {a : Fin 6 → K} {g : Fin 4 → K}
    (hg1 : g 1 = 0) (hg2 : g 2 = 0) (ha0 : a 0 = 0) (ha5 : a 5 = 0)
    (hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q b η i (lagW3 q) =
        ∑ k : Fin 6, a k * η (Fin.insertNth (i.succAbove q) false (w2V k)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p))) :
    -- Helper lemma: universal preimage from `ell`-vanishing + 3-row inversion
    ((a 3 = 0 → a 1 ≠ 0 → a 4 ≠ 0 →
      let ell : Fin 15 → K := ![0, -a 4, -a 2, a 1 * a 2 / a 4, a 1 ^ 2 / a 4, a 1 * g 0 / a 4, 0,
        (a 1 * g 3 - a 4 * g 0) / a 4, 0, 0, -g 3, -(a 1 / a 4), 0, 0, 1]
      (∀ η : Vertex 5 → K, ∑ s : Fin 15, ell s * tauUp Q b η 2 (v4Low s) = 0) ∧
      (∀ w : Vertex 4 → K, (∑ s : Fin 15, ell s * w (v4Low s) = 0) →
        ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 2 v = w v)) ∧
    (a 1 = 0 → a 4 = 0 → a 3 ≠ 0 →
      let ell : Fin 15 → K := ![0, 0, -a 2, a 2, 0, g 0, -g 0, 0, 0, g 3, -g 3, 0, -1, 1, 0]
      (∀ η : Vertex 5 → K, ∑ s : Fin 15, ell s * tauUp Q b η 2 (v4Low s) = 0) ∧
      (∀ w : Vertex 4 → K, (∑ s : Fin 15, ell s * w (v4Low s) = 0) →
        ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 2 v = w v)) ∧
    (a 3 ≠ 0 → a 1 = -a 3 → a 4 = -a 3 →
      let ell1 : Fin 15 → K := ![0, 0, 0, -a 2 + a 3, 0, -g 0, g 0, -g 0, 0, -g 3, 0, 0, 1, -1, 1]
      let ell3 : Fin 15 → K := ![0, 0, -a 2 + a 3, 0, 0, 0, -g 0, -g 3, 0, g 3, -g 3, 1, -1, 1, 0]
      (∀ η : Vertex 5 → K, ∑ s : Fin 15, ell1 s * tauUp Q b η 1 (v4Low s) = 0) ∧
      (∀ w : Vertex 4 → K, (∑ s : Fin 15, ell1 s * w (v4Low s) = 0) →
        ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 1 v = w v) ∧
      (∀ η : Vertex 5 → K, ∑ s : Fin 15, ell3 s * tauUp Q b η 3 (v4Low s) = 0) ∧
      (∀ w : Vertex 4 → K, (∑ s : Fin 15, ell3 s * w (v4Low s) = 0) →
        ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η 3 v = w v))) := by
  set G : Fin 5 → Fin 15 → K := fun _ ↦ cagVec 0 a g
  have hG : ∀ η m, restrictV4 (tauUp Q b η m) = tauMat G m *ᵥ restrictV5 η :=
    tauUp_eq_tauMat_of_hW123 (R := Q) (b := b) (c := 0) (a := a) (g := g)
      (fun η i q ↦ by simpa [cagVec] using hW23 η i q)
  have hvan_of_cols (m : Fin 5) (ell : Fin 15 → K)
      (hcols : ∀ col : Fin 26, ∑ r : Fin 15, ell r * tauMat G m r col = 0) :
      ∀ η : Vertex 5 → K, ∑ s : Fin 15, ell s * tauUp Q b η m (v4Low s) = 0 := fun η ↦ by
    have h1 : ∀ s : Fin 15, tauUp Q b η m (v4Low s) = (tauMat G m *ᵥ restrictV5 η) s :=
      fun s ↦ congrFun (hG η m) s
    simp_rw [h1, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun col _ ↦ ?_
    have h2 : ∑ s : Fin 15, ell s * (tauMat G m s col * restrictV5 η col) =
        (∑ s : Fin 15, ell s * tauMat G m s col) * restrictV5 η col := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ ↦ by ring
    rw [h2, hcols col, zero_mul]
  -- Universal preimage builder from `ell` vanishing + `ell ⟨q_dep + 11, _⟩ ≠ 0` + solving the other 3 `W₃` rows!
  have him_of_3rows (m : Fin 5) (ell : Fin 15 → K)
      (hvan : ∀ η : Vertex 5 → K, ∑ s : Fin 15, ell s * tauUp Q b η m (v4Low s) = 0)
      (q_dep : Fin 4) (hq_ne : ell ⟨q_dep.1 + 11, by omega⟩ ≠ 0)
      (hsolve : ∀ (w_rem : Fin 4 → K), ∃ x_hi : Fin 26 → K,
        (∀ r : Fin 11, x_hi (tauLowCol m r) = 0) ∧
        (∀ q : Fin 4, q ≠ q_dep → (tauMat G m *ᵥ x_hi) ⟨q.1 + 11, by omega⟩ = w_rem q)) :
      ∀ w : Vertex 4 → K, (∑ s : Fin 15, ell s * w (v4Low s) = 0) →
        ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η m v = w v := by
    intro w hw_ker
    let x_low : Fin 26 → K := ∑ r : Fin 11, w (v4Low ⟨r.1, by omega⟩) • Pi.single (tauLowCol m r) 1
    let w_rem : Fin 4 → K := fun q ↦ w (lagW3 q) - (tauMat G m *ᵥ x_low) ⟨q.1 + 11, by omega⟩
    obtain ⟨x_hi, hhi_low, hhi_w3⟩ := hsolve w_rem
    let x : Fin 26 → K := x_low + x_hi
    let η : Vertex 5 → K := fun u ↦ (v5InitIdx u).elim 0 x
    have hres : restrictV5 η = x := by
      ext c; simp only [restrictV5, η, v5InitIdx_v5Init, Option.elim_some]
    have hlow (r : Fin 11) : tauUp Q b η m (v4Low ⟨r.1, by omega⟩) = w (v4Low ⟨r.1, by omega⟩) := by
      have h1 := congrFun (hG η m) ⟨r.1, by omega⟩
      rw [restrictV4, hres, tauMat_mulVec_lt11] at h1
      rw [h1]; dsimp only [x, x_low]; rw [Pi.add_apply, hhi_low r, add_zero, Finset.sum_apply, Finset.sum_eq_single r]
      · simp
      · intro r' _ hr'; simp [Pi.single_eq_of_ne (fun h' ↦ hr' (tauLowCol_injective m h'.symm))]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have hw3_ne (q : Fin 4) (hq : q ≠ q_dep) : tauUp Q b η m (lagW3 q) = w (lagW3 q) := by
      have h1 := congrFun (hG η m) ⟨q.1 + 11, by omega⟩
      rw [restrictV4, v4Low_lagW3, hres, Matrix.mulVec_add, Pi.add_apply, hhi_w3 q hq] at h1
      dsimp only [w_rem] at h1; linear_combination h1
    have hw3_dep : tauUp Q b η m (lagW3 q_dep) = w (lagW3 q_dep) := by
      have hdiff : ∑ s : Fin 15, ell s * (tauUp Q b η m (v4Low s) - w (v4Low s)) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, hvan η, hw_ker, sub_self]
      rw [Finset.sum_eq_single ⟨q_dep.1 + 11, by omega⟩] at hdiff
      · rw [v4Low_lagW3] at hdiff; exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hq_ne)
      · intro s _ hs
        by_cases hlt : s.1 < 11
        · rw [show s = ⟨(⟨s.1, hlt⟩ : Fin 11).1, by omega⟩ from Fin.ext rfl, hlow ⟨s.1, hlt⟩, sub_self, mul_zero]
        · let q : Fin 4 := ⟨s.1 - 11, by omega⟩
          have hsq : s = ⟨q.1 + 11, by omega⟩ := Fin.ext (by dsimp only [q]; omega)
          have hqne : q ≠ q_dep := fun h' ↦ hs (hsq.trans (Fin.ext (by simp [h'])))
          rw [hsq, v4Low_lagW3, hw3_ne q hqne, sub_self, mul_zero]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    refine ⟨η, fun v hv ↦ ?_⟩
    obtain ⟨s, rfl⟩ := (by decide : ∀ v' : Vertex 4, v' ≠ top4V → ∃ s : Fin 15, v4Low s = v') v hv
    by_cases hlt : s.1 < 11
    · exact hlow ⟨s.1, hlt⟩
    · let q : Fin 4 := ⟨s.1 - 11, by omega⟩
      have hsq : s = ⟨q.1 + 11, by omega⟩ := Fin.ext (by dsimp only [q]; omega)
      rw [hsq, v4Low_lagW3]
      by_cases hq : q = q_dep
      · exact hq ▸ hw3_dep
      · exact hw3_ne q hq
  refine ⟨?_, ?_, ?_⟩
  · -- **A1 (`Face 2`, `a 3 = 0, a 1 ≠ 0, a 4 ≠ 0`):**
    intro ha3 ha1 ha4
    let ell : Fin 15 → K := fun s ↦
      if s = 1 then -a 4 else if s = 2 then -a 2 else if s = 3 then a 1 * a 2 / a 4
      else if s = 4 then a 1 ^ 2 / a 4 else if s = 5 then a 1 * g 0 / a 4
      else if s = 7 then (a 1 * g 3 - a 4 * g 0) / a 4 else if s = 10 then -g 3
      else if s = 11 then -(a 1 / a 4) else if s = 14 then 1 else 0
    have hvan : ∀ η : Vertex 5 → K, ∑ s : Fin 15, ell s * tauUp Q b η 2 (v4Low s) = 0 :=
      hvan_of_cols 2 ell (forall_col_zero_of_specs ell (cagVec 0 a g) 2 colSpecs03_2 colSpecs03_2_ok (by
        simp only [colSpecs03_2, List.Forall, evalCol03, ell, cagVec, Pi.zero_apply,
          Fin.reduceEq, ↓reduceIte, hg1, hg2, ha0, ha5, ha3, mul_zero, zero_mul, add_zero, zero_add,
          mul_one, one_mul, true_and, and_true]
        repeat' constructor
        all_goals first | trivial | (field_simp [ha4]; ring)))
    refine ⟨hvan, him_of_3rows 2 ell hvan 3 (by simp [ell]) fun w_rem ↦ ?_⟩
    let x_hi : Fin 26 → K :=
      (w_rem 2 / a 1) • Pi.single (tauW3Col 2 6) 1 +
      (w_rem 0 / a 4) • Pi.single (tauW3Col 2 7) 1 +
      (w_rem 1 / a 4) • Pi.single (tauW3Col 2 9) 1
    refine ⟨x_hi, fun r ↦ by
      simp only [x_hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne (tauLowCol_ne_tauW3Col 2 r _), mul_zero, add_zero], fun q hq ↦ ?_⟩
    simp only [x_hi, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      G, tauMat_mulVec_single_w3]
    rcases (by decide : ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3) q with rfl | rfl | rfl | rfl
    · rw [show tauW3Src ((2 : Fin 5).succAbove 0) (tauW3Col 2 6) = some 8 by decide,
          show tauW3Src ((2 : Fin 5).succAbove 0) (tauW3Col 2 7) = some 9 by decide,
          show tauW3Src ((2 : Fin 5).succAbove 0) (tauW3Col 2 9) = none by decide]
      simp only [Option.elim, cagVec, ha3]; field_simp [ha4]; ring
    · rw [show tauW3Src ((2 : Fin 5).succAbove 1) (tauW3Col 2 6) = none by decide,
          show tauW3Src ((2 : Fin 5).succAbove 1) (tauW3Col 2 7) = none by decide,
          show tauW3Src ((2 : Fin 5).succAbove 1) (tauW3Col 2 9) = some 9 by decide]
      simp only [Option.elim, cagVec]; field_simp [ha4]; ring
    · rw [show tauW3Src ((2 : Fin 5).succAbove 2) (tauW3Col 2 6) = some 6 by decide,
          show tauW3Src ((2 : Fin 5).succAbove 2) (tauW3Col 2 7) = none by decide,
          show tauW3Src ((2 : Fin 5).succAbove 2) (tauW3Col 2 9) = none by decide]
      simp only [Option.elim, cagVec]; field_simp [ha1]; ring
    · exact absurd rfl hq
  · -- **B1 (`Face 2`, `a 1 = 0, a 4 = 0, a 3 ≠ 0`):**
    intro ha1 ha4 ha3
    let ell : Fin 15 → K := fun s ↦
      if s = 2 then -a 2 else if s = 3 then a 2 else if s = 5 then g 0 else if s = 6 then -g 0
      else if s = 9 then g 3 else if s = 10 then -g 3 else if s = 12 then -1
      else if s = 13 then 1 else 0
    have hvan : ∀ η : Vertex 5 → K, ∑ s : Fin 15, ell s * tauUp Q b η 2 (v4Low s) = 0 :=
      hvan_of_cols 2 ell (forall_col_zero_of_specs ell (cagVec 0 a g) 2 colSpecs03_2 colSpecs03_2_ok (by
        simp only [colSpecs03_2, List.Forall, evalCol03, ell, cagVec, Pi.zero_apply,
          Fin.reduceEq, ↓reduceIte, hg1, hg2, ha0, ha5, ha1, ha4, mul_zero, zero_mul, add_zero, zero_add,
          mul_one, one_mul, true_and, and_true]
        repeat' constructor
        all_goals first | trivial | ring))
    refine ⟨hvan, him_of_3rows 2 ell hvan 2 (by simp [ell]) fun w_rem ↦ ?_⟩
    let x_hi : Fin 26 → K :=
      (w_rem 0 / a 3) • Pi.single (tauW3Col 2 6) 1 +
      (w_rem 1 / a 3) • Pi.single (tauW3Col 2 8) 1 +
      (w_rem 3 / a 3) • Pi.single (tauW3Col 2 9) 1
    refine ⟨x_hi, fun r ↦ by
      simp only [x_hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne (tauLowCol_ne_tauW3Col 2 r _), mul_zero, add_zero], fun q hq ↦ ?_⟩
    simp only [x_hi, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      G, tauMat_mulVec_single_w3]
    rcases (by decide : ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3) q with rfl | rfl | rfl | rfl
    · rw [show tauW3Src ((2 : Fin 5).succAbove 0) (tauW3Col 2 6) = some 8 by decide,
          show tauW3Src ((2 : Fin 5).succAbove 0) (tauW3Col 2 8) = none by decide,
          show tauW3Src ((2 : Fin 5).succAbove 0) (tauW3Col 2 9) = none by decide]
      simp only [Option.elim, cagVec]; field_simp [ha3]; ring
    · rw [show tauW3Src ((2 : Fin 5).succAbove 1) (tauW3Col 2 6) = none by decide,
          show tauW3Src ((2 : Fin 5).succAbove 1) (tauW3Col 2 8) = some 8 by decide,
          show tauW3Src ((2 : Fin 5).succAbove 1) (tauW3Col 2 9) = some 9 by decide]
      simp only [Option.elim, cagVec, ha4]; field_simp [ha3]; ring
    · exact absurd rfl hq
    · rw [show tauW3Src ((2 : Fin 5).succAbove 3) (tauW3Col 2 6) = none by decide,
          show tauW3Src ((2 : Fin 5).succAbove 3) (tauW3Col 2 8) = none by decide,
          show tauW3Src ((2 : Fin 5).succAbove 3) (tauW3Col 2 9) = some 8 by decide]
      simp only [Option.elim, cagVec]; field_simp [ha3]; ring
  · -- **B4 (`Face 1` and `Face 3`, `a 3 ≠ 0, a 1 = -a 3, a 4 = -a 3`):**
    intro ha3 ha1 ha4
    let ell1 : Fin 15 → K := fun s ↦
      if s = 3 then -a 2 + a 3 else if s = 5 then -g 0 else if s = 6 then g 0 else if s = 7 then -g 0
      else if s = 9 then -g 3 else if s = 12 then 1 else if s = 13 then -1 else if s = 14 then 1 else 0
    let ell3 : Fin 15 → K := fun s ↦
      if s = 2 then -a 2 + a 3 else if s = 6 then -g 0 else if s = 7 then -g 3 else if s = 9 then g 3
      else if s = 10 then -g 3 else if s = 11 then 1 else if s = 12 then -1 else if s = 13 then 1 else 0
    have hvan1 : ∀ η : Vertex 5 → K, ∑ s : Fin 15, ell1 s * tauUp Q b η 1 (v4Low s) = 0 :=
      hvan_of_cols 1 ell1 (forall_col_zero_of_specs ell1 (cagVec 0 a g) 1 colSpecs03_1 colSpecs03_1_ok (by
        simp only [colSpecs03_1, List.Forall, evalCol03, ell1, cagVec, Pi.zero_apply,
          Fin.reduceEq, ↓reduceIte, hg1, hg2, ha0, ha5, ha1, ha4, mul_zero, zero_mul, add_zero, zero_add,
          mul_one, one_mul, true_and, and_true]
        repeat' constructor
        all_goals first | trivial | ring))
    have hvan3 : ∀ η : Vertex 5 → K, ∑ s : Fin 15, ell3 s * tauUp Q b η 3 (v4Low s) = 0 :=
      hvan_of_cols 3 ell3 (forall_col_zero_of_specs ell3 (cagVec 0 a g) 3 colSpecs03_3 colSpecs03_3_ok (by
        simp only [colSpecs03_3, List.Forall, evalCol03, ell3, cagVec, Pi.zero_apply,
          Fin.reduceEq, ↓reduceIte, hg1, hg2, ha0, ha5, ha1, ha4, mul_zero, zero_mul, add_zero, zero_add,
          mul_one, one_mul, true_and, and_true]
        repeat' constructor
        all_goals first | trivial | ring))
    refine ⟨hvan1, him_of_3rows 1 ell1 hvan1 3 (by simp [ell1]) fun w_rem ↦ ?_,
      hvan3, him_of_3rows 3 ell3 hvan3 0 (by simp [ell3]) fun w_rem ↦ ?_⟩
    · let x_hi : Fin 26 → K :=
        (-(w_rem 0 / a 3)) • Pi.single (tauW3Col 1 6) 1 +
        (w_rem 2 / a 3) • Pi.single (tauW3Col 1 8) 1 +
        ((w_rem 2 - w_rem 1) / a 3) • Pi.single (tauW3Col 1 9) 1
      refine ⟨x_hi, fun r ↦ by
        simp only [x_hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_of_ne (tauLowCol_ne_tauW3Col 1 r _), mul_zero, add_zero], fun q hq ↦ ?_⟩
      simp only [x_hi, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        G, tauMat_mulVec_single_w3]
      rcases (by decide : ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3) q with rfl | rfl | rfl | rfl
      · rw [show tauW3Src ((1 : Fin 5).succAbove 0) (tauW3Col 1 6) = some 6 by decide,
            show tauW3Src ((1 : Fin 5).succAbove 0) (tauW3Col 1 8) = none by decide,
            show tauW3Src ((1 : Fin 5).succAbove 0) (tauW3Col 1 9) = none by decide]
        simp only [Option.elim, cagVec, ha1]; field_simp [ha3]; ring
      · rw [show tauW3Src ((1 : Fin 5).succAbove 1) (tauW3Col 1 6) = none by decide,
            show tauW3Src ((1 : Fin 5).succAbove 1) (tauW3Col 1 8) = some 8 by decide,
            show tauW3Src ((1 : Fin 5).succAbove 1) (tauW3Col 1 9) = some 9 by decide]
        simp only [Option.elim, cagVec, ha4]; field_simp [ha3]; ring
      · rw [show tauW3Src ((1 : Fin 5).succAbove 2) (tauW3Col 1 6) = some 5 by decide,
            show tauW3Src ((1 : Fin 5).succAbove 2) (tauW3Col 1 8) = some 8 by decide,
            show tauW3Src ((1 : Fin 5).succAbove 2) (tauW3Col 1 9) = none by decide]
        simp only [Option.elim, cagVec, ha0]; field_simp [ha3]; ring
      · exact absurd rfl hq
    · let x_hi : Fin 26 → K :=
        (-(w_rem 1 / a 3)) • Pi.single (tauW3Col 3 5) 1 +
        (-(w_rem 2 / a 3)) • Pi.single (tauW3Col 3 6) 1 +
        (-(w_rem 3 / a 3)) • Pi.single (tauW3Col 3 9) 1
      refine ⟨x_hi, fun r ↦ by
        simp only [x_hi, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_eq_of_ne (tauLowCol_ne_tauW3Col 3 r _), mul_zero, add_zero], fun q hq ↦ ?_⟩
      simp only [x_hi, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        G, tauMat_mulVec_single_w3]
      rcases (by decide : ∀ q' : Fin 4, q' = 0 ∨ q' = 1 ∨ q' = 2 ∨ q' = 3) q with rfl | rfl | rfl | rfl
      · exact absurd rfl hq
      · rw [show tauW3Src ((3 : Fin 5).succAbove 1) (tauW3Col 3 5) = some 6 by decide,
            show tauW3Src ((3 : Fin 5).succAbove 1) (tauW3Col 3 6) = none by decide,
            show tauW3Src ((3 : Fin 5).succAbove 1) (tauW3Col 3 9) = some 10 by decide]
        simp only [Option.elim, cagVec, ha1, ha5]; field_simp [ha3]; ring
      · rw [show tauW3Src ((3 : Fin 5).succAbove 2) (tauW3Col 3 5) = none by decide,
            show tauW3Src ((3 : Fin 5).succAbove 2) (tauW3Col 3 6) = some 6 by decide,
            show tauW3Src ((3 : Fin 5).succAbove 2) (tauW3Col 3 9) = none by decide]
        simp only [Option.elim, cagVec, ha1]; field_simp [ha3]; ring
      · rw [show tauW3Src ((3 : Fin 5).succAbove 3) (tauW3Col 3 5) = none by decide,
            show tauW3Src ((3 : Fin 5).succAbove 3) (tauW3Col 3 6) = none by decide,
            show tauW3Src ((3 : Fin 5).succAbove 3) (tauW3Col 3 9) = some 9 by decide]
        simp only [Option.elim, cagVec, ha4]; field_simp [ha3]; ring

/-- Equal-pole residue companion to `codim1_upgrade_polePath_all_r_ge_2`: when `ell` has at most
two nonzero `W₃`-entries `q₁ ≠ q₂` AND their pole linear forms coincide at `η`, then at any `η`
with `G(τ_i) ≠ 0`, `G₀(τ_m) ≠ 0`, `W_{i,m}(H', L') ≠ 0`, the sum of the two `D_r` residues vanishes:
`ell(q₁+11) * Dr(lowEta η (m.succAbove q₁)) + ell(q₂+11) * Dr(lowEta η (m.succAbove q₂)) = 0`
(for ALL `r ≥ 2`, via partial fractions in `t`). -/
private theorem codim1_two_w3_equal_pole_rel_r_ge_2 [Infinite K]
    {R : MvPolynomial (Vertex 4) K} (hMAR : IsMultiAffine R) (hcons : Consistent5 (polyFn R))
    (hΔR : allDegDisc R = 0) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha R) ≠ 0) (hAx : eval x (allDegA R) ≠ 0)
    (hW0R : wronskian0 R = 0) (hA1R : clearedA1 R = 0) (hB1R : clearedB1 R = 0)
    (hvanQ_pole : ∀ v : Vertex 4, eval (poleW0 R x) (pderiv v R) = 0)
    {r : ℕ} (hr2 : 2 ≤ r)
    (hDr_van : ∀ n < r, homogPartBT n (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) = 0)
    {c : K} {k a_ord : ℕ} (hk1 : 1 ≤ k) (ha1 : 1 ≤ a_ord)
    (hk_lt : ∀ n < k, homogPartBT n (shiftPolyBT (oneStepProfY R x 0) (topAt c R)) = 0)
    (ha_lt : ∀ n < a_ord, homogPartBT n (shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R)) = 0)
    (hinf_tau : ∀ (η' : Vertex 5 → K) (m' : Fin 5),
      (fun v ↦ PowerSeries.coeff 1 (infUpSer R x (etaSer η') m' 0 v -
        PowerSeries.C (oneStepProfY R x 0 v))) = tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η' m')
    {G G₀ H' L' : MvPolynomial (Vertex 4) K}
    (hG_MA : ∀ v, G.degreeOf v ≤ 1) (hG0_MA : ∀ v, G₀.degreeOf v ≤ 1)
    (hH'_MA : ∀ v, H'.degreeOf v ≤ 1) (hL'_MA : ∀ v, L'.degreeOf v ≤ 1)
    (hH_eq : homogPartBT k (shiftPolyBT (oneStepProfY R x 0) (topAt c R)) = G * H')
    (hL_eq : homogPartBT a_ord (shiftPolyBT (oneStepProfY R x 0) (pderiv top4V R)) = G * L')
    {i m : Fin 5} (ell : Fin 15 → K)
    (hG_fac : G = (∑ s : Fin 15, C (ell s) * X (v4Low s)) * G₀)
    (hell_van : ∀ η : Vertex 5 → K, ∑ s : Fin 15, ell s * tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η m (v4Low s) = 0)
    {q₁ q₂ : Fin 4} (hq12 : q₁ ≠ q₂)
    (hother : ∀ q : Fin 4, q ≠ q₁ → q ≠ q₂ → ell ⟨q.1 + 11, by omega⟩ = 0)
    {η : Vertex 5 → K}
    (hpole_eq : poleCForm R (xShift0 R x 0) (m.succAbove q₁) η = poleCForm R (xShift0 R x 0) (m.succAbove q₂) η)
    (hGi_η : eval (tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η i) G ≠ 0)
    (hGm_η : eval (tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η m) G = 0)
    (hG0m_η : eval (tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η m) G₀ ≠ 0)
    (hW_η : eval (tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η i) H' *
        eval (tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η m) L' -
      eval (tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η m) H' *
        eval (tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η i) L' ≠ 0) :
    ell ⟨q₁.1 + 11, by omega⟩ *
        eval (lowEta η (m.succAbove q₁)) (homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))) +
      ell ⟨q₂.1 + 11, by omega⟩ *
        eval (lowEta η (m.succAbove q₂)) (homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))) = 0 := by
  classical
  set α := eval (midTriple x) (allDegAlpha R)
  set x_pole := xShift0 R x 0
  set U := oneStepProfY R x 0
  set b := layB (x 0) (x 1) (x 2) (x 3)
  set Dr := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))
  set H := homogPartBT k (shiftPolyBT U (topAt c R))
  set L := homogPartBT a_ord (shiftPolyBT U (pderiv top4V R))
  let ellPoly : MvPolynomial (Vertex 4) K := ∑ s : Fin 15, C (ell s) * X (v4Low s)
  let p_f (q : Fin 4) : K := poleCForm R x_pole (m.succAbove q) η
  rcases (show r = 2 ∨ 3 ≤ r by omega) with rfl | hr3
  · let mkPolyF (F : MvPolynomial (Vertex 4) K) (m' : Fin 5) : Polynomial K :=
      ∑ s ∈ F.support, Polynomial.C (F.coeff s) *
        (∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v ≠ 3),
          Polynomial.C (tauUp R b η m' v ^ s v)) *
        (∏ q : Fin 4,
          if s (lagW3 q) = 0 then
            Polynomial.C α * Polynomial.X + Polynomial.C (poleCForm R x_pole (m'.succAbove q) η)
          else
            Polynomial.C (tauUp R b η m' (lagW3 q)) *
              (Polynomial.C α * Polynomial.X + Polynomial.C (poleCForm R x_pole (m'.succAbove q) η)) -
            Polynomial.C (MvPolynomial.eval (lowEta η (m'.succAbove q)) Dr / α))
    have hPF_eval (F : MvPolynomial (Vertex 4) K) (hF_MA : ∀ v, F.degreeOf v ≤ 1) (m' : Fin 5) (t : K)
        (ht_good : ∀ m'' : Fin 5, α * t + poleCForm R x_pole m'' η ≠ 0) :
        let v_t : Vertex 4 → K := fun v ↦
          tauUp R b η m' v +
            if Cube.weight v = 3 then
              -(eval (lowEta η (missCoord (Fin.insertNth m' true v))) Dr /
                (α * (α * t + poleCForm R x_pole (missCoord (Fin.insertNth m' true v)) η)))
            else 0
        (mkPolyF F m').eval t =
          (∏ q : Fin 4, (α * t + poleCForm R x_pole (m'.succAbove q) η)) * eval v_t F := by
      intro v_t
      rw [eval_eq', Finset.mul_sum]; simp only [mkPolyF, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hpart : (∏ v : Vertex 4, v_t v ^ s v) =
          (∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v ≠ 3), v_t v ^ s v) *
          (∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3), v_t v ^ s v) := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : Vertex 4 ↦ Cube.weight v ≠ 3)]
        simp only [not_not]
      rw [hpart]
      have hnonw3 : ∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v ≠ 3), v_t v ^ s v =
          ∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v ≠ 3), tauUp R b η m' v ^ s v := by
        refine Finset.prod_congr rfl fun v hv ↦ ?_
        dsimp only [v_t]; rw [ite_eq_right (Finset.mem_filter.mp hv).2, add_zero]
      have hw3_set : Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 3) = Finset.univ.image lagW3 := by decide
      rw [hnonw3, hw3_set, Finset.prod_image (fun a _ b _ h ↦ lagW3_injective h)]
      have hprod_q :
          (∏ q : Fin 4, (α * t + poleCForm R x_pole (m'.succAbove q) η)) *
            (∏ q : Fin 4, v_t (lagW3 q) ^ s (lagW3 q)) =
          ∏ q : Fin 4, Polynomial.eval t
            (if s (lagW3 q) = 0 then
              Polynomial.C α * Polynomial.X + Polynomial.C (poleCForm R x_pole (m'.succAbove q) η)
            else
              Polynomial.C (tauUp R b η m' (lagW3 q)) *
                (Polynomial.C α * Polynomial.X + Polynomial.C (poleCForm R x_pole (m'.succAbove q) η)) -
              Polynomial.C (MvPolynomial.eval (lowEta η (m'.succAbove q)) Dr / α)) := by
        rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun q _ ↦ ?_
        have hsle : s (lagW3 q) ≤ 1 := (MvPolynomial.monomial_le_degreeOf (lagW3 q) hs).trans (hF_MA _)
        by_cases hsq : s (lagW3 q) = 0
        · rw [ite_eq_left hsq, hsq, pow_zero, mul_one]; simp
        · have hs1 : s (lagW3 q) = 1 := by omega
          rw [ite_eq_right hsq, hs1, pow_one]
          have hw3q : Cube.weight (lagW3 q) = 3 := (by decide : ∀ q' : Fin 4, Cube.weight (lagW3 q') = 3) q
          have hmiss : missCoord (Fin.insertNth m' true (lagW3 q)) = m'.succAbove q := missCoord_ins_lagW3_s14 m' q
          dsimp only [v_t]; rw [ite_eq_left hw3q, hmiss]
          simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
          have hden := ht_good (m'.succAbove q); field_simp [hαx, hden]; ring
      rw [← hprod_q]; ring
    have hPF_deg_c4 (F : MvPolynomial (Vertex 4) K) (hF_MA : ∀ v, F.degreeOf v ≤ 1) (m' : Fin 5) :
        (mkPolyF F m').natDegree ≤ 4 ∧ (mkPolyF F m').coeff 4 = α ^ 4 * eval (tauUp R b η m') F := by
      have hfac (s : Vertex 4 →₀ ℕ) (hs : s ∈ F.support) :
          let Qs : Polynomial K := ∏ q : Fin 4,
            if s (lagW3 q) = 0 then
              Polynomial.C α * Polynomial.X + Polynomial.C (poleCForm R x_pole (m'.succAbove q) η)
            else
              Polynomial.C (tauUp R b η m' (lagW3 q)) *
                (Polynomial.C α * Polynomial.X + Polynomial.C (poleCForm R x_pole (m'.succAbove q) η)) -
              Polynomial.C (MvPolynomial.eval (lowEta η (m'.succAbove q)) Dr / α)
          Qs.natDegree ≤ 4 ∧ Qs.coeff 4 = α ^ 4 * ∏ q : Fin 4, tauUp R b η m' (lagW3 q) ^ s (lagW3 q) := by
        intro Qs
        let A (q : Fin 4) : K := α * tauUp R b η m' (lagW3 q) ^ s (lagW3 q)
        let B (q : Fin 4) : K :=
          if s (lagW3 q) = 0 then poleCForm R x_pole (m'.succAbove q) η
          else tauUp R b η m' (lagW3 q) * poleCForm R x_pole (m'.succAbove q) η - MvPolynomial.eval (lowEta η (m'.succAbove q)) Dr / α
        have heq_f (q : Fin 4) :
            (if s (lagW3 q) = 0 then
              Polynomial.C α * Polynomial.X + Polynomial.C (poleCForm R x_pole (m'.succAbove q) η)
            else
              Polynomial.C (tauUp R b η m' (lagW3 q)) *
                (Polynomial.C α * Polynomial.X + Polynomial.C (poleCForm R x_pole (m'.succAbove q) η)) -
              Polynomial.C (MvPolynomial.eval (lowEta η (m'.succAbove q)) Dr / α)) =
            Polynomial.C (A q) * Polynomial.X + Polynomial.C (B q) := by
          have hsle : s (lagW3 q) ≤ 1 := (MvPolynomial.monomial_le_degreeOf (lagW3 q) hs).trans (hF_MA _)
          by_cases hsq : s (lagW3 q) = 0
          · rw [ite_eq_left hsq]; simp only [A, B, hsq, pow_zero, mul_one, ↓reduceIte]
          · have hs1 : s (lagW3 q) = 1 := by omega
            rw [ite_eq_right hsq]; dsimp only [A, B]; rw [ite_eq_right hsq, hs1, pow_one]
            simp only [map_sub, map_mul]; ring
        have hQs : Qs = Polynomial.C (A 0 * A 1 * A 2 * A 3) * Polynomial.X ^ 4 +
            Polynomial.C (A 0 * A 1 * A 2 * B 3 + A 0 * A 1 * B 2 * A 3 + A 0 * B 1 * A 2 * A 3 + B 0 * A 1 * A 2 * A 3) * Polynomial.X ^ 3 +
            Polynomial.C (A 0 * A 1 * B 2 * B 3 + A 0 * B 1 * A 2 * B 3 + A 0 * B 1 * B 2 * A 3 +
              B 0 * A 1 * A 2 * B 3 + B 0 * A 1 * B 2 * A 3 + B 0 * B 1 * A 2 * A 3) * Polynomial.X ^ 2 +
            Polynomial.C (A 0 * B 1 * B 2 * B 3 + B 0 * A 1 * B 2 * B 3 + B 0 * B 1 * A 2 * B 3 + B 0 * B 1 * B 2 * A 3) * Polynomial.X +
            Polynomial.C (B 0 * B 1 * B 2 * B 3) := by
          dsimp only [Qs]; simp_rw [heq_f]; rw [Fin.prod_univ_four]; simp only [map_add, map_mul]; ring
        constructor
        · rw [hQs]
          refine (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le
            ((Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le
              ((Polynomial.natDegree_C_mul_X_pow_le _ 4).trans (by omega))
              ((Polynomial.natDegree_C_mul_X_pow_le _ 3).trans (by omega))))
              ((Polynomial.natDegree_C_mul_X_pow_le _ 2).trans (by omega))))
            ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le.trans (by omega)))))
            (by rw [Polynomial.natDegree_C]; omega))
        · rw [hQs]
          simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
          simp only [↓reduceIte, show (4 : ℕ) ≠ 3 by decide, show (4 : ℕ) ≠ 2 by decide,
            show (4 : ℕ) ≠ 1 by decide, show (4 : ℕ) ≠ 0 by decide, add_zero]
          rw [Fin.prod_univ_four]; dsimp only [A]; ring
      constructor
      · refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s hs ↦ ?_)
        dsimp only [Function.comp_apply]
        rw [← map_prod, ← map_mul]
        exact (Polynomial.natDegree_C_mul_le _ _).trans (hfac s hs).1
      · rw [eval_eq', Finset.mul_sum]; simp only [mkPolyF, Polynomial.finsetSum_coeff]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [← map_prod, ← map_mul, Polynomial.coeff_C_mul, (hfac s hs).2]
        have hpart : (∏ v : Vertex 4, tauUp R b η m' v ^ s v) =
            (∏ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v ≠ 3), tauUp R b η m' v ^ s v) *
            (∏ q : Fin 4, tauUp R b η m' (lagW3 q) ^ s (lagW3 q)) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun v : Vertex 4 ↦ Cube.weight v ≠ 3)]
          congr 1
          have hset : Finset.univ.filter (fun v : Vertex 4 ↦ ¬ Cube.weight v ≠ 3) = Finset.univ.image lagW3 := by decide
          rw [hset, Finset.prod_image (fun a _ b _ h ↦ lagW3_injective h)]
        rw [hpart]; ring
    have hPGi_ne : mkPolyF G i ≠ 0 := fun h0 ↦ by
      have h4 := (hPF_deg_c4 G hG_MA i).2; rw [h0, Polynomial.coeff_zero] at h4
      exact mul_ne_zero (pow_ne_zero 4 hαx) hGi_η h4.symm
    have hPG0m_ne : mkPolyF G₀ m ≠ 0 := fun h0 ↦ by
      have h4 := (hPF_deg_c4 G₀ hG0_MA m).2; rw [h0, Polynomial.coeff_zero] at h4
      exact mul_ne_zero (pow_ne_zero 4 hαx) hG0m_η h4.symm
    let mkPolyW : Polynomial K := mkPolyF H' i * mkPolyF L' m - mkPolyF H' m * mkPolyF L' i
    have hPW_ne : mkPolyW ≠ 0 := fun h0 ↦ by
      have hc8 := congrArg (fun P : Polynomial K ↦ P.coeff 8) h0
      rw [Polynomial.coeff_zero] at hc8
      have hprod_c8 (F1 F2 : MvPolynomial (Vertex 4) K) (h1 : ∀ v, F1.degreeOf v ≤ 1) (h2 : ∀ v, F2.degreeOf v ≤ 1)
          (m1 m2 : Fin 5) : (mkPolyF F1 m1 * mkPolyF F2 m2).coeff 8 =
            α ^ 8 * (eval (tauUp R b η m1) F1 * eval (tauUp R b η m2) F2) := by
        rw [Polynomial.coeff_mul, Finset.sum_eq_single (4, 4)]
        · rw [(hPF_deg_c4 F1 h1 m1).2, (hPF_deg_c4 F2 h2 m2).2]; ring
        · intro p hp hne
          have hadd := Finset.mem_antidiagonal.mp hp
          by_cases hp1 : 4 < p.1
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hPF_deg_c4 F1 h1 m1).1 hp1), zero_mul]
          · have hp2 : 4 < p.2 := by by_contra hle; exact hne (Prod.ext (by omega) (by omega))
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hPF_deg_c4 F2 h2 m2).1 hp2), mul_zero]
        · intro hnot; exact absurd (Finset.mem_antidiagonal.mpr (rfl : 4 + 4 = 8)) hnot
      simp only [mkPolyW, Polynomial.coeff_sub, hprod_c8 H' L' hH'_MA hL'_MA i m, hprod_c8 H' L' hH'_MA hL'_MA m i] at hc8
      have h8 : α ^ 8 * (eval (tauUp R b η i) H' * eval (tauUp R b η m) L' -
          eval (tauUp R b η m) H' * eval (tauUp R b η i) L') = 0 := by linear_combination hc8
      exact mul_ne_zero (pow_ne_zero 8 hαx) hW_η h8
    let B_all : Finset K :=
      (mkPolyF G i).roots.toFinset ∪ (mkPolyF G₀ m).roots.toFinset ∪ mkPolyW.roots.toFinset ∪
      (Finset.univ : Finset (Fin 5)).image (fun m'' ↦ -poleCForm R x_pole m'' η / α)
    obtain ⟨t, htB⟩ := Infinite.exists_notMem_finset B_all
    have ht_good : ∀ m'' : Fin 5, α * t + poleCForm R x_pole m'' η ≠ 0 := fun m'' hm0 ↦
      htB (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨m'', Finset.mem_univ m'', by field_simp [hαx]; linear_combination -hm0⟩))
    have hev_HL := polePath_eval_pair_r2 hMAR hcons hΔR hαx hAx hW0R hA1R hB1R hvanQ_pole hDr_van
      hk_lt ha_lt hinf_tau i m η t ht_good
    dsimp only at hev_HL
    let v_t (m' : Fin 5) : Vertex 4 → K := fun v ↦
      tauUp R b η m' v +
        if Cube.weight v = 3 then
          -(eval (lowEta η (missCoord (Fin.insertNth m' true v))) Dr /
            (α * (α * t + poleCForm R x_pole (missCoord (Fin.insertNth m' true v)) η)))
        else 0
    have hGvi : eval (v_t i) G ≠ 0 := fun h0 ↦ by
      have hpe := hPF_eval G hG_MA i t ht_good; dsimp only at hpe; change (mkPolyF G i).eval t = _ * eval (v_t i) G at hpe
      rw [h0, mul_zero] at hpe
      exact htB (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPGi_ne).mpr hpe)))))
    have hG0vm : eval (v_t m) G₀ ≠ 0 := fun h0 ↦ by
      have hpe := hPF_eval G₀ hG0_MA m t ht_good; dsimp only at hpe; change (mkPolyF G₀ m).eval t = _ * eval (v_t m) G₀ at hpe
      rw [h0, mul_zero] at hpe
      exact htB (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPG0m_ne).mpr hpe)))))
    have hWvt : eval (v_t i) H' * eval (v_t m) L' - eval (v_t m) H' * eval (v_t i) L' ≠ 0 := fun h0 ↦ by
      have hpe : mkPolyW.eval t = 0 := by
        simp only [mkPolyW, Polynomial.eval_sub, Polynomial.eval_mul,
          hPF_eval H' hH'_MA i t ht_good, hPF_eval L' hL'_MA m t ht_good,
          hPF_eval H' hH'_MA m t ht_good, hPF_eval L' hL'_MA i t ht_good]
        linear_combination (∏ q : Fin 4, (α * t + poleCForm R x_pole (i.succAbove q) η)) *
          (∏ q : Fin 4, (α * t + poleCForm R x_pole (m.succAbove q) η)) * h0
      exact htB (Finset.mem_union_left _ (Finset.mem_union_right _
        (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPW_ne).mpr hpe))))
    have hell_vt : eval (v_t m) ellPoly = 0 := by
      change eval (v_t i) H * eval (v_t m) L = eval (v_t m) H * eval (v_t i) L at hev_HL
      rw [hH_eq, hL_eq, hG_fac] at hev_HL
      simp only [map_mul] at hev_HL
      have hprod : (eval (v_t i) (ellPoly * G₀) * eval (v_t m) G₀ *
          (eval (v_t i) H' * eval (v_t m) L' - eval (v_t m) H' * eval (v_t i) L')) *
          eval (v_t m) ellPoly = 0 := by
        simp only [map_mul]; linear_combination hev_HL
      have hGvi' : eval (v_t i) (ellPoly * G₀) ≠ 0 := by rwa [← hG_fac]
      exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero (mul_ne_zero hGvi' hG0vm) hWvt)
    have hell_exp : eval (v_t m) ellPoly =
        -(α⁻¹ * ∑ q : Fin 4, (ell ⟨q.1 + 11, by omega⟩ * eval (lowEta η (m.succAbove q)) Dr) / (α * t + p_f q)) := by
      have hsum_split : eval (v_t m) ellPoly =
          (∑ s : Fin 15, ell s * tauUp R b η m (v4Low s)) +
          ∑ s : Fin 15, ell s * (if Cube.weight (v4Low s) = 3 then
            -(eval (lowEta η (missCoord (Fin.insertNth m true (v4Low s)))) Dr /
              (α * (α * t + poleCForm R x_pole (missCoord (Fin.insertNth m true (v4Low s))) η))) else 0) := by
        dsimp only [ellPoly]; rw [map_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [map_mul, eval_C, eval_X]; dsimp only [v_t]; rw [mul_add]
      rw [hsum_split, hell_van η, zero_add]
      have hsplit : ∑ s : Fin 15, ell s * (if Cube.weight (v4Low s) = 3 then
            -(eval (lowEta η (missCoord (Fin.insertNth m true (v4Low s)))) Dr /
              (α * (α * t + poleCForm R x_pole (missCoord (Fin.insertNth m true (v4Low s))) η))) else 0) =
          ∑ q : Fin 4, ell ⟨q.1 + 11, by omega⟩ *
            -(eval (lowEta η (m.succAbove q)) Dr / (α * (α * t + p_f q))) := by
        let emb4 : Fin 4 → Fin 15 := fun q ↦ ⟨q.1 + 11, by omega⟩
        have hemb_inj : Function.Injective emb4 := fun a b h ↦ Fin.ext (by
          have := congrArg Fin.val h; dsimp only [emb4] at this; omega)
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb4))]
        · rw [Finset.sum_image (fun a _ b _ h ↦ hemb_inj h)]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          dsimp only [emb4, p_f]
          rw [v4Low_lagW3 q, ite_eq_left ((by decide : ∀ q' : Fin 4, Cube.weight (lagW3 q') = 3) q),
            missCoord_ins_lagW3_s14 m q]
        · intro s _ hs_not
          have hlt11 : s.1 < 11 := by
            by_contra hge; apply hs_not
            exact Finset.mem_image.mpr ⟨⟨s.1 - 11, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only [emb4]; omega)⟩
          have hne3 : Cube.weight (v4Low s) ≠ 3 :=
            (by decide : ∀ s' : Fin 15, s'.1 < 11 → Cube.weight (v4Low s') ≠ 3) s hlt11
          rw [ite_eq_right hne3, mul_zero]
      rw [hsplit, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_; field_simp [hαx]
    rw [hell_exp, neg_eq_zero] at hell_vt
    have hsum0 := (mul_eq_zero.mp hell_vt).resolve_left (inv_ne_zero hαx)
    rw [← Finset.sum_subset (Finset.subset_univ ({q₁, q₂} : Finset (Fin 4))) (fun q _ hq ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
      rw [hother q hq.1 hq.2, zero_mul, zero_div]),
      Finset.sum_pair hq12] at hsum0
    have hpf12 : p_f q₂ = p_f q₁ := hpole_eq.symm
    rw [hpf12, ← add_div] at hsum0
    exact (div_eq_zero_iff.mp hsum0).resolve_right (ht_good (m.succAbove q₁))
  · obtain ⟨C_inf, hpf⟩ := polePath_partialFrac_raw_r_ge_3 hMAR hcons hΔR hαx hAx
      hW0R hA1R hB1R hvanQ_pole hr3 hDr_van hk1 ha1 hk_lt ha_lt hinf_tau m i η
    have hHm_η : eval (tauUp R b η m) H = 0 := by rw [hH_eq, map_mul, hGm_η, zero_mul]
    have hLm_η : eval (tauUp R b η m) L = 0 := by rw [hL_eq, map_mul, hGm_η, zero_mul]
    have hpd_ell (q : Fin 4) : pderiv (lagW3 q) ellPoly = C (ell ⟨q.1 + 11, by omega⟩) := by
      simp only [ellPoly, map_sum, pderiv_C_mul, pderiv_X]
      rw [Finset.sum_eq_single ⟨q.1 + 11, by omega⟩]
      · simp [v4Low_lagW3]
      · intro s _ hs
        rw [Pi.single_eq_of_ne (fun h' ↦ hs (v4Low_injective (h'.trans (v4Low_lagW3 q).symm))), mul_zero]
      · intro h'; exact absurd (Finset.mem_univ _) h'
    have hpd_Gm (q : Fin 4) : eval (tauUp R b η m) (pderiv (lagW3 q) G) =
        ell ⟨q.1 + 11, by omega⟩ * eval (tauUp R b η m) G₀ := by
      have hell_m0 : eval (tauUp R b η m) ellPoly = 0 := by
        simp only [ellPoly, map_sum, map_mul, eval_C, eval_X]; exact hell_van η
      rw [hG_fac, pderiv_mul, map_add, map_mul, map_mul, hell_m0, zero_mul, add_zero]
      have hpd_ell' : pderiv (lagW3 q) (∑ s : Fin 15, C (ell s) * X (v4Low s)) = C (ell ⟨q.1 + 11, by omega⟩) := hpd_ell q
      rw [hpd_ell', eval_C]
    let scal : K :=
      eval (tauUp R b η i) G * (eval (tauUp R b η i) L' * eval (tauUp R b η m) H' -
        eval (tauUp R b η i) H' * eval (tauUp R b η m) L') * eval (tauUp R b η m) G₀
    let res (q : Fin 4) : K := scal * (ell ⟨q.1 + 11, by omega⟩ * eval (lowEta η (m.succAbove q)) Dr)
    have hpf_clean (t : K) (ht : ∀ m'' : Fin 5, α * t + poleCForm R x_pole m'' η ≠ 0) :
        C_inf + ∑ q ∈ (Finset.univ : Finset (Fin 4)), res q / (α * t + p_f q) = 0 := by
      have h1 := hpf t ht
      change C_inf +
          ∑ q : Fin 4,
            (eval (tauUp R b η i) L * eval (tauUp R b η m) (pderiv (lagW3 q) H) -
              eval (tauUp R b η i) H * eval (tauUp R b η m) (pderiv (lagW3 q) L)) *
              eval (lowEta η (m.succAbove q)) Dr / (α * t + p_f q) -
          ∑ q : Fin 4,
            (eval (tauUp R b η m) L * eval (tauUp R b η i) (pderiv (lagW3 q) H) -
              eval (tauUp R b η m) H * eval (tauUp R b η i) (pderiv (lagW3 q) L)) *
              eval (lowEta η (i.succAbove q)) Dr / (α * t + poleCForm R x_pole (i.succAbove q) η) = 0 at h1
      simp only [hHm_η, hLm_η, zero_mul, sub_self, zero_div, Finset.sum_const_zero, sub_zero] at h1
      have hterm (q : Fin 4) :
          (eval (tauUp R b η i) L * eval (tauUp R b η m) (pderiv (lagW3 q) H) -
           eval (tauUp R b η i) H * eval (tauUp R b η m) (pderiv (lagW3 q) L)) *
          eval (lowEta η (m.succAbove q)) Dr = res q := by
        rw [hH_eq, hL_eq, pderiv_mul, pderiv_mul, map_add, map_add, map_mul, map_mul,
          map_mul, map_mul, map_mul, map_mul, hGm_η, hpd_Gm q]; dsimp only [res, scal]; ring
      simp_rw [hterm] at h1; exact h1
    have hres_sum0 := partialFrac_sum_res_eq_zero hαx
      (S := (Finset.univ : Finset (Fin 4))) (res := res) (c_val := p_f) (K_c := C_inf)
      (B := (Finset.univ : Finset (Fin 5)).image (fun m'' ↦ -poleCForm R x_pole m'' η / α))
      (fun t ht _ ↦ hpf_clean t fun m'' hm ↦ ht (Finset.mem_image.mpr ⟨m'', Finset.mem_univ m'', by field_simp [hαx]; linear_combination -hm⟩))
      (p_f q₁)
    have hsum_two : ∑ q ∈ (Finset.univ : Finset (Fin 4)).filter (fun q ↦ p_f q = p_f q₁), res q =
        res q₁ + res q₂ := by
      have hsub : ({q₁, q₂} : Finset (Fin 4)) ⊆ (Finset.univ : Finset (Fin 4)).filter (fun q ↦ p_f q = p_f q₁) := by
        intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ q, ?_⟩
        rcases hq with rfl | rfl; · rfl
        · exact hpole_eq.symm
      rw [← Finset.sum_subset hsub (fun q _ hq ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
        dsimp only [res]; rw [hother q hq.1 hq.2, zero_mul, mul_zero]),
        Finset.sum_pair hq12]
    rw [hsum_two] at hres_sum0
    dsimp only [res] at hres_sum0; rw [← mul_add] at hres_sum0
    have hscal_ne : scal ≠ 0 :=
      mul_ne_zero (mul_ne_zero hGi_η (fun h0 ↦ hW_η (by linear_combination -h0))) hG0m_η
    exact (mul_eq_zero.mp hres_sum0).resolve_left hscal_ne

set_option maxHeartbeats 800000 in
/-- **100% Unconditional `{0, 3}` `a ≠ 0`, `r ≥ 2` Closure (`false_of_w3SuppEq_03_a_ne_zero_r_ge_2`):**
Closes the `{0, 3}` `W₃`-support orbit (`g 0 ≠ 0, g 1 = 0, g 2 = 0, g 3 ≠ 0`) for **ALL** `r ≥ 2`,
**ALL** `a ≠ 0` (`∃ k : Fin 6, clearedGradX (complementPoly Q) (w2V k) ≠ 0`), and **ALL** 15 nonempty
`T_Q` (using only `h.hW2Q` and `h.hW2R`), with ZERO residual side conditions! -/
theorem false_of_w3SuppEq_03_a_ne_zero_r_ge_2 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K}
    (h : DoublePoleVanishData Q)
    (hr2 : 2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1)
    (hg0 : clearedGradX (complementPoly Q) (lagW3 0) ≠ 0)
    (hg1 : clearedGradX (complementPoly Q) (lagW3 1) = 0)
    (hg2 : clearedGradX (complementPoly Q) (lagW3 2) = 0)
    (hg3 : clearedGradX (complementPoly Q) (lagW3 3) ≠ 0)
    (ha_ne : ∃ k₀ : Fin 6, clearedGradX (complementPoly Q) (w2V k₀) ≠ 0) : False := by
  classical
  set R := complementPoly Q
  have hCQ := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hCR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1
  have hMAR : IsMultiAffine R := hCR.multiAffine
  have hαR : allDegAlpha R ≠ 0 := allDegAlpha_rev_ne_aw3 h.hα
  have hΔR : allDegDisc R = 0 := allDegDisc_rev_aw3 h.hΔ
  set r : ℕ := globalMinOrderBT hCR
  obtain ⟨k₀, hk0_ne⟩ := ha_ne
  obtain ⟨P_open, hP_open_ne, hDr_ne_of⟩ := exists_nonzero_poly_homogPartBT_globalMinOrder hCR
  have hA_ne : allDegA R ≠ 0 := by
    intro h0
    have hev (x' : Fin 4 → K) : eval (midTriple x') (allDegAlpha R) * x' 0 +
        eval (midTriple x') (allDegGamma R) = 0 := by
      have hx' := congrArg (MvPolynomial.eval x') h0
      unfold allDegA at hx'
      have hmx : x' ∘ Fin.succ = midTriple x' := by funext i; fin_cases i <;> rfl
      simpa [eval_rename, hmx] using hx'
    obtain ⟨m, hm⟩ := CubeType.exists_eval_ne_zero_iff.mpr hαR
    have h1 := hev ![1, m 0, m 1, m 2]
    have h2 := hev ![0, m 0, m 1, m 2]
    have hmid1 : midTriple ![1, m 0, m 1, m 2] = m := by funext i; fin_cases i <;> rfl
    have hmid2 : midTriple ![0, m 0, m 1, m 2] = m := by funext i; fin_cases i <;> rfl
    rw [hmid1] at h1; rw [hmid2] at h2
    simp only [Matrix.cons_val_zero] at h1 h2
    exact hm (by linear_combination h1 - h2)
  have hren_ne {P : MvPolynomial (Fin 3) K} (hP : P ≠ 0) : rename Fin.succ P ≠ 0 := fun h0 ↦
    hP (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  have hW2Q_rev_ne : rename Fin.rev (wronskian2 Q) ≠ 0 := fun h0 ↦
    h.hW2Q (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))
  let P_all : MvPolynomial (Fin 4) K :=
    rename Fin.succ (allDegAlpha R) * allDegA R * rename Fin.succ P_open *
    rename Fin.succ (wronskian2 R) * rename Fin.succ (rename Fin.rev (wronskian2 Q)) *
    clearedGradX R (lagW3 0) * clearedGradX R (lagW3 3) * clearedGradX R (w2V k₀)
  have hP_all_ne : P_all ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (hren_ne hαR) hA_ne) (hren_ne hP_open_ne)) (hren_ne h.hW2R)) (hren_ne hW2Q_rev_ne))
      hg0) hg3) hk0_ne
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP_all_ne
  have hmid : x ∘ Fin.succ = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
  simp only [P_all, map_mul, eval_rename, hmid, mul_ne_zero_iff] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨hαx, hAx⟩, hP_m⟩, hW2R_m⟩, hW2Q_m⟩, hgx0⟩, hgx3⟩, haxk0⟩ := hx
  set b : InitialData 4 K := layB (x 0) (x 1) (x 2) (x 3)
  set U : Vertex 4 → K := oneStepProfY R x 0
  set a : Fin 6 → K := fun k ↦ -eval (splitProfX R x) (pderiv (w2V k) R) / eval x (allDegA R)
  set g : Fin 4 → K := fun q ↦ -eval (splitProfX R x) (pderiv (lagW3 q) R) / eval x (allDegA R)
  have hg_0 : g 0 ≠ 0 := by
    rw [eval_clearedGradX R (lagW3 0) x hαx] at hgx0
    exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul hgx0)) hAx
  have hg_1 : g 1 = 0 := by
    have hcg := congrArg (MvPolynomial.eval x) hg1
    rw [map_zero, eval_clearedGradX R (lagW3 1) x hαx] at hcg
    have hsp := (mul_eq_zero.mp hcg).resolve_left (pow_ne_zero _ hαx)
    dsimp only [g]; rw [hsp, neg_zero, zero_div]
  have hg_2 : g 2 = 0 := by
    have hcg := congrArg (MvPolynomial.eval x) hg2
    rw [map_zero, eval_clearedGradX R (lagW3 2) x hαx] at hcg
    have hsp := (mul_eq_zero.mp hcg).resolve_left (pow_ne_zero _ hαx)
    dsimp only [g]; rw [hsp, neg_zero, zero_div]
  have hg_3 : g 3 ≠ 0 := by
    rw [eval_clearedGradX R (lagW3 3) x hαx] at hgx3
    exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul hgx3)) hAx
  have ha_k0 : a k₀ ≠ 0 := by
    rw [eval_clearedGradX R (w2V k₀) x hαx] at haxk0
    exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul haxk0)) hAx
  -- `g 0 + g 3 ≠ 0` directly from `hW2R_m` via `sum_layer_pderiv_splitProfX_eq_wronskian`!
  have hg03 : g 0 + g 3 ≠ 0 := by
    have hlay := sum_layer_pderiv_splitProfX_eq_wronskian hMAR hΔR 2 hαx
    have hfilt : Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = midToFin5 (2 : Fin 3)) =
        Finset.univ.image lagW3 := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      revert v; decide
    rw [hfilt, Finset.sum_image (fun p _ q _ h' ↦ lagW3_injective h')] at hlay
    have hsum_ne : ∑ q : Fin 4, eval (splitProfX R x) (pderiv (lagW3 q) R) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hlay; exact mul_ne_zero hAx hW2R_m hlay.symm
    intro h0; apply hsum_ne
    have hsum_g : ∑ q : Fin 4, g q = 0 := by
      rw [Fin.sum_univ_four, hg_1, hg_2]; linear_combination h0
    dsimp only [g] at hsum_g
    simp only [div_eq_mul_inv, neg_mul, ← Finset.sum_mul, Finset.sum_neg_distrib, neg_eq_zero] at hsum_g
    exact (mul_eq_zero.mp hsum_g).resolve_right (inv_ne_zero hAx)
  -- `∑ q, p_{singV q} ≠ 0` from `hW2Q_m` via `eval_rename_rev_wronskian2_eq_sum_poleP`!
  have hW2Q_sum : ∑ q : Fin 4, eval (poleZ (xShift0 R x 0)) (pderiv (singV q) (pderiv top4V R)) ≠ 0 := by
    intro h0
    have heq := eval_rename_rev_wronskian2_eq_sum_poleP hCQ.multiAffine hαx
    dsimp only at heq
    rw [h0, mul_zero, eval_rename] at heq; exact hW2Q_m heq
  have hW23 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ k : Fin 6, a k * η (Fin.insertNth (i.succAbove q) false (w2V k)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)) :=
    tauUp_layB_lagW3_eq_w23 hCQ.multiAffine h.hΔ h.hvanQ hαx hAx
  have hx_eq : ![x 0, x 1, x 2, x 3] = x := by funext j; fin_cases j <;> rfl
  have hU_layU : U = layU R (x 0) (x 1) (x 2) (x 3) := by
    funext v; unfold U oneStepProfY layU topProfile
    rw [hx_eq]
    have hle := Cube.CountingCompletion.weight_le v
    have hwf : (weightFin5 v : ℕ) = Cube.weight v :=
      (by decide : ∀ v' : Vertex 4, (weightFin5 v' : ℕ) = Cube.weight v') v
    rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
        Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with h' | h' | h' | h' | h' <;>
      simp [show weightFin5 v = ⟨Cube.weight v, by omega⟩ from Fin.ext hwf, h']
  have hline (t : K) := eval_update_layU_bot4V_eq_zero hMAR h.hW0R h.hA1R h.hB1R hαx t
  have hA0 : eval U (pderiv top4V R) = 0 := by
    rw [hU_layU]; have := (hline (layU R (x 0) (x 1) (x 2) (x 3) bot4V)).1; rwa [update_eq_self] at this
  have hB0 : eval U (killVarBT top4V R) = 0 := by
    rw [hU_layU]; have := (hline (layU R (x 0) (x 1) (x 2) (x 3) bot4V)).2; rwa [update_eq_self] at this
  have hreg (j : Fin 5) : eval (lower4 b j) (pderiv top4V R) ≠ 0 := by
    rw [(eval_layB_A_B hMAR x j).1]; exact hAx
  have hU_eq (i : Fin 5) : upLimB b (lowVal R b) i = U := by
    rw [hU_layU]; exact upLimB_layB_eq_layU hMAR hΔR hαx hAx i
  have hDr_van : ∀ n < r, homogPartBT n (shiftPolyBT (midProf (midTriple x)) (botTopDisc R)) = 0 :=
    fun n hn ↦ homogPartBT_lt_globalMinOrderBT_eq_zero hCR hn (midTriple x)
  have hvanQ_pole : ∀ v : Vertex 4, eval (poleW0 R x) (pderiv v R) = 0 :=
    eval_poleW0_pderiv_eq_zero_of_revN1_r2 h.hQ h.hΔ hr2 hαx
  have hsurj := surj_03_faces (Q := R) (b := b) hg_0 hg_1 hg_2 hg_3 hW23
  -- Universal symmetric `V = {0}` kill via `h.hS2ZR.2.1`!
  have hkill_symm (S : Finset (Fin 5))
      (hS_surj : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp R b η i v = w v)
      (hV0 : ∀ c : Fin 15 → K,
        (∀ u ∈ kerImgClosure S R b, ∑ s : Fin 15, c s * u (v4Low s) = 0) → c = 0) : False := by
    refine h.hS2ZR.2.1 (x 0) (x 1) (x 2) (x 3) hαx (by rwa [hx_eq]) S hS_surj
      ⟨∅, bot4V, by decide, by decide, by decide, fun u hu ↦ absurd hu (by simp), ?_⟩
    intro w hw_top _
    refine mem_subspace_of_forall_dual_eq_zero _ (fun _ hu ↦ kerImgClosure_top_eq_zero hu) hw_top fun c hc ↦ ?_
    rw [hV0 c hc]; simp
  -- **Piece 1 (`a 0 ≠ 0 ∨ a 5 ≠ 0`):**
  by_cases ha0 : a 0 ≠ 0
  · refine hkill_symm {0, 1, 4} (fun i hi ↦ ?_) (fun c hc ↦ ?_)
    · rcases (by decide : ∀ i ∈ ({0, 1, 4} : Finset (Fin 5)), i = 0 ∨ i = 1 ∨ i = 4) i hi with rfl | rfl | rfl
      · exact hsurj.1 0 (by decide)
      · exact hsurj.2.1 (Or.inl ha0)
      · exact hsurj.1 4 (by decide)
    · exact (dual_03_of_middle_face (Q := R) (b := b) hg_0 hg_1 hg_2 hg_3 hW23 (S_out := {0, 1, 4})
        (S_in := {0, 1, 4}) (by decide) (by decide)).1 (by decide) (Or.inl ha0) c
        (fun u hu ↦ hc u ((kerImgClosure_eq_asym (K := K)).symm ▸ hu))
  push Not at ha0
  by_cases ha5 : a 5 ≠ 0
  · refine hkill_symm {0, 3, 4} (fun i hi ↦ ?_) (fun c hc ↦ ?_)
    · rcases (by decide : ∀ i ∈ ({0, 3, 4} : Finset (Fin 5)), i = 0 ∨ i = 3 ∨ i = 4) i hi with rfl | rfl | rfl
      · exact hsurj.1 0 (by decide)
      · exact hsurj.2.2 (Or.inl ha5)
      · exact hsurj.1 4 (by decide)
    · exact (dual_03_of_middle_face (Q := R) (b := b) hg_0 hg_1 hg_2 hg_3 hW23 (S_out := {0, 3, 4})
        (S_in := {0, 3, 4}) (by decide) (by decide)).2.1 (by decide) (Or.inl ha5) c
        (fun u hu ↦ hc u ((kerImgClosure_eq_asym (K := K)).symm ▸ hu))
  push Not at ha5
  -- **Piece 2 (`a 3 ≠ 0 ∧ a 4 ≠ 0 ∧ a 3 + a 4 ≠ 0` OR `a 1 ≠ 0 ∧ a 3 ≠ 0 ∧ a 1 + a 3 ≠ 0`):**
  by_cases hf1 : a 3 ≠ 0 ∧ a 4 ≠ 0 ∧ a 3 + a 4 ≠ 0
  · refine hkill_symm {0, 1, 4} (fun i hi ↦ ?_) (fun c hc ↦ ?_)
    · rcases (by decide : ∀ i ∈ ({0, 1, 4} : Finset (Fin 5)), i = 0 ∨ i = 1 ∨ i = 4) i hi with rfl | rfl | rfl
      · exact hsurj.1 0 (by decide)
      · exact hsurj.2.1 (Or.inr ⟨ha0, hf1.1, hf1.2.1, hf1.2.2⟩)
      · exact hsurj.1 4 (by decide)
    · exact (dual_03_of_middle_face (Q := R) (b := b) hg_0 hg_1 hg_2 hg_3 hW23 (S_out := {0, 1, 4})
        (S_in := {0, 1, 4}) (by decide) (by decide)).1 (by decide) (Or.inr (Or.inl hf1.1)) c
        (fun u hu ↦ hc u ((kerImgClosure_eq_asym (K := K)).symm ▸ hu))
  by_cases hf3 : a 1 ≠ 0 ∧ a 3 ≠ 0 ∧ a 1 + a 3 ≠ 0
  · refine hkill_symm {0, 3, 4} (fun i hi ↦ ?_) (fun c hc ↦ ?_)
    · rcases (by decide : ∀ i ∈ ({0, 3, 4} : Finset (Fin 5)), i = 0 ∨ i = 3 ∨ i = 4) i hi with rfl | rfl | rfl
      · exact hsurj.1 0 (by decide)
      · exact hsurj.2.2 (Or.inr ⟨ha5, hf3.1, hf3.2.1, hf3.2.2⟩)
      · exact hsurj.1 4 (by decide)
    · exact (dual_03_of_middle_face (Q := R) (b := b) hg_0 hg_1 hg_2 hg_3 hW23 (S_out := {0, 3, 4})
        (S_in := {0, 3, 4}) (by decide) (by decide)).2.1 (by decide) (Or.inr (Or.inl hf3.2.1)) c
        (fun u hu ↦ hc u ((kerImgClosure_eq_asym (K := K)).symm ▸ hu))
  -- **Piece 3 (`{0, 4}` eigenvector kill whenever `a 1 * g 3 ≠ a 4 * g 0` AND `(a 1 = 0 ∨ a 4 = 0)`):**
  -- Note: if `(a 1 ≠ 0 ∧ a 4 = 0) ∨ (a 1 = 0 ∧ a 4 ≠ 0)`, then `a 1 ≠ a 4 ∧ a 1 + a 4 ≠ 0 ∧ a 1 * g 3 ≠ a 4 * g 0`!
  by_cases h14_one : (a 1 ≠ 0 ∧ a 4 = 0) ∨ (a 1 = 0 ∧ a 4 ≠ 0)
  · have hspec : a 1 ≠ a 4 ∧ a 1 + a 4 ≠ 0 ∧ a 1 * g 3 ≠ a 4 * g 0 := by
      rcases h14_one with ⟨h1, h4⟩ | ⟨h1, h4⟩
      · exact ⟨by rw [h4]; exact h1, by rw [h4, add_zero]; exact h1, by rw [h4, zero_mul]; exact mul_ne_zero h1 hg_3⟩
      · exact ⟨by rw [h1]; exact h4.symm, by rw [h1, zero_add]; exact h4, by rw [h1, zero_mul]; exact (mul_ne_zero h4 hg_0).symm⟩
    refine hkill_symm {0, 4} hsurj.1 ((dual_03_of_04_eig (Q := R) (b := b) hg_0 hg_1 hg_2 hg_3 hg03
      ha0 ha5 (Or.inr hspec) hW23).2 hspec.2.2)
  -- Remaining cases of `(a 1, a 3, a 4)` (now `a 1 = 0 ↔ a 4 = 0`!):
  --   (I)   `a 3 = 0 ∧ a 1 = 0 ∧ a 4 = 0` (`a 2 ≠ 0`!): `dual_03_of_04_eig` → `V({0,4}) ⊆ span{P₁}` → `polePath_partialFrac_of_P1_pair` + `dr_coord_vanish_of_adj_eq`!
  --   (II)  `a 3 = 0 ∧ a 1 ≠ 0 ∧ a 4 ≠ 0` (**A1**): Face 2 codim-1 (`(-a1/a4, 0, 0, 1)`)!
  --   (III) `a 3 ≠ 0 ∧ a 1 = 0 ∧ a 4 = 0` (**B1**): Face 2 codim-1 (`(0, -1, 1, 0)`)!
  --   (IV)  `a 3 ≠ 0 ∧ a 1 = -a 3 ∧ a 4 = -a 3` (**B4**): Face 1 & Face 3 codim-1 (`polePath`)!
  -- Set up `Dr`, `a_ord`, `L`, `hinf_tau`, and `hcore` ONCE for all four remaining cases!
  set Dr := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))
  have hDr_ne : Dr ≠ 0 := hDr_ne_of (midTriple x) hP_m
  have hDr_hom : Dr.IsHomogeneous r := homogPartBT_isHomogeneous r _
  have hDr_bot : Dr.degreeOf bot4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le r bot4V _).trans_eq
      (degreeOf_shiftPolyBT_eq_zero _ (botTopDisc_deg_bot_top hMAR).1))
  have hDr_top : Dr.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le r top4V _).trans_eq
      (degreeOf_shiftPolyBT_eq_zero _ (botTopDisc_deg_bot_top hMAR).2))
  have hDr_diag : ∀ t₁ t₃ : K,
      eval (fun v : Vertex 4 ↦ if Cube.weight v = 1 then t₁ else if Cube.weight v = 3 then t₃ else 0) Dr = 0 := by
    intro t₁ t₃
    have hvan_all : ∀ (m' : Fin 3 → K) (k : ℕ), k < r →
        homogPartBT k (shiftPolyBT (midProf m') (botTopDisc R)) = 0 :=
      fun m' k hk ↦ homogPartBT_lt_globalMinOrderBT_eq_zero hCR hk m'
    have htr := eval_homogPartBT_trans_of_globalMinOrder hvan_all (midTriple x) ![t₁, 0, t₃] 0
    have h0 : eval (0 : Vertex 4 → K) Dr = 0 := by
      rw [eval_eq']; refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hsd := isHomog_sum_eq_s14 hDr_hom (MvPolynomial.mem_support_iff.mp hs)
      have hne : s ≠ 0 := fun h' ↦ by rw [h'] at hsd; simp at hsd; omega
      obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hne
      have hprod0 : (∏ u : Vertex 4, (0 : K) ^ s u) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ v) (zero_pow (Finsupp.mem_support_iff.mp hv))
      simp only [Pi.zero_apply]; rw [hprod0, mul_zero]
    rw [h0] at htr
    have hag : (fun v : Vertex 4 ↦ if Cube.weight v = 1 then t₁ else if Cube.weight v = 3 then t₃ else 0) =
        (fun v : Vertex 4 ↦ (0 : Vertex 4 → K) v + midProf ![t₁, 0, t₃] v) := by
      funext v; simp only [Pi.zero_apply, zero_add]; unfold midProf
      have hle := Cube.CountingCompletion.weight_le v
      rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
          Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with hw | hw | hw | hw | hw <;>
        simp [show weightFin5 v = ⟨Cube.weight v, by omega⟩ from Fin.ext ((by decide : ∀ v' : Vertex 4, (weightFin5 v' : ℕ) = Cube.weight v') v), hw]
    rwa [hag]
  have hinf_tau : ∀ (η' : Vertex 5 → K) (m' : Fin 5),
      (fun v ↦ PowerSeries.coeff 1 (infUpSer R x (etaSer η') m' 0 v - PowerSeries.C (U v))) = tauUp R b η' m' := by
    intro η' m'
    have hL0_eq (v : Vertex 4) :
        -eval (poleW0 R x) (pderiv bot4V (pderiv v R)) / eval (midTriple x) (allDegAlpha R) =
          -eval (splitProfX R x) (pderiv v R) / eval x (allDegA R) := by
      set t₀ := x 0 + eval (midTriple x) (allDegGamma R) / eval (midTriple x) (allDegAlpha R)
      have hxs : x = xShift0 R x t₀ := by funext i; fin_cases i <;> simp [xShift0, t₀]
      have ht₀ : t₀ ≠ 0 := fun h0 ↦ hAx (by rw [hxs, eval_allDegA_xShift0 R hαx t₀, h0, mul_zero])
      have hAt : eval x (allDegA R) = eval (midTriple x) (allDegAlpha R) * t₀ := by
        conv_lhs => rw [hxs]; exact eval_allDegA_xShift0 R hαx t₀
      have hsp' : eval (splitProfX R x) (pderiv v R) =
          t₀ * eval (poleW0 R x) (pderiv bot4V (pderiv v R)) := by
        have hlin := eval_update_of_degreeOf_le_one
          ((pderiv_degreeOf_le_bt v bot4V R).trans (hMAR bot4V)) (poleW0 R x) (poleW0 R x bot4V + t₀)
        have hlin0 := eval_update_of_degreeOf_le_one
          ((pderiv_degreeOf_le_bt v bot4V R).trans (hMAR bot4V)) (poleW0 R x) (poleW0 R x bot4V)
        have h1 : splitProfX R x = update (poleW0 R x) bot4V (poleW0 R x bot4V + t₀) := by
          conv_lhs => rw [hxs]; exact splitProfX_xShift0 R x t₀
        rw [← h1] at hlin; rw [update_eq_self, hvanQ_pole v] at hlin0
        linear_combination hlin - hlin0
      rw [hAt, hsp']; field_simp [hαx, ht₀]
    have hth1 (m : Fin 5) : theta1 R (xShift0 R x 1) η' m =
        ∑ k : Fin 6, a k * η' (Fin.insertNth m false (w2V k)) +
        ∑ p : Fin 4, g p * η' (Fin.insertNth m false (lagW3 p)) := by
      rw [theta1_xShift0 hMAR hΔR hαx one_ne_zero η' m]
      have hrew : (∑ v : Vertex 4, if v = top4V then (0 : K) else
          (-(eval (poleW0 R x) (pderiv bot4V (pderiv v R))) / eval (midTriple x) (allDegAlpha R) +
            (1 : K)⁻¹ * (-(eval (poleW0 R x) (pderiv v R)) / eval (midTriple x) (allDegAlpha R))) *
            η' (Fin.insertNth m false v)) =
          ∑ v ∈ Finset.univ.erase top4V,
            (-eval (splitProfX R x) (pderiv v R) / eval x (allDegA R)) * η' (Fin.insertNth m false v) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ top4V), ite_eq_left rfl, add_zero]
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [ite_eq_right (Finset.ne_of_mem_erase hv), hvanQ_pole v, neg_zero, zero_div, mul_zero, add_zero, hL0_eq v]
      rw [hrew]
      have hpart : (Finset.univ.erase top4V : Finset (Vertex 4)) =
          ({bot4V} ∪ Finset.univ.image singV) ∪ (Finset.univ.image w2V ∪ Finset.univ.image lagW3) := by decide
      have hd1 : Disjoint ({bot4V} ∪ Finset.univ.image singV : Finset (Vertex 4))
          (Finset.univ.image w2V ∪ Finset.univ.image lagW3) := by decide
      have hd2 : Disjoint ({bot4V} : Finset (Vertex 4)) (Finset.univ.image singV) := by decide
      have hd3 : Disjoint (Finset.univ.image w2V : Finset (Vertex 4)) (Finset.univ.image lagW3) := by decide
      rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_union hd3]
      have h0_bot : ∑ v ∈ ({bot4V} : Finset (Vertex 4)),
          (-eval (splitProfX R x) (pderiv v R) / eval x (allDegA R)) * η' (Fin.insertNth m false v) = 0 := by
        rw [Finset.sum_singleton, eval_splitProfX_pderiv_bot4V_eq_zero_s14 hCQ.multiAffine h.hvanQ hαx]; ring
      have h0_w1 : ∑ v ∈ Finset.univ.image singV,
          (-eval (splitProfX R x) (pderiv v R) / eval x (allDegA R)) * η' (Fin.insertNth m false v) = 0 := by
        rw [Finset.sum_image (fun a' _ b' _ h' ↦ (by decide : ∀ p q : Fin 4, singV p = singV q → p = q) a' b' h')]
        exact Finset.sum_eq_zero fun p _ ↦ by
          rw [eval_splitProfX_pderiv_singV_eq_zero_of_flatPropBotPoleVanish hCQ.multiAffine h.hvanQ hαx p]; ring
      rw [h0_bot, h0_w1, zero_add, zero_add,
        Finset.sum_image (fun a' _ b' _ h' ↦ (by decide : ∀ p q : Fin 6, w2V p = w2V q → p = q) a' b' h'),
        Finset.sum_image (fun a' _ b' _ h' ↦ lagW3_injective h')]
    have hgen1 : (fun v ↦ PowerSeries.coeff 1 (genUpSer R (xShift0 R x 1) (etaSer η') m' 0 v - PowerSeries.C (U v))) =
        tauUp R b η' m' := by
      funext v; rw [coeff_one_genUpSer_sub]; unfold PoleJetGood.mt
      by_cases hvt : v = top4V
      · subst hvt; rw [ite_eq_left (show top4V = PoleJetGood.top4 from rfl), tauUp_top]
      · rw [ite_eq_right (show v ≠ PoleJetGood.top4 from hvt)]
        by_cases hv3 : Cube.weight v = 3
        · obtain ⟨q, rfl⟩ := (by decide : ∀ v' : Vertex 4, Cube.weight v' = 3 → ∃ q : Fin 4, v' = lagW3 q) v hv3
          have hidx : PoleJetGood.lagIdx (lagW3 q) = q := (by decide : ∀ q' : Fin 4, PoleJetGood.lagIdx (lagW3 q') = q') q
          rw [ite_eq_left hv3, hidx]; dsimp only; rw [hth1, hW23]
        · have hlt4 : Cube.weight (Fin.insertNth m' true v : Vertex 5) < 4 :=
            (by decide : ∀ (i' : Fin 5) (v' : Vertex 4), v' ≠ top4V → Cube.weight v' ≠ 3 →
              Cube.weight (Fin.insertNth i' true v' : Vertex 5) < 4) m' v hvt hv3
          rw [ite_eq_right hv3]; unfold tauUp; rw [ite_eq_left hlt4]; rfl
    rw [← hgen1]; funext v
    have hu0 : ∀ M, PowerSeries.coeff 0 (etaSer η' M) = 0 := fun M ↦ by simp [etaSer]
    have hagree : PowerSeries.coeff 1 (infUpSer R x (etaSer η') m' 0 v) =
        PowerSeries.coeff 1 (genUpSer R (xShift0 R x 1) (etaSer η') m' 0 v) := by
      unfold infUpSer genUpSer
      by_cases hlt : Cube.weight (Fin.insertNth m' true v : Vertex 5) < 4
      · have hne0 : Cube.weight (Fin.insertNth m' true v : Vertex 5) ≠ 0 := by
          have := (by decide : ∀ (i' : Fin 5) (v' : Vertex 4), Cube.weight (Fin.insertNth i' true v' : Vertex 5) = Cube.weight v' + 1) m' v
          omega
        rw [dite_eq_left hlt, dite_eq_left hlt, oneStepBg5_xShift0_eq R x 1 ⟨_, hlt⟩ hne0]
      · rw [dite_eq_right hlt, dite_eq_right hlt]
        by_cases heq4 : Cube.weight (Fin.insertNth m' true v : Vertex 5) = 4
        · rw [ite_eq_left heq4, ite_eq_left heq4]
          exact ((coeff_genLowerZ_xShift0_le_r hMAR hαx hDr_van one_ne_zero hu0 _).1 1 (by omega)).symm
        · rw [ite_eq_right heq4, ite_eq_right heq4]
    simp only [map_sub, hagree]
  have hex_a : ∃ n : ℕ, homogPartBT n (shiftPolyBT U (pderiv top4V R)) ≠ 0 :=
    exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U (fun h0 ↦ hAx (by
      have := congrArg (MvPolynomial.eval (lower4 b 0)) h0
      rw [map_zero] at this; exact (eval_layB_A_B hMAR x 0).1 ▸ this)))
  set a_ord : ℕ := Nat.find hex_a
  have ha_ne' : homogPartBT a_ord (shiftPolyBT U (pderiv top4V R)) ≠ 0 := Nat.find_spec hex_a
  have ha_lt : ∀ n < a_ord, homogPartBT n (shiftPolyBT U (pderiv top4V R)) = 0 := fun n hn ↦ by
    by_contra hne; exact Nat.find_min hex_a hn hne
  have ha1 : 1 ≤ a_ord := by
    by_contra h0; have ha0' : a_ord = 0 := by omega
    rw [ha0'] at ha_ne'; exact ha_ne' (homogPart_zero_shift_eq_zero _ U hA0)
  set L := homogPartBT a_ord (shiftPolyBT U (pderiv top4V R))
  have hLhom : L.IsHomogeneous a_ord := homogPartBT_isHomogeneous a_ord _
  have hL_MA : ∀ v, L.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_homogPartBT_le a_ord v _).trans (degreeOf_shiftPolyBT_le_aw3 _ (isMultiAffine_pderiv hMAR top4V v))
  have hL_top : L.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le a_ord top4V _).trans_eq
      (degreeOf_shiftPolyBT_eq_zero _ (degreeOf_pderiv_self_eq_zero_of_isMultiAffine hMAR top4V)))
  -- Core step for a given `(c, k)`: prove either `False` or `H = C μ * L`!
  have hcore (c : K) (k : ℕ)
      (hk_ne : homogPartBT k (shiftPolyBT U (topAt c R)) ≠ 0)
      (hk_lt : ∀ n < k, homogPartBT n (shiftPolyBT U (topAt c R)) = 0) :
      False ∨ ∃ μ : K, μ ≠ 0 ∧ homogPartBT k (shiftPolyBT U (topAt c R)) = C μ * L := by
    set H := homogPartBT k (shiftPolyBT U (topAt c R))
    have hHhom : H.IsHomogeneous k := homogPartBT_isHomogeneous k _
    have hk1 : 1 ≤ k := by
      by_contra h0; have hk0' : k = 0 := by omega
      dsimp only [H] at hk_ne; rw [hk0'] at hk_ne
      have htop0 : eval U (topAt c R) = 0 := by simp [topAt, hB0, hA0]
      exact hk_ne (homogPart_zero_shift_eq_zero _ U htop0)
    have hH_MA : ∀ v, H.degreeOf v ≤ 1 := fun v ↦
      (degreeOf_homogPartBT_le k v _).trans (degreeOf_shiftPolyBT_le_aw3 _ (isMultiAffine_topAt hMAR c v))
    have hH_top : H.degreeOf top4V = 0 :=
      Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le k top4V _).trans_eq
        (degreeOf_shiftPolyBT_eq_zero _ (degreeOf_topAt_top4V hMAR c)))
    have hpair_all : ∀ (i j : Fin 5) (η : Vertex 5 → K),
        eval (tauUp R b η i) H * eval (tauUp R b η j) L = eval (tauUp R b η j) H * eval (tauUp R b η i) L :=
      fun i j η ↦ leading_cross_of_topAt hCR b hreg U hU_eq c k a_ord hk_lt ha_lt η i j
    let _ : GCDMonoid (MvPolynomial (Vertex 4) K) := UniqueFactorizationMonoid.toGCDMonoid _
    obtain ⟨H', L', hH_eq, hL_eq, hgcd_u⟩ := extract_gcd H L
    set G := gcd H L
    have hrel : IsRelPrime H' L' := gcd_isUnit_iff_isRelPrime.mp hgcd_u
    have hG_ne : G ≠ 0 := fun h0 ↦ ha_ne' (by rw [hL_eq, h0, zero_mul])
    have hH'_ne : H' ≠ 0 := fun h0 ↦ hk_ne (by rw [hH_eq, h0, mul_zero])
    have hL'_ne : L' ≠ 0 := fun h0 ↦ ha_ne' (by rw [hL_eq, h0, mul_zero])
    obtain ⟨dG, dH', _, hGhom, hH'hom⟩ := isHomogeneous_of_mul_isHomogeneous hG_ne hH'_ne (hH_eq ▸ hHhom)
    obtain ⟨_, dL', _, _, hL'hom⟩ := isHomogeneous_of_mul_isHomogeneous hG_ne hL'_ne (hL_eq ▸ hLhom)
    have hG_MA : ∀ v, G.degreeOf v ≤ 1 := fun v ↦ by
      have h1 := hH_MA v; rw [hH_eq, degreeOf_mul_eq_aw3 v hG_ne hH'_ne] at h1; omega
    have hH'_MA : ∀ v, H'.degreeOf v ≤ 1 := fun v ↦ by
      have h1 := hH_MA v; rw [hH_eq, degreeOf_mul_eq_aw3 v hG_ne hH'_ne] at h1; omega
    have hL'_MA : ∀ v, L'.degreeOf v ≤ 1 := fun v ↦ by
      have h1 := hL_MA v; rw [hL_eq, degreeOf_mul_eq_aw3 v hG_ne hL'_ne] at h1; omega
    have hG_top : G.degreeOf top4V = 0 := by
      have h1 := hH_top; rw [hH_eq, degreeOf_mul_eq_aw3 top4V hG_ne hH'_ne] at h1; omega
    have hH'_top : H'.degreeOf top4V = 0 := by
      have h1 := hH_top; rw [hH_eq, degreeOf_mul_eq_aw3 top4V hG_ne hH'_ne] at h1; omega
    have hL'_top : L'.degreeOf top4V = 0 := by
      have h1 := hL_top; rw [hL_eq, degreeOf_mul_eq_aw3 top4V hG_ne hL'_ne] at h1; omega
    have hG_poly_ne (i : Fin 5) (hi : i = 0 ∨ i = 4) : aeval (tauUpPoly R b i) G ≠ 0 := by
      intro h0; obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG_ne
      obtain ⟨η, hη⟩ := hsurj.1 i (by rcases hi with rfl | rfl <;> decide) w
      have hev := congrArg (MvPolynomial.eval η) h0; rw [map_zero, eval_aeval_s14] at hev
      have hτ : (fun v ↦ eval η (tauUpPoly R b i v)) = tauUp R b η i := funext fun v ↦ eval_tauUpPoly R b η i v
      rw [hτ] at hev
      have hag : eval (tauUp R b η i) G = eval w G := by
        rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_; congr 1
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        by_cases hvt : v = top4V
        · subst hvt; have := MvPolynomial.monomial_le_degreeOf top4V hs; rw [hG_top] at this
          have : s top4V = 0 := by omega
          rw [this, pow_zero, pow_zero]
        · rw [hη v hvt]
      rw [hag] at hev; exact hw hev
    have hpair_04 : ∀ (i j : Fin 5), i ∈ ({0, 4} : Finset (Fin 5)) → j ∈ ({0, 4} : Finset (Fin 5)) →
        ∀ η : Vertex 5 → K, eval (tauUp R b η i) H' * eval (tauUp R b η j) L' =
          eval (tauUp R b η j) H' * eval (tauUp R b η i) L' := by
      intro i j hi hj η
      have hi' : i = 0 ∨ i = 4 := by simpa using hi
      have hj' : j = 0 ∨ j = 4 := by simpa using hj
      have hprod0 : (aeval (tauUpPoly R b i) G * aeval (tauUpPoly R b j) G) *
          (aeval (tauUpPoly R b i) H' * aeval (tauUpPoly R b j) L' -
           aeval (tauUpPoly R b j) H' * aeval (tauUpPoly R b i) L') = 0 := by
        refine MvPolynomial.funext fun η' ↦ ?_
        simp only [map_mul, map_sub, map_zero, eval_aeval_s14]
        have hτ (m' : Fin 5) : (fun v ↦ eval η' (tauUpPoly R b m' v)) = tauUp R b η' m' :=
          funext fun v ↦ eval_tauUpPoly R b η' m' v
        simp only [hτ]; have h1 := hpair_all i j η'
        rw [hH_eq, hL_eq, map_mul, map_mul, map_mul, map_mul] at h1; linear_combination h1
      have hW0 := (mul_eq_zero.mp hprod0).resolve_left (mul_ne_zero (hG_poly_ne i hi') (hG_poly_ne j hj'))
      have hev := congrArg (MvPolynomial.eval η) hW0
      simp only [map_sub, map_mul, map_zero, eval_aeval_s14] at hev
      have hτ (m' : Fin 5) : (fun v ↦ eval η (tauUpPoly R b m' v)) = tauUp R b η m' :=
        funext fun v ↦ eval_tauUpPoly R b η m' v
      simp only [hτ] at hev; exact sub_eq_zero.mp hev
    have hL'_poly_ne (i : Fin 5) (hi : i = 0 ∨ i = 4) : aeval (tauUpPoly R b i) L' ≠ 0 := by
      intro h0; obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hL'_ne
      obtain ⟨η, hη⟩ := hsurj.1 i (by rcases hi with rfl | rfl <;> decide) w
      have hev := congrArg (MvPolynomial.eval η) h0; rw [map_zero, eval_aeval_s14] at hev
      have hτ : (fun v ↦ eval η (tauUpPoly R b i v)) = tauUp R b η i := funext fun v ↦ eval_tauUpPoly R b η i v
      rw [hτ] at hev
      have hag : eval (tauUp R b η i) L' = eval w L' := by
        rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_; congr 1
        refine Finset.prod_congr rfl fun v _ ↦ ?_
        by_cases hvt : v = top4V
        · subst hvt; have := MvPolynomial.monomial_le_degreeOf top4V hs; rw [hL'_top] at this
          have : s top4V = 0 := by omega
          rw [this, pow_zero, pow_zero]
        · rw [hη v hvt]
      rw [hag] at hev; exact hw hev
    -- Helper: if `L'(τ_m) = 0` on a codim-1 face `m` with `hpair 0 m`, then `ellPoly ∣ L'` AND `ellPoly ∣ H'`, contradicting `hrel`!
    have hL'_ne_of_codim1 (m : Fin 5) (ell : Fin 15 → K) (hs0 : ∃ s₀ : Fin 15, ell s₀ ≠ 0)
        (hell_im : ∀ w : Vertex 4 → K, (∑ s : Fin 15, ell s * w (v4Low s) = 0) →
          ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp R b η m v = w v)
        (hpair0m : ∀ η : Vertex 5 → K,
          eval (tauUp R b η 0) H' * eval (tauUp R b η m) L' = eval (tauUp R b η m) H' * eval (tauUp R b η 0) L') :
        aeval (tauUpPoly R b m) L' ≠ 0 := by
      intro hLm0
      have hHm0 : aeval (tauUpPoly R b m) H' = 0 := by
        have hprod : aeval (tauUpPoly R b m) H' * aeval (tauUpPoly R b 0) L' = 0 := MvPolynomial.funext fun η ↦ by
          simp only [map_mul, map_zero, eval_aeval_s14]
          have hτ (m' : Fin 5) : (fun v ↦ eval η (tauUpPoly R b m' v)) = tauUp R b η m' :=
            funext fun v ↦ eval_tauUpPoly R b η m' v
          simp only [hτ]; rw [← hpair0m η]
          have h1 := congrArg (MvPolynomial.eval η) hLm0; rw [map_zero, eval_aeval_s14, hτ] at h1
          rw [h1, mul_zero]
        exact (mul_eq_zero.mp hprod).resolve_right (hL'_poly_ne 0 (Or.inl rfl))
      have hdvd_of (P : MvPolynomial (Vertex 4) K) (hPt : P.degreeOf top4V = 0) (hPm0 : aeval (tauUpPoly R b m) P = 0) :
          (∑ s : Fin 15, C (ell s) * X (v4Low s)) ∣ P :=
        codim1_dvd_of_eval_zero_on_ker hPt ell hs0 fun w hw ↦ by
          obtain ⟨η, hη⟩ := hell_im w hw
          have hev := congrArg (MvPolynomial.eval η) hPm0; rw [map_zero, eval_aeval_s14] at hev
          have hτ : (fun v ↦ eval η (tauUpPoly R b m v)) = tauUp R b η m := funext fun v ↦ eval_tauUpPoly R b η m v
          rw [hτ] at hev
          have hag : eval (tauUp R b η m) P = eval w P := by
            rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_; congr 1
            refine Finset.prod_congr rfl fun v _ ↦ ?_
            by_cases hvt : v = top4V
            · subst hvt; have := MvPolynomial.monomial_le_degreeOf top4V hs; rw [hPt] at this
              have : s top4V = 0 := by omega
              rw [this, pow_zero, pow_zero]
            · rw [hη v hvt]
          rwa [← hag]
      have hunit := hrel (hdvd_of H' hH'_top hHm0) (hdvd_of L' hL'_top hLm0)
      obtain ⟨s₀, hs₀⟩ := hs0
      obtain ⟨W, hW⟩ := hunit.exists_right_inv
      have hev0 := congrArg (MvPolynomial.eval (0 : Vertex 4 → K)) hW
      simp only [map_mul, map_sum, eval_C, eval_X, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_mul, map_one] at hev0
      exact zero_ne_one hev0
    -- Helper: if `∀ u ∈ kerImgClosureAsym {0, 4} S_in R b, H', L'` are invariant AND `(kerImgClosureAsym)^⊥ = {0}`,
    -- then `H', L'` are constants → `Or.inr ⟨μ, _, H = C μ * L⟩`!
    have hprop_of_V0 (S_in : Finset (Fin 5))
        (hL'_in : ∀ j ∈ S_in, aeval (tauUpPoly R b j) L' ≠ 0)
        (hpair_in : ∀ i ∈ ({0, 4} : Finset (Fin 5)), ∀ j ∈ S_in, ∀ η : Vertex 5 → K,
          eval (tauUp R b η i) H' * eval (tauUp R b η j) L' = eval (tauUp R b η j) H' * eval (tauUp R b η i) L')
        (hV0 : ∀ c : Fin 15 → K,
          (∀ u ∈ kerImgClosureAsym {0, 4} S_in R b, ∑ s : Fin 15, c s * u (v4Low s) = 0) → c = 0) :
        False ∨ ∃ μ : K, μ ≠ 0 ∧ H = C μ * L := by
      have htrans := transInv_of_hpair_asym (R := R) (b := b) (S_out := {0, 4}) (S_in := S_in)
        hsurj.1 hH'_top hL'_top hL'_ne hrel hL'_in hpair_in
      have hconst (P : MvPolynomial (Vertex 4) K) (hPne : P ≠ 0) (hPtop : P.degreeOf top4V = 0)
          (hPinv : ∀ u ∈ kerImgClosureAsym {0, 4} S_in R b, ∀ w, eval (w + u) P = eval w P) :
          ∃ α : K, α ≠ 0 ∧ P = C α := by
        have hdeg0 (v : Vertex 4) : P.degreeOf v = 0 := by
          by_cases hvt : v = top4V; · exact hvt ▸ hPtop
          have hmem : (Pi.single v (1 : K) : Vertex 4 → K) ∈ kerImgClosureAsym {0, 4} S_in R b :=
            mem_subspace_of_forall_dual_eq_zero _ (fun _ hu ↦ kerImgClosureAsym_top_eq_zero hu)
              (Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (Ne.symm hvt) 1) fun c hc ↦ by
              rw [hV0 c hc]; simp
          have hk : killVarBT v P = P := MvPolynomial.funext fun w ↦ by
            rw [eval_killVarBT]
            have hupd : w + (-w v) • (Pi.single v (1 : K) : Vertex 4 → K) = update w v 0 := by
              funext u; by_cases hu : u = v
              · subst hu; simp [update_self]
              · simp [hu, Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hu]
            rw [← hupd]; exact hPinv _ (Submodule.smul_mem _ (-w v) hmem) w
          rw [← hk]; exact degreeOf_killVarBT_self v P
        refine ⟨P.coeff 0, ?_, ?_⟩
        · intro h0; apply hPne; ext s
          by_cases hs : s = 0
          · simp [hs, h0]
          · obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hs
            by_contra hne; have := MvPolynomial.monomial_le_degreeOf v (MvPolynomial.mem_support_iff.mpr hne)
            rw [hdeg0 v] at this; have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv); omega
        · ext s; rw [coeff_C]; by_cases hs : s = 0
          · subst hs; simp
          · rw [ite_eq_right (Ne.symm hs)]; by_contra hne
            obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hs
            have := MvPolynomial.monomial_le_degreeOf v (MvPolynomial.mem_support_iff.mpr hne)
            rw [hdeg0 v] at this; have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv); omega
      obtain ⟨αH, hαH, hH'C⟩ := hconst H' hH'_ne hH'_top fun u hu w ↦ (htrans u hu w).1
      obtain ⟨αL, hαL, hL'C⟩ := hconst L' hL'_ne hL'_top fun u hu w ↦ (htrans u hu w).2
      right; refine ⟨αH / αL, div_ne_zero hαH hαL, ?_⟩
      rw [hH_eq, hL_eq, hH'C, hL'C]; rw [mul_comm (C (αH / αL)), mul_assoc, ← map_mul, mul_comm αL, div_mul_cancel₀ _ hαL]
    -- Helper for A1 / B1: upgrade Face 2 from codim-1 non-adjacent 2-`W₃` form via Theorem 3a + `false_of_dr_nonadj_eq_r_ge_2`!
    have hkill_face2_nonadj (ell : Fin 15 → K)
        (hell_van : ∀ η : Vertex 5 → K, ∑ s : Fin 15, ell s * tauUp R b η 2 (v4Low s) = 0)
        (hell_im : ∀ w : Vertex 4 → K, (∑ s : Fin 15, ell s * w (v4Low s) = 0) →
          ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp R b η 2 v = w v)
        (q1 q2 : Fin 4) (hq12 : q1 ≠ q2) (hnonadj : (2 : Fin 5).succAbove q1 ≠ (2 : Fin 5).succAbove q2 ∧
          ((2 : Fin 5).succAbove q1).1 + 1 ≠ ((2 : Fin 5).succAbove q2).1 ∧
          ((2 : Fin 5).succAbove q2).1 + 1 ≠ ((2 : Fin 5).succAbove q1).1)
        (hl1 : ell ⟨q1.1 + 11, by omega⟩ ≠ 0) (hl2 : ell ⟨q2.1 + 11, by omega⟩ ≠ 0)
        (hother : ∀ q : Fin 4, q ≠ q1 → q ≠ q2 → ell ⟨q.1 + 11, by omega⟩ = 0)
        (ha_nz : a 3 ≠ 0 ∨ a 1 ≠ 0 ∨ a 4 ≠ 0) :
        False ∨ ∃ μ : K, μ ≠ 0 ∧ H = C μ * L := by
      have hpair_2 (i : Fin 5) (hi : i = 0 ∨ i = 4) : ∀ η : Vertex 5 → K,
          eval (tauUp R b η i) H' * eval (tauUp R b η 2) L' = eval (tauUp R b η 2) H' * eval (tauUp R b η i) L' := by
        let poleCPoly (m' : Fin 5) : MvPolynomial (Vertex 5) K :=
          ∑ v : Vertex 4, C (MvPolynomial.eval (poleZ (xShift0 R x 0)) (pderiv v (pderiv top4V R))) *
            (if v = top4V ∨ v = bot4V then 0 else X (Fin.insertNth (α := fun _ ↦ Bool) m' false v))
        by_cases hpole_ne : poleCPoly ((2 : Fin 5).succAbove q1) - poleCPoly ((2 : Fin 5).succAbove q2) ≠ 0
        · exact codim1_upgrade_polePath_all_r_ge_2 hMAR hCR.consistent hΔR hαx hAx h.hW0R h.hA1R h.hB1R hvanQ_pole
            hr2 hDr_ne hDr_van hk1 ha1 hk_lt ha_lt hinf_tau hG_ne hG_MA hG_top hH'_MA hL'_MA hH_eq hL_eq hpair_all
            (hG_poly_ne i hi) ell hell_van hell_im q1 hl1 fun q hqne hqell ↦ by
              by_cases hqq2 : q = q2
              · subst hqq2; exact hpole_ne
              · exact absurd (hother q hqne hqq2) hqell
        · push Not at hpole_ne
          have hpole_eq_all (η : Vertex 5 → K) :
              poleCForm R (xShift0 R x 0) ((2 : Fin 5).succAbove q1) η =
                poleCForm R (xShift0 R x 0) ((2 : Fin 5).succAbove q2) η := by
            have hev_pc (m' : Fin 5) : eval η (poleCPoly m') = poleCForm R (xShift0 R x 0) m' η := by
              dsimp only [poleCPoly]; unfold poleCForm
              rw [map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ bot4V)]
              have hbot0 : eval η (C (eval (poleZ (xShift0 R x 0)) (pderiv bot4V (pderiv top4V R))) *
                  (if bot4V = top4V ∨ bot4V = bot4V then 0 else X (Fin.insertNth m' false bot4V))) = 0 := by simp
              rw [hbot0, zero_add]
              refine Finset.sum_congr rfl fun v hv ↦ ?_
              have hvb : v ≠ bot4V := Finset.ne_of_mem_erase hv
              rw [map_mul, eval_C]; unfold lowEta
              by_cases hvt : v = top4V
              · simp [hvt]
              · simp [hvt, hvb]
            have h0 := congrArg (MvPolynomial.eval η) hpole_ne
            rw [map_sub, map_zero, hev_pc, hev_pc] at h0
            exact sub_eq_zero.mp h0
          let W_i2 : MvPolynomial (Vertex 5) K :=
            aeval (tauUpPoly R b i) H' * aeval (tauUpPoly R b 2) L' -
            aeval (tauUpPoly R b 2) H' * aeval (tauUpPoly R b i) L'
          suffices hW0 : W_i2 = 0 by
            intro η; have hev := congrArg (MvPolynomial.eval η) hW0
            simp only [W_i2, map_sub, map_mul, map_zero, eval_aeval_s14] at hev
            have hτ (m' : Fin 5) : (fun v ↦ eval η (tauUpPoly R b m' v)) = tauUp R b η m' :=
              funext fun v ↦ eval_tauUpPoly R b η m' v
            simp only [hτ] at hev; exact sub_eq_zero.mp hev
          by_contra hW_ne
          have hG20 : aeval (tauUpPoly R b 2) G = 0 := by
            have hprod0 : (aeval (tauUpPoly R b i) G * aeval (tauUpPoly R b 2) G) * W_i2 = 0 := by
              refine MvPolynomial.funext fun η' ↦ ?_
              simp only [W_i2, map_mul, map_sub, map_zero, eval_aeval_s14]
              have hτ (m' : Fin 5) : (fun v ↦ eval η' (tauUpPoly R b m' v)) = tauUp R b η' m' :=
                funext fun v ↦ eval_tauUpPoly R b η' m' v
              simp only [hτ]; have h1 := hpair_all i 2 η'
              rw [hH_eq, hL_eq, map_mul, map_mul, map_mul, map_mul] at h1; linear_combination h1
            exact (mul_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_right hW_ne)).resolve_left (hG_poly_ne i hi)
          let ellPoly : MvPolynomial (Vertex 4) K := ∑ s : Fin 15, C (ell s) * X (v4Low s)
          have hG_ker : ∀ w : Vertex 4 → K, (∑ s : Fin 15, ell s * w (v4Low s) = 0) → eval w G = 0 := by
            intro w hw; obtain ⟨η, hη⟩ := hell_im w hw
            have hev := congrArg (MvPolynomial.eval η) hG20; rw [map_zero, eval_aeval_s14] at hev
            have hτ : (fun v ↦ eval η (tauUpPoly R b 2 v)) = tauUp R b η 2 := funext fun v ↦ eval_tauUpPoly R b η 2 v
            rw [hτ] at hev
            have hag : eval (tauUp R b η 2) G = eval w G := by
              rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_; congr 1
              refine Finset.prod_congr rfl fun v _ ↦ ?_
              by_cases hvt : v = top4V
              · subst hvt; have := MvPolynomial.monomial_le_degreeOf top4V hs; rw [hG_top] at this
                have : s top4V = 0 := by omega
                rw [this, pow_zero, pow_zero]
              · rw [hη v hvt]
            rwa [← hag]
          obtain ⟨G₀, hG_fac, hG0_ker_ne⟩ := codim1_squarefree_of_multiaffine hG_ne hG_MA hG_top ell
            ⟨⟨q1.1 + 11, by omega⟩, hl1⟩ hG_ker
          have hG0_ne : G₀ ≠ 0 := fun h0 ↦ hG_ne (by rw [hG_fac, h0, mul_zero])
          have hell_ne : ellPoly ≠ 0 := fun h0 ↦ by
            have := congrArg (MvPolynomial.eval (Pi.single (lagW3 q1) (1 : K))) h0
            simp only [ellPoly, map_sum, map_mul, eval_C, eval_X, map_zero, Pi.single_apply] at this
            rw [Finset.sum_eq_single ⟨q1.1 + 11, by omega⟩] at this
            · simp [v4Low_lagW3] at this; exact hl1 this
            · intro s _ hs; rw [ite_eq_right (fun h' ↦ hs (v4Low_injective (h'.trans (v4Low_lagW3 q1).symm))), mul_zero]
            · intro h'; exact absurd (Finset.mem_univ _) h'
          have hG0_top : G₀.degreeOf top4V = 0 := by
            have h1 := hG_top; rw [hG_fac, degreeOf_mul_eq_aw3 _ hell_ne hG0_ne] at h1; omega
          have hG0_MA : ∀ v, G₀.degreeOf v ≤ 1 := fun v ↦ by
            have h1 := hG_MA v; rw [hG_fac, degreeOf_mul_eq_aw3 _ hell_ne hG0_ne] at h1; omega
          have hG02_ne : aeval (tauUpPoly R b 2) G₀ ≠ 0 := by
            intro h0; obtain ⟨w, hw_ker, hw_ne⟩ := hG0_ker_ne; obtain ⟨η, hη⟩ := hell_im w hw_ker
            have hev := congrArg (MvPolynomial.eval η) h0; rw [map_zero, eval_aeval_s14] at hev
            have hτ : (fun v ↦ eval η (tauUpPoly R b 2 v)) = tauUp R b η 2 := funext fun v ↦ eval_tauUpPoly R b η 2 v
            rw [hτ] at hev
            have hag : eval (tauUp R b η 2) G₀ = eval w G₀ := by
              rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_; congr 1
              refine Finset.prod_congr rfl fun v _ ↦ ?_
              by_cases hvt : v = top4V
              · subst hvt; have := MvPolynomial.monomial_le_degreeOf top4V hs; rw [hG0_top] at this
                have : s top4V = 0 := by omega
                rw [this, pow_zero, pow_zero]
              · rw [hη v hvt]
            rw [hag] at hev; exact hw_ne hev
          have hrel_Dr : ∀ η : Vertex 5 → K,
              ell ⟨q1.1 + 11, by omega⟩ * eval (lowEta η ((2 : Fin 5).succAbove q1)) Dr +
              ell ⟨q2.1 + 11, by omega⟩ * eval (lowEta η ((2 : Fin 5).succAbove q2)) Dr = 0 := by
            let DrPoly : MvPolynomial (Vertex 5) K :=
              C (ell ⟨q1.1 + 11, by omega⟩) *
                aeval (fun v : Vertex 4 ↦ if v = top4V then 0 else X (Fin.insertNth (α := fun _ ↦ Bool) ((2 : Fin 5).succAbove q1) false v)) Dr +
              C (ell ⟨q2.1 + 11, by omega⟩) *
                aeval (fun v : Vertex 4 ↦ if v = top4V then 0 else X (Fin.insertNth (α := fun _ ↦ Bool) ((2 : Fin 5).succAbove q2) false v)) Dr
            have hprod0 : (aeval (tauUpPoly R b i) G * aeval (tauUpPoly R b 2) G₀ * W_i2) * DrPoly = 0 := by
              refine MvPolynomial.funext fun η ↦ ?_
              simp only [W_i2, DrPoly, map_mul, map_add, map_sub, map_zero, eval_C, eval_aeval_s14]
              have hτ (m' : Fin 5) : (fun v ↦ eval η (tauUpPoly R b m' v)) = tauUp R b η m' :=
                funext fun v ↦ eval_tauUpPoly R b η m' v
              simp only [hτ]
              by_cases hpre : eval (tauUp R b η i) G * eval (tauUp R b η 2) G₀ *
                  (eval (tauUp R b η i) H' * eval (tauUp R b η 2) L' -
                    eval (tauUp R b η 2) H' * eval (tauUp R b η i) L') = 0
              · rw [hpre, zero_mul]
              · have hGi_η : eval (tauUp R b η i) G ≠ 0 :=
                  left_ne_zero_of_mul (left_ne_zero_of_mul hpre)
                have hG02_η : eval (tauUp R b η 2) G₀ ≠ 0 :=
                  right_ne_zero_of_mul (left_ne_zero_of_mul hpre)
                have hW_η : eval (tauUp R b η i) H' * eval (tauUp R b η 2) L' -
                    eval (tauUp R b η 2) H' * eval (tauUp R b η i) L' ≠ 0 :=
                  right_ne_zero_of_mul hpre
                have hG2_η : eval (tauUp R b η 2) G = 0 := by
                  have := congrArg (MvPolynomial.eval η) hG20; rw [map_zero, eval_aeval_s14, hτ] at this; exact this
                have hrel_η := codim1_two_w3_equal_pole_rel_r_ge_2 hMAR hCR.consistent hΔR hαx hAx
                  h.hW0R h.hA1R h.hB1R hvanQ_pole hr2 hDr_van hk1 ha1 hk_lt ha_lt hinf_tau
                  hG_MA hG0_MA hH'_MA hL'_MA hH_eq hL_eq ell hG_fac hell_van hq12 hother
                  (hpole_eq_all η) hGi_η hG2_η hG02_η hW_η
                have hDr_ag (m' : Fin 5) : eval (fun v : Vertex 4 ↦ eval η (if v = top4V then 0 else X (Fin.insertNth m' false v))) Dr =
                    eval (lowEta η m') Dr := by
                  refine congrArg (fun f ↦ eval f Dr) (funext fun v ↦ ?_); unfold lowEta; split_ifs <;> simp
                rw [hDr_ag, hDr_ag, hrel_η, mul_zero]
            have hDrPoly0 := (mul_eq_zero.mp hprod0).resolve_left
              (mul_ne_zero (mul_ne_zero (hG_poly_ne i hi) hG02_ne) hW_ne)
            intro η; have hev := congrArg (MvPolynomial.eval η) hDrPoly0
            simp only [DrPoly, map_add, map_mul, map_zero, eval_C, eval_aeval_s14] at hev
            have hDr_ag (m' : Fin 5) : eval (fun v : Vertex 4 ↦ eval η (if v = top4V then 0 else X (Fin.insertNth m' false v))) Dr =
                eval (lowEta η m') Dr := by
              refine congrArg (fun f ↦ eval f Dr) (funext fun v ↦ ?_); unfold lowEta; split_ifs <;> simp
            rwa [hDr_ag, hDr_ag] at hev
          by_cases hlt : ((2 : Fin 5).succAbove q1).1 < ((2 : Fin 5).succAbove q2).1
          · exact false_of_dr_nonadj_eq_r_ge_2 h hr2 hαx hDr_ne
              (by omega : ((2 : Fin 5).succAbove q1).1 + 2 ≤ ((2 : Fin 5).succAbove q2).1)
              (neg_ne_zero.mpr (div_ne_zero hl2 hl1)) fun η ↦ by
                have h1 := hrel_Dr η; field_simp [hl1]; linear_combination h1
          · exact false_of_dr_nonadj_eq_r_ge_2 h hr2 hαx hDr_ne
              (by omega : ((2 : Fin 5).succAbove q2).1 + 2 ≤ ((2 : Fin 5).succAbove q1).1)
              (neg_ne_zero.mpr (div_ne_zero hl1 hl2)) fun η ↦ by
                have h1 := hrel_Dr η; field_simp [hl2]; linear_combination h1
      refine hprop_of_V0 {0, 2, 4} (fun j hj ↦ ?_) (fun i hi j hj η ↦ ?_) (fun c hc ↦
        (dual_03_of_middle_face (Q := R) (b := b) hg_0 hg_1 hg_2 hg_3 hW23 (S_out := {0, 4})
          (S_in := {0, 2, 4}) (by decide) (by decide)).2.2 (by decide) ha_nz c hc)
      · rcases (by decide : ∀ j ∈ ({0, 2, 4} : Finset (Fin 5)), j = 0 ∨ j = 2 ∨ j = 4) j hj with rfl | rfl | rfl
        · exact hL'_poly_ne 0 (Or.inl rfl)
        · exact hL'_ne_of_codim1 2 ell ⟨⟨q1.1 + 11, by omega⟩, hl1⟩ hell_im (hpair_2 0 (Or.inl rfl))
        · exact hL'_poly_ne 4 (Or.inr rfl)
      · have hi' : i = 0 ∨ i = 4 := by simpa using hi
        rcases (by decide : ∀ j ∈ ({0, 2, 4} : Finset (Fin 5)), j = 0 ∨ j = 2 ∨ j = 4) j hj with rfl | rfl | rfl
        · exact hpair_04 i 0 hi (by decide) η
        · exact hpair_2 i hi' η
        · exact hpair_04 i 4 hi (by decide) η
    -- Now dispatch the 4 remaining cases `(I, II, III, IV)`!
    by_cases ha3_0 : a 3 = 0
    · by_cases ha1_0 : a 1 = 0
      · -- **Case (I): `a 3 = 0, a 1 = 0, a 4 = 0`, so `a 2 ≠ 0`!**
        have ha4_0 : a 4 = 0 := by by_contra h4; exact h14_one (Or.inr ⟨ha1_0, h4⟩)
        have ha2_ne : a 2 ≠ 0 := by
          fin_cases k₀
          · exact absurd ha0 ha_k0
          · exact absurd ha1_0 ha_k0
          · exact ha_k0
          · exact absurd ha3_0 ha_k0
          · exact absurd ha4_0 ha_k0
          · exact absurd ha5 ha_k0
        have hdual04 := (dual_03_of_04_eig (Q := R) (b := b) hg_0 hg_1 hg_2 hg_3 hg03
          ha0 ha5 (Or.inl ha2_ne) hW23).1
        have htrans04 := transInv_of_hpair_asym (R := R) (b := b) (S_out := {0, 4}) (S_in := {0, 4})
          hsurj.1 hH'_top hL'_top hL'_ne hrel
          (fun j hj ↦ hL'_poly_ne j (by simpa using hj))
          (fun i hi j hj η ↦ hpair_04 i j hi hj η)
        -- Every `w` with `P₁(w) = 0` (`g 0 * w(lagW3 0) + g 3 * w(lagW3 3) - g 0 * g 3 * w(w2V 2) = 0`) is in `kerImgClosure {0, 4}`!
        let P1 : MvPolynomial (Vertex 4) K :=
          C (g 0) * X (lagW3 0) + C (g 3) * X (lagW3 3) - C (g 0 * g 3) * X (w2V 2)
        have hP1_fn (P : MvPolynomial (Vertex 4) K) {dP : ℕ} (hPne : P ≠ 0) (hPh : P.IsHomogeneous dP)
            (hPMA : ∀ v, P.degreeOf v ≤ 1) (hPtop : P.degreeOf top4V = 0)
            (hPinv : ∀ u ∈ kerImgClosureAsym {0, 4} {0, 4} R b, ∀ w, eval (w + u) P = eval w P) :
            (∃ α : K, α ≠ 0 ∧ P = C α) ∨ (∃ α : K, α ≠ 0 ∧ P = C α * P1) := by
          -- First kill every variable other than `w2V 2, lagW3 0, lagW3 3`:
          have hkill_other (v : Vertex 4) (hv1 : v ≠ w2V 2) (hv2 : v ≠ lagW3 0) (hv3 : v ≠ lagW3 3) : P.degreeOf v = 0 := by
            by_cases hvt : v = top4V; · exact hvt ▸ hPtop
            have hmem : (Pi.single v (1 : K) : Vertex 4 → K) ∈ kerImgClosureAsym {0, 4} {0, 4} R b := by
              rw [← kerImgClosure_eq_asym]
              refine mem_subspace_of_forall_dual_eq_zero _ (fun _ hu ↦ kerImgClosure_top_eq_zero hu)
                (Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (Ne.symm hvt) 1) fun c hc ↦ ?_
              obtain ⟨h0, h1, h2, h3, h4, h5, h6, _, h8, h9, h10, h12, h13, _⟩ := hdual04 c hc
              have hfr15 : (List.finRange 15 : List (Fin 15)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] := by decide
              rw [Fin.sum_univ_def, hfr15]
              have hv7 : v4Low 7 ≠ v := by rw [show (7 : Fin 15) = ⟨(2 : Fin 6).1 + 5, by omega⟩ from rfl, v4Low_w2V 2]; exact hv1.symm
              have hv11 : v4Low 11 ≠ v := by rw [show (11 : Fin 15) = ⟨(0 : Fin 4).1 + 11, by omega⟩ from rfl, v4Low_lagW3 0]; exact hv2.symm
              have hv14 : v4Low 14 ≠ v := by rw [show (14 : Fin 15) = ⟨(3 : Fin 4).1 + 11, by omega⟩ from rfl, v4Low_lagW3 3]; exact hv3.symm
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                h0, h1, h2, h3, h4, h5, h6, h8, h9, h10, h12, h13, zero_mul, zero_add,
                Pi.single_eq_of_ne hv7, Pi.single_eq_of_ne hv11, Pi.single_eq_of_ne hv14, mul_zero]
            have hk : killVarBT v P = P := MvPolynomial.funext fun w ↦ by
              rw [eval_killVarBT]
              have hupd : w + (-w v) • (Pi.single v (1 : K) : Vertex 4 → K) = update w v 0 := by
                funext u; by_cases hu : u = v; · subst hu; simp [update_self]
                · simp [hu, Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hu]
              rw [← hupd]; exact hPinv _ (Submodule.smul_mem _ (-w v) hmem) w
            rw [← hk]; exact degreeOf_killVarBT_self v P
          -- Every `w` agrees with `update (0 : Vertex 4 → K) (lagW3 0) (eval w P1 / g 0)` mod `kerImgClosure {0, 4}`!
          have heval_eq (w : Vertex 4 → K) : eval w P = eval (Pi.single (lagW3 0) (eval w P1 / g 0)) P := by
            let u : Vertex 4 → K := fun v ↦
              if v = w2V 2 then -w (w2V 2)
              else if v = lagW3 3 then -w (lagW3 3)
              else if v = lagW3 0 then eval w P1 / g 0 - w (lagW3 0)
              else 0
            have hu_mem : u ∈ kerImgClosureAsym {0, 4} {0, 4} R b := by
              rw [← kerImgClosure_eq_asym]
              refine mem_subspace_of_forall_dual_eq_zero _ (fun _ hu ↦ kerImgClosure_top_eq_zero hu)
                (by simp [u, show top4V ≠ w2V 2 by decide,
                  show top4V ≠ lagW3 3 by decide, show top4V ≠ lagW3 0 by decide]) fun c hc ↦ ?_
              obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h12, h13, h14⟩ := hdual04 c hc
              have hfr15 : (List.finRange 15 : List (Fin 15)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] := by decide
              rw [Fin.sum_univ_def, hfr15]
              have hv7 : v4Low 7 = w2V 2 := by decide
              have hv11 : v4Low 11 = lagW3 0 := by decide
              have hv14 : v4Low 14 = lagW3 3 := by decide
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
                h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h12, h13, zero_mul, zero_add,
                hv7, hv11, hv14]
              simp only [u, P1, map_sub, map_add, map_mul, eval_C, eval_X,
                show (lagW3 0 : Vertex 4) ≠ w2V 2 by decide, show (lagW3 0 : Vertex 4) ≠ lagW3 3 by decide,
                show (lagW3 3 : Vertex 4) ≠ w2V 2 by decide, ↓reduceIte]
              have h14' : c 14 = c 11 * g 3 / g 0 := eq_div_of_mul_eq hg_0 h14
              rw [h14']; field_simp [hg_0]; ring
            have h1 := (hPinv u hu_mem w).symm
            rw [h1, eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ ?_; congr 1
            refine Finset.prod_congr rfl fun v _ ↦ ?_
            by_cases hv : v = w2V 2 ∨ v = lagW3 0 ∨ v = lagW3 3
            · rcases hv with rfl | rfl | rfl <;>
                simp [u, show (w2V 2 : Vertex 4) ≠ lagW3 0 by decide, show (w2V 2 : Vertex 4) ≠ lagW3 3 by decide,
                  show (lagW3 0 : Vertex 4) ≠ w2V 2 by decide, show (lagW3 0 : Vertex 4) ≠ lagW3 3 by decide,
                  show (lagW3 3 : Vertex 4) ≠ lagW3 0 by decide, show (lagW3 3 : Vertex 4) ≠ w2V 2 by decide]
            · push Not at hv
              have := MvPolynomial.monomial_le_degreeOf v hs; rw [hkill_other v hv.1 hv.2.1 hv.2.2] at this
              have : s v = 0 := by omega
              rw [this, pow_zero, pow_zero]
          -- By `hPh` and `hPMA (lagW3 0) ≤ 1`, `dP = 0` (`C α`) or `dP = 1` (`C α * P1`)!
          have hdle : dP ≤ 1 := by
            obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hPne
            have hsum := isHomog_sum_eq_s14 hPh (MvPolynomial.mem_support_iff.mp hs)
            -- `eval (Pi.single (lagW3 0) t) P = α * t ^ dP` is degree `≤ 1` in `t`!
            by_contra hgt; push Not at hgt
            have hdeg_ge2 : 2 ≤ dP := by omega
            have h0_ev : ∀ t : K, eval (Pi.single (lagW3 0) t) P = 0 := fun t ↦ by
              rw [eval_eq']; refine Finset.sum_eq_zero fun s' hs' ↦ ?_
              by_cases hall0 : ∀ v ≠ lagW3 0, s' v = 0
              · have hs0 : s' (lagW3 0) = dP := by
                  have := isHomog_sum_eq_s14 hPh (MvPolynomial.mem_support_iff.mp hs')
                  rw [Finsupp.sum_of_support_subset _ (fun v hv ↦ Finset.mem_singleton.mpr (by
                    by_contra hne; exact (Finsupp.mem_support_iff.mp hv) (hall0 v hne))) _ (fun _ _ ↦ rfl),
                    Finset.sum_singleton] at this
                  exact this
                have := (MvPolynomial.monomial_le_degreeOf (lagW3 0) hs').trans (hPMA (lagW3 0)); omega
              · push Not at hall0; obtain ⟨v, hv_ne, hv_nz⟩ := hall0
                have hprod0 : ∏ w : Vertex 4, (Pi.single (lagW3 0) t : Vertex 4 → K) w ^ s' w = 0 :=
                  Finset.prod_eq_zero (Finset.mem_univ v) (by rw [Pi.single_eq_of_ne hv_ne, zero_pow hv_nz])
                rw [hprod0, mul_zero]
            exact hPne (MvPolynomial.funext fun w ↦ by rw [heval_eq w, h0_ev, map_zero])
          rcases (show dP = 0 ∨ dP = 1 by omega) with rfl | rfl
          · have h1 : ∀ s ∈ P.support, s = 0 := fun s hs ↦ Finsupp.ext fun v ↦ by
              have hsum : ∑ w' ∈ s.support, s w' = 0 := isHomog_sum_eq_s14 hPh (MvPolynomial.mem_support_iff.mp hs)
              by_contra hne
              have hle := Finset.single_le_sum (f := fun w' ↦ s w') (fun _ _ ↦ Nat.zero_le _)
                (Finsupp.mem_support_iff.mpr hne)
              have hpos := Nat.pos_of_ne_zero hne; omega
            have hconst (y : Vertex 4 → K) : eval y P = eval 0 P := by
              rw [eval_eq', eval_eq']; refine Finset.sum_congr rfl fun s hs ↦ by rw [h1 s hs]; simp
            left; refine ⟨eval 0 P, ?_, MvPolynomial.funext fun w ↦ ?_⟩
            · intro h0; exact hPne (MvPolynomial.funext fun w ↦ by rw [hconst w, h0, map_zero])
            · rw [eval_C, hconst w]
          · right
            let α : K := eval (Pi.single (lagW3 0) 1) P / g 0
            have hP_eq : P = C α * P1 := MvPolynomial.funext fun w ↦ by
              rw [heval_eq w, map_mul, eval_C]
              have hlin (t : K) : eval (Pi.single (lagW3 0) t) P = t * eval (Pi.single (lagW3 0) 1) P := by
                have hsm : Pi.single (lagW3 0) t = t • (Pi.single (lagW3 0) (1 : K) : Vertex 4 → K) := by
                  funext v; simp [Pi.smul_apply, Pi.single_apply]
                rw [hsm, eval_eq', eval_eq', Finset.mul_sum]
                refine Finset.sum_congr rfl fun s hs ↦ ?_
                have hs1 : s.sum (fun _ k ↦ k) = 1 := isHomog_sum_eq_s14 hPh (MvPolynomial.mem_support_iff.mp hs)
                have hprod : (∏ v : Vertex 4, (t * (Pi.single (lagW3 0) (1 : K) : Vertex 4 → K) v) ^ s v) =
                    t * ∏ v : Vertex 4, (Pi.single (lagW3 0) (1 : K) : Vertex 4 → K) v ^ s v := by
                  simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
                  have hsum : ∑ v : Vertex 4, s v = 1 := by rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hs1
                  rw [hsum, pow_one]
                simp only [Pi.smul_apply, smul_eq_mul, hprod]; ring
              rw [hlin]; dsimp only [α]; field_simp [hg_0]
            have hα_ne : α ≠ 0 := fun h0 ↦ hPne (by rw [hP_eq, h0, map_zero, zero_mul])
            exact ⟨α, hα_ne, hP_eq⟩
        have hkill_P1_04 {αH αL : K} (hαH : αH ≠ 0) (hαL : αL ≠ 0)
            (hHL : (H' = C αH ∧ L' = C αL * P1) ∨ (H' = C αH * P1 ∧ L' = C αL)) : False := by
          -- Use `polePath_partialFrac_of_P1_pair` on `(0, 4)` + `hW2Q_sum` (works for ALL `g 0, g 3 ≠ 0`, incl. `g 0 = g 3`!)
          have hP1_hom : P1.IsHomogeneous 1 := by
            have h1 : (C (g 0) * X (lagW3 0) : MvPolynomial (Vertex 4) K).IsHomogeneous 1 := by
              simpa using (isHomogeneous_C (Vertex 4) (g 0)).mul (isHomogeneous_X K (lagW3 0))
            have h2 : (C (g 3) * X (lagW3 3) : MvPolynomial (Vertex 4) K).IsHomogeneous 1 := by
              simpa using (isHomogeneous_C (Vertex 4) (g 3)).mul (isHomogeneous_X K (lagW3 3))
            have h3 : (C (g 0 * g 3) * X (w2V 2) : MvPolynomial (Vertex 4) K).IsHomogeneous 1 := by
              simpa using (isHomogeneous_C (Vertex 4) (g 0 * g 3)).mul (isHomogeneous_X K (w2V 2))
            exact (h1.add h2).sub h3
          have hP1_top : P1.degreeOf top4V = 0 := by
            dsimp only [P1]
            refine Nat.eq_zero_of_le_zero ((MvPolynomial.degreeOf_sub_le top4V _ _).trans (max_le ?_ ?_))
            · refine (MvPolynomial.degreeOf_add_le top4V _ _).trans (max_le ?_ ?_)
              · exact (MvPolynomial.degreeOf_mul_le top4V _ _).trans (by
                  rw [MvPolynomial.degreeOf_C, zero_add, MvPolynomial.degreeOf_X_of_ne (by decide : top4V ≠ lagW3 0)])
              · exact (MvPolynomial.degreeOf_mul_le top4V _ _).trans (by
                  rw [MvPolynomial.degreeOf_C, zero_add, MvPolynomial.degreeOf_X_of_ne (by decide : top4V ≠ lagW3 3)])
            · exact (MvPolynomial.degreeOf_mul_le top4V _ _).trans (by
                rw [MvPolynomial.degreeOf_C, zero_add, MvPolynomial.degreeOf_X_of_ne (by decide : top4V ≠ w2V 2)])
          have hP1_w3 (q : Fin 4) : pderiv (lagW3 q) P1 = C (g q) := by
            fin_cases q <;> simp [P1, pderiv_C_mul, pderiv_X, hg_1, hg_2,
              show (lagW3 0 : Vertex 4) ≠ lagW3 3 by decide,
              show (lagW3 0 : Vertex 4) ≠ w2V 2 by decide, show (lagW3 1 : Vertex 4) ≠ lagW3 0 by decide,
              show (lagW3 1 : Vertex 4) ≠ lagW3 3 by decide, show (lagW3 1 : Vertex 4) ≠ w2V 2 by decide,
              show (lagW3 2 : Vertex 4) ≠ lagW3 0 by decide, show (lagW3 2 : Vertex 4) ≠ lagW3 3 by decide,
              show (lagW3 2 : Vertex 4) ≠ w2V 2 by decide, show (lagW3 3 : Vertex 4) ≠ lagW3 0 by decide,
              show (lagW3 3 : Vertex 4) ≠ w2V 2 by decide]
          have hP1_04 (η' : Vertex 5 → K) : eval (tauUp R b η' 0) P1 = eval (tauUp R b η' 4) P1 := by
            have h1 := hpair_04 0 4 (by decide) (by decide) η'
            rcases hHL with ⟨hH', hL'⟩ | ⟨hH', hL'⟩
            · rw [hH', hL'] at h1; simp only [map_mul, eval_C] at h1
              exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -h1)).resolve_left (mul_ne_zero hαH hαL))
            · rw [hH', hL'] at h1; simp only [map_mul, eval_C] at h1
              exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h1)).resolve_left (mul_ne_zero hαH hαL))
          have hHL_orig :
              (homogPartBT k (shiftPolyBT U (topAt c R)) = G * C αH ∧
               homogPartBT a_ord (shiftPolyBT U (pderiv top4V R)) = G * (C αL * P1)) ∨
              (homogPartBT k (shiftPolyBT U (topAt c R)) = G * (C αH * P1) ∧
               homogPartBT a_ord (shiftPolyBT U (pderiv top4V R)) = G * C αL) := by
            rcases hHL with ⟨hH', hL'⟩ | ⟨hH', hL'⟩
            · left; exact ⟨by rw [← hH', ← hH_eq], by rw [← hL', ← hL_eq]⟩
            · right; exact ⟨by rw [← hH', ← hH_eq], by rw [← hL', ← hL_eq]⟩
          set x_pole := xShift0 R x 0
          set α := eval (midTriple x) (allDegAlpha R)
          let poleCPoly (m' : Fin 5) : MvPolynomial (Vertex 5) K :=
            ∑ v ∈ Finset.univ.erase bot4V,
              C (MvPolynomial.eval (poleZ x_pole) (pderiv v (pderiv top4V R))) *
                (if v = top4V then 0 else X (Fin.insertNth m' false v))
          have hev_C (m' : Fin 5) (η : Vertex 5 → K) :
              eval η (poleCPoly m') = poleCForm R x_pole m' η := by
            dsimp only [poleCPoly, poleCForm]
            rw [map_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [map_mul, eval_C]; congr 1; unfold lowEta; split_ifs <;> simp
          have hC_single_true (m' : Fin 5) (u : Vertex 5) (hu : u m' = true) :
              poleCForm R x_pole m' (Pi.single u (1 : K)) = 0 := by
            dsimp only [poleCForm]; refine Finset.sum_eq_zero fun v _ ↦ ?_
            unfold lowEta; split_ifs with hvt
            · ring
            · have hne : Fin.insertNth (α := fun _ ↦ Bool) m' false v ≠ u := fun h' ↦ by
                have := congrFun h' m'; rw [Fin.insertNth_apply_same, hu] at this; exact Bool.false_ne_true this
              rw [Pi.single_eq_of_ne hne, mul_zero]
          have hC_single_false (m' : Fin 5) (u : Vertex 5) (hu : u m' = false)
              (hv_bot : Fin.removeNth m' u ≠ bot4V) (hv_top : Fin.removeNth m' u ≠ top4V) :
              poleCForm R x_pole m' (Pi.single u (1 : K)) =
                eval (poleZ x_pole) (pderiv (Fin.removeNth m' u) (pderiv top4V R)) := by
            dsimp only [poleCForm]
            rw [Finset.sum_eq_single (Fin.removeNth m' u)]
            · unfold lowEta; rw [ite_eq_right hv_top]
              have hins : Fin.insertNth (α := fun _ ↦ Bool) m' false (Fin.removeNth m' u) = u := by
                ext k'; by_cases hk : k' = m'
                · subst hk; rw [Fin.insertNth_apply_same, hu]
                · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hk
                  rw [Fin.insertNth_apply_succAbove, Fin.removeNth_apply]
              rw [hins, Pi.single_eq_same, mul_one]
            · intro v _ hne
              unfold lowEta; split_ifs with hvt
              · ring
              · have hne_u : Fin.insertNth (α := fun _ ↦ Bool) m' false v ≠ u := fun h' ↦
                  hne (by have := congrArg (Fin.removeNth m') h'; simpa using this)
                rw [Pi.single_eq_of_ne hne_u, mul_zero]
            · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨hv_bot, Finset.mem_univ _⟩) hnot
          let DrPoly (m' : Fin 5) : MvPolynomial (Vertex 5) K :=
            aeval (fun v : Vertex 4 ↦ if v = top4V then 0 else X (Fin.insertNth m' false v)) Dr
          have hev_Dr (m' : Fin 5) (η : Vertex 5 → K) :
              eval η (DrPoly m') = eval (lowEta η m') Dr := by
            dsimp only [DrPoly]; rw [eval_aeval_s14]
            refine congrArg (fun f ↦ eval f Dr) (funext fun v ↦ ?_)
            unfold lowEta; split_ifs <;> simp
          -- Residue extraction at any `η` where `G(τ_0 η) ≠ 0` and `G(τ_4 η) ≠ 0`!
          have hres_04 (η : Vertex 5 → K) (hG0 : eval (tauUp R b η 0) G ≠ 0)
              (hG4 : eval (tauUp R b η 4) G ≠ 0) (c₀ : K) :
              ∑ m' ∈ ({0, 1, 3, 4} : Finset (Fin 5)).filter
                (fun m' ↦ poleCForm R x_pole m' η = c₀),
                (if m' = 0 then -(g 0 * eval (lowEta η 0) Dr)
                 else if m' = 1 then g 0 * eval (lowEta η 1) Dr
                 else if m' = 3 then -(g 3 * eval (lowEta η 3) Dr)
                 else if m' = 4 then g 3 * eval (lowEta η 4) Dr
                 else 0) = 0 := by
            obtain ⟨K_c, B, hpf⟩ := polePath_partialFrac_of_P1_pair hMAR hCR.consistent hΔR hαx hAx
              h.hW0R h.hA1R h.hB1R hvanQ_pole hr2 hDr_van hk1 ha1 hk_lt ha_lt hαH hαL
              hG_MA hG_top hP1_hom hP1_top hP1_w3 hHL_orig hP1_04 hinf_tau hG0 hG4
            let B' : Finset K := insert (-(poleCForm R x_pole 2 η / α)) B
            refine partialFrac_sum_res_eq_zero (S := ({0, 1, 3, 4} : Finset (Fin 5)))
              (K_c := K_c) (B := B') hαx (fun t htB' hden ↦ ?_) c₀
            have htB : t ∉ B := fun hb ↦ htB' (Finset.mem_insert_of_mem hb)
            have hden_all (m' : Fin 5) : α * t + poleCForm R x_pole m' η ≠ 0 := by
              fin_cases m'
              · exact hden 0 (by decide)
              · exact hden 1 (by decide)
              · intro h0; apply htB'
                change α * t + poleCForm R x_pole 2 η = 0 at h0
                have ht_eq : t = -(poleCForm R x_pole 2 η / α) := by
                  apply mul_left_cancel₀ hαx; rw [mul_neg, mul_div_cancel₀ _ hαx]; linear_combination h0
                rw [ht_eq]; exact Finset.mem_insert_self _ B
              · exact hden 3 (by decide)
              · exact hden 4 (by decide)
            have h0 := hpf t htB hden_all
            rw [Fin.sum_univ_four, Fin.sum_univ_four] at h0
            simp only [show Fin.succAbove (0 : Fin 5) 0 = 1 by decide,
              show Fin.succAbove (0 : Fin 5) 3 = 4 by decide,
              show Fin.succAbove (4 : Fin 5) 0 = 0 by decide,
              show Fin.succAbove (4 : Fin 5) 3 = 3 by decide,
              hg_1, hg_2, zero_mul, zero_div, add_zero] at h0
            have hS : ({0, 1, 3, 4} : Finset (Fin 5)) = {0, 1, 3, 4} := rfl
            simp only [Finset.sum_insert (by decide : (0 : Fin 5) ∉ ({1, 3, 4} : Finset (Fin 5))),
              Finset.sum_insert (by decide : (1 : Fin 5) ∉ ({3, 4} : Finset (Fin 5))),
              Finset.sum_insert (by decide : (3 : Fin 5) ∉ ({4} : Finset (Fin 5))),
              Finset.sum_singleton, ↓reduceIte,
              show (1 : Fin 5) ≠ 0 by decide, show (3 : Fin 5) ≠ 0 by decide, show (3 : Fin 5) ≠ 1 by decide,
              show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 1 by decide, show (4 : Fin 5) ≠ 3 by decide]
            linear_combination h0
          -- Helper: `DrPoly m' = 0` contradicts `hDr_ne`!
          have hfalse_of_DrPoly (m' : Fin 5) (h0 : DrPoly m' = 0) : False := by
            apply hDr_ne; refine MvPolynomial.funext fun w ↦ ?_
            let η : Vertex 5 → K := fun u ↦ if u m' = false then w (Fin.removeNth m' u) else 0
            have hL : lowEta η m' = update w top4V 0 := by
              funext v; unfold lowEta; by_cases hv : v = top4V <;> simp [hv, η]
            have hev := congrArg (MvPolynomial.eval η) h0
            rw [hev_Dr, hL, map_zero] at hev
            have htop_ev : eval (update w top4V 0) Dr = eval w Dr := by
              have hk : killVarBT top4V Dr = Dr := by
                ext s; rw [coeff_killVarBT]; split_ifs with hs
                · rfl
                · by_contra hne'; have := monomial_le_degreeOf top4V (mem_support_iff.mpr (Ne.symm hne')); omega
              rw [← eval_killVarBT, hk]
            rw [htop_ev] at hev; exact hev.trans (map_zero _).symm
          -- Helper: `eval η (tauUpPoly R b m' ▸ G)` shorthand
          have hGev (m' : Fin 5) (η : Vertex 5 → K) :
              eval η (aeval (tauUpPoly R b m') G) = eval (tauUp R b η m') G := by
            rw [eval_aeval_s14]; exact congrArg (fun f ↦ eval f G) (funext fun v ↦ eval_tauUpPoly R b η m' v)
          -- Split on `c_q := eval (poleZ x_pole) (pderiv (singV q) (pderiv top4V R))` using `hW2Q_sum`!
          let cS (q : Fin 4) : K := eval (poleZ x_pole) (pderiv (singV q) (pderiv top4V R))
          have hc_ne_poly (m₁ m₂ : Fin 5) (u : Vertex 5)
              (hdiff : poleCForm R x_pole m₁ (Pi.single u 1) ≠ poleCForm R x_pole m₂ (Pi.single u 1)) :
              poleCPoly m₁ - poleCPoly m₂ ≠ 0 := fun h0 ↦ hdiff (by
            have := congrArg (MvPolynomial.eval (Pi.single u (1 : K))) h0
            rw [map_sub, map_zero, hev_C, hev_C] at this; exact sub_eq_zero.mp this)
          by_cases hc0 : cS 0 ≠ 0
          · -- `u = 10000` isolates `m = 0` from `{1, 3, 4}`!
            let u0 : Vertex 5 := ![true, false, false, false, false]
            have hC0_u : poleCForm R x_pole 0 (Pi.single u0 1) = 0 := hC_single_true 0 u0 rfl
            have hC1_u : poleCForm R x_pole 1 (Pi.single u0 1) = cS 0 := by
              rw [hC_single_false 1 u0 rfl (by decide) (by decide)]
              exact congrArg (fun v ↦ eval (poleZ x_pole) (pderiv v (pderiv top4V R))) (by decide)
            have hC3_u : poleCForm R x_pole 3 (Pi.single u0 1) = cS 0 := by
              rw [hC_single_false 3 u0 rfl (by decide) (by decide)]
              exact congrArg (fun v ↦ eval (poleZ x_pole) (pderiv v (pderiv top4V R))) (by decide)
            have hC4_u : poleCForm R x_pole 4 (Pi.single u0 1) = cS 0 := by
              rw [hC_single_false 4 u0 rfl (by decide) (by decide)]
              exact congrArg (fun v ↦ eval (poleZ x_pole) (pderiv v (pderiv top4V R))) (by decide)
            set Pbad : MvPolynomial (Vertex 5) K :=
              aeval (tauUpPoly R b 0) G * aeval (tauUpPoly R b 4) G *
                (poleCPoly 0 - poleCPoly 1) * (poleCPoly 0 - poleCPoly 3) * (poleCPoly 0 - poleCPoly 4)
            have hPbad_ne : Pbad ≠ 0 :=
              mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hG_poly_ne 0 (Or.inl rfl))
                (hG_poly_ne 4 (Or.inr rfl)))
                (hc_ne_poly 0 1 u0 (by rw [hC0_u, hC1_u]; exact hc0.symm)))
                (hc_ne_poly 0 3 u0 (by rw [hC0_u, hC3_u]; exact hc0.symm)))
                (hc_ne_poly 0 4 u0 (by rw [hC0_u, hC4_u]; exact hc0.symm))
            have hprod0 : Pbad * DrPoly 0 = 0 := MvPolynomial.funext fun η ↦ by
              rw [map_mul, map_zero]
              by_cases hpb : eval η Pbad = 0
              · rw [hpb, zero_mul]
              · simp only [Pbad, map_mul, map_sub, hGev, hev_C] at hpb
                have hG0 : eval (tauUp R b η 0) G ≠ 0 := fun h0 ↦ hpb (by simp [h0])
                have hG4 : eval (tauUp R b η 4) G ≠ 0 := fun h0 ↦ hpb (by simp [h0])
                have h01 : poleCForm R x_pole 0 η ≠ poleCForm R x_pole 1 η := fun h0 ↦ hpb (by simp [h0])
                have h03 : poleCForm R x_pole 0 η ≠ poleCForm R x_pole 3 η := fun h0 ↦ hpb (by simp [h0])
                have h04 : poleCForm R x_pole 0 η ≠ poleCForm R x_pole 4 η := fun h0 ↦ hpb (by simp [h0])
                have hr := hres_04 η hG0 hG4 (poleCForm R x_pole 0 η)
                have hfilt : ({0, 1, 3, 4} : Finset (Fin 5)).filter
                    (fun m' ↦ poleCForm R x_pole m' η = poleCForm R x_pole 0 η) = {0} := by
                  ext m'; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl | rfl | rfl, heq⟩
                    · rfl
                    · exact absurd heq.symm h01
                    · exact absurd heq.symm h03
                    · exact absurd heq.symm h04
                  · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
                rw [hfilt, Finset.sum_singleton, ite_eq_left rfl, neg_eq_zero] at hr
                rw [hev_Dr, (mul_eq_zero.mp hr).resolve_left hg_0, mul_zero]
            exact hfalse_of_DrPoly 0 ((mul_eq_zero.mp hprod0).resolve_left hPbad_ne)
          push Not at hc0
          by_cases hc3 : cS 3 ≠ 0
          · -- `u = 00001` isolates `m = 4` from `{0, 1, 3}`!
            let u4 : Vertex 5 := ![false, false, false, false, true]
            have hC4_u : poleCForm R x_pole 4 (Pi.single u4 1) = 0 := hC_single_true 4 u4 rfl
            have hC0_u : poleCForm R x_pole 0 (Pi.single u4 1) = cS 3 := by
              rw [hC_single_false 0 u4 rfl (by decide) (by decide)]
              exact congrArg (fun v ↦ eval (poleZ x_pole) (pderiv v (pderiv top4V R))) (by decide)
            have hC1_u : poleCForm R x_pole 1 (Pi.single u4 1) = cS 3 := by
              rw [hC_single_false 1 u4 rfl (by decide) (by decide)]
              exact congrArg (fun v ↦ eval (poleZ x_pole) (pderiv v (pderiv top4V R))) (by decide)
            have hC3_u : poleCForm R x_pole 3 (Pi.single u4 1) = cS 3 := by
              rw [hC_single_false 3 u4 rfl (by decide) (by decide)]
              exact congrArg (fun v ↦ eval (poleZ x_pole) (pderiv v (pderiv top4V R))) (by decide)
            set Pbad : MvPolynomial (Vertex 5) K :=
              aeval (tauUpPoly R b 0) G * aeval (tauUpPoly R b 4) G *
                (poleCPoly 4 - poleCPoly 0) * (poleCPoly 4 - poleCPoly 1) * (poleCPoly 4 - poleCPoly 3)
            have hPbad_ne : Pbad ≠ 0 :=
              mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hG_poly_ne 0 (Or.inl rfl))
                (hG_poly_ne 4 (Or.inr rfl)))
                (hc_ne_poly 4 0 u4 (by rw [hC4_u, hC0_u]; exact hc3.symm)))
                (hc_ne_poly 4 1 u4 (by rw [hC4_u, hC1_u]; exact hc3.symm)))
                (hc_ne_poly 4 3 u4 (by rw [hC4_u, hC3_u]; exact hc3.symm))
            have hprod0 : Pbad * DrPoly 4 = 0 := MvPolynomial.funext fun η ↦ by
              rw [map_mul, map_zero]
              by_cases hpb : eval η Pbad = 0
              · rw [hpb, zero_mul]
              · simp only [Pbad, map_mul, map_sub, hGev, hev_C] at hpb
                have hG0 : eval (tauUp R b η 0) G ≠ 0 := fun h0 ↦ hpb (by simp [h0])
                have hG4 : eval (tauUp R b η 4) G ≠ 0 := fun h0 ↦ hpb (by simp [h0])
                have h40 : poleCForm R x_pole 4 η ≠ poleCForm R x_pole 0 η := fun h0 ↦ hpb (by simp [h0])
                have h41 : poleCForm R x_pole 4 η ≠ poleCForm R x_pole 1 η := fun h0 ↦ hpb (by simp [h0])
                have h43 : poleCForm R x_pole 4 η ≠ poleCForm R x_pole 3 η := fun h0 ↦ hpb (by simp [h0])
                have hr := hres_04 η hG0 hG4 (poleCForm R x_pole 4 η)
                have hfilt : ({0, 1, 3, 4} : Finset (Fin 5)).filter
                    (fun m' ↦ poleCForm R x_pole m' η = poleCForm R x_pole 4 η) = {4} := by
                  ext m'; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl | rfl | rfl, heq⟩
                    · exact absurd heq.symm h40
                    · exact absurd heq.symm h41
                    · exact absurd heq.symm h43
                    · rfl
                  · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inr rfl)), rfl⟩
                rw [hfilt, Finset.sum_singleton] at hr
                simp only [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 1 by decide,
                  show (4 : Fin 5) ≠ 3 by decide, ↓reduceIte] at hr
                rw [hev_Dr, (mul_eq_zero.mp hr).resolve_left hg_3, mul_zero]
            exact hfalse_of_DrPoly 4 ((mul_eq_zero.mp hprod0).resolve_left hPbad_ne)
          push Not at hc3
          -- `cS 0 = 0 ∧ cS 3 = 0`: by `hW2Q_sum`, `cS 1 ≠ 0 ∨ cS 2 ≠ 0`, separating `{0, 1}` from `{3, 4}`!
          have hsep : (poleCPoly 0 - poleCPoly 3 ≠ 0) ∧ (poleCPoly 0 - poleCPoly 4 ≠ 0) ∧
              (poleCPoly 1 - poleCPoly 3 ≠ 0) ∧ (poleCPoly 1 - poleCPoly 4 ≠ 0) := by
            have hc12 : cS 1 ≠ 0 ∨ cS 2 ≠ 0 := by
              by_contra hnot; push Not at hnot
              apply hW2Q_sum; rw [Fin.sum_univ_four]
              change cS 0 + cS 1 + cS 2 + cS 3 = 0
              rw [hc0, hnot.1, hnot.2, hc3]; ring
            rcases hc12 with hc1 | hc2
            · let u1 : Vertex 5 := ![false, true, false, false, false]
              have hC0 : poleCForm R x_pole 0 (Pi.single u1 1) = 0 := by
                rw [hC_single_false 0 u1 rfl (by decide) (by decide)]
                exact (congrArg (fun v ↦ eval (poleZ x_pole) (pderiv v (pderiv top4V R))) (by decide)).trans hc0
              have hC1 : poleCForm R x_pole 1 (Pi.single u1 1) = 0 := hC_single_true 1 u1 rfl
              have hC3 : poleCForm R x_pole 3 (Pi.single u1 1) = cS 1 := by
                rw [hC_single_false 3 u1 rfl (by decide) (by decide)]
                exact congrArg (fun v ↦ eval (poleZ x_pole) (pderiv v (pderiv top4V R))) (by decide)
              have hC4 : poleCForm R x_pole 4 (Pi.single u1 1) = cS 1 := by
                rw [hC_single_false 4 u1 rfl (by decide) (by decide)]
                exact congrArg (fun v ↦ eval (poleZ x_pole) (pderiv v (pderiv top4V R))) (by decide)
              exact ⟨hc_ne_poly 0 3 u1 (by rw [hC0, hC3]; exact hc1.symm),
                     hc_ne_poly 0 4 u1 (by rw [hC0, hC4]; exact hc1.symm),
                     hc_ne_poly 1 3 u1 (by rw [hC1, hC3]; exact hc1.symm),
                     hc_ne_poly 1 4 u1 (by rw [hC1, hC4]; exact hc1.symm)⟩
            · let u3 : Vertex 5 := ![false, false, false, true, false]
              have hC0 : poleCForm R x_pole 0 (Pi.single u3 1) = cS 2 := by
                rw [hC_single_false 0 u3 rfl (by decide) (by decide)]
                exact congrArg (fun v ↦ eval (poleZ x_pole) (pderiv v (pderiv top4V R))) (by decide)
              have hC1 : poleCForm R x_pole 1 (Pi.single u3 1) = cS 2 := by
                rw [hC_single_false 1 u3 rfl (by decide) (by decide)]
                exact congrArg (fun v ↦ eval (poleZ x_pole) (pderiv v (pderiv top4V R))) (by decide)
              have hC3 : poleCForm R x_pole 3 (Pi.single u3 1) = 0 := hC_single_true 3 u3 rfl
              have hC4 : poleCForm R x_pole 4 (Pi.single u3 1) = 0 := by
                rw [hC_single_false 4 u3 rfl (by decide) (by decide)]
                exact (congrArg (fun v ↦ eval (poleZ x_pole) (pderiv v (pderiv top4V R))) (by decide)).trans hc3
              exact ⟨hc_ne_poly 0 3 u3 (by rw [hC0, hC3]; exact hc2),
                     hc_ne_poly 0 4 u3 (by rw [hC0, hC4]; exact hc2),
                     hc_ne_poly 1 3 u3 (by rw [hC1, hC3]; exact hc2),
                     hc_ne_poly 1 4 u3 (by rw [hC1, hC4]; exact hc2)⟩
          set Pbad : MvPolynomial (Vertex 5) K :=
            aeval (tauUpPoly R b 0) G * aeval (tauUpPoly R b 4) G *
              (poleCPoly 0 - poleCPoly 3) * (poleCPoly 0 - poleCPoly 4) *
              (poleCPoly 1 - poleCPoly 3) * (poleCPoly 1 - poleCPoly 4)
          have hPbad_ne : Pbad ≠ 0 :=
            mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
              (hG_poly_ne 0 (Or.inl rfl)) (hG_poly_ne 4 (Or.inr rfl)))
              hsep.1) hsep.2.1) hsep.2.2.1) hsep.2.2.2
          have hpair_van (η : Vertex 5 → K) (hpb : eval η Pbad ≠ 0) :
              eval (lowEta η 1) Dr = eval (lowEta η 0) Dr ∧
              eval (lowEta η 4) Dr = eval (lowEta η 3) Dr := by
            simp only [Pbad, map_mul, map_sub, hGev, hev_C] at hpb
            have hG0 : eval (tauUp R b η 0) G ≠ 0 := fun h0 ↦ hpb (by simp [h0])
            have hG4 : eval (tauUp R b η 4) G ≠ 0 := fun h0 ↦ hpb (by simp [h0])
            have h03 : poleCForm R x_pole 0 η ≠ poleCForm R x_pole 3 η := fun h0 ↦ hpb (by simp [h0])
            have h04 : poleCForm R x_pole 0 η ≠ poleCForm R x_pole 4 η := fun h0 ↦ hpb (by simp [h0])
            have h13 : poleCForm R x_pole 1 η ≠ poleCForm R x_pole 3 η := fun h0 ↦ hpb (by simp [h0])
            have h14 : poleCForm R x_pole 1 η ≠ poleCForm R x_pole 4 η := fun h0 ↦ hpb (by simp [h0])
            constructor
            · by_cases h01 : poleCForm R x_pole 0 η = poleCForm R x_pole 1 η
              · have hr := hres_04 η hG0 hG4 (poleCForm R x_pole 0 η)
                have hfilt : ({0, 1, 3, 4} : Finset (Fin 5)).filter
                    (fun m' ↦ poleCForm R x_pole m' η = poleCForm R x_pole 0 η) = {0, 1} := by
                  ext m'; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl | rfl | rfl, heq⟩
                    · exact Or.inl rfl
                    · exact Or.inr rfl
                    · exact absurd heq.symm h03
                    · exact absurd heq.symm h04
                  · rintro (rfl | rfl)
                    · exact ⟨Or.inl rfl, rfl⟩
                    · exact ⟨Or.inr (Or.inl rfl), h01.symm⟩
                rw [hfilt, Finset.sum_pair (by decide : (0 : Fin 5) ≠ 1)] at hr
                simp only [↓reduceIte, show (1 : Fin 5) ≠ 0 by decide] at hr
                have hsub : g 0 * (eval (lowEta η 1) Dr - eval (lowEta η 0) Dr) = 0 := by linear_combination hr
                exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hg_0)
              · have hr0 := hres_04 η hG0 hG4 (poleCForm R x_pole 0 η)
                have hf0 : ({0, 1, 3, 4} : Finset (Fin 5)).filter
                    (fun m' ↦ poleCForm R x_pole m' η = poleCForm R x_pole 0 η) = {0} := by
                  ext m'; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl | rfl | rfl, heq⟩
                    · rfl
                    · exact absurd heq.symm h01
                    · exact absurd heq.symm h03
                    · exact absurd heq.symm h04
                  · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
                rw [hf0, Finset.sum_singleton, ite_eq_left rfl, neg_eq_zero] at hr0
                have hDr0 := (mul_eq_zero.mp hr0).resolve_left hg_0
                have hr1 := hres_04 η hG0 hG4 (poleCForm R x_pole 1 η)
                have hf1 : ({0, 1, 3, 4} : Finset (Fin 5)).filter
                    (fun m' ↦ poleCForm R x_pole m' η = poleCForm R x_pole 1 η) = {1} := by
                  ext m'; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl | rfl | rfl, heq⟩
                    · exact absurd heq h01
                    · rfl
                    · exact absurd heq.symm h13
                    · exact absurd heq.symm h14
                  · rintro rfl; exact ⟨Or.inr (Or.inl rfl), rfl⟩
                rw [hf1, Finset.sum_singleton] at hr1
                simp only [show (1 : Fin 5) ≠ 0 by decide, ↓reduceIte] at hr1
                have hDr1 := (mul_eq_zero.mp hr1).resolve_left hg_0
                rw [hDr1, hDr0]
            · by_cases h34 : poleCForm R x_pole 3 η = poleCForm R x_pole 4 η
              · have hr := hres_04 η hG0 hG4 (poleCForm R x_pole 3 η)
                have hfilt : ({0, 1, 3, 4} : Finset (Fin 5)).filter
                    (fun m' ↦ poleCForm R x_pole m' η = poleCForm R x_pole 3 η) = {3, 4} := by
                  ext m'; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl | rfl | rfl, heq⟩
                    · exact absurd heq h03
                    · exact absurd heq h13
                    · exact Or.inl rfl
                    · exact Or.inr rfl
                  · rintro (rfl | rfl)
                    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩
                    · exact ⟨Or.inr (Or.inr (Or.inr rfl)), h34.symm⟩
                rw [hfilt, Finset.sum_pair (by decide : (3 : Fin 5) ≠ 4)] at hr
                simp only [show (3 : Fin 5) ≠ 0 by decide, show (3 : Fin 5) ≠ 1 by decide,
                  show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 1 by decide,
                  show (4 : Fin 5) ≠ 3 by decide, ↓reduceIte] at hr
                have hsub : g 3 * (eval (lowEta η 4) Dr - eval (lowEta η 3) Dr) = 0 := by linear_combination hr
                exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hg_3)
              · have hr3 := hres_04 η hG0 hG4 (poleCForm R x_pole 3 η)
                have hf3 : ({0, 1, 3, 4} : Finset (Fin 5)).filter
                    (fun m' ↦ poleCForm R x_pole m' η = poleCForm R x_pole 3 η) = {3} := by
                  ext m'; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl | rfl | rfl, heq⟩
                    · exact absurd heq h03
                    · exact absurd heq h13
                    · rfl
                    · exact absurd heq.symm h34
                  · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩
                rw [hf3, Finset.sum_singleton] at hr3
                simp only [show (3 : Fin 5) ≠ 0 by decide, show (3 : Fin 5) ≠ 1 by decide,
                  ↓reduceIte, neg_eq_zero] at hr3
                have hDr3 := (mul_eq_zero.mp hr3).resolve_left hg_3
                have hr4 := hres_04 η hG0 hG4 (poleCForm R x_pole 4 η)
                have hf4 : ({0, 1, 3, 4} : Finset (Fin 5)).filter
                    (fun m' ↦ poleCForm R x_pole m' η = poleCForm R x_pole 4 η) = {4} := by
                  ext m'; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
                  constructor
                  · rintro ⟨rfl | rfl | rfl | rfl, heq⟩
                    · exact absurd heq h04
                    · exact absurd heq h14
                    · exact absurd heq h34
                    · rfl
                  · rintro rfl; exact ⟨Or.inr (Or.inr (Or.inr rfl)), rfl⟩
                rw [hf4, Finset.sum_singleton] at hr4
                simp only [show (4 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 1 by decide,
                  show (4 : Fin 5) ≠ 3 by decide, ↓reduceIte] at hr4
                have hDr4 := (mul_eq_zero.mp hr4).resolve_left hg_3
                rw [hDr4, hDr3]
          have h01_poly : DrPoly 1 - DrPoly 0 = 0 :=
            (mul_eq_zero.mp (MvPolynomial.funext fun η ↦ by
              rw [map_mul, map_sub, map_zero, hev_Dr, hev_Dr]
              by_cases hpb : eval η Pbad = 0
              · rw [hpb, zero_mul]
              · rw [(hpair_van η hpb).1, sub_self, mul_zero])).resolve_left hPbad_ne
          have h34_poly : DrPoly 4 - DrPoly 3 = 0 :=
            (mul_eq_zero.mp (MvPolynomial.funext fun η ↦ by
              rw [map_mul, map_sub, map_zero, hev_Dr, hev_Dr]
              by_cases hpb : eval η Pbad = 0
              · rw [hpb, zero_mul]
              · rw [(hpair_van η hpb).2, sub_self, mul_zero])).resolve_left hPbad_ne
          have hDr_01 (η : Vertex 5 → K) : eval (lowEta η (0 : Fin 4).succ) Dr = eval (lowEta η (0 : Fin 4).castSucc) Dr := by
            have hev := congrArg (MvPolynomial.eval η) h01_poly
            rw [map_sub, map_zero, hev_Dr, hev_Dr] at hev; exact sub_eq_zero.mp hev
          have hDr_34 (η : Vertex 5 → K) : eval (lowEta η (3 : Fin 4).succ) Dr = eval (lowEta η (3 : Fin 4).castSucc) Dr := by
            have hev := congrArg (MvPolynomial.eval η) h34_poly
            rw [map_sub, map_zero, hev_Dr, hev_Dr] at hev; exact sub_eq_zero.mp hev
          exact false_of_dr_two_coords_vanish_r_ge_2 h hr2 hαx hDr_ne (by decide : (0 : Fin 4) ≠ 3)
            (dr_coord_vanish_of_adj_eq hDr_top 0 hDr_01)
            (dr_coord_vanish_of_adj_eq hDr_top 3 hDr_34)
        rcases hP1_fn H' hH'_ne hH'hom hH'_MA hH'_top (fun u hu w ↦ (htrans04 u hu w).1) with ⟨αH, hαH, hH'⟩ | ⟨αH, hαH, hH'⟩ <;>
        rcases hP1_fn L' hL'_ne hL'hom hL'_MA hL'_top (fun u hu w ↦ (htrans04 u hu w).2) with ⟨αL, hαL, hL'⟩ | ⟨αL, hαL, hL'⟩
        · right; refine ⟨αH / αL, div_ne_zero hαH hαL, ?_⟩
          rw [hH_eq, hL_eq, hH', hL']; rw [mul_comm (C (αH / αL)), mul_assoc, ← map_mul, mul_div_cancel₀ _ hαL]
        · exact Or.inl (hkill_P1_04 hαH hαL (Or.inl ⟨hH', hL'⟩))
        · exact Or.inl (hkill_P1_04 hαH hαL (Or.inr ⟨hH', hL'⟩))
        · right; refine ⟨αH / αL, div_ne_zero hαH hαL, ?_⟩
          rw [hH_eq, hL_eq, hH', hL']; rw [← mul_assoc (C (αH / αL)), mul_comm (C (αH / αL)) G, mul_assoc G,
            ← mul_assoc (C (αH / αL)), ← map_mul, div_mul_cancel₀ _ hαL]
      · -- **Case (II): `a 3 = 0, a 1 ≠ 0, a 4 ≠ 0` (A1: Face 2 codim-1 `(-a1/a4, 0, 0, 1)`!):**
        have ha4_ne : a 4 ≠ 0 := fun h4 ↦ h14_one (Or.inl ⟨ha1_0, h4⟩)
        obtain ⟨hvan2, him2⟩ := (codim1_03_faces (Q := R) (b := b) hg_1 hg_2 ha0 ha5 hW23).1 ha3_0 ha1_0 ha4_ne
        exact hkill_face2_nonadj _ hvan2 him2 0 3 (by decide) (by decide)
          (by simp [ha1_0, ha4_ne]) (by simp)
          (fun q hq0 hq3 ↦ by fin_cases q <;> first | exact absurd rfl hq0 | exact absurd rfl hq3 | simp)
          (Or.inr (Or.inl ha1_0))
    · -- `a 3 ≠ 0`: since `¬ hf1 ∧ ¬ hf3 ∧ ¬ h14_one`, either `(a 1 = 0 ∧ a 4 = 0)` (B1) OR `(a 1 = -a 3 ∧ a 4 = -a 3)` (B4)!
      by_cases ha1_0 : a 1 = 0
      · -- **Case (III): `a 3 ≠ 0, a 1 = 0, a 4 = 0` (B1: Face 2 codim-1 `(0, -1, 1, 0)`!):**
        have ha4_0 : a 4 = 0 := by by_contra h4; exact h14_one (Or.inr ⟨ha1_0, h4⟩)
        obtain ⟨hvan2, him2⟩ := (codim1_03_faces (Q := R) (b := b) hg_1 hg_2 ha0 ha5 hW23).2.1 ha1_0 ha4_0 ha3_0
        exact hkill_face2_nonadj _ hvan2 him2 1 2 (by decide) (by decide)
          (by simp) (by simp)
          (fun q hq1 hq2 ↦ by fin_cases q <;> first | exact absurd rfl hq1 | exact absurd rfl hq2 | simp)
          (Or.inl ha3_0)
      · -- **Case (IV): `a 3 ≠ 0, a 1 = -a 3, a 4 = -a 3` (B4: Face 1 & Face 3 codim-1 `polePath`!):**
        have ha4_ne : a 4 ≠ 0 := fun h4 ↦ h14_one (Or.inl ⟨ha1_0, h4⟩)
        have ha1_eq : a 1 = -a 3 := eq_neg_of_add_eq_zero_left (by by_contra h'; exact hf3 ⟨ha1_0, ha3_0, h'⟩)
        have ha4_eq : a 4 = -a 3 := eq_neg_of_add_eq_zero_right (by by_contra h'; exact hf1 ⟨ha3_0, ha4_ne, h'⟩)
        obtain ⟨hvan1, him1, hvan3, him3⟩ :=
          (codim1_03_faces (Q := R) (b := b) hg_1 hg_2 ha0 ha5 hW23).2.2 ha3_0 ha1_eq ha4_eq
        -- From `hW2Q_sum ≠ 0`, pick `q₀ : Fin 4` with `p_{singV q₀} ≠ 0`!
        have hex_q0 : ∃ q₀ : Fin 4, eval (poleZ (xShift0 R x 0)) (pderiv (singV q₀) (pderiv top4V R)) ≠ 0 := by
          by_contra hall; push Not at hall
          exact hW2Q_sum (Finset.sum_eq_zero fun q _ ↦ hall q)
        obtain ⟨q₀, hq0_ne⟩ := hex_q0
        -- Helper to prove `poleCPoly m1 - poleCPoly m2 ≠ 0` via a single-bit witness `u : Vertex 5`!
        have hpc_ne_of_bit (m1 m2 : Fin 5) (u : Vertex 5)
            (hm1 : u m1 = true) (hm2 : u m2 = false) (hrem : Fin.removeNth m2 u = singV q₀) :
            (∑ v : Vertex 4, C (MvPolynomial.eval (poleZ (xShift0 R x 0)) (pderiv v (pderiv top4V R))) *
              (if v = top4V ∨ v = bot4V then 0 else X (Fin.insertNth (α := fun _ ↦ Bool) m1 false v))) -
            (∑ v : Vertex 4, C (MvPolynomial.eval (poleZ (xShift0 R x 0)) (pderiv v (pderiv top4V R))) *
              (if v = top4V ∨ v = bot4V then 0 else X (Fin.insertNth (α := fun _ ↦ Bool) m2 false v))) ≠ 0 := by
          intro h0
          have hev := congrArg (MvPolynomial.eval (Pi.single u (1 : K))) h0
          simp only [map_sub, map_sum, map_mul, eval_C, map_zero] at hev
          have hs1 : ∑ v : Vertex 4, eval (poleZ (xShift0 R x 0)) (pderiv v (pderiv top4V R)) *
              eval (Pi.single u (1 : K)) (if v = top4V ∨ v = bot4V then 0 else X (Fin.insertNth (α := fun _ ↦ Bool) m1 false v)) = 0 := by
            refine Finset.sum_eq_zero fun v _ ↦ ?_; split_ifs; · simp
            have hne : Fin.insertNth m1 false v ≠ u := fun heq ↦ by
              have := congrFun heq m1; rw [Fin.insertNth_apply_same, hm1] at this; exact Bool.noConfusion this
            simp [Pi.single_eq_of_ne hne]
          have hs2 : ∑ v : Vertex 4, eval (poleZ (xShift0 R x 0)) (pderiv v (pderiv top4V R)) *
              eval (Pi.single u (1 : K)) (if v = top4V ∨ v = bot4V then 0 else X (Fin.insertNth (α := fun _ ↦ Bool) m2 false v)) =
              eval (poleZ (xShift0 R x 0)) (pderiv (singV q₀) (pderiv top4V R)) := by
            rw [Finset.sum_eq_single (singV q₀)]
            · have hnt : singV q₀ ≠ top4V := (by decide : ∀ q' : Fin 4, singV q' ≠ top4V) q₀
              have hnb : singV q₀ ≠ bot4V := (by decide : ∀ q' : Fin 4, singV q' ≠ bot4V) q₀
              have hins : Fin.insertNth m2 false (singV q₀) = u := by
                rw [← hrem]; funext k
                by_cases hk : k = m2
                · subst hk; rw [Fin.insertNth_apply_same, hm2]
                · obtain ⟨q, rfl⟩ := Fin.exists_succAbove_eq hk
                  rw [Fin.insertNth_apply_succAbove]; rfl
              simp [hnt, hnb, hins]
            · intro v _ hv; split_ifs; · simp
              have hne : Fin.insertNth m2 false v ≠ u := fun heq ↦ hv (by
                have := congrArg (Fin.removeNth m2) heq; rw [Fin.removeNth_insertNth, hrem] at this; exact this)
              simp [Pi.single_eq_of_ne hne]
            · intro h'; exact absurd (Finset.mem_univ _) h'
          rw [hs1, hs2, zero_sub, neg_eq_zero] at hev; exact hq0_ne hev
        fin_cases q₀
        · -- `q₀ = 0`: upgrade Face 3 (`q₁ = 0`, face `0`, witness `![true, false, false, false, false]`)!
          have hpair3 (i : Fin 5) (hi : i = 0 ∨ i = 4) :=
            codim1_upgrade_polePath_all_r_ge_2 hMAR hCR.consistent hΔR hαx hAx h.hW0R h.hA1R h.hB1R hvanQ_pole
              hr2 hDr_ne hDr_van hk1 ha1 hk_lt ha_lt hinf_tau hG_ne hG_MA hG_top hH'_MA hL'_MA hH_eq hL_eq hpair_all
              (hG_poly_ne i hi) _ hvan3 him3 0 (by simp) fun q hqne hqell ↦ by
                fin_cases q
                · exact absurd rfl hqne
                · exact hpc_ne_of_bit 0 1 ![true, false, false, false, false] (by decide) (by decide) (by decide)
                · exact hpc_ne_of_bit 0 2 ![true, false, false, false, false] (by decide) (by decide) (by decide)
                · simp at hqell
          refine hprop_of_V0 {0, 3, 4} (fun j hj ↦ ?_) (fun i hi j hj η ↦ ?_) (fun c hc ↦
            (dual_03_of_middle_face (Q := R) (b := b) hg_0 hg_1 hg_2 hg_3 hW23 (S_out := {0, 4})
              (S_in := {0, 3, 4}) (by decide) (by decide)).2.1 (by decide) (Or.inr (Or.inl ha3_0)) c hc)
          · rcases (by decide : ∀ j ∈ ({0, 3, 4} : Finset (Fin 5)), j = 0 ∨ j = 3 ∨ j = 4) j hj with rfl | rfl | rfl
            · exact hL'_poly_ne 0 (Or.inl rfl)
            · exact hL'_ne_of_codim1 3 _ ⟨11, by simp⟩ him3 (hpair3 0 (Or.inl rfl))
            · exact hL'_poly_ne 4 (Or.inr rfl)
          · have hi' : i = 0 ∨ i = 4 := by simpa using hi
            rcases (by decide : ∀ j ∈ ({0, 3, 4} : Finset (Fin 5)), j = 0 ∨ j = 3 ∨ j = 4) j hj with rfl | rfl | rfl
            · exact hpair_04 i 0 hi (by decide) η
            · exact hpair3 i hi' η
            · exact hpair_04 i 4 hi (by decide) η
        · -- `q₀ = 1`: upgrade Face 3 (`q₁ = 2`, face `2`, witness `![false, false, true, false, false]`)!
          have hpair3 (i : Fin 5) (hi : i = 0 ∨ i = 4) :=
            codim1_upgrade_polePath_all_r_ge_2 hMAR hCR.consistent hΔR hαx hAx h.hW0R h.hA1R h.hB1R hvanQ_pole
              hr2 hDr_ne hDr_van hk1 ha1 hk_lt ha_lt hinf_tau hG_ne hG_MA hG_top hH'_MA hL'_MA hH_eq hL_eq hpair_all
              (hG_poly_ne i hi) _ hvan3 him3 2 (by simp) fun q hqne hqell ↦ by
                fin_cases q
                · exact hpc_ne_of_bit 2 0 ![false, false, true, false, false] (by decide) (by decide) (by decide)
                · exact hpc_ne_of_bit 2 1 ![false, false, true, false, false] (by decide) (by decide) (by decide)
                · exact absurd rfl hqne
                · simp at hqell
          refine hprop_of_V0 {0, 3, 4} (fun j hj ↦ ?_) (fun i hi j hj η ↦ ?_) (fun c hc ↦
            (dual_03_of_middle_face (Q := R) (b := b) hg_0 hg_1 hg_2 hg_3 hW23 (S_out := {0, 4})
              (S_in := {0, 3, 4}) (by decide) (by decide)).2.1 (by decide) (Or.inr (Or.inl ha3_0)) c hc)
          · rcases (by decide : ∀ j ∈ ({0, 3, 4} : Finset (Fin 5)), j = 0 ∨ j = 3 ∨ j = 4) j hj with rfl | rfl | rfl
            · exact hL'_poly_ne 0 (Or.inl rfl)
            · exact hL'_ne_of_codim1 3 _ ⟨11, by simp⟩ him3 (hpair3 0 (Or.inl rfl))
            · exact hL'_poly_ne 4 (Or.inr rfl)
          · have hi' : i = 0 ∨ i = 4 := by simpa using hi
            rcases (by decide : ∀ j ∈ ({0, 3, 4} : Finset (Fin 5)), j = 0 ∨ j = 3 ∨ j = 4) j hj with rfl | rfl | rfl
            · exact hpair_04 i 0 hi (by decide) η
            · exact hpair3 i hi' η
            · exact hpair_04 i 4 hi (by decide) η
        · -- `q₀ = 2`: upgrade Face 1 (`q₁ = 1`, face `2`, witness `![false, false, true, false, false]`)!
          have hpair1 (i : Fin 5) (hi : i = 0 ∨ i = 4) :=
            codim1_upgrade_polePath_all_r_ge_2 hMAR hCR.consistent hΔR hαx hAx h.hW0R h.hA1R h.hB1R hvanQ_pole
              hr2 hDr_ne hDr_van hk1 ha1 hk_lt ha_lt hinf_tau hG_ne hG_MA hG_top hH'_MA hL'_MA hH_eq hL_eq hpair_all
              (hG_poly_ne i hi) _ hvan1 him1 1 (by simp) fun q hqne hqell ↦ by
                fin_cases q
                · simp at hqell
                · exact absurd rfl hqne
                · exact hpc_ne_of_bit 2 3 ![false, false, true, false, false] (by decide) (by decide) (by decide)
                · exact hpc_ne_of_bit 2 4 ![false, false, true, false, false] (by decide) (by decide) (by decide)
          refine hprop_of_V0 {0, 1, 4} (fun j hj ↦ ?_) (fun i hi j hj η ↦ ?_) (fun c hc ↦
            (dual_03_of_middle_face (Q := R) (b := b) hg_0 hg_1 hg_2 hg_3 hW23 (S_out := {0, 4})
              (S_in := {0, 1, 4}) (by decide) (by decide)).1 (by decide) (Or.inr (Or.inl ha3_0)) c hc)
          · rcases (by decide : ∀ j ∈ ({0, 1, 4} : Finset (Fin 5)), j = 0 ∨ j = 1 ∨ j = 4) j hj with rfl | rfl | rfl
            · exact hL'_poly_ne 0 (Or.inl rfl)
            · exact hL'_ne_of_codim1 1 _ ⟨12, by simp⟩ him1 (hpair1 0 (Or.inl rfl))
            · exact hL'_poly_ne 4 (Or.inr rfl)
          · have hi' : i = 0 ∨ i = 4 := by simpa using hi
            rcases (by decide : ∀ j ∈ ({0, 1, 4} : Finset (Fin 5)), j = 0 ∨ j = 1 ∨ j = 4) j hj with rfl | rfl | rfl
            · exact hpair_04 i 0 hi (by decide) η
            · exact hpair1 i hi' η
            · exact hpair_04 i 4 hi (by decide) η
        · -- `q₀ = 3`: upgrade Face 1 (`q₁ = 3`, face `4`, witness `![false, false, false, false, true]`)!
          have hpair1 (i : Fin 5) (hi : i = 0 ∨ i = 4) :=
            codim1_upgrade_polePath_all_r_ge_2 hMAR hCR.consistent hΔR hαx hAx h.hW0R h.hA1R h.hB1R hvanQ_pole
              hr2 hDr_ne hDr_van hk1 ha1 hk_lt ha_lt hinf_tau hG_ne hG_MA hG_top hH'_MA hL'_MA hH_eq hL_eq hpair_all
              (hG_poly_ne i hi) _ hvan1 him1 3 (by simp) fun q hqne hqell ↦ by
                fin_cases q
                · simp at hqell
                · exact hpc_ne_of_bit 4 2 ![false, false, false, false, true] (by decide) (by decide) (by decide)
                · exact hpc_ne_of_bit 4 3 ![false, false, false, false, true] (by decide) (by decide) (by decide)
                · exact absurd rfl hqne
          refine hprop_of_V0 {0, 1, 4} (fun j hj ↦ ?_) (fun i hi j hj η ↦ ?_) (fun c hc ↦
            (dual_03_of_middle_face (Q := R) (b := b) hg_0 hg_1 hg_2 hg_3 hW23 (S_out := {0, 4})
              (S_in := {0, 1, 4}) (by decide) (by decide)).1 (by decide) (Or.inr (Or.inl ha3_0)) c hc)
          · rcases (by decide : ∀ j ∈ ({0, 1, 4} : Finset (Fin 5)), j = 0 ∨ j = 1 ∨ j = 4) j hj with rfl | rfl | rfl
            · exact hL'_poly_ne 0 (Or.inl rfl)
            · exact hL'_ne_of_codim1 1 _ ⟨12, by simp⟩ him1 (hpair1 0 (Or.inl rfl))
            · exact hL'_poly_ne 4 (Or.inr rfl)
          · have hi' : i = 0 ∨ i = 4 := by simpa using hi
            rcases (by decide : ∀ j ∈ ({0, 1, 4} : Finset (Fin 5)), j = 0 ∨ j = 1 ∨ j = 4) j hj with rfl | rfl | rfl
            · exact hpair_04 i 0 hi (by decide) η
            · exact hpair1 i hi' η
            · exact hpair_04 i 4 hi (by decide) η
  -- Run `hcore` at `c = 0`, and if proportional (`H = C μ * L`), shift to `c = -μ` (`k₁ > a_ord`)!
  have hex_k0 : ∃ k : ℕ, homogPartBT k (shiftPolyBT U (topAt 0 R)) ≠ 0 :=
    exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U (fun h0 ↦ false_of_topAt_eq_zero hCR 0 h0))
  set k₀' : ℕ := Nat.find hex_k0
  have hk0_ne' : homogPartBT k₀' (shiftPolyBT U (topAt 0 R)) ≠ 0 := Nat.find_spec hex_k0
  have hk0_lt : ∀ n < k₀', homogPartBT n (shiftPolyBT U (topAt 0 R)) = 0 := fun n hn ↦ by
    by_contra hne; exact Nat.find_min hex_k0 hn hne
  rcases hcore 0 k₀' hk0_ne' hk0_lt with hF | ⟨μ, _, hprop⟩
  · exact hF
  · have hsh_eq : shiftPolyBT U (topAt (-μ) R) =
        shiftPolyBT U (topAt 0 R) - C μ * shiftPolyBT U (pderiv top4V R) := by
      have htop_eq : topAt (-μ) R = topAt 0 R - C μ * pderiv top4V R := by unfold topAt; simp [map_neg]; ring
      rw [htop_eq]; unfold shiftPolyBT; simp only [eval₂_sub, eval₂_mul, eval₂_C]
    have hex_k1 : ∃ k : ℕ, homogPartBT k (shiftPolyBT U (topAt (-μ) R)) ≠ 0 :=
      exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U (fun h0 ↦ false_of_topAt_eq_zero hCR (-μ) h0))
    set k₁ : ℕ := Nat.find hex_k1
    have hk1_ne : homogPartBT k₁ (shiftPolyBT U (topAt (-μ) R)) ≠ 0 := Nat.find_spec hex_k1
    have hk1_lt : ∀ n < k₁, homogPartBT n (shiftPolyBT U (topAt (-μ) R)) = 0 := fun n hn ↦ by
      by_contra hne; exact Nat.find_min hex_k1 hn hne
    have hk0_eq_a : k₀' = a_ord := by
      obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hk0_ne'
      have h1 := isHomog_sum_eq_s14 (homogPartBT_isHomogeneous k₀' _) (MvPolynomial.mem_support_iff.mp hs)
      have h2' : (C μ * L).IsHomogeneous a_ord := by
        simpa using (isHomogeneous_C (Vertex 4) μ).mul (homogPartBT_isHomogeneous a_ord _)
      have h2 := isHomog_sum_eq_s14 (hprop ▸ h2') (MvPolynomial.mem_support_iff.mp hs)
      omega
    have hk1_gt : a_ord < k₁ := by
      by_contra hle; push Not at hle
      have hhom_sub (n : ℕ) : homogPartBT n (shiftPolyBT U (topAt (-μ) R)) =
          homogPartBT n (shiftPolyBT U (topAt 0 R)) - C μ * homogPartBT n (shiftPolyBT U (pderiv top4V R)) := by
        rw [hsh_eq]; ext s
        rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, MvPolynomial.coeff_C_mul,
          coeff_homogPartBT, coeff_homogPartBT, coeff_homogPartBT,
          AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, MvPolynomial.coeff_C_mul]
        split_ifs <;> ring
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hk1_ne (by rw [hhom_sub, hk0_lt k₁ (by omega), ha_lt k₁ hlt, mul_zero, sub_self])
      · rw [heq, hhom_sub] at hk1_ne
        have hL' : homogPartBT a_ord (shiftPolyBT U (pderiv top4V R)) = L := rfl
        rw [hL', ← hk0_eq_a, hprop, sub_self] at hk1_ne; exact hk1_ne rfl
    rcases hcore (-μ) k₁ hk1_ne hk1_lt with hF | ⟨μ', _, hprop'⟩
    · exact hF
    · obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hk1_ne
      have h1 := isHomog_sum_eq_s14 (homogPartBT_isHomogeneous k₁ _) (MvPolynomial.mem_support_iff.mp hs)
      have h2' : (C μ' * L).IsHomogeneous a_ord := by
        simpa using (isHomogeneous_C (Vertex 4) μ').mul (homogPartBT_isHomogeneous a_ord _)
      have h2 := isHomog_sum_eq_s14 (hprop' ▸ h2') (MvPolynomial.mem_support_iff.mp hs)
      omega

/-- **`{0, 3}` `a = 0` `r ≥ 2` Closure under `all5` `hpair` (`false_of_w3SuppEq_03_a_eq_zero_all5_r_ge_2`):**
Direct bridge from `World2S2ZA10SemiInvEngine.dr_coord_vanish_of_A10_all5_hpair` +
`false_of_dr_two_coords_vanish_r_ge_2` for ANY `g` with `g 0 ≠ 0 ∧ g 3 ≠ 0`! -/
theorem false_of_w3SuppEq_03_a_eq_zero_all5_r_ge_2 [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hr2 : 2 ≤ globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1)
    {m : Fin 3 → K}
    (hαR : eval m (allDegAlpha (complementPoly Q)) ≠ 0)
    (hDr_ne : homogPartBT
      (globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1)
      (shiftPolyBT (midProf m) (botTopDisc (complementPoly Q))) ≠ 0)
    {g : Fin 4 → K} (hg0 : g 0 ≠ 0) (hg3 : g 3 ≠ 0)
    {p r : MvPolynomial (Fin 10) K} {dp dr : ℕ}
    (hp_ne : p ≠ 0) (hr_ne : r ≠ 0)
    (hp_hom : p.IsHomogeneous dp) (hr_hom : r.IsHomogeneous dr)
    (hp_MA : ∀ k : Fin 10, p.degreeOf k ≤ 1) (hr_MA : ∀ k : Fin 10, r.degreeOf k ≤ 1)
    (hRP : IsRelPrime p r) (hnot00 : ¬ (dp = 0 ∧ dr = 0))
    (hr_nz : ∀ i : Fin 5, aeval (A10Poly g i) r ≠ 0)
    (hpair : ∀ i : Fin 5,
      aeval (A10Poly g i) p * aeval (A10Poly g 0) r =
        aeval (A10Poly g 0) p * aeval (A10Poly g i) r)
    (hDr_pr : ∀ (i j : Fin 5) (η : Vertex 5 → K),
      let Dr := homogPartBT
        (globalMinOrderBT (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1)
        (shiftPolyBT (midProf m) (botTopDisc (complementPoly Q)))
      ∑ q : Fin 4,
        (eval (A10Mat g j (fun k ↦ η (edgeV k))) r *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ p) -
          eval (A10Mat g j (fun k ↦ η (edgeV k))) p *
            eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ r)) *
        eval (lowEta η (i.succAbove q)) Dr =
      ∑ q : Fin 4,
        (eval (A10Mat g i (fun k ↦ η (edgeV k))) r *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ p) -
          eval (A10Mat g i (fun k ↦ η (edgeV k))) p *
            eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ r)) *
        eval (lowEta η (j.succAbove q)) Dr) : False := by
  set R := complementPoly Q
  have hCR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr h.hQ)).1
  have hMAR : IsMultiAffine R := hCR.multiAffine
  set r_ord := globalMinOrderBT hCR
  set Dr := homogPartBT r_ord (shiftPolyBT (midProf m) (botTopDisc R))
  have hDr_hom : Dr.IsHomogeneous r_ord := homogPartBT_isHomogeneous r_ord _
  have hDr_bot : Dr.degreeOf bot4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le r_ord bot4V _).trans_eq
      (degreeOf_shiftPolyBT_eq_zero _ (botTopDisc_deg_bot_top hMAR).1))
  have hDr_top : Dr.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le r_ord top4V _).trans_eq
      (degreeOf_shiftPolyBT_eq_zero _ (botTopDisc_deg_bot_top hMAR).2))
  have hdiag : ∀ t₁ t₃ : K,
      eval (fun v : Vertex 4 ↦ if Cube.weight v = 1 then t₁ else if Cube.weight v = 3 then t₃ else 0) Dr = 0 := by
    intro t₁ t₃
    have hvan_all : ∀ (m' : Fin 3 → K) (k : ℕ), k < r_ord →
        homogPartBT k (shiftPolyBT (midProf m') (botTopDisc R)) = 0 :=
      fun m' k hk ↦ homogPartBT_lt_globalMinOrderBT_eq_zero hCR hk m'
    have htr := eval_homogPartBT_trans_of_globalMinOrder hvan_all m ![t₁, 0, t₃] 0
    have h0 : eval (0 : Vertex 4 → K) Dr = 0 := by
      rw [eval_eq']; refine Finset.sum_eq_zero fun s hs ↦ ?_
      have hsd := isHomog_sum_eq_s14 hDr_hom (MvPolynomial.mem_support_iff.mp hs)
      have hne : s ≠ 0 := fun h' ↦ by rw [h'] at hsd; simp at hsd; omega
      obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hne
      have hprod0 : (∏ u : Vertex 4, (0 : K) ^ s u) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ v) (zero_pow (Finsupp.mem_support_iff.mp hv))
      simp only [Pi.zero_apply]
      rw [hprod0, mul_zero]
    rw [h0] at htr
    have hag : (fun v : Vertex 4 ↦ if Cube.weight v = 1 then t₁ else if Cube.weight v = 3 then t₃ else 0) =
        (fun v : Vertex 4 ↦ (0 : Vertex 4 → K) v + midProf ![t₁, 0, t₃] v) := by
      funext v; simp only [Pi.zero_apply, zero_add]; unfold midProf
      have hle := Cube.CountingCompletion.weight_le v
      rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
          Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with hw | hw | hw | hw | hw <;>
        simp [show weightFin5 v = ⟨Cube.weight v, by omega⟩ from Fin.ext ((by decide : ∀ v' : Vertex 4, (weightFin5 v' : ℕ) = Cube.weight v') v), hw]
    rwa [hag]
  have hvan := dr_coord_vanish_of_A10_all5_hpair (i₀ := 0) hg0
    hp_ne hr_ne hp_hom hr_hom hp_MA hr_MA hRP hnot00 hr_nz hpair
    hr2 hDr_ne hDr_hom hDr_bot hDr_top hdiag hDr_pr
  exact false_of_dr_two_coords_vanish_r_ge_2 h hr2 hαR hDr_ne (by decide : (0 : Fin 4) ≠ 3)
    (hvan 0 hg0) (hvan 3 hg3)


end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
