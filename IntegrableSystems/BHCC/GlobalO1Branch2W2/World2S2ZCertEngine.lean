module

/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Data.List.GetD
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSparseBase
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2AllW3Sub1a

/-!
# World II, Subcase S2: Unified Certificate-Driven `S2Z` / `kerImgClosure` Engine (`World2S2ZCertEngine`)

Implements Blueprint (b) Engine 1 of `docs/conjectures/o1-s2z-survivor-table.md`: a single,
pure-kernel (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`)
certificate-driven elimination engine covering **BOTH** layered basepoints `layB` and non-layered
single-vertex perturbed basepoints `layBPerturb` (plus arbitrary `hW123` and asymmetric
`coupledKerImgClosure` setups), without introducing any new equivalent wrapper `Prop`s.

## Architecture
1. **Canonical Enumerations & Wiring Tables (matching `scripts/cas/o1-s2z/survivor_table.py` 1-for-1):**
   - `v4Low : Fin 15 → Vertex 4` (`0 = bot4V`, `1..4 = singV 0..3`, `5..10 = w2V 0..5`, `11..14 = lagW3 0..3`)
   - `v5Init : Fin 26 → Vertex 5` (all 26 vertices of weight `< 4` in exact lex order)
   - `tauLowCol : Fin 5 → Fin 11 → Fin 26`, `tauW3Col : Fin 5 → Fin 15 → Fin 26`,
     `tauW3Src : Fin 5 → Fin 26 → Option (Fin 15)` (all kernel-verified by `decide`).
2. **Universal Face-Dependent Matrix `tauMat (G : Fin 5 → Fin 15 → K) (i : Fin 5)`:**
   - `lowGrad Q b : Fin 5 → Fin 15 → K` extracts the exact lower-face gradient on each face `m : Fin 5`.
   - `tauUp_eq_tauMat`: proves `restrictV4 (tauUp Q b η i) = tauMat (lowGrad Q b) i *ᵥ restrictV5 η`
     universally for **every** `Q` and **every** `b` (covering `layB`, `layBPerturb`, and any other
     regular initial data in one stroke).
   - Specializations:
     * `lowGrad_layB_eq` (layered `layB`, constant across `m : Fin 5`);
     * `tauUp_eq_tauMat_of_hW123` (direct `hW123` bridge from `(c, a, g)` via `cagVec c a g`);
     * `lowGrad_layBPerturb_of_true` & `lowGrad_layBPerturb_of_false` (exact affine-in-`s`
       Hessian shift on `layBPerturb x₀ x₁ x₂ x₃ w₀ s`).
3. **Ultra-Compact `4 × 4` Surjectivity Certificate (`surjBlock4` / `surj_of_surjBlock4_det_ne_zero`):**
   - Because the 11 `i`-true columns of `tauMat G i` form an exact `I₁₁` pivot block on rows `0..10`
     while the 15 `i`-false columns vanish on rows `0..10`, surjectivity of `tauUp Q b · i` onto
     `K¹⁵` is certified by **4 column indices** `cols : Fin 4 → Fin 15` and ONE `4 × 4` determinant
     `(surjBlock4 G i cols).det ≠ 0` (eliminating `26 × 15` right-inverse matrices completely!).
4. **Sparse DAG Certificate Engines (`SumProg` and `LiftProg`):**
   - `SumProg` (`List (SumStep K)`): certifies `(SUM)` (`∑_{j=0}^4 ker(τ_j) = K³²`) via sparse
     kernel vectors and sparse linear-combination steps, plugging directly into
     `kerImgClosure_full_of_surj_and_sum` / `S2ZClosureBlockedPerturbed` / `not_degUpperGen_noNP_of_S2`.
   - `LiftProg` (`List (LiftStep K)`): certifies `kerImgClosure S Q b` (and `coupledKerImgClosure`)
     via sparse lift steps (`τ_j η ∈ E ⟹ τ_i η ∈ E`) and sparse submodule combinations, plugging
     **directly** into:
     * `false_of_s2ZClosureBlockedPerturbed_layB_full` (`15D` on `layB`),
     * `false_of_s2ZClosureBlockedPerturbed_layB_sameLift` (`CODIM1_SINGLE` & `sameLift` on `layB`),
     * `false_of_s2ZClosureBlockedPerturbed_layB_s2z` (`(SURJ) ∧ (SUM)` on `layB`),
     * `false_of_s2ZClosureBlockedPerturbed_perturb_full` (`15D` on `layBPerturb`),
     * `false_of_s2ZClosureBlockedPerturbed_perturb_sameLift` (`sameLift` on `layBPerturb`),
     * `false_of_coupledKerImgCert_full` (`coupledKerImgClosure` full `15D`).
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
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-! ### Section 1: Canonical `Fin 15` / `Fin 26` Enumerations & Wiring Tables -/

/-- Canonical enumeration of the 15 non-top vertices of the 4-cube (exact match with `V4_LOW` in
`scripts/cas/o1-s2z/survivor_table.py`):
`0 = bot4V`, `1..4 = singV 0..3`, `5..10 = w2V 0..5`, `11..14 = lagW3 0..3`. -/
def v4Low : Fin 15 → Vertex 4
  | 0  => ![false, false, false, false]
  | 1  => ![true, false, false, false]
  | 2  => ![false, true, false, false]
  | 3  => ![false, false, true, false]
  | 4  => ![false, false, false, true]
  | 5  => ![false, false, true, true]
  | 6  => ![false, true, false, true]
  | 7  => ![false, true, true, false]
  | 8  => ![true, false, false, true]
  | 9  => ![true, false, true, false]
  | 10 => ![true, true, false, false]
  | 11 => ![false, true, true, true]
  | 12 => ![true, false, true, true]
  | 13 => ![true, true, false, true]
  | 14 => ![true, true, true, false]

/-- Inverse lookup for `v4Low` (`none` iff `v = top4V`). -/
def v4LowIdx (v : Vertex 4) : Option (Fin 15) :=
  match v 0, v 1, v 2, v 3 with
  | false, false, false, false => some 0
  | true,  false, false, false => some 1
  | false, true,  false, false => some 2
  | false, false, true,  false => some 3
  | false, false, false, true  => some 4
  | false, false, true,  true  => some 5
  | false, true,  false, true  => some 6
  | false, true,  true,  false => some 7
  | true,  false, false, true  => some 8
  | true,  false, true,  false => some 9
  | true,  true,  false, false => some 10
  | false, true,  true,  true  => some 11
  | true,  false, true,  true  => some 12
  | true,  true,  false, true  => some 13
  | true,  true,  true,  false => some 14
  | true,  true,  true,  true  => none

/-- Canonical enumeration of the 26 initial vertices (weight `< 4`) of the 5-cube (exact match with
`V5_INIT` in `scripts/cas/o1-s2z/survivor_table.py`). -/
def v5Init (c : Fin 26) : Vertex 5 :=
  match c.1 with
  | 0  => ![false, false, false, false, false]
  | 1  => ![true, false, false, false, false]
  | 2  => ![false, true, false, false, false]
  | 3  => ![false, false, true, false, false]
  | 4  => ![false, false, false, true, false]
  | 5  => ![false, false, false, false, true]
  | 6  => ![true, true, false, false, false]
  | 7  => ![true, false, true, false, false]
  | 8  => ![true, false, false, true, false]
  | 9  => ![true, false, false, false, true]
  | 10 => ![false, true, true, false, false]
  | 11 => ![false, true, false, true, false]
  | 12 => ![false, true, false, false, true]
  | 13 => ![false, false, true, true, false]
  | 14 => ![false, false, true, false, true]
  | 15 => ![false, false, false, true, true]
  | 16 => ![true, true, true, false, false]
  | 17 => ![true, true, false, true, false]
  | 18 => ![true, true, false, false, true]
  | 19 => ![true, false, true, true, false]
  | 20 => ![true, false, true, false, true]
  | 21 => ![true, false, false, true, true]
  | 22 => ![false, true, true, true, false]
  | 23 => ![false, true, true, false, true]
  | 24 => ![false, true, false, true, true]
  | _  => ![false, false, true, true, true]

/-- Inverse lookup for `v5Init` (`none` iff `Cube.weight u ≥ 4`). -/
def v5InitIdx (u : Vertex 5) : Option (Fin 26) :=
  match u 0, u 1, u 2, u 3, u 4 with
  | false, false, false, false, false => some 0
  | true,  false, false, false, false => some 1
  | false, true,  false, false, false => some 2
  | false, false, true,  false, false => some 3
  | false, false, false, true,  false => some 4
  | false, false, false, false, true  => some 5
  | true,  true,  false, false, false => some 6
  | true,  false, true,  false, false => some 7
  | true,  false, false, true,  false => some 8
  | true,  false, false, false, true  => some 9
  | false, true,  true,  false, false => some 10
  | false, true,  false, true,  false => some 11
  | false, true,  false, false, true  => some 12
  | false, false, true,  true,  false => some 13
  | false, false, true,  false, true  => some 14
  | false, false, false, true,  true  => some 15
  | true,  true,  true,  false, false => some 16
  | true,  true,  false, true,  false => some 17
  | true,  true,  false, false, true  => some 18
  | true,  false, true,  true,  false => some 19
  | true,  false, true,  false, true  => some 20
  | true,  false, false, true,  true  => some 21
  | false, true,  true,  true,  false => some 22
  | false, true,  true,  false, true  => some 23
  | false, true,  false, true,  true  => some 24
  | false, false, true,  true,  true  => some 25
  | _,     _,     _,     _,     _     => none

theorem v4Low_ne_top : ∀ r : Fin 15, v4Low r ≠ top4V := by decide
theorem v4Low_injective : Function.Injective v4Low := by decide
theorem v4LowIdx_v4Low : ∀ r : Fin 15, v4LowIdx (v4Low r) = some r := by decide
theorem v4LowIdx_top4V : v4LowIdx top4V = none := by decide
theorem v4Low_of_ne_top : ∀ (v : Vertex 4), v ≠ top4V → ∃ r : Fin 15, v4Low r = v := by decide
theorem v4Low_zero : v4Low 0 = bot4V := by decide
theorem v4Low_singV : ∀ p : Fin 4, v4Low ⟨p.1 + 1, by omega⟩ = singV p := by decide
theorem v4Low_w2V : ∀ r : Fin 6, v4Low ⟨r.1 + 5, by omega⟩ = w2V r := by decide
theorem v4Low_lagW3 : ∀ q : Fin 4, v4Low ⟨q.1 + 11, by omega⟩ = lagW3 q := by decide
theorem v4Low_wt_lt3 : ∀ r : Fin 11, Cube.weight (v4Low ⟨r.1, by omega⟩) < 3 := by decide
theorem v4Low_wt_eq3 : ∀ q : Fin 4, Cube.weight (v4Low ⟨q.1 + 11, by omega⟩) = 3 := by decide

theorem wt_v5Init_lt4 : ∀ c : Fin 26, Cube.weight (v5Init c) < 4 := by decide
theorem v5Init_injective : Function.Injective v5Init := by decide
theorem v5InitIdx_v5Init : ∀ c : Fin 26, v5InitIdx (v5Init c) = some c := by decide
theorem v5InitIdx_of_wt_ge4 : ∀ (u : Vertex 5), 4 ≤ Cube.weight u → v5InitIdx u = none := by decide
theorem v5Init_of_wt_lt4 : ∀ (u : Vertex 5), Cube.weight u < 4 → ∃ c : Fin 26, v5Init c = u := by decide

/-- View `v5Init c` directly as an `InitialVertex 4` (for `layBPerturb`). -/
def v5InitVert (c : Fin 26) : InitialVertex 4 := ⟨v5Init c, wt_v5Init_lt4 c⟩

/-- Embed a `Fin 15 → K` vector into `Vertex 4 → K` (setting `top4V ↦ 0`). -/
def embedV4 (w : Fin 15 → K) : Vertex 4 → K :=
  fun v ↦ (v4LowIdx v).elim 0 w

/-- Restrict a `Vertex 4 → K` vector to `Fin 15 → K`. -/
def restrictV4 (w : Vertex 4 → K) : Fin 15 → K :=
  fun r ↦ w (v4Low r)

/-- Embed a `Fin 26 → K` vector into `Vertex 5 → K` (setting weight-`≥ 4` vertices to `0`). -/
def embedV5 (x : Fin 26 → K) : Vertex 5 → K :=
  fun u ↦ (v5InitIdx u).elim 0 x

/-- Restrict a `Vertex 5 → K` vector to `Fin 26 → K`. -/
def restrictV5 (η : Vertex 5 → K) : Fin 26 → K :=
  fun c ↦ η (v5Init c)

theorem embedV4_v4Low (w : Fin 15 → K) (r : Fin 15) : embedV4 w (v4Low r) = w r := by
  simp [embedV4, v4LowIdx_v4Low]

theorem embedV4_top (w : Fin 15 → K) : embedV4 w top4V = 0 := by
  simp [embedV4, v4LowIdx_top4V]

theorem restrictV4_embedV4 (w : Fin 15 → K) : restrictV4 (embedV4 w) = w :=
  funext fun r ↦ embedV4_v4Low w r

theorem embedV4_restrictV4 {w : Vertex 4 → K} (htop : w top4V = 0) :
    embedV4 (restrictV4 w) = w := by
  funext v
  by_cases hv : v = top4V
  · subst hv; rw [embedV4_top, htop]
  · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
    rw [embedV4_v4Low]; rfl

theorem embedV4_zero : embedV4 (0 : Fin 15 → K) = 0 := by
  funext v; unfold embedV4; cases v4LowIdx v <;> rfl

theorem embedV4_add (u w : Fin 15 → K) : embedV4 (u + w) = embedV4 u + embedV4 w := by
  funext v; unfold embedV4; cases h : v4LowIdx v <;> simp [h]

theorem embedV4_smul (α : K) (w : Fin 15 → K) : embedV4 (α • w) = α • embedV4 w := by
  funext v; unfold embedV4; cases h : v4LowIdx v <;> simp [h]

theorem embedV4_single (r : Fin 15) (α : K) :
    embedV4 (Pi.single r α) = Pi.single (v4Low r) α := by
  funext v
  by_cases hv : v = top4V
  · subst hv; rw [embedV4_top, Pi.single_eq_of_ne (v4Low_ne_top r).symm]
  · obtain ⟨s, rfl⟩ := v4Low_of_ne_top v hv
    rw [embedV4_v4Low]
    by_cases hsr : s = r
    · subst hsr; simp
    · rw [Pi.single_eq_of_ne hsr, Pi.single_eq_of_ne (fun h ↦ hsr (v4Low_injective h))]

theorem embedV5_v5Init (x : Fin 26 → K) (c : Fin 26) : embedV5 x (v5Init c) = x c := by
  simp [embedV5, v5InitIdx_v5Init]

theorem embedV5_of_wt_ge4 (x : Fin 26 → K) {u : Vertex 5} (hu : 4 ≤ Cube.weight u) :
    embedV5 x u = 0 := by
  simp [embedV5, v5InitIdx_of_wt_ge4 u hu]

theorem restrictV5_embedV5 (x : Fin 26 → K) : restrictV5 (embedV5 x) = x :=
  funext fun c ↦ embedV5_v5Init x c

theorem embedV5_add (x y : Fin 26 → K) : embedV5 (x + y) = embedV5 x + embedV5 y := by
  funext u; unfold embedV5; cases h : v5InitIdx u <;> simp [h]

theorem embedV5_smul (α : K) (x : Fin 26 → K) : embedV5 (α • x) = α • embedV5 x := by
  funext u; unfold embedV5; cases h : v5InitIdx u <;> simp [h]

/-- For upper face `i` and low vertex `r : Fin 11`, the column index in `Fin 26` of
`Fin.insertNth i true (v4Low r)`. -/
def tauLowCol (i : Fin 5) (r : Fin 11) : Fin 26 :=
  (v5InitIdx (Fin.insertNth i true (v4Low ⟨r.1, by omega⟩))).getD 0

/-- For lower face `m` and non-top vertex `s : Fin 15`, the column index in `Fin 26` of
`Fin.insertNth m false (v4Low s)`. -/
def tauW3Col (m : Fin 5) (s : Fin 15) : Fin 26 :=
  (v5InitIdx (Fin.insertNth m false (v4Low s))).getD 0

/-- Inverse lookup for `tauW3Col m`: returns `some s` iff `v5Init c = Fin.insertNth m false (v4Low s)`. -/
def tauW3Src (m : Fin 5) (c : Fin 26) : Option (Fin 15) :=
  if v5Init c m then none else v4LowIdx (lowFaceVert m (v5Init c))

theorem v5Init_tauLowCol : ∀ (i : Fin 5) (r : Fin 11),
    v5Init (tauLowCol i r) = Fin.insertNth i true (v4Low ⟨r.1, by omega⟩) := by decide

theorem v5Init_tauW3Col : ∀ (m : Fin 5) (s : Fin 15),
    v5Init (tauW3Col m s) = Fin.insertNth m false (v4Low s) := by decide

theorem tauW3Col_injective : ∀ m : Fin 5, Function.Injective (tauW3Col m) := by decide

theorem tauLowCol_injective : ∀ i : Fin 5, Function.Injective (tauLowCol i) := by decide

theorem tauW3Src_eq_some_iff : ∀ (m : Fin 5) (c : Fin 26) (s : Fin 15),
    tauW3Src m c = some s ↔ tauW3Col m s = c := by decide

theorem tauLowCol_ne_tauW3Col : ∀ (i : Fin 5) (r : Fin 11) (s : Fin 15),
    tauLowCol i r ≠ tauW3Col i s := by decide

/-! ### Section 2: Universal Face-Dependent Matrix `tauMat` & Bridges (`layB`, `layBPerturb`, `hW123`) -/

/-- Exact normalized lower-face gradient on lower face `m : Fin 5` at any basepoint `b`. -/
def lowGrad (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (m : Fin 5) (r : Fin 15) : K :=
  let v := v4Low r
  let A_m := eval (lower4 b m) (pderiv top4V Q)
  let B_m := eval (lower4 b m) (killVarBT top4V Q)
  (-(eval (lower4 b m) (pderiv v (killVarBT top4V Q)) * A_m -
      B_m * eval (lower4 b m) (pderiv v (pderiv top4V Q)))) / A_m ^ 2

/-- Pack `(c, a, g) ∈ K⁴ × K⁶ × K⁴` into a `Fin 15 → K` gradient vector (`0 ↦ 0`). -/
def cagVec (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K) : Fin 15 → K
  | 0  => 0
  | 1  => c 0
  | 2  => c 1
  | 3  => c 2
  | 4  => c 3
  | 5  => a 0
  | 6  => a 1
  | 7  => a 2
  | 8  => a 3
  | 9  => a 4
  | 10 => a 5
  | 11 => g 0
  | 12 => g 1
  | 13 => g 2
  | 14 => g 3

/-- The exact `15 × 26` matrix of `tauUp Q b · i` determined by the 5 lower-face gradients
`G : Fin 5 → Fin 15 → K`. Each entry is atomic (`0`, `1`, or `G m s`). -/
def tauMat (G : Fin 5 → Fin 15 → K) (i : Fin 5) : Matrix (Fin 15) (Fin 26) K :=
  Matrix.of fun r c ↦
    if hr : r.1 < 11 then
      if c = tauLowCol i ⟨r.1, hr⟩ then 1 else 0
    else
      let q : Fin 4 := ⟨r.1 - 11, by omega⟩
      (tauW3Src (i.succAbove q) c).elim 0 (G (i.succAbove q))

theorem tauMat_mulVec_lt11 (G : Fin 5 → Fin 15 → K) (i : Fin 5) (x : Fin 26 → K)
    (r : Fin 11) :
    (tauMat G i *ᵥ x) ⟨r.1, by omega⟩ = x (tauLowCol i r) := by
  rw [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (tauLowCol i r)]
  · simp [tauMat, r.2]
  · intro c _ hc; simp [tauMat, r.2, hc]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem tauMat_mulVec_w3 (G : Fin 5 → Fin 15 → K) (i : Fin 5) (x : Fin 26 → K) (q : Fin 4) :
    (tauMat G i *ᵥ x) ⟨q.1 + 11, by omega⟩ =
      ∑ s : Fin 15, G (i.succAbove q) s * x (tauW3Col (i.succAbove q) s) := by
  classical
  rw [Matrix.mulVec, dotProduct]
  have hnotlt : ¬ (q.1 + 11 < 11) := by omega
  have hsub : (⟨q.1 + 11 - 11, by omega⟩ : Fin 4) = q := Fin.ext (by dsimp; omega)
  have hterm (c : Fin 26) :
      tauMat G i ⟨q.1 + 11, by omega⟩ c * x c =
        (tauW3Src (i.succAbove q) c).elim 0 (G (i.succAbove q)) * x c := by
    simp only [tauMat, Matrix.of_apply, dite_eq_right hnotlt, hsub]
  simp_rw [hterm]
  calc ∑ c : Fin 26, (tauW3Src (i.succAbove q) c).elim 0 (G (i.succAbove q)) * x c
      = ∑ c ∈ Finset.univ.image (tauW3Col (i.succAbove q)),
          (tauW3Src (i.succAbove q) c).elim 0 (G (i.succAbove q)) * x c := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun c _ hc ↦ ?_
        cases hsrc : tauW3Src (i.succAbove q) c with
        | none => simp
        | some s =>
          exfalso; apply hc
          exact Finset.mem_image.mpr ⟨s, Finset.mem_univ s, (tauW3Src_eq_some_iff _ _ _).mp hsrc⟩
    _ = ∑ s : Fin 15, G (i.succAbove q) s * x (tauW3Col (i.succAbove q) s) := by
        rw [Finset.sum_image (fun a _ b _ h ↦ tauW3Col_injective _ h)]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [(tauW3Src_eq_some_iff _ _ _).mpr rfl]; rfl

private theorem wt_ins_true_ce : ∀ (i : Fin 5) (v : Vertex 4),
    Cube.weight (Fin.insertNth i true v : Vertex 5) = Cube.weight v + 1 := by decide

private theorem missCoord_ins_lagW3_ce : ∀ (i : Fin 5) (q : Fin 4),
    missCoord (Fin.insertNth i true (lagW3 q)) = i.succAbove q := by decide

/-- **Universal Matrix Bridge:** for EVERY `Q : MvPolynomial (Vertex 4) K`, EVERY basepoint `b`,
EVERY direction `η`, and EVERY upper face `i : Fin 5`, `restrictV4 (tauUp Q b η i)` equals
`tauMat (lowGrad Q b) i *ᵥ restrictV5 η`. -/
theorem tauUp_eq_tauMat (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (η : Vertex 5 → K) (i : Fin 5) :
    restrictV4 (tauUp Q b η i) = tauMat (lowGrad Q b) i *ᵥ restrictV5 η := by
  classical
  funext r
  by_cases hr : r.1 < 11
  · let r' : Fin 11 := ⟨r.1, hr⟩
    have hr_eq : (⟨r'.1, by omega⟩ : Fin 15) = r := Fin.ext rfl
    rw [← hr_eq, tauMat_mulVec_lt11]
    dsimp only [restrictV4, restrictV5]
    unfold tauUp
    have hlt4 : Cube.weight (Fin.insertNth i true (v4Low ⟨r'.1, by omega⟩) : Vertex 5) < 4 := by
      rw [wt_ins_true_ce]; have := v4Low_wt_lt3 r'; omega
    rw [ite_eq_left hlt4, v5Init_tauLowCol]
  · let q : Fin 4 := ⟨r.1 - 11, by omega⟩
    have hr_eq : (⟨q.1 + 11, by omega⟩ : Fin 15) = r := Fin.ext (by dsimp only [q]; omega)
    rw [← hr_eq, tauMat_mulVec_w3]
    dsimp only [restrictV4, restrictV5]
    rw [v4Low_lagW3 q]
    unfold tauUp
    have hwt4 : Cube.weight (Fin.insertNth i true (lagW3 q) : Vertex 5) = 4 := by
      rw [wt_ins_true_ce]; have := v4Low_wt_eq3 q; rw [v4Low_lagW3 q] at this; omega
    rw [ite_eq_right (by omega), ite_eq_left hwt4, missCoord_ins_lagW3_ce]
    set m := i.succAbove q
    unfold offM offN lowGrad
    set A_m := eval (lower4 b m) (pderiv top4V Q)
    set B_m := eval (lower4 b m) (killVarBT top4V Q)
    have hnum :
        -((∑ v : Vertex 4, eval (lower4 b m) (pderiv v (killVarBT top4V Q)) * lowEta η m v) * A_m -
          B_m * ∑ v : Vertex 4, eval (lower4 b m) (pderiv v (pderiv top4V Q)) * lowEta η m v) =
        ∑ v : Vertex 4,
          -(eval (lower4 b m) (pderiv v (killVarBT top4V Q)) * A_m -
            B_m * eval (lower4 b m) (pderiv v (pderiv top4V Q))) * lowEta η m v := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ by ring
    rw [hnum, Finset.sum_div]
    have hsub : Finset.univ.image v4Low ⊆ (Finset.univ : Finset (Vertex 4)) := Finset.subset_univ _
    rw [← Finset.sum_subset hsub (fun v _ hv ↦ by
      by_cases hvt : v = top4V
      · subst hvt; unfold lowEta; simp
      · exfalso; apply hv; obtain ⟨s, rfl⟩ := v4Low_of_ne_top v hvt
        exact Finset.mem_image_of_mem v4Low (Finset.mem_univ s))]
    rw [Finset.sum_image (fun a _ c _ h ↦ v4Low_injective h)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have hlow : lowEta η m (v4Low s) = η (v5Init (tauW3Col m s)) := by
      unfold lowEta; rw [ite_eq_right (v4Low_ne_top s), v5Init_tauW3Col]
    rw [hlow]; ring

/-- Dual form of `tauUp_eq_tauMat` on embedded `Fin 26 → K` vectors. -/
theorem tauUp_embedV5_eq_tauMat (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (x : Fin 26 → K) (i : Fin 5) :
    tauUp Q b (embedV5 x) i = embedV4 (tauMat (lowGrad Q b) i *ᵥ x) := by
  conv_rhs => rw [← restrictV5_embedV5 x, ← tauUp_eq_tauMat, embedV4_restrictV4 (tauUp_top Q b _ i)]

/-- `tauUp` ignores the 6 non-initial vertices of weight `≥ 4`. -/
theorem tauUp_eq_zero_of_restrictV5_eq_zero (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    {η : Vertex 5 → K} (h0 : restrictV5 η = 0) (i : Fin 5) (v : Vertex 4) :
    tauUp Q b η i v = 0 := by
  by_cases hv : v = top4V
  · subst hv; exact tauUp_top Q b η i
  · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
    have h := congrFun (tauUp_eq_tauMat Q b η i) r
    rw [h0, Matrix.mulVec_zero] at h
    exact h

/-- **Layered `layB` Specialization:** `lowGrad` at `layB (x 0) (x 1) (x 2) (x 3)` is independent
of `m : Fin 5` and equals `-eval (splitProfX Q x) (pderiv (v4Low r) Q) / eval x (allDegA Q)`. -/
theorem lowGrad_layB_eq {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (m : Fin 5) (r : Fin 15) :
    lowGrad Q (layB (x 0) (x 1) (x 2) (x 3)) m r =
      -eval (splitProfX Q x) (pderiv (v4Low r) Q) / eval x (allDegA Q) := by
  obtain ⟨i, q, hiq⟩ : ∃ i : Fin 5, ∃ q : Fin 4, i.succAbove q = m := by
    revert m; decide
  have h1 := tauUp_layB_lagW3_eq_sum_splitProfX hMA hΔ hα hA (Pi.single (v5Init (tauW3Col m r)) 1) i q
  have h2 := congrFun (tauUp_eq_tauMat Q (layB (x 0) (x 1) (x 2) (x 3))
    (Pi.single (v5Init (tauW3Col m r)) 1) i) ⟨q.1 + 11, by omega⟩
  dsimp only [restrictV4] at h2
  rw [v4Low_lagW3 q, tauMat_mulVec_w3, hiq] at h2
  rw [hiq] at h1
  have hlhs : ∑ s : Fin 15, lowGrad Q (layB (x 0) (x 1) (x 2) (x 3)) m s *
      restrictV5 (Pi.single (v5Init (tauW3Col m r)) (1 : K)) (tauW3Col m s) =
      lowGrad Q (layB (x 0) (x 1) (x 2) (x 3)) m r := by
    rw [Finset.sum_eq_single r]
    · simp [restrictV5]
    · intro s _ hs; simp [restrictV5, Pi.single_eq_of_ne (fun h ↦ hs (tauW3Col_injective m (v5Init_injective h)))]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hrhs : ∑ v : Vertex 4, (if v = top4V then (0 : K) else
      (-MvPolynomial.eval (splitProfX Q x) (pderiv v Q) / MvPolynomial.eval x (allDegA Q)) *
        (Pi.single (M := fun _ : Vertex 5 ↦ K) (v5Init (tauW3Col m r)) (1 : K)) (Fin.insertNth m false v)) =
      -MvPolynomial.eval (splitProfX Q x) (pderiv (v4Low r) Q) / MvPolynomial.eval x (allDegA Q) := by
    rw [Finset.sum_eq_single (v4Low r)]
    · rw [ite_eq_right (v4Low_ne_top r), ← v5Init_tauW3Col m r, Pi.single_eq_same, mul_one]
    · intro v _ hv
      by_cases hvt : v = top4V
      · simp [hvt]
      · obtain ⟨s, rfl⟩ := v4Low_of_ne_top v hvt
        rw [ite_eq_right (v4Low_ne_top s), ← v5Init_tauW3Col m s,
          Pi.single_eq_of_ne (fun h ↦ hv (congrArg v4Low (tauW3Col_injective m (v5Init_injective h)))),
          mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hlhs] at h2
  rw [hrhs] at h1
  exact h2.symm.trans h1

/-- **Direct `hW123` Bridge:** if `tauUp R b η i (lagW3 q)` is given in `(c, a, g)` form (`hW123`),
then `restrictV4 (tauUp R b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η`. -/
theorem tauUp_eq_tauMat_of_hW123 {R : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K}
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp R b η i (lagW3 q) =
        ∑ p : Fin 4, c p * η (Fin.insertNth (i.succAbove q) false (singV p)) +
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (η : Vertex 5 → K) (i : Fin 5) :
    restrictV4 (tauUp R b η i) = tauMat (fun _ ↦ cagVec c a g) i *ᵥ restrictV5 η := by
  funext r
  by_cases hr : r.1 < 11
  · let r' : Fin 11 := ⟨r.1, hr⟩
    have hr_eq : (⟨r'.1, by omega⟩ : Fin 15) = r := Fin.ext rfl
    rw [← hr_eq, tauMat_mulVec_lt11]
    dsimp only [restrictV4, restrictV5]
    unfold tauUp
    have hlt4 : Cube.weight (Fin.insertNth i true (v4Low ⟨r'.1, by omega⟩) : Vertex 5) < 4 := by
      rw [wt_ins_true_ce]; have := v4Low_wt_lt3 r'; omega
    rw [ite_eq_left hlt4, v5Init_tauLowCol]
  · let q : Fin 4 := ⟨r.1 - 11, by omega⟩
    have hr_eq : (⟨q.1 + 11, by omega⟩ : Fin 15) = r := Fin.ext (by dsimp only [q]; omega)
    rw [← hr_eq, tauMat_mulVec_w3]
    dsimp only [restrictV4, restrictV5]
    rw [v4Low_lagW3 q, hW123]
    set m := i.succAbove q
    have hsum15 :
        ∑ s : Fin 15, cagVec c a g s * η (v5Init (tauW3Col m s)) =
          ∑ p : Fin 4, c p * η (Fin.insertNth m false (singV p)) +
          ∑ r' : Fin 6, a r' * η (Fin.insertNth m false (w2V r')) +
          ∑ p : Fin 4, g p * η (Fin.insertNth m false (lagW3 p)) := by
      simp_rw [v5Init_tauW3Col]
      have h15 (f : Fin 15 → K) : ∑ s : Fin 15, f s =
          f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 := by
        simp [Fin.sum_univ_succ]; ring
      have h4 (f : Fin 4 → K) : ∑ p : Fin 4, f p = f 0 + f 1 + f 2 + f 3 := by
        simp [Fin.sum_univ_four]
      have h6 (f : Fin 6 → K) : ∑ p : Fin 6, f p = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
        simp [Fin.sum_univ_six]
      rw [h15, h4, h6, h4]
      have hs0 : v4Low 1 = singV 0 := v4Low_singV 0
      have hs1 : v4Low 2 = singV 1 := v4Low_singV 1
      have hs2 : v4Low 3 = singV 2 := v4Low_singV 2
      have hs3 : v4Low 4 = singV 3 := v4Low_singV 3
      have hw0 : v4Low 5 = w2V 0 := v4Low_w2V 0
      have hw1 : v4Low 6 = w2V 1 := v4Low_w2V 1
      have hw2 : v4Low 7 = w2V 2 := v4Low_w2V 2
      have hw3 : v4Low 8 = w2V 3 := v4Low_w2V 3
      have hw4 : v4Low 9 = w2V 4 := v4Low_w2V 4
      have hw5 : v4Low 10 = w2V 5 := v4Low_w2V 5
      have hl0 : v4Low 11 = lagW3 0 := v4Low_lagW3 0
      have hl1 : v4Low 12 = lagW3 1 := v4Low_lagW3 1
      have hl2 : v4Low 13 = lagW3 2 := v4Low_lagW3 2
      have hl3 : v4Low 14 = lagW3 3 := v4Low_lagW3 3
      simp only [cagVec, zero_mul, zero_add, hs0, hs1, hs2, hs3, hw0, hw1, hw2, hw3, hw4, hw5,
        hl0, hl1, hl2, hl3]
      ring
    exact hsum15.symm

/-- **Perturbed `layBPerturb` Specialization (touched lower face `w₀.1 m = true`):**
`lowGrad` is completely unchanged from `layB`. -/
theorem lowGrad_layBPerturb_of_true (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K)
    (w₀ : InitialVertex 4) (s : K) {m : Fin 5} (hm : w₀.1 m = true) :
    lowGrad Q (layBPerturb x₀ x₁ x₂ x₃ w₀ s) m = lowGrad Q (layB x₀ x₁ x₂ x₃) m := by
  funext r
  have hlow : lower4 (layBPerturb x₀ x₁ x₂ x₃ w₀ s) m = lower4 (layB x₀ x₁ x₂ x₃) m := by
    funext v
    simp only [lower4, ext0, layBPerturb]
    split_ifs with hlt
    · refine update_of_ne ?_ _ _
      intro heq
      have hbit := congrArg (fun u : InitialVertex 4 ↦ u.1 m) heq
      simp [hm] at hbit
    · rfl
  simp only [lowGrad, hlow]

private theorem v4Low_wt_ne4 : ∀ r : Fin 15, Cube.weight (v4Low r) ≠ 4 := by decide

private theorem lower4_layB_ce (x₀ x₁ x₂ x₃ : K) (m : Fin 5) :
    lower4 (layB x₀ x₁ x₂ x₃) m = topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 := by
  funext v
  by_cases hv : v = top4V
  · subst hv
    have hw4 : Cube.weight (Fin.insertNth m false top4V : Vertex 5) = 4 := by revert m; decide
    simp [lower4, ext0, hw4, topProfile, show Cube.weight top4V = 4 by decide]
  · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
    have hlt : Cube.weight (Fin.insertNth m false (v4Low r) : Vertex 5) < 4 := by
      rw [← v5Init_tauW3Col]; exact wt_v5Init_lt4 _
    have hwt : Cube.weight (Fin.insertNth m false (v4Low r) : Vertex 5) = Cube.weight (v4Low r) := by
      revert m r; decide
    simp only [lower4, ext0, layB, w3PerturbInit, dite_eq_left hlt, hwt]
    have hle := Cube.CountingCompletion.weight_le (v4Low r)
    have hne4 : Cube.weight (v4Low r) ≠ 4 := v4Low_wt_ne4 r
    rcases (show Cube.weight (v4Low r) = 0 ∨ Cube.weight (v4Low r) = 1 ∨
        Cube.weight (v4Low r) = 2 ∨ Cube.weight (v4Low r) = 3 by omega) with h | h | h | h <;>
      simp [topProfile, h]

private theorem lower4_layBPerturb_of_false_ce (x₀ x₁ x₂ x₃ : K) (w₀ : InitialVertex 4) (s : K)
    {m : Fin 5} (hm : w₀.1 m = false) :
    lower4 (layBPerturb x₀ x₁ x₂ x₃ w₀ s) m =
      update (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (lowFaceVert m w₀.1)
        (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 (lowFaceVert m w₀.1) + s) := by
  rw [← lower4_layB_ce x₀ x₁ x₂ x₃ m]
  funext v
  by_cases hv : v = lowFaceVert m w₀.1
  · subst hv
    have hins : (Fin.insertNth m false (lowFaceVert m w₀.1) : Vertex 5) = w₀.1 := by
      funext k
      by_cases hkm : k = m
      · subst hkm; simp [hm]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hkm; simp [lowFaceVert]
    have hlt : Cube.weight (Fin.insertNth m false (lowFaceVert m w₀.1) : Vertex 5) < 4 := by
      rw [hins]; exact w₀.2
    have hsub : (⟨Fin.insertNth m false (lowFaceVert m w₀.1), hlt⟩ : InitialVertex 4) = w₀ :=
      Subtype.ext hins
    simp only [lower4, ext0, hlt, dite_true, layBPerturb, hsub, update_self]
  · rw [update_of_ne hv]
    simp only [lower4, ext0, layBPerturb]
    split_ifs with hlt
    · refine update_of_ne ?_ _ _
      intro heq
      apply hv
      have h1 : (Fin.insertNth m false v : Vertex 5) = w₀.1 := congrArg Subtype.val heq
      funext k
      have hk := congrFun h1 (Fin.succAbove m k)
      simpa [lowFaceVert] using hk
    · rfl

/-- **Perturbed `layBPerturb` Specialization (untouched lower face `w₀.1 m = false`):**
exact affine-in-`s` Hessian formula for `lowGrad Q (layBPerturb x₀ x₁ x₂ x₃ w₀ s) m r`! -/
theorem lowGrad_layBPerturb_of_false {Q : MvPolynomial (Vertex 4) K} (hC : AllDegCandidate Q)
    (hΔ : allDegDisc Q = 0) {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (w₀ : InitialVertex 4) (s : K) {m : Fin 5} (hm : w₀.1 m = false)
    (hG0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0)
      (pderiv (lowFaceVert m w₀.1) (topAt (x4Val Q ![x₀, x₁, x₂, x₃]) Q)) = 0)
    (hreg : eval (lower4 (layBPerturb x₀ x₁ x₂ x₃ w₀ s) m) (pderiv top4V Q) ≠ 0)
    (r : Fin 15) :
    let W := topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0
    let φ := x4Val Q ![x₀, x₁, x₂, x₃]
    let v_m := lowFaceVert m w₀.1
    lowGrad Q (layBPerturb x₀ x₁ x₂ x₃ w₀ s) m r =
      -(eval W (pderiv (v4Low r) (topAt φ Q)) +
        s * eval W (pderiv v_m (pderiv (v4Low r) (topAt φ Q)))) /
        eval (lower4 (layBPerturb x₀ x₁ x₂ x₃ w₀ s) m) (pderiv top4V Q) := by
  intro W φ v_m
  have hMA := hC.multiAffine
  set b' := layBPerturb x₀ x₁ x₂ x₃ w₀ s
  have hW' : lower4 b' m = update W v_m (W v_m + s) := lower4_layBPerturb_of_false_ce x₀ x₁ x₂ x₃ w₀ s hm
  -- `topAt φ Q` vanishes at `W`, hence also at `W'` by `hG0`!
  have hQ_W : eval W (topAt φ Q) = 0 := by
    unfold topAt
    rw [map_add, map_mul, eval_C]
    have hA_W : eval W (pderiv top4V Q) = eval ![x₀, x₁, x₂, x₃] (allDegA Q) := by
      rw [← eval_topA]; exact (eval_diag_topA_topB_eq_allDeg hMA x₀ x₁ x₂ x₃).1
    have hB_W : eval W (killVarBT top4V Q) = eval ![x₀, x₁, x₂, x₃] (allDegB Q) := by
      rw [eval_killVarBT]
      have hupd : update W top4V 0 = W := by
        funext v; by_cases hv : v = top4V
        · subst hv; simp [W, topProfile, show Cube.weight top4V = 4 by decide]
        · simp [hv]
      rw [hupd, ← eval_topB]; exact (eval_diag_topA_topB_eq_allDeg hMA x₀ x₁ x₂ x₃).2
    have hA_ev : eval ![x₀, x₁, x₂, x₃] (allDegA Q) =
        eval ![x₁, x₂, x₃] (allDegAlpha Q) * x₀ + eval ![x₁, x₂, x₃] (allDegGamma Q) := by
      have hs : ((![x₀, x₁, x₂, x₃] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, x₃] := by
        funext i; fin_cases i <;> rfl
      simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]; rfl
    have hB_ev : eval ![x₀, x₁, x₂, x₃] (allDegB Q) =
        eval ![x₁, x₂, x₃] (allDegBeta Q) * x₀ + eval ![x₁, x₂, x₃] (allDegDelta Q) := by
      have hs : ((![x₀, x₁, x₂, x₃] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, x₃] := by
        funext i; fin_cases i <;> rfl
      simp only [allDegB, map_add, map_mul, eval_rename, eval_X, hs]; rfl
    rw [hA_W, hB_W, hA_ev, hB_ev]
    have hd : eval ![x₁, x₂, x₃] (allDegDisc Q) = 0 := by rw [hΔ, map_zero]
    simp only [allDegDisc, map_sub, map_mul] at hd
    have hφ : φ = -eval ![x₁, x₂, x₃] (allDegBeta Q) / eval ![x₁, x₂, x₃] (allDegAlpha Q) := rfl
    rw [hφ]; field_simp [hα]; linear_combination hd
  have hQ_W' : eval (lower4 b' m) (topAt φ Q) = 0 := by
    rw [hW']
    have h1 := eval_update_of_degreeOf_le_one (degreeOf_topAt_le hMA φ v_m) W (W v_m + s)
    have h0 := eval_update_of_degreeOf_le_one (degreeOf_topAt_le hMA φ v_m) W (W v_m)
    rw [update_eq_self, hQ_W] at h0
    rw [hG0] at h1 h0
    linear_combination h1 - h0
  have hB_eq : eval (lower4 b' m) (killVarBT top4V Q) = -φ * eval (lower4 b' m) (pderiv top4V Q) := by
    unfold topAt at hQ_W'; rw [map_add, map_mul, eval_C] at hQ_W'; linear_combination hQ_W'
  -- Linear-in-`s` expansion of `eval (update W v_m (W v_m + s)) (pderiv (v4Low r) (topAt φ Q))`:
  have hdeg : (pderiv (v4Low r) (topAt φ Q)).degreeOf v_m ≤ 1 :=
    (pderiv_degreeOf_le_bt (v4Low r) v_m _).trans (degreeOf_topAt_le hMA φ v_m)
  have hlin1 := eval_update_of_degreeOf_le_one hdeg W (W v_m + s)
  have hlin0 := eval_update_of_degreeOf_le_one hdeg W (W v_m)
  rw [update_eq_self] at hlin0
  have hexp : eval (lower4 b' m) (pderiv (v4Low r) (topAt φ Q)) =
      eval W (pderiv (v4Low r) (topAt φ Q)) +
        s * eval W (pderiv v_m (pderiv (v4Low r) (topAt φ Q))) := by
    rw [hW']; linear_combination hlin1 - hlin0
  have hpd_topAt :
      eval (lower4 b' m) (pderiv (v4Low r) (topAt φ Q)) =
        eval (lower4 b' m) (pderiv (v4Low r) (killVarBT top4V Q)) +
          φ * eval (lower4 b' m) (pderiv (v4Low r) (pderiv top4V Q)) := by
    unfold topAt; simp only [map_add, pderiv_mul, pderiv_C, zero_mul, zero_add, map_mul, eval_C]
  unfold lowGrad
  rw [hB_eq, ← hexp, hpd_topAt]
  field_simp [hreg]; ring

/-! ### Section 3: Ultra-Compact `4 × 4` Surjectivity Certificate (`surjBlock4`) -/

/-- The `4 × 4` submatrix of `tauMat G i` on rows `11..14` (`lagW3 0..3`) and 4 chosen
`i`-false columns `tauW3Col i (cols k)` (`k : Fin 4`). Since `i`-false columns vanish on
rows `0..10`, `(surjBlock4 G i cols).det ≠ 0` is **necessary and sufficient** for surjectivity of
`tauMat G i` onto `K¹⁵`! -/
def surjBlock4 (G : Fin 5 → Fin 15 → K) (i : Fin 5) (cols : Fin 4 → Fin 15) :
    Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun q k ↦ (tauW3Src (i.succAbove q) (tauW3Col i (cols k))).elim 0 (G (i.succAbove q))

/-- Explicit expansion of `M.det` for `4 × 4` matrices (for fast symbolic `det ≠ 0` checks). -/
theorem det_fin_four_ce (M : Matrix (Fin 4) (Fin 4) K) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) +
               M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
               M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) +
               M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
               M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) +
               M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.submatrix_apply, Matrix.det_fin_three, Fin.val_zero, Fin.val_one,
    Fin.val_two, Fin.succAbove]
  norm_num [Fin.lt_def]
  ring

/-- **4-Column Surjectivity Certificate Soundness:** if `(surjBlock4 G i cols).det ≠ 0`, then
`tauUp Q b · i` is surjective onto all non-top directions `Vertex 4 → K`. -/
theorem surj_of_surjBlock4_det_ne_zero {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {G : Fin 5 → Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat G i *ᵥ restrictV5 η)
    {i : Fin 5} (cols : Fin 4 → Fin 15) (hdet : (surjBlock4 G i cols).det ≠ 0) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η i v = w v := by
  classical
  intro w
  let x_low : Fin 26 → K := ∑ r : Fin 11, w (v4Low ⟨r.1, by omega⟩) • Pi.single (tauLowCol i r) 1
  let w_rem : Fin 4 → K := fun q ↦ w (lagW3 q) - (tauMat G i *ᵥ x_low) ⟨q.1 + 11, by omega⟩
  let M : Matrix (Fin 4) (Fin 4) K := surjBlock4 G i cols
  let y : Fin 4 → K := M⁻¹ *ᵥ w_rem
  have hMy : M *ᵥ y = w_rem := by
    dsimp only [y]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  let x_hi : Fin 26 → K := ∑ k : Fin 4, y k • Pi.single (tauW3Col i (cols k)) 1
  have hlow_lt11 (r : Fin 11) : (tauMat G i *ᵥ x_low) ⟨r.1, by omega⟩ = w (v4Low ⟨r.1, by omega⟩) := by
    rw [tauMat_mulVec_lt11]
    dsimp only [x_low]
    rw [Finset.sum_apply, Finset.sum_eq_single r]
    · simp
    · intro s _ hs; simp [Pi.single_eq_of_ne (fun h ↦ hs (tauLowCol_injective i h.symm))]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hhi_lt11 (r : Fin 11) : (tauMat G i *ᵥ x_hi) ⟨r.1, by omega⟩ = 0 := by
    rw [tauMat_mulVec_lt11]
    dsimp only [x_hi]
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [Pi.single_eq_of_ne (tauLowCol_ne_tauW3Col i r (cols k))]
  have hhi_w3 (q : Fin 4) : (tauMat G i *ᵥ x_hi) ⟨q.1 + 11, by omega⟩ = w_rem q := by
    rw [← hMy]
    dsimp only [x_hi]
    rw [Matrix.mulVec_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single, Pi.smul_apply,
      op_smul_eq_mul, mul_one, Matrix.col_apply]
    have hnotlt : ¬ (q.1 + 11 < 11) := by omega
    have hsub : (⟨q.1 + 11 - 11, by omega⟩ : Fin 4) = q := Fin.ext (by dsimp; omega)
    simp only [M, surjBlock4, tauMat, Matrix.of_apply, dite_eq_right hnotlt, hsub, mul_comm]
  refine ⟨embedV5 (x_low + x_hi), fun v hv ↦ ?_⟩
  obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
  have h := congrFun (hG (embedV5 (x_low + x_hi)) i) r
  dsimp only [restrictV4] at h
  rw [h, restrictV5_embedV5, Matrix.mulVec_add, Pi.add_apply]
  by_cases hr : r.1 < 11
  · let r' : Fin 11 := ⟨r.1, hr⟩
    have hr_eq : (⟨r'.1, by omega⟩ : Fin 15) = r := Fin.ext rfl
    rw [← hr_eq, hlow_lt11, hhi_lt11, add_zero]
  · let q : Fin 4 := ⟨r.1 - 11, by omega⟩
    have hr_eq : (⟨q.1 + 11, by omega⟩ : Fin 15) = r := Fin.ext (by dsimp only [q]; omega)
    rw [← hr_eq, hhi_w3, v4Low_lagW3 q]
    dsimp only [w_rem]; ring

/-! ### Section 4: Sparse Vectors & Sparse DAG Certificate Engines (`SumProg`, `LiftProg`) -/

/-- Sparse linear combination of standard basis vectors in `Fin n → K`. -/
def sparseVec {n : ℕ} (entries : List (Fin n × K)) : Fin n → K :=
  fun k ↦ (entries.map fun p ↦ if p.1 = k then p.2 else 0).sum

theorem sparseVec_nil {n : ℕ} : sparseVec ([] : List (Fin n × K)) = 0 := rfl

theorem sparseVec_cons {n : ℕ} (p : Fin n × K) (rest : List (Fin n × K)) :
    sparseVec (p :: rest) = p.2 • Pi.single p.1 1 + sparseVec rest := by
  funext k
  simp only [sparseVec, List.map_cons, List.sum_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  by_cases h : p.1 = k
  · subst h; simp
  · simp [h]

/-- Sparse matrix-vector multiplication: reduces `tauMat G i *ᵥ sparseVec entries` directly to a
sum over the nonzero entries of `entries` (zero `Fin 26` expansion!). -/
theorem tauMat_mulVec_sparseVec (G : Fin 5 → Fin 15 → K) (i : Fin 5)
    (entries : List (Fin 26 × K)) (r : Fin 15) :
    (tauMat G i *ᵥ sparseVec entries) r =
      (entries.map fun p ↦ tauMat G i r p.1 * p.2).sum := by
  induction entries with
  | nil => simp [sparseVec_nil]
  | cons p rest ih =>
    rw [sparseVec_cons, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec_single, Pi.smul_apply, op_smul_eq_mul, mul_one, Matrix.col_apply,
      ih, List.map_cons, List.sum_cons]
    ring

/-! #### 4A. `(SUM)` Certificate Engine (`SumProg`) & `S2Z → kerImgClosure` Bridge -/

/-- If `tauUp Q b · i` is surjective on all 5 faces and `(SUM)` holds, then
`kerImgClosure Finset.univ Q b` automatically contains every non-top direction (`15D`)! -/
theorem kerImgClosure_full_of_surj_and_sum {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    (hSURJ : ∀ i : Fin 5, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q b η i v = w v)
    (hSUM : ∀ x : Vertex 5 → K, ∃ μ : Fin 5 → Vertex 5 → K,
      (∀ j v, tauUp Q b (μ j) j v = 0) ∧ ∀ S, ∑ j, μ j S = x S) :
    ∀ w : Vertex 4 → K, w top4V = 0 → w ∈ kerImgClosure Finset.univ Q b := by
  intro w hw_top
  obtain ⟨η, hη⟩ := hSURJ 0 w
  have hw_eq : tauUp Q b η 0 = w := by
    funext v
    by_cases hv : v = top4V
    · subst hv; rw [tauUp_top, hw_top]
    · exact hη v hv
  obtain ⟨μ, hμ_ker, hμ_sum⟩ := hSUM η
  have hη_eq : η = ∑ j : Fin 5, μ j := by
    funext S; rw [Finset.sum_apply]; exact (hμ_sum S).symm
  rw [← hw_eq, hη_eq]
  change tauUpLin Q b 0 (∑ j : Fin 5, μ j) ∈ kerImgClosure Finset.univ Q b
  rw [map_sum]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  refine mem_kerImgClosure_iff.mpr ⟨1, ?_⟩
  rw [kerImgStep]
  refine Submodule.mem_sup_right ?_
  refine Submodule.mem_iSup_of_mem (0 : Fin 5) (Submodule.mem_iSup_of_mem (Finset.mem_univ 0)
    (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (Finset.mem_univ j) ?_)))
  refine ⟨μ j, ?_, rfl⟩
  change tauUp Q b (μ j) j ∈ kerImgStep Finset.univ Q b 0
  rw [kerImgStep, Submodule.mem_bot]
  exact funext (hμ_ker j)

/-- A single step in a sparse `(SUM)` certificate program. -/
inductive SumStep (K : Type*) where
  /-- Kernel vector `sparseVec η ∈ ker(tauMat G j)`. -/
  | ker (j : Fin 5) (η : List (Fin 26 × K))
  /-- Sparse linear combination `∑ (idx, α) ∈ terms, α • acc[idx]` of earlier steps. -/
  | comb (terms : List (Nat × K))

/-- Execute a `SumProg` to obtain its list of `Fin 26 → K` vectors. -/
def runSumProg (prog : List (SumStep K)) : List (Fin 26 → K) :=
  prog.foldl (fun acc step ↦
    let v : Fin 26 → K := match step with
      | .ker _ η => sparseVec η
      | .comb terms => fun c ↦ (terms.map fun p ↦ p.2 * (acc.getD p.1 0) c).sum
    acc ++ [v]) []

/-- Validity of a `SumProg`: every `.ker j η` step lies in `ker(tauMat G j)`. -/
abbrev SumProgValid (G : Fin 5 → Fin 15 → K) (prog : List (SumStep K)) : Prop :=
  ∀ step ∈ prog, match step with
    | .ker j η => ∀ r : Fin 15, (tauMat G j *ᵥ sparseVec η) r = 0
    | .comb _ => True

/-- The sum of kernels `⨆ j : Fin 5, ker(tauMat G j)` inside `Fin 26 → K`. -/
def kerSumSub (G : Fin 5 → Fin 15 → K) : Submodule K (Fin 26 → K) :=
  ⨆ j : Fin 5, LinearMap.ker (Matrix.mulVecLin (tauMat G j))

theorem foldl_sumProg_mem (G : Fin 5 → Fin 15 → K) (prog : List (SumStep K))
    (acc : List (Fin 26 → K)) (hacc : ∀ v ∈ acc, v ∈ kerSumSub G)
    (hvalid : SumProgValid G prog) :
    ∀ v ∈ prog.foldl (fun acc step ↦
      let v : Fin 26 → K := match step with
        | .ker _ η => sparseVec η
        | .comb terms => fun c ↦ (terms.map fun p ↦ p.2 * (acc.getD p.1 0) c).sum
      acc ++ [v]) acc, v ∈ kerSumSub G := by
  induction prog generalizing acc with
  | nil => exact hacc
  | cons step rest ih =>
    simp only [List.foldl_cons]
    refine ih _ (fun v hv ↦ ?_) (fun s hs ↦ hvalid s (List.mem_cons_of_mem step hs))
    rw [List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact hacc v hv
    · cases step with
      | ker j η =>
        have hk : ∀ r : Fin 15, (tauMat G j *ᵥ sparseVec η) r = 0 :=
          hvalid (.ker j η) List.mem_cons_self
        refine Submodule.mem_iSup_of_mem j ?_
        rw [LinearMap.mem_ker]; exact funext hk
      | comb terms =>
        have hcomb : ∀ l : List (Nat × K),
            (fun c ↦ (l.map fun p ↦ p.2 * (acc.getD p.1 0) c).sum) ∈ kerSumSub G := by
          intro l; induction l with
          | nil => exact (kerSumSub G).zero_mem
          | cons p ps ihp =>
            have hget : acc.getD p.1 0 ∈ kerSumSub G := by
              by_cases hlt : p.1 < acc.length
              · rw [List.getD_eq_getElem _ _ hlt]; exact hacc _ (List.getElem_mem hlt)
              · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; exact (kerSumSub G).zero_mem
            have heq : (fun c ↦ ((p :: ps).map fun q ↦ q.2 * (acc.getD q.1 0) c).sum) =
                p.2 • acc.getD p.1 0 + fun c ↦ (ps.map fun q ↦ q.2 * (acc.getD q.1 0) c).sum := by
              funext c; simp
            rw [heq]; exact (kerSumSub G).add_mem ((kerSumSub G).smul_mem p.2 hget) ihp
        exact hcomb terms

/-- Soundness of `SumProg`: every produced vector lies in `⨆ j, ker(tauMat G j)`. -/
theorem runSumProg_mem_kerSumSub (G : Fin 5 → Fin 15 → K) (prog : List (SumStep K))
    (hvalid : SumProgValid G prog) :
    ∀ v ∈ runSumProg prog, v ∈ kerSumSub G :=
  foldl_sumProg_mem G prog [] (by simp) hvalid

/-- **Soundness of `(SUM)` Certificate:** if `prog` is valid and its outputs combine to
`scale c • Pi.single c 1` (`scale c ≠ 0`) for every `c : Fin 26`, then `(SUM)` holds on all 32
vertices `Vertex 5 → K`! -/
theorem sum_of_sumProg {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {G : Fin 5 → Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat G i *ᵥ restrictV5 η)
    (prog : List (SumStep K)) (hvalid : SumProgValid G prog)
    (finalComb : Fin 26 → List (Nat × K)) (scale : Fin 26 → K) (hscale : ∀ c, scale c ≠ 0)
    (hfinal : ∀ c c' : Fin 26,
      ((finalComb c).map fun p ↦ p.2 * ((runSumProg prog).getD p.1 0) c').sum =
        if c' = c then scale c else 0) :
    ∀ x : Vertex 5 → K, ∃ μ : Fin 5 → Vertex 5 → K,
      (∀ j v, tauUp Q b (μ j) j v = 0) ∧ ∀ S, ∑ j, μ j S = x S := by
  have hmem_run := runSumProg_mem_kerSumSub G prog hvalid
  have hsingle (c : Fin 26) : (Pi.single c (1 : K) : Fin 26 → K) ∈ kerSumSub G := by
    have hcomb_mem : (fun c' ↦ ((finalComb c).map fun p ↦
        p.2 * ((runSumProg prog).getD p.1 0) c').sum) ∈ kerSumSub G := by
      generalize finalComb c = l
      induction l with
      | nil => exact (kerSumSub G).zero_mem
      | cons p ps ihp =>
        have hget : (runSumProg prog).getD p.1 0 ∈ kerSumSub G := by
          by_cases hlt : p.1 < (runSumProg prog).length
          · rw [List.getD_eq_getElem _ _ hlt]; exact hmem_run _ (List.getElem_mem hlt)
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt)]; exact (kerSumSub G).zero_mem
        have heq : (fun c' ↦ ((p :: ps).map fun q ↦ q.2 * ((runSumProg prog).getD q.1 0) c').sum) =
            p.2 • (runSumProg prog).getD p.1 0 +
              fun c' ↦ (ps.map fun q ↦ q.2 * ((runSumProg prog).getD q.1 0) c').sum := by
          funext c'; simp
        rw [heq]; exact (kerSumSub G).add_mem ((kerSumSub G).smul_mem p.2 hget) ihp
    have hsc : (scale c)⁻¹ • (fun c' ↦ ((finalComb c).map fun p ↦
        p.2 * ((runSumProg prog).getD p.1 0) c').sum) = Pi.single c 1 := by
      funext c'; rw [Pi.smul_apply, smul_eq_mul, hfinal c c']
      by_cases h : c' = c
      · subst h; simp [inv_mul_cancel₀ (hscale c')]
      · simp [h]
    rw [← hsc]
    exact (kerSumSub G).smul_mem _ hcomb_mem
  have htop_kerSum : ∀ z : Fin 26 → K, z ∈ kerSumSub G := by
    intro z
    have hz : z = ∑ c : Fin 26, z c • Pi.single c 1 := by
      funext c'; rw [Finset.sum_apply, Finset.sum_eq_single c']
      · simp
      · intro c _ hc; simp [Pi.single_eq_of_ne (Ne.symm hc)]
      · intro h; exact absurd (Finset.mem_univ c') h
    rw [hz]
    exact Submodule.sum_mem _ fun c _ ↦ (kerSumSub G).smul_mem (z c) (hsingle c)
  -- Convert `z ∈ ⨆ j : Fin 5, ker (tauMat G j)` to `∃ ν : Fin 5 → Fin 26 → K, ...`
  have hdecomp26 : ∀ z : Fin 26 → K, ∃ ν : Fin 5 → Fin 26 → K,
      (∀ j, tauMat G j *ᵥ ν j = 0) ∧ ∑ j : Fin 5, ν j = z := by
    intro z
    have hz := htop_kerSum z
    unfold kerSumSub at hz
    induction hz using Submodule.iSup_induction' with
    | mem j u hu =>
      refine ⟨Pi.single j u, fun k ↦ ?_, by simp⟩
      by_cases hkj : k = j
      · subst hkj; simpa using hu
      · rw [Pi.single_eq_of_ne hkj, Matrix.mulVec_zero]
    | zero => exact ⟨0, fun j ↦ by simp, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨ν₁, h1k, h1s⟩ := hx; obtain ⟨ν₂, h2k, h2s⟩ := hy
      refine ⟨ν₁ + ν₂, fun j ↦ ?_, by simp only [Pi.add_apply, Finset.sum_add_distrib, h1s, h2s]⟩
      simp [Matrix.mulVec_add, h1k j, h2k j]
  intro x
  obtain ⟨ν, hνk, hνs⟩ := hdecomp26 (restrictV5 x)
  let x_hi : Vertex 5 → K := fun S ↦ x S - embedV5 (restrictV5 x) S
  have hx_hi_res : restrictV5 x_hi = 0 := by
    funext c; simp [x_hi, restrictV5, embedV5_v5Init]
  let μ : Fin 5 → Vertex 5 → K := fun j S ↦ embedV5 (ν j) S + if j = 0 then x_hi S else 0
  refine ⟨μ, fun j v ↦ ?_, fun S ↦ ?_⟩
  · have hlin := tauUp_lin Q b (embedV5 (ν j)) (fun S ↦ if j = 0 then x_hi S else 0) 1 j v
    simp only [one_mul] at hlin
    change tauUp Q b (fun S ↦ embedV5 (ν j) S + if j = 0 then x_hi S else 0) j v = 0
    rw [hlin]
    have h1 : tauUp Q b (embedV5 (ν j)) j v = 0 := by
      by_cases hv : v = top4V
      · subst hv; exact tauUp_top Q b _ j
      · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
        have hr := congrFun (hG (embedV5 (ν j)) j) r
        rw [restrictV5_embedV5, hνk j] at hr; exact hr
    have h2 : tauUp Q b (fun S ↦ if j = 0 then x_hi S else 0) j v = 0 := by
      by_cases hj : j = 0
      · simp only [hj, ↓reduceIte]
        by_cases hv : v = top4V
        · subst hv; exact tauUp_top Q b _ 0
        · obtain ⟨r, rfl⟩ := v4Low_of_ne_top v hv
          have hr := congrFun (hG x_hi 0) r
          rw [hx_hi_res, Matrix.mulVec_zero] at hr; exact hr
      · simp only [hj, ↓reduceIte]; exact tauUp_zero Q b j v
    rw [h1, h2, add_zero]
  · simp only [μ, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsum_emb : ∑ j : Fin 5, embedV5 (ν j) S = embedV5 (restrictV5 x) S := by
      rw [← hνs]
      have h : ∀ t : Finset (Fin 5), ∑ j ∈ t, embedV5 (ν j) S = embedV5 (∑ j ∈ t, ν j) S := by
        intro t; induction t using Finset.induction_on with
        | empty => simp only [Finset.sum_empty]; unfold embedV5; cases v5InitIdx S <;> rfl
        | insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, embedV5_add, Pi.add_apply]
      exact h Finset.univ
    rw [hsum_emb]; dsimp only [x_hi]; ring

/-! #### 4B. `kerImgClosure` & `coupledKerImgClosure` Certificate Engine (`LiftProg`) -/

/-- A single step in a sparse `kerImgClosure` / `coupledKerImgClosure` certificate program.
- `.lift i j η linComb`: certifies `tauMat G j *ᵥ sparseVec η = ∑ (idx, α) ∈ linComb, α • acc[idx]`
  for `i ∈ S_surj`, `j ∈ S_all`, and emits `tauMat G i *ᵥ sparseVec η`!
  (Setting `linComb = []` gives a pure kernel lift `tauMat G j *ᵥ sparseVec η = 0`.)
- `.comb terms`: emits the sparse linear combination `∑ (idx, α) ∈ terms, α • acc[idx]`
  (zero verification obligation!). -/
inductive LiftStep (K : Type*) where
  | lift (i j : Fin 5) (η : List (Fin 26 × K)) (linComb : List (Nat × K))
  | comb (terms : List (Nat × K))

/-- Execute a `LiftProg` starting from accumulator `acc`. -/
def runLiftProgFrom (G : Fin 5 → Fin 15 → K) (acc : List (Fin 15 → K)) :
    List (LiftStep K) → List (Fin 15 → K)
  | [] => acc
  | (.lift i _ η _) :: rest =>
      runLiftProgFrom G (acc ++ [tauMat G i *ᵥ sparseVec η]) rest
  | (.comb terms) :: rest =>
      runLiftProgFrom G (acc ++ [fun r ↦ (terms.map fun p ↦ p.2 * (acc.getD p.1 0) r).sum]) rest

/-- Execute a `LiftProg` from the empty accumulator. -/
def runLiftProg (G : Fin 5 → Fin 15 → K) (prog : List (LiftStep K)) : List (Fin 15 → K) :=
  runLiftProgFrom G [] prog

/-- Validity predicate for a `LiftProg` on `(S_surj, S_all)` and face-dependent gradients `G`. -/
def LiftProgValid (S_surj S_all : Finset (Fin 5)) (G : Fin 5 → Fin 15 → K) :
    List (Fin 15 → K) → List (LiftStep K) → Prop
  | _, [] => True
  | acc, (.lift i j η linComb) :: rest =>
      i ∈ S_surj ∧ j ∈ S_all ∧
      (∀ r : Fin 15, (tauMat G j *ᵥ sparseVec η) r =
        (linComb.map fun p ↦ p.2 * (acc.getD p.1 0) r).sum) ∧
      LiftProgValid S_surj S_all G (acc ++ [tauMat G i *ᵥ sparseVec η]) rest
  | acc, (.comb terms) :: rest =>
      LiftProgValid S_surj S_all G
        (acc ++ [fun r ↦ (terms.map fun p ↦ p.2 * (acc.getD p.1 0) r).sum]) rest

/-- Abstract soundness of `LiftProg` for ANY submodule `E ≤ Vertex 4 → K` closed under the
single lift step `i ∈ S_surj, j ∈ S_all, tauUp η j ∈ E ⟹ tauUp η i ∈ E`. -/
theorem runLiftProgFrom_mem_of_liftClosed {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {S_surj S_all : Finset (Fin 5)} {G : Fin 5 → Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat G i *ᵥ restrictV5 η)
    (E : Submodule K (Vertex 4 → K))
    (hLift : ∀ i ∈ S_surj, ∀ j ∈ S_all, ∀ η : Vertex 5 → K,
      tauUp Q b η j ∈ E → tauUp Q b η i ∈ E)
    (prog : List (LiftStep K)) (acc : List (Fin 15 → K))
    (hacc : ∀ v ∈ acc, embedV4 v ∈ E)
    (hvalid : LiftProgValid S_surj S_all G acc prog) :
    ∀ v ∈ runLiftProgFrom G acc prog, embedV4 v ∈ E := by
  induction prog generalizing acc with
  | nil => exact hacc
  | cons step rest ih =>
    cases step with
    | lift i j η linComb =>
      rcases hvalid with ⟨hi, hj, hmatch, hrest⟩
      refine ih _ (fun v hv ↦ ?_) hrest
      rw [List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact hacc v hv
      · have hcomb_mem : embedV4 (fun r ↦ (linComb.map fun p ↦ p.2 * (acc.getD p.1 0) r).sum) ∈ E := by
          generalize linComb = l
          induction l with
          | nil => rw [show (fun _ : Fin 15 ↦ (([] : List (Nat × K)).map _).sum) = 0 from rfl,
              embedV4_zero]; exact E.zero_mem
          | cons p ps ihp =>
            have hget : embedV4 (acc.getD p.1 0) ∈ E := by
              by_cases hlt : p.1 < acc.length
              · rw [List.getD_eq_getElem _ _ hlt]; exact hacc _ (List.getElem_mem hlt)
              · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt), embedV4_zero]; exact E.zero_mem
            have heq : (fun r ↦ ((p :: ps).map fun q ↦ q.2 * (acc.getD q.1 0) r).sum) =
                p.2 • acc.getD p.1 0 + fun r ↦ (ps.map fun q ↦ q.2 * (acc.getD q.1 0) r).sum := by
              funext r; simp
            rw [heq, embedV4_add, embedV4_smul]
            exact E.add_mem (E.smul_mem p.2 hget) ihp
        have hτj : tauUp Q b (embedV5 (sparseVec η)) j =
            embedV4 (tauMat G j *ᵥ sparseVec η) := by
          conv_rhs => rw [← restrictV5_embedV5 (sparseVec η), ← hG, embedV4_restrictV4 (tauUp_top Q b _ j)]
        have hτi : tauUp Q b (embedV5 (sparseVec η)) i =
            embedV4 (tauMat G i *ᵥ sparseVec η) := by
          conv_rhs => rw [← restrictV5_embedV5 (sparseVec η), ← hG, embedV4_restrictV4 (tauUp_top Q b _ i)]
        have hmem_j : tauUp Q b (embedV5 (sparseVec η)) j ∈ E := by
          rw [hτj, funext hmatch]; exact hcomb_mem
        rw [← hτi]
        exact hLift i hi j hj (embedV5 (sparseVec η)) hmem_j
    | comb terms =>
      refine ih _ (fun v hv ↦ ?_) hvalid
      rw [List.mem_append, List.mem_singleton] at hv
      rcases hv with hv | rfl
      · exact hacc v hv
      · generalize terms = l
        induction l with
        | nil => rw [show (fun _ : Fin 15 ↦ (([] : List (Nat × K)).map _).sum) = 0 from rfl,
            embedV4_zero]; exact E.zero_mem
        | cons p ps ihp =>
          have hget : embedV4 (acc.getD p.1 0) ∈ E := by
            by_cases hlt : p.1 < acc.length
            · rw [List.getD_eq_getElem _ _ hlt]; exact hacc _ (List.getElem_mem hlt)
            · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt), embedV4_zero]; exact E.zero_mem
          have heq : (fun r ↦ ((p :: ps).map fun q ↦ q.2 * (acc.getD q.1 0) r).sum) =
              p.2 • acc.getD p.1 0 + fun r ↦ (ps.map fun q ↦ q.2 * (acc.getD q.1 0) r).sum := by
            funext r; simp
          rw [heq, embedV4_add, embedV4_smul]
          exact E.add_mem (E.smul_mem p.2 hget) ihp

/-- **Soundness of `LiftProg` for `kerImgClosure S Q b`:** every produced vector embeds into
`kerImgClosure S Q b`. -/
theorem runLiftProg_mem_kerImgClosure {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {S : Finset (Fin 5)} {G : Fin 5 → Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat G i *ᵥ restrictV5 η)
    (prog : List (LiftStep K)) (hvalid : LiftProgValid S S G [] prog) :
    ∀ v ∈ runLiftProg G prog, embedV4 v ∈ kerImgClosure S Q b := by
  refine runLiftProgFrom_mem_of_liftClosed hG (kerImgClosure S Q b) ?_ prog [] (by simp) hvalid
  intro i hi j hj η hη
  obtain ⟨n, hn⟩ := mem_kerImgClosure_iff.mp hη
  refine mem_kerImgClosure_iff.mpr ⟨n + 1, ?_⟩
  rw [kerImgStep]
  exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
    (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj ⟨η, hn, rfl⟩))))

/-- **Soundness of `LiftProg` for `coupledKerImgClosure S_surj S_all Q b`.** -/
theorem runLiftProg_mem_coupledKerImgClosure {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {S_surj S_all : Finset (Fin 5)} {G : Fin 5 → Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat G i *ᵥ restrictV5 η)
    (prog : List (LiftStep K)) (hvalid : LiftProgValid S_surj S_all G [] prog) :
    ∀ v ∈ runLiftProg G prog, embedV4 v ∈ coupledKerImgClosure S_surj S_all Q b := by
  refine runLiftProgFrom_mem_of_liftClosed hG (coupledKerImgClosure S_surj S_all Q b) ?_ prog []
    (by simp) hvalid
  intro i hi j hj η hη
  obtain ⟨n, hn⟩ := mem_coupledKerImgClosure_iff.mp hη
  refine mem_coupledKerImgClosure_iff.mpr ⟨n + 1, ?_⟩
  rw [coupledKerImgStep]
  exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
    (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj ⟨η, hn, rfl⟩))))

/-- Generic coordinate-subspace membership from a `LiftProg`: if `finalComb r` extracts
`scale r • Pi.single r 1` (`scale r ≠ 0`) for every `r ∉ U_same`, then every `w` with `w top4V = 0`
and `∀ r ∈ U_same, w (v4Low r) = 0` lies in `E`. -/
theorem mem_subspace_of_liftProg {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {S_surj S_all : Finset (Fin 5)} {G : Fin 5 → Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat G i *ᵥ restrictV5 η)
    (E : Submodule K (Vertex 4 → K))
    (hLift : ∀ i ∈ S_surj, ∀ j ∈ S_all, ∀ η : Vertex 5 → K,
      tauUp Q b η j ∈ E → tauUp Q b η i ∈ E)
    (prog : List (LiftStep K)) (hvalid : LiftProgValid S_surj S_all G [] prog)
    (U_same : Finset (Fin 15))
    (finalComb : Fin 15 → List (Nat × K)) (scale : Fin 15 → K)
    (hscale : ∀ r ∉ U_same, scale r ≠ 0)
    (hfinal : ∀ r ∉ U_same, ∀ r' : Fin 15,
      ((finalComb r).map fun p ↦ p.2 * ((runLiftProg G prog).getD p.1 0) r').sum =
        if r' = r then scale r else 0) :
    ∀ w : Vertex 4 → K, w top4V = 0 → (∀ u ∈ U_same.image v4Low, w u = 0) → w ∈ E := by
  have hmem := runLiftProgFrom_mem_of_liftClosed hG E hLift prog [] (by simp) hvalid
  have hsingle (r : Fin 15) (hr : r ∉ U_same) : (Pi.single (v4Low r) (1 : K) : Vertex 4 → K) ∈ E := by
    have hcomb_mem : embedV4 (fun r' ↦ ((finalComb r).map fun p ↦
        p.2 * ((runLiftProg G prog).getD p.1 0) r').sum) ∈ E := by
      generalize finalComb r = l
      induction l with
      | nil => rw [show (fun _ : Fin 15 ↦ (([] : List (Nat × K)).map _).sum) = 0 from rfl,
          embedV4_zero]; exact E.zero_mem
      | cons p ps ihp =>
        have hget : embedV4 ((runLiftProg G prog).getD p.1 0) ∈ E := by
          by_cases hlt : p.1 < (runLiftProg G prog).length
          · rw [List.getD_eq_getElem _ _ hlt]; exact hmem _ (List.getElem_mem hlt)
          · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hlt), embedV4_zero]; exact E.zero_mem
        have heq : (fun r' ↦ ((p :: ps).map fun q ↦ q.2 * ((runLiftProg G prog).getD q.1 0) r').sum) =
            p.2 • (runLiftProg G prog).getD p.1 0 +
              fun r' ↦ (ps.map fun q ↦ q.2 * ((runLiftProg G prog).getD q.1 0) r').sum := by
          funext r'; simp
        rw [heq, embedV4_add, embedV4_smul]
        exact E.add_mem (E.smul_mem p.2 hget) ihp
    have hsc : (scale r)⁻¹ • embedV4 (fun r' ↦ ((finalComb r).map fun p ↦
        p.2 * ((runLiftProg G prog).getD p.1 0) r').sum) = Pi.single (v4Low r) 1 := by
      rw [← embedV4_smul, ← embedV4_single]
      congr 1; funext r'; rw [Pi.smul_apply, smul_eq_mul, hfinal r hr r']
      by_cases h : r' = r
      · subst h; simp [inv_mul_cancel₀ (hscale r' hr)]
      · simp [h]
    rw [← hsc]; exact E.smul_mem _ hcomb_mem
  intro w hw_top hw_Us
  have hw_eq : w = ∑ r ∈ Finset.univ.filter (· ∉ U_same), w (v4Low r) • Pi.single (v4Low r) 1 := by
    funext v
    by_cases hvt : v = top4V
    · subst hvt; rw [hw_top, Finset.sum_apply]
      exact (Finset.sum_eq_zero fun r _ ↦ by simp [Pi.single_eq_of_ne (v4Low_ne_top r).symm]).symm
    · obtain ⟨s, rfl⟩ := v4Low_of_ne_top v hvt
      rw [Finset.sum_apply]
      by_cases hs : s ∈ U_same
      · rw [hw_Us (v4Low s) (Finset.mem_image_of_mem v4Low hs)]
        refine (Finset.sum_eq_zero fun r hr ↦ ?_).symm
        have hrs : r ≠ s := fun heq ↦ (Finset.mem_filter.mp hr).2 (heq ▸ hs)
        simp [Pi.single_eq_of_ne (fun h ↦ hrs (v4Low_injective h.symm))]
      · rw [Finset.sum_eq_single s]
        · simp
        · intro r _ hrs; simp [Pi.single_eq_of_ne (fun h ↦ hrs (v4Low_injective h.symm))]
        · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩) h
  rw [hw_eq]
  refine Submodule.sum_mem _ fun r hr ↦ E.smul_mem _ (hsingle r (Finset.mem_filter.mp hr).2)

/-! ### Section 5: Direct One-Call Kill Theorems into `S2ZClosureBlockedPerturbed` & `coupledKerImgClosure` -/

/-- **15D Kill on `layB` from `S2ZClosureBlockedPerturbed Q`:**
given `SurjCert4` on every `i ∈ S` and a valid `LiftProg` spanning `K¹⁵`, derives `False`! -/
theorem false_of_s2ZClosureBlockedPerturbed_layB_full {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {G : Fin 5 → Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) = tauMat G i *ᵥ restrictV5 η)
    (S : Finset (Fin 5))
    (cols : Fin 5 → Fin 4 → Fin 15)
    (hsurj : ∀ i ∈ S, (surjBlock4 G i (cols i)).det ≠ 0)
    (prog : List (LiftStep K)) (hvalid : LiftProgValid S S G [] prog)
    (finalComb : Fin 15 → List (Nat × K)) (scale : Fin 15 → K) (hscale : ∀ r, scale r ≠ 0)
    (hfinal : ∀ r r' : Fin 15,
      ((finalComb r).map fun p ↦ p.2 * ((runLiftProg G prog).getD p.1 0) r').sum =
        if r' = r then scale r else 0) :
    False := by
  have hSURJ : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v :=
    fun i hi ↦ surj_of_surjBlock4_det_ne_zero hG (cols i) (hsurj i hi)
  refine (hP.1.1 x₀ x₁ x₂ x₃ hα hN S hSURJ).1 fun w hw_top ↦ ?_
  refine mem_subspace_of_liftProg hG (kerImgClosure S Q (layB x₀ x₁ x₂ x₃)) ?_ prog hvalid ∅
    finalComb scale (fun r _ ↦ hscale r) (fun r _ r' ↦ hfinal r r') w hw_top (by simp)
  intro i hi j hj η hη
  obtain ⟨n, hn⟩ := mem_kerImgClosure_iff.mp hη
  exact mem_kerImgClosure_iff.mpr ⟨n + 1, by
    rw [kerImgStep]
    exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
      (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj ⟨η, hn, rfl⟩))))⟩

/-- **`sameLift` (including `CODIM1_SINGLE`) Kill on `layB` from `S2ZClosureBlockedPerturbed Q`:**
given `SurjCert4` on `i ∈ S`, a same-lift subset `U_same ⊆ Fin 15` missing `r₀`, and a valid
`LiftProg` spanning `{r ∉ U_same}`, derives `False`! -/
theorem false_of_s2ZClosureBlockedPerturbed_layB_sameLift {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {G : Fin 5 → Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) = tauMat G i *ᵥ restrictV5 η)
    (S : Finset (Fin 5))
    (cols : Fin 5 → Fin 4 → Fin 15)
    (hsurj : ∀ i ∈ S, (surjBlock4 G i (cols i)).det ≠ 0)
    (U_same : Finset (Fin 15)) (r₀ : Fin 15) (hr₀ : r₀ ∉ U_same)
    (hUs_same : ∀ r ∈ U_same, ∀ i ∈ S, ∀ j ∈ S,
      (Fin.insertNth i true (v4Low r) : Vertex 5) = Fin.insertNth j true (v4Low r))
    (prog : List (LiftStep K)) (hvalid : LiftProgValid S S G [] prog)
    (finalComb : Fin 15 → List (Nat × K)) (scale : Fin 15 → K)
    (hscale : ∀ r ∉ U_same, scale r ≠ 0)
    (hfinal : ∀ r ∉ U_same, ∀ r' : Fin 15,
      ((finalComb r).map fun p ↦ p.2 * ((runLiftProg G prog).getD p.1 0) r').sum =
        if r' = r then scale r else 0) :
    False := by
  have hSURJ : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v :=
    fun i hi ↦ surj_of_surjBlock4_det_ne_zero hG (cols i) (hsurj i hi)
  refine hP.2.1 x₀ x₁ x₂ x₃ hα hN S hSURJ ⟨U_same.image v4Low, v4Low r₀, ?_, v4Low_ne_top r₀,
    fun hm ↦ hr₀ (by
      rcases Finset.mem_image.mp hm with ⟨r, hr, heq⟩
      exact v4Low_injective heq ▸ hr), ?_, ?_⟩
  · intro u hu; rcases Finset.mem_image.mp hu with ⟨r, _, rfl⟩; exact v4Low_ne_top r
  · intro u hu i hi j hj
    rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩
    exact hUs_same r hr i hi j hj
  · refine mem_subspace_of_liftProg hG (kerImgClosure S Q (layB x₀ x₁ x₂ x₃)) ?_ prog hvalid
      U_same finalComb scale hscale hfinal
    intro i hi j hj η hη
    obtain ⟨n, hn⟩ := mem_kerImgClosure_iff.mp hη
    exact mem_kerImgClosure_iff.mpr ⟨n + 1, by
      rw [kerImgStep]
      exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
        (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj ⟨η, hn, rfl⟩))))⟩

/-- **`S2Z` (`(SURJ)` on all 5 + `(SUM)`) Kill on `layB` directly from `S2ZClosureBlockedPerturbed Q`:**
uses `kerImgClosure_full_of_surj_and_sum` so ZERO `hC`/`hΔ`/`hA1`/`hB1` re-passing is needed! -/
theorem false_of_s2ZClosureBlockedPerturbed_layB_s2z {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    {G : Fin 5 → Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB x₀ x₁ x₂ x₃) η i) = tauMat G i *ᵥ restrictV5 η)
    (cols : Fin 5 → Fin 4 → Fin 15)
    (hsurj : ∀ i : Fin 5, (surjBlock4 G i (cols i)).det ≠ 0)
    (prog : List (SumStep K)) (hvalid : SumProgValid G prog)
    (finalComb : Fin 26 → List (Nat × K)) (scale : Fin 26 → K) (hscale : ∀ c, scale c ≠ 0)
    (hfinal : ∀ c c' : Fin 26,
      ((finalComb c).map fun p ↦ p.2 * ((runSumProg prog).getD p.1 0) c').sum =
        if c' = c then scale c else 0) :
    False := by
  have hSURJ : ∀ i : Fin 5, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v :=
    fun i ↦ surj_of_surjBlock4_det_ne_zero hG (cols i) (hsurj i)
  have hSUM := sum_of_sumProg hG prog hvalid finalComb scale hscale hfinal
  exact (hP.1.1 x₀ x₁ x₂ x₃ hα hN Finset.univ (fun i _ ↦ hSURJ i)).1
    (kerImgClosure_full_of_surj_and_sum hSURJ hSUM)

/-- **15D Kill on `layBPerturb` from `S2ZClosureBlockedPerturbed Q`:**
uses the exact same `SurjCert4` + `LiftProg` engine on the face-dependent perturbed gradient
`G = lowGrad Q (layBPerturb x₀ x₁ x₂ x₃ w₀ s)`! -/
theorem false_of_s2ZClosureBlockedPerturbed_perturb_full {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K} (w₀ : InitialVertex 4) (s : K)
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hG0 : ∀ m : Fin 5, w₀.1 m = false →
      eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0)
        (pderiv (lowFaceVert m w₀.1) (topAt (x4Val Q ![x₀, x₁, x₂, x₃]) Q)) = 0)
    (hreg : ∀ m : Fin 5,
      eval (lower4 (layBPerturb x₀ x₁ x₂ x₃ w₀ s) m) (pderiv top4V Q) ≠ 0)
    {G : Fin 5 → Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layBPerturb x₀ x₁ x₂ x₃ w₀ s) η i) =
      tauMat G i *ᵥ restrictV5 η)
    (S : Finset (Fin 5)) (hS_false : ∀ i ∈ S, w₀.1 i = false)
    (cols : Fin 5 → Fin 4 → Fin 15)
    (hsurj : ∀ i ∈ S, (surjBlock4 G i (cols i)).det ≠ 0)
    (prog : List (LiftStep K)) (hvalid : LiftProgValid S S G [] prog)
    (finalComb : Fin 15 → List (Nat × K)) (scale : Fin 15 → K) (hscale : ∀ r, scale r ≠ 0)
    (hfinal : ∀ r r' : Fin 15,
      ((finalComb r).map fun p ↦ p.2 * ((runLiftProg G prog).getD p.1 0) r').sum =
        if r' = r then scale r else 0) :
    False := by
  have hSURJ : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layBPerturb x₀ x₁ x₂ x₃ w₀ s) η i v = w v :=
    fun i hi ↦ surj_of_surjBlock4_det_ne_zero hG (cols i) (hsurj i hi)
  refine (hP.2.2 x₀ x₁ x₂ x₃ w₀ s hα hG0 hreg S hS_false hSURJ).1 fun w hw_top ↦ ?_
  refine mem_subspace_of_liftProg hG (kerImgClosure S Q (layBPerturb x₀ x₁ x₂ x₃ w₀ s)) ?_ prog
    hvalid ∅ finalComb scale (fun r _ ↦ hscale r) (fun r _ r' ↦ hfinal r r') w hw_top (by simp)
  intro i hi j hj η hη
  obtain ⟨n, hn⟩ := mem_kerImgClosure_iff.mp hη
  exact mem_kerImgClosure_iff.mpr ⟨n + 1, by
    rw [kerImgStep]
    exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
      (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj ⟨η, hn, rfl⟩))))⟩

/-- **`sameLift` Kill on `layBPerturb` from `S2ZClosureBlockedPerturbed Q`:**
uses the exact same `SurjCert4` + `LiftProg` engine on the face-dependent perturbed gradient
`G = lowGrad Q (layBPerturb x₀ x₁ x₂ x₃ w₀ s)`! -/
theorem false_of_s2ZClosureBlockedPerturbed_perturb_sameLift {Q : MvPolynomial (Vertex 4) K}
    (hP : S2ZClosureBlockedPerturbed Q)
    {x₀ x₁ x₂ x₃ : K} (w₀ : InitialVertex 4) (s : K)
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hG0 : ∀ m : Fin 5, w₀.1 m = false →
      eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0)
        (pderiv (lowFaceVert m w₀.1) (topAt (x4Val Q ![x₀, x₁, x₂, x₃]) Q)) = 0)
    (hreg : ∀ m : Fin 5,
      eval (lower4 (layBPerturb x₀ x₁ x₂ x₃ w₀ s) m) (pderiv top4V Q) ≠ 0)
    {G : Fin 5 → Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layBPerturb x₀ x₁ x₂ x₃ w₀ s) η i) =
      tauMat G i *ᵥ restrictV5 η)
    (S : Finset (Fin 5)) (hS_false : ∀ i ∈ S, w₀.1 i = false)
    (cols : Fin 5 → Fin 4 → Fin 15)
    (hsurj : ∀ i ∈ S, (surjBlock4 G i (cols i)).det ≠ 0)
    (U_same : Finset (Fin 15)) (r₀ : Fin 15) (hr₀ : r₀ ∉ U_same)
    (hUs_same : ∀ r ∈ U_same, ∀ i ∈ S, ∀ j ∈ S,
      (Fin.insertNth i true (v4Low r) : Vertex 5) = Fin.insertNth j true (v4Low r))
    (prog : List (LiftStep K)) (hvalid : LiftProgValid S S G [] prog)
    (finalComb : Fin 15 → List (Nat × K)) (scale : Fin 15 → K)
    (hscale : ∀ r ∉ U_same, scale r ≠ 0)
    (hfinal : ∀ r ∉ U_same, ∀ r' : Fin 15,
      ((finalComb r).map fun p ↦ p.2 * ((runLiftProg G prog).getD p.1 0) r').sum =
        if r' = r then scale r else 0) :
    False := by
  have hSURJ : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layBPerturb x₀ x₁ x₂ x₃ w₀ s) η i v = w v :=
    fun i hi ↦ surj_of_surjBlock4_det_ne_zero hG (cols i) (hsurj i hi)
  refine (hP.2.2 x₀ x₁ x₂ x₃ w₀ s hα hG0 hreg S hS_false hSURJ).2.2
    ⟨U_same.image v4Low, v4Low r₀, ?_, v4Low_ne_top r₀,
    fun hm ↦ hr₀ (by
      rcases Finset.mem_image.mp hm with ⟨r, hr, heq⟩
      exact v4Low_injective heq ▸ hr), ?_, ?_⟩
  · intro u hu; rcases Finset.mem_image.mp hu with ⟨r, _, rfl⟩; exact v4Low_ne_top r
  · intro u hu i hi j hj
    rcases Finset.mem_image.mp hu with ⟨r, hr, rfl⟩
    exact hUs_same r hr i hi j hj
  · refine mem_subspace_of_liftProg hG (kerImgClosure S Q (layBPerturb x₀ x₁ x₂ x₃ w₀ s)) ?_ prog
      hvalid U_same finalComb scale hscale hfinal
    intro i hi j hj η hη
    obtain ⟨n, hn⟩ := mem_kerImgClosure_iff.mp hη
    exact mem_kerImgClosure_iff.mpr ⟨n + 1, by
      rw [kerImgStep]
      exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
        (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj ⟨η, hn, rfl⟩))))⟩

/-- **Coupled Asymmetric `coupledKerImgClosure` 15D Kill:** plugs `LiftProg` directly into
`World2S2ZSparseBase.false_of_coupledKerImgClosure_full`! -/
theorem false_of_coupledKerImgCert_full [Infinite K] [CharZero K]
    {S_surj S_all : Finset (Fin 5)} {Q : MvPolynomial (Vertex 4) K} (hC : AllDegCandidate Q)
    (b : InitialData 4 K) (hreg : ∀ m, eval (lower4 b m) (pderiv top4V Q) ≠ 0)
    (U : Vertex 4 → K) (hU : ∀ i ∈ S_surj ∪ S_all, upLimB b (lowVal Q b) i = U)
    (hA : eval U (pderiv top4V Q) = 0) (hB : eval U (killVarBT top4V Q) = 0)
    {G : Fin 5 → Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat G i *ᵥ restrictV5 η)
    (cols : Fin 5 → Fin 4 → Fin 15)
    (hsurj : ∀ i ∈ S_surj, (surjBlock4 G i (cols i)).det ≠ 0)
    (hL_nz : ∀ a, homogPartBT a (shiftPolyBT U (pderiv top4V Q)) ≠ 0 →
      (∀ m < a, homogPartBT m (shiftPolyBT U (pderiv top4V Q)) = 0) →
      ∀ j ∈ S_all, ∃ η : Vertex 5 → K,
        eval (tauUp Q b η j) (homogPartBT a (shiftPolyBT U (pderiv top4V Q))) ≠ 0)
    (prog : List (LiftStep K)) (hvalid : LiftProgValid S_surj S_all G [] prog)
    (finalComb : Fin 15 → List (Nat × K)) (scale : Fin 15 → K) (hscale : ∀ r, scale r ≠ 0)
    (hfinal : ∀ r r' : Fin 15,
      ((finalComb r).map fun p ↦ p.2 * ((runLiftProg G prog).getD p.1 0) r').sum =
        if r' = r then scale r else 0) :
    False := by
  have hSURJ : ∀ i ∈ S_surj, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q b η i v = w v :=
    fun i hi ↦ surj_of_surjBlock4_det_ne_zero hG (cols i) (hsurj i hi)
  refine false_of_coupledKerImgClosure_full hC b hreg U hU hA hB hSURJ hL_nz fun w hw_top ↦ ?_
  refine mem_subspace_of_liftProg hG (coupledKerImgClosure S_surj S_all Q b) ?_ prog hvalid ∅
    finalComb scale (fun r _ ↦ hscale r) (fun r _ r' ↦ hfinal r r') w hw_top (by simp)
  intro i hi j hj η hη
  obtain ⟨n, hn⟩ := mem_coupledKerImgClosure_iff.mp hη
  exact mem_coupledKerImgClosure_iff.mpr ⟨n + 1, by
    rw [coupledKerImgStep]
    exact Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
      (Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hj ⟨η, hn, rfl⟩))))⟩

/-! ### Section 6: Built-In Smoke Test (`SurjCert4` + `LiftProg` End-to-End Check) -/

private theorem tauW3Src_allW3_ce : ∀ (i : Fin 5) (q k : Fin 4),
    tauW3Src (i.succAbove q) (tauW3Col i (![11, 12, 13, 14] k)) =
      if q = k then some (if h : q.1 < i.1 then ⟨i.1 - 1 + 11, by omega⟩ else ⟨i.1 + 11, by omega⟩)
      else none := by decide

/-- Smoke test: for any `g : Fin 4 → K` with all 4 entries nonzero (`|W₃| = 4`), `surjBlock4`
immediately certifies surjectivity on all 5 faces using the 4 weight-3 `i`-false columns
`![11, 12, 13, 14]`, with diagonal determinants `g 0^4`, `g 0 * g 1^3`, `g 1^2 * g 2^2`,
`g 2^3 * g 3`, `g 3^4`! -/
theorem surj_all_of_allW3_cert {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {c : Fin 4 → K} {a : Fin 6 → K} {g : Fin 4 → K} (hg : ∀ q : Fin 4, g q ≠ 0)
    (hW123 : ∀ (η : Vertex 5 → K) (i : Fin 5) (q : Fin 4),
      tauUp Q b η i (lagW3 q) =
        ∑ p : Fin 4, c p * η (Fin.insertNth (i.succAbove q) false (singV p)) +
        ∑ r : Fin 6, a r * η (Fin.insertNth (i.succAbove q) false (w2V r)) +
        ∑ p : Fin 4, g p * η (Fin.insertNth (i.succAbove q) false (lagW3 p)))
    (i : Fin 5) :
    ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K, ∀ v, v ≠ top4V → tauUp Q b η i v = w v := by
  refine surj_of_surjBlock4_det_ne_zero (tauUp_eq_tauMat_of_hW123 hW123) ![11, 12, 13, 14] ?_
  have hentry (q k : Fin 4) :
      surjBlock4 (fun _ ↦ cagVec c a g) i ![11, 12, 13, 14] q k =
        if q = k then cagVec c a g (if h : q.1 < i.1 then ⟨i.1 - 1 + 11, by omega⟩ else ⟨i.1 + 11, by omega⟩)
        else 0 := by
    simp only [surjBlock4, Matrix.of_apply, tauW3Src_allW3_ce]
    split_ifs <;> rfl
  rw [det_fin_four_ce]
  simp only [hentry]
  have h0 := hg 0; have h1 := hg 1; have h2 := hg 2; have h3 := hg 3
  fin_cases i
  · simp [cagVec]; exact h0
  · simp [cagVec]; exact ⟨h0, h1⟩
  · simp [cagVec]; exact ⟨h1, h2⟩
  · simp [cagVec]; exact ⟨h2, h3⟩
  · simp [cagVec]; exact h3

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
