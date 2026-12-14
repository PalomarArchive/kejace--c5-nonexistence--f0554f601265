/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing1PolarKill
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03RegCascade
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# `O1SingCell1` (`Dom = ∅`): `s₀`-Aliveness, All 19 Rank-6 Minors, Dominance & Iterative Closures (`World2S2ZSing1Dom0Minors`)

Establishes the complete linear-algebraic and polynomial-dominance infrastructure on the
7-coordinate free `Fam0` slice (`(s₀, w₀₁, w₀₂, w₀₃, l₁, l₂, l₃) : Fin 7 → K`) and the
11-coordinate source `D0` slice (`(y₀, y₀₁, y₀₂, y₀₃, y₀₄, y₀₁₂, y₀₁₃, y₀₁₄, y₀₂₃, y₀₂₄, y₀₃₄) : Fin 11 → K`):

1. **Exact `Fam0`/`D0` Incidence & Jacobian Maps:**
   - `fam0Free : Fin 7 → NonTop4`, `d0Src : Fin 11 → InitialVertex 4`, `lowVarIdx`, `upDirectIdx`,
     `upSolveFace`, and `by decide` bridge lemmas to `lowerInitSub`, `upperInitMap`, `upSlot`, `s1Collapse4`.
   - Symbolic 7×11 face Jacobian `genericJac d c` (retaining all optional derivative symbols) and
     stratum Jacobians `stratumJac p q c` (`coreJac`, `w02Jac`, `w01Jac`, `cancelJac`).
2. **Upstream `s₀`-Aliveness on `Fam0` (`s0_alive_on_fam0`, `s0_alive_on_fam0_singData`):**
   - Proves `rename s1Collapse4 (wronskianSub Q (w1Sub 0)) ≠ 0` unconditionally via `bL0Collapse`
     4-pivot dominance on `U₀` + global bottom aliveness (`IndetElim.wronskianSub_ne_zero`) +
     `U₁` 3-pivot graph Wronskian kill contradicting Fact E.
3. **All 6 Generic 7×7 Onto Minors & All 19 Rank-6 Row-Deletion Minors (`02_ranks.log`, `08_remaining_checks.log`):**
   - Generic 7×7 onto determinants (all optional derivatives retained): Face 1, Faces 2 & 3 (`l₂` alive),
     Face 4 (`l₃` alive), Face 3 (`l₃, w₀₁` alive), Face 2 (`l₃, w₀₃` alive).
   - All **19** rank-6 row-deletion minors + exact conormals: `DF-3` (4), `DF-2` (4), `DF-4 (3a)` (4),
     `DF-4 (3b)` (4), and `DF-4 (3c)` (exhaustive 3×4 rank-defect chart `df4c_rank_defect_chart` + 3 minors).
   - Projected surjectivity minors (`core`/`w02` faces 3 & 4) + `w01`/`cancel` dead-face conormals,
     `N12` adjacent-swap exactness, and transverse-normals determinant `-p·g`.
4. **Dominance, Degree-Exhaustion (`Lemma 2`) & Exact Iterative Closures `W(1, c)`:**
   - `poly_eq_zero_of_eval_rat_zero_of_jac_det_ne_zero`: `[CharZero K]` dominance from a nonzero Jacobian minor.
   - `notMem_vars_of_dead_slot_coprime`, `notMem_vars_of_multiaffine_mul_mem_vars`, `mem_vars_of_vanish_of_del_dom`.
   - Exact iterative closures for arbitrary `(p, q)` (`p = 0` covering `core` & `w02`; `p ≠ 0` covering `w01` & `cancel`).
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube Matrix
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelInf
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.RegCascade

/-! ## Section 1. Exact `Fam0` (`Fin 7`) and `D0` (`Fin 11`) Incidence & Jacobian Maps -/

section Fam0D0Setup

/-- The 7 free `Fam0` coordinates `(s₀, w₀₁, w₀₂, w₀₃, l₁, l₂, l₃)` in `NonTop4`. -/
def fam0Free : Fin 7 → NonTop4 :=
  ![w1Sub 0,
    w2Sub 0 1 (by decide),
    w2Sub 0 2 (by decide),
    w2Sub 0 3 (by decide),
    w3Sub 1,
    w3Sub 2,
    w3Sub 3]

/-- The 11 free `D0` source initial-data coordinates
`(y₀, y₀₁, y₀₂, y₀₃, y₀₄, y₀₁₂, y₀₁₃, y₀₁₄, y₀₂₃, y₀₂₄, y₀₃₄)` in `InitialVertex 4`
(all vertices with bit `0` equal to `true`). -/
def d0Src : Fin 11 → InitialVertex 4 :=
  ![w1Init 0,
    w2Init 0 1 (by decide),
    w2Init 0 2 (by decide),
    w2Init 0 3 (by decide),
    w2Init 0 4 (by decide),
    edgeY5 3 4 (by decide),
    edgeY5 2 4 (by decide),
    edgeY5 2 3 (by decide),
    edgeY5 1 4 (by decide),
    edgeY5 1 3 (by decide),
    edgeY5 1 2 (by decide)]

/-- Source `D0` variable index appearing in lower face `c.succ` (`L₁..L₄`) at `fam0Free i`. -/
def lowVarIdx : Fin 4 → Fin 7 → Fin 11
  | 0 => ![0, 2, 3, 4, 10, 9, 8]
  | 1 => ![0, 1, 3, 4, 10, 7, 6]
  | 2 => ![0, 1, 2, 4, 9, 7, 5]
  | 3 => ![0, 1, 2, 3, 8, 6, 5]

/-- Source `D0` variable index appearing directly in upper face `c.succ` (`U₁..U₄`)
at weight-≤ 2 free coordinate `fam0Free (i.castAdd 3)` (`s₀, w₀₁, w₀₂, w₀₃`). -/
def upDirectIdx : Fin 4 → Fin 4 → Fin 11
  | 0 => ![1, 5, 6, 7]
  | 1 => ![2, 5, 8, 9]
  | 2 => ![3, 6, 8, 10]
  | 3 => ![4, 7, 9, 10]

/-- Lower face index `m : Fin 4` (standing for `z_{m+1}`) placed into lag slot
`fam0Free (Fin.natAdd 4 k)` (`l₁, l₂, l₃`) of upper face `c.succ` (`U₁..U₄`). -/
def upSolveFace : Fin 4 → Fin 3 → Fin 4
  | 0 => ![1, 2, 3]
  | 1 => ![0, 2, 3]
  | 2 => ![0, 1, 3]
  | 3 => ![0, 1, 2]

theorem fam0Free_injective : Injective fam0Free := by decide

theorem d0Src_injective : Injective d0Src := by decide

theorem lowVarIdx_injective : ∀ c : Fin 4, Injective (lowVarIdx c) := by decide

theorem s1Collapse4_fam0Free : ∀ i : Fin 7, s1Collapse4 (fam0Free i) = fam0Free i := by decide

theorem lowerInitSub_fam0Free_eq : ∀ (c : Fin 4) (i : Fin 7),
    lowerInitSub c.succ (fam0Free i) = d0Src (lowVarIdx c i) := by decide

theorem upperInitMap_fam0Free_direct_eq : ∀ (c : Fin 4) (i : Fin 4),
    upperInitMap c.succ (fam0Free (Fin.castAdd 3 i)) = d0Src (upDirectIdx c i) := by decide

theorem upSlot_upSolveFace_eq : ∀ (c : Fin 4) (k : Fin 3),
    upSlot c.succ (upSolveFace c k).succ = fam0Free (Fin.natAdd 4 k) := by decide

theorem d0Src_bit0 : ∀ j : Fin 11, (d0Src j).1 0 = true := by decide

/-- Exact inverse slot lookup for `lowVarIdx m`: returns `some a` iff `lowVarIdx m a = j`. -/
def lowVarSlot : Fin 4 → Fin 11 → Option (Fin 7)
  | 0 => ![some 0, none, some 1, some 2, some 3, none, none, none, some 6, some 5, some 4]
  | 1 => ![some 0, some 1, none, some 2, some 3, none, some 6, some 5, none, none, some 4]
  | 2 => ![some 0, some 1, some 2, none, some 3, some 6, none, some 5, none, some 4, none]
  | 3 => ![some 0, some 1, some 2, some 3, none, some 6, some 5, none, some 4, none, none]

theorem lowVarSlot_eq_some_iff (m : Fin 4) (j : Fin 11) (a : Fin 7) :
    lowVarSlot m j = some a ↔ lowVarIdx m a = j := by
  revert m j a; decide

theorem lowVarSlot_eq_none_iff (m : Fin 4) (j : Fin 11) :
    lowVarSlot m j = none ↔ ∀ a : Fin 7, lowVarIdx m a ≠ j := by
  revert m j; decide

/-- Generic symbolic 7×11 Jacobian matrix of upper face `c.succ` (`U₁..U₄`) on `D0 → Fam0`,
given lower-face derivative rows `d : Fin 4 → Fin 7 → K` (for `L₁..L₄` across `(s₀,w₀₁,w₀₂,w₀₃,l₁,l₂,l₃)`). -/
def genericJac {K : Type*} [CommRing K] (d : Fin 4 → Fin 7 → K) (c : Fin 4) :
    Matrix (Fin 7) (Fin 11) K :=
  fun i j ↦
    match i with
    | 0 => if j = upDirectIdx c 0 then 1 else 0
    | 1 => if j = upDirectIdx c 1 then 1 else 0
    | 2 => if j = upDirectIdx c 2 then 1 else 0
    | 3 => if j = upDirectIdx c 3 then 1 else 0
    | 4 => match lowVarSlot (upSolveFace c 0) j with | some a => d (upSolveFace c 0) a | none => 0
    | 5 => match lowVarSlot (upSolveFace c 1) j with | some a => d (upSolveFace c 1) a | none => 0
    | 6 => match lowVarSlot (upSolveFace c 2) j with | some a => d (upSolveFace c 2) a | none => 0

theorem genericJac_lag_eq_sum {K : Type*} [CommRing K] (d : Fin 4 → Fin 7 → K)
    (c : Fin 4) (k : Fin 3) (j : Fin 11) :
    genericJac d c (Fin.natAdd 4 k) j =
      ∑ a : Fin 7, if lowVarIdx (upSolveFace c k) a = j then d (upSolveFace c k) a else 0 := by
  have hmatch (m : Fin 4) :
      (match lowVarSlot m j with | some a => d m a | none => 0) =
        ∑ a : Fin 7, if lowVarIdx m a = j then d m a else 0 := by
    cases h : lowVarSlot m j with
    | none =>
      have hall := (lowVarSlot_eq_none_iff m j).mp h
      symm; exact Finset.sum_eq_zero fun a _ ↦ ite_eq_right (hall a)
    | some a =>
      have ha := (lowVarSlot_eq_some_iff m j a).mp h
      symm
      rw [Finset.sum_eq_single a]
      · exact ite_eq_left ha
      · intro b _ hba
        exact ite_eq_right fun hb ↦ hba (lowVarIdx_injective m (hb.trans ha.symm))
      · intro ha'; exact absurd (Finset.mem_univ a) ha'
  fin_cases k <;> exact hmatch _

/-- Layered linear Jacobian `J_{c+1}` for the stratum with lower gradient
`∂z_m = p · ∂w₀₁ + q · ∂w₀₂ + ∂l₁` (`(p, q) = (0, 0)` core, `(0, 1)` w02, `(1, 0)` w01, `(-1, 1)` cancel). -/
def stratumJac {K : Type*} [CommRing K] (p q : K) (c : Fin 4) :
    Matrix (Fin 7) (Fin 11) K :=
  genericJac (fun _ ↦ ![0, p, q, 0, 1, 0, 0]) c

/-- Layered Jacobian on stratum `core` (`p = 0, q = 0`). -/
abbrev coreJac {K : Type*} [CommRing K] (c : Fin 4) : Matrix (Fin 7) (Fin 11) K :=
  stratumJac 0 0 c

/-- Layered Jacobian on stratum `w02` (`p = 0, q = 1`). -/
abbrev w02Jac {K : Type*} [CommRing K] (c : Fin 4) : Matrix (Fin 7) (Fin 11) K :=
  stratumJac 0 1 c

/-- Layered Jacobian on stratum `w01` (`p = 1, q = 0`). -/
abbrev w01Jac {K : Type*} [CommRing K] (c : Fin 4) : Matrix (Fin 7) (Fin 11) K :=
  stratumJac 1 0 c

/-- Layered Jacobian on stratum `cancel` (`p = -1, q = 1`). -/
abbrev cancelJac {K : Type*} [CommRing K] (c : Fin 4) : Matrix (Fin 7) (Fin 11) K :=
  stratumJac (-1) 1 c

end Fam0D0Setup

/-! ## Section 2. Upstream `s₀`-Aliveness on `Fam0` (`s0_alive_on_fam0`) -/

section S0Aliveness

variable {K : Type*} [Field K]

private theorem bL0_lower_succ_fac_dm : ∀ k : Fin 5, k ≠ 0 → ∀ u : NonTop4,
    bL0Collapse (lowerInitSub k u) =
      collEmb bL0Collapse s1Collapse4 k (s1Collapse4 u) := by decide

private theorem collEmb_bL0_inj_dm : ∀ k : Fin 5, k ≠ 0 →
    Injective (collEmb bL0Collapse s1Collapse4 k) := by decide

private theorem bL0_w1Init0_lower_succ_iff : ∀ k : Fin 5, k ≠ 0 → ∀ u : NonTop4,
    bL0Collapse (lowerInitSub k u) = w1Init 0 ↔ u = w1Sub 0 := by decide

private theorem bL0_w1Init0_not_lower0 : ∀ u : NonTop4,
    bL0Collapse (lowerInitSub 0 u) ≠ w1Init 0 := by decide

private theorem bL0_w1Init0_not_upper1_le2 : ∀ u : NonTop4,
    (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4) →
    bL0Collapse ⟨Fin.insertNth (1 : Fin 5) true u.1, hw⟩ ≠ w1Init 0 := by decide

private theorem bL0_w1Init0_upper0_iff : ∀ u : NonTop4,
    (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4) →
    (bL0Collapse ⟨Fin.insertNth (0 : Fin 5) true u.1, hw⟩ = w1Init 0 ↔ u = bSub) := by decide

private theorem bL0_lower0_eq_dm : ∀ u : NonTop4,
    bL0Collapse (lowerInitSub 0 u) = lowerInitSub 0 (topProfCollapse u) := by decide

private theorem bL0_upper0_inj_dm :
    Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4} ↦
      bL0Collapse ⟨Fin.insertNth (0 : Fin 5) true u.1.1, u.2⟩) := by decide

private theorem bL0_edge0_uniq_dm : ∀ (j : Fin 4) (u : NonTop4),
    bL0Collapse (lowerInitSub j.succ u) = edgeY5 0 j.succ (Fin.succ_ne_zero j).symm ↔
      u = w3Sub 0 := by decide

private theorem bL0_edge0_not_other_lower_dm : ∀ (j : Fin 4) (m : Fin 5), m ≠ 0 → m ≠ j.succ →
    ∀ u : NonTop4,
      bL0Collapse (lowerInitSub m u) ≠ edgeY5 0 j.succ (Fin.succ_ne_zero j).symm := by decide

private theorem bL0_edge0_not_upper0_dm : ∀ (j : Fin 4) (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
    bL0Collapse ⟨Fin.insertNth (0 : Fin 5) true u.1, hw⟩ ≠
      edgeY5 0 j.succ (Fin.succ_ne_zero j).symm := by decide

private theorem bL0_upper1_le2_fac_dm : ∀ u : NonTop4,
    (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4) →
    bL0Collapse ⟨Fin.insertNth (1 : Fin 5) true u.1, hw⟩ =
      bL0Collapse (upperInitMap 1 (tripleCollapse u)) := by decide

private theorem bL0_upper1_inj_triple_dm : ∀ u v : NonTop4,
    Cube.weight u.1 ≤ 2 → Cube.weight v.1 ≤ 2 →
    tripleCollapse u = u → tripleCollapse v = v →
    bL0Collapse (upperInitMap 1 u) = bL0Collapse (upperInitMap 1 v) → u = v := by decide

private theorem bL0_e12_uniq_dm : ∀ u : NonTop4,
    bL0Collapse (lowerInitSub 2 u) = edgeY5 1 2 (by decide) ↔ u = w3Sub 1 := by decide

private theorem bL0_e13_uniq_dm : ∀ u : NonTop4,
    bL0Collapse (lowerInitSub 3 u) = edgeY5 1 3 (by decide) ↔ u = w3Sub 1 := by decide

private theorem bL0_e14_uniq_dm : ∀ u : NonTop4,
    bL0Collapse (lowerInitSub 4 u) = edgeY5 1 4 (by decide) ↔ u = w3Sub 1 := by decide

private theorem bL0_e1k_not_up1_dm : ∀ (k : Fin 5) (hk : k ≠ 1), k ≠ 0 →
    ∀ u : NonTop4, (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4) →
    bL0Collapse ⟨Fin.insertNth (1 : Fin 5) true u.1, hw⟩ ≠ edgeY5 1 k hk.symm := by decide

private theorem bL0_e1k_not_lower_dm : ∀ (k : Fin 5) (hk : k ≠ 1), k ≠ 0 →
    ∀ (m : Fin 5), m ≠ 1 → m ≠ k → ∀ u : NonTop4,
    bL0Collapse (lowerInitSub m u) ≠ edgeY5 1 k hk.symm := by decide

private theorem s1Collapse4_tripleCollapse_dm : ∀ u : NonTop4,
    s1Collapse4 (tripleCollapse u) = s1Collapse4 u := by decide

private theorem tripleCollapse_le2_dm : ∀ v : NonTop4,
    v ≠ w3Sub 0 → v ≠ w3Sub 1 → v ≠ w3Sub 2 → v ≠ w3Sub 3 →
    Cube.weight (tripleCollapse v).1 ≤ 2 := by decide

private theorem tripleCollapse_idem_dm : ∀ v : NonTop4,
    tripleCollapse (tripleCollapse v) = tripleCollapse v := by decide

private theorem tripleCollapse_le2_mem_dm (v : NonTop4)
    (h0 : v ≠ w3Sub 0) (h1 : v ≠ w3Sub 1) (h2 : v ≠ w3Sub 2) (h3 : v ≠ w3Sub 3) :
    Cube.weight (tripleCollapse v).1 ≤ 2 ∧ tripleCollapse (tripleCollapse v) = tripleCollapse v :=
  ⟨tripleCollapse_le2_dm v h0 h1 h2 h3, tripleCollapse_idem_dm v⟩

private theorem wt_ins0_lt4_of_ne_w3_dm : ∀ u : NonTop4,
    u ≠ w3Sub 0 → u ≠ w3Sub 1 → u ≠ w3Sub 2 → u ≠ w3Sub 3 →
    Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 := by decide

private theorem wt_ins1_lt4_of_ne_w3_dm : ∀ u : NonTop4,
    u ≠ w3Sub 0 → u ≠ w3Sub 1 → u ≠ w3Sub 2 → u ≠ w3Sub 3 →
    Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 := by decide

private theorem eval_aeval_dm {σ τ : Type*} (f : σ → MvPolynomial τ K)
    (g : τ → K) (P : MvPolynomial σ K) :
    eval g (MvPolynomial.aeval f P) = eval (fun u ↦ eval g (f u)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih => simp only [map_mul, aeval_X, eval_X, ih]

private theorem pderiv_rename_uniq_dm {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    (φ : σ → τ) (v : σ) (huniq : ∀ u, φ u = φ v ↔ u = v) (F : MvPolynomial σ K) :
    pderiv (φ v) (rename φ F) = rename φ (pderiv v F) := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p u ih =>
    simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih]
    by_cases huv : u = v
    · subst huv; simp
    · have hne : φ u ≠ φ v := fun h ↦ huv ((huniq u).mp h)
      simp [Pi.single_eq_of_ne huv, Pi.single_eq_of_ne hne]

private theorem eq_upSlot_of_not_lt_dm : ∀ (c : Fin 5) (u : NonTop4),
    ¬ Cube.weight (Fin.insertNth c true u.1) < 4 →
    u = upSlot c (missCoord (Fin.insertNth c true u.1)) := by decide

private theorem missCoord_ne_of_not_lt_dm : ∀ (c : Fin 5) (u : NonTop4),
    ¬ Cube.weight (Fin.insertNth c true u.1) < 4 →
    missCoord (Fin.insertNth c true u.1) ≠ c := by decide

private theorem upperProf_of_not_lt_dm {Q : MvPolynomial (Vertex 4) K} (a : InitialData 4 K)
    (c : Fin 5) (u : NonTop4) (hw : ¬ Cube.weight (Fin.insertNth c true u.1) < 4) :
    upperProf Q a c u = lowerZ Q id a (missCoord (Fin.insertNth c true u.1)) := by
  unfold upperProf; exact dite_eq_right hw

/-- **Generic `peel_mobius_slot` for arbitrary target polynomial `R`:**
If `R(prof α a) = 0` on `H ≠ 0`, `e` enters ONLY lower face `k` at slot `u_piv` with nonzero
Wronskian, and updating `a e ↦ t` updates `prof α a` ONLY at `u_slot` to `lowerZ k`, then
`R(update (prof α a) u_slot z) = 0` for ALL `z : K` on a nonempty open `G ≠ 0`! -/
private theorem peel_mobius_general [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {φ : InitialVertex 4 → InitialVertex 4} {k : Fin 5}
    {e : InitialVertex 4} {u_piv u_slot : NonTop4}
    (he_uniq : ∀ u : NonTop4, φ (lowerInitSub k u) = e ↔ u = u_piv)
    (hW_ne : rename (φ ∘ lowerInitSub k) (wronskianSub Q u_piv) ≠ 0)
    {H : MvPolynomial (InitialVertex 4) K} (hH_ne : H ≠ 0)
    {R : MvPolynomial NonTop4 K}
    {α : Type*} (prof : α → InitialData 4 K → NonTop4 → K)
    (hprof_upd : ∀ x (a : InitialData 4 K) (t : K),
      eval (update a e t ∘ φ ∘ lowerInitSub k) (topASub Q) ≠ 0 →
      prof x (update a e t) = update (prof x a) u_slot (lowerZ Q id (update a e t ∘ φ) k))
    (hvan : ∀ a : InitialData 4 K, eval a H ≠ 0 → ∀ x, eval (prof x a) R = 0) :
    ∃ G : MvPolynomial (InitialVertex 4) K, G ≠ 0 ∧
      ∀ a : InitialData 4 K, eval a G ≠ 0 → ∀ x (z : K),
        eval (update (prof x a) u_slot z) R = 0 := by
  let A_k : MvPolynomial (InitialVertex 4) K := rename (φ ∘ lowerInitSub k) (topASub Q)
  let B_k : MvPolynomial (InitialVertex 4) K := rename (φ ∘ lowerInitSub k) (topBSub Q)
  let W_k : MvPolynomial (InitialVertex 4) K := rename (φ ∘ lowerInitSub k) (wronskianSub Q u_piv)
  have he_img : (φ ∘ lowerInitSub k) u_piv = e := (he_uniq u_piv).mpr rfl
  have huniq' : ∀ u : NonTop4, (φ ∘ lowerInitSub k) u = (φ ∘ lowerInitSub k) u_piv ↔ u = u_piv :=
    fun u ↦ by rw [he_img]; exact he_uniq u
  have hAk_deg : A_k.degreeOf e ≤ 1 := by
    have h1 := degreeOf_rename_le_of_unique_preimage (φ ∘ lowerInitSub k) (topASub Q) u_piv
      (fun u hu ↦ (huniq' u).mp hu)
    rw [he_img] at h1
    exact h1.trans (degreeOf_topASub_le_one hMA u_piv)
  have hBk_deg : B_k.degreeOf e ≤ 1 := by
    have h1 := degreeOf_rename_le_of_unique_preimage (φ ∘ lowerInitSub k) (topBSub Q) u_piv
      (fun u hu ↦ (huniq' u).mp hu)
    rw [he_img] at h1
    exact h1.trans (degreeOf_topBSub_le_one hMA u_piv)
  have hpdA_eq : pderiv e A_k = rename (φ ∘ lowerInitSub k) (pderiv u_piv (topASub Q)) := by
    have h1 := pderiv_rename_uniq_dm (φ ∘ lowerInitSub k) u_piv huniq' (topASub Q)
    rwa [he_img] at h1
  have hpdB_eq : pderiv e B_k = rename (φ ∘ lowerInitSub k) (pderiv u_piv (topBSub Q)) := by
    have h1 := pderiv_rename_uniq_dm (φ ∘ lowerInitSub k) u_piv huniq' (topBSub Q)
    rwa [he_img] at h1
  have hW_eq : W_k = pderiv e A_k * B_k - A_k * pderiv e B_k := by
    dsimp only [W_k, A_k, B_k]; unfold wronskianSub
    rw [map_sub, map_mul, map_mul, hpdA_eq, hpdB_eq]
  have hAk_ne : A_k ≠ 0 := fun h0 ↦ hW_ne <| by
    change W_k = 0
    rw [hW_eq, h0, map_zero, zero_mul, zero_mul, sub_self]
  let G : MvPolynomial (InitialVertex 4) K := H * A_k * W_k
  refine ⟨G, mul_ne_zero (mul_ne_zero hH_ne hAk_ne) hW_ne, fun a ha x z ↦ ?_⟩
  rw [map_mul, map_mul] at ha
  have hHa : eval a H ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul ha)
  have hAa : eval a A_k ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul ha)
  have hWa : eval a W_k ≠ 0 := right_ne_zero_of_mul ha
  let pH : Polynomial K := polyInVar e a H
  let pR : Polynomial K := polyInVar u_slot (prof x a) R
  have hpH_ne : pH ≠ 0 := fun h0 ↦ hHa <| by
    have := congrArg (fun f : Polynomial K ↦ f.eval (a e)) h0
    rwa [Polynomial.eval_zero, eval_polyInVar, update_eq_self] at this
  have hdet_ne : eval a (pderiv e A_k) * eval a (evalZeroVar e B_k) -
      eval a (evalZeroVar e A_k) * eval a (pderiv e B_k) ≠ 0 := by
    have hlinA := congrArg (MvPolynomial.eval a) (eq_X_mul_pderiv_add_evalZeroVar hAk_deg)
    have hlinB := congrArg (MvPolynomial.eval a) (eq_X_mul_pderiv_add_evalZeroVar hBk_deg)
    simp only [map_add, map_mul, eval_X] at hlinA hlinB
    rw [hW_eq, map_sub, map_mul, map_mul] at hWa
    intro h0; apply hWa
    linear_combination eval a (pderiv e A_k) * hlinB - eval a (pderiv e B_k) * hlinA + h0
  have hpR0 : pR = 0 := by
    by_contra hpR_ne
    let a₀ := eval a (evalZeroVar e A_k)
    let a₁ := eval a (pderiv e A_k)
    let b₀ := eval a (evalZeroVar e B_k)
    let b₁ := eval a (pderiv e B_k)
    have ha_nz : a₀ ≠ 0 ∨ a₁ ≠ 0 := by
      by_contra h0; push Not at h0
      exact hdet_ne (by dsimp only [a₀, a₁] at h0; rw [h0.1, h0.2]; ring)
    let numP : Polynomial K := -(Polynomial.C b₀ + Polynomial.C b₁ * Polynomial.X)
    let denP : Polynomial K := Polynomial.C a₀ + Polynomial.C a₁ * Polynomial.X
    let q : Polynomial K :=
      ∑ i ∈ Finset.range (pR.natDegree + 1),
        Polynomial.C (pR.coeff i) * numP ^ i * denP ^ (pR.natDegree - i)
    have hq_ev (t : K) (hdt : a₀ + t * a₁ ≠ 0) :
        q.eval t = (a₀ + t * a₁) ^ pR.natDegree * pR.eval (-(b₀ + t * b₁) / (a₀ + t * a₁)) := by
      dsimp only [q]
      rw [Polynomial.eval_finsetSum, Polynomial.eval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hle : i ≤ pR.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hnum : numP.eval t = -(b₀ + t * b₁) := by simp [numP]; ring
      have hden : denP.eval t = a₀ + t * a₁ := by simp [denP]; ring
      rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_pow, hnum, hden, div_pow]
      have hpow : (a₀ + t * a₁) ^ pR.natDegree = (a₀ + t * a₁) ^ (pR.natDegree - i) * (a₀ + t * a₁) ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hpow]; field_simp [pow_ne_zero i hdt]
    have hq0 : q = 0 := by
      by_contra hq_ne
      classical
      have hden_ne : denP ≠ 0 := fun h0 ↦ by
        rcases ha_nz with h | h
        · have := congrArg (fun f : Polynomial K ↦ f.eval 0) h0
          simp [denP] at this; exact h this
        · have := congrArg (fun f : Polynomial K ↦ f.coeff 1) h0
          simp [denP] at this; exact h this
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset ((pH * denP * q).roots.toFinset)
      have hprod_ne : pH * denP * q ≠ 0 := mul_ne_zero (mul_ne_zero hpH_ne hden_ne) hq_ne
      have hne0 : (pH * denP * q).eval t ≠ 0 := fun h0 ↦
        ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hprod_ne).mpr h0))
      rw [Polynomial.eval_mul, Polynomial.eval_mul] at hne0
      have hHt : eval (update a e t) H ≠ 0 := by
        rw [← eval_polyInVar e a H t]; exact left_ne_zero_of_mul (left_ne_zero_of_mul hne0)
      have hdt : a₀ + t * a₁ ≠ 0 := by
        have h1 := right_ne_zero_of_mul (left_ne_zero_of_mul hne0)
        simp only [denP, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at h1
        rwa [mul_comm t a₁]
      have hqt_ne : q.eval t ≠ 0 := right_ne_zero_of_mul hne0
      have hAt : eval (update a e t ∘ φ ∘ lowerInitSub k) (topASub Q) ≠ 0 := by
        rw [← eval_rename]; change eval (update a e t) A_k ≠ 0
        rw [eval_update_linear hAk_deg]; exact hdt
      have hBt : eval (update a e t ∘ φ ∘ lowerInitSub k) (topBSub Q) = b₀ + t * b₁ := by
        rw [← eval_rename]; change eval (update a e t) B_k = _
        rw [eval_update_linear hBk_deg]
      have hAt_eq : eval (update a e t ∘ φ ∘ lowerInitSub k) (topASub Q) = a₀ + t * a₁ := by
        rw [← eval_rename]; change eval (update a e t) A_k = _
        rw [eval_update_linear hAk_deg]
      have hz_eq : lowerZ Q id (update a e t ∘ φ) k = -(b₀ + t * b₁) / (a₀ + t * a₁) := by
        rw [lowerZ_id_eq hMA]; change -eval (update a e t ∘ φ ∘ lowerInitSub k) (topBSub Q) /
          eval (update a e t ∘ φ ∘ lowerInitSub k) (topASub Q) = _
        rw [hBt, hAt_eq]
      have hv := hvan (update a e t) hHt x
      rw [hprof_upd x a t hAt, hz_eq, ← eval_polyInVar u_slot (prof x a) R] at hv
      exact hqt_ne (by rw [hq_ev t hdt, hv, mul_zero])
    have hkill := mobius_root_kill hpR_ne (a₀ := a₀) (a₁ := a₁) (b₀ := b₀) (b₁ := b₁) ha_nz fun t hdt ↦ by
      have hqt := congrArg (fun f : Polynomial K ↦ f.eval t) hq0
      rw [Polynomial.eval_zero, hq_ev t hdt] at hqt
      exact (mul_eq_zero.mp hqt).resolve_left (pow_ne_zero _ hdt)
    exact hdet_ne hkill
  have := congrArg (fun f : Polynomial K ↦ f.eval z) hpR0
  rwa [Polynomial.eval_zero, eval_polyInVar] at this

/-- **Upstream `s₀`-Aliveness on `Fam0` (`AllDegCandidate` + `Irreducible` + `FullSupport`):**
Under `AllDegCandidate Q`, `Irreducible Q`, `FullSupport Q`, `A|_{TP} ≠ 0`, and `l₁` alive on `S₁`,
the coordinate `s₀ = w1Sub 0` is ALIVE on `Fam0` (`rename s1Collapse4 (wronskianSub Q (w1Sub 0)) ≠ 0`)! -/
theorem s0_alive_on_fam0 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q)
    (hA_tp : rename topProfCollapse (topASub Q) ≠ 0)
    (hW1_s1 : rename s1Collapse4 (wronskianSub Q (w3Sub 1)) ≠ 0) :
    rename s1Collapse4 (wronskianSub Q (w1Sub 0)) ≠ 0 := by
  have hMA := hC.multiAffine
  have hW0_s1 : rename s1Collapse4 (wronskianSub Q (w3Sub 0)) ≠ 0 :=
    s1Alive_y0_of_s1Alive_y1 hC hW1_s1
  have hWb_ne : wronskianSub Q bSub ≠ 0 :=
    wronskianSub_ne_zero hC.irreducible hC.fullSupport hMA bSub
  intro hWs0_zero
  -- Lower slopes on `bL0Collapse` are all nonzero (`L_0` = `topProfCollapse`, `L_1..L_4` = `s1Collapse4`).
  have hA_s1 : rename s1Collapse4 (topASub Q) ≠ 0 := fun h0 ↦ hW1_s1 <| by
    have hpd : pderiv (w3Sub 1) (rename s1Collapse4 (topASub Q)) =
        rename s1Collapse4 (pderiv (w3Sub 1) (topASub Q)) := by
      have h1 := pderiv_rename_uniq_dm s1Collapse4 (w3Sub 1)
        (fun u ↦ (show ∀ v : NonTop4, s1Collapse4 v = s1Collapse4 (w3Sub 1) ↔ v = w3Sub 1 by decide) u)
        (topASub Q)
      exact h1
    unfold wronskianSub; rw [map_sub, map_mul, map_mul, ← hpd, h0, map_zero, zero_mul, zero_mul, sub_self]
  have hA_bL0 (k : Fin 5) : rename (bL0Collapse ∘ lowerInitSub k) (topASub Q) ≠ 0 := by
    by_cases hk0 : k = 0
    · subst hk0; intro h0; apply hA_tp
      have hfac : bL0Collapse ∘ lowerInitSub 0 = lowerInitSub 0 ∘ topProfCollapse :=
        funext bL0_lower0_eq_dm
      rw [hfac, ← rename_rename] at h0
      exact MvPolynomial.rename_injective (lowerInitSub 0) (lowerInitSub_injective 0)
        (h0.trans (map_zero _).symm)
    · intro h0; apply hA_s1
      have hfac : bL0Collapse ∘ lowerInitSub k = collEmb bL0Collapse s1Collapse4 k ∘ s1Collapse4 :=
        funext (bL0_lower_succ_fac_dm k hk0)
      rw [hfac, ← rename_rename] at h0
      exact MvPolynomial.rename_injective _ (collEmb_bL0_inj_dm k hk0) (h0.trans (map_zero _).symm)
  have hW0_bL0 (j : Fin 4) :
      rename (bL0Collapse ∘ lowerInitSub j.succ) (wronskianSub Q (w3Sub 0)) ≠ 0 := fun h0 ↦ hW0_s1 <| by
    have hfac : bL0Collapse ∘ lowerInitSub j.succ =
        collEmb bL0Collapse s1Collapse4 j.succ ∘ s1Collapse4 :=
      funext (bL0_lower_succ_fac_dm j.succ (Fin.succ_ne_zero j))
    rw [hfac, ← rename_rename] at h0
    exact MvPolynomial.rename_injective _ (collEmb_bL0_inj_dm j.succ (Fin.succ_ne_zero j))
      (h0.trans (map_zero _).symm)
  have hW1_bL0 (k : Fin 5) (hk : k ≠ 0) :
      rename (bL0Collapse ∘ lowerInitSub k) (wronskianSub Q (w3Sub 1)) ≠ 0 := fun h0 ↦ hW1_s1 <| by
    have hfac : bL0Collapse ∘ lowerInitSub k = collEmb bL0Collapse s1Collapse4 k ∘ s1Collapse4 :=
      funext (bL0_lower_succ_fac_dm k hk)
    rw [hfac, ← rename_rename] at h0
    exact MvPolynomial.rename_injective _ (collEmb_bL0_inj_dm k hk) (h0.trans (map_zero _).symm)
  -- Let `A_all := ∏ k : Fin 5, rename (bL0Collapse ∘ lowerInitSub k) (topASub Q) ≠ 0`.
  let A_all : MvPolynomial (InitialVertex 4) K :=
    ∏ k : Fin 5, rename (bL0Collapse ∘ lowerInitSub k) (topASub Q)
  have hA_all_ne : A_all ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hA_bL0 k
  -- Step 1a: Because `W_{s0}|_{Fam0} = 0`, for every `a` with `eval a A_all ≠ 0` and every `t` with
  -- `eval (update a (w1Init 0) t) A_all ≠ 0`, `z_k(t) = z_k(a)` for `k = 0..4`, hence
  -- `Ψ₁(t) = Ψ₁(a)` and `Ψ₀(t) = update Ψ₀(a) bSub t`!
  have hzk_indep (a : InitialData 4 K) (t : K) (ha : eval a A_all ≠ 0)
      (ht : eval (update a (w1Init 0) t) A_all ≠ 0) (k : Fin 5) :
      lowerZ Q id (update a (w1Init 0) t ∘ bL0Collapse) k = lowerZ Q id (a ∘ bL0Collapse) k := by
    have hAk_a : eval (a ∘ bL0Collapse ∘ lowerInitSub k) (topASub Q) ≠ 0 := by
      have h1 := Finset.prod_ne_zero_iff.mp (by rwa [map_prod] at ha) k (Finset.mem_univ k)
      rwa [eval_rename] at h1
    have hAk_t : eval (update a (w1Init 0) t ∘ bL0Collapse ∘ lowerInitSub k) (topASub Q) ≠ 0 := by
      have h1 := Finset.prod_ne_zero_iff.mp (by rwa [map_prod] at ht) k (Finset.mem_univ k)
      rwa [eval_rename] at h1
    rw [lowerZ_id_eq hMA, lowerZ_id_eq hMA]
    by_cases hk0 : k = 0
    · subst hk0
      have hL0 : update a (w1Init 0) t ∘ bL0Collapse ∘ lowerInitSub 0 = a ∘ bL0Collapse ∘ lowerInitSub 0 := by
        funext u; exact update_of_ne (bL0_w1Init0_not_lower0 u) t a
      rw [show (update a (w1Init 0) t ∘ bL0Collapse) ∘ lowerInitSub 0 =
          update a (w1Init 0) t ∘ bL0Collapse ∘ lowerInitSub 0 from rfl, hL0]
      rfl
    · have hfac : bL0Collapse ∘ lowerInitSub k = collEmb bL0Collapse s1Collapse4 k ∘ s1Collapse4 :=
        funext (bL0_lower_succ_fac_dm k hk0)
      have hupd : update a (w1Init 0) t ∘ bL0Collapse ∘ lowerInitSub k =
          update (a ∘ bL0Collapse ∘ lowerInitSub k) (w1Sub 0) t := by
        funext u; dsimp only [Function.comp_apply]
        by_cases hu : u = w1Sub 0
        · subst hu; rw [(bL0_w1Init0_lower_succ_iff k hk0 (w1Sub 0)).mpr rfl, update_self, update_self]
        · have hne : bL0Collapse (lowerInitSub k u) ≠ w1Init 0 :=
            fun h ↦ hu ((bL0_w1Init0_lower_succ_iff k hk0 u).mp h)
          rw [update_of_ne hne, update_of_ne hu]; rfl
      have hW0_eval : eval (a ∘ bL0Collapse ∘ lowerInitSub k) (wronskianSub Q (w1Sub 0)) = 0 := by
        have h1 := congrArg (MvPolynomial.eval (a ∘ collEmb bL0Collapse s1Collapse4 k)) hWs0_zero
        rw [map_zero, eval_rename] at h1
        have hcomp : (a ∘ collEmb bL0Collapse s1Collapse4 k) ∘ s1Collapse4 =
            a ∘ bL0Collapse ∘ lowerInitSub k := by
          funext u; exact congrArg a (bL0_lower_succ_fac_dm k hk0 u).symm
        rwa [hcomp] at h1
      change -eval (update a (w1Init 0) t ∘ bL0Collapse ∘ lowerInitSub k) (topBSub Q) /
          eval (update a (w1Init 0) t ∘ bL0Collapse ∘ lowerInitSub k) (topASub Q) =
        -eval (a ∘ bL0Collapse ∘ lowerInitSub k) (topBSub Q) /
          eval (a ∘ bL0Collapse ∘ lowerInitSub k) (topASub Q)
      rw [hupd, eval_update_linear (degreeOf_topBSub_le_one hMA (w1Sub 0)),
        eval_update_linear (degreeOf_topASub_le_one hMA (w1Sub 0))]
      rw [hupd, eval_update_linear (degreeOf_topASub_le_one hMA (w1Sub 0))] at hAk_t
      have hlinA := congrArg (MvPolynomial.eval (a ∘ bL0Collapse ∘ lowerInitSub k))
        (eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (w1Sub 0)))
      have hlinB := congrArg (MvPolynomial.eval (a ∘ bL0Collapse ∘ lowerInitSub k))
        (eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (w1Sub 0)))
      simp only [map_add, map_mul, eval_X, Function.comp_apply] at hlinA hlinB
      unfold wronskianSub at hW0_eval; rw [map_sub, map_mul, map_mul] at hW0_eval
      field_simp [hAk_t, hAk_a]
      linear_combination
        (t - a (bL0Collapse (lowerInitSub k (w1Sub 0)))) * hW0_eval -
        eval (a ∘ bL0Collapse ∘ lowerInitSub k) (topBSub Q) * hlinA +
        eval (a ∘ bL0Collapse ∘ lowerInitSub k) (topASub Q) * hlinB
  -- Step 1b: For every `a` with `eval a A_all ≠ 0`, `W_{bSub}(Ψ₀(a)) * A(Ψ₁(a)) = 0` and `* B(Ψ₁(a)) = 0`!
  have hprod_AB (a : InitialData 4 K) (ha : eval a A_all ≠ 0) :
      eval (upperProf Q (a ∘ bL0Collapse) 0) (wronskianSub Q bSub) *
        eval (upperProf Q (a ∘ bL0Collapse) 1) (topASub Q) = 0 ∧
      eval (upperProf Q (a ∘ bL0Collapse) 0) (wronskianSub Q bSub) *
        eval (upperProf Q (a ∘ bL0Collapse) 1) (topBSub Q) = 0 := by
    let pA : Polynomial K := polyInVar (w1Init 0) a A_all
    have hpA_ne : pA ≠ 0 := fun h0 ↦ ha <| by
      have := congrArg (fun f : Polynomial K ↦ f.eval (a (w1Init 0))) h0
      rwa [Polynomial.eval_zero, eval_polyInVar, update_eq_self] at this
    classical
    obtain ⟨t₁, ht₁⟩ := Infinite.exists_notMem_finset pA.roots.toFinset
    obtain ⟨t₂, ht₂⟩ := Infinite.exists_notMem_finset (insert t₁ pA.roots.toFinset)
    have ht₁_ne : eval (update a (w1Init 0) t₁) A_all ≠ 0 := fun h0 ↦
      ht₁ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpA_ne).mpr
        (show pA.eval t₁ = 0 by dsimp only [pA]; rwa [eval_polyInVar])))
    have ht₂_ne : eval (update a (w1Init 0) t₂) A_all ≠ 0 := fun h0 ↦
      ht₂ (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpA_ne).mpr
        (show pA.eval t₂ = 0 by dsimp only [pA]; rwa [eval_polyInVar]))))
    have ht12 : t₁ ≠ t₂ := fun h ↦ ht₂ (Finset.mem_insert.mpr (Or.inl h.symm))
    have hcross_t (t : K) (ht : eval (update a (w1Init 0) t) A_all ≠ 0) :
        (eval (upperProf Q (a ∘ bL0Collapse) 0) (evalZeroVar bSub (topBSub Q)) +
          t * eval (upperProf Q (a ∘ bL0Collapse) 0) (pderiv bSub (topBSub Q))) *
          eval (upperProf Q (a ∘ bL0Collapse) 1) (topASub Q) -
        (eval (upperProf Q (a ∘ bL0Collapse) 0) (evalZeroVar bSub (topASub Q)) +
          t * eval (upperProf Q (a ∘ bL0Collapse) 0) (pderiv bSub (topASub Q))) *
          eval (upperProf Q (a ∘ bL0Collapse) 1) (topBSub Q) = 0 := by
      have hU0 : upperProf Q (update a (w1Init 0) t ∘ bL0Collapse) 0 =
          update (upperProf Q (a ∘ bL0Collapse) 0) bSub t := by
        funext u
        by_cases hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4
        · by_cases hub : u = bSub
          · subst hub
            rw [upperProf_of_lt _ _ _ _ hw, update_self]
            dsimp only [Function.comp_apply]
            rw [(bL0_w1Init0_upper0_iff bSub hw).mpr rfl, update_self]
          · rw [update_of_ne hub, upperProf_of_lt _ _ _ _ hw, upperProf_of_lt _ _ _ _ hw]
            have hne : bL0Collapse ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ w1Init 0 :=
              fun h ↦ hub ((bL0_w1Init0_upper0_iff u hw).mp h)
            exact update_of_ne hne t a
        · have hub : u ≠ bSub := fun h ↦ hw (by rw [h]; decide)
          rw [update_of_ne hub, upperProf_of_not_lt_dm _ _ _ hw, upperProf_of_not_lt_dm _ _ _ hw]
          exact hzk_indep a t ha ht _
      have hU1 : upperProf Q (update a (w1Init 0) t ∘ bL0Collapse) 1 =
          upperProf Q (a ∘ bL0Collapse) 1 := by
        funext u
        by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4
        · rw [upperProf_of_lt _ _ _ _ hw, upperProf_of_lt _ _ _ _ hw]
          exact update_of_ne (bL0_w1Init0_not_upper1_le2 u hw) t a
        · rw [upperProf_of_not_lt_dm _ _ _ hw, upperProf_of_not_lt_dm _ _ _ hw]
          exact hzk_indep a t ha ht _
      have hAt_all : ∀ k : Fin 5, eval (update a (w1Init 0) t ∘ bL0Collapse) (lowerA4 (polyFn Q) k) ≠ 0 := by
        intro k
        have h1 := Finset.prod_ne_zero_iff.mp (by rwa [map_prod] at ht) k (Finset.mem_univ k)
        rw [eval_rename] at h1
        rw [lowerA4_eq_rename_topASub hMA, eval_rename]
        exact h1
      have h0 := cross_upperProf hC (update a (w1Init 0) t ∘ bL0Collapse) 0 1 hAt_all
      rw [hU0, hU1, eval_update_linear (degreeOf_topBSub_le_one hMA bSub),
        eval_update_linear (degreeOf_topASub_le_one hMA bSub)] at h0
      linear_combination h0
    have h1 := hcross_t t₁ ht₁_ne
    have h2 := hcross_t t₂ ht₂_ne
    have hlin_part : eval (upperProf Q (a ∘ bL0Collapse) 0) (pderiv bSub (topBSub Q)) *
          eval (upperProf Q (a ∘ bL0Collapse) 1) (topASub Q) -
        eval (upperProf Q (a ∘ bL0Collapse) 0) (pderiv bSub (topASub Q)) *
          eval (upperProf Q (a ∘ bL0Collapse) 1) (topBSub Q) = 0 := by
      have hm : (t₁ - t₂) * (eval (upperProf Q (a ∘ bL0Collapse) 0) (pderiv bSub (topBSub Q)) *
            eval (upperProf Q (a ∘ bL0Collapse) 1) (topASub Q) -
          eval (upperProf Q (a ∘ bL0Collapse) 0) (pderiv bSub (topASub Q)) *
            eval (upperProf Q (a ∘ bL0Collapse) 1) (topBSub Q)) = 0 := by linear_combination h1 - h2
      exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr ht12)
    have hconst_part : eval (upperProf Q (a ∘ bL0Collapse) 0) (evalZeroVar bSub (topBSub Q)) *
          eval (upperProf Q (a ∘ bL0Collapse) 1) (topASub Q) -
        eval (upperProf Q (a ∘ bL0Collapse) 0) (evalZeroVar bSub (topASub Q)) *
          eval (upperProf Q (a ∘ bL0Collapse) 1) (topBSub Q) = 0 := by
      linear_combination h1 - t₁ * hlin_part
    have hlinA := congrArg (MvPolynomial.eval (upperProf Q (a ∘ bL0Collapse) 0))
      (eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA bSub))
    have hlinB := congrArg (MvPolynomial.eval (upperProf Q (a ∘ bL0Collapse) 0))
      (eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA bSub))
    simp only [map_add, map_mul, eval_X] at hlinA hlinB
    unfold wronskianSub; rw [map_sub, map_mul, map_mul]
    constructor
    · linear_combination
        eval (upperProf Q (a ∘ bL0Collapse) 0) (pderiv bSub (topASub Q)) * hconst_part -
        eval (upperProf Q (a ∘ bL0Collapse) 0) (evalZeroVar bSub (topASub Q)) * hlin_part +
        eval (upperProf Q (a ∘ bL0Collapse) 1) (topASub Q) *
          (eval (upperProf Q (a ∘ bL0Collapse) 0) (pderiv bSub (topASub Q)) * hlinB -
           eval (upperProf Q (a ∘ bL0Collapse) 0) (pderiv bSub (topBSub Q)) * hlinA)
    · linear_combination
        eval (upperProf Q (a ∘ bL0Collapse) 0) (pderiv bSub (topBSub Q)) * hconst_part -
        eval (upperProf Q (a ∘ bL0Collapse) 0) (evalZeroVar bSub (topBSub Q)) * hlin_part +
        eval (upperProf Q (a ∘ bL0Collapse) 1) (topBSub Q) *
          (eval (upperProf Q (a ∘ bL0Collapse) 0) (pderiv bSub (topASub Q)) * hlinB -
           eval (upperProf Q (a ∘ bL0Collapse) 0) (pderiv bSub (topBSub Q)) * hlinA)
  -- Step 2: Prove `W_{bSub}(Ψ₀)` is NOT identically zero on `A_all ≠ 0` by peeling the 4 `l₀` pivots!
  have hex_Wb : ∃ a : InitialData 4 K, eval a A_all ≠ 0 ∧
      eval (upperProf Q (a ∘ bL0Collapse) 0) (wronskianSub Q bSub) ≠ 0 := by
    by_contra hvan_all; push Not at hvan_all
    have hupd_U0 (j : Fin 4) (a : InitialData 4 K) (t : K) :
        upperProf Q (update a (edgeY5 0 j.succ (Fin.succ_ne_zero j).symm) t ∘ bL0Collapse) 0 =
        update (upperProf Q (a ∘ bL0Collapse) 0) (upSlot 0 j.succ)
          (lowerZ Q id (update a (edgeY5 0 j.succ (Fin.succ_ne_zero j).symm) t ∘ bL0Collapse) j.succ) := by
      funext u
      by_cases hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4
      · have hne_u : u ≠ upSlot 0 j.succ := fun h ↦
          (show ∀ m : Fin 4, ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true (upSlot 0 m.succ).1) < 4 by decide) j (h ▸ hw)
        rw [update_of_ne hne_u, upperProf_of_lt _ _ _ _ hw, upperProf_of_lt _ _ _ _ hw]
        exact update_of_ne (bL0_edge0_not_upper0_dm j u hw) t a
      · by_cases hms : missCoord (Fin.insertNth (0 : Fin 5) true u.1) = j.succ
        · have hu_eq : u = upSlot 0 j.succ := by
            rw [← hms]; exact eq_upSlot_of_not_lt_dm 0 u hw
          subst hu_eq
          rw [update_self, upperProf_upSlot Q _ (Fin.succ_ne_zero j)]
        · have hne_u : u ≠ upSlot 0 j.succ := fun h ↦ hms <| by
            rw [h]; exact (show ∀ m : Fin 4, missCoord (Fin.insertNth (0 : Fin 5) true (upSlot 0 m.succ).1) = m.succ by decide) j
          rw [update_of_ne hne_u, upperProf_of_not_lt_dm _ _ _ hw, upperProf_of_not_lt_dm _ _ _ hw]
          rw [lowerZ_id_eq hMA, lowerZ_id_eq hMA]
          have hL : update a (edgeY5 0 j.succ (Fin.succ_ne_zero j).symm) t ∘ bL0Collapse ∘
              lowerInitSub (missCoord (Fin.insertNth (0 : Fin 5) true u.1)) =
              a ∘ bL0Collapse ∘ lowerInitSub (missCoord (Fin.insertNth (0 : Fin 5) true u.1)) := by
            have hm0 : missCoord (Fin.insertNth (0 : Fin 5) true u.1) ≠ 0 :=
              missCoord_ne_of_not_lt_dm 0 u hw
            funext v; exact update_of_ne (bL0_edge0_not_other_lower_dm j _ hm0 hms v) t a
          change -eval (update a (edgeY5 0 j.succ (Fin.succ_ne_zero j).symm) t ∘ bL0Collapse ∘ lowerInitSub _) (topBSub Q) /
            eval (update a (edgeY5 0 j.succ (Fin.succ_ne_zero j).symm) t ∘ bL0Collapse ∘ lowerInitSub _) (topASub Q) = _
          rw [hL]; rfl
    obtain ⟨G₁, hG₁, hv1⟩ := peel_mobius_general (α := Unit) (R := wronskianSub Q bSub)
      (u_slot := w3Sub 0) hMA (bL0_edge0_uniq_dm 0) (hW0_bL0 0) hA_all_ne
      (fun _ a ↦ upperProf Q (a ∘ bL0Collapse) 0)
      (fun _ a t _ ↦ by rw [hupd_U0 0 a t, show upSlot 0 (Fin.succ 0) = w3Sub 0 by decide])
      (fun a ha _ ↦ hvan_all a ha)
    obtain ⟨G₂, hG₂, hv2⟩ := peel_mobius_general (α := K) (R := wronskianSub Q bSub)
      (u_slot := w3Sub 1) hMA (bL0_edge0_uniq_dm 1) (hW0_bL0 1) hG₁
      (fun z₀ a ↦ update (upperProf Q (a ∘ bL0Collapse) 0) (w3Sub 0) z₀)
      (fun z₀ a t _ ↦ by
        rw [hupd_U0 1 a t, show upSlot 0 (Fin.succ 1) = w3Sub 1 by decide,
          Function.update_comm (by decide : w3Sub 0 ≠ w3Sub 1)])
      (fun a ha z₀ ↦ hv1 a ha () z₀)
    obtain ⟨G₃, hG₃, hv3⟩ := peel_mobius_general (α := K × K) (R := wronskianSub Q bSub)
      (u_slot := w3Sub 2) hMA (bL0_edge0_uniq_dm 2) (hW0_bL0 2) hG₂
      (fun p a ↦ update (update (upperProf Q (a ∘ bL0Collapse) 0) (w3Sub 0) p.1) (w3Sub 1) p.2)
      (fun p a t _ ↦ by
        rw [hupd_U0 2 a t, show upSlot 0 (Fin.succ 2) = w3Sub 2 by decide,
          Function.update_comm (by decide : w3Sub 1 ≠ w3Sub 2),
          Function.update_comm (by decide : w3Sub 0 ≠ w3Sub 2)])
      (fun a ha p ↦ hv2 a ha p.1 p.2)
    obtain ⟨G₄, hG₄, hv4⟩ := peel_mobius_general (α := K × K × K) (R := wronskianSub Q bSub)
      (u_slot := w3Sub 3) hMA (bL0_edge0_uniq_dm 3) (hW0_bL0 3) hG₃
      (fun p a ↦ update (update (update (upperProf Q (a ∘ bL0Collapse) 0) (w3Sub 0) p.1) (w3Sub 1) p.2.1) (w3Sub 2) p.2.2)
      (fun p a t _ ↦ by
        rw [hupd_U0 3 a t, show upSlot 0 (Fin.succ 3) = w3Sub 3 by decide,
          Function.update_comm (by decide : w3Sub 2 ≠ w3Sub 3),
          Function.update_comm (by decide : w3Sub 1 ≠ w3Sub 3),
          Function.update_comm (by decide : w3Sub 0 ≠ w3Sub 3)])
      (fun a ha p ↦ hv3 a ha (p.1, p.2.1) p.2.2)
    -- Now `G₄ ≠ 0`, and all 11 weight-≤ 2 direct slots of `U₀` are injective under `bL0Collapse`!
    classical
    obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG₄
    let S11 : Finset NonTop4 :=
      Finset.univ.filter (fun u : NonTop4 ↦ Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4)
    let imgS11 : NonTop4 → InitialVertex 4 := fun u ↦ bL0Collapse (upperInitMap 0 u)
    let liftA : InitialVertex 4 → MvPolynomial NonTop4 K := fun w ↦
      if hex : ∃ u ∈ S11, imgS11 u = w then X hex.choose else C (a₀ w)
    let G_nt : MvPolynomial NonTop4 K := MvPolynomial.aeval liftA G₄
    have hG_nt_ev (g : NonTop4 → K) : eval g G_nt =
        eval (fun w : InitialVertex 4 ↦ if hex : ∃ u ∈ S11, imgS11 u = w then g hex.choose else a₀ w) G₄ := by
      rw [eval_aeval_dm]
      refine congrArg (fun f ↦ eval f G₄) (funext fun w ↦ by dsimp only [liftA]; split_ifs <;> simp)
    have hG_nt_ne : G_nt ≠ 0 := by
      intro h0
      have he := congrArg (MvPolynomial.eval (fun u : NonTop4 ↦ a₀ (imgS11 u))) h0
      rw [map_zero, hG_nt_ev] at he
      have harg : (fun w : InitialVertex 4 ↦
          if hex : ∃ u ∈ S11, imgS11 u = w then a₀ (imgS11 hex.choose) else a₀ w) = a₀ := by
        funext w; split_ifs with hex
        · rw [hex.choose_spec.2]
        · rfl
      rw [harg] at he; exact ha₀ he
    apply hWb_ne
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_nt_ne fun g hg ↦ ?_
    rw [hG_nt_ev] at hg
    let a : InitialData 4 K := fun w ↦
      if hex : ∃ u ∈ S11, imgS11 u = w then g hex.choose else a₀ w
    have harg : update (update (update (update (upperProf Q (a ∘ bL0Collapse) 0)
        (w3Sub 0) (g (w3Sub 0))) (w3Sub 1) (g (w3Sub 1))) (w3Sub 2) (g (w3Sub 2))) (w3Sub 3) (g (w3Sub 3)) = g := by
      funext u
      by_cases hu3 : u = w3Sub 3; · subst hu3; simp
      by_cases hu2 : u = w3Sub 2; · subst hu2; simp [hu3]
      by_cases hu1 : u = w3Sub 1; · subst hu1; simp [hu3, hu2]
      by_cases hu0 : u = w3Sub 0; · subst hu0; simp [hu3, hu2, hu1]
      rw [update_of_ne hu3, update_of_ne hu2, update_of_ne hu1, update_of_ne hu0]
      have hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 :=
        wt_ins0_lt4_of_ne_w3_dm u hu0 hu1 hu2 hu3
      rw [upperProf_of_lt _ _ _ _ hw]; dsimp only [Function.comp_apply, a]
      have hu_mem : u ∈ S11 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩
      have hex : ∃ v ∈ S11, imgS11 v = bL0Collapse ⟨Fin.insertNth 0 true u.1, hw⟩ := by
        refine ⟨u, hu_mem, ?_⟩
        dsimp only [imgS11, upperInitMap]; rw [dite_eq_left hw]
      rw [dite_eq_left hex]
      have hc := hex.choose_spec
      have hvw : Cube.weight (Fin.insertNth (0 : Fin 5) true hex.choose.1) < 4 :=
        (Finset.mem_filter.mp hc.1).2
      have heq_img : bL0Collapse ⟨Fin.insertNth 0 true hex.choose.1, hvw⟩ =
          bL0Collapse ⟨Fin.insertNth 0 true u.1, hw⟩ := by
        have h1 := hc.2
        dsimp only [imgS11, upperInitMap] at h1
        split_ifs at h1 with h
        · exact h1
        · exact absurd hvw h
      have hsub : (⟨hex.choose, hvw⟩ : {v : NonTop4 // Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4}) =
          ⟨u, hw⟩ := bL0_upper0_inj_dm heq_img
      exact congrArg g (congrArg Subtype.val hsub)
    have h0 := hv4 a hg (g (w3Sub 0), g (w3Sub 1), g (w3Sub 2)) (g (w3Sub 3))
    rwa [harg] at h0
  -- Step 3: From `hex_Wb`, `clearedCollapseUpper Q bL0Collapse 1 (topASub Q) = 0` AND `... (topBSub Q) = 0`!
  -- Build a cleared polynomial `W_b_cl : MvPolynomial (InitialVertex 4) K` for `W_{bSub}(Ψ₀)`!
  -- Actually even simpler: `A(Ψ₁) = B(Ψ₁) = 0` at every `a` with `eval a A_all ≠ 0` AND
  -- `W_{bSub}(Ψ₀(a)) ≠ 0`, and `clearedCollapseUpper Q bL0Collapse 1 (topASub Q)` is a polynomial
  -- vanishing on the nonempty open where `A_all * W_b_cl ≠ 0`, hence vanishes identically!
  -- Notice `W_{bSub}` has degree ≤ 1 in EVERY variable `u ≠ bSub` (each of `topASub Q`, `topBSub Q` has
  -- degree ≤ 1 in `u`, and `wronskianSub Q bSub` has degree ≤ 2 in `u`) — so clearing `W_{bSub}` at the
  -- 4 lag slots uses denominator `∏_{m≠0} lowerA4(m)^2`!
  let clearU0Deg2 (R : MvPolynomial NonTop4 K) : MvPolynomial (InitialVertex 4) K :=
    ∑ d ∈ R.support, C (R.coeff d) *
      ∏ v : NonTop4,
        if h : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 then
          X (bL0Collapse ⟨Fin.insertNth 0 true v.1, h⟩) ^ d v
        else
          (-(rename (bL0Collapse ∘ lowerInitSub (missCoord (Fin.insertNth 0 true v.1))) (topBSub Q))) ^ d v *
            (rename (bL0Collapse ∘ lowerInitSub (missCoord (Fin.insertNth 0 true v.1))) (topASub Q)) ^ (2 - d v)
  have hWb_deg2 (v : NonTop4) : (wronskianSub Q bSub).degreeOf v ≤ 2 := by
    unfold wronskianSub
    refine (MvPolynomial.degreeOf_sub_le v _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.degreeOf_mul_le v _ _).trans ?_
      have h1 := (degreeOf_pderiv_le' bSub v (topASub Q)).trans (degreeOf_topASub_le_one hMA v)
      have h2 := degreeOf_topBSub_le_one hMA v
      omega
    · refine (MvPolynomial.degreeOf_mul_le v _ _).trans ?_
      have h1 := degreeOf_topASub_le_one hMA v
      have h2 := (degreeOf_pderiv_le' bSub v (topBSub Q)).trans (degreeOf_topBSub_le_one hMA v)
      omega
  have hclearU0Deg2_ev (a : InitialData 4 K) (ha : eval a A_all ≠ 0) :
      eval a (clearU0Deg2 (wronskianSub Q bSub)) =
        (∏ v ∈ Finset.univ.filter (fun v : NonTop4 ↦ ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4),
          eval (a ∘ bL0Collapse ∘ lowerInitSub (missCoord (Fin.insertNth 0 true v.1))) (topASub Q) ^ 2) *
        eval (upperProf Q (a ∘ bL0Collapse) 0) (wronskianSub Q bSub) := by
    have hAk (m : Fin 5) : eval (a ∘ bL0Collapse ∘ lowerInitSub m) (topASub Q) ≠ 0 := by
      have h1 := Finset.prod_ne_zero_iff.mp (by rwa [map_prod] at ha) m (Finset.mem_univ m)
      rwa [eval_rename] at h1
    dsimp only [clearU0Deg2]
    rw [map_sum]; conv_rhs => arg 2; rw [(wronskianSub Q bSub).as_sum, map_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [map_mul, eval_C, map_prod, eval_monomial]
    have hsupp_prod : (d.prod fun v e ↦ upperProf Q (a ∘ bL0Collapse) 0 v ^ e) =
        ∏ v : NonTop4, upperProf Q (a ∘ bL0Collapse) 0 v ^ d v := by
      rw [Finsupp.prod]
      exact Finset.prod_subset (Finset.subset_univ d.support) fun v _ hv ↦ by
        rw [Finsupp.notMem_support_iff.mp hv, pow_zero]
    rw [hsupp_prod, mul_left_comm]
    have hmul_p :
        (∏ v ∈ Finset.univ.filter (fun v : NonTop4 ↦ ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4),
          eval (a ∘ bL0Collapse ∘ lowerInitSub (missCoord (Fin.insertNth 0 true v.1))) (topASub Q) ^ 2) *
        (∏ v : NonTop4, upperProf Q (a ∘ bL0Collapse) 0 v ^ d v) =
        ∏ v : NonTop4,
          (if ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 then
            eval (a ∘ bL0Collapse ∘ lowerInitSub (missCoord (Fin.insertNth 0 true v.1))) (topASub Q) ^ 2 else 1) *
          upperProf Q (a ∘ bL0Collapse) 0 v ^ d v := by
      rw [Finset.prod_mul_distrib, ← Finset.prod_filter]
    rw [hmul_p]; congr 1
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases hv : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4
    · simp only [hv, ↓reduceDIte, not_true_eq_false, ↓reduceIte, one_mul, map_pow, eval_X]
      rw [upperProf_of_lt _ _ _ _ hv]; rfl
    · simp only [hv, ↓reduceDIte, not_false_eq_true, ↓reduceIte, map_mul, map_pow, map_neg, eval_rename]
      rw [upperProf_of_not_lt_dm _ _ _ hv, lowerZ_id_eq hMA]
      have hdle : d v ≤ 2 := (MvPolynomial.le_degreeOf_of_mem_support v hd).trans (hWb_deg2 v)
      have hAnz := hAk (missCoord (Fin.insertNth 0 true v.1))
      change (-eval (a ∘ bL0Collapse ∘ lowerInitSub _) (topBSub Q)) ^ d v *
          eval (a ∘ bL0Collapse ∘ lowerInitSub _) (topASub Q) ^ (2 - d v) =
        eval (a ∘ bL0Collapse ∘ lowerInitSub _) (topASub Q) ^ 2 *
          (-eval (a ∘ bL0Collapse ∘ lowerInitSub _) (topBSub Q) /
            eval (a ∘ bL0Collapse ∘ lowerInitSub _) (topASub Q)) ^ d v
      rw [div_pow]
      have hpow : eval (a ∘ bL0Collapse ∘ lowerInitSub (missCoord (Fin.insertNth 0 true v.1))) (topASub Q) ^ 2 =
          eval (a ∘ bL0Collapse ∘ lowerInitSub (missCoord (Fin.insertNth 0 true v.1))) (topASub Q) ^ (2 - d v) *
          eval (a ∘ bL0Collapse ∘ lowerInitSub (missCoord (Fin.insertNth 0 true v.1))) (topASub Q) ^ d v := by
        rw [← pow_add, Nat.sub_add_cancel hdle]
      rw [hpow]; field_simp [pow_ne_zero (d v) hAnz]
  have hWb_cl_ne : clearU0Deg2 (wronskianSub Q bSub) ≠ 0 := by
    intro h0
    obtain ⟨a, ha, hWa⟩ := hex_Wb
    have hev := congrArg (MvPolynomial.eval a) h0
    rw [map_zero, hclearU0Deg2_ev a ha] at hev
    have hprod_ne : (∏ v ∈ Finset.univ.filter (fun v : NonTop4 ↦ ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4),
          eval (a ∘ bL0Collapse ∘ lowerInitSub (missCoord (Fin.insertNth 0 true v.1))) (topASub Q) ^ 2) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero 2 ?_
      have h1 := Finset.prod_ne_zero_iff.mp (by rwa [map_prod] at ha)
        (missCoord (Fin.insertNth 0 true v.1)) (Finset.mem_univ _)
      rwa [eval_rename] at h1
    exact mul_ne_zero hprod_ne hWa hev
  -- Now both `clearedCollapseUpper Q bL0Collapse 1 (topASub Q)` and `... (topBSub Q)` vanish!
  have hUA : clearedCollapseUpper Q bL0Collapse 1 (topASub Q) = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hA_all_ne hWb_cl_ne) fun a ha ↦ ?_
    rw [map_mul] at ha
    have hAa := left_ne_zero_of_mul ha
    have hWa_cl := right_ne_zero_of_mul ha
    rw [hclearU0Deg2_ev a hAa] at hWa_cl
    have hWa := right_ne_zero_of_mul hWa_cl
    have hAt_all : ∀ k : Fin 5, eval (a ∘ bL0Collapse) (lowerA4 (polyFn Q) k) ≠ 0 := by
      intro k
      have h1 := Finset.prod_ne_zero_iff.mp (by rwa [map_prod] at hAa) k (Finset.mem_univ k)
      rw [eval_rename] at h1
      rw [lowerA4_eq_rename_topASub hMA, eval_rename]
      exact h1
    have hcoll_up : collapseUpperProf Q bL0Collapse a 1 = upperProf Q (a ∘ bL0Collapse) 1 := by
      funext u; unfold upperProf collapseUpperProf; split_ifs <;> rfl
    rw [eval_clearedCollapseUpper_erase (P := Q) bL0Collapse 1 (topASub Q) (degreeOf_topASub_le_one hMA) a
      (fun m _ ↦ hAt_all m), hcoll_up, (mul_eq_zero.mp (hprod_AB a hAa).1).resolve_left hWa, mul_zero]
  have hUB : clearedCollapseUpper Q bL0Collapse 1 (topBSub Q) = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hA_all_ne hWb_cl_ne) fun a ha ↦ ?_
    rw [map_mul] at ha
    have hAa := left_ne_zero_of_mul ha
    have hWa_cl := right_ne_zero_of_mul ha
    rw [hclearU0Deg2_ev a hAa] at hWa_cl
    have hWa := right_ne_zero_of_mul hWa_cl
    have hAt_all : ∀ k : Fin 5, eval (a ∘ bL0Collapse) (lowerA4 (polyFn Q) k) ≠ 0 := by
      intro k
      have h1 := Finset.prod_ne_zero_iff.mp (by rwa [map_prod] at hAa) k (Finset.mem_univ k)
      rw [eval_rename] at h1
      rw [lowerA4_eq_rename_topASub hMA, eval_rename]
      exact h1
    have hcoll_up : collapseUpperProf Q bL0Collapse a 1 = upperProf Q (a ∘ bL0Collapse) 1 := by
      funext u; unfold upperProf collapseUpperProf; split_ifs <;> rfl
    rw [eval_clearedCollapseUpper_erase (P := Q) bL0Collapse 1 (topBSub Q) (degreeOf_topBSub_le_one hMA) a
      (fun m _ ↦ hAt_all m), hcoll_up, (mul_eq_zero.mp (hprod_AB a hAa).2).resolve_left hWa, mul_zero]
  -- Step 4: Peel the 3 private `l₁` pivots on `U₁` (`e₁₂, e₁₃, e₁₄`) + 3-line graph Wronskian kill
  -- to get `W_{l₀}|_{tripleCollapse} = 0` ⇒ `W_{l₀}|_{s1Collapse4} = 0`, contradicting Fact E!
  have hpeelR (R : MvPolynomial NonTop4 K) (hR : ∀ u, R.degreeOf u ≤ 1)
      (hU : clearedCollapseUpper Q bL0Collapse 1 R = 0) :
      ∃ G : MvPolynomial (InitialVertex 4) K, G ≠ 0 ∧
        ∀ a : InitialData 4 K, eval a G ≠ 0 → ∀ z₁ z₂ z₃ : K,
          eval (update (update (update (upperProf Q (a ∘ bL0Collapse) 1) (w3Sub 1) z₁) (w3Sub 2) z₂) (w3Sub 3) z₃) R = 0 := by
    have hbase (a : InitialData 4 K) (ha : eval a A_all ≠ 0) :
        eval (upperProf Q (a ∘ bL0Collapse) 1) R = 0 := by
      have hAt_all : ∀ k : Fin 5, eval (a ∘ bL0Collapse) (lowerA4 (polyFn Q) k) ≠ 0 := by
        intro k
        have h1 := Finset.prod_ne_zero_iff.mp (by rwa [map_prod] at ha) k (Finset.mem_univ k)
        rw [eval_rename] at h1
        rw [lowerA4_eq_rename_topASub hMA, eval_rename]
        exact h1
      have hcoll_up : collapseUpperProf Q bL0Collapse a 1 = upperProf Q (a ∘ bL0Collapse) 1 := by
        funext u; unfold upperProf collapseUpperProf; split_ifs <;> rfl
      have hev := congrArg (MvPolynomial.eval a) hU
      rw [map_zero, eval_clearedCollapseUpper_erase (P := Q) bL0Collapse 1 R hR a (fun m _ ↦ hAt_all m),
        hcoll_up] at hev
      exact (mul_eq_zero.mp hev).resolve_left (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hAt_all m)
    have hupd_U1 (k : Fin 5) (hk1 : k ≠ 1) (hk0 : k ≠ 0) (a : InitialData 4 K) (t : K) :
        upperProf Q (update a (edgeY5 1 k hk1.symm) t ∘ bL0Collapse) 1 =
        update (upperProf Q (a ∘ bL0Collapse) 1) (upSlot 1 k)
          (lowerZ Q id (update a (edgeY5 1 k hk1.symm) t ∘ bL0Collapse) k) := by
      funext u
      by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4
      · have hne_u : u ≠ upSlot 1 k := fun h ↦
          (show ∀ (m : Fin 5), m ≠ 1 → ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (upSlot 1 m).1) < 4 by decide) k hk1 (h ▸ hw)
        rw [update_of_ne hne_u, upperProf_of_lt _ _ _ _ hw, upperProf_of_lt _ _ _ _ hw]
        exact update_of_ne (bL0_e1k_not_up1_dm k hk1 hk0 u hw) t a
      · by_cases hms : missCoord (Fin.insertNth (1 : Fin 5) true u.1) = k
        · have hu_eq : u = upSlot 1 k := by rw [← hms]; exact eq_upSlot_of_not_lt_dm 1 u hw
          subst hu_eq; rw [update_self, upperProf_upSlot Q _ hk1]
        · have hne_u : u ≠ upSlot 1 k := fun h ↦ hms <| by
            rw [h]; exact (show ∀ (m : Fin 5), m ≠ 1 → missCoord (Fin.insertNth (1 : Fin 5) true (upSlot 1 m).1) = m by decide) k hk1
          rw [update_of_ne hne_u, upperProf_of_not_lt_dm _ _ _ hw, upperProf_of_not_lt_dm _ _ _ hw]
          rw [lowerZ_id_eq hMA, lowerZ_id_eq hMA]
          have hL : update a (edgeY5 1 k hk1.symm) t ∘ bL0Collapse ∘
              lowerInitSub (missCoord (Fin.insertNth (1 : Fin 5) true u.1)) =
              a ∘ bL0Collapse ∘ lowerInitSub (missCoord (Fin.insertNth (1 : Fin 5) true u.1)) := by
            have hm1 : missCoord (Fin.insertNth (1 : Fin 5) true u.1) ≠ 1 :=
              missCoord_ne_of_not_lt_dm 1 u hw
            funext v; exact update_of_ne (bL0_e1k_not_lower_dm k hk1 hk0 _ hm1 hms v) t a
          change -eval (update a (edgeY5 1 k hk1.symm) t ∘ bL0Collapse ∘ lowerInitSub _) (topBSub Q) /
            eval (update a (edgeY5 1 k hk1.symm) t ∘ bL0Collapse ∘ lowerInitSub _) (topASub Q) = _
          rw [hL]; rfl
    obtain ⟨G₁, hG₁, hv1⟩ := peel_mobius_general (α := Unit) (R := R) (u_slot := w3Sub 1)
      hMA bL0_e12_uniq_dm (hW1_bL0 2 (by decide)) hA_all_ne
      (fun _ a ↦ upperProf Q (a ∘ bL0Collapse) 1)
      (fun _ a t _ ↦ by rw [hupd_U1 2 (by decide) (by decide) a t, show upSlot 1 2 = w3Sub 1 by decide])
      (fun a ha _ ↦ hbase a ha)
    obtain ⟨G₂, hG₂, hv2⟩ := peel_mobius_general (α := K) (R := R) (u_slot := w3Sub 2)
      hMA bL0_e13_uniq_dm (hW1_bL0 3 (by decide)) hG₁
      (fun z₁ a ↦ update (upperProf Q (a ∘ bL0Collapse) 1) (w3Sub 1) z₁)
      (fun z₁ a t _ ↦ by
        rw [hupd_U1 3 (by decide) (by decide) a t, show upSlot 1 3 = w3Sub 2 by decide,
          Function.update_comm (by decide : w3Sub 1 ≠ w3Sub 2)])
      (fun a ha z₁ ↦ hv1 a ha () z₁)
    obtain ⟨G₃, hG₃, hv3⟩ := peel_mobius_general (α := K × K) (R := R) (u_slot := w3Sub 3)
      hMA bL0_e14_uniq_dm (hW1_bL0 4 (by decide)) hG₂
      (fun pz a ↦ update (update (upperProf Q (a ∘ bL0Collapse) 1) (w3Sub 1) pz.1) (w3Sub 2) pz.2)
      (fun pz a t _ ↦ by
        rw [hupd_U1 4 (by decide) (by decide) a t, show upSlot 1 4 = w3Sub 3 by decide,
          Function.update_comm (by decide : w3Sub 2 ≠ w3Sub 3),
          Function.update_comm (by decide : w3Sub 1 ≠ w3Sub 3)])
      (fun a ha pz ↦ hv2 a ha pz.1 pz.2)
    exact ⟨G₃, hG₃, fun a ha z₁ z₂ z₃ ↦ hv3 a ha (z₁, z₂) z₃⟩
  obtain ⟨G₃A, hG₃A, hvA⟩ := hpeelR (topASub Q) (degreeOf_topASub_le_one hMA) hUA
  obtain ⟨G₃B, hG₃B, hvB⟩ := hpeelR (topBSub Q) (degreeOf_topBSub_le_one hMA) hUB
  classical
  let G_fin : MvPolynomial (InitialVertex 4) K := G₃A * G₃B
  have hG_fin : G_fin ≠ 0 := mul_ne_zero hG₃A hG₃B
  obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG_fin
  let S9 : Finset NonTop4 :=
    Finset.univ.filter (fun u : NonTop4 ↦ Cube.weight u.1 ≤ 2 ∧ tripleCollapse u = u)
  let imgS9 : NonTop4 → InitialVertex 4 := fun u ↦ bL0Collapse (upperInitMap 1 u)
  let liftA : InitialVertex 4 → MvPolynomial NonTop4 K := fun w ↦
    if hex : ∃ u ∈ S9, imgS9 u = w then X hex.choose else C (a₀ w)
  let G_sub : MvPolynomial NonTop4 K := MvPolynomial.aeval liftA G_fin
  have hG_sub_ev (g : NonTop4 → K) : eval g G_sub =
      eval (fun w : InitialVertex 4 ↦ if hex : ∃ u ∈ S9, imgS9 u = w then g hex.choose else a₀ w) G_fin := by
    rw [eval_aeval_dm]
    refine congrArg (fun f ↦ eval f G_fin) (funext fun w ↦ by dsimp only [liftA]; split_ifs <;> simp)
  have hG_sub_ne : G_sub ≠ 0 := by
    intro h0
    have he := congrArg (MvPolynomial.eval (fun u : NonTop4 ↦ a₀ (imgS9 u))) h0
    rw [map_zero, hG_sub_ev] at he
    have harg : (fun w : InitialVertex 4 ↦
        if hex : ∃ u ∈ S9, imgS9 u = w then a₀ (imgS9 hex.choose) else a₀ w) = a₀ := by
      funext w; split_ifs with hex
      · rw [hex.choose_spec.2]
      · rfl
    rw [harg] at he; exact ha₀ he
  have huniq_y0 : ∀ u : NonTop4, tripleCollapse u = tripleCollapse (w3Sub 0) ↔ u = w3Sub 0 := by decide
  have hfix_y0 : tripleCollapse (w3Sub 0) = w3Sub 0 := by decide
  have hdeg_tr (R : MvPolynomial NonTop4 K) (hR : R.degreeOf (w3Sub 0) ≤ 1) :
      (rename tripleCollapse R).degreeOf (w3Sub 0) ≤ 1 := by
    have h1 := degreeOf_rename_le_of_unique_preimage tripleCollapse R (w3Sub 0)
      (fun u hu ↦ (huniq_y0 u).mp hu)
    rw [hfix_y0] at h1; exact h1.trans hR
  have hdegA := hdeg_tr (topASub Q) (degreeOf_topASub_le_one hMA (w3Sub 0))
  have hdegB := hdeg_tr (topBSub Q) (degreeOf_topBSub_le_one hMA (w3Sub 0))
  have hW_ren : rename tripleCollapse (wronskianSub Q (w3Sub 0)) =
      pderiv (w3Sub 0) (rename tripleCollapse (topASub Q)) *
        evalZeroVar (w3Sub 0) (rename tripleCollapse (topBSub Q)) -
      evalZeroVar (w3Sub 0) (rename tripleCollapse (topASub Q)) *
        pderiv (w3Sub 0) (rename tripleCollapse (topBSub Q)) := by
    unfold wronskianSub
    have hpdA := pderiv_rename_uniq_dm tripleCollapse (w3Sub 0) huniq_y0 (topASub Q)
    have hpdB := pderiv_rename_uniq_dm tripleCollapse (w3Sub 0) huniq_y0 (topBSub Q)
    rw [hfix_y0] at hpdA hpdB
    rw [map_sub, map_mul, map_mul, ← hpdA, ← hpdB]
    have hlinA := eq_X_mul_pderiv_add_evalZeroVar hdegA
    have hlinB := eq_X_mul_pderiv_add_evalZeroVar hdegB
    linear_combination pderiv (w3Sub 0) (rename tripleCollapse (topASub Q)) * hlinB -
      pderiv (w3Sub 0) (rename tripleCollapse (topBSub Q)) * hlinA
  have hW_triple : rename tripleCollapse (wronskianSub Q (w3Sub 0)) = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_sub_ne fun g hg ↦ ?_
    rw [hG_sub_ev] at hg
    let a : InitialData 4 K := fun w ↦
      if hex : ∃ u ∈ S9, imgS9 u = w then g hex.choose else a₀ w
    have ha_img : ∀ u ∈ S9, a (imgS9 u) = g u := fun u hu ↦ by
      dsimp only [a]; have hex : ∃ v ∈ S9, imgS9 v = imgS9 u := ⟨u, hu, rfl⟩
      rw [dite_eq_left hex]
      have hc := hex.choose_spec
      have hmem1 := Finset.mem_filter.mp hc.1
      have hmem2 := Finset.mem_filter.mp hu
      exact congrArg g (bL0_upper1_inj_triple_dm hex.choose u hmem1.2.1 hmem2.2.1 hmem1.2.2 hmem2.2.2 hc.2)
    have hg' : eval a G₃A * eval a G₃B ≠ 0 := by
      change eval a (G₃A * G₃B) ≠ 0 at hg; rwa [map_mul] at hg
    let z₀ : K := lowerZ Q id (a ∘ bL0Collapse) 0
    have harg : update (update (update (upperProf Q (a ∘ bL0Collapse) 1)
          (w3Sub 1) (g (w3Sub 1))) (w3Sub 2) (g (w3Sub 2))) (w3Sub 3) (g (w3Sub 3)) =
        update g (w3Sub 0) z₀ ∘ tripleCollapse := by
      funext u; dsimp only [Function.comp_apply]
      by_cases hu3 : u = w3Sub 3
      · subst hu3; simp [show tripleCollapse (w3Sub 3) = w3Sub 3 by decide, show w3Sub 3 ≠ w3Sub 0 by decide]
      by_cases hu2 : u = w3Sub 2
      · subst hu2; simp [show tripleCollapse (w3Sub 2) = w3Sub 2 by decide, show w3Sub 2 ≠ w3Sub 0 by decide, show w3Sub 2 ≠ w3Sub 3 by decide]
      by_cases hu1 : u = w3Sub 1
      · subst hu1; simp [show tripleCollapse (w3Sub 1) = w3Sub 1 by decide, show w3Sub 1 ≠ w3Sub 0 by decide, show w3Sub 1 ≠ w3Sub 2 by decide, show w3Sub 1 ≠ w3Sub 3 by decide]
      by_cases hu0 : u = w3Sub 0
      · subst hu0
        rw [update_of_ne (by decide), update_of_ne (by decide), update_of_ne (by decide),
          hfix_y0, update_self, show w3Sub 0 = upSlot 1 0 by decide,
          upperProf_upSlot Q (a ∘ bL0Collapse) (by decide : (0 : Fin 5) ≠ 1)]
      rw [update_of_ne hu3, update_of_ne hu2, update_of_ne hu1]
      have hne0 : tripleCollapse u ≠ w3Sub 0 := fun h0 ↦ hu0 ((huniq_y0 u).mp (by rwa [hfix_y0]))
      rw [update_of_ne hne0]
      have hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 :=
        wt_ins1_lt4_of_ne_w3_dm u hu0 hu1 hu2 hu3
      rw [upperProf_of_lt _ _ _ _ hw]; dsimp only [Function.comp_apply]
      rw [bL0_upper1_le2_fac_dm u hw]
      have hmem : tripleCollapse u ∈ S9 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, tripleCollapse_le2_mem_dm u hu0 hu1 hu2 hu3⟩
      exact ha_img (tripleCollapse u) hmem
    have hA0 := hvA a (left_ne_zero_of_mul hg') (g (w3Sub 1)) (g (w3Sub 2)) (g (w3Sub 3))
    have hB0 := hvB a (right_ne_zero_of_mul hg') (g (w3Sub 1)) (g (w3Sub 2)) (g (w3Sub 3))
    rw [harg, ← eval_rename, eval_update_linear hdegA] at hA0
    rw [harg, ← eval_rename, eval_update_linear hdegB] at hB0
    rw [hW_ren, map_sub, map_mul, map_mul]
    linear_combination
      eval g (pderiv (w3Sub 0) (rename tripleCollapse (topASub Q))) * hB0 -
      eval g (pderiv (w3Sub 0) (rename tripleCollapse (topBSub Q))) * hA0
  apply hW0_s1
  have hc : s1Collapse4 = s1Collapse4 ∘ tripleCollapse :=
    funext fun u ↦ (s1Collapse4_tripleCollapse_dm u).symm
  rw [hc, ← rename_rename, hW_triple, map_zero]

/-- **`s₀`-Aliveness on `Fam0` (`SingData` wrapper):**
For any `SingData Q` with `SingW3SuppEq Q {1}`, `s₀` is alive on `Fam0`. -/
theorem s0_alive_on_fam0_singData [IsAlgClosed K] [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (h : SingData Q) (hSupp : SingW3SuppEq Q {1}) :
    rename s1Collapse4 (wronskianSub Q (w1Sub 0)) ≠ 0 := by
  have hC := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hMA := hC.multiAffine
  have hA_wLow : rename wLowCollapse (topASub Q) ≠ 0 := wLowA_ne_of_allDegAlpha_ne hMA h.hα
  have hA_tp : rename topProfCollapse (topASub Q) ≠ 0 := fun h0 ↦ hA_wLow <| by
    have hc : wLowCollapse = wLowCollapse ∘ topProfCollapse := by
      funext u; revert u; decide
    rw [hc, ← rename_rename, h0, map_zero]
  have hW1_s1 : rename s1Collapse4 (wronskianSub Q (w3Sub 1)) ≠ 0 := by
    have hg1 : clearedGradX Q (lagW3 1) ≠ 0 := (hSupp 1).mpr (by simp)
    have hwLow := wLowWronskian_ne_of_clearedGradX_ne hMA h.hα h.hΔ (w3Sub 1) hg1
    intro h0; apply hwLow
    have hc : wLowCollapse = wLowCollapse ∘ s1Collapse4 := by
      funext u; revert u; decide
    rw [hc, ← rename_rename, h0, map_zero]
  exact s0_alive_on_fam0 hC hA_tp hW1_s1

end S0Aliveness

/-! ## Section 3. Fast Laplace Elimination, All 6 Generic 7×7 Onto Minors, and All 19 Rank-6 Minors -/

section GenericOntoAndNineteenMinors

variable {K : Type*} [CommRing K]

/-- Single-unit-entry row Laplace expansion for fast symbolic determinants. -/
private theorem det_unit_row {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) K)
    (r c : Fin (n + 1)) (hrc : M r c = 1) (hzero : ∀ j : Fin (n + 1), j ≠ c → M r j = 0) :
    M.det = (-1 : K) ^ (r.val + c.val) * (M.submatrix r.succAbove c.succAbove).det := by
  rw [Matrix.det_succ_row M r, Finset.sum_eq_single c]
  · rw [hrc, mul_one]
  · intro j _ hj; rw [hzero j hj, mul_zero, zero_mul]
  · intro hc; exact absurd (Finset.mem_univ c) hc

/-- Eliminate the first 4 direct-coordinate rows (each equal to standard basis vector `e_0, e_1, e_2, e_3`)
of a 7×7 matrix, reducing its determinant directly to its bottom-right 3×3 block! -/
private theorem det_fin7_block_id4 (M : Matrix (Fin 7) (Fin 7) K)
    (h0 : ∀ j : Fin 7, M 0 j = if j = 0 then 1 else 0)
    (h1 : ∀ j : Fin 7, M 1 j = if j = 1 then 1 else 0)
    (h2 : ∀ j : Fin 7, M 2 j = if j = 2 then 1 else 0)
    (h3 : ∀ j : Fin 7, M 3 j = if j = 3 then 1 else 0) :
    M.det =
      M 4 4 * M 5 5 * M 6 6 - M 4 4 * M 5 6 * M 6 5 -
      M 4 5 * M 5 4 * M 6 6 + M 4 5 * M 5 6 * M 6 4 +
      M 4 6 * M 5 4 * M 6 5 - M 4 6 * M 5 5 * M 6 4 := by
  rw [det_unit_row M 0 0 (by simp [h0]) (fun j hj ↦ by simp [h0, hj])]
  rw [det_unit_row _ 0 0 (by simp only [Matrix.submatrix_apply, Fin.succAbove_zero]; exact h1 1)
    (fun j hj ↦ by
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
      change M 1 (Fin.succ j) = 0
      rw [h1]; exact ite_eq_right fun hc ↦ hj (Fin.succ_injective _ hc))]
  rw [det_unit_row _ 0 0 (by simp only [Matrix.submatrix_apply, Fin.succAbove_zero]; exact h2 2)
    (fun j hj ↦ by
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
      change M 2 (Fin.succ (Fin.succ j)) = 0
      rw [h2]; exact ite_eq_right fun hc ↦ hj (Fin.succ_injective _ (Fin.succ_injective _ hc)))]
  rw [det_unit_row _ 0 0 (by simp only [Matrix.submatrix_apply, Fin.succAbove_zero]; exact h3 3)
    (fun j hj ↦ by
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
      change M 3 (Fin.succ (Fin.succ (Fin.succ j))) = 0
      rw [h3]; exact ite_eq_right fun hc ↦
        hj (Fin.succ_injective _ (Fin.succ_injective _ (Fin.succ_injective _ hc))))]
  simp only [Fin.val_zero, add_zero, pow_zero, one_mul]
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
  change M 4 4 * M 5 5 * M 6 6 - M 4 4 * M 5 6 * M 6 5 - M 4 5 * M 5 4 * M 6 6 +
    M 4 5 * M 5 6 * M 6 4 + M 4 6 * M 5 4 * M 6 5 - M 4 6 * M 5 5 * M 6 4 = _
  ring

/-- Reduce a 6×6 matrix whose first 3 rows are `e_0, e_1, e_2` to its bottom-right 3×3 block. -/
private theorem det_fin6_block_id3 (M : Matrix (Fin 6) (Fin 6) K)
    (h0 : ∀ j : Fin 6, M 0 j = if j = 0 then 1 else 0)
    (h1 : ∀ j : Fin 6, M 1 j = if j = 1 then 1 else 0)
    (h2 : ∀ j : Fin 6, M 2 j = if j = 2 then 1 else 0) :
    M.det =
      M 3 3 * M 4 4 * M 5 5 - M 3 3 * M 4 5 * M 5 4 -
      M 3 4 * M 4 3 * M 5 5 + M 3 4 * M 4 5 * M 5 3 +
      M 3 5 * M 4 3 * M 5 4 - M 3 5 * M 4 4 * M 5 3 := by
  rw [det_unit_row M 0 0 (by simp [h0]) (fun j hj ↦ by simp [h0, hj])]
  rw [det_unit_row _ 0 0 (by simp only [Matrix.submatrix_apply, Fin.succAbove_zero]; exact h1 1)
    (fun j hj ↦ by
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
      change M 1 (Fin.succ j) = 0
      rw [h1]; exact ite_eq_right fun hc ↦ hj (Fin.succ_injective _ hc))]
  rw [det_unit_row _ 0 0 (by simp only [Matrix.submatrix_apply, Fin.succAbove_zero]; exact h2 2)
    (fun j hj ↦ by
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
      change M 2 (Fin.succ (Fin.succ j)) = 0
      rw [h2]; exact ite_eq_right fun hc ↦ hj (Fin.succ_injective _ (Fin.succ_injective _ hc)))]
  simp only [Fin.val_zero, add_zero, pow_zero, one_mul]
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
  change M 3 3 * M 4 4 * M 5 5 - M 3 3 * M 4 5 * M 5 4 - M 3 4 * M 4 3 * M 5 5 +
    M 3 4 * M 4 5 * M 5 3 + M 3 5 * M 4 3 * M 5 4 - M 3 5 * M 4 4 * M 5 3 = _
  ring

/-- Reduce a 6×6 matrix whose first 4 rows are `e_0, e_1, e_2, e_3` to its bottom-right 2×2 block. -/
private theorem det_fin6_block_id4 (M : Matrix (Fin 6) (Fin 6) K)
    (h0 : ∀ j : Fin 6, M 0 j = if j = 0 then 1 else 0)
    (h1 : ∀ j : Fin 6, M 1 j = if j = 1 then 1 else 0)
    (h2 : ∀ j : Fin 6, M 2 j = if j = 2 then 1 else 0)
    (h3 : ∀ j : Fin 6, M 3 j = if j = 3 then 1 else 0) :
    M.det = M 4 4 * M 5 5 - M 4 5 * M 5 4 := by
  rw [det_unit_row M 0 0 (by simp [h0]) (fun j hj ↦ by simp [h0, hj])]
  rw [det_unit_row _ 0 0 (by simp only [Matrix.submatrix_apply, Fin.succAbove_zero]; exact h1 1)
    (fun j hj ↦ by
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
      change M 1 (Fin.succ j) = 0
      rw [h1]; exact ite_eq_right fun hc ↦ hj (Fin.succ_injective _ hc))]
  rw [det_unit_row _ 0 0 (by simp only [Matrix.submatrix_apply, Fin.succAbove_zero]; exact h2 2)
    (fun j hj ↦ by
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
      change M 2 (Fin.succ (Fin.succ j)) = 0
      rw [h2]; exact ite_eq_right fun hc ↦ hj (Fin.succ_injective _ (Fin.succ_injective _ hc)))]
  rw [det_unit_row _ 0 0 (by simp only [Matrix.submatrix_apply, Fin.succAbove_zero]; exact h3 3)
    (fun j hj ↦ by
      simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
      change M 3 (Fin.succ (Fin.succ (Fin.succ j))) = 0
      rw [h3]; exact ite_eq_right fun hc ↦
        hj (Fin.succ_injective _ (Fin.succ_injective _ (Fin.succ_injective _ hc))))]
  simp only [Fin.val_zero, add_zero, pow_zero, one_mul]
  rw [Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, Fin.succAbove_zero]
  rfl

/-! ### 3.1 All 6 Generic 7×7 Onto Minors (Optional Derivatives Fully Retained) -/

/-- **Generic onto minor (Face 1):** Face 1 is ALWAYS generically dominant onto `Fam0`
(`det = -d₂(l₁) d₃(l₁) d₄(l₁)`, columns `[y₀₁, y₀₁₂, y₀₁₃, y₀₁₄, y₀₂₃, y₀₂₄, y₀₃₄]`). -/
theorem generic_onto_face1 (d : Fin 4 → Fin 7 → K) :
    ((genericJac d 0).submatrix id ![1, 5, 6, 7, 8, 9, 10]).det =
      -(d 1 4 * d 2 4 * d 3 4) := by
  rw [det_fin7_block_id4]
  · change 0 * d 2 4 * 0 - 0 * 0 * 0 - 0 * 0 * 0 + 0 * 0 * d 3 4 +
      d 1 4 * 0 * 0 - d 1 4 * d 2 4 * d 3 4 = _; ring
  all_goals intro j; fin_cases j <;> rfl

/-- **Generic onto minor (Face 2, `l₂` alive):**
`det = -d₁(s₀) d₃(l₂) d₄(l₂)` (columns `[y₀₂, y₀₁₂, y₀₂₃, y₀₂₄, y₀, y₀₁₃, y₀₁₄]`). -/
theorem generic_onto_face2_of_l2 (d : Fin 4 → Fin 7 → K) :
    ((genericJac d 1).submatrix id ![2, 5, 8, 9, 0, 6, 7]).det =
      -(d 0 0 * d 2 5 * d 3 5) := by
  rw [det_fin7_block_id4]
  · change d 0 0 * 0 * 0 - d 0 0 * d 2 5 * d 3 5 - 0 * d 2 0 * 0 + 0 * d 2 5 * d 3 0 +
      0 * d 2 0 * d 3 5 - 0 * 0 * d 3 0 = _; ring
  all_goals intro j; fin_cases j <;> rfl

/-- **Generic onto minor (Face 3, `l₂` alive):**
`det = -d₁(l₂) d₂(l₂) d₄(s₀)` (columns `[y₀₃, y₀₁₃, y₀₂₃, y₀₃₄, y₀, y₀₁₄, y₀₂₄]`). -/
theorem generic_onto_face3_of_l2 (d : Fin 4 → Fin 7 → K) :
    ((genericJac d 2).submatrix id ![3, 6, 8, 10, 0, 7, 9]).det =
      -(d 0 5 * d 1 5 * d 3 0) := by
  rw [det_fin7_block_id4]
  · change d 0 0 * d 1 5 * 0 - d 0 0 * 0 * 0 - 0 * d 1 0 * 0 + 0 * 0 * d 3 0 +
      d 0 5 * d 1 0 * 0 - d 0 5 * d 1 5 * d 3 0 = _; ring
  all_goals intro j; fin_cases j <;> rfl

/-- **Generic onto minor (Face 4, `l₃` alive):**
`det = -d₁(s₀) d₂(l₃) d₃(l₃)` (columns `[y₀₄, y₀₁₄, y₀₂₄, y₀₃₄, y₀, y₀₁₂, y₀₁₃]`). -/
theorem generic_onto_face4_of_l3 (d : Fin 4 → Fin 7 → K) :
    ((genericJac d 3).submatrix id ![4, 7, 9, 10, 0, 5, 6]).det =
      -(d 0 0 * d 1 6 * d 2 6) := by
  rw [det_fin7_block_id4]
  · change d 0 0 * 0 * 0 - d 0 0 * d 1 6 * d 2 6 - 0 * d 1 0 * 0 + 0 * d 1 6 * d 2 0 +
      0 * d 1 0 * d 2 6 - 0 * 0 * d 2 0 = _; ring
  all_goals intro j; fin_cases j <;> rfl

/-- **Generic onto minor (Face 3, `l₃` and `w₀₁` alive):**
`det = d₁(s₀) d₂(w₀₁) d₄(l₃)` (columns `[y₀₃, y₀₁₃, y₀₂₃, y₀₃₄, y₀, y₀₁, y₀₁₂]`). -/
theorem generic_onto_face3_of_l3_w01 (d : Fin 4 → Fin 7 → K) :
    ((genericJac d 2).submatrix id ![3, 6, 8, 10, 0, 1, 5]).det =
      d 0 0 * d 1 1 * d 3 6 := by
  rw [det_fin7_block_id4]
  · change d 0 0 * d 1 1 * d 3 6 - d 0 0 * 0 * d 3 1 - 0 * d 1 0 * d 3 6 + 0 * 0 * d 3 0 +
      0 * d 1 0 * d 3 1 - 0 * d 1 1 * d 3 0 = _; ring
  all_goals intro j; fin_cases j <;> rfl

/-- **Generic onto minor (Face 2, `l₃` and `w₀₃` alive):**
`det = d₁(l₁) d₃(s₀) d₄(w₀₃)` (columns `[y₀₂, y₀₁₂, y₀₂₃, y₀₂₄, y₀, y₀₃, y₀₃₄]`). -/
theorem generic_onto_face2_of_l3_w03 (d : Fin 4 → Fin 7 → K) :
    ((genericJac d 1).submatrix id ![2, 5, 8, 9, 0, 3, 10]).det =
      d 0 4 * d 2 0 * d 3 3 := by
  rw [det_fin7_block_id4]
  · change d 0 0 * 0 * 0 - d 0 0 * 0 * d 3 3 - d 0 2 * d 2 0 * 0 + d 0 2 * 0 * d 3 0 +
      d 0 4 * d 2 0 * d 3 3 - d 0 4 * 0 * d 3 0 = _; ring
  all_goals intro j; fin_cases j <;> rfl

/-! ### 3.2 All 19 Rank-6 Row-Deletion Minors (`02_ranks.log`) -/

/-! #### Group 1: `DF-3` (`l₂ = w₀₁ = 0`, `d₂(w₀₃) d₁(s₀) = d₁(w₀₃) d₂(s₀)`, optional `w₀₂, w₀₃` retained) -/

theorem df3_minor_del_w01 (d : Fin 4 → Fin 7 → K) (hl2 : ∀ m, d m 5 = 0) :
    ((genericJac d 2).submatrix (Fin.succAbove 1) ![3, 8, 10, 0, 5, 6]).det =
      -(d 0 0 * d 1 6 * d 3 6) := by
  rw [det_fin6_block_id3]
  · change d 0 0 * 0 * d 3 5 - d 0 0 * d 1 6 * d 3 6 - 0 * d 1 0 * d 3 5 + 0 * d 1 6 * d 3 0 +
      0 * d 1 0 * d 3 6 - 0 * 0 * d 3 0 = _
    rw [hl2]; ring
  all_goals intro j; fin_cases j <;> rfl

theorem df3_minor_del_w02 (d : Fin 4 → Fin 7 → K) :
    ((genericJac d 2).submatrix (Fin.succAbove 2) ![3, 6, 10, 0, 5, 8]).det =
      d 0 6 * d 1 0 * d 3 6 := by
  rw [det_fin6_block_id3]
  · change d 0 0 * 0 * d 3 4 - d 0 0 * 0 * d 3 6 - 0 * d 1 0 * d 3 4 + 0 * 0 * d 3 0 +
      d 0 6 * d 1 0 * d 3 6 - d 0 6 * 0 * d 3 0 = _; ring
  all_goals intro j; fin_cases j <;> rfl

theorem df3_minor_del_l1 (d : Fin 4 → Fin 7 → K) :
    ((genericJac d 2).submatrix (Fin.succAbove 4) ![3, 6, 8, 10, 0, 5]).det =
      d 1 0 * d 3 6 := by
  rw [det_fin6_block_id4]
  · change d 1 0 * d 3 6 - 0 * d 3 0 = _; ring
  all_goals intro j; fin_cases j <;> rfl

theorem df3_minor_del_l2 (d : Fin 4 → Fin 7 → K) :
    ((genericJac d 2).submatrix (Fin.succAbove 5) ![3, 6, 8, 10, 0, 5]).det =
      d 0 0 * d 3 6 := by
  rw [det_fin6_block_id4]
  · change d 0 0 * d 3 6 - 0 * d 3 0 = _; ring
  all_goals intro j; fin_cases j <;> rfl

/-- Exact conormal of `DF-3` (cleared by `d 0 0`). -/
theorem df3_conormal (d : Fin 4 → Fin 7 → K)
    (hl2 : ∀ m, d m 5 = 0) (hw01 : ∀ m, d m 1 = 0)
    (hrel : d 1 3 * d 0 0 = d 0 3 * d 1 0) :
    let v : Fin 7 → K :=
      ![-(d 0 0 * d 1 2 - d 0 2 * d 1 0),
        -(d 0 0 * d 1 6),
        d 0 6 * d 1 0,
        d 0 4 * d 1 0 - d 0 0 * d 1 4,
        -d 1 0,
        d 0 0,
        0]
    ∀ j : Fin 11, ∑ i : Fin 7, v i * genericJac d 2 i j = 0 := by
  intro v j
  rw [Fin.sum_univ_seven]
  fin_cases j <;> dsimp [v, genericJac, upDirectIdx, upSolveFace, lowVarSlot] <;>
    (try simp only [hl2, hw01]) <;> (first | (ring; done) | linear_combination hrel)

/-! #### Group 2: `DF-2` (`l₂ = w₀₃ = 0`, `d₄(w₀₁) d₃(s₀) = d₃(w₀₁) d₄(s₀)`, optional `w₀₁, w₀₂` retained) -/

theorem df2_minor_del_w02 (d : Fin 4 → Fin 7 → K) :
    ((genericJac d 1).submatrix (Fin.succAbove 2) ![2, 5, 9, 0, 8, 10]).det =
      d 0 4 * d 2 0 * d 3 4 := by
  rw [det_fin6_block_id3]
  · change d 0 0 * 0 * 0 - d 0 0 * 0 * d 3 4 - d 0 6 * d 2 0 * 0 + d 0 6 * 0 * d 3 0 +
      d 0 4 * d 2 0 * d 3 4 - d 0 4 * 0 * d 3 0 = _; ring
  all_goals intro j; fin_cases j <;> rfl

theorem df2_minor_del_w03 (d : Fin 4 → Fin 7 → K) :
    ((genericJac d 1).submatrix (Fin.succAbove 3) ![2, 5, 8, 0, 9, 10]).det =
      -(d 0 4 * d 2 4 * d 3 0) := by
  rw [det_fin6_block_id3]
  · change d 0 0 * d 2 4 * 0 - d 0 0 * 0 * 0 - d 0 5 * d 2 0 * 0 + d 0 5 * 0 * d 3 0 +
      d 0 4 * d 2 0 * 0 - d 0 4 * d 2 4 * d 3 0 = _; ring
  all_goals intro j; fin_cases j <;> rfl

theorem df2_minor_del_l2 (d : Fin 4 → Fin 7 → K) :
    ((genericJac d 1).submatrix (Fin.succAbove 5) ![2, 5, 8, 9, 0, 10]).det =
      -(d 0 4 * d 3 0) := by
  rw [det_fin6_block_id4]
  · change d 0 0 * 0 - d 0 4 * d 3 0 = _; ring
  all_goals intro j; fin_cases j <;> rfl

theorem df2_minor_del_l3 (d : Fin 4 → Fin 7 → K) :
    ((genericJac d 1).submatrix (Fin.succAbove 6) ![2, 5, 8, 9, 0, 10]).det =
      -(d 0 4 * d 2 0) := by
  rw [det_fin6_block_id4]
  · change d 0 0 * 0 - d 0 4 * d 2 0 = _; ring
  all_goals intro j; fin_cases j <;> rfl

/-- Exact conormal of `DF-2` (cleared by `d 2 0`). -/
theorem df2_conormal (d : Fin 4 → Fin 7 → K)
    (hl2 : ∀ m, d m 5 = 0) (hw03 : ∀ m, d m 3 = 0)
    (hrel : d 3 1 * d 2 0 = d 2 1 * d 3 0) :
    let v : Fin 7 → K :=
      ![-(d 2 0 * d 3 2 - d 2 2 * d 3 0),
        d 2 6 * d 3 0 - d 2 0 * d 3 6,
        -(d 2 0 * d 3 4),
        d 2 4 * d 3 0,
        0,
        -d 3 0,
        d 2 0]
    ∀ j : Fin 11, ∑ i : Fin 7, v i * genericJac d 1 i j = 0 := by
  intro v j
  rw [Fin.sum_univ_seven]
  fin_cases j <;> dsimp [v, genericJac, upDirectIdx, upSolveFace, lowVarSlot] <;>
    (try simp only [hl2, hw03]) <;> (first | (ring; done) | linear_combination hrel)

/-! #### Group 3: `DF-4 (3a)` (`l₃ = w₀₁ = 0`, `d₂(w₀₂) d₁(s₀) = d₁(w₀₂) d₂(s₀)`, optional `w₀₂, w₀₃` retained) -/

theorem df4a_minor_del_w01 (d : Fin 4 → Fin 7 → K) (hw01 : ∀ m, d m 1 = 0) :
    ((genericJac d 3).submatrix (Fin.succAbove 1) ![4, 9, 10, 0, 2, 7]).det =
      -(d 0 0 * d 1 5 * d 2 2) := by
  rw [det_fin6_block_id3]
  · change d 0 0 * 0 * d 2 5 - d 0 0 * d 1 5 * d 2 2 - d 0 1 * d 1 0 * d 2 5 +
      d 0 1 * d 1 5 * d 2 0 + 0 * d 1 0 * d 2 2 - 0 * 0 * d 2 0 = _
    rw [hw01]; ring
  all_goals intro j; fin_cases j <;> rfl

theorem df4a_minor_del_w02 (d : Fin 4 → Fin 7 → K) (hw01 : ∀ m, d m 1 = 0) :
    ((genericJac d 3).submatrix (Fin.succAbove 2) ![4, 7, 10, 0, 2, 9]).det =
      d 0 5 * d 1 0 * d 2 2 := by
  rw [det_fin6_block_id3]
  · change d 0 0 * 0 * d 2 4 - d 0 0 * 0 * d 2 2 - d 0 1 * d 1 0 * d 2 4 +
      d 0 1 * 0 * d 2 0 + d 0 5 * d 1 0 * d 2 2 - d 0 5 * 0 * d 2 0 = _
    rw [hw01]; ring
  all_goals intro j; fin_cases j <;> rfl

theorem df4a_minor_del_l1 (d : Fin 4 → Fin 7 → K) :
    ((genericJac d 3).submatrix (Fin.succAbove 4) ![4, 7, 9, 10, 0, 2]).det =
      d 1 0 * d 2 2 := by
  rw [det_fin6_block_id4]
  · change d 1 0 * d 2 2 - 0 * d 2 0 = _; ring
  all_goals intro j; fin_cases j <;> rfl

theorem df4a_minor_del_l2 (d : Fin 4 → Fin 7 → K) (hw01 : ∀ m, d m 1 = 0) :
    ((genericJac d 3).submatrix (Fin.succAbove 5) ![4, 7, 9, 10, 0, 2]).det =
      d 0 0 * d 2 2 := by
  rw [det_fin6_block_id4]
  · change d 0 0 * d 2 2 - d 0 1 * d 2 0 = _; rw [hw01]; ring
  all_goals intro j; fin_cases j <;> rfl

/-- Exact conormal of `DF-4 (3a)` (cleared by `d 0 0`). -/
theorem df4a_conormal (d : Fin 4 → Fin 7 → K)
    (hl3 : ∀ m, d m 6 = 0) (hw01 : ∀ m, d m 1 = 0)
    (hrel : d 1 2 * d 0 0 = d 0 2 * d 1 0) :
    let v : Fin 7 → K :=
      ![-(d 0 0 * d 1 3 - d 0 3 * d 1 0),
        -(d 0 0 * d 1 5),
        d 0 5 * d 1 0,
        d 0 4 * d 1 0 - d 0 0 * d 1 4,
        -d 1 0,
        d 0 0,
        0]
    ∀ j : Fin 11, ∑ i : Fin 7, v i * genericJac d 3 i j = 0 := by
  intro v j
  rw [Fin.sum_univ_seven]
  fin_cases j <;> dsimp [v, genericJac, upDirectIdx, upSolveFace, lowVarSlot] <;>
    (try simp only [hl3, hw01]) <;> (first | (ring; done) | linear_combination hrel)

/-! #### Group 4: `DF-4 (3b)` (`l₃ = w₀₂ = 0`, `d₃(w₀₁) d₂(s₀) = d₂(w₀₁) d₃(s₀)`, optional `w₀₁, w₀₃` retained) -/

theorem df4b_minor_del_w02 (d : Fin 4 → Fin 7 → K)
    (hrel : d 2 1 * d 1 0 = d 1 1 * d 2 0) :
    ((genericJac d 3).submatrix (Fin.succAbove 2) ![4, 7, 10, 0, 1, 9]).det =
      d 0 0 * d 1 1 * d 2 4 := by
  rw [det_fin6_block_id3]
  · change d 0 0 * d 1 1 * d 2 4 - d 0 0 * 0 * d 2 1 - 0 * d 1 0 * d 2 4 +
      0 * 0 * d 2 0 + d 0 5 * d 1 0 * d 2 1 - d 0 5 * d 1 1 * d 2 0 = _
    linear_combination d 0 5 * hrel
  all_goals intro j; fin_cases j <;> rfl

theorem df4b_minor_del_w03 (d : Fin 4 → Fin 7 → K)
    (hrel : d 2 1 * d 1 0 = d 1 1 * d 2 0) :
    d 1 0 * ((genericJac d 3).submatrix (Fin.succAbove 3) ![4, 7, 9, 0, 1, 10]).det =
      -(d 0 0 * d 1 4 * d 1 1 * d 2 0) := by
  rw [det_fin6_block_id3]
  · change d 1 0 * (d 0 0 * d 1 1 * 0 - d 0 0 * d 1 4 * d 2 1 - 0 * d 1 0 * 0 +
      0 * d 1 4 * d 2 0 + d 0 4 * d 1 0 * d 2 1 - d 0 4 * d 1 1 * d 2 0) = _
    linear_combination (d 0 4 * d 1 0 - d 0 0 * d 1 4) * hrel
  all_goals intro j; fin_cases j <;> rfl

theorem df4b_minor_del_l2 (d : Fin 4 → Fin 7 → K)
    (hrel : d 2 1 * d 1 0 = d 1 1 * d 2 0) :
    d 1 0 * ((genericJac d 3).submatrix (Fin.succAbove 5) ![4, 7, 9, 10, 0, 1]).det =
      d 0 0 * d 1 1 * d 2 0 := by
  rw [det_fin6_block_id4]
  · change d 1 0 * (d 0 0 * d 2 1 - 0 * d 2 0) = _
    linear_combination d 0 0 * hrel
  all_goals intro j; fin_cases j <;> rfl

theorem df4b_minor_del_l3 (d : Fin 4 → Fin 7 → K) :
    ((genericJac d 3).submatrix (Fin.succAbove 6) ![4, 7, 9, 10, 0, 1]).det =
      d 0 0 * d 1 1 := by
  rw [det_fin6_block_id4]
  · change d 0 0 * d 1 1 - 0 * d 1 0 = _; ring
  all_goals intro j; fin_cases j <;> rfl

/-- Exact conormal of `DF-4 (3b)` (cleared by `d 1 0`). -/
theorem df4b_conormal (d : Fin 4 → Fin 7 → K)
    (hl3 : ∀ m, d m 6 = 0) (hw02 : ∀ m, d m 2 = 0)
    (hrel : d 2 1 * d 1 0 = d 1 1 * d 2 0) :
    let v : Fin 7 → K :=
      ![-(d 1 0 * d 2 3 - d 1 3 * d 2 0),
        d 1 5 * d 2 0 - d 1 0 * d 2 5,
        -(d 1 0 * d 2 4),
        d 1 4 * d 2 0,
        0,
        -d 2 0,
        d 1 0]
    ∀ j : Fin 11, ∑ i : Fin 7, v i * genericJac d 3 i j = 0 := by
  intro v j
  rw [Fin.sum_univ_seven]
  fin_cases j <;> dsimp [v, genericJac, upDirectIdx, upSolveFace, lowVarSlot] <;>
    (try simp only [hl3, hw02]) <;> (first | (ring; done) | linear_combination hrel)

/-! #### Group 5: `DF-4 (3c)` (`l₃ = 0`, `w₀₁, w₀₂` alive — exhaustive 3×4 rank-defect chart + 3 minors!) -/

/-- **Exhaustive 3×4 Rank-Defect Chart (`DF-4 (3c)`):**
Over any field `K`, if the 3×4 block `[[a, 0, b, c], [d, e, 0, f], [g, h, i, 0]]` has all four
3×3 minors equal to zero and `a, b, c, d, e, g, h, i ≠ 0` (all forced by alive `s₀, w₀₁, w₀₂`),
then normalizing by `a, d, g` yields unique `B, C, E, t : K` with `B, C, E, t, 1 - t ≠ 0` such that:
`b = a B`, `c = a C`, `e = d E`, `f = -d t C / (1 - t)`, `h = g (1 - t) E`, `i = g t B`! -/
theorem df4c_rank_defect_chart {F : Type*} [Field F]
    {a b c d e f g h i : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hg : g ≠ 0) (hh : h ≠ 0) (hi : i ≠ 0)
    (hm0 : a * e * i + b * d * h - b * e * g = 0)
    (hm1 : -a * f * h + c * d * h - c * e * g = 0) :
    ∃ B C E t : F, B ≠ 0 ∧ C ≠ 0 ∧ E ≠ 0 ∧ t ≠ 0 ∧ 1 - t ≠ 0 ∧
      b = a * B ∧ c = a * C ∧ e = d * E ∧
      f * (1 - t) = -(d * t * C) ∧ h = g * (1 - t) * E ∧ i = g * t * B := by
  let B : F := b / a
  let C : F := c / a
  let E : F := e / d
  let t : F := 1 - h / (g * E)
  have hB : B ≠ 0 := div_ne_zero hb ha
  have hC : C ≠ 0 := div_ne_zero hc ha
  have hE : E ≠ 0 := div_ne_zero he hd
  have h1mt : 1 - t ≠ 0 := by
    change 1 - (1 - h / (g * E)) ≠ 0; rw [sub_sub_cancel]; exact div_ne_zero hh (mul_ne_zero hg hE)
  have ht_eq : t = (e * g - d * h) / (e * g) := by
    dsimp only [t, E]; field_simp [hd, he, hg]
  have hgtB : i = g * t * B := by
    rw [ht_eq]; dsimp only [B]
    field_simp [ha, he, hg]; linear_combination hm0
  have ht_ne : t ≠ 0 := fun ht0 ↦ hi (by rw [hgtB, ht0, mul_zero, zero_mul])
  refine ⟨B, C, E, t, hB, hC, hE, ht_ne, h1mt, ?_, ?_, ?_, ?_, ?_, hgtB⟩
  · dsimp only [B]; field_simp [ha]
  · dsimp only [C]; field_simp [ha]
  · dsimp only [E]; field_simp [hd]
  · rw [ht_eq]; dsimp only [C]; field_simp [ha, hd, he, hg, hh]
    linear_combination -d * hm1
  · dsimp only [t, E]; field_simp [hd, he, hg]; ring

/-- **DF-4 (3c) Minor 1 (delete `l₁`):** `det = -E · d₂(s₀) · d₃(s₀) · t`. -/
theorem df4c_minor_del_l1 (d : Fin 4 → Fin 7 → K) (E t : K)
    (hd11 : d 1 1 = d 1 0 * E) (hd21 : d 2 1 = d 2 0 * (1 - t) * E) :
    ((genericJac d 3).submatrix (Fin.succAbove 4) ![4, 7, 9, 10, 0, 1]).det =
      -(d 1 0 * d 2 0 * E * t) := by
  rw [det_fin6_block_id4]
  · change d 1 0 * d 2 1 - d 1 1 * d 2 0 = _
    rw [hd11, hd21]; ring
  all_goals intro j; fin_cases j <;> rfl

/-- **DF-4 (3c) Minor 2 (delete `l₂`):** `det = d₁(s₀) · d₃(s₀) · E · (1 - t)`. -/
theorem df4c_minor_del_l2 (d : Fin 4 → Fin 7 → K) (E t : K)
    (hd21 : d 2 1 = d 2 0 * (1 - t) * E) :
    ((genericJac d 3).submatrix (Fin.succAbove 5) ![4, 7, 9, 10, 0, 1]).det =
      d 0 0 * d 2 0 * E * (1 - t) := by
  rw [det_fin6_block_id4]
  · change d 0 0 * d 2 1 - 0 * d 2 0 = _
    rw [hd21]; ring
  all_goals intro j; fin_cases j <;> rfl

/-- **DF-4 (3c) Minor 3 (delete `l₃`):** `det = d₁(s₀) · d₂(s₀) · E`. -/
theorem df4c_minor_del_l3 (d : Fin 4 → Fin 7 → K) (E : K)
    (hd11 : d 1 1 = d 1 0 * E) :
    ((genericJac d 3).submatrix (Fin.succAbove 6) ![4, 7, 9, 10, 0, 1]).det =
      d 0 0 * d 1 0 * E := by
  rw [det_fin6_block_id4]
  · change d 0 0 * d 1 1 - 0 * d 1 0 = _
    rw [hd11]; ring
  all_goals intro j; fin_cases j <;> rfl

/-- Exact conormal of `DF-4 (3c)` (cleared by `d 0 0 * d 1 0 * (1 - t)`). -/
theorem df4c_conormal (d : Fin 4 → Fin 7 → K) (B C E t : K)
    (hl3 : ∀ m, d m 6 = 0)
    (hd01 : d 0 1 = d 0 0 * B) (hd02 : d 0 2 = d 0 0 * C)
    (hd11 : d 1 1 = d 1 0 * E) (hd12 : d 1 2 * (1 - t) = -(d 1 0 * t * C))
    (hd21 : d 2 1 = d 2 0 * (1 - t) * E) (hd22 : d 2 2 = d 2 0 * t * B) :
    let v : Fin 7 → K :=
      ![(1 - t) * (-(d 0 0 * d 1 0 * d 2 3 + d 0 0 * d 1 3 * d 2 0 * t -
            d 0 0 * d 1 3 * d 2 0 - d 0 3 * d 1 0 * d 2 0 * t)),
        (1 - t) * (-(d 0 0 * (d 1 5 * d 2 0 * t - d 1 5 * d 2 0 + d 1 0 * d 2 5))),
        (1 - t) * (d 1 0 * (d 0 5 * d 2 0 * t - d 0 0 * d 2 4)),
        (1 - t) * (d 2 0 * (d 0 4 * d 1 0 * t - d 0 0 * d 1 4 * t + d 0 0 * d 1 4)),
        (1 - t) * (-(d 1 0 * d 2 0 * t)),
        (1 - t) * (d 0 0 * d 2 0 * (t - 1)),
        (1 - t) * (d 0 0 * d 1 0)]
    ∀ j : Fin 11, ∑ i : Fin 7, v i * genericJac d 3 i j = 0 := by
  intro v j
  rw [Fin.sum_univ_seven]
  fin_cases j <;> dsimp [v, genericJac, upDirectIdx, upSolveFace, lowVarSlot] <;>
    (try simp only [hl3, hd01, hd02, hd11, hd21, hd22]) <;>
    (first | (ring; done) | linear_combination (d 0 0 * d 2 0 * (t - 1)) * hd12)

/-! ### 3.3 Projected Surjectivity Minors & `w01`/`cancel` Swap-Locus Exactness (`08_remaining_checks.log`) -/

/-- On `p = 0` (`core` and `w02`, arbitrary `q`), `J₄` projects surjectively onto `(l₁, l₃)` (rank 2). -/
theorem stratumJac_p0_face4_proj_l1_l3 (q : K) :
    ((stratumJac 0 q 3).submatrix ![4, 6] ![10, 9]).det = 1 := by
  rw [Matrix.det_fin_two]
  dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot]
  ring

/-- On `p = 0` (`core` and `w02`, arbitrary `q`), `J₄` projects surjectively onto `(s₀, w₀₃, l₃)` (rank 3). -/
theorem stratumJac_p0_face4_proj_s0_w03_l3 (q : K) :
    ((stratumJac 0 q 3).submatrix ![0, 3, 6] ![4, 10, 9]).det = 1 := by
  rw [Matrix.det_fin_three]
  dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot]
  ring

/-- On `p = 0` (`core` and `w02`, arbitrary `q`), `J₄` projects surjectively onto `(s₀, w₀₁, l₁)` (rank 3). -/
theorem stratumJac_p0_face4_proj_s0_w01_l1 (q : K) :
    ((stratumJac 0 q 3).submatrix ![0, 1, 4] ![4, 7, 10]).det = 1 := by
  rw [Matrix.det_fin_three]
  dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot]
  ring

/-- On `p = 0` (`core` and `w02`, arbitrary `q`), `J₃` projects surjectively onto `(s₀, w₀₃)` (rank 2). -/
theorem stratumJac_p0_face3_proj_s0_w03 (q : K) :
    ((stratumJac 0 q 2).submatrix ![0, 3] ![3, 10]).det = 1 := by
  rw [Matrix.det_fin_two]
  dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot]
  ring

/-- On `p = 0` (`core` and `w02`, arbitrary `q`), `J₃` projects surjectively onto `(s₀, w₀₁, l₁)` (rank 3). -/
theorem stratumJac_p0_face3_proj_s0_w01_l1 (q : K) :
    ((stratumJac 0 q 2).submatrix ![0, 1, 4] ![3, 6, 10]).det = 1 := by
  rw [Matrix.det_fin_three]
  dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot]
  ring

/-- On `p = 0` (`core` and `w02`, arbitrary `q`), `J₃` projects surjectively onto `(s₀, w₀₁, w₀₂, w₀₃)` (rank 4). -/
theorem stratumJac_p0_face3_proj_direct4 (q : K) :
    ((stratumJac 0 q 2).submatrix ![0, 1, 2, 3] ![3, 6, 8, 10]).det = 1 := by
  rw [det_unit_row _ 0 0 rfl (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | rfl)]
  rw [det_unit_row _ 0 0 rfl (fun j hj ↦ by fin_cases j <;> first | exact absurd rfl hj | rfl)]
  simp only [Fin.val_zero, add_zero, pow_zero, one_mul]
  rw [Matrix.det_fin_two]
  change (1 : K) * 1 - 0 * 0 = 1; ring

/-- On `w01` (`p = 1, q = 0`) and `cancel` (`p = -1, q = 1`), `J₃` and `J₄` project surjectively onto
the 4-element basis `(w₀₁, l₂, l₃, l₁ - p s₀)` of `W(1, 2)` (rank 4)! -/
theorem stratumJac_pne_W12_proj_face3 (p q : K) :
    let W : Matrix (Fin 4) (Fin 7) K :=
      Matrix.of ![![0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0],
                  ![0, 0, 0, 0, 0, 0, 1], ![-p, 0, 0, 0, 1, 0, 0]]
    ((W * stratumJac p q 2).submatrix id ![6, 10, 8, 3]).det = -p := by
  intro W
  have hWmul : ∀ (r : Fin 4) (c : Fin 11),
      (W * stratumJac p q 2) r c = ∑ i : Fin 7, W r i * stratumJac p q 2 i c := fun _ _ ↦ rfl
  rw [det_unit_row _ 0 0
    (by simp only [Matrix.submatrix_apply, id, hWmul, Fin.sum_univ_seven]; dsimp [W, stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot]; ring)
    (fun j hj ↦ by
      fin_cases j
      · exact absurd rfl hj
      all_goals
        simp only [Matrix.submatrix_apply, id, hWmul, Fin.sum_univ_seven]
        dsimp [W, stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot]; ring)]
  simp only [Fin.val_zero, add_zero, pow_zero, one_mul]
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, Fin.succAbove_zero, id, hWmul, Fin.sum_univ_seven]
  dsimp [W, stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

theorem stratumJac_pne_W12_proj_face4 (p q : K) :
    let W : Matrix (Fin 4) (Fin 7) K :=
      Matrix.of ![![0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0],
                  ![0, 0, 0, 0, 0, 0, 1], ![-p, 0, 0, 0, 1, 0, 0]]
    ((W * stratumJac p q 3).submatrix id ![7, 10, 9, 4]).det = -p := by
  intro W
  have hWmul : ∀ (r : Fin 4) (c : Fin 11),
      (W * stratumJac p q 3) r c = ∑ i : Fin 7, W r i * stratumJac p q 3 i c := fun _ _ ↦ rfl
  rw [det_unit_row _ 0 0
    (by simp only [Matrix.submatrix_apply, id, hWmul, Fin.sum_univ_seven]; dsimp [W, stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot]; ring)
    (fun j hj ↦ by
      fin_cases j
      · exact absurd rfl hj
      all_goals
        simp only [Matrix.submatrix_apply, id, hWmul, Fin.sum_univ_seven]
        dsimp [W, stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot]; ring)]
  simp only [Fin.val_zero, add_zero, pow_zero, one_mul]
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, Fin.succAbove_zero, id, hWmul, Fin.sum_univ_seven]
  dsimp [W, stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
  ring

/-- Exact adjacent-swap map `y₀₂ ↦ y₀₁, y₀₂₃ ↦ y₀₁₃, y₀₂₄ ↦ y₀₁₄` on `Fin 11`:
on this locus, `L₁ = L₂` identically and `UP₁ = UP₂` identically (up to `z₂ = z₁`)! -/
def n12SwapMap : Fin 11 → Fin 11 :=
  ![0, 1, 1, 3, 4, 5, 6, 7, 6, 7, 10]

theorem n12Swap_low1_eq_low2 : ∀ i : Fin 7,
    n12SwapMap (lowVarIdx 0 i) = n12SwapMap (lowVarIdx 1 i) := by decide

theorem n12Swap_up1_direct_eq_up2 : ∀ i : Fin 4,
    n12SwapMap (upDirectIdx 0 i) = n12SwapMap (upDirectIdx 1 i) := by decide

/-- Transverse normals determinant for the `N12` swap-locus argument (`Astra §8.2`): `det [[q, g], [p+q, g]] = -p g`. -/
theorem n12_transverse_normals_det (p q g : K) :
    (Matrix.of ![![q, g], ![p + q, g]]).det = -(p * g) := by
  rw [Matrix.det_fin_two]; simp; ring

end GenericOntoAndNineteenMinors

/-! ## Section 4. Polynomial Dominance, Degree Exhaustion (`Lemma 2`) & Exact Iterative Closures -/

section DominanceAndClosures

variable {K : Type*} [Field K]

private theorem pderiv_finset_prod_dm {σ ι : Type*} [DecidableEq ι] (k : σ)
    (s : Finset ι) (f : ι → MvPolynomial σ K) :
    pderiv k (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ r ∈ s.erase i, f r) * pderiv k (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul,
      Finset.mul_sum, Finset.sum_insert ha, Finset.erase_insert ha, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hia : i ≠ a := fun h ↦ ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (by simp [ha]), mul_assoc]

private theorem polyInVar_pderiv_eq_derivative_dm {σ : Type*} [DecidableEq σ]
    (k : σ) (g : σ → K) (f : MvPolynomial σ K) :
    polyInVar k g (pderiv k f) = (polyInVar k g f).derivative := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [polyInVar]
  | add p q hp hq =>
    simp only [polyInVar, map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i ih =>
    simp only [polyInVar, Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul,
      Polynomial.derivative_mul, aeval_X] at ih ⊢
    by_cases hik : i = k
    · subst hik
      simp only [Pi.single_eq_same, map_one, mul_one, update_self, Polynomial.derivative_X]
      rw [ih]; ring
    · simp only [Pi.single_eq_of_ne hik, map_zero, mul_zero, update_of_ne hik,
        Polynomial.derivative_C, add_zero]
      rw [ih]; ring

/-- **Jacobian Dominance Theorem (`[CharZero K]`):**
Let `Φ : (Fin n → K) → (Fin m → K)` be given by `Φ i y = eval y (N i) / eval y (D i)` on a
nonempty Zariski open `G ≠ 0` (with `G` divisible by all `D i`, or `eval y (D i) ≠ 0` whenever `eval y G ≠ 0`).
If the `m × m` rational Jacobian matrix `J i j = (∂_{cols j} N_i · D_i - N_i · ∂_{cols j} D_i) / D_i²`
has nonzero determinant at some point of the open locus, then EVERY polynomial `P : MvPolynomial (Fin m) K`
vanishing on `Φ` on `G ≠ 0` is identically zero! -/
theorem poly_eq_zero_of_eval_rat_zero_of_jac_det_ne_zero [CharZero K] {n m : ℕ}
    {N D : Fin m → MvPolynomial (Fin n) K} (cols : Fin m → Fin n)
    {G : MvPolynomial (Fin n) K} (hG : G ≠ 0)
    (hD_nz : ∀ y : Fin n → K, eval y G ≠ 0 → ∀ i : Fin m, eval y (D i) ≠ 0)
    (hJ_ne : (Matrix.of (fun i j : Fin m ↦
        pderiv (cols j) (N i) * D i - N i * pderiv (cols j) (D i))).det ≠ 0)
    {P : MvPolynomial (Fin m) K}
    (hvan : ∀ y : Fin n → K, eval y G ≠ 0 →
      eval (fun i : Fin m ↦ eval y (N i) / eval y (D i)) P = 0) :
    P = 0 := by
  -- Strong induction on `P.totalDegree`!
  suffices hmain : ∀ d : ℕ, ∀ (G' : MvPolynomial (Fin n) K), G' ≠ 0 →
      (∀ y, eval y G' ≠ 0 → ∀ i, eval y (D i) ≠ 0) →
      ∀ (P' : MvPolynomial (Fin m) K), P'.totalDegree ≤ d →
      (∀ y, eval y G' ≠ 0 → eval (fun i ↦ eval y (N i) / eval y (D i)) P' = 0) →
      P' = 0 from hmain P.totalDegree G hG hD_nz P le_rfl hvan
  intro d
  induction d with
  | zero =>
    intro G' hG' _ P' hdeg hvan'
    have hdeg0 : P'.totalDegree = 0 := Nat.le_zero.mp hdeg
    have hC : P' = C (P'.coeff 0) := by
      have hsub : P'.support ⊆ {0} := fun s hs ↦ by
        rw [Finset.mem_singleton]
        ext i
        simp only [Finsupp.coe_zero, Pi.zero_apply]
        by_contra hsi
        have hle : s i ≤ P'.totalDegree := by
          have h1 : s i ≤ s.sum (fun _ e ↦ e) :=
            Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hsi)
          exact h1.trans (Finset.le_sup (f := fun s : Fin m →₀ ℕ ↦ s.sum fun _ e ↦ e) hs)
        omega
      conv_lhs => rw [P'.as_sum]
      rw [Finset.sum_subset hsub (fun s _ hs ↦ by rw [notMem_support_iff.mp hs, monomial_zero]),
        Finset.sum_singleton, monomial_zero']
    obtain ⟨y, hy⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG'
    have h0 := hvan' y hy
    rw [hC, eval_C] at h0
    rw [hC, h0, map_zero]
  | succ d ih =>
    intro G' hG' hD' P' hdeg hvan'
    let degP : Fin m → ℕ := fun i ↦ P'.degreeOf i
    let clP : MvPolynomial (Fin n) K :=
      ∑ s ∈ P'.support, C (P'.coeff s) *
        ∏ i : Fin m, N i ^ s i * D i ^ (degP i - s i)
    have hclP_ev (y : Fin n → K) (hy : ∀ i, eval y (D i) ≠ 0) :
        eval y clP = (∏ i : Fin m, eval y (D i) ^ degP i) *
          eval (fun i ↦ eval y (N i) / eval y (D i)) P' := by
      dsimp only [clP]
      rw [map_sum]; conv_rhs => arg 2; rw [P'.as_sum, map_sum]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [map_mul, eval_C, map_prod, eval_monomial]
      have hsp : (s.prod fun i e ↦ (eval y (N i) / eval y (D i)) ^ e) =
          ∏ i : Fin m, (eval y (N i) / eval y (D i)) ^ s i := by
        rw [Finsupp.prod]
        exact Finset.prod_subset (Finset.subset_univ s.support) fun i _ hi ↦ by
          rw [Finsupp.notMem_support_iff.mp hi, pow_zero]
      rw [hsp, mul_left_comm, ← Finset.prod_mul_distrib]
      congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hle : s i ≤ degP i := MvPolynomial.le_degreeOf_of_mem_support i hs
      rw [map_mul, map_pow, map_pow, div_pow]
      have hpow : eval y (D i) ^ degP i = eval y (D i) ^ (degP i - s i) * eval y (D i) ^ s i := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hpow]; field_simp [pow_ne_zero (s i) (hy i)]
    have hclP0 : clP = 0 :=
      CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG' fun y hy ↦ by
        rw [hclP_ev y (hD' y hy), hvan' y hy, mul_zero]
    let Jmat : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) K) :=
      Matrix.of (fun i j : Fin m ↦ pderiv (cols j) (N i) * D i - N i * pderiv (cols j) (D i))
    let G'' : MvPolynomial (Fin n) K := G' * Jmat.det
    have hG'' : G'' ≠ 0 := mul_ne_zero hG' hJ_ne
    have hD'' : ∀ y, eval y G'' ≠ 0 → ∀ i, eval y (D i) ≠ 0 := fun y hy ↦
      hD' y (left_ne_zero_of_mul (by rwa [map_mul] at hy))
    have hpd_van (i₀ : Fin m) :
        ∀ y : Fin n → K, eval y G'' ≠ 0 →
          eval (fun i ↦ eval y (N i) / eval y (D i)) (pderiv i₀ P') = 0 := by
      intro y hy
      rw [map_mul] at hy
      have hyG' := left_ne_zero_of_mul hy
      have hyJ : (Jmat.map (MvPolynomial.eval y)).det ≠ 0 := by
        change ((MvPolynomial.eval y).mapMatrix Jmat).det ≠ 0
        rw [← RingHom.map_det]; exact right_ne_zero_of_mul hy
      have hyD := hD' y hyG'
      have hchain (j : Fin m) :
          ∑ i : Fin m,
            (eval (fun r ↦ eval y (N r) / eval y (D r)) (pderiv i P') / eval y (D i) ^ 2) *
              eval y (Jmat i j) = 0 := by
        have h0 := congrArg (MvPolynomial.eval y ∘ pderiv (cols j)) hclP0
        simp only [Function.comp_apply, map_zero] at h0
        let k := cols j
        have hsum_pd :
            eval y (pderiv k clP) =
              (∏ r : Fin m, eval y (D r) ^ degP r) *
                (∑ i : Fin m,
                  eval (fun r ↦ eval y (N r) / eval y (D r)) (pderiv i P') *
                    (eval y (Jmat i j) / eval y (D i) ^ 2)) +
              (eval y (pderiv k (∏ r : Fin m, D r ^ degP r))) *
                eval (fun r ↦ eval y (N r) / eval y (D r)) P' := by
          dsimp only [clP]
          rw [map_sum, map_sum]
          have hterm (s : Fin m →₀ ℕ) (hs : s ∈ P'.support) :
              eval y (pderiv k (C (P'.coeff s) * ∏ i : Fin m, N i ^ s i * D i ^ (degP i - s i))) =
                (∏ r : Fin m, eval y (D r) ^ degP r) *
                  (∑ i : Fin m,
                    (P'.coeff s * (s i : K) * (eval y (N i) / eval y (D i)) ^ (s i - 1) *
                      ∏ r ∈ Finset.univ.erase i, (eval y (N r) / eval y (D r)) ^ s r) *
                      (eval y (Jmat i j) / eval y (D i) ^ 2)) +
                eval y (pderiv k (∏ r : Fin m, D r ^ degP r)) *
                  (P'.coeff s * ∏ r : Fin m, (eval y (N r) / eval y (D r)) ^ s r) := by
            rw [Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
              pderiv_finset_prod_dm, pderiv_finset_prod_dm, map_mul, eval_C, map_sum, map_sum,
              Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hle : s i ≤ degP i := MvPolynomial.le_degreeOf_of_mem_support i hs
            have hfac_erase :
                eval y (∏ r ∈ Finset.univ.erase i, N r ^ s r * D r ^ (degP r - s r)) =
                  (∏ r ∈ Finset.univ.erase i, eval y (D r) ^ degP r) *
                    (∏ r ∈ Finset.univ.erase i, (eval y (N r) / eval y (D r)) ^ s r) := by
              rw [map_prod, ← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun r _ ↦ ?_
              have hler : s r ≤ degP r := MvPolynomial.le_degreeOf_of_mem_support r hs
              rw [map_mul, map_pow, map_pow, div_pow]
              have hpow : eval y (D r) ^ degP r = eval y (D r) ^ (degP r - s r) * eval y (D r) ^ s r := by
                rw [← pow_add, Nat.sub_add_cancel hler]
              rw [hpow]; field_simp [pow_ne_zero (s r) (hyD r)]
            have hprod_split : (∏ r : Fin m, eval y (D r) ^ degP r) =
                (∏ r ∈ Finset.univ.erase i, eval y (D r) ^ degP r) * eval y (D i) ^ degP i := by
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_comm]
            have hprod_frac_split : (∏ r : Fin m, (eval y (N r) / eval y (D r)) ^ s r) =
                (∏ r ∈ Finset.univ.erase i, (eval y (N r) / eval y (D r)) ^ s r) *
                  (eval y (N i) / eval y (D i)) ^ s i := by
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_comm]
            have hD_erase : eval y (∏ r ∈ Finset.univ.erase i, D r ^ degP r) =
                ∏ r ∈ Finset.univ.erase i, eval y (D r) ^ degP r := by
              rw [map_prod]; refine Finset.prod_congr rfl fun r _ ↦ map_pow _ _ _
            rw [MvPolynomial.eval_mul, MvPolynomial.eval_mul, hfac_erase, hD_erase, hprod_split, hprod_frac_split]
            rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow,
              Derivation.leibniz_pow]
            simp only [smul_eq_mul, nsmul_eq_mul, map_add, map_mul, map_pow, map_natCast]
            dsimp only [Jmat]; simp only [Matrix.of_apply, map_sub, map_mul]
            have hDi := hyD i
            dsimp only [k]
            by_cases hsi0 : s i = 0
            · simp only [hsi0, Nat.sub_zero, pow_zero, Nat.cast_zero, zero_mul, mul_zero,
                add_zero, mul_one, one_mul]
              ring
            · have hsi_ge : 1 ≤ s i := Nat.one_le_iff_ne_zero.mpr hsi0
              have hpowN : eval y (N i) ^ s i = eval y (N i) ^ (s i - 1) * eval y (N i) := by
                conv_lhs => rw [← Nat.sub_add_cancel hsi_ge, pow_succ]
              have hpowD_deg : eval y (D i) ^ degP i =
                  eval y (D i) ^ (degP i - s i) * eval y (D i) ^ s i := by
                rw [← pow_add, Nat.sub_add_cancel hle]
              have hpowD_s : eval y (D i) ^ s i = eval y (D i) ^ (s i - 1) * eval y (D i) := by
                conv_lhs => rw [← Nat.sub_add_cancel hsi_ge, pow_succ]
              by_cases hdeg_eq : degP i = s i
              · simp only [hdeg_eq, Nat.sub_self, pow_zero, Nat.cast_zero, zero_mul, mul_zero,
                  zero_add]
                rw [div_pow, div_pow, hpowN, hpowD_s]
                field_simp [hDi, pow_ne_zero (s i - 1) hDi]; ring
              · have hsub_ge : 1 ≤ degP i - s i := by omega
                have hdeg_ge : 1 ≤ degP i := by omega
                have hpowD_sub : eval y (D i) ^ (degP i - s i) =
                    eval y (D i) ^ (degP i - s i - 1) * eval y (D i) := by
                  conv_lhs => rw [← Nat.sub_add_cancel hsub_ge, pow_succ]
                have hpowD_deg1 : eval y (D i) ^ (degP i - 1) =
                    eval y (D i) ^ (degP i - s i - 1) * eval y (D i) ^ s i := by
                  rw [← pow_add, show degP i - s i - 1 + s i = degP i - 1 by omega]
                have hcast_sub : ((degP i - s i : ℕ) : K) = (degP i : K) - (s i : K) :=
                  Nat.cast_sub hle
                rw [hcast_sub, div_pow, div_pow, hpowN, hpowD_deg, hpowD_deg1, hpowD_sub, hpowD_s]
                field_simp [hDi, pow_ne_zero (s i - 1) hDi]; ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
            ← Finset.mul_sum, Finset.sum_comm]
          congr 1
          · congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_mul]; congr 1
            have hpd_sum : pderiv i P' = ∑ s ∈ P'.support, pderiv i (monomial s (P'.coeff s)) := by
              conv_lhs => rw [P'.as_sum]
              rw [map_sum]
            rw [hpd_sum, map_sum]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [monomial_eq, Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero,
              add_zero, map_mul, eval_C]
            have hprod_eq : (s.prod fun r e ↦ (X r : MvPolynomial (Fin m) K) ^ e) =
                ∏ r : Fin m, (X r : MvPolynomial (Fin m) K) ^ s r := by
              rw [Finsupp.prod]
              exact Finset.prod_subset (Finset.subset_univ s.support) fun r _ hr ↦ by
                rw [Finsupp.notMem_support_iff.mp hr, pow_zero]
            rw [hprod_eq, pderiv_finset_prod_dm, map_sum, Finset.sum_eq_single i]
            · rw [Derivation.leibniz_pow, pderiv_X, Pi.single_eq_same, smul_eq_mul, nsmul_eq_mul,
                mul_one, map_mul, map_mul, map_natCast, map_pow, eval_X, map_prod]
              simp only [map_pow, eval_X]; ring
            · intro r _ hri
              rw [Derivation.leibniz_pow, pderiv_X, Pi.single_eq_of_ne hri, smul_zero,
                smul_zero, mul_zero, map_zero]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          · congr 1; conv_rhs => rw [P'.as_sum, map_sum]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [eval_monomial, Finsupp.prod]
            congr 1; symm; exact Finset.prod_subset (Finset.subset_univ s.support) fun r _ hr ↦ by
              rw [Finsupp.notMem_support_iff.mp hr, pow_zero]
        rw [hvan' y hyG', mul_zero, add_zero] at hsum_pd
        rw [h0] at hsum_pd
        have hprod_ne : (∏ r : Fin m, eval y (D r) ^ degP r) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ (hyD r)
        have hzero := (mul_eq_zero.mp hsum_pd.symm).resolve_left hprod_ne
        rw [← hzero]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      let M := Jmat.map (MvPolynomial.eval y)
      let u : Fin m → K := fun i ↦
        eval (fun r ↦ eval y (N r) / eval y (D r)) (pderiv i P') / eval y (D i) ^ 2
      have hvec : Matrix.vecMul u M = 0 := by
        ext j; exact hchain j
      have hadj := congrArg (fun v ↦ Matrix.vecMul v M.adjugate) hvec
      rw [Matrix.zero_vecMul, Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul,
        Matrix.vecMul_one] at hadj
      have hu0 : u i₀ = 0 := by
        have hi := congrFun hadj i₀
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
        exact (mul_eq_zero.mp hi).resolve_left hyJ
      exact (div_eq_zero_iff.mp hu0).resolve_right (pow_ne_zero 2 (hyD i₀))
    have hpd_zero (i₀ : Fin m) : pderiv i₀ P' = 0 := by
      have hpd_deg : (pderiv i₀ P').totalDegree ≤ d := by
        rw [MvPolynomial.totalDegree]
        refine Finset.sup_le fun s hs ↦ ?_
        have hcoeff : (pderiv i₀ P').coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
        rw [MvPolynomial.coeff_pderiv] at hcoeff
        have hm_supp : s + Finsupp.single i₀ 1 ∈ P'.support :=
          MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hcoeff)
        have hle := (Finset.le_sup (f := fun t : Fin m →₀ ℕ ↦ t.sum fun _ e ↦ e) hm_supp).trans hdeg
        have hadd : (s + Finsupp.single i₀ 1).sum (fun _ e ↦ e) = s.sum (fun _ e ↦ e) + 1 := by
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_single_index rfl]
        omega
      exact ih G'' hG'' hD'' (pderiv i₀ P') hpd_deg (hpd_van i₀)
    have hC : P' = C (P'.coeff 0) := by
      have hvars : P'.vars = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i₀ hi₀ ↦ by
        obtain ⟨s, hs, hsi⟩ := (mem_vars_iff_mem_support i₀).mp hi₀
        have hsi_ne : s i₀ ≠ 0 := Finsupp.mem_support_iff.mp hsi
        have hsub : s - Finsupp.single i₀ 1 + Finsupp.single i₀ 1 = s := by
          ext j; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hj : j = i₀
          · subst hj; simp; omega
          · simp [Ne.symm hj]
        have hc := congrArg (fun f : MvPolynomial (Fin m) K ↦ f.coeff (s - Finsupp.single i₀ 1)) (hpd_zero i₀)
        rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_pderiv, hsub] at hc
        have hcast : ((s i₀ - 1 : ℕ) : K) + 1 = (s i₀ : K) := by
          rw [← Nat.cast_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hsi_ne)]
        have hcast_ne : (((s - Finsupp.single i₀ 1 : Fin m →₀ ℕ) i₀ : ℕ) : K) + 1 ≠ 0 := by
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, hcast]
          exact Nat.cast_ne_zero.mpr hsi_ne
        exact MvPolynomial.mem_support_iff.mp hs ((mul_eq_zero.mp hc).resolve_right hcast_ne)
      have hsub : P'.support ⊆ {0} := fun s hs ↦ by
        rw [Finset.mem_singleton]; ext i₀; by_contra hne
        have : i₀ ∈ P'.vars := (mem_vars_iff_mem_support i₀).mpr ⟨s, hs, Finsupp.mem_support_iff.mpr hne⟩
        rw [hvars] at this; exact Finset.notMem_empty _ this
      conv_lhs => rw [P'.as_sum]
      rw [Finset.sum_subset hsub (fun s _ hs ↦ by rw [notMem_support_iff.mp hs, monomial_zero]),
        Finset.sum_singleton, monomial_zero']
    obtain ⟨y, hy⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG'
    have h0 := hvan' y hy
    rw [hC, eval_C] at h0
    rw [hC, h0, map_zero]

/-- **General Dead-Slot Variable Elimination (`Lemma 2`, part 1):**
If `a, b : MvPolynomial σ K` are coprime over `[CharZero K]` with `a ≠ 0` and
`a * pderiv k b - b * pderiv k a = 0`, then `k ∉ a.vars ∧ k ∉ b.vars`! -/
theorem notMem_vars_of_dead_slot_coprime [CharZero K] {σ : Type*} [DecidableEq σ] [Fintype σ]
    (k : σ) {a b : MvPolynomial σ K} (ha : a ≠ 0)
    (hcop : ∀ r : MvPolynomial σ K, r ∣ b → r ∣ a → IsUnit r)
    (hW : a * pderiv k b - b * pderiv k a = 0) :
    k ∉ a.vars ∧ k ∉ b.vars := by
  have hnot_of_pd0 : ∀ f : MvPolynomial σ K, pderiv k f = 0 → k ∉ f.vars := fun f hf hmem ↦ by
    obtain ⟨s, hs, hsk⟩ := (mem_vars_iff_mem_support k).mp hmem
    have hsk_ne : s k ≠ 0 := Finsupp.mem_support_iff.mp hsk
    have hsub : s - Finsupp.single k 1 + Finsupp.single k 1 = s := by
      ext j; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hj : j = k
      · subst hj; simp; omega
      · simp [Ne.symm hj]
    have hc := congrArg (fun p : MvPolynomial σ K ↦ p.coeff (s - Finsupp.single k 1)) hf
    rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_pderiv, hsub] at hc
    have hcast : ((s k - 1 : ℕ) : K) + 1 = (s k : K) := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hsk_ne)]
    have hcast_ne : (((s - Finsupp.single k 1 : σ →₀ ℕ) k : ℕ) : K) + 1 ≠ 0 := by
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, hcast]
      exact Nat.cast_ne_zero.mpr hsk_ne
    exact MvPolynomial.mem_support_iff.mp hs ((mul_eq_zero.mp hc).resolve_right hcast_ne)
  have hpd0_of_dvd : ∀ f : MvPolynomial σ K, f ≠ 0 → f ∣ pderiv k f → pderiv k f = 0 := fun f hf hdvd ↦ by
    by_contra hne
    obtain ⟨c, hc⟩ := hdvd
    have hc_ne : c ≠ 0 := fun h0 ↦ hne (by rw [hc, h0, mul_zero])
    obtain ⟨g, hg⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hf hc_ne)
    rw [map_mul] at hg
    have hfg : eval g f ≠ 0 := left_ne_zero_of_mul hg
    have hcg : eval g c ≠ 0 := right_ne_zero_of_mul hg
    let pf : Polynomial K := polyInVar k g f
    let pc : Polynomial K := polyInVar k g c
    have hpf_ne : pf ≠ 0 := fun h0 ↦ hfg <| by
      have := congrArg (fun p : Polynomial K ↦ p.eval (g k)) h0
      rwa [Polynomial.eval_zero, eval_polyInVar, update_eq_self] at this
    have hpc_ne : pc ≠ 0 := fun h0 ↦ hcg <| by
      have := congrArg (fun p : Polynomial K ↦ p.eval (g k)) h0
      rwa [Polynomial.eval_zero, eval_polyInVar, update_eq_self] at this
    have hder : pf.derivative = pf * pc := by
      rw [← polyInVar_pderiv_eq_derivative_dm, hc]; simp [polyInVar, pf, pc]
    have hdeg_le : pf.natDegree ≤ (pf * pc).natDegree := by
      rw [Polynomial.natDegree_mul hpf_ne hpc_ne]; omega
    have hder_ne : pf.derivative ≠ 0 := by rw [hder]; exact mul_ne_zero hpf_ne hpc_ne
    have hdeg_lt : pf.derivative.natDegree < pf.natDegree :=
      Polynomial.natDegree_derivative_lt (fun h0 ↦ hder_ne (by rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]))
    rw [hder] at hdeg_lt; omega
  have heq : a * pderiv k b = b * pderiv k a := sub_eq_zero.mp hW
  have hrel : IsRelPrime a b := fun r hra hrb ↦ hcop r hrb hra
  have ha_dvd : a ∣ pderiv k a := hrel.dvd_of_dvd_mul_left ⟨pderiv k b, heq.symm⟩
  have ha_pd0 : pderiv k a = 0 := hpd0_of_dvd a ha ha_dvd
  have hb_pd0 : pderiv k b = 0 := by
    rw [ha_pd0, mul_zero] at heq
    exact (mul_eq_zero.mp heq).resolve_left ha
  exact ⟨hnot_of_pd0 a ha_pd0, hnot_of_pd0 b hb_pd0⟩

/-- **Degree Exhaustion (`Lemma 2`, part 2):**
If `h * a` has degree ≤ 1 in `k`, `h ≠ 0`, `a ≠ 0`, and `k ∈ h.vars`, then `k ∉ a.vars`! -/
theorem notMem_vars_of_multiaffine_mul_mem_vars {σ : Type*} [DecidableEq σ]
    (k : σ) {h a : MvPolynomial σ K} (hh : h ≠ 0) (ha : a ≠ 0)
    (hma : (h * a).degreeOf k ≤ 1) (hk : k ∈ h.vars) :
    k ∉ a.vars := by
  have hdh : 1 ≤ h.degreeOf k := by
    obtain ⟨s, hs, hsk⟩ := (mem_vars_iff_mem_support k).mp hk
    have hpos : 1 ≤ s k := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hsk)
    exact hpos.trans (MvPolynomial.le_degreeOf_of_mem_support k hs)
  have hdeg_add : (h * a).degreeOf k = h.degreeOf k + a.degreeOf k :=
    MvPolynomial.degreeOf_mul_eq hh ha
  intro hka
  have hda : 1 ≤ a.degreeOf k := by
    obtain ⟨s, hs, hsk⟩ := (mem_vars_iff_mem_support k).mp hka
    have hpos : 1 ≤ s k := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hsk)
    exact hpos.trans (MvPolynomial.le_degreeOf_of_mem_support k hs)
  omega

/-- **Row-Deletion Dominance Forces Variable Membership (`Lemma 2`, part 3):**
If `h : MvPolynomial (Fin 7) K` is nonzero, vanishes on `Φ : (Fin n → K) → (Fin 7 → K)`,
and deleting coordinate `k : Fin 7` leaves a dominant 6-coordinate map `Fin.succAbove k` ∘ `Φ`,
then `k ∈ h.vars`! -/
theorem mem_vars_of_vanish_of_del_dom [Infinite K] {n : ℕ} (k : Fin 7)
    {Φ : (Fin n → K) → (Fin 7 → K)} {h : MvPolynomial (Fin 7) K} (hh : h ≠ 0)
    (hvan : ∀ y, eval (Φ y) h = 0)
    (hdom : ∀ P : MvPolynomial (Fin 6) K,
      (∀ y, eval (fun i : Fin 6 ↦ Φ y (k.succAbove i)) P = 0) → P = 0) :
    k ∈ h.vars := by
  by_contra hnot
  let drop : Fin 7 → MvPolynomial (Fin 6) K := fun i ↦
    if hlt : i.val < k.val then X ⟨i.val, by omega⟩
    else if hgt : k.val < i.val then X ⟨i.val - 1, by omega⟩
    else 0
  let P' : MvPolynomial (Fin 6) K := MvPolynomial.aeval drop h
  have hP'_ev (v : Fin 7 → K) : eval (fun i : Fin 6 ↦ v (k.succAbove i)) P' = eval v h := by
    dsimp only [P']; rw [eval_aeval_dm]
    refine eval_congr_vars fun i hi ↦ ?_
    have hik : i ≠ k := fun heq ↦ hnot (heq ▸ hi)
    dsimp only [drop]
    by_cases hlt : i.val < k.val
    · simp only [hlt, ↓reduceDIte, eval_X]
      congr 1; ext; simp [Fin.succAbove, Fin.lt_def, hlt]
    · have hgt : k.val < i.val := by
        have hne : i.val ≠ k.val := fun h ↦ hik (Fin.ext h)
        omega
      simp only [hlt, ↓reduceDIte, hgt, eval_X]
      congr 1; ext; simp only [Fin.succAbove, Fin.lt_def]
      split_ifs with hc
      · simp only [Fin.val_castSucc] at hc; omega
      · simp only [Fin.val_succ]; omega
  have hP'0 : P' = 0 := hdom P' fun y ↦ by rw [hP'_ev, hvan y]
  apply hh
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial (Fin 7) K)) one_ne_zero fun v _ ↦ ?_
  rw [← hP'_ev v, hP'0, map_zero]

/-! ### 4.2 Exact Iterative Closure Subspaces `W(1, c)` for All Four Strata (`02_ranks.log`) -/

private theorem act_single_dm {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) (j : Fin n) (c : K) (i : Fin m) :
    RegCascade.act M (Pi.single j c) i = M i j * c := by
  dsimp only [RegCascade.act]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private theorem act_add_dm {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) (u v : Fin n → K) (i : Fin m) :
    RegCascade.act M (u + v) i = RegCascade.act M u i + RegCascade.act M v i := by
  dsimp only [RegCascade.act]; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem act_sub_dm {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) (u v : Fin n → K) (i : Fin m) :
    RegCascade.act M (u - v) i = RegCascade.act M u i - RegCascade.act M v i := by
  dsimp only [RegCascade.act]; simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem act_neg_dm {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) (u : Fin n → K) (i : Fin m) :
    RegCascade.act M (-u) i = -RegCascade.act M u i := by
  dsimp only [RegCascade.act]; simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

private theorem act_smul_dm {m n : ℕ} (M : Matrix (Fin m) (Fin n) K) (c : K) (u : Fin n → K) (i : Fin m) :
    RegCascade.act M (c • u) i = c * RegCascade.act M u i := by
  dsimp only [RegCascade.act]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- **Iterative closure on `core` / `w02` (`p = 0`, arbitrary `q`), Face 2:**
Any submodule `T ⊆ (Fin 7 → K)` closed under `J₁ J₂⁻¹` contains `e₀, e₂, e₃`
(so `W(1, 2) = span(w₀₁, l₁, l₂, l₃)`). -/
theorem closure_p0_face2 (q : K) (T : Submodule K (Fin 7 → K))
    (hclos : ∀ n : Fin 11 → K, RegCascade.act (stratumJac 0 q 1) n ∈ T → RegCascade.act (stratumJac 0 q 0) n ∈ T) :
    Pi.single (0 : Fin 7) (1 : K) ∈ T ∧
    Pi.single (2 : Fin 7) (1 : K) ∈ T ∧
    Pi.single (3 : Fin 7) (1 : K) ∈ T := by
  have he0 : Pi.single (0 : Fin 7) (1 : K) ∈ T := by
    have h1 := hclos (Pi.single 1 1) (by
      have hz : RegCascade.act (stratumJac 0 q 1) (Pi.single 1 1) = 0 := by
        ext i; rw [act_single_dm]; fin_cases i <;>
          (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; ring)
      rw [hz]; exact T.zero_mem)
    convert h1 using 1
    ext i; rw [act_single_dm]; fin_cases i <;>
      (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp)
  have he2 : Pi.single (2 : Fin 7) (1 : K) ∈ T := by
    have h1 := hclos (Pi.single 6 1) (by
      have hz : RegCascade.act (stratumJac 0 q 1) (Pi.single 6 1) = 0 := by
        ext i; rw [act_single_dm]; fin_cases i <;>
          (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; ring)
      rw [hz]; exact T.zero_mem)
    convert h1 using 1
    ext i; rw [act_single_dm]; fin_cases i <;>
      (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp)
  have he3 : Pi.single (3 : Fin 7) (1 : K) ∈ T := by
    have h1 := hclos (Pi.single 7 1) (by
      have hz : RegCascade.act (stratumJac 0 q 1) (Pi.single 7 1) = 0 := by
        ext i; rw [act_single_dm]; fin_cases i <;>
          (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; ring)
      rw [hz]; exact T.zero_mem)
    convert h1 using 1
    ext i; rw [act_single_dm]; fin_cases i <;>
      (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp)
  exact ⟨he0, he2, he3⟩

/-- **Iterative closure on `core` / `w02` (`p = 0`, arbitrary `q`), Face 3:**
Any submodule `T ⊆ (Fin 7 → K)` closed under `J₁ J₃⁻¹` contains `e₀, e₁, e₂, e₃, e₅`
(so `W(1, 3) = span(l₁, l₃)`). -/
theorem closure_p0_face3 (q : K) (T : Submodule K (Fin 7 → K))
    (hclos : ∀ n : Fin 11 → K, RegCascade.act (stratumJac 0 q 2) n ∈ T → RegCascade.act (stratumJac 0 q 0) n ∈ T) :
    Pi.single (0 : Fin 7) (1 : K) ∈ T ∧
    Pi.single (1 : Fin 7) (1 : K) ∈ T ∧
    Pi.single (2 : Fin 7) (1 : K) ∈ T ∧
    Pi.single (3 : Fin 7) (1 : K) ∈ T ∧
    Pi.single (5 : Fin 7) (1 : K) ∈ T := by
  have he0 : Pi.single (0 : Fin 7) (1 : K) ∈ T := by
    have h1 := hclos (Pi.single 1 1) (by
      have hz : RegCascade.act (stratumJac 0 q 2) (Pi.single 1 1) = 0 := by
        ext i; rw [act_single_dm]; fin_cases i <;>
          (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; ring)
      rw [hz]; exact T.zero_mem)
    convert h1 using 1
    ext i; rw [act_single_dm]; fin_cases i <;>
      (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp)
  have he1 : Pi.single (1 : Fin 7) (1 : K) ∈ T := by
    have h1 := hclos (Pi.single 5 1) (by
      have hz : RegCascade.act (stratumJac 0 q 2) (Pi.single 5 1) = 0 := by
        ext i; rw [act_single_dm]; fin_cases i <;>
          (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; ring)
      rw [hz]; exact T.zero_mem)
    convert h1 using 1
    ext i; rw [act_single_dm]; fin_cases i <;>
      (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp)
  have he3 : Pi.single (3 : Fin 7) (1 : K) ∈ T := by
    have h1 := hclos (Pi.single 7 1) (by
      have hz : RegCascade.act (stratumJac 0 q 2) (Pi.single 7 1) = 0 := by
        ext i; rw [act_single_dm]; fin_cases i <;>
          (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; ring)
      rw [hz]; exact T.zero_mem)
    convert h1 using 1
    ext i; rw [act_single_dm]; fin_cases i <;>
      (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp)
  have he5 : Pi.single (5 : Fin 7) (1 : K) ∈ T := by
    have h1 := hclos (Pi.single 9 1) (by
      have hz : RegCascade.act (stratumJac 0 q 2) (Pi.single 9 1) = 0 := by
        ext i; rw [act_single_dm]; fin_cases i <;>
          (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; ring)
      rw [hz]; exact T.zero_mem)
    convert h1 using 1
    ext i; rw [act_single_dm]; fin_cases i <;>
      (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp)
  have he2 : Pi.single (2 : Fin 7) (1 : K) ∈ T := by
    have h1 := hclos (Pi.single 6 1) (by
      have heq : RegCascade.act (stratumJac 0 q 2) (Pi.single 6 1) = Pi.single 1 1 := by
        ext i; rw [act_single_dm]; fin_cases i <;>
          (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp)
      rw [heq]; exact he1)
    convert h1 using 1
    ext i; rw [act_single_dm]; fin_cases i <;>
      (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp)
  exact ⟨he0, he1, he2, he3, he5⟩

/-- **Iterative closure on `core` / `w02` (`p = 0`, arbitrary `q`), Face 4:**
Any submodule `T ⊆ (Fin 7 → K)` closed under `J₁ J₄⁻¹` contains the hyperplane `{e : e 4 = 0}`
(`e₀, e₁, e₂, e₃, e₅, e₆ ∈ T`, so `W(1, 4) = span(l₁)` — plugs directly into `RegCascade.reg_false_of_order`!). -/
theorem closure_p0_face4 (q : K) (T : Submodule K (Fin 7 → K))
    (hclos : ∀ n : Fin 11 → K, RegCascade.act (stratumJac 0 q 3) n ∈ T → RegCascade.act (stratumJac 0 q 0) n ∈ T) :
    ∀ e : Fin 7 → K, e 4 = 0 → e ∈ T := by
  have he0 : Pi.single (0 : Fin 7) (1 : K) ∈ T := by
    have h1 := hclos (Pi.single 1 1) (by
      have hz : RegCascade.act (stratumJac 0 q 3) (Pi.single 1 1) = 0 := by
        ext i; rw [act_single_dm]; fin_cases i <;>
          (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; ring)
      rw [hz]; exact T.zero_mem)
    convert h1 using 1
    ext i; rw [act_single_dm]; fin_cases i <;>
      (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp)
  have he1 : Pi.single (1 : Fin 7) (1 : K) ∈ T := by
    have h1 := hclos (Pi.single 5 1) (by
      have hz : RegCascade.act (stratumJac 0 q 3) (Pi.single 5 1) = 0 := by
        ext i; rw [act_single_dm]; fin_cases i <;>
          (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; ring)
      rw [hz]; exact T.zero_mem)
    convert h1 using 1
    ext i; rw [act_single_dm]; fin_cases i <;>
      (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp)
  have he2 : Pi.single (2 : Fin 7) (1 : K) ∈ T := by
    have h1 := hclos (Pi.single 6 1) (by
      have hz : RegCascade.act (stratumJac 0 q 3) (Pi.single 6 1) = 0 := by
        ext i; rw [act_single_dm]; fin_cases i <;>
          (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; ring)
      rw [hz]; exact T.zero_mem)
    convert h1 using 1
    ext i; rw [act_single_dm]; fin_cases i <;>
      (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp)
  have he6 : Pi.single (6 : Fin 7) (1 : K) ∈ T := by
    have h1 := hclos (Pi.single 8 1) (by
      have hz : RegCascade.act (stratumJac 0 q 3) (Pi.single 8 1) = 0 := by
        ext i; rw [act_single_dm]; fin_cases i <;>
          (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; ring)
      rw [hz]; exact T.zero_mem)
    convert h1 using 1
    ext i; rw [act_single_dm]; fin_cases i <;>
      (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp)
  have he3 : Pi.single (3 : Fin 7) (1 : K) ∈ T := by
    have h1 := hclos (Pi.single 7 1) (by
      have heq : RegCascade.act (stratumJac 0 q 3) (Pi.single 7 1) = Pi.single 1 1 := by
        ext i; rw [act_single_dm]; fin_cases i <;>
          (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp)
      rw [heq]; exact he1)
    convert h1 using 1
    ext i; rw [act_single_dm]; fin_cases i <;>
      (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp)
  have he5 : Pi.single (5 : Fin 7) (1 : K) ∈ T := by
    have h1 := hclos (Pi.single 9 1) (by
      have heq : RegCascade.act (stratumJac 0 q 3) (Pi.single 9 1) = Pi.single 2 1 + Pi.single 6 1 := by
        ext i; rw [act_single_dm]; fin_cases i <;>
          (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp)
      rw [heq]; exact T.add_mem he2 he6)
    convert h1 using 1
    ext i; rw [act_single_dm]; fin_cases i <;>
      (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp)
  intro e he4
  have hdecomp : e = e 0 • Pi.single 0 1 + e 1 • Pi.single 1 1 + e 2 • Pi.single 2 1 +
      e 3 • Pi.single 3 1 + e 5 • Pi.single 5 1 + e 6 • Pi.single 6 1 := by
    ext i; fin_cases i <;> simp [he4]
  rw [hdecomp]
  exact T.add_mem (T.add_mem (T.add_mem (T.add_mem (T.add_mem
    (T.smul_mem _ he0) (T.smul_mem _ he1)) (T.smul_mem _ he2))
    (T.smul_mem _ he3)) (T.smul_mem _ he5)) (T.smul_mem _ he6)

/-- **Iterative closure on `w01` / `cancel` (`p ≠ 0`, arbitrary `q`), Face 2:**
`e₂, e₃, e₀ + p e₄ ∈ T` (so `W(1, 2) = span(w₀₁, l₁ - p s₀, l₂, l₃)`). -/
theorem closure_pne_face2 {p q : K} (T : Submodule K (Fin 7 → K))
    (hclos : ∀ n : Fin 11 → K, RegCascade.act (stratumJac p q 1) n ∈ T → RegCascade.act (stratumJac p q 0) n ∈ T) :
    Pi.single (2 : Fin 7) (1 : K) ∈ T ∧
    Pi.single (3 : Fin 7) (1 : K) ∈ T ∧
    Pi.single (0 : Fin 7) (1 : K) + p • Pi.single (4 : Fin 7) (1 : K) ∈ T := by
  have he2 : Pi.single (2 : Fin 7) (1 : K) ∈ T := by
    have h1 := hclos (Pi.single 6 1) (by
      have hz : RegCascade.act (stratumJac p q 1) (Pi.single 6 1) = 0 := by
        ext i; rw [act_single_dm]; fin_cases i <;>
          (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; ring)
      rw [hz]; exact T.zero_mem)
    convert h1 using 1
    ext i; rw [act_single_dm]; fin_cases i <;>
      (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp)
  have he3 : Pi.single (3 : Fin 7) (1 : K) ∈ T := by
    have h1 := hclos (Pi.single 7 1) (by
      have hz : RegCascade.act (stratumJac p q 1) (Pi.single 7 1) = 0 := by
        ext i; rw [act_single_dm]; fin_cases i <;>
          (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; ring)
      rw [hz]; exact T.zero_mem)
    convert h1 using 1
    ext i; rw [act_single_dm]; fin_cases i <;>
      (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp)
  have he04 : Pi.single (0 : Fin 7) (1 : K) + p • Pi.single (4 : Fin 7) (1 : K) ∈ T := by
    have h1 := hclos (Pi.single 1 1 - p • Pi.single 8 1 - p • Pi.single 9 1) (by
      have heq : RegCascade.act (stratumJac p q 1) (Pi.single 1 1 - p • Pi.single 8 1 - p • Pi.single 9 1) =
          (-p) • Pi.single 2 1 + (-p) • Pi.single 3 1 := by
        ext i; rw [act_sub_dm, act_sub_dm, act_smul_dm, act_smul_dm, act_single_dm, act_single_dm, act_single_dm]
        fin_cases i <;> (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp; try ring)
      rw [heq]; exact T.add_mem (T.smul_mem _ he2) (T.smul_mem _ he3))
    convert h1 using 1
    ext i; rw [act_sub_dm, act_sub_dm, act_smul_dm, act_smul_dm, act_single_dm, act_single_dm, act_single_dm]
    fin_cases i <;> (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp; try ring)
  exact ⟨he2, he3, he04⟩

/-- **Iterative closure on `w01` / `cancel` (`p ≠ 0`, arbitrary `q`), Face 3:**
Any submodule `T ⊆ (Fin 7 → K)` closed under `J₁ J₃⁻¹` contains the hyperplane `{e : e 6 = 0}`
(`e₀, e₁, e₂, e₃, e₄, e₅ ∈ T`, so `W(1, 3) = span(l₃)` — plugs directly into `RegCascade.reg_false_of_order`!). -/
theorem closure_pne_face3 {p q : K} (hp : p ≠ 0) (T : Submodule K (Fin 7 → K))
    (hclos : ∀ n : Fin 11 → K, RegCascade.act (stratumJac p q 2) n ∈ T → RegCascade.act (stratumJac p q 0) n ∈ T) :
    ∀ e : Fin 7 → K, e 6 = 0 → e ∈ T := by
  have he1 : Pi.single (1 : Fin 7) (1 : K) ∈ T := by
    have h1 := hclos (Pi.single 5 1) (by
      have hz : RegCascade.act (stratumJac p q 2) (Pi.single 5 1) = 0 := by
        ext i; rw [act_single_dm]; fin_cases i <;>
          (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; ring)
      rw [hz]; exact T.zero_mem)
    convert h1 using 1
    ext i; rw [act_single_dm]; fin_cases i <;>
      (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp)
  have he3 : Pi.single (3 : Fin 7) (1 : K) ∈ T := by
    have h1 := hclos (Pi.single 7 1) (by
      have hz : RegCascade.act (stratumJac p q 2) (Pi.single 7 1) = 0 := by
        ext i; rw [act_single_dm]; fin_cases i <;>
          (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; ring)
      rw [hz]; exact T.zero_mem)
    convert h1 using 1
    ext i; rw [act_single_dm]; fin_cases i <;>
      (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp)
  have he5 : Pi.single (5 : Fin 7) (1 : K) ∈ T := by
    have h1 := hclos (Pi.single 9 1) (by
      have hz : RegCascade.act (stratumJac p q 2) (Pi.single 9 1) = 0 := by
        ext i; rw [act_single_dm]; fin_cases i <;>
          (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; ring)
      rw [hz]; exact T.zero_mem)
    convert h1 using 1
    ext i; rw [act_single_dm]; fin_cases i <;>
      (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp)
  have he2 : Pi.single (2 : Fin 7) (1 : K) ∈ T := by
    have h1 := hclos (Pi.single 6 1) (by
      have heq : RegCascade.act (stratumJac p q 2) (Pi.single 6 1) = Pi.single 1 1 := by
        ext i; rw [act_single_dm]; fin_cases i <;>
          (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp)
      rw [heq]; exact he1)
    convert h1 using 1
    ext i; rw [act_single_dm]; fin_cases i <;>
      (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp)
  have he4 : Pi.single (4 : Fin 7) (1 : K) ∈ T := by
    let n : Fin 11 → K := -Pi.single 2 1 + q • Pi.single 8 1 + p • Pi.single 10 1
    have h1 := hclos n (by
      have heq : RegCascade.act (stratumJac p q 2) n = q • Pi.single 2 1 + p • Pi.single 3 1 + p • Pi.single 5 1 := by
        ext i; dsimp only [n]
        rw [act_add_dm, act_add_dm, act_neg_dm, act_smul_dm, act_smul_dm, act_single_dm, act_single_dm, act_single_dm]
        fin_cases i <;> (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp; try ring)
      rw [heq]; exact T.add_mem (T.add_mem (T.smul_mem _ he2) (T.smul_mem _ he3)) (T.smul_mem _ he5))
    have hJ1 : RegCascade.act (stratumJac p q 0) n = p • Pi.single 4 1 + (-q) • Pi.single 5 1 := by
      ext i; dsimp only [n]
      rw [act_add_dm, act_add_dm, act_neg_dm, act_smul_dm, act_smul_dm, act_single_dm, act_single_dm, act_single_dm]
      fin_cases i <;> (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp; try ring)
    rw [hJ1] at h1
    have hp4 : p • Pi.single (4 : Fin 7) (1 : K) ∈ T := by
      have h2 := T.add_mem h1 (T.smul_mem q he5)
      convert h2 using 1; ext i; fin_cases i <;> simp
    have h3 := T.smul_mem p⁻¹ hp4
    rwa [smul_smul, inv_mul_cancel₀ hp, one_smul] at h3
  have he0 : Pi.single (0 : Fin 7) (1 : K) ∈ T := by
    let n : Fin 11 → K := Pi.single 1 1 - p • Pi.single 8 1
    have h1 := hclos n (by
      have heq : RegCascade.act (stratumJac p q 2) n = (-p) • Pi.single 2 1 + p • Pi.single 5 1 := by
        ext i; dsimp only [n]
        rw [act_sub_dm, act_smul_dm, act_single_dm, act_single_dm]
        fin_cases i <;> (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp; try ring)
      rw [heq]; exact T.add_mem (T.smul_mem _ he2) (T.smul_mem _ he5))
    have hJ1 : RegCascade.act (stratumJac p q 0) n =
        Pi.single 0 1 + p • Pi.single 4 1 + p • Pi.single 5 1 := by
      ext i; dsimp only [n]
      rw [act_sub_dm, act_smul_dm, act_single_dm, act_single_dm]
      fin_cases i <;> (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp; try ring)
    rw [hJ1] at h1
    have h2 := T.sub_mem (T.sub_mem h1 (T.smul_mem p he5)) (T.smul_mem p he4)
    convert h2 using 1; ext i; fin_cases i <;> simp
  intro e he6
  have hdecomp : e = e 0 • Pi.single 0 1 + e 1 • Pi.single 1 1 + e 2 • Pi.single 2 1 +
      e 3 • Pi.single 3 1 + e 4 • Pi.single 4 1 + e 5 • Pi.single 5 1 := by
    ext i; fin_cases i <;> simp [he6]
  rw [hdecomp]
  exact T.add_mem (T.add_mem (T.add_mem (T.add_mem (T.add_mem
    (T.smul_mem _ he0) (T.smul_mem _ he1)) (T.smul_mem _ he2))
    (T.smul_mem _ he3)) (T.smul_mem _ he4)) (T.smul_mem _ he5)

/-- **Iterative closure on `w01` / `cancel` (`p ≠ 0`, arbitrary `q`), Face 4:**
Any submodule `T ⊆ (Fin 7 → K)` closed under `J₁ J₄⁻¹` is the ENTIRE space `Fin 7 → K`
(`W(1, 4) = 0` — plugs directly into `RegCascade.reg_false_of_order` with `lam = 0`!). -/
theorem closure_pne_face4 {p q : K} (hp : p ≠ 0) (T : Submodule K (Fin 7 → K))
    (hclos : ∀ n : Fin 11 → K, RegCascade.act (stratumJac p q 3) n ∈ T → RegCascade.act (stratumJac p q 0) n ∈ T) :
    ∀ e : Fin 7 → K, e ∈ T := by
  have he1 : Pi.single (1 : Fin 7) (1 : K) ∈ T := by
    have h1 := hclos (Pi.single 5 1) (by
      have hz : RegCascade.act (stratumJac p q 3) (Pi.single 5 1) = 0 := by
        ext i; rw [act_single_dm]; fin_cases i <;>
          (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; ring)
      rw [hz]; exact T.zero_mem)
    convert h1 using 1
    ext i; rw [act_single_dm]; fin_cases i <;>
      (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp)
  have he2 : Pi.single (2 : Fin 7) (1 : K) ∈ T := by
    have h1 := hclos (Pi.single 6 1) (by
      have hz : RegCascade.act (stratumJac p q 3) (Pi.single 6 1) = 0 := by
        ext i; rw [act_single_dm]; fin_cases i <;>
          (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; ring)
      rw [hz]; exact T.zero_mem)
    convert h1 using 1
    ext i; rw [act_single_dm]; fin_cases i <;>
      (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp)
  have he6 : Pi.single (6 : Fin 7) (1 : K) ∈ T := by
    have h1 := hclos (Pi.single 8 1) (by
      have hz : RegCascade.act (stratumJac p q 3) (Pi.single 8 1) = 0 := by
        ext i; rw [act_single_dm]; fin_cases i <;>
          (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; ring)
      rw [hz]; exact T.zero_mem)
    convert h1 using 1
    ext i; rw [act_single_dm]; fin_cases i <;>
      (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp)
  have he3 : Pi.single (3 : Fin 7) (1 : K) ∈ T := by
    have h1 := hclos (Pi.single 7 1) (by
      have heq : RegCascade.act (stratumJac p q 3) (Pi.single 7 1) = Pi.single 1 1 := by
        ext i; rw [act_single_dm]; fin_cases i <;>
          (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp)
      rw [heq]; exact he1)
    convert h1 using 1
    ext i; rw [act_single_dm]; fin_cases i <;>
      (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp)
  have he5 : Pi.single (5 : Fin 7) (1 : K) ∈ T := by
    have h1 := hclos (Pi.single 9 1) (by
      have heq : RegCascade.act (stratumJac p q 3) (Pi.single 9 1) = Pi.single 2 1 + Pi.single 6 1 := by
        ext i; rw [act_single_dm]; fin_cases i <;>
          (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp)
      rw [heq]; exact T.add_mem he2 he6)
    convert h1 using 1
    ext i; rw [act_single_dm]; fin_cases i <;>
      (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp)
  have he4 : Pi.single (4 : Fin 7) (1 : K) ∈ T := by
    let n : Fin 11 → K := Pi.single 2 1 - p • Pi.single 10 1
    have h1 := hclos n (by
      have heq : RegCascade.act (stratumJac p q 3) n = (-p) • Pi.single 3 1 + (-p) • Pi.single 5 1 + q • Pi.single 6 1 := by
        ext i; dsimp only [n]
        rw [act_sub_dm, act_smul_dm, act_single_dm, act_single_dm]
        fin_cases i <;> (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp; try ring)
      rw [heq]; exact T.add_mem (T.add_mem (T.smul_mem _ he3) (T.smul_mem _ he5)) (T.smul_mem _ he6))
    have hJ1 : RegCascade.act (stratumJac p q 0) n = (-p) • Pi.single 4 1 + q • Pi.single 5 1 + q • Pi.single 6 1 := by
      ext i; dsimp only [n]
      rw [act_sub_dm, act_smul_dm, act_single_dm, act_single_dm]
      fin_cases i <;> (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp; try ring)
    rw [hJ1] at h1
    have h2 := T.sub_mem (T.sub_mem h1 (T.smul_mem q he6)) (T.smul_mem q he5)
    have hmp : (-p) • Pi.single (4 : Fin 7) (1 : K) ∈ T := by
      convert h2 using 1; ext i; fin_cases i <;> simp
    have h3 := T.smul_mem (-p)⁻¹ hmp
    rwa [smul_smul, inv_mul_cancel₀ (neg_ne_zero.mpr hp), one_smul] at h3
  have he0 : Pi.single (0 : Fin 7) (1 : K) ∈ T := by
    let n : Fin 11 → K := Pi.single 1 1 - p • Pi.single 9 1
    have h1 := hclos n (by
      have heq : RegCascade.act (stratumJac p q 3) n = (-p) • Pi.single 2 1 + p • Pi.single 5 1 := by
        ext i; dsimp only [n]
        rw [act_sub_dm, act_smul_dm, act_single_dm, act_single_dm]
        fin_cases i <;> (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp; try ring)
      rw [heq]; exact T.add_mem (T.smul_mem _ he2) (T.smul_mem _ he5))
    have hJ1 : RegCascade.act (stratumJac p q 0) n = Pi.single 0 1 + p • Pi.single 4 1 + p • Pi.single 6 1 := by
      ext i; dsimp only [n]
      rw [act_sub_dm, act_smul_dm, act_single_dm, act_single_dm]
      fin_cases i <;> (dsimp [stratumJac, genericJac, upDirectIdx, upSolveFace, lowVarSlot, lowVarIdx]; simp; try ring)
    rw [hJ1] at h1
    have h2 := T.sub_mem (T.sub_mem h1 (T.smul_mem p he6)) (T.smul_mem p he4)
    convert h2 using 1; ext i; fin_cases i <;> simp
  intro e
  have hdecomp : e = e 0 • Pi.single 0 1 + e 1 • Pi.single 1 1 + e 2 • Pi.single 2 1 +
      e 3 • Pi.single 3 1 + e 4 • Pi.single 4 1 + e 5 • Pi.single 5 1 + e 6 • Pi.single 6 1 := by
    ext i; fin_cases i <;> simp
  rw [hdecomp]
  exact T.add_mem (T.add_mem (T.add_mem (T.add_mem (T.add_mem (T.add_mem
    (T.smul_mem _ he0) (T.smul_mem _ he1)) (T.smul_mem _ he2))
    (T.smul_mem _ he3)) (T.smul_mem _ he4)) (T.smul_mem _ he5)) (T.smul_mem _ he6)

end DominanceAndClosures

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
