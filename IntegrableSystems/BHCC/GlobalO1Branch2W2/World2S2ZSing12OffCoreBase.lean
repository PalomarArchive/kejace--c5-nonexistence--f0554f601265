/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreLink
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing02RLBase

/-!
# Off-Core Infrastructure for `Sing {1,2}` Closure

This module provides the shared, reusable machinery to close all 14 off-core residual leaves of
`O1SingCell12` (`O1OpenAssembly12Sing.lean`) unconditionally:

1. **Direction-reversal (`revDirPoly`) transport** (`o1Sing12Z5b_of_Z4a`, `o1Sing12Z5a_of_Z4b`,
   `o1Sing12Z5c_of_Z4c`, `o1Sing12Z1163_of_Z1133`, `o1Sing12Z11105_of_Z1157`), cutting the
   15 leaves down to 10.
2. **2-parameter diagonal torus scaling** `(g₁, t) ∈ (K^×)²` on `s12Nu`, proving invariance of
   `S03Onto`, `RLDualInv`, and `DeltaDirection` so every leaf certificate operates on normalized
   coordinates `(g₁ = 1, g₂ = ρ)` and normalized pivot `aᵢ = 1` or `cᵢ = 1`.
3. **Unconditional `RegCascade` (Theorem R) consumers** (`s12_reg_false_of_closure`,
   `s12_reg_false_of_dom123`), where `Dom = {1, 2, 3}` automatically implies usability of all five
   faces from `AnchorTwoData` with zero L1/L3 certificates.
4. **Elementary multiaffine resultant L1 theorem** (`s12_link_of_rank14_delta`):
   `rank(J_d | T Δ_{c,c+1}) ≥ 14` implies `deltaMap c (hatA Q d) ≠ 0 ∨ deltaMap c (hatB Q d) ≠ 0`.
5. **General VAN-surjectivity kill** (`s12_false_of_van_surj`) and **`⟨l₁, l₂⟩` unipotent-shear
   kill** (`s12_false_of_l1l2_shear`), closing all 13 non-R branches across all degrees `r ≥ 1`.
-/

@[expose] public section

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12OffCore

open MvPolynomial Matrix IntegrableSystems.Cube
open Function hiding eval
open IntegrableSystems.BHCC IntegrableSystems.BHCC.Quadric IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1 IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
open UnitLinks

variable {K : Type*} [Field K]

/-! ### Section 1: `revDirPoly` Transport for `Sing {1,2}` Leaves -/

/-- Reversal permutation on the 6 weight-2 vertex indices (`w23 ↔ w01`, `w13 ↔ w02`, `w12, w03` fixed). -/
def revW2Idx : Fin 6 → Fin 6 := ![5, 4, 2, 3, 1, 0]

theorem revVertex_singV (p : Fin 4) : revVertex (singV p) = singV p.rev := by
  fin_cases p <;> decide

theorem revVertex_w2V (r : Fin 6) : revVertex (w2V r) = w2V (revW2Idx r) := by
  fin_cases r <;> decide

private theorem pderiv_revDirPoly (Q : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    pderiv v (revDirPoly Q) = revDirPoly (pderiv (revVertex v) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [revDirPoly]
  | add p q hp hq => simp only [revDirPoly, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p w hp =>
    simp only [revDirPoly, map_mul, rename_X, Derivation.leibniz, smul_eq_mul, pderiv_X] at hp ⊢
    rw [hp]
    by_cases hvw : revVertex w = v
    · have hweq : w = revVertex v := by rw [← revVertex_involutive w, hvw]
      subst hweq
      simp [revVertex_involutive]
    · have hne : w ≠ revVertex v := fun h ↦ hvw (by rw [h, revVertex_involutive])
      rw [Pi.single_eq_of_ne hvw, Pi.single_eq_of_ne hne]
      simp

private theorem eval_pderiv_revDirPoly_splitProfX {Q : MvPolynomial (Vertex 4) K}
    (x : Fin 4 → K) (v : Vertex 4) :
    eval (splitProfX (revDirPoly Q) x) (pderiv v (revDirPoly Q)) =
      eval (splitProfX Q x) (pderiv (revVertex v) Q) := by
  have hsp : splitProfX (revDirPoly Q) x = splitProfX Q x := by
    funext w
    simp only [splitProfX, layerProfileLower, splitTuple, x4Val, x5Val, shift4Val,
      allDegBeta_revDirPoly, allDegAlpha_revDirPoly]
  rw [hsp, pderiv_revDirPoly, revDirPoly, eval_rename]
  have hcomp : splitProfX Q x ∘ revVertex = splitProfX Q x := by
    funext w
    simp only [Function.comp_apply, splitProfX, layerProfileLower, splitTuple, weight_revVertex]
  rw [hcomp]

theorem normC_revDirPoly (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (p : Fin 4) :
    normC (revDirPoly Q) x p = normC Q x p.rev := by
  simp only [normC, allDegA_revDirPoly, eval_pderiv_revDirPoly_splitProfX, revVertex_singV]

theorem normA_revDirPoly (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (r : Fin 6) :
    normA (revDirPoly Q) x r = normA Q x (revW2Idx r) := by
  simp only [normA, allDegA_revDirPoly, eval_pderiv_revDirPoly_splitProfX, revVertex_w2V]

theorem normG_revDirPoly (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (q : Fin 4) :
    normG (revDirPoly Q) x q = normG Q x q.rev := by
  simp only [normG, allDegA_revDirPoly, eval_pderiv_revDirPoly_splitProfX, revVertex_lagW3]

theorem singW3SuppEq_12_revDirPoly {Q : MvPolynomial (Vertex 4) K}
    (hT : SingW3SuppEq Q {1, 2}) : SingW3SuppEq (revDirPoly Q) {1, 2} := by
  have him : ({1, 2} : Finset (Fin 4)).image Fin.rev = {1, 2} := by decide
  simpa only [him] using singW3SuppEq_revDirPoly hT

theorem nondegOnW3_12_revDirPoly {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K} :
    NondegOnW3 (revDirPoly Q) {1, 2} x ↔ NondegOnW3 Q {1, 2} x := by
  simp only [NondegOnW3, allDegAlpha_revDirPoly, allDegA_revDirPoly]
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun q hq ↦ ?_⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun q hq ↦ ?_⟩⟩
  · have hqr : q.rev ∈ ({1, 2} : Finset (Fin 4)) := by
      fin_cases q <;> simp_all
    have h := h3 q.rev hqr
    rwa [clearedGradX_revDirPoly, revVertex_lagW3, Fin.rev_rev] at h
  · have hqr : q.rev ∈ ({1, 2} : Finset (Fin 4)) := by
      fin_cases q <;> simp_all
    rw [clearedGradX_revDirPoly, revVertex_lagW3]
    exact h3 q.rev hqr

theorem sing12Z5b_of_Z4a [CharZero K] [IsAlgClosed K]
    (h4a : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {1, 2} →
      (∀ x : Fin 4 → K, NondegOnW3 Q {1, 2} x →
        S12Z4a (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
          (normA Q x 0) (normA Q x 2) (normA Q x 4) (normA Q x 5)) → False) :
    ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {1, 2} →
      (∀ x : Fin 4 → K, NondegOnW3 Q {1, 2} x →
        S12Z5b (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
          (normA Q x 0) (normA Q x 1) (normA Q x 2) (normA Q x 5)) → False := by
  intro Q h hT hall
  refine h4a (revDirPoly Q) (singData_revDirPoly h) (singW3SuppEq_12_revDirPoly hT) fun x hx ↦ ?_
  have h5b := hall x (nondegOnW3_12_revDirPoly.mp hx)
  rcases h5b with ⟨ha5, ha2, ha1, ha0, hc3, hc2, hc1, hc0⟩
  simp only [S12Z4a, normC_revDirPoly, normA_revDirPoly, revW2Idx]
  exact ⟨ha0, ha1, ha2, ha5, hc0, hc1, hc2, hc3⟩

theorem sing12Z5a_of_Z4b [CharZero K] [IsAlgClosed K]
    (h4b : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {1, 2} →
      (∀ x : Fin 4 → K, NondegOnW3 Q {1, 2} x →
        S12Z4b (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
          (normA Q x 1) (normA Q x 2) (normA Q x 4) (normA Q x 5)) → False) :
    ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {1, 2} →
      (∀ x : Fin 4 → K, NondegOnW3 Q {1, 2} x →
        S12Z5a (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
          (normA Q x 0) (normA Q x 1) (normA Q x 2) (normA Q x 4)) → False := by
  intro Q h hT hall
  refine h4b (revDirPoly Q) (singData_revDirPoly h) (singW3SuppEq_12_revDirPoly hT) fun x hx ↦ ?_
  have h5a := hall x (nondegOnW3_12_revDirPoly.mp hx)
  rcases h5a with ⟨ha4, ha2, ha1, ha0, hc3, hc2, hc1, hc0⟩
  simp only [S12Z4b, normC_revDirPoly, normA_revDirPoly, revW2Idx]
  exact ⟨ha0, ha1, ha2, ha4, hc0, hc1, hc2, hc3⟩

theorem sing12Z5c_of_Z4c [CharZero K] [IsAlgClosed K]
    (h4c : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {1, 2} →
      (∀ x : Fin 4 → K, NondegOnW3 Q {1, 2} x →
        S12Z4c (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
          (normA Q x 0) (normA Q x 1) (normA Q x 2) (normA Q x 4) (normA Q x 5)) → False) :
    ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {1, 2} →
      (∀ x : Fin 4 → K, NondegOnW3 Q {1, 2} x →
        S12Z5c (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
          (normA Q x 0) (normA Q x 1) (normA Q x 2) (normA Q x 4) (normA Q x 5)) → False := by
  intro Q h hT hall
  refine h4c (revDirPoly Q) (singData_revDirPoly h) (singW3SuppEq_12_revDirPoly hT) fun x hx ↦ ?_
  have h5c := hall x (nondegOnW3_12_revDirPoly.mp hx)
  rcases h5c with ⟨ha45, ha2, ha1, ha0, hc3, hc2, hc1, hc0⟩
  simp only [S12Z4c, normC_revDirPoly, normA_revDirPoly]
  exact ⟨ha0, ha1, ha2, by change normA Q x 5 + normA Q x 4 = 0; linear_combination ha45,
    hc0, hc1, hc2, hc3⟩

theorem sing12Z1163_of_Z1133 [CharZero K] [IsAlgClosed K]
    (h1133 : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {1, 2} →
      (∀ x : Fin 4 → K, NondegOnW3 Q {1, 2} x →
        S12Z1133 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
          (normA Q x 0) (normA Q x 1) (normA Q x 2) (normA Q x 4) (normA Q x 5)
          (normG Q x 1) (normG Q x 2)) → False) :
    ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {1, 2} →
      (∀ x : Fin 4 → K, NondegOnW3 Q {1, 2} x →
        S12Z1163 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
          (normA Q x 0) (normA Q x 1) (normA Q x 2) (normA Q x 4) (normA Q x 5)
          (normG Q x 1) (normG Q x 2)) → False := by
  intro Q h hT hall
  refine h1133 (revDirPoly Q) (singData_revDirPoly h) (singW3SuppEq_12_revDirPoly hT) fun x hx ↦ ?_
  have h63 := hall x (nondegOnW3_12_revDirPoly.mp hx)
  rcases h63 with ⟨ha5, ha4, ha2, ha1, ha0, hc123, hc0, hrel⟩
  simp only [S12Z1133, normC_revDirPoly, normA_revDirPoly, normG_revDirPoly]
  refine ⟨ha0, ha1, ha2, ha4, ha5, hc0,
    by change normC Q x 3 + normC Q x 2 + normC Q x 1 = 0; linear_combination hc123, ?_⟩
  change normC Q x 2 * normG Q x 2 - normC Q x 1 * normG Q x 1 = 0
  linear_combination hrel - normG Q x 1 * hc123

theorem sing12Z11105_of_Z1157 [CharZero K] [IsAlgClosed K]
    (h1157 : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {1, 2} →
      (∀ x : Fin 4 → K, NondegOnW3 Q {1, 2} x →
        S12Z1157 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
          (normA Q x 0) (normA Q x 1) (normA Q x 2) (normA Q x 4) (normA Q x 5)
          (normG Q x 1) (normG Q x 2)) → False) :
    ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {1, 2} →
      (∀ x : Fin 4 → K, NondegOnW3 Q {1, 2} x →
        S12Z11105 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
          (normA Q x 0) (normA Q x 1) (normA Q x 2) (normA Q x 4) (normA Q x 5)
          (normG Q x 1) (normG Q x 2)) → False := by
  intro Q h hT hall
  refine h1157 (revDirPoly Q) (singData_revDirPoly h) (singW3SuppEq_12_revDirPoly hT) fun x hx ↦ ?_
  have h105 := hall x (nondegOnW3_12_revDirPoly.mp hx)
  rcases h105 with ⟨hg12, ha45, ha25, ha1, ha0, hc3, hc2, hc1, hc0⟩
  simp only [S12Z1157, normC_revDirPoly, normA_revDirPoly, normG_revDirPoly]
  refine ⟨by change normG Q x 2 + normG Q x 1 = 0; linear_combination hg12, ha0, ha1, ?_, ?_,
    hc0, hc1, hc2, hc3⟩
  · change normA Q x 4 + normA Q x 2 = 0
    linear_combination ha45 + ha25
  · change normA Q x 5 - normA Q x 2 = 0
    linear_combination -ha25

/-! ### Section 2: 2-Parameter Diagonal Torus Scaling on `s12Nu` -/

/-- Row scaling weights for `(g₁, t) ∈ (K^×)²`. -/
def s12RowSc (g1 t : K) (r : Fin 15) : K :=
  if r.val = 0 then t ^ 2
  else if r.val < 5 then t
  else if r.val < 11 then 1
  else g1

/-- Column scaling weights for `t ∈ K^×` (depends only on subset size). -/
def s12ColSc (t : K) (col : Fin 26) : K :=
  if col.val = 0 then 1
  else if col.val < 6 then t ^ 2
  else if col.val < 16 then t
  else 1

theorem s12RowSc_ne_zero {g1 t : K} (hg1 : g1 ≠ 0) (ht : t ≠ 0) (r : Fin 15) :
    s12RowSc g1 t r ≠ 0 := by
  fin_cases r <;> simp [s12RowSc, hg1, ht]

theorem s12ColSc_ne_zero {t : K} (ht : t ≠ 0) (col : Fin 26) : s12ColSc t col ≠ 0 := by
  fin_cases col <;> simp [s12ColSc, ht]

/-- Torus-scaled `s12Nu` gradient: `(c · t²/g₁, a · t/g₁, 1, g₂/g₁)`. -/
def s12NuSc (g1 t c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2 : K) : Fin 15 → K :=
  s12Nu (c0 * t ^ 2 / g1) (c1 * t ^ 2 / g1) (c2 * t ^ 2 / g1) (c3 * t ^ 2 / g1)
    (a0 * t / g1) (a1 * t / g1) (a2 * t / g1) (a3 * t / g1) (a4 * t / g1) (a5 * t / g1)
    1 (g2 / g1)

private theorem s03EntryCode_weight_compat :
    ∀ (d : Fin 5) (r : Fin 15) (col : Fin 26),
      (match s03EntryCode d r col with
      | none => true
      | some none =>
        (r.val = 0 && (0 < col.val && col.val < 6)) ||
        (0 < r.val && r.val < 5 && (5 < col.val && col.val < 16)) ||
        (4 < r.val && r.val < 11 && 15 < col.val)
      | some (some k) =>
        10 < r.val &&
        ((k.val = 0 && col.val = 0) ||
         (0 < k.val && k.val < 5 && (0 < col.val && col.val < 6)) ||
         (4 < k.val && k.val < 11 && (5 < col.val && col.val < 16)) ||
         (10 < k.val && 15 < col.val))) = true := by
  decide

theorem tauMat_torusScale {g1 t : K} (hg1 : g1 ≠ 0)
    (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2 : K) (d : Fin 5) (r : Fin 15) (col : Fin 26) :
    tauMat (fun _ ↦ s12Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g1 g2) d r col * s12ColSc t col =
      s12RowSc g1 t r *
        tauMat (fun _ ↦ s12NuSc g1 t c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2) d r col := by
  rw [tauMat_const_eq_s03EntryCode, tauMat_const_eq_s03EntryCode]
  have hcomp := s03EntryCode_weight_compat d r col
  cases hcode : s03EntryCode d r col with
  | none => simp
  | some opt =>
    rw [hcode] at hcomp
    cases opt with
    | none =>
      fin_cases r <;> fin_cases col <;>
        simp_all [s12RowSc, s12ColSc]
    | some k =>
      have hr11 : 10 < r.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcomp
        exact hcomp.1
      have hr_sc : s12RowSc g1 t r = g1 := by
        unfold s12RowSc
        have h0 : r.val ≠ 0 := by omega
        have h5 : ¬ r.val < 5 := by omega
        have h11 : ¬ r.val < 11 := by omega
        simp [h0, h5, h11]
      rw [hr_sc]
      fin_cases k <;> fin_cases col <;>
        simp_all [s12ColSc, s12Nu, s12NuSc, mul_div_cancel₀ _ hg1]

theorem s03Pair_torusScale {g1 t : K} (hg1 : g1 ≠ 0)
    (c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2 : K) (U : Fin 15 → K) (d : Fin 5) (x : Fin 26 → K) :
    s03Pair U (s12Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g1 g2) d (fun col ↦ s12ColSc t col * x col) =
      s03Pair (fun r ↦ s12RowSc g1 t r * U r)
        (s12NuSc g1 t c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2) d x := by
  rw [s03Pair_eq_dot, s03Pair_eq_dot]
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun col _ ↦ ?_
  have hm := tauMat_torusScale hg1 (t := t) c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2 d r col
  calc
    U r * (tauMat (fun _ ↦ s12Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g1 g2) d r col * (s12ColSc t col * x col))
      = U r * ((tauMat (fun _ ↦ s12Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g1 g2) d r col * s12ColSc t col) * x col) := by ring
    _ = U r * ((s12RowSc g1 t r * tauMat (fun _ ↦ s12NuSc g1 t c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2) d r col) * x col) := by rw [hm]
    _ = s12RowSc g1 t r * U r * (tauMat (fun _ ↦ s12NuSc g1 t c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2) d r col * x col) := by ring

theorem s03Onto_of_torusScale {g1 t : K} (hg1 : g1 ≠ 0) (ht : t ≠ 0)
    {c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2 : K} {d : Fin 5}
    (h : S03Onto (s12NuSc g1 t c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2) d) :
    S03Onto (s12Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g1 g2) d := by
  intro U hU
  have hU' : ∀ col : Fin 26,
      s03Col (fun r ↦ s12RowSc g1 t r * U r)
        (s12NuSc g1 t c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2) d col = 0 := by
    intro col
    have h1 := s03Pair_torusScale hg1 (t := t) c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2 U d (Pi.single col 1)
    have h2 : s03Pair U (s12Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g1 g2) d
        (fun c ↦ s12ColSc t c * (Pi.single col (1 : K) : Fin 26 → K) c) =
        s12ColSc t col * s03Col U (s12Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g1 g2) d col := by
      rw [s03Pair, Finset.sum_eq_single col]
      · simp; ring
      · intro c _ hne; simp [hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have h3 : s03Pair (fun r ↦ s12RowSc g1 t r * U r)
        (s12NuSc g1 t c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2) d (Pi.single col 1) =
        s03Col (fun r ↦ s12RowSc g1 t r * U r)
          (s12NuSc g1 t c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2) d col := by
      rw [s03Pair, Finset.sum_eq_single col]
      · simp
      · intro c _ hne; simp [hne]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [h2, h3, hU col, mul_zero] at h1
    exact h1.symm
  have hzero := h (fun r ↦ s12RowSc g1 t r * U r) hU'
  funext r
  have hr := congrFun hzero r
  exact (mul_eq_zero.mp hr).resolve_left (s12RowSc_ne_zero hg1 ht r)

theorem rlDualInv_torusScale {g1 t : K} (hg1 : g1 ≠ 0)
    {c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2 : K} {Dom Src : Finset (Fin 5)}
    {W : Set (Fin 15 → K)}
    (hW : RLDualInv Dom Src (s12Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g1 g2) W) :
    RLDualInv Dom Src (s12NuSc g1 t c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2)
      {V | ∃ U ∈ W, V = fun r ↦ s12RowSc g1 t r * U r} := by
  intro i hi j hj x hx V hV
  rcases hV with ⟨U, hU, rfl⟩
  rw [← s03Pair_torusScale hg1 (t := t)]
  refine hW i hi j hj (fun col ↦ s12ColSc t col * x col) (fun U' hU' ↦ ?_) U hU
  rw [s03Pair_torusScale hg1 (t := t)]
  exact hx _ ⟨U', hU', rfl⟩

private theorem s12ColSc_deltaColumn :
    ∀ (c : Fin 4) (col : Fin 26),
      (col.val = 0 ↔ (deltaColumn c col).val = 0) ∧
      (col.val < 6 ↔ (deltaColumn c col).val < 6) ∧
      (col.val < 16 ↔ (deltaColumn c col).val < 16) := by
  decide

theorem s12ColSc_delta (t : K) (c : Fin 4) (col : Fin 26) :
    s12ColSc t (deltaColumn c col) = s12ColSc t col := by
  obtain ⟨h0, h6, h16⟩ := s12ColSc_deltaColumn c col
  simp only [s12ColSc, h0, h6, h16]

theorem deltaDirection_colSc (t : K) {c : Fin 4} {x : Fin 26 → K}
    (hx : DeltaDirection c x) : DeltaDirection c (fun col ↦ s12ColSc t col * x col) := by
  intro col
  dsimp only
  rw [s12ColSc_delta, hx col]

theorem exists_sq_eq_ne_zero [IsAlgClosed K] {a : K} (ha : a ≠ 0) :
    ∃ t : K, t ≠ 0 ∧ t ^ 2 = a := by
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq a (by norm_num : 0 < 2)
  refine ⟨t, fun hz ↦ ha (by rw [← ht, hz]; norm_num), ht⟩

/-! ### Section 3: Unconditional Consumers for Theorem R, VAN-SURJ, and `⟨l₁, l₂⟩`-Shear -/

/-- Off-core point extraction: any `Sing {1,2}` polynomial either lies on the core (contradicting
`false_of_sing12_core`) or admits a nondegenerate point with `(normC, normA) ≠ (0, 0)`. -/
theorem exists_offcore_point [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hT : SingW3SuppEq Q {1, 2}) :
    ∃ x : Fin 4 → K, NondegOnW3 Q {1, 2} x ∧
      normG Q x 0 = 0 ∧ normG Q x 3 = 0 ∧ normG Q x 1 ≠ 0 ∧ normG Q x 2 ≠ 0 ∧
      ((∃ p : Fin 4, normC Q x p ≠ 0) ∨ (∃ r : Fin 6, normA Q x r ≠ 0)) ∧
      (∀ η i, restrictV4 (tauUp Q (baseInit x) η i) =
        tauMat (fun _ ↦ s12Nu (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
          (normA Q x 0) (normA Q x 1) (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5)
          (normG Q x 1) (normG Q x 2)) i *ᵥ restrictV5 η) := by
  by_contra hall
  push Not at hall
  refine false_of_sing12_core h hT fun x hnd ↦ ?_
  have hα := hnd.1
  have hA := hnd.2.1
  have hgz (q : Fin 4) (hq : clearedGradX Q (lagW3 q) = 0) : normG Q x q = 0 := by
    have hev := eval_clearedGradX Q (lagW3 q) x hα
    rw [hq, map_zero] at hev
    have hp0 : eval (splitProfX Q x) (pderiv (lagW3 q) Q) = 0 :=
      (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero _ hα)
    simp [normG, hp0]
  have hgn (q : Fin 4) (hq : eval x (clearedGradX Q (lagW3 q)) ≠ 0) : normG Q x q ≠ 0 := by
    rw [eval_clearedGradX Q (lagW3 q) x hα] at hq
    have hp := right_ne_zero_of_mul hq
    intro hz
    simp only [normG, div_eq_zero_iff] at hz
    exact hp (neg_eq_zero.mp (hz.resolve_right hA))
  have hg0 : normG Q x 0 = 0 := hgz 0 (by
    by_contra hne0; exact (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))) ((hT 0).mp hne0))
  have hg3 : normG Q x 3 = 0 := hgz 3 (by
    by_contra hne3; exact (by decide : (3 : Fin 4) ∉ ({1, 2} : Finset (Fin 4))) ((hT 3).mp hne3))
  have hg1 : normG Q x 1 ≠ 0 := hgn 1 (hnd.2.2 1 (by decide))
  have hg2 : normG Q x 2 ≠ 0 := hgn 2 (hnd.2.2 2 (by decide))
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) =
      tauMat (fun _ ↦ s12Nu (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3)
        (normA Q x 0) (normA Q x 1) (normA Q x 2) (normA Q x 3) (normA Q x 4) (normA Q x 5)
        (normG Q x 1) (normG Q x 2)) i *ᵥ restrictV5 η := by
    have h0 := tauUp_eq_tauMat_of_hW123 (tauUp_layB_lagW3_eq_w123_of_splitProfX hMA h.hΔ hα hA)
    change ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) =
      tauMat (fun _ ↦ cagVec (normC Q x) (normA Q x) (normG Q x)) i *ᵥ restrictV5 η at h0
    rw [cagVec_eq_s12Nu _ _ _ hg0 hg3] at h0
    exact h0
  by_contra hnotcore
  have hex : (∃ p : Fin 4, normC Q x p ≠ 0) ∨ (∃ r : Fin 6, normA Q x r ≠ 0) := by
    by_contra hnone
    push Not at hnone
    exact hnotcore hnone
  obtain ⟨η, i, hne⟩ := hall x hnd hg0 hg3 hg1 hg2 hex
  exact hne (hG η i)

private theorem pull_ne_zero_of_onto [Infinite K] {σ τ : Type*} [Fintype σ] [Fintype τ]
    {M : σ → τ → K} (honto : Function.Surjective (RegCascade.act M))
    {P : MvPolynomial σ K} (hP : P ≠ 0) : RegCascade.pull M P ≠ 0 := by
  intro h0
  apply hP
  apply MvPolynomial.funext
  intro y
  obtain ⟨u, rfl⟩ := honto y
  have he := congrArg (eval u) h0
  rwa [RegCascade.eval_pull, map_zero] at he

/-- Usability of a face `d` from `AnchorTwoData` when `G d (baseInit x) ≠ 0` and face `2` is onto. -/
theorem usable_of_anchor_ne_zero [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (data : AnchorTwoData Q x)
    (hF0 : ∀ i r, PowerSeries.constantCoeff (regF Q (baseInit x) (upperPoint Q x) i r) = 0)
    (hF1 : ∀ i r, PowerSeries.coeff 1 (regF Q (baseInit x) (upperPoint Q x) i r) =
      RegCascade.linForm (regM Q (baseInit x) i r))
    (honto2 : Function.Surjective (RegCascade.act (regM Q (baseInit x) 2)))
    (a b : K) {r : ℕ}
    (hP : C a * centerA Q x + C b * centerB Q x ∈ idealOfVars (Fin 15) K ^ r)
    (hL : homogeneousComponent r (C a * centerA Q x + C b * centerB Q x) ≠ 0)
    {d : Fin 5} (hGd : eval (baseInit x) (data.G d) ≠ 0) :
    RegCascade.pull (regM Q (baseInit x) d)
      (homogeneousComponent r (C a * centerA Q x + C b * centerB Q x)) ≠ 0 := by
  rw [pencil_transfer_at_two data hF0 hF1 a b hP d]
  exact mul_ne_zero (C_ne_zero.mpr (div_ne_zero hGd data.anchor_unit))
    (pull_ne_zero_of_onto honto2 hL)

/-- An onto face `d` automatically has `eval (baseInit x) (data.G d) ≠ 0`. -/
theorem anchor_G_ne_zero_of_onto [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (data : AnchorTwoData Q x) {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    {d : Fin 5} (honto : S03Onto ν d) :
    eval (baseInit x) (data.G d) ≠ 0 := by
  obtain ⟨hcop, hA0, hB0, -, -, hF0, hF1, -⟩ := sing_reg_setup h hα hA
  have hAne : centerA Q x ≠ 0 := RegCascade.ne_zero_of_isRelPrime_of_eval_zero hcop hB0
  obtain ⟨r, hr, hL, -⟩ := RegCascade.exists_order hAne
  intro hGd0
  have htr := pencil_transfer_at_two data hF0 hF1 1 0 (by simpa using hr) d
  simp only [map_one, one_mul, map_zero, zero_mul, add_zero, hGd0, zero_div] at htr
  exact pull_ne_zero_of_onto (regM_onto hG honto) hL htr

/-- **Theorem R consumer with arbitrary `AnchorTwoData` usability**: if `Dom` is onto, all 5 faces
have `G d ≠ 0`, and `RLDualInv Dom univ` forces every covector into `⟨lam⟩`, then `False`. -/
theorem s12_reg_false_of_closure [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (data : AnchorTwoData Q x) {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    (Dom : Finset (Fin 5)) (honto2 : S03Onto ν 2)
    (honto : ∀ i ∈ Dom, S03Onto ν i)
    (huse : ∀ d : Fin 5, eval (baseInit x) (data.G d) ≠ 0)
    (lam : Fin 15 → K)
    (hclos : ∀ W : Set (Fin 15 → K), RLDualInv Dom Finset.univ ν W →
      ∀ U ∈ W, ∃ s : K, U = s • lam) :
    False := by
  classical
  obtain ⟨hcop, hA0, hB0, -, -, hF0, hF1, hcr⟩ := sing_reg_setup h hα hA
  have honto_reg2 : Function.Surjective (RegCascade.act (regM Q (baseInit x) 2)) :=
    regM_onto hG honto2
  have honto_reg : ∀ i ∈ (Dom : Set (Fin 5)),
      Function.Surjective (RegCascade.act (regM Q (baseInit x) i)) :=
    fun i hi ↦ regM_onto hG (honto i hi)
  have hclos_primal : ∀ T : Submodule K (Fin 15 → K),
      (∀ i ∈ (Dom : Set (Fin 5)), ∀ j ∈ (Set.univ : Set (Fin 5)),
        ∀ n : Vertex 5 → K, RegCascade.act (regM Q (baseInit x) j) n ∈ T →
          RegCascade.act (regM Q (baseInit x) i) n ∈ T) →
      ∀ e : Fin 15 → K, ∑ v, lam v * e v = 0 → e ∈ T := by
    intro T hT e he
    obtain ⟨W, hW1, hW2⟩ := reg_closure_dual hG Dom Finset.univ T
      (fun i hi j _ n hn ↦ hT i hi j (Set.mem_univ _) n hn)
    refine hW2 e fun U hU ↦ ?_
    obtain ⟨s, rfl⟩ := hclos W hW1 U hU
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, he, mul_zero]
  have hAne := RegCascade.ne_zero_of_isRelPrime_of_eval_zero hcop hB0
  have hBne := RegCascade.ne_zero_of_isRelPrime_of_eval_zero hcop.symm hA0
  obtain ⟨a, hAa, hLa, -⟩ := RegCascade.exists_order hAne
  obtain ⟨b, hBb, hLb, -⟩ := RegCascade.exists_order hBne
  rcases le_total a b with hab | hba
  · exact RegCascade.reg_false_of_order
      (regF Q (baseInit x) (upperPoint Q x)) hF0 (regM Q (baseInit x)) hF1
      hcop hA0 a hAa (Ideal.pow_le_pow_right hab hBb) hLa (Dom : Set (Fin 5)) Set.univ
      (fun _ _ ↦ Set.mem_univ _) (fun i _ j _ ↦ hcr i j) honto_reg
      (fun d _ ↦ by
        simpa using usable_of_anchor_ne_zero data hF0 hF1 honto_reg2 1 0
          (by simpa using hAa) (by simpa using hLa) (huse d))
      lam hclos_primal
  · exact RegCascade.reg_false_of_order
      (regF Q (baseInit x) (upperPoint Q x)) hF0 (regM Q (baseInit x)) hF1
      hcop.symm hB0 b hBb (Ideal.pow_le_pow_right hba hAa) hLb (Dom : Set (Fin 5)) Set.univ
      (fun _ _ ↦ Set.mem_univ _) (fun i _ j _ ↦ by linear_combination hcr j i) honto_reg
      (fun d _ ↦ by
        simpa using usable_of_anchor_ne_zero data hF0 hF1 honto_reg2 0 1
          (by simpa using hBb) (by simpa using hLb) (huse d))
      lam hclos_primal

/-- **Automatic `Dom = {1, 2, 3}` Theorem R consumer (ZERO L1/L3 needed!)**:
when faces `1, 2, 3` are onto, `AnchorTwoData` automatically certifies usability of all 5 faces. -/
theorem s12_reg_false_of_dom123 [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) (hg2 : normG Q x 2 ≠ 0) {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    (honto1 : S03Onto ν 1) (honto2 : S03Onto ν 2) (honto3 : S03Onto ν 3)
    (lam : Fin 15 → K)
    (hclos : ∀ W : Set (Fin 15 → K), RLDualInv ({1, 2, 3} : Finset (Fin 5)) Finset.univ ν W →
      ∀ U ∈ W, ∃ s : K, U = s • lam) :
    False := by
  obtain ⟨data⟩ := anchor_two_data_of_singData h hα hA hg1 hg2
  obtain ⟨h01, h34⟩ := anchor_two_links data
  have hG1 := anchor_G_ne_zero_of_onto h hα hA data hG honto1
  have hG3 := anchor_G_ne_zero_of_onto h hα hA data hG honto3
  have huse : ∀ d : Fin 5, eval (baseInit x) (data.G d) ≠ 0 := by
    intro d; fin_cases d
    · change eval (baseInit x) (data.G 0) ≠ 0; rwa [h01]
    · exact hG1
    · exact data.anchor_unit
    · exact hG3
    · change eval (baseInit x) (data.G 4) ≠ 0; rwa [← h34]
  have honto : ∀ i ∈ ({1, 2, 3} : Finset (Fin 5)), S03Onto ν i := by
    intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact honto1
    · exact honto2
    · exact honto3
  exact s12_reg_false_of_closure h hα hA data hG {1, 2, 3} honto2 honto huse lam hclos

/-- Translation-invariance submodule of a leading form `L`, closed under `J_i J_j⁻¹`. -/
private def transSubmodule (L : MvPolynomial (Fin 15) K) : Submodule K (Fin 15 → K) where
  carrier := {t | ∀ (c : K) (y : Fin 15 → K), eval (y + c • t) L = eval y L}
  add_mem' {t1 t2} h1 h2 c y := by
    rw [smul_add, ← add_assoc, h2 c (y + c • t1), h1 c y]
  zero_mem' c y := by simp
  smul_mem' a {t} ht c y := by
    rw [smul_smul]; exact ht (c * a) y

private theorem transSubmodule_closed [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (data : AnchorTwoData Q x)
    (hF0 : ∀ i r, PowerSeries.constantCoeff (regF Q (baseInit x) (upperPoint Q x) i r) = 0)
    (hF1 : ∀ i r, PowerSeries.coeff 1 (regF Q (baseInit x) (upperPoint Q x) i r) =
      RegCascade.linForm (regM Q (baseInit x) i r))
    {r : ℕ} (hAa : centerA Q x ∈ idealOfVars (Fin 15) K ^ r)
    (Dom Src : Finset (Fin 5))
    (honto : ∀ i ∈ Dom, Function.Surjective (RegCascade.act (regM Q (baseInit x) i)))
    (hSrc : ∀ j ∈ Src, eval (baseInit x) (data.G j) ≠ 0) :
    ∀ i ∈ Dom, ∀ j ∈ Src, ∀ n : Vertex 5 → K,
      RegCascade.act (regM Q (baseInit x) j) n ∈
        transSubmodule (homogeneousComponent r (centerA Q x)) →
      RegCascade.act (regM Q (baseInit x) i) n ∈
        transSubmodule (homogeneousComponent r (centerA Q x)) := by
  set L := homogeneousComponent r (centerA Q x)
  have htr (d : Fin 5) (m : Vertex 5 → K) :
      eval (RegCascade.act (regM Q (baseInit x) d) m) L =
        (eval (baseInit x) (data.G d) / eval (baseInit x) (data.G 2)) *
          eval (RegCascade.act (regM Q (baseInit x) 2) m) L := by
    have h1 := pencil_transfer_at_two data hF0 hF1 1 0 (by simpa using hAa) d
    simp only [map_one, one_mul, map_zero, zero_mul, add_zero] at h1
    have h2 := congrArg (eval m) h1
    simpa only [RegCascade.eval_pull, map_mul, eval_C] using h2
  have hact_lin (d : Fin 5) (m1 m2 : Vertex 5 → K) (c : K) :
      RegCascade.act (regM Q (baseInit x) d) (m1 + c • m2) =
        RegCascade.act (regM Q (baseInit x) d) m1 +
          c • RegCascade.act (regM Q (baseInit x) d) m2 := by
    funext v
    simp only [RegCascade.act, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ by ring
  intro i hi j hj n hn c y
  obtain ⟨m, rfl⟩ := honto i hi y
  have hej : eval (baseInit x) (data.G j) / eval (baseInit x) (data.G 2) ≠ 0 :=
    div_ne_zero (hSrc j hj) data.anchor_unit
  have h2_eq : eval (RegCascade.act (regM Q (baseInit x) 2) (m + c • n)) L =
      eval (RegCascade.act (regM Q (baseInit x) 2) m) L := by
    apply mul_left_cancel₀ hej
    rw [← htr j (m + c • n), ← htr j m, hact_lin]
    exact hn c (RegCascade.act (regM Q (baseInit x) j) m)
  rw [← hact_lin, htr i (m + c • n), h2_eq, ← htr i m]

/-- **General VAN-surjectivity kill**: if `G b = 0`, `Dom` is onto, `Src` has `G j ≠ 0`, every
covector `U ∈ W` lies in `span {w 0, ..., w (k-1)}`, and `w ∘ J_b` is surjective, then `False`. -/
theorem s12_false_of_van_surj [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (data : AnchorTwoData Q x) {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    (Dom Src : Finset (Fin 5))
    (honto : ∀ i ∈ Dom, S03Onto ν i)
    (hSrc : ∀ j ∈ Src, eval (baseInit x) (data.G j) ≠ 0)
    {b : Fin 5} (hb : eval (baseInit x) (data.G b) = 0)
    {k : ℕ} (w : Fin k → Fin 15 → K)
    (hclos : ∀ W : Set (Fin 15 → K), RLDualInv Dom Src ν W →
      ∀ U ∈ W, ∃ c : Fin k → K, U = ∑ i : Fin k, c i • w i)
    (hsurj : ∀ y : Fin 15 → K, ∃ u : Fin 26 → K,
      ∀ i : Fin k, s03Pair (w i) ν b u = ∑ r : Fin 15, w i r * y r) :
    False := by
  obtain ⟨hcop, -, hB0, -, -, hF0, hF1, -⟩ := sing_reg_setup h hα hA
  have hAne := RegCascade.ne_zero_of_isRelPrime_of_eval_zero hcop hB0
  obtain ⟨r, hr, hL, -⟩ := RegCascade.exists_order hAne
  set L := homogeneousComponent r (centerA Q x)
  have hT_cl := transSubmodule_closed data hF0 hF1 hr Dom Src
    (fun i hi ↦ regM_onto hG (honto i hi)) hSrc
  obtain ⟨W, hW1, hW2⟩ := reg_closure_dual hG Dom Src (transSubmodule L) hT_cl
  have htr_b (u : Fin 26 → K) : eval (tauMat (fun _ ↦ ν) b *ᵥ u) L = 0 := by
    have h1 := pencil_transfer_at_two data hF0 hF1 1 0 (by simpa using hr) b
    simp only [map_one, one_mul, map_zero, zero_mul, add_zero, hb, zero_div] at h1
    have h2 := congrArg (eval (embedV5 u)) h1
    rw [RegCascade.eval_pull, regM_embedV5 hG, map_zero] at h2
    exact h2
  apply hL
  apply MvPolynomial.funext
  intro y
  rw [map_zero]
  obtain ⟨u, hu⟩ := hsurj y
  let t : Fin 15 → K := y - tauMat (fun _ ↦ ν) b *ᵥ u
  have ht_mem : t ∈ transSubmodule L := by
    refine hW2 t fun U hU ↦ ?_
    obtain ⟨c, rfl⟩ := hclos W hW1 U hU
    have hsum : ∑ r : Fin 15, (∑ i : Fin k, c i • w i) r * t r =
        ∑ i : Fin k, c i * (∑ r : Fin 15, w i r * t r) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hsum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi0 : ∑ r : Fin 15, w i r * t r = 0 := by
      have hsub : ∑ r : Fin 15, w i r * (y r - (tauMat (fun _ ↦ ν) b *ᵥ u) r) =
          (∑ r : Fin 15, w i r * y r) - s03Pair (w i) ν b u := by
        rw [s03Pair_eq_dot, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ by ring
      change ∑ r : Fin 15, w i r * (y r - (tauMat (fun _ ↦ ν) b *ᵥ u) r) = 0
      rw [hsub, hu i, sub_self]
    rw [hi0, mul_zero]
  have hy_eq : y = tauMat (fun _ ↦ ν) b *ᵥ u + (1 : K) • t := by
    funext r; simp [t]
  rw [hy_eq, ht_mem 1 (tauMat (fun _ ↦ ν) b *ᵥ u), htr_b u]

/-- **Unipotent `⟨l₁, l₂⟩`-shear kill (closes ALL `ρ = -1, a₃ = 0` non-R branches at all degrees!)**:
if `W ⊆ span {e₁₂, e₁₃}` and `J₀` acts as `(a, b) ↦ (a + b, b)` while `J₃` acts as
`(a, b) ↦ (a, b + a)` on `(l₁, l₂)`, then no nonzero multiaffine homogeneous leading form exists. -/
theorem s12_false_of_l1l2_shear [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (data : AnchorTwoData Q x) {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    (Dom : Finset (Fin 5))
    (honto : ∀ i ∈ Dom, S03Onto ν i)
    (huse : ∀ j : Fin 5, eval (baseInit x) (data.G j) ≠ 0)
    (hclos : ∀ W : Set (Fin 15 → K), RLDualInv Dom Finset.univ ν W →
      ∀ U ∈ W, ∀ r : Fin 15, r ≠ 12 → r ≠ 13 → U r = 0)
    (hu0 : ∀ a b : K, ∃ u : Fin 26 → K,
      (tauMat (fun _ ↦ ν) 2 *ᵥ u) 12 = a ∧ (tauMat (fun _ ↦ ν) 2 *ᵥ u) 13 = b ∧
      (tauMat (fun _ ↦ ν) 0 *ᵥ u) 12 = a + b ∧ (tauMat (fun _ ↦ ν) 0 *ᵥ u) 13 = b)
    (hu3 : ∀ a b : K, ∃ u : Fin 26 → K,
      (tauMat (fun _ ↦ ν) 2 *ᵥ u) 12 = a ∧ (tauMat (fun _ ↦ ν) 2 *ᵥ u) 13 = b ∧
      (tauMat (fun _ ↦ ν) 3 *ᵥ u) 12 = a ∧ (tauMat (fun _ ↦ ν) 3 *ᵥ u) 13 = b + a) :
    False := by
  obtain ⟨hcop, hA0, hB0, hAma, -, hF0, hF1, -⟩ := sing_reg_setup h hα hA
  have hAne := RegCascade.ne_zero_of_isRelPrime_of_eval_zero hcop hB0
  obtain ⟨r, hr, hL, -⟩ := RegCascade.exists_order hAne
  set L := homogeneousComponent r (centerA Q x)
  have hT_cl := transSubmodule_closed data hF0 hF1 hr Dom Finset.univ
    (fun i hi ↦ regM_onto hG (honto i hi)) (fun j _ ↦ huse j)
  obtain ⟨W, hW1, hW2⟩ := reg_closure_dual hG Dom Finset.univ (transSubmodule L) hT_cl
  -- Every variable outside `{12, 13}` is absent from `L`
  have hvars : L.vars ⊆ ({12, 13} : Finset (Fin 15)) := by
    intro v hv
    by_contra hnot
    have h12 : v ≠ 12 := fun he ↦ hnot (by simp [he])
    have h13 : v ≠ 13 := fun he ↦ hnot (by simp [he])
    have hsing : Pi.single v (1 : K) ∈ transSubmodule L := by
      refine hW2 _ fun U hU ↦ ?_
      rw [Finset.sum_eq_single v]
      · simp [hclos W hW1 U hU v h12 h13]
      · intro i _ hi; simp [hi]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hkill : killVarBT v L = L := by
      apply MvPolynomial.funext
      intro y
      rw [eval_killVarBT]
      have hpt : Function.update y v 0 = y + (-y v) • Pi.single v (1 : K) := by
        funext i
        by_cases hi : i = v
        · subst hi; simp
        · simp [hi]
      rw [hpt]
      exact hsing (-y v) y
    have hdeg0 : L.degreeOf v = 0 := by rw [← hkill]; exact degreeOf_killVarBT_self v L
    exact (mem_vars_iff_degreeOf_ne_zero.mp hv) hdeg0
  -- `L` is multiaffine and homogeneous of degree `r ≥ 1`, hence `r ∈ {1, 2}`!
  have hL_hom : L.IsHomogeneous r := homogeneousComponent_isHomogeneous r _
  have hL_ma (v : Fin 15) : L.degreeOf v ≤ 1 := by
    apply (degreeOf_le_iff.mpr fun m hm ↦ ?_).trans (hAma v)
    rw [support_homogeneousComponent] at hm
    exact monomial_le_degreeOf v (Finset.mem_filter.mp hm).1
  have hr_pos : 1 ≤ r := by
    by_contra hlt
    have hr0 : r = 0 := by omega
    subst hr0
    have hc0 : (centerA Q x).coeff 0 = 0 := by simpa only [eval_zero, constantCoeff_eq] using hA0
    exact hL (by simp [L, homogeneousComponent_zero, hc0])
  have hmon_decomp {m : Fin 15 →₀ ℕ} (hm : m ∈ L.support) :
      m = m 12 • Finsupp.single 12 1 + m 13 • Finsupp.single 13 1 ∧
        m 12 ≤ 1 ∧ m 13 ≤ 1 ∧ m 12 + m 13 = r := by
    have hle (v : Fin 15) : m v ≤ 1 := (monomial_le_degreeOf v hm).trans (hL_ma v)
    have hzero (v : Fin 15) (h12 : v ≠ 12) (h13 : v ≠ 13) : m v = 0 := by
      by_contra hnz
      have hmem : v ∈ L.vars := (mem_vars_iff_mem_support v).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hnz⟩
      have hsub := hvars hmem
      simp [h12, h13] at hsub
    have heq : m = m 12 • Finsupp.single 12 1 + m 13 • Finsupp.single 13 1 := by
      ext v
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
      by_cases h12 : v = 12
      · subst h12; simp
      · by_cases h13 : v = 13
        · subst h13; simp
        · have hn12 : (12 : Fin 15) ≠ v := Ne.symm h12
          have hn13 : (13 : Fin 15) ≠ v := Ne.symm h13
          simp [hzero v h12 h13, hn12, hn13]
    have hdeg : m.degree = r := by
      rw [Finsupp.degree_apply]; exact (hL_hom.degree_eq_sum_deg_support hm).symm
    have hsum : m 12 + m 13 = r := by
      rw [← hdeg, Finsupp.degree_apply,
        Finset.sum_subset (Finset.subset_univ _) (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi)]
      have h15 : ∑ i : Fin 15, m i = m 12 + m 13 := by
        rw [← Finset.sum_subset (Finset.subset_univ ({12, 13} : Finset (Fin 15)))
          (fun i _ hi ↦ hzero i (fun h ↦ hi (by simp [h])) (fun h ↦ hi (by simp [h])))]
        simp
      exact h15.symm
    exact ⟨heq, hle 12, hle 13, hsum⟩
  have hr_le : r ≤ 2 := by
    obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.mpr hL
    obtain ⟨-, h12, h13, hsum⟩ := hmon_decomp hm
    omega
  -- Pullback identities at `d = 0` and `d = 3`
  let lam0 : K := eval (baseInit x) (data.G 0) / eval (baseInit x) (data.G 2)
  let lam3 : K := eval (baseInit x) (data.G 3) / eval (baseInit x) (data.G 2)
  have htr_ev (d : Fin 5) (u : Fin 26 → K) :
      eval (tauMat (fun _ ↦ ν) d *ᵥ u) L =
        (eval (baseInit x) (data.G d) / eval (baseInit x) (data.G 2)) *
          eval (tauMat (fun _ ↦ ν) 2 *ᵥ u) L := by
    have h1 := pencil_transfer_at_two data hF0 hF1 1 0 (by simpa using hr) d
    simp only [map_one, one_mul, map_zero, zero_mul, add_zero] at h1
    have h2 := congrArg (eval (embedV5 u)) h1
    simpa only [RegCascade.eval_pull, regM_embedV5 hG, map_mul, eval_C] using h2
  have hmon1 (i : Fin 15) (a : K) : monomial (Finsupp.single i 1) a = C a * X i := by
    rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
  interval_cases r
  · -- `r = 1`: `L = C c1 * X 12 + C c2 * X 13`
    let s12 : Fin 15 →₀ ℕ := Finsupp.single 12 1
    let s13 : Fin 15 →₀ ℕ := Finsupp.single 13 1
    have hsub : L.support ⊆ {s12, s13} := by
      intro m hm
      obtain ⟨heq, h12, h13, hsum⟩ := hmon_decomp hm
      have hcases : (m 12 = 1 ∧ m 13 = 0) ∨ (m 12 = 0 ∧ m 13 = 1) := by omega
      rcases hcases with ⟨e12, e13⟩ | ⟨e12, e13⟩
      · rw [heq, e12, e13]; simp [s12]
      · rw [heq, e12, e13]; simp [s13]
    have hd : s12 ≠ s13 := fun h ↦ by
      have := congrArg (fun f : Fin 15 →₀ ℕ ↦ f 12) h; simp [s12, s13] at this
    have hLeq : L = C (L.coeff s12) * X 12 + C (L.coeff s13) * X 13 := by
      conv_lhs => rw [L.as_sum, Finset.sum_subset hsub (fun m _ hm ↦ by
        rw [notMem_support_iff.mp hm, monomial_zero])]
      rw [Finset.sum_pair hd, hmon1, hmon1]
    set c1 := L.coeff s12
    set c2 := L.coeff s13
    obtain ⟨u10, h10_2a, h10_2b, h10_0a, h10_0b⟩ := hu0 1 0
    obtain ⟨u01, h01_2a, h01_2b, h01_0a, h01_0b⟩ := hu0 0 1
    have e10 := htr_ev 0 u10
    have e01 := htr_ev 0 u01
    rw [hLeq] at e10 e01
    simp only [map_add, map_mul, eval_C, eval_X, h10_2a, h10_2b, h10_0a, h10_0b,
      h01_2a, h01_2b, h01_0a, h01_0b] at e10 e01
    have hc1 : c1 = 0 := by
      by_contra hnz
      have hlam : eval (baseInit x) (data.G 0) / eval (baseInit x) (data.G 2) = 1 := by
        apply mul_right_cancel₀ hnz; linear_combination -e10
      rw [hlam] at e01
      apply hnz; linear_combination e01
    obtain ⟨v10, hv_2a, hv_2b, hv_3a, hv_3b⟩ := hu3 1 0
    have ev3 := htr_ev 3 v10
    rw [hLeq, hc1] at ev3
    simp only [map_add, map_mul, eval_C, eval_X, hv_2a, hv_2b, hv_3a, hv_3b] at ev3
    have hc2 : c2 = 0 := by linear_combination ev3
    exact hL (by rw [hLeq, hc1, hc2]; simp)
  · -- `r = 2`: `L = C c * X 12 * X 13`
    let s : Fin 15 →₀ ℕ := Finsupp.single 12 1 + Finsupp.single 13 1
    have hsub : L.support ⊆ {s} := by
      intro m hm
      obtain ⟨heq, h12, h13, hsum⟩ := hmon_decomp hm
      have e12 : m 12 = 1 := by omega
      have e13 : m 13 = 1 := by omega
      rw [heq, e12, e13]; simp [s]
    have hLeq : L = C (L.coeff s) * X 12 * X 13 := by
      conv_lhs => rw [L.as_sum, Finset.sum_subset hsub (fun m _ hm ↦ by
        rw [notMem_support_iff.mp hm, monomial_zero]), Finset.sum_singleton]
      rw [← hmon1 12 (L.coeff s), ← one_mul (X 13), ← C_1, ← hmon1 13 1,
        MvPolynomial.monomial_mul_monomial, mul_one]
    set c := L.coeff s
    obtain ⟨u01, h01_2a, h01_2b, h01_0a, h01_0b⟩ := hu0 0 1
    have e01 := htr_ev 0 u01
    rw [hLeq] at e01
    simp only [map_mul, eval_C, eval_X, h01_2a, h01_2b, h01_0a, h01_0b] at e01
    have hc : c = 0 := by linear_combination e01
    exact hL (by rw [hLeq, hc]; simp)

/-! ### Section 4: Elementary Multiaffine Resultant L1 Theorem (`rank ≥ 14`) -/

/-- Multiaffine variable elimination: given two coprime multiaffine polynomials `A, B` (`A, B ≠ 0`)
and any omitted coordinate `k : Fin 15`, there exists a nonzero polynomial `R' ∈ K[Fin 14]` whose
lift `rename k.succAbove R'` lies in the ideal `(A, B)`. -/
private theorem exists_elim_of_isRelPrime_ma {A B : MvPolynomial (Fin 15) K}
    (hcop : IsRelPrime A B) (hAne : A ≠ 0) (hBne : B ≠ 0)
    (hAma : ∀ v, A.degreeOf v ≤ 1) (hBma : ∀ v, B.degreeOf v ≤ 1) (k : Fin 15) :
    ∃ (R' : MvPolynomial (Fin 14) K) (u v : MvPolynomial (Fin 15) K),
      R' ≠ 0 ∧ rename k.succAbove R' = u * A + v * B := by
  have to_fin14 {P : MvPolynomial (Fin 15) K} (hP : P.degreeOf k = 0) :
      ∃ R' : MvPolynomial (Fin 14) K, rename k.succAbove R' = P := by
    have hsub : (↑P.vars : Set (Fin 15)) ⊆ Set.range k.succAbove := by
      intro w hw
      have hne : w ≠ k := fun he ↦ (mem_vars_iff_degreeOf_ne_zero.mp hw) (he ▸ hP)
      exact Fin.exists_succAbove_eq hne
    obtain ⟨R', hR'⟩ := exists_rename_eq_of_vars_subset_range P k.succAbove (Fin.succAbove_right_injective) hsub
    exact ⟨R', hR'⟩
  by_cases hA0 : A.degreeOf k = 0
  · obtain ⟨R', hR'⟩ := to_fin14 hA0
    exact ⟨R', 1, 0, fun hz ↦ hAne (by rw [← hR', hz, map_zero]), by rw [hR']; ring⟩
  · by_cases hB0 : B.degreeOf k = 0
    · obtain ⟨R', hR'⟩ := to_fin14 hB0
      exact ⟨R', 0, 1, fun hz ↦ hBne (by rw [← hR', hz, map_zero]), by rw [hR']; ring⟩
    · -- Both `A` and `B` have `degreeOf k = 1`: eliminate `X k` via `pderiv k B * A - pderiv k A * B`!
      set a0 := killVarBT k A
      set a1 := pderiv k A
      set b0 := killVarBT k B
      set b1 := pderiv k B
      have hAsplit : A = a0 + X k * a1 := eq_killVarBT_add_X_mul_pderiv (hAma k)
      have hBsplit : B = b0 + X k * b1 := eq_killVarBT_add_X_mul_pderiv (hBma k)
      set R : MvPolynomial (Fin 15) K := b1 * A - a1 * B
      have hReq : R = b1 * a0 - a1 * b0 := by
        dsimp only [R]; conv_lhs => rw [hAsplit, hBsplit]; ring
      have hRdeg : R.degreeOf k = 0 := by
        rw [hReq]
        have ha0 : a0.degreeOf k = 0 := degreeOf_killVarBT_self k A
        have hb0 : b0.degreeOf k = 0 := degreeOf_killVarBT_self k B
        have ha1 : a1.degreeOf k = 0 := degreeOf_pderiv_self_eq_zero_bt (hAma k)
        have hb1 : b1.degreeOf k = 0 := degreeOf_pderiv_self_eq_zero_bt (hBma k)
        exact Nat.eq_zero_of_le_zero ((degreeOf_sub_le _ _ _).trans (max_le
          ((degreeOf_mul_le _ _ _).trans (by omega))
          ((degreeOf_mul_le _ _ _).trans (by omega))))
      have hRne : R ≠ 0 := by
        intro hR0
        have heq : b1 * A = a1 * B := sub_eq_zero.mp hR0
        have hdvd : A ∣ a1 * B := ⟨b1, by rw [← heq, mul_comm]⟩
        have hdvd_a1 : A ∣ a1 := hcop.dvd_of_dvd_mul_right hdvd
        have ha1_ne : a1 ≠ 0 := by
          intro hz
          have hAk : A = a0 := by rw [hAsplit, hz, mul_zero, add_zero]
          exact hA0 (by rw [hAk]; exact degreeOf_killVarBT_self k A)
        obtain ⟨q, hq⟩ := hdvd_a1
        have hqne : q ≠ 0 := fun hz ↦ ha1_ne (by rw [hq, hz, mul_zero])
        have hdeg := degreeOf_pderiv_self_eq_zero_bt (hAma k)
        change a1.degreeOf k = 0 at hdeg
        rw [hq, degreeOf_mul_eq hAne hqne] at hdeg
        omega
      obtain ⟨R', hR'⟩ := to_fin14 hRdeg
      refine ⟨R', b1, -a1, fun hz ↦ hRne (by rw [← hR', hz, map_zero]), ?_⟩
      rw [hR']; dsimp only [R]; ring

/-- Full 15-output formal series restricted to `T Δ_{pair.succ}` at upper face `d`. -/
private def geoFullF (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (pair : Fin 3) (d : Fin 5)
    (r : Fin 15) : RegCascade.Ser (Fin 19) K :=
  geoSeries pair (regF Q (baseInit x) (upperPoint Q x) d r)

/-- Full 15-output first-order map restricted to `T Δ_{pair.succ}` at upper face `d`. -/
private def geoFullM (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (pair : Fin 3) (d : Fin 5)
    (r : Fin 15) (j : Fin 19) : K :=
  ∑ S : Vertex 5, regM Q (baseInit x) d r S * if geoDirectionIndex pair S = j then 1 else 0

private theorem geoFullM_linForm [Infinite K] (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (pair : Fin 3) (d : Fin 5) (r : Fin 15) :
    geoDirectionMap pair (RegCascade.linForm (regM Q (baseInit x) d r)) =
      RegCascade.linForm (geoFullM Q x pair d r) := by
  apply MvPolynomial.funext
  intro w
  rw [geoDirectionMap, eval_rename, RegCascade.eval_linForm, RegCascade.eval_linForm]
  simp only [geoFullM, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  simp [Function.comp_apply, mul_ite, ite_mul]

private theorem geoFullM_act [Infinite K] (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (pair : Fin 3) (d : Fin 5) (w : Fin 19 → K) (r : Fin 15) :
    RegCascade.act (geoFullM Q x pair d) w r =
      RegCascade.act (regM Q (baseInit x) d) (fun S ↦ w (geoDirectionIndex pair S)) r := by
  have he := congrArg (eval w) (geoFullM_linForm Q x pair d r)
  simpa only [geoDirectionMap, eval_rename, RegCascade.eval_linForm, RegCascade.act,
    Function.comp_apply] using he.symm

/-- **General L1 link theorem (`rank(J_d | T Δ_{pair.succ}) ≥ 14`)**:
if omitting coordinate `k : Fin 15` yields a surjective 14-row restricted map on `T Δ_{pair.succ}`,
then `deltaMap pair.succ (hatA Q d) ≠ 0 ∨ deltaMap pair.succ (hatB Q d) ≠ 0`. -/
theorem s12_link_of_rank14_delta [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    (pair : Fin 3) (d : Fin 5) (k : Fin 15)
    (lift : (Fin 14 → K) → Fin 26 → K)
    (hlift_delta : ∀ w : Fin 14 → K, DeltaDirection pair.succ (lift w))
    (hlift_img : ∀ (w : Fin 14 → K) (i : Fin 14),
      (tauMat (fun _ ↦ ν) d *ᵥ lift w) (k.succAbove i) = w i) :
    deltaMap pair.succ (hatA Q d) ≠ 0 ∨ deltaMap pair.succ (hatB Q d) ≠ 0 := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hreg (m : Fin 5) : eval (lower4 (baseInit x) m) (pderiv top4V Q) ≠ 0 := by
    rw [(eval_layB_A_B hMA x m).1]; exact hA
  have hU := upLimB_layB_eq_layU hMA h.hΔ hα hA
  obtain ⟨hcop, hA0, hB0, hAma, hBma, hF0, hF1, -⟩ := sing_reg_setup h hα hA
  have hAne := RegCascade.ne_zero_of_isRelPrime_of_eval_zero hcop hB0
  have hBne := RegCascade.ne_zero_of_isRelPrime_of_eval_zero hcop.symm hA0
  obtain ⟨R', u, v, hR'ne, hR'eq⟩ := exists_elim_of_isRelPrime_ma hcop hAne hBne hAma hBma k
  by_contra hboth
  push Not at hboth
  obtain ⟨hAd0, hBd0⟩ := hboth
  let μ := geoSeries pair (chartMu Q (baseInit x) d)
  have hμ : μ ≠ 0 := by
    intro hz
    have he := congrArg PowerSeries.constantCoeff hz
    change PowerSeries.constantCoeff (geoSeries pair (chartMu Q (baseInit x) d)) = 0 at he
    rw [constantCoeff_geoSeries, constantCoeff_chartMu hMA] at he
    have he' := congrArg (eval (0 : Fin 19 → K)) he
    have hzA : eval x (allDegA Q) ^ 4 = 0 := by
      simpa only [geoDirectionMap, rename_C, eval_C, map_zero] using he'
    exact pow_ne_zero 4 hA hzA
  have hclear_ser (P : MvPolynomial (Fin 15) K) :
      geoSeries pair (aeval (regF Q (baseInit x) (upperPoint Q x) d) P) =
        aeval (geoFullF Q x pair d) P := by
    induction P using MvPolynomial.induction_on with
    | C a => simp [geoSeries, geoDirectionMap]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p r hp => simp only [map_mul, aeval_X, hp, geoFullF]
  have haevalA : aeval (geoFullF Q x pair d) (centerA Q x) = 0 := by
    have h1 := congrArg (fun H ↦ geoSeries pair (taylor (baseInit x) H)) hAd0
    rw [map_zero, map_zero, geoSeries_taylor_delta, (layered_taylor_clearing hMA hA hU).1 d,
      map_mul, hclear_ser] at h1
    exact (mul_eq_zero.mp h1).resolve_left hμ
  have haevalB : aeval (geoFullF Q x pair d) (centerB Q x) = 0 := by
    have h1 := congrArg (fun H ↦ geoSeries pair (taylor (baseInit x) H)) hBd0
    rw [map_zero, map_zero, geoSeries_taylor_delta, (layered_taylor_clearing hMA hA hU).2 d,
      map_mul, hclear_ser] at h1
    exact (mul_eq_zero.mp h1).resolve_left hμ
  -- Therefore `aeval F14 R' = 0`!
  let F14 : Fin 14 → RegCascade.Ser (Fin 19) K := fun i ↦ geoFullF Q x pair d (k.succAbove i)
  let M14 : Fin 14 → Fin 19 → K := fun i ↦ geoFullM Q x pair d (k.succAbove i)
  have haevalR' : aeval F14 R' = 0 := by
    have hcomp : aeval F14 R' = aeval (geoFullF Q x pair d) (rename k.succAbove R') := by
      rw [aeval_rename]; rfl
    rw [hcomp, hR'eq, map_add, map_mul, map_mul, haevalA, haevalB, mul_zero, mul_zero, add_zero]
  have hF14_0 (i : Fin 14) : PowerSeries.constantCoeff (F14 i) = 0 := by
    simp only [F14, geoFullF, constantCoeff_geoSeries, constantCoeff_regF hreg hU, map_zero]
  have hF14_1 (i : Fin 14) : PowerSeries.coeff 1 (F14 i) = RegCascade.linForm (M14 i) := by
    simp only [F14, M14, geoFullF, coeff_geoSeries, coeff_one_regF hreg, geoFullM_linForm]
  have hM14_onto : Function.Surjective (RegCascade.act M14) := by
    intro w
    let z : Fin 19 → K := fun j ↦ lift w (delta19Rep pair j)
    have hz : restrictV5 (fun S ↦ z (geoDirectionIndex pair S)) = lift w := by
      funext col
      simp only [restrictV5, z, geoDirectionIndex, v5InitIdx_v5Init, Option.getD_some,
        delta19Rep_index]
      exact hlift_delta w col
    refine ⟨z, ?_⟩
    funext i
    change RegCascade.act (geoFullM Q x pair d) z (k.succAbove i) = w i
    rw [geoFullM_act]
    have hh := hG (fun S ↦ z (geoDirectionIndex pair S)) d
    rw [hz] at hh
    have he := congrFun (act_regM Q (baseInit x) d (fun S ↦ z (geoDirectionIndex pair S))) (k.succAbove i)
    rw [hh] at he
    exact he.trans (hlift_img w i)
  obtain ⟨a, hRa, hLa, -⟩ := RegCascade.exists_order hR'ne
  obtain ⟨ρ, hρ, hρ0⟩ := RegCascade.aeval_ser_order hF14_0 hRa
  rw [funext hF14_1] at hρ0
  change PowerSeries.constantCoeff ρ = RegCascade.pull M14 (homogeneousComponent a R') at hρ0
  have hρne : ρ ≠ 0 := by
    intro h0
    apply pull_ne_zero_of_onto hM14_onto hLa
    rw [← hρ0, h0, map_zero]
  rw [hρ] at haevalR'
  exact mul_ne_zero (pow_ne_zero a PowerSeries.X_ne_zero) hρne haevalR'

/-! ### Section 5: Torus-Scaled Wrappers for `RegCascade`, `VAN-SURJ`, `L1`, and Shear -/

/-- Torus-scaled `Dom = {1, 2, 3}` Theorem R consumer (normalized coordinates `(g₁ = 1, g₂ = ρ)`). -/
theorem s12_reg_false_of_dom123_torus [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    {c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g1 g2 t : K}
    (hg1_eq : normG Q x 1 = g1) (hg2_eq : normG Q x 2 = g2)
    (hg1 : g1 ≠ 0) (hg2 : g2 ≠ 0) (ht : t ≠ 0)
    (hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) =
      tauMat (fun _ ↦ s12Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g1 g2) i *ᵥ restrictV5 η)
    (honto1 : S03Onto (s12NuSc g1 t c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2) 1)
    (honto2 : S03Onto (s12NuSc g1 t c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2) 2)
    (honto3 : S03Onto (s12NuSc g1 t c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2) 3)
    (lam' : Fin 15 → K)
    (hclos' : ∀ W : Set (Fin 15 → K),
      RLDualInv ({1, 2, 3} : Finset (Fin 5)) Finset.univ
        (s12NuSc g1 t c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2) W →
      ∀ U ∈ W, ∃ s : K, U = s • lam') :
    False := by
  refine s12_reg_false_of_dom123 h hα hA (hg1_eq ▸ hg1) (hg2_eq ▸ hg2) hG
    (s03Onto_of_torusScale hg1 ht honto1) (s03Onto_of_torusScale hg1 ht honto2)
    (s03Onto_of_torusScale hg1 ht honto3) (fun r ↦ lam' r / s12RowSc g1 t r) fun W hW U hU ↦ ?_
  have hW' := rlDualInv_torusScale hg1 (t := t) hW
  obtain ⟨s, hs⟩ := hclos' _ hW' (fun r ↦ s12RowSc g1 t r * U r) ⟨U, hU, rfl⟩
  refine ⟨s, funext fun r ↦ ?_⟩
  have hr := congrFun hs r
  simp only [Pi.smul_apply, smul_eq_mul] at hr ⊢
  have hsc := s12RowSc_ne_zero hg1 ht r
  field_simp [hsc]
  linear_combination hr

/-- Torus-scaled general Theorem R consumer (arbitrary `Dom` and `AnchorTwoData`). -/
theorem s12_reg_false_of_closure_torus [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (data : AnchorTwoData Q x)
    {c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g1 g2 t : K}
    (hg1 : g1 ≠ 0) (ht : t ≠ 0)
    (hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) =
      tauMat (fun _ ↦ s12Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g1 g2) i *ᵥ restrictV5 η)
    (Dom : Finset (Fin 5))
    (honto2 : S03Onto (s12NuSc g1 t c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2) 2)
    (honto : ∀ i ∈ Dom, S03Onto (s12NuSc g1 t c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2) i)
    (huse : ∀ d : Fin 5, eval (baseInit x) (data.G d) ≠ 0)
    (lam' : Fin 15 → K)
    (hclos' : ∀ W : Set (Fin 15 → K),
      RLDualInv Dom Finset.univ (s12NuSc g1 t c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2) W →
      ∀ U ∈ W, ∃ s : K, U = s • lam') :
    False := by
  refine s12_reg_false_of_closure h hα hA data hG Dom
    (s03Onto_of_torusScale hg1 ht honto2)
    (fun i hi ↦ s03Onto_of_torusScale hg1 ht (honto i hi)) huse
    (fun r ↦ lam' r / s12RowSc g1 t r) fun W hW U hU ↦ ?_
  have hW' := rlDualInv_torusScale hg1 (t := t) hW
  obtain ⟨s, hs⟩ := hclos' _ hW' (fun r ↦ s12RowSc g1 t r * U r) ⟨U, hU, rfl⟩
  refine ⟨s, funext fun r ↦ ?_⟩
  have hr := congrFun hs r
  simp only [Pi.smul_apply, smul_eq_mul] at hr ⊢
  have hsc := s12RowSc_ne_zero hg1 ht r
  field_simp [hsc]
  linear_combination hr

/-- Torus-scaled VAN-surjectivity kill. -/
theorem s12_false_of_van_surj_torus [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (data : AnchorTwoData Q x)
    {c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g1 g2 t : K}
    (hg1 : g1 ≠ 0) (ht : t ≠ 0)
    (hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) =
      tauMat (fun _ ↦ s12Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g1 g2) i *ᵥ restrictV5 η)
    (Dom Src : Finset (Fin 5))
    (honto : ∀ i ∈ Dom, S03Onto (s12NuSc g1 t c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2) i)
    (hSrc : ∀ j ∈ Src, eval (baseInit x) (data.G j) ≠ 0)
    {b : Fin 5} (hb : eval (baseInit x) (data.G b) = 0)
    {k : ℕ} (w' : Fin k → Fin 15 → K)
    (hclos' : ∀ W : Set (Fin 15 → K),
      RLDualInv Dom Src (s12NuSc g1 t c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2) W →
      ∀ U ∈ W, ∃ c : Fin k → K, U = ∑ i : Fin k, c i • w' i)
    (hsurj' : ∀ y' : Fin 15 → K, ∃ u' : Fin 26 → K,
      ∀ i : Fin k, s03Pair (w' i) (s12NuSc g1 t c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2) b u' =
        ∑ r : Fin 15, w' i r * y' r) :
    False := by
  let w : Fin k → Fin 15 → K := fun i r ↦ w' i r / s12RowSc g1 t r
  refine s12_false_of_van_surj h hα hA data hG Dom Src
    (fun i hi ↦ s03Onto_of_torusScale hg1 ht (honto i hi)) hSrc hb w ?_ ?_
  · intro W hW U hU
    have hW' := rlDualInv_torusScale hg1 (t := t) hW
    obtain ⟨c, hc⟩ := hclos' _ hW' (fun r ↦ s12RowSc g1 t r * U r) ⟨U, hU, rfl⟩
    refine ⟨c, funext fun r ↦ ?_⟩
    have hr := congrFun hc r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w] at hr ⊢
    have hsc := s12RowSc_ne_zero hg1 ht r
    have hsum : ∑ i : Fin k, c i * (w' i r / s12RowSc g1 t r) =
        (∑ i : Fin k, c i * w' i r) / s12RowSc g1 t r := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, ← hr, mul_div_cancel_left₀ _ hsc]
  · intro y
    obtain ⟨u', hu'⟩ := hsurj' (fun r ↦ y r / s12RowSc g1 t r)
    refine ⟨fun col ↦ s12ColSc t col * u' col, fun i ↦ ?_⟩
    rw [s03Pair_torusScale hg1 (t := t)]
    have hwi : (fun r ↦ s12RowSc g1 t r * w i r) = w' i := funext fun r ↦
      mul_div_cancel₀ _ (s12RowSc_ne_zero hg1 ht r)
    rw [hwi, hu' i]
    refine Finset.sum_congr rfl fun r _ ↦ by simp only [w]; ring

/-- Extract a single entry `(tauMat ν d *ᵥ u) i` via `s03Pair (Pi.single i 1)`. -/
theorem mulVec_eq_s03Pair_single (ν : Fin 15 → K) (d : Fin 5) (u : Fin 26 → K) (i : Fin 15) :
    (tauMat (fun _ ↦ ν) d *ᵥ u) i = s03Pair (Pi.single i (1 : K)) ν d u := by
  rw [s03Pair_eq_dot, Finset.sum_eq_single i]
  · simp
  · intro r _ hr; simp [hr]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Torus-scaled `⟨l₁, l₂⟩`-shear kill (works for ANY `s12Nu` with `g₂ = -g₁`!). -/
theorem s12_false_of_l1l2_shear_torus [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (data : AnchorTwoData Q x)
    {c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g1 g2 t : K}
    (hg1 : g1 ≠ 0) (hg12 : g1 + g2 = 0) (ht : t ≠ 0)
    (hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) =
      tauMat (fun _ ↦ s12Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g1 g2) i *ᵥ restrictV5 η)
    (Dom : Finset (Fin 5))
    (honto : ∀ i ∈ Dom, S03Onto (s12NuSc g1 t c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2) i)
    (huse : ∀ j : Fin 5, eval (baseInit x) (data.G j) ≠ 0)
    (hclos' : ∀ W : Set (Fin 15 → K),
      RLDualInv Dom Finset.univ (s12NuSc g1 t c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2) W →
      ∀ U ∈ W, ∀ r : Fin 15, r ≠ 12 → r ≠ 13 → U r = 0) :
    False := by
  have hg2_eq : g2 = -g1 := by linear_combination hg12
  refine s12_false_of_l1l2_shear h hα hA data hG Dom
    (fun i hi ↦ s03Onto_of_torusScale hg1 ht (honto i hi)) huse ?_ ?_ ?_
  · intro W hW U hU r h12 h13
    have hW' := rlDualInv_torusScale hg1 (t := t) hW
    have hr0 := hclos' _ hW' (fun s ↦ s12RowSc g1 t s * U s) ⟨U, hU, rfl⟩ r h12 h13
    exact (mul_eq_zero.mp hr0).resolve_left (s12RowSc_ne_zero hg1 ht r)
  · intro a b
    refine ⟨sparseVec [(18, (-a - b) / g1), (20, -a / g1)], ?_, ?_, ?_, ?_⟩
    · rw [mulVec_eq_s03Pair_single, s03Pair_sparseVec]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_18, s12ColN_2_20]
      simp [hg2_eq]; field_simp [hg1]
    · rw [mulVec_eq_s03Pair_single, s03Pair_sparseVec]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_18, s12ColN_2_20]
      simp [hg2_eq]; field_simp [hg1]; ring
    · rw [mulVec_eq_s03Pair_single, s03Pair_sparseVec]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_18, s12ColN_0_20]
      simp [hg2_eq]; field_simp [hg1]; ring
    · rw [mulVec_eq_s03Pair_single, s03Pair_sparseVec]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_0_18, s12ColN_0_20]
      simp [hg2_eq]; field_simp [hg1]; ring
  · intro a b
    refine ⟨sparseVec [(18, (-a - b) / g1), (20, -a / g1)], ?_, ?_, ?_, ?_⟩
    · rw [mulVec_eq_s03Pair_single, s03Pair_sparseVec]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_18, s12ColN_2_20]
      simp [hg2_eq]; field_simp [hg1]
    · rw [mulVec_eq_s03Pair_single, s03Pair_sparseVec]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_2_18, s12ColN_2_20]
      simp [hg2_eq]; field_simp [hg1]; ring
    · rw [mulVec_eq_s03Pair_single, s03Pair_sparseVec]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_18, s12ColN_3_20]
      simp [hg2_eq]; field_simp [hg1]
    · rw [mulVec_eq_s03Pair_single, s03Pair_sparseVec]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, s12ColN_3_18, s12ColN_3_20]
      simp [hg2_eq]; field_simp [hg1]; ring

/-- Torus-scaled L1 link theorem. -/
theorem s12_link_of_rank14_torus [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    {c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g1 g2 t : K} (hg1 : g1 ≠ 0) (ht : t ≠ 0)
    (hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) =
      tauMat (fun _ ↦ s12Nu c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g1 g2) i *ᵥ restrictV5 η)
    (pair : Fin 3) (d : Fin 5) (k : Fin 15)
    (lift' : (Fin 14 → K) → Fin 26 → K)
    (hlift'_delta : ∀ w : Fin 14 → K, DeltaDirection pair.succ (lift' w))
    (hlift'_img : ∀ (w : Fin 14 → K) (i : Fin 14),
      (tauMat (fun _ ↦ s12NuSc g1 t c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2) d *ᵥ lift' w)
        (k.succAbove i) = w i) :
    deltaMap pair.succ (hatA Q d) ≠ 0 ∨ deltaMap pair.succ (hatB Q d) ≠ 0 := by
  let lift : (Fin 14 → K) → Fin 26 → K := fun w col ↦
    s12ColSc t col * lift' (fun i ↦ w i / s12RowSc g1 t (k.succAbove i)) col
  refine s12_link_of_rank14_delta h hα hA hG pair d k lift
    (fun w ↦ deltaDirection_colSc t (hlift'_delta _)) fun w i ↦ ?_
  rw [mulVec_eq_s03Pair_single]
  have hp := s03Pair_torusScale hg1 (t := t) c0 c1 c2 c3 a0 a1 a2 a3 a4 a5 g2
    (Pi.single (k.succAbove i) (1 : K)) d (lift' (fun j ↦ w j / s12RowSc g1 t (k.succAbove j)))
  change s03Pair (Pi.single (k.succAbove i) (1 : K)) _ d (lift w) = _ at hp
  rw [hp, s03Pair_eq_dot, Finset.sum_eq_single (k.succAbove i)]
  · simp [hlift'_img, mul_div_cancel₀ _ (s12RowSc_ne_zero hg1 ht _)]
  · intro r _ hr; simp [hr]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

#print axioms sing12Z5b_of_Z4a
#print axioms sing12Z1163_of_Z1133
#print axioms s12_reg_false_of_dom123
#print axioms s12_false_of_van_surj
#print axioms s12_false_of_l1l2_shear
#print axioms s12_link_of_rank14_delta

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12OffCore
