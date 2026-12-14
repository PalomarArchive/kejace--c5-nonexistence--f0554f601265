/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell03LO04Bridge

/-!
# The DPV cell `{0,3}`, `a = 0`, exceptional `ρ`: shared definitions

Shared definitions for the proof of the two statements of polynomial algebra `Cell03ExcGe3Alg K`,
`Cell03ExcR2Alg K` in characteristic zero (round `20261207-O1-cell03-exc-alg`, draft 2, with the
middle face `3` only).

* `pJ g0 g3 i`: the first-order map `loJ g0 g3 i` as a vector of linear forms in `η`
  (`eval_pJ`, `eval_loJ_eq`); public copies of the private declarations of `…Cell03LO04Bridge`.
* `eq_zero_of_pJ0`, `eq_zero_of_pJ4`: a top-free polynomial killed by `J₀` (or `J₄`) is zero.
* `m3Sub ρ`: the substitution `u ↦ M₃ u` on the ten slots, `M₃ = P₃ P₀⁻¹` (the first-order map of
  the middle face `3` in the coordinates of face `0`). It does not involve `w03`, `w13`, `l2`.
* `ExcFin10 ρ`: the structure statement on the ten slots at an exceptional `ρ`: a coprime pair of
  multiaffine forms `H`, `L` with `H(M u) L(u) = H(u) L(M u)`, and either the same identity for
  `M₃`, or `H`, `L` both free of one of the slots `w23`, `l1`, `l2`, is `(c, 1)`, `(c λ₁, 1)` or
  `(1, c λ₁)` up to a common scalar.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.Cell03Exc

open MvPolynomial Function IntegrableSystems.Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1LevelIdeal (lagW3Idx)
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z (w2V loJ)
open IntegrableSystems.BHCC.GlobalO1Branch2W2.Cell03LO04

variable {K : Type*} [Field K]

/-! ### 1. The polynomial form of `loJ` -/

/-- `loJ g0 g3 i` as a vector of linear forms in the variables `η`. -/
def pJ (g0 g3 : K) (i : Fin 5) (v : Vertex 4) : MvPolynomial (Vertex 5) K :=
  if Cube.weight v < 3 then X (Fin.insertNth i true v)
  else if Cube.weight v = 3 then
    C g0 * X (Fin.insertNth (i.succAbove (lagW3Idx v)) false (lagW3 0)) +
      C g3 * X (Fin.insertNth (i.succAbove (lagW3Idx v)) false (lagW3 3))
  else 0

theorem eval_pJ (g0 g3 : K) (i : Fin 5) (η : Vertex 5 → K) (v : Vertex 4) :
    eval η (pJ g0 g3 i v) = loJ g0 g3 i η v := by
  unfold pJ loJ
  split_ifs <;> simp

theorem eval_loJ_eq (g0 g3 : K) (i : Fin 5) (η : Vertex 5 → K)
    (F : MvPolynomial (Vertex 4) K) :
    eval (loJ g0 g3 i η) F = eval η (aeval (pJ g0 g3 i) F) := by
  have h := congrArg (fun φ ↦ φ F) (MvPolynomial.comp_aeval (R := K) (pJ g0 g3 i) (aeval η))
  simp only [AlgHom.comp_apply] at h
  change aeval (loJ g0 g3 i η) F = aeval η (aeval (pJ g0 g3 i) F)
  rw [h]
  refine congrArg (fun f ↦ aeval f F) (funext fun v ↦ ?_)
  exact (eval_pJ g0 g3 i η v).symm

/-! ### 2. The faces `0` and `4` reach every non-top slot -/

/-- Evaluation of a top-free polynomial depends only on the non-top coordinates. -/
theorem eval_eq_of_top (F : MvPolynomial (Vertex 4) K) (hF : F.degreeOf top4V = 0)
    (w w' : Vertex 4 → K) (h : ∀ v, v ≠ top4V → w v = w' v) : eval w F = eval w' F := by
  refine hom_congr_vars (by ext; simp) (fun v hv _ ↦ ?_) rfl
  have hvt : v ≠ top4V := by
    rintro rfl
    exact (mem_vars_iff_degreeOf_ne_zero.mp hv) hF
  simp [h v hvt]

/-- The point of face `0` reaching `w`. -/
def eta0 (g0 g3 : K) (w : Vertex 4 → K) (u : Vertex 5) : K :=
  if u 0 = true then w (Fin.tail u)
  else ∑ q : Fin 4, if u = Fin.insertNth q.succ false (lagW3 0) then
    (w (lagW3 q) - g3 * w (Fin.tail (Fin.insertNth q.succ false (lagW3 3) : Vertex 5))) / g0
    else 0

/-- The point of face `4` reaching `w`. -/
def eta4 (g0 g3 : K) (w : Vertex 4 → K) (u : Vertex 5) : K :=
  if u 4 = true then w (Fin.init u)
  else ∑ q : Fin 4, if u = Fin.insertNth q.castSucc false (lagW3 3) then
    (w (lagW3 q) - g0 * w (Fin.init (Fin.insertNth q.castSucc false (lagW3 0) : Vertex 5))) / g3
    else 0

theorem lagW3_lagW3Idx : ∀ v : Vertex 4, Cube.weight v = 3 → lagW3 (lagW3Idx v) = v := by
  decide

theorem v4_top_of : ∀ v : Vertex 4, ¬ Cube.weight v < 3 → Cube.weight v ≠ 3 →
    v = top4V := by decide

theorem loJ0_eta0 {g0 : K} (g3 : K) (hg0 : g0 ≠ 0) (w : Vertex 4 → K) (v : Vertex 4)
    (hv : v ≠ top4V) : loJ g0 g3 0 (eta0 g0 g3 w) v = w v := by
  unfold loJ
  split_ifs with h1 h2
  · have e1 : ∀ v : Vertex 4, (Fin.insertNth 0 true v : Vertex 5) 0 = true := by decide
    have e2 : ∀ v : Vertex 4, Fin.tail (Fin.insertNth 0 true v : Vertex 5) = v := by decide
    simp only [eta0, e1, e2, ite_true]
  · have hq := lagW3_lagW3Idx v h2
    set q := lagW3Idx v
    rw [Fin.succAbove_zero]
    have e1 : ∀ q : Fin 4, (Fin.insertNth q.succ false (lagW3 0) : Vertex 5) 0 = false := by
      decide
    have e2 : ∀ q : Fin 4, (Fin.insertNth q.succ false (lagW3 3) : Vertex 5) 0 = true := by
      decide
    have e3 : ∀ q q' : Fin 4, (Fin.insertNth q.succ false (lagW3 0) : Vertex 5) =
        Fin.insertNth q'.succ false (lagW3 0) ↔ q' = q := by decide
    simp only [eta0, e1, e2, e3, Bool.false_eq_true, ite_false, ite_true,
      Finset.sum_ite_eq', Finset.mem_univ]
    rw [← hq]
    field_simp
    ring
  · exact absurd (v4_top_of v h1 h2) hv

theorem loJ4_eta4 (g0 : K) {g3 : K} (hg3 : g3 ≠ 0) (w : Vertex 4 → K) (v : Vertex 4)
    (hv : v ≠ top4V) : loJ g0 g3 4 (eta4 g0 g3 w) v = w v := by
  unfold loJ
  split_ifs with h1 h2
  · have e1 : ∀ v : Vertex 4, (Fin.insertNth 4 true v : Vertex 5) 4 = true := by decide
    have e2 : ∀ v : Vertex 4, Fin.init (Fin.insertNth 4 true v : Vertex 5) = v := by decide
    simp only [eta4, e1, e2, ite_true]
  · have hq := lagW3_lagW3Idx v h2
    set q := lagW3Idx v
    have e0 : (4 : Fin 5).succAbove q = q.castSucc := congrFun (Fin.succAbove_last (n := 4)) q
    rw [e0]
    have e1 : ∀ q : Fin 4, (Fin.insertNth q.castSucc false (lagW3 3) : Vertex 5) 4 = false := by
      decide
    have e2 : ∀ q : Fin 4, (Fin.insertNth q.castSucc false (lagW3 0) : Vertex 5) 4 = true := by
      decide
    have e3 : ∀ q q' : Fin 4, (Fin.insertNth q.castSucc false (lagW3 3) : Vertex 5) =
        Fin.insertNth q'.castSucc false (lagW3 3) ↔ q' = q := by decide
    simp only [eta4, e1, e2, e3, Bool.false_eq_true, ite_false, ite_true,
      Finset.sum_ite_eq', Finset.mem_univ]
    rw [← hq]
    field_simp
    ring
  · exact absurd (v4_top_of v h1 h2) hv

/-- **Face `0`.** A top-free polynomial killed by `J₀` is zero. -/
theorem eq_zero_of_pJ0 [CharZero K] {g0 : K} (g3 : K) (hg0 : g0 ≠ 0)
    {F : MvPolynomial (Vertex 4) K} (hF : F.degreeOf top4V = 0)
    (h : aeval (pJ g0 g3 0) F = 0) : F = 0 := by
  apply MvPolynomial.funext
  intro w
  rw [map_zero, eval_eq_of_top F hF w (loJ g0 g3 0 (eta0 g0 g3 w))
    (fun v hv ↦ (loJ0_eta0 g3 hg0 w v hv).symm), eval_loJ_eq, h, map_zero]

/-- **Face `4`.** A top-free polynomial killed by `J₄` is zero. -/
theorem eq_zero_of_pJ4 [CharZero K] (g0 : K) {g3 : K} (hg3 : g3 ≠ 0)
    {F : MvPolynomial (Vertex 4) K} (hF : F.degreeOf top4V = 0)
    (h : aeval (pJ g0 g3 4) F = 0) : F = 0 := by
  apply MvPolynomial.funext
  intro w
  rw [map_zero, eval_eq_of_top F hF w (loJ g0 g3 4 (eta4 g0 g3 w))
    (fun v hv ↦ (loJ4_eta4 g0 hg3 w v hv).symm), eval_loJ_eq, h, map_zero]

/-! ### 3. The middle face `3` on the ten slots -/

/-- The substitution `u ↦ M₃ u` on the ten slots `(w01, w02, w03, w12, w13, w23, l0, l1, l2, l3)`,
`M₃ = P₃ P₀⁻¹`: entry `i` is the linear form `(M₃ u)_i`. It has rank seven and does not involve
`w03`, `w13`, `l2`. -/
def m3Sub (ρ : K) : Fin 10 → MvPolynomial (Fin 10) K :=
  ![X 1, X 3, X 5, X 9 - C ρ * X 0, X 7 - C ρ * X 1, X 6 - C ρ * X 3,
    X 6 - C ρ * X 3 + C ρ * X 9 - C (ρ ^ 2) * X 0, X 6, X 7, X 9]

/-- **The structure statement on the ten slots at an exceptional `ρ`.** Two nonzero coprime
multiaffine forms `H`, `L` with `H(M u) L(u) = H(u) L(M u)` and either the same identity for the
middle face `M₃`, or both free of one of the slots `w23`, `l1`, `l2` (indices `5`, `7`, `8`), are
`(c, 1)`, `(c λ₁, 1)` or `(1, c λ₁)` up to a common scalar. -/
def ExcFin10 (ρ : K) : Prop :=
  ∀ (H L : MvPolynomial (Fin 10) K) (k a : ℕ), H.IsHomogeneous k → L.IsHomogeneous a →
    H ≠ 0 → L ≠ 0 → IsMA H → IsMA L → IsRelPrime H L →
    aeval (mSub ρ) H * L = H * aeval (mSub ρ) L →
    (aeval (m3Sub ρ) H * L = H * aeval (m3Sub ρ) L ∨
      (H.degreeOf 5 = 0 ∧ L.degreeOf 5 = 0) ∨ (H.degreeOf 7 = 0 ∧ L.degreeOf 7 = 0) ∨
      (H.degreeOf 8 = 0 ∧ L.degreeOf 8 = 0)) →
    (∃ c : K, H = C c * L) ∨ (∃ c : K, H = C c * lam1 ρ * L) ∨ (∃ c : K, C c * L = lam1 ρ * H)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.Cell03Exc
