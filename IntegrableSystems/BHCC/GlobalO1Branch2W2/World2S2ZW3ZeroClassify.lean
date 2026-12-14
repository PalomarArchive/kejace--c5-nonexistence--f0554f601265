/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZCertDispatch

/-!
# Finite pencil reduction after the two move identities

The normalized weight-two vector is `(1,-1,r,1,-1,1)` in `w2V` order.
The singleton vector `(0,c,-c,0)` retains its arbitrary middle coefficient.
-/

@[expose] public section

noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.W3Zero

variable {K : Type*} [Field K]

/-- The weight-two normal form forced by the two moves, in `w2V` order. -/
def moveA (P R : K) : Fin 6 → K := ![P, -P, R, P, -P, P]

/-- The singleton normal form; its middle coefficient remains free. -/
def moveC (c : K) : Fin 4 → K := ![0, c, -c, 0]

/-- Pencil 03 allows only the two nonzero-ratio families, with zero singleton coefficient. -/
theorem pencil03_reduction {c r lam : K} {X : Fin 4 → K}
    (hr : r ≠ 0) (hlam : lam ≠ 0) (hX : X ≠ 0)
    (h : zeroPencil03 (moveC c) (moveA 1 r) lam X) :
    c = 0 ∧ (r = 1 ∨ r = -1) := by
  obtain ⟨h1, h2, h3, -, h5, h6, h7, h8, h9, h10⟩ := h
  simp [moveC, moveA] at h1 h2 h3 h5 h6 h7 h8 h9 h10
  have h02 : X 0 = X 2 := by
    have hm : lam * (X 0 - X 2) = 0 := by
      linear_combination h7 + (lam + 1) * h9 + (lam + 1) * h10
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hlam)
  have h12 : X 1 = -X 2 := by
    linear_combination -h10 + (lam - 1) * h02
  simp only [h02, h12] at h2 h5 h6 h8
  have e5 : (lam + 1) * ((r * lam - 1) * X 2 + X 3) = 0 := by
    linear_combination h5
  have e6 : (1 - r * lam ^ 3) * X 2 - (lam ^ 2 + lam + 1) * X 3 = 0 := by
    linear_combination h6
  have e8 : (1 - r * lam) * X 2 - r * X 3 = 0 := by
    linear_combination h8
  have hx2 : X 2 ≠ 0 := by
    intro hz
    have hx3 : X 3 = 0 := by
      have hm : r * X 3 = 0 := by linear_combination -e8 + (1 - r * lam) * hz
      exact (mul_eq_zero.mp hm).resolve_left hr
    apply hX
    funext i
    fin_cases i <;> simp [h02, h12, hz, hx3]
  have hc : c = 0 := by
    by_contra hc
    have h23 : X 3 = X 2 := by
      have hm : c * (X 2 - X 3) = 0 := by linear_combination h2
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hc)).symm
    have hrl : r * (lam + 1) = 1 := by
      have hm : (r * (lam + 1) - 1) * X 2 = 0 := by
        linear_combination -e8 - r * h23
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hx2)
    have hl1 : lam + 1 ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hrl
      exact zero_ne_one hrl
    have hr1 : r = 1 := by
      have hm : (lam + 1) * (1 - r) * X 2 = 0 := by
        linear_combination e5 - (lam + 1) * X 2 * hrl - (lam + 1) * h23
      have he := (mul_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hx2)).resolve_left hl1
      linear_combination -he
    apply hlam
    rw [hr1, one_mul] at hrl
    linear_combination hrl
  refine ⟨hc, ?_⟩
  by_cases hr1 : r = 1
  · exact Or.inl hr1
  right
  have hrm : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
  have hprod : (lam + 1) * (r * lam - 1) = 0 := by
    have hm : (r - 1) * ((lam + 1) * (r * lam - 1)) * X 2 = 0 := by
      linear_combination r * e5 + (lam + 1) * e8
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hx2)).resolve_left hrm
  have hlneg : lam = -1 := by
    rcases mul_eq_zero.mp hprod with hl | hrl
    · linear_combination hl
    have hx3 : X 3 = 0 := by
      have hm : r * X 3 = 0 := by linear_combination -e8 - X 2 * hrl
      exact (mul_eq_zero.mp hm).resolve_left hr
    have hl2 : (lam - 1) * (lam + 1) = 0 := by
      have hm : ((lam - 1) * (lam + 1)) * X 2 = 0 := by
        linear_combination -e6 - lam ^ 2 * X 2 * hrl -
          (lam ^ 2 + lam + 1) * hx3
      exact (mul_eq_zero.mp hm).resolve_right hx2
    rcases mul_eq_zero.mp hl2 with hl | hl
    · have hlone : lam = 1 := sub_eq_zero.mp hl
      exfalso
      apply hr1
      rw [hlone] at hrl
      linear_combination hrl
    · linear_combination hl
  rw [hlneg] at e6 e8
  have hm : (r - 1) * (r + 1) * X 2 = 0 := by
    linear_combination r * e6 - e8
  have he := (mul_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hx2)).resolve_left hrm
  linear_combination he

private theorem onto_minor_0_r (c r : K) :
    (surjBlock4 (fun _ ↦ cagVec (moveC c) (moveA 1 r) 0) 0
      ![10, 9, 8, 7]).det = r ^ 3 - r ^ 2 := by
  have he : surjBlock4 (fun _ ↦ cagVec (moveC c) (moveA 1 r) 0) 0
      ![10, 9, 8, 7] = !![0, 0, 0, r; 0, r, -1, 0; r, 0, -1, 0; r, -1, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [he, det_fin_four_ce]
  norm_num <;> ring <;> simp

private theorem onto_minor_0_c (c r : K) :
    (surjBlock4 (fun _ ↦ cagVec (moveC c) (moveA 1 r) 0) 0
      ![10, 2, 8, 7]).det = -c*r := by
  have he : surjBlock4 (fun _ ↦ cagVec (moveC c) (moveA 1 r) 0) 0
      ![10, 2, 8, 7] = !![0, c, 0, r; 0, 0, -1, 0; r, -c, -1, 0; r, -c, 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [he, det_fin_four_ce]
  norm_num <;> ring <;> simp

private theorem onto_minor_3_r (c r : K) :
    (surjBlock4 (fun _ ↦ cagVec (moveC c) (moveA 1 r) 0) 3
      ![10, 9, 7, 6]).det = r - 1 := by
  have he : surjBlock4 (fun _ ↦ cagVec (moveC c) (moveA 1 r) 0) 3
      ![10, 9, 7, 6] = !![0, 0, 1, 1; 0, 1, 0, 0; 1, 0, 0, -1; 1, -1, r, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [he, det_fin_four_ce]
  norm_num <;> ring <;> simp

private theorem onto_minor_3_c (c r : K) :
    (surjBlock4 (fun _ ↦ cagVec (moveC c) (moveA 1 r) 0) 3
      ![3, 9, 7, 6]).det = c*r := by
  have he : surjBlock4 (fun _ ↦ cagVec (moveC c) (moveA 1 r) 0) 3
      ![3, 9, 7, 6] = !![c, 0, 1, 1; c, 1, 0, 0; 0, 0, 0, -1; -c, -1, r, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [he, det_fin_four_ce]
  norm_num <;> ring <;> simp

/-- Exhaustive pointwise family reduction after the two moves.
The middle singleton coefficient is unrestricted in the zero-ratio family. -/
theorem finite_trichotomy {c r : K}
    (hcert : CertZeroLocus (moveC c) (moveA 1 r) 0) :
    (r = 1 ∧ c = 0) ∨ r = 0 ∨ (r = -1 ∧ c = 0) := by
  by_cases hr0 : r = 0
  · exact Or.inr (Or.inl hr0)
  by_cases hc : c = 0
  · by_cases hr1 : r = 1
    · exact Or.inl ⟨hr1, hc⟩
    have h0 : (surjBlock4 (fun _ ↦ cagVec (moveC c) (moveA 1 r) 0) 0
        ![10, 9, 8, 7]).det ≠ 0 := by
      rw [onto_minor_0_r]
      have he : r ^ 3 - r ^ 2 = r ^ 2 * (r - 1) := by ring
      rw [he]
      exact mul_ne_zero (pow_ne_zero _ hr0) (sub_ne_zero.mpr hr1)
    have h3 : (surjBlock4 (fun _ ↦ cagVec (moveC c) (moveA 1 r) 0) 3
        ![10, 9, 7, 6]).det ≠ 0 := by
      rw [onto_minor_3_r]
      exact sub_ne_zero.mpr hr1
    obtain ⟨lam, X, hlam, hX, hpen⟩ := hcert.2.1 ⟨_, _, h0, h3⟩
    obtain ⟨hc0, hr⟩ := pencil03_reduction hr0 hlam hX hpen
    rcases hr with hr | hr
    · exact Or.inl ⟨hr, hc0⟩
    · exact Or.inr (Or.inr ⟨hr, hc0⟩)
  · have h0 : (surjBlock4 (fun _ ↦ cagVec (moveC c) (moveA 1 r) 0) 0
        ![10, 2, 8, 7]).det ≠ 0 := by
      rw [onto_minor_0_c]
      exact mul_ne_zero (neg_ne_zero.mpr hc) hr0
    have h3 : (surjBlock4 (fun _ ↦ cagVec (moveC c) (moveA 1 r) 0) 3
        ![3, 9, 7, 6]).det ≠ 0 := by
      rw [onto_minor_3_c]
      exact mul_ne_zero hc hr0
    obtain ⟨lam, X, hlam, hX, hpen⟩ := hcert.2.1 ⟨_, _, h0, h3⟩
    exact False.elim (hc (pencil03_reduction hr0 hlam hX hpen).1)

#print axioms pencil03_reduction
#print axioms finite_trichotomy

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.W3Zero
