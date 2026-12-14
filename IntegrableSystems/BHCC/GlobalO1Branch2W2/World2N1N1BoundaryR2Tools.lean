module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryR2Family

/-!
# World II, stratum `(1,1)`: computational tools for the second-order families (lane N11H)

* `lower4_single_val`, `faceSum_smul`: lower faces of the directions `t e_w`.
* `sum_shape`: a face sum against a gradient of shape (R1) (`D` supported on `bot, s, v₁, v₂` with
  `D v₁ + D v₂ = 0`).
* `exists_T_det_ne_zero`: for square matrices `A`, `B` with `det A ≠ 0` and a nonzero polynomial `p`,
  some `T` has `det (T • A + B) ≠ 0` and `p(T) ≠ 0`.
* `ne_zero_of_pderiv_ne_zero`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1LevelIdeal

section R2Tools

variable {K : Type*} [Field K]

theorem lower4_single_val (w : InitialVertex 4) (j : Fin 5) (v : Vertex 4) :
    lower4 (Pi.single w (1 : K)) j v =
      if (Fin.insertNth j false v : Vertex 5) = w.val then 1 else 0 := by
  unfold lower4 ext0
  split_ifs with h hx hx
  · have hw : (⟨Fin.insertNth j false v, h⟩ : InitialVertex 4) = w := Subtype.ext hx
    rw [hw, Pi.single_eq_same]
  · exact Pi.single_eq_of_ne (fun heq ↦ hx (congrArg Subtype.val heq)) _
  · exact absurd (by rw [hx]; exact w.property) h
  · rfl

theorem lower4_add' (σ₁ σ₂ : InitialData 4 K) (j : Fin 5) (v : Vertex 4) :
    lower4 (σ₁ + σ₂) j v = lower4 σ₁ j v + lower4 σ₂ j v := by
  simp only [lower4, ext0]
  split_ifs <;> simp

theorem lower4_smul' (t : K) (σ : InitialData 4 K) (j : Fin 5) (v : Vertex 4) :
    lower4 (t • σ) j v = t * lower4 σ j v := by
  simp only [lower4, ext0]
  split_ifs <;> simp

theorem faceSum_smul (t : K) (σ : InitialData 4 K) (j : Fin 5) (D : Vertex 4 → K) :
    ∑ v, lower4 (t • σ) j v * D v = t * ∑ v, lower4 σ j v * D v := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ ↦ by rw [lower4_smul']; ring

theorem lower4_fun_val (f : Vertex 5 → K) (j : Fin 5) {v : Vertex 4} (hv : v ≠ top4V) :
    lower4 (fun x : InitialVertex 4 ↦ f x.val) j v = f (Fin.insertNth j false v) := by
  simp [lower4, ext0, lower4_of_ne_top j hv]

/-- A sum over the vertices supported on `bot, s, v₁, v₂`. -/
theorem sum_shape {R : Type*} [AddCommGroup R] {D : Vertex 4 → R} {s v₁ v₂ : Vertex 4}
    (hbs : bot4V ≠ s) (hb1 : bot4V ≠ v₁) (hb2 : bot4V ≠ v₂) (hs1 : s ≠ v₁) (hs2 : s ≠ v₂)
    (h12 : v₁ ≠ v₂)
    (h0 : ∀ w, w ≠ bot4V → w ≠ s → w ≠ v₁ → w ≠ v₂ → D w = 0) :
    ∑ v, D v = D bot4V + D s + D v₁ + D v₂ := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ {bot4V, s, v₁, v₂})]
  · rw [Finset.sum_insert (by simp [hbs, hb1, hb2]), Finset.sum_insert (by simp [hs1, hs2]),
      Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
    abel
  · intro w _ hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    exact h0 w hw.1 hw.2.1 hw.2.2.1 hw.2.2.2

theorem ne_zero_of_pderiv_ne_zero {ι : Type*} {p : MvPolynomial ι K} (i : ι)
    (h : pderiv i p ≠ 0) : p ≠ 0 := fun h0 ↦ h (by rw [h0, map_zero])

/-- **Choice of a scale.** -/
theorem exists_T_det_ne_zero [Infinite K] {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n K) (hA : A.det ≠ 0) (p : Polynomial K) (hp : p ≠ 0) :
    ∃ T : K, (T • A + B).det ≠ 0 ∧ p.eval T ≠ 0 := by
  classical
  set M : Matrix n n K := -(A⁻¹ * B)
  have hAu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hfac (T : K) : (T • A + B).det = A.det * M.charpoly.eval T := by
    rw [Matrix.eval_charpoly]
    have : T • A + B = A * (Matrix.scalar n T - M) := by
      simp only [M, sub_neg_eq_add, mul_add, Matrix.mul_nonsing_inv_cancel_left _ _ hAu]
      rw [show (Matrix.scalar n T : Matrix n n K) = T • (1 : Matrix n n K) by
        ext i j; simp [Matrix.scalar_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply]]
      rw [Matrix.mul_smul, Matrix.mul_one]
    rw [this, Matrix.det_mul]
  have hq : M.charpoly * p ≠ 0 := mul_ne_zero (Matrix.charpoly_monic M).ne_zero hp
  obtain ⟨T, hT⟩ : ∃ T : K, (M.charpoly * p).eval T ≠ 0 := by
    by_contra hcon; push Not at hcon
    exact hq (Polynomial.funext fun T ↦ by rw [hcon T, Polynomial.eval_zero])
  rw [Polynomial.eval_mul] at hT
  exact ⟨T, by rw [hfac]; exact mul_ne_zero hA (left_ne_zero_of_mul hT), right_ne_zero_of_mul hT⟩

end R2Tools

end IntegrableSystems.BHCC.GlobalO1Branch2W2
