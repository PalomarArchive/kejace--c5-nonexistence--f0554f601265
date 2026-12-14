module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryR2ZeroOneMain

/-!
# World II, stratum `(1,1)`: pair-independent helpers for the second-order slot statements
(lane N11H)

Generic versions of the `(0,1)`-specific helpers of `World2N1N1BoundaryR2ZeroOne`, used by the
modules for the pairs `(0,3)`, `(3,2)`, `(0,2)`, `(3,1)`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal

section R2Gen

variable {K : Type*} [Field K] {P : MvPolynomial (Vertex 4) K} {x₀ x₁ x₂ x₃ c : K}
  {s v₁ v₂ : Vertex 4}

/-- The slope of a coordinate direction `e_w`, under the shape (R1). -/
theorem R2Point.slope_col (h : R2Point P x₀ x₁ x₂ x₃ c s v₁ v₂) (w : InitialVertex 4) (j : Fin 5) :
    layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = w then (1 : K) else 0) j =
      ((if (Fin.insertNth j false s : Vertex 5) = w.val then (1 : K) else 0) *
          layeredGradA P x₀ x₁ x₂ x₃ s +
        ((if (Fin.insertNth j false v₁ : Vertex 5) = w.val then (1 : K) else 0) -
          (if (Fin.insertNth j false v₂ : Vertex 5) = w.val then (1 : K) else 0)) *
          layeredGradA P x₀ x₁ x₂ x₃ v₁) +
        (if (Fin.insertNth j false bot4V : Vertex 5) = w.val then (1 : K) else 0) *
          layeredGradA P x₀ x₁ x₂ x₃ bot4V := by
  refine (h.slope_col_eq w j).trans
    ((h.slope_eq (fun y : Vertex 5 ↦ if y = w.val then (1 : K) else 0) j).trans ?_)
  ring

/-- Faces that read the same vertices of the support of `DA` have the same `Tp`-part. -/
theorem R2Point.Tp_ident {ι : Type*} (h : R2Point P x₀ x₁ x₂ x₃ c s v₁ v₂)
    (Tp : InitialVertex 4 → MvPolynomial ι K) {i i' : Fin 5}
    (hb : (Fin.insertNth i false bot4V : Vertex 5) = Fin.insertNth i' false bot4V)
    (hs : (Fin.insertNth i false s : Vertex 5) = Fin.insertNth i' false s)
    (h1 : (Fin.insertNth i false v₁ : Vertex 5) = Fin.insertNth i' false v₁)
    (h2 : (Fin.insertNth i false v₂ : Vertex 5) = Fin.insertNth i' false v₂)
    (v : Vertex 4) (hv : layeredGradA P x₀ x₁ x₂ x₃ v ≠ 0) :
    lowerPolyR2 Tp i v = lowerPolyR2 Tp i' v := by
  refine lowerPolyR2_congr _ ?_
  by_cases e1 : v = bot4V
  · subst e1; exact hb
  by_cases e2 : v = s
  · subst e2; exact hs
  by_cases e3 : v = v₁
  · subst e3; exact h1
  by_cases e4 : v = v₂
  · subst e4; exact h2
  exact absurd (h.hsh v e1 e2 e3 e4) hv

/-- Lower faces `i`, `i'` of a direction `f ∘ val` agree when `f` agrees on their vertices. -/
theorem lower4_ident (f : Vertex 5 → K) {i i' : Fin 5}
    (hf : ∀ v : Vertex 4, v ≠ top4V → f (Fin.insertNth i false v) = f (Fin.insertNth i' false v))
    (v : Vertex 4) :
    lower4 (fun x : InitialVertex 4 ↦ f x.val) i v = lower4 (fun x : InitialVertex 4 ↦ f x.val) i' v := by
  by_cases hvt : v = top4V
  · subst hvt
    have h0 : ∀ j : Fin 5, ¬ Cube.weight (Fin.insertNth j false top4V : Vertex 5) < 4 := by decide
    unfold lower4 ext0
    rw [dif_neg (h0 i), dif_neg (h0 i')]
  · rw [lower4_fun_val f i hvt, lower4_fun_val f i' hvt, hf v hvt]

/-- Lower faces `i`, `i'` of a `σ`-family agree when every direction agrees on their vertices. -/
theorem sigSp_ident {k : ℕ} (d : Fin k → Vertex 5 → K) {i i' : Fin 5}
    (hd : ∀ (q : Fin k) (v : Vertex 4), v ≠ top4V →
      d q (Fin.insertNth i false v) = d q (Fin.insertNth i' false v)) (v : Vertex 4) :
    lowerPolyR2 (sigSp d) i v = lowerPolyR2 (sigSp d) i' v := by
  rw [lowerPolyR2_sigSp, lowerPolyR2_sigSp]
  by_cases hvt : v = top4V
  · subst hvt
    have h0 : ∀ j : Fin 5, ¬ Cube.weight (Fin.insertNth j false top4V : Vertex 5) < 4 := by decide
    unfold lowerPolyR2; rw [dif_neg (h0 i), dif_neg (h0 i')]
  · rw [lowerPolyR2_sigS' d i hvt, lowerPolyR2_sigS' d i' hvt]
    simp only [hd _ v hvt]

/-- Every face of a `σ`-family has a nonzero denominator (any shape of the support). -/
theorem famPa_sig_ne_zero' {k : ℕ} (h : R2Point P x₀ x₁ x₂ x₃ c s v₁ v₂)
    (d : Fin k → Vertex 5 → K) (j : Fin 5) :
    famPa P x₀ x₁ x₂ x₃ (fun _ ↦ True) (sigSp d) sigTp j ≠ 0 := by
  simp only [famPa, if_true]
  refine mul_ne_zero (C_ne_zero.mpr h.hα) (ne_zero_of_pderiv_ne_zero none ?_)
  rw [famKappa_sig, map_add, Derivation.leibniz, pderiv_C, smul_zero, zero_add, pderiv_X_self,
    smul_eq_mul, mul_one, pderiv_none_rename_some, add_zero]
  exact C_ne_zero.mpr h.hα

theorem ins_bot_eq_init : ∀ j : Fin 5,
    (Fin.insertNth j false bot4V : Vertex 5) = botInitR1.val := by
  decide

/-- The difference numerator of a blown face `a` and a face `b` that does not blow up. -/
theorem fam_diff_mixed {ι : Type*} (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ c : K)
    (v₁ v₂ : Vertex 4) (blown : Fin 5 → Prop) [DecidablePred blown]
    (Sp Tp : InitialVertex 4 → MvPolynomial ι K) {a b : Fin 5} (ha : blown a) (hb : ¬ blown b) :
    famPb P x₀ x₁ x₂ x₃ c v₁ v₂ blown Sp Tp a * famPa P x₀ x₁ x₂ x₃ blown Sp Tp b -
        famPb P x₀ x₁ x₂ x₃ c v₁ v₂ blown Sp Tp b * famPa P x₀ x₁ x₂ x₃ blown Sp Tp a =
      C c * famN v₁ v₂ Sp a ^ 2 * famPa P x₀ x₁ x₂ x₃ blown Sp Tp b := by
  simp only [famPb, if_pos ha, if_neg hb]
  ring

end R2Gen

end IntegrableSystems.BHCC.GlobalO1Branch2W2
