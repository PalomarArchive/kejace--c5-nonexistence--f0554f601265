module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryR2Tools

/-!
# World II, stratum `(1,1)`: second-order families in the second-order direction `τ` (lane N11H)

The case `β′ ≢ 0` of §15.4/§15.10 of `docs/conjectures/o1-branch2-world2.md`: the first-order
direction `σ̂` is fixed (it fixes which lower faces blow up and their weight-2 differences `N_j`),
and the second-order direction `τ` varies in the coordinates `τ_bot` (`none`) and `τ_{cols i}`
(`some i`). Then `z_j = φ − c N_j² / (α (ℓ_j(τ) + k_j))` with `ℓ_j(τ) = DA · τ⁽ʲ⁾` linear, and the
Jacobian entries are the constants `−c α N_j² ℓ_j(e_{cols i})` (`tauFam_jac`).
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1LevelIdeal

section R2Tau

variable {K : Type*} [Field K] {k : ℕ}

/-- The fixed first-order direction. -/
def tauSp (σ : InitialData 4 K) : InitialVertex 4 → MvPolynomial (Option (Fin k)) K :=
  fun x ↦ C (σ x)

/-- The coordinate vertices: `none ↦ bot`, `some i ↦ cols i`. -/
def colOf (cols : Fin k → InitialVertex 4) : Option (Fin k) → InitialVertex 4
  | none => botInitR1
  | some i => cols i

theorem colOf_injective {cols : Fin k → InitialVertex 4} (hcols : Function.Injective cols)
    (hcb : ∀ i, cols i ≠ botInitR1) : Function.Injective (colOf cols) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · exact absurd h.symm (hcb _)
  · exact absurd h (hcb _)
  · exact congrArg some (hcols h)

/-- The varying second-order direction: `τ_{colOf w} = X w`. -/
def tauTp (cols : Fin k → InitialVertex 4) : InitialVertex 4 → MvPolynomial (Option (Fin k)) K :=
  fun x ↦ ∑ w, if x = colOf cols w then X w else 0

theorem lowerPolyR2_tauSp (σ : InitialData 4 K) (j : Fin 5) (v : Vertex 4) :
    lowerPolyR2 (tauSp (k := k) σ) j v = C (lower4 σ j v) := by
  unfold lowerPolyR2 tauSp lower4 ext0
  split_ifs <;> simp

theorem famSlope_tau (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K) (σ : InitialData 4 K)
    (j : Fin 5) :
    famSlope P x₀ x₁ x₂ x₃ (tauSp (k := k) σ) j = C (layeredSlopeForm P x₀ x₁ x₂ x₃ σ j) := by
  simp only [famSlope, lowerPolyR2_tauSp, ← map_mul, ← map_sum, layeredSlopeForm]

theorem famN_tau (σ : InitialData 4 K) (v₁ v₂ : Vertex 4) (j : Fin 5) :
    famN v₁ v₂ (tauSp (k := k) σ) j = C (lower4 σ j v₁ - lower4 σ j v₂) := by
  simp only [famN, lowerPolyR2_tauSp, map_sub]

private theorem pderiv_aeval_const_tau (σ : InitialData 4 K) (j : Fin 5)
    (H : MvPolynomial (Vertex 4) K) (w : Option (Fin k)) :
    pderiv w (aeval (lowerPolyR2 (tauSp (k := k) σ) j) H) = 0 := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p v ih =>
    simp only [map_mul, Derivation.leibniz, ih, aeval_X, lowerPolyR2_tauSp, pderiv_C, smul_zero,
      smul_eq_mul, zero_add, mul_zero]

private theorem pderiv_lowerPolyR2_tauTp {cols : Fin k → InitialVertex 4}
    (hinj : Function.Injective (colOf cols)) (j : Fin 5) (v : Vertex 4) (w : Option (Fin k)) :
    pderiv w (lowerPolyR2 (tauTp (K := K) cols) j v) =
      C (lower4 (fun x ↦ if x = colOf cols w then (1 : K) else 0) j v) := by
  classical
  unfold lowerPolyR2 lower4 ext0
  split_ifs with h
  · simp only [tauTp, map_sum]
    rw [Finset.sum_eq_single w]
    · split_ifs <;> simp
    · intro w' _ hw'
      split_ifs with hx
      · rw [pderiv_X_of_ne (Ne.symm hw')]
      · simp
    · simp
  · simp

theorem pderiv_famKappa_tau (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K)
    (σ : InitialData 4 K) {cols : Fin k → InitialVertex 4}
    (hinj : Function.Injective (colOf cols)) (j : Fin 5) (w : Option (Fin k)) :
    pderiv w (famKappa P x₀ x₁ x₂ x₃ (tauSp σ) (tauTp cols) j) =
      C (layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = colOf cols w then (1 : K) else 0) j) := by
  simp only [famKappa, map_add, map_sum, Derivation.leibniz, pderiv_C, smul_zero, smul_eq_mul,
    zero_add, pderiv_aeval_const_tau, add_zero, pderiv_lowerPolyR2_tauTp hinj,
    layeredSlopeForm, map_sum, map_mul]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  ring

/-- The slope form of `e_bot` is `DA bot`. -/
theorem slope_bot_tau (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K) (j : Fin 5) :
    layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = botInitR1 then (1 : K) else 0) j =
      layeredGradA P x₀ x₁ x₂ x₃ bot4V := by
  have h : (fun x ↦ if x = botInitR1 then (1 : K) else 0) = Pi.single (M := fun _ ↦ K) botInitR1 1 := by
    funext x; by_cases hx : x = botInitR1
    · subst hx; simp
    · simp [hx]
  rw [h]; exact faceSum_bot_r1 (K := K) j (layeredGradA P x₀ x₁ x₂ x₃)

theorem slope_col_tau (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K) (w : InitialVertex 4)
    (j : Fin 5) :
    layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ if x = w then (1 : K) else 0) j =
      if w.val j = false then layeredGradA P x₀ x₁ x₂ x₃ (Fin.removeNth j w.val) else 0 := by
  have h : (fun x ↦ if x = w then (1 : K) else 0) = Pi.single (M := fun _ ↦ K) w 1 := by
    funext x; by_cases hx : x = w
    · subst hx; simp
    · simp [hx]
  rw [h]; exact faceSum_single_r1 (K := K) w j (layeredGradA P x₀ x₁ x₂ x₃)

end R2Tau

end IntegrableSystems.BHCC.GlobalO1Branch2W2
