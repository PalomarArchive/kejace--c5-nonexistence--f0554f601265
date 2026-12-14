module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryR2Point

/-!
# World II, stratum `(1,1)`: second-order families in the first-order direction `σ` (lane N11H)

The case `β′ ≡ 0` of §15.4/§15.10 of `docs/conjectures/o1-branch2-world2.md` (Lemma 15.8, `e = 2`):
the first-order direction varies linearly, `σ(u) = Σ_i u_i d_i` (`some i`), in directions `d_i` along
which every lower face blows up, and `τ = T e_bot` (`none`). The limit values are
`z_j = φ − c N_j(u)² / (α (α T + ρ_j(u)))` with `ρ_j` the order-2 part of the slope along `σ(u)`.
The Jacobian in the `u`-coordinates at `(û, T)` is `T • A + B` with
`A_{j,i} = 2 c α² N_j(û) ∂_i N_j` (`sigFam_jac`), so a suitable `T` makes it invertible whenever `A`
is (`exists_T_det_ne_zero`).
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

section R2Sigma

variable {K : Type*} [Field K] {k : ℕ}

/-- The linear first-order direction in the coordinates `Fin k`. -/
def sigS' (d : Fin k → Vertex 5 → K) : InitialVertex 4 → MvPolynomial (Fin k) K :=
  fun x ↦ ∑ i, C (d i x.val) * X i

/-- The first-order direction in the coordinates `Option (Fin k)`. -/
def sigSp (d : Fin k → Vertex 5 → K) : InitialVertex 4 → MvPolynomial (Option (Fin k)) K :=
  fun x ↦ rename some (sigS' d x)

/-- The second-order direction `T e_bot` (`T = X none`). -/
def sigTp : InitialVertex 4 → MvPolynomial (Option (Fin k)) K :=
  fun x ↦ if x = botInitR1 then X none else 0

theorem lowerPolyR2_sigSp (d : Fin k → Vertex 5 → K) (j : Fin 5) (v : Vertex 4) :
    lowerPolyR2 (sigSp d) j v = rename some (lowerPolyR2 (sigS' d) j v) := by
  unfold lowerPolyR2 sigSp
  split_ifs <;> simp

theorem lowerPolyR2_sigS' (d : Fin k → Vertex 5 → K) (j : Fin 5) {v : Vertex 4} (hv : v ≠ top4V) :
    lowerPolyR2 (sigS' d) j v = ∑ i, C (d i (Fin.insertNth j false v)) * X i := by
  unfold lowerPolyR2 sigS'
  rw [dif_pos (lower4_of_ne_top j hv)]

private theorem aeval_rename_some_s (f : Vertex 4 → MvPolynomial (Fin k) K)
    (H : MvPolynomial (Vertex 4) K) :
    aeval (fun v ↦ rename (some : Fin k → Option (Fin k)) (f v)) H = rename some (aeval f H) := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p v ih => rw [map_mul, map_mul, ih, aeval_X, aeval_X, map_mul]

/-- The order-2 part of the slope along `σ(u)` (a polynomial in `u`). -/
def sigRho (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K) (d : Fin k → Vertex 5 → K)
    (j : Fin 5) : MvPolynomial (Fin k) K :=
  aeval (lowerPolyR2 (sigS' d) j)
    (homogPartBT 2 (shiftPolyBT (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V P)))

theorem famKappa_sig (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K) (d : Fin k → Vertex 5 → K)
    (j : Fin 5) :
    famKappa P x₀ x₁ x₂ x₃ (sigSp d) sigTp j =
      X none * C (layeredGradA P x₀ x₁ x₂ x₃ bot4V) + rename some (sigRho P x₀ x₁ x₂ x₃ d j) := by
  classical
  unfold famKappa sigRho
  congr 1
  · have hib : ∀ j : Fin 5, (Fin.insertNth j false bot4V : Vertex 5) = botInitR1.val := by decide
    rw [Finset.sum_eq_single bot4V]
    · congr 1
      unfold lowerPolyR2 sigTp
      rw [dif_pos (lower4_of_ne_top j (by decide)), if_pos (Subtype.ext (hib j))]
    · intro v _ hv
      unfold lowerPolyR2 sigTp
      split_ifs with h1 h2
      · exfalso; apply hv
        have h3 : (Fin.insertNth j false v : Vertex 5) = Fin.insertNth j false bot4V := by
          rw [hib j]; exact congrArg Subtype.val h2
        have := congrArg (Fin.removeNth j) h3
        simpa [Fin.removeNth_insertNth] using this
      · simp
      · simp
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hf : lowerPolyR2 (sigSp d) j = fun v ↦ rename some (lowerPolyR2 (sigS' d) j v) :=
      funext (lowerPolyR2_sigSp d j)
    rw [hf]
    exact aeval_rename_some_s _ _

theorem famN_sig (d : Fin k → Vertex 5 → K) (v₁ v₂ : Vertex 4) (h1 : v₁ ≠ top4V)
    (h2 : v₂ ≠ top4V) (j : Fin 5) :
    famN v₁ v₂ (sigSp d) j = rename some (∑ i, C (d i (Fin.insertNth j false v₁) -
      d i (Fin.insertNth j false v₂)) * X i) := by
  simp only [famN, lowerPolyR2_sigSp, lowerPolyR2_sigS' d j h1, lowerPolyR2_sigS' d j h2]
  rw [← map_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sub, sub_mul]

theorem eval_sigSp (d : Fin k → Vertex 5 → K) (u : Option (Fin k) → K) :
    (fun x ↦ eval u (sigSp d x)) = fun x : InitialVertex 4 ↦ ∑ i, d i x.val * u (some i) := by
  funext x
  simp [sigSp, sigS', eval_rename]

/-- Along a family of directions with vanishing first-order data at `bot` and `s` in every face, and
`DA v₁ = 0`, every lower face blows up. -/
theorem famSlope_sig_zero [Infinite K] {P : MvPolynomial (Vertex 4) K} {x₀ x₁ x₂ x₃ c : K}
    {s v₁ v₂ : Vertex 4} (h : R2Point P x₀ x₁ x₂ x₃ c s v₁ v₂)
    (hβ : layeredGradA P x₀ x₁ x₂ x₃ v₁ = 0) (d : Fin k → Vertex 5 → K) (j : Fin 5)
    (hb : ∀ i, d i (Fin.insertNth j false bot4V) = 0) (hs : ∀ i, d i (Fin.insertNth j false s) = 0) :
    famSlope P x₀ x₁ x₂ x₃ (sigSp d) j = 0 := by
  refine MvPolynomial.funext fun u ↦ ?_
  rw [eval_famSlope, eval_sigSp, h.slope_eq (fun y ↦ ∑ i, d i y * u (some i)) j, hβ]
  simp [hb, hs]

private theorem eval_rename_some_update (p : MvPolynomial (Fin k) K) (v : Option (Fin k) → K)
    (t : K) : eval (Function.update v none t) (rename some p) = eval v (rename some p) := by
  rw [eval_rename, eval_rename]
  congr 1

/-- **The Jacobian of a `σ`-family is affine in the scale `T = u none`.** For a blown face, the
Jacobian entry in the coordinate `some i` at `v` is `T · 2 c α² N_F n_{F,i}` plus its value at
`T = 0`. -/
theorem sigFam_jac_affine [DecidableEq K] {P : MvPolynomial (Vertex 4) K} {x₀ x₁ x₂ x₃ c : K}
    {v₁ v₂ : Vertex 4} (h1 : v₁ ≠ top4V) (h2 : v₂ ≠ top4V) (d : Fin k → Vertex 5 → K)
    (F : Fin 5) (i : Fin k) (v : Option (Fin k) → K) :
    let blown : Fin 5 → Prop := fun _ ↦ True
    let pa := famPa P x₀ x₁ x₂ x₃ blown (sigSp d) sigTp F
    let pb := famPb P x₀ x₁ x₂ x₃ c v₁ v₂ blown (sigSp d) sigTp F
    eval v (pa * pderiv (some i) pb - pb * pderiv (some i) pa) =
      v none * (2 * c * layeredGradA P x₀ x₁ x₂ x₃ bot4V ^ 2 *
        (∑ i', (d i' (Fin.insertNth F false v₁) - d i' (Fin.insertNth F false v₂)) * v (some i')) *
        (d i (Fin.insertNth F false v₁) - d i (Fin.insertNth F false v₂))) +
      eval (Function.update v none 0) (pa * pderiv (some i) pb - pb * pderiv (some i) pa) := by
  intro blown pa pb
  have hb : blown F := trivial
  rw [family_jac_blown hb, family_jac_blown hb]
  set α := layeredGradA P x₀ x₁ x₂ x₃ bot4V
  have hpa : famPa P x₀ x₁ x₂ x₃ blown (sigSp d) sigTp F =
      C α * (X none * C α + rename some (sigRho P x₀ x₁ x₂ x₃ d F)) := by
    simp only [famPa, if_pos hb, famKappa_sig]; rfl
  have hN := famN_sig d v₁ v₂ h1 h2 F
  rw [hpa, hN]
  have hpd : pderiv (some i) (C α * (X none * C α + rename some (sigRho P x₀ x₁ x₂ x₃ d F))) =
      C α * rename some (pderiv i (sigRho P x₀ x₁ x₂ x₃ d F)) := by
    rw [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul, map_add,
      Derivation.leibniz, pderiv_C, smul_zero, zero_add, smul_eq_mul,
      pderiv_X_of_ne (by simp), mul_zero, zero_add, pderiv_rename (Option.some_injective _)]
  have hNd : pderiv (some i) (rename some (∑ i', C (d i' (Fin.insertNth F false v₁) -
      d i' (Fin.insertNth F false v₂)) * X i')) =
      C (d i (Fin.insertNth F false v₁) - d i (Fin.insertNth F false v₂)) := by
    rw [pderiv_rename (Option.some_injective _), map_sum]
    simp only [Derivation.leibniz, pderiv_C, smul_zero, add_zero, smul_eq_mul, pderiv_X]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb'; simp [Pi.single_apply, hb']
    · simp
  rw [hpd, hNd]
  simp only [map_mul, map_add, eval_C, eval_X, eval_rename_some_update, Function.update_self]
  have hNv : eval v (rename some (∑ i', C (d i' (Fin.insertNth F false v₁) -
      d i' (Fin.insertNth F false v₂)) * X i')) =
      ∑ i', (d i' (Fin.insertNth F false v₁) - d i' (Fin.insertNth F false v₂)) * v (some i') := by
    simp [eval_rename]
  rw [hNv]
  ring

end R2Sigma

end IntegrableSystems.BHCC.GlobalO1Branch2W2
