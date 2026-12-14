/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZW3ZeroKleinNZCore
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZW3ZeroKleinNZPureE
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZW3ZeroKleinNZK4
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZW3ZeroKleinNZK3
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZW3ZeroMasterCore

/-!
# Theorem B (`Klein ≢ 0` Exclusion) for `O1SingCellW3ZeroNonzero` (`World2S2ZW3ZeroKleinNZ`)

Unconditionally proves **Theorem B (`Klein ≡ 0`)** for the `W₃ = 0` stratum (`∀ q, clearedGradX Q (lagW3 q) = 0`)
without any weight-2 vanishing hypothesis:

- **P1 (`eval_frozenPencil_wLow_eq_zero`, `eval_pderiv_lagW3_frozenPencil_wLow_eq_zero`):**
  The frozen pencil `Π_t := C (qφ.eval t) * killVarBT top4V Q + C (pφ.eval t) * pderiv top4V Q`
  vanishes together with all four weight-3 partial derivatives along `W_low` when `t = x₂`.
- **P2 (`eval_topProfile_frozenPencil_eq_topBForm`):**
  On every top profile `(x₀, x₁, x₂; y)`, `Π_{x₂}` equals the two-parameter Klein form
  `topBForm (c₁(x₀, x₁, x₂)) (c₂(x₀, x₁, x₂)) y`, with explicit polynomial coefficients
  `pencilC1Poly pφ qφ Q` and `pencilC2Poly pφ qφ Q`.
- **P3 (`coeff_poleLowerSer_frozenPencil_w3Perturb`, `coeff_eval₂_wPart_general`):**
  Along any pure weight-3 perturbation `η` of `layB x₀ x₁ x₂ u` with `A₀ ≠ 0` and `qφ(x₂) ≠ 0`,
  the lower solve `z_m` satisfies `coeff 0 = κ := pφ(x₂)/qφ(x₂)`, `coeff 1 = 0`, and
  `coeff 2 = -topBForm c₁ c₂ (lowW3 m) / (qφ(x₂) * A₀)`.
- **P4 (`wPart_PB_frozenPencil_structure`, `eval_A_U_eq_zero_of_clearedA1_rat_phi`):**
  At the upper point `U = topProfile x₁ x₂ u (fun _ ↦ κ) 0`, the upper frozen pencil `Π_u` has
  `wPart 0 = 0`, `wPart 1` and `wPart 2` pure `e`, and `wPart 4|_{e=0} = topBForm d₁ d₂ y`,
  while `eval U (pderiv top4V Q) = 0` from `clearedA1 Q = 0`.
- **Main Theorems:**
  - `topPencil_eq_zero_core` (`[CharZero K]`, without `[IsAlgClosed K]`!):
    `∀ x₀ x₁ x₂ : K, ∀ y : Fin 4 → K, qφ.eval x₂ * eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) + pφ.eval x₂ * eval (topProfile x₀ x₁ x₂ y 0) (pderiv top4V Q) = 0`.
  - `topPencil_eq_zero_of_singData_w3Zero`: exact `SingData` interface matching `MasterMCore.topB_phi_zero`.
  - `kleinZero_of_singData_w3Zero`: exact `KleinZero Q` conclusion plugging directly into `exists_masterMCore`.
  - `exists_masterMCore_of_singData_w3Zero`: direct bridge from `SingData Q` + `hW3` to `MasterMCore Q p q`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.W3Zero

open MvPolynomial Cube
open Function hiding eval
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep hiding lagW3Idx
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect hiding coeff_wPart wPart
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.W3Zero.KleinNZ

noncomputable section

open scoped Classical

variable {K : Type*} [Field K]

/-! ### Section 1. Frozen Pencil & P1–P2 (Klein Representation) -/

/-- The frozen pencil `Π_t := qφ(t) B + pφ(t) A`, where `t : K` is frozen as a scalar parameter
so multiaffinity in all cube coordinates is preserved. -/
def frozenPencil (pφ qφ : Polynomial K) (Q : MvPolynomial (Vertex 4) K) (t : K) :
    MvPolynomial (Vertex 4) K :=
  MvPolynomial.C (qφ.eval t) * killVarBT top4V Q + MvPolynomial.C (pφ.eval t) * pderiv top4V Q

theorem isMultiAffine_frozenPencil {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (pφ qφ : Polynomial K) (t : K) : IsMultiAffine (frozenPencil pφ qφ Q t) := fun v ↦ by
  unfold frozenPencil
  refine (degreeOf_add_le v _ _).trans (max_le ?_ ?_)
  · exact (degreeOf_mul_le v _ _).trans (by rw [degreeOf_C, zero_add]; exact (degreeOf_killVarBT_le top4V v Q).trans (hMA v))
  · exact (degreeOf_mul_le v _ _).trans (by rw [degreeOf_C, zero_add]; exact (pderiv_degreeOf_le_bt top4V v Q).trans (hMA v))

theorem degreeOf_top4V_frozenPencil {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (pφ qφ : Polynomial K) (t : K) : (frozenPencil pφ qφ Q t).degreeOf top4V = 0 := by
  unfold frozenPencil
  refine Nat.eq_zero_of_le_zero ((degreeOf_add_le top4V _ _).trans (max_le ?_ ?_))
  · exact (degreeOf_mul_le top4V _ _).trans (by rw [degreeOf_C, degreeOf_killVarBT_self])
  · exact (degreeOf_mul_le top4V _ _).trans (by rw [degreeOf_C, degreeOf_pderiv_self_eq_zero_bt (hMA top4V)])

def _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZ_liftVarNZ {σ : Type*} (v : σ) (f : Polynomial K) : MvPolynomial σ K :=
  Polynomial.aeval (X v : MvPolynomial σ K) f

private theorem eval_liftVarNZ {σ : Type*} (v : σ) (f : Polynomial K) (g : σ → K) :
    eval g (_p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZ_liftVarNZ v f) = f.eval (g v) := by
  unfold _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZ_liftVarNZ
  induction f using Polynomial.induction_on' with
  | add a b ha hb => simp only [map_add, Polynomial.eval_add, ha, hb]
  | monomial n c => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial]

private theorem liftVarNZ_ne_zero [Infinite K] {σ : Type*} [DecidableEq σ] (v : σ)
    {f : Polynomial K} (hf : f ≠ 0) : _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZ_liftVarNZ v f ≠ 0 := by
  intro h0
  obtain ⟨t, ht⟩ : ∃ t : K, f.eval t ≠ 0 := by
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset f.roots.toFinset
    exact ⟨t, fun h ↦ ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf).mpr h))⟩
  have he := congrArg (MvPolynomial.eval (fun _ : σ ↦ t)) h0
  rw [eval_liftVarNZ, map_zero] at he
  exact ht he

/-- **P1a (Value on `W_low`):** For all `x₀ x₁ x₂ x₃ : K`, `Π_{x₂}(W_low) = 0`. -/
theorem eval_frozenPencil_wLow_eq_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    {pφ qφ : Polynomial K}
    (hrel : ∀ m : Fin 3 → K,
      qφ.eval (m 1) * eval m (allDegBeta Q) + pφ.eval (m 1) * eval m (allDegAlpha Q) = 0)
    (x₀ x₁ x₂ x₃ : K) :
    eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (frozenPencil pφ qφ Q x₂) = 0 := by
  have hα4 : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := fun h0 ↦
    hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3) (h0.trans (map_zero _).symm))
  have hpoly0 : _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZ_liftVarNZ (2 : Fin 4) qφ * allDegB Q + _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZ_liftVarNZ (2 : Fin 4) pφ * allDegA Q = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα4 fun x hx ↦ ?_
    have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
    rw [eval_rename, hmid] at hx
    have hr := hrel (midTriple x)
    have hm1 : midTriple x 1 = x 2 := rfl
    rw [hm1] at hr
    have hdisc := congrArg (eval (midTriple x)) hΔ
    unfold allDegDisc at hdisc
    simp only [map_sub, map_mul, map_zero] at hdisc
    have hA_ev : eval x (allDegA Q) = eval (midTriple x) (allDegAlpha Q) * x 0 + eval (midTriple x) (allDegGamma Q) := by
      unfold allDegA; simp only [map_add, map_mul, eval_rename, eval_X, hmid]
    have hB_ev : eval x (allDegB Q) = eval (midTriple x) (allDegBeta Q) * x 0 + eval (midTriple x) (allDegDelta Q) := by
      unfold allDegB; simp only [map_add, map_mul, eval_rename, eval_X, hmid]
    have hmul : eval (midTriple x) (allDegAlpha Q) *
        (qφ.eval (x 2) * eval x (allDegB Q) + pφ.eval (x 2) * eval x (allDegA Q)) = 0 := by
      rw [hA_ev, hB_ev]
      linear_combination (eval (midTriple x) (allDegAlpha Q) * x 0 + eval (midTriple x) (allDegGamma Q)) * hr +
        qφ.eval (x 2) * hdisc
    have hval := (mul_eq_zero.mp hmul).resolve_left hx
    simp only [map_add, map_mul, eval_liftVarNZ]
    exact hval
  have he := congrArg (eval ![x₀, x₁, x₂, x₃]) hpoly0
  simp only [map_add, map_mul, eval_liftVarNZ, map_zero] at he
  have hAB := eval_diag_topA_topB_eq_allDeg hMA x₀ x₁ x₂ x₃
  rw [eval_topA, eval_topB] at hAB
  have hupd0 : update (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) top4V 0 = topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 := by
    funext v; by_cases hv : v = top4V
    · subst hv; simp [topProfile, wt_top4V_kw]
    · rw [update_of_ne hv]
  unfold frozenPencil
  simp only [map_add, map_mul, eval_C, eval_killVarBT, hupd0, hAB.1, hAB.2]
  exact he

/-- **P1b (Weight-3 partials on `W_low`):** For all `q : Fin 4` and all `x₀ x₁ x₂ x₃ : K`,
`∂_{lagW3 q} Π_{x₂}(W_low) = 0`. -/
theorem eval_pderiv_lagW3_frozenPencil_wLow_eq_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hα : allDegAlpha Q ≠ 0)
    (hW3 : ∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0)
    {pφ qφ : Polynomial K}
    (hrel : ∀ m : Fin 3 → K,
      qφ.eval (m 1) * eval m (allDegBeta Q) + pφ.eval (m 1) * eval m (allDegAlpha Q) = 0)
    (q : Fin 4) (x₀ x₁ x₂ x₃ : K) :
    eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv (lagW3 q) (frozenPencil pφ qφ Q x₂)) = 0 := by
  have hne_top : lagW3 q ≠ top4V := fun h ↦ by
    have := congrArg Cube.weight h; rw [wt_lagW3_kw, wt_top4V_kw] at this; omega
  have hα4 : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := fun h0 ↦
    hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3) (h0.trans (map_zero _).symm))
  have hpd_decomp (g : Vertex 4 → K) (t : K) :
      eval (update g top4V t) (pderiv (lagW3 q) Q) =
        eval (update g top4V 0) (pderiv (lagW3 q) (killVarBT top4V Q)) +
          t * eval (update g top4V 0) (pderiv (lagW3 q) (pderiv top4V Q)) := by
    have hlin (s : K) :
        eval (update (update g top4V t) (lagW3 q) s) Q =
          eval (update (update g top4V 0) (lagW3 q) s) (killVarBT top4V Q) +
            t * eval (update (update g top4V 0) (lagW3 q) s) (pderiv top4V Q) := by
      have hcomm (u : K) : update (update g top4V u) (lagW3 q) s = update (update g (lagW3 q) s) top4V u :=
        update_comm hne_top.symm u s g
      rw [hcomm t, hcomm 0, eval_update_linear_kw (hMA top4V) (update g (lagW3 q) s) t,
        eval_killVarBT, update_idem, eval_eq_of_degreeOf_eq_zero_kw
          (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)) (update (update g (lagW3 q) s) top4V 0)
          (update g (lagW3 q) s) (fun w hw ↦ update_of_ne hw _ _)]
      ring
    have hQ1 := eval_update_linear_kw (hMA (lagW3 q)) (update g top4V t) 1
    have hQ0 := eval_update_linear_kw (hMA (lagW3 q)) (update g top4V t) 0
    have hB1 := eval_update_linear_kw ((degreeOf_killVarBT_le top4V (lagW3 q) Q).trans (hMA (lagW3 q))) (update g top4V 0) 1
    have hB0 := eval_update_linear_kw ((degreeOf_killVarBT_le top4V (lagW3 q) Q).trans (hMA (lagW3 q))) (update g top4V 0) 0
    have hA1 := eval_update_linear_kw ((pderiv_degreeOf_le_bt top4V (lagW3 q) Q).trans (hMA (lagW3 q))) (update g top4V 0) 1
    have hA0 := eval_update_linear_kw ((pderiv_degreeOf_le_bt top4V (lagW3 q) Q).trans (hMA (lagW3 q))) (update g top4V 0) 0
    have hl1 := hlin 1; have hl0 := hlin 0
    linear_combination -(hQ1 - hQ0) + (hB1 - hB0) + t * (hA1 - hA0) + hl1 - hl0
  let subWlow : Vertex 4 → MvPolynomial (Fin 4) K := fun v ↦
    if Cube.weight v = 0 then X 0
    else if Cube.weight v = 1 then X 1
    else if Cube.weight v = 2 then X 2
    else if Cube.weight v = 3 then X 3
    else 0
  have hev_subWlow (P : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) :
      eval x (eval₂ C subWlow P) = eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) P := by
    rw [eval_eval₂_C_kw]; congr 2; funext v; dsimp only [subWlow, topProfile]; split_ifs <;> simp
  have hpoly0 : _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZ_liftVarNZ (2 : Fin 4) qφ * eval₂ C subWlow (pderiv (lagW3 q) (killVarBT top4V Q)) +
      _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZ_liftVarNZ (2 : Fin 4) pφ * eval₂ C subWlow (pderiv (lagW3 q) (pderiv top4V Q)) = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα4 fun x hx ↦ ?_
    have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
    rw [eval_rename, hmid] at hx
    have hcg := congrArg (eval x) (hW3 q)
    rw [map_zero, eval_clearedGradX Q (lagW3 q) x hx] at hcg
    have hpd0 : eval (splitProfX Q x) (pderiv (lagW3 q) Q) = 0 :=
      (mul_eq_zero.mp hcg).resolve_left (pow_ne_zero _ hx)
    have hprof : splitProfX Q x = update (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) top4V (x4Val Q x) := by
      funext v; rw [splitProfX_eq_weightFin5]
      by_cases hv : v = top4V
      · subst hv; simp [weightFin5, wt_top4V_kw, update_self]
      · rw [update_of_ne hv]; unfold weightFin5 topProfile
        have hle := Cube.CountingCompletion.weight_le v
        have hlt : Cube.weight v < 4 := by
          by_contra hge; exact hv (eq_top4V_of_wt4_kw v (by omega))
        have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
        rcases hcases with h | h | h | h <;> simp [h]
    have hprof0 : update (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) top4V 0 =
        topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0 := by
      funext v; by_cases hv : v = top4V
      · subst hv; simp [topProfile, wt_top4V_kw]
      · rw [update_of_ne hv]
    rw [hprof, hpd_decomp, hprof0] at hpd0
    have hqx4 : qφ.eval (x 2) * x4Val Q x = pφ.eval (x 2) := by
      have hr := hrel (midTriple x)
      have hm1 : midTriple x 1 = x 2 := rfl
      rw [hm1] at hr
      unfold x4Val; field_simp [hx]; linear_combination -hr
    simp only [map_add, map_mul, eval_liftVarNZ, hev_subWlow]
    linear_combination qφ.eval (x 2) * hpd0 -
      eval (topProfile (x 0) (x 1) (x 2) (fun _ ↦ x 3) 0) (pderiv (lagW3 q) (pderiv top4V Q)) * hqx4
  have he := congrArg (eval ![x₀, x₁, x₂, x₃]) hpoly0
  simp only [map_add, map_mul, eval_liftVarNZ, hev_subWlow, map_zero] at he
  unfold frozenPencil
  simp only [map_add, Derivation.leibniz, smul_eq_mul, pderiv_C, mul_zero, add_zero, map_mul, eval_C]
  exact he

/-- Explicit polynomial coefficients `c₁(x₀, x₁, x₂)` and `c₂(x₀, x₁, x₂)` of the Klein form
of `Π_{x₂}` on top profiles (`eval ![x₀, x₁, x₂] (pencilC1Poly pφ qφ Q) = Π_{x₂}(x₀, x₁, x₂; 1,1,0,0)`). -/
def pencilC1Poly (pφ qφ : Polynomial K) (Q : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 3) K :=
  let sub1100 : Vertex 4 → MvPolynomial (Fin 3) K := fun v ↦
    if Cube.weight v = 0 then X 0
    else if Cube.weight v = 1 then X 1
    else if Cube.weight v = 2 then X 2
    else if Cube.weight v = 3 then if lagW3Idx v = 0 ∨ lagW3Idx v = 1 then 1 else 0
    else 0
  _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZ_liftVarNZ (2 : Fin 3) qφ * eval₂ C sub1100 (killVarBT top4V Q) +
    _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZ_liftVarNZ (2 : Fin 3) pφ * eval₂ C sub1100 (pderiv top4V Q)

def pencilC2Poly (pφ qφ : Polynomial K) (Q : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 3) K :=
  let sub1010 : Vertex 4 → MvPolynomial (Fin 3) K := fun v ↦
    if Cube.weight v = 0 then X 0
    else if Cube.weight v = 1 then X 1
    else if Cube.weight v = 2 then X 2
    else if Cube.weight v = 3 then if lagW3Idx v = 0 ∨ lagW3Idx v = 2 then 1 else 0
    else 0
  _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZ_liftVarNZ (2 : Fin 3) qφ * eval₂ C sub1010 (killVarBT top4V Q) +
    _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZ_liftVarNZ (2 : Fin 3) pφ * eval₂ C sub1010 (pderiv top4V Q)

theorem eval_pencilC1Poly (pφ qφ : Polynomial K) (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ : K) :
    eval ![x₀, x₁, x₂] (pencilC1Poly pφ qφ Q) =
      eval (topProfile x₀ x₁ x₂ ![1, 1, 0, 0] 0) (frozenPencil pφ qφ Q x₂) := by
  unfold pencilC1Poly frozenPencil
  simp only [map_add, map_mul, eval_liftVarNZ, eval_C, eval_eval₂_C_kw]
  have harg : (fun v : Vertex 4 ↦ eval ![x₀, x₁, x₂]
      (if Cube.weight v = 0 then (X 0 : MvPolynomial (Fin 3) K)
       else if Cube.weight v = 1 then X 1
       else if Cube.weight v = 2 then X 2
       else if Cube.weight v = 3 then if lagW3Idx v = 0 ∨ lagW3Idx v = 1 then 1 else 0
       else 0)) = topProfile x₀ x₁ x₂ ![1, 1, 0, 0] 0 := by
    funext v; unfold topProfile
    by_cases h0 : Cube.weight v = 0
    · simp [h0]
    · by_cases h1 : Cube.weight v = 1
      · simp [h1]
      · by_cases h2 : Cube.weight v = 2
        · simp [h2]
        · by_cases h3 : Cube.weight v = 3
          · simp only [h3, ↓reduceIte]
            generalize lagW3Idx v = idx; fin_cases idx <;> simp
          · simp [h0, h1, h2, h3]
  rw [harg]; rfl

theorem eval_pencilC2Poly (pφ qφ : Polynomial K) (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ : K) :
    eval ![x₀, x₁, x₂] (pencilC2Poly pφ qφ Q) =
      eval (topProfile x₀ x₁ x₂ ![1, 0, 1, 0] 0) (frozenPencil pφ qφ Q x₂) := by
  unfold pencilC2Poly frozenPencil
  simp only [map_add, map_mul, eval_liftVarNZ, eval_C, eval_eval₂_C_kw]
  have harg : (fun v : Vertex 4 ↦ eval ![x₀, x₁, x₂]
      (if Cube.weight v = 0 then (X 0 : MvPolynomial (Fin 3) K)
       else if Cube.weight v = 1 then X 1
       else if Cube.weight v = 2 then X 2
       else if Cube.weight v = 3 then if lagW3Idx v = 0 ∨ lagW3Idx v = 2 then 1 else 0
       else 0)) = topProfile x₀ x₁ x₂ ![1, 0, 1, 0] 0 := by
    funext v; unfold topProfile
    by_cases h0 : Cube.weight v = 0
    · simp [h0]
    · by_cases h1 : Cube.weight v = 1
      · simp [h1]
      · by_cases h2 : Cube.weight v = 2
        · simp [h2]
        · by_cases h3 : Cube.weight v = 3
          · simp only [h3, ↓reduceIte]
            generalize lagW3Idx v = idx; fin_cases idx <;> simp
          · simp [h0, h1, h2, h3]
  rw [harg]; rfl

/-- **P2 (Klein Representation of `Π_{x₂}`):** On every top profile `(x₀, x₁, x₂; y)`,
`Π_{x₂}(topProfile x₀ x₁ x₂ y 0) = topBForm (c₁(x₀, x₁, x₂)) (c₂(x₀, x₁, x₂)) y`! -/
theorem eval_topProfile_frozenPencil_eq_topBForm [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW3 : ∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0)
    {pφ qφ : Polynomial K}
    (hrel : ∀ m : Fin 3 → K,
      qφ.eval (m 1) * eval m (allDegBeta Q) + pφ.eval (m 1) * eval m (allDegAlpha Q) = 0)
    (x₀ x₁ x₂ : K) (y : Fin 4 → K) :
    eval (topProfile x₀ x₁ x₂ y 0) (frozenPencil pφ qφ Q x₂) =
      topBForm (eval ![x₀, x₁, x₂] (pencilC1Poly pφ qφ Q))
        (eval ![x₀, x₁, x₂] (pencilC2Poly pφ qφ Q)) y := by
  let subY : Vertex 4 → MvPolynomial (Fin 4) K := fun v ↦
    if Cube.weight v = 0 then C x₀
    else if Cube.weight v = 1 then C x₁
    else if Cube.weight v = 2 then C x₂
    else if Cube.weight v = 3 then X (lagW3Idx v)
    else 0
  let f : MvPolynomial (Fin 4) K := eval₂ C subY (frozenPencil pφ qφ Q x₂)
  have hf_eval (z : Fin 4 → K) : eval z f = eval (topProfile x₀ x₁ x₂ z 0) (frozenPencil pφ qφ Q x₂) := by
    dsimp only [f]; rw [eval_eval₂_C_kw]
    congr 2; funext v; dsimp only [subY, topProfile]; split_ifs <;> simp
  have hf_ma (q : Fin 4) : f.degreeOf q ≤ 1 := by
    dsimp only [f]
    have hP_ma := isMultiAffine_frozenPencil hMA pφ qφ x₂
    conv_lhs => rw [(frozenPencil pφ qφ Q x₂).as_sum, eval₂_sum]
    refine (degreeOf_sum_le q _ _).trans (Finset.sup_le fun d hd ↦ ?_)
    rw [eval₂_monomial]; refine (degreeOf_mul_le q _ _).trans ?_; rw [degreeOf_C, zero_add]
    refine (degreeOf_prod_le q _ _).trans ?_
    have hterm : ∀ v ∈ d.support, (subY v ^ d v).degreeOf q ≤ if v = lagW3 q then d v else 0 := fun v _ ↦ by
      refine (degreeOf_pow_le q _ _).trans ?_
      dsimp only [subY]
      by_cases h0 : Cube.weight v = 0
      · rw [ite_eq_left h0, degreeOf_C, mul_zero]; exact Nat.zero_le _
      · rw [ite_eq_right h0]
        by_cases h1 : Cube.weight v = 1
        · rw [ite_eq_left h1, degreeOf_C, mul_zero]; exact Nat.zero_le _
        · rw [ite_eq_right h1]
          by_cases h2 : Cube.weight v = 2
          · rw [ite_eq_left h2, degreeOf_C, mul_zero]; exact Nat.zero_le _
          · rw [ite_eq_right h2]
            by_cases h3 : Cube.weight v = 3
            · rw [ite_eq_left h3, degreeOf_X]
              by_cases hvq : v = lagW3 q
              · subst hvq; rw [lagW3Idx_lagW3_kw]; simp
              · have hne : lagW3Idx v ≠ q := fun h ↦ hvq (by rw [← lagW3_lagW3Idx_kw v h3, h])
                simp [hvq, Ne.symm hne]
            · rw [ite_eq_right h3, degreeOf_zero, mul_zero]; exact Nat.zero_le _
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_ite_eq']
    split_ifs with hv
    · exact (monomial_le_degreeOf (lagW3 q) hd).trans (hP_ma (lagW3 q))
    · exact Nat.zero_le _
  have hf_three (slot : Fin 4) (a b : K) : eval (update (fun _ : Fin 4 ↦ b) slot a) f = 0 := by
    rw [hf_eval]
    have hprof : topProfile x₀ x₁ x₂ (update (fun _ : Fin 4 ↦ b) slot a) 0 =
        update (topProfile x₀ x₁ x₂ (fun _ ↦ b) 0) (lagW3 slot) a := by
      funext v; unfold topProfile
      by_cases hv : v = lagW3 slot
      · subst hv; simp [wt_lagW3_kw, lagW3Idx_lagW3_kw]
      · rw [update_of_ne hv]
        by_cases h0 : Cube.weight v = 0
        · simp [h0]
        · by_cases h1 : Cube.weight v = 1
          · simp [h1]
          · by_cases h2 : Cube.weight v = 2
            · simp [h2]
            · by_cases h3 : Cube.weight v = 3
              · have hne : lagW3Idx v ≠ slot := fun h ↦ hv (by rw [← lagW3_lagW3Idx_kw v h3, h])
                simp [h3, update_of_ne hne]
              · simp [h0, h1, h2, h3]
    rw [hprof, eval_update_linear_kw (isMultiAffine_frozenPencil hMA pφ qφ x₂ (lagW3 slot))]
    have hself := eval_update_linear_kw (isMultiAffine_frozenPencil hMA pφ qφ x₂ (lagW3 slot))
      (topProfile x₀ x₁ x₂ (fun _ ↦ b) 0) b
    have hupd_b : update (topProfile x₀ x₁ x₂ (fun _ ↦ b) 0) (lagW3 slot) b =
        topProfile x₀ x₁ x₂ (fun _ ↦ b) 0 := by
      funext v; by_cases hv : v = lagW3 slot
      · subst hv; simp [topProfile, wt_lagW3_kw]
      · rw [update_of_ne hv]
    rw [hupd_b] at hself
    have hv0 := eval_frozenPencil_wLow_eq_zero hMA hα hΔ hrel x₀ x₁ x₂ b
    have hpd0 := eval_pderiv_lagW3_frozenPencil_wLow_eq_zero hMA hα hW3 hrel slot x₀ x₁ x₂ b
    rw [hv0] at hself; rw [hpd0, mul_zero] at hself ⊢
    linear_combination -hself
  obtain ⟨c₁, c₂, hform⟩ := multiaffine4_eq_topBForm_of_three_eq hf_ma hf_three
  have hc1_eq : c₁ = eval ![x₀, x₁, x₂] (pencilC1Poly pφ qφ Q) := by
    rw [eval_pencilC1Poly, ← hf_eval, hform]; simp [topBForm]
  have hc2_eq : c₂ = eval ![x₀, x₁, x₂] (pencilC2Poly pφ qφ Q) := by
    rw [eval_pencilC2Poly, ← hf_eval, hform]; simp [topBForm]
  rw [← hf_eval, hform, hc1_eq, hc2_eq]

/-! ### Section 2. P3–P4: Lower Power-Series Expansion & Upper Pencil Structure -/

private theorem missCoord_ins_true_wt3_nz (i : Fin 5) (v : Vertex 4) (hv : Cube.weight v = 3) :
    missCoord (Fin.insertNth i true v) = i.succAbove (lagW3Idx v) := by
  revert i v hv; decide

private theorem lower4_top_nz (σ : InitialData 4 K) (j : Fin 5) : lower4 σ j top4V = 0 := by
  have hw4 : Cube.weight (Fin.insertNth j false top4V : Vertex 5) = 4 := by revert j; decide
  simp [lower4, ext0, hw4]

private theorem layB_lower4_nz (x₀ x₁ x₂ x₃ : K) (l : Fin 5) :
    lower4 (layB x₀ x₁ x₂ x₃) l = topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 := by
  funext v
  by_cases hv : v = top4V
  · subst hv; rw [lower4_top_nz, topProfile_top4V]
  · rw [layB, lower4_w3PerturbInit_of_ne_top _ _ _ _ _ _ l hv]; simp

private theorem layB_upLimB_zero_nz (x₀ x₁ x₂ x₃ : K) (i : Fin 5) :
    upLimB (layB x₀ x₁ x₂ x₃) (fun _ ↦ 0) i = topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0 := by
  funext v
  unfold upLimB layB w3PerturbInit topProfile
  have hweq := wt_ins_true_kw i v
  have hle := Cube.CountingCompletion.weight_le v
  have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
      Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
  rcases hcases with h | h | h | h | h
  · rw [dite_eq_left (by omega)]; simp [hweq, h]
  · rw [dite_eq_left (by omega)]; simp [hweq, h]
  · rw [dite_eq_left (by omega)]; simp [hweq, h]
  · rw [dite_eq_right (by omega), ite_eq_left (by omega)]; simp [h]
  · rw [dite_eq_right (by omega), ite_eq_right (by omega)]; simp [h]

private theorem poleUpSer_layB_le2_nz (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K)
    (η : Vertex 5 → K) (i : Fin 5) (v : Vertex 4) (hv : Cube.weight v ≤ 2) :
    poleUpSer (offPath (layB x₀ x₁ x₂ x₃) η) (offQA Q (layB x₀ x₁ x₂ x₃) η)
        (offQB Q (layB x₀ x₁ x₂ x₃) η) i v =
      PowerSeries.C (topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0 v) +
        PowerSeries.C (upVel η i v) * PowerSeries.X := by
  have hlt : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by rw [wt_ins_true_kw]; omega
  unfold poleUpSer offPath upVel
  rw [dite_eq_left hlt, ite_eq_left hlt]
  congr 2
  have hlim := congrFun (layB_upLimB_zero_nz x₀ x₁ x₂ x₃ i) v
  unfold upLimB at hlim; rw [dite_eq_left hlt] at hlim; exact hlim

private theorem poleUpSer_w3_nz (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (η : Vertex 5 → K) (i : Fin 5) (v : Vertex 4) (hv : Cube.weight v = 3) :
    poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i v =
      -offQB Q b η (i.succAbove (lagW3Idx v)) *
        (offQA Q b η (i.succAbove (lagW3Idx v)))⁻¹ := by
  have h4 : Cube.weight (Fin.insertNth i true v : Vertex 5) = 4 := by rw [wt_ins_true_kw, hv]
  unfold poleUpSer
  rw [dite_eq_right (by omega), ite_eq_left h4, missCoord_ins_true_wt3_nz i v hv]

private theorem poleUpSer_top4V_nz (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (η : Vertex 5 → K) (i : Fin 5) :
    poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i top4V = 0 := by
  have h5 : Cube.weight (Fin.insertNth i true top4V : Vertex 5) = 5 := by
    rw [wt_ins_true_kw, wt_top4V_kw]
  unfold poleUpSer; rw [dite_eq_right (by omega), ite_eq_right (by omega)]

private theorem upVec23_eq_vec23_nz (η : Vertex 5 → K) (ζ : Fin 5 → K) (i : Fin 5) :
    (fun v : Vertex 4 ↦ if Cube.weight v = 2 then upVel η i v
      else if Cube.weight v = 3 then ζ (i.succAbove (lagW3Idx v)) else 0) =
    vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q)) := by
  funext v; unfold vec23 faceW2
  by_cases h2 : Cube.weight v = 2
  · rw [ite_eq_left h2, ite_eq_left h2, w2Vert4_w2Idx4_kw v h2]
    unfold upVel
    have hlt : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by rw [wt_ins_true_kw, h2]; omega
    rw [ite_eq_left hlt]
  · rw [ite_eq_right h2, ite_eq_right h2]

/-- **P3 (Lower-Face Power-Series Expansion):**
Along any pure weight-3 perturbation `η` of `layB x₀ x₁ x₂ u` with `A₀ ≠ 0` and `qφ(x₂) ≠ 0`,
the lower solve `z_m = -offQB / offQA` has `coeff 0 = pφ(x₂)/qφ(x₂)`, `coeff 1 = 0`, and
`coeff 2 = -topBForm c₁ c₂ (lowW3 m) / (qφ(x₂) * A₀)`! -/
theorem coeff_poleLowerSer_frozenPencil_w3Perturb [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW3 : ∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0)
    {pφ qφ : Polynomial K}
    (hrel : ∀ m : Fin 3 → K,
      qφ.eval (m 1) * eval m (allDegBeta Q) + pφ.eval (m 1) * eval m (allDegAlpha Q) = 0)
    (x₀ x₁ x₂ u : K)
    (hA_reg : eval (topProfile x₀ x₁ x₂ (fun _ ↦ u) 0) (pderiv top4V Q) ≠ 0)
    (hq_x2 : qφ.eval x₂ ≠ 0)
    {η : Vertex 5 → K} (hη : ∀ w : Vertex 5, Cube.weight w ≠ 3 → η w = 0) (m : Fin 5) :
    PowerSeries.coeff 0 (-offQB Q (layB x₀ x₁ x₂ u) η m * (offQA Q (layB x₀ x₁ x₂ u) η m)⁻¹) =
      pφ.eval x₂ / qφ.eval x₂ ∧
    PowerSeries.coeff 1 (-offQB Q (layB x₀ x₁ x₂ u) η m * (offQA Q (layB x₀ x₁ x₂ u) η m)⁻¹) = 0 ∧
    PowerSeries.coeff 2 (-offQB Q (layB x₀ x₁ x₂ u) η m * (offQA Q (layB x₀ x₁ x₂ u) η m)⁻¹) =
      -(topBForm (eval ![x₀, x₁, x₂] (pencilC1Poly pφ qφ Q))
        (eval ![x₀, x₁, x₂] (pencilC2Poly pφ qφ Q))
        (fun q ↦ η (miss2Vert m (m.succAbove q)))) /
        (qφ.eval x₂ * eval (topProfile x₀ x₁ x₂ (fun _ ↦ u) 0) (pderiv top4V Q)) := by
  set b := layB x₀ x₁ x₂ u
  set A_ser := offQA Q b η m
  set B_ser := offQB Q b η m
  set z_ser := -B_ser * A_ser⁻¹
  set κ := pφ.eval x₂ / qφ.eval x₂
  set A0 := eval (topProfile x₀ x₁ x₂ (fun _ ↦ u) 0) (pderiv top4V Q)
  set c₁ := eval ![x₀, x₁, x₂] (pencilC1Poly pφ qφ Q)
  set c₂ := eval ![x₀, x₁, x₂] (pencilC2Poly pφ qφ Q)
  set yη : Fin 4 → K := fun q ↦ η (miss2Vert m (m.succAbove q))
  set val := topBForm c₁ c₂ yη
  have hnotInd : ¬ offInd Q b m := by unfold offInd; rw [layB_lower4_nz]; exact hA_reg
  have hA0_c : PowerSeries.coeff 0 A_ser = A0 := by
    dsimp only [A_ser]; rw [coeff_zero_offQA, ite_eq_right hnotInd, layB_lower4_nz]
  have hA_ne : PowerSeries.constantCoeff A_ser ≠ 0 := by rwa [← PowerSeries.coeff_zero_eq_constantCoeff, hA0_c]
  have hmul : A_ser * z_ser = -B_ser := by
    dsimp only [z_ser]; rw [mul_left_comm, PowerSeries.mul_inv_cancel A_ser hA_ne, mul_one]
  -- Evaluate `qφ(x₂) * B_ser + pφ(x₂) * A_ser = C val * X^2` via P2!
  have hPi_ser : PowerSeries.C (qφ.eval x₂) * B_ser + PowerSeries.C (pφ.eval x₂) * A_ser =
      PowerSeries.C val * PowerSeries.X ^ 2 := by
    have hA_eq : A_ser = offSA Q b η m := by dsimp only [A_ser]; unfold offQA; rw [ite_eq_right hnotInd]
    have hB_eq : B_ser = offSB Q b η m := by dsimp only [B_ser]; unfold offQB; rw [ite_eq_right hnotInd]
    rw [hA_eq, hB_eq]
    let pPoly : Polynomial K :=
      eval₂ Polynomial.C (fun v : Vertex 4 ↦
        Polynomial.C (lower4 b m v) + Polynomial.C (lowEta η m v) * Polynomial.X)
        (frozenPencil pφ qφ Q x₂)
    have hp_lift : PowerSeries.C (qφ.eval x₂) * offSB Q b η m + PowerSeries.C (pφ.eval x₂) * offSA Q b η m =
        (pPoly : PowerSeries K) := by
      unfold offSB offSA linSer pPoly frozenPencil
      have hcoe : ∀ P : MvPolynomial (Vertex 4) K,
          ((eval₂ Polynomial.C (fun v : Vertex 4 ↦
            Polynomial.C (lower4 b m v) + Polynomial.C (lowEta η m v) * Polynomial.X) P : Polynomial K) : PowerSeries K) =
          eval₂ PowerSeries.C (fun v : Vertex 4 ↦
            PowerSeries.C (lower4 b m v) + PowerSeries.C (lowEta η m v) * PowerSeries.X) P := by
        intro P
        induction P using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp only [eval₂_add, Polynomial.coe_add, hp, hq]
        | mul_X p v ih =>
          simp only [eval₂_mul, eval₂_X, Polynomial.coe_mul, Polynomial.coe_add,
            Polynomial.coe_C, Polynomial.coe_X, ih]
      rw [hcoe, eval₂_add, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C]
    have hp_eval (t : K) : pPoly.eval t = val * t ^ 2 := by
      have hev : pPoly.eval t = eval (fun v ↦ lower4 b m v + lowEta η m v * t) (frozenPencil pφ qφ Q x₂) := by
        dsimp only [pPoly]
        induction (frozenPencil pφ qφ Q x₂) using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
        | mul_X p v ih =>
          simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, Polynomial.eval_add,
            Polynomial.eval_C, Polynomial.eval_X, map_mul, eval_X, ih]
      rw [hev]
      have hprof : (fun v ↦ lower4 b m v + lowEta η m v * t) =
          topProfile x₀ x₁ x₂ (fun q ↦ u + t * yη q) 0 := by
        funext v; rw [layB_lower4_nz]; unfold lowEta
        by_cases h3 : Cube.weight v = 3
        · have hne_top : v ≠ top4V := fun h ↦ by rw [h, wt_top4V_kw] at h3; omega
          rw [ite_eq_right hne_top]
          have hv : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx_kw v h3).symm
          rw [hv, ins_false_lagW3_eq_miss2Vert_kw]
          simp only [topProfile, wt_lagW3_kw, show ¬ (3 = 0) by omega, show ¬ (3 = 1) by omega,
            show ¬ (3 = 2) by omega, ↓reduceIte, lagW3Idx_lagW3_kw, yη]
          ring
        · by_cases htop : v = top4V
          · subst htop; simp [topProfile, wt_top4V_kw]
          · rw [ite_eq_right htop]
            have hne3 : Cube.weight (Fin.insertNth m false v : Vertex 5) ≠ 3 := by rw [wt_ins_false_kw]; exact h3
            rw [hη _ hne3, zero_mul, add_zero]
            unfold topProfile; split_ifs <;> first | exact absurd ‹_› h3 | rfl
      rw [hprof, eval_topProfile_frozenPencil_eq_topBForm hMA hα hΔ hW3 hrel,
        topBForm_translate, topBForm_smul]; ring
    have hp_eq : pPoly = Polynomial.C val * Polynomial.X ^ 2 :=
      Polynomial.funext fun t ↦ by rw [hp_eval, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    rw [hp_lift, hp_eq]; simp
  -- Rewrite as `qφ(x₂) * A_ser * (z_ser - C κ) = -C val * X^2`!
  set w_ser := z_ser - PowerSeries.C κ
  have hmul_w : PowerSeries.C (qφ.eval x₂) * A_ser * w_ser = -PowerSeries.C val * PowerSeries.X ^ 2 := by
    have hqκ : PowerSeries.C (qφ.eval x₂) * PowerSeries.C κ = PowerSeries.C (pφ.eval x₂) := by
      rw [← map_mul]; congr 1; dsimp only [κ]; exact mul_div_cancel₀ _ hq_x2
    calc PowerSeries.C (qφ.eval x₂) * A_ser * w_ser
        = PowerSeries.C (qφ.eval x₂) * (A_ser * z_ser) - (PowerSeries.C (qφ.eval x₂) * PowerSeries.C κ) * A_ser := by
            dsimp only [w_ser]; ring
      _ = -(PowerSeries.C (qφ.eval x₂) * B_ser + PowerSeries.C (pφ.eval x₂) * A_ser) := by
            rw [hmul, hqκ]; ring
      _ = -PowerSeries.C val * PowerSeries.X ^ 2 := by rw [hPi_ser]; ring
  have hqA0 : qφ.eval x₂ * A0 ≠ 0 := mul_ne_zero hq_x2 hA_reg
  have hqA_c0 : PowerSeries.coeff 0 (PowerSeries.C (qφ.eval x₂) * A_ser) = qφ.eval x₂ * A0 := by
    rw [PowerSeries.coeff_C_mul, hA0_c]
  have hc0 : PowerSeries.coeff 0 (PowerSeries.C (qφ.eval x₂) * A_ser * w_ser) = 0 := by
    rw [hmul_w, neg_mul, map_neg, mul_comm, PowerSeries.coeff_X_pow_mul']; simp
  rw [PowerSeries.coeff_mul, show Finset.antidiagonal 0 = {(0, 0)} by decide, Finset.sum_singleton, hqA_c0] at hc0
  have hw0 : PowerSeries.coeff 0 w_ser = 0 := (mul_eq_zero.mp hc0).resolve_left hqA0
  have hc1 : PowerSeries.coeff 1 (PowerSeries.C (qφ.eval x₂) * A_ser * w_ser) = 0 := by
    rw [hmul_w, neg_mul, map_neg, mul_comm, PowerSeries.coeff_X_pow_mul']; simp
  rw [PowerSeries.coeff_mul, show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
    Finset.sum_pair (by decide), hqA_c0, hw0, mul_zero, add_zero] at hc1
  have hw1 : PowerSeries.coeff 1 w_ser = 0 := (mul_eq_zero.mp hc1).resolve_left hqA0
  have hc2 : PowerSeries.coeff 2 (PowerSeries.C (qφ.eval x₂) * A_ser * w_ser) = -val := by
    rw [hmul_w, neg_mul, map_neg, mul_comm, PowerSeries.coeff_X_pow_mul']; simp
  rw [PowerSeries.coeff_mul, show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide] at hc2
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq,
    Nat.reduceEqDiff, and_self, or_self, not_false_eq_true, Finset.sum_singleton] at hc2
  rw [hqA_c0, hw0, hw1, mul_zero, mul_zero, add_zero, add_zero] at hc2
  have hz0 : PowerSeries.coeff 0 z_ser = κ := by
    have : PowerSeries.coeff 0 z_ser - κ = 0 := by
      simpa [w_ser, map_sub, PowerSeries.coeff_zero_C] using hw0
    linear_combination this
  have hz1 : PowerSeries.coeff 1 z_ser = 0 := by
    simpa [w_ser, map_sub, PowerSeries.coeff_C] using hw1
  have hz2 : PowerSeries.coeff 2 z_ser = -val / (qφ.eval x₂ * A0) := by
    have hw2 : PowerSeries.coeff 2 w_ser = PowerSeries.coeff 2 z_ser := by
      simp [w_ser]
    rw [hw2] at hc2
    rw [eq_div_iff hqA0]; linear_combination hc2
  exact ⟨hz0, hz1, hz2⟩

/-- Generalization of `coeff_eval₂_wPart` to arbitrary `U` with `U v = κ` on weight-3 vertices,
by shifting `F` by `(if weight v = 3 then κ else 0)` and applying `coeff_eval₂_wPart` directly! -/
theorem coeff_eval₂_wPart_shiftW3 {x₁ x₂ u κ : K} {F : MvPolynomial (Vertex 4) K}
    {f : Vertex 4 → PowerSeries K} {u_vel z : Vertex 4 → K}
    (hf01 : ∀ v : Vertex 4, Cube.weight v ≤ 1 → f v = PowerSeries.C (topProfile x₁ x₂ u (fun _ ↦ κ) 0 v))
    (hf2 : ∀ v : Vertex 4, Cube.weight v = 2 →
      f v = PowerSeries.C (topProfile x₁ x₂ u (fun _ ↦ κ) 0 v) + PowerSeries.C (u_vel v) * PowerSeries.X)
    (hf3_0 : ∀ v : Vertex 4, Cube.weight v = 3 → PowerSeries.coeff 0 (f v) = κ)
    (hf3_1 : ∀ v : Vertex 4, Cube.weight v = 3 → PowerSeries.coeff 1 (f v) = 0)
    (hf3_2 : ∀ v : Vertex 4, Cube.weight v = 3 → PowerSeries.coeff 2 (f v) = z v)
    (hftop : f top4V = 0)
    {k : ℕ} (hlt : ∀ r < k, wPart r (restrictW23 (shiftPolyBT (topProfile x₁ x₂ u (fun _ ↦ κ) 0) F)) = 0) :
    (∀ r < k, PowerSeries.coeff r (eval₂ PowerSeries.C f F) = 0) ∧
      PowerSeries.coeff k (eval₂ PowerSeries.C f F) =
        eval (fun v ↦ if Cube.weight v = 2 then u_vel v else if Cube.weight v = 3 then z v else 0)
          (wPart k (restrictW23 (shiftPolyBT (topProfile x₁ x₂ u (fun _ ↦ κ) 0) F))) := by
  let U₀ : Vertex 4 → K := topProfile x₁ x₂ u (fun _ ↦ 0) 0
  let sκ : Vertex 4 → K := fun v ↦ if Cube.weight v = 3 then κ else 0
  let F' : MvPolynomial (Vertex 4) K := shiftPolyBT sκ F
  let f' : Vertex 4 → PowerSeries K := fun v ↦ if Cube.weight v = 3 then f v - PowerSeries.C κ else f v
  have hshift_comp : shiftPolyBT U₀ F' = shiftPolyBT (topProfile x₁ x₂ u (fun _ ↦ κ) 0) F := by
    dsimp only [F']
    suffices ∀ P : MvPolynomial (Vertex 4) K,
        shiftPolyBT U₀ (shiftPolyBT sκ P) = shiftPolyBT (topProfile x₁ x₂ u (fun _ ↦ κ) 0) P from this F
    intro P; unfold shiftPolyBT
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [eval₂_add, hp, hq]
    | mul_X p v ih =>
      simp only [eval₂_mul, eval₂_X, eval₂_add, eval₂_C, ih]; congr 1
      have hadd : U₀ v + sκ v = topProfile x₁ x₂ u (fun _ ↦ κ) 0 v := by
        dsimp only [U₀, sκ, topProfile]
        have hle := Cube.CountingCompletion.weight_le v
        have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
            Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
        rcases hcases with h | h | h | h | h <;> simp [h]
      rw [add_assoc, ← map_add, hadd]
  have hev_eq : eval₂ PowerSeries.C f' F' = eval₂ PowerSeries.C f F := by
    dsimp only [F']
    suffices ∀ P : MvPolynomial (Vertex 4) K,
        eval₂ PowerSeries.C f' (shiftPolyBT sκ P) = eval₂ PowerSeries.C f P from this F
    intro P; unfold shiftPolyBT
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [eval₂_add, hp, hq]
    | mul_X p v ih =>
      simp only [eval₂_mul, eval₂_X, eval₂_add, eval₂_C, ih]; congr 1
      dsimp only [f', sκ]
      by_cases h3 : Cube.weight v = 3
      · simp [h3]
      · simp [h3]
  have hU0_eq (v : Vertex 4) (hv : Cube.weight v ≤ 2) : U₀ v = topProfile x₁ x₂ u (fun _ ↦ κ) 0 v := by
    dsimp only [U₀, topProfile]
    have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 := by omega
    rcases hcases with h | h | h <;> simp [h]
  rw [← hev_eq, ← hshift_comp]
  exact coeff_eval₂_wPart (U := U₀)
    (fun v hv ↦ by simp [U₀, topProfile, hv])
    (by simp [U₀, topProfile, wt_top4V_kw])
    (fun v hv ↦ by dsimp only [f']; rw [ite_eq_right (by omega), hf01 v hv, hU0_eq v (by omega)])
    (fun v hv ↦ by dsimp only [f']; rw [ite_eq_right (by omega), hf2 v hv, hU0_eq v (by omega)])
    (fun v hv ↦ by dsimp only [f']; rw [ite_eq_left hv, map_sub, hf3_0 v hv, PowerSeries.coeff_zero_C, sub_self])
    (fun v hv ↦ by dsimp only [f']; rw [ite_eq_left hv, map_sub, hf3_1 v hv, PowerSeries.coeff_C]; simp)
    (fun v hv ↦ by dsimp only [f']; rw [ite_eq_left hv, map_sub, hf3_2 v hv, PowerSeries.coeff_C]; simp)
    (by dsimp only [f']; rw [ite_eq_right (by rw [wt_top4V_kw]; omega), hftop])
    (by rwa [hshift_comp])

/-- **P4 (Structure of Upper Frozen Pencil `Π_u` at `U = topProfile x₁ x₂ u (fun _ ↦ κ) 0`):**
1. `wPart 0 PB = 0`;
2. `wPart 1 PB` is pure `e`;
3. `wPart 2 PB` is pure `e` (by P1b: all 4 weight-3 partials vanish at `U`);
4. `eval (vec23 0 y) (wPart 4 PB) = topBForm d₁ d₂ y` (by P2 + translation invariance). -/
theorem wPart_PB_frozenPencil_structure [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW3 : ∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0)
    {pφ qφ : Polynomial K}
    (hrel : ∀ m : Fin 3 → K,
      qφ.eval (m 1) * eval m (allDegBeta Q) + pφ.eval (m 1) * eval m (allDegAlpha Q) = 0)
    (x₁ x₂ u κ : K) :
    let U := topProfile x₁ x₂ u (fun _ ↦ κ) 0
    let PB := restrictW23 (shiftPolyBT U (frozenPencil pφ qφ Q u))
    wPart 0 PB = 0 ∧
    (∀ d ∈ (wPart 1 PB).support, ∀ v ∈ d.support, Cube.weight v = 2) ∧
    (∀ d ∈ (wPart 2 PB).support, ∀ v ∈ d.support, Cube.weight v = 2) ∧
    (∀ y : Fin 4 → K, eval (vec23 0 y) (wPart 4 PB) =
      topBForm (eval ![x₁, x₂, u] (pencilC1Poly pφ qφ Q))
        (eval ![x₁, x₂, u] (pencilC2Poly pφ qφ Q)) y) := by
  intro U PB
  set Pu := frozenPencil pφ qφ Q u
  have hsh_ev (x : Vertex 4 → K) (P : MvPolynomial (Vertex 4) K) :
      eval x (shiftPolyBT U P) = eval (fun v ↦ x v + U v) P := eval_shift_kw U x P
  -- (1) `wPart 0 PB = 0`!
  have hw0 : wPart 0 PB = 0 := by
    ext s; rw [coeff_wPart, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    split_ifs with hs
    · by_contra hne
      have hsp := support_restrictW23_only_w23 _ (mem_support_iff.mpr hne)
      have hs0 : s = 0 := Finsupp.ext fun v ↦ by
        by_contra hv; have hpos : 0 < s v := Nat.pos_of_ne_zero hv
        rcases hsp v (Finsupp.mem_support_iff.mpr hv) with hv2 | hv3
        · have hle : s v ≤ w2Deg s := Finset.single_le_sum (f := fun w ↦ s w) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv2⟩)
          unfold wDeg23 at hs; omega
        · have hle : s v ≤ w3Deg s := Finset.single_le_sum (f := fun w ↦ s w) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv3⟩)
          unfold wDeg23 at hs; omega
      subst hs0; apply hne
      have hce : PB.coeff 0 = eval 0 PB := by rw [← constantCoeff_eq, MvPolynomial.eval_zero]
      rw [hce]; dsimp only [PB]; rw [eval_restrictW23, hsh_ev]
      have h00 : (fun v : Vertex 4 ↦ (if Cube.weight v = 2 ∨ Cube.weight v = 3 then (0 : Vertex 4 → K) v else 0) + U v) = U := by
        funext v; simp
      rw [h00]; exact eval_frozenPencil_wLow_eq_zero hMA hα hΔ hrel x₁ x₂ u κ
    · rfl
  -- (2) `wPart 1 PB` is pure `e`!
  have hw1_e : ∀ d ∈ (wPart 1 PB).support, ∀ v ∈ d.support, Cube.weight v = 2 := by
    intro d hd v hv
    have hne : (wPart 1 PB).coeff d ≠ 0 := mem_support_iff.mp hd
    rw [coeff_wPart] at hne
    split_ifs at hne with h1
    · rcases support_restrictW23_only_w23 _ (mem_support_iff.mpr hne) v hv with hv2 | hv3
      · exact hv2
      · exfalso
        have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
        have hle : d v ≤ w3Deg d := Finset.single_le_sum (f := fun w ↦ d w) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv3⟩)
        unfold wDeg23 at h1; omega
    · exact absurd rfl hne
  -- (3) `wPart 2 PB` is pure `e`!
  have hw2_e : ∀ d ∈ (wPart 2 PB).support, ∀ v ∈ d.support, Cube.weight v = 2 := by
    intro d hd v hv
    have hne : (wPart 2 PB).coeff d ≠ 0 := mem_support_iff.mp hd
    rw [coeff_wPart] at hne
    split_ifs at hne with h2
    · have hsp := support_restrictW23_only_w23 _ (mem_support_iff.mpr hne)
      rcases hsp v hv with hv2 | hv3
      · exact hv2
      · exfalso
        have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
        have hle : d v ≤ w3Deg d := Finset.single_le_sum (f := fun w ↦ d w) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv3⟩)
        have hw3_1 : w3Deg d = 1 := by unfold wDeg23 at h2; omega
        have hw2_0 : w2Deg d = 0 := by unfold wDeg23 at h2; omega
        have hd_eq : d = Finsupp.single v 1 := by
          ext w
          by_cases hwv : w = v
          · subst hwv; rw [Finsupp.single_eq_same]; omega
          · rw [Finsupp.single_eq_of_ne hwv]
            by_contra hdw
            rcases hsp w (Finsupp.mem_support_iff.mpr hdw) with hww2 | hww3
            · have hle2 : d w ≤ w2Deg d := Finset.single_le_sum (f := fun u ↦ d u) (fun _ _ ↦ Nat.zero_le _)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hww2⟩)
              have := Nat.pos_of_ne_zero hdw; omega
            · have hsub : ({v, w} : Finset (Vertex 4)) ⊆ Finset.univ.filter (fun u ↦ Cube.weight u = 3) := by
                intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
              have hsum : d v + d w ≤ w3Deg d := by
                calc d v + d w = ∑ u ∈ ({v, w} : Finset (Vertex 4)), d u := by rw [Finset.sum_pair (Ne.symm hwv)]
                  _ ≤ w3Deg d := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ ↦ Nat.zero_le _)
              have := Nat.pos_of_ne_zero hdw; omega
        apply hne
        rw [hd_eq]; dsimp only [PB]; rw [coeff_restrictW23]
        split_ifs
        · have hc : (shiftPolyBT U Pu).coeff (Finsupp.single v 1) = eval 0 (pderiv v (shiftPolyBT U Pu)) := by
            rw [MvPolynomial.eval_zero, constantCoeff_eq, coeff_pderiv]; simp
          rw [hc, pderiv_shift_kw, hsh_ev]
          have h0U : (fun w : Vertex 4 ↦ (0 : Vertex 4 → K) w + U w) = U := by funext w; simp
          rw [h0U, ← lagW3_lagW3Idx_kw v hv3]
          exact eval_pderiv_lagW3_frozenPencil_wLow_eq_zero hMA hα hW3 hrel (lagW3Idx v) x₁ x₂ u κ
        · rfl
    · exact absurd rfl hne
  -- (4) `eval (vec23 0 y) (wPart 4 PB) = topBForm d₁ d₂ y`!
  have hw4_top : ∀ y : Fin 4 → K, eval (vec23 0 y) (wPart 4 PB) =
      topBForm (eval ![x₁, x₂, u] (pencilC1Poly pφ qφ Q))
        (eval ![x₁, x₂, u] (pencilC2Poly pφ qφ Q)) y := by
    intro y
    let p : Polynomial K := eval₂ Polynomial.C (fun v ↦ if Cube.weight v = 3 then Polynomial.C (y (lagW3Idx v)) * Polynomial.X else 0) PB
    have hp_eval (t : K) : p.eval t =
        topBForm (eval ![x₁, x₂, u] (pencilC1Poly pφ qφ Q))
          (eval ![x₁, x₂, u] (pencilC2Poly pφ qφ Q)) y * t ^ 2 := by
      have hev : p.eval t = eval (vec23 0 (fun q ↦ t * y q)) PB := by
        dsimp only [p]; rw [eval_eval₂_poly_kw]
        congr 2; funext v; unfold vec23
        by_cases h2 : Cube.weight v = 2
        · simp [h2]
        · rw [ite_eq_right h2]
          by_cases h3 : Cube.weight v = 3
          · rw [ite_eq_left h3, ite_eq_left h3]
            simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; ring
          · simp [h3]
      rw [hev, eval_restrictW23, hsh_ev]
      have hprof : (fun v ↦ (if Cube.weight v = 2 ∨ Cube.weight v = 3 then vec23 0 (fun q ↦ t * y q) v else 0) + U v) =
          topProfile x₁ x₂ u (fun q ↦ κ + t * y q) 0 := by
        funext v; have hle := Cube.CountingCompletion.weight_le v
        have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
        rcases hcases with h | h | h | h | h <;> simp [U, vec23, topProfile, h]
        ring
      rw [hprof, eval_topProfile_frozenPencil_eq_topBForm hMA hα hΔ hW3 hrel,
        topBForm_translate, topBForm_smul]; ring
    have hp_eq : p = Polynomial.C (topBForm (eval ![x₁, x₂, u] (pencilC1Poly pφ qφ Q))
        (eval ![x₁, x₂, u] (pencilC2Poly pφ qφ Q)) y) * Polynomial.X ^ 2 :=
      Polynomial.funext fun t ↦ by rw [hp_eval, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    have hc2 := congrArg (fun f : Polynomial K ↦ f.coeff 2) hp_eq
    simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte] at hc2
    rw [← hc2]; dsimp only [p]
    conv_lhs => unfold wPart; rw [map_sum]
    conv_rhs => rw [PB.as_sum, eval₂_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [eval₂_monomial, Polynomial.coeff_C_mul, Finsupp.prod]
    by_cases h3only : ∀ v ∈ d.support, Cube.weight v = 3
    · have hw2_0 : w2Deg d = 0 := by
        unfold w2Deg; refine Finset.sum_eq_zero fun v hv ↦ ?_
        by_contra hne; have := h3only v (Finsupp.mem_support_iff.mpr hne); have := (Finset.mem_filter.mp hv).2; omega
      have hsum3 : (∑ v ∈ d.support, d v) = w3Deg d := by
        unfold w3Deg
        exact Finset.sum_subset (fun v hv ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ v, h3only v hv⟩)
          (fun v _ hnot ↦ Finsupp.notMem_support_iff.mp hnot)
      have hprod_X : (∏ v ∈ d.support, (if Cube.weight v = 3 then Polynomial.C (y (lagW3Idx v)) * Polynomial.X else 0) ^ d v) =
          Polynomial.C (d.prod fun v n ↦ vec23 0 y v ^ n) * Polynomial.X ^ (w3Deg d) := by
        rw [← hsum3, Finsupp.prod, map_prod, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v hv ↦ ?_
        rw [ite_eq_left (h3only v hv), mul_pow, ← map_pow]; congr 2
        simp [vec23, h3only v hv]
      rw [hprod_X, Polynomial.coeff_C_mul_X_pow]
      by_cases hw3 : w3Deg d = 2
      · have hw4 : wDeg23 d = 4 := by unfold wDeg23; omega
        rw [ite_eq_left hw4, ite_eq_left hw3.symm, eval_monomial]
      · have hnw4 : wDeg23 d ≠ 4 := by unfold wDeg23; omega
        rw [ite_eq_right hnw4, ite_eq_right (Ne.symm hw3), map_zero, mul_zero]
    · push Not at h3only; obtain ⟨v0, hv0m, hv0w⟩ := h3only
      have hz_lhs : (∏ v ∈ d.support, (if Cube.weight v = 3 then Polynomial.C (y (lagW3Idx v)) * Polynomial.X else 0) ^ d v) = 0 :=
        Finset.prod_eq_zero hv0m (by rw [ite_eq_right hv0w, zero_pow (Finsupp.mem_support_iff.mp hv0m)])
      have hv0_2 : Cube.weight v0 = 2 := (support_restrictW23_only_w23 _ hd v0 hv0m).resolve_right hv0w
      have hz_rhs : eval (vec23 0 y) (monomial d (PB.coeff d)) = 0 := by
        rw [eval_monomial, Finsupp.prod]
        rw [Finset.prod_eq_zero hv0m (by simp [vec23, hv0_2, zero_pow (Finsupp.mem_support_iff.mp hv0m)]), mul_zero]
      rw [hz_lhs, Polynomial.coeff_zero, mul_zero]; split_ifs
      · exact hz_rhs
      · simp
  exact ⟨hw0, hw1_e, hw2_e, hw4_top⟩

private theorem eval_topProfile_A_eq_allDegA_nz {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (x₀ x₁ x₂ x₃ : K) :
    eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V Q) =
      eval ![x₀, x₁, x₂, x₃] (allDegA Q) := by
  have h1 := (eval_diag_topA_topB_eq_allDeg hMA x₀ x₁ x₂ x₃).1
  rwa [eval_topA] at h1

/-- From `clearedA1 Q = 0` and `qφ(x₂) β + pφ(x₂) α = 0`, at any `(x₁, x₂, u)` with `α(x₁, x₂, u) ≠ 0`
and `qφ(x₂) ≠ 0`, `A(topProfile x₁ x₂ u (fun _ ↦ pφ(x₂)/qφ(x₂)) 0) = 0`. -/
theorem eval_A_U_eq_zero_of_clearedA1_rat_phi {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hA1 : clearedA1 Q = 0)
    {pφ qφ : Polynomial K}
    (hrel : ∀ m : Fin 3 → K,
      qφ.eval (m 1) * eval m (allDegBeta Q) + pφ.eval (m 1) * eval m (allDegAlpha Q) = 0)
    {x₁ x₂ u : K} (hα_12u : eval ![x₁, x₂, u] (allDegAlpha Q) ≠ 0) (hq_x2 : qφ.eval x₂ ≠ 0) :
    eval (topProfile x₁ x₂ u (fun _ ↦ pφ.eval x₂ / qφ.eval x₂) 0) (pderiv top4V Q) = 0 := by
  rw [eval_topProfile_A_eq_allDegA_nz hMA]
  have h0 := congrArg (eval ![0, x₁, x₂, u]) hA1
  have hmid : midTriple (![0, x₁, x₂, u] : Fin 4 → K) = ![x₁, x₂, u] := by funext i; fin_cases i <;> rfl
  have hα_m : eval (midTriple (![0, x₁, x₂, u] : Fin 4 → K)) (allDegAlpha Q) ≠ 0 := by rwa [hmid]
  rw [eval_clearedA1 Q _ hα_m, map_zero] at h0
  have hA_sh := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hα_m)
  have hx4 : x4Val Q ![0, x₁, x₂, u] = pφ.eval x₂ / qφ.eval x₂ := by
    have hr := hrel ![x₁, x₂, u]
    have h1 : (![x₁, x₂, u] : Fin 3 → K) 1 = x₂ := rfl
    rw [h1] at hr
    unfold x4Val; rw [hmid]; rw [div_eq_div_iff hα_12u hq_x2]; linear_combination -hr
  have hsh : shift4Val Q ![0, x₁, x₂, u] = ![x₁, x₂, u, pφ.eval x₂ / qφ.eval x₂] := by
    funext i; fin_cases i
    · rfl
    · rfl
    · rfl
    · simp [shift4Val, hx4]
  rwa [hsh] at hA_sh

/-! ### Section 3. Master Inductive Step & Theorem B Main Closure -/

set_option maxHeartbeats 3200000 in
/-- **Master Inductive Step (`wPart_step_zero_or_prop_frozenPencil`):**
Given `PB := restrictW23 (shiftPolyBT U Π_u)` with minimum nonzero weighted part `k_B ∈ {1, 2, 3, 4}`,
for ANY multiaffine `R` with `R.degreeOf top4V = 0` satisfying `hcrossR` and `∀ r < k, wPart r PR = 0`:
- if `k = k_B`: `∃ c₀ : K, wPart k_B PR = C c₀ * wPart k_B PB`;
- if `k ≠ k_B`: `wPart k PR = 0`! -/
private theorem wPart_step_zero_or_prop_frozenPencil [CharZero K] {Q R : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW3 : ∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0)
    {pφ qφ : Polynomial K}
    (hrel : ∀ m : Fin 3 → K,
      qφ.eval (m 1) * eval m (allDegBeta Q) + pφ.eval (m 1) * eval m (allDegAlpha Q) = 0)
    (hR_ma : IsMultiAffine R)
    {x₀ x₁ x₂ u : K}
    (hA_reg : eval (topProfile x₀ x₁ x₂ (fun _ ↦ u) 0) (pderiv top4V Q) ≠ 0)
    (hq_x2 : qφ.eval x₂ ≠ 0)
    (hc : eval ![x₀, x₁, x₂] (pencilC1Poly pφ qφ Q) ≠ 0 ∨ eval ![x₀, x₁, x₂] (pencilC2Poly pφ qφ Q) ≠ 0)
    (hd : eval ![x₁, x₂, u] (pencilC1Poly pφ qφ Q) ≠ 0 ∨ eval ![x₁, x₂, u] (pencilC2Poly pφ qφ Q) ≠ 0)
    {k_B : ℕ} (hkB_mem : k_B = 1 ∨ k_B = 2 ∨ k_B = 3 ∨ k_B = 4)
    (hPB_lt : ∀ r < k_B, wPart r (restrictW23 (shiftPolyBT
      (topProfile x₁ x₂ u (fun _ ↦ pφ.eval x₂ / qφ.eval x₂) 0) (frozenPencil pφ qφ Q u))) = 0)
    (hPB_ne : wPart k_B (restrictW23 (shiftPolyBT
      (topProfile x₁ x₂ u (fun _ ↦ pφ.eval x₂ / qφ.eval x₂) 0) (frozenPencil pφ qφ Q u))) ≠ 0)
    (hcrossR : ∀ (η : Vertex 5 → K) (i j : Fin 5),
      eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
            (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) i) (frozenPencil pφ qφ Q u) *
          eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
            (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) j) R =
        eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
            (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) j) (frozenPencil pφ qφ Q u) *
          eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
            (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) i) R)
    {k : ℕ}
    (hlt : ∀ r < k, wPart r (restrictW23 (shiftPolyBT
      (topProfile x₁ x₂ u (fun _ ↦ pφ.eval x₂ / qφ.eval x₂) 0) R)) = 0) :
    let U := topProfile x₁ x₂ u (fun _ ↦ pφ.eval x₂ / qφ.eval x₂) 0
    if k = k_B then
      ∃ c₀ : K, wPart k_B (restrictW23 (shiftPolyBT U R)) =
        MvPolynomial.C c₀ * wPart k_B (restrictW23 (shiftPolyBT U (frozenPencil pφ qφ Q u)))
    else
      wPart k (restrictW23 (shiftPolyBT U R)) = 0 := by
  intro U
  set κ := pφ.eval x₂ / qφ.eval x₂
  set c₁ := eval ![x₀, x₁, x₂] (pencilC1Poly pφ qφ Q)
  set c₂ := eval ![x₀, x₁, x₂] (pencilC2Poly pφ qφ Q)
  set d₁ := eval ![x₁, x₂, u] (pencilC1Poly pφ qφ Q)
  set d₂ := eval ![x₁, x₂, u] (pencilC2Poly pφ qφ Q)
  set s := qφ.eval x₂ * eval (topProfile x₀ x₁ x₂ (fun _ ↦ u) 0) (pderiv top4V Q)
  have hs : s ≠ 0 := mul_ne_zero hq_x2 hA_reg
  set PB := restrictW23 (shiftPolyBT U (frozenPencil pφ qφ Q u))
  set PR := restrictW23 (shiftPolyBT U R)
  set W_B := wPart k_B PB
  set W_R := wPart k PR
  have hPi_ma : IsMultiAffine (frozenPencil pφ qφ Q u) := isMultiAffine_frozenPencil hMA pφ qφ u
  have hWB_ma : IsMultiAffine W_B := fun v ↦
    (degreeOf_wPart_le k_B PB v).trans ((degreeOf_restrictW23_le _ v).trans ((degreeOf_shiftPolyBT_le U _ v).trans (hPi_ma v)))
  have hWR_ma : IsMultiAffine W_R := fun v ↦
    (degreeOf_wPart_le k PR v).trans ((degreeOf_restrictW23_le _ v).trans ((degreeOf_shiftPolyBT_le U _ v).trans (hR_ma v)))
  have hWB_supp : ∀ d ∈ W_B.support, (∀ v ∈ d.support, Cube.weight v = 2 ∨ Cube.weight v = 3) ∧ wDeg23 d = k_B := by
    intro d hd
    have hne := mem_support_iff.mp hd; rw [coeff_wPart] at hne
    split_ifs at hne with hdeg
    · exact ⟨support_restrictW23_only_w23 _ (mem_support_iff.mpr hne), hdeg⟩
    · exact absurd rfl hne
  have hWR_supp : ∀ d ∈ W_R.support, (∀ v ∈ d.support, Cube.weight v = 2 ∨ Cube.weight v = 3) ∧ wDeg23 d = k := by
    intro d hd
    have hne := mem_support_iff.mp hd; rw [coeff_wPart] at hne
    split_ifs at hne with hdeg
    · exact ⟨support_restrictW23_only_w23 _ (mem_support_iff.mpr hne), hdeg⟩
    · exact absurd rfl hne
  -- Extract the exact `(k_B + k)`-th cross identity for EVERY pure weight-3 `η`!
  have hW_cross (η : Vertex 5 → K) (hη : ∀ w : Vertex 5, Cube.weight w ≠ 3 → η w = 0)
      (i j : Fin 5) :
      let ζ : Fin 5 → K := fun m ↦ -topBForm c₁ c₂ (fun q ↦ η (miss2Vert m (m.succAbove q))) / s
      eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_B *
        eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_R =
      eval (vec23 (faceW2 η j) (fun q ↦ ζ (j.succAbove q))) W_B *
        eval (vec23 (faceW2 η i) (fun q ↦ ζ (i.succAbove q))) W_R := by
    intro ζ
    let f (l : Fin 5) := poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
      (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) l
    have hU0_eq (v : Vertex 4) (hv : Cube.weight v ≤ 2) :
        topProfile x₁ x₂ u (fun _ ↦ 0) 0 v = U v := by
      dsimp only [U, topProfile]
      have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 := by omega
      rcases hcases with h | h | h <;> simp [h]
    have hf01 (l : Fin 5) (v : Vertex 4) (hv : Cube.weight v ≤ 1) : f l v = PowerSeries.C (U v) := by
      dsimp only [f]; rw [poleUpSer_layB_le2_nz Q x₀ x₁ x₂ u η l v (by omega), hU0_eq v (by omega)]
      have hup0 : upVel η l v = 0 := by
        unfold upVel
        have hlt4 : Cube.weight (Fin.insertNth l true v : Vertex 5) < 4 := by rw [wt_ins_true_kw]; omega
        rw [ite_eq_left hlt4]; exact hη _ (by rw [wt_ins_true_kw]; omega)
      rw [hup0, map_zero, zero_mul, add_zero]
    have hf2 (l : Fin 5) (v : Vertex 4) (hv : Cube.weight v = 2) :
        f l v = PowerSeries.C (U v) + PowerSeries.C (upVel η l v) * PowerSeries.X := by
      dsimp only [f]; rw [poleUpSer_layB_le2_nz Q x₀ x₁ x₂ u η l v (by omega), hU0_eq v (by omega)]
    have hf3 (l : Fin 5) (v : Vertex 4) (hv : Cube.weight v = 3) :
        PowerSeries.coeff 0 (f l v) = κ ∧ PowerSeries.coeff 1 (f l v) = 0 ∧
        PowerSeries.coeff 2 (f l v) = ζ (l.succAbove (lagW3Idx v)) := by
      dsimp only [f]; rw [poleUpSer_w3_nz Q _ η l v hv]
      exact coeff_poleLowerSer_frozenPencil_w3Perturb hMA hα hΔ hW3 hrel x₀ x₁ x₂ u hA_reg hq_x2 hη (l.succAbove (lagW3Idx v))
    have hftop (l : Fin 5) : f l top4V = 0 := poleUpSer_top4V_nz Q _ η l
    have hB_ex (l : Fin 5) := coeff_eval₂_wPart_shiftW3 (F := frozenPencil pφ qφ Q u)
      (hf01 l) (hf2 l) (fun v hv ↦ (hf3 l v hv).1) (fun v hv ↦ (hf3 l v hv).2.1)
      (fun v hv ↦ (hf3 l v hv).2.2) (hftop l) hPB_lt
    have hR_ex (l : Fin 5) := coeff_eval₂_wPart_shiftW3 (F := R)
      (hf01 l) (hf2 l) (fun v hv ↦ (hf3 l v hv).1) (fun v hv ↦ (hf3 l v hv).2.1)
      (fun v hv ↦ (hf3 l v hv).2.2) (hftop l) hlt
    have hextract (l₁ l₂ : Fin 5) :
        PowerSeries.coeff (k_B + k) (eval₂ PowerSeries.C (f l₁) (frozenPencil pφ qφ Q u) *
          eval₂ PowerSeries.C (f l₂) R) =
          eval (vec23 (faceW2 η l₁) (fun q ↦ ζ (l₁.succAbove q))) W_B *
            eval (vec23 (faceW2 η l₂) (fun q ↦ ζ (l₂.succAbove q))) W_R := by
      rw [PowerSeries.coeff_mul, Finset.sum_eq_single (k_B, k)]
      · rw [(hB_ex l₁).2, (hR_ex l₂).2, upVec23_eq_vec23_nz, upVec23_eq_vec23_nz]
      · rintro ⟨p, q⟩ hpq hne
        have hsum : p + q = k_B + k := Finset.mem_antidiagonal.mp hpq
        rcases lt_or_ge p k_B with hp | hp
        · rw [(hB_ex l₁).1 p hp, zero_mul]
        · have hq : q < k := by by_contra hge; apply hne; simp only [Prod.mk.injEq]; omega
          rw [(hR_ex l₂).1 q hq, mul_zero]
      · intro h; exfalso; exact h (Finset.mem_antidiagonal.mpr rfl)
    have hc' := congrArg (PowerSeries.coeff (k_B + k)) (hcrossR η i j)
    rwa [hextract i j, hextract j i] at hc'
  -- Step 1: Prove `W_R / W_B` is independent of `y` in ALL four cases `k_B ∈ {1, 2, 3, 4}`!
  have hPB_str := wPart_PB_frozenPencil_structure hMA hα hΔ hW3 hrel x₁ x₂ u κ
  have hratio : ∀ (e : Fin 6 → K) (y y' : Fin 4 → K),
      eval (vec23 e y) W_B * eval (vec23 e y') W_R = eval (vec23 e y') W_B * eval (vec23 e y) W_R := by
    rcases hkB_mem with rfl | rfl | rfl | rfl
    · exact ratio_indep_y_of_pure_e hc hs hWB_ma hWR_ma hPB_str.2.1 hPB_ne hW_cross
    · exact ratio_indep_y_of_pure_e hc hs hWB_ma hWR_ma hPB_str.2.2.1 hPB_ne hW_cross
    · by_cases hy : ∃ q : Fin 4, pderiv (lagW3 q) W_B ≠ 0
      · exact ratio_indep_y_of_k3_with_y_general hc hs hWB_ma hWR_ma hWB_supp hy hW_cross
      · push Not at hy
        have hWB_e : ∀ d ∈ W_B.support, ∀ v ∈ d.support, Cube.weight v = 2 := by
          intro d hd v hv
          rcases (hWB_supp d hd).1 v hv with h2 | h3
          · exact h2
          · exfalso
            have hvq : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx_kw v h3).symm
            have hdv1 : d v = 1 := by
              have hle := (monomial_le_degreeOf v hd).trans (hWB_ma v)
              have hpos := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv); omega
            have h0 := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff (d - Finsupp.single v 1)) (hy (lagW3Idx v))
            rw [← hvq, coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0
            have hadd : d - Finsupp.single v 1 + Finsupp.single v 1 = d := by
              ext w; by_cases hwv : w = v
              · subst hwv; simp [hdv1]
              · simp [Finsupp.single_eq_of_ne hwv]
            have hdv0 : (d - Finsupp.single v 1 : Vertex 4 →₀ ℕ) v = 0 := by simp [hdv1]
            rw [hadd, hdv0] at h0; simp at h0
            exact (mem_support_iff.mp hd) h0
        exact ratio_indep_y_of_pure_e hc hs hWB_ma hWR_ma hWB_e hPB_ne hW_cross
    · exact ratio_indep_y_of_k4 hc hd hs hWB_ma hWR_ma hWB_supp hPB_str.2.2.2 hW_cross
  -- Step 2: Finish via `wPart_eq_C_mul_of_ratio_indep_y`!
  have hres := wPart_eq_C_mul_of_ratio_indep_y hc hs hPB_ne hWB_supp hWR_supp hW_cross hratio
  split_ifs with hk
  · obtain ⟨c₀, hc₀⟩ := hres.2 hk; exact ⟨c₀, by subst hk; exact hc₀⟩
  · exact hres.1 hk

set_option maxHeartbeats 3200000 in
/-- **Theorem B (Core Form, `[CharZero K]` — no `IsAlgClosed K` needed!):**
For any `AllDegCandidate Q` with `allDegAlpha Q ≠ 0`, `allDegDisc Q = 0`, `clearedA1 Q = 0`,
`∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0`, and univariate `pφ qφ : Polynomial K` with `qφ ≠ 0`
and `qφ(x₂) β + pφ(x₂) α = 0`, the top-profile frozen pencil vanishes identically! -/
theorem topPencil_eq_zero_core [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hA1 : clearedA1 Q = 0)
    (hW3 : ∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0)
    {pφ qφ : Polynomial K} (hq_ne : qφ ≠ 0)
    (hrel : ∀ m : Fin 3 → K,
      qφ.eval (m 1) * eval m (allDegBeta Q) + pφ.eval (m 1) * eval m (allDegAlpha Q) = 0) :
    ∀ x₀ x₁ x₂ : K, ∀ y : Fin 4 → K,
      qφ.eval x₂ * eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) +
        pφ.eval x₂ * eval (topProfile x₀ x₁ x₂ y 0) (pderiv top4V Q) = 0 := by
  by_contra hnot; push Not at hnot
  obtain ⟨x₀', x₁', x₂', y', hy'⟩ := hnot
  have hMA := hC.multiAffine
  have hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0 := fun i l ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hC.consistent i l
  have hF_ne : pencilC1Poly pφ qφ Q ≠ 0 ∨ pencilC2Poly pφ qφ Q ≠ 0 := by
    have hPi_ne : eval (topProfile x₀' x₁' x₂' y' 0) (frozenPencil pφ qφ Q x₂') ≠ 0 := by
      unfold frozenPencil; simp only [map_add, map_mul, eval_C]; exact hy'
    rw [eval_topProfile_frozenPencil_eq_topBForm hMA hα hΔ hW3 hrel] at hPi_ne
    by_contra hboth; push Not at hboth
    simp only [hboth.1, hboth.2, map_zero] at hPi_ne; simp [topBForm] at hPi_ne
  let F : MvPolynomial (Fin 3) K := if pencilC1Poly pφ qφ Q ≠ 0 then pencilC1Poly pφ qφ Q else pencilC2Poly pφ qφ Q
  have hF_nz : F ≠ 0 := by
    dsimp only [F]; split_ifs with h1
    · exact h1
    · exact hF_ne.resolve_left h1
  have hF_imp (a b c : K) (h : eval ![a, b, c] F ≠ 0) :
      eval ![a, b, c] (pencilC1Poly pφ qφ Q) ≠ 0 ∨ eval ![a, b, c] (pencilC2Poly pφ qφ Q) ≠ 0 := by
    dsimp only [F] at h; split_ifs at h with h1
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨uF, huF⟩ := CubeType.exists_eval_ne_zero_iff.mpr hF_nz
  let g_nz : MvPolynomial (Fin 3) K :=
    eval₂ MvPolynomial.C (![MvPolynomial.C (uF 0), X 0, X 1] : Fin 3 → MvPolynomial (Fin 3) K) F
  have hg_eval (x₁ x₂ u : K) : eval ![x₁, x₂, u] g_nz = eval ![uF 0, x₁, x₂] F := by
    dsimp only [g_nz]; rw [eval_eval₂_C_kw]
    congr 2; funext i; fin_cases i <;> simp
  have hg_nz : g_nz ≠ 0 := by
    intro h0; have hev := congrArg (eval ![uF 1, uF 2, 0]) h0
    rw [hg_eval, map_zero] at hev
    have hu_eq : (![uF 0, uF 1, uF 2] : Fin 3 → K) = uF := by funext i; fin_cases i <;> rfl
    rw [hu_eq] at hev; exact huF hev
  let q1 : MvPolynomial (Fin 3) K := _p_GlobalO1Branch2W2_World2S2ZW3ZeroKleinNZ_liftVarNZ (1 : Fin 3) qφ
  have hq1_nz : q1 ≠ 0 := liftVarNZ_ne_zero (1 : Fin 3) hq_ne
  -- For EVERY `(x₁, x₂, u)` where `(F * g_nz * q1 * allDegAlpha Q)(x₁, x₂, u) ≠ 0`, prove `∀ x₃, eval ![x₁, x₂, u, x₃] (allDegA Q) = 0`!
  have hA_zero_open (x₁ x₂ u : K) (hopen : eval ![x₁, x₂, u] (F * g_nz * q1 * allDegAlpha Q) ≠ 0) :
      ∀ x₃ : K, eval ![x₁, x₂, u, x₃] (allDegA Q) = 0 := by
    simp only [map_mul] at hopen
    have hF_12u : eval ![x₁, x₂, u] F ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hopen))
    have hg_12 : eval ![uF 0, x₁, x₂] F ≠ 0 := by
      rw [← hg_eval x₁ x₂ u]; exact right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hopen))
    have hq_x2 : qφ.eval x₂ ≠ 0 := by
      have h := right_ne_zero_of_mul (left_ne_zero_of_mul hopen)
      dsimp only [q1] at h; rwa [eval_liftVarNZ] at h
    have hα_12u : eval ![x₁, x₂, u] (allDegAlpha Q) ≠ 0 := right_ne_zero_of_mul hopen
    let pF0 : Polynomial K := eval₂ Polynomial.C (![Polynomial.X, Polynomial.C x₁, Polynomial.C x₂]) F
    have hpF0_eval (t : K) : pF0.eval t = eval ![t, x₁, x₂] F := by
      dsimp only [pF0]; rw [eval_eval₂_poly_kw]
      congr 2; funext i; fin_cases i <;> simp
    have hpF0_ne : pF0 ≠ 0 := fun h0 ↦ hg_12 (by rw [← hpF0_eval, h0, Polynomial.eval_zero])
    set x₀_bad : K := -eval ![x₁, x₂, u] (allDegGamma Q) / eval ![x₁, x₂, u] (allDegAlpha Q)
    obtain ⟨x₀, hx₀⟩ := Infinite.exists_notMem_finset (pF0.roots.toFinset ∪ {x₀_bad})
    simp only [Finset.mem_union, Multiset.mem_toFinset, Polynomial.mem_roots hpF0_ne,
      Finset.mem_singleton, not_or] at hx₀
    have hF_012 : eval ![x₀, x₁, x₂] F ≠ 0 := by
      rw [← hpF0_eval]; intro h0; exact hx₀.1 (by rw [Polynomial.IsRoot.def]; exact h0)
    have hA_reg : eval (topProfile x₀ x₁ x₂ (fun _ ↦ u) 0) (pderiv top4V Q) ≠ 0 := by
      rw [eval_topProfile_A_eq_allDegA_nz hMA]
      have hsucc : ((![x₀, x₁, x₂, u] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, u] := by funext i; fin_cases i <;> rfl
      unfold allDegA; simp only [map_add, map_mul, eval_rename, eval_X, hsucc, Matrix.cons_val_zero]
      intro h0; apply hx₀.2; dsimp only [x₀_bad]; rw [eq_div_iff hα_12u]; linear_combination h0
    have hreg_l : ∀ l : Fin 5, eval (lower4 (layB x₀ x₁ x₂ u) l) (pderiv top4V Q) ≠ 0 := fun l ↦ by
      rw [layB_lower4_nz]; exact hA_reg
    have hcrossBA : ∀ (η : Vertex 5 → K) (i j : Fin 5),
        eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
              (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) i) (killVarBT top4V Q) *
            eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
              (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) j) (pderiv top4V Q) =
          eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
              (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) j) (killVarBT top4V Q) *
            eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
              (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) i) (pderiv top4V Q) :=
      fun η i j ↦ off_series_cross hMA hcross (layB x₀ x₁ x₂ u)
        (fun l hl ↦ absurd hl (hreg_l l)) η (fun l hl ↦ absurd hl (hreg_l l)) i j
    have hcrossA : ∀ (η : Vertex 5 → K) (i j : Fin 5),
        eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
              (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) i) (frozenPencil pφ qφ Q u) *
            eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
              (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) j) (pderiv top4V Q) =
          eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
              (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) j) (frozenPencil pφ qφ Q u) *
            eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
              (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) i) (pderiv top4V Q) := fun η i j ↦ by
      unfold frozenPencil
      simp only [eval₂_add, eval₂_mul, eval₂_C]
      linear_combination PowerSeries.C (qφ.eval u) * hcrossBA η i j
    set κ := pφ.eval x₂ / qφ.eval x₂
    set U := topProfile x₁ x₂ u (fun _ ↦ κ) 0
    set PB := restrictW23 (shiftPolyBT U (frozenPencil pφ qφ Q u))
    have hPB_str := wPart_PB_frozenPencil_structure hMA hα hΔ hW3 hrel x₁ x₂ u κ
    have hPB_w4_ne : wPart 4 PB ≠ 0 := by
      intro h0
      rcases hF_imp x₁ x₂ u hF_12u with hd1 | hd2
      · have hev := congrArg (eval (vec23 0 ![1, 1, 0, 0])) h0
        rw [map_zero, hPB_str.2.2.2] at hev; simp [topBForm] at hev; exact hd1 hev
      · have hev := congrArg (eval (vec23 0 ![1, 0, 1, 0])) h0
        rw [map_zero, hPB_str.2.2.2] at hev; simp [topBForm] at hev; exact hd2 hev
    -- Pick the minimum `k_B ∈ {1, 2, 3, 4}` with `wPart k_B PB ≠ 0`!
    have hex_kB : ∃ k_B : ℕ, (k_B = 1 ∨ k_B = 2 ∨ k_B = 3 ∨ k_B = 4) ∧
        (∀ r < k_B, wPart r PB = 0) ∧ wPart k_B PB ≠ 0 := by
      by_cases h1 : wPart 1 PB ≠ 0
      · exact ⟨1, Or.inl rfl, fun r hr ↦ by rcases (show r = 0 by omega) with rfl; exact hPB_str.1, h1⟩
      · push Not at h1
        by_cases h2 : wPart 2 PB ≠ 0
        · exact ⟨2, Or.inr (Or.inl rfl), fun r hr ↦ by
            rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
            · exact hPB_str.1
            · exact h1, h2⟩
        · push Not at h2
          by_cases h3 : wPart 3 PB ≠ 0
          · exact ⟨3, Or.inr (Or.inr (Or.inl rfl)), fun r hr ↦ by
              rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl
              · exact hPB_str.1
              · exact h1
              · exact h2, h3⟩
          · push Not at h3
            exact ⟨4, Or.inr (Or.inr (Or.inr rfl)), fun r hr ↦ by
              rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with rfl | rfl | rfl | rfl
              · exact hPB_str.1
              · exact h1
              · exact h2
              · exact h3, hPB_w4_ne⟩
    obtain ⟨k_B, hkB_mem, hPB_lt, hPB_ne⟩ := hex_kB
    have hA_ma : IsMultiAffine (pderiv top4V Q) := fun v ↦ (pderiv_degreeOf_le_bt top4V v Q).trans (hMA v)
    have hA_w0 : wPart 0 (restrictW23 (shiftPolyBT U (pderiv top4V Q))) = 0 := by
      ext s; rw [coeff_wPart, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      split_ifs with hs
      · by_contra hne
        have hsp := support_restrictW23_only_w23 _ (mem_support_iff.mpr hne)
        have hs0 : s = 0 := Finsupp.ext fun v ↦ by
          by_contra hv; have hpos : 0 < s v := Nat.pos_of_ne_zero hv
          rcases hsp v (Finsupp.mem_support_iff.mpr hv) with hv2 | hv3
          · have hle : s v ≤ w2Deg s := Finset.single_le_sum (f := fun w ↦ s w) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv2⟩)
            unfold wDeg23 at hs; omega
          · have hle : s v ≤ w3Deg s := Finset.single_le_sum (f := fun w ↦ s w) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv3⟩)
            unfold wDeg23 at hs; omega
        subst hs0; apply hne
        have hce : (restrictW23 (shiftPolyBT U (pderiv top4V Q))).coeff 0 =
            eval 0 (restrictW23 (shiftPolyBT U (pderiv top4V Q))) := by rw [← constantCoeff_eq, MvPolynomial.eval_zero]
        rw [hce, eval_restrictW23, eval_shift_kw]
        have h00 : (fun v : Vertex 4 ↦ (if Cube.weight v = 2 ∨ Cube.weight v = 3 then (0 : Vertex 4 → K) v else 0) + U v) = U := by
          funext v; simp
        rw [h00]; exact eval_A_U_eq_zero_of_clearedA1_rat_phi hMA hA1 hrel hα_12u hq_x2
      · rfl
    have hA_lt : ∀ r < k_B, wPart r (restrictW23 (shiftPolyBT U (pderiv top4V Q))) = 0 := by
      intro r hr
      induction r using Nat.strong_induction_on with
      | ind r ih =>
        by_cases hr0 : r = 0
        · subst hr0; exact hA_w0
        · have hstep := wPart_step_zero_or_prop_frozenPencil hMA hα hΔ hW3 hrel hA_ma hA_reg hq_x2
            (hF_imp x₀ x₁ x₂ hF_012) (hF_imp x₁ x₂ u hF_12u) hkB_mem hPB_lt hPB_ne hcrossA (fun q hq ↦ ih q hq (by omega))
          simpa [show r ≠ k_B by omega] using hstep
    have hstep_kB := wPart_step_zero_or_prop_frozenPencil hMA hα hΔ hW3 hrel hA_ma hA_reg hq_x2
      (hF_imp x₀ x₁ x₂ hF_012) (hF_imp x₁ x₂ u hF_12u) hkB_mem hPB_lt hPB_ne hcrossA hA_lt
    simp only [↓reduceIte] at hstep_kB
    obtain ⟨c₀, hc₀⟩ := hstep_kB
    set R := pderiv top4V Q - MvPolynomial.C c₀ * frozenPencil pφ qφ Q u
    have hR_ma : IsMultiAffine R := fun v ↦
      (degreeOf_sub_le v _ _).trans (max_le (hA_ma v)
        ((degreeOf_mul_le v _ _).trans (by rw [degreeOf_C, zero_add]; exact isMultiAffine_frozenPencil hMA pφ qφ u v)))
    have hcrossR : ∀ (η : Vertex 5 → K) (i j : Fin 5),
        eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
              (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) i) (frozenPencil pφ qφ Q u) *
            eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
              (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) j) R =
          eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
              (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) j) (frozenPencil pφ qφ Q u) *
            eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ u) η)
              (offQA Q (layB x₀ x₁ x₂ u) η) (offQB Q (layB x₀ x₁ x₂ u) η) i) R := fun η i j ↦ by
      simp only [R, eval₂_sub, eval₂_mul, eval₂_C]; linear_combination hcrossA η i j
    have hPR_eq : restrictW23 (shiftPolyBT U R) =
        restrictW23 (shiftPolyBT U (pderiv top4V Q)) - MvPolynomial.C c₀ * PB := by
      simp [R, PB, shiftPolyBT, restrictW23]
    have hR_le : ∀ r ≤ k_B, wPart r (restrictW23 (shiftPolyBT U R)) = 0 := by
      intro r hr; ext s
      rw [hPR_eq, coeff_wPart, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      split_ifs with hs
      · rw [MvPolynomial.coeff_sub, coeff_C_mul]
        rcases lt_or_eq_of_le hr with hlt | rfl
        · have h1 := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff s) (hA_lt r hlt)
          have h2 := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff s) (hPB_lt r hlt)
          rw [coeff_wPart, ite_eq_left hs, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1 h2
          rw [h1, h2, mul_zero, sub_zero]
        · have h1 := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff s) hc₀
          rw [coeff_wPart, ite_eq_left hs, coeff_C_mul, coeff_wPart, ite_eq_left hs] at h1
          linear_combination h1
      · rfl
    have hR_all : ∀ k : ℕ, wPart k (restrictW23 (shiftPolyBT U R)) = 0 := by
      intro k
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        by_cases hle : k ≤ k_B
        · exact hR_le k hle
        · have hstep := wPart_step_zero_or_prop_frozenPencil hMA hα hΔ hW3 hrel hR_ma hA_reg hq_x2
            (hF_imp x₀ x₁ x₂ hF_012) (hF_imp x₁ x₂ u hF_12u) hkB_mem hPB_lt hPB_ne hcrossR ih
          simpa [show k ≠ k_B by omega] using hstep
    have hPR_zero : restrictW23 (shiftPolyBT U R) = 0 := eq_zero_of_all_wPart_eq_zero hR_all
    intro x₃
    have hev := congrArg (eval (vec23 0 (fun _ ↦ x₃ - κ))) hPR_zero
    rw [map_zero, eval_restrictW23, eval_shift_kw] at hev
    have hprof : (fun v ↦ (if Cube.weight v = 2 ∨ Cube.weight v = 3 then vec23 0 (fun _ ↦ x₃ - κ) v else 0) + U v) =
        topProfile x₁ x₂ u (fun _ ↦ x₃) 0 := by
      funext v; have hle := Cube.CountingCompletion.weight_le v
      have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
      rcases hcases with h | h | h | h | h <;> simp [U, vec23, topProfile, h]
    rw [hprof] at hev
    simp only [R, map_sub, map_mul, eval_C] at hev
    have hPi0 : eval (topProfile x₁ x₂ u (fun _ ↦ x₃) 0) (frozenPencil pφ qφ Q u) = 0 :=
      eval_frozenPencil_wLow_eq_zero hMA hα hΔ hrel x₁ x₂ u x₃
    rw [hPi0, mul_zero, sub_zero, eval_topProfile_A_eq_allDegA_nz hMA] at hev
    exact hev
  -- Derive `allDegAlpha Q = 0` from `hA_zero_open`, contradicting `hα`!
  have hopen_nz : F * g_nz * q1 * allDegAlpha Q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hF_nz hg_nz) hq1_nz) hα
  apply hα; refine MvPolynomial.funext fun m ↦ ?_; rw [map_zero]
  let aSlice : MvPolynomial (Fin 3) K :=
    X 0 * eval₂ MvPolynomial.C (![X 1, X 2, MvPolynomial.C (m 2)] : Fin 3 → MvPolynomial (Fin 3) K) (allDegAlpha Q) +
    eval₂ MvPolynomial.C (![X 1, X 2, MvPolynomial.C (m 2)] : Fin 3 → MvPolynomial (Fin 3) K) (allDegGamma Q)
  have haSlice_eval (v : Fin 3 → K) : eval v aSlice = eval ![v 0, v 1, v 2, m 2] (allDegA Q) := by
    have hev_sub (P : MvPolynomial (Fin 3) K) :
        eval v (eval₂ MvPolynomial.C (![X 1, X 2, MvPolynomial.C (m 2)] : Fin 3 → MvPolynomial (Fin 3) K) P) =
          eval ![v 1, v 2, m 2] P := by
      induction P using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
      | mul_X p i ih => simp only [eval₂_mul, eval₂_X, map_mul, eval_X, ih]; congr 1; fin_cases i <;> simp
    have hsucc : ((![v 0, v 1, v 2, m 2] : Fin 4 → K) ∘ Fin.succ) = ![v 1, v 2, m 2] := by funext i; fin_cases i <;> rfl
    dsimp only [aSlice]; unfold allDegA
    simp only [map_add, map_mul, eval_X, eval_rename, hsucc, hev_sub, Matrix.cons_val_zero]; ring
  have haSlice0 : aSlice = 0 :=
    CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hopen_nz fun v hv ↦ by
      rw [haSlice_eval]
      have hv_eq : (![v 0, v 1, v 2] : Fin 3 → K) = v := by funext i; fin_cases i <;> rfl
      exact hA_zero_open (v 0) (v 1) (v 2) (by rwa [hv_eq]) (m 2)
  have h1 := congrArg (eval ![1, m 0, m 1]) haSlice0
  have h0 := congrArg (eval ![0, m 0, m 1]) haSlice0
  rw [haSlice_eval, map_zero] at h1; rw [haSlice_eval, map_zero] at h0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h1 h0
  have hsucc1 : ((![(1 : K), m 0, m 1, m 2] : Fin 4 → K) ∘ Fin.succ) = m := by funext i; fin_cases i <;> rfl
  have hsucc0 : ((![(0 : K), m 0, m 1, m 2] : Fin 4 → K) ∘ Fin.succ) = m := by funext i; fin_cases i <;> rfl
  unfold allDegA at h1 h0
  simp only [map_add, map_mul, eval_X, eval_rename, hsucc1, hsucc0, Matrix.cons_val_zero,
    mul_one, mul_zero, zero_add] at h1 h0
  linear_combination h1 - h0

/-- **Theorem B (`SingData` Interface, matching `MasterMCore.topB_phi_zero` literally):** -/
theorem topPencil_eq_zero_of_singData_w3Zero [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hS : SingData Q)
    (hW3 : ∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0)
    {pφ qφ : Polynomial K} (hq_ne : qφ ≠ 0)
    (hrel : ∀ m : Fin 3 → K,
      qφ.eval (m 1) * eval m (allDegBeta Q) + pφ.eval (m 1) * eval m (allDegAlpha Q) = 0) :
    ∀ x₀ x₁ x₂ : K, ∀ y : Fin 4 → K,
      qφ.eval x₂ * eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) +
        pφ.eval x₂ * eval (topProfile x₀ x₁ x₂ y 0) (pderiv top4V Q) = 0 :=
  topPencil_eq_zero_core (allDegCandidate_of_isBHCCPoly hS.hQ).1 hS.hα hS.hΔ hS.hA1 hW3 hq_ne hrel

/-- **Theorem B (`KleinZero Q` Interface, plugging straight into `exists_masterMCore`):** -/
theorem kleinZero_of_singData_w3Zero [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hS : SingData Q)
    (hW3 : ∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0) :
    KleinZero Q := by
  obtain ⟨pφ, qφ, hq_ne, hcop, hrel⟩ := exists_coprime_rat_phi_of_wronskian0_wronskian2
    hS.hα hS.hW0 (wronskian2_eq_zero_of_all_clearedGradX_lagW3_eq_zero hS hW3)
  have htp := topPencil_eq_zero_of_singData_w3Zero hS hW3 hq_ne hrel
  intro x₀ x₁ x₂ x₃ y hα_ne
  have hqx2_ne : qφ.eval x₂ ≠ 0 := by
    intro hq0
    have hr := hrel ![x₁, x₂, x₃]
    have h1 : (![x₁, x₂, x₃] : Fin 3 → K) 1 = x₂ := rfl
    rw [h1, hq0, zero_mul, zero_add] at hr
    have hp0 : pφ.eval x₂ = 0 := (mul_eq_zero.mp hr).resolve_right hα_ne
    have hlin_p : Polynomial.X - Polynomial.C x₂ ∣ pφ := Polynomial.dvd_iff_isRoot.mpr hp0
    have hlin_q : Polynomial.X - Polynomial.C x₂ ∣ qφ := Polynomial.dvd_iff_isRoot.mpr hq0
    have hu : IsUnit (Polynomial.X - Polynomial.C x₂) := hcop _ hlin_p hlin_q
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.natDegree_X_sub_C] at hdeg; omega
  have hx4 : x4Val Q ![x₀, x₁, x₂, x₃] = pφ.eval x₂ / qφ.eval x₂ := by
    have hr := hrel ![x₁, x₂, x₃]
    have h1 : (![x₁, x₂, x₃] : Fin 3 → K) 1 = x₂ := rfl
    have hmid : midTriple (![x₀, x₁, x₂, x₃] : Fin 4 → K) = ![x₁, x₂, x₃] := by funext i; fin_cases i <;> rfl
    rw [h1] at hr; unfold x4Val; rw [hmid, div_eq_div_iff hα_ne hqx2_ne]; linear_combination -hr
  rw [hx4]
  have h0 := htp x₀ x₁ x₂ y
  have hmul : qφ.eval x₂ * (eval (topProfile x₀ x₁ x₂ y 0) (killVarBT top4V Q) +
      pφ.eval x₂ / qφ.eval x₂ * eval (topProfile x₀ x₁ x₂ y 0) (pderiv top4V Q)) = 0 := by
    field_simp [hqx2_ne]; linear_combination h0
  exact (mul_eq_zero.mp hmul).resolve_left hqx2_ne

/-- **Direct Bridge to `MasterMCore`:** From `SingData Q` and `∀ q, clearedGradX Q (lagW3 q) = 0`,
constructs `p, q : Polynomial K` satisfying `MasterMCore Q p q` and `q(x₂) β + p(x₂) α = 0`. -/
theorem exists_masterMCore_of_singData_w3Zero [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hS : SingData Q)
    (hW3 : ∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0) :
    ∃ p q : Polynomial K, MasterMCore Q p q ∧
      ∀ m : Fin 3 → K,
        q.eval (m 1) * eval m (allDegBeta Q) + p.eval (m 1) * eval m (allDegAlpha Q) = 0 :=
  exists_masterMCore hS hW3 (kleinZero_of_singData_w3Zero hS hW3)

end

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.W3Zero
