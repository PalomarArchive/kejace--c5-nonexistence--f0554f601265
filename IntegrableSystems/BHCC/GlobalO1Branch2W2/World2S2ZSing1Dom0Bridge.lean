/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing1Dom0W01Cancel
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing1Dom0CaseBCore
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSingR2Bridge

/-!
# Generic-to-global bridges for the remaining `Sing {1}` strata

Pointwise proportionality on any nonempty principal open implies `ConstG0`.
The principal open is supplied explicitly, so the statement also applies after
excluding Hessian, Wronskian, and normalization denominators.
-/

@[expose] public section

set_option maxHeartbeats 500000
set_option maxRecDepth 2000

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing1Dom0Bridge

open MvPolynomial Matrix _root_.IntegrableSystems.Cube
open Function hiding eval
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelInf
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.UnitLinks
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Bootstrap
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing1W01Cancel
open IntegrableSystems.BHCC.RegCascade

variable {K : Type*} [Field K]

/-- Extract coprime `S₃, P₃` independent of variable `0` from `allDegAlpha Q ≠ 0` and `wronskian0 Q = 0`. -/
theorem exists_coprime_SP [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha Q ≠ 0) (hW0 : wronskian0 Q = 0) :
    ∃ (d S₃ P₃ : MvPolynomial (Fin 3) K),
      d ≠ 0 ∧ S₃ ≠ 0 ∧ allDegAlpha Q = d * S₃ ∧ allDegBeta Q = -(d * P₃) ∧
      (0 : Fin 3) ∉ S₃.vars ∧ (0 : Fin 3) ∉ P₃.vars := by
  obtain ⟨d, S₃, P₃, hd, hS3, hα_eq, hβ_eq, hcop⟩ :=
    exists_coprime_factor (allDegAlpha Q) (-allDegBeta Q) hα
  have hβ_neg : allDegBeta Q = -(d * P₃) := by linear_combination -hβ_eq
  have hmul : d * d * (P₃ * pderiv 0 S₃ - S₃ * pderiv 0 P₃) = 0 := by
    have hW := hW0; unfold wronskian0 at hW
    rw [hα_eq, hβ_neg, map_neg, Derivation.leibniz, Derivation.leibniz] at hW
    simp only [smul_eq_mul] at hW; linear_combination hW
  have hcross : P₃ * pderiv 0 S₃ = S₃ * pderiv 0 P₃ :=
    sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hd hd))
  have hrel : IsRelPrime S₃ P₃ := fun r hrS hrP ↦ hcop r hrS hrP
  have hS_dvd : S₃ ∣ pderiv 0 S₃ := hrel.dvd_of_dvd_mul_left ⟨pderiv 0 P₃, hcross⟩
  have hpdS : pderiv 0 S₃ = 0 := pderiv_eq_zero_of_dvd hS_dvd
  have hpdP : pderiv 0 P₃ = 0 := by
    rw [hpdS, mul_zero] at hcross; exact (mul_eq_zero.mp hcross.symm).resolve_left hS3
  exact ⟨d, S₃, P₃, hd, hS3, hα_eq, hβ_neg,
    fun h ↦ mem_vars_iff_degreeOf_ne_zero.mp h (degreeOf_eq_zero_of_pderiv_eq_zero hpdS),
    fun h ↦ mem_vars_iff_degreeOf_ne_zero.mp h (degreeOf_eq_zero_of_pderiv_eq_zero hpdP)⟩

/-- Proportionality on a nonempty principal open lifts to a global `ConstG0` witness. -/
theorem constG0_of_generic_proportional [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    {Ω₁ : MvPolynomial (Fin 4) K} (hΩ₁ : Ω₁ ≠ 0)
    (hprop_open : ∀ x : Fin 4 → K, eval x Ω₁ ≠ 0 → ∀ v₁ v₂ : Fin 7 → K,
      eval v₁ (upA7 Q x) * eval v₂ (upB7 Q x) -
        eval v₂ (upA7 Q x) * eval v₁ (upB7 Q x) = 0) :
    ∃ S P : MvPolynomial (Fin 3) K, ConstG0 Q S P := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  obtain ⟨d, S₃, P₃, hd_ne, hS3_ne, hα_eq, hβ_eq, hS0, hP0⟩ :=
    exists_coprime_SP h.hα h.hW0
  let G0_A : MvPolynomial (Fin 3 ⊕ Fin 7) K := clearG0Poly S₃ P₃ (topASub Q)
  let G0_B : MvPolynomial (Fin 3 ⊕ Fin 7) K := clearG0Poly S₃ P₃ (topBSub Q)
  by_cases hG0A_zero : G0_A = 0
  · refine ⟨0, 1, Or.inr one_ne_zero, ?_⟩
    intro g t hα_ev
    simp only [map_zero, zero_mul, zero_add, map_one, one_mul]
    have hev := eval_clearG0Poly_eq_s1 hα_eq hβ_eq hS0 hP0 (degreeOf_topASub_le_one hMA (w3Sub 0)) g t hα_ev
    rw [show clearG0Poly S₃ P₃ (topASub Q) = G0_A from rfl, hG0A_zero, map_zero] at hev
    have hS_ne : eval ![g bSub, g (w1Sub 1), g (w2Sub 1 2 (by decide))] S₃ ≠ 0 := by
      have hαv := congrArg (eval ![t, g (w1Sub 1), g (w2Sub 1 2 (by decide))]) hα_eq
      rw [map_mul] at hαv
      have h1 := right_ne_zero_of_mul (hαv ▸ hα_ev)
      rwa [show eval ![g bSub, g (w1Sub 1), g (w2Sub 1 2 (by decide))] S₃ =
        eval ![t, g (w1Sub 1), g (w2Sub 1 2 (by decide))] S₃ from
          eval_congr_vars fun i hi ↦ by fin_cases i; exact absurd hi hS0; rfl; rfl]
    exact (mul_eq_zero.mp hev.symm).resolve_left hS_ne
  obtain ⟨pt₀, hpt₀⟩ : ∃ pt : Fin 3 ⊕ Fin 7 → K, eval pt G0_A ≠ 0 := by
    by_contra hall; push Not at hall
    exact hG0A_zero (MvPolynomial.funext fun pt ↦ by rw [map_zero]; exact hall pt)
  let bsw₀ : Fin 3 → K := pt₀ ∘ Sum.inl
  let v₀ : Fin 7 → K := pt₀ ∘ Sum.inr
  let S_κ : MvPolynomial (Fin 3) K := aeval (Sum.elim X (fun i ↦ C (v₀ i))) G0_A
  let P_κ : MvPolynomial (Fin 3) K := -aeval (Sum.elim X (fun i ↦ C (v₀ i))) G0_B
  have hSκ_ne : S_κ ≠ 0 := by
    intro hz
    have he := congrArg (eval bsw₀) hz
    rw [map_zero, Sing1W01Cancel.eval_aeval_eq] at he
    have hpt : (fun s : Fin 3 ⊕ Fin 7 ↦ eval bsw₀ (Sum.elim X (fun i ↦ C (v₀ i)) s)) = pt₀ := by
      funext s; rcases s with i | j <;> simp [bsw₀, v₀]
    rw [hpt] at he; exact hpt₀ he
  have hα4_ne : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := fun hz ↦
    h.hα (rename_injective Fin.succ (Fin.succ_injective _) (by simpa using hz))
  let Ω : MvPolynomial (Fin 4) K :=
    rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) * Ω₁
  have hΩ_ne : Ω ≠ 0 := mul_ne_zero hα4_ne hΩ₁
  let Φ : MvPolynomial (Fin 3 ⊕ Fin 7) K := rename Sum.inl S_κ * G0_B + rename Sum.inl P_κ * G0_A
  have hΦ_zero : Φ = 0 := by
    let liftMap : Fin 3 ⊕ Fin 7 → Fin 4 ⊕ Fin 7 := Sum.map Fin.succ id
    have hlift_inj : Function.Injective liftMap := (Fin.succ_injective 3).sumMap injective_id
    apply rename_injective liftMap hlift_inj
    rw [map_zero]
    have hΩ_lift_ne : rename (Sum.inl : Fin 4 → Fin 4 ⊕ Fin 7) Ω ≠ 0 := fun hz ↦
      hΩ_ne (rename_injective Sum.inl Sum.inl_injective (by simpa using hz))
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hΩ_lift_ne fun y hy ↦ ?_
    let x : Fin 4 → K := y ∘ Sum.inl
    let v : Fin 7 → K := y ∘ Sum.inr
    have hyΩ : eval x Ω ≠ 0 := by simpa only [eval_rename, x] using hy
    simp only [Ω, map_mul] at hyΩ
    have hα_ev : eval (midTriple x) (allDegAlpha Q) ≠ 0 := by
      have h1 := left_ne_zero_of_mul hyΩ
      simpa only [eval_rename, show x ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple x from
        funext fun k ↦ by fin_cases k <;> rfl] using h1
    have hprop := hprop_open x (right_ne_zero_of_mul hyΩ) v₀ v
    have hy_eq : y ∘ liftMap = Sum.elim (midTriple x) v := by
      funext s; rcases s with i | j
      · fin_cases i <;> rfl
      · rfl
    rw [eval_rename, hy_eq]
    simp only [Φ, map_add, map_mul, eval_rename]
    have hcomp_inl : Sum.elim (midTriple x) v ∘ Sum.inl = midTriple x := by funext i; rfl
    rw [hcomp_inl]
    have hev_Sκ : eval (midTriple x) S_κ = eval (Sum.elim (midTriple x) v₀) G0_A := by
      rw [Sing1W01Cancel.eval_aeval_eq]; congr 2; funext s; rcases s with i | j <;> simp
    have hev_Pκ : eval (midTriple x) P_κ = -eval (Sum.elim (midTriple x) v₀) G0_B := by
      rw [map_neg, Sing1W01Cancel.eval_aeval_eq]; congr 3; funext s; rcases s with i | j <;> simp
    rw [hev_Sκ, hev_Pκ,
      eval_clearG0Poly_eq_up7 hα_eq hβ_eq (degreeOf_topASub_le_one hMA (w3Sub 0)) x hα_ev v₀,
      eval_clearG0Poly_eq_up7 hα_eq hβ_eq (degreeOf_topBSub_le_one hMA (w3Sub 0)) x hα_ev v₀,
      eval_clearG0Poly_eq_up7 hα_eq hβ_eq (degreeOf_topASub_le_one hMA (w3Sub 0)) x hα_ev v,
      eval_clearG0Poly_eq_up7 hα_eq hβ_eq (degreeOf_topBSub_le_one hMA (w3Sub 0)) x hα_ev v]
    change eval (midTriple x) S₃ * eval v₀ (upA7 Q x) * (eval (midTriple x) S₃ * eval v (upB7 Q x)) +
      -(eval (midTriple x) S₃ * eval v₀ (upB7 Q x)) * (eval (midTriple x) S₃ * eval v (upA7 Q x)) = 0
    linear_combination eval (midTriple x) S₃ ^ 2 * hprop
  refine ⟨S_κ, P_κ, Or.inl hSκ_ne, ?_⟩
  intro g t hα_ev
  have hev := congrArg (eval (Sum.elim ![g bSub, g (w1Sub 1), g (w2Sub 1 2 (by decide))]
    (fun i : Fin 7 ↦ g (fam0Free i)))) hΦ_zero
  simp only [Φ, map_add, map_mul, eval_rename, map_zero] at hev
  have hcomp_inl : Sum.elim ![g bSub, g (w1Sub 1), g (w2Sub 1 2 (by decide))]
      (fun i : Fin 7 ↦ g (fam0Free i)) ∘ Sum.inl =
      ![g bSub, g (w1Sub 1), g (w2Sub 1 2 (by decide))] := by funext i; rfl
  rw [hcomp_inl,
    eval_clearG0Poly_eq_s1 hα_eq hβ_eq hS0 hP0 (degreeOf_topBSub_le_one hMA (w3Sub 0)) g t hα_ev,
    eval_clearG0Poly_eq_s1 hα_eq hβ_eq hS0 hP0 (degreeOf_topASub_le_one hMA (w3Sub 0)) g t hα_ev] at hev
  have hS_ne : eval ![g bSub, g (w1Sub 1), g (w2Sub 1 2 (by decide))] S₃ ≠ 0 := by
    have hαv := congrArg (eval ![t, g (w1Sub 1), g (w2Sub 1 2 (by decide))]) hα_eq
    rw [map_mul] at hαv
    have h1 := right_ne_zero_of_mul (hαv ▸ hα_ev)
    rwa [show eval ![g bSub, g (w1Sub 1), g (w2Sub 1 2 (by decide))] S₃ =
      eval ![t, g (w1Sub 1), g (w2Sub 1 2 (by decide))] S₃ from
        eval_congr_vars fun i hi ↦ by fin_cases i; exact absurd hi hS0; rfl; rfl]
  apply mul_left_cancel₀ hS_ne
  linear_combination hev


/-- The global lift closes `Sing {1}` once generic proportionality has been established. -/
theorem false_of_generic_proportional [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hSupp : SingW3SuppEq Q {1})
    {Ω : MvPolynomial (Fin 4) K} (hΩ : Ω ≠ 0)
    (hprop : ∀ x : Fin 4 → K, eval x Ω ≠ 0 → ∀ v₁ v₂ : Fin 7 → K,
      eval v₁ (upA7 Q x) * eval v₂ (upB7 Q x) -
        eval v₂ (upA7 Q x) * eval v₁ (upB7 Q x) = 0) : False := by
  obtain ⟨S, P, hG⟩ := constG0_of_generic_proportional h hΩ hprop
  exact false_of_constG0_singData h hSupp hG

/-- A layered rational polynomial identity can be checked on any principal open.
The conclusion includes every point where the original layer denominator is nonzero. -/
theorem layered_eval_zero_of_generic [Infinite K]
    {Q R : MvPolynomial (Vertex 4) K} (hα : allDegAlpha Q ≠ 0)
    {Ω : MvPolynomial (Fin 4) K} (hΩ : Ω ≠ 0)
    (hR : ∀ x : Fin 4 → K, eval x Ω ≠ 0 →
      eval (midTriple x) (allDegAlpha Q) ≠ 0 → eval (splitProfX Q x) R = 0) :
    ∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha Q) ≠ 0 →
      eval (splitProfX Q x) R = 0 := by
  let F := rename weightFin5 R
  let N := clearX4 (allDegAlpha Q) (allDegBeta Q) F
  have hα4 : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := by
    intro hz
    apply hα
    exact rename_injective Fin.succ (Fin.succ_injective _) (by simpa using hz)
  have hev (x : Fin 4 → K) (hx : eval (midTriple x) (allDegAlpha Q) ≠ 0) :
      eval x N = eval (midTriple x) (allDegAlpha Q) ^ F.totalDegree *
        eval (splitProfX Q x) R := by
    rw [show N = clearX4 (allDegAlpha Q) (allDegBeta Q) F from rfl, eval_clearX4 _ _ _ x hx]
    congr 1
    rw [show F = rename weightFin5 R from rfl, eval_rename, splitProfX_eq_weightFin5]
    rfl
  have hN : N = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hα4 hΩ) ?_
    intro x hx
    rw [map_mul, eval_rename] at hx
    have hmid : x ∘ (Fin.succ : Fin 3 → Fin 4) = midTriple x :=
      funext fun i ↦ by fin_cases i <;> rfl
    rw [hmid] at hx
    have hxα := left_ne_zero_of_mul hx
    rw [hev x hxα, hR x (right_ne_zero_of_mul hx) hxα, mul_zero]
  intro x hx
  have hz := congrArg (eval x) hN
  rw [map_zero, hev x hx] at hz
  exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hx)

/-- Generic vanishing of the three inactive mixed lag derivatives gives the exact
`InactiveLagHessZero` predicate used by the existing elimination theorems. -/
theorem inactiveLagHessZero_of_generic [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hα : allDegAlpha Q ≠ 0)
    {Ω : MvPolynomial (Fin 4) K} (hΩ : Ω ≠ 0)
    (hH : ∀ x : Fin 4 → K, eval x Ω ≠ 0 →
      eval (midTriple x) (allDegAlpha Q) ≠ 0 →
      eval (splitProfX Q x) (pderiv (lagW3 0) (pderiv (lagW3 2) Q)) = 0 ∧
      eval (splitProfX Q x) (pderiv (lagW3 0) (pderiv (lagW3 3) Q)) = 0 ∧
      eval (splitProfX Q x) (pderiv (lagW3 2) (pderiv (lagW3 3) Q)) = 0) :
    InactiveLagHessZero Q := by
  exact ⟨layered_eval_zero_of_generic hα hΩ (fun x hx hax ↦ (hH x hx hax).1),
    layered_eval_zero_of_generic hα hΩ (fun x hx hax ↦ (hH x hx hax).2.1),
    layered_eval_zero_of_generic hα hΩ (fun x hx hax ↦ (hH x hx hax).2.2)⟩

/-- Source scaling by global weights: the singleton, pairs, and triples of `D0`. -/
def sourceScale (a b : K) (j : Fin 11) : K :=
  if j = 0 then 1 else if j.val < 5 then a else b

/-- Target scaling by global weights on an upper `Fam0` face. -/
def targetScale (a b g : K) (i : Fin 7) : K :=
  if i = 0 then a else if i.val < 4 then b else g * b

/-- The exact diagonal gauge relation, retaining both independent nonzero
scales. In particular, setting `a = g, b = q` normalizes nonzero `q` to `1`. -/
theorem p0_jac_gauge (a : K) {b g : K} (hb : b ≠ 0) (hg : g ≠ 0)
    (q : K) (c : Fin 4) (i : Fin 7) (j : Fin 11) :
    targetScale a b g i * stratumJac 0 (q * a / (g * b)) c i j =
      genericJac (fun _ ↦ ![0, 0, q, 0, g, 0, 0]) c i j * sourceScale a b j := by
  fin_cases c <;> fin_cases i <;> fin_cases j <;>
    simp [targetScale, sourceScale, stratumJac, genericJac, upDirectIdx,
      upSolveFace, lowVarSlot] <;> field_simp

/-- The `core` specialization uses no nonzero weight-two derivative. -/
theorem core_jac_gauge {g : K} (hg : g ≠ 0)
    (c : Fin 4) (i : Fin 7) (j : Fin 11) :
    targetScale 1 1 g i * coreJac c i j =
      genericJac (fun _ ↦ ![0, 0, 0, 0, g, 0, 0]) c i j := by
  simpa [sourceScale] using p0_jac_gauge (1 : K) one_ne_zero hg 0 c i j

/-- The `w02` specialization needs both the actual lag derivative `g` and the
actual weight-two derivative `q`; division by `g` alone does not normalize `q`. -/
theorem w02_jac_gauge {q g : K} (hq : q ≠ 0) (hg : g ≠ 0)
    (c : Fin 4) (i : Fin 7) (j : Fin 11) :
    targetScale g q g i * w02Jac c i j =
      genericJac (fun _ ↦ ![0, 0, q, 0, g, 0, 0]) c i j * sourceScale g q j := by
  have hqg : q * g / (g * q) = (1 : K) := by field_simp
  simpa only [hqg] using p0_jac_gauge g hq hg q c i j

/-- Invertibility of every target coordinate scale. -/
theorem targetScale_ne_zero {a b g : K} (ha : a ≠ 0) (hb : b ≠ 0) (hg : g ≠ 0)
    (i : Fin 7) : targetScale a b g i ≠ 0 := by
  unfold targetScale
  split_ifs <;> first | exact ha | exact hb | exact mul_ne_zero hg hb

/-- Simultaneous source and target gauge on a formal face map. -/
def gaugeFaceSer (a b g : K) (Ψ : Fin 4 → Fin 7 → Ser (Fin 11) K)
    (c : Fin 4) (i : Fin 7) : Ser (Fin 11) K :=
  PowerSeries.C (C ((targetScale a b g i)⁻¹)) *
    PowerSeries.map (aeval (fun j : Fin 11 ↦ C (sourceScale a b j) * X j)).toRingHom (Ψ c i)

/-- The diagonal gauge preserves centered formal coordinates. -/
theorem constantCoeff_gaugeFaceSer (a b g : K)
    {Ψ : Fin 4 → Fin 7 → Ser (Fin 11) K}
    (h0 : ∀ c i, PowerSeries.constantCoeff (Ψ c i) = 0) (c : Fin 4) (i : Fin 7) :
    PowerSeries.constantCoeff (gaugeFaceSer a b g Ψ c i) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  rw [gaugeFaceSer, PowerSeries.coeff_C_mul, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, map_zero, mul_zero]

/-- First formal coefficient after gauge, with the exact normalized `stratumJac`. -/
theorem coeff_one_gaugeFaceSer {a b g : K} (ha : a ≠ 0) (hb : b ≠ 0) (hg : g ≠ 0)
    (q : K) {Ψ : Fin 4 → Fin 7 → Ser (Fin 11) K}
    (h1 : ∀ c i, PowerSeries.coeff 1 (Ψ c i) =
      linForm (genericJac (fun _ ↦ ![0, 0, q, 0, g, 0, 0]) c i))
    (c : Fin 4) (i : Fin 7) :
    PowerSeries.coeff 1 (gaugeFaceSer a b g Ψ c i) =
      jacLin (stratumJac 0 (q * a / (g * b)) c) i := by
  rw [gaugeFaceSer, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, h1]
  change C ((targetScale a b g i)⁻¹) *
    aeval (fun j : Fin 11 ↦ C (sourceScale a b j) * X j)
      (linForm (genericJac (fun _ ↦ ![0, 0, q, 0, g, 0, 0]) c i)) = _
  simp only [linForm, map_sum, map_mul, aeval_C, algebraMap_eq, aeval_X]
  rw [Finset.mul_sum]
  unfold jacLin
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hout := targetScale_ne_zero ha hb hg i
  have hmat := p0_jac_gauge a hb hg q c i j
  have hscalar := congrArg (fun t : K ↦ (targetScale a b g i)⁻¹ * t) hmat
  simp only [← mul_assoc, inv_mul_cancel₀ hout, one_mul] at hscalar
  calc
    _ = C ((targetScale a b g i)⁻¹ *
        genericJac (fun _ ↦ ![0, 0, q, 0, g, 0, 0]) c i j * sourceScale a b j) * X j := by
      simp only [map_mul]
      ring
    _ = _ := by rw [← hscalar]

/-- The inactive mixed lag Hessian vanishes at one layered point. -/
def LagHessZeroAt (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : Prop :=
  eval (splitProfX Q x) (pderiv (lagW3 0) (pderiv (lagW3 2) Q)) = 0 ∧
  eval (splitProfX Q x) (pderiv (lagW3 0) (pderiv (lagW3 3) Q)) = 0 ∧
  eval (splitProfX Q x) (pderiv (lagW3 2) (pderiv (lagW3 3) Q)) = 0

/-- Pointwise proportionality, including the cases where either polynomial is zero. -/
def ProportionalAt (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : Prop :=
  ∀ v₁ v₂ : Fin 7 → K,
    eval v₁ (upA7 Q x) * eval v₂ (upB7 Q x) -
      eval v₂ (upA7 Q x) * eval v₁ (upB7 Q x) = 0

/-- Interchange the three mixed-derivative quantifiers with the layered-point quantifier. -/
theorem inactiveLagHessZero_iff (Q : MvPolynomial (Vertex 4) K) :
    InactiveLagHessZero Q ↔ ∀ x : Fin 4 → K,
      eval (midTriple x) (allDegAlpha Q) ≠ 0 → LagHessZeroAt Q x := by
  constructor
  · intro h x hx
    exact ⟨h.1 x hx, h.2.1 x hx, h.2.2 x hx⟩
  · intro h
    exact ⟨fun x hx ↦ (h x hx).1, fun x hx ↦ (h x hx).2.1,
      fun x hx ↦ (h x hx).2.2⟩

/-- Clearing denominators for an arbitrary layered polynomial value. -/
theorem eval_clearX4_layered (Q R : MvPolynomial (Vertex 4) K)
    (x : Fin 4 → K) (hx : eval (midTriple x) (allDegAlpha Q) ≠ 0) :
    eval x (clearX4 (allDegAlpha Q) (allDegBeta Q) (rename weightFin5 R)) =
      eval (midTriple x) (allDegAlpha Q) ^ (rename weightFin5 R).totalDegree *
        eval (splitProfX Q x) R := by
  rw [eval_clearX4 _ _ _ x hx]
  congr 1
  rw [eval_rename, splitProfX_eq_weightFin5]
  rfl

/-- One nonzero layered value supplies a nonempty principal open on which it stays nonzero. -/
theorem exists_open_layered_ne_zero {Q R : MvPolynomial (Vertex 4) K}
    {x : Fin 4 → K} (hx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hR : eval (splitProfX Q x) R ≠ 0) :
    ∃ Ω : MvPolynomial (Fin 4) K, Ω ≠ 0 ∧
      ∀ y : Fin 4 → K, eval y Ω ≠ 0 →
        eval (midTriple y) (allDegAlpha Q) ≠ 0 → eval (splitProfX Q y) R ≠ 0 := by
  let Ω := clearX4 (allDegAlpha Q) (allDegBeta Q) (rename weightFin5 R)
  have hΩ : Ω ≠ 0 := by
    intro hz
    have hev := congrArg (eval x) hz
    rw [map_zero, show Ω = clearX4 (allDegAlpha Q) (allDegBeta Q) (rename weightFin5 R) from rfl,
      eval_clearX4_layered Q R x hx] at hev
    exact mul_ne_zero (pow_ne_zero _ hx) hR hev
  refine ⟨Ω, hΩ, fun y hy hαy ↦ ?_⟩
  rw [show Ω = clearX4 (allDegAlpha Q) (allDegBeta Q) (rename weightFin5 R) from rfl,
    eval_clearX4_layered Q R y hαy] at hy
  exact right_ne_zero_of_mul hy

/-- Failure of the global Hessian-zero predicate supplies an open on which
its pointwise version fails. -/
theorem exists_open_lagHess_ne_zero {Q : MvPolynomial (Vertex 4) K}
    (hH : ¬ InactiveLagHessZero Q) :
    ∃ Ω : MvPolynomial (Fin 4) K, Ω ≠ 0 ∧
      ∀ x : Fin 4 → K, eval x Ω ≠ 0 →
        eval (midTriple x) (allDegAlpha Q) ≠ 0 → ¬ LagHessZeroAt Q x := by
  classical
  rw [inactiveLagHessZero_iff] at hH
  push Not at hH
  obtain ⟨x, hαx, hx⟩ := hH
  have mk (R : MvPolynomial (Vertex 4) K) (hR : eval (splitProfX Q x) R ≠ 0)
      (hz : ∀ y : Fin 4 → K, LagHessZeroAt Q y → eval (splitProfX Q y) R = 0) :
      ∃ Ω : MvPolynomial (Fin 4) K, Ω ≠ 0 ∧
        ∀ y : Fin 4 → K, eval y Ω ≠ 0 →
          eval (midTriple y) (allDegAlpha Q) ≠ 0 → ¬ LagHessZeroAt Q y := by
    obtain ⟨Ω, hΩ, hev⟩ := exists_open_layered_ne_zero hαx hR
    exact ⟨Ω, hΩ, fun y hy hαy hHy ↦ hev y hy hαy (hz y hHy)⟩
  change ¬ (_ ∧ _ ∧ _) at hx
  rcases not_and_or.mp hx with h02 | hrest
  · exact mk _ h02 (fun y hy ↦ hy.1)
  · rcases not_and_or.mp hrest with h03 | h23
    · exact mk _ h03 (fun y hy ↦ hy.2.1)
    · exact mk _ h23 (fun y hy ↦ hy.2.2)

/-- A local proportionality-or-Hessian dichotomy on any nonempty principal open
suffices for unconditional elimination of this `Sing {1}` polynomial.
The pointwise alternatives need not be uniform across that open. -/
theorem false_of_generic_local_dichotomy [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hSupp : SingW3SuppEq Q {1})
    {Ω : MvPolynomial (Fin 4) K} (hΩ : Ω ≠ 0)
    (hlocal : ∀ x : Fin 4 → K, eval x Ω ≠ 0 → NondegOnW3 Q {1} x →
      ProportionalAt Q x ∨ LagHessZeroAt Q x) : False := by
  by_cases hH : InactiveLagHessZero Q
  · exact false_of_sing1_hZero h hSupp hH
  obtain ⟨ΩH, hΩH, hHopen⟩ := exists_open_lagHess_ne_zero hH
  let Ξ := Ω * ΩH * singGenPoly Q * clearedGradX Q (lagW3 1)
  have hΞ : Ξ ≠ 0 := mul_ne_zero
    (mul_ne_zero (mul_ne_zero hΩ hΩH) (singGenPoly_ne_zero h))
    ((hSupp 1).mpr (by decide))
  apply false_of_generic_proportional h hSupp hΞ
  intro x hx
  simp only [Ξ, map_mul] at hx
  have hΩx := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx))
  have hΩHx := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hx))
  obtain ⟨hαx, hAx⟩ := eval_singGenPoly_ne_zero (right_ne_zero_of_mul (left_ne_zero_of_mul hx))
  have hnd : NondegOnW3 Q {1} x := by
    refine ⟨hαx, hAx, fun r hr ↦ ?_⟩
    have hr1 : r = 1 := Finset.mem_singleton.mp hr
    subst r
    exact right_ne_zero_of_mul hx
  rcases hlocal x hΩx hnd with hprop | hzero
  · exact hprop
  · exact False.elim (hHopen x hΩHx hαx hzero)

/-- A zero cleared derivative gives a zero actual derivative wherever the
layer denominator is nonzero. -/
theorem eval_pderiv_zero_of_cleared {Q : MvPolynomial (Vertex 4) K}
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (v : Vertex 4) (hv : clearedGradX Q v = 0) :
    eval (splitProfX Q x) (pderiv v Q) = 0 := by
  have hev := congrArg (eval x) hv
  rw [map_zero, eval_clearedGradX Q v x hα] at hev
  exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero _ hα)

/-- Actual weight-two coefficient in the `p = 0` lower rational normal. -/
def p0WeightTwo (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : K :=
  -eval (splitProfX Q x) (pderiv (w2V 4) Q) / eval x (allDegA Q)

/-- Both remaining strata have the same unnormalized lower normal; no
identification of its nonzero coefficients with `1` is made here. -/
theorem d0Jac_of_core_or_w02 [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hS : Sing1DomEmptyCore Q ∨ Sing1DomEmptyW02 Q)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0) (c : Fin 4) :
    d0Jac Q x c = genericJac
      (fun _ ↦ ![0, 0, p0WeightTwo Q x, 0, normG Q x 1, 0, 0]) c := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hSupp : SingW3SuppEq Q {1} := hS.elim (fun hs ↦ hs.1) (fun hs ↦ hs.1)
  have hW1 : ∀ p : Fin 4, clearedGradX Q (singV p) = 0 :=
    hS.elim (fun hs ↦ hs.2.1) (fun hs ↦ hs.2.1)
  have hW2 : ∀ r : Fin 6, r ≠ 4 → clearedGradX Q (w2V r) = 0 :=
    hS.elim (fun hs r _ ↦ hs.2.2 r) (fun hs ↦ hs.2.2.2)
  have hg2 : clearedGradX Q (lagW3 2) = 0 := by
    by_contra hne
    exact absurd ((hSupp 2).mp hne) (by decide)
  have hg3 : clearedGradX Q (lagW3 3) = 0 := by
    by_contra hne
    exact absurd ((hSupp 3).mp hne) (by decide)
  have hs0 := eval_pderiv_zero_of_cleared hα _ (hW1 0)
  have hp := eval_pderiv_zero_of_cleared hα _ (hW2 5 (by decide))
  have hr := eval_pderiv_zero_of_cleared hα _ (hW2 3 (by decide))
  have h2 := eval_pderiv_zero_of_cleared hα _ hg2
  have h3 := eval_pderiv_zero_of_cleared hα _ hg3
  have hν : (fun i : Fin 7 ↦ rationalNormal (-lowB7 Q x) (lowA7 Q x) (uLow x) i) =
      ![0, 0, p0WeightTwo Q x, 0, normG Q x 1, 0, 0] := by
    funext i
    rw [rationalNormal_low7_eq hMA h.hΔ hα hA i]
    fin_cases i
    · change -eval (splitProfX Q x) (pderiv (fam0Free 0).1 Q) / eval x (allDegA Q) = 0
      rw [fam0Free_val_eq.1, hs0]; simp
    · change -eval (splitProfX Q x) (pderiv (fam0Free 1).1 Q) / eval x (allDegA Q) = 0
      rw [fam0Free_val_eq.2.1, hp]; simp
    · change -eval (splitProfX Q x) (pderiv (fam0Free 2).1 Q) / eval x (allDegA Q) = p0WeightTwo Q x
      rw [fam0Free_val_eq.2.2.1]; rfl
    · change -eval (splitProfX Q x) (pderiv (fam0Free 3).1 Q) / eval x (allDegA Q) = 0
      rw [fam0Free_val_eq.2.2.2.1, hr]; simp
    · change -eval (splitProfX Q x) (pderiv (fam0Free 4).1 Q) / eval x (allDegA Q) = normG Q x 1
      rw [fam0Free_val_eq.2.2.2.2.1]; rfl
    · change -eval (splitProfX Q x) (pderiv (fam0Free 5).1 Q) / eval x (allDegA Q) = 0
      rw [fam0Free_val_eq.2.2.2.2.2.1, h2]; simp
    · change -eval (splitProfX Q x) (pderiv (fam0Free 6).1 Q) / eval x (allDegA Q) = 0
      rw [fam0Free_val_eq.2.2.2.2.2.2, h3]; simp
  unfold d0Jac
  rw [hν]

/-- On `core`, the actual weight-two coefficient is zero. -/
theorem p0WeightTwo_core {Q : MvPolynomial (Vertex 4) K} (hS : Sing1DomEmptyCore Q)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) :
    p0WeightTwo Q x = 0 := by
  unfold p0WeightTwo
  rw [eval_pderiv_zero_of_cleared hα _ (hS.2.2 4)]
  simp

/-- On the generic `w02` locus, both coefficients required by `w02_jac_gauge`
are actual nonzero field elements. -/
theorem p0WeightTwo_ne_zero {Q : MvPolynomial (Vertex 4) K}
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0)
    (hq : eval x (clearedGradX Q (w2V 4)) ≠ 0) : p0WeightTwo Q x ≠ 0 := by
  rw [eval_clearedGradX Q (w2V 4) x hα] at hq
  exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul hq)) hA

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing1Dom0Bridge
