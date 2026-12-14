module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2TCorMain
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1PoleR2Main

/-!
# World II, Subcase S2, case (T): the weight-1 fact from `REV Q`, and Corollary 4.2 (lane S2U)

* `weight1_fact_of_rev`: the weight-1 statement of L7h §3 for `Q` (informal there): at a generic
  pole point `(x₀, x₁, x₂; x₃)` with `α(x₁, x₂, x₃) ≠ 0`, the weight-1 part of `∇Q` vanishes at the
  layered point `(x₀, x₁, x₂, x₃, φ)`, `φ = −β/α`; in terms of `DA = layeredGradA`,
  `DB = layeredGradB`: `DA bot · DB (singV n) = DB bot · DA (singV n)`. Proof: `(φ, x₃, x₂)` is a
  generic pole triple of `REV Q`, and `poleGradE (REV Q) = 0` there
  (`poleGradE_complementPoly_eq_zero_of_allDegCandidate`) is, after complementing the vertices
  and moving the bottom value from `0` to `x₀` (multiaffinity), the statement for `Q`.
* `false_of_caseT_of_g2_ne_zero_of_noPoleLine`: Corollary 4.2 of
  `docs/conjectures/o1-s2-top-s2t.md` without the weight-1 hypothesis.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

private theorem vc_inj_rv : Function.Injective (vertexComplement : Vertex 4 → Vertex 4) :=
  fun a b h ↦ by rw [← vertexComplement_involutive a, h, vertexComplement_involutive]

private theorem vc_singV_rv (n : Fin 4) : vertexComplement (singV n) = lagW3 n := by
  revert n; decide

/-- `∇(REV Q|_{top = 0})` is `∇Q` at the complemented profile. -/
theorem layeredGradB_complementPoly (Q : MvPolynomial (Vertex 4) K) (y₀ y₁ y₂ y₃ : K)
    (w : Vertex 4) :
    layeredGradB (complementPoly Q) y₀ y₁ y₂ y₃ (vertexComplement w) =
      eval (topProfile y₀ y₁ y₂ (fun _ ↦ y₃) 0 ∘ vertexComplement) (pderiv w Q) := by
  unfold layeredGradB complementPoly
  rw [pderiv_rename vc_inj_rv, eval_rename]

private theorem eval_allDegA_rv (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegA P) =
      eval ![x₁, x₂, t] (allDegAlpha P) * x₀ + eval ![x₁, x₂, t] (allDegGamma P) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]
  rfl

private theorem eval_allDegB_rv (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegB P) =
      eval ![x₁, x₂, t] (allDegBeta P) * x₀ + eval ![x₁, x₂, t] (allDegDelta P) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegB, map_add, map_mul, eval_rename, eval_X, hs]
  rfl

/-- **The weight-1 fact of L7h §3 for `Q`.** -/
theorem weight1_fact_of_rev [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q) (hΔ : allDegDisc Q = 0) (hW0 : wronskian0 Q = 0)
    (hW0R : wronskian0 (complementPoly Q) = 0) {x₀ x₁ x₂ : K}
    (hgen : GenericPoleTriple Q x₀ x₁ x₂) (x₃ : K)
    (hDA : layeredGradA Q x₀ x₁ x₂ x₃ bot4V ≠ 0) (n : Fin 4) :
    layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ (singV n) -
      layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ (singV n) = 0 := by
  classical
  have hMA := hC.multiAffine
  have hMAR := isMultiAffine_complementPoly hMA
  obtain ⟨hDAe, hDBe⟩ := layeredGrad_bot_eq_of_genericPoleTriple hMA hΔ hW0R hgen x₃
  rw [hDAe, hDBe]
  rw [hDAe] at hDA
  set α := eval ![x₁, x₂, x₃] (allDegAlpha Q) with hαdef
  set β := eval ![x₁, x₂, x₃] (allDegBeta Q) with hβdef
  set γ := eval ![x₁, x₂, x₃] (allDegGamma Q) with hγdef
  set δ := eval ![x₁, x₂, x₃] (allDegDelta Q) with hδdef
  have hdisc : α * δ - β * γ = 0 := by
    have h := congrArg (MvPolynomial.eval ![x₁, x₂, x₃]) hΔ
    simp only [allDegDisc, map_sub, map_mul, map_zero] at h
    exact h
  obtain ⟨hA0, -⟩ := allDegA_allDegB_eq_zero_of_genericPoleTriple hΔ hW0R hgen x₃
  rw [eval_allDegA_rv] at hA0
  set φ : K := -β / α with hφ
  have hφα : φ * α = -β := by rw [hφ]; field_simp
  have hrev : ∀ F : MvPolynomial (Fin 3) K,
      eval ![x₃, x₂, x₁] (rename Fin.rev F) = eval ![x₁, x₂, x₃] F := by
    intro F; rw [eval_rename]
    exact congrArg (fun g ↦ eval g F) (funext fun i ↦ by fin_cases i <;> rfl)
  have hgenR : GenericPoleTriple (complementPoly Q) φ x₃ x₂ := by
    refine ⟨x₁, ?_, ?_⟩
    · rw [allDegAlpha_complementPoly, hrev]; exact hDA
    · rw [allDegAlpha_complementPoly, allDegGamma_complementPoly, hrev, hrev]
      linear_combination hφα
  have hE := poleGradE_complementPoly_eq_zero_of_allDegCandidate hC hΔ hW0 hgenR x₁ n
  unfold poleGradE at hE
  rw [← layeredGradB_lagW3 hMAR, ← layeredGradA_lagW3 hMAR] at hE
  obtain ⟨hAd, hBd⟩ := eval_diag_topA_topB_eq_allDeg hMAR (φ + 1) x₃ x₂ x₁
  rw [hAd, hBd, eval_allDegA_rv, eval_allDegB_rv, allDegAlpha_complementPoly,
    allDegGamma_complementPoly, allDegBeta_complementPoly, allDegDelta_complementPoly, hrev, hrev,
    hrev, hrev, ← vc_singV_rv, layeredGradB_complementPoly, layeredGradA_complementPoly] at hE
  -- the complemented profile is `(0; x₁; x₂; x₃; φ)`
  set R : Vertex 4 → K := update (poleZ ![x₀, x₁, x₂, x₃]) top4V φ with hRdef
  have hRbot : R bot4V = x₀ := by
    rw [hRdef, update_of_ne (by decide)]; simp [poleZ, (by decide : weightFin5 (bot4V : Vertex 4) = 0)]
  have hprof : topProfile φ x₃ x₂ (fun _ ↦ x₁) 0 ∘ vertexComplement = update R bot4V 0 := by
    funext v
    by_cases hv : v = bot4V
    · subst hv
      rw [update_self]
      simp only [comp_apply, (by decide : vertexComplement (bot4V : Vertex 4) = top4V),
        topProfile_top4V]
    · rw [update_of_ne hv, hRdef]
      exact revProfile_eq x₀ x₁ x₂ x₃ φ v hv
  rw [hprof] at hE
  -- move the bottom value from `0` to `x₀`
  set F : MvPolynomial (Vertex 4) K := pderiv (singV n) Q with hFdef
  have hF : F.degreeOf bot4V ≤ 1 := (pderiv_degreeOf_le_bt _ _ Q).trans (hMA bot4V)
  have hbot := eval_update_of_degreeOf_le_one hF (update R bot4V 0) x₀
  rw [update_idem, update_idem, ← hRbot, update_eq_self] at hbot
  have hcomm : pderiv (singV n) (pderiv bot4V Q) = pderiv bot4V F := by
    rw [hFdef, pderiv_comm_bt]
  rw [hcomm] at hE
  have hRF : eval R F = 0 := by
    have hcoef1 : α * (φ + 1) + β = α := by linear_combination hφα
    have hδφ : δ = -(φ * γ) := by
      have : α * (δ + φ * γ) = 0 := by linear_combination hdisc + γ * hφα
      linear_combination (mul_eq_zero.mp this).resolve_left hDA
    have hcoef2 : γ * (φ + 1) + δ = γ := by rw [hδφ]; ring
    rw [hcoef1, hcoef2] at hE
    have hx0 : α * x₀ + γ = 0 := by linear_combination hA0
    have h2 : α * eval R F = 0 := by
      rw [hRbot] at hbot
      rw [hbot]
      linear_combination x₀ * 0 + hE + eval (update R bot4V 0) (pderiv bot4V F) * hx0
    exact (mul_eq_zero.mp h2).resolve_left hDA
  -- move the top value from `φ` to `0`
  have htop := eval_update_of_degreeOf_le_one
    ((pderiv_degreeOf_le_bt (singV n) top4V Q).trans (hMA top4V)) (poleZ ![x₀, x₁, x₂, x₃]) φ
  rw [← poleZ_top ![x₀, x₁, x₂, x₃], update_eq_self] at htop
  have hRF' : eval R F = φ * layeredGradA Q x₀ x₁ x₂ x₃ (singV n) +
      layeredGradB Q x₀ x₁ x₂ x₃ (singV n) := by
    rw [hRdef, hFdef, htop, pderiv_comm_bt, eval_poleZ_layeredGradA, poleZ_eq_topProfile]
    rfl
  rw [hRF'] at hRF
  linear_combination α * hRF - layeredGradA Q x₀ x₁ x₂ x₃ (singV n) * hφα

/-- **Corollary 4.2 of the S2T dossier.** Let `Q` be an all-degree candidate with `α ≠ 0`,
`Δ = 0`, `W₀(Q) = W₀(REV Q) = 0`, in case (T) (`TopPropAt Q p q r` at every triple). Then at
every generic pole point `(x₀, x₁, x₂; x₃)` the weight-2 part of `DA bot · DB − DB bot · DA`
vanishes (case (G) there) or some weight-1 line is a pole line (`DA (singV n) = 0`). -/
theorem false_of_caseT_of_g2_ne_zero_of_noPoleLine [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q) (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW0 : wronskian0 Q = 0) (hW0R : wronskian0 (complementPoly Q) = 0)
    (hT : ∀ p q r : K, TopPropAt Q p q r)
    {x₀ x₁ x₂ x₃ : K} (hgen : GenericPoleTriple Q x₀ x₁ x₂) (v₂ : Vertex 4)
    (hv₂ : Cube.weight v₂ = 2)
    (hg : layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
      layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ ≠ 0)
    (hδ : ∀ n : Fin 4, layeredGradA Q x₀ x₁ x₂ x₃ (singV n) ≠ 0) : False :=
  false_of_caseT_of_g2_ne_zero_of_noPoleLine_of_weight1 hC hα hΔ hW0 hW0R hT
    (fun _ _ _ y₃ hg' hDA n ↦ weight1_fact_of_rev hC hΔ hW0 hW0R hg' y₃ hDA n)
    hgen v₂ hv₂ hg hδ

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
