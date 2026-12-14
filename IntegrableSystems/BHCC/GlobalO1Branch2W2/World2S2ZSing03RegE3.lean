/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03RegMain
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03RegM
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03RegCertE3m

/-!
# Sing cell `{0,3}`: Theorem M for type `E3` at `ρ = ±1` (`World2S2ZSing03RegE3`)

`docs/conjectures/o1-sing03-close.md`, section 14.3, in Lean.

* `covKer S`: the common kernel of a set of covectors of `K¹⁵`.
* `reg_ker1`, `reg_h4`: the image of face `1` and the identity `h ∘ J₄ = κ (u ∘ J₀)` from the dual
  certificates.
* `sing_false_of_theoremM` (**Theorem M for the Sing cell**): the abstract `regM_false` with the
  closure hypotheses in the dual form of `World2S2ZSing03Dual`.
* `s03_E3p_false`, `s03_E3m_false`: type `E3` with `g0 = g3`, resp. `g0 = -g3`, is impossible at a
  nondegenerate point with `(c0, a3) ≠ (0, 0)`. The certificates are those of
  `World2S2ZSing03RegCertE3p/m`; the invariant multiaffine forms are excluded by the frames
  `(w13, l2, l1)` with the directions `w03`, `w12`, `w02` (`ρ = 1`) and `(w13, l1)` with the
  direction `w12` (`ρ = -1`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function IntegrableSystems.Cube Matrix
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.RegCascade (Ser linForm)

variable {K : Type*} [Field K]

/-- The common kernel of a set of covectors. -/
def covKer (S : Set (Fin 15 → K)) : Submodule K (Fin 15 → K) where
  carrier := {e | ∀ U ∈ S, ∑ r : Fin 15, U r * e r = 0}
  zero_mem' := fun U _ ↦ by simp
  add_mem' := fun {a b} ha hb U hU ↦ by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha U hU, hb U hU, add_zero]
  smul_mem' := fun c a ha U hU ↦ by
    have h1 : ∑ r : Fin 15, U r * (c • a) r = c * ∑ r : Fin 15, U r * a r := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [h1, ha U hU, mul_zero]

theorem mem_covKer {S : Set (Fin 15 → K)} {e : Fin 15 → K} :
    e ∈ covKer S ↔ ∀ U ∈ S, ∑ r : Fin 15, U r * e r = 0 := Iff.rfl

section Dual

variable {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K} {ν : Fin 15 → K}

theorem s03Pair_single [DecidableEq (Fin 26)] (U ν : Fin 15 → K) (i : Fin 5) (col : Fin 26) :
    s03Pair U ν i (Pi.single col 1) = s03Col U ν i col := by
  simp [s03Pair, Pi.single_apply]

/-- **The image of a face from its kernel certificate.** If the covectors that kill face `i` are the
multiples of `H`, the image of face `i` is the hyperplane `H = 0`. -/
theorem reg_ker_image
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    {i : Fin 5} {H : Fin 15 → K}
    (hk : ∀ U : Fin 15 → K, (∀ col : Fin 26, s03Col U ν i col = 0) → ∃ t : K, U = t • H)
    (e : Fin 15 → K) (he : ∑ r : Fin 15, H r * e r = 0) :
    ∃ n : Vertex 5 → K, RegCascade.act (regM Q b i) n = e := by
  classical
  by_contra hne
  have hnot : e ∉ LinearMap.range (Matrix.mulVecLin (tauMat (fun _ ↦ ν) i)) := by
    rintro ⟨x, hx⟩
    exact hne ⟨embedV5 x, by rw [regM_embedV5 hG, ← hx, Matrix.mulVecLin_apply]⟩
  obtain ⟨U, hU, hUe⟩ := s03_exists_covector hnot
  obtain ⟨t, rfl⟩ := hk U fun col ↦ by
    rw [← s03Pair_single, s03Pair_eq_dot]
    exact hU _ ⟨Pi.single col 1, Matrix.mulVecLin_apply _ _⟩
  apply hUe
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, he, mul_zero]

theorem eval_pull_linForm
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    (U : Fin 15 → K) (i : Fin 5) (η : Vertex 5 → K) :
    eval η (RegCascade.pull (regM Q b i) (linForm U)) = s03Pair U ν i (restrictV5 η) := by
  rw [RegCascade.eval_pull, RegCascade.eval_linForm, act_regM, hG, s03Pair_eq_dot]

/-- **The identity `H ∘ J₄ = κ (u ∘ J₀)`** from its column certificate. -/
theorem reg_h4 [Infinite K]
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    {H u : Fin 15 → K} {κ : K}
    (hcol : ∀ col : Fin 26, s03Col H ν 4 col = κ * s03Col u ν 0 col) :
    RegCascade.pull (regM Q b 4) (linForm H) =
      C κ * RegCascade.pull (regM Q b 0) (linForm u) :=
  MvPolynomial.funext fun η ↦ by
    rw [map_mul, eval_C, eval_pull_linForm hG, eval_pull_linForm hG, s03Pair, s03Pair,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun col _ ↦ by rw [hcol col]; ring

end Dual

/-- **Theorem M for the Sing cell.** -/
theorem sing_false_of_theoremM [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0) {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) =
      tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    (h0 : S03Onto ν 0) (h4 : S03Onto ν 4)
    (hfull : ∀ W : Set (Fin 15 → K),
      (∀ c ∈ ({0, 4} : Finset (Fin 5)), ∀ d ∈ ({0, 1, 4} : Finset (Fin 5)), ∀ y : Fin 26 → K,
        (∀ U ∈ W, s03Pair U ν d y = 0) → ∀ U ∈ W, s03Pair U ν c y = 0) → ∀ U ∈ W, U = 0)
    (H : Fin 15 → K) (k₀ : Fin 15) (hk₀ : H k₀ ≠ 0)
    (hker1 : ∀ U : Fin 15 → K, (∀ col : Fin 26, s03Col U ν 1 col = 0) → ∃ t : K, U = t • H)
    (S : Set (Fin 15 → K))
    (hspan : ∀ W : Set (Fin 15 → K), S03DualInv ({0, 4} : Finset (Fin 5)) ν W →
      ∀ U ∈ W, ∀ e ∈ covKer S, ∑ r : Fin 15, U r * e r = 0)
    (hHS : ∀ e ∈ covKer S, ∑ r : Fin 15, H r * e r = 0)
    (hα : ∀ (P : MvPolynomial (Fin 15) K) (d : ℕ), 2 ≤ d → P.IsHomogeneous d →
      (∀ r, P.degreeOf r ≤ 1) → (∀ e ∈ covKer S, RegCascade.shift e P = P) → P = 0)
    (u : Fin 15 → K) (κ : K) (hκ : κ ≠ 0)
    (hh4 : ∀ col : Fin 26, s03Col H ν 4 col = κ * s03Col u ν 0 col)
    (hu : ∀ c : K, u ≠ c • H) : False := by
  classical
  obtain ⟨hcop, hA0, hB0, hAma, hBma, hF0, hF1, hcr⟩ := sing_reg_setup h hαx hAx
  refine RegCascade.regM_false _ hF0 _ hF1 hcop hA0 hB0 hAma hBma 0 1 4 hcr
    (regM_onto hG h0) (regM_onto hG h4) (fun T hT e ↦ ?_) H k₀ hk₀
    (reg_ker_image hG hker1) (covKer S) (fun T hT e he ↦ ?_) hHS hα u κ hκ (reg_h4 hG hh4) hu
  · obtain ⟨W, hW1, hW2⟩ := reg_closure_dual hG {0, 4} {0, 1, 4} T fun i hi j hj n hn ↦
      hT i (by simpa using hi) j (by simpa using hj) n hn
    refine hW2 e fun U hU ↦ ?_
    rw [hfull W hW1 U hU]
    simp
  · obtain ⟨W, hW1, hW2⟩ := reg_closure_dual hG {0, 4} {0, 4} T fun i hi j hj n hn ↦
      hT i (by simpa using hi) j (by simpa using hj) n hn
    exact hW2 e fun U hU ↦ hspan W hW1 U hU e he

/-! ### Type `E3` at `ρ = 1` -/

section E3Plus

variable [CharZero K] [IsAlgClosed K]

theorem s03E3pH_eq (g0 : K) :
    s03E3pH g0 = s03E3pE3 g0 - s03E3pE2 g0 + g0 • s03E3E1 := by
  funext r
  fin_cases r <;> simp [s03E3pH, s03E3pE3, s03E3pE2, s03E3E1]

/-- No invariant multiaffine form of degree at least two at `ρ = 1` (frame `w13, l2, l1`). -/
theorem s03E3p_alpha (g0 : K) (hg0 : g0 ≠ 0) (P : MvPolynomial (Fin 15) K) (d : ℕ) (hd : 2 ≤ d)
    (hP : P.IsHomogeneous d) (hMA : ∀ r, P.degreeOf r ≤ 1)
    (hinv : ∀ e ∈ covKer ({s03E3E1, s03E3pE2 g0, s03E3pE3 g0} : Set (Fin 15 → K)),
      RegCascade.shift e P = P) : P = 0 := by
  have hm1 : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  refine RegCascade.eq_zero_of_frame3 (E1 := s03E3E1) (E2 := s03E3pE2 g0) (E3 := s03E3pE3 g0)
    (b1 := 6) (b2 := 13) (b3 := 12) hP hd hMA rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun e h1 h2 h3 ↦ hinv e ?_) 8 7 9 ?_ rfl ?_ rfl ?_
  · rintro U (rfl | rfl | rfl)
    exacts [h1, h2, h3]
  · exact (mul_ne_zero hm1 (mul_ne_zero hm1 hg0) : (-1 : K) * ((-1) * g0) ≠ 0)
  · exact (mul_ne_zero hm1 hg0 : (-1 : K) * g0 ≠ 0)
  · exact (mul_ne_zero hg0 (mul_ne_zero hm1 hg0) : g0 * ((-1) * g0) ≠ 0)

/-- **Type `E3` with `g0 = g3` is impossible at a nondegenerate point with `(c0, a3) ≠ 0`**
(Theorem M). -/
theorem s03_E3p_false {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hT : SingW3SuppEq Q {0, 3}) {x : Fin 4 → K} (hx : NondegOnW3 Q {0, 3} x)
    (hE : S03E3 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0)
      (normA Q x 1) (normA Q x 2) (normA Q x 4) (normA Q x 5))
    (hg : normG Q x 0 - normG Q x 3 = 0) (hnz : normC Q x 0 ≠ 0 ∨ normA Q x 3 ≠ 0) : False := by
  obtain ⟨hc1, hc2, hc03, ha0, ha1, ha2, ha4, ha5⟩ := hE
  obtain ⟨hG, hg0, -⟩ := s03_hG h hT hx
  have hc3 : normC Q x 3 = -normC Q x 0 := by linear_combination hc03
  have hg3 : normG Q x 3 = normG Q x 0 := by linear_combination -hg
  rw [hc1, hc2, hc3, ha0, ha1, ha2, ha4, ha5, hg3] at hG
  set g0 := normG Q x 0
  refine sing_false_of_theoremM h hx.1 hx.2.1 hG (s03Onto_face0 _ _ _ _ _ _ _ _ _ _ _ _ hg0)
    (s03Onto_face4 _ _ _ _ _ _ _ _ _ _ _ _ hg0) (s03E3p_full014 _ _ _ hg0 hnz) (s03E3pH g0) 12
    (by rw [s03E3pH_12]; exact one_ne_zero) (s03E3p_ker1 _ _ _ hg0 hnz)
    {s03E3E1, s03E3pE2 g0, s03E3pE3 g0} (fun W hW U hU e he ↦ ?_) (fun e he ↦ ?_)
    (s03E3p_alpha g0 hg0) s03E3E1 (-g0) (neg_ne_zero.mpr hg0) (s03E3p_h4 _ _ _) fun c hc ↦ ?_
  · obtain ⟨t1, t2, t3, rfl⟩ := s03E3p_dualSpan _ _ _ hg0 hnz W hW U hU
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum, he _ (Or.inl rfl), he _ (Or.inr (Or.inl rfl)),
      he _ (Or.inr (Or.inr rfl)), mul_zero, add_zero]
  · rw [s03E3pH_eq]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, add_mul, sub_mul,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum,
      he _ (Or.inl rfl), he _ (Or.inr (Or.inl rfl)), he _ (Or.inr (Or.inr rfl)), mul_zero,
      add_zero, sub_zero]
  · have h12 : (0 : K) = c * 1 := congrFun hc 12
    have h6 : (1 : K) = c * g0 := congrFun hc 6
    rw [mul_one] at h12
    rw [← h12, zero_mul] at h6
    exact one_ne_zero h6

end E3Plus

/-! ### Type `E3` at `ρ = -1` -/

section E3Minus

variable [CharZero K] [IsAlgClosed K]

theorem s03E3mH_eq (g0 : K) : s03E3mH g0 = s03E3mF g0 + g0 • s03E3E1 := by
  funext r
  fin_cases r <;> simp [s03E3mH, s03E3mF, s03E3E1]

/-- No invariant multiaffine form of degree at least two at `ρ = -1` (frame `w13, l1`). -/
theorem s03E3m_alpha (g0 : K) (hg0 : g0 ≠ 0) (P : MvPolynomial (Fin 15) K) (d : ℕ) (hd : 2 ≤ d)
    (hP : P.IsHomogeneous d) (hMA : ∀ r, P.degreeOf r ≤ 1)
    (hinv : ∀ e ∈ covKer ({s03E3E1, s03E3mF g0} : Set (Fin 15 → K)),
      RegCascade.shift e P = P) : P = 0 := by
  have hm1 : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  refine RegCascade.eq_zero_of_frame2 (E1 := s03E3E1) (E2 := s03E3mF g0) (b1 := 6) (b2 := 12)
    hP hd hMA rfl rfl rfl rfl (fun e h1 h2 ↦ hinv e ?_) 7 ?_
  · rintro U (rfl | rfl)
    exacts [h1, h2]
  · exact (mul_ne_zero hm1 hg0 : (-1 : K) * g0 ≠ 0)

/-- **Type `E3` with `g0 = -g3` is impossible at a nondegenerate point with `(c0, a3) ≠ 0`**
(Theorem M). -/
theorem s03_E3m_false {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hT : SingW3SuppEq Q {0, 3}) {x : Fin 4 → K} (hx : NondegOnW3 Q {0, 3} x)
    (hE : S03E3 (normC Q x 0) (normC Q x 1) (normC Q x 2) (normC Q x 3) (normA Q x 0)
      (normA Q x 1) (normA Q x 2) (normA Q x 4) (normA Q x 5))
    (hg : normG Q x 0 + normG Q x 3 = 0) (hnz : normC Q x 0 ≠ 0 ∨ normA Q x 3 ≠ 0) : False := by
  obtain ⟨hc1, hc2, hc03, ha0, ha1, ha2, ha4, ha5⟩ := hE
  obtain ⟨hG, hg0, -⟩ := s03_hG h hT hx
  have hc3 : normC Q x 3 = -normC Q x 0 := by linear_combination hc03
  have hg3 : normG Q x 3 = -normG Q x 0 := by linear_combination hg
  rw [hc1, hc2, hc3, ha0, ha1, ha2, ha4, ha5, hg3] at hG
  set g0 := normG Q x 0
  refine sing_false_of_theoremM h hx.1 hx.2.1 hG (s03Onto_face0 _ _ _ _ _ _ _ _ _ _ _ _ hg0)
    (s03Onto_face4 _ _ _ _ _ _ _ _ _ _ _ _ (neg_ne_zero.mpr hg0)) (s03E3m_full014 _ _ _ hg0 hnz)
    (s03E3mH g0) 12 (by rw [s03E3mH_12]; exact one_ne_zero) (s03E3m_ker1 _ _ _ hg0 hnz)
    {s03E3E1, s03E3mF g0} (fun W hW U hU e he ↦ ?_) (fun e he ↦ ?_)
    (s03E3m_alpha g0 hg0) s03E3E1 g0 hg0 (s03E3m_h4 _ _ _) fun c hc ↦ ?_
  · obtain ⟨t1, t2, rfl⟩ := s03E3m_dualSpan _ _ _ hg0 hnz W hW U hU
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum, he _ (Or.inl rfl), he _ (Or.inr rfl), mul_zero, add_zero]
  · rw [s03E3mH_eq]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum, he _ (Or.inl rfl), he _ (Or.inr rfl), mul_zero, add_zero]
  · have h12 : (0 : K) = c * 1 := congrFun hc 12
    have h6 : (1 : K) = c * g0 := congrFun hc 6
    rw [mul_one] at h12
    rw [← h12, zero_mul] at h6
    exact one_ne_zero h6

end E3Minus

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
