/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12OffCoreBase
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZBootstrapN12Final
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZW3ZeroR2Close

/-!
# Shared Infrastructure for `O1SingCell1` `Dom ≠ ∅` Closure (`World2S2ZSing1DomNEBase`)

Provides the general algebraic consumers used across all six `Dom ≠ ∅` cases of `O1SingCell1`:
1. **`anchor_unit_of_onto_ul`**: arbitrary onto face `c : Fin 5` has `eval (baseInit x) (G c) ≠ 0`
   (wrapping `World2S2ZW3ZeroR2Close.anchor_unit_of_onto`).
2. **`sing1_reg_false_of_dualSpan`**: arbitrary-anchor Theorem R consumer (`DualClosed a₀ sources ν W →
   W ⊆ span {lam}` with all `sources` usable ⇒ `False`), plus its `g₁`-scaled (`g₁ = 1`) version.
3. **`sing1_false_of_van_surj`**: arbitrary-anchor VAN-surjectivity kill (if `G b = 0` and
   `Wmat * J_b` is surjective onto `W`, then `False`).
4. **`closed_ma_false` and `sing1_false_of_van_ma`**: 15-line pure-ring `CLOSED-MA` contradiction
   (if a nonzero multiaffine polynomial vanishes on two non-proportional hyperplanes `ker u`, `ker v`
   whose supports share a coordinate, then `False`), lifted to `G b₁ = G b₂ = 0` on `W`.
5. **`sing1_link_of_l3`**: uniform L3 helper-face nonvanishing theorem for ALL adjacent pairs
   `pair : Fin 4` and ALL disjoint helper faces `d : Fin 5` (`d ≠ pair.castSucc`, `d ≠ pair.succ`),
   plus its `g₁`-scaled version.
-/

@[expose] public section

set_option maxHeartbeats 800000

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing1DomNE

open MvPolynomial Matrix IntegrableSystems.Cube
open Function hiding eval
open IntegrableSystems.BHCC IntegrableSystems.BHCC.Quadric IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1 IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.UnitLinks
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing0Univ
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12OffCore
open IntegrableSystems.BHCC.RegCascade hiding act pull

variable {K : Type*} [Field K]

/-! ### Section 1: Arbitrary-Anchor Unit & Theorem R Consumer -/

/-- Any onto upper face `c : Fin 5` has `eval (baseInit x) (G c) ≠ 0` in every reduced
factorization of `(hatA Q, hatB Q)`. -/
theorem anchor_unit_of_onto_ul [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    {N D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : ∀ i, hatA Q i = G i * D) (hfacB : ∀ i, hatB Q i = -G i * N)
    {c : Fin 5} (honto : S03Onto ν c) :
    eval (baseInit x) (G c) ≠ 0 :=
  W3Zero.anchor_unit_of_onto h hα hA hfacA hfacB (regM_onto hG honto)

private theorem pull_ne_zero_of_onto_ne {σ τ : Type*} [Fintype σ] [Fintype τ] [DecidableEq σ]
    {M : σ → τ → K} (honto : Function.Surjective (RegCascade.act M))
    {P : MvPolynomial σ K} (hP : P ≠ 0) : RegCascade.pull M P ≠ 0 := by
  classical
  obtain ⟨N, hN⟩ := exists_rightInv M honto
  have hcoeff (v j : σ) : ∑ c, M v c * N c j = (Pi.single j (1 : K) : σ → K) v := by
    simpa [RegCascade.act, Pi.single_apply] using congrFun (hN (Pi.single j 1)) v
  have hcomp : (RegCascade.pull N).comp (RegCascade.pull M) =
      AlgHom.id K (MvPolynomial σ K) := by
    apply MvPolynomial.algHom_ext
    intro v
    simp only [AlgHom.comp_apply, RegCascade.pull, aeval_X, AlgHom.id_apply]
    simp only [linForm, map_sum, map_mul, aeval_C, aeval_X,
      MvPolynomial.algebraMap_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc
      _ = ∑ j, C (∑ c, M v c * N c j) * X j := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [map_sum, map_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro c _
        ring
      _ = X v := by simp [hcoeff, Pi.single_apply]
  intro hz
  apply hP
  have he := DFunLike.congr_fun hcomp P
  simpa [hz] using he.symm

/-- **Arbitrary-anchor Theorem R consumer**: if `a₀ ∈ sources` is onto, every `j ∈ sources` has
`eval (baseInit x) (G j) ≠ 0`, and every `DualClosed a₀ sources ν` set lies in `span {lam}`,
then `False`. -/
theorem sing1_reg_false_of_dualSpan [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    {N D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : ∀ i, hatA Q i = G i * D) (hfacB : ∀ i, hatB Q i = -G i * N)
    (a₀ : Fin 5) (sources : Finset (Fin 5)) (ha₀ : a₀ ∈ sources)
    (honto : S03Onto ν a₀)
    (hSrc : ∀ j ∈ sources, eval (baseInit x) (G j) ≠ 0)
    (lam : Fin 15 → K)
    (hspan : ∀ W, DualClosed a₀ sources ν W → ∀ U ∈ W, ∃ t : K, U = t • lam) :
    False := by
  have hCQ := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hMA := hCQ.multiAffine
  let γ : Fin 5 → K := fun i ↦ eval (baseInit x) (G i)
  have hγa₀ : γ a₀ ≠ 0 := hSrc a₀ ha₀
  have hontoM : Function.Surjective (RegCascade.act (regM Q (baseInit x) a₀)) :=
    regM_onto hG honto
  obtain ⟨hcop, hA0, hB0, -, -, hF0, hF1, hcross⟩ := sing_reg_setup h hα hA
  have hU := upLimB_layB_eq_layU hMA h.hΔ hα hA
  obtain ⟨hclearA, hclearB⟩ := layered_taylor_clearing hMA hA hU
  have huse (P : MvPolynomial (Fin 15) K) (H : Fin 5 → InitRing K)
      (hclear : ∀ i, taylor (baseInit x) (H i) = chartMu Q (baseInit x) i *
        aeval (regF Q (baseInit x) (upperPoint Q x) i) P)
      (hfactor : ∀ d, H d * G a₀ = H a₀ * G d)
      {n : ℕ} (hPn : P ∈ idealOfVars (Fin 15) K ^ n)
      (hL : homogeneousComponent n P ≠ 0) :
      ∀ i ∈ sources, RegCascade.pull (regM Q (baseInit x) i) (homogeneousComponent n P) ≠ 0 := by
    intro i hi hz
    have htr : C (γ a₀) * RegCascade.pull (regM Q (baseInit x) i) (homogeneousComponent n P) =
        C (γ i) * RegCascade.pull (regM Q (baseInit x) a₀) (homogeneousComponent n P) := by
      have he := congrArg (taylor (baseInit x)) (hfactor i)
      rw [map_mul, map_mul, hclear i, hclear a₀] at he
      exact transfer_of_series_cross _ hF0 _ hF1 (fun k ↦ taylor (baseInit x) (G k))
        (chartMu Q (baseInit x)) γ ((eval x (allDegA Q)) ^ 4) (pow_ne_zero 4 hA)
        (fun k ↦ constantCoeff_taylor _ _) (constantCoeff_chartMu hMA x) hPn a₀ i he
    rw [hz, mul_zero] at htr
    have hγiC : (C (γ i) : MvPolynomial (Vertex 5) K) ≠ 0 := fun h0 ↦
      hSrc i hi (by simpa only [eval_C, map_zero] using congrArg (eval (0 : Vertex 5 → K)) h0)
    exact mul_ne_zero hγiC (pull_ne_zero_of_onto_ne hontoM hL) htr.symm
  have hAN : centerA Q x ≠ 0 := ne_zero_of_isRelPrime_of_eval_zero hcop hB0
  have hBN : centerB Q x ≠ 0 := ne_zero_of_isRelPrime_of_eval_zero hcop.symm hA0
  obtain ⟨n, hAn, hLn, -⟩ := exists_order hAN
  obtain ⟨m, hBm, hLm, -⟩ := exists_order hBN
  rcases le_total n m with hnm | hmn
  · exact one_anchor_reg_false_of_order a₀ sources ha₀ ν lam hG honto hspan _ hF0 hF1
      hcop hA0 n hAn (Ideal.pow_le_pow_right hnm hBm) hLn (fun i _ j _ ↦ hcross i j)
      (huse (centerA Q x) (hatA Q) hclearA (fun d ↦ by rw [hfacA d, hfacA a₀]; ring) hAn hLn)
  · exact one_anchor_reg_false_of_order a₀ sources ha₀ ν lam hG honto hspan _ hF0 hF1
      hcop.symm hB0 m hBm (Ideal.pow_le_pow_right hmn hAn) hLm
      (fun i _ j _ ↦ by linear_combination hcross j i)
      (huse (centerB Q x) (hatB Q) hclearB (fun d ↦ by rw [hfacB d, hfacB a₀]; ring) hBm hLm)

/-! ### Section 2: Arbitrary-Anchor Translation Submodule, VAN-Surjectivity & `CLOSED-MA` -/

/-- Translation invariance subspace of a polynomial `L ∈ K[Fin 15]`. -/
def transSubmoduleNE (L : MvPolynomial (Fin 15) K) : Submodule K (Fin 15 → K) where
  carrier := {t | ∀ (c : K) (y : Fin 15 → K), eval (y + c • t) L = eval y L}
  zero_mem' := fun c y ↦ by simp
  add_mem' := fun {t₁ t₂} h₁ h₂ c y ↦ by
    have hpt : y + c • (t₁ + t₂) = (y + c • t₁) + c • t₂ := by
      funext r; simp [smul_add]; ring
    rw [hpt, h₂ c, h₁ c]
  smul_mem' := fun a {t} ht c y ↦ by
    have hpt : y + c • (a • t) = y + (c * a) • t := by
      funext r; simp [mul_assoc]
    rw [hpt, ht (c * a)]

private theorem regM_embedV5_ne {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K}
    {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    (i : Fin 5) (u : Fin 26 → K) :
    RegCascade.act (regM Q b i) (embedV5 u) = tauMat (fun _ ↦ ν) i *ᵥ u := by
  have h1 := act_regM Q b i (embedV5 u)
  rw [hG (embedV5 u) i, restrictV5_embedV5] at h1
  exact h1

/-- Transfer identity at arbitrary anchor `a₀` with `eval (baseInit x) (G a₀) ≠ 0`. -/
private theorem transfer_at_anchor [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hF0 : ∀ i r, PowerSeries.constantCoeff (regF Q (baseInit x) (upperPoint Q x) i r) = 0)
    (hF1 : ∀ i r, PowerSeries.coeff 1 (regF Q (baseInit x) (upperPoint Q x) i r) =
      linForm (regM Q (baseInit x) i r))
    {D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : ∀ i, hatA Q i = G i * D)
    {a₀ : Fin 5} (hγa₀ : eval (baseInit x) (G a₀) ≠ 0)
    {r : ℕ} (hr : centerA Q x ∈ idealOfVars (Fin 15) K ^ r) (d : Fin 5) :
    RegCascade.pull (regM Q (baseInit x) d) (homogeneousComponent r (centerA Q x)) =
      C (eval (baseInit x) (G d) / eval (baseInit x) (G a₀)) *
        RegCascade.pull (regM Q (baseInit x) a₀) (homogeneousComponent r (centerA Q x)) := by
  have hU := upLimB_layB_eq_layU hMA hΔ hα hA
  have hclearA := (layered_taylor_clearing hMA hA hU).1
  have hfac : hatA Q d * G a₀ = hatA Q a₀ * G d := by rw [hfacA d, hfacA a₀]; ring
  have he := congrArg (taylor (baseInit x)) hfac
  rw [map_mul, map_mul, hclearA d, hclearA a₀] at he
  have htr := transfer_of_series_cross _ hF0 _ hF1 (fun i ↦ taylor (baseInit x) (G i))
    (chartMu Q (baseInit x)) (fun i ↦ eval (baseInit x) (G i))
    ((eval x (allDegA Q)) ^ 4) (pow_ne_zero 4 hA)
    (fun i ↦ constantCoeff_taylor _ _) (constantCoeff_chartMu hMA x) hr a₀ d he
  have hγC : (C (eval (baseInit x) (G a₀)) : MvPolynomial (Vertex 5) K) ≠ 0 := fun hz ↦
    hγa₀ (by simpa only [eval_C, map_zero] using congrArg (eval (0 : Vertex 5 → K)) hz)
  apply mul_left_cancel₀ hγC
  rw [htr, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ hγa₀]

private theorem transSubmoduleNE_closed [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hF0 : ∀ i r, PowerSeries.constantCoeff (regF Q (baseInit x) (upperPoint Q x) i r) = 0)
    (hF1 : ∀ i r, PowerSeries.coeff 1 (regF Q (baseInit x) (upperPoint Q x) i r) =
      linForm (regM Q (baseInit x) i r))
    {D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : ∀ i, hatA Q i = G i * D)
    {r : ℕ} (hr : centerA Q x ∈ idealOfVars (Fin 15) K ^ r)
    (a₀ : Fin 5) (sources : Finset (Fin 5))
    (honto : Function.Surjective (RegCascade.act (regM Q (baseInit x) a₀)))
    (hγa₀ : eval (baseInit x) (G a₀) ≠ 0)
    (hSrc : ∀ j ∈ sources, eval (baseInit x) (G j) ≠ 0) :
    ∀ j ∈ sources, ∀ n : Vertex 5 → K,
      RegCascade.act (regM Q (baseInit x) j) n ∈ transSubmoduleNE (homogeneousComponent r (centerA Q x)) →
      RegCascade.act (regM Q (baseInit x) a₀) n ∈ transSubmoduleNE (homogeneousComponent r (centerA Q x)) := by
  set L := homogeneousComponent r (centerA Q x)
  have htr (d : Fin 5) (m : Vertex 5 → K) :
      eval (RegCascade.act (regM Q (baseInit x) d) m) L =
        (eval (baseInit x) (G d) / eval (baseInit x) (G a₀)) *
          eval (RegCascade.act (regM Q (baseInit x) a₀) m) L := by
    have h1 := congrArg (eval m) (transfer_at_anchor hMA hΔ hα hA hF0 hF1 hfacA hγa₀ hr d)
    simpa only [RegCascade.eval_pull, map_mul, eval_C] using h1
  have hact_lin (d : Fin 5) (c : K) (m n : Vertex 5 → K) :
      RegCascade.act (regM Q (baseInit x) d) (m + c • n) =
        RegCascade.act (regM Q (baseInit x) d) m + c • RegCascade.act (regM Q (baseInit x) d) n := by
    funext s
    simp only [RegCascade.act, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; apply Finset.sum_congr rfl; intro v _; ring
  intro j hj n hn c y
  obtain ⟨m, rfl⟩ := honto y
  have hej : eval (baseInit x) (G j) / eval (baseInit x) (G a₀) ≠ 0 :=
    div_ne_zero (hSrc j hj) hγa₀
  rw [← hact_lin]
  apply mul_left_cancel₀ hej
  rw [← htr j (m + c • n), ← htr j m, hact_lin]
  exact hn c (RegCascade.act (regM Q (baseInit x) j) m)

/-- **Arbitrary-anchor VAN-surjectivity kill**: if `a₀` is onto with `G a₀ ≠ 0`, `sources` have
`G j ≠ 0`, `G b = 0`, every `U ∈ W` lies in `span {w 0, ..., w (k-1)}`, and `w ∘ J_b` is
surjective onto `K^k`, then `False`. -/
theorem sing1_false_of_van_surj [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    {D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : ∀ i, hatA Q i = G i * D)
    (a₀ : Fin 5) (sources : Finset (Fin 5))
    (honto : S03Onto ν a₀) (hγa₀ : eval (baseInit x) (G a₀) ≠ 0)
    (hSrc : ∀ j ∈ sources, eval (baseInit x) (G j) ≠ 0)
    {b : Fin 5} (hb : eval (baseInit x) (G b) = 0)
    {k : ℕ} (w : Fin k → Fin 15 → K)
    (hclos : ∀ W : Set (Fin 15 → K), DualClosed a₀ sources ν W →
      ∀ U ∈ W, ∃ c : Fin k → K, U = ∑ i : Fin k, c i • w i)
    (hsurj : ∀ y : Fin 15 → K, ∃ u : Fin 26 → K,
      ∀ i : Fin k, s03Pair (w i) ν b u = ∑ r : Fin 15, w i r * y r) :
    False := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  obtain ⟨hcop, -, hB0, -, -, hF0, hF1, -⟩ := sing_reg_setup h hα hA
  have hAne := ne_zero_of_isRelPrime_of_eval_zero hcop hB0
  obtain ⟨r, hr, hL, -⟩ := exists_order hAne
  set L := homogeneousComponent r (centerA Q x)
  have hT_cl := transSubmoduleNE_closed hMA h.hΔ hα hA hF0 hF1 hfacA hr a₀ sources
    (regM_onto hG honto) hγa₀ hSrc
  obtain ⟨W, hW1, hW2⟩ := reg_closure_dual hG {a₀} sources (transSubmoduleNE L)
    (fun i hi j hj n hn ↦ by have hi' : i = a₀ := Finset.mem_singleton.mp hi; subst hi'; exact hT_cl j hj n hn)
  have hW1' : DualClosed a₀ sources ν W := fun j hj u hu ↦ hW1 a₀ (by simp) j hj u hu
  have htr_b (u : Fin 26 → K) : eval (tauMat (fun _ ↦ ν) b *ᵥ u) L = 0 := by
    have h1 := transfer_at_anchor hMA h.hΔ hα hA hF0 hF1 hfacA hγa₀ hr b
    rw [hb, zero_div, map_zero, zero_mul] at h1
    have h2 := congrArg (eval (embedV5 u)) h1
    rw [RegCascade.eval_pull, regM_embedV5_ne hG, map_zero] at h2
    exact h2
  apply hL
  apply MvPolynomial.funext
  intro y
  rw [map_zero]
  obtain ⟨u, hu⟩ := hsurj y
  let t : Fin 15 → K := y - tauMat (fun _ ↦ ν) b *ᵥ u
  have ht_mem : t ∈ transSubmoduleNE L := by
    refine hW2 t fun U hU ↦ ?_
    obtain ⟨c, rfl⟩ := hclos W hW1' U hU
    have hsum : ∑ s : Fin 15, (∑ i : Fin k, c i • w i) s * t s =
        ∑ i : Fin k, c i * (∑ s : Fin 15, w i s * t s) := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    rw [hsum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi0 : ∑ s : Fin 15, w i s * t s = 0 := by
      have hsub : ∑ s : Fin 15, w i s * (y s - (tauMat (fun _ ↦ ν) b *ᵥ u) s) =
          (∑ s : Fin 15, w i s * y s) - s03Pair (w i) ν b u := by
        rw [s03Pair_eq_dot, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ by ring
      change ∑ s : Fin 15, w i s * (y s - (tauMat (fun _ ↦ ν) b *ᵥ u) s) = 0
      rw [hsub, hu i, sub_self]
    rw [hi0, mul_zero]
  have hy_eq : y = tauMat (fun _ ↦ ν) b *ᵥ u + (1 : K) • t := by
    funext s; simp [t]
  rw [hy_eq, ht_mem 1 (tauMat (fun _ ↦ ν) b *ᵥ u), htr_b u]

/-- **Pure-ring `CLOSED-MA` lemma (15 lines)**: a nonzero multiaffine polynomial `L ∈ K[Fin 15]`
cannot vanish on two non-proportional hyperplanes `ker u`, `ker v` whose supports share a variable
`k`. -/
theorem closed_ma_false [Infinite K] {L : MvPolynomial (Fin 15) K}
    (hL : L ≠ 0) (hLma : ∀ s, L.degreeOf s ≤ 1)
    (u v : Fin 15 → K)
    (hu : ∀ y : Fin 15 → K, (∑ s, u s * y s = 0) → eval y L = 0)
    (hv : ∀ y : Fin 15 → K, (∑ s, v s * y s = 0) → eval y L = 0)
    (k j : Fin 15) (huk : u k ≠ 0) (hvk : v k ≠ 0) (hnp : u j * v k ≠ u k * v j) :
    False := by
  set a0 := killVarBT k L
  set a1 := pderiv k L
  have hsplit : L = a0 + X k * a1 := eq_killVarBT_add_X_mul_pderiv (hLma k)
  have hfactor (w : Fin 15 → K) (hwk : w k ≠ 0)
      (hw : ∀ y : Fin 15 → K, (∑ s, w s * y s = 0) → eval y L = 0) :
      C (w k) * L = linForm w * a1 := by
    apply MvPolynomial.funext
    intro y
    let y' : Fin 15 → K :=
      update y k (-(∑ s ∈ Finset.univ.erase k, w s * y s) / w k)
    have hwy' : ∑ s, w s * y' s = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      have her : ∑ s ∈ Finset.univ.erase k, w s * y' s =
          ∑ s ∈ Finset.univ.erase k, w s * y s :=
        Finset.sum_congr rfl fun s hs ↦ by simp [y', (Finset.mem_erase.mp hs).1]
      rw [her]
      simp only [y', update_self]
      field_simp [hwk]
      ring
    have hLy' : eval y' L = 0 := hw y' hwy'
    have ha0_eq : eval y' a0 = eval y a0 :=
      eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) (degreeOf_killVarBT_self k L)
        (fun s hs ↦ by simp [y', hs])
    have ha1_eq : eval y' a1 = eval y a1 :=
      eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) (degreeOf_pderiv_self_eq_zero_bt (hLma k))
        (fun s hs ↦ by simp [y', hs])
    rw [hsplit] at hLy'
    simp only [map_add, map_mul, eval_X, ha0_eq, ha1_eq, y', update_self] at hLy'
    have hwa0 : w k * eval y a0 = (∑ s ∈ Finset.univ.erase k, w s * y s) * eval y a1 := by
      have hm := congrArg (w k * ·) hLy'
      rw [mul_zero, mul_add] at hm
      have hc : w k * (-(∑ s ∈ Finset.univ.erase k, w s * y s) / w k * eval y a1) =
          -(∑ s ∈ Finset.univ.erase k, w s * y s) * eval y a1 := by
        field_simp [hwk]
      rw [hc] at hm
      linear_combination hm
    rw [map_mul, eval_C, map_mul, RegCascade.eval_linForm, hsplit, map_add, map_mul, eval_X,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
    linear_combination hwa0
  have hfu := hfactor u huk hu
  have hfv := hfactor v hvk hv
  have ha1_ne : a1 ≠ 0 := by
    intro h1
    rw [h1, mul_zero] at hfu
    have hCu : (C (u k) : MvPolynomial (Fin 15) K) ≠ 0 := fun h0 ↦
      huk (by simpa only [eval_C, map_zero] using congrArg (eval (0 : Fin 15 → K)) h0)
    exact hL ((mul_eq_zero.mp hfu).resolve_left hCu)
  have hlin : (C (v k) * linForm u - C (u k) * linForm v) * a1 = 0 := by
    linear_combination -C (v k) * hfu + C (u k) * hfv
  have hlin0 : C (v k) * linForm u - C (u k) * linForm v = 0 :=
    (mul_eq_zero.mp hlin).resolve_right ha1_ne
  have hej := congrArg (eval (Pi.single j (1 : K))) hlin0
  simp only [map_sub, map_mul, eval_C, RegCascade.eval_linForm, map_zero,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hej
  exact hnp (by linear_combination hej)

/-- **Arbitrary-anchor `CLOSED-MA` inside `W`**: if `a₀` is onto with `G a₀ ≠ 0`, `sources` have
`G j ≠ 0`, `G b₁ = G b₂ = 0`, every `U ∈ W` lies in `span {w 0, ..., w (k-1)}`, `w ∘ J_{b₁}` hits
every `y ∈ ker u`, `w ∘ J_{b₂}` hits every `y ∈ ker v`, and `u, v` are non-proportional sharing
coordinate `idx`, then `False`. -/
theorem sing1_false_of_van_ma [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    {D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : ∀ i, hatA Q i = G i * D)
    (a₀ : Fin 5) (sources : Finset (Fin 5))
    (honto : S03Onto ν a₀) (hγa₀ : eval (baseInit x) (G a₀) ≠ 0)
    (hSrc : ∀ j ∈ sources, eval (baseInit x) (G j) ≠ 0)
    {b₁ b₂ : Fin 5} (hb₁ : eval (baseInit x) (G b₁) = 0) (hb₂ : eval (baseInit x) (G b₂) = 0)
    {k : ℕ} (w : Fin k → Fin 15 → K)
    (hclos : ∀ W : Set (Fin 15 → K), DualClosed a₀ sources ν W →
      ∀ U ∈ W, ∃ c : Fin k → K, U = ∑ i : Fin k, c i • w i)
    (u v : Fin 15 → K)
    (hu : ∀ y : Fin 15 → K, (∑ s, u s * y s = 0) → ∃ z : Fin 26 → K,
      ∀ i : Fin k, s03Pair (w i) ν b₁ z = ∑ s : Fin 15, w i s * y s)
    (hv : ∀ y : Fin 15 → K, (∑ s, v s * y s = 0) → ∃ z : Fin 26 → K,
      ∀ i : Fin k, s03Pair (w i) ν b₂ z = ∑ s : Fin 15, w i s * y s)
    (idx jdx : Fin 15) (huk : u idx ≠ 0) (hvk : v idx ≠ 0)
    (hnp : u jdx * v idx ≠ u idx * v jdx) :
    False := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  obtain ⟨hcop, -, hB0, hAma, -, hF0, hF1, -⟩ := sing_reg_setup h hα hA
  have hAne := ne_zero_of_isRelPrime_of_eval_zero hcop hB0
  obtain ⟨r, hr, hL, -⟩ := exists_order hAne
  set L := homogeneousComponent r (centerA Q x)
  have hLma (s : Fin 15) : L.degreeOf s ≤ 1 := by
    apply (degreeOf_le_iff.mpr fun m hm ↦ ?_).trans (hAma s)
    rw [support_homogeneousComponent] at hm
    exact monomial_le_degreeOf s (Finset.mem_filter.mp hm).1
  have hT_cl := transSubmoduleNE_closed hMA h.hΔ hα hA hF0 hF1 hfacA hr a₀ sources
    (regM_onto hG honto) hγa₀ hSrc
  obtain ⟨W, hW1, hW2⟩ := reg_closure_dual hG {a₀} sources (transSubmoduleNE L)
    (fun i hi j hj n hn ↦ by have hi' : i = a₀ := Finset.mem_singleton.mp hi; subst hi'; exact hT_cl j hj n hn)
  have hW1' : DualClosed a₀ sources ν W := fun j hj z hz ↦ hW1 a₀ (by simp) j hj z hz
  have hker (b : Fin 5) (hb : eval (baseInit x) (G b) = 0) (f : Fin 15 → K)
      (hf : ∀ y : Fin 15 → K, (∑ s, f s * y s = 0) → ∃ z : Fin 26 → K,
        ∀ i : Fin k, s03Pair (w i) ν b z = ∑ s : Fin 15, w i s * y s) :
      ∀ y : Fin 15 → K, (∑ s, f s * y s = 0) → eval y L = 0 := by
    intro y hy
    obtain ⟨z, hz⟩ := hf y hy
    let t : Fin 15 → K := y - tauMat (fun _ ↦ ν) b *ᵥ z
    have ht_mem : t ∈ transSubmoduleNE L := by
      refine hW2 t fun U hU ↦ ?_
      obtain ⟨c, rfl⟩ := hclos W hW1' U hU
      have hsum : ∑ s : Fin 15, (∑ i : Fin k, c i • w i) s * t s =
          ∑ i : Fin k, c i * (∑ s : Fin 15, w i s * t s) := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hsum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hi0 : ∑ s : Fin 15, w i s * t s = 0 := by
        have hsub : ∑ s : Fin 15, w i s * (y s - (tauMat (fun _ ↦ ν) b *ᵥ z) s) =
            (∑ s : Fin 15, w i s * y s) - s03Pair (w i) ν b z := by
          rw [s03Pair_eq_dot, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s _ ↦ by ring
        change ∑ s : Fin 15, w i s * (y s - (tauMat (fun _ ↦ ν) b *ᵥ z) s) = 0
        rw [hsub, hz i, sub_self]
      rw [hi0, mul_zero]
    have htr_b : eval (tauMat (fun _ ↦ ν) b *ᵥ z) L = 0 := by
      have h1 := transfer_at_anchor hMA h.hΔ hα hA hF0 hF1 hfacA hγa₀ hr b
      rw [hb, zero_div, map_zero, zero_mul] at h1
      have h2 := congrArg (eval (embedV5 z)) h1
      rw [RegCascade.eval_pull, regM_embedV5_ne hG, map_zero] at h2
      exact h2
    have hy_eq : y = tauMat (fun _ ↦ ν) b *ᵥ z + (1 : K) • t := by
      funext s; simp [t]
    rw [hy_eq, ht_mem 1 (tauMat (fun _ ↦ ν) b *ᵥ z), htr_b]
  exact closed_ma_false hL hLma u v (hker b₁ hb₁ u hu) (hker b₂ hb₂ v hv) idx jdx huk hvk hnp

/-! ### Section 3: Uniform `g₁`-Row-Scaling Bridge (Normalizes `g₁ = 1` with `t = 1`) -/

/-- Scale the lag rows `11..14` by `g1`, leaving rows `0..10` unchanged (`s12RowSc g1 1`). -/
def lagRowSc (g1 : K) (r : Fin 15) : K :=
  if r.val < 11 then 1 else g1

theorem lagRowSc_ne_zero {g1 : K} (hg1 : g1 ≠ 0) (r : Fin 15) : lagRowSc g1 r ≠ 0 := by
  fin_cases r <;> simp [lagRowSc, hg1]

/-- Normalized gradient `ν / g1` (dividing all entries of `ν` by `g1`, with `ν 0 = 0`). -/
def normNu (g1 : K) (ν : Fin 15 → K) : Fin 15 → K := fun s ↦ ν s / g1

theorem s03Col_lagRowSc {g1 : K} (hg1 : g1 ≠ 0) (ν : Fin 15 → K)
    (U : Fin 15 → K) (d : Fin 5) (col : Fin 26) :
    s03Col U ν d col = s03Col (fun r ↦ lagRowSc g1 r * U r) (normNu g1 ν) d col := by
  simp only [s03Col]
  apply Finset.sum_congr rfl; intro r _
  by_cases hr : r.val < 11
  · simp only [lagRowSc, hr, ↓reduceIte, one_mul, tauMat, Matrix.of_apply, ↓reduceDIte]
  · simp only [lagRowSc, hr, ↓reduceIte, tauMat, Matrix.of_apply, ↓reduceDIte]
    cases h : tauW3Src (d.succAbove ⟨r.val - 11, by omega⟩) col with
    | none => simp
    | some s =>
      simp only [Option.elim_some, normNu]
      field_simp [hg1]

theorem s03Pair_lagRowSc {g1 : K} (hg1 : g1 ≠ 0) (ν : Fin 15 → K)
    (U : Fin 15 → K) (d : Fin 5) (x : Fin 26 → K) :
    s03Pair U ν d x = s03Pair (fun r ↦ lagRowSc g1 r * U r) (normNu g1 ν) d x := by
  simp only [s03Pair]
  apply Finset.sum_congr rfl; intro col _
  rw [s03Col_lagRowSc hg1]

theorem s03Onto_of_lagRowSc {g1 : K} (hg1 : g1 ≠ 0) {ν : Fin 15 → K} {d : Fin 5}
    (honto : S03Onto (normNu g1 ν) d) : S03Onto ν d := by
  intro U hU
  have h1 : ∀ col, s03Col (fun r ↦ lagRowSc g1 r * U r) (normNu g1 ν) d col = 0 := fun col ↦ by
    rw [← s03Col_lagRowSc hg1]; exact hU col
  have h2 := honto (fun r ↦ lagRowSc g1 r * U r) h1
  funext r
  have hr := congrFun h2 r
  exact (mul_eq_zero.mp hr).resolve_left (lagRowSc_ne_zero hg1 r)

theorem dualClosed_lagRowSc {g1 : K} (hg1 : g1 ≠ 0) {ν : Fin 15 → K}
    {a₀ : Fin 5} {sources : Finset (Fin 5)} {W : Set (Fin 15 → K)}
    (hW : DualClosed a₀ sources ν W) :
    DualClosed a₀ sources (normNu g1 ν) ((fun U r ↦ lagRowSc g1 r * U r) '' W) := by
  intro j hj x hx _ ⟨U, hU, hEq⟩
  subst hEq
  rw [← s03Pair_lagRowSc hg1]
  refine hW j hj x (fun U' hU' ↦ ?_) U hU
  rw [s03Pair_lagRowSc hg1]
  exact hx _ ⟨U', hU', rfl⟩

/-- `g₁`-scaled Theorem R consumer: check `S03Onto` and `DualClosed` at `normNu g1 ν` (`g₁ = 1`). -/
theorem sing1_reg_false_of_dualSpan_scaled [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    {g1 : K} (hg1 : g1 ≠ 0) {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    {N D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : ∀ i, hatA Q i = G i * D) (hfacB : ∀ i, hatB Q i = -G i * N)
    (a₀ : Fin 5) (sources : Finset (Fin 5)) (ha₀ : a₀ ∈ sources)
    (honto : S03Onto (normNu g1 ν) a₀)
    (hSrc : ∀ j ∈ sources, eval (baseInit x) (G j) ≠ 0)
    (lam' : Fin 15 → K)
    (hspan : ∀ W, DualClosed a₀ sources (normNu g1 ν) W → ∀ U ∈ W, ∃ t : K, U = t • lam') :
    False := by
  refine sing1_reg_false_of_dualSpan h hα hA hG hfacA hfacB a₀ sources ha₀
    (s03Onto_of_lagRowSc hg1 honto) hSrc (fun r ↦ lam' r / lagRowSc g1 r) fun W hW U hU ↦ ?_
  obtain ⟨t, ht⟩ := hspan _ (dualClosed_lagRowSc hg1 hW) _ ⟨U, hU, rfl⟩
  refine ⟨t, ?_⟩
  funext r
  have hr := congrFun ht r
  simp only [Pi.smul_apply, smul_eq_mul] at hr ⊢
  field_simp [lagRowSc_ne_zero hg1 r]
  linear_combination hr

/-- `g₁`-scaled VAN-surjectivity kill: check `S03Onto`, `DualClosed`, and `Wmat * J_b` at
`normNu g1 ν` (`g₁ = 1`). -/
theorem sing1_false_of_van_surj_scaled [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    {g1 : K} (hg1 : g1 ≠ 0) {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    {D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : ∀ i, hatA Q i = G i * D)
    (a₀ : Fin 5) (sources : Finset (Fin 5))
    (honto : S03Onto (normNu g1 ν) a₀) (hγa₀ : eval (baseInit x) (G a₀) ≠ 0)
    (hSrc : ∀ j ∈ sources, eval (baseInit x) (G j) ≠ 0)
    {b : Fin 5} (hb : eval (baseInit x) (G b) = 0)
    {k : ℕ} (w' : Fin k → Fin 15 → K)
    (hclos : ∀ W : Set (Fin 15 → K), DualClosed a₀ sources (normNu g1 ν) W →
      ∀ U ∈ W, ∃ c : Fin k → K, U = ∑ i : Fin k, c i • w' i)
    (hsurj : ∀ y : Fin 15 → K, ∃ u : Fin 26 → K,
      ∀ i : Fin k, s03Pair (w' i) (normNu g1 ν) b u = ∑ r : Fin 15, w' i r * y r) :
    False := by
  let w : Fin k → Fin 15 → K := fun i r ↦ w' i r / lagRowSc g1 r
  refine sing1_false_of_van_surj h hα hA hG hfacA a₀ sources
    (s03Onto_of_lagRowSc hg1 honto) hγa₀ hSrc hb w ?_ ?_
  · intro W hW U hU
    obtain ⟨c, hc⟩ := hclos _ (dualClosed_lagRowSc hg1 hW) _ ⟨U, hU, rfl⟩
    refine ⟨c, ?_⟩
    funext r
    have hr := congrFun hc r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w] at hr ⊢
    have hdiv : ∑ i : Fin k, c i * (w' i r / lagRowSc g1 r) =
        (∑ i : Fin k, c i * w' i r) / lagRowSc g1 r := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdiv, ← hr, mul_div_cancel_left₀ _ (lagRowSc_ne_zero hg1 r)]
  · intro y
    obtain ⟨u, hu⟩ := hsurj (fun r ↦ y r / lagRowSc g1 r)
    refine ⟨u, fun i ↦ ?_⟩
    rw [s03Pair_lagRowSc hg1]
    have hwi : (fun r ↦ lagRowSc g1 r * w i r) = w' i := by
      funext r; simp only [w, mul_div_cancel₀ _ (lagRowSc_ne_zero hg1 r)]
    rw [hwi, hu i]
    refine Finset.sum_congr rfl fun r _ ↦ by simp only [w]; ring

/-- `g₁`-scaled `CLOSED-MA` inside `W`: check `S03Onto`, `DualClosed`, and both hyperplane lifts
at `normNu g1 ν` (`g₁ = 1`). -/
theorem sing1_false_of_van_ma_scaled [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    {g1 : K} (hg1 : g1 ≠ 0) {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    {D : InitRing K} {G : Fin 5 → InitRing K}
    (hfacA : ∀ i, hatA Q i = G i * D)
    (a₀ : Fin 5) (sources : Finset (Fin 5))
    (honto : S03Onto (normNu g1 ν) a₀) (hγa₀ : eval (baseInit x) (G a₀) ≠ 0)
    (hSrc : ∀ j ∈ sources, eval (baseInit x) (G j) ≠ 0)
    {b₁ b₂ : Fin 5} (hb₁ : eval (baseInit x) (G b₁) = 0) (hb₂ : eval (baseInit x) (G b₂) = 0)
    {k : ℕ} (w' : Fin k → Fin 15 → K)
    (hclos : ∀ W : Set (Fin 15 → K), DualClosed a₀ sources (normNu g1 ν) W →
      ∀ U ∈ W, ∃ c : Fin k → K, U = ∑ i : Fin k, c i • w' i)
    (u' v' : Fin 15 → K)
    (hu : ∀ y : Fin 15 → K, (∑ s, u' s * y s = 0) → ∃ z : Fin 26 → K,
      ∀ i : Fin k, s03Pair (w' i) (normNu g1 ν) b₁ z = ∑ s : Fin 15, w' i s * y s)
    (hv : ∀ y : Fin 15 → K, (∑ s, v' s * y s = 0) → ∃ z : Fin 26 → K,
      ∀ i : Fin k, s03Pair (w' i) (normNu g1 ν) b₂ z = ∑ s : Fin 15, w' i s * y s)
    (idx jdx : Fin 15) (huk : u' idx ≠ 0) (hvk : v' idx ≠ 0)
    (hnp : u' jdx * v' idx ≠ u' idx * v' jdx) :
    False := by
  let w : Fin k → Fin 15 → K := fun i r ↦ w' i r / lagRowSc g1 r
  let u : Fin 15 → K := fun r ↦ u' r / lagRowSc g1 r
  let v : Fin 15 → K := fun r ↦ v' r / lagRowSc g1 r
  refine sing1_false_of_van_ma h hα hA hG hfacA a₀ sources
    (s03Onto_of_lagRowSc hg1 honto) hγa₀ hSrc hb₁ hb₂ w ?_ u v ?_ ?_ idx jdx
    (div_ne_zero huk (lagRowSc_ne_zero hg1 idx)) (div_ne_zero hvk (lagRowSc_ne_zero hg1 idx)) ?_
  · intro W hW U hU
    obtain ⟨c, hc⟩ := hclos _ (dualClosed_lagRowSc hg1 hW) _ ⟨U, hU, rfl⟩
    refine ⟨c, ?_⟩
    funext r
    have hr := congrFun hc r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w] at hr ⊢
    have hdiv : ∑ i : Fin k, c i * (w' i r / lagRowSc g1 r) =
        (∑ i : Fin k, c i * w' i r) / lagRowSc g1 r := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hdiv, ← hr, mul_div_cancel_left₀ _ (lagRowSc_ne_zero hg1 r)]
  · intro y hy
    have hy' : ∑ s, u' s * (y s / lagRowSc g1 s) = 0 := by
      simpa only [u, div_mul_eq_mul_div, mul_div_assoc] using hy
    obtain ⟨z, hz⟩ := hu (fun s ↦ y s / lagRowSc g1 s) hy'
    refine ⟨z, fun i ↦ ?_⟩
    rw [s03Pair_lagRowSc hg1]
    have hwi : (fun r ↦ lagRowSc g1 r * w i r) = w' i := by
      funext r; simp only [w, mul_div_cancel₀ _ (lagRowSc_ne_zero hg1 r)]
    rw [hwi, hz i]
    refine Finset.sum_congr rfl fun r _ ↦ by simp only [w]; ring
  · intro y hy
    have hy' : ∑ s, v' s * (y s / lagRowSc g1 s) = 0 := by
      simpa only [v, div_mul_eq_mul_div, mul_div_assoc] using hy
    obtain ⟨z, hz⟩ := hv (fun s ↦ y s / lagRowSc g1 s) hy'
    refine ⟨z, fun i ↦ ?_⟩
    rw [s03Pair_lagRowSc hg1]
    have hwi : (fun r ↦ lagRowSc g1 r * w i r) = w' i := by
      funext r; simp only [w, mul_div_cancel₀ _ (lagRowSc_ne_zero hg1 r)]
    rw [hwi, hz i]
    refine Finset.sum_congr rfl fun r _ ↦ by simp only [w]; ring
  · intro heq
    apply hnp
    have h1 : (u' jdx / lagRowSc g1 jdx) * (v' idx / lagRowSc g1 idx) =
        (u' idx / lagRowSc g1 idx) * (v' jdx / lagRowSc g1 jdx) := heq
    have hne1 := lagRowSc_ne_zero hg1 idx
    have hne2 := lagRowSc_ne_zero hg1 jdx
    field_simp [hne1, hne2] at h1
    exact h1

/-! ### Section 4: Uniform Helper-Face L3 Theorem (`pair : Fin 4`, `d ∉ {pair, pair+1}`) -/

/-- Nineteen orbit representatives for all four adjacent symmetric loci `Δ₀₁, Δ₁₂, Δ₂₃, Δ₃₄`. -/
def delta19Rep4 : Fin 4 → Fin 19 → Fin 26
  | 0 => ![0, 2, 3, 4, 5, 6, 10, 11, 12, 13, 14, 15, 16, 17, 18, 22, 23, 24, 25]
  | 1 => delta19Rep 0
  | 2 => delta19Rep 1
  | 3 => delta19Rep 2

/-- Orbit index map `Fin 26 → Fin 19` for all four adjacent symmetric loci. -/
def delta19Index4 : Fin 4 → Fin 26 → Fin 19
  | 0 => ![0, 1, 1, 2, 3, 4, 5, 6, 7, 8, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 15, 16, 17, 18]
  | 1 => delta19Index 0
  | 2 => delta19Index 1
  | 3 => delta19Index 2

private theorem delta19Rep4_index : ∀ (pair : Fin 4) (col : Fin 26),
    delta19Rep4 pair (delta19Index4 pair col) = deltaColumn pair col := by decide

/-- Direction-folding index `Vertex 5 → Fin 19` for all four adjacent pairs. -/
def geoDirIdx4 (pair : Fin 4) (S : Vertex 5) : Fin 19 :=
  delta19Index4 pair ((v5InitIdx S).getD 0)

private theorem geoDirIdx4_delta : ∀ (pair : Fin 4) (M : InitialVertex 4),
    geoDirIdx4 pair (deltaRep pair M).val = geoDirIdx4 pair M.val := by decide

/-- Direction-folding algebra map `K[Vertex 5] →ₐ[K] K[Fin 19]`. -/
def geoDirMap4 (pair : Fin 4) : MvPolynomial (Vertex 5) K →ₐ[K] MvPolynomial (Fin 19) K :=
  rename (geoDirIdx4 pair)

/-- Coefficientwise series folding map `Ser (Vertex 5) K →ₐ[K] Ser (Fin 19) K`. -/
def geoSer4 (pair : Fin 4) : Ser (Vertex 5) K →ₐ[K] Ser (Fin 19) K :=
  PowerSeries.mapAlgHom (geoDirMap4 pair)

private theorem coeff_geoSer4 (pair : Fin 4) (S : Ser (Vertex 5) K) (n : ℕ) :
    PowerSeries.coeff n (geoSer4 pair S) = geoDirMap4 pair (PowerSeries.coeff n S) := by
  simp [geoSer4, PowerSeries.mapAlgHom_apply, PowerSeries.coeff_map]

private theorem constantCoeff_geoSer4 (pair : Fin 4) (S : Ser (Vertex 5) K) :
    PowerSeries.constantCoeff (geoSer4 pair S) = geoDirMap4 pair (PowerSeries.constantCoeff S) := by
  simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using coeff_geoSer4 pair S 0

private theorem geoSer4_regPath_delta (x : Fin 4 → K) (pair : Fin 4) (M : InitialVertex 4) :
    geoSer4 pair (regPath (baseInit x) (deltaRep pair M)) =
      geoSer4 pair (regPath (baseInit x) M) := by
  have hb : baseInit x (deltaRep pair M) = baseInit x M := by
    have hh := eval_deltaMap_layered x pair (X M : InitRing K)
    simpa only [deltaMap, rename_X, eval_X] using hh
  simp [regPath, geoSer4, PowerSeries.mapAlgHom_apply, geoDirMap4, hb, geoDirIdx4_delta]

private theorem geoSer4_taylor_delta (x : Fin 4 → K) (pair : Fin 4) (P : InitRing K) :
    geoSer4 pair (taylor (baseInit x) (deltaMap pair P)) =
      geoSer4 pair (taylor (baseInit x) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [deltaMap, taylor]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p M hp =>
    simp only [map_mul, deltaMap, rename_X, taylor, aeval_X] at hp ⊢
    rw [geoSer4_regPath_delta, hp]

private theorem geoSer4_lower_pair [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0) (pair : Fin 4) :
    geoSer4 pair (regSB Q (baseInit x) pair.castSucc) =
        geoSer4 pair (regSB Q (baseInit x) pair.succ) ∧
      geoSer4 pair (regInv Q (baseInit x) pair.castSucc) =
        geoSer4 pair (regInv Q (baseInit x) pair.succ) := by
  have hSA : geoSer4 pair (regSA Q (baseInit x) pair.castSucc) =
      geoSer4 pair (regSA Q (baseInit x) pair.succ) := by
    calc geoSer4 pair (regSA Q (baseInit x) pair.castSucc)
        = geoSer4 pair (taylor (baseInit x) (lowerA4 (polyFn Q) pair.castSucc)) := by
            rw [taylor_lowerA hMA]
      _ = geoSer4 pair (taylor (baseInit x) (deltaMap pair (lowerA4 (polyFn Q) pair.castSucc))) :=
            (geoSer4_taylor_delta x pair _).symm
      _ = geoSer4 pair (taylor (baseInit x) (deltaMap pair (lowerA4 (polyFn Q) pair.succ))) := by
            rw [delta_lowerA_pair]
      _ = geoSer4 pair (taylor (baseInit x) (lowerA4 (polyFn Q) pair.succ)) :=
            geoSer4_taylor_delta x pair _
      _ = geoSer4 pair (regSA Q (baseInit x) pair.succ) := by rw [taylor_lowerA hMA]
  have hSB : geoSer4 pair (regSB Q (baseInit x) pair.castSucc) =
      geoSer4 pair (regSB Q (baseInit x) pair.succ) := by
    calc geoSer4 pair (regSB Q (baseInit x) pair.castSucc)
        = geoSer4 pair (taylor (baseInit x) (lowerB4 (polyFn Q) pair.castSucc)) := by
            rw [taylor_lowerB hMA]
      _ = geoSer4 pair (taylor (baseInit x) (deltaMap pair (lowerB4 (polyFn Q) pair.castSucc))) :=
            (geoSer4_taylor_delta x pair _).symm
      _ = geoSer4 pair (taylor (baseInit x) (deltaMap pair (lowerB4 (polyFn Q) pair.succ))) := by
            rw [delta_lowerB_pair]
      _ = geoSer4 pair (taylor (baseInit x) (lowerB4 (polyFn Q) pair.succ)) :=
            geoSer4_taylor_delta x pair _
      _ = geoSer4 pair (regSB Q (baseInit x) pair.succ) := by rw [taylor_lowerB hMA]
  have hreg (m : Fin 5) : eval (lower4 (baseInit x) m) (pderiv top4V Q) ≠ 0 := by
    rw [(eval_layB_A_B hMA x m).1]; exact hA
  have hc := congrArg (geoSer4 pair) (regInv_mul Q (baseInit x) pair.castSucc (hreg _))
  have hd := congrArg (geoSer4 pair) (regInv_mul Q (baseInit x) pair.succ (hreg _))
  simp only [map_mul, map_one] at hc hd
  rw [hSA] at hc
  refine ⟨hSB, ?_⟩
  linear_combination geoSer4 pair (regInv Q (baseInit x) pair.succ) * hc -
    geoSer4 pair (regInv Q (baseInit x) pair.castSucc) * hd

/-- Local adjacent-pair index inside helper face `d` induced by global swap `(pair, pair+1)`
(valid whenever `d ≠ pair.castSucc ∧ d ≠ pair.succ`). -/
def localSwap (pair : Fin 4) (d : Fin 5) : Fin 3 :=
  if h : pair.val + 1 < d.val then ⟨pair.val, by omega⟩ else ⟨pair.val - 1, by omega⟩

private def geoFaceRep4 (pair : Fin 4) (m : Fin 5) : Fin 5 :=
  if m = pair.succ then pair.castSucc else m

private def geoHelperUpperCode (pair : Fin 4) (d : Fin 5) (r : Fin 15) :
    Option (InitialVertex 4 ⊕ Fin 5) :=
  let S := Fin.insertNth d true (v4Low r)
  if h : weight S < 4 then some (Sum.inl (deltaRep pair ⟨S, h⟩))
  else if weight S = 4 then some (Sum.inr (geoFaceRep4 pair (missCoord S)))
  else none

private theorem geoHelperUpperCode_project :
    ∀ (pair : Fin 4) (d : Fin 5), d ≠ pair.castSucc → d ≠ pair.succ → ∀ r : Fin 15,
      geoHelperUpperCode pair d r =
        geoHelperUpperCode pair d
          (sigmaRows (localSwap pair d) (sigmaProject (localSwap pair d) r)) := by
  have hinj : Function.Injective (fun s : Option (InitialVertex 4 ⊕ Fin 5) ↦
      (s.map (Sum.elim some (fun _ ↦ none)),
        s.map (Sum.elim (fun _ ↦ none) some))) := by
    intro a b hab
    rcases a with _ | (a | a) <;> rcases b with _ | (b | b) <;> simp at hab ⊢
    · exact hab
    · exact hab
  intro pair d hd1 hd2 r
  apply hinj
  apply Prod.ext
  · revert pair d hd1 hd2 r; decide
  · revert pair d hd1 hd2 r; decide

/-- **Uniform Helper-Face L3 Theorem**: for ANY adjacent pair `pair : Fin 4` and ANY helper face
`d : Fin 5` outside `{pair.castSucc, pair.succ}`, an explicit symmetric 11-row right inverse of
`tauMat (fun _ ↦ ν) d` on `sigmaRows (localSwap pair d)` proves `deltaMap pair (hatA Q d) ≠ 0`. -/
theorem sing1_link_of_l3 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    {ν : Fin 15 → K} (pair : Fin 4) (d : Fin 5) (hd1 : d ≠ pair.castSucc) (hd2 : d ≠ pair.succ)
    (hGd : ∀ η, restrictV4 (tauUp Q (baseInit x) η d) = tauMat (fun _ ↦ ν) d *ᵥ restrictV5 η)
    (lift : (Fin 11 → K) → Fin 26 → K)
    (hlift_delta : ∀ w : Fin 11 → K, DeltaDirection pair (lift w))
    (hlift_img : ∀ (w : Fin 11 → K) (r : Fin 11),
      (tauMat (fun _ ↦ ν) d *ᵥ lift w) (sigmaRows (localSwap pair d) r) = w r) :
    deltaMap pair (hatA Q d) ≠ 0 := by
  let lp := localSwap pair d
  have hreg (m : Fin 5) : eval (lower4 (baseInit x) m) (pderiv top4V Q) ≠ 0 := by
    rw [(eval_layB_A_B hMA x m).1]; exact hA
  have hU := upLimB_layB_eq_layU hMA hΔ hα hA
  let F11 : Fin 11 → Ser (Fin 19) K :=
    fun r ↦ geoSer4 pair (regF Q (baseInit x) (upperPoint Q x) d (sigmaRows lp r))
  let M11 : Fin 11 → Fin 19 → K :=
    fun r j ↦ ∑ S : Vertex 5, regM Q (baseInit x) d (sigmaRows lp r) S *
      if geoDirIdx4 pair S = j then 1 else 0
  have hM_lin (r : Fin 11) :
      geoDirMap4 pair (linForm (regM Q (baseInit x) d (sigmaRows lp r))) = linForm (M11 r) := by
    apply MvPolynomial.funext; intro w
    rw [geoDirMap4, eval_rename, RegCascade.eval_linForm, RegCascade.eval_linForm]
    simp only [M11, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ by simp [Function.comp_apply, mul_ite, ite_mul]
  have hM_act (w : Fin 19 → K) (r : Fin 11) :
      RegCascade.act M11 w r =
        RegCascade.act (regM Q (baseInit x) d) (fun S ↦ w (geoDirIdx4 pair S)) (sigmaRows lp r) := by
    have he := congrArg (eval w) (hM_lin r)
    simpa only [geoDirMap4, eval_rename, RegCascade.eval_linForm, RegCascade.act,
      Function.comp_apply] using he.symm
  have hF0 (r : Fin 11) : PowerSeries.constantCoeff (F11 r) = 0 := by
    rw [show F11 r = _ from rfl, constantCoeff_geoSer4, constantCoeff_regF hreg hU, map_zero]
  have hF1 (r : Fin 11) : PowerSeries.coeff 1 (F11 r) = linForm (M11 r) := by
    rw [show F11 r = _ from rfl, coeff_geoSer4, coeff_one_regF hreg, hM_lin]
  have hcode (r : Fin 15) :
      geoSer4 pair (regUpSer Q (baseInit x) d (v4Low r)) =
        (geoHelperUpperCode pair d r).elim 0 (Sum.elim
          (fun M ↦ geoSer4 pair (regPath (baseInit x) M))
          (fun m ↦ -geoSer4 pair (regSB Q (baseInit x) m) *
            geoSer4 pair (regInv Q (baseInit x) m))) := by
    unfold regUpSer geoHelperUpperCode
    dsimp only
    split_ifs with hw hw4
    · simp only [Option.elim_some, Sum.elim_inl]
      exact (geoSer4_regPath_delta x pair _).symm
    · simp only [map_mul, map_neg, Option.elim_some, Sum.elim_inr, geoFaceRep4]
      split_ifs with hm
      · obtain ⟨hSB, hInv⟩ := geoSer4_lower_pair hMA hA pair
        rw [hm, hSB, hInv]
      · rfl
    · simp
  have hF_img (r : Fin 15) :
      geoSer4 pair (regF Q (baseInit x) (upperPoint Q x) d r) = F11 (sigmaProject lp r) := by
    change geoSer4 pair (regUpSer Q (baseInit x) d (v4Low r) -
        PowerSeries.C (C (upperPoint Q x (v4Low r)))) =
      geoSer4 pair (regUpSer Q (baseInit x) d (v4Low (sigmaRows lp (sigmaProject lp r))) -
        PowerSeries.C (C (upperPoint Q x (v4Low (sigmaRows lp (sigmaProject lp r))))))
    rw [map_sub, map_sub, hcode, hcode, geoHelperUpperCode_project pair d hd1 hd2 r,
      geo_upperPoint_project]
  have hF_aeval (P : MvPolynomial (Fin 15) K) :
      geoSer4 pair (aeval (regF Q (baseInit x) (upperPoint Q x) d) P) =
        aeval F11 (rename (sigmaProject lp) P) := by
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p r ih => simp only [map_mul, aeval_X, rename_X, ih, hF_img]
  have hM_onto : Function.Surjective (RegCascade.act M11) := by
    intro w
    let z : Fin 19 → K := fun j ↦ lift w (delta19Rep4 pair j)
    have hz : restrictV5 (fun S ↦ z (geoDirIdx4 pair S)) = lift w := by
      funext col
      simp only [restrictV5, z, geoDirIdx4, v5InitIdx_v5Init, Option.getD_some, delta19Rep4_index]
      exact hlift_delta w col
    refine ⟨z, ?_⟩
    funext r
    rw [hM_act]
    have hh := hGd (fun S ↦ z (geoDirIdx4 pair S))
    rw [hz] at hh
    have he := congrFun (act_regM Q (baseInit x) d (fun S ↦ z (geoDirIdx4 pair S))) (sigmaRows lp r)
    rw [hh] at he
    exact he.trans (hlift_img w r)
  let μ := geoSer4 pair (chartMu Q (baseInit x) d)
  have hμ : μ ≠ 0 := by
    intro hz
    have he := congrArg PowerSeries.constantCoeff hz
    change PowerSeries.constantCoeff (geoSer4 pair (chartMu Q (baseInit x) d)) = 0 at he
    rw [constantCoeff_geoSer4, constantCoeff_chartMu hMA] at he
    have he' := congrArg (eval (0 : Fin 19 → K)) he
    have hzA : eval x (allDegA Q) ^ 4 = 0 := by
      simpa only [geoDirMap4, rename_C, eval_C, map_zero] using he'
    exact pow_ne_zero 4 hA hzA
  apply cleared_nonzero_of_onto
    ((geoSer4 pair).toRingHom.comp (taylor (baseInit x)).toRingHom)
    (deltaMap pair (hatA Q d)) μ hμ F11 hF0 M11 hF1 hM_onto (geoSigmaA_ne_zero hMA hA lp)
  change geoSer4 pair (taylor (baseInit x) (deltaMap pair (hatA Q d))) = _
  rw [geoSer4_taylor_delta, (layered_taylor_clearing hMA hA hU).1 d, map_mul, hF_aeval]
  rfl

/-- `g₁`-scaled helper-face L3 theorem: supply the symmetric 11-row right inverse at `normNu g1 ν`. -/
theorem sing1_link_of_l3_scaled [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    {g1 : K} (hg1 : g1 ≠ 0) {ν : Fin 15 → K}
    (pair : Fin 4) (d : Fin 5) (hd1 : d ≠ pair.castSucc) (hd2 : d ≠ pair.succ)
    (hGd : ∀ η, restrictV4 (tauUp Q (baseInit x) η d) = tauMat (fun _ ↦ ν) d *ᵥ restrictV5 η)
    (lift' : (Fin 11 → K) → Fin 26 → K)
    (hlift'_delta : ∀ w : Fin 11 → K, DeltaDirection pair (lift' w))
    (hlift'_img : ∀ (w : Fin 11 → K) (r : Fin 11),
      (tauMat (fun _ ↦ normNu g1 ν) d *ᵥ lift' w) (sigmaRows (localSwap pair d) r) = w r) :
    deltaMap pair (hatA Q d) ≠ 0 := by
  let lp := localSwap pair d
  let lift : (Fin 11 → K) → Fin 26 → K :=
    fun w ↦ lift' (fun r ↦ w r / lagRowSc g1 (sigmaRows lp r))
  refine sing1_link_of_l3 hMA hΔ hα hA pair d hd1 hd2 hGd lift
    (fun w ↦ hlift'_delta _) fun w r ↦ ?_
  let e : Fin 15 → K := Pi.single (sigmaRows lp r) (1 : K)
  have hs := s03Pair_lagRowSc hg1 ν e d (lift w)
  rw [s03Pair_eq_dot, s03Pair_eq_dot] at hs
  have h1 : (tauMat (fun _ ↦ ν) d *ᵥ lift w) (sigmaRows lp r) =
      lagRowSc g1 (sigmaRows lp r) *
        (tauMat (fun _ ↦ normNu g1 ν) d *ᵥ lift w) (sigmaRows lp r) := by
    have hL : ∑ s : Fin 15, e s * (tauMat (fun _ ↦ ν) d *ᵥ lift w) s =
        (tauMat (fun _ ↦ ν) d *ᵥ lift w) (sigmaRows lp r) := by
      simp [e, Pi.single_apply]
    have hR : ∑ s : Fin 15, (lagRowSc g1 s * e s) *
        (tauMat (fun _ ↦ normNu g1 ν) d *ᵥ lift w) s =
        lagRowSc g1 (sigmaRows lp r) *
          (tauMat (fun _ ↦ normNu g1 ν) d *ᵥ lift w) (sigmaRows lp r) := by
      rw [Finset.sum_eq_single (sigmaRows lp r)]
      · simp [e]
      · intro s _ hs'; simp [e, Pi.single_eq_of_ne hs']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [← hL, ← hR]; exact hs
  rw [h1, hlift'_img, mul_div_cancel₀ _ (lagRowSc_ne_zero hg1 _)]

/-- `g₁`-scaled L1 link theorem for `pair = 1` (`Δ₁₂`). -/
theorem sing1_link12_of_rank14_scaled [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    {g1 : K} (hg1 : g1 ≠ 0) {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (baseInit x) η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    (d : Fin 5) (k : Fin 15)
    (lift' : (Fin 14 → K) → Fin 26 → K)
    (hlift'_delta : ∀ w : Fin 14 → K, DeltaDirection 1 (lift' w))
    (hlift'_img : ∀ (w : Fin 14 → K) (i : Fin 14),
      (tauMat (fun _ ↦ normNu g1 ν) d *ᵥ lift' w) (k.succAbove i) = w i) :
    deltaMap 1 (hatA Q d) ≠ 0 ∨ deltaMap 1 (hatB Q d) ≠ 0 := by
  let lift : (Fin 14 → K) → Fin 26 → K :=
    fun w ↦ lift' (fun i ↦ w i / lagRowSc g1 (k.succAbove i))
  refine s12_link_of_rank14_delta h hα hA hG 0 d k lift (fun w ↦ hlift'_delta _) fun w i ↦ ?_
  let e : Fin 15 → K := Pi.single (k.succAbove i) (1 : K)
  have hs := s03Pair_lagRowSc hg1 ν e d (lift w)
  rw [s03Pair_eq_dot, s03Pair_eq_dot] at hs
  have h1 : (tauMat (fun _ ↦ ν) d *ᵥ lift w) (k.succAbove i) =
      lagRowSc g1 (k.succAbove i) *
        (tauMat (fun _ ↦ normNu g1 ν) d *ᵥ lift w) (k.succAbove i) := by
    have hL : ∑ s : Fin 15, e s * (tauMat (fun _ ↦ ν) d *ᵥ lift w) s =
        (tauMat (fun _ ↦ ν) d *ᵥ lift w) (k.succAbove i) := by
      simp [e, Pi.single_apply]
    have hR : ∑ s : Fin 15, (lagRowSc g1 s * e s) *
        (tauMat (fun _ ↦ normNu g1 ν) d *ᵥ lift w) s =
        lagRowSc g1 (k.succAbove i) *
          (tauMat (fun _ ↦ normNu g1 ν) d *ᵥ lift w) (k.succAbove i) := by
      rw [Finset.sum_eq_single (k.succAbove i)]
      · simp [e]
      · intro s _ hs'; simp [e, Pi.single_eq_of_ne hs']
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [← hL, ← hR]; exact hs
  rw [h1, hlift'_img, mul_div_cancel₀ _ (lagRowSc_ne_zero hg1 _)]

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing1DomNE
