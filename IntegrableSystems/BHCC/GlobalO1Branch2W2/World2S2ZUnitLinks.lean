/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03RegMain
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-!
# E2: cleared factors, symmetric restrictions, and transfer at arbitrary order

Source-inspected draft; Lean has deliberately not been run.
The algebraic statements below have proofs without placeholders. This is a PARTIAL
implementation of E2: the four-pivot local coprimality chart and the geometric
nonvanishing certificates L2/L3 are NOT constructed here. In particular the explicit
hypotheses of `usable_all_of_links` are not asserted to follow from `SingData`.
See DESIGN.md for the exact outstanding obligations.
-/

set_option maxHeartbeats 1600000

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.UnitLinks

open MvPolynomial IntegrableSystems.Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.RegCascade

variable {K : Type*} [Field K]

/-- The existing 26-variable initial-value ring. -/
abbrev InitRing (K : Type*) [Field K] := MvPolynomial (InitialVertex 4) K

/-- Cleared slope, reusing the project's Boolean homogenization. -/
abbrev hatA (Q : MvPolynomial (Vertex 4) K) (c : Fin 5) : InitRing K :=
  upperA4 (polyFn Q) c

/-- Cleared constant term, with the sign convention `T = -hatB / hatA`. -/
abbrev hatB (Q : MvPolynomial (Vertex 4) K) (c : Fin 5) : InitRing K :=
  upperB4 (polyFn Q) c

/-- Original five-cube consistency gives the polynomial cross identity directly. -/
theorem cleared_cross [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hC : Consistent5 (polyFn Q)) (c d : Fin 5) :
    hatA Q c * hatB Q d = hatA Q d * hatB Q c := by
  have h := sub_eq_zero.mp (crossPoly4_eq_zero_of_consistent5
    (multiAffine4_polyFn hMA) hC c d)
  change upperB4 (polyFn Q) c * upperA4 (polyFn Q) d =
    upperB4 (polyFn Q) d * upperA4 (polyFn Q) c at h
  linear_combination -h

section Reduction

variable {R ι : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

/-- A common reduced pair for a cross-compatible family. A zero numerator is allowed. -/
theorem exists_reduced_family (A B : ι → R) (c0 : ι) (hA0 : A c0 ≠ 0)
    (hcross : ∀ c d, A c * B d = A d * B c) :
    ∃ (N D : R) (G : ι → R), D ≠ 0 ∧ IsRelPrime N D ∧
      (∀ c, A c = G c * D) ∧ (∀ c, B c = -G c * N) := by
  classical
  let _ : GCDMonoid R := UniqueFactorizationMonoid.toGCDMonoid R
  obtain ⟨D, N, hD, hN, hrel⟩ := extract_gcd (A c0) (-B c0)
  set H := gcd (A c0) (-B c0) with hH
  change A c0 = H * D at hD
  change -B c0 = H * N at hN
  have hH0 : H ≠ 0 := fun hz ↦ hA0 (by rw [hD, hz, zero_mul])
  have hD0 : D ≠ 0 := fun hz ↦ hA0 (by rw [hD, hz, mul_zero])
  have hND : IsRelPrime N D := (gcd_isUnit_iff_isRelPrime.mp hrel).symm
  have hex : ∀ c, ∃ g, A c = g * D ∧ B c = -g * N := by
    intro c
    have hratio : A c * N = D * (-B c) := by
      apply mul_left_cancel₀ hH0
      linear_combination -(hcross c c0) - A c * hN - B c * hD
    have hdiv : D ∣ A c := hND.symm.dvd_of_dvd_mul_right ⟨-B c, hratio⟩
    obtain ⟨g, hg⟩ := hdiv
    refine ⟨g, by rw [hg, mul_comm], ?_⟩
    apply mul_left_cancel₀ hD0
    linear_combination hratio - N * hg
  choose G hG using hex
  exact ⟨N, D, G, hD0, hND, fun c ↦ (hG c).1, fun c ↦ (hG c).2⟩

/-- All cleared pencils obey the same factor identity, independently of their order. -/
theorem pencil_factor_cross {A B G : ι → R} {N D : R}
    (hA : ∀ c, A c = G c * D) (hB : ∀ c, B c = -G c * N)
    (s t : R) (c d : ι) :
    (s * A d + t * B d) * G c = (s * A c + t * B c) * G d := by
  rw [hA d, hB d, hA c, hB c]
  ring

end Reduction

/-- For a BHCC candidate, every cleared slope is nonzero; no pointwise upper regularity
is asserted here. -/
theorem hatA_ne_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hI : Irreducible Q) (ht : top4V ∈ Q.vars) (c : Fin 5) :
    hatA Q c ≠ 0 := upperA4_ne_zero_of_irreducible_top hMA hI ht c

/-- Reduced factorization in the actual 26-variable UFD. -/
theorem cleared_reduced [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hC : Consistent5 (polyFn Q)) (hA0 : hatA Q 0 ≠ 0) :
    ∃ (N D : InitRing K) (G : Fin 5 → InitRing K), D ≠ 0 ∧ IsRelPrime N D ∧
      (∀ c, hatA Q c = G c * D) ∧ (∀ c, hatB Q c = -G c * N) :=
  exists_reduced_family (hatA Q) (hatB Q) 0 hA0 (cleared_cross hMA hC)

/-! ## Symmetric-locus restriction: all index checks are finite computations -/

/-- Adjacent direction swap on the 5-cube. -/
def swapVertex (c : Fin 4) (v : Vertex 5) : Vertex 5 :=
  fun k ↦ v ((Equiv.swap c.castSucc c.succ) k)

/-- Choose one representative of the two-element orbit by moving a sole true bit right. -/
def deltaVertex (c : Fin 4) (v : Vertex 5) : Vertex 5 :=
  if v c.castSucc = true ∧ v c.succ = false then swapVertex c v else v

private theorem weight_deltaVertex :
    ∀ c : Fin 4, ∀ v : Vertex 5, weight (deltaVertex c v) = weight v := by decide

/-- Representative of an initial vertex on the symmetric locus. -/
def deltaRep (c : Fin 4) (M : InitialVertex 4) : InitialVertex 4 :=
  ⟨deltaVertex c M.1, by rw [weight_deltaVertex]; exact M.2⟩

/-- Polynomial restriction to `Delta_(c,c+1)`, represented in the same polynomial ring. -/
def deltaMap (c : Fin 4) : InitRing K →ₐ[K] InitRing K := rename (deltaRep c)

private def lowerCode (m : Fin 5) (v : Vertex 4) : Option (InitialVertex 4) :=
  if h : weight (Fin.insertNth m false v) < 4 then some ⟨_, h⟩ else none

private def faceRep (c : Fin 4) (m : Fin 5) : Fin 5 :=
  if m = c.succ then c.castSucc else m

private def upperCode (m : Fin 5) (v : Vertex 4) :
    Option (InitialVertex 4 ⊕ Fin 5) :=
  if h : weight (Fin.insertNth m true v) < 4 then some (Sum.inl ⟨_, h⟩)
  else if weight (Fin.insertNth m true v) = 4 then
    some (Sum.inr (missCoord (Fin.insertNth m true v))) else none

private theorem lowerCode_pair : ∀ c : Fin 4, ∀ v : Vertex 4,
    (lowerCode c.castSucc v).map (deltaRep c) =
      (lowerCode c.succ v).map (deltaRep c) := by decide

private theorem upperCode_pair : ∀ c : Fin 4, ∀ v : Vertex 4,
    (upperCode c.castSucc v).map (Sum.map (deltaRep c) (faceRep c)) =
      (upperCode c.succ v).map (Sum.map (deltaRep c) (faceRep c)) := by
  have hinj : Function.Injective (fun s : Option (InitialVertex 4 ⊕ Fin 5) ↦
      (s.map (Sum.elim some (fun _ ↦ none)),
        s.map (Sum.elim (fun _ ↦ none) some))) := by
    intro a b hab
    rcases a with _ | (a | a) <;> rcases b with _ | (b | b) <;> simpa using hab
  intro c v
  apply hinj
  apply Prod.ext
  · revert c v
    decide
  · revert c v
    decide

private theorem delta_lowerVec (c : Fin 4) (t : InitRing K) (m : Fin 5) (v : Vertex 4) :
    deltaMap c (lowerVec4 t m v) =
      ((lowerCode m v).map (deltaRep c)).elim (deltaMap c t) X := by
  unfold lowerVec4 lowerCode
  split_ifs <;> simp [deltaMap]

private theorem delta_lowerVec_pair (c : Fin 4) (t : InitRing K) (v : Vertex 4) :
    deltaMap c (lowerVec4 t c.castSucc v) =
      deltaMap c (lowerVec4 t c.succ v) := by
  rw [delta_lowerVec, delta_lowerVec, lowerCode_pair]

private theorem map_homog (φ : InitRing K →ₐ[K] InitRing K)
    (Q : (Vertex 4 → K) → K) (n d : Vertex 4 → InitRing K) :
    φ (homog4 Q n d) = homog4 Q (fun v ↦ φ (n v)) (fun v ↦ φ (d v)) := by
  have hC (t : K) : φ (C t) = C t := φ.commutes t
  simp only [homog4, map_sum, map_mul, map_prod, map_sub,
    MvPolynomial.algebraMap_eq, hC]

theorem delta_lowerB_pair (Q : (Vertex 4 → K) → K) (c : Fin 4) :
    deltaMap c (lowerB4 Q c.castSucc) = deltaMap c (lowerB4 Q c.succ) := by
  unfold lowerB4
  rw [map_homog, map_homog]
  congr 1
  funext v
  exact delta_lowerVec_pair c 0 v

theorem delta_lowerA_pair (Q : (Vertex 4 → K) → K) (c : Fin 4) :
    deltaMap c (lowerA4 Q c.castSucc) = deltaMap c (lowerA4 Q c.succ) := by
  have hh : deltaMap c (homog4 Q (lowerVec4 (1 : InitRing K) c.castSucc) 1) =
      deltaMap c (homog4 Q (lowerVec4 (1 : InitRing K) c.succ) 1) := by
    rw [map_homog, map_homog]
    congr 1
    funext v
    exact delta_lowerVec_pair c 1 v
  change deltaMap c (_ - lowerB4 Q c.castSucc) =
    deltaMap c (_ - lowerB4 Q c.succ)
  rw [map_sub, map_sub, hh, delta_lowerB_pair]

private theorem delta_lowerB_rep (Q : (Vertex 4 → K) → K) (c : Fin 4) (m : Fin 5) :
    deltaMap c (lowerB4 Q (faceRep c m)) = deltaMap c (lowerB4 Q m) := by
  unfold faceRep
  split_ifs with hm
  · subst m
    exact delta_lowerB_pair Q c
  · rfl

private theorem delta_lowerA_rep (Q : (Vertex 4 → K) → K) (c : Fin 4) (m : Fin 5) :
    deltaMap c (lowerA4 Q (faceRep c m)) = deltaMap c (lowerA4 Q m) := by
  unfold faceRep
  split_ifs with hm
  · subst m
    exact delta_lowerA_pair Q c
  · rfl

private theorem delta_upperN (Q : (Vertex 4 → K) → K) (c : Fin 4)
    (t : InitRing K) (m : Fin 5) (v : Vertex 4) :
    deltaMap c (upperN4 Q t m v) =
      ((upperCode m v).map (Sum.map (deltaRep c) (faceRep c))).elim (deltaMap c t)
        (Sum.elim X (fun k ↦ -deltaMap c (lowerB4 Q k))) := by
  unfold upperN4 upperCode
  split_ifs with hlt heq
  · simp [deltaMap]
  · rw [map_neg]
    change -deltaMap c (lowerB4 Q (missCoord (Fin.insertNth m true v))) =
      -deltaMap c (lowerB4 Q (faceRep c (missCoord (Fin.insertNth m true v))))
    exact congrArg Neg.neg (delta_lowerB_rep Q c (missCoord (Fin.insertNth m true v))).symm
  · rfl

private theorem delta_upperD (Q : (Vertex 4 → K) → K) (c : Fin 4)
    (t : InitRing K) (m : Fin 5) (v : Vertex 4) :
    deltaMap c (upperD4 Q t m v) =
      ((upperCode m v).map (Sum.map (deltaRep c) (faceRep c))).elim (deltaMap c t)
        (Sum.elim (fun _ ↦ 1) (fun k ↦ deltaMap c (lowerA4 Q k))) := by
  unfold upperD4 upperCode
  split_ifs with hlt heq
  · simp
  · change deltaMap c (lowerA4 Q (missCoord (Fin.insertNth m true v))) =
      deltaMap c (lowerA4 Q (faceRep c (missCoord (Fin.insertNth m true v))))
    exact (delta_lowerA_rep Q c (missCoord (Fin.insertNth m true v))).symm
  · rfl

/-- S1 for the cleared slopes. It uses no consistency or irreducibility assumption. -/
theorem delta_hatA (Q : MvPolynomial (Vertex 4) K) (c : Fin 4) :
    deltaMap c (hatA Q c.castSucc) = deltaMap c (hatA Q c.succ) := by
  unfold hatA upperA4
  rw [map_homog, map_homog]
  congr 1
  · funext v
    rw [delta_upperN, delta_upperN, upperCode_pair]
  · funext v
    rw [delta_upperD, delta_upperD, upperCode_pair]

/-- S1 for the cleared constants. -/
theorem delta_hatB (Q : MvPolynomial (Vertex 4) K) (c : Fin 4) :
    deltaMap c (hatB Q c.castSucc) = deltaMap c (hatB Q c.succ) := by
  unfold hatB upperB4
  rw [map_homog, map_homog]
  congr 1
  · funext v
    rw [delta_upperN, delta_upperN, upperCode_pair]
  · funext v
    rw [delta_upperD, delta_upperD, upperCode_pair]

/-- Every layered initial datum factors through each symmetric restriction. -/
theorem eval_deltaMap_layered (x : Fin 4 → K) (c : Fin 4) (P : InitRing K) :
    eval (layB (x 0) (x 1) (x 2) (x 3)) (deltaMap c P) =
      eval (layB (x 0) (x 1) (x 2) (x 3)) P := by
  rw [deltaMap, eval_rename]
  apply congrArg (fun y : InitialData 4 K ↦ MvPolynomial.eval y P)
  funext M
  have hw : weight (deltaRep c M).1 = weight M.1 := weight_deltaVertex c M.1
  simp only [Function.comp_apply, layB, w3PerturbInit]
  simp [hw]

section LinkAlgebra

variable {R S ι : Type*} [CommRing R] [CommRing S] [IsDomain S]

/-- LINK in any domain-valued restriction. Nonvanishing of a helper cleared numerator
excludes simultaneous vanishing of the reduced pair. -/
theorem link_of_nonzero (φ : R →+* S) {A B G : ι → R} {N D : R}
    (hA : ∀ c, A c = G c * D) (hB : ∀ c, B c = -G c * N) (c d : ι)
    (heA : φ (A c) = φ (A d)) (heB : φ (B c) = φ (B d))
    (hnv : ∃ k, φ (A k) ≠ 0 ∨ φ (B k) ≠ 0) : φ (G c) = φ (G d) := by
  obtain ⟨k, hk | hk⟩ := hnv
  · have hD : φ D ≠ 0 := fun hz ↦ hk (by rw [hA k, map_mul, hz, mul_zero])
    apply mul_right_cancel₀ hD
    simpa only [hA c, hA d, map_mul] using heA
  · have hN : φ N ≠ 0 := fun hz ↦ hk (by rw [hB k, map_mul, hz, mul_zero])
    have hh : -(φ (G c) * φ N) = -(φ (G d) * φ N) := by
      simpa only [hB c, hB d, map_mul, map_neg, neg_mul] using heB
    exact mul_right_cancel₀ hN (neg_injective hh)

end LinkAlgebra

/-- S at a layered point, from a helper numerator nonzero on the symmetric locus. -/
theorem gamma_link {Q : MvPolynomial (Vertex 4) K} {N D : InitRing K}
    {G : Fin 5 → InitRing K} (hA : ∀ c, hatA Q c = G c * D)
    (hB : ∀ c, hatB Q c = -G c * N) (x : Fin 4 → K) (c : Fin 4)
    (hnv : ∃ d, deltaMap c (hatA Q d) ≠ 0 ∨ deltaMap c (hatB Q d) ≠ 0) :
    eval (layB (x 0) (x 1) (x 2) (x 3)) (G c.castSucc) =
      eval (layB (x 0) (x 1) (x 2) (x 3)) (G c.succ) := by
  have hlink := link_of_nonzero (deltaMap c).toRingHom hA hB c.castSucc c.succ
    (delta_hatA Q c) (delta_hatB Q c) hnv
  have he := congrArg (eval (layB (x 0) (x 1) (x 2) (x 3))) hlink
  change eval _ (deltaMap c (G c.castSucc)) = eval _ (deltaMap c (G c.succ)) at he
  simpa only [eval_deltaMap_layered] using he

/-! ## Taylor transfer, valid at order zero as well -/

/-- Taylor substitution at the initial point, with the project's direction variables. -/
def taylor (y0 : InitialData 4 K) : InitRing K →ₐ[K] Ser (Vertex 5) K :=
  aeval (regPath y0)

/-- Constant coefficients are evaluation at the base point. -/
theorem constantCoeff_taylor (y0 : InitialData 4 K) (P : InitRing K) :
    PowerSeries.constantCoeff (taylor y0 P) = C (eval y0 P) := by
  change PowerSeries.constantCoeff (aeval (regPath y0) P) = C (eval y0 P)
  induction P using MvPolynomial.induction_on with
  | C a => simp [PowerSeries.algebraMap_apply, MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v ih =>
    simp only [map_mul, aeval_X, eval_X, ih]
    simp [regPath]

variable {σ τ ι : Type*} [Fintype σ] [Fintype τ]

/-- Extract degree `a` from the cleared-factor identity. No positivity or order-two
hypothesis is needed; no pullback is assumed nonzero. -/
theorem transfer_of_series_cross (F : ι → σ → Ser τ K)
    (hF0 : ∀ i v, PowerSeries.constantCoeff (F i v) = 0) (M : ι → σ → τ → K)
    (hF1 : ∀ i v, PowerSeries.coeff 1 (F i v) = linForm (M i v))
    (G μ : ι → Ser τ K) (γ : ι → K) (m0 : K) (hm0 : m0 ≠ 0)
    (hG0 : ∀ i, PowerSeries.constantCoeff (G i) = C (γ i))
    (hμ0 : ∀ i, PowerSeries.constantCoeff (μ i) = C m0)
    {P : MvPolynomial σ K} {a : ℕ} (hP : P ∈ idealOfVars σ K ^ a) (c d : ι)
    (hcr : μ d * aeval (F d) P * G c = μ c * aeval (F c) P * G d) :
    C (γ c) * RegCascade.pull (M d) (homogeneousComponent a P) =
      C (γ d) * RegCascade.pull (M c) (homogeneousComponent a P) := by
  obtain ⟨ρc, hρc, hρc0⟩ := aeval_ser_order (hF0 c) hP
  obtain ⟨ρd, hρd, hρd0⟩ := aeval_ser_order (hF0 d) hP
  rw [funext (hF1 c)] at hρc0
  rw [funext (hF1 d)] at hρd0
  change PowerSeries.constantCoeff ρc = RegCascade.pull (M c) _ at hρc0
  change PowerSeries.constantCoeff ρd = RegCascade.pull (M d) _ at hρd0
  rw [hρc, hρd] at hcr
  have hred : μ d * ρd * G c = μ c * ρc * G d := by
    apply mul_left_cancel₀ (pow_ne_zero a (PowerSeries.X_ne_zero :
      (PowerSeries.X : Ser τ K) ≠ 0))
    linear_combination hcr
  have he := congrArg PowerSeries.constantCoeff hred
  simp only [map_mul, hG0, hμ0, hρc0, hρd0] at he
  have hmC : (C m0 : MvPolynomial τ K) ≠ 0 := by
    intro hz
    have h := congrArg (eval (0 : τ → K)) hz
    exact hm0 (by simpa only [eval_C, map_zero] using h)
  apply mul_left_cancel₀ hmC
  linear_combination he

/-- Four adjacent links propagate the anchor value to all five faces. -/
theorem gamma_eq_zeroFace (γ : Fin 5 → K)
    (hlink : ∀ c : Fin 4, γ c.castSucc = γ c.succ) : ∀ i, γ i = γ 0 := by
  intro i
  have h01 : γ 0 = γ 1 := hlink 0
  have h12 : γ 1 = γ 2 := hlink 1
  have h23 : γ 2 = γ 3 := hlink 2
  have h34 : γ 3 = γ 4 := hlink 3
  fin_cases i
  · rfl
  · exact h01.symm
  · exact h12.symm.trans h01.symm
  · exact h23.symm.trans (h12.symm.trans h01.symm)
  · exact h34.symm.trans (h23.symm.trans (h12.symm.trans h01.symm))

private theorem pull_ne_zero_onto [DecidableEq σ] {M : σ → τ → K}
    (honto : Function.Surjective (RegCascade.act M))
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

/-- U(b) plus the four links supplies exactly the usable-source hypothesis of Theorem R.
The unit at the anchor and the transfer identities remain explicit hypotheses. -/
theorem usable_all_of_links [DecidableEq σ] (M : Fin 5 → σ → τ → K)
    {L : MvPolynomial σ K} (hL : L ≠ 0) (honto : Function.Surjective (RegCascade.act (M 0)))
    (γ : Fin 5 → K) (hγ : γ 0 ≠ 0)
    (hlink : ∀ c : Fin 4, γ c.castSucc = γ c.succ)
    (hbridge : ∀ d, C (γ 0) * RegCascade.pull (M d) L = C (γ d) * RegCascade.pull (M 0) L) :
    ∀ i ∈ (Set.univ : Set (Fin 5)), RegCascade.pull (M i) L ≠ 0 := by
  have hγC : (C (γ 0) : MvPolynomial τ K) ≠ 0 := by
    intro hz
    have h := congrArg (eval (0 : τ → K)) hz
    exact hγ (by simpa only [eval_C, map_zero] using h)
  have h0 : RegCascade.pull (M 0) L ≠ 0 := pull_ne_zero_onto honto hL
  intro i _ hz
  have hi := hbridge i
  rw [gamma_eq_zeroFace γ hlink i, hz, mul_zero] at hi
  exact mul_ne_zero hγC h0 hi.symm

/-! ## The elementary four-pivot inverse, for an arbitrary face -/

/-- One lower equation, affine in its private vertex. -/
def pivotSolve (a b c d u : K) : K := -(b * u + d) / (a * u + c)

/-- Nonzero discriminant makes the inverse denominator nonzero at a regular source. -/
theorem pivot_inverse_den_ne_zero (a b c d u : K)
    (hlow : a * u + c ≠ 0) (hdet : b * c - a * d ≠ 0) :
    a * pivotSolve a b c d u + b ≠ 0 := by
  have hid : (a * pivotSolve a b c d u + b) * (a * u + c) = b * c - a * d := by
    unfold pivotSolve
    field_simp [hlow]
    ring
  intro hz
  rw [hz, zero_mul] at hid
  exact hdet hid.symm

/-- The affine equation is solved backwards by the same rational formula. -/
theorem pivot_right_inverse (a b c d z : K)
    (hz : a * z + b ≠ 0) (hdet : b * c - a * d ≠ 0) :
    a * (-(c * z + d) / (a * z + b)) + c ≠ 0 ∧
      pivotSolve a b c d (-(c * z + d) / (a * z + b)) = z := by
  have hid : (a * (-(c * z + d) / (a * z + b)) + c) * (a * z + b) =
      b * c - a * d := by
    field_simp [hz]
    ring
  have hnew : a * (-(c * z + d) / (a * z + b)) + c ≠ 0 := by
    intro hh
    rw [hh, zero_mul] at hid
    exact hdet hid.symm
  refine ⟨hnew, ?_⟩
  unfold pivotSolve
  apply (div_eq_iff hnew).mpr
  apply (mul_right_cancel₀ hz)
  have hf : (-(c * z + d) / (a * z + b)) * (a * z + b) = -(c * z + d) :=
    div_mul_cancel₀ _ hz
  linear_combination -(b + z * a) * hf

/-- Simultaneous inverse for four independent private vertices. The face index is arbitrary. -/
theorem four_pivot_right_inverse (face : Fin 5) (a b c d z : Fin 4 → K)
    (hz : ∀ q, a q * z q + b q ≠ 0) (hdet : ∀ q, b q * c q - a q * d q ≠ 0) :
    ∃ u : Fin 4 → K, (∀ q, a q * u q + c q ≠ 0) ∧
      (∀ q, pivotSolve (a q) (b q) (c q) (d q) (u q) = z q) := by
  refine ⟨fun q ↦ -(c q * z q + d q) / (a q * z q + b q), ?_, ?_⟩
  · intro q
    exact (pivot_right_inverse (a q) (b q) (c q) (d q) (z q) (hz q) (hdet q)).1
  · intro q
    exact (pivot_right_inverse (a q) (b q) (c q) (d q) (z q) (hz q) (hdet q)).2

/-- The index of `target` in the increasing complement of `missing`.
The diagonal value is immaterial and is never used by the predicates below. -/
def lagIndex (missing target : Fin 5) : Fin 4 :=
  if h : target.val < missing.val then ⟨target.val, by omega⟩
  else ⟨target.val - 1, by omega⟩

/-- The four lag conditions at an arbitrary anchor face. -/
def FourPrivate (g : Fin 4 → K) (face : Fin 5) : Prop :=
  ∀ m : Fin 5, m ≠ face → g (lagIndex m face) ≠ 0

/-- Face 0 uses lag 0 on each of its four lower companions, for any other gradient entries. -/
theorem fourPrivate_zero_of_g0 (g : Fin 4 → K) (hg0 : g 0 ≠ 0) : FourPrivate g 0 := by
  intro m hm
  fin_cases m <;> simp_all [lagIndex]

/-- The explicit combinatorial interface for L2. This is the hypothesis of L2,
not a proof of its geometric conclusion. -/
def L2Private (g : Fin 4 → K) (pair : Fin 4) : Prop :=
  ∃ d : Fin 5, d ≠ pair.castSucc ∧ d ≠ pair.succ ∧
    ∀ m : Fin 5, m ≠ pair.castSucc → m ≠ pair.succ → m ≠ d → g (lagIndex m d) ≠ 0

/-- The support `{0,2}` satisfies the four required L2 hypotheses. -/
theorem L2Private_all_of_g0_g2 (g : Fin 4 → K) (hg0 : g 0 ≠ 0) (hg2 : g 2 ≠ 0) :
    ∀ pair : Fin 4, L2Private g pair := by
  intro pair
  fin_cases pair
  · refine ⟨2, by decide, by decide, ?_⟩
    intro m hm0 hm1 hm2
    fin_cases m <;> simp_all [lagIndex]
  · refine ⟨0, by decide, by decide, ?_⟩
    intro m hm1 hm2 hm0
    fin_cases m <;> simp_all [lagIndex]
  · refine ⟨0, by decide, by decide, ?_⟩
    intro m hm2 hm3 hm0
    fin_cases m <;> simp_all [lagIndex]
  · refine ⟨0, by decide, by decide, ?_⟩
    intro m hm3 hm4 hm0
    fin_cases m <;> simp_all [lagIndex]

/-! ## Local chart and L3 algebra

The next statements isolate what the explicit private-vertex chart must prove.
They do not assert that a generic section, by itself, preserves coprimality.
-/

/-- A chart regular at the chosen point transfers coprimality to the common factor.
The chart's target coprimality is essential and remains an explicit input. -/
theorem unit_of_coprime_chart {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (atPoint : S →+* K) {A B G D N : R} {u A' B' : S}
    (hA : A = G * D) (hB : B = -G * N)
    (hchartA : φ A = u * A') (hchartB : φ B = u * B')
    (hu : IsUnit u) (hcop : IsRelPrime A' B') : atPoint (φ G) ≠ 0 := by
  have hGA : φ G ∣ u * A' := by
    rw [← hchartA, hA, map_mul]
    exact dvd_mul_right _ _
  have hGB : φ G ∣ u * B' := by
    rw [← hchartB, hB, map_mul, map_neg]
    exact ⟨-φ N, by ring⟩
  have hunit : IsUnit (φ G) := hcop (hu.dvd_mul_left.mp hGA) (hu.dvd_mul_left.mp hGB)
  exact isUnit_iff_ne_zero.mp (hunit.map atPoint)

/-- The algebraic part of L3: a nonzero target polynomial has nonzero cleared image
whenever the first-order restricted map is onto. The concrete `Delta -> Sigma`
map and its onto certificate must be provided by the caller. -/
theorem cleared_nonzero_of_onto [DecidableEq σ] {R : Type*} [CommRing R]
    (φ : R →+* Ser τ K) (H : R) (μ : Ser τ K) (hμ : μ ≠ 0)
    (F : σ → Ser τ K) (hF0 : ∀ v, PowerSeries.constantCoeff (F v) = 0)
    (M : σ → τ → K) (hF1 : ∀ v, PowerSeries.coeff 1 (F v) = linForm (M v))
    (honto : Function.Surjective (RegCascade.act M)) {P : MvPolynomial σ K} (hP : P ≠ 0)
    (hclear : φ H = μ * aeval F P) : H ≠ 0 := by
  obtain ⟨a, hPa, hLa, -⟩ := exists_order hP
  obtain ⟨ρ, hρ, hρ0⟩ := aeval_ser_order hF0 hPa
  rw [funext hF1] at hρ0
  change PowerSeries.constantCoeff ρ = RegCascade.pull M (homogeneousComponent a P) at hρ0
  have hρne : ρ ≠ 0 := by
    intro hz
    apply pull_ne_zero_onto honto hLa
    rw [← hρ0, hz, map_zero]
  have hane : aeval F P ≠ 0 := by
    rw [hρ]
    exact mul_ne_zero (pow_ne_zero a PowerSeries.X_ne_zero) hρne
  intro hz
  have he := hclear
  rw [hz, map_zero] at he
  exact mul_ne_zero hμ hane he.symm

/-! ## Explicit remaining interface to the concrete Sing closure

There is deliberately no constructor `PointData.of_singData` in this draft.
Constructing it is the unfinished part of E2, not an instance-search assumption.
-/

abbrev baseInit (x : Fin 4 → K) : InitialData 4 K := layB (x 0) (x 1) (x 2) (x 3)
abbrev upperPoint (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : Vertex 4 → K :=
  layU Q (x 0) (x 1) (x 2) (x 3)
abbrev centerA (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : MvPolynomial (Fin 15) K :=
  regPsi (upperPoint Q x) (pderiv top4V Q)
abbrev centerB (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : MvPolynomial (Fin 15) K :=
  regPsi (upperPoint Q x) (killVarBT top4V Q)

/-- The concrete output required from the local chart, Taylor clearing, and L2/L3.
This is an explicit extra hypothesis, not a result established from `SingData` here. -/
structure PointData (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) where
  N : InitRing K
  D : InitRing K
  G : Fin 5 → InitRing K
  μ : Fin 5 → Ser (Vertex 5) K
  m0 : K
  denominator_ne_zero : D ≠ 0
  reduced : IsRelPrime N D
  factorA : ∀ i, hatA Q i = G i * D
  factorB : ∀ i, hatB Q i = -G i * N
  scale_ne_zero : m0 ≠ 0
  scale_zero : ∀ i, PowerSeries.constantCoeff (μ i) = C m0
  anchor_unit : eval (baseInit x) (G 0) ≠ 0
  clearA : ∀ i, taylor (baseInit x) (hatA Q i) =
    μ i * aeval (regF Q (baseInit x) (upperPoint Q x) i) (centerA Q x)
  clearB : ∀ i, taylor (baseInit x) (hatB Q i) =
    μ i * aeval (regF Q (baseInit x) (upperPoint Q x) i) (centerB Q x)
  helper_nonzero : ∀ c : Fin 4, ∃ d : Fin 5,
    deltaMap c (hatA Q d) ≠ 0 ∨ deltaMap c (hatB Q d) ≠ 0

/-- A concrete cleared identity, combined with `PointData`, gives usability at every order. -/
theorem usable_of_pointData_clear {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (data : PointData Q x)
    (hF0 : ∀ i r, PowerSeries.constantCoeff (regF Q (baseInit x) (upperPoint Q x) i r) = 0)
    (hF1 : ∀ i r, PowerSeries.coeff 1 (regF Q (baseInit x) (upperPoint Q x) i r) =
      linForm (regM Q (baseInit x) i r))
    (honto : Function.Surjective (RegCascade.act (regM Q (baseInit x) 0)))
    (H : Fin 5 → InitRing K) (P : MvPolynomial (Fin 15) K)
    (hfactor : ∀ d, H d * data.G 0 = H 0 * data.G d)
    (hclear : ∀ i, taylor (baseInit x) (H i) =
      data.μ i * aeval (regF Q (baseInit x) (upperPoint Q x) i) P)
    {a : ℕ} (hPa : P ∈ idealOfVars (Fin 15) K ^ a)
    (hL : homogeneousComponent a P ≠ 0) :
    ∀ i ∈ (Set.univ : Set (Fin 5)),
      RegCascade.pull (regM Q (baseInit x) i) (homogeneousComponent a P) ≠ 0 := by
  let γ : Fin 5 → K := fun i ↦ eval (baseInit x) (data.G i)
  have hlink : ∀ c : Fin 4, γ c.castSucc = γ c.succ := fun c ↦
    gamma_link data.factorA data.factorB x c (data.helper_nonzero c)
  refine usable_all_of_links (regM Q (baseInit x)) hL honto γ data.anchor_unit hlink ?_
  intro d
  have hc := congrArg (taylor (baseInit x)) (hfactor d)
  rw [map_mul, map_mul, hclear d, hclear 0] at hc
  exact transfer_of_series_cross _ hF0 _ hF1
    (fun i ↦ taylor (baseInit x) (data.G i)) data.μ γ data.m0 data.scale_ne_zero
    (fun i ↦ constantCoeff_taylor _ _) data.scale_zero hPa 0 d hc

/-- Usability of the lowest form of A, including order zero. -/
theorem usableA_of_pointData {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (data : PointData Q x)
    (hF0 : ∀ i r, PowerSeries.constantCoeff (regF Q (baseInit x) (upperPoint Q x) i r) = 0)
    (hF1 : ∀ i r, PowerSeries.coeff 1 (regF Q (baseInit x) (upperPoint Q x) i r) =
      linForm (regM Q (baseInit x) i r))
    (honto : Function.Surjective (RegCascade.act (regM Q (baseInit x) 0))) {a : ℕ}
    (hAa : centerA Q x ∈ idealOfVars (Fin 15) K ^ a)
    (hL : homogeneousComponent a (centerA Q x) ≠ 0) :
    ∀ i ∈ (Set.univ : Set (Fin 5)),
      RegCascade.pull (regM Q (baseInit x) i) (homogeneousComponent a (centerA Q x)) ≠ 0 := by
  apply usable_of_pointData_clear data hF0 hF1 honto (hatA Q) (centerA Q x)
    (fun d ↦ by rw [data.factorA d, data.factorA 0]; ring) data.clearA hAa hL

/-- Usability of the lowest form of B, needed when B has smaller order than A. -/
theorem usableB_of_pointData {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (data : PointData Q x)
    (hF0 : ∀ i r, PowerSeries.constantCoeff (regF Q (baseInit x) (upperPoint Q x) i r) = 0)
    (hF1 : ∀ i r, PowerSeries.coeff 1 (regF Q (baseInit x) (upperPoint Q x) i r) =
      linForm (regM Q (baseInit x) i r))
    (honto : Function.Surjective (RegCascade.act (regM Q (baseInit x) 0))) {a : ℕ}
    (hBa : centerB Q x ∈ idealOfVars (Fin 15) K ^ a)
    (hL : homogeneousComponent a (centerB Q x) ≠ 0) :
    ∀ i ∈ (Set.univ : Set (Fin 5)),
      RegCascade.pull (regM Q (baseInit x) i) (homogeneousComponent a (centerB Q x)) ≠ 0 := by
  apply usable_of_pointData_clear data hF0 hF1 honto (hatB Q) (centerB Q x)
    (fun d ↦ by rw [data.factorB d, data.factorB 0]; ring) data.clearB hBa hL

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.UnitLinks
