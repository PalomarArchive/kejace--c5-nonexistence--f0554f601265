/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreAnchor
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12Type
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Sing `{1,2}` Core: Unconditional Anchor Data, Univariate Layer Solve, and Lemma 6

This module supplies the three geometric bridges for the `{1,2}` core under `VAN(12) ∧ VAN(23)`:

1. **Unconditional `LINK(34)` and `AnchorTwoData`**: `delta34_hatA2_ne_zero` transports
   `delta01_hatA2_ne_zero` along direction reversal `revDirPoly`, yielding `AnchorTwoData Q x`
   from `SingData Q` with no extra helper assumption (`anchor_two_data_of_singData`).
2. **Univariate layered solve `φ(x₃) = p(x₃) / q(x₃)`**: `corePhiData_of_core` extracts coprime
   univariate polynomials `p, q : Polynomial K` (`q ≠ 0`) with `allDegAlpha Q = d * q(x₃)` and
   `allDegBeta Q = -d * p(x₃)`, together with the exact derivative identity
   `(p' q - p q')(x₃) = (normG Q x 1 + normG Q x 2) * q(x₃)²`.
3. **Algebraic Lemma 6 from `DoubleVAN`**: purely from `deltaMap 1 (hatA/hatB) = 0` and
   `deltaMap 2 (hatA/hatB) = 0`, using private-variable Möbius elimination (`mobius_kill`) and
   `revDirPoly` symmetry:
   - `lemma6_sigma12_ratio`: `q(l₁) * B|_{Σ₁₂} + p(l₁) * A|_{Σ₁₂} = 0`;
   - `lemma6_sigma12_dvd`: `(q(w₂₃) l₀ - p(w₂₃)) * (q(w₀₂) l₃ - p(w₀₂))` divides both
     `A|_{Σ₁₂}` and `B|_{Σ₁₂}`;
   - `lemma6_sigma01_vanish` & `lemma6_sigma23_vanish`: vanishing on the two Lemma 6(4) graphs
     in `Σ₀₁` and `Σ₂₃`.
-/

@[expose] public section

set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core

open MvPolynomial IntegrableSystems.Cube
open Function hiding eval
open IntegrableSystems.BHCC IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV revVertex revDirPoly revVertex_lagW3
  pderiv_revDirPoly layerPoly_revDirPoly)
open IntegrableSystems.BHCC.GlobalO1 IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open UnitLinks

variable {K : Type*} [Field K]

/-! ### Section 1: Direction Reversal on `InitRing` and Unconditional `AnchorTwoData` -/

theorem weight_revVertex5 : ∀ v : Vertex 5, weight (revVertex v) = weight v := by decide

/-- Direction reversal on the 26 initial vertices of the 5-cube. -/
def revInitVertex (M : InitialVertex 4) : InitialVertex 4 :=
  ⟨revVertex M.1, by rw [weight_revVertex5]; exact M.2⟩

/-- Direction reversal automorphism on the 26-variable initial polynomial ring. -/
def revInitRing : InitRing K →ₐ[K] InitRing K := rename revInitVertex

private theorem revVertex_insertNth5 :
    ∀ (m : Fin 5) (b : Bool) (v : Vertex 4),
      revVertex (Fin.insertNth m b v) = Fin.insertNth m.rev b (revVertex v) := by decide

private theorem missCoord_revVertex5 :
    ∀ (u : Vertex 5), weight u = 4 → missCoord (revVertex u) = (missCoord u).rev := by decide

private theorem weight_revVertex4 : ∀ v : Vertex 4, weight (revVertex v) = weight v := by decide

private theorem revVertex_injective {n : ℕ} : Function.Injective (@revVertex n) :=
  Function.Involutive.injective OneStep.revVertex_involutive

private theorem revInitRing_homog4 {Q : MvPolynomial (Vertex 4) K}
    (n d : Vertex 4 → InitRing K) :
    revInitRing (homog4 (polyFn Q) n d) =
      homog4 (polyFn (revDirPoly Q)) (fun v ↦ revInitRing (n (revVertex v)))
        (fun v ↦ revInitRing (d (revVertex v))) := by
  have hC (a : K) : revInitRing (C a : InitRing K) = C a := revInitRing.commutes a
  simp only [homog4, map_sum, map_mul, map_prod, map_sub, MvPolynomial.algebraMap_eq, hC]
  refine Finset.sum_bij (fun (S : Finset (Vertex 4)) _ ↦ S.image revVertex)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro S1 _ S2 _ hEq
    ext v
    have hv := Finset.ext_iff.mp hEq (revVertex v)
    simp only [Finset.mem_image] at hv
    constructor
    · intro h1
      obtain ⟨u, hu, huv⟩ := hv.mp ⟨v, h1, rfl⟩
      exact (revVertex_injective huv) ▸ hu
    · intro h2
      obtain ⟨u, hu, huv⟩ := hv.mpr ⟨v, h2, rfl⟩
      exact (revVertex_injective huv) ▸ hu
  · intro T _
    refine ⟨T.image revVertex, Finset.mem_univ _, ?_⟩
    ext v
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨u, ⟨w, hw, rfl⟩, rfl⟩
      simpa [OneStep.revVertex_involutive] using hw
    · intro hv
      exact ⟨revVertex v, ⟨v, hv, rfl⟩, OneStep.revVertex_involutive v⟩
  · intro S _
    have hsub : polyFn Q (boolVec4 S) = polyFn (revDirPoly Q) (boolVec4 (S.image revVertex)) := by
      rw [OneStep.polyFn_revDirPoly]
      congr 1
      funext v
      unfold boolVec4
      by_cases hv : v ∈ S
      · have hmem : revVertex v ∈ S.image revVertex := Finset.mem_image.mpr ⟨v, hv, rfl⟩
        simp [hv, hmem]
      · have hnot : revVertex v ∉ S.image revVertex := by
          intro hm
          obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp hm
          exact hv ((revVertex_injective huv) ▸ hu)
        simp [hv, hnot]
    rw [hsub]
    congr 1
    congr 1
    · refine Finset.prod_bij (fun v _ ↦ revVertex v) ?_ ?_ ?_ ?_
      · intro v hv; exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
      · intro u _ v _ huv; exact revVertex_injective huv
      · intro u hu
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hu
        exact ⟨v, hv, rfl⟩
      · intro v _; simp [OneStep.revVertex_involutive]
    · refine Finset.prod_bij (fun v _ ↦ revVertex v) ?_ ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_compl] at hv ⊢
        intro hm
        obtain ⟨u, hu, huv⟩ := Finset.mem_image.mp hm
        exact hv ((revVertex_injective huv) ▸ hu)
      · intro u _ v _ huv; exact revVertex_injective huv
      · intro u hu
        simp only [Finset.mem_compl] at hu
        refine ⟨revVertex u, ?_, OneStep.revVertex_involutive u⟩
        simp only [Finset.mem_compl]
        intro hm
        exact hu (Finset.mem_image.mpr ⟨revVertex u, hm, OneStep.revVertex_involutive u⟩)
      · intro v _; simp [OneStep.revVertex_involutive]

private theorem revInitRing_lowerVec4 (t : InitRing K) (m : Fin 5) (v : Vertex 4) :
    revInitRing (lowerVec4 t m (revVertex v)) = lowerVec4 (revInitRing t) m.rev v := by
  unfold lowerVec4
  have hw : weight (Fin.insertNth m false (revVertex v)) = weight (Fin.insertNth m.rev false v) := by
    rw [← weight_revVertex5, revVertex_insertNth5, OneStep.revVertex_involutive]
  split_ifs with h1 h2
  · simp only [revInitRing, rename_X]
    congr 1
    apply Subtype.ext
    simpa [revInitVertex, OneStep.revVertex_involutive] using
      revVertex_insertNth5 m false (revVertex v)
  · omega
  · omega
  · rfl

theorem revInitRing_lowerB4 (Q : MvPolynomial (Vertex 4) K) (m : Fin 5) :
    revInitRing (lowerB4 (polyFn Q) m) = lowerB4 (polyFn (revDirPoly Q)) m.rev := by
  unfold lowerB4
  rw [revInitRing_homog4]
  have h1 : (fun v ↦ revInitRing (lowerVec4 (0 : InitRing K) m (revVertex v))) =
      lowerVec4 0 m.rev := funext fun v ↦ by simpa using revInitRing_lowerVec4 (0 : InitRing K) m v
  have h2 : (fun v : Vertex 4 ↦ revInitRing ((1 : Vertex 4 → InitRing K) (revVertex v))) = 1 :=
    funext fun _ ↦ map_one _
  rw [h1, h2]

private theorem revInitRing_neg_eq (x : InitRing K) :
    revInitRing (-x) = -revInitRing x :=
  map_neg revInitRing x

theorem revInitRing_lowerA4 (Q : MvPolynomial (Vertex 4) K) (m : Fin 5) :
    revInitRing (lowerA4 (polyFn Q) m) = lowerA4 (polyFn (revDirPoly Q)) m.rev := by
  unfold lowerA4
  rw [map_sub]
  refine congrArg₂ HSub.hSub ?_ (revInitRing_lowerB4 Q m)
  rw [revInitRing_homog4]
  have h1 : (fun v ↦ revInitRing (lowerVec4 (1 : InitRing K) m (revVertex v))) =
      lowerVec4 1 m.rev := funext fun v ↦ by simpa using revInitRing_lowerVec4 (1 : InitRing K) m v
  have h2 : (fun v : Vertex 4 ↦ revInitRing ((1 : Vertex 4 → InitRing K) (revVertex v))) = 1 :=
    funext fun _ ↦ map_one _
  rw [h1, h2]

private theorem revInitRing_upperN4 (Q : MvPolynomial (Vertex 4) K) (t : InitRing K)
    (c : Fin 5) (v : Vertex 4) :
    revInitRing (upperN4 (polyFn Q) t c (revVertex v)) =
      upperN4 (polyFn (revDirPoly Q)) (revInitRing t) c.rev v := by
  unfold upperN4
  have hw : weight (Fin.insertNth c true (revVertex v)) = weight (Fin.insertNth c.rev true v) := by
    rw [← weight_revVertex5, revVertex_insertNth5, OneStep.revVertex_involutive]
  rcases lt_trichotomy (weight (Fin.insertNth c true (revVertex v))) 4 with hlt | heq | hgt
  · have hlt' : weight (Fin.insertNth c.rev true v) < 4 := hw ▸ hlt
    simp only [hlt, hlt', dite_true, revInitRing, rename_X]
    congr 1
    apply Subtype.ext
    simpa [revInitVertex, OneStep.revVertex_involutive] using
      revVertex_insertNth5 c true (revVertex v)
  · have heq' : weight (Fin.insertNth c.rev true v) = 4 := hw ▸ heq
    have hnot : ¬ weight (Fin.insertNth c true (revVertex v)) < 4 := by omega
    have hnot' : ¬ weight (Fin.insertNth c.rev true v) < 4 := by omega
    rw [dif_neg hnot, if_pos heq, dif_neg hnot', if_pos heq', revInitRing_neg_eq]
    refine congrArg Neg.neg ?_
    rw [revInitRing_lowerB4]
    have hm := missCoord_revVertex5 (Fin.insertNth c true (revVertex v)) heq
    rw [revVertex_insertNth5, OneStep.revVertex_involutive] at hm
    rw [← hm]
  · have hnot : ¬ weight (Fin.insertNth c true (revVertex v)) < 4 := by omega
    have hnot' : ¬ weight (Fin.insertNth c.rev true v) < 4 := by omega
    have hne : weight (Fin.insertNth c true (revVertex v)) ≠ 4 := by omega
    have hne' : weight (Fin.insertNth c.rev true v) ≠ 4 := by omega
    rw [dif_neg hnot, if_neg hne, dif_neg hnot', if_neg hne']

private theorem revInitRing_upperD4 (Q : MvPolynomial (Vertex 4) K) (t : InitRing K)
    (c : Fin 5) (v : Vertex 4) :
    revInitRing (upperD4 (polyFn Q) t c (revVertex v)) =
      upperD4 (polyFn (revDirPoly Q)) (revInitRing t) c.rev v := by
  unfold upperD4
  have hw : weight (Fin.insertNth c true (revVertex v)) = weight (Fin.insertNth c.rev true v) := by
    rw [← weight_revVertex5, revVertex_insertNth5, OneStep.revVertex_involutive]
  rcases lt_trichotomy (weight (Fin.insertNth c true (revVertex v))) 4 with hlt | heq | hgt
  · have hlt' : weight (Fin.insertNth c.rev true v) < 4 := hw ▸ hlt
    simp [hlt, hlt']
  · have heq' : weight (Fin.insertNth c.rev true v) = 4 := hw ▸ heq
    have hnot : ¬ weight (Fin.insertNth c true (revVertex v)) < 4 := by omega
    have hnot' : ¬ weight (Fin.insertNth c.rev true v) < 4 := by omega
    rw [if_neg hnot, if_pos heq, if_neg hnot', if_pos heq', revInitRing_lowerA4]
    have hm := missCoord_revVertex5 (Fin.insertNth c true (revVertex v)) heq
    rw [revVertex_insertNth5, OneStep.revVertex_involutive] at hm
    rw [← hm]
  · have hnot : ¬ weight (Fin.insertNth c true (revVertex v)) < 4 := by omega
    have hnot' : ¬ weight (Fin.insertNth c.rev true v) < 4 := by omega
    have hne : weight (Fin.insertNth c true (revVertex v)) ≠ 4 := by omega
    have hne' : weight (Fin.insertNth c.rev true v) ≠ 4 := by omega
    rw [if_neg hnot, if_neg hne, if_neg hnot', if_neg hne']

theorem revInitRing_hatA (Q : MvPolynomial (Vertex 4) K) (c : Fin 5) :
    revInitRing (hatA Q c) = hatA (revDirPoly Q) c.rev := by
  unfold hatA upperA4
  rw [revInitRing_homog4]
  have h1 : (fun v ↦ revInitRing (upperN4 (polyFn Q) 1 c (revVertex v))) =
      upperN4 (polyFn (revDirPoly Q)) 1 c.rev :=
    funext fun v ↦ by simpa using revInitRing_upperN4 Q 1 c v
  have h2 : (fun v ↦ revInitRing (upperD4 (polyFn Q) 0 c (revVertex v))) =
      upperD4 (polyFn (revDirPoly Q)) 0 c.rev :=
    funext fun v ↦ by simpa using revInitRing_upperD4 Q 0 c v
  rw [h1, h2]

theorem revInitRing_hatB (Q : MvPolynomial (Vertex 4) K) (c : Fin 5) :
    revInitRing (hatB Q c) = hatB (revDirPoly Q) c.rev := by
  unfold hatB upperB4
  rw [revInitRing_homog4]
  have h1 : (fun v ↦ revInitRing (upperN4 (polyFn Q) 0 c (revVertex v))) =
      upperN4 (polyFn (revDirPoly Q)) 0 c.rev :=
    funext fun v ↦ by simpa using revInitRing_upperN4 Q 0 c v
  have h2 : (fun v ↦ revInitRing (upperD4 (polyFn Q) 1 c (revVertex v))) =
      upperD4 (polyFn (revDirPoly Q)) 1 c.rev :=
    funext fun v ↦ by simpa using revInitRing_upperD4 Q 1 c v
  rw [h1, h2]

private theorem deltaRep_rev_comp :
    ∀ (c : Fin 4) (M : InitialVertex 4),
      deltaRep c.rev (revInitVertex (deltaRep c M)) = deltaRep c.rev (revInitVertex M) := by
  decide

theorem deltaMap_revInitRing_deltaMap (c : Fin 4) (P : InitRing K) :
    deltaMap c.rev (revInitRing (deltaMap c P)) = deltaMap c.rev (revInitRing P) := by
  simp only [deltaMap, revInitRing, rename_rename]
  exact congrArg (fun f ↦ rename f P) (funext (deltaRep_rev_comp c))

theorem deltaMap_revInitRing_eq_zero_iff (c : Fin 4) (P : InitRing K) :
    deltaMap c.rev (revInitRing P) = 0 ↔ deltaMap c P = 0 := by
  constructor
  · intro h
    have h1 := congrArg (fun R ↦ deltaMap c.rev.rev (revInitRing R)) h
    rw [map_zero, map_zero, deltaMap_revInitRing_deltaMap] at h1
    have hinv : revInitRing (revInitRing P) = P := by
      simp only [revInitRing, rename_rename]
      have hid : revInitVertex ∘ revInitVertex = id := by decide
      rw [hid, rename_id]
      rfl
    rwa [Fin.rev_rev, hinv] at h1
  · intro h
    rw [← deltaMap_revInitRing_deltaMap c P, h, map_zero, map_zero]

private theorem normG_revDirPoly {Q : MvPolynomial (Vertex 4) K} {x : Fin 4 → K}
    (q : Fin 4) : normG (revDirPoly Q) x q = normG Q x q.rev := by
  unfold normG
  rw [allDegA_revDirPoly, pderiv_revDirPoly, OneStep.eval_revDirPoly, revVertex_lagW3]
  have hsp : (fun v ↦ splitProfX (revDirPoly Q) x (revVertex v)) = splitProfX Q x := by
    funext v
    rw [splitProfX_eq_weightFin5, splitProfX_eq_weightFin5]
    dsimp only
    have hw : weightFin5 (revVertex v) = weightFin5 v := Fin.ext (weight_revVertex4 v)
    have hx4 : x4Val (revDirPoly Q) x = x4Val Q x := by
      simp only [x4Val, allDegAlpha_revDirPoly, allDegBeta_revDirPoly]
    rw [hw, hx4]
  rw [hsp]

/-- Unconditional `LINK(34)` helper on face 2, by `revDirPoly` transport of `delta01_hatA2_ne_zero`. -/
theorem delta34_hatA2_ne_zero [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) : deltaMap 3 (hatA Q 2) ≠ 0 := by
  have hα' : eval (midTriple x) (allDegAlpha (revDirPoly Q)) ≠ 0 := by
    rwa [allDegAlpha_revDirPoly]
  have hA' : eval x (allDegA (revDirPoly Q)) ≠ 0 := by
    rwa [allDegA_revDirPoly]
  have hg2' : normG (revDirPoly Q) x 2 ≠ 0 := by
    rw [normG_revDirPoly]
    exact hg1
  have h0 := delta01_hatA2_ne_zero (singData_revDirPoly h) hα' hA' hg2'
  intro h3
  apply h0
  have hrev : hatA (revDirPoly Q) 2 = revInitRing (hatA Q 2) := by
    simpa using (revInitRing_hatA Q 2).symm
  rw [hrev]
  exact (deltaMap_revInitRing_eq_zero_iff 3 (hatA Q 2)).mpr h3

/-- Unconditional construction of `AnchorTwoData Q x` from `SingData Q` and `g1, g2 ≠ 0`. -/
theorem anchor_two_data_of_singData [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg1 : normG Q x 1 ≠ 0) (hg2 : normG Q x 2 ≠ 0) :
    Nonempty (AnchorTwoData Q x) :=
  anchor_two_data_of_helper34 h hα hA hg1 hg2
    ⟨2, Or.inl (delta34_hatA2_ne_zero h hα hA hg1)⟩

/-! ### Section 2: Univariate Layered Solve `φ(x₃) = p(x₃) / q(x₃)` on the Core -/

private theorem eval_poly_eval₂_X {σ : Type*} (f : σ → K) (v : σ) (g : Polynomial K) :
    eval f (g.eval₂ (C : K →+* MvPolynomial σ K) (X v)) = g.eval (f v) := by
  induction g using Polynomial.induction_on' with
  | add a b ha hb => simp [Polynomial.eval₂_add, ha, hb]
  | monomial n a => simp [Polynomial.eval₂_monomial]

private theorem eval_eq_of_vars_eq {σ : Type*} [DecidableEq σ] {f g : σ → K}
    {P : MvPolynomial σ K} (h : ∀ v ∈ P.vars, f v = g v) :
    eval f P = eval g P := by
  rw [P.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp only [eval_monomial]
  congr 1
  refine Finset.prod_congr rfl fun v hv ↦ ?_
  have hpos : m v ≠ 0 := Finsupp.mem_support_iff.mp hv
  have hvP : v ∈ P.vars := by
    rw [mem_vars_iff_degreeOf_ne_zero]
    exact Nat.ne_of_gt (lt_of_lt_of_le (Nat.pos_of_ne_zero hpos) (monomial_le_degreeOf v hm))
  dsimp only
  rw [h v hvP]

private theorem pderiv_layerPoly_eq_sum (Q : MvPolynomial (Vertex 4) K) (k : Fin 5) :
    pderiv k (layerPoly Q) =
      ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = k),
        allDegLayerGrad Q v := by
  classical
  induction Q using MvPolynomial.induction_on with
  | C a =>
    simp [layerPoly, allDegLayerGrad]
  | add f g hf hg =>
    simp only [map_add, layerPoly, allDegLayerGrad] at hf hg ⊢
    rw [hf, hg, ← Finset.sum_add_distrib]
  | mul_X f w ih =>
    simp only [layerPoly, map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul,
      allDegLayerGrad] at ih ⊢
    rw [ih]
    have hR : (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = k),
        (rename weightFin5) (f * @Pi.single (Vertex 4) (fun _ ↦ MvPolynomial (Vertex 4) K) _ _ v 1 w +
          X w * (pderiv v) f)) =
        (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = k),
          (rename weightFin5) f * (rename weightFin5) (@Pi.single (Vertex 4) (fun _ ↦ MvPolynomial (Vertex 4) K) _ _ v 1 w)) +
        X (weightFin5 w) * ∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = k),
          (rename weightFin5) ((pderiv v) f) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ by simp [map_add, map_mul]
    rw [hR]
    congr 1
    by_cases hwk : weightFin5 w = k
    · rw [hwk, Pi.single_eq_same, Finset.sum_eq_single w]
      · simp
      · intro v _ hvw
        have h1 : @Pi.single (Vertex 4) (fun _ ↦ MvPolynomial (Vertex 4) K) _ _ v 1 w = 0 :=
          Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Vertex 4) K) (Ne.symm hvw) 1
        simp [h1]
      · intro hw; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hwk⟩) hw
    · have h0 : @Pi.single (Fin 5) (fun _ ↦ MvPolynomial (Fin 5) K) _ _ k 1 (weightFin5 w) = 0 :=
        Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Fin 5) K) hwk 1
      rw [h0, mul_zero]
      symm
      apply Finset.sum_eq_zero
      intro v hv
      have hvw : w ≠ v := fun h ↦ hwk (h ▸ (Finset.mem_filter.mp hv).2)
      have h1 : @Pi.single (Vertex 4) (fun _ ↦ MvPolynomial (Vertex 4) K) _ _ v 1 w = 0 :=
        Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Vertex 4) K) hvw 1
      simp [h1]

private theorem filter_weightFin5_one :
    Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 1) =
      {singV 0, singV 1, singV 2, singV 3} := by decide

private theorem filter_weightFin5_two :
    Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 2) =
      {w2V 0, w2V 1, w2V 2, w2V 3, w2V 4, w2V 5} := by decide

private theorem filter_weightFin5_three :
    Finset.univ.filter (fun v : Vertex 4 ↦ weightFin5 v = 3) =
      {lagW3 0, lagW3 1, lagW3 2, lagW3 3} := by decide

private theorem pderiv_rename_midToFin5 (i : Fin 3) (G : MvPolynomial (Fin 3) K) :
    pderiv (midToFin5 i) (rename midToFin5 G) = rename midToFin5 (pderiv i G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f j ih =>
    simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, smul_eq_mul, ih]
    by_cases hij : j = i
    · subst hij; simp
    · have hne : midToFin5 j ≠ midToFin5 i := by
        intro h
        exact hij (by fin_cases i <;> fin_cases j <;> simp_all [midToFin5])
      simp [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne hne]

private theorem pderiv_layerPoly_mid {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (i : Fin 3) :
    pderiv (midToFin5 i) (layerPoly Q) =
      rename midToFin5 (pderiv i (allDegAlpha Q)) * X 0 * X 4 +
      rename midToFin5 (pderiv i (allDegBeta Q)) * X 0 +
      rename midToFin5 (pderiv i (allDegGamma Q)) * X 4 +
      rename midToFin5 (pderiv i (allDegDelta Q)) := by
  rw [layerPoly_eq_allDegDecomp hMA]
  have hne0 : (0 : Fin 5) ≠ midToFin5 i := by fin_cases i <;> decide
  have hne4 : (4 : Fin 5) ≠ midToFin5 i := by fin_cases i <;> decide
  simp only [map_add, Derivation.leibniz, pderiv_X, smul_eq_mul,
    Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne4, pderiv_rename_midToFin5]
  ring

private theorem eval_pderiv_layerPoly_mid_splitProfX {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (i : Fin 3) :
    eval ![x 0, x 1, x 2, x 3, x4Val Q x] (pderiv (midToFin5 i) (layerPoly Q)) *
        eval (midTriple x) (allDegAlpha Q) ^ 2 =
      eval (midTriple x) (allDegAlpha Q * pderiv i (allDegBeta Q) -
        allDegBeta Q * pderiv i (allDegAlpha Q)) * eval x (allDegA Q) := by
  have hd : pderiv i (allDegDisc Q) = 0 := by rw [hΔ, map_zero]
  have hdisc_eval := congrArg (eval (midTriple x)) hΔ
  have hd_eval := congrArg (eval (midTriple x)) hd
  simp only [allDegDisc, map_sub, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
    map_zero] at hdisc_eval hd_eval
  have hA : eval x (allDegA Q) =
      eval (midTriple x) (allDegAlpha Q) * x 0 + eval (midTriple x) (allDegGamma Q) := by
    have hs : (x ∘ Fin.succ) = midTriple x := funext fun j ↦ by fin_cases j <;> rfl
    simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]
  have hmid5 : ((![x 0, x 1, x 2, x 3, x4Val Q x] : Fin 5 → K) ∘ midToFin5) = midTriple x := by
    funext j; fin_cases j <;> rfl
  have hvec0 : (![x 0, x 1, x 2, x 3, x4Val Q x] : Fin 5 → K) 0 = x 0 := rfl
  have hvec4 : (![x 0, x 1, x 2, x 3, x4Val Q x] : Fin 5 → K) 4 = x4Val Q x := rfl
  rw [pderiv_layerPoly_mid hMA i]
  simp only [map_add, map_mul, map_sub, eval_rename, eval_X]
  rw [hmid5, hvec0, hvec4, hA]
  simp only [x4Val]
  set α := eval (midTriple x) (allDegAlpha Q)
  set β := eval (midTriple x) (allDegBeta Q)
  set γ := eval (midTriple x) (allDegGamma Q)
  set α' := eval (midTriple x) (pderiv i (allDegAlpha Q))
  set β' := eval (midTriple x) (pderiv i (allDegBeta Q))
  set γ' := eval (midTriple x) (pderiv i (allDegGamma Q))
  set δ' := eval (midTriple x) (pderiv i (allDegDelta Q))
  have hclear' : (-β / α) * α = -β := div_mul_cancel₀ _ hα
  have hkey : α * (α * δ' - β * γ') = γ * (α * β' - β * α') := by
    linear_combination α * hd_eval - α' * hdisc_eval
  have hstep :
      (α' * x 0 * (-β / α) + β' * x 0 + γ' * (-β / α) + δ') * α ^ 2 =
        (α * β' - β * α') * (α * x 0) + α * (α * δ' - β * γ') := by
    linear_combination (α' * x 0 + γ') * α * hclear'
  rw [hstep, hkey]
  ring

private theorem sum_normC_eq_wronskian {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0) :
    eval (midTriple x) (allDegAlpha Q * pderiv 0 (allDegBeta Q) -
      allDegBeta Q * pderiv 0 (allDegAlpha Q)) =
      -(∑ p : Fin 4, normC Q x p) * eval (midTriple x) (allDegAlpha Q) ^ 2 := by
  have h1 := eval_pderiv_layerPoly_mid_splitProfX hMA hΔ hα 0
  have hp : eval ![x 0, x 1, x 2, x 3, x4Val Q x] (pderiv (1 : Fin 5) (layerPoly Q)) =
      -(∑ p : Fin 4, normC Q x p) * eval x (allDegA Q) := by
    rw [pderiv_layerPoly_eq_sum Q 1, filter_weightFin5_one, map_sum]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton, Fin.sum_univ_four]
    simp only [eval_allDegLayerGrad, ← splitProfX_eq_weightFin5, normC]
    field_simp [hA]
    ring
  change eval ![x 0, x 1, x 2, x 3, x4Val Q x] (pderiv (1 : Fin 5) (layerPoly Q)) * _ = _ at h1
  rw [hp] at h1
  apply mul_right_cancel₀ hA
  linear_combination -h1

private theorem sum_normA_eq_wronskian {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0) :
    eval (midTriple x) (allDegAlpha Q * pderiv 1 (allDegBeta Q) -
      allDegBeta Q * pderiv 1 (allDegAlpha Q)) =
      -(∑ r : Fin 6, normA Q x r) * eval (midTriple x) (allDegAlpha Q) ^ 2 := by
  have h1 := eval_pderiv_layerPoly_mid_splitProfX hMA hΔ hα 1
  have hp : eval ![x 0, x 1, x 2, x 3, x4Val Q x] (pderiv (2 : Fin 5) (layerPoly Q)) =
      -(∑ r : Fin 6, normA Q x r) * eval x (allDegA Q) := by
    rw [pderiv_layerPoly_eq_sum Q 2, filter_weightFin5_two, map_sum]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton, Fin.sum_univ_six]
    simp only [eval_allDegLayerGrad, ← splitProfX_eq_weightFin5, normA]
    field_simp [hA]
    ring
  change eval ![x 0, x 1, x 2, x 3, x4Val Q x] (pderiv (2 : Fin 5) (layerPoly Q)) * _ = _ at h1
  rw [hp] at h1
  apply mul_right_cancel₀ hA
  linear_combination -h1

private theorem sum_normG_eq_wronskian {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0) :
    eval (midTriple x) (allDegAlpha Q * pderiv 2 (allDegBeta Q) -
      allDegBeta Q * pderiv 2 (allDegAlpha Q)) =
      -(∑ q : Fin 4, normG Q x q) * eval (midTriple x) (allDegAlpha Q) ^ 2 := by
  have h1 := eval_pderiv_layerPoly_mid_splitProfX hMA hΔ hα 2
  have hp : eval ![x 0, x 1, x 2, x 3, x4Val Q x] (pderiv (3 : Fin 5) (layerPoly Q)) =
      -(∑ q : Fin 4, normG Q x q) * eval x (allDegA Q) := by
    rw [pderiv_layerPoly_eq_sum Q 3, filter_weightFin5_three, map_sum]
    repeat rw [Finset.sum_insert (by decide)]
    rw [Finset.sum_singleton, Fin.sum_univ_four]
    simp only [eval_allDegLayerGrad, ← splitProfX_eq_weightFin5, normG]
    field_simp [hA]
    ring
  change eval ![x 0, x 1, x 2, x 3, x4Val Q x] (pderiv (3 : Fin 5) (layerPoly Q)) * _ = _ at h1
  rw [hp] at h1
  apply mul_right_cancel₀ hA
  linear_combination -h1

/-- Reduced univariate representation of the layered solve `φ(x₃) = -β/α = p(x₃) / q(x₃)`. -/
structure CorePhiData (Q : MvPolynomial (Vertex 4) K) where
  p : Polynomial K
  q : Polynomial K
  d : MvPolynomial (Fin 3) K
  q_ne_zero : q ≠ 0
  coprime : IsRelPrime p q
  alpha_eq : allDegAlpha Q = d * q.eval₂ C (X 2)
  beta_eq : allDegBeta Q = -(d * p.eval₂ C (X 2))

private theorem degreeOf_eq_zero_of_pderiv_eq_zero [CharZero K] {σ : Type*} [DecidableEq σ]
    {f : MvPolynomial σ K} {i : σ} (h : pderiv i f = 0) : f.degreeOf i = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  rw [degreeOf_le_iff]
  intro m hm
  by_contra hpos
  let m' : σ →₀ ℕ := m - Finsupp.single i 1
  have hm' : m' + Finsupp.single i 1 = m := by
    ext j
    by_cases hj : j = i
    · subst hj; simp [m']; omega
    · simp [m', hj]
  have hc := congrArg (fun p : MvPolynomial σ K ↦ p.coeff m') h
  simp only [coeff_pderiv, MvPolynomial.coeff_zero, hm'] at hc
  have hnat : ((m' i + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hcm : f.coeff m = 0 := by
    have hmul : f.coeff m * ((m' i + 1 : ℕ) : K) = 0 := by
      simpa [hm'] using hc
    exact (mul_eq_zero.mp hmul).resolve_right hnat
  exact (mem_support_iff.mp hm) hcm

private theorem pderiv_eq_zero_of_dvd [CharZero K] {σ : Type*} [DecidableEq σ]
    {f : MvPolynomial σ K} {i : σ} (hf : f ≠ 0) (hdvd : f ∣ pderiv i f) : pderiv i f = 0 := by
  by_contra hne
  have hle : f.degreeOf i ≤ (pderiv i f).degreeOf i := by
    obtain ⟨g, hg⟩ := hdvd
    have hg0 : g ≠ 0 := fun h0 ↦ hne (by rw [hg, h0, mul_zero])
    rw [hg, degreeOf_mul_eq hf hg0]
    omega
  have hlt : (pderiv i f).degreeOf i < f.degreeOf i := by
    have hpos : 0 < f.degreeOf i := by
      by_contra h0
      have hz : f.degreeOf i = 0 := by omega
      exact hne (pderiv_eq_zero_of_notMem_vars (fun hm ↦ (mem_vars_iff_degreeOf_ne_zero.mp hm) hz))
    have hle' : (pderiv i f).degreeOf i ≤ f.degreeOf i - 1 := by
      rw [degreeOf_le_iff]
      intro m hm
      rw [mem_support_iff, coeff_pderiv] at hm
      have hsup : m + Finsupp.single i 1 ∈ f.support :=
        mem_support_iff.mpr (left_ne_zero_of_mul hm)
      have hdeg := monomial_le_degreeOf i hsup
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hdeg
      omega
    omega
  omega

private theorem exists_univariate_fin3 {f : MvPolynomial (Fin 3) K}
    (h0 : f.degreeOf 0 = 0) (h1 : f.degreeOf 1 = 0) :
    ∃ g : Polynomial K, f = g.eval₂ C (X 2) := by
  classical
  let e : MvPolynomial (Fin 3) K →ₐ[K] Polynomial K :=
    aeval (fun i : Fin 3 ↦ if i = 2 then Polynomial.X else 0)
  refine ⟨e f, ?_⟩
  have hev : ∀ p : MvPolynomial (Fin 3) K,
      (e p).eval₂ (C : K →+* MvPolynomial (Fin 3) K) (X 2) =
        aeval (fun i : Fin 3 ↦ if i = 2 then X 2 else 0) p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simp [e]
    | add a b ha hb => simp [Polynomial.eval₂_add, ha, hb]
    | mul_X a j ih =>
      simp only [map_mul, aeval_X, Polynomial.eval₂_mul, ih, e]
      by_cases hj : j = 2
      · subst hj; simp
      · simp [hj]
  rw [hev f]
  conv_lhs => rw [f.as_sum]
  conv_rhs => rw [f.as_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm0 : m 0 = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf 0 hm).trans h0.le)
  have hm1 : m 1 = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf 1 hm).trans h1.le)
  rw [aeval_monomial, monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three, Fin.prod_univ_three]
  simp [hm0, hm1]

private theorem pderiv_X2_pow (n : ℕ) :
    pderiv (2 : Fin 3) ((X 2 : MvPolynomial (Fin 3) K) ^ n) = C (n : K) * X 2 ^ (n - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Derivation.leibniz, pderiv_X, Pi.single_eq_same, ih]
    cases m with
    | zero => simp
    | succ k =>
      simp only [smul_eq_mul, mul_one, Nat.add_sub_cancel, Nat.cast_succ, map_add, map_one]
      ring

private theorem pderiv_eval₂_poly_X2 (g : Polynomial K) :
    pderiv (2 : Fin 3) (g.eval₂ (C : K →+* MvPolynomial (Fin 3) K) (X 2)) =
      (Polynomial.derivative g).eval₂ C (X 2) := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add, map_add, hp, hq]
  | monomial n a =>
    simp only [Polynomial.eval₂_monomial, Polynomial.derivative_monomial]
    rw [pderiv_C_mul, pderiv_X2_pow]
    simp only [map_mul]
    ring

/-- On the `{1,2}` core, the layered solve `-β/α` is a reduced univariate rational function `p(x₃)/q(x₃)`. -/
theorem corePhiData_of_core [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hT : SingW3SuppEq Q {1, 2})
    (hcore : ∀ x : Fin 4 → K, NondegOnW3 Q {1, 2} x →
      (∀ p : Fin 4, normC Q x p = 0) ∧ (∀ r : Fin 6, normA Q x r = 0)) :
    Nonempty (CorePhiData Q) := by
  classical
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hW (i : Fin 2) :
      allDegAlpha Q * pderiv i.castSucc (allDegBeta Q) -
        allDegBeta Q * pderiv i.castSucc (allDegAlpha Q) = 0 := by
    have h4 : rename Fin.succ (allDegAlpha Q * pderiv i.castSucc (allDegBeta Q) -
        allDegBeta Q * pderiv i.castSucc (allDegAlpha Q)) = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (s12NPoly_ne_zero h hT) fun x hx ↦ ?_
      have hnd := s12_nondeg_of_eval hx
      have hmid : (x ∘ Fin.succ) = midTriple x := funext fun j ↦ by fin_cases j <;> rfl
      rw [eval_rename, hmid]
      fin_cases i
      · change eval (midTriple x) (allDegAlpha Q * pderiv 0 (allDegBeta Q) -
          allDegBeta Q * pderiv 0 (allDegAlpha Q)) = 0
        rw [sum_normC_eq_wronskian hMA h.hΔ hnd.1 hnd.2.1]
        have hc := (hcore x hnd).1
        simp [hc]
      · change eval (midTriple x) (allDegAlpha Q * pderiv 1 (allDegBeta Q) -
          allDegBeta Q * pderiv 1 (allDegAlpha Q)) = 0
        rw [sum_normA_eq_wronskian hMA h.hΔ hnd.1 hnd.2.1]
        have ha := (hcore x hnd).2
        simp [ha]
    exact MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3) (by simpa using h4)
  let _ : GCDMonoid (MvPolynomial (Fin 3) K) :=
    UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial (Fin 3) K)
  obtain ⟨qM, pM, hαfac, hβfac, hrel⟩ := extract_gcd (allDegAlpha Q) (-allDegBeta Q)
  set d := gcd (allDegAlpha Q) (-allDegBeta Q)
  change allDegAlpha Q = d * qM at hαfac
  change -allDegBeta Q = d * pM at hβfac
  have hd0 : d ≠ 0 := fun hz ↦ h.hα (by rw [hαfac, hz, zero_mul])
  have hqM0 : qM ≠ 0 := fun hz ↦ h.hα (by rw [hαfac, hz, mul_zero])
  have hcopM : IsRelPrime pM qM := (gcd_isUnit_iff_isRelPrime.mp hrel).symm
  have hW_red (i : Fin 2) : qM * pderiv i.castSucc pM - pM * pderiv i.castSucc qM = 0 := by
    have hwi := hW i
    have hβ' : allDegBeta Q = -(d * pM) := by linear_combination -hβfac
    rw [hαfac, hβ'] at hwi
    have hprod : d ^ 2 * (qM * pderiv i.castSucc pM - pM * pderiv i.castSucc qM) = 0 := by
      simp only [map_neg, Derivation.leibniz, smul_eq_mul] at hwi
      linear_combination -hwi
    exact (mul_eq_zero.mp hprod).resolve_left (pow_ne_zero 2 hd0)
  have hq_deg (i : Fin 2) : qM.degreeOf i.castSucc = 0 := by
    apply degreeOf_eq_zero_of_pderiv_eq_zero
    apply pderiv_eq_zero_of_dvd hqM0
    have hdvd : qM ∣ pM * pderiv i.castSucc qM :=
      ⟨pderiv i.castSucc pM, by linear_combination -(hW_red i)⟩
    exact hcopM.symm.dvd_of_dvd_mul_left hdvd
  have hp_deg (i : Fin 2) : pM.degreeOf i.castSucc = 0 := by
    apply degreeOf_eq_zero_of_pderiv_eq_zero
    have hzq : pderiv i.castSucc qM = 0 :=
      pderiv_eq_zero_of_notMem_vars (fun hm ↦ (mem_vars_iff_degreeOf_ne_zero.mp hm) (hq_deg i))
    have hmul := hW_red i
    rw [hzq, mul_zero, sub_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hqM0
  obtain ⟨q, hq⟩ := exists_univariate_fin3 (hq_deg 0) (hq_deg 1)
  obtain ⟨p, hp⟩ := exists_univariate_fin3 (hp_deg 0) (hp_deg 1)
  have hq0 : q ≠ 0 := fun hz ↦ hqM0 (by rw [hq, hz, Polynomial.eval₂_zero])
  have hcop : IsRelPrime p q := by
    intro r hrp hrq
    have hrp' : r.eval₂ C (X 2) ∣ pM := by
      rw [hp]; obtain ⟨u, rfl⟩ := hrp; exact ⟨u.eval₂ C (X 2), by rw [Polynomial.eval₂_mul]⟩
    have hrq' : r.eval₂ C (X 2) ∣ qM := by
      rw [hq]; obtain ⟨u, rfl⟩ := hrq; exact ⟨u.eval₂ C (X 2), by rw [Polynomial.eval₂_mul]⟩
    have hu : IsUnit (r.eval₂ (C : K →+* MvPolynomial (Fin 3) K) (X 2)) := hcopM hrp' hrq'
    let ev : MvPolynomial (Fin 3) K →ₐ[K] Polynomial K :=
      aeval (fun i : Fin 3 ↦ if i = 2 then Polynomial.X else 0)
    have hleft : ∀ g : Polynomial K, ev (g.eval₂ C (X 2)) = g := by
      intro g
      induction g using Polynomial.induction_on' with
      | add a b ha hb => simp [Polynomial.eval₂_add, ha, hb]
      | monomial n a => simp [ev, Polynomial.C_mul_X_pow_eq_monomial]
    simpa [hleft r] using hu.map ev.toRingHom
  refine ⟨⟨p, q, d, hq0, hcop, ?_, ?_⟩⟩
  · rw [hαfac, hq]
  · linear_combination -hβfac - d * hp

namespace CorePhiData

theorem eval_q_ne_zero {Q : MvPolynomial (Vertex 4) K} (phi : CorePhiData Q)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) :
    phi.q.eval (x 3) ≠ 0 := by
  rw [phi.alpha_eq, map_mul, eval_poly_eval₂_X] at hα
  exact right_ne_zero_of_mul hα

theorem eval_d_ne_zero {Q : MvPolynomial (Vertex 4) K} (phi : CorePhiData Q)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) :
    eval (midTriple x) phi.d ≠ 0 := by
  rw [phi.alpha_eq, map_mul] at hα
  exact left_ne_zero_of_mul hα

theorem x4Val_eq_div {Q : MvPolynomial (Vertex 4) K} (phi : CorePhiData Q)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) :
    x4Val Q x = phi.p.eval (x 3) / phi.q.eval (x 3) := by
  have hd := phi.eval_d_ne_zero hα
  have hq := phi.eval_q_ne_zero hα
  unfold x4Val
  rw [phi.alpha_eq, phi.beta_eq, map_neg, map_mul, map_mul,
    eval_poly_eval₂_X, eval_poly_eval₂_X, neg_neg]
  change (eval (midTriple x) phi.d * phi.p.eval (x 3)) /
    (eval (midTriple x) phi.d * phi.q.eval (x 3)) = phi.p.eval (x 3) / phi.q.eval (x 3)
  field_simp [hd, hq]

theorem alpha_p_add_beta_q {Q : MvPolynomial (Vertex 4) K} (phi : CorePhiData Q) :
    allDegAlpha Q * phi.p.eval₂ C (X 2) + allDegBeta Q * phi.q.eval₂ C (X 2) = 0 := by
  rw [phi.alpha_eq, phi.beta_eq]
  ring

theorem deriv_identity {Q : MvPolynomial (Vertex 4) K} (phi : CorePhiData Q)
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0)
    (hg0 : normG Q x 0 = 0) (hg3 : normG Q x 3 = 0) :
    (Polynomial.derivative phi.p).eval (x 3) * phi.q.eval (x 3) -
        phi.p.eval (x 3) * (Polynomial.derivative phi.q).eval (x 3) =
      (normG Q x 1 + normG Q x 2) * phi.q.eval (x 3) ^ 2 := by
  have hsum := sum_normG_eq_wronskian hMA hΔ hα hA
  rw [Fin.sum_univ_four, hg0, hg3, zero_add, add_zero] at hsum
  have hd := phi.eval_d_ne_zero hα
  have hW : allDegAlpha Q * pderiv 2 (allDegBeta Q) - allDegBeta Q * pderiv 2 (allDegAlpha Q) =
      -(phi.d ^ 2 * ((Polynomial.derivative phi.p).eval₂ C (X 2) * phi.q.eval₂ C (X 2) -
        phi.p.eval₂ C (X 2) * (Polynomial.derivative phi.q).eval₂ C (X 2))) := by
    rw [phi.alpha_eq, phi.beta_eq]
    simp only [map_neg, Derivation.leibniz, smul_eq_mul, pderiv_eval₂_poly_X2]
    ring
  rw [hW, phi.alpha_eq] at hsum
  simp only [map_neg, map_mul, map_pow, map_sub, eval_poly_eval₂_X] at hsum
  change -(eval (midTriple x) phi.d ^ 2 *
      ((Polynomial.derivative phi.p).eval (x 3) * phi.q.eval (x 3) -
        phi.p.eval (x 3) * (Polynomial.derivative phi.q).eval (x 3))) =
    -(normG Q x 1 + normG Q x 2) * (eval (midTriple x) phi.d * phi.q.eval (x 3)) ^ 2 at hsum
  apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  linear_combination -hsum

/-- Transport `CorePhiData` along `revDirPoly` (which fixes `allDegAlpha` and `allDegBeta`). -/
def revDir {Q : MvPolynomial (Vertex 4) K} (phi : CorePhiData Q) : CorePhiData (revDirPoly Q) where
  p := phi.p
  q := phi.q
  d := phi.d
  q_ne_zero := phi.q_ne_zero
  coprime := phi.coprime
  alpha_eq := by rw [allDegAlpha_revDirPoly]; exact phi.alpha_eq
  beta_eq := by rw [allDegBeta_revDirPoly]; exact phi.beta_eq

/-- Bézout-transported coprimality of `p(X v)` and `q(X v)` in any multivariate polynomial ring. -/
theorem coprime_eval₂ {Q : MvPolynomial (Vertex 4) K} (phi : CorePhiData Q)
    {σ : Type*} (v : σ) :
    IsRelPrime (phi.p.eval₂ (C : K →+* MvPolynomial σ K) (X v))
      (phi.q.eval₂ (C : K →+* MvPolynomial σ K) (X v)) := by
  have hcop : IsCoprime phi.p phi.q := IsRelPrime.isCoprime phi.coprime
  obtain ⟨a, b, hab⟩ := hcop
  have hmap : IsCoprime (phi.p.eval₂ (C : K →+* MvPolynomial σ K) (X v))
      (phi.q.eval₂ (C : K →+* MvPolynomial σ K) (X v)) := by
    refine ⟨a.eval₂ C (X v), b.eval₂ C (X v), ?_⟩
    have h1 := congrArg (Polynomial.eval₂ (C : K →+* MvPolynomial σ K) (X v)) hab
    simpa [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_one] using h1
  exact hmap.isRelPrime

theorem eval₂_q_ne_zero {Q : MvPolynomial (Vertex 4) K} (phi : CorePhiData Q)
    {σ : Type*} [DecidableEq σ] (v : σ) :
    phi.q.eval₂ (C : K →+* MvPolynomial σ K) (X v) ≠ 0 := by
  intro hz
  apply phi.q_ne_zero
  let ev : MvPolynomial σ K →ₐ[K] Polynomial K :=
    aeval (fun i : σ ↦ if i = v then Polynomial.X else 0)
  have hleft : ∀ g : Polynomial K, ev (g.eval₂ C (X v)) = g := by
    intro g
    induction g using Polynomial.induction_on' with
    | add a b ha hb => simp [Polynomial.eval₂_add, ha, hb]
    | monomial n a => simp [ev, Polynomial.C_mul_X_pow_eq_monomial]
  have h0 := congrArg ev hz
  rwa [hleft phi.q, map_zero] at h0

end CorePhiData

/-! ### Section 3: Private-Variable Möbius Elimination and Lemma 6 from `DoubleVAN` -/

/-- A univariate polynomial vanishing on the image of a nondegenerate Möbius transformation is zero. -/
theorem mobius_kill [Infinite K] {a b c d : K} (hdet : b * c - a * d ≠ 0)
    (f : Polynomial K) (hvan : ∀ t : K, a * t + c ≠ 0 → f.eval (-(b * t + d) / (a * t + c)) = 0) :
    f = 0 := by
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push_neg at h
    exact hdet (by rw [h.1, h.2]; ring)
  have hlin : (Polynomial.C a * Polynomial.X + Polynomial.C b : Polynomial K) ≠ 0 := by
    intro hz
    rcases hab with ha | hb
    · have hc1 := congrArg (fun g : Polynomial K ↦ g.coeff 1) hz
      simp at hc1
      exact ha hc1
    · have hc0 := congrArg (fun g : Polynomial K ↦ g.coeff 0) hz
      simp at hc0
      exact hb hc0
  have hprod : (Polynomial.C a * Polynomial.X + Polynomial.C b) * f = 0 := by
    apply Polynomial.funext
    intro z
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_zero]
    by_cases hz : a * z + b = 0
    · simp [hz]
    · obtain ⟨hlow, hsol⟩ := pivot_right_inverse a b c d z hz hdet
      have hf := hvan (-(c * z + d) / (a * z + b)) hlow
      change f.eval (pivotSolve a b c d (-(c * z + d) / (a * z + b))) = 0 at hf
      rw [hsol] at hf
      rw [hf, mul_zero]
  exact (mul_eq_zero.mp hprod).resolve_left hlin

/-- Adjacent swap of directions `1, 2` on the 4-cube, moving a sole true bit right. -/
def sigma12Vertex (v : Vertex 4) : Vertex 4 :=
  if v 1 = true ∧ v 2 = false then fun k ↦ v (Equiv.swap 1 2 k) else v

/-- Restriction of 4-cube polynomials to `Σ₁₂`, represented in `MvPolynomial (Vertex 4) K`. -/
def sigma12Map : MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial (Vertex 4) K :=
  rename sigma12Vertex

private theorem weight_sigma12Vertex : ∀ v : Vertex 4, weight (sigma12Vertex v) = weight v := by
  decide

private theorem sigma12Vertex_idem :
    ∀ v : Vertex 4, sigma12Vertex (sigma12Vertex v) = sigma12Vertex v := by decide

private theorem sigma12Vertex_rev :
    ∀ v : Vertex 4, sigma12Vertex (revVertex (sigma12Vertex v)) = sigma12Vertex (revVertex v) := by
  decide

theorem sigma12Map_revDirPoly (P : MvPolynomial (Vertex 4) K) :
    sigma12Map (revDirPoly (sigma12Map P)) = sigma12Map (revDirPoly P) := by
  simp only [sigma12Map, revDirPoly, rename_rename]
  exact congrArg (fun f ↦ rename f P) (funext sigma12Vertex_rev)

/-- `w : Vertex 4 → K` is invariant under the swap of directions `0, 1`. -/
def OnSigma01 (w : Vertex 4 → K) : Prop :=
  ∀ v : Vertex 4, w (fun k ↦ v (Equiv.swap 0 1 k)) = w v

/-- `w : Vertex 4 → K` is invariant under the swap of directions `2, 3`. -/
def OnSigma23 (w : Vertex 4 → K) : Prop :=
  ∀ v : Vertex 4, w (fun k ↦ v (Equiv.swap 2 3 k)) = w v

private theorem eval_lower4_eq_pderiv_killVarBT [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (y : InitialData 4 K) (m : Fin 5) :
    eval y (lowerA4 (polyFn Q) m) = eval (lower4 y m) (pderiv top4V Q) ∧
      eval y (lowerB4 (polyFn Q) m) = eval (lower4 y m) (killVarBT top4V Q) := by
  refine ⟨eval_lowerA4_derivative hMA y m, ?_⟩
  rw [lowerB4_eq_aeval hMA, RegCascade.eval_aeval_rc]
  congr 2
  funext v
  unfold lowerVec4 lower4 ext0
  split_ifs <;> simp

/-- Upper profile of face `d` using ONLY the four companion slopes `m ≠ d`. -/
private def upperProfileFace (Q : MvPolynomial (Vertex 4) K) (y : InitialData 4 K) (d : Fin 5)
    (v : Vertex 4) : K :=
  if h : weight (Fin.insertNth d true v) < 4 then y ⟨Fin.insertNth d true v, h⟩
  else if weight (Fin.insertNth d true v) = 4 then
    -eval y (lowerB4 (polyFn Q) (missCoord (Fin.insertNth d true v))) /
      eval y (lowerA4 (polyFn Q) (missCoord (Fin.insertNth d true v)))
  else 0

private theorem upperProfileFace_top (Q : MvPolynomial (Vertex 4) K) (y : InitialData 4 K)
    (d : Fin 5) : upperProfileFace Q y d top4V = 0 := by
  have ht : ¬ weight (Fin.insertNth d true top4V : Vertex 5) < 4 ∧
      weight (Fin.insertNth d true top4V : Vertex 5) ≠ 4 := by
    rw [insertNth_true_top4, weight_top5]; omega
  simp [upperProfileFace, ht]

/-- `deltaMap c (hatA Q d) = 0` and `deltaMap c (hatB Q d) = 0` imply vanishing of `A` and `B`
on `upperProfileFace Q y d` whenever the four companion slopes `m ≠ d` are nonzero. -/
private theorem eval_upperProfileFace_eq_zero_of_deltaMap [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (c : Fin 4) (d : Fin 5)
    (hA : deltaMap c (hatA Q d) = 0) (hB : deltaMap c (hatB Q d) = 0)
    (y : InitialData 4 K) (hy : ∀ M, y (deltaRep c M) = y M)
    (hlow : ∀ m : Fin 5, m ≠ d → eval y (lowerA4 (polyFn Q) m) ≠ 0) :
    eval (upperProfileFace Q y d) (pderiv top4V Q) = 0 ∧
      eval (upperProfileFace Q y d) (killVarBT top4V Q) = 0 := by
  have hscale (v : Vertex 4) :
      (aeval (R := K)) y (upperN4 (polyFn Q) 0 d v) =
        (aeval (R := K)) y (upperD4 (polyFn Q) 1 d v) * upperProfileFace Q y d v := by
    by_cases hv : v = top4V
    · subst hv
      have ht : ¬ weight (Fin.insertNth d true top4V : Vertex 5) < 4 ∧
          weight (Fin.insertNth d true top4V : Vertex 5) ≠ 4 := by
        rw [insertNth_true_top4, weight_top5]; omega
      simp [upperN4, upperD4, ht, upperProfileFace_top]
    · unfold upperN4 upperD4 upperProfileFace
      rcases AffineSource.upper_weight d ⟨v, hv⟩ with hw | hw
      · dsimp only at hw; simp [hw]
      · dsimp only at hw
        have hnot : ¬ weight (Fin.insertNth d true v) < 4 := by omega
        have hmne : missCoord (Fin.insertNth d true v) ≠ d := by
          intro he
          have hf := missCoord_false (Fin.insertNth d true v) hw
          rw [he, Fin.insertNth_apply_same] at hf
          exact Bool.noConfusion hf
        have hAm := hlow _ hmne
        rw [dif_neg hnot, if_pos hw, if_neg hnot, if_pos hw, dif_neg hnot, if_pos hw]
        simp only [map_neg, aeval_eq_eval]
        field_simp [hAm]
  obtain ⟨hcA, hcB⟩ := regular_upper_clearing hMA ((aeval (R := K)) y) d
    (upperProfileFace Q y d) (upperProfileFace_top Q y d) hscale
  have hev (P : InitRing K) : eval y (deltaMap c P) = eval y P := by
    rw [deltaMap, eval_rename]; congr 2; funext M; exact hy M
  have hAy : (aeval (R := K)) y (hatA Q d) = 0 := by
    change eval y (hatA Q d) = 0; rw [← hev, hA, map_zero]
  have hBy : (aeval (R := K)) y (hatB Q d) = 0 := by
    change eval y (hatB Q d) = 0; rw [← hev, hB, map_zero]
  have hprod : (∏ m ∈ Finset.univ.erase d, (aeval (R := K)) y (lowerA4 (polyFn Q) m)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m hm ↦ hlow m (Finset.mem_erase.mp hm).1
  rw [hAy] at hcA
  rw [hBy] at hcB
  exact ⟨(mul_eq_zero.mp hcA.symm).resolve_left hprod,
    (mul_eq_zero.mp hcB.symm).resolve_left hprod⟩

/-- Update a symmetric `Δ₁₂` initial tuple at a single `{1,2}`-orbit (represented by `M₀`). -/
private def updateOrbit1 (y : InitialData 4 K) (M₀ : InitialVertex 4) (t : K) : InitialData 4 K :=
  fun M ↦ if deltaRep 1 M = M₀ then t else y (deltaRep 1 M)

private theorem updateOrbit1_delta (y : InitialData 4 K) (M₀ : InitialVertex 4) (t : K)
    (M : InitialVertex 4) :
    updateOrbit1 y M₀ t (deltaRep 1 M) = updateOrbit1 y M₀ t M := by
  have hidem : ∀ N : InitialVertex 4, deltaRep 1 (deltaRep 1 N) = deltaRep 1 N := by decide
  simp [updateOrbit1, hidem]

private def priv12_1 : InitialVertex 4 := ⟨![true, false, true, false, true], by decide⟩
private def priv12_0 : InitialVertex 4 := ⟨![false, true, true, false, true], by decide⟩
private def priv12_01 : InitialVertex 4 := ⟨![false, false, true, true, true], by decide⟩

private theorem priv12_1_lower_iff :
    ∀ (m : Fin 5) (v : Vertex 4), m ≠ 3 →
      ((∃ h : weight (Fin.insertNth m false v) < 4,
        deltaRep 1 ⟨Fin.insertNth m false v, h⟩ = priv12_1) ↔
      ((m = 1 ∨ m = 2) ∧ v = lagW3 2)) := by decide

private theorem priv12_1_upper3_ne :
    ∀ (v : Vertex 4) (h : weight (Fin.insertNth (3 : Fin 5) true v) < 4),
      deltaRep 1 ⟨Fin.insertNth 3 true v, h⟩ ≠ priv12_1 := by decide

private theorem priv12_0_lower_iff :
    ∀ (m : Fin 5) (v : Vertex 4), m ≠ 3 →
      ((∃ h : weight (Fin.insertNth m false v) < 4,
        deltaRep 1 ⟨Fin.insertNth m false v, h⟩ = priv12_0) ↔
      (m = 0 ∧ v = lagW3 2)) := by decide

private theorem priv12_0_upper3_ne :
    ∀ (v : Vertex 4) (h : weight (Fin.insertNth (3 : Fin 5) true v) < 4),
      deltaRep 1 ⟨Fin.insertNth 3 true v, h⟩ ≠ priv12_0 := by decide

private theorem priv12_01_lower_iff :
    ∀ (m : Fin 5) (v : Vertex 4), m ≠ 0 →
      ((∃ h : weight (Fin.insertNth m false v) < 4,
        deltaRep 1 ⟨Fin.insertNth m false v, h⟩ = priv12_01) ↔
      ((m = 1 ∨ m = 2) ∧ v = lagW3 0)) := by decide

private theorem priv12_01_upper0_ne :
    ∀ (v : Vertex 4) (h : weight (Fin.insertNth (0 : Fin 5) true v) < 4),
      deltaRep 1 ⟨Fin.insertNth 0 true v, h⟩ ≠ priv12_01 := by decide

private theorem lower4_updateOrbit1_of_not_mem (y : InitialData 4 K)
    (hy : ∀ M, y (deltaRep 1 M) = y M) (M₀ : InitialVertex 4) (m : Fin 5) (t : K)
    (hnot : ∀ v : Vertex 4, ∀ h : weight (Fin.insertNth m false v) < 4,
      deltaRep 1 ⟨Fin.insertNth m false v, h⟩ ≠ M₀) :
    lower4 (updateOrbit1 y M₀ t) m = lower4 y m := by
  funext v
  unfold lower4 ext0
  split_ifs with h
  · simp [updateOrbit1, hnot v h, hy]
  · rfl

private theorem lower4_updateOrbit1_eq_update (y : InitialData 4 K)
    (hy : ∀ M, y (deltaRep 1 M) = y M) (M₀ : InitialVertex 4) (m : Fin 5) (u : Vertex 4)
    (hu : u ≠ top4V) (t : K)
    (hiff : ∀ v : Vertex 4, ∀ h : weight (Fin.insertNth m false v) < 4,
      deltaRep 1 ⟨Fin.insertNth m false v, h⟩ = M₀ ↔ v = u) :
    lower4 (updateOrbit1 y M₀ t) m = update (lower4 y m) u t := by
  funext v
  by_cases hv : v = u
  · subst hv
    have hw : weight (Fin.insertNth m false v) < 4 := lower4_of_ne_top m hu
    simp [lower4, ext0, hw, updateOrbit1, (hiff v hw).mpr rfl]
  · rw [update_of_ne hv]
    unfold lower4 ext0
    split_ifs with hw
    · have hne : deltaRep 1 ⟨Fin.insertNth m false v, hw⟩ ≠ M₀ := fun he ↦ hv ((hiff v hw).mp he)
      simp [updateOrbit1, hne, hy]
    · rfl

private theorem lowerVal4_update_mobius [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (w : Vertex 4 → K) (u : Vertex 4) (hu : u ≠ top4V) :
    let a := eval (update w u 0) (pderiv u (pderiv top4V Q))
    let b := eval (update w u 0) (pderiv u (killVarBT top4V Q))
    let c := eval (update w u 0) (pderiv top4V Q)
    let d := eval (update w u 0) (killVarBT top4V Q)
    b * c - a * d = eval w (privateDisc Q u top4V) ∧
      (∀ t : K, eval (update w u t) (pderiv top4V Q) = a * t + c) ∧
      (∀ t : K, eval (update w u t) (killVarBT top4V Q) = b * t + d) := by
  intro a b c d
  have hdA : (pderiv top4V Q).degreeOf u ≤ 1 := (pderiv_degreeOf_le_bt top4V u Q).trans (hMA u)
  have hdB : (killVarBT top4V Q).degreeOf u ≤ 1 :=
    (GlobalO1Branch2.degreeOf_killVarBT_le top4V u Q).trans (hMA u)
  have hA (t : K) : eval (update w u t) (pderiv top4V Q) = a * t + c := by
    have hsplit := congrArg (eval (update w u t)) (eq_killVarBT_add_X_mul_pderiv hdA)
    have h0 : eval (update w u t) (killVarBT u (pderiv top4V Q)) = c := by
      rw [eval_killVarBT, update_idem]
    have h1 : eval (update w u t) (pderiv u (pderiv top4V Q)) = a := by
      have hd0 := degreeOf_pderiv_self_eq_zero_bt hdA
      have heq : eval₂ (RingHom.id K) (update w u t) (pderiv u (pderiv top4V Q)) =
          eval₂ (RingHom.id K) (update w u 0) (pderiv u (pderiv top4V Q)) :=
        eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hd0
          (fun v hv ↦ by rw [update_of_ne hv, update_of_ne hv])
      simpa only [eval₂_id] using heq
    simp only [map_add, map_mul, eval_X, update_self, h0, h1] at hsplit
    rw [hsplit]; ring
  have hB (t : K) : eval (update w u t) (killVarBT top4V Q) = b * t + d := by
    have hsplit := congrArg (eval (update w u t)) (eq_killVarBT_add_X_mul_pderiv hdB)
    have h0 : eval (update w u t) (killVarBT u (killVarBT top4V Q)) = d := by
      rw [eval_killVarBT, update_idem]
    have h1 : eval (update w u t) (pderiv u (killVarBT top4V Q)) = b := by
      have hd0 := degreeOf_pderiv_self_eq_zero_bt hdB
      have heq : eval₂ (RingHom.id K) (update w u t) (pderiv u (killVarBT top4V Q)) =
          eval₂ (RingHom.id K) (update w u 0) (pderiv u (killVarBT top4V Q)) :=
        eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hd0
          (fun v hv ↦ by rw [update_of_ne hv, update_of_ne hv])
      simpa only [eval₂_id] using heq
    simp only [map_add, map_mul, eval_X, update_self, h0, h1] at hsplit
    rw [hsplit]; ring
  refine ⟨?_, hA, hB⟩
  have hdisc := privateDisc_eq_private_free hMA hu
  have hdeg := privateDisc_degree_private hMA hu
  have hev : eval w (privateDisc Q u top4V) = eval (update w u 0) (privateDisc Q u top4V) :=
    eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hdeg (fun v hv ↦ (update_of_ne hv 0 w).symm)
  rw [hev, hdisc]
  simp only [map_sub, map_mul]
  rw [eval_killVarBT u, eval_killVarBT u, update_idem]
  ring

private theorem fin5_eq_cases (m : Fin 5) : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by
  fin_cases m <;> simp

private theorem face3_lag_weights :
    ∀ v : Vertex 4, weight (Fin.insertNth (3 : Fin 5) true v) = 4 ↔
      v = lagW3 0 ∨ v = lagW3 1 ∨ v = lagW3 2 ∨ v = lagW3 3 := by decide

private theorem face3_missCoord :
    missCoord (Fin.insertNth (3 : Fin 5) true (lagW3 0)) = 0 ∧
    missCoord (Fin.insertNth (3 : Fin 5) true (lagW3 1)) = 1 ∧
    missCoord (Fin.insertNth (3 : Fin 5) true (lagW3 2)) = 2 ∧
    missCoord (Fin.insertNth (3 : Fin 5) true (lagW3 3)) = 4 := by decide

private theorem eval_poly_aeval_v4 (P : MvPolynomial (Vertex 4) K) (g : Vertex 4 → Polynomial K)
    (s : K) : Polynomial.eval s ((aeval (R := K)) g P) = eval (fun v ↦ (g v).eval s) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v ih => simp [ih]

/-- On `Δ₁₂` under `VAN(12)`, varying the two private vertices `priv12_1` and `priv12_0` eliminates
`u = l₁ = l₂` and `l₀` from any polynomial `P` vanishing on `upperProfileFace Q y 3`. -/
private theorem van12_face3_eliminate_u_l0 [Infinite K]
    {Q P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hPvan : ∀ y : InitialData 4 K, (∀ M, y (deltaRep 1 M) = y M) →
      (∀ m : Fin 5, m ≠ 3 → eval y (lowerA4 (polyFn Q) m) ≠ 0) →
      eval (upperProfileFace Q y 3) P = 0)
    (y : InitialData 4 K) (hy : ∀ M, y (deltaRep 1 M) = y M)
    (hA4 : eval y (lowerA4 (polyFn Q) 4) ≠ 0)
    (hdisc1 : eval (lower4 y 1) (privateDisc Q (lagW3 2) top4V) ≠ 0)
    (hdisc0 : eval (lower4 y 0) (privateDisc Q (lagW3 2) top4V) ≠ 0)
    (u l0 : K) :
    eval (fun v : Vertex 4 ↦
      if v = lagW3 0 then l0
      else if v = lagW3 1 ∨ v = lagW3 2 then u
      else if v = lagW3 3 then -eval y (lowerB4 (polyFn Q) 4) / eval y (lowerA4 (polyFn Q) 4)
      else if h : weight (Fin.insertNth (3 : Fin 5) true v) < 4 then y ⟨Fin.insertNth 3 true v, h⟩
      else 0) P = 0 := by
  have step1 (t0 : K) (hA0 : eval (updateOrbit1 y priv12_0 t0) (lowerA4 (polyFn Q) 0) ≠ 0) :
      let y0 := updateOrbit1 y priv12_0 t0
      eval (fun v : Vertex 4 ↦
        if v = lagW3 0 then -eval y0 (lowerB4 (polyFn Q) 0) / eval y0 (lowerA4 (polyFn Q) 0)
        else if v = lagW3 1 ∨ v = lagW3 2 then u
        else if v = lagW3 3 then -eval y (lowerB4 (polyFn Q) 4) / eval y (lowerA4 (polyFn Q) 4)
        else if h : weight (Fin.insertNth (3 : Fin 5) true v) < 4 then y ⟨Fin.insertNth 3 true v, h⟩
        else 0) P = 0 := by
    intro y0
    have hy0 : ∀ M, y0 (deltaRep 1 M) = y0 M := updateOrbit1_delta y priv12_0 t0
    have hlow1_eq : lower4 y0 1 = lower4 y 1 :=
      lower4_updateOrbit1_of_not_mem y hy priv12_0 1 t0 (fun v hw he ↦ by
        exact absurd ((priv12_0_lower_iff 1 v (by decide)).mp ⟨hw, he⟩).1 (by decide))
    have hlow4_eq : lower4 y0 4 = lower4 y 4 :=
      lower4_updateOrbit1_of_not_mem y hy priv12_0 4 t0 (fun v hw he ↦ by
        exact absurd ((priv12_0_lower_iff 4 v (by decide)).mp ⟨hw, he⟩).1 (by decide))
    obtain ⟨hdet1, hA1_t, hB1_t⟩ :=
      lowerVal4_update_mobius hMA (lower4 y0 1) (lagW3 2) (lagW3_ne_top4V 2)
    rw [hlow1_eq] at hdet1
    let gU : Vertex 4 → Polynomial K := fun v ↦
      if v = lagW3 0 then
        Polynomial.C (-eval y0 (lowerB4 (polyFn Q) 0) / eval y0 (lowerA4 (polyFn Q) 0))
      else if v = lagW3 1 ∨ v = lagW3 2 then Polynomial.X
      else if v = lagW3 3 then
        Polynomial.C (-eval y (lowerB4 (polyFn Q) 4) / eval y (lowerA4 (polyFn Q) 4))
      else if h : weight (Fin.insertNth (3 : Fin 5) true v) < 4 then
        Polynomial.C (y ⟨Fin.insertNth 3 true v, h⟩)
      else 0
    have hfU : (aeval (R := K)) gU P = 0 := by
      apply mobius_kill (hdet1.symm ▸ hdisc1)
      intro t1 ht1
      let y1 := updateOrbit1 y0 priv12_1 t1
      have hy1 : ∀ M, y1 (deltaRep 1 M) = y1 M := updateOrbit1_delta y0 priv12_1 t1
      have hlow1 : lower4 y1 1 = update (lower4 y0 1) (lagW3 2) t1 :=
        lower4_updateOrbit1_eq_update y0 hy0 priv12_1 1 (lagW3 2) (lagW3_ne_top4V 2) t1
          (fun v hw ↦ by
            have h := priv12_1_lower_iff 1 v (by decide)
            exact ⟨fun he ↦ (h.mp ⟨hw, he⟩).2, fun hv ↦ by subst hv; exact (h.mpr ⟨Or.inl rfl, rfl⟩).2⟩)
      have hlow0 : lower4 y1 0 = lower4 y0 0 :=
        lower4_updateOrbit1_of_not_mem y0 hy0 priv12_1 0 t1 (fun v hw he ↦ by
          rcases ((priv12_1_lower_iff 0 v (by decide)).mp ⟨hw, he⟩).1 with h | h <;> exact absurd h (by decide))
      have hlow4 : lower4 y1 4 = lower4 y 4 := by
        rw [← hlow4_eq]
        exact lower4_updateOrbit1_of_not_mem y0 hy0 priv12_1 4 t1 (fun v hw he ↦ by
          rcases ((priv12_1_lower_iff 4 v (by decide)).mp ⟨hw, he⟩).1 with h | h <;> exact absurd h (by decide))
      have hlow2A : eval y1 (lowerA4 (polyFn Q) 2) = eval y1 (lowerA4 (polyFn Q) 1) := by
        have h12 : eval y1 (deltaMap 1 (lowerA4 (polyFn Q) 1)) =
            eval y1 (deltaMap 1 (lowerA4 (polyFn Q) 2)) :=
          congrArg (eval y1) (delta_lowerA_pair (polyFn Q) 1)
        have hev (R : InitRing K) : eval y1 (deltaMap 1 R) = eval y1 R := by
          rw [deltaMap, eval_rename]; exact congrArg (fun f ↦ eval f R) (funext hy1)
        rw [hev, hev] at h12
        exact h12.symm
      have hlow2B : eval y1 (lowerB4 (polyFn Q) 2) = eval y1 (lowerB4 (polyFn Q) 1) := by
        have h12 : eval y1 (deltaMap 1 (lowerB4 (polyFn Q) 1)) =
            eval y1 (deltaMap 1 (lowerB4 (polyFn Q) 2)) :=
          congrArg (eval y1) (delta_lowerB_pair (polyFn Q) 1)
        have hev (R : InitRing K) : eval y1 (deltaMap 1 R) = eval y1 R := by
          rw [deltaMap, eval_rename]; exact congrArg (fun f ↦ eval f R) (funext hy1)
        rw [hev, hev] at h12
        exact h12.symm
      have hA1_eq : eval y1 (lowerA4 (polyFn Q) 1) =
          eval (update (lower4 y 1) (lagW3 2) 0) (pderiv (lagW3 2) (pderiv top4V Q)) * t1 +
            eval (update (lower4 y 1) (lagW3 2) 0) (pderiv top4V Q) := by
        rw [(eval_lower4_eq_pderiv_killVarBT hMA y1 1).1, hlow1, hA1_t, hlow1_eq]
      have hB1_eq : eval y1 (lowerB4 (polyFn Q) 1) =
          eval (update (lower4 y 1) (lagW3 2) 0) (pderiv (lagW3 2) (killVarBT top4V Q)) * t1 +
            eval (update (lower4 y 1) (lagW3 2) 0) (killVarBT top4V Q) := by
        rw [(eval_lower4_eq_pderiv_killVarBT hMA y1 1).2, hlow1, hB1_t, hlow1_eq]
      have hA0_eq : eval y1 (lowerA4 (polyFn Q) 0) = eval y0 (lowerA4 (polyFn Q) 0) := by
        rw [(eval_lower4_eq_pderiv_killVarBT hMA y1 0).1, hlow0,
          ← (eval_lower4_eq_pderiv_killVarBT hMA y0 0).1]
      have hB0_eq : eval y1 (lowerB4 (polyFn Q) 0) = eval y0 (lowerB4 (polyFn Q) 0) := by
        rw [(eval_lower4_eq_pderiv_killVarBT hMA y1 0).2, hlow0,
          ← (eval_lower4_eq_pderiv_killVarBT hMA y0 0).2]
      have hA4_eq : eval y1 (lowerA4 (polyFn Q) 4) = eval y (lowerA4 (polyFn Q) 4) := by
        rw [(eval_lower4_eq_pderiv_killVarBT hMA y1 4).1, hlow4,
          ← (eval_lower4_eq_pderiv_killVarBT hMA y 4).1]
      have hB4_eq : eval y1 (lowerB4 (polyFn Q) 4) = eval y (lowerB4 (polyFn Q) 4) := by
        rw [(eval_lower4_eq_pderiv_killVarBT hMA y1 4).2, hlow4,
          ← (eval_lower4_eq_pderiv_killVarBT hMA y 4).2]
      have hlow_all : ∀ m : Fin 5, m ≠ 3 → eval y1 (lowerA4 (polyFn Q) m) ≠ 0 := by
        intro m hm
        rcases fin5_eq_cases m with rfl | rfl | rfl | rfl | rfl
        · rw [hA0_eq]; exact hA0
        · rw [hA1_eq]; exact ht1
        · rw [hlow2A, hA1_eq]; exact ht1
        · exact (hm rfl).elim
        · rw [hA4_eq]; exact hA4
      rw [eval_poly_aeval_v4]
      have hprof : (fun v ↦ (gU v).eval
          (-(eval (update (lower4 y 1) (lagW3 2) 0) (pderiv (lagW3 2) (killVarBT top4V Q)) * t1 +
              eval (update (lower4 y 1) (lagW3 2) 0) (killVarBT top4V Q)) /
            (eval (update (lower4 y 1) (lagW3 2) 0) (pderiv (lagW3 2) (pderiv top4V Q)) * t1 +
              eval (update (lower4 y 1) (lagW3 2) 0) (pderiv top4V Q)))) =
          upperProfileFace Q y1 3 := by
        funext v
        by_cases hv0 : v = lagW3 0
        · subst hv0
          have hw4 : weight (Fin.insertNth (3 : Fin 5) true (lagW3 0)) = 4 := by decide
          have hnot4 : ¬ weight (Fin.insertNth (3 : Fin 5) true (lagW3 0)) < 4 := by omega
          dsimp only [gU, upperProfileFace]
          rw [if_pos rfl, Polynomial.eval_C, dif_neg hnot4, if_pos hw4, face3_missCoord.1, hA0_eq, hB0_eq]
        · by_cases hv1 : v = lagW3 1
          · subst hv1
            have hw4 : weight (Fin.insertNth (3 : Fin 5) true (lagW3 1)) = 4 := by decide
            have hnot4 : ¬ weight (Fin.insertNth (3 : Fin 5) true (lagW3 1)) < 4 := by omega
            have hne : lagW3 1 ≠ lagW3 0 := by decide
            dsimp only [gU, upperProfileFace]
            rw [if_neg hne, if_pos (Or.inl rfl), Polynomial.eval_X, dif_neg hnot4, if_pos hw4,
              face3_missCoord.2.1, hA1_eq, hB1_eq]
          · by_cases hv2 : v = lagW3 2
            · subst hv2
              have hw4 : weight (Fin.insertNth (3 : Fin 5) true (lagW3 2)) = 4 := by decide
              have hnot4 : ¬ weight (Fin.insertNth (3 : Fin 5) true (lagW3 2)) < 4 := by omega
              have hne : lagW3 2 ≠ lagW3 0 := by decide
              dsimp only [gU, upperProfileFace]
              rw [if_neg hne, if_pos (Or.inr rfl), Polynomial.eval_X, dif_neg hnot4, if_pos hw4,
                face3_missCoord.2.2.1, hlow2A, hlow2B, hA1_eq, hB1_eq]
            · by_cases hv3 : v = lagW3 3
              · subst hv3
                have hw4 : weight (Fin.insertNth (3 : Fin 5) true (lagW3 3)) = 4 := by decide
                have hnot4 : ¬ weight (Fin.insertNth (3 : Fin 5) true (lagW3 3)) < 4 := by omega
                have hne0 : lagW3 3 ≠ lagW3 0 := by decide
                have hne12 : ¬ (lagW3 3 = lagW3 1 ∨ lagW3 3 = lagW3 2) := by decide
                dsimp only [gU, upperProfileFace]
                rw [if_neg hne0, if_neg hne12, if_pos rfl, Polynomial.eval_C, dif_neg hnot4, if_pos hw4,
                  face3_missCoord.2.2.2, hA4_eq, hB4_eq]
              · have hnot4 : weight (Fin.insertNth (3 : Fin 5) true v) ≠ 4 := fun h4 ↦ by
                  rcases (face3_lag_weights v).mp h4 with h | h | h | h
                  · exact hv0 h
                  · exact hv1 h
                  · exact hv2 h
                  · exact hv3 h
                dsimp only [gU, upperProfileFace]
                rw [if_neg hv0, if_neg (by rintro (h | h); exact hv1 h; exact hv2 h), if_neg hv3]
                by_cases hw : weight (Fin.insertNth (3 : Fin 5) true v) < 4
                · rw [dif_pos hw, dif_pos hw, Polynomial.eval_C]
                  have hidem : ∀ N : InitialVertex 4, deltaRep 1 (deltaRep 1 N) = deltaRep 1 N := by
                    decide
                  simp only [y1, y0, updateOrbit1, priv12_1_upper3_ne v hw, priv12_0_upper3_ne v hw,
                    ite_false, hidem, hy]
                · rw [dif_neg hw, dif_neg hw, if_neg hnot4]
                  exact Polynomial.eval_zero
      rw [hprof]
      exact hPvan y1 hy1 hlow_all
    have he := congrArg (Polynomial.eval u) hfU
    rw [Polynomial.eval_zero, eval_poly_aeval_v4] at he
    refine Eq.trans (congrArg (fun f ↦ eval f P) (funext fun v ↦ ?_)) he
    dsimp only [gU]
    split_ifs <;> simp
  obtain ⟨hdet0, hA0_t, hB0_t⟩ :=
    lowerVal4_update_mobius hMA (lower4 y 0) (lagW3 2) (lagW3_ne_top4V 2)
  let gL : Vertex 4 → Polynomial K := fun v ↦
    if v = lagW3 0 then Polynomial.X
    else if v = lagW3 1 ∨ v = lagW3 2 then Polynomial.C u
    else if v = lagW3 3 then
      Polynomial.C (-eval y (lowerB4 (polyFn Q) 4) / eval y (lowerA4 (polyFn Q) 4))
    else if h : weight (Fin.insertNth (3 : Fin 5) true v) < 4 then
      Polynomial.C (y ⟨Fin.insertNth 3 true v, h⟩)
    else 0
  have hfL : (aeval (R := K)) gL P = 0 := by
    apply mobius_kill (hdet0.symm ▸ hdisc0)
    intro t0 ht0
    have hlow0 : lower4 (updateOrbit1 y priv12_0 t0) 0 = update (lower4 y 0) (lagW3 2) t0 :=
      lower4_updateOrbit1_eq_update y hy priv12_0 0 (lagW3 2) (lagW3_ne_top4V 2) t0
        (fun v hw ↦ by
          have h := priv12_0_lower_iff 0 v (by decide)
          exact ⟨fun he ↦ (h.mp ⟨hw, he⟩).2, fun hv ↦ by subst hv; exact (h.mpr ⟨rfl, rfl⟩).2⟩)
    have hA0_eq : eval (updateOrbit1 y priv12_0 t0) (lowerA4 (polyFn Q) 0) =
        eval (update (lower4 y 0) (lagW3 2) 0) (pderiv (lagW3 2) (pderiv top4V Q)) * t0 +
          eval (update (lower4 y 0) (lagW3 2) 0) (pderiv top4V Q) := by
      rw [(eval_lower4_eq_pderiv_killVarBT hMA _ 0).1, hlow0, hA0_t]
    have hB0_eq : eval (updateOrbit1 y priv12_0 t0) (lowerB4 (polyFn Q) 0) =
        eval (update (lower4 y 0) (lagW3 2) 0) (pderiv (lagW3 2) (killVarBT top4V Q)) * t0 +
          eval (update (lower4 y 0) (lagW3 2) 0) (killVarBT top4V Q) := by
      rw [(eval_lower4_eq_pderiv_killVarBT hMA _ 0).2, hlow0, hB0_t]
    have hA0_ne : eval (updateOrbit1 y priv12_0 t0) (lowerA4 (polyFn Q) 0) ≠ 0 := by
      rw [hA0_eq]; exact ht0
    rw [eval_poly_aeval_v4]
    refine Eq.trans (congrArg (fun f ↦ eval f P) (funext fun v ↦ ?_)) (step1 t0 hA0_ne)
    dsimp only [gL]
    split_ifs <;> simp [hA0_eq, hB0_eq]
  have he := congrArg (Polynomial.eval l0) hfL
  rw [Polynomial.eval_zero, eval_poly_aeval_v4] at he
  refine Eq.trans (congrArg (fun f ↦ eval f P) (funext fun v ↦ ?_)) he
  dsimp only [gL]
  split_ifs <;> simp

private def van12GoodPoly (Q : MvPolynomial (Vertex 4) K) : InitRing K :=
  deltaMap 1 (lowerA4 (polyFn Q) 4 * initPrivateDisc Q 3 1 * initPrivateDisc Q 3 0)

private theorem van12GoodPoly_ne_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg2 : normG Q x 2 ≠ 0) : van12GoodPoly Q ≠ 0 := by
  intro hz
  have he := congrArg (eval (baseInit x)) hz
  rw [van12GoodPoly, eval_deltaMap_layered, map_mul, map_mul, map_zero,
    eval_lowerA4_derivative hMA, (eval_layB_A_B hMA x 4).1,
    eval_initPrivateDisc, eval_initPrivateDisc] at he
  have hi1 : lagIndex ((3 : Fin 5).succAbove 1) 3 = 2 := by decide
  have hi0 : lagIndex ((3 : Fin 5).succAbove 0) 3 = 2 := by decide
  have h1 : eval (lower4 (baseInit x) ((3 : Fin 5).succAbove 1))
      (privateDisc Q (lagW3 (lagIndex ((3 : Fin 5).succAbove 1) 3)) top4V) =
      -normG Q x 2 * eval x (allDegA Q) ^ 2 := by
    rw [hi1]; exact eval_privateDisc_layered hMA hΔ hα hA ((3 : Fin 5).succAbove 1) 2
  have h0 : eval (lower4 (baseInit x) ((3 : Fin 5).succAbove 0))
      (privateDisc Q (lagW3 (lagIndex ((3 : Fin 5).succAbove 0) 3)) top4V) =
      -normG Q x 2 * eval x (allDegA Q) ^ 2 := by
    rw [hi0]; exact eval_privateDisc_layered hMA hΔ hα hA ((3 : Fin 5).succAbove 0) 2
  rw [h1, h0] at he
  have hng : -normG Q x 2 * eval x (allDegA Q) ^ 2 ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hg2) (pow_ne_zero 2 hA)
  exact mul_ne_zero (mul_ne_zero hA hng) hng he

private theorem sigma12_direct3_mem :
    ∀ v : Vertex 4, v ≠ top4V → v ≠ lagW3 0 → v ≠ lagW3 1 → v ≠ lagW3 2 → v ≠ lagW3 3 →
      weight (Fin.insertNth (3 : Fin 5) true v) < 4 := by decide

private theorem sigma12_direct3_delta :
    ∀ (v : Vertex 4) (h : weight (Fin.insertNth (3 : Fin 5) true v) < 4),
      deltaRep 1 ⟨Fin.insertNth 3 true v, h⟩ =
        ⟨Fin.insertNth 3 true (sigma12Vertex v), by
          rw [show weight (Fin.insertNth (3 : Fin 5) true (sigma12Vertex v)) =
            weight (Fin.insertNth (3 : Fin 5) true v) by
              have : ∀ w : Vertex 4, weight (Fin.insertNth (3 : Fin 5) true (sigma12Vertex w)) =
                weight (Fin.insertNth (3 : Fin 5) true w) := by decide
              exact this v]
          exact h⟩ := by decide

private theorem lower4_delta1_sigma12_wt :
    ∀ m' : Fin 5, m' = 3 ∨ m' = 4 → ∀ u : Vertex 4,
      weight (Fin.insertNth m' false (sigma12Vertex u)) = weight (Fin.insertNth m' false u) := by
  intro m' hm'
  rcases hm' with rfl | rfl <;> decide

private theorem lower4_delta1_sigma12_rep :
    ∀ (m' : Fin 5) (hm' : m' = 3 ∨ m' = 4) (w : Vertex 4)
      (h1 : weight (Fin.insertNth m' false (sigma12Vertex w)) < 4)
      (h2 : weight (Fin.insertNth m' false w) < 4),
      deltaRep 1 ⟨Fin.insertNth m' false (sigma12Vertex w), h1⟩ =
        deltaRep 1 ⟨Fin.insertNth m' false w, h2⟩ := by
  intro m' hm'
  rcases hm' with rfl | rfl <;> decide

private theorem lower4_delta1_sigma12 (y : InitialData 4 K) (hy : ∀ M, y (deltaRep 1 M) = y M)
    (m : Fin 5) (hm : m = 3 ∨ m = 4) (v : Vertex 4) :
    lower4 y m (sigma12Vertex v) = lower4 y m v := by
  unfold lower4 ext0
  have hw := lower4_delta1_sigma12_wt m hm v
  split_ifs with h1 h2
  · rw [← hy ⟨Fin.insertNth m false (sigma12Vertex v), h1⟩,
      ← hy ⟨Fin.insertNth m false v, h2⟩,
      lower4_delta1_sigma12_rep m hm v h1 h2]
  · omega
  · omega
  · rfl

private theorem sigma12Map_pderiv_ne_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {x : Fin 4 → K} (hA : eval x (allDegA Q) ≠ 0) :
    sigma12Map (pderiv top4V Q) ≠ 0 := by
  intro hz
  have he := congrArg (eval (lower4 (baseInit x) 0)) hz
  rw [sigma12Map, eval_rename, map_zero] at he
  have heq : (lower4 (baseInit x) 0 ∘ sigma12Vertex) = lower4 (baseInit x) 0 := by
    funext v
    have hw5 : ∀ u : Vertex 4, weight (Fin.insertNth (0 : Fin 5) false (sigma12Vertex u)) =
        weight (Fin.insertNth (0 : Fin 5) false u) := by decide
    simp only [Function.comp_apply, lower4, ext0, baseInit, layB, w3PerturbInit, hw5]
    split_ifs <;> simp [hw5]
  rw [heq, (eval_layB_A_B hMA x 0).1] at he
  exact hA he

private theorem degreeOf_sigma12Map_lagW3_3 {P : MvPolynomial (Vertex 4) K}
    (hMA : ∀ v, P.degreeOf v ≤ 1) : (sigma12Map P).degreeOf (lagW3 3) ≤ 1 := by
  have hpre : ∀ w : Vertex 4, sigma12Vertex w = lagW3 3 → w = lagW3 3 := by decide
  rw [degreeOf_le_iff]
  intro m hm
  obtain ⟨d, hd, hdc⟩ := coeff_rename_ne_zero sigma12Vertex P m (mem_support_iff.mp hm)
  rw [← hd, Finsupp.mapDomain_apply, Finsupp.sum_fintype _ _ (by simp)]
  have hsum : ∑ w : Vertex 4, (if sigma12Vertex w = lagW3 3 then d w else 0) = d (lagW3 3) := by
    rw [Finset.sum_eq_single (lagW3 3)]
    · simp [sigma12Vertex, lagW3]
    · intro w _ hw; rw [if_neg (fun he ↦ hw (hpre w he))]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcomp : (∑ a : Vertex 4, (Finsupp.single (sigma12Vertex a) (d a)) (lagW3 3)) = d (lagW3 3) := by
    convert hsum using 2 with a
    simp [Finsupp.single_apply, eq_comm]
  rw [hcomp]
  exact (monomial_le_degreeOf (lagW3 3) (mem_support_iff.mpr hdc)).trans (hMA _)

private theorem sigma12Vertex_eq_top4V :
    ∀ w : Vertex 4, sigma12Vertex w = top4V → w = top4V := by decide

private theorem degreeOf_sigma12Map_top {P : MvPolynomial (Vertex 4) K}
    (htop : P.degreeOf top4V = 0) : (sigma12Map P).degreeOf top4V = 0 := by
  have hnot : top4V ∉ (sigma12Map P).vars := by
    intro hv
    obtain ⟨w, hw, he⟩ := mem_vars_rename sigma12Vertex _ hv
    have hwtop : w = top4V := sigma12Vertex_eq_top4V w he
    subst hwtop
    exact (mem_vars_iff_degreeOf_ne_zero.mp hw) htop
  by_contra hn; exact hnot (mem_vars_iff_degreeOf_ne_zero.mpr hn)

/-- Face-3 pullback of a 4-cube polynomial to `InitRing K`, with `u = l₁ = l₂` and `l₀` as parameters. -/
private def face3Sub (u l0 : K) : MvPolynomial (Vertex 4) K →ₐ[K] InitRing K :=
  aeval (fun v : Vertex 4 ↦
    if v = lagW3 0 then C l0
    else if v = lagW3 1 ∨ v = lagW3 2 then C u
    else if v = lagW3 3 then 0
    else if h : weight (Fin.insertNth (3 : Fin 5) true v) < 4 then
      X (deltaRep 1 ⟨Fin.insertNth 3 true v, h⟩)
    else 0)

/-- If `R` is `Σ₁₂`-invariant with `degreeOf (lagW3 3) = 0` and `degreeOf top4V = 0`, and
`face3Sub u l0 R = 0` for all `u, l0`, then `R = 0`. -/
private theorem eq_zero_of_face3Sub_eq_zero [Infinite K] {R : MvPolynomial (Vertex 4) K}
    (hsig : sigma12Map R = R) (hl3 : R.degreeOf (lagW3 3) = 0) (htop : R.degreeOf top4V = 0)
    (hsub : ∀ u l0 : K, face3Sub u l0 R = 0) : R = 0 := by
  apply MvPolynomial.funext
  intro w
  let y : InitialData 4 K := fun M ↦
    if M.1 3 = true then w (sigma12Vertex (Fin.removeNth 3 M.1)) else 0
  have harg : ∀ v : Vertex 4, v ≠ lagW3 3 → v ≠ top4V →
      eval y (face3Sub (w (lagW3 1)) (w (lagW3 0)) (X v)) = w (sigma12Vertex v) := by
    intro v hv3 hvtop
    simp only [face3Sub, aeval_X]
    by_cases hv0 : v = lagW3 0
    · subst hv0; simp [sigma12Vertex, lagW3]
    · by_cases hv12 : v = lagW3 1 ∨ v = lagW3 2
      · have h12 : sigma12Vertex (lagW3 1) = lagW3 1 ∧ sigma12Vertex (lagW3 2) = lagW3 1 := by decide
        have hne10 : lagW3 1 ≠ lagW3 0 := by decide
        have hne20 : lagW3 2 ≠ lagW3 0 := by decide
        rcases hv12 with rfl | rfl <;> simp [h12, hne10, hne20]
      · have hw := sigma12_direct3_mem v hvtop hv0 (fun h ↦ hv12 (Or.inl h))
          (fun h ↦ hv12 (Or.inr h)) hv3
        simp only [hv0, hv12, hv3, ite_false, hw, dite_true, eval_X, y]
        have h3t : (deltaRep 1 ⟨Fin.insertNth (3 : Fin 5) true v, hw⟩).1 3 = true := by
          rw [sigma12_direct3_delta v hw]; simp
        have hrm : Fin.removeNth 3 (deltaRep 1 ⟨Fin.insertNth (3 : Fin 5) true v, hw⟩).1 =
            sigma12Vertex v := by
          rw [sigma12_direct3_delta v hw]; simp
        rw [if_pos h3t, hrm, sigma12Vertex_idem]
  have hev : eval (w ∘ sigma12Vertex) R = eval w R := by
    conv_rhs => rw [← hsig]
    rw [sigma12Map, eval_rename]
  rw [map_zero, ← hev]
  have heq : eval (fun v ↦ eval y (face3Sub (w (lagW3 1)) (w (lagW3 0)) (X v))) R =
      eval (w ∘ sigma12Vertex) R := by
    have h1 : eval₂ (RingHom.id K) (fun v ↦ eval y (face3Sub (w (lagW3 1)) (w (lagW3 0)) (X v))) R =
        eval₂ (RingHom.id K) (w ∘ sigma12Vertex) R :=
      eval₂_eq_of_two_degreeOf_zero (RingHom.id K) hl3 htop harg
    simpa only [eval₂_id] using h1
  rw [← heq]
  have h0 := congrArg (eval y) (hsub (w (lagW3 1)) (w (lagW3 0)))
  rw [map_zero, face3Sub, RegCascade.eval_aeval_rc] at h0
  rw [← h0]
  refine congrArg (fun f ↦ eval f R) (funext fun v ↦ ?_)
  simp only [face3Sub, aeval_X]

private theorem sigma12Vertex_eq_lag :
    (∀ v : Vertex 4, sigma12Vertex v = lagW3 0 → v = lagW3 0) ∧
    (∀ v : Vertex 4, sigma12Vertex v = lagW3 1 → v = lagW3 1 ∨ v = lagW3 2) ∧
    (∀ v : Vertex 4, sigma12Vertex v = lagW3 2 → v = lagW3 1 ∨ v = lagW3 2) ∧
    (∀ v : Vertex 4, sigma12Vertex v = lagW3 3 → v = lagW3 3) := by decide

private theorem eval_sigma12_face3_pt (y : InitialData 4 K) (hy : ∀ M, y (deltaRep 1 M) = y M)
    (u l0 l3 : K) (P : MvPolynomial (Vertex 4) K) :
    let pt : Vertex 4 → K := fun v ↦
      if v = lagW3 0 then l0
      else if v = lagW3 1 ∨ v = lagW3 2 then u
      else if v = lagW3 3 then l3
      else if h : weight (Fin.insertNth (3 : Fin 5) true v) < 4 then y ⟨Fin.insertNth 3 true v, h⟩
      else 0
    eval pt (sigma12Map P) = eval pt P := by
  intro pt
  rw [sigma12Map, eval_rename]
  refine congrArg (fun f ↦ eval f P) (funext fun v ↦ ?_)
  by_cases hv0 : v = lagW3 0
  · subst hv0; simp [pt, sigma12Vertex, lagW3]
  · by_cases hv12 : v = lagW3 1 ∨ v = lagW3 2
    · have h12 : sigma12Vertex (lagW3 1) = lagW3 1 ∧ sigma12Vertex (lagW3 2) = lagW3 1 := by decide
      have hne10 : lagW3 1 ≠ lagW3 0 := by decide
      have hne20 : lagW3 2 ≠ lagW3 0 := by decide
      rcases hv12 with rfl | rfl <;> simp [pt, h12, hne10, hne20]
    · by_cases hv3 : v = lagW3 3
      · subst hv3; simp [pt, sigma12Vertex, lagW3]
      · by_cases hvtop : v = top4V
        · subst hvtop
          have ht : ¬ weight (Fin.insertNth (3 : Fin 5) true top4V) < 4 := by decide
          simp [pt, sigma12Vertex, top4V, lagW3, ht]
        · have hw := sigma12_direct3_mem v hvtop hv0 (fun h ↦ hv12 (Or.inl h))
            (fun h ↦ hv12 (Or.inr h)) hv3
          have hne0 : sigma12Vertex v ≠ lagW3 0 := fun he ↦ hv0 (sigma12Vertex_eq_lag.1 v he)
          have hne1 : sigma12Vertex v ≠ lagW3 1 := fun he ↦ hv12 (sigma12Vertex_eq_lag.2.1 v he)
          have hne2 : sigma12Vertex v ≠ lagW3 2 := fun he ↦ hv12 (sigma12Vertex_eq_lag.2.2.1 v he)
          have hne3 : sigma12Vertex v ≠ lagW3 3 := fun he ↦ hv3 (sigma12Vertex_eq_lag.2.2.2 v he)
          have hws : weight (Fin.insertNth (3 : Fin 5) true (sigma12Vertex v)) < 4 := by
            have : ∀ w : Vertex 4, weight (Fin.insertNth (3 : Fin 5) true (sigma12Vertex w)) =
              weight (Fin.insertNth (3 : Fin 5) true w) := by decide
            rw [this]; exact hw
          simp only [Function.comp_apply, pt, hv0, hv12, hv3, hne0, hne1, hne2, hne3,
            or_self, ite_false, hw, hws, dite_true]
          rw [← hy ⟨Fin.insertNth 3 true (sigma12Vertex v), hws⟩,
            ← hy ⟨Fin.insertNth 3 true v, hw⟩,
            sigma12_direct3_delta v hw, sigma12_direct3_delta (sigma12Vertex v) hws]
          congr 1
          apply Subtype.ext
          dsimp only
          rw [sigma12Vertex_idem]

/-- Under `VAN(12)`, the ratio `B|_{Σ₁₂} / A|_{Σ₁₂}` depends only on `Σ₁₂`-slots with `v 3 = true`. -/
private theorem van12_sigma12_ratio_vars_bit3 [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0)
    {x : Fin 4 → K} (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hA : eval x (allDegA Q) ≠ 0) (hg2 : normG Q x 2 ≠ 0)
    (hvan12A : deltaMap 1 (hatA Q 3) = 0) (hvan12B : deltaMap 1 (hatB Q 3) = 0) :
    ∃ c1 c0 : MvPolynomial (Vertex 4) K, c1 ≠ 0 ∧
      (∀ v ∈ c1.vars, v 3 = true ∧ v ≠ top4V ∧ sigma12Vertex v = v) ∧
      (∀ v ∈ c0.vars, v 3 = true ∧ v ≠ top4V ∧ sigma12Vertex v = v) ∧
      c1 * sigma12Map (killVarBT top4V Q) = c0 * sigma12Map (pderiv top4V Q) := by
  classical
  let Asig := sigma12Map (pderiv top4V Q)
  let Bsig := sigma12Map (killVarBT top4V Q)
  have hAsig_ne : Asig ≠ 0 := sigma12Map_pderiv_ne_zero hMA hA
  have hAsig_top : Asig.degreeOf top4V = 0 :=
    degreeOf_sigma12Map_top (degreeOf_pderiv_self_eq_zero_bt (hMA top4V))
  have hAsig_l3 : Asig.degreeOf (lagW3 3) ≤ 1 :=
    degreeOf_sigma12Map_lagW3_3 (fun v ↦ (pderiv_degreeOf_le_bt top4V v Q).trans (hMA v))
  let P1 := pderiv (lagW3 3) Asig
  let P0 := killVarBT (lagW3 3) Asig
  have hAsig_split : Asig = P0 + X (lagW3 3) * P1 := eq_killVarBT_add_X_mul_pderiv hAsig_l3
  have hP1_sig : sigma12Map P1 = P1 := by
    have hvars : ∀ v ∈ P1.vars, sigma12Vertex v = v := by
      intro v hv
      have hv' : v ∈ Asig.vars := by
        rw [mem_vars_iff_degreeOf_ne_zero] at hv ⊢
        intro hz; apply hv
        exact Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt (lagW3 3) v Asig).trans hz.le)
      obtain ⟨u, _, rfl⟩ := mem_vars_rename sigma12Vertex _ hv'
      exact sigma12Vertex_idem u
    apply MvPolynomial.funext; intro z
    rw [sigma12Map, eval_rename]
    exact eval_eq_of_vars_eq (fun v hv ↦ by simp [hvars v hv])
  have hPvan : ∀ y : InitialData 4 K, (∀ M, y (deltaRep 1 M) = y M) →
      (∀ m : Fin 5, m ≠ 3 → eval y (lowerA4 (polyFn Q) m) ≠ 0) →
      eval (upperProfileFace Q y 3) (pderiv top4V Q) = 0 :=
    fun y hy hlow ↦ (eval_upperProfileFace_eq_zero_of_deltaMap hMA 1 3 hvan12A hvan12B y hy hlow).1
  have hP1_exists : ∃ u0 l00 : K, face3Sub u0 l00 P1 ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hP1_zero : P1 = 0 := eq_zero_of_face3Sub_eq_zero hP1_sig
      (degreeOf_pderiv_self_eq_zero_bt hAsig_l3)
      (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans hAsig_top.le)) hall
    have hP0_eq : Asig = P0 := by rw [hAsig_split, hP1_zero, mul_zero, add_zero]
    have hgood_ne := van12GoodPoly_ne_zero hMA hΔ hα hA hg2
    have hP0_sub_zero (u l0 : K) : face3Sub u l0 P0 = 0 := by
      have hprod : van12GoodPoly Q * face3Sub u l0 P0 = 0 := by
        apply MvPolynomial.funext
        intro y_raw
        let y : InitialData 4 K := fun M ↦ y_raw (deltaRep 1 M)
        have hy : ∀ M, y (deltaRep 1 M) = y M := by
          intro M; have hidem : ∀ N : InitialVertex 4, deltaRep 1 (deltaRep 1 N) = deltaRep 1 N := by decide
          simp [y, hidem]
        have hev_delta (R : InitRing K) : eval y_raw (deltaMap 1 R) = eval y R := by
          rw [deltaMap, eval_rename]; rfl
        have hsub_y : eval y_raw (face3Sub u l0 P0) = eval y (face3Sub u l0 P0) := by
          rw [face3Sub, RegCascade.eval_aeval_rc, RegCascade.eval_aeval_rc]
          refine congrArg (fun f ↦ eval f P0) (funext fun v ↦ ?_)
          split_ifs <;> simp [y, hy]
        simp only [map_mul, map_zero, van12GoodPoly, hev_delta]
        by_cases hg : eval y (lowerA4 (polyFn Q) 4) * eval y (initPrivateDisc Q 3 1) *
            eval y (initPrivateDisc Q 3 0) = 0
        · rw [hg, zero_mul]
        · have hA4' : eval y (lowerA4 (polyFn Q) 4) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hg)
          have hd1' : eval (lower4 y 1) (privateDisc Q (lagW3 2) top4V) ≠ 0 := by
            have := right_ne_zero_of_mul (left_ne_zero_of_mul hg)
            rw [eval_initPrivateDisc] at this
            simpa [show ((3 : Fin 5).succAbove 1) = 1 by decide,
              show lagIndex (1 : Fin 5) 3 = 2 by decide] using this
          have hd0' : eval (lower4 y 0) (privateDisc Q (lagW3 2) top4V) ≠ 0 := by
            have := right_ne_zero_of_mul hg
            rw [eval_initPrivateDisc] at this
            simpa [show ((3 : Fin 5).succAbove 0) = 0 by decide,
              show lagIndex (0 : Fin 5) 3 = 2 by decide] using this
          have hvan := van12_face3_eliminate_u_l0 hMA hPvan y hy hA4' hd1' hd0' u l0
          rw [hsub_y, face3Sub, RegCascade.eval_aeval_rc]
          have hP0_top : P0.degreeOf top4V = 0 := by rw [← hP0_eq]; exact hAsig_top
          have hsame : eval (fun v ↦ eval y (if v = lagW3 0 then C l0
                else if v = lagW3 1 ∨ v = lagW3 2 then C u
                else if v = lagW3 3 then 0
                else if h : weight (Fin.insertNth (3 : Fin 5) true v) < 4 then
                  X (deltaRep 1 ⟨Fin.insertNth 3 true v, h⟩) else 0)) P0 =
              eval (fun v : Vertex 4 ↦
                if v = lagW3 0 then l0
                else if v = lagW3 1 ∨ v = lagW3 2 then u
                else if v = lagW3 3 then -eval y (lowerB4 (polyFn Q) 4) / eval y (lowerA4 (polyFn Q) 4)
                else if h : weight (Fin.insertNth (3 : Fin 5) true v) < 4 then y ⟨Fin.insertNth 3 true v, h⟩
                else 0) P0 := by
            refine eval₂_eq_of_two_degreeOf_zero (RingHom.id K) (degreeOf_killVarBT_self _ _) hP0_top ?_
            intro v hv3 hvtop
            by_cases hv0 : v = lagW3 0 <;> by_cases hv12 : v = lagW3 1 ∨ v = lagW3 2 <;>
              simp [hv0, hv12, hv3]
            split_ifs with hw
            · simp [hy]
            · simp
          rw [hsame, ← hP0_eq, eval_sigma12_face3_pt y hy, hvan, mul_zero]
      exact (mul_eq_zero.mp hprod).resolve_left hgood_ne
    apply hAsig_ne
    rw [hP0_eq]
    have hP0_sig : sigma12Map P0 = P0 := by
      rw [← hP0_eq]; simp only [Asig, sigma12Map, rename_rename]
      exact congrArg (fun f ↦ rename f (pderiv top4V Q)) (funext sigma12Vertex_idem)
    exact eq_zero_of_face3Sub_eq_zero hP0_sig (degreeOf_killVarBT_self _ _)
      (by rw [← hP0_eq]; exact hAsig_top) hP0_sub_zero
  obtain ⟨u0, l00, hC1_ne⟩ := hP1_exists
  let C1 : InitRing K := face3Sub u0 l00 P1
  let C0 : InitRing K := face3Sub u0 l00 P0
  have hprod_ne : van12GoodPoly Q * C1 ≠ 0 :=
    mul_ne_zero (van12GoodPoly_ne_zero hMA hΔ hα hA hg2) hC1_ne
  obtain ⟨y_base_raw, hy_base_ne⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod_ne
  have hid_init : deltaMap 1 (C1 * (-lowerB4 (polyFn Q) 4) + C0 * lowerA4 (polyFn Q) 4) = 0 := by
    have hprod : van12GoodPoly Q *
        deltaMap 1 (C1 * (-lowerB4 (polyFn Q) 4) + C0 * lowerA4 (polyFn Q) 4) = 0 := by
      apply MvPolynomial.funext
      intro y_raw
      let y : InitialData 4 K := fun M ↦ y_raw (deltaRep 1 M)
      have hy : ∀ M, y (deltaRep 1 M) = y M := by
        intro M; have hidem : ∀ N : InitialVertex 4, deltaRep 1 (deltaRep 1 N) = deltaRep 1 N := by decide
        simp [y, hidem]
      have hev_delta (R : InitRing K) : eval y_raw (deltaMap 1 R) = eval y R := by
        rw [deltaMap, eval_rename]; rfl
      simp only [map_mul, map_zero, van12GoodPoly, hev_delta]
      by_cases hg : eval y (lowerA4 (polyFn Q) 4) * eval y (initPrivateDisc Q 3 1) *
          eval y (initPrivateDisc Q 3 0) = 0
      · rw [hg, zero_mul]
      · have hA4' : eval y (lowerA4 (polyFn Q) 4) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hg)
        have hd1' : eval (lower4 y 1) (privateDisc Q (lagW3 2) top4V) ≠ 0 := by
          have := right_ne_zero_of_mul (left_ne_zero_of_mul hg)
          rw [eval_initPrivateDisc] at this
          simpa [show ((3 : Fin 5).succAbove 1) = 1 by decide,
            show lagIndex (1 : Fin 5) 3 = 2 by decide] using this
        have hd0' : eval (lower4 y 0) (privateDisc Q (lagW3 2) top4V) ≠ 0 := by
          have := right_ne_zero_of_mul hg
          rw [eval_initPrivateDisc] at this
          simpa [show ((3 : Fin 5).succAbove 0) = 0 by decide,
            show lagIndex (0 : Fin 5) 3 = 2 by decide] using this
        have hvan := van12_face3_eliminate_u_l0 hMA hPvan y hy hA4' hd1' hd0' u0 l00
        let pt : Vertex 4 → K := fun v ↦
          if v = lagW3 0 then l00
          else if v = lagW3 1 ∨ v = lagW3 2 then u0
          else if v = lagW3 3 then -eval y (lowerB4 (polyFn Q) 4) / eval y (lowerA4 (polyFn Q) 4)
          else if h : weight (Fin.insertNth (3 : Fin 5) true v) < 4 then y ⟨Fin.insertNth 3 true v, h⟩
          else 0
        have hP0_eval : eval y C0 = eval pt P0 := by
          rw [show C0 = face3Sub u0 l00 P0 from rfl, face3Sub, RegCascade.eval_aeval_rc]
          apply eval₂_eq_of_two_degreeOf_zero (RingHom.id K) (degreeOf_killVarBT_self _ _)
            (Nat.eq_zero_of_le_zero ((GlobalO1Branch2.degreeOf_killVarBT_le _ _ _).trans hAsig_top.le))
          intro v hv3 hvtop
          by_cases hv0 : v = lagW3 0 <;> by_cases hv12 : v = lagW3 1 ∨ v = lagW3 2 <;>
            simp [pt, hv0, hv12, hv3]
          split_ifs with hw
          · simp [hy]
          · simp
        have hP1_eval : eval y C1 = eval pt P1 := by
          rw [show C1 = face3Sub u0 l00 P1 from rfl, face3Sub, RegCascade.eval_aeval_rc]
          apply eval₂_eq_of_two_degreeOf_zero (RingHom.id K) (degreeOf_pderiv_self_eq_zero_bt hAsig_l3)
            (Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans hAsig_top.le))
          intro v hv3 hvtop
          by_cases hv0 : v = lagW3 0 <;> by_cases hv12 : v = lagW3 1 ∨ v = lagW3 2 <;>
            simp [pt, hv0, hv12, hv3]
          split_ifs with hw
          · simp [hy]
          · simp
        have hzero_pt : eval pt P0 + (-eval y (lowerB4 (polyFn Q) 4) / eval y (lowerA4 (polyFn Q) 4)) *
            eval pt P1 = 0 := by
          have h := congrArg (eval pt) hAsig_split
          rw [eval_sigma12_face3_pt y hy, hvan] at h
          simp only [map_add, map_mul, eval_X, pt,
            show lagW3 3 ≠ lagW3 0 by decide, show ¬ (lagW3 3 = lagW3 1 ∨ lagW3 3 = lagW3 2) by decide,
            ite_false, ite_true] at h
          exact h.symm
        have hclear : eval y (C1 * (-lowerB4 (polyFn Q) 4) + C0 * lowerA4 (polyFn Q) 4) = 0 := by
          simp only [map_add, map_mul, map_neg, hP0_eval, hP1_eval]
          have hmul := congrArg (· * eval y (lowerA4 (polyFn Q) 4)) hzero_pt
          rw [zero_mul] at hmul
          have hdiv : (-eval y (lowerB4 (polyFn Q) 4) / eval y (lowerA4 (polyFn Q) 4)) *
              eval y (lowerA4 (polyFn Q) 4) = -eval y (lowerB4 (polyFn Q) 4) :=
            div_mul_cancel₀ _ hA4'
          linear_combination hmul - eval pt P1 * hdiv
        rw [hclear, mul_zero]
    exact (mul_eq_zero.mp hprod).resolve_left (van12GoodPoly_ne_zero hMA hΔ hα hA hg2)
  let y_base : InitialData 4 K := fun M ↦ y_base_raw (deltaRep 1 M)
  let spec4 : InitRing K →ₐ[K] MvPolynomial (Vertex 4) K :=
    aeval (fun M : InitialVertex 4 ↦
      if M.1 4 = false then X (sigma12Vertex (Fin.removeNth 4 M.1))
      else C (y_base M))
  have hspec_delta (M : InitialVertex 4) :
      spec4 (X (deltaRep 1 M)) = spec4 (X M) := by
    simp only [spec4, aeval_X]
    have hb4 : (deltaRep 1 M).1 4 = M.1 4 := by revert M; decide
    rw [hb4]
    split_ifs with h4
    · have hrm : sigma12Vertex (Fin.removeNth 4 (deltaRep 1 M).1) =
          sigma12Vertex (Fin.removeNth 4 M.1) := by revert M; decide
      rw [hrm]
    · have hidem : ∀ N : InitialVertex 4, deltaRep 1 (deltaRep 1 N) = deltaRep 1 N := by decide
      simp [y_base, hidem]
  have hspec_deltaMap (R : InitRing K) : spec4 (deltaMap 1 R) = spec4 R := by
    induction R using MvPolynomial.induction_on with
    | C a => simp [deltaMap]
    | add p q hp hq => simp [hp, hq]
    | mul_X p M hp =>
      have hX : deltaMap 1 (X M : InitRing K) = X (deltaRep 1 M) := by simp [deltaMap]
      rw [map_mul, map_mul, map_mul, hX, hp, hspec_delta]
  have hspec_lowerA4 : spec4 (lowerA4 (polyFn Q) 4) = Asig := by
    rw [lowerA4_eq_aeval hMA, ← AlgHom.comp_apply, comp_aeval]
    change eval₂ C _ (pderiv top4V Q) = sigma12Map (pderiv top4V Q)
    rw [sigma12Map, rename_eq]
    apply eval₂_eq_of_degreeOf_zero_bt C (degreeOf_pderiv_self_eq_zero_bt (hMA top4V))
    intro v hv
    have hw : weight (Fin.insertNth (4 : Fin 5) false v) < 4 := lower4_of_ne_top 4 hv
    simp [lowerVec4, hw, spec4]
  have hspec_lowerB4 : spec4 (lowerB4 (polyFn Q) 4) = Bsig := by
    rw [lowerB4_eq_aeval hMA, ← AlgHom.comp_apply, comp_aeval]
    change eval₂ C _ (killVarBT top4V Q) = sigma12Map (killVarBT top4V Q)
    rw [sigma12Map, rename_eq]
    apply eval₂_eq_of_degreeOf_zero_bt C (degreeOf_killVarBT_self top4V Q)
    intro v hv
    have hw : weight (Fin.insertNth (4 : Fin 5) false v) < 4 := lower4_of_ne_top 4 hv
    simp [lowerVec4, hw, spec4]
  have hspec_vars (R : MvPolynomial (Vertex 4) K) :
      ∀ v ∈ (spec4 (face3Sub u0 l00 R)).vars, v 3 = true ∧ v ≠ top4V ∧ sigma12Vertex v = v := by
    have hX (w : Vertex 4) :
        ∀ v ∈ (spec4 (face3Sub u0 l00 (X w))).vars, v 3 = true ∧ v ≠ top4V ∧ sigma12Vertex v = v := by
      simp only [face3Sub, aeval_X]
      split_ifs with hw0 hw12 hw3 hlt
      · simp
      · simp
      · simp
      · rw [hspec_delta]
        simp only [spec4, aeval_X]
        split_ifs with hb4
        · intro v hv
          rw [vars_X, Finset.mem_singleton] at hv
          subst hv
          have hcheck : ∀ u : Vertex 4, weight (Fin.insertNth (3 : Fin 5) true u : Vertex 5) < 4 →
              (Fin.insertNth (3 : Fin 5) true u : Vertex 5) 4 = false →
              let s := sigma12Vertex (Fin.removeNth 4 (Fin.insertNth (3 : Fin 5) true u : Vertex 5))
              s 3 = true ∧ s ≠ top4V ∧ sigma12Vertex s = s := by decide
          exact hcheck w hlt hb4
        · simp
      · simp
    induction R using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      intro v hv
      rw [map_add, map_add] at hv
      rcases Finset.mem_union.mp (vars_add_subset _ _ hv) with h1 | h2
      · exact hp v h1
      · exact hq v h2
    | mul_X p w hp =>
      intro v hv
      rw [map_mul, map_mul] at hv
      rcases Finset.mem_union.mp (vars_mul _ _ hv) with h1 | h2
      · exact hp v h1
      · exact hX w v h2
  have hspec_C1_ne : spec4 C1 ≠ 0 := by
    intro hz
    have he := congrArg (eval (lower4 y_base 4)) hz
    rw [map_zero] at he
    have hcomp : eval (lower4 y_base 4) (spec4 C1) = eval y_base_raw C1 := by
      have hC1_delta : deltaMap 1 C1 = C1 := by
        have hX (w : Vertex 4) : deltaMap 1 (face3Sub u0 l00 (X w)) = face3Sub u0 l00 (X w) := by
          simp only [face3Sub, aeval_X]
          split_ifs with hw0 hw12 hw3 hlt
          · simp [deltaMap]
          · simp [deltaMap]
          · simp [deltaMap]
          · have hidem : ∀ N : InitialVertex 4, deltaRep 1 (deltaRep 1 N) = deltaRep 1 N := by
              decide
            simp [deltaMap, hidem]
          · simp [deltaMap]
        have hdelta_face3 (R : MvPolynomial (Vertex 4) K) :
            deltaMap 1 (face3Sub u0 l00 R) = face3Sub u0 l00 R := by
          induction R using MvPolynomial.induction_on with
          | C a => simp [face3Sub, deltaMap, MvPolynomial.algebraMap_eq]
          | add p q hp hq => simp [hp, hq]
          | mul_X p w hp => simp [map_mul, hp, hX]
        exact hdelta_face3 P1
      conv_rhs => rw [← hC1_delta, deltaMap, eval_rename]
      change eval (lower4 y_base 4) (spec4 C1) = eval y_base C1
      dsimp only [spec4]
      rw [RegCascade.eval_aeval_rc]
      refine congrArg (fun f ↦ eval f C1) (funext fun M ↦ ?_)
      split_ifs with hb4
      · simp only [eval_X]
        have hy_base : ∀ N, y_base (deltaRep 1 N) = y_base N := by
          intro N; have hidem : ∀ U : InitialVertex 4, deltaRep 1 (deltaRep 1 U) = deltaRep 1 U := by
            decide
          simp [y_base, hidem]
        rw [lower4_delta1_sigma12 y_base hy_base 4 (Or.inr rfl)]
        have hM : Fin.insertNth (4 : Fin 5) false (Fin.removeNth 4 M.1) = M.1 := by
          have hcheck : ∀ b : Vertex 5, b 4 = false →
              Fin.insertNth (4 : Fin 5) false (Fin.removeNth 4 b) = b := by decide
          exact hcheck M.1 hb4
        have hw : weight (Fin.insertNth (4 : Fin 5) false (Fin.removeNth 4 M.1)) < 4 := by
          rw [hM]; exact M.2
        simp only [lower4, ext0, hw, dite_true]
        congr 1; exact Subtype.ext hM
      · simp
    rw [hcomp] at he
    rw [map_mul] at hy_base_ne
    exact (right_ne_zero_of_mul hy_base_ne) he
  have hrel := congrArg spec4 hid_init
  rw [hspec_deltaMap, map_add, map_mul, map_mul, map_neg, hspec_lowerA4, hspec_lowerB4,
    map_zero] at hrel
  refine ⟨spec4 C1, spec4 C0, hspec_C1_ne, hspec_vars P1, hspec_vars P0, ?_⟩
  linear_combination -hrel

private theorem sigma12Vertex_rev_involutive :
    ∀ v : Vertex 4, sigma12Vertex v = v →
      sigma12Vertex (revVertex (sigma12Vertex (revVertex v))) = v := by decide

private theorem allDeg_q_B_add_p_A {Q : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0) (phi : CorePhiData Q) :
    phi.q.eval₂ C (X 3) * allDegB Q + phi.p.eval₂ C (X 3) * allDegA Q = 0 := by
  have hα4 : rename Fin.succ (allDegAlpha Q) ≠ 0 := fun hz ↦
    hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3) (by simpa using hz))
  have hmap (g : Polynomial K) :
      rename Fin.succ (g.eval₂ (C : K →+* MvPolynomial (Fin 3) K) (X 2)) =
        g.eval₂ (C : K →+* MvPolynomial (Fin 4) K) (X 3) := by
    induction g using Polynomial.induction_on' with
    | add a b ha hb => simp [ha, hb]
    | monomial n a => simp
  have hrel : rename Fin.succ (allDegAlpha Q) * phi.p.eval₂ C (X 3) +
      rename Fin.succ (allDegBeta Q) * phi.q.eval₂ C (X 3) = 0 := by
    have h := congrArg (rename Fin.succ) phi.alpha_p_add_beta_q
    simpa only [map_add, map_mul, map_zero, hmap] using h
  have hdisc : rename Fin.succ (allDegAlpha Q) * rename Fin.succ (allDegDelta Q) -
      rename Fin.succ (allDegBeta Q) * rename Fin.succ (allDegGamma Q) = 0 := by
    have h := congrArg (rename Fin.succ) hΔ
    simpa only [allDegDisc, map_sub, map_mul, map_zero] using h
  have hmul : rename Fin.succ (allDegAlpha Q) *
      (phi.q.eval₂ C (X 3) * allDegB Q + phi.p.eval₂ C (X 3) * allDegA Q) = 0 := by
    unfold allDegA allDegB
    linear_combination (rename Fin.succ (allDegAlpha Q) * X 0 + rename Fin.succ (allDegGamma Q)) * hrel +
      phi.q.eval₂ C (X 3) * hdisc
  exact (mul_eq_zero.mp hmul).resolve_left hα4

/-- **Lemma 6(1)**: Under `DoubleVAN` on the `{1,2}` core, `q(l₁) * B|_{Σ₁₂} + p(l₁) * A|_{Σ₁₂} = 0`. -/
theorem lemma6_sigma12_ratio [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hT : SingW3SuppEq Q {1, 2})
    (phi : CorePhiData Q)
    (hvan12 : ∀ d : Fin 5, deltaMap 1 (hatA Q d) = 0 ∧ deltaMap 1 (hatB Q d) = 0)
    (hvan23 : ∀ d : Fin 5, deltaMap 2 (hatA Q d) = 0 ∧ deltaMap 2 (hatB Q d) = 0) :
    phi.q.eval₂ C (X (lagW3 1)) * sigma12Map (killVarBT top4V Q) +
      phi.p.eval₂ C (X (lagW3 1)) * sigma12Map (pderiv top4V Q) = 0 := by
  classical
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr (s12NPoly_ne_zero h hT)
  have hnd := s12_nondeg_of_eval hx
  have hg1 : normG Q x 1 ≠ 0 := by
    have h1 := hnd.2.2 1 (by decide)
    rw [eval_clearedGradX Q (lagW3 1) x hnd.1] at h1
    exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul h1)) hnd.2.1
  have hg2 : normG Q x 2 ≠ 0 := by
    have h2 := hnd.2.2 2 (by decide)
    rw [eval_clearedGradX Q (lagW3 2) x hnd.1] at h2
    exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul h2)) hnd.2.1
  obtain ⟨c1, c0, hc1_ne, hc1_v, hc0_v, hrel3⟩ :=
    van12_sigma12_ratio_vars_bit3 hMA h.hΔ hnd.1 hnd.2.1 hg2 (hvan12 3).1 (hvan12 3).2
  have hvan12_revA : deltaMap 1 (hatA (revDirPoly Q) 3) = 0 := by
    have hrev : hatA (revDirPoly Q) 3 = revInitRing (hatA Q 1) := by
      simpa using (revInitRing_hatA Q 1).symm
    rw [hrev]
    exact (deltaMap_revInitRing_eq_zero_iff 2 (hatA Q 1)).mpr (hvan23 1).1
  have hvan12_revB : deltaMap 1 (hatB (revDirPoly Q) 3) = 0 := by
    have hrev : hatB (revDirPoly Q) 3 = revInitRing (hatB Q 1) := by
      simpa using (revInitRing_hatB Q 1).symm
    rw [hrev]
    exact (deltaMap_revInitRing_eq_zero_iff 2 (hatB Q 1)).mpr (hvan23 1).2
  have hMA' : IsMultiAffine (revDirPoly Q) := OneStep.isMultiAffine_revDirPoly hMA
  have hΔ' : allDegDisc (revDirPoly Q) = 0 := by rw [allDegDisc_revDirPoly, h.hΔ]
  have hα' : eval (midTriple x) (allDegAlpha (revDirPoly Q)) ≠ 0 := by
    rw [allDegAlpha_revDirPoly]; exact hnd.1
  have hA' : eval x (allDegA (revDirPoly Q)) ≠ 0 := by
    rw [allDegA_revDirPoly]; exact hnd.2.1
  have hg2' : normG (revDirPoly Q) x 2 ≠ 0 := by rw [normG_revDirPoly]; exact hg1
  obtain ⟨d1', d0', hd1'_ne, hd1'_v, hd0'_v, hrel0'⟩ :=
    van12_sigma12_ratio_vars_bit3 hMA' hΔ' hα' hA' hg2' hvan12_revA hvan12_revB
  have htop_rev : revVertex top4V = top4V := by decide
  have hkill_rev : killVarBT top4V (revDirPoly Q) = revDirPoly (killVarBT top4V Q) := by
    apply MvPolynomial.funext; intro w
    rw [eval_killVarBT, OneStep.eval_revDirPoly, OneStep.eval_revDirPoly, eval_killVarBT]
    refine congrArg (fun f ↦ eval f Q) (funext fun v ↦ ?_)
    by_cases hv : v = top4V
    · subst hv; simp [htop_rev]
    · have hrv : revVertex v ≠ top4V := fun h ↦ hv (by rw [← OneStep.revVertex_involutive v, h, htop_rev])
      simp [hv, hrv]
  have hrel0_raw := congrArg (sigma12Map.comp (rename revVertex)) hrel0'
  simp only [AlgHom.comp_apply, map_mul] at hrel0_raw
  change sigma12Map (revDirPoly d1') * sigma12Map (revDirPoly (sigma12Map (killVarBT top4V (revDirPoly Q)))) =
    sigma12Map (revDirPoly d0') * sigma12Map (revDirPoly (sigma12Map (pderiv top4V (revDirPoly Q)))) at hrel0_raw
  simp only [sigma12Map_revDirPoly, pderiv_revDirPoly, hkill_rev, htop_rev,
    OneStep.revDirPoly_involutive] at hrel0_raw
  let d1 := sigma12Map (revDirPoly d1')
  let d0 := sigma12Map (revDirPoly d0')
  have hrev_bit0 : ∀ w : Vertex 4, w 3 = true ∧ w ≠ top4V ∧ sigma12Vertex w = w →
      (sigma12Vertex (revVertex w)) 0 = true ∧ sigma12Vertex (revVertex w) ≠ top4V := by decide
  have hd1_v : ∀ v ∈ d1.vars, v 0 = true ∧ v ≠ top4V := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_vars_rename sigma12Vertex _ hv
    obtain ⟨w, hw, rfl⟩ := mem_vars_rename revVertex _ hu
    exact hrev_bit0 w (hd1'_v w hw)
  have hd0_v : ∀ v ∈ d0.vars, v 0 = true ∧ v ≠ top4V := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_vars_rename sigma12Vertex _ hv
    obtain ⟨w, hw, rfl⟩ := mem_vars_rename revVertex _ hu
    exact hrev_bit0 w (hd0'_v w hw)
  have hd1_ne : d1 ≠ 0 := by
    intro hz
    apply hd1'_ne
    have hback := congrArg (sigma12Map.comp (rename revVertex)) hz
    rw [map_zero] at hback
    have hid : (sigma12Map.comp (rename revVertex)) d1 = d1' := by
      apply MvPolynomial.funext; intro w
      simp only [d1, AlgHom.comp_apply, sigma12Map, revDirPoly, eval_rename]
      exact eval_eq_of_vars_eq fun v hv ↦ by
        simp [sigma12Vertex_rev_involutive v (hd1'_v v hv).2.2]
    rwa [hid] at hback
  let _ : GCDMonoid (MvPolynomial (Vertex 4) K) :=
    UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial (Vertex 4) K)
  let Asig := sigma12Map (pderiv top4V Q)
  let Bsig := sigma12Map (killVarBT top4V Q)
  have hAsig_ne : Asig ≠ 0 := sigma12Map_pderiv_ne_zero hMA hnd.2.1
  obtain ⟨A', B', hAf, hBf, hrelAB⟩ := extract_gcd Asig Bsig
  set H := gcd Asig Bsig
  change Asig = H * A' at hAf
  change Bsig = H * B' at hBf
  have hH0 : H ≠ 0 := fun hz ↦ hAsig_ne (by rw [hAf, hz, zero_mul])
  have hcop' : IsRelPrime A' B' := gcd_isUnit_iff_isRelPrime.mp hrelAB
  have hrel3' : c1 * B' = c0 * A' :=
    mul_left_cancel₀ hH0 (by linear_combination hrel3 - c1 * hBf + c0 * hAf)
  have hrel0'' : d1 * B' = d0 * A' :=
    mul_left_cancel₀ hH0 (by linear_combination hrel0_raw - d1 * hBf + d0 * hAf)
  have hA'_dvd_c1 : A' ∣ c1 := hcop'.dvd_of_dvd_mul_right ⟨c0, by rw [hrel3', mul_comm]⟩
  have hA'_dvd_d1 : A' ∣ d1 := hcop'.dvd_of_dvd_mul_right ⟨d0, by rw [hrel0'', mul_comm]⟩
  have hvars_of_dvd {f g : MvPolynomial (Vertex 4) K} (hg : g ≠ 0) (hdvd : f ∣ g) :
      f.vars ⊆ g.vars := by
    obtain ⟨r, rfl⟩ := hdvd
    have hf0 : f ≠ 0 := left_ne_zero_of_mul hg
    have hr0 : r ≠ 0 := right_ne_zero_of_mul hg
    intro v hv
    rw [mem_vars_iff_degreeOf_ne_zero] at hv ⊢
    rw [degreeOf_mul_eq hf0 hr0]
    omega
  have hboth_bits : ∀ v : Vertex 4, (v 3 = true ∧ v ≠ top4V ∧ sigma12Vertex v = v) →
      (v 0 = true ∧ v ≠ top4V) → v = w2V 3 ∨ v = lagW3 1 := by decide
  have hA'_vars : ∀ v ∈ A'.vars, v = w2V 3 ∨ v = lagW3 1 := fun v hv ↦
    hboth_bits v (hc1_v v (hvars_of_dvd hc1_ne hA'_dvd_c1 hv))
      (hd1_v v (hvars_of_dvd hd1_ne hA'_dvd_d1 hv))
  have hB'_vars : ∀ v ∈ B'.vars, v = w2V 3 ∨ v = lagW3 1 := by
    by_cases hB'0 : B' = 0
    · simp [hB'0]
    · have hc0_ne : c0 ≠ 0 :=
        fun hz ↦ hB'0 ((mul_eq_zero.mp (by rw [hrel3', hz, zero_mul])).resolve_left hc1_ne)
      have hd0_ne : d0 ≠ 0 :=
        fun hz ↦ hB'0 ((mul_eq_zero.mp (by rw [hrel0'', hz, zero_mul])).resolve_left hd1_ne)
      have hB'_dvd_c0 : B' ∣ c0 := hcop'.symm.dvd_of_dvd_mul_right ⟨c1, by rw [← hrel3', mul_comm]⟩
      have hB'_dvd_d0 : B' ∣ d0 := hcop'.symm.dvd_of_dvd_mul_right ⟨d1, by rw [← hrel0'', mul_comm]⟩
      exact fun v hv ↦
        hboth_bits v (hc0_v v (hvars_of_dvd hc0_ne hB'_dvd_c0 hv))
          (hd0_v v (hvars_of_dvd hd0_ne hB'_dvd_d0 hv))
  let layerV4 : Vertex 4 → Fin 4 := fun v ↦
    if h : weight v < 4 then ⟨weight v, h⟩ else 0
  let ev4 : MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial (Fin 4) K := rename layerV4
  have hev4_sig (P : MvPolynomial (Vertex 4) K) : ev4 (sigma12Map P) = ev4 P := by
    simp only [ev4, sigma12Map, rename_rename]
    exact congrArg (fun f ↦ rename f P) (funext fun v ↦ by simp [layerV4, weight_sigma12Vertex])
  have hev4_A : ev4 Asig = allDegA Q := by
    rw [hev4_sig]
    apply MvPolynomial.funext; intro z
    dsimp only [ev4]
    rw [eval_rename]
    have harg : (z ∘ layerV4) = update (topProfile (z 0) (z 1) (z 2) (fun _ ↦ z 3) 0) top4V (z 0) := by
      funext v
      by_cases hv : v = top4V
      · subst hv; simp [layerV4, show weight top4V = 4 by decide]
      · have hlt : weight v < 4 := by
          have := Cube.CountingCompletion.weight_le v
          have hne : weight v ≠ 4 := fun h4 ↦ hv ((weightFin5_eq_four_iff v).mp (Fin.ext h4))
          omega
        simp only [Function.comp_apply, layerV4, hlt, dite_true, update_of_ne hv, topProfile]
        rcases (show weight v = 0 ∨ weight v = 1 ∨ weight v = 2 ∨ weight v = 3 by omega) with
          h0 | h1 | h2 | h3 <;> simp [*]
    rw [harg, eval_update_of_degreeOf_eq_zero_RT (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)),
      ← eval_topA, (eval_diag_topA_topB_eq_allDeg hMA (z 0) (z 1) (z 2) (z 3)).1]
    exact congrArg (fun f ↦ eval f (allDegA Q)) (funext fun i ↦ by fin_cases i <;> rfl)
  have hev4_B : ev4 Bsig = allDegB Q := by
    rw [hev4_sig]
    apply MvPolynomial.funext; intro z
    dsimp only [ev4]
    rw [eval_rename]
    have harg : (z ∘ layerV4) = update (topProfile (z 0) (z 1) (z 2) (fun _ ↦ z 3) 0) top4V (z 0) := by
      funext v
      by_cases hv : v = top4V
      · subst hv; simp [layerV4, show weight top4V = 4 by decide]
      · have hlt : weight v < 4 := by
          have := Cube.CountingCompletion.weight_le v
          have hne : weight v ≠ 4 := fun h4 ↦ hv ((weightFin5_eq_four_iff v).mp (Fin.ext h4))
          omega
        simp only [Function.comp_apply, layerV4, hlt, dite_true, update_of_ne hv, topProfile]
        rcases (show weight v = 0 ∨ weight v = 1 ∨ weight v = 2 ∨ weight v = 3 by omega) with
          h0 | h1 | h2 | h3 <;> simp [*]
    rw [harg, eval_update_of_degreeOf_eq_zero_RT (degreeOf_killVarBT_self top4V Q),
      eval_killVarBT, topProfile_update_top4V, ← eval_topB,
      (eval_diag_topA_topB_eq_allDeg hMA (z 0) (z 1) (z 2) (z 3)).2]
    exact congrArg (fun f ↦ eval f (allDegB Q)) (funext fun i ↦ by fin_cases i <;> rfl)
  have hev4_poly (g : Polynomial K) :
      ev4 (g.eval₂ C (X (lagW3 1))) = g.eval₂ C (X 3) := by
    induction g using Polynomial.induction_on' with
    | add a b ha hb => simp [Polynomial.eval₂_add, ha, hb]
    | monomial n a =>
      simp [ev4, layerV4, show weight (lagW3 1) = 3 by decide]
  let R := phi.q.eval₂ C (X (lagW3 1)) * B' + phi.p.eval₂ C (X (lagW3 1)) * A'
  have hev4_H_ne : ev4 H ≠ 0 := by
    intro hz
    have h0 : allDegA Q = 0 := by rw [← hev4_A, hAf, map_mul, hz, zero_mul]
    exact hnd.2.1 (by rw [h0, map_zero])
  have hev4_R : ev4 R = 0 := by
    have hHR : ev4 H * ev4 R = 0 := by
      have : ev4 (phi.q.eval₂ C (X (lagW3 1)) * Bsig + phi.p.eval₂ C (X (lagW3 1)) * Asig) = 0 := by
        rw [map_add, map_mul, map_mul, hev4_poly, hev4_poly, hev4_A, hev4_B]
        exact allDeg_q_B_add_p_A h.hα h.hΔ phi
      rw [hAf, hBf] at this
      simp only [R, map_add, map_mul] at this ⊢
      linear_combination this
    exact (mul_eq_zero.mp hHR).resolve_left hev4_H_ne
  have hR_vars : ∀ v ∈ R.vars, v = w2V 3 ∨ v = lagW3 1 := by
    have hpoly_vars (g : Polynomial K) : ∀ v ∈ (g.eval₂ (C : K →+* MvPolynomial (Vertex 4) K) (X (lagW3 1))).vars,
        v = lagW3 1 := by
      induction g using Polynomial.induction_on' with
      | add a b ha hb =>
        intro v hv
        rw [Polynomial.eval₂_add] at hv
        rcases Finset.mem_union.mp (vars_add_subset _ _ hv) with h1 | h2
        · exact ha v h1
        · exact hb v h2
      | monomial n a =>
        intro v hv
        rw [Polynomial.eval₂_monomial] at hv
        rcases Finset.mem_union.mp (vars_mul _ _ hv) with h1 | h2
        · simp at h1
        · exact Finset.mem_singleton.mp (by simpa using (vars_pow _ _ h2))
    intro v hv
    rcases Finset.mem_union.mp (vars_add_subset _ _ hv) with h1 | h2
    · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h1a | h1b
      · exact Or.inr (hpoly_vars _ v h1a)
      · exact hB'_vars v h1b
    · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h2a | h2b
      · exact Or.inr (hpoly_vars _ v h2a)
      · exact hA'_vars v h2b
  have hR_zero : R = 0 := by
    apply MvPolynomial.funext
    intro w
    let z : Fin 4 → K := ![0, 0, w (w2V 3), w (lagW3 1)]
    have he := congrArg (eval z) hev4_R
    dsimp only [ev4] at he
    rw [eval_rename, map_zero] at he
    rw [map_zero, ← he]
    exact eval_eq_of_vars_eq fun v hv ↦ by
      rcases hR_vars v hv with rfl | rfl <;>
        simp [z, layerV4, show weight (w2V 3) = 2 by decide, show weight (lagW3 1) = 3 by decide]
  change phi.q.eval₂ C (X (lagW3 1)) * Bsig + phi.p.eval₂ C (X (lagW3 1)) * Asig = 0
  rw [hAf, hBf]
  linear_combination H * hR_zero

/-- Helper: under `VAN(12)` and `lemma6_sigma12_ratio`, `E3 = q(w02) l3 - p(w02)` divides `sigma12Map P`. -/
private theorem van12_sigma12_dvd_E3 [CharZero K] [IsAlgClosed K]
    {Q P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hΔ : allDegDisc Q = 0)
    (phi : CorePhiData Q) {x : Fin 4 → K}
    (hα : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hA : eval x (allDegA Q) ≠ 0)
    (hg2 : normG Q x 2 ≠ 0)
    (hPma : ∀ v, P.degreeOf v ≤ 1) (hPtop : P.degreeOf top4V = 0)
    (hratio : phi.q.eval₂ C (X (lagW3 1)) * sigma12Map (killVarBT top4V Q) +
      phi.p.eval₂ C (X (lagW3 1)) * sigma12Map (pderiv top4V Q) = 0)
    (hPvan : ∀ y : InitialData 4 K, (∀ M, y (deltaRep 1 M) = y M) →
      (∀ m : Fin 5, m ≠ 3 → eval y (lowerA4 (polyFn Q) m) ≠ 0) →
      eval (upperProfileFace Q y 3) P = 0) :
    (phi.q.eval₂ C (X (v4Low 9)) * X (lagW3 3) - phi.p.eval₂ C (X (v4Low 9))) ∣
      sigma12Map P := by
  let Psig := sigma12Map P
  have hPsig_top : Psig.degreeOf top4V = 0 := degreeOf_sigma12Map_top hPtop
  have hPsig_l3 : Psig.degreeOf (lagW3 3) ≤ 1 := degreeOf_sigma12Map_lagW3_3 hPma
  let P1 := pderiv (lagW3 3) Psig
  let P0 := killVarBT (lagW3 3) Psig
  have hsplit : Psig = P0 + X (lagW3 3) * P1 := eq_killVarBT_add_X_mul_pderiv hPsig_l3
  let q9 : MvPolynomial (Vertex 4) K := phi.q.eval₂ C (X (v4Low 9))
  let p9 : MvPolynomial (Vertex 4) K := phi.p.eval₂ C (X (v4Low 9))
  let R := q9 * P0 + p9 * P1
  have hR_l3 : R.degreeOf (lagW3 3) = 0 := by
    have hpoly (g : Polynomial K) : (g.eval₂ (C : K →+* MvPolynomial (Vertex 4) K) (X (v4Low 9))).degreeOf (lagW3 3) = 0 := by
      have hne : v4Low 9 ≠ lagW3 3 := by decide
      induction g using Polynomial.induction_on' with
      | add a b ha hb =>
        rw [Polynomial.eval₂_add]
        exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le ha.le hb.le))
      | monomial n a =>
        rw [Polynomial.eval₂_monomial]
        have hp : ((X (v4Low 9) : MvPolynomial (Vertex 4) K) ^ n).degreeOf (lagW3 3) = 0 := by
          induction n with
          | zero => simp
          | succ m ih =>
            rw [pow_succ]
            exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by
              rw [ih, zero_add, degreeOf_X, if_neg (Ne.symm hne)]))
        exact Nat.eq_zero_of_le_zero ((degreeOf_C_mul_le _ _ _).trans hp.le)
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le
      ((degreeOf_mul_le _ _ _).trans (by rw [hpoly, degreeOf_killVarBT_self]))
      ((degreeOf_mul_le _ _ _).trans (by rw [hpoly, degreeOf_pderiv_self_eq_zero_bt hPsig_l3]))))
  have hR_top : R.degreeOf top4V = 0 := by
    have hpoly (g : Polynomial K) : (g.eval₂ (C : K →+* MvPolynomial (Vertex 4) K) (X (v4Low 9))).degreeOf top4V = 0 := by
      have hne : v4Low 9 ≠ top4V := by decide
      induction g using Polynomial.induction_on' with
      | add a b ha hb =>
        rw [Polynomial.eval₂_add]
        exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le ha.le hb.le))
      | monomial n a =>
        rw [Polynomial.eval₂_monomial]
        have hp : ((X (v4Low 9) : MvPolynomial (Vertex 4) K) ^ n).degreeOf top4V = 0 := by
          induction n with
          | zero => simp
          | succ m ih =>
            rw [pow_succ]
            exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by
              rw [ih, zero_add, degreeOf_X, if_neg (Ne.symm hne)]))
        exact Nat.eq_zero_of_le_zero ((degreeOf_C_mul_le _ _ _).trans hp.le)
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le
      ((degreeOf_mul_le _ _ _).trans (by
        rw [hpoly, Nat.eq_zero_of_le_zero ((GlobalO1Branch2.degreeOf_killVarBT_le _ _ _).trans hPsig_top.le)]))
      ((degreeOf_mul_le _ _ _).trans (by
        rw [hpoly, Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans hPsig_top.le)]))))
  have hR_sig : sigma12Map R = R := by
    have hsig9 : sigma12Vertex (v4Low 9) = v4Low 9 := by decide
    have hpoly (g : Polynomial K) :
        sigma12Map (g.eval₂ (C : K →+* MvPolynomial (Vertex 4) K) (X (v4Low 9))) =
          g.eval₂ C (X (v4Low 9)) := by
      induction g using Polynomial.induction_on' with
      | add a b ha hb => simp [Polynomial.eval₂_add, ha, hb]
      | monomial n a => simp [sigma12Map, hsig9]
    have hP0_sig : sigma12Map P0 = P0 := by
      have hvars : ∀ v ∈ P0.vars, sigma12Vertex v = v := by
        intro v hv
        have hv' : v ∈ Psig.vars := by
          rw [mem_vars_iff_degreeOf_ne_zero] at hv ⊢
          intro hz; apply hv
          exact Nat.eq_zero_of_le_zero ((GlobalO1Branch2.degreeOf_killVarBT_le _ _ _).trans hz.le)
        obtain ⟨u, _, rfl⟩ := mem_vars_rename sigma12Vertex _ hv'
        exact sigma12Vertex_idem u
      apply MvPolynomial.funext; intro z; rw [sigma12Map, eval_rename]
      exact eval_eq_of_vars_eq fun v hv ↦ by simp [hvars v hv]
    have hP1_sig : sigma12Map P1 = P1 := by
      have hvars : ∀ v ∈ P1.vars, sigma12Vertex v = v := by
        intro v hv
        have hv' : v ∈ Psig.vars := by
          rw [mem_vars_iff_degreeOf_ne_zero] at hv ⊢
          intro hz; apply hv
          exact Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans hz.le)
        obtain ⟨u, _, rfl⟩ := mem_vars_rename sigma12Vertex _ hv'
        exact sigma12Vertex_idem u
      apply MvPolynomial.funext; intro z; rw [sigma12Map, eval_rename]
      exact eval_eq_of_vars_eq fun v hv ↦ by simp [hvars v hv]
    simp only [R, q9, p9, map_add, map_mul, hpoly, hP0_sig, hP1_sig]
  let w02Init : InitialVertex 4 := ⟨Fin.insertNth 3 true (v4Low 9), by decide⟩
  have hqInit_ne : deltaMap 1 (phi.q.eval₂ C (X w02Init)) ≠ 0 := by
    intro hz
    have he := congrArg (eval (baseInit x)) hz
    rw [eval_deltaMap_layered, eval_poly_eval₂_X, map_zero] at he
    have hw : weight w02Init.1 = 3 := by decide
    have hval : layB (x 0) (x 1) (x 2) (x 3) w02Init = x 3 := by simp [layB, w3PerturbInit, hw]
    rw [hval] at he
    exact phi.eval_q_ne_zero hα he
  have hgood_ne : van12GoodPoly Q * deltaMap 1 (phi.q.eval₂ C (X w02Init)) ≠ 0 :=
    mul_ne_zero (van12GoodPoly_ne_zero hMA hΔ hα hA hg2) hqInit_ne
  have hR_zero : R = 0 := by
    apply eq_zero_of_face3Sub_eq_zero hR_sig hR_l3 hR_top
    intro u l0
    have hprod : (van12GoodPoly Q * deltaMap 1 (phi.q.eval₂ C (X w02Init))) * face3Sub u l0 R = 0 := by
      apply MvPolynomial.funext
      intro y_raw
      let y : InitialData 4 K := fun M ↦ y_raw (deltaRep 1 M)
      have hy : ∀ M, y (deltaRep 1 M) = y M := by
        intro M; have hidem : ∀ N : InitialVertex 4, deltaRep 1 (deltaRep 1 N) = deltaRep 1 N := by decide
        simp [y, hidem]
      have hev_delta (S : InitRing K) : eval y_raw (deltaMap 1 S) = eval y S := by
        rw [deltaMap, eval_rename]; rfl
      have hsub_y : eval y_raw (face3Sub u l0 R) = eval y (face3Sub u l0 R) := by
        rw [face3Sub, RegCascade.eval_aeval_rc, RegCascade.eval_aeval_rc]
        refine congrArg (fun f ↦ eval f R) (funext fun v ↦ ?_)
        split_ifs <;> simp [y, hy]
      simp only [map_mul, map_zero, van12GoodPoly, hev_delta]
      by_cases hg : eval y (lowerA4 (polyFn Q) 4) * eval y (initPrivateDisc Q 3 1) *
          eval y (initPrivateDisc Q 3 0) = 0
      · rw [hg, zero_mul, zero_mul]
      by_cases hqy : eval y (phi.q.eval₂ C (X w02Init)) = 0
      · rw [hqy, mul_zero, zero_mul]
      have hA4' : eval y (lowerA4 (polyFn Q) 4) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hg)
      have hd1' : eval (lower4 y 1) (privateDisc Q (lagW3 2) top4V) ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul hg)
        rw [eval_initPrivateDisc] at this
        simpa [show ((3 : Fin 5).succAbove 1) = 1 by decide,
          show lagIndex (1 : Fin 5) 3 = 2 by decide] using this
      have hd0' : eval (lower4 y 0) (privateDisc Q (lagW3 2) top4V) ≠ 0 := by
        have := right_ne_zero_of_mul hg
        rw [eval_initPrivateDisc] at this
        simpa [show ((3 : Fin 5).succAbove 0) = 0 by decide,
          show lagIndex (0 : Fin 5) 3 = 2 by decide] using this
      have hlow4_l1 : lower4 y 4 (lagW3 1) = y w02Init := by
        have hEq : Fin.insertNth (4 : Fin 5) false (lagW3 1) = w02Init.1 := by decide
        have hw : weight (Fin.insertNth (4 : Fin 5) false (lagW3 1)) < 4 := by decide
        simp only [lower4, ext0, hw, dite_true]
        congr 1; exact Subtype.ext hEq
      have hqy' : phi.q.eval (y w02Init) ≠ 0 := by
        rwa [eval_poly_eval₂_X] at hqy
      have hrat4 := congrArg (eval (lower4 y 4)) hratio
      simp only [map_add, map_mul, map_zero, sigma12Map, eval_rename, eval_poly_eval₂_X, hlow4_l1] at hrat4
      have hcomp4 : (lower4 y 4 ∘ sigma12Vertex) = lower4 y 4 :=
        funext (lower4_delta1_sigma12 y hy 4 (Or.inr rfl))
      rw [hcomp4, ← (eval_lower4_eq_pderiv_killVarBT hMA y 4).1,
        ← (eval_lower4_eq_pderiv_killVarBT hMA y 4).2] at hrat4
      have hz4 : -eval y (lowerB4 (polyFn Q) 4) / eval y (lowerA4 (polyFn Q) 4) =
          phi.p.eval (y w02Init) / phi.q.eval (y w02Init) := by
        field_simp [hA4', hqy']
        linear_combination -hrat4
      have hvan := van12_face3_eliminate_u_l0 hMA hPvan y hy hA4' hd1' hd0' u l0
      let pt : Vertex 4 → K := fun v ↦
        if v = lagW3 0 then l0
        else if v = lagW3 1 ∨ v = lagW3 2 then u
        else if v = lagW3 3 then -eval y (lowerB4 (polyFn Q) 4) / eval y (lowerA4 (polyFn Q) 4)
        else if h : weight (Fin.insertNth (3 : Fin 5) true v) < 4 then y ⟨Fin.insertNth 3 true v, h⟩
        else 0
      have hpt9 : pt (v4Low 9) = y w02Init := by
        simp [pt, show v4Low 9 ≠ lagW3 0 by decide, show v4Low 9 ≠ lagW3 1 by decide,
          show v4Low 9 ≠ lagW3 2 by decide, show v4Low 9 ≠ lagW3 3 by decide,
          show weight (Fin.insertNth (3 : Fin 5) true (v4Low 9)) < 4 by decide, w02Init]
      have hpt3 : pt (lagW3 3) = phi.p.eval (y w02Init) / phi.q.eval (y w02Init) := by
        simp [pt, hz4, show lagW3 3 ≠ lagW3 0 by decide,
          show ¬ (lagW3 3 = lagW3 1 ∨ lagW3 3 = lagW3 2) by decide]
      have hR_eval : eval y (face3Sub u l0 R) = eval pt R := by
        rw [face3Sub, RegCascade.eval_aeval_rc]
        apply eval₂_eq_of_two_degreeOf_zero (RingHom.id K) hR_l3 hR_top
        intro v hv3 hvtop
        by_cases hv0 : v = lagW3 0 <;> by_cases hv12 : v = lagW3 1 ∨ v = lagW3 2 <;>
          simp [pt, hv0, hv12, hv3]
        split_ifs with hw
        · simp [hy]
        · simp
      have hzero_pt : eval pt P0 + (phi.p.eval (y w02Init) / phi.q.eval (y w02Init)) * eval pt P1 = 0 := by
        have h := congrArg (eval pt) hsplit
        rw [eval_sigma12_face3_pt y hy, hvan] at h
        simp only [map_add, map_mul, eval_X, hpt3] at h
        exact h.symm
      have hR_pt : eval pt R = 0 := by
        simp only [R, q9, p9, map_add, map_mul, eval_poly_eval₂_X, hpt9]
        have hmul := congrArg (phi.q.eval (y w02Init) * ·) hzero_pt
        rw [mul_zero] at hmul
        have hdiv : phi.q.eval (y w02Init) * (phi.p.eval (y w02Init) / phi.q.eval (y w02Init)) =
            phi.p.eval (y w02Init) := mul_div_cancel₀ _ hqy'
        linear_combination hmul - eval pt P1 * hdiv
      rw [hsub_y, hR_eval, hR_pt, mul_zero]
    exact (mul_eq_zero.mp hprod).resolve_left hgood_ne
  -- From `q9 * P0 + p9 * P1 = 0` and `IsRelPrime p9 q9`, deduce `E3 ∣ Psig`!
  have hcop9 : IsRelPrime p9 q9 := phi.coprime_eval₂ (v4Low 9)
  have hq9_ne : q9 ≠ 0 := phi.eval₂_q_ne_zero (v4Low 9)
  have hq9_dvd : q9 ∣ P1 := hcop9.symm.dvd_of_dvd_mul_left ⟨-P0, by linear_combination hR_zero⟩
  obtain ⟨S, hS⟩ := hq9_dvd
  have hP0_eq : P0 = -(p9 * S) := by
    apply mul_left_cancel₀ hq9_ne
    linear_combination hR_zero - p9 * hS
  refine ⟨S, ?_⟩
  change Psig = (q9 * X (lagW3 3) - p9) * S
  rw [hsplit, hP0_eq, hS]
  ring

private theorem isRelPrime_E0_E3 [Infinite K] {Q : MvPolynomial (Vertex 4) K} (phi : CorePhiData Q) :
    IsRelPrime
      (phi.q.eval₂ C (X (v4Low 5)) * X (lagW3 0) - phi.p.eval₂ C (X (v4Low 5)))
      (phi.q.eval₂ C (X (v4Low 9)) * X (lagW3 3) - phi.p.eval₂ C (X (v4Low 9))) := by
  let q5 : MvPolynomial (Vertex 4) K := phi.q.eval₂ C (X (v4Low 5))
  let p5 : MvPolynomial (Vertex 4) K := phi.p.eval₂ C (X (v4Low 5))
  let q9 : MvPolynomial (Vertex 4) K := phi.q.eval₂ C (X (v4Low 9))
  let p9 : MvPolynomial (Vertex 4) K := phi.p.eval₂ C (X (v4Low 9))
  let E0 := q5 * X (lagW3 0) - p5
  let E3 := q9 * X (lagW3 3) - p9
  have hpoly_deg (g : Polynomial K) (u v : Vertex 4) (huv : u ≠ v) :
      (g.eval₂ (C : K →+* MvPolynomial (Vertex 4) K) (X u)).degreeOf v = 0 := by
    induction g using Polynomial.induction_on' with
    | add a b ha hb =>
      rw [Polynomial.eval₂_add]
      exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le ha.le hb.le))
    | monomial n a =>
      rw [Polynomial.eval₂_monomial]
      have hp : ((X u : MvPolynomial (Vertex 4) K) ^ n).degreeOf v = 0 := by
        induction n with
        | zero => simp
        | succ m ih =>
          rw [pow_succ]
          exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by
            rw [ih, zero_add, degreeOf_X, if_neg (Ne.symm huv)]))
      exact Nat.eq_zero_of_le_zero ((degreeOf_C_mul_le _ _ _).trans hp.le)
  have hE0_l3 : E0.degreeOf (lagW3 3) = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_sub_le _ _ _).trans (max_le
      ((degreeOf_mul_le _ _ _).trans (by
        rw [hpoly_deg _ _ _ (by decide), degreeOf_X, if_neg (by decide)]))
      (hpoly_deg _ _ _ (by decide)).le))
  have hE0_ne : E0 ≠ 0 := by
    intro hz
    have hp := congrArg (pderiv (lagW3 0)) hz
    have hq5_d : pderiv (lagW3 0) q5 = 0 :=
      pderiv_eq_zero_of_notMem_vars (fun hm ↦ (mem_vars_iff_degreeOf_ne_zero.mp hm) (hpoly_deg _ _ _ (by decide)))
    have hp5_d : pderiv (lagW3 0) p5 = 0 :=
      pderiv_eq_zero_of_notMem_vars (fun hm ↦ (mem_vars_iff_degreeOf_ne_zero.mp hm) (hpoly_deg _ _ _ (by decide)))
    simp only [E0, map_sub, Derivation.leibniz, pderiv_X, smul_eq_mul, hq5_d, hp5_d,
      Pi.single_eq_same, mul_one, mul_zero, zero_mul, add_zero, sub_zero, map_zero] at hp
    exact phi.eval₂_q_ne_zero (v4Low 5) hp
  have hE3_ne : E3 ≠ 0 := by
    intro hz
    have hp := congrArg (pderiv (lagW3 3)) hz
    have hq9_d : pderiv (lagW3 3) q9 = 0 :=
      pderiv_eq_zero_of_notMem_vars (fun hm ↦ (mem_vars_iff_degreeOf_ne_zero.mp hm) (hpoly_deg _ _ _ (by decide)))
    have hp9_d : pderiv (lagW3 3) p9 = 0 :=
      pderiv_eq_zero_of_notMem_vars (fun hm ↦ (mem_vars_iff_degreeOf_ne_zero.mp hm) (hpoly_deg _ _ _ (by decide)))
    simp only [E3, map_sub, Derivation.leibniz, pderiv_X, smul_eq_mul, hq9_d, hp9_d,
      Pi.single_eq_same, mul_one, mul_zero, zero_mul, add_zero, sub_zero, map_zero] at hp
    exact phi.eval₂_q_ne_zero (v4Low 9) hp
  intro r hr0 hr3
  have hr_ne : r ≠ 0 := fun h0 ↦ hE0_ne (by obtain ⟨s, hs⟩ := hr0; change E0 = r * s at hs; rw [hs, h0, zero_mul])
  have hr_l3 : r.degreeOf (lagW3 3) = 0 := by
    obtain ⟨s, hs⟩ := hr0
    change E0 = r * s at hs
    have hs_ne : s ≠ 0 := fun h0 ↦ hE0_ne (by rw [hs, h0, mul_zero])
    have hd := hE0_l3
    rw [hs, degreeOf_mul_eq hr_ne hs_ne] at hd
    omega
  obtain ⟨t, ht⟩ := hr3
  change E3 = r * t at ht
  have hq9_dvd : r ∣ q9 := by
    have hp := congrArg (pderiv (lagW3 3)) ht
    have hr_d : pderiv (lagW3 3) r = 0 :=
      pderiv_eq_zero_of_notMem_vars (fun hm ↦ (mem_vars_iff_degreeOf_ne_zero.mp hm) hr_l3)
    have hq9_d : pderiv (lagW3 3) q9 = 0 :=
      pderiv_eq_zero_of_notMem_vars (fun hm ↦ (mem_vars_iff_degreeOf_ne_zero.mp hm) (hpoly_deg _ _ _ (by decide)))
    have hp9_d : pderiv (lagW3 3) p9 = 0 :=
      pderiv_eq_zero_of_notMem_vars (fun hm ↦ (mem_vars_iff_degreeOf_ne_zero.mp hm) (hpoly_deg _ _ _ (by decide)))
    simp only [E3, map_sub, Derivation.leibniz, pderiv_X, smul_eq_mul, hr_d, hq9_d, hp9_d,
      Pi.single_eq_same, mul_one, mul_zero, zero_mul, add_zero, sub_zero] at hp
    exact ⟨pderiv (lagW3 3) t, hp⟩
  have hp9_dvd : r ∣ p9 := by
    let killAlg : MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial (Vertex 4) K :=
      aeval (fun v : Vertex 4 ↦ if v = lagW3 3 then 0 else X v)
    have hkill_eq : ∀ f : MvPolynomial (Vertex 4) K, f.degreeOf (lagW3 3) = 0 →
        killAlg f = f := fun f hf ↦ by
      apply MvPolynomial.funext; intro z
      dsimp only [killAlg]
      rw [RegCascade.eval_aeval_rc]
      have heq : eval₂ (RingHom.id K) (fun v : Vertex 4 ↦ eval z (if v = lagW3 3 then 0 else X v)) f =
          eval₂ (RingHom.id K) z f :=
        eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hf (fun v hv ↦ by simp [hv])
      simpa only [eval₂_id] using heq
    have hkill := congrArg killAlg ht
    have hr_k : killAlg r = r := hkill_eq r hr_l3
    have hp9_k : killAlg p9 = p9 := hkill_eq p9 (hpoly_deg _ _ _ (by decide))
    have hX_k : killAlg (X (lagW3 3)) = 0 := by simp [killAlg]
    change killAlg (q9 * X (lagW3 3) - p9) = killAlg (r * t) at hkill
    simp only [map_sub, map_mul, hX_k, mul_zero, zero_sub, hr_k, hp9_k] at hkill
    exact ⟨-(killAlg t), by linear_combination -hkill⟩
  exact (phi.coprime_eval₂ (v4Low 9)) hp9_dvd hq9_dvd

/-- **Lemma 6(2)–(3)**: Under `DoubleVAN` on the `{1,2}` core,
`(q(w₂₃) l₀ - p(w₂₃)) * (q(w₀₂) l₃ - p(w₀₂))` divides both `A|_{Σ₁₂}` and `B|_{Σ₁₂}`. -/
theorem lemma6_sigma12_dvd [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hT : SingW3SuppEq Q {1, 2})
    (phi : CorePhiData Q)
    (hvan12 : ∀ d : Fin 5, deltaMap 1 (hatA Q d) = 0 ∧ deltaMap 1 (hatB Q d) = 0)
    (hvan23 : ∀ d : Fin 5, deltaMap 2 (hatA Q d) = 0 ∧ deltaMap 2 (hatB Q d) = 0) :
    ((phi.q.eval₂ C (X (v4Low 5)) * X (lagW3 0) - phi.p.eval₂ C (X (v4Low 5))) *
      (phi.q.eval₂ C (X (v4Low 9)) * X (lagW3 3) - phi.p.eval₂ C (X (v4Low 9)))) ∣
      sigma12Map (pderiv top4V Q) ∧
    ((phi.q.eval₂ C (X (v4Low 5)) * X (lagW3 0) - phi.p.eval₂ C (X (v4Low 5))) *
      (phi.q.eval₂ C (X (v4Low 9)) * X (lagW3 3) - phi.p.eval₂ C (X (v4Low 9)))) ∣
      sigma12Map (killVarBT top4V Q) := by
  have hMA := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr (s12NPoly_ne_zero h hT)
  have hnd := s12_nondeg_of_eval hx
  have hg1 : normG Q x 1 ≠ 0 := by
    have h1 := hnd.2.2 1 (by decide)
    rw [eval_clearedGradX Q (lagW3 1) x hnd.1] at h1
    exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul h1)) hnd.2.1
  have hg2 : normG Q x 2 ≠ 0 := by
    have h2 := hnd.2.2 2 (by decide)
    rw [eval_clearedGradX Q (lagW3 2) x hnd.1] at h2
    exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul h2)) hnd.2.1
  have hratio := lemma6_sigma12_ratio h hT phi hvan12 hvan23
  have hE3A := van12_sigma12_dvd_E3 hMA h.hΔ phi hnd.1 hnd.2.1 hg2
    (fun v ↦ (pderiv_degreeOf_le_bt top4V v Q).trans (hMA v))
    (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)) hratio
    (fun y hy hlow ↦ (eval_upperProfileFace_eq_zero_of_deltaMap hMA 1 3 (hvan12 3).1 (hvan12 3).2 y hy hlow).1)
  have hE3B := van12_sigma12_dvd_E3 hMA h.hΔ phi hnd.1 hnd.2.1 hg2
    (fun v ↦ (GlobalO1Branch2.degreeOf_killVarBT_le top4V v Q).trans (hMA v))
    (degreeOf_killVarBT_self top4V Q) hratio
    (fun y hy hlow ↦ (eval_upperProfileFace_eq_zero_of_deltaMap hMA 1 3 (hvan12 3).1 (hvan12 3).2 y hy hlow).2)
  -- Transport `van12_sigma12_dvd_E3` along `revDirPoly` to obtain `E0 ∣ sigma12Map A, B`!
  have hvan12_rev : ∀ d : Fin 5, deltaMap 1 (hatA (revDirPoly Q) d) = 0 ∧
      deltaMap 1 (hatB (revDirPoly Q) d) = 0 := by
    intro d
    have hA' : hatA (revDirPoly Q) d = revInitRing (hatA Q d.rev) := by
      simpa using (revInitRing_hatA Q d.rev).symm
    have hB' : hatB (revDirPoly Q) d = revInitRing (hatB Q d.rev) := by
      simpa using (revInitRing_hatB Q d.rev).symm
    rw [hA', hB']
    exact ⟨(deltaMap_revInitRing_eq_zero_iff 2 _).mpr (hvan23 d.rev).1,
      (deltaMap_revInitRing_eq_zero_iff 2 _).mpr (hvan23 d.rev).2⟩
  have hvan23_rev : ∀ d : Fin 5, deltaMap 2 (hatA (revDirPoly Q) d) = 0 ∧
      deltaMap 2 (hatB (revDirPoly Q) d) = 0 := by
    intro d
    have hA' : hatA (revDirPoly Q) d = revInitRing (hatA Q d.rev) := by
      simpa using (revInitRing_hatA Q d.rev).symm
    have hB' : hatB (revDirPoly Q) d = revInitRing (hatB Q d.rev) := by
      simpa using (revInitRing_hatB Q d.rev).symm
    rw [hA', hB']
    exact ⟨(deltaMap_revInitRing_eq_zero_iff 1 _).mpr (hvan12 d.rev).1,
      (deltaMap_revInitRing_eq_zero_iff 1 _).mpr (hvan12 d.rev).2⟩
  have hT_rev : SingW3SuppEq (revDirPoly Q) {1, 2} := by
    have himg : ({1, 2} : Finset (Fin 4)).image Fin.rev = {1, 2} := by decide
    rw [← himg]; exact singW3SuppEq_revDirPoly hT
  have hratio_rev := lemma6_sigma12_ratio (singData_revDirPoly h) hT_rev phi.revDir hvan12_rev hvan23_rev
  have hMA' := OneStep.isMultiAffine_revDirPoly hMA
  have hΔ' : allDegDisc (revDirPoly Q) = 0 := by rw [allDegDisc_revDirPoly, h.hΔ]
  have hα' : eval (midTriple x) (allDegAlpha (revDirPoly Q)) ≠ 0 := by rw [allDegAlpha_revDirPoly]; exact hnd.1
  have hA' : eval x (allDegA (revDirPoly Q)) ≠ 0 := by rw [allDegA_revDirPoly]; exact hnd.2.1
  have hg2' : normG (revDirPoly Q) x 2 ≠ 0 := by rw [normG_revDirPoly]; exact hg1
  have hE3A_rev := van12_sigma12_dvd_E3 hMA' hΔ' phi.revDir hα' hA' hg2'
    (fun v ↦ (pderiv_degreeOf_le_bt top4V v _).trans (hMA' v))
    (degreeOf_pderiv_self_eq_zero_bt (hMA' top4V)) hratio_rev
    (fun y hy hlow ↦ (eval_upperProfileFace_eq_zero_of_deltaMap hMA' 1 3 (hvan12_rev 3).1 (hvan12_rev 3).2 y hy hlow).1)
  have hE3B_rev := van12_sigma12_dvd_E3 hMA' hΔ' phi.revDir hα' hA' hg2'
    (fun v ↦ (GlobalO1Branch2.degreeOf_killVarBT_le top4V v _).trans (hMA' v))
    (degreeOf_killVarBT_self top4V _) hratio_rev
    (fun y hy hlow ↦ (eval_upperProfileFace_eq_zero_of_deltaMap hMA' 1 3 (hvan12_rev 3).1 (hvan12_rev 3).2 y hy hlow).2)
  have hE3_map : (sigma12Map.comp (rename revVertex))
      (phi.q.eval₂ C (X (v4Low 9)) * X (lagW3 3) - phi.p.eval₂ C (X (v4Low 9))) =
      phi.q.eval₂ C (X (v4Low 5)) * X (lagW3 0) - phi.p.eval₂ C (X (v4Low 5)) := by
    have hpoly (g : Polynomial K) :
        (sigma12Map.comp (rename revVertex)) (g.eval₂ (C : K →+* MvPolynomial (Vertex 4) K) (X (v4Low 9))) =
          g.eval₂ C (X (v4Low 5)) := by
      have hv : sigma12Vertex (revVertex (v4Low 9)) = v4Low 5 := by decide
      induction g using Polynomial.induction_on' with
      | add a b ha hb => simp [Polynomial.eval₂_add, map_add, ha, hb]
      | monomial n a => simp [sigma12Map, hv]
    have hl : sigma12Vertex (revVertex (lagW3 3)) = lagW3 0 := by decide
    simp only [map_sub, map_mul, hpoly]
    simp only [AlgHom.comp_apply, sigma12Map, rename_X, hl]
  have htop_rev : revVertex top4V = top4V := by decide
  have hkill_rev : killVarBT top4V (revDirPoly Q) = revDirPoly (killVarBT top4V Q) := by
    apply MvPolynomial.funext; intro w
    rw [eval_killVarBT, OneStep.eval_revDirPoly, OneStep.eval_revDirPoly, eval_killVarBT]
    refine congrArg (fun f ↦ eval f Q) (funext fun v ↦ ?_)
    by_cases hv : v = top4V
    · subst hv; simp [htop_rev]
    · have hrv : revVertex v ≠ top4V := fun h ↦ hv (by rw [← OneStep.revVertex_involutive v, h, htop_rev])
      simp [hv, hrv]
  have hE0A : (phi.q.eval₂ C (X (v4Low 5)) * X (lagW3 0) - phi.p.eval₂ C (X (v4Low 5))) ∣
      sigma12Map (pderiv top4V Q) := by
    have h1 := map_dvd (sigma12Map.comp (rename revVertex)) hE3A_rev
    change (sigma12Map.comp (rename revVertex))
        (phi.q.eval₂ C (X (v4Low 9)) * X (lagW3 3) - phi.p.eval₂ C (X (v4Low 9))) ∣
        sigma12Map (revDirPoly (sigma12Map (pderiv top4V (revDirPoly Q)))) at h1
    rwa [hE3_map, sigma12Map_revDirPoly, pderiv_revDirPoly, htop_rev,
      OneStep.revDirPoly_involutive] at h1
  have hE0B : (phi.q.eval₂ C (X (v4Low 5)) * X (lagW3 0) - phi.p.eval₂ C (X (v4Low 5))) ∣
      sigma12Map (killVarBT top4V Q) := by
    have h1 := map_dvd (sigma12Map.comp (rename revVertex)) hE3B_rev
    change (sigma12Map.comp (rename revVertex))
        (phi.q.eval₂ C (X (v4Low 9)) * X (lagW3 3) - phi.p.eval₂ C (X (v4Low 9))) ∣
        sigma12Map (revDirPoly (sigma12Map (killVarBT top4V (revDirPoly Q)))) at h1
    rwa [hE3_map, sigma12Map_revDirPoly, hkill_rev, OneStep.revDirPoly_involutive] at h1
  have hcop := isRelPrime_E0_E3 phi
  exact ⟨hcop.mul_dvd hE0A hE3A, hcop.mul_dvd hE0B hE3B⟩

/-! #### Lemma 6(4): Graph Vanishing on `Σ₀₁` and `Σ₂₃` -/

private theorem face0_lag_weights :
    ∀ v : Vertex 4, weight (Fin.insertNth (0 : Fin 5) true v) = 4 ↔
      v = lagW3 0 ∨ v = lagW3 1 ∨ v = lagW3 2 ∨ v = lagW3 3 := by decide

private theorem face0_missCoord :
    missCoord (Fin.insertNth (0 : Fin 5) true (lagW3 0)) = 1 ∧
    missCoord (Fin.insertNth (0 : Fin 5) true (lagW3 1)) = 2 ∧
    missCoord (Fin.insertNth (0 : Fin 5) true (lagW3 2)) = 3 ∧
    missCoord (Fin.insertNth (0 : Fin 5) true (lagW3 3)) = 4 := by decide

private theorem deltaRep1_lower1_inj :
    ∀ u v : Vertex 4, ∀ (hu : weight (Fin.insertNth (1 : Fin 5) false u) < 4)
      (hv : weight (Fin.insertNth (1 : Fin 5) false v) < 4),
      deltaRep 1 ⟨Fin.insertNth 1 false u, hu⟩ = deltaRep 1 ⟨Fin.insertNth 1 false v, hv⟩ →
      u = v := by decide

private theorem delta1_initPrivateDisc_0_0_ne_zero [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q) (hI : Irreducible Q)
    (hl0 : Q.degreeOf (lagW3 0) = 1) (htop : Q.degreeOf top4V = 1) :
    deltaMap 1 (initPrivateDisc Q 0 0) ≠ 0 := by
  have hP : privateDisc Q (lagW3 0) top4V ≠ 0 := privateDisc_ne_zero hI hl0 htop
  intro hz
  apply hP
  apply MvPolynomial.funext
  intro z
  -- Build `y : InitialData 4 K` invariant under `deltaRep 1` whose lower face 1 equals `z` off `top4V`!
  let y : InitialData 4 K := fun M ↦
    if h : ∃ v : Vertex 4, ∃ hv : weight (Fin.insertNth (1 : Fin 5) false v) < 4,
        deltaRep 1 ⟨Fin.insertNth 1 false v, hv⟩ = deltaRep 1 M then
      z (Classical.choose h)
    else 0
  have he := congrArg (eval y) hz
  rw [deltaMap, eval_rename, map_zero] at he
  have hy : ∀ M, y (deltaRep 1 M) = y M := by
    intro M
    have hidem : ∀ N : InitialVertex 4, deltaRep 1 (deltaRep 1 N) = deltaRep 1 N := by decide
    simp [y, hidem]
  have hy_eq : (y ∘ deltaRep 1) = y := funext hy
  rw [hy_eq, eval_initPrivateDisc] at he
  have hsucc : (0 : Fin 5).succAbove 0 = 1 := by decide
  have hlag : lagIndex ((0 : Fin 5).succAbove 0) 0 = 0 := by decide
  rw [hlag, hsucc] at he
  have harg : ∀ v : Vertex 4, v ≠ top4V → lower4 y 1 v = z v := by
    intro v hv
    have hw : weight (Fin.insertNth (1 : Fin 5) false v) < 4 := lower4_of_ne_top 1 hv
    simp only [lower4, ext0, hw, dite_true, y]
    have hex : ∃ w : Vertex 4, ∃ h : weight (Fin.insertNth (1 : Fin 5) false w) < 4,
        deltaRep 1 ⟨Fin.insertNth 1 false w, h⟩ = deltaRep 1 ⟨Fin.insertNth 1 false v, hw⟩ :=
      ⟨v, hw, rfl⟩
    rw [dif_pos hex]
    obtain ⟨hw', heq⟩ := Classical.choose_spec hex
    rw [deltaRep1_lower1_inj _ v hw' hw heq]
  have htop_d := privateDisc_degree_top hMA (lagW3_ne_top4V 0)
  have heq : eval (lower4 y 1) (privateDisc Q (lagW3 0) top4V) =
      eval z (privateDisc Q (lagW3 0) top4V) := by
    have h1 := eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) htop_d harg
    simpa only [eval₂_id] using h1
  rw [map_zero]
  exact heq.symm.trans he

/-- On `Δ₁₂` under `VAN(12)` on face `0`, varying `priv12_01` eliminates `l₀ = l₁ = z₁`. -/
private theorem van12_face0_eliminate_l01 [Infinite K]
    {Q P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hPvan : ∀ y : InitialData 4 K, (∀ M, y (deltaRep 1 M) = y M) →
      (∀ m : Fin 5, m ≠ 0 → eval y (lowerA4 (polyFn Q) m) ≠ 0) →
      eval (upperProfileFace Q y 0) P = 0)
    (y : InitialData 4 K) (hy : ∀ M, y (deltaRep 1 M) = y M)
    (hA3 : eval y (lowerA4 (polyFn Q) 3) ≠ 0) (hA4 : eval y (lowerA4 (polyFn Q) 4) ≠ 0)
    (hdisc1 : eval (lower4 y 1) (privateDisc Q (lagW3 0) top4V) ≠ 0) (u : K) :
    eval (fun v : Vertex 4 ↦
      if v = lagW3 0 ∨ v = lagW3 1 then u
      else if v = lagW3 2 then -eval y (lowerB4 (polyFn Q) 3) / eval y (lowerA4 (polyFn Q) 3)
      else if v = lagW3 3 then -eval y (lowerB4 (polyFn Q) 4) / eval y (lowerA4 (polyFn Q) 4)
      else if h : weight (Fin.insertNth (0 : Fin 5) true v) < 4 then y ⟨Fin.insertNth 0 true v, h⟩
      else 0) P = 0 := by
  obtain ⟨hdet1, hA1_t, hB1_t⟩ :=
    lowerVal4_update_mobius hMA (lower4 y 1) (lagW3 0) (lagW3_ne_top4V 0)
  let gU : Vertex 4 → Polynomial K := fun v ↦
    if v = lagW3 0 ∨ v = lagW3 1 then Polynomial.X
    else if v = lagW3 2 then
      Polynomial.C (-eval y (lowerB4 (polyFn Q) 3) / eval y (lowerA4 (polyFn Q) 3))
    else if v = lagW3 3 then
      Polynomial.C (-eval y (lowerB4 (polyFn Q) 4) / eval y (lowerA4 (polyFn Q) 4))
    else if h : weight (Fin.insertNth (0 : Fin 5) true v) < 4 then
      Polynomial.C (y ⟨Fin.insertNth 0 true v, h⟩)
    else 0
  have hfU : (aeval (R := K)) gU P = 0 := by
    apply mobius_kill (hdet1.symm ▸ hdisc1)
    intro t1 ht1
    let y1 := updateOrbit1 y priv12_01 t1
    have hy1 : ∀ M, y1 (deltaRep 1 M) = y1 M := updateOrbit1_delta y priv12_01 t1
    have hlow1 : lower4 y1 1 = update (lower4 y 1) (lagW3 0) t1 :=
      lower4_updateOrbit1_eq_update y hy priv12_01 1 (lagW3 0) (lagW3_ne_top4V 0) t1
        (fun v hw ↦ by
          have h := priv12_01_lower_iff 1 v (by decide)
          exact ⟨fun he ↦ (h.mp ⟨hw, he⟩).2, fun hv ↦ by subst hv; exact (h.mpr ⟨Or.inl rfl, rfl⟩).2⟩)
    have hlow3 : lower4 y1 3 = lower4 y 3 :=
      lower4_updateOrbit1_of_not_mem y hy priv12_01 3 t1 (fun v hw he ↦ by
        rcases ((priv12_01_lower_iff 3 v (by decide)).mp ⟨hw, he⟩).1 with h | h <;> exact absurd h (by decide))
    have hlow4 : lower4 y1 4 = lower4 y 4 :=
      lower4_updateOrbit1_of_not_mem y hy priv12_01 4 t1 (fun v hw he ↦ by
        rcases ((priv12_01_lower_iff 4 v (by decide)).mp ⟨hw, he⟩).1 with h | h <;> exact absurd h (by decide))
    have hlow2A : eval y1 (lowerA4 (polyFn Q) 2) = eval y1 (lowerA4 (polyFn Q) 1) := by
      have h12 : eval y1 (deltaMap 1 (lowerA4 (polyFn Q) 1)) =
          eval y1 (deltaMap 1 (lowerA4 (polyFn Q) 2)) :=
        congrArg (eval y1) (delta_lowerA_pair (polyFn Q) 1)
      have hev (R : InitRing K) : eval y1 (deltaMap 1 R) = eval y1 R := by
        rw [deltaMap, eval_rename]; exact congrArg (fun f ↦ eval f R) (funext hy1)
      rw [hev, hev] at h12
      exact h12.symm
    have hlow2B : eval y1 (lowerB4 (polyFn Q) 2) = eval y1 (lowerB4 (polyFn Q) 1) := by
      have h12 : eval y1 (deltaMap 1 (lowerB4 (polyFn Q) 1)) =
          eval y1 (deltaMap 1 (lowerB4 (polyFn Q) 2)) :=
        congrArg (eval y1) (delta_lowerB_pair (polyFn Q) 1)
      have hev (R : InitRing K) : eval y1 (deltaMap 1 R) = eval y1 R := by
        rw [deltaMap, eval_rename]; exact congrArg (fun f ↦ eval f R) (funext hy1)
      rw [hev, hev] at h12
      exact h12.symm
    have hA1_eq : eval y1 (lowerA4 (polyFn Q) 1) =
        eval (update (lower4 y 1) (lagW3 0) 0) (pderiv (lagW3 0) (pderiv top4V Q)) * t1 +
          eval (update (lower4 y 1) (lagW3 0) 0) (pderiv top4V Q) := by
      rw [(eval_lower4_eq_pderiv_killVarBT hMA y1 1).1, hlow1, hA1_t]
    have hB1_eq : eval y1 (lowerB4 (polyFn Q) 1) =
        eval (update (lower4 y 1) (lagW3 0) 0) (pderiv (lagW3 0) (killVarBT top4V Q)) * t1 +
          eval (update (lower4 y 1) (lagW3 0) 0) (killVarBT top4V Q) := by
      rw [(eval_lower4_eq_pderiv_killVarBT hMA y1 1).2, hlow1, hB1_t]
    have hA3_eq : eval y1 (lowerA4 (polyFn Q) 3) = eval y (lowerA4 (polyFn Q) 3) := by
      rw [(eval_lower4_eq_pderiv_killVarBT hMA y1 3).1, hlow3,
        ← (eval_lower4_eq_pderiv_killVarBT hMA y 3).1]
    have hB3_eq : eval y1 (lowerB4 (polyFn Q) 3) = eval y (lowerB4 (polyFn Q) 3) := by
      rw [(eval_lower4_eq_pderiv_killVarBT hMA y1 3).2, hlow3,
        ← (eval_lower4_eq_pderiv_killVarBT hMA y 3).2]
    have hA4_eq : eval y1 (lowerA4 (polyFn Q) 4) = eval y (lowerA4 (polyFn Q) 4) := by
      rw [(eval_lower4_eq_pderiv_killVarBT hMA y1 4).1, hlow4,
        ← (eval_lower4_eq_pderiv_killVarBT hMA y 4).1]
    have hB4_eq : eval y1 (lowerB4 (polyFn Q) 4) = eval y (lowerB4 (polyFn Q) 4) := by
      rw [(eval_lower4_eq_pderiv_killVarBT hMA y1 4).2, hlow4,
        ← (eval_lower4_eq_pderiv_killVarBT hMA y 4).2]
    have hlow_all : ∀ m : Fin 5, m ≠ 0 → eval y1 (lowerA4 (polyFn Q) m) ≠ 0 := by
      intro m hm
      rcases fin5_eq_cases m with rfl | rfl | rfl | rfl | rfl
      · exact (hm rfl).elim
      · rw [hA1_eq]; exact ht1
      · rw [hlow2A, hA1_eq]; exact ht1
      · rw [hA3_eq]; exact hA3
      · rw [hA4_eq]; exact hA4
    rw [eval_poly_aeval_v4]
    have hprof : (fun v ↦ (gU v).eval
        (-(eval (update (lower4 y 1) (lagW3 0) 0) (pderiv (lagW3 0) (killVarBT top4V Q)) * t1 +
            eval (update (lower4 y 1) (lagW3 0) 0) (killVarBT top4V Q)) /
          (eval (update (lower4 y 1) (lagW3 0) 0) (pderiv (lagW3 0) (pderiv top4V Q)) * t1 +
            eval (update (lower4 y 1) (lagW3 0) 0) (pderiv top4V Q)))) =
        upperProfileFace Q y1 0 := by
      funext v
      by_cases hv0 : v = lagW3 0
      · subst hv0
        have hw4 : weight (Fin.insertNth (0 : Fin 5) true (lagW3 0)) = 4 := by decide
        have hnot4 : ¬ weight (Fin.insertNth (0 : Fin 5) true (lagW3 0)) < 4 := by omega
        dsimp only [gU, upperProfileFace]
        rw [if_pos (Or.inl rfl), Polynomial.eval_X, dif_neg hnot4, if_pos hw4,
          face0_missCoord.1, hA1_eq, hB1_eq]
      · by_cases hv1 : v = lagW3 1
        · subst hv1
          have hw4 : weight (Fin.insertNth (0 : Fin 5) true (lagW3 1)) = 4 := by decide
          have hnot4 : ¬ weight (Fin.insertNth (0 : Fin 5) true (lagW3 1)) < 4 := by omega
          dsimp only [gU, upperProfileFace]
          rw [if_pos (Or.inr rfl), Polynomial.eval_X, dif_neg hnot4, if_pos hw4,
            face0_missCoord.2.1, hlow2A, hlow2B, hA1_eq, hB1_eq]
        · by_cases hv2 : v = lagW3 2
          · subst hv2
            have hw4 : weight (Fin.insertNth (0 : Fin 5) true (lagW3 2)) = 4 := by decide
            have hnot4 : ¬ weight (Fin.insertNth (0 : Fin 5) true (lagW3 2)) < 4 := by omega
            have hne01 : ¬ (lagW3 2 = lagW3 0 ∨ lagW3 2 = lagW3 1) := by decide
            dsimp only [gU, upperProfileFace]
            rw [if_neg hne01, if_pos rfl, Polynomial.eval_C, dif_neg hnot4, if_pos hw4,
              face0_missCoord.2.2.1, hA3_eq, hB3_eq]
          · by_cases hv3 : v = lagW3 3
            · subst hv3
              have hw4 : weight (Fin.insertNth (0 : Fin 5) true (lagW3 3)) = 4 := by decide
              have hnot4 : ¬ weight (Fin.insertNth (0 : Fin 5) true (lagW3 3)) < 4 := by omega
              have hne01 : ¬ (lagW3 3 = lagW3 0 ∨ lagW3 3 = lagW3 1) := by decide
              have hne2 : lagW3 3 ≠ lagW3 2 := by decide
              dsimp only [gU, upperProfileFace]
              rw [if_neg hne01, if_neg hne2, if_pos rfl, Polynomial.eval_C, dif_neg hnot4, if_pos hw4,
                face0_missCoord.2.2.2, hA4_eq, hB4_eq]
            · have hnot4 : weight (Fin.insertNth (0 : Fin 5) true v) ≠ 4 := fun h4 ↦ by
                rcases (face0_lag_weights v).mp h4 with h | h | h | h
                · exact hv0 h
                · exact hv1 h
                · exact hv2 h
                · exact hv3 h
              dsimp only [gU, upperProfileFace]
              rw [if_neg (by rintro (h | h); exact hv0 h; exact hv1 h), if_neg hv2, if_neg hv3]
              by_cases hw : weight (Fin.insertNth (0 : Fin 5) true v) < 4
              · rw [dif_pos hw, dif_pos hw, Polynomial.eval_C]
                simp only [y1, updateOrbit1, priv12_01_upper0_ne v hw, ite_false, hy]
              · rw [dif_neg hw, dif_neg hw, if_neg hnot4]
                exact Polynomial.eval_zero
    rw [hprof]
    exact hPvan y1 hy1 hlow_all
  have he := congrArg (Polynomial.eval u) hfU
  rw [Polynomial.eval_zero, eval_poly_aeval_v4] at he
  refine Eq.trans (congrArg (fun f ↦ eval f P) (funext fun v ↦ ?_)) he
  dsimp only [gU]
  split_ifs <;> simp

private def sigma01Vertex (v : Vertex 4) : Vertex 4 :=
  if v 0 = true ∧ v 1 = false then fun k ↦ v (Equiv.swap 0 1 k) else v

private theorem sigma01Vertex_eq_fixed :
    (∀ v : Vertex 4, sigma01Vertex v = lagW3 0 → v = lagW3 0 ∨ v = lagW3 1) ∧
    (∀ v : Vertex 4, sigma01Vertex v = lagW3 1 → v = lagW3 0 ∨ v = lagW3 1) ∧
    (∀ v : Vertex 4, sigma01Vertex v = lagW3 2 → v = lagW3 2) ∧
    (∀ v : Vertex 4, sigma01Vertex v = lagW3 3 → v = lagW3 3) ∧
    (∀ v : Vertex 4, sigma01Vertex v = top4V → v = top4V) := by decide

private theorem sigma01_direct0_mem :
    ∀ v : Vertex 4, v ≠ top4V → v ≠ lagW3 0 → v ≠ lagW3 1 → v ≠ lagW3 2 → v ≠ lagW3 3 →
      weight (Fin.insertNth (0 : Fin 5) true v) < 4 := by decide

private theorem sigma01_direct0_delta :
    ∀ (v : Vertex 4) (h : weight (Fin.insertNth (0 : Fin 5) true v) < 4),
      deltaRep 1 ⟨Fin.insertNth 0 true v, h⟩ =
        ⟨Fin.insertNth 0 true (sigma01Vertex v), by
          rw [show weight (Fin.insertNth (0 : Fin 5) true (sigma01Vertex v)) =
            weight (Fin.insertNth (0 : Fin 5) true v) by
              have : ∀ w : Vertex 4, weight (Fin.insertNth (0 : Fin 5) true (sigma01Vertex w)) =
                weight (Fin.insertNth (0 : Fin 5) true w) := by decide
              exact this v]
          exact h⟩ := by decide

/-- **Lemma 6(4a)** on `Σ₀₁`: under `DoubleVAN` on the `{1,2}` core, `A` and `B` vanish on every
point `w` of `Σ₀₁` with `l₂ = p(w₁₃)/q(w₁₃)` and `l₃ = p(w₁₂)/q(w₁₂)`. -/
theorem lemma6_sigma01_vanish [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hT : SingW3SuppEq Q {1, 2})
    (phi : CorePhiData Q)
    (hvan12 : ∀ d : Fin 5, deltaMap 1 (hatA Q d) = 0 ∧ deltaMap 1 (hatB Q d) = 0)
    (hvan23 : ∀ d : Fin 5, deltaMap 2 (hatA Q d) = 0 ∧ deltaMap 2 (hatB Q d) = 0)
    (w : Vertex 4 → K) (hw01 : OnSigma01 w)
    (hq13 : phi.q.eval (w (v4Low 6)) ≠ 0) (hq12 : phi.q.eval (w (v4Low 7)) ≠ 0)
    (hl2 : w (lagW3 2) = phi.p.eval (w (v4Low 6)) / phi.q.eval (w (v4Low 6)))
    (hl3 : w (lagW3 3) = phi.p.eval (w (v4Low 7)) / phi.q.eval (w (v4Low 7))) :
    eval w (pderiv top4V Q) = 0 ∧ eval w (killVarBT top4V Q) = 0 := by
  have hcan := (allDegCandidate_of_isBHCCPoly h.hQ).1
  have hMA := hcan.multiAffine
  have hratio := lemma6_sigma12_ratio h hT phi hvan12 hvan23
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr (s12NPoly_ne_zero h hT)
  have hnd := s12_nondeg_of_eval hx
  -- Prove for any `P` with `P.degreeOf top4V = 0`, `P.degreeOf (lagW3 2) ≤ 1`, `P.degreeOf (lagW3 3) ≤ 1`,
  -- and `hPvan` on face `0` of `Δ₁₂`.
  have hvan_poly (P : MvPolynomial (Vertex 4) K) (hPtop : P.degreeOf top4V = 0)
      (hPl2 : P.degreeOf (lagW3 2) ≤ 1) (hPl3 : P.degreeOf (lagW3 3) ≤ 1)
      (hPvan : ∀ y : InitialData 4 K, (∀ M, y (deltaRep 1 M) = y M) →
        (∀ m : Fin 5, m ≠ 0 → eval y (lowerA4 (polyFn Q) m) ≠ 0) →
        eval (upperProfileFace Q y 0) P = 0) :
      eval w P = 0 := by
    -- Clear denominators `q(w13) * q(w12)` in `P` with `l2 = p(w13)/q(w13)`, `l3 = p(w12)/q(w12)`!
    -- Since `P` is affine in `lagW3 2` and `lagW3 3`, write:
    -- `P = C00 + C10 * l2 + C01 * l3 + C11 * l2 * l3`, so clearing gives a polynomial `G`!
    let P_l2_0 := killVarBT (lagW3 2) P
    let P_l2_1 := pderiv (lagW3 2) P
    have hsplit2 : P = P_l2_0 + X (lagW3 2) * P_l2_1 := eq_killVarBT_add_X_mul_pderiv hPl2
    have hdeg3_0 : P_l2_0.degreeOf (lagW3 3) ≤ 1 :=
      (GlobalO1Branch2.degreeOf_killVarBT_le _ _ _).trans hPl3
    have hdeg3_1 : P_l2_1.degreeOf (lagW3 3) ≤ 1 :=
      (pderiv_degreeOf_le_bt _ _ _).trans hPl3
    let C00 := killVarBT (lagW3 3) P_l2_0
    let C01 := pderiv (lagW3 3) P_l2_0
    let C10 := killVarBT (lagW3 3) P_l2_1
    let C11 := pderiv (lagW3 3) P_l2_1
    have hsplit3_0 : P_l2_0 = C00 + X (lagW3 3) * C01 := eq_killVarBT_add_X_mul_pderiv hdeg3_0
    have hsplit3_1 : P_l2_1 = C10 + X (lagW3 3) * C11 := eq_killVarBT_add_X_mul_pderiv hdeg3_1
    let q13 : MvPolynomial (Vertex 4) K := phi.q.eval₂ C (X (v4Low 6))
    let p13 : MvPolynomial (Vertex 4) K := phi.p.eval₂ C (X (v4Low 6))
    let q12 : MvPolynomial (Vertex 4) K := phi.q.eval₂ C (X (v4Low 7))
    let p12 : MvPolynomial (Vertex 4) K := phi.p.eval₂ C (X (v4Low 7))
    let G : MvPolynomial (Vertex 4) K :=
      rename sigma01Vertex (q13 * q12 * C00 + q13 * p12 * C01 + p13 * q12 * C10 + p13 * p12 * C11)
    -- Show `G = 0` via `face0Sub u` on `Δ₁₂`!
    let w13Init : InitialVertex 4 := ⟨Fin.insertNth 0 true (v4Low 6), by decide⟩
    let w12Init : InitialVertex 4 := ⟨Fin.insertNth 0 true (v4Low 7), by decide⟩
    let good0 : InitRing K :=
      deltaMap 1 (lowerA4 (polyFn Q) 3 * lowerA4 (polyFn Q) 4 *
        initPrivateDisc Q 0 0 * phi.q.eval₂ C (X w13Init) * phi.q.eval₂ C (X w12Init))
    have hgood0_ne : good0 ≠ 0 := by
      simp only [good0, map_mul]
      have hA3_ne : deltaMap 1 (lowerA4 (polyFn Q) 3) ≠ 0 := by
        intro hz
        have he := congrArg (eval (baseInit x)) hz
        rw [eval_deltaMap_layered, eval_lowerA4_derivative hMA, (eval_layB_A_B hMA x 3).1, map_zero] at he
        exact hnd.2.1 he
      have hA4_ne : deltaMap 1 (lowerA4 (polyFn Q) 4) ≠ 0 := by
        intro hz
        have he := congrArg (eval (baseInit x)) hz
        rw [eval_deltaMap_layered, eval_lowerA4_derivative hMA, (eval_layB_A_B hMA x 4).1, map_zero] at he
        exact hnd.2.1 he
      have hd_ne : deltaMap 1 (initPrivateDisc Q 0 0) ≠ 0 :=
        delta1_initPrivateDisc_0_0_ne_zero hMA hcan.irreducible
          (h.hQ.degreeOf_eq_one (lagW3 0)) (h.hQ.degreeOf_eq_one top4V)
      have hq13_ne : deltaMap 1 (phi.q.eval₂ C (X w13Init)) ≠ 0 := by
        intro hz
        have he := congrArg (eval (baseInit x)) hz
        rw [eval_deltaMap_layered, eval_poly_eval₂_X, map_zero] at he
        have hw : weight w13Init.1 = 3 := by decide
        have hval : layB (x 0) (x 1) (x 2) (x 3) w13Init = x 3 := by simp [layB, w3PerturbInit, hw]
        rw [hval] at he
        exact phi.eval_q_ne_zero hnd.1 he
      have hq12_ne : deltaMap 1 (phi.q.eval₂ C (X w12Init)) ≠ 0 := by
        intro hz
        have he := congrArg (eval (baseInit x)) hz
        rw [eval_deltaMap_layered, eval_poly_eval₂_X, map_zero] at he
        have hw : weight w12Init.1 = 3 := by decide
        have hval : layB (x 0) (x 1) (x 2) (x 3) w12Init = x 3 := by simp [layB, w3PerturbInit, hw]
        rw [hval] at he
        exact phi.eval_q_ne_zero hnd.1 he
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hA3_ne hA4_ne) hd_ne) hq13_ne) hq12_ne
    let face0Sub (u : K) : MvPolynomial (Vertex 4) K →ₐ[K] InitRing K :=
      aeval (fun v : Vertex 4 ↦
        if v = lagW3 0 ∨ v = lagW3 1 then C u
        else if v = lagW3 2 ∨ v = lagW3 3 then 0
        else if h : weight (Fin.insertNth (0 : Fin 5) true v) < 4 then
          X (deltaRep 1 ⟨Fin.insertNth 0 true v, h⟩)
        else 0)
    have hG_deg (u : Vertex 4) (hu : u = lagW3 2 ∨ u = lagW3 3 ∨ u = top4V) : G.degreeOf u = 0 := by
      have hnot : u ∉ G.vars := by
        intro hv
        obtain ⟨v, hv', hve⟩ := mem_vars_rename sigma01Vertex _ hv
        have hvu : v = u := by
          rcases hu with rfl | rfl | rfl
          · exact sigma01Vertex_eq_fixed.2.2.1 v hve
          · exact sigma01Vertex_eq_fixed.2.2.2.1 v hve
          · exact sigma01Vertex_eq_fixed.2.2.2.2 v hve
        rcases hvu.symm with rfl
        have hpoly_deg (g : Polynomial K) (s : Vertex 4) (hs : s = v4Low 6 ∨ s = v4Low 7) :
            (g.eval₂ (C : K →+* MvPolynomial (Vertex 4) K) (X s)).degreeOf u = 0 := by
          have hne : s ≠ u := by rcases hs with rfl | rfl <;> rcases hu with rfl | rfl | rfl <;> decide
          induction g using Polynomial.induction_on' with
          | add a b ha hb =>
            rw [Polynomial.eval₂_add]
            exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le ha.le hb.le))
          | monomial n a =>
            rw [Polynomial.eval₂_monomial]
            have hp : ((X s : MvPolynomial (Vertex 4) K) ^ n).degreeOf u = 0 := by
              induction n with
              | zero => simp
              | succ m ih =>
                rw [pow_succ]
                exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by
                  rw [ih, zero_add, degreeOf_X, if_neg (Ne.symm hne)]))
            exact Nat.eq_zero_of_le_zero ((degreeOf_C_mul_le _ _ _).trans hp.le)
        have hC_deg (S : MvPolynomial (Vertex 4) K) (hS : S = C00 ∨ S = C01 ∨ S = C10 ∨ S = C11) :
            S.degreeOf u = 0 := by
          rcases hS with rfl | rfl | rfl | rfl
          · rcases hu with rfl | rfl | rfl
            · exact Nat.eq_zero_of_le_zero ((GlobalO1Branch2.degreeOf_killVarBT_le _ _ _).trans
                (degreeOf_killVarBT_self _ _).le)
            · exact degreeOf_killVarBT_self _ _
            · exact Nat.eq_zero_of_le_zero ((GlobalO1Branch2.degreeOf_killVarBT_le _ _ _).trans
                ((GlobalO1Branch2.degreeOf_killVarBT_le _ _ _).trans hPtop.le))
          · rcases hu with rfl | rfl | rfl
            · exact Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans
                (degreeOf_killVarBT_self _ _).le)
            · exact degreeOf_pderiv_self_eq_zero_bt hdeg3_0
            · exact Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans
                ((GlobalO1Branch2.degreeOf_killVarBT_le _ _ _).trans hPtop.le))
          · rcases hu with rfl | rfl | rfl
            · exact Nat.eq_zero_of_le_zero ((GlobalO1Branch2.degreeOf_killVarBT_le _ _ _).trans
                (degreeOf_pderiv_self_eq_zero_bt hPl2).le)
            · exact degreeOf_killVarBT_self _ _
            · exact Nat.eq_zero_of_le_zero ((GlobalO1Branch2.degreeOf_killVarBT_le _ _ _).trans
                ((pderiv_degreeOf_le_bt _ _ _).trans hPtop.le))
          · rcases hu with rfl | rfl | rfl
            · exact Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans
                (degreeOf_pderiv_self_eq_zero_bt hPl2).le)
            · exact degreeOf_pderiv_self_eq_zero_bt hdeg3_1
            · exact Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt _ _ _).trans
                ((pderiv_degreeOf_le_bt _ _ _).trans hPtop.le))
        have htot : (q13 * q12 * C00 + q13 * p12 * C01 + p13 * q12 * C10 + p13 * p12 * C11).degreeOf u = 0 := by
          have hmul0 (a b : MvPolynomial (Vertex 4) K) (ha : a.degreeOf u = 0) (hb : b.degreeOf u = 0) :
              (a * b).degreeOf u = 0 :=
            Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [ha, hb]))
          have hadd0 (a b : MvPolynomial (Vertex 4) K) (ha : a.degreeOf u = 0) (hb : b.degreeOf u = 0) :
              (a + b).degreeOf u = 0 :=
            Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le ha.le hb.le))
          have hq13 : q13.degreeOf u = 0 := hpoly_deg _ _ (Or.inl rfl)
          have hp13 : p13.degreeOf u = 0 := hpoly_deg _ _ (Or.inl rfl)
          have hq12 : q12.degreeOf u = 0 := hpoly_deg _ _ (Or.inr rfl)
          have hp12 : p12.degreeOf u = 0 := hpoly_deg _ _ (Or.inr rfl)
          exact hadd0 _ _ (hadd0 _ _ (hadd0 _ _
            (hmul0 _ _ (hmul0 _ _ hq13 hq12) (hC_deg C00 (Or.inl rfl)))
            (hmul0 _ _ (hmul0 _ _ hq13 hp12) (hC_deg C01 (Or.inr (Or.inl rfl)))))
            (hmul0 _ _ (hmul0 _ _ hp13 hq12) (hC_deg C10 (Or.inr (Or.inr (Or.inl rfl))))))
            (hmul0 _ _ (hmul0 _ _ hp13 hp12) (hC_deg C11 (Or.inr (Or.inr (Or.inr rfl)))))
        exact (mem_vars_iff_degreeOf_ne_zero.mp hv') htot
      by_contra hn; exact hnot (mem_vars_iff_degreeOf_ne_zero.mpr hn)
    have hface0_zero (u : K) : face0Sub u G = 0 := by
      have hprod : good0 * face0Sub u G = 0 := by
        apply MvPolynomial.funext
        intro y_raw
        let y : InitialData 4 K := fun M ↦ y_raw (deltaRep 1 M)
        have hy : ∀ M, y (deltaRep 1 M) = y M := by
          intro M; have hidem : ∀ N : InitialVertex 4, deltaRep 1 (deltaRep 1 N) = deltaRep 1 N := by decide
          simp [y, hidem]
        have hev_delta (S : InitRing K) : eval y_raw (deltaMap 1 S) = eval y S := by
          rw [deltaMap, eval_rename]; rfl
        have hsub_y : eval y_raw (face0Sub u G) = eval y (face0Sub u G) := by
          dsimp only [face0Sub]
          rw [RegCascade.eval_aeval_rc, RegCascade.eval_aeval_rc]
          refine congrArg (fun f ↦ eval f G) (funext fun v ↦ ?_)
          split_ifs <;> simp [y, hy]
        simp only [map_mul, map_zero, good0, hev_delta]
        by_cases hg : eval y (lowerA4 (polyFn Q) 3) * eval y (lowerA4 (polyFn Q) 4) *
            eval y (initPrivateDisc Q 0 0) * eval y (phi.q.eval₂ C (X w13Init)) *
            eval y (phi.q.eval₂ C (X w12Init)) = 0
        · rw [hg, zero_mul]
        have hA3' : eval y (lowerA4 (polyFn Q) 3) ≠ 0 :=
          left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hg)))
        have hA4' : eval y (lowerA4 (polyFn Q) 4) ≠ 0 :=
          right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hg)))
        have hd1' : eval (lower4 y 1) (privateDisc Q (lagW3 0) top4V) ≠ 0 := by
          have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hg))
          rw [eval_initPrivateDisc] at this
          simpa [show ((0 : Fin 5).succAbove 0) = 1 by decide,
            show lagIndex (1 : Fin 5) 0 = 0 by decide] using this
        have hq13_y : phi.q.eval (y w13Init) ≠ 0 := by
          have := right_ne_zero_of_mul (left_ne_zero_of_mul hg)
          rwa [eval_poly_eval₂_X] at this
        have hq12_y : phi.q.eval (y w12Init) ≠ 0 := by
          have := right_ne_zero_of_mul hg
          rwa [eval_poly_eval₂_X] at this
        have hlow3_l1 : lower4 y 3 (lagW3 1) = y w13Init := by
          have hEq : Fin.insertNth (3 : Fin 5) false (lagW3 1) = w13Init.1 := by decide
          have hw : weight (Fin.insertNth (3 : Fin 5) false (lagW3 1)) < 4 := by decide
          simp only [lower4, ext0, hw, dite_true]; congr 1; exact Subtype.ext hEq
        have hlow4_l1 : lower4 y 4 (lagW3 1) = y w12Init := by
          have hEq : Fin.insertNth (4 : Fin 5) false (lagW3 1) = w12Init.1 := by decide
          have hw : weight (Fin.insertNth (4 : Fin 5) false (lagW3 1)) < 4 := by decide
          simp only [lower4, ext0, hw, dite_true]; congr 1; exact Subtype.ext hEq
        have hrat3 := congrArg (eval (lower4 y 3)) hratio
        simp only [map_add, map_mul, map_zero, sigma12Map, eval_rename, eval_poly_eval₂_X, hlow3_l1] at hrat3
        rw [show (lower4 y 3 ∘ sigma12Vertex) = lower4 y 3 from
            funext (lower4_delta1_sigma12 y hy 3 (Or.inl rfl)),
          ← (eval_lower4_eq_pderiv_killVarBT hMA y 3).1,
          ← (eval_lower4_eq_pderiv_killVarBT hMA y 3).2] at hrat3
        have hz3 : -eval y (lowerB4 (polyFn Q) 3) / eval y (lowerA4 (polyFn Q) 3) =
            phi.p.eval (y w13Init) / phi.q.eval (y w13Init) := by
          field_simp [hA3', hq13_y]; linear_combination -hrat3
        have hrat4 := congrArg (eval (lower4 y 4)) hratio
        simp only [map_add, map_mul, map_zero, sigma12Map, eval_rename, eval_poly_eval₂_X, hlow4_l1] at hrat4
        rw [show (lower4 y 4 ∘ sigma12Vertex) = lower4 y 4 from
            funext (lower4_delta1_sigma12 y hy 4 (Or.inr rfl)),
          ← (eval_lower4_eq_pderiv_killVarBT hMA y 4).1,
          ← (eval_lower4_eq_pderiv_killVarBT hMA y 4).2] at hrat4
        have hz4 : -eval y (lowerB4 (polyFn Q) 4) / eval y (lowerA4 (polyFn Q) 4) =
            phi.p.eval (y w12Init) / phi.q.eval (y w12Init) := by
          field_simp [hA4', hq12_y]; linear_combination -hrat4
        have hvan := van12_face0_eliminate_l01 hMA hPvan y hy hA3' hA4' hd1' u
        let pt : Vertex 4 → K := fun v ↦
          if v = lagW3 0 ∨ v = lagW3 1 then u
          else if v = lagW3 2 then -eval y (lowerB4 (polyFn Q) 3) / eval y (lowerA4 (polyFn Q) 3)
          else if v = lagW3 3 then -eval y (lowerB4 (polyFn Q) 4) / eval y (lowerA4 (polyFn Q) 4)
          else if h : weight (Fin.insertNth (0 : Fin 5) true v) < 4 then y ⟨Fin.insertNth 0 true v, h⟩
          else 0
        have hpt6 : pt (v4Low 6) = y w13Init := by
          have hw6 : weight (Fin.insertNth (0 : Fin 5) true (v4Low 6)) < 4 := by decide
          dsimp only [pt]
          rw [if_neg (show ¬ (v4Low 6 = lagW3 0 ∨ v4Low 6 = lagW3 1) by decide),
            if_neg (show v4Low 6 ≠ lagW3 2 by decide),
            if_neg (show v4Low 6 ≠ lagW3 3 by decide), dif_pos hw6]
        have hpt7 : pt (v4Low 7) = y w12Init := by
          have hw7 : weight (Fin.insertNth (0 : Fin 5) true (v4Low 7)) < 4 := by decide
          dsimp only [pt]
          rw [if_neg (show ¬ (v4Low 7 = lagW3 0 ∨ v4Low 7 = lagW3 1) by decide),
            if_neg (show v4Low 7 ≠ lagW3 2 by decide),
            if_neg (show v4Low 7 ≠ lagW3 3 by decide), dif_pos hw7]
        have hpt_sig : (pt ∘ sigma01Vertex) = pt := by
          funext v
          by_cases hv01 : v = lagW3 0 ∨ v = lagW3 1
          · have h01 : sigma01Vertex (lagW3 0) = lagW3 0 ∧ sigma01Vertex (lagW3 1) = lagW3 0 := by decide
            rcases hv01 with rfl | rfl <;> simp [pt, h01]
          · by_cases hv2 : v = lagW3 2
            · subst hv2; simp [pt, sigma01Vertex, lagW3]
            · by_cases hv3 : v = lagW3 3
              · subst hv3; simp [pt, sigma01Vertex, lagW3]
              · by_cases hvtop : v = top4V
                · subst hvtop
                  simp [pt, sigma01Vertex, top4V, lagW3]
                · have hw := sigma01_direct0_mem v hvtop (fun h ↦ hv01 (Or.inl h))
                    (fun h ↦ hv01 (Or.inr h)) hv2 hv3
                  have hne01 : ¬ (sigma01Vertex v = lagW3 0 ∨ sigma01Vertex v = lagW3 1) := by
                    rintro (h | h)
                    · exact hv01 (sigma01Vertex_eq_fixed.1 v h)
                    · exact hv01 (sigma01Vertex_eq_fixed.2.1 v h)
                  have hne2 : sigma01Vertex v ≠ lagW3 2 := fun h ↦ hv2 (sigma01Vertex_eq_fixed.2.2.1 v h)
                  have hne3 : sigma01Vertex v ≠ lagW3 3 := fun h ↦ hv3 (sigma01Vertex_eq_fixed.2.2.2.1 v h)
                  have hws : weight (Fin.insertNth (0 : Fin 5) true (sigma01Vertex v)) < 4 := by
                    have : ∀ s : Vertex 4, weight (Fin.insertNth (0 : Fin 5) true (sigma01Vertex s)) =
                      weight (Fin.insertNth (0 : Fin 5) true s) := by decide
                    rw [this]; exact hw
                  have hidem01 : ∀ s : Vertex 4, sigma01Vertex (sigma01Vertex s) = sigma01Vertex s := by
                    decide
                  simp only [Function.comp_apply, pt, hv01, hv2, hv3, hne01, hne2, hne3,
                    ite_false, hw, hws, dite_true]
                  rw [← hy ⟨Fin.insertNth 0 true (sigma01Vertex v), hws⟩,
                    ← hy ⟨Fin.insertNth 0 true v, hw⟩,
                    sigma01_direct0_delta v hw,
                    sigma01_direct0_delta (sigma01Vertex v) hws]
                  congr 1
                  apply Subtype.ext
                  dsimp only
                  rw [hidem01]
        have hG_eval : eval y (face0Sub u G) = eval pt G := by
          dsimp only [face0Sub]
          rw [RegCascade.eval_aeval_rc]
          apply eval_eq_of_vars_eq
          intro v hv
          have hne2 : v ≠ lagW3 2 := fun he ↦ (mem_vars_iff_degreeOf_ne_zero.mp hv) (he ▸ hG_deg _ (Or.inl rfl))
          have hne3 : v ≠ lagW3 3 := fun he ↦ (mem_vars_iff_degreeOf_ne_zero.mp hv) (he ▸ hG_deg _ (Or.inr (Or.inl rfl)))
          have hnet : v ≠ top4V := fun he ↦ (mem_vars_iff_degreeOf_ne_zero.mp hv) (he ▸ hG_deg _ (Or.inr (Or.inr rfl)))
          by_cases hv01 : v = lagW3 0 ∨ v = lagW3 1
          · simp [pt, hv01]
          · have hw := sigma01_direct0_mem v hnet (fun h ↦ hv01 (Or.inl h)) (fun h ↦ hv01 (Or.inr h)) hne2 hne3
            simp only [pt, hv01, hne2, hne3, or_self, ite_false, hw, dite_true, eval_X, hy]
        have hG_pt : eval pt G = 0 := by
          dsimp only [G]
          rw [eval_rename, hpt_sig]
          simp only [map_add, map_mul, q13, p13, q12, p12, eval_poly_eval₂_X, hpt6, hpt7]
          have hP_exp := congrArg (eval pt) hsplit2
          rw [hsplit3_0, hsplit3_1] at hP_exp
          simp only [map_add, map_mul, eval_X] at hP_exp
          have hpt2 : pt (lagW3 2) = phi.p.eval (y w13Init) / phi.q.eval (y w13Init) := by
            simp [pt, hz3, show lagW3 2 ≠ lagW3 0 by decide, show lagW3 2 ≠ lagW3 1 by decide]
          have hpt3 : pt (lagW3 3) = phi.p.eval (y w12Init) / phi.q.eval (y w12Init) := by
            simp [pt, hz4, show lagW3 3 ≠ lagW3 0 by decide, show lagW3 3 ≠ lagW3 1 by decide,
              show lagW3 3 ≠ lagW3 2 by decide]
          rw [hvan, hpt2, hpt3] at hP_exp
          have hmul := congrArg (fun t ↦ phi.q.eval (y w13Init) * phi.q.eval (y w12Init) * t) hP_exp.symm
          rw [mul_zero] at hmul
          have hdiv1 : phi.q.eval (y w13Init) * (phi.p.eval (y w13Init) / phi.q.eval (y w13Init)) =
              phi.p.eval (y w13Init) := mul_div_cancel₀ _ hq13_y
          have hdiv2 : phi.q.eval (y w12Init) * (phi.p.eval (y w12Init) / phi.q.eval (y w12Init)) =
              phi.p.eval (y w12Init) := mul_div_cancel₀ _ hq12_y
          linear_combination hmul
            - (phi.q.eval (y w13Init) * eval pt C01) * hdiv2
            - (phi.q.eval (y w12Init) * eval pt C10) * hdiv1
            - (phi.q.eval (y w13Init) * (phi.p.eval (y w13Init) / phi.q.eval (y w13Init)) * eval pt C11) * hdiv2
            - (phi.p.eval (y w12Init) * eval pt C11) * hdiv1
        rw [hsub_y, hG_eval, hG_pt, mul_zero]
      exact (mul_eq_zero.mp hprod).resolve_left hgood0_ne
    -- Deduce `eval w G = 0` directly from `face0Sub (w (lagW3 0)) G = 0`!
    have hG_w : eval w G = 0 := by
      let yw : InitialData 4 K := fun M ↦
        if M.1 0 = true then w (sigma01Vertex (Fin.removeNth 0 M.1)) else 0
      have h0 := congrArg (eval yw) (hface0_zero (w (lagW3 0)))
      dsimp only [face0Sub] at h0
      rw [map_zero, RegCascade.eval_aeval_rc] at h0
      rw [← h0]
      apply eval_eq_of_vars_eq
      intro v hv
      have hne2 : v ≠ lagW3 2 := fun he ↦ (mem_vars_iff_degreeOf_ne_zero.mp hv) (he ▸ hG_deg _ (Or.inl rfl))
      have hne3 : v ≠ lagW3 3 := fun he ↦ (mem_vars_iff_degreeOf_ne_zero.mp hv) (he ▸ hG_deg _ (Or.inr (Or.inl rfl)))
      have hnet : v ≠ top4V := fun he ↦ (mem_vars_iff_degreeOf_ne_zero.mp hv) (he ▸ hG_deg _ (Or.inr (Or.inr rfl)))
      have hwsig : ∀ u : Vertex 4, w (sigma01Vertex u) = w u := by
        intro u
        unfold sigma01Vertex
        split_ifs
        · exact hw01 u
        · rfl
      by_cases hv01 : v = lagW3 0 ∨ v = lagW3 1
      · rcases hv01 with rfl | rfl
        · simp
        · simp only [or_true, ite_true, eval_C]
          have hswap : (fun k : Fin 4 ↦ lagW3 1 (Equiv.swap 0 1 k)) = lagW3 0 := by decide
          rw [← hswap, hw01]
      · have hw := sigma01_direct0_mem v hnet (fun h ↦ hv01 (Or.inl h)) (fun h ↦ hv01 (Or.inr h)) hne2 hne3
        simp only [hv01, hne2, hne3, or_self, ite_false, hw, dite_true, eval_X, yw]
        have h0t : (deltaRep 1 ⟨Fin.insertNth (0 : Fin 5) true v, hw⟩).1 0 = true := by
          rw [sigma01_direct0_delta v hw]; simp
        have hrm : Fin.removeNth 0 (deltaRep 1 ⟨Fin.insertNth (0 : Fin 5) true v, hw⟩).1 =
            sigma01Vertex v := by
          rw [sigma01_direct0_delta v hw]; simp
        have hidem01 : ∀ s : Vertex 4, sigma01Vertex (sigma01Vertex s) = sigma01Vertex s := by decide
        rw [if_pos h0t, hrm, hidem01, hwsig]
    -- Expand `eval w G = q(w13) * q(w12) * eval w P = 0` and cancel `q(w13) * q(w12) ≠ 0`!
    have hwsig : (w ∘ sigma01Vertex) = w := by
      funext u; simp only [Function.comp_apply, sigma01Vertex]; split_ifs
      · exact hw01 u
      · rfl
    dsimp only [G] at hG_w
    rw [eval_rename, hwsig] at hG_w
    simp only [map_add, map_mul, q13, p13, q12, p12, eval_poly_eval₂_X] at hG_w
    have hP_w := congrArg (eval w) hsplit2
    rw [hsplit3_0, hsplit3_1] at hP_w
    simp only [map_add, map_mul, eval_X, hl2, hl3] at hP_w
    have hprod_w : phi.q.eval (w (v4Low 6)) * phi.q.eval (w (v4Low 7)) * eval w P = 0 := by
      rw [hP_w]
      have hdiv1 : phi.q.eval (w (v4Low 6)) * (phi.p.eval (w (v4Low 6)) / phi.q.eval (w (v4Low 6))) =
          phi.p.eval (w (v4Low 6)) := mul_div_cancel₀ _ hq13
      have hdiv2 : phi.q.eval (w (v4Low 7)) * (phi.p.eval (w (v4Low 7)) / phi.q.eval (w (v4Low 7))) =
          phi.p.eval (w (v4Low 7)) := mul_div_cancel₀ _ hq12
      linear_combination hG_w
        + (phi.q.eval (w (v4Low 6)) * eval w C01) * hdiv2
        + (phi.q.eval (w (v4Low 7)) * eval w C10) * hdiv1
        + (phi.q.eval (w (v4Low 6)) * (phi.p.eval (w (v4Low 6)) / phi.q.eval (w (v4Low 6))) * eval w C11) * hdiv2
        + (phi.p.eval (w (v4Low 7)) * eval w C11) * hdiv1
    exact (mul_eq_zero.mp hprod_w).resolve_left (mul_ne_zero hq13 hq12)
  refine ⟨hvan_poly (pderiv top4V Q) (degreeOf_pderiv_self_eq_zero_bt (hMA top4V))
      ((pderiv_degreeOf_le_bt _ _ _).trans (hMA _))
      ((pderiv_degreeOf_le_bt _ _ _).trans (hMA _))
      (fun y hy hlow ↦ (eval_upperProfileFace_eq_zero_of_deltaMap hMA 1 0 (hvan12 0).1 (hvan12 0).2 y hy hlow).1),
    hvan_poly (killVarBT top4V Q) (degreeOf_killVarBT_self top4V Q)
      ((GlobalO1Branch2.degreeOf_killVarBT_le _ _ _).trans (hMA _))
      ((GlobalO1Branch2.degreeOf_killVarBT_le _ _ _).trans (hMA _))
      (fun y hy hlow ↦ (eval_upperProfileFace_eq_zero_of_deltaMap hMA 1 0 (hvan12 0).1 (hvan12 0).2 y hy hlow).2)⟩

/-- **Lemma 6(4b)** on `Σ₂₃`: transported directly from `lemma6_sigma01_vanish` via `revDirPoly`. -/
theorem lemma6_sigma23_vanish [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hT : SingW3SuppEq Q {1, 2})
    (phi : CorePhiData Q)
    (hvan12 : ∀ d : Fin 5, deltaMap 1 (hatA Q d) = 0 ∧ deltaMap 1 (hatB Q d) = 0)
    (hvan23 : ∀ d : Fin 5, deltaMap 2 (hatA Q d) = 0 ∧ deltaMap 2 (hatB Q d) = 0)
    (w : Vertex 4 → K) (hw23 : OnSigma23 w)
    (hq12 : phi.q.eval (w (v4Low 7)) ≠ 0) (hq03 : phi.q.eval (w (v4Low 8)) ≠ 0)
    (hl0 : w (lagW3 0) = phi.p.eval (w (v4Low 7)) / phi.q.eval (w (v4Low 7)))
    (hl1 : w (lagW3 1) = phi.p.eval (w (v4Low 8)) / phi.q.eval (w (v4Low 8))) :
    eval w (pderiv top4V Q) = 0 ∧ eval w (killVarBT top4V Q) = 0 := by
  have hvan12_rev : ∀ d : Fin 5, deltaMap 1 (hatA (revDirPoly Q) d) = 0 ∧
      deltaMap 1 (hatB (revDirPoly Q) d) = 0 := by
    intro d
    have hA' : hatA (revDirPoly Q) d = revInitRing (hatA Q d.rev) := by
      simpa using (revInitRing_hatA Q d.rev).symm
    have hB' : hatB (revDirPoly Q) d = revInitRing (hatB Q d.rev) := by
      simpa using (revInitRing_hatB Q d.rev).symm
    rw [hA', hB']
    exact ⟨(deltaMap_revInitRing_eq_zero_iff 2 _).mpr (hvan23 d.rev).1,
      (deltaMap_revInitRing_eq_zero_iff 2 _).mpr (hvan23 d.rev).2⟩
  have hvan23_rev : ∀ d : Fin 5, deltaMap 2 (hatA (revDirPoly Q) d) = 0 ∧
      deltaMap 2 (hatB (revDirPoly Q) d) = 0 := by
    intro d
    have hA' : hatA (revDirPoly Q) d = revInitRing (hatA Q d.rev) := by
      simpa using (revInitRing_hatA Q d.rev).symm
    have hB' : hatB (revDirPoly Q) d = revInitRing (hatB Q d.rev) := by
      simpa using (revInitRing_hatB Q d.rev).symm
    rw [hA', hB']
    exact ⟨(deltaMap_revInitRing_eq_zero_iff 1 _).mpr (hvan12 d.rev).1,
      (deltaMap_revInitRing_eq_zero_iff 1 _).mpr (hvan12 d.rev).2⟩
  have hT_rev : SingW3SuppEq (revDirPoly Q) {1, 2} := by
    have himg : ({1, 2} : Finset (Fin 4)).image Fin.rev = {1, 2} := by decide
    rw [← himg]; exact singW3SuppEq_revDirPoly hT
  let w' : Vertex 4 → K := fun v ↦ w (revVertex v)
  have hw'01 : OnSigma01 w' := by
    intro v
    have hswap : revVertex (fun k : Fin 4 ↦ v (Equiv.swap 0 1 k)) =
        (fun k : Fin 4 ↦ revVertex v (Equiv.swap 2 3 k)) := by revert v; decide
    simp only [w', hswap]
    exact hw23 (revVertex v)
  have hw'6 : w' (v4Low 6) = w (v4Low 8) := by
    have h1 : revVertex (v4Low 6) = (fun k : Fin 4 ↦ (v4Low 8) (Equiv.swap 2 3 k)) := by decide
    simp only [w', h1]
    exact hw23 (v4Low 8)
  have hw'7 : w' (v4Low 7) = w (v4Low 7) := by
    have h1 : revVertex (v4Low 7) = v4Low 7 := by decide
    simp only [w', h1]
  have hw'l2 : w' (lagW3 2) = w (lagW3 1) := by
    have h1 : revVertex (lagW3 2) = lagW3 1 := by decide
    simp only [w', h1]
  have hw'l3 : w' (lagW3 3) = w (lagW3 0) := by
    have h1 : revVertex (lagW3 3) = lagW3 0 := by decide
    simp only [w', h1]
  obtain ⟨hA', hB'⟩ := lemma6_sigma01_vanish (singData_revDirPoly h) hT_rev phi.revDir
    hvan12_rev hvan23_rev w' hw'01 (by rwa [hw'6]) (by rwa [hw'7])
    (by rw [hw'l2, hw'6]; exact hl1) (by rw [hw'l3, hw'7]; exact hl0)
  have htop_rev : revVertex top4V = top4V := by decide
  have hkill_rev : killVarBT top4V (revDirPoly Q) = revDirPoly (killVarBT top4V Q) := by
    apply MvPolynomial.funext; intro z
    rw [eval_killVarBT, OneStep.eval_revDirPoly, OneStep.eval_revDirPoly, eval_killVarBT]
    refine congrArg (fun f ↦ eval f Q) (funext fun v ↦ ?_)
    by_cases hv : v = top4V
    · subst hv; simp [htop_rev]
    · have hrv : revVertex v ≠ top4V := fun h ↦ hv (by rw [← OneStep.revVertex_involutive v, h, htop_rev])
      simp [hv, hrv]
  rw [pderiv_revDirPoly, htop_rev, OneStep.eval_revDirPoly] at hA'
  rw [hkill_rev, OneStep.eval_revDirPoly] at hB'
  have hww : (fun v ↦ w' (revVertex v)) = w := funext fun v ↦ by
    simp [w', OneStep.revVertex_involutive]
  rw [hww] at hA' hB'
  exact ⟨hA', hB'⟩

#print axioms delta34_hatA2_ne_zero
#print axioms anchor_two_data_of_singData
#print axioms corePhiData_of_core
#print axioms lemma6_sigma12_ratio
#print axioms lemma6_sigma12_dvd
#print axioms lemma6_sigma01_vanish
#print axioms lemma6_sigma23_vanish

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
