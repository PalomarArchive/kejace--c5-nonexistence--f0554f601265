module

public import IntegrableSystems.BHCC.Quadric.OneStepSetup

/-!
# Sparse eight-template exclusion for the quadratic one-step branch

Formalizes `docs/conjectures/o1-one-step-sparse-exclusion.md` §§3–4:
Given a multiaffine quadric `P` over a characteristic-zero field `K` with `IsOneStepLayerForm P a b c d`,
`a * c * d ≠ 0`, constant lower gradient `g`, and a homogeneous linear form `F` satisfying
`QOneStep P a b c d i = LOneStep P a b c d i * F` for all `i : Fin 5`, none of the eight
gradient-pair templates `(G0A | G0B | G3A | G3B) × (HA | HB)` is possible.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.Quadric.OneStep

open Cube MvPolynomial Function

section SparseTemplates

variable {K : Type*} [Field K]

/-- Four-cube vertex from its 4-bit integer mask `0..15`. -/
def vMask4 (m : ℕ) : Vertex 4 := fun i ↦ m.testBit i.val

/-- Five-cube vertex from its 5-bit integer mask `0..31`. -/
def vMask5 (m : ℕ) : Vertex 5 := fun i ↦ m.testBit i.val

/-- Initial 5-cube vertex from a mask of Hamming weight ≤ 3. -/
def initMask (m : ℕ) (hm : weight (vMask5 m) < 4) : Cube.InitialVertex 4 := ⟨vMask5 m, hm⟩

/-- The four possible lower-gradient templates `G0A, G0B, G3A, G3B`. -/
def gTemplate (t : Fin 4) (a c d : K) (v : Vertex 4) : K :=
  if v = top4V then 1
  else match t with
    | ⟨0, _⟩ => -- G0A: {0}->a, {0,1}->c, {0,2,3}->d (masks 1, 3, 13)
        if v = vMask4 1 then a else if v = vMask4 3 then c else if v = vMask4 13 then d else 0
    | ⟨1, _⟩ => -- G0B: {0}->a, {0,2}->c, {0,2,3}->d (masks 1, 5, 13)
        if v = vMask4 1 then a else if v = vMask4 5 then c else if v = vMask4 13 then d else 0
    | ⟨2, _⟩ => -- G3A: {3}->a, {2,3}->c, {0,1,3}->d (masks 8, 12, 11)
        if v = vMask4 8 then a else if v = vMask4 12 then c else if v = vMask4 11 then d else 0
    | ⟨3, _⟩ => -- G3B: {3}->a, {1,3}->c, {0,1,3}->d (masks 8, 10, 11)
        if v = vMask4 8 then a else if v = vMask4 10 then c else if v = vMask4 11 then d else 0

/-- The two possible top-Hessian templates `HA, HB` (with `h_∅ = 1, h_{123} = 1/a`). -/
def hTemplate (s : Fin 2) (a c d : K) (v : Vertex 4) : K :=
  if v = bot4V then 1
  else if v = vMask4 2 then c / a
  else if v = vMask4 14 then a⁻¹
  else match s with
    | ⟨0, _⟩ => -- HA: {2,3}->d/a (mask 12)
        if v = vMask4 12 then d / a else 0
    | ⟨1, _⟩ => -- HB: {1,3}->d/a (mask 10)
        if v = vMask4 10 then d / a else 0

/-- Coefficient of `X M` in `UForm g i v`. -/
noncomputable def uCoeff (g : Vertex 4 → LayerField K) (i : Fin 5) (v : Vertex 4)
    (M : Cube.InitialVertex 4) : LayerField K :=
  (UForm g i v).coeff (Finsupp.single M 1)

theorem uCoeff_eq (g : Vertex 4 → LayerField K) (i : Fin 5) (v : Vertex 4)
    (M : Cube.InitialVertex 4) :
    uCoeff g i v M =
      if weight (Fin.insertNth i true v : Vertex 5) < 4 then
        if (Fin.insertNth i true v : Vertex 5) = M.val then 1 else 0
      else if v = top4V then 0
      else if M.val (missCoord (Fin.insertNth i true v)) = false then
        -g (Fin.removeNth (missCoord (Fin.insertNth i true v)) M.val)
      else 0 := by
  unfold uCoeff UForm
  by_cases hw : weight (Fin.insertNth i true v : Vertex 5) < 4
  · simp only [hw, dite_true, ite_true, coeff_X]
    by_cases h : (Fin.insertNth i true v : Vertex 5) = M.val
    · have hsub : (⟨Fin.insertNth i true v, hw⟩ : Cube.InitialVertex 4) = M := Subtype.ext h
      simp [h]
    · have hsub : (⟨Fin.insertNth i true v, hw⟩ : Cube.InitialVertex 4) ≠ M :=
        fun he ↦ h (congrArg Subtype.val he)
      have hne : Finsupp.single (⟨Fin.insertNth i true v, hw⟩ : Cube.InitialVertex 4) (1 : ℕ) ≠
          Finsupp.single M 1 := fun he ↦ by
        have h1 := congrArg (fun f : Cube.InitialVertex 4 →₀ ℕ ↦ f M) he
        rw [Finsupp.single_eq_of_ne hsub.symm, Finsupp.single_eq_same] at h1
        exact zero_ne_one h1
      simp [h, hne]
  · simp only [hw, dite_false, ite_false]
    by_cases hv : v = top4V
    · simp [hv]
    · simp only [hv, ite_false, coeff_ZForm]

/-- `UForm g i v` is a pure linear combination of `X M`. -/
theorem UForm_eq_sum_single (g : Vertex 4 → LayerField K) (i : Fin 5) (v : Vertex 4) :
    UForm g i v = ∑ M : Cube.InitialVertex 4, C (uCoeff g i v M) * X M := by
  classical
  have hlin : ∀ p : DevRing K, (∃ c : Cube.InitialVertex 4 → LayerField K, p = ∑ M, C (c M) * X M) →
      p = ∑ M, C (p.coeff (Finsupp.single M 1)) * X M := by
    rintro p ⟨c, rfl⟩
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    congr 1
    rw [coeff_sum, Finset.sum_eq_single M]
    · simp
    · intro N _ hNM
      rw [coeff_C_mul, coeff_X]
      have hne : Finsupp.single N (1 : ℕ) ≠ Finsupp.single M 1 := fun he ↦ by
        have h1 := congrArg (fun f : Cube.InitialVertex 4 →₀ ℕ ↦ f M) he
        rw [Finsupp.single_eq_of_ne hNM.symm, Finsupp.single_eq_same] at h1
        exact zero_ne_one h1
      simp [hne]
    · intro hm; exact absurd (Finset.mem_univ M) hm
  apply hlin
  unfold UForm
  split_ifs with hw hv
  · refine ⟨fun M ↦ if M = ⟨Fin.insertNth i true v, hw⟩ then 1 else 0, ?_⟩
    rw [Finset.sum_eq_single ⟨Fin.insertNth i true v, hw⟩]
    · simp
    · intro M _ hM; simp [hM]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · exact ⟨0, by simp⟩
  · set j := missCoord (Fin.insertNth i true v)
    refine ⟨fun M ↦ if M.val j = false then -g (Fin.removeNth j M.val) else 0, ?_⟩
    rw [ZForm, ← Finset.sum_neg_distrib]
    have hrhs : ∑ M : Cube.InitialVertex 4,
        C (if M.val j = false then -g (Fin.removeNth j M.val) else 0) * X M =
        ∑ M ∈ Finset.univ.filter (fun M : Cube.InitialVertex 4 ↦ M.val j = false),
          -(C (g (Fin.removeNth j M.val)) * X M) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      split_ifs
      · rw [map_neg]; ring
      · simp
    rw [hrhs]
    refine Finset.sum_bij
      (fun w _ ↦ ⟨Fin.insertNth j false w.val, lower4_of_ne_top j w.property⟩)
      (fun w _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
      (fun w₁ _ w₂ _ heq ↦ Subtype.ext (by
        have h' := congrArg Subtype.val heq
        have h'' := congrArg (Fin.removeNth j) h'
        simpa using h''))
      (fun M hM ↦ by
        have hMj := (Finset.mem_filter.mp hM).2
        refine ⟨⟨Fin.removeNth j M.val, removeNth_ne_top M j hMj⟩, Finset.mem_univ _, Subtype.ext ?_⟩
        show (Fin.insertNth j false (Fin.removeNth j M.val) : Vertex 5) = M.val
        rw [← hMj, Fin.insertNth_self_removeNth])
      (fun w _ ↦ by simp)

/-- Product of two linear forms evaluated at the distinct-variable monomial `X M * X N`. -/
theorem coeff_mul_linear_distinct {σ R : Type*} [Fintype σ] [DecidableEq σ] [CommRing R]
    (a b : σ → R) {M N : σ} (hMN : M ≠ N) :
    ((∑ P : σ, C (a P) * X P) * (∑ Q : σ, C (b Q) * X Q)).coeff
        (Finsupp.single M 1 + Finsupp.single N 1) =
      a M * b N + a N * b M := by
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [coeff_sum]
  have hterm (P Q : σ) :
      ((C (a P) * X P) * (C (b Q) * X Q)).coeff (Finsupp.single M 1 + Finsupp.single N 1) =
        if (P = M ∧ Q = N) ∨ (P = N ∧ Q = M) then a P * b Q else 0 := by
    have hmon : (C (a P) * X P) * (C (b Q) * X Q) =
        monomial (Finsupp.single P 1 + Finsupp.single Q 1) (a P * b Q) := by
      rw [show (C (a P) * X P) * (C (b Q) * X Q) = C (a P * b Q) * (X P * X Q) by rw [map_mul]; ring,
        X, X, monomial_mul_monomial, mul_one, C_mul_monomial, mul_one]
    rw [hmon, coeff_monomial]
    by_cases he : Finsupp.single P (1 : ℕ) + Finsupp.single Q 1 = Finsupp.single M 1 + Finsupp.single N 1
    · have hiff : (P = M ∧ Q = N) ∨ (P = N ∧ Q = M) := by
        have hM := congrArg (fun f : σ →₀ ℕ ↦ f M) he
        have hN := congrArg (fun f : σ →₀ ℕ ↦ f N) he
        simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true, hMN, hMN.symm,
          ite_false, add_zero, zero_add] at hM hN
        by_cases hPM : P = M
        · subst hPM
          have hQN : Q = N := by by_contra hQN; simp [hMN, hQN] at hN
          left; exact ⟨rfl, hQN⟩
        · have hQM : Q = M := by by_contra hQM; simp [hPM, hQM] at hM
          subst hQM
          have hPN : P = N := by by_contra hPN; simp [hPN, hMN] at hN
          right; exact ⟨hPN, rfl⟩
      simp [he, hiff]
    · have hnot : ¬((P = M ∧ Q = N) ∨ (P = N ∧ Q = M)) := by
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact he rfl
        · exact he (add_comm _ _)
      simp [he, hnot]
  have hsum : ∑ P : σ, (∑ Q : σ, (C (a P) * X P) * (C (b Q) * X Q)).coeff
      (Finsupp.single M 1 + Finsupp.single N 1) =
      ∑ P : σ, ∑ Q : σ, if (P = M ∧ Q = N) ∨ (P = N ∧ Q = M) then a P * b Q else 0 := by
    refine Finset.sum_congr rfl fun P _ ↦ ?_
    rw [coeff_sum]
    exact Finset.sum_congr rfl fun Q _ ↦ hterm P Q
  rw [hsum]
  have hinner (P : σ) :
      ∑ Q : σ, (if (P = M ∧ Q = N) ∨ (P = N ∧ Q = M) then a P * b Q else 0) =
        (if P = M then a M * b N else 0) + (if P = N then a N * b M else 0) := by
    by_cases hPM : P = M
    · subst hPM
      rw [Finset.sum_eq_single N]
      · simp [hMN]
      · intro Q _ hQN; simp [hQN, hMN]
      · intro h; exact absurd (Finset.mem_univ N) h
    · by_cases hPN : P = N
      · subst hPN
        rw [Finset.sum_eq_single M]
        · simp [hMN.symm]
        · intro Q _ hQM; simp [hQM, hMN.symm]
        · intro h; exact absurd (Finset.mem_univ M) h
      · simp [hPM, hPN]
  simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- Master bilinear coefficient identity `E(i; M, N) = 0` for distinct initial vertices `M ≠ N`,
extracted directly from `QOneStep P a b c d i = LOneStep P a b c d i * F`. -/
theorem sparse_upper_eq {P : MvPolynomial (Vertex 4) K} {a b c d : K}
    {f : Cube.InitialVertex 4 → LayerField K}
    (hQF : ∀ i, QOneStep P a b c d i = LOneStep P a b c d i * ∑ M, C (f M) * X M)
    (i : Fin 5) {M N : Cube.InitialVertex 4} (hMN : M ≠ N) :
    ∑ u ∈ Finset.univ.filter (· ≠ top4V),
      ∑ v ∈ Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v),
        toE (quadCoeff P u v) *
          (uCoeff (gE P a b c d) i u M * uCoeff (gE P a b c d) i v N +
           uCoeff (gE P a b c d) i u N * uCoeff (gE P a b c d) i v M) =
      (LOneStep P a b c d i).coeff (Finsupp.single M 1) * f N +
      (LOneStep P a b c d i).coeff (Finsupp.single N 1) * f M := by
  have h := congrArg (fun p : DevRing K ↦ p.coeff (Finsupp.single M 1 + Finsupp.single N 1)) (hQF i)
  have hLsum : LOneStep P a b c d i =
      ∑ M' : Cube.InitialVertex 4, C ((LOneStep P a b c d i).coeff (Finsupp.single M' 1)) * X M' :=
    LForm_eq_sum_single _ _ i
  rw [hLsum, coeff_mul_linear_distinct _ _ hMN] at h
  rw [← h, QOneStep, Q_poly, eval₂_sum, coeff_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [eval₂_sum, coeff_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [eval₂_mul, eval₂_C, eval₂_X, RingHom.comp_apply, mul_assoc]
  rw [coeff_C_mul, UForm_eq_sum_single (gE P a b c d) i u, UForm_eq_sum_single (gE P a b c d) i v,
    coeff_mul_linear_distinct _ _ hMN]

/-- Symmetrized version of `sparse_upper_eq`: sums over ALL ordered pairs `(u, v)` with `u ≠ top4V, v ≠ top4V`,
avoiding `Fintype.equivFin` completely! In characteristic zero, dividing by 2 is unnecessary: we just
use `∑ u ≠ T, ∑ v ≠ T, q_{u, v} * uCoeff i u M * uCoeff i v N = [e_M]L_i * f_N + [e_N]L_i * f_M`! -/
theorem sparse_upper_eq_symm {P : MvPolynomial (Vertex 4) K} {a b c d : K}
    {f : Cube.InitialVertex 4 → LayerField K}
    (hQF : ∀ i, QOneStep P a b c d i = LOneStep P a b c d i * ∑ M, C (f M) * X M)
    (i : Fin 5) {M N : Cube.InitialVertex 4} (hMN : M ≠ N) :
    ∑ u ∈ Finset.univ.filter (· ≠ top4V),
      ∑ v ∈ Finset.univ.filter (· ≠ top4V),
        toE (quadCoeff P u v) * (uCoeff (gE P a b c d) i u M * uCoeff (gE P a b c d) i v N) =
      (LOneStep P a b c d i).coeff (Finsupp.single M 1) * f N +
      (LOneStep P a b c d i).coeff (Finsupp.single N 1) * f M := by
  rw [← sparse_upper_eq hQF i hMN]
  set S : Finset (Vertex 4) := Finset.univ.filter (· ≠ top4V)
  set α : Vertex 4 → Vertex 4 → LayerField K := fun u v ↦
    toE (quadCoeff P u v) * (uCoeff (gE P a b c d) i u M * uCoeff (gE P a b c d) i v N)
  have hsplit : ∑ u ∈ S, ∑ v ∈ S, α u v =
      (∑ u ∈ S, ∑ v ∈ S.filter (fun v ↦ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v), α u v) +
      (∑ u ∈ S, ∑ v ∈ S.filter (fun v ↦ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) u), α u v) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [← Finset.sum_union]
    · have hun : S.filter (fun v ↦ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v) ∪
          S.filter (fun v ↦ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) u) =
          S.erase u := by
        ext v
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro (⟨hv, hlt⟩ | ⟨hv, hgt⟩)
          · exact ⟨fun h ↦ lt_irrefl _ (h ▸ hlt), hv⟩
          · exact ⟨fun h ↦ lt_irrefl _ (h ▸ hgt), hv⟩
        · rintro ⟨hvu, hv⟩
          rcases lt_or_gt_of_ne (fun he ↦ hvu ((Fintype.equivFin (Vertex 4)).injective he)) with h | h
          · right; exact ⟨hv, h⟩
          · left; exact ⟨hv, h⟩
      rw [hun, ← Finset.add_sum_erase S (α u) hu]
      simp [α, quadCoeff_self]
    · rw [Finset.disjoint_filter]; intro v _ h1 h2; exact lt_asymm h1 h2
  have hswap : ∑ u ∈ S, ∑ v ∈ S.filter (fun v ↦ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) u), α u v =
      ∑ u ∈ S, ∑ v ∈ S.filter (fun v ↦ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v), α v u := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
  rw [hsplit, hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hfilt : S.filter (fun v ↦ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v) =
      Finset.univ.filter (fun v ↦ v ≠ top4V ∧ Fintype.equivFin (Vertex 4) u < Fintype.equivFin (Vertex 4) v) := by
    ext v; simp [S]
  rw [hfilt, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [α, quadCoeff_symm P v u]
  ring

/-- Helper: evaluate `sparse_upper_eq_symm` when `g` is a known function `g0 : Vertex 4 → K` and
`hK P` is a known function `h0 : Vertex 4 → K`. -/
theorem sparse_row_eval {P : MvPolynomial (Vertex 4) K} {a b c d : K}
    {g0 h0 : Vertex 4 → K}
    (hg : ∀ v, gE P a b c d v = toE (g0 v))
    (hh : ∀ v, hK P v = h0 v)
    {f : Cube.InitialVertex 4 → LayerField K}
    (hQF : ∀ i, QOneStep P a b c d i = LOneStep P a b c d i * ∑ M, C (f M) * X M)
    (i : Fin 5) {M N : Cube.InitialVertex 4} (hMN : M ≠ N) :
    ∑ u ∈ Finset.univ.filter (· ≠ top4V),
      ∑ v ∈ Finset.univ.filter (· ≠ top4V),
        toE (quadCoeff P u v) * (uCoeff (toE ∘ g0) i u M * uCoeff (toE ∘ g0) i v N) =
      (LForm (toE ∘ g0) (toE ∘ h0) i).coeff (Finsupp.single M 1) * f N +
      (LForm (toE ∘ g0) (toE ∘ h0) i).coeff (Finsupp.single N 1) * f M := by
  have h := sparse_upper_eq_symm hQF i hMN
  have hgfun : gE P a b c d = toE ∘ g0 := funext hg
  have hhfun : (fun v ↦ toE (hK P v)) = toE ∘ h0 := funext fun v ↦ by simp [hh v]
  simpa only [LOneStep, hgfun, hhfun] using h

/-- Exact `Fin 16` vertex expansion for weight-1, weight-2, and weight-3 Hessian layer sums. -/
theorem hessian_w1 {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) {a b c d : K}
    (h1 : IsOneStepLayerForm P a b c d) {g0 : Vertex 4 → K}
    (hg : ∀ v, gE P a b c d v = toE (g0 v)) (v : Vertex 4) :
    quadCoeff P v (vMask4 1) + quadCoeff P v (vMask4 2) +
      quadCoeff P v (vMask4 4) + quadCoeff P v (vMask4 8) =
      (c / a) * g0 v + a * hK P v := by
  have h := (constGrad_coeffs hQ h1 hg).2.2.1 v
  have hf : Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 1) =
      {vMask4 1, vMask4 2, vMask4 4, vMask4 8} := by decide
  rw [hf] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    show vMask4 1 ≠ vMask4 2 by decide, show vMask4 1 ≠ vMask4 4 by decide,
    show vMask4 1 ≠ vMask4 8 by decide, show vMask4 2 ≠ vMask4 4 by decide,
    show vMask4 2 ≠ vMask4 8 by decide, show vMask4 4 ≠ vMask4 8 by decide,
    or_self, not_false_eq_true] at h
  linear_combination h

theorem hessian_w2 {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) {a b c d : K}
    (h1 : IsOneStepLayerForm P a b c d) {g0 : Vertex 4 → K}
    (hg : ∀ v, gE P a b c d v = toE (g0 v)) (v : Vertex 4) :
    quadCoeff P v (vMask4 3) + quadCoeff P v (vMask4 5) + quadCoeff P v (vMask4 6) +
      quadCoeff P v (vMask4 9) + quadCoeff P v (vMask4 10) + quadCoeff P v (vMask4 12) =
      (d / a) * g0 v + c * hK P v := by
  have h := (constGrad_coeffs hQ h1 hg).2.2.2.1 v
  have hf : Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 2) =
      {vMask4 3, vMask4 5, vMask4 6, vMask4 9, vMask4 10, vMask4 12} := by decide
  rw [hf] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    show vMask4 3 ≠ vMask4 5 by decide, show vMask4 3 ≠ vMask4 6 by decide,
    show vMask4 3 ≠ vMask4 9 by decide, show vMask4 3 ≠ vMask4 10 by decide,
    show vMask4 3 ≠ vMask4 12 by decide, show vMask4 5 ≠ vMask4 6 by decide,
    show vMask4 5 ≠ vMask4 9 by decide, show vMask4 5 ≠ vMask4 10 by decide,
    show vMask4 5 ≠ vMask4 12 by decide, show vMask4 6 ≠ vMask4 9 by decide,
    show vMask4 6 ≠ vMask4 10 by decide, show vMask4 6 ≠ vMask4 12 by decide,
    show vMask4 9 ≠ vMask4 10 by decide, show vMask4 9 ≠ vMask4 12 by decide,
    show vMask4 10 ≠ vMask4 12 by decide, or_self, not_false_eq_true] at h
  linear_combination h

theorem hessian_w3 {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) {a b c d : K}
    (h1 : IsOneStepLayerForm P a b c d) {g0 : Vertex 4 → K}
    (hg : ∀ v, gE P a b c d v = toE (g0 v)) (v : Vertex 4) :
    quadCoeff P v (vMask4 7) + quadCoeff P v (vMask4 11) +
      quadCoeff P v (vMask4 13) + quadCoeff P v (vMask4 14) =
      a⁻¹ * g0 v + d * hK P v := by
  have h := (constGrad_coeffs hQ h1 hg).2.2.2.2 v
  have hf : Finset.univ.filter (fun w : Vertex 4 ↦ weightFin5 w = 3) =
      {vMask4 7, vMask4 11, vMask4 13, vMask4 14} := by decide
  rw [hf] at h
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    show vMask4 7 ≠ vMask4 11 by decide, show vMask4 7 ≠ vMask4 13 by decide,
    show vMask4 7 ≠ vMask4 14 by decide, show vMask4 11 ≠ vMask4 13 by decide,
    show vMask4 11 ≠ vMask4 14 by decide, show vMask4 13 ≠ vMask4 14 by decide,
    or_self, not_false_eq_true] at h
  linear_combination h

/-- Helper to evaluate `∑ u ≠ top4V, φ u` explicitly over masks `0..14`. -/
private theorem sum_ne_top4V_eq {R : Type*} [AddCommMonoid R] (φ : Vertex 4 → R) :
    ∑ u ∈ Finset.univ.filter (· ≠ top4V), φ u =
      φ (vMask4 0) + φ (vMask4 1) + φ (vMask4 2) + φ (vMask4 3) +
      φ (vMask4 4) + φ (vMask4 5) + φ (vMask4 6) + φ (vMask4 7) +
      φ (vMask4 8) + φ (vMask4 9) + φ (vMask4 10) + φ (vMask4 11) +
      φ (vMask4 12) + φ (vMask4 13) + φ (vMask4 14) := by
  have hf : Finset.univ.filter (· ≠ top4V) =
      {vMask4 0, vMask4 1, vMask4 2, vMask4 3, vMask4 4, vMask4 5, vMask4 6, vMask4 7,
       vMask4 8, vMask4 9, vMask4 10, vMask4 11, vMask4 12, vMask4 13, vMask4 14} := by decide
  rw [hf,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  abel

/-- Computable 4-bit mask of a `Vertex 4`. -/
private def mask4Of (v : Vertex 4) : ℕ :=
  (if v 0 then 1 else 0) + (if v 1 then 2 else 0) + (if v 2 then 4 else 0) + (if v 3 then 8 else 0)

/-- Computable mask-based template evaluators (avoiding `vMask4` unfolding in `quadCoeff`). -/
private def gTemplateNat (t : Fin 4) (a c d : K) (m : ℕ) : K :=
  if m = 15 then 1
  else match t with
    | ⟨0, _⟩ => if m = 1 then a else if m = 3 then c else if m = 13 then d else 0
    | ⟨1, _⟩ => if m = 1 then a else if m = 5 then c else if m = 13 then d else 0
    | ⟨2, _⟩ => if m = 8 then a else if m = 12 then c else if m = 11 then d else 0
    | ⟨3, _⟩ => if m = 8 then a else if m = 10 then c else if m = 11 then d else 0

private def hTemplateNat (s : Fin 2) (a c d : K) (m : ℕ) : K :=
  if m = 0 then 1
  else if m = 2 then c / a
  else if m = 14 then a⁻¹
  else match s with
    | ⟨0, _⟩ => if m = 12 then d / a else 0
    | ⟨1, _⟩ => if m = 10 then d / a else 0

private theorem gTemplate_eq_nat (t : Fin 4) (a c d : K) (v : Vertex 4) :
    gTemplate t a c d v = gTemplateNat t a c d (mask4Of v) := by
  have h : ∀ m < 16, mask4Of (vMask4 m) = m := by decide
  have hv : v = vMask4 (mask4Of v) := by revert v; decide
  have hlt : mask4Of v < 16 := by revert v; decide
  have h15 : (v = top4V) ↔ mask4Of v = 15 := by revert v; decide
  have h1 : (v = vMask4 1) ↔ mask4Of v = 1 := by revert v; decide
  have h3 : (v = vMask4 3) ↔ mask4Of v = 3 := by revert v; decide
  have h5 : (v = vMask4 5) ↔ mask4Of v = 5 := by revert v; decide
  have h8 : (v = vMask4 8) ↔ mask4Of v = 8 := by revert v; decide
  have h10 : (v = vMask4 10) ↔ mask4Of v = 10 := by revert v; decide
  have h11 : (v = vMask4 11) ↔ mask4Of v = 11 := by revert v; decide
  have h12 : (v = vMask4 12) ↔ mask4Of v = 12 := by revert v; decide
  have h13 : (v = vMask4 13) ↔ mask4Of v = 13 := by revert v; decide
  fin_cases t <;> simp only [gTemplate, gTemplateNat, h15, h1, h3, h5, h8, h10, h11, h12, h13]

private theorem hTemplate_eq_nat (s : Fin 2) (a c d : K) (v : Vertex 4) :
    hTemplate s a c d v = hTemplateNat s a c d (mask4Of v) := by
  have h0 : (v = bot4V) ↔ mask4Of v = 0 := by revert v; decide
  have h2 : (v = vMask4 2) ↔ mask4Of v = 2 := by revert v; decide
  have h10 : (v = vMask4 10) ↔ mask4Of v = 10 := by revert v; decide
  have h12 : (v = vMask4 12) ↔ mask4Of v = 12 := by revert v; decide
  have h14 : (v = vMask4 14) ↔ mask4Of v = 14 := by revert v; decide
  fin_cases s <;> simp only [hTemplate, hTemplateNat, h0, h2, h10, h12, h14]

/-- Computable `uCoeff` evaluator on integer masks `k < 15` and `m < 32`. -/
private noncomputable def uCoeffNat (t : Fin 4) (a c d : K) (i : Fin 5) (k m : ℕ) : LayerField K :=
  let v := vMask4 k
  let w : Vertex 5 := Fin.insertNth i true v
  if decide (weight w < 4) then
    if decide (w = vMask5 m) then 1 else 0
  else if decide (k = 15) then 0
  else if decide (vMask5 m (missCoord w) = false) then
    -toE (gTemplateNat t a c d (mask4Of (Fin.removeNth (missCoord w) (vMask5 m))))
  else 0

private theorem uCoeff_vMask4_eq (t : Fin 4) (a c d : K) (i : Fin 5) {k : ℕ} (hk : k < 15)
    {m : ℕ} (hm : weight (vMask5 m) < 4) :
    uCoeff (toE ∘ gTemplate t a c d) i (vMask4 k) (initMask m hm) = uCoeffNat t a c d i k m := by
  rw [uCoeff_eq]
  have htop : vMask4 k ≠ top4V := by revert k hk; decide
  have hk15 : k ≠ 15 := by omega
  simp only [uCoeffNat, initMask, Function.comp_apply, gTemplate_eq_nat, htop, hk15,
    decide_eq_true_eq, ite_false]
  rfl

/-- Computable `LForm` coefficient evaluator on integer mask `m`. -/
private noncomputable def lCoeffNat (t : Fin 4) (s : Fin 2) (a c d : K) (i : Fin 5) (m : ℕ) : LayerField K :=
  (if decide (vMask5 m i = true) then toE (hTemplateNat s a c d (mask4Of (Fin.removeNth i (vMask5 m)))) else 0) -
  ∑ j : Fin 5,
    if decide (j ≠ i ∧ vMask5 m j = false) then
      toE (hTemplateNat s a c d (mask4Of (lagW3 (ell i j)))) *
        toE (gTemplateNat t a c d (mask4Of (Fin.removeNth j (vMask5 m))))
    else 0

private theorem coeff_LForm_nat (t : Fin 4) (s : Fin 2) (a c d : K) (i : Fin 5)
    {m : ℕ} (hm : weight (vMask5 m) < 4) :
    (LForm (toE ∘ gTemplate t a c d) (toE ∘ hTemplate s a c d) i).coeff (Finsupp.single (initMask m hm) 1) =
      lCoeffNat t s a c d i m := by
  rw [coeff_LForm, Finset.sum_filter]
  simp only [lCoeffNat, initMask, Function.comp_apply, gTemplate_eq_nat, hTemplate_eq_nat,
    decide_eq_true_eq]

private theorem mask4Of_vMask4_lt {k : ℕ} (hk : k < 16) : mask4Of (vMask4 k) = k := by
  revert k hk; decide

private theorem mask4Of_vMask4 (k : ℕ) : mask4Of (vMask4 k) = k % 16 := by
  have h : vMask4 k = vMask4 (k % 16) := by
    funext i
    change k.testBit i.val = (k % 2 ^ 4).testBit i.val
    rw [Nat.testBit_mod_two_pow]
    have hi : i.val < 4 := i.isLt
    simp [hi]
  rw [h, mask4Of_vMask4_lt (Nat.mod_lt k (by decide))]

/-- Pure-`Nat` bit operations (using `/`, `%`, `<<<` so `norm_num` evaluates them directly without
unfolding `vMask4` or `initMask`). -/
private def bitN (m j : ℕ) : Bool := (m / (1 <<< j)) % 2 == 1

private def pop4N (k : ℕ) : ℕ :=
  (if bitN k 0 then 1 else 0) + (if bitN k 1 then 1 else 0) +
  (if bitN k 2 then 1 else 0) + (if bitN k 3 then 1 else 0)

private def ins5N (i : ℕ) (k : ℕ) : ℕ :=
  (k % (1 <<< i)) + (1 <<< i) + ((k / (1 <<< i)) <<< (i + 1))

private def rem5N (i m : ℕ) : ℕ :=
  (m % (1 <<< i)) + ((m / (1 <<< (i + 1))) <<< i)

private def miss5N (w : ℕ) : ℕ :=
  if !bitN w 0 then 0 else if !bitN w 1 then 1 else if !bitN w 2 then 2
  else if !bitN w 3 then 3 else 4

private def gTagN (t r : ℕ) : ℕ :=
  if r == 15 then 1
  else if t == 0 then (if r == 1 then 2 else if r == 3 then 3 else if r == 13 then 4 else 0)
  else if t == 1 then (if r == 1 then 2 else if r == 5 then 3 else if r == 13 then 4 else 0)
  else if t == 2 then (if r == 8 then 2 else if r == 12 then 3 else if r == 11 then 4 else 0)
  else (if r == 8 then 2 else if r == 10 then 3 else if r == 11 then 4 else 0)

private def hTagN (s r : ℕ) : ℕ :=
  if r == 0 then 1
  else if r == 2 then 2
  else if r == 14 then 4
  else if s == 0 then (if r == 12 then 3 else 0)
  else (if r == 10 then 3 else 0)

private def uTagN (t i k m : ℕ) : ℕ :=
  if pop4N k < 3 then
    if ins5N i k == m then 1 else 0
  else if k == 15 then 0
  else
    let j := miss5N (ins5N i k)
    if !bitN m j then gTagN t (rem5N j m) else 0

private def uSuppLoop (t i m : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | k + 1 =>
    let tag := uTagN t i k m
    if tag == 0 then uSuppLoop t i m k else (k, tag) :: uSuppLoop t i m k

private def uSuppN (t i m : ℕ) : List (ℕ × ℕ) :=
  uSuppLoop t i m 15

private def lProdsLoop (t s i m : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | j + 1 =>
    let rest := lProdsLoop t s i m j
    if j != i && !bitN m j then
      let ellij := if j < i then j else j - 1
      let ht := hTagN s (15 - (1 <<< ellij))
      let gt := gTagN t (rem5N j m)
      if ht == 0 || gt == 0 then rest else (ht, gt) :: rest
    else rest

private def lDataN (t s i m : ℕ) : ℕ × List (ℕ × ℕ) :=
  (if bitN m i then hTagN s (rem5N i m) else 0, lProdsLoop t s i m 5)

private noncomputable def evalUTag (a c d : K) : ℕ → LayerField K
  | 1 => 1
  | 2 => -toE a
  | 3 => -toE c
  | 4 => -toE d
  | _ => 0

private noncomputable def evalGTag (a c d : K) : ℕ → LayerField K
  | 1 => 1
  | 2 => toE a
  | 3 => toE c
  | 4 => toE d
  | _ => 0

private noncomputable def evalHTag (a c d : K) : ℕ → LayerField K
  | 1 => 1
  | 2 => toE (c / a)
  | 3 => toE (d / a)
  | 4 => toE a⁻¹
  | _ => 0

private noncomputable def evalLData (a c d : K) (data : ℕ × List (ℕ × ℕ)) : LayerField K :=
  evalHTag a c d data.1 - (data.2.map fun p ↦ evalHTag a c d p.1 * evalGTag a c d p.2).sum

private theorem bitN_eq (m : ℕ) (hm : m < 32) (j : Fin 5) :
    bitN m j.val = vMask5 m j := by
  revert m hm j; decide

private theorem pop4N_eq (k : Fin 16) : pop4N k.val = weight (vMask4 k.val) := by
  revert k; decide

private theorem ins5N_eq (i : Fin 5) (k : Fin 16) :
    vMask5 (ins5N i.val k.val) = Fin.insertNth i true (vMask4 k.val) := by
  revert i k; decide

private theorem ins5N_lt (i : Fin 5) (k : Fin 16) : ins5N i.val k.val < 32 := by
  revert i k; decide

private theorem rem5N_eq (i : Fin 5) (m : Fin 32) :
    vMask4 (rem5N i.val m.val) = Fin.removeNth i (vMask5 m.val) := by
  revert i m; decide

private theorem rem5N_lt (i : Fin 5) (m : Fin 32) : rem5N i.val m.val < 16 := by
  revert i m; decide

private theorem miss5N_eq (i : Fin 5) (k : Fin 15) (hw : weight (vMask4 k.val) = 3) :
    (missCoord (Fin.insertNth i true (vMask4 k.val))).val = miss5N (ins5N i.val k.val) := by
  revert i k hw; decide

private theorem vMask5_eq_iff (a b : Fin 32) : vMask5 a.val = vMask5 b.val ↔ a.val = b.val := by
  revert a b; decide

private theorem lagW3_mask_eq (i j : Fin 5) (hji : j ≠ i) :
    mask4Of (lagW3 (ell i j)) = 15 - (1 <<< (if j.val < i.val then j.val else j.val - 1)) := by
  revert i j hji; decide

private theorem evalGTag_eq (t : Fin 4) (a c d : K) (r : ℕ) :
    toE (gTemplateNat t a c d r) = evalGTag a c d (gTagN t.val r) := by
  fin_cases t
  all_goals
    simp only [gTemplateNat, gTagN]
    norm_num
    by_cases h15 : r = 15
    · subst h15; simp [evalGTag]
    · simp only [h15, ite_false]
      repeat (split_ifs <;> simp [evalGTag])

private theorem evalHTag_eq (s : Fin 2) (a c d : K) (r : ℕ) :
    toE (hTemplateNat s a c d r) = evalHTag a c d (hTagN s.val r) := by
  fin_cases s
  all_goals
    simp only [hTemplateNat, hTagN]
    norm_num
    by_cases h0 : r = 0
    · subst h0; simp [evalHTag]
    · simp only [h0, ite_false]
      repeat (split_ifs <;> simp [evalHTag])

private theorem evalUTag_of_gTagN (t : Fin 4) (a c d : K) {r : ℕ} (hr : r ≠ 15) :
    -toE (gTemplateNat t a c d r) = evalUTag a c d (gTagN t.val r) := by
  fin_cases t
  all_goals
    simp only [gTemplateNat, gTagN, hr, ite_false]
    norm_num
    repeat (split_ifs <;> simp [evalUTag])

private theorem uCoeffNat_eq_evalUTag (t : Fin 4) (a c d : K) (i : Fin 5)
    (k : Fin 15) {m : ℕ} (hm32 : m < 32) (hm : weight (vMask5 m) < 4) :
    uCoeffNat t a c d i k.val m = evalUTag a c d (uTagN t.val i.val k.val m) := by
  have hk16 : k.val < 16 := by omega
  have hk15 : k.val ≠ 15 := by omega
  have hpop : pop4N k.val = weight (vMask4 k.val) := pop4N_eq ⟨k.val, hk16⟩
  have hw_iff : weight (Fin.insertNth i true (vMask4 k.val) : Vertex 5) < 4 ↔ pop4N k.val < 3 := by
    rw [weight_insertNth_true_lt4_iff, hpop]
    omega
  simp only [uCoeffNat, uTagN, hw_iff, hk15, decide_false, Bool.false_eq_true, ite_false,
    beq_iff_eq]
  by_cases hp : pop4N k.val < 3
  · simp only [hp, decide_true, ite_true]
    have hins : (Fin.insertNth i true (vMask4 k.val) : Vertex 5) = vMask5 m ↔ ins5N i.val k.val = m := by
      rw [← ins5N_eq i ⟨k.val, hk16⟩]
      exact vMask5_eq_iff ⟨ins5N i.val k.val, ins5N_lt i ⟨k.val, hk16⟩⟩ ⟨m, hm32⟩
    simp only [hins]
    by_cases he : ins5N i.val k.val = m <;> simp [he, evalUTag]
  · simp only [hp, decide_false, Bool.false_eq_true, ite_false]
    have hw3 : weight (vMask4 k.val) = 3 := by
      have hle := Cube.CountingCompletion.weight_le (vMask4 k.val)
      have hne4 : weight (vMask4 k.val) ≠ 4 := by
        intro h4
        have : vMask4 k.val = top4V := (Cube.CountingCompletion.weight_eq_dimension _).mp h4
        have : k.val = 15 := by
          have := congrArg mask4Of this
          rw [mask4Of_vMask4_lt hk16] at this
          exact this.trans (by decide)
        omega
      omega
    set j : Fin 5 := missCoord (Fin.insertNth i true (vMask4 k.val))
    have hj : j.val = miss5N (ins5N i.val k.val) := miss5N_eq i k hw3
    rw [← hj, bitN_eq m hm32 j]
    by_cases hmj : vMask5 m j = false
    · simp only [hmj, decide_true, Bool.not_false, ite_true]
      rw [← rem5N_eq j ⟨m, hm32⟩, mask4Of_vMask4_lt (rem5N_lt j ⟨m, hm32⟩)]
      have hr15 : rem5N j.val m ≠ 15 := by
        intro h15
        have hrem_top : (Fin.removeNth j (vMask5 m) : Vertex 4) = top4V := by
          rw [← rem5N_eq j ⟨m, hm32⟩, h15]; decide
        have := removeNth_ne_top (initMask m hm) j hmj
        exact this hrem_top
      exact evalUTag_of_gTagN t a c d hr15
    · have hmj' : vMask5 m j = true := by cases h : vMask5 m j <;> simp_all
      simp [hmj', evalUTag]

private theorem lProdsLoop_sum_eq (t : Fin 4) (s : Fin 2) (a c d : K) (i : Fin 5)
    {m : ℕ} (hm32 : m < 32) (n : ℕ) (hn : n ≤ 5) :
    ((lProdsLoop t.val s.val i.val m n).map fun p ↦ evalHTag a c d p.1 * evalGTag a c d p.2).sum =
      ∑ j ∈ Finset.univ.filter (fun j : Fin 5 ↦ j.val < n),
        if decide (j ≠ i ∧ vMask5 m j = false) then
          toE (hTemplateNat s a c d (mask4Of (lagW3 (ell i j)))) *
            toE (gTemplateNat t a c d (mask4Of (Fin.removeNth j (vMask5 m))))
        else 0 := by
  induction n with
  | zero => simp [lProdsLoop]
  | succ k ih =>
    have hk5 : k < 5 := by omega
    let jf : Fin 5 := ⟨k, hk5⟩
    have hsplit : Finset.univ.filter (fun j : Fin 5 ↦ j.val < k + 1) =
        insert jf (Finset.univ.filter (fun j : Fin 5 ↦ j.val < k)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, jf]
      omega
    have hnotmem : jf ∉ Finset.univ.filter (fun j : Fin 5 ↦ j.val < k) := by
      simp [jf]
    rw [hsplit, Finset.sum_insert hnotmem, ← ih (by omega)]
    simp only [lProdsLoop]
    have hbit : bitN m k = vMask5 m jf := bitN_eq m hm32 jf
    rw [hbit]
    by_cases hcond : jf ≠ i ∧ vMask5 m jf = false
    · have hji_val : k ≠ i.val := fun he ↦ hcond.1 (Fin.ext he)
      have hb : (k != i.val && !vMask5 m jf) = true := by simp [hji_val, hcond.2]
      rw [hb]
      simp only [hcond, ite_true]
      rw [lagW3_mask_eq i jf hcond.1, ← rem5N_eq jf ⟨m, hm32⟩,
        mask4Of_vMask4_lt (rem5N_lt jf ⟨m, hm32⟩), evalHTag_eq, evalGTag_eq]
      dsimp only [jf]
      set ht := hTagN s.val (15 - 1 <<< if k < i.val then k else k - 1)
      set gt := gTagN t.val (rem5N k m)
      by_cases h0 : ht = 0 ∨ gt = 0
      · rcases h0 with h0 | h0 <;> simp [h0, evalHTag, evalGTag]
      · rcases not_or.mp h0 with ⟨h1, h2⟩
        have hne : (⟨k, hk5⟩ : Fin 5) ≠ i := hcond.1
        have hdec : decide ((⟨k, hk5⟩ : Fin 5) ≠ i ∧ True) = true := by simp [hne]
        simp only [h1, h2, hdec, beq_iff_eq, Bool.or_eq_true, or_self, ite_false,
          List.map_cons, List.sum_cons, ite_true]
    · have hb : (k != i.val && !vMask5 m jf) = false := by
        by_cases hji : jf = i
        · have : k = i.val := congrArg Fin.val hji
          simp [this]
        · have hmj : vMask5 m jf = true := by
            cases hv : vMask5 m jf
            · exact absurd ⟨hji, hv⟩ hcond
            · rfl
          simp [hmj]
      simp [hcond, hb]

private theorem lCoeffNat_eq_evalLData (t : Fin 4) (s : Fin 2) (a c d : K) (i : Fin 5)
    {m : ℕ} (hm32 : m < 32) :
    lCoeffNat t s a c d i m = evalLData a c d (lDataN t.val s.val i.val m) := by
  simp only [lCoeffNat, evalLData, lDataN]
  congr 1
  · rw [bitN_eq m hm32 i]
    by_cases hmi : vMask5 m i = true
    · simp only [hmi, decide_true, ite_true]
      rw [← rem5N_eq i ⟨m, hm32⟩, mask4Of_vMask4_lt (rem5N_lt i ⟨m, hm32⟩)]
      exact evalHTag_eq s a c d _
    · simp [hmi, evalHTag]
  · rw [lProdsLoop_sum_eq t s a c d i hm32 5 (le_refl 5)]
    exact Finset.sum_congr (by ext j; simp []) fun _ _ ↦ rfl

private theorem uSuppLoop_sum_eq (t : Fin 4) (a c d : K) (i : Fin 5)
    {m : ℕ} (hm32 : m < 32) (hm : weight (vMask5 m) < 4) (φ : ℕ → LayerField K → LayerField K)
    (hφ0 : ∀ k, φ k 0 = 0) (n : ℕ) (hn : n ≤ 15) :
    ((uSuppLoop t.val i.val m n).map fun p ↦ φ p.1 (evalUTag a c d p.2)).sum =
      ∑ k ∈ Finset.univ.filter (fun k : Fin 15 ↦ k.val < n),
        φ k.val (uCoeffNat t a c d i k.val m) := by
  induction n with
  | zero => simp [uSuppLoop]
  | succ k ih =>
    have hk15 : k < 15 := by omega
    let kf : Fin 15 := ⟨k, hk15⟩
    have hsplit : Finset.univ.filter (fun j : Fin 15 ↦ j.val < k + 1) =
        insert kf (Finset.univ.filter (fun j : Fin 15 ↦ j.val < k)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, kf]
      omega
    have hnotmem : kf ∉ Finset.univ.filter (fun j : Fin 15 ↦ j.val < k) := by
      simp [kf]
    rw [hsplit, Finset.sum_insert hnotmem, ← ih (by omega)]
    simp only [uSuppLoop]
    have hu := uCoeffNat_eq_evalUTag t a c d i kf hm32 hm
    change ((if (uTagN t.val i.val k m == 0) = true then uSuppLoop t.val i.val m k
      else (k, uTagN t.val i.val k m) :: uSuppLoop t.val i.val m k).map
        fun p ↦ φ p.1 (evalUTag a c d p.2)).sum = _
    rw [show φ kf.val (uCoeffNat t a c d i kf.val m) = φ k (evalUTag a c d (uTagN t.val i.val k m)) from hu ▸ rfl]
    by_cases h0 : uTagN t.val i.val k m = 0
    · simp [h0, evalUTag, hφ0]
    · simp [h0]

private theorem sum_fin15_eq_uSuppN (t : Fin 4) (a c d : K) (i : Fin 5)
    {m : ℕ} (hm32 : m < 32) (hm : weight (vMask5 m) < 4) (φ : ℕ → LayerField K → LayerField K)
    (hφ0 : ∀ k, φ k 0 = 0) :
    (∑ k : Fin 15, φ k.val (uCoeffNat t a c d i k.val m)) =
      ((uSuppN t.val i.val m).map fun p ↦ φ p.1 (evalUTag a c d p.2)).sum := by
  rw [uSuppN, uSuppLoop_sum_eq t a c d i hm32 hm φ hφ0 15 (le_refl 15)]
  exact Finset.sum_congr (by ext k; simp []) fun _ _ ↦ rfl

private theorem sum_fin15_eq_filter_ne_top4V {R : Type*} [AddCommMonoid R] (φ : Vertex 4 → R) :
    ∑ k : Fin 15, φ (vMask4 k.val) = ∑ u ∈ Finset.univ.filter (· ≠ top4V), φ u := by
  refine Finset.sum_bij (fun k _ ↦ vMask4 k.val)
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by revert k; decide⟩)
    (fun k₁ _ k₂ _ heq ↦ Fin.ext (by
      have h1 := congrArg mask4Of heq
      rw [mask4Of_vMask4_lt (by omega), mask4Of_vMask4_lt (by omega)] at h1
      exact h1))
    (fun u hu ↦ by
      have hu' : u ≠ top4V := (Finset.mem_filter.mp hu).2
      refine ⟨⟨mask4Of u, by revert u hu'; decide⟩, Finset.mem_univ _, ?_⟩
      revert u; decide)
    (fun _ _ ↦ rfl)

/-- Helper: concrete `K`-valued extraction from `toE x = 0`. -/
private theorem eq_zero_of_toE_eq_zero {x : K} (hx : toE x = 0) : x = 0 :=
  toE_injective (by simpa using hx)

/-- Shortcut: compute a single row equation for `(t, s)` and `(i; m, n)` using the pure-`Nat`
sparse support lists `uSuppN` and `lDataN` (at most 1–2 nonzero entries per list!), so `vMask4`
inside `quadCoeff` and `initMask` inside `f` are NEVER unfolded! -/
private theorem sparse_row_concrete {P : MvPolynomial (Vertex 4) K} {a b c d : K}
    (t : Fin 4) (s : Fin 2)
    (hg : ∀ v, gE P a b c d v = toE (gTemplate t a c d v))
    (hh : ∀ v, hK P v = hTemplate s a c d v)
    {f : Cube.InitialVertex 4 → LayerField K}
    (hQF : ∀ i, QOneStep P a b c d i = LOneStep P a b c d i * ∑ M, C (f M) * X M)
    (i : Fin 5) {m n : ℕ}
    (hm : weight (vMask5 m) < 4) (hn : weight (vMask5 n) < 4)
    (hmn : initMask m hm ≠ initMask n hn)
    (hm32 : m < 32 := by decide) (hn32 : n < 32 := by decide) :
    ((uSuppN t.val i.val m).map fun p ↦
      ((uSuppN t.val i.val n).map fun q ↦
        toE (quadCoeff P (vMask4 p.1) (vMask4 q.1)) *
          (evalUTag a c d p.2 * evalUTag a c d q.2)).sum).sum =
      evalLData a c d (lDataN t.val s.val i.val m) * f (initMask n hn) +
      evalLData a c d (lDataN t.val s.val i.val n) * f (initMask m hm) := by
  have h := sparse_row_eval hg hh hQF i hmn
  rw [coeff_LForm_nat t s a c d i hm, coeff_LForm_nat t s a c d i hn,
    lCoeffNat_eq_evalLData t s a c d i hm32, lCoeffNat_eq_evalLData t s a c d i hn32] at h
  rw [← h, ← sum_fin15_eq_filter_ne_top4V]
  have hinner (k : Fin 15) :
      (∑ v ∈ Finset.univ.filter (· ≠ top4V),
        toE (quadCoeff P (vMask4 k.val) v) *
          (uCoeff (toE ∘ gTemplate t a c d) i (vMask4 k.val) (initMask m hm) *
           uCoeff (toE ∘ gTemplate t a c d) i v (initMask n hn))) =
      ((uSuppN t.val i.val n).map fun q ↦
        toE (quadCoeff P (vMask4 k.val) (vMask4 q.1)) *
          (uCoeffNat t a c d i k.val m * evalUTag a c d q.2)).sum := by
    rw [← sum_fin15_eq_filter_ne_top4V]
    have heq : ∀ l : Fin 15,
        toE (quadCoeff P (vMask4 k.val) (vMask4 l.val)) *
          (uCoeff (toE ∘ gTemplate t a c d) i (vMask4 k.val) (initMask m hm) *
           uCoeff (toE ∘ gTemplate t a c d) i (vMask4 l.val) (initMask n hn)) =
        toE (quadCoeff P (vMask4 k.val) (vMask4 l.val)) *
          (uCoeffNat t a c d i k.val m * uCoeffNat t a c d i l.val n) := fun l ↦ by
      rw [uCoeff_vMask4_eq t a c d i k.isLt hm, uCoeff_vMask4_eq t a c d i l.isLt hn]
    simp_rw [heq]
    exact sum_fin15_eq_uSuppN t a c d i hn32 hn
      (fun l val ↦ toE (quadCoeff P (vMask4 k.val) (vMask4 l)) * (uCoeffNat t a c d i k.val m * val))
      (fun _ ↦ by simp)
  simp_rw [hinner]
  rw [sum_fin15_eq_uSuppN t a c d i hm32 hm
    (fun k val ↦ ((uSuppN t.val i.val n).map fun q ↦
      toE (quadCoeff P (vMask4 k) (vMask4 q.1)) * (val * evalUTag a c d q.2)).sum)
    (fun _ ↦ by simp)]

/-- Local macro to evaluate a concrete sparse template row using pure-`Nat` arithmetic. -/
local macro "norm_sparse_row" h:ident : tactic =>
  `(tactic| norm_num [uSuppN, uSuppLoop, lDataN, lProdsLoop, uTagN, gTagN, hTagN, pop4N, ins5N,
    rem5N, miss5N, bitN, evalUTag, evalLData, evalGTag, evalHTag] at $h:ident)

private theorem not_sparse_case_0_0 [CharZero K] {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d) (hc : c ≠ 0) (hd : d ≠ 0)
    (hg : ∀ v, gE P a b c d v = toE (gTemplate 0 a c d v))
    (hh : ∀ v, hK P v = hTemplate 0 a c d v)
    {f : Cube.InitialVertex 4 → LayerField K}
    (hQF : ∀ i, QOneStep P a b c d i = LOneStep P a b c d i * ∑ M, C (f M) * X M) : False := by
  have ha : a ≠ 0 := h1.1
  have h2ne : (2 : K) ≠ 0 := two_ne_zero
  have k5_9 : quadCoeff P (vMask4 5) (vMask4 9) = 0 := by
    have h := sparse_row_concrete 0 0 hg hh hQF 0 (m := 11) (n := 19) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have k9_10 : quadCoeff P (vMask4 9) (vMask4 10) = 0 := by
    have h := sparse_row_concrete 0 0 hg hh hQF 1 (m := 19) (n := 22) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have k6_10 : quadCoeff P (vMask4 6) (vMask4 10) = 0 := by
    have h := sparse_row_concrete 0 0 hg hh hQF 1 (m := 14) (n := 22) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have k6_9 : quadCoeff P (vMask4 6) (vMask4 9) = 0 := by
    have h := sparse_row_concrete 0 0 hg hh hQF 1 (m := 14) (n := 19) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have k5_10 : quadCoeff P (vMask4 5) (vMask4 10) = 0 := by
    have h := sparse_row_concrete 0 0 hg hh hQF 1 (m := 11) (n := 22) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have k5_6 : quadCoeff P (vMask4 5) (vMask4 6) = 0 := by
    have h := sparse_row_concrete 0 0 hg hh hQF 1 (m := 11) (n := 14) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have hf7 : f (initMask 7 (by decide)) = 0 := by
    have h := sparse_row_concrete 0 0 hg hh hQF 3 (m := 7) (n := 28) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have k3_12 : quadCoeff P (vMask4 3) (vMask4 12) = 0 := by
    have h := sparse_row_concrete 0 0 hg hh hQF 2 (m := 7) (n := 28) (by decide) (by decide) (by decide)
    norm_sparse_row h; rw [hf7] at h; norm_num at h; simpa [ha, hc, hd] using h
  have h5 := hessian_w2 hQ h1 hg (vMask4 5)
  have h6 := hessian_w2 hQ h1 hg (vMask4 6)
  have h9 := hessian_w2 hQ h1 hg (vMask4 9)
  have h10 := hessian_w2 hQ h1 hg (vMask4 10)
  have h3 := hessian_w2 hQ h1 hg (vMask4 3)
  have h12 := hessian_w2 hQ h1 hg (vMask4 12)
  simp only [hh, gTemplate_eq_nat, hTemplate_eq_nat, mask4Of_vMask4, gTemplateNat, hTemplateNat,
    quadCoeff_self] at h5 h6 h9 h10 h3 h12
  norm_num at h5 h6 h9 h10 h3 h12
  have hsym : ∀ u v : Vertex 4, quadCoeff P u v = quadCoeff P v u := quadCoeff_symm P
  simp only [hsym (vMask4 5) (vMask4 3), hsym (vMask4 6) (vMask4 3), hsym (vMask4 6) (vMask4 5),
    hsym (vMask4 9) (vMask4 3), hsym (vMask4 9) (vMask4 5), hsym (vMask4 9) (vMask4 6),
    hsym (vMask4 10) (vMask4 3), hsym (vMask4 10) (vMask4 5), hsym (vMask4 10) (vMask4 6),
    hsym (vMask4 10) (vMask4 9), hsym (vMask4 12) (vMask4 3), hsym (vMask4 12) (vMask4 5),
    hsym (vMask4 12) (vMask4 6), hsym (vMask4 12) (vMask4 9), hsym (vMask4 12) (vMask4 10)]
    at h5 h6 h9 h10 h3 h12
  have hcomb : 2 * (c * d / a) = 0 := by
    linear_combination -(h3 + h12 - h5 - h6 - h9 - h10 +
      2 * (k5_6 + k5_9 + k5_10 + k6_9 + k6_10 + k9_10 - k3_12))
  exact mul_ne_zero h2ne (div_ne_zero (mul_ne_zero hc hd) ha) hcomb

private theorem not_sparse_case_0_1 [CharZero K] {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d) (hc : c ≠ 0) (hd : d ≠ 0)
    (hg : ∀ v, gE P a b c d v = toE (gTemplate 0 a c d v))
    (hh : ∀ v, hK P v = hTemplate 1 a c d v)
    {f : Cube.InitialVertex 4 → LayerField K}
    (hQF : ∀ i, QOneStep P a b c d i = LOneStep P a b c d i * ∑ M, C (f M) * X M) : False := by
  have ha : a ≠ 0 := h1.1
  have k3_9 : quadCoeff P (vMask4 3) (vMask4 9) = 0 := by
    have h := sparse_row_concrete 0 1 hg hh hQF 0 (m := 7) (n := 19) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have k3_5 : quadCoeff P (vMask4 3) (vMask4 5) = 0 := by
    have h := sparse_row_concrete 0 1 hg hh hQF 0 (m := 7) (n := 11) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have k3_6 : quadCoeff P (vMask4 3) (vMask4 6) = 0 := by
    have h := sparse_row_concrete 0 1 hg hh hQF 1 (m := 7) (n := 14) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have k3_12 : quadCoeff P (vMask4 3) (vMask4 12) = 0 := by
    have h := sparse_row_concrete 0 1 hg hh hQF 2 (m := 7) (n := 28) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have hf7 : f (initMask 7 (by decide)) = 0 := by
    have h := sparse_row_concrete 0 1 hg hh hQF 3 (m := 7) (n := 10) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have k3_10 : quadCoeff P (vMask4 3) (vMask4 10) = 0 := by
    have h := sparse_row_concrete 0 1 hg hh hQF 1 (m := 7) (n := 22) (by decide) (by decide) (by decide)
    norm_sparse_row h; rw [hf7] at h; norm_num at h; simpa [ha, hc, hd] using h
  have h3 := hessian_w2 hQ h1 hg (vMask4 3)
  simp only [hh, gTemplate_eq_nat, hTemplate_eq_nat, mask4Of_vMask4, gTemplateNat, hTemplateNat,
    quadCoeff_self, k3_9, k3_5, k3_6, k3_12, k3_10] at h3
  norm_num at h3
  simp [ha, hc, hd] at h3

private theorem not_sparse_case_1_0 [CharZero K] {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d) (hc : c ≠ 0) (hd : d ≠ 0)
    (hg : ∀ v, gE P a b c d v = toE (gTemplate 1 a c d v))
    (hh : ∀ v, hK P v = hTemplate 0 a c d v)
    {f : Cube.InitialVertex 4 → LayerField K}
    (hQF : ∀ i, QOneStep P a b c d i = LOneStep P a b c d i * ∑ M, C (f M) * X M) : False := by
  have ha : a ≠ 0 := h1.1
  have h2ne : (2 : K) ≠ 0 := two_ne_zero
  have k4_8 : quadCoeff P (vMask4 4) (vMask4 8) = 0 := by
    have h := sparse_row_concrete 1 0 hg hh hQF 2 (m := 12) (n := 20) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have hf3 : f (initMask 3 (by decide)) = 0 := by
    have h := sparse_row_concrete 1 0 hg hh hQF 2 (m := 3) (n := 28) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have k1_2 : quadCoeff P (vMask4 1) (vMask4 2) = 0 := by
    have h := sparse_row_concrete 1 0 hg hh hQF 1 (m := 3) (n := 6) (by decide) (by decide) (by decide)
    norm_sparse_row h; rw [hf3] at h; norm_num at h; simpa [ha, hc, hd] using h
  have h4 := hessian_w1 hQ h1 hg (vMask4 4)
  have h8 := hessian_w1 hQ h1 hg (vMask4 8)
  have h1' := hessian_w1 hQ h1 hg (vMask4 1)
  have h2' := hessian_w1 hQ h1 hg (vMask4 2)
  simp only [hh, gTemplate_eq_nat, hTemplate_eq_nat, mask4Of_vMask4, gTemplateNat, hTemplateNat,
    quadCoeff_self] at h4 h8 h1' h2'
  norm_num at h4 h8 h1' h2'
  have hsym : ∀ u v : Vertex 4, quadCoeff P u v = quadCoeff P v u := quadCoeff_symm P
  simp only [hsym (vMask4 2) (vMask4 1), hsym (vMask4 4) (vMask4 1), hsym (vMask4 4) (vMask4 2),
    hsym (vMask4 8) (vMask4 1), hsym (vMask4 8) (vMask4 2), hsym (vMask4 8) (vMask4 4)]
    at h4 h8 h1' h2'
  have hcomb : 2 * c = 0 := by
    have h1a : c / a * a = c := div_mul_cancel₀ c ha
    have h2a : a * (c / a) = c := mul_div_cancel₀ c ha
    rw [h1a] at h1'
    rw [h2a] at h2'
    linear_combination -(h1' + h2' - h4 - h8 + 2 * k4_8 - 2 * k1_2)
  exact mul_ne_zero h2ne hc hcomb

private theorem not_sparse_case_1_1 [CharZero K] {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d) (hc : c ≠ 0) (hd : d ≠ 0)
    (hg : ∀ v, gE P a b c d v = toE (gTemplate 1 a c d v))
    (hh : ∀ v, hK P v = hTemplate 1 a c d v)
    {f : Cube.InitialVertex 4 → LayerField K}
    (hQF : ∀ i, QOneStep P a b c d i = LOneStep P a b c d i * ∑ M, C (f M) * X M) : False := by
  have ha : a ≠ 0 := h1.1
  have h2ne : (2 : K) ≠ 0 := two_ne_zero
  have k5_9 : quadCoeff P (vMask4 5) (vMask4 9) = 0 := by
    have h := sparse_row_concrete 1 1 hg hh hQF 0 (m := 11) (n := 19) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have k3_6 : quadCoeff P (vMask4 3) (vMask4 6) = 0 := by
    have h := sparse_row_concrete 1 1 hg hh hQF 1 (m := 7) (n := 14) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have hf19 : f (initMask 19 (by decide)) = 0 := by
    have h := sparse_row_concrete 1 1 hg hh hQF 2 (m := 19) (n := 26) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have k6_12 : quadCoeff P (vMask4 6) (vMask4 12) = 0 := by
    have h := sparse_row_concrete 1 1 hg hh hQF 2 (m := 14) (n := 28) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have hf11 : f (initMask 11 (by decide)) = 0 := by
    have h := sparse_row_concrete 1 1 hg hh hQF 2 (m := 11) (n := 26) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have k3_12 : quadCoeff P (vMask4 3) (vMask4 12) = 0 := by
    have h := sparse_row_concrete 1 1 hg hh hQF 2 (m := 7) (n := 28) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have k9_10 : quadCoeff P (vMask4 9) (vMask4 10) = 0 := by
    have h := sparse_row_concrete 1 1 hg hh hQF 1 (m := 19) (n := 22) (by decide) (by decide) (by decide)
    norm_sparse_row h; rw [hf19] at h; norm_num at h; simpa [ha, hc, hd] using h
  have k5_10 : quadCoeff P (vMask4 5) (vMask4 10) = 0 := by
    have h := sparse_row_concrete 1 1 hg hh hQF 1 (m := 11) (n := 22) (by decide) (by decide) (by decide)
    norm_sparse_row h; rw [hf11] at h; norm_num at h; simpa [ha, hc, hd] using h
  have h3 := hessian_w2 hQ h1 hg (vMask4 3)
  have h6 := hessian_w2 hQ h1 hg (vMask4 6)
  have h12 := hessian_w2 hQ h1 hg (vMask4 12)
  have h5 := hessian_w2 hQ h1 hg (vMask4 5)
  have h9 := hessian_w2 hQ h1 hg (vMask4 9)
  have h10 := hessian_w2 hQ h1 hg (vMask4 10)
  simp only [hh, gTemplate_eq_nat, hTemplate_eq_nat, mask4Of_vMask4, gTemplateNat, hTemplateNat,
    quadCoeff_self] at h3 h6 h12 h5 h9 h10
  norm_num at h3 h6 h12 h5 h9 h10
  have hsym : ∀ u v : Vertex 4, quadCoeff P u v = quadCoeff P v u := quadCoeff_symm P
  simp only [hsym (vMask4 5) (vMask4 3), hsym (vMask4 6) (vMask4 3), hsym (vMask4 6) (vMask4 5),
    hsym (vMask4 9) (vMask4 3), hsym (vMask4 9) (vMask4 5), hsym (vMask4 9) (vMask4 6),
    hsym (vMask4 10) (vMask4 3), hsym (vMask4 10) (vMask4 5), hsym (vMask4 10) (vMask4 6),
    hsym (vMask4 10) (vMask4 9), hsym (vMask4 12) (vMask4 3), hsym (vMask4 12) (vMask4 5),
    hsym (vMask4 12) (vMask4 6), hsym (vMask4 12) (vMask4 9), hsym (vMask4 12) (vMask4 10)]
    at h3 h6 h12 h5 h9 h10
  have hcomb : 2 * (c * d / a) = 0 := by
    linear_combination -(h5 + h9 + h10 - h3 - h6 - h12 +
      2 * (k3_6 + k3_12 + k6_12 - k5_9 - k5_10 - k9_10))
  exact mul_ne_zero h2ne (div_ne_zero (mul_ne_zero hc hd) ha) hcomb

private theorem not_sparse_case_2_0 [CharZero K] {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d) (hc : c ≠ 0) (hd : d ≠ 0)
    (hg : ∀ v, gE P a b c d v = toE (gTemplate 2 a c d v))
    (hh : ∀ v, hK P v = hTemplate 0 a c d v)
    {f : Cube.InitialVertex 4 → LayerField K}
    (hQF : ∀ i, QOneStep P a b c d i = LOneStep P a b c d i * ∑ M, C (f M) * X M) : False := by
  have ha : a ≠ 0 := h1.1
  have k6_11 : quadCoeff P (vMask4 6) (vMask4 11) = 0 := by
    have h := sparse_row_concrete 2 0 hg hh hQF 0 (m := 13) (n := 20) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have k3_11 : quadCoeff P (vMask4 3) (vMask4 11) = 0 := by
    have h := sparse_row_concrete 2 0 hg hh hQF 0 (m := 7) (n := 20) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have k5_11 : quadCoeff P (vMask4 5) (vMask4 11) = 0 := by
    have h := sparse_row_concrete 2 0 hg hh hQF 2 (m := 13) (n := 19) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have hf20 : f (initMask 20 (by decide)) = 0 := by
    have h := sparse_row_concrete 2 0 hg hh hQF 3 (m := 20) (n := 28) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have k10_11 : quadCoeff P (vMask4 10) (vMask4 11) = 0 := by
    have h := sparse_row_concrete 2 0 hg hh hQF 3 (m := 19) (n := 26) (by decide) (by decide) (by decide)
    norm_sparse_row h; rw [quadCoeff_symm P (vMask4 11) (vMask4 10)] at h; simpa [ha, hc, hd] using h
  have k9_11 : quadCoeff P (vMask4 9) (vMask4 11) = 0 := by
    have h := sparse_row_concrete 2 0 hg hh hQF 3 (m := 19) (n := 25) (by decide) (by decide) (by decide)
    norm_sparse_row h; rw [quadCoeff_symm P (vMask4 11) (vMask4 9)] at h; simpa [ha, hc, hd] using h
  have k11_12 : quadCoeff P (vMask4 11) (vMask4 12) = 0 := by
    have h := sparse_row_concrete 2 0 hg hh hQF 0 (m := 20) (n := 25) (by decide) (by decide) (by decide)
    norm_sparse_row h; rw [hf20] at h; norm_num at h; simpa [ha, hc, hd] using h
  have h11 := hessian_w2 hQ h1 hg (vMask4 11)
  simp only [quadCoeff_symm P (vMask4 11) (vMask4 3), quadCoeff_symm P (vMask4 11) (vMask4 5),
    quadCoeff_symm P (vMask4 11) (vMask4 6), quadCoeff_symm P (vMask4 11) (vMask4 9),
    quadCoeff_symm P (vMask4 11) (vMask4 10)] at h11
  simp only [hh, gTemplate_eq_nat, hTemplate_eq_nat, mask4Of_vMask4, gTemplateNat, hTemplateNat,
    k6_11, k3_11, k5_11, k10_11, k9_11, k11_12] at h11
  norm_num at h11
  simp [ha, hd] at h11

private theorem not_sparse_case_2_1 [CharZero K] {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d) (hc : c ≠ 0) (hd : d ≠ 0)
    (hg : ∀ v, gE P a b c d v = toE (gTemplate 2 a c d v))
    (hh : ∀ v, hK P v = hTemplate 1 a c d v)
    {f : Cube.InitialVertex 4 → LayerField K}
    (hQF : ∀ i, QOneStep P a b c d i = LOneStep P a b c d i * ∑ M, C (f M) * X M) : False := by
  have _ := hd
  have ha : a ≠ 0 := h1.1
  have k8_12 : quadCoeff P (vMask4 8) (vMask4 12) = 0 := by
    have h := sparse_row_concrete 2 1 hg hh hQF 0 (m := 17) (n := 25) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have k4_12 : quadCoeff P (vMask4 4) (vMask4 12) = 0 := by
    have h := sparse_row_concrete 2 1 hg hh hQF 0 (m := 9) (n := 25) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have k1_12 : quadCoeff P (vMask4 1) (vMask4 12) = 0 := by
    have h := sparse_row_concrete 2 1 hg hh hQF 0 (m := 3) (n := 25) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have hf25 : f (initMask 25 (by decide)) = 0 := by
    have h := sparse_row_concrete 2 1 hg hh hQF 1 (m := 24) (n := 25) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have k2_12 : quadCoeff P (vMask4 2) (vMask4 12) = 0 := by
    have h := sparse_row_concrete 2 1 hg hh hQF 0 (m := 5) (n := 25) (by decide) (by decide) (by decide)
    norm_sparse_row h; rw [hf25] at h; norm_num at h; simpa [ha, hc, hd] using h
  have h12 := hessian_w1 hQ h1 hg (vMask4 12)
  simp only [quadCoeff_symm P (vMask4 12) (vMask4 1), quadCoeff_symm P (vMask4 12) (vMask4 2),
    quadCoeff_symm P (vMask4 12) (vMask4 4), quadCoeff_symm P (vMask4 12) (vMask4 8)] at h12
  simp only [hh, gTemplate_eq_nat, hTemplate_eq_nat, mask4Of_vMask4, gTemplateNat, hTemplateNat,
    k8_12, k4_12, k1_12, k2_12] at h12
  norm_num at h12
  simp [ha, hc] at h12

private theorem not_sparse_case_3_0 [CharZero K] {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d) (hc : c ≠ 0) (hd : d ≠ 0)
    (hg : ∀ v, gE P a b c d v = toE (gTemplate 3 a c d v))
    (hh : ∀ v, hK P v = hTemplate 0 a c d v)
    {f : Cube.InitialVertex 4 → LayerField K}
    (hQF : ∀ i, QOneStep P a b c d i = LOneStep P a b c d i * ∑ M, C (f M) * X M) : False := by
  have _ := hc
  have ha : a ≠ 0 := h1.1
  have k6_8 : quadCoeff P (vMask4 6) (vMask4 8) = 0 := by
    have h := sparse_row_concrete 3 0 hg hh hQF 0 (m := 13) (n := 17) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have k3_8 : quadCoeff P (vMask4 3) (vMask4 8) = 0 := by
    have h := sparse_row_concrete 3 0 hg hh hQF 0 (m := 7) (n := 17) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have hf17 : f (initMask 17 (by decide)) = 0 := by
    have h := sparse_row_concrete 3 0 hg hh hQF 1 (m := 17) (n := 26) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have k8_10 : quadCoeff P (vMask4 8) (vMask4 10) = 0 := by
    have h := sparse_row_concrete 3 0 hg hh hQF 3 (m := 24) (n := 26) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have k8_9 : quadCoeff P (vMask4 8) (vMask4 9) = 0 := by
    have h := sparse_row_concrete 3 0 hg hh hQF 3 (m := 24) (n := 25) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have k5_8 : quadCoeff P (vMask4 5) (vMask4 8) = 0 := by
    have h := sparse_row_concrete 3 0 hg hh hQF 3 (m := 13) (n := 24) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have k8_12 : quadCoeff P (vMask4 8) (vMask4 12) = 0 := by
    have h := sparse_row_concrete 3 0 hg hh hQF 0 (m := 17) (n := 25) (by decide) (by decide) (by decide)
    norm_sparse_row h; rw [hf17] at h; norm_num at h; simpa [ha, hc, hd] using h
  have h3 := hessian_w1 hQ h1 hg (vMask4 3)
  have h5 := hessian_w1 hQ h1 hg (vMask4 5)
  have h6 := hessian_w1 hQ h1 hg (vMask4 6)
  have h9 := hessian_w1 hQ h1 hg (vMask4 9)
  have h10 := hessian_w1 hQ h1 hg (vMask4 10)
  have h12 := hessian_w1 hQ h1 hg (vMask4 12)
  have hw1 := hessian_w2 hQ h1 hg (vMask4 1)
  have hw2 := hessian_w2 hQ h1 hg (vMask4 2)
  have hw4 := hessian_w2 hQ h1 hg (vMask4 4)
  simp only [hh, gTemplate_eq_nat, hTemplate_eq_nat, mask4Of_vMask4, gTemplateNat, hTemplateNat]
    at h3 h5 h6 h9 h10 h12 hw1 hw2 hw4
  norm_num at h3 h5 h6 h9 h10 h12 hw1 hw2 hw4
  have hsym : ∀ u v : Vertex 4, quadCoeff P u v = quadCoeff P v u := quadCoeff_symm P
  simp only [hsym (vMask4 3) (vMask4 1), hsym (vMask4 3) (vMask4 2), hsym (vMask4 3) (vMask4 4),
    hsym (vMask4 5) (vMask4 1), hsym (vMask4 5) (vMask4 2), hsym (vMask4 5) (vMask4 4),
    hsym (vMask4 6) (vMask4 1), hsym (vMask4 6) (vMask4 2), hsym (vMask4 6) (vMask4 4),
    hsym (vMask4 9) (vMask4 1), hsym (vMask4 9) (vMask4 2), hsym (vMask4 9) (vMask4 4),
    hsym (vMask4 10) (vMask4 1), hsym (vMask4 10) (vMask4 2), hsym (vMask4 10) (vMask4 4),
    hsym (vMask4 12) (vMask4 1), hsym (vMask4 12) (vMask4 2), hsym (vMask4 12) (vMask4 4),
    hsym (vMask4 9) (vMask4 8), hsym (vMask4 10) (vMask4 8), hsym (vMask4 12) (vMask4 8)]
    at h3 h5 h6 h9 h10 h12
  have hda : a * (d / a) = d := mul_div_cancel₀ d ha
  rw [hda] at h12
  have hd0 : d = 0 := by
    linear_combination -(h3 + h5 + h6 + h9 + h10 + h12 - hw1 - hw2 - hw4 -
      (k3_8 + k5_8 + k6_8 + k8_9 + k8_10 + k8_12))
  exact hd hd0

private theorem not_sparse_case_3_1 [CharZero K] {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d) (hc : c ≠ 0) (hd : d ≠ 0)
    (hg : ∀ v, gE P a b c d v = toE (gTemplate 3 a c d v))
    (hh : ∀ v, hK P v = hTemplate 1 a c d v)
    {f : Cube.InitialVertex 4 → LayerField K}
    (hQF : ∀ i, QOneStep P a b c d i = LOneStep P a b c d i * ∑ M, C (f M) * X M) : False := by
  have ha : a ≠ 0 := h1.1
  have k7_8 : quadCoeff P (vMask4 7) (vMask4 8) = 0 := by
    have h := sparse_row_concrete 3 1 hg hh hQF 0 (m := 10) (n := 17) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have hf17 : f (initMask 17 (by decide)) = 0 := by
    have h := sparse_row_concrete 3 1 hg hh hQF 1 (m := 17) (n := 20) (by decide) (by decide) (by decide)
    norm_sparse_row h; simpa [ha, hc, hd] using h
  have k8_13 : quadCoeff P (vMask4 8) (vMask4 13) = 0 := by
    have h := sparse_row_concrete 3 1 hg hh hQF 3 (m := 21) (n := 24) (by decide) (by decide) (by decide)
    norm_sparse_row h; rw [quadCoeff_symm P (vMask4 13) (vMask4 8)] at h; simpa [ha, hc, hd] using h
  have k8_11 : quadCoeff P (vMask4 8) (vMask4 11) = 0 := by
    have h := sparse_row_concrete 3 1 hg hh hQF 3 (m := 19) (n := 24) (by decide) (by decide) (by decide)
    norm_sparse_row h; rw [quadCoeff_symm P (vMask4 11) (vMask4 8)] at h; simpa [ha, hc, hd] using h
  have k8_14 : quadCoeff P (vMask4 8) (vMask4 14) = 0 := by
    have h := sparse_row_concrete 3 1 hg hh hQF 0 (m := 17) (n := 20) (by decide) (by decide) (by decide)
    norm_sparse_row h; rw [hf17] at h; norm_num at h; simpa [ha, hc, hd] using h
  have h8 := hessian_w3 hQ h1 hg (vMask4 8)
  rw [quadCoeff_symm P (vMask4 8) (vMask4 7)] at h8
  simp only [hh, gTemplate_eq_nat, hTemplate_eq_nat, mask4Of_vMask4, gTemplateNat, hTemplateNat,
    k7_8, k8_13, k8_11, k8_14] at h8
  norm_num at h8
  exact ha h8

/-- **Main theorem of `OneStepSparse`**: none of the eight sparse gradient-pair templates
`(G0A | G0B | G3A | G3B) × (HA | HB)` with `a * c * d ≠ 0` can satisfy the second-order
factorization `Q_i = L_i * F` over a characteristic-zero field `K`. -/
theorem not_sparse_template [CharZero K] {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    {a b c d : K} (h1 : IsOneStepLayerForm P a b c d)
    (hc : c ≠ 0) (hd : d ≠ 0)
    (t : Fin 4) (s : Fin 2)
    (hg : ∀ v, gE P a b c d v = toE (gTemplate t a c d v))
    (hh : ∀ v, hK P v = hTemplate s a c d v)
    {f : Cube.InitialVertex 4 → LayerField K}
    (hQF : ∀ i, QOneStep P a b c d i = LOneStep P a b c d i * ∑ M, C (f M) * X M) :
    False := by
  fin_cases t <;> fin_cases s
  · exact not_sparse_case_0_0 hQ h1 hc hd hg hh hQF
  · exact not_sparse_case_0_1 hQ h1 hc hd hg hh hQF
  · exact not_sparse_case_1_0 hQ h1 hc hd hg hh hQF
  · exact not_sparse_case_1_1 hQ h1 hc hd hg hh hQF
  · exact not_sparse_case_2_0 hQ h1 hc hd hg hh hQF
  · exact not_sparse_case_2_1 hQ h1 hc hd hg hh hQF
  · exact not_sparse_case_3_0 hQ h1 hc hd hg hh hQF
  · exact not_sparse_case_3_1 hQ h1 hc hd hg hh hQF

end SparseTemplates

end IntegrableSystems.BHCC.Quadric.OneStep
