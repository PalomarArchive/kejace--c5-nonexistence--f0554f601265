module

public import IntegrableSystems.BHCC.GlobalO1Branch2.OneStepAllOrderDivAllDeg
public import IntegrableSystems.BHCC.Quadric.OneStepDeficient

/-!
# Pure Linear-Algebra Classification of `HasLeftKernelK` (`d ≤ 16`)

This module lifts the pure linear-algebra `Fin 5` kernel classification from
`Quadric/OneStepDeficient.lean` directly to arbitrary `K`-valued gradients `g : Vertex 4 → K`
satisfying `∀ i : Fin 5, HasLeftKernelK g i` (with ZERO `IsQuadric` hypothesis!):

1. **`hasLeftKernelK_classification`:**
   For ANY `g : Vertex 4 → K` over a field `K` with `∑_{k : Fin 4} g (singV k) = a ≠ 0`,
   `∑_{wt=2} g = c`, `∑_{wt=3} g = d`, and `∀ i : Fin 5, HasLeftKernelK g i`,
   EITHER:
   - `g` is the 4-nonzero-singleton cube-root-of-unity class `p = a * (1, ζ, ζ², 1)` with
     `ζ² + ζ + 1 = 0` and all weight-2 and weight-3 entries zero; OR
   - `IsTwoSingletonGrad a c d g`; OR
   - `IsEndpointSingletonGrad a c d g`; OR
   - `IsInteriorSingletonGrad a c d g`.
2. **`facet0_or_rev_of_lagW3_ne_zero`:**
   Whenever `∃ q : Fin 4, g (lagW3 q) ≠ 0`, either `g` or `g ∘ revVertex` satisfies
   `(∀ v : Vertex 4, v 0 = false → g v = 0) ∧ g (pairV 0 3) = 0`!
3. **`sing_only_and_class_of_c_d_zero`:**
   Whenever `c = 0` and `∀ q, g (lagW3 q) = 0`, EVERY weight-2 entry vanishes
   (`∀ v : Vertex 4, weight v = 2 → g v = 0`) and `g` is either `g_zeta` or has at most two
   nonzero singletons!
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2

open Cube MvPolynomial Function Matrix
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
  (singV pairV ell zeroDiagMat singletonBlock singletonBlock_row_sub
   zeroDiagMat_row_sub revVertex revInitVertex singInit
   revVertex_singV revVertex_lagW3 revVertex_involutive weight_revVertex
   castSucc_ne_succ succAbove_ell
   IsTwoSingletonGrad IsEndpointSingletonGrad IsInteriorSingletonGrad)

section KernelClassHelpers

variable {K : Type*} [Field K]

private def pairInitK (a b : Fin 5) : Cube.InitialVertex 4 :=
  ⟨update (update (fun _ ↦ false) a true) b true, by revert a b; decide⟩

private def tripleInitK (a b c : Fin 5) : Cube.InitialVertex 4 :=
  ⟨update (update (update (fun _ ↦ false) a true) b true) c true, by revert a b c; decide⟩

private theorem weight_two_cases_kc (v : Vertex 4) (hv : weight v = 2) :
    v = pairV 0 1 ∨ v = pairV 0 2 ∨ v = pairV 0 3 ∨
    v = pairV 1 2 ∨ v = pairV 1 3 ∨ v = pairV 2 3 := by
  revert v; decide

private theorem revVertex_pairV_kc (a b : Fin 4) :
    revVertex (pairV a b) = pairV b.rev a.rev := by
  revert a b; decide

private theorem pairV_comm_kc (a b : Fin 4) : pairV a b = pairV b a := by
  revert a b; decide

private theorem removeNth_revInitVertex_kc (j : Fin 5) (M : Cube.InitialVertex 4) :
    (Fin.removeNth j.rev (revInitVertex M).val : Vertex 4) =
      revVertex (Fin.removeNth j M.val) := by
  rcases M with ⟨M, hM⟩
  revert j M; decide

private theorem revInitVertex_apply_kc (M : Cube.InitialVertex 4) (j : Fin 5) :
    (revInitVertex M).val j.rev = M.val j := by
  simp [revInitVertex, revVertex]

private theorem isTwoSingletonGrad_of_rev_kc {a c d : K}
    {g : Vertex 4 → K} (h : IsTwoSingletonGrad a c d (g ∘ revVertex)) :
    IsTwoSingletonGrad a c d g := by
  obtain ⟨r, s, hrs, hr, hs, hsum, hother, hpair, htri, hd⟩ := h
  refine ⟨s.rev, r.rev, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hd⟩
  · exact (by decide : ∀ r s : Fin 4, r < s → s.rev < r.rev) r s hrs
  · simpa [Function.comp_def, revVertex_singV] using hs
  · simpa [Function.comp_def, revVertex_singV] using hr
  · simpa [Function.comp_def, revVertex_singV, add_comm] using hsum
  · intro k hks hkr
    have hk1 : k.rev ≠ r := fun he ↦ hkr (by rw [← he, Fin.rev_rev])
    have hk2 : k.rev ≠ s := fun he ↦ hks (by rw [← he, Fin.rev_rev])
    have h0 := hother k.rev hk1 hk2
    simpa [Function.comp_def, revVertex_singV] using h0
  · intro v hv
    have hv' : weight (revVertex v) = 2 := by rw [weight_revVertex]; exact hv
    have h0 := hpair (revVertex v) hv'
    simp only [Function.comp_def, revVertex_involutive] at h0
    have hiff : revVertex v = pairV r s ↔ v = pairV s.rev r.rev := by
      constructor
      · intro he; have := congrArg revVertex he
        rwa [revVertex_involutive, revVertex_pairV_kc] at this
      · intro he; rw [he, revVertex_pairV_kc, Fin.rev_rev, Fin.rev_rev, pairV_comm_kc]
    simpa [hiff] using h0
  · intro k
    have h0 := htri k.rev
    simpa [Function.comp_def, revVertex_lagW3] using h0

private theorem isEndpointSingletonGrad_of_rev_kc {a c d : K}
    {g : Vertex 4 → K} (h : IsEndpointSingletonGrad a c d (g ∘ revVertex)) :
    IsEndpointSingletonGrad a c d g := by
  have hr0 : (0 : Fin 4).rev = 3 := rfl
  have hr1 : (1 : Fin 4).rev = 2 := rfl
  have hr2 : (2 : Fin 4).rev = 1 := rfl
  have hr3 : (3 : Fin 4).rev = 0 := rfl
  have hp : ∀ (x y : Fin 4) (v : Vertex 4),
      (revVertex v = pairV x y) ↔ (v = pairV y.rev x.rev) := by
    intro x y v; constructor
    · intro he; have := congrArg revVertex he
      rwa [revVertex_involutive, revVertex_pairV_kc] at this
    · intro he; rw [he, revVertex_pairV_kc, Fin.rev_rev, Fin.rev_rev, pairV_comm_kc]
  rcases h with ⟨hp0, hp1, hp2, hp3, ht0, ht1, ht2, ht3, hq⟩ |
                ⟨hp0, hp1, hp2, hp3, ht0, ht1, ht2, ht3, hq⟩
  · right
    simp only [Function.comp_def, revVertex_singV, revVertex_lagW3, hr0, hr1, hr2, hr3] at hp0 hp1 hp2 hp3 ht0 ht1 ht2 ht3
    refine ⟨hp3, hp2, hp1, hp0, ht3, ht2, ht1, ht0, ?_⟩
    rcases hq with hq | hq | ⟨hq, hd⟩
    · left; intro v hv
      have h0 := hq (revVertex v) (by rw [weight_revVertex]; exact hv)
      simpa [Function.comp_def, revVertex_involutive, hp, hr0, hr1] using h0
    · right; left; intro v hv
      have h0 := hq (revVertex v) (by rw [weight_revVertex]; exact hv)
      simpa [Function.comp_def, revVertex_involutive, hp, hr0, hr2] using h0
    · right; right; refine ⟨fun v hv ↦ ?_, hd⟩
      have h0 := hq (revVertex v) (by rw [weight_revVertex]; exact hv)
      simpa [Function.comp_def, revVertex_involutive, hp, hr0, hr3] using h0
  · left
    simp only [Function.comp_def, revVertex_singV, revVertex_lagW3, hr0, hr1, hr2, hr3] at hp0 hp1 hp2 hp3 ht0 ht1 ht2 ht3
    refine ⟨hp3, hp2, hp1, hp0, ht3, ht2, ht1, ht0, ?_⟩
    rcases hq with hq | hq | ⟨hq, hd⟩
    · left; intro v hv
      have h0 := hq (revVertex v) (by rw [weight_revVertex]; exact hv)
      simpa [Function.comp_def, revVertex_involutive, hp, hr2, hr3] using h0
    · right; left; intro v hv
      have h0 := hq (revVertex v) (by rw [weight_revVertex]; exact hv)
      simpa [Function.comp_def, revVertex_involutive, hp, hr1, hr3] using h0
    · right; right; refine ⟨fun v hv ↦ ?_, hd⟩
      have h0 := hq (revVertex v) (by rw [weight_revVertex]; exact hv)
      simpa [Function.comp_def, revVertex_involutive, hp, hr0, hr3] using h0

private theorem isInteriorSingletonGrad_of_rev_kc {a c d : K}
    {g : Vertex 4 → K} (h : IsInteriorSingletonGrad a c d (g ∘ revVertex)) :
    IsInteriorSingletonGrad a c d g := by
  have hr0 : (0 : Fin 4).rev = 3 := rfl
  have hr1 : (1 : Fin 4).rev = 2 := rfl
  have hr2 : (2 : Fin 4).rev = 1 := rfl
  have hr3 : (3 : Fin 4).rev = 0 := rfl
  have hp : ∀ (x y : Fin 4) (v : Vertex 4),
      (revVertex v = pairV x y) ↔ (v = pairV y.rev x.rev) := by
    intro x y v; constructor
    · intro he; have := congrArg revVertex he
      rwa [revVertex_involutive, revVertex_pairV_kc] at this
    · intro he; rw [he, revVertex_pairV_kc, Fin.rev_rev, Fin.rev_rev, pairV_comm_kc]
  rcases h with ⟨hp0, hp1, hp2, hp3, ht, hd, hq⟩ | ⟨hp0, hp1, hp2, hp3, ht, hd, hq⟩
  · right
    simp only [Function.comp_def, revVertex_singV, hr0, hr1, hr2, hr3] at hp0 hp1 hp2 hp3
    refine ⟨hp3, hp2, hp1, hp0, fun k ↦ by simpa [Function.comp_def, revVertex_lagW3] using ht k.rev, hd, ?_⟩
    rcases hq with hq | hq | hq | ⟨h1, h2, h3, h4, h5, h6⟩
    · left; intro v hv
      have h0 := hq (revVertex v) (by rw [weight_revVertex]; exact hv)
      simpa [Function.comp_def, revVertex_involutive, hp, hr0, hr1] using h0
    · right; left; intro v hv
      have h0 := hq (revVertex v) (by rw [weight_revVertex]; exact hv)
      simpa [Function.comp_def, revVertex_involutive, hp, hr1, hr2] using h0
    · right; right; left; intro v hv
      have h0 := hq (revVertex v) (by rw [weight_revVertex]; exact hv)
      simpa [Function.comp_def, revVertex_involutive, hp, hr1, hr3] using h0
    · right; right; right
      simp only [Function.comp_def, revVertex_pairV_kc, hr0, hr1, hr2, hr3] at h1 h2 h3 h4 h5 h6
      exact ⟨h3, h2, h1, h6, h5, h4⟩
  · left
    simp only [Function.comp_def, revVertex_singV, hr0, hr1, hr2, hr3] at hp0 hp1 hp2 hp3
    refine ⟨hp3, hp2, hp1, hp0, fun k ↦ by simpa [Function.comp_def, revVertex_lagW3] using ht k.rev, hd, ?_⟩
    rcases hq with hq | hq | hq | ⟨h1, h2, h3, h4, h5, h6⟩
    · left; intro v hv
      have h0 := hq (revVertex v) (by rw [weight_revVertex]; exact hv)
      simpa [Function.comp_def, revVertex_involutive, hp, hr2, hr3] using h0
    · right; left; intro v hv
      have h0 := hq (revVertex v) (by rw [weight_revVertex]; exact hv)
      simpa [Function.comp_def, revVertex_involutive, hp, hr1, hr2] using h0
    · right; right; left; intro v hv
      have h0 := hq (revVertex v) (by rw [weight_revVertex]; exact hv)
      simpa [Function.comp_def, revVertex_involutive, hp, hr0, hr2] using h0
    · right; right; right
      simp only [Function.comp_def, revVertex_pairV_kc, hr0, hr1, hr2, hr3] at h1 h2 h3 h4 h5 h6
      exact ⟨h3, h2, h1, h6, h5, h4⟩

/-- Reversal symmetry preserves `HasLeftKernelK` across all five faces. -/
theorem hasLeftKernelK_rev {g : Vertex 4 → K} (h : ∀ i : Fin 5, HasLeftKernelK g i) :
    ∀ i : Fin 5, HasLeftKernelK (g ∘ revVertex) i := by
  intro i
  obtain ⟨c, hci, hcnz, hceq⟩ := h i.rev
  refine ⟨fun j ↦ c j.rev, by simpa using hci, ?_, fun M hMi ↦ ?_⟩
  · intro h0; apply hcnz; funext j
    have := congrFun h0 j.rev
    simpa using this
  · have hM' : (revInitVertex M).val i.rev = false := by
      rw [revInitVertex_apply_kc]; exact hMi
    have hsum := hceq (revInitVertex M) hM'
    refine Eq.trans ?_ hsum
    refine Finset.sum_bij (fun j _ ↦ j.rev) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ he ↦ Fin.rev_injective he) (fun j _ ↦ ⟨j.rev, Finset.mem_univ _, Fin.rev_rev j⟩)
      (fun j _ ↦ ?_)
    rw [revInitVertex_apply_kc, removeNth_revInitVertex_kc]
    rfl

private theorem det_four_eq_zero_of_hasLeftKernelK {g : Vertex 4 → K} {i : Fin 5}
    (h : HasLeftKernelK g i) (M : Fin 4 → Cube.InitialVertex 4)
    (hM : ∀ b : Fin 4, (M b).val i = false) :
    (Matrix.of fun a b : Fin 4 ↦
      if (M b).val (i.succAbove a) = false then
        g (Fin.removeNth (i.succAbove a) (M b).val)
      else 0).det = 0 := by
  obtain ⟨c, hci, hcnz, hceq⟩ := h
  set A : Matrix (Fin 4) (Fin 4) K := Matrix.of fun a b ↦
    if (M b).val (i.succAbove a) = false then
      g (Fin.removeNth (i.succAbove a) (M b).val)
    else 0
  set v : Fin 4 → K := fun a ↦ c (i.succAbove a)
  have hvnz : v ≠ 0 := by
    intro hv0; apply hcnz; funext j
    by_cases hji : j = i
    · subst hji; exact hci
    · have := congrFun hv0 (ell i j)
      simpa [v, succAbove_ell i j hji] using this
  have hvA : Matrix.vecMul v A = 0 := by
    funext b
    have hb := hceq (M b) (hM b)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hci, zero_mul, zero_add] at hb
    refine Eq.trans ?_ hb
    simp only [Matrix.vecMul, dotProduct, A, v, Matrix.of_apply]
    refine Finset.sum_bij (fun a _ ↦ i.succAbove a)
      (fun a _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne i a, Finset.mem_univ _⟩)
      (fun _ _ _ _ he ↦ Fin.succAbove_right_injective he)
      (fun j hj ↦ ⟨ell i j, Finset.mem_univ _, succAbove_ell i j (Finset.ne_of_mem_erase hj)⟩)
      (fun _ _ ↦ rfl)
  have hmul : A.det • v = 0 := by
    calc A.det • v = Matrix.vecMul v (A.det • (1 : Matrix (Fin 4) (Fin 4) K)) := by
          simp [Matrix.vecMul_smul, Matrix.vecMul_one]
      _ = Matrix.vecMul v (A * A.adjugate) := by rw [Matrix.mul_adjugate]
      _ = Matrix.vecMul (Matrix.vecMul v A) A.adjugate := by rw [Matrix.vecMul_vecMul]
      _ = 0 := by rw [hvA, Matrix.zero_vecMul]
  exact (smul_eq_zero.mp hmul).resolve_right hvnz

private theorem removeNth_singInit_eq_kc (j k : Fin 5) (hjk : j ≠ k) :
    (Fin.removeNth j (singInit k).val : Vertex 4) = singV (ell j k) := by
  revert j k; decide

private theorem weight_ne_pair_kc (i j : Fin 5) (hji : j ≠ i) :
    weight (fun m : Fin 5 ↦ m != i && m != j) < 4 := by
  revert i j; decide

private theorem removeNth_ne_pair_kc (i j : Fin 5) (hji : j ≠ i) :
    (Fin.removeNth j (fun m : Fin 5 ↦ m != i && m != j) : Vertex 4) = lagW3 (ell j i) := by
  revert i j; decide

private theorem ell_zero_right_kc (j : Fin 5) (hj : j ≠ 0) : ell j 0 = 0 := by
  revert j; decide

private theorem ell_four_right_kc (j : Fin 5) (hj : j ≠ 4) : ell j 4 = 3 := by
  revert j; decide

private theorem kernel_sing_eq_kc {g : Vertex 4 → K} {i : Fin 5} {c : Fin 5 → K}
    (hci : c i = 0)
    (hceq : ∀ M : Cube.InitialVertex 4, M.val i = false →
      ∑ j : Fin 5, c j * (if M.val j = false then g (Fin.removeNth j M.val) else 0) = 0)
    (k : Fin 5) (hki : k ≠ i) :
    ∑ j : Fin 5, c j * zeroDiagMat (fun n ↦ g (singV n)) j k = 0 := by
  have _ := hci
  have hMi : (singInit k).val i = false := by simp [singInit, hki.symm]
  have h := hceq (singInit k) hMi
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hjk : j = k
  · subst hjk; simp [singInit, zeroDiagMat]
  · have hrem : (Fin.removeNth j (singInit k).val : Vertex 4) = singV (ell j k) :=
      removeNth_singInit_eq_kc j k hjk
    have hf : (singInit k).val j = false := by simp [singInit, hjk]
    simp [zeroDiagMat, hjk, hf, hrem]

/-- Private triple constraints: `t₀ = t₃ = 0`, `t₁ ≠ 0 → p₁ = p₂ = p₃ = 0`,
`t₂ ≠ 0 → p₀ = p₁ = p₂ = 0`. -/
theorem triples_of_hasLeftKernelK {g : Vertex 4 → K}
    (h : ∀ i : Fin 5, HasLeftKernelK g i) :
    g (lagW3 0) = 0 ∧ g (lagW3 3) = 0 ∧
    (g (lagW3 1) ≠ 0 → g (singV 1) = 0 ∧ g (singV 2) = 0 ∧ g (singV 3) = 0) ∧
    (g (lagW3 2) ≠ 0 → g (singV 0) = 0 ∧ g (singV 1) = 0 ∧ g (singV 2) = 0) := by
  have htriple : ∀ (i : Fin 5) (c : Fin 5 → K), c i = 0 →
      (∀ M : Cube.InitialVertex 4, M.val i = false →
        ∑ j : Fin 5, c j * (if M.val j = false then g (Fin.removeNth j M.val) else 0) = 0) →
      ∀ j : Fin 5, j ≠ i → c j * g (lagW3 (ell j i)) = 0 := by
    intro i c hci hceq j hji
    set M : Cube.InitialVertex 4 := ⟨fun m ↦ m != i && m != j, weight_ne_pair_kc i j hji⟩
    have hMi : M.val i = false := by simp [M]
    have hsum := hceq M hMi
    rw [Finset.sum_eq_single j] at hsum
    · have hMj : M.val j = false := by simp [M]
      have hrem : (Fin.removeNth j M.val : Vertex 4) = lagW3 (ell j i) :=
        removeNth_ne_pair_kc i j hji
      simpa [hMj, hrem] using hsum
    · intro m _ hmj
      by_cases hmi : m = i
      · subst hmi; simp [hci]
      · have hMt : M.val m = true := by simp [M, hmi, hmj]
        simp [hMt]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have ht0 : g (lagW3 0) = 0 := by
    obtain ⟨c, hc0, hcnz, hceq⟩ := h 0
    have hne : ∃ j : Fin 5, j ≠ 0 ∧ c j ≠ 0 := by
      by_contra hall; push Not at hall; apply hcnz; funext j
      by_cases hj : j = 0
      · subst hj; exact hc0
      · exact hall j hj
    obtain ⟨j, hj0, hcj⟩ := hne
    have hprod := htriple 0 c hc0 hceq j hj0
    rw [ell_zero_right_kc j hj0] at hprod
    exact (mul_eq_zero.mp hprod).resolve_left hcj
  have ht3 : g (lagW3 3) = 0 := by
    obtain ⟨c, hc4, hcnz, hceq⟩ := h 4
    have hne : ∃ j : Fin 5, j ≠ 4 ∧ c j ≠ 0 := by
      by_contra hall; push Not at hall; apply hcnz; funext j
      by_cases hj : j = 4
      · subst hj; exact hc4
      · exact hall j hj
    obtain ⟨j, hj4, hcj⟩ := hne
    have hprod := htriple 4 c hc4 hceq j hj4
    rw [ell_four_right_kc j hj4] at hprod
    exact (mul_eq_zero.mp hprod).resolve_left hcj
  have ht1 : g (lagW3 1) ≠ 0 → g (singV 1) = 0 ∧ g (singV 2) = 0 ∧ g (singV 3) = 0 := by
    intro ht1nz
    obtain ⟨c, hc1, hcnz, hceq⟩ := h 1
    have hc2 : c 2 = 0 := by
      have hp := htriple 1 c hc1 hceq 2 (by decide)
      have hell : ell 2 1 = 1 := by decide
      rw [hell] at hp; exact (mul_eq_zero.mp hp).resolve_right ht1nz
    have hc3 : c 3 = 0 := by
      have hp := htriple 1 c hc1 hceq 3 (by decide)
      have hell : ell 3 1 = 1 := by decide
      rw [hell] at hp; exact (mul_eq_zero.mp hp).resolve_right ht1nz
    have hc4 : c 4 = 0 := by
      have hp := htriple 1 c hc1 hceq 4 (by decide)
      have hell : ell 4 1 = 1 := by decide
      rw [hell] at hp; exact (mul_eq_zero.mp hp).resolve_right ht1nz
    have hc0 : c 0 ≠ 0 := by
      intro h0; apply hcnz; funext j; fin_cases j <;> assumption
    have hs2 := kernel_sing_eq_kc hc1 hceq 2 (by decide)
    have hs3 := kernel_sing_eq_kc hc1 hceq 3 (by decide)
    have hs4 := kernel_sing_eq_kc hc1 hceq 4 (by decide)
    simp only [Fin.sum_univ_five, hc1, hc2, hc3, hc4, zero_mul, add_zero, zeroDiagMat] at hs2 hs3 hs4
    have he2 : ell 0 2 = 1 := by decide
    have he3 : ell 0 3 = 2 := by decide
    have he4 : ell 0 4 = 3 := by decide
    simp only [Fin.reduceEq, ite_false, he2, he3, he4] at hs2 hs3 hs4
    exact ⟨(mul_eq_zero.mp hs2).resolve_left hc0,
           (mul_eq_zero.mp hs3).resolve_left hc0,
           (mul_eq_zero.mp hs4).resolve_left hc0⟩
  have ht2 : g (lagW3 2) ≠ 0 → g (singV 0) = 0 ∧ g (singV 1) = 0 ∧ g (singV 2) = 0 := by
    intro ht2nz
    obtain ⟨c, hc3, hcnz, hceq⟩ := h 3
    have hc0 : c 0 = 0 := by
      have hp := htriple 3 c hc3 hceq 0 (by decide)
      have hell : ell 0 3 = 2 := by decide
      rw [hell] at hp; exact (mul_eq_zero.mp hp).resolve_right ht2nz
    have hc1 : c 1 = 0 := by
      have hp := htriple 3 c hc3 hceq 1 (by decide)
      have hell : ell 1 3 = 2 := by decide
      rw [hell] at hp; exact (mul_eq_zero.mp hp).resolve_right ht2nz
    have hc2 : c 2 = 0 := by
      have hp := htriple 3 c hc3 hceq 2 (by decide)
      have hell : ell 2 3 = 2 := by decide
      rw [hell] at hp; exact (mul_eq_zero.mp hp).resolve_right ht2nz
    have hc4 : c 4 ≠ 0 := by
      intro h4; apply hcnz; funext j; fin_cases j <;> assumption
    have hs0 := kernel_sing_eq_kc hc3 hceq 0 (by decide)
    have hs1 := kernel_sing_eq_kc hc3 hceq 1 (by decide)
    have hs2 := kernel_sing_eq_kc hc3 hceq 2 (by decide)
    simp only [Fin.sum_univ_five, hc0, hc1, hc2, hc3, zero_mul, add_zero, zero_add, zeroDiagMat] at hs0 hs1 hs2
    have he0 : ell 4 0 = 0 := by decide
    have he1 : ell 4 1 = 1 := by decide
    have he2 : ell 4 2 = 2 := by decide
    simp only [Fin.reduceEq, ite_false, he0, he1, he2] at hs0 hs1 hs2
    exact ⟨(mul_eq_zero.mp hs0).resolve_left hc4,
           (mul_eq_zero.mp hs1).resolve_left hc4,
           (mul_eq_zero.mp hs2).resolve_left hc4⟩
  exact ⟨ht0, ht3, ht1, ht2⟩

private theorem zeroDiagMat_mul_eq_one_kc (u v : Fin 4 → K)
    (huv : ∀ n : Fin 4, u n * v n = 1)
    (hdiag : ∀ k : Fin 5, (zeroDiagMat u * zeroDiagMat v) k k = 1) :
    zeroDiagMat u * zeroDiagMat v = 1 := by
  have hrow : ∀ (n : Fin 4) (k : Fin 5),
      singletonBlock u v n.castSucc k = singletonBlock u v n.succ k := fun n k ↦ by
    have h := singletonBlock_row_sub u v n k
    rw [huv n, sub_self, zero_mul] at h
    exact sub_eq_zero.mp h
  have hconst : ∀ (i j k : Fin 5), singletonBlock u v i k = singletonBlock u v j k := by
    have h0 : ∀ (i k : Fin 5), singletonBlock u v i k = singletonBlock u v 0 k := by
      intro i k
      fin_cases i
      · rfl
      · exact (hrow 0 k).symm
      · exact (hrow 1 k).symm.trans (hrow 0 k).symm
      · exact (hrow 2 k).symm.trans ((hrow 1 k).symm.trans (hrow 0 k).symm)
      · exact (hrow 3 k).symm.trans ((hrow 2 k).symm.trans ((hrow 1 k).symm.trans (hrow 0 k).symm))
    intro i j k; rw [h0 i k, h0 j k]
  have hzero : singletonBlock u v = 0 := by
    ext i k
    rw [hconst i k k, Matrix.zero_apply]
    simp [singletonBlock, hdiag k]
  exact (sub_eq_zero.mp (hzero : (1 : Matrix (Fin 5) (Fin 5) K) - zeroDiagMat u * zeroDiagMat v = 0)).symm

private theorem zeroDiagMat_zeta_inv_kc {a ζ : K} (ha : a ≠ 0) (hζ : ζ ^ 2 + ζ + 1 = 0) :
    zeroDiagMat (fun n : Fin 4 ↦ match n with | 0 => a | 1 => a * ζ | 2 => a * ζ ^ 2 | 3 => a) *
    zeroDiagMat (fun n : Fin 4 ↦ match n with | 0 => a⁻¹ | 1 => ζ ^ 2 * a⁻¹ | 2 => ζ * a⁻¹ | 3 => a⁻¹) = 1 := by
  set p : Fin 4 → K := fun n ↦ match n with | 0 => a | 1 => a * ζ | 2 => a * ζ ^ 2 | 3 => a
  set r : Fin 4 → K := fun n ↦ match n with | 0 => a⁻¹ | 1 => ζ ^ 2 * a⁻¹ | 2 => ζ * a⁻¹ | 3 => a⁻¹
  have hpr : ∀ n : Fin 4, p n * r n = 1 := fun n ↦ by
    fin_cases n <;> simp only [p, r] <;> field_simp [ha]
    · linear_combination (ζ - 1) * hζ
    · linear_combination (ζ - 1) * hζ
  refine zeroDiagMat_mul_eq_one_kc p r hpr (fun k ↦ ?_)
  fin_cases k
  · change (zeroDiagMat p * zeroDiagMat r) 0 0 = 1
    simp only [Matrix.mul_apply, Fin.sum_univ_five, zeroDiagMat, Fin.reduceEq, ite_true, ite_false,
      mul_zero, zero_add, show ell 0 1 = 0 by decide, show ell 0 2 = 1 by decide,
      show ell 0 3 = 2 by decide, show ell 0 4 = 3 by decide, show ell 1 0 = 0 by decide,
      show ell 2 0 = 0 by decide, show ell 3 0 = 0 by decide, show ell 4 0 = 0 by decide, p, r]
    field_simp [ha]; linear_combination hζ
  · change (zeroDiagMat p * zeroDiagMat r) 1 1 = 1
    simp only [Matrix.mul_apply, Fin.sum_univ_five, zeroDiagMat, Fin.reduceEq, ite_true, ite_false,
      mul_zero, add_zero, show ell 1 0 = 0 by decide, show ell 1 2 = 1 by decide,
      show ell 1 3 = 2 by decide, show ell 1 4 = 3 by decide, show ell 0 1 = 0 by decide,
      show ell 2 1 = 1 by decide, show ell 3 1 = 1 by decide, show ell 4 1 = 1 by decide, p, r]
    field_simp [ha]; linear_combination ζ ^ 2 * hζ
  · change (zeroDiagMat p * zeroDiagMat r) 2 2 = 1
    simp only [Matrix.mul_apply, Fin.sum_univ_five, zeroDiagMat, Fin.reduceEq, ite_true, ite_false,
      mul_zero, add_zero, show ell 2 0 = 0 by decide, show ell 2 1 = 1 by decide,
      show ell 2 3 = 2 by decide, show ell 2 4 = 3 by decide, show ell 0 2 = 1 by decide,
      show ell 1 2 = 1 by decide, show ell 3 2 = 2 by decide, show ell 4 2 = 2 by decide, p, r]
    field_simp [ha]; linear_combination (2 * ζ - 1) * hζ
  · change (zeroDiagMat p * zeroDiagMat r) 3 3 = 1
    simp only [Matrix.mul_apply, Fin.sum_univ_five, zeroDiagMat, Fin.reduceEq, ite_true, ite_false,
      mul_zero, add_zero, show ell 3 0 = 0 by decide, show ell 3 1 = 1 by decide,
      show ell 3 2 = 2 by decide, show ell 3 4 = 3 by decide, show ell 0 3 = 2 by decide,
      show ell 1 3 = 2 by decide, show ell 2 3 = 2 by decide, show ell 4 3 = 3 by decide, p, r]
    field_simp [ha]; linear_combination ζ * hζ
  · change (zeroDiagMat p * zeroDiagMat r) 4 4 = 1
    simp only [Matrix.mul_apply, Fin.sum_univ_five, zeroDiagMat, Fin.reduceEq, ite_true, ite_false,
      mul_zero, add_zero, show ell 4 0 = 0 by decide, show ell 4 1 = 1 by decide,
      show ell 4 2 = 2 by decide, show ell 4 3 = 3 by decide, show ell 0 4 = 3 by decide,
      show ell 1 4 = 3 by decide, show ell 2 4 = 3 by decide, show ell 3 4 = 3 by decide, p, r]
    field_simp [ha]; linear_combination hζ

theorem four_nonzero_singletons_class_K {g : Vertex 4 → K} {a : K} (ha : a ≠ 0)
    (hsum : g (singV 0) + g (singV 1) + g (singV 2) + g (singV 3) = a)
    (hker : ∀ i : Fin 5, HasLeftKernelK g i)
    (hp0 : g (singV 0) ≠ 0) (hp1 : g (singV 1) ≠ 0)
    (hp2 : g (singV 2) ≠ 0) (hp3 : g (singV 3) ≠ 0) :
    ∃ ζ : K, ζ ^ 2 + ζ + 1 = 0 ∧
      g (singV 0) = a ∧ g (singV 1) = a * ζ ∧ g (singV 2) = a * ζ ^ 2 ∧ g (singV 3) = a ∧
      (∀ v : Vertex 4, weight v = 2 → g v = 0) ∧
      (∀ k : Fin 4, g (lagW3 k) = 0) := by
  set p0 := g (singV 0)
  set p1 := g (singV 1)
  set p2 := g (singV 2)
  set p3 := g (singV 3)
  set Cmat : Matrix (Fin 5) (Fin 5) K := zeroDiagMat (fun n ↦ g (singV n))
  set x0 : Fin 5 → K := fun j ↦ match j with | 0 => a⁻¹ - p0⁻¹ | _ => a⁻¹
  set x1 : Fin 5 → K := fun j ↦ match j with
    | 0 => p0⁻¹ - (p1 + p2 + p3) / (a * p1)
    | 1 => -(p1 + p2 + p3) / (a * p1)
    | _ => p0 / (a * p1)
  set x2 : Fin 5 → K := fun j ↦ match j with
    | 0 => (1 + (p2 + p3) / p1 - (p2 + p3) / p2) / a
    | 1 => (1 + (p2 + p3) / p1 - (p2 + p3) / p2) / a
    | 2 => -(p0 / p1 + (p2 + p3) / p2) / a
    | _ => (-p0 / p1 + (p0 + p1) / p2) / a
  set x3 : Fin 5 → K := fun j ↦ match j with
    | 3 => -(p0 + p1 + p2) / (a * p2)
    | 4 => p3⁻¹ - (p0 + p1 + p2) / (a * p2)
    | _ => p3 / (a * p2)
  set x4 : Fin 5 → K := fun j ↦ match j with | 4 => a⁻¹ - p3⁻¹ | _ => a⁻¹
  have hrow_diff : ∀ (x : Fin 5 → K) (n : Fin 4),
      Matrix.mulVec Cmat x n.castSucc - Matrix.mulVec Cmat x n.succ =
        g (singV n) * (x n.succ - x n.castSucc) := by
    intro x n
    simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
    have hterm : ∀ k : Fin 5, Cmat n.castSucc k * x k - Cmat n.succ k * x k =
        (zeroDiagMat (fun m ↦ g (singV m)) n.castSucc k -
         zeroDiagMat (fun m ↦ g (singV m)) n.succ k) * x k := fun k ↦ by
      dsimp only [Cmat]; ring
    simp_rw [hterm, zeroDiagMat_row_sub]
    have hcs : n.castSucc ≠ n.succ := castSucc_ne_succ n
    have hsp : ∀ k : Fin 5,
        g (singV n) * ((if k = n.succ then 1 else 0) - (if k = n.castSucc then 1 else 0)) * x k =
        (if k = n.succ then g (singV n) * x k else 0) -
        (if k = n.castSucc then g (singV n) * x k else 0) := fun k ↦ by
      by_cases h1 : k = n.succ
      · subst h1; simp [hcs.symm]
      · by_cases h2 : k = n.castSucc
        · subst h2; simp [hcs]
        · simp [h1, h2]
    simp_rw [hsp, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hx0 : Matrix.mulVec Cmat x0 = Pi.single 0 1 := by
    have hr0 : Matrix.mulVec Cmat x0 0 = 1 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Cmat, zeroDiagMat, x0,
        Fin.reduceEq, ite_true, ite_false, zero_mul, zero_add,
        show ell 0 1 = 0 by decide, show ell 0 2 = 1 by decide,
        show ell 0 3 = 2 by decide, show ell 0 4 = 3 by decide]
      field_simp [ha]; linear_combination hsum
    have hd01 := hrow_diff x0 0; have hd12 := hrow_diff x0 1
    have hd23 := hrow_diff x0 2; have hd34 := hrow_diff x0 3
    simp only [x0, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
      show (2 : Fin 4).castSucc = 2 by decide, show (2 : Fin 4).succ = 3 by decide,
      show (3 : Fin 4).castSucc = 3 by decide, show (3 : Fin 4).succ = 4 by decide,
      sub_self, mul_zero] at hd01 hd12 hd23 hd34
    have hr1 : Matrix.mulVec Cmat x0 1 = 0 := by
      have h1 : p0 * (a⁻¹ - (a⁻¹ - p0⁻¹)) = 1 := by field_simp [hp0]; ring
      linear_combination -hd01 + hr0 - h1
    ext j; fin_cases j
    · change Matrix.mulVec Cmat x0 0 = (Pi.single (0 : Fin 5) (1 : K) : Fin 5 → K) 0; simpa using hr0
    · change Matrix.mulVec Cmat x0 1 = (Pi.single (0 : Fin 5) (1 : K) : Fin 5 → K) 1; simpa using hr1
    · change Matrix.mulVec Cmat x0 2 = (Pi.single (0 : Fin 5) (1 : K) : Fin 5 → K) 2
      simp only [Pi.single_apply, Fin.reduceEq, ite_false]; linear_combination -hd12 + hr1
    · change Matrix.mulVec Cmat x0 3 = (Pi.single (0 : Fin 5) (1 : K) : Fin 5 → K) 3
      simp only [Pi.single_apply, Fin.reduceEq, ite_false]; linear_combination -hd23 - hd12 + hr1
    · change Matrix.mulVec Cmat x0 4 = (Pi.single (0 : Fin 5) (1 : K) : Fin 5 → K) 4
      simp only [Pi.single_apply, Fin.reduceEq, ite_false]; linear_combination -hd34 - hd23 - hd12 + hr1
  have hx1 : Matrix.mulVec Cmat x1 = Pi.single 1 1 := by
    have hr0 : Matrix.mulVec Cmat x1 0 = 0 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Cmat, zeroDiagMat, x1,
        Fin.reduceEq, ite_true, ite_false, zero_mul, zero_add,
        show ell 0 1 = 0 by decide, show ell 0 2 = 1 by decide,
        show ell 0 3 = 2 by decide, show ell 0 4 = 3 by decide]
      field_simp [ha, hp1]; ring
    have hd01 := hrow_diff x1 0; have hd12 := hrow_diff x1 1
    have hd23 := hrow_diff x1 2; have hd34 := hrow_diff x1 3
    simp only [x1, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
      show (2 : Fin 4).castSucc = 2 by decide, show (2 : Fin 4).succ = 3 by decide,
      show (3 : Fin 4).castSucc = 3 by decide, show (3 : Fin 4).succ = 4 by decide,
      sub_self, mul_zero] at hd01 hd12 hd23 hd34
    have hr1 : Matrix.mulVec Cmat x1 1 = 1 := by
      have h1 : p0 * (-(p1 + p2 + p3) / (a * p1) - (p0⁻¹ - (p1 + p2 + p3) / (a * p1))) = -1 := by
        field_simp [hp0, ha, hp1]; ring
      linear_combination -hd01 + hr0 - h1
    have hr2 : Matrix.mulVec Cmat x1 2 = 0 := by
      have h2 : p1 * (p0 / (a * p1) - -(p1 + p2 + p3) / (a * p1)) = 1 := by
        field_simp [ha, hp1]; linear_combination hsum
      linear_combination -hd12 + hr1 - h2
    ext j; fin_cases j
    · change Matrix.mulVec Cmat x1 0 = (Pi.single (1 : Fin 5) (1 : K) : Fin 5 → K) 0; simpa using hr0
    · change Matrix.mulVec Cmat x1 1 = (Pi.single (1 : Fin 5) (1 : K) : Fin 5 → K) 1; simpa using hr1
    · change Matrix.mulVec Cmat x1 2 = (Pi.single (1 : Fin 5) (1 : K) : Fin 5 → K) 2; simpa using hr2
    · change Matrix.mulVec Cmat x1 3 = (Pi.single (1 : Fin 5) (1 : K) : Fin 5 → K) 3
      simp only [Pi.single_apply, Fin.reduceEq, ite_false]; linear_combination -hd23 + hr2
    · change Matrix.mulVec Cmat x1 4 = (Pi.single (1 : Fin 5) (1 : K) : Fin 5 → K) 4
      simp only [Pi.single_apply, Fin.reduceEq, ite_false]; linear_combination -hd34 - hd23 + hr2
  have hx2 : Matrix.mulVec Cmat x2 = Pi.single 2 1 := by
    have hr0 : Matrix.mulVec Cmat x2 0 = 0 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Cmat, zeroDiagMat, x2,
        Fin.reduceEq, ite_true, ite_false, zero_mul, zero_add,
        show ell 0 1 = 0 by decide, show ell 0 2 = 1 by decide,
        show ell 0 3 = 2 by decide, show ell 0 4 = 3 by decide]
      field_simp [ha, hp1, hp2]
      dsimp only [p0]; ring
    have hd01 := hrow_diff x2 0; have hd12 := hrow_diff x2 1
    have hd23 := hrow_diff x2 2; have hd34 := hrow_diff x2 3
    simp only [x2, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
      show (2 : Fin 4).castSucc = 2 by decide, show (2 : Fin 4).succ = 3 by decide,
      show (3 : Fin 4).castSucc = 3 by decide, show (3 : Fin 4).succ = 4 by decide,
      sub_self, mul_zero] at hd01 hd12 hd23 hd34
    have hr1 : Matrix.mulVec Cmat x2 1 = 0 := by linear_combination -hd01 + hr0
    have hr2 : Matrix.mulVec Cmat x2 2 = 1 := by
      have h2 : p1 * (-(p0 / p1 + (p2 + p3) / p2) / a - (1 + (p2 + p3) / p1 - (p2 + p3) / p2) / a) = -1 := by
        field_simp [ha, hp1, hp2]; linear_combination -p2 * hsum
      linear_combination -hd12 + hr1 - h2
    have hr3 : Matrix.mulVec Cmat x2 3 = 0 := by
      have h3 : p2 * ((-p0 / p1 + (p0 + p1) / p2) / a - -(p0 / p1 + (p2 + p3) / p2) / a) = 1 := by
        field_simp [ha, hp1, hp2]; linear_combination p1 * hsum
      linear_combination -hd23 + hr2 - h3
    ext j; fin_cases j
    · change Matrix.mulVec Cmat x2 0 = (Pi.single (2 : Fin 5) (1 : K) : Fin 5 → K) 0; simpa using hr0
    · change Matrix.mulVec Cmat x2 1 = (Pi.single (2 : Fin 5) (1 : K) : Fin 5 → K) 1; simpa using hr1
    · change Matrix.mulVec Cmat x2 2 = (Pi.single (2 : Fin 5) (1 : K) : Fin 5 → K) 2; simpa using hr2
    · change Matrix.mulVec Cmat x2 3 = (Pi.single (2 : Fin 5) (1 : K) : Fin 5 → K) 3; simpa using hr3
    · change Matrix.mulVec Cmat x2 4 = (Pi.single (2 : Fin 5) (1 : K) : Fin 5 → K) 4
      simp only [Pi.single_apply, Fin.reduceEq, ite_false]; linear_combination -hd34 + hr3
  have hx3 : Matrix.mulVec Cmat x3 = Pi.single 3 1 := by
    have hr4 : Matrix.mulVec Cmat x3 4 = 0 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Cmat, zeroDiagMat, x3,
        Fin.reduceEq, ite_true, ite_false, zero_mul, add_zero,
        show ell 4 0 = 0 by decide, show ell 4 1 = 1 by decide,
        show ell 4 2 = 2 by decide, show ell 4 3 = 3 by decide]
      field_simp [ha, hp2]; ring
    have hd01 := hrow_diff x3 0; have hd12 := hrow_diff x3 1
    have hd23 := hrow_diff x3 2; have hd34 := hrow_diff x3 3
    simp only [x3, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
      show (2 : Fin 4).castSucc = 2 by decide, show (2 : Fin 4).succ = 3 by decide,
      show (3 : Fin 4).castSucc = 3 by decide, show (3 : Fin 4).succ = 4 by decide,
      sub_self, mul_zero] at hd01 hd12 hd23 hd34
    have hr3 : Matrix.mulVec Cmat x3 3 = 1 := by
      have h4 : p3 * (p3⁻¹ - (p0 + p1 + p2) / (a * p2) - -(p0 + p1 + p2) / (a * p2)) = 1 := by
        field_simp [hp3, ha, hp2]; ring
      linear_combination hd34 + hr4 + h4
    have hr2 : Matrix.mulVec Cmat x3 2 = 0 := by
      have h3 : p2 * (-(p0 + p1 + p2) / (a * p2) - p3 / (a * p2)) = -1 := by
        field_simp [ha, hp2]; linear_combination -hsum
      linear_combination hd23 + hr3 + h3
    ext j; fin_cases j
    · change Matrix.mulVec Cmat x3 0 = (Pi.single (3 : Fin 5) (1 : K) : Fin 5 → K) 0
      simp only [Pi.single_apply, Fin.reduceEq, ite_false]; linear_combination hd01 + hd12 + hr2
    · change Matrix.mulVec Cmat x3 1 = (Pi.single (3 : Fin 5) (1 : K) : Fin 5 → K) 1
      simp only [Pi.single_apply, Fin.reduceEq, ite_false]; linear_combination hd12 + hr2
    · change Matrix.mulVec Cmat x3 2 = (Pi.single (3 : Fin 5) (1 : K) : Fin 5 → K) 2; simpa using hr2
    · change Matrix.mulVec Cmat x3 3 = (Pi.single (3 : Fin 5) (1 : K) : Fin 5 → K) 3; simpa using hr3
    · change Matrix.mulVec Cmat x3 4 = (Pi.single (3 : Fin 5) (1 : K) : Fin 5 → K) 4; simpa using hr4
  have hx4 : Matrix.mulVec Cmat x4 = Pi.single 4 1 := by
    have hr4 : Matrix.mulVec Cmat x4 4 = 1 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Cmat, zeroDiagMat, x4,
        Fin.reduceEq, ite_true, ite_false, zero_mul, add_zero,
        show ell 4 0 = 0 by decide, show ell 4 1 = 1 by decide,
        show ell 4 2 = 2 by decide, show ell 4 3 = 3 by decide]
      field_simp [ha]; linear_combination hsum
    have hd01 := hrow_diff x4 0; have hd12 := hrow_diff x4 1
    have hd23 := hrow_diff x4 2; have hd34 := hrow_diff x4 3
    simp only [x4, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_one, Fin.succ_one_eq_two,
      show (2 : Fin 4).castSucc = 2 by decide, show (2 : Fin 4).succ = 3 by decide,
      show (3 : Fin 4).castSucc = 3 by decide, show (3 : Fin 4).succ = 4 by decide,
      sub_self, mul_zero] at hd01 hd12 hd23 hd34
    have hr3 : Matrix.mulVec Cmat x4 3 = 0 := by
      have h4 : p3 * (a⁻¹ - p3⁻¹ - a⁻¹) = -1 := by field_simp [hp3]; ring
      linear_combination hd34 + hr4 + h4
    ext j; fin_cases j
    · change Matrix.mulVec Cmat x4 0 = (Pi.single (4 : Fin 5) (1 : K) : Fin 5 → K) 0
      simp only [Pi.single_apply, Fin.reduceEq, ite_false]; linear_combination hd01 + hd12 + hd23 + hr3
    · change Matrix.mulVec Cmat x4 1 = (Pi.single (4 : Fin 5) (1 : K) : Fin 5 → K) 1
      simp only [Pi.single_apply, Fin.reduceEq, ite_false]; linear_combination hd12 + hd23 + hr3
    · change Matrix.mulVec Cmat x4 2 = (Pi.single (4 : Fin 5) (1 : K) : Fin 5 → K) 2
      simp only [Pi.single_apply, Fin.reduceEq, ite_false]; linear_combination hd23 + hr3
    · change Matrix.mulVec Cmat x4 3 = (Pi.single (4 : Fin 5) (1 : K) : Fin 5 → K) 3; simpa using hr3
    · change Matrix.mulVec Cmat x4 4 = (Pi.single (4 : Fin 5) (1 : K) : Fin 5 → K) 4; simpa using hr4
  have hC_right_inv : ∀ k : Fin 5, ∃ x : Fin 5 → K, Matrix.mulVec Cmat x = Pi.single k 1 := fun k ↦ by
    fin_cases k
    · exact ⟨x0, hx0⟩
    · exact ⟨x1, hx1⟩
    · exact ⟨x2, hx2⟩
    · exact ⟨x3, hx3⟩
    · exact ⟨x4, hx4⟩
  have hC_left_ker : ∀ c : Fin 5 → K, Matrix.vecMul c Cmat = 0 → c = 0 := by
    intro c hc0; funext k
    obtain ⟨x, hx⟩ := hC_right_inv k
    calc c k = dotProduct c (Pi.single k 1) := by simp [dotProduct, Pi.single_apply]
      _ = dotProduct c (Matrix.mulVec Cmat x) := by rw [hx]
      _ = dotProduct (Matrix.vecMul c Cmat) x := by rw [Matrix.dotProduct_mulVec]
      _ = 0 := by rw [hc0, zero_dotProduct]
  have hdiag_zero : ∀ (i : Fin 5) (x : Fin 5 → K), Matrix.mulVec Cmat x = Pi.single i 1 → x i = 0 := by
    intro i x hx
    obtain ⟨c, hci, hcnz, hceq⟩ := hker i
    have hv : ∀ k : Fin 5, k ≠ i → Matrix.vecMul c Cmat k = 0 := fun k hki ↦
      kernel_sing_eq_kc hci hceq k hki
    have hvi : Matrix.vecMul c Cmat i ≠ 0 := by
      intro h0; apply hcnz; apply hC_left_ker; funext k
      by_cases hki : k = i
      · subst hki; exact h0
      · exact hv k hki
    have hdot : dotProduct (Matrix.vecMul c Cmat) x = 0 := by
      rw [← Matrix.dotProduct_mulVec, hx]
      simp [dotProduct, Pi.single_apply, hci]
    rw [dotProduct, Finset.sum_eq_single i] at hdot
    · exact (mul_eq_zero.mp hdot).resolve_left hvi
    · intro k _ hki; simp [hv k hki]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hd0 : a⁻¹ - p0⁻¹ = 0 := hdiag_zero 0 x0 hx0
  have hd4 : a⁻¹ - p3⁻¹ = 0 := hdiag_zero 4 x4 hx4
  have hd2 : -(p0 / p1 + (p2 + p3) / p2) / a = 0 := hdiag_zero 2 x2 hx2
  have hp0_eq : p0 = a := inv_injective (sub_eq_zero.mp hd0).symm
  have hp3_eq : p3 = a := inv_injective (sub_eq_zero.mp hd4).symm
  have hp12_sum : p1 + p2 = -a := by linear_combination hsum - hp0_eq - hp3_eq
  have hp1_sq : p1 ^ 2 = a * p2 := by
    have h1 : p0 / p1 + (p2 + p3) / p2 = 0 := by
      have := (div_eq_zero_iff.mp hd2).resolve_right ha
      exact neg_eq_zero.mp this
    rw [hp0_eq, hp3_eq] at h1
    have h2 : a * p2 + (p2 + a) * p1 = 0 := by
      field_simp [hp1, hp2] at h1
      linear_combination h1
    linear_combination -h2 + p1 * hp12_sum
  set ζ : K := p1 / a
  have hp1_eq : p1 = a * ζ := by simp [ζ, mul_div_cancel₀ _ ha]
  have hp2_eq : p2 = a * ζ ^ 2 := by
    have h : a * p2 = a * (a * ζ ^ 2) := by
      calc a * p2 = p1 ^ 2 := hp1_sq.symm
        _ = (a * ζ) ^ 2 := by rw [hp1_eq]
        _ = a * (a * ζ ^ 2) := by ring
    exact mul_left_cancel₀ ha h
  have hζ : ζ ^ 2 + ζ + 1 = 0 := by
    have h : a * (ζ ^ 2 + ζ + 1) = 0 := by
      linear_combination hp12_sum - hp1_eq - hp2_eq
    exact (mul_eq_zero.mp h).resolve_left ha
  set r : Fin 4 → K := fun n ↦ match n with | 0 => a⁻¹ | 1 => ζ ^ 2 * a⁻¹ | 2 => ζ * a⁻¹ | 3 => a⁻¹
  set Bmat : Matrix (Fin 5) (Fin 5) K := zeroDiagMat r
  have hCmat_eq : Cmat = zeroDiagMat (fun n : Fin 4 ↦ match n with | 0 => a | 1 => a * ζ | 2 => a * ζ ^ 2 | 3 => a) := by
    dsimp only [Cmat]; congr 1; funext n; fin_cases n
    · exact hp0_eq
    · exact hp1_eq
    · exact hp2_eq
    · exact hp3_eq
  have hCB : Cmat * Bmat = 1 := by
    rw [hCmat_eq]; exact zeroDiagMat_zeta_inv_kc ha hζ
  have hBker : ∀ (i : Fin 5) (M : Cube.InitialVertex 4), M.val i = false →
      ∑ j : Fin 5, Bmat i j * (if M.val j = false then g (Fin.removeNth j M.val) else 0) = 0 := by
    intro i M hMi
    obtain ⟨c, hci, hcnz, hceq⟩ := hker i
    have hv : ∀ k : Fin 5, k ≠ i → Matrix.vecMul c Cmat k = 0 := fun k hki ↦
      kernel_sing_eq_kc hci hceq k hki
    have hvi : Matrix.vecMul c Cmat i ≠ 0 := by
      intro h0; apply hcnz; apply hC_left_ker; funext k
      by_cases hki : k = i
      · subst hki; exact h0
      · exact hv k hki
    have hc_eq : ∀ j : Fin 5, c j = Matrix.vecMul c Cmat i * Bmat i j := by
      intro j
      have h1 : c j = Matrix.vecMul (Matrix.vecMul c Cmat) Bmat j := by
        rw [Matrix.vecMul_vecMul, hCB, Matrix.vecMul_one]
      rw [h1, Matrix.vecMul, dotProduct, Finset.sum_eq_single i]
      · intro k _ hki; simp [hv k hki]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hsum := hceq M hMi
    simp_rw [hc_eq, mul_assoc, ← Finset.mul_sum] at hsum
    exact (mul_eq_zero.mp hsum).resolve_left hvi
  have h1z2 : (1 + ζ ^ 2) ≠ 0 := by
    intro h0; have : ζ = 0 := by linear_combination hζ - h0
    rw [this] at hζ; norm_num at hζ
  have h1z : (1 + ζ) ≠ 0 := by
    intro h0; have : ζ ^ 2 = 0 := by linear_combination hζ - h0
    have : ζ = 0 := eq_zero_of_pow_eq_zero this
    rw [this] at hζ; norm_num at hζ
  have hz12 : (ζ ^ 2 + ζ) ≠ 0 := by
    intro h0; have : (1 : K) = 0 := by linear_combination hζ - h0
    exact one_ne_zero this
  have hq23 : g (pairV 2 3) = 0 := by
    have h := hBker 0 (pairInitK 3 4) (by decide)
    simp only [Fin.sum_univ_five, Bmat, zeroDiagMat, r, Fin.reduceEq, ite_true, ite_false, zero_mul,
      zero_add, show (pairInitK 3 4).val 1 = false by decide,
      show (pairInitK 3 4).val 2 = false by decide, show (pairInitK 3 4).val 3 = true by decide,
      show (pairInitK 3 4).val 4 = true by decide, Bool.true_eq_false,
      show (Fin.removeNth 1 (pairInitK 3 4).val : Vertex 4) = pairV 2 3 by decide,
      show (Fin.removeNth 2 (pairInitK 3 4).val : Vertex 4) = pairV 2 3 by decide,
      show ell 0 1 = 0 by decide, show ell 0 2 = 1 by decide] at h
    have hf : ((1 + ζ ^ 2) * a⁻¹) * g (pairV 2 3) = 0 := by linear_combination h
    exact (mul_eq_zero.mp hf).resolve_left (mul_ne_zero h1z2 (inv_ne_zero ha))
  have hq01 : g (pairV 0 1) = 0 := by
    have h := hBker 4 (pairInitK 0 1) (by decide)
    simp only [Fin.sum_univ_five, Bmat, zeroDiagMat, r, Fin.reduceEq, ite_true, ite_false, zero_mul,
      add_zero, show (pairInitK 0 1).val 0 = true by decide,
      show (pairInitK 0 1).val 1 = true by decide, show (pairInitK 0 1).val 2 = false by decide,
      show (pairInitK 0 1).val 3 = false by decide, Bool.true_eq_false,
      show (Fin.removeNth 2 (pairInitK 0 1).val : Vertex 4) = pairV 0 1 by decide,
      show (Fin.removeNth 3 (pairInitK 0 1).val : Vertex 4) = pairV 0 1 by decide,
      show ell 4 2 = 2 by decide, show ell 4 3 = 3 by decide] at h
    have hf : ((1 + ζ) * a⁻¹) * g (pairV 0 1) = 0 := by linear_combination h
    exact (mul_eq_zero.mp hf).resolve_left (mul_ne_zero h1z (inv_ne_zero ha))
  have hq03 : g (pairV 0 3) = 0 := by
    have h := hBker 1 (pairInitK 0 4) (by decide)
    simp only [Fin.sum_univ_five, Bmat, zeroDiagMat, r, Fin.reduceEq, ite_true, ite_false, zero_mul,
      add_zero, show (pairInitK 0 4).val 0 = true by decide,
      show (pairInitK 0 4).val 2 = false by decide, show (pairInitK 0 4).val 3 = false by decide,
      show (pairInitK 0 4).val 4 = true by decide, Bool.true_eq_false,
      show (Fin.removeNth 2 (pairInitK 0 4).val : Vertex 4) = pairV 0 3 by decide,
      show (Fin.removeNth 3 (pairInitK 0 4).val : Vertex 4) = pairV 0 3 by decide,
      show ell 1 2 = 1 by decide, show ell 1 3 = 2 by decide] at h
    have hf : ((ζ ^ 2 + ζ) * a⁻¹) * g (pairV 0 3) = 0 := by linear_combination h
    exact (mul_eq_zero.mp hf).resolve_left (mul_ne_zero hz12 (inv_ne_zero ha))
  have hq12 : g (pairV 1 2) = 0 := by
    have h := hBker 4 (pairInitK 1 2) (by decide)
    simp only [Fin.sum_univ_five, Bmat, zeroDiagMat, r, Fin.reduceEq, ite_true, ite_false,
      show (pairInitK 1 2).val 0 = false by decide,
      show (pairInitK 1 2).val 1 = true by decide,
      show (pairInitK 1 2).val 2 = true by decide,
      show (pairInitK 1 2).val 3 = false by decide,
      Bool.true_eq_false,
      show (Fin.removeNth 0 (pairInitK 1 2).val : Vertex 4) = pairV 0 1 by decide,
      show (Fin.removeNth 3 (pairInitK 1 2).val : Vertex 4) = pairV 1 2 by decide,
      show ell 4 0 = 0 by decide, show ell 4 3 = 3 by decide,
      hq01, zero_mul, mul_zero, zero_add, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero ha)
  have hq02 : g (pairV 0 2) = 0 := by
    have h := hBker 4 (pairInitK 0 2) (by decide)
    simp only [Fin.sum_univ_five, Bmat, zeroDiagMat, r, Fin.reduceEq, ite_true, ite_false,
      show (pairInitK 0 2).val 0 = true by decide,
      show (pairInitK 0 2).val 1 = false by decide,
      show (pairInitK 0 2).val 2 = true by decide,
      show (pairInitK 0 2).val 3 = false by decide,
      Bool.true_eq_false,
      show (Fin.removeNth 1 (pairInitK 0 2).val : Vertex 4) = pairV 0 1 by decide,
      show (Fin.removeNth 3 (pairInitK 0 2).val : Vertex 4) = pairV 0 2 by decide,
      show ell 4 1 = 1 by decide, show ell 4 3 = 3 by decide,
      hq01, zero_mul, mul_zero, zero_add, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero ha)
  have hq13 : g (pairV 1 3) = 0 := by
    have h := hBker 0 (pairInitK 1 4) (by decide)
    simp only [Fin.sum_univ_five, Bmat, zeroDiagMat, r, Fin.reduceEq, ite_true, ite_false, zero_mul,
      zero_add, show (pairInitK 1 4).val 1 = true by decide,
      show (pairInitK 1 4).val 2 = false by decide, show (pairInitK 1 4).val 3 = false by decide,
      show (pairInitK 1 4).val 4 = true by decide, Bool.true_eq_false,
      show (Fin.removeNth 2 (pairInitK 1 4).val : Vertex 4) = pairV 1 3 by decide,
      show (Fin.removeNth 3 (pairInitK 1 4).val : Vertex 4) = pairV 1 3 by decide,
      show ell 0 2 = 1 by decide, show ell 0 3 = 2 by decide] at h
    have hf : ((ζ ^ 2 + ζ) * a⁻¹) * g (pairV 1 3) = 0 := by linear_combination h
    exact (mul_eq_zero.mp hf).resolve_left (mul_ne_zero hz12 (inv_ne_zero ha))
  obtain ⟨ht0, ht3, ht1, ht2⟩ := triples_of_hasLeftKernelK hker
  have ht1' : g (lagW3 1) = 0 := by by_contra hne; exact hp1 (ht1 hne).1
  have ht2' : g (lagW3 2) = 0 := by by_contra hne; exact hp0 (ht2 hne).1
  refine ⟨ζ, hζ, hp0_eq, hp1_eq, hp2_eq, hp3_eq, fun v hv ↦ ?_, fun k ↦ ?_⟩
  · rcases weight_two_cases_kc v hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hq01
    · exact hq02
    · exact hq03
    · exact hq12
    · exact hq13
    · exact hq23
  · fin_cases k <;> assumption

private theorem det_fin4_kc (A : Matrix (Fin 4) (Fin 4) K) :
    A.det =
      A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
               A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) +
               A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1)) -
      A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) -
               A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
               A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)) +
      A 0 2 * (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) -
               A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
               A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) -
      A 0 3 * (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) -
               A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0) +
               A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show Fin.succ (2 : Fin 3) = 3 by decide, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 by decide, pow_zero, pow_succ, neg_one_mul, one_mul,
    Fin.succAbove_zero]
  simp only [show (1 : Fin 4).succAbove 0 = 0 by decide,
    show (1 : Fin 4).succAbove 1 = 2 by decide,
    show (1 : Fin 4).succAbove 2 = 3 by decide,
    show (2 : Fin 4).succAbove 0 = 0 by decide,
    show (2 : Fin 4).succAbove 1 = 1 by decide,
    show (2 : Fin 4).succAbove 2 = 3 by decide,
    show (3 : Fin 4).succAbove 0 = 0 by decide,
    show (3 : Fin 4).succAbove 1 = 1 by decide,
    show (3 : Fin 4).succAbove 2 = 2 by decide]
  ring

theorem not_three_nonzero_singletons_K {g : Vertex 4 → K} {a : K} (ha : a ≠ 0)
    (hsum : g (singV 0) + g (singV 1) + g (singV 2) + g (singV 3) = a)
    (hker : ∀ i : Fin 5, HasLeftKernelK g i) :
    ¬ ((g (singV 0) = 0 ∧ g (singV 1) ≠ 0 ∧ g (singV 2) ≠ 0 ∧ g (singV 3) ≠ 0) ∨
       (g (singV 0) ≠ 0 ∧ g (singV 1) = 0 ∧ g (singV 2) ≠ 0 ∧ g (singV 3) ≠ 0) ∨
       (g (singV 0) ≠ 0 ∧ g (singV 1) ≠ 0 ∧ g (singV 2) = 0 ∧ g (singV 3) ≠ 0) ∨
       (g (singV 0) ≠ 0 ∧ g (singV 1) ≠ 0 ∧ g (singV 2) ≠ 0 ∧ g (singV 3) = 0)) := by
  have hp0_case : ∀ {g' : Vertex 4 → K},
      g' (singV 0) + g' (singV 1) + g' (singV 2) + g' (singV 3) = a →
      (∀ i : Fin 5, HasLeftKernelK g' i) →
      g' (singV 0) = 0 → g' (singV 1) ≠ 0 → g' (singV 2) ≠ 0 → g' (singV 3) ≠ 0 → False := by
    intro g' hsum' hker' h0 h1 h2 h3
    have hd := det_four_eq_zero_of_hasLeftKernelK (hker' 0)
      ![singInit 1, singInit 2, singInit 3, singInit 4] (fun b ↦ by fin_cases b <;> decide)
    rw [det_fin4_kc] at hd
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (0 : Fin 5).succAbove 0 = 1 by decide, show (0 : Fin 5).succAbove 1 = 2 by decide,
      show (0 : Fin 5).succAbove 2 = 3 by decide, show (0 : Fin 5).succAbove 3 = 4 by decide,
      show (singInit 1).val 1 = true by decide, show (singInit 1).val 2 = false by decide,
      show (singInit 1).val 3 = false by decide, show (singInit 1).val 4 = false by decide,
      show (singInit 2).val 1 = false by decide, show (singInit 2).val 2 = true by decide,
      show (singInit 2).val 3 = false by decide, show (singInit 2).val 4 = false by decide,
      show (singInit 3).val 1 = false by decide, show (singInit 3).val 2 = false by decide,
      show (singInit 3).val 3 = true by decide, show (singInit 3).val 4 = false by decide,
      show (singInit 4).val 1 = false by decide, show (singInit 4).val 2 = false by decide,
      show (singInit 4).val 3 = false by decide, show (singInit 4).val 4 = true by decide,
      Bool.true_eq_false, ite_true, ite_false,
      show (Fin.removeNth 2 (singInit 1).val : Vertex 4) = singV 1 by decide,
      show (Fin.removeNth 3 (singInit 1).val : Vertex 4) = singV 1 by decide,
      show (Fin.removeNth 4 (singInit 1).val : Vertex 4) = singV 1 by decide,
      show (Fin.removeNth 1 (singInit 2).val : Vertex 4) = singV 1 by decide,
      show (Fin.removeNth 3 (singInit 2).val : Vertex 4) = singV 2 by decide,
      show (Fin.removeNth 4 (singInit 2).val : Vertex 4) = singV 2 by decide,
      show (Fin.removeNth 1 (singInit 3).val : Vertex 4) = singV 2 by decide,
      show (Fin.removeNth 2 (singInit 3).val : Vertex 4) = singV 2 by decide,
      show (Fin.removeNth 4 (singInit 3).val : Vertex 4) = singV 3 by decide,
      show (Fin.removeNth 1 (singInit 4).val : Vertex 4) = singV 3 by decide,
      show (Fin.removeNth 2 (singInit 4).val : Vertex 4) = singV 3 by decide,
      show (Fin.removeNth 3 (singInit 4).val : Vertex 4) = singV 3 by decide] at hd
    have hfac : g' (singV 1) * g' (singV 2) * g' (singV 3) * a = 0 := by
      linear_combination -hd - g' (singV 1) * g' (singV 2) * g' (singV 3) * (hsum' - h0)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) ha hfac
  have hp1_case : ∀ {g' : Vertex 4 → K},
      (∀ i : Fin 5, HasLeftKernelK g' i) →
      g' (singV 0) ≠ 0 → g' (singV 1) = 0 → g' (singV 2) ≠ 0 → g' (singV 3) ≠ 0 → False := by
    intro g' hker' h0 h1 h2 h3
    have hd := det_four_eq_zero_of_hasLeftKernelK (hker' 2)
      ![singInit 0, singInit 1, singInit 3, singInit 4] (fun b ↦ by fin_cases b <;> decide)
    rw [det_fin4_kc] at hd
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (2 : Fin 5).succAbove 0 = 0 by decide, show (2 : Fin 5).succAbove 1 = 1 by decide,
      show (2 : Fin 5).succAbove 2 = 3 by decide, show (2 : Fin 5).succAbove 3 = 4 by decide,
      show (singInit 0).val 0 = true by decide, show (singInit 0).val 1 = false by decide,
      show (singInit 0).val 3 = false by decide, show (singInit 0).val 4 = false by decide,
      show (singInit 1).val 0 = false by decide, show (singInit 1).val 1 = true by decide,
      show (singInit 1).val 3 = false by decide, show (singInit 1).val 4 = false by decide,
      show (singInit 3).val 0 = false by decide, show (singInit 3).val 1 = false by decide,
      show (singInit 3).val 3 = true by decide, show (singInit 3).val 4 = false by decide,
      show (singInit 4).val 0 = false by decide, show (singInit 4).val 1 = false by decide,
      show (singInit 4).val 3 = false by decide, show (singInit 4).val 4 = true by decide,
      Bool.true_eq_false, ite_true, ite_false,
      show (Fin.removeNth 1 (singInit 0).val : Vertex 4) = singV 0 by decide,
      show (Fin.removeNth 3 (singInit 0).val : Vertex 4) = singV 0 by decide,
      show (Fin.removeNth 4 (singInit 0).val : Vertex 4) = singV 0 by decide,
      show (Fin.removeNth 0 (singInit 1).val : Vertex 4) = singV 0 by decide,
      show (Fin.removeNth 3 (singInit 1).val : Vertex 4) = singV 1 by decide,
      show (Fin.removeNth 4 (singInit 1).val : Vertex 4) = singV 1 by decide,
      show (Fin.removeNth 0 (singInit 3).val : Vertex 4) = singV 2 by decide,
      show (Fin.removeNth 1 (singInit 3).val : Vertex 4) = singV 2 by decide,
      show (Fin.removeNth 4 (singInit 3).val : Vertex 4) = singV 3 by decide,
      show (Fin.removeNth 0 (singInit 4).val : Vertex 4) = singV 3 by decide,
      show (Fin.removeNth 1 (singInit 4).val : Vertex 4) = singV 3 by decide,
      show (Fin.removeNth 3 (singInit 4).val : Vertex 4) = singV 3 by decide, h1] at hd
    have hfac : g' (singV 0) ^ 2 * g' (singV 2) * g' (singV 3) = 0 := by linear_combination -hd
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h0) h2) h3 hfac
  have hsum_rev : (g ∘ revVertex) (singV 0) + (g ∘ revVertex) (singV 1) +
      (g ∘ revVertex) (singV 2) + (g ∘ revVertex) (singV 3) = a := by
    simp only [Function.comp_def, revVertex_singV,
      show (0 : Fin 4).rev = 3 by rfl, show (1 : Fin 4).rev = 2 by rfl,
      show (2 : Fin 4).rev = 1 by rfl, show (3 : Fin 4).rev = 0 by rfl]
    linear_combination hsum
  rintro (⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩)
  · exact hp0_case hsum hker h0 h1 h2 h3
  · exact hp1_case hker h0 h1 h2 h3
  · exact hp1_case (hasLeftKernelK_rev hker)
      (by simpa [Function.comp_def, revVertex_singV] using h3)
      (by simpa [Function.comp_def, revVertex_singV] using h2)
      (by simpa [Function.comp_def, revVertex_singV] using h1)
      (by simpa [Function.comp_def, revVertex_singV] using h0)
  · exact hp0_case hsum_rev (hasLeftKernelK_rev hker)
      (by simpa [Function.comp_def, revVertex_singV] using h3)
      (by simpa [Function.comp_def, revVertex_singV] using h2)
      (by simpa [Function.comp_def, revVertex_singV] using h1)
      (by simpa [Function.comp_def, revVertex_singV] using h0)

private theorem two_sing_01_kc {g : Vertex 4 → K} {a c d : K} (ha : a ≠ 0)
    (hsum1 : g (singV 0) + g (singV 1) + g (singV 2) + g (singV 3) = a)
    (hsum2 : g (pairV 0 1) + g (pairV 0 2) + g (pairV 0 3) +
      g (pairV 1 2) + g (pairV 1 3) + g (pairV 2 3) = c)
    (hsum3 : g (lagW3 0) + g (lagW3 1) + g (lagW3 2) + g (lagW3 3) = d)
    (hker : ∀ i : Fin 5, HasLeftKernelK g i)
    (hp0 : g (singV 0) ≠ 0) (hp1 : g (singV 1) ≠ 0)
    (hp2 : g (singV 2) = 0) (hp3 : g (singV 3) = 0) :
    IsTwoSingletonGrad a c d g := by
  obtain ⟨ht0, ht3, ht1, ht2⟩ := triples_of_hasLeftKernelK hker
  have ht1' : g (lagW3 1) = 0 := by by_contra hne; exact hp1 (ht1 hne).1
  have ht2' : g (lagW3 2) = 0 := by by_contra hne; exact hp0 (ht2 hne).1
  have hd0 : d = 0 := by linear_combination -hsum3 + ht0 + ht1' + ht2' + ht3
  have huv : g (singV 0) + g (singV 1) = a := by linear_combination hsum1 - hp2 - hp3
  have hq02_12 : g (pairV 0 2) = 0 ∧ g (pairV 1 2) = 0 := by
    obtain ⟨k, hk4, hknz, hkeq⟩ := hker 4
    have hs0 := kernel_sing_eq_kc hk4 hkeq 0 (by decide)
    have hs1 := kernel_sing_eq_kc hk4 hkeq 1 (by decide)
    have hs2 := kernel_sing_eq_kc hk4 hkeq 2 (by decide)
    simp only [Fin.sum_univ_five, hk4, zero_mul, add_zero, zeroDiagMat, Fin.reduceEq,
      ite_true, ite_false, zero_add,
      show ell 1 0 = 0 by decide, show ell 2 0 = 0 by decide, show ell 3 0 = 0 by decide,
      show ell 0 1 = 0 by decide, show ell 2 1 = 1 by decide, show ell 3 1 = 1 by decide,
      show ell 0 2 = 1 by decide, show ell 1 2 = 1 by decide, show ell 3 2 = 2 by decide,
      hp2, mul_zero] at hs0 hs1 hs2
    have h01 : k 0 + k 1 = 0 := (mul_eq_zero.mp (by linear_combination hs2)).resolve_right hp1
    have h123 : k 1 + k 2 + k 3 = 0 := (mul_eq_zero.mp (by linear_combination hs0)).resolve_right hp0
    have hk0 : k 0 = 0 := by
      have h : k 0 * a = 0 := by
        linear_combination hs1 - g (singV 1) * (h123 - h01) - k 0 * huv
      exact (mul_eq_zero.mp h).resolve_right ha
    have hk1 : k 1 = 0 := by linear_combination h01 - hk0
    have hk23 : k 2 + k 3 = 0 := by linear_combination h123 - hk1
    have hk3nz : k 3 ≠ 0 := by
      intro h3; have h2 : k 2 = 0 := by linear_combination hk23 - h3
      apply hknz; funext j; fin_cases j <;> assumption
    have hp02 := hkeq (pairInitK 0 2) (by decide)
    have hp12 := hkeq (pairInitK 1 2) (by decide)
    simp only [Fin.sum_univ_five, hk0, hk1, hk4, zero_mul, zero_add, add_zero,
      show (pairInitK 0 2).val 2 = true by decide, show (pairInitK 0 2).val 3 = false by decide,
      show (pairInitK 1 2).val 2 = true by decide, show (pairInitK 1 2).val 3 = false by decide,
      Bool.true_eq_false, ite_true, ite_false, mul_zero,
      show (Fin.removeNth 3 (pairInitK 0 2).val : Vertex 4) = pairV 0 2 by decide,
      show (Fin.removeNth 3 (pairInitK 1 2).val : Vertex 4) = pairV 1 2 by decide] at hp02 hp12
    exact ⟨(mul_eq_zero.mp hp02).resolve_left hk3nz, (mul_eq_zero.mp hp12).resolve_left hk3nz⟩
  have hq03_13 : g (pairV 0 3) = 0 ∧ g (pairV 1 3) = 0 := by
    obtain ⟨k, hk3, hknz, hkeq⟩ := hker 3
    have hs0 := kernel_sing_eq_kc hk3 hkeq 0 (by decide)
    have hs1 := kernel_sing_eq_kc hk3 hkeq 1 (by decide)
    have hs2 := kernel_sing_eq_kc hk3 hkeq 2 (by decide)
    simp only [Fin.sum_univ_five, hk3, zero_mul, add_zero, zeroDiagMat, Fin.reduceEq,
      ite_true, ite_false, zero_add,
      show ell 1 0 = 0 by decide, show ell 2 0 = 0 by decide, show ell 4 0 = 0 by decide,
      show ell 0 1 = 0 by decide, show ell 2 1 = 1 by decide, show ell 4 1 = 1 by decide,
      show ell 0 2 = 1 by decide, show ell 1 2 = 1 by decide, show ell 4 2 = 2 by decide,
      hp2, mul_zero] at hs0 hs1 hs2
    have h01 : k 0 + k 1 = 0 := (mul_eq_zero.mp (by linear_combination hs2)).resolve_right hp1
    have h124 : k 1 + k 2 + k 4 = 0 := (mul_eq_zero.mp (by linear_combination hs0)).resolve_right hp0
    have hk0 : k 0 = 0 := by
      have h : k 0 * a = 0 := by
        linear_combination hs1 - g (singV 1) * (h124 - h01) - k 0 * huv
      exact (mul_eq_zero.mp h).resolve_right ha
    have hk1 : k 1 = 0 := by linear_combination h01 - hk0
    have hk24 : k 2 + k 4 = 0 := by linear_combination h124 - hk1
    have hk2nz : k 2 ≠ 0 := by
      intro h2; have h4 : k 4 = 0 := by linear_combination hk24 - h2
      apply hknz; funext j; fin_cases j <;> assumption
    have hp04 := hkeq (pairInitK 0 4) (by decide)
    have hp14 := hkeq (pairInitK 1 4) (by decide)
    simp only [Fin.sum_univ_five, hk0, hk1, hk3, zero_mul, zero_add, add_zero,
      show (pairInitK 0 4).val 2 = false by decide, show (pairInitK 0 4).val 4 = true by decide,
      show (pairInitK 1 4).val 2 = false by decide, show (pairInitK 1 4).val 4 = true by decide,
      Bool.true_eq_false, ite_true, ite_false, mul_zero,
      show (Fin.removeNth 2 (pairInitK 0 4).val : Vertex 4) = pairV 0 3 by decide,
      show (Fin.removeNth 2 (pairInitK 1 4).val : Vertex 4) = pairV 1 3 by decide] at hp04 hp14
    exact ⟨(mul_eq_zero.mp hp04).resolve_left hk2nz, (mul_eq_zero.mp hp14).resolve_left hk2nz⟩
  have hq23 : g (pairV 2 3) = 0 := by
    have hd := det_four_eq_zero_of_hasLeftKernelK (hker 0)
      ![singInit 2, pairInitK 3 4, pairInitK 2 4, pairInitK 2 3] (fun b ↦ by fin_cases b <;> decide)
    rw [det_fin4_kc] at hd
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (0 : Fin 5).succAbove 0 = 1 by decide, show (0 : Fin 5).succAbove 1 = 2 by decide,
      show (0 : Fin 5).succAbove 2 = 3 by decide, show (0 : Fin 5).succAbove 3 = 4 by decide,
      show (singInit 2).val 1 = false by decide, show (singInit 2).val 2 = true by decide,
      show (singInit 2).val 3 = false by decide, show (singInit 2).val 4 = false by decide,
      show (pairInitK 3 4).val 1 = false by decide, show (pairInitK 3 4).val 2 = false by decide,
      show (pairInitK 3 4).val 3 = true by decide, show (pairInitK 3 4).val 4 = true by decide,
      show (pairInitK 2 4).val 1 = false by decide, show (pairInitK 2 4).val 2 = true by decide,
      show (pairInitK 2 4).val 3 = false by decide, show (pairInitK 2 4).val 4 = true by decide,
      show (pairInitK 2 3).val 1 = false by decide, show (pairInitK 2 3).val 2 = true by decide,
      show (pairInitK 2 3).val 3 = true by decide, show (pairInitK 2 3).val 4 = false by decide,
      Bool.true_eq_false, ite_true, ite_false,
      show (Fin.removeNth 1 (singInit 2).val : Vertex 4) = singV 1 by decide,
      show (Fin.removeNth 3 (singInit 2).val : Vertex 4) = singV 2 by decide,
      show (Fin.removeNth 4 (singInit 2).val : Vertex 4) = singV 2 by decide,
      show (Fin.removeNth 1 (pairInitK 3 4).val : Vertex 4) = pairV 2 3 by decide,
      show (Fin.removeNth 2 (pairInitK 3 4).val : Vertex 4) = pairV 2 3 by decide,
      show (Fin.removeNth 1 (pairInitK 2 4).val : Vertex 4) = pairV 1 3 by decide,
      show (Fin.removeNth 3 (pairInitK 2 4).val : Vertex 4) = pairV 2 3 by decide,
      show (Fin.removeNth 1 (pairInitK 2 3).val : Vertex 4) = pairV 1 2 by decide,
      show (Fin.removeNth 4 (pairInitK 2 3).val : Vertex 4) = pairV 2 3 by decide,
      hp2, hq02_12.2, hq03_13.2] at hd
    have hfac : g (singV 1) * g (pairV 2 3) ^ 3 = 0 := by linear_combination hd
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hfac).resolve_left hp1)
  have hq01 : g (pairV 0 1) = c := by
    linear_combination hsum2 - hq02_12.1 - hq03_13.1 - hq02_12.2 - hq03_13.2 - hq23
  refine ⟨0, 1, by decide, hp0, hp1, huv, fun k hk0 hk1 ↦ ?_, fun v hv ↦ ?_, fun k ↦ ?_, hd0⟩
  · fin_cases k
    · exact absurd rfl hk0
    · exact absurd rfl hk1
    · exact hp2
    · exact hp3
  · rcases weight_two_cases_kc v hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hq01, hq02_12.1, hq03_13.1, hq02_12.2, hq03_13.2, hq23,
        show pairV 0 2 ≠ pairV 0 1 by decide, show pairV 0 3 ≠ pairV 0 1 by decide,
        show pairV 1 2 ≠ pairV 0 1 by decide, show pairV 1 3 ≠ pairV 0 1 by decide,
        show pairV 2 3 ≠ pairV 0 1 by decide]
  · fin_cases k <;> assumption

private theorem two_sing_02_kc {g : Vertex 4 → K} {a c d : K}
    (hsum1 : g (singV 0) + g (singV 1) + g (singV 2) + g (singV 3) = a)
    (hsum2 : g (pairV 0 1) + g (pairV 0 2) + g (pairV 0 3) +
      g (pairV 1 2) + g (pairV 1 3) + g (pairV 2 3) = c)
    (hsum3 : g (lagW3 0) + g (lagW3 1) + g (lagW3 2) + g (lagW3 3) = d)
    (hker : ∀ i : Fin 5, HasLeftKernelK g i)
    (hp0 : g (singV 0) ≠ 0) (hp1 : g (singV 1) = 0)
    (hp2 : g (singV 2) ≠ 0) (hp3 : g (singV 3) = 0) :
    IsTwoSingletonGrad a c d g := by
  obtain ⟨ht0, ht3, ht1, ht2⟩ := triples_of_hasLeftKernelK hker
  have ht1' : g (lagW3 1) = 0 := by by_contra hne; exact hp2 (ht1 hne).2.1
  have ht2' : g (lagW3 2) = 0 := by by_contra hne; exact hp0 (ht2 hne).1
  have hd0 : d = 0 := by linear_combination -hsum3 + ht0 + ht1' + ht2' + ht3
  have huv : g (singV 0) + g (singV 2) = a := by linear_combination hsum1 - hp1 - hp3
  have hq03_23 : g (pairV 0 3) = 0 ∧ g (pairV 2 3) = 0 := by
    obtain ⟨k, hk1, hknz, hkeq⟩ := hker 1
    have hs0 := kernel_sing_eq_kc hk1 hkeq 0 (by decide)
    have hs2 := kernel_sing_eq_kc hk1 hkeq 2 (by decide)
    have hs3 := kernel_sing_eq_kc hk1 hkeq 3 (by decide)
    simp only [Fin.sum_univ_five, hk1, zero_mul, add_zero, zeroDiagMat, Fin.reduceEq,
      ite_true, ite_false, zero_add,
      show ell 2 0 = 0 by decide, show ell 3 0 = 0 by decide, show ell 4 0 = 0 by decide,
      show ell 0 2 = 1 by decide, show ell 3 2 = 2 by decide, show ell 4 2 = 2 by decide,
      show ell 0 3 = 2 by decide, show ell 2 3 = 2 by decide, show ell 4 3 = 3 by decide,
      hp1, hp3, mul_zero] at hs0 hs2 hs3
    have h34 : k 3 + k 4 = 0 := (mul_eq_zero.mp (by linear_combination hs2)).resolve_right hp2
    have h234 : k 2 + k 3 + k 4 = 0 := (mul_eq_zero.mp (by linear_combination hs0)).resolve_right hp0
    have hk2 : k 2 = 0 := by linear_combination h234 - h34
    have hk0 : k 0 = 0 := by
      rw [hk2, zero_mul, add_zero] at hs3
      exact (mul_eq_zero.mp hs3).resolve_right hp2
    have hk3nz : k 3 ≠ 0 := by
      intro h3; have h4 : k 4 = 0 := by linear_combination h34 - h3
      apply hknz; funext j; fin_cases j <;> assumption
    have hp04 := hkeq (pairInitK 0 4) (by decide)
    have hp24 := hkeq (pairInitK 2 4) (by decide)
    simp only [Fin.sum_univ_five, hk0, hk1, hk2, zero_mul, zero_add, add_zero,
      show (pairInitK 0 4).val 3 = false by decide, show (pairInitK 0 4).val 4 = true by decide,
      show (pairInitK 2 4).val 3 = false by decide, show (pairInitK 2 4).val 4 = true by decide,
      Bool.true_eq_false, ite_true, ite_false, mul_zero,
      show (Fin.removeNth 3 (pairInitK 0 4).val : Vertex 4) = pairV 0 3 by decide,
      show (Fin.removeNth 3 (pairInitK 2 4).val : Vertex 4) = pairV 2 3 by decide] at hp04 hp24
    exact ⟨(mul_eq_zero.mp hp04).resolve_left hk3nz, (mul_eq_zero.mp hp24).resolve_left hk3nz⟩
  have hq13 : g (pairV 1 3) = 0 := by
    obtain ⟨k, hk2, hknz, hkeq⟩ := hker 2
    have hs0 := kernel_sing_eq_kc hk2 hkeq 0 (by decide)
    have hs1 := kernel_sing_eq_kc hk2 hkeq 1 (by decide)
    have hs3 := kernel_sing_eq_kc hk2 hkeq 3 (by decide)
    simp only [Fin.sum_univ_five, hk2, zero_mul, add_zero, zeroDiagMat, Fin.reduceEq,
      ite_true, ite_false, zero_add,
      show ell 1 0 = 0 by decide, show ell 3 0 = 0 by decide, show ell 4 0 = 0 by decide,
      show ell 0 1 = 0 by decide, show ell 3 1 = 1 by decide, show ell 4 1 = 1 by decide,
      show ell 0 3 = 2 by decide, show ell 1 3 = 2 by decide, show ell 4 3 = 3 by decide,
      hp1, hp3, mul_zero] at hs0 hs1 hs3
    have hk0 : k 0 = 0 := (mul_eq_zero.mp hs1).resolve_right hp0
    have hk1 : k 1 = 0 := by
      rw [hk0, zero_mul, zero_add] at hs3
      exact (mul_eq_zero.mp hs3).resolve_right hp2
    have h34 : k 3 + k 4 = 0 := by
      rw [hk1, zero_mul, zero_add] at hs0
      exact (mul_eq_zero.mp (by linear_combination hs0)).resolve_right hp0
    have hk3nz : k 3 ≠ 0 := by
      intro h3; have h4 : k 4 = 0 := by linear_combination h34 - h3
      apply hknz; funext j; fin_cases j <;> assumption
    have hp14 := hkeq (pairInitK 1 4) (by decide)
    simp only [Fin.sum_univ_five, hk0, hk1, hk2, zero_mul, zero_add, add_zero,
      show (pairInitK 1 4).val 3 = false by decide, show (pairInitK 1 4).val 4 = true by decide,
      Bool.true_eq_false, ite_true, ite_false, mul_zero,
      show (Fin.removeNth 3 (pairInitK 1 4).val : Vertex 4) = pairV 1 3 by decide] at hp14
    exact (mul_eq_zero.mp hp14).resolve_left hk3nz
  have hq01 : g (pairV 0 1) = 0 := by
    obtain ⟨k, hk3, hknz, hkeq⟩ := hker 3
    have hs0 := kernel_sing_eq_kc hk3 hkeq 0 (by decide)
    have hs1 := kernel_sing_eq_kc hk3 hkeq 1 (by decide)
    have hs2 := kernel_sing_eq_kc hk3 hkeq 2 (by decide)
    simp only [Fin.sum_univ_five, hk3, zero_mul, add_zero, zeroDiagMat, Fin.reduceEq,
      ite_true, ite_false, zero_add,
      show ell 1 0 = 0 by decide, show ell 2 0 = 0 by decide, show ell 4 0 = 0 by decide,
      show ell 0 1 = 0 by decide, show ell 2 1 = 1 by decide, show ell 4 1 = 1 by decide,
      show ell 0 2 = 1 by decide, show ell 1 2 = 1 by decide, show ell 4 2 = 2 by decide,
      hp1, mul_zero] at hs0 hs1 hs2
    have hk0 : k 0 = 0 := (mul_eq_zero.mp hs1).resolve_right hp0
    have hk4 : k 4 = 0 := (mul_eq_zero.mp hs2).resolve_right hp2
    have h12 : k 1 + k 2 = 0 := by
      rw [hk4, zero_mul, add_zero] at hs0
      exact (mul_eq_zero.mp (by linear_combination hs0)).resolve_right hp0
    have hk2nz : k 2 ≠ 0 := by
      intro h2; have h1 : k 1 = 0 := by linear_combination h12 - h2
      apply hknz; funext j; fin_cases j <;> assumption
    have hp01 := hkeq (pairInitK 0 1) (by decide)
    simp only [Fin.sum_univ_five, hk0, hk3, hk4, zero_mul, zero_add, add_zero,
      show (pairInitK 0 1).val 1 = true by decide, show (pairInitK 0 1).val 2 = false by decide,
      Bool.true_eq_false, ite_true, ite_false, mul_zero,
      show (Fin.removeNth 2 (pairInitK 0 1).val : Vertex 4) = pairV 0 1 by decide] at hp01
    exact (mul_eq_zero.mp hp01).resolve_left hk2nz
  have hq12 : g (pairV 1 2) = 0 := by
    obtain ⟨k, hk4, hknz, hkeq⟩ := hker 4
    have hs0 := kernel_sing_eq_kc hk4 hkeq 0 (by decide)
    have hs1 := kernel_sing_eq_kc hk4 hkeq 1 (by decide)
    have hs2 := kernel_sing_eq_kc hk4 hkeq 2 (by decide)
    simp only [Fin.sum_univ_five, hk4, zero_mul, add_zero, zeroDiagMat, Fin.reduceEq,
      ite_true, ite_false, zero_add,
      show ell 1 0 = 0 by decide, show ell 2 0 = 0 by decide, show ell 3 0 = 0 by decide,
      show ell 0 1 = 0 by decide, show ell 2 1 = 1 by decide, show ell 3 1 = 1 by decide,
      show ell 0 2 = 1 by decide, show ell 1 2 = 1 by decide, show ell 3 2 = 2 by decide,
      hp1, mul_zero] at hs0 hs1 hs2
    have hk0 : k 0 = 0 := (mul_eq_zero.mp hs1).resolve_right hp0
    have hk3 : k 3 = 0 := (mul_eq_zero.mp hs2).resolve_right hp2
    have h12 : k 1 + k 2 = 0 := by
      rw [hk3, zero_mul, add_zero] at hs0
      exact (mul_eq_zero.mp (by linear_combination hs0)).resolve_right hp0
    have hk2nz : k 2 ≠ 0 := by
      intro h2; have h1 : k 1 = 0 := by linear_combination h12 - h2
      apply hknz; funext j; fin_cases j <;> assumption
    have hp13 := hkeq (pairInitK 1 3) (by decide)
    simp only [Fin.sum_univ_five, hk0, hk3, hk4, zero_mul, zero_add, add_zero,
      show (pairInitK 1 3).val 1 = true by decide, show (pairInitK 1 3).val 2 = false by decide,
      Bool.true_eq_false, ite_true, ite_false, mul_zero,
      show (Fin.removeNth 2 (pairInitK 1 3).val : Vertex 4) = pairV 1 2 by decide] at hp13
    exact (mul_eq_zero.mp hp13).resolve_left hk2nz
  have hq02 : g (pairV 0 2) = c := by
    linear_combination hsum2 - hq01 - hq03_23.1 - hq12 - hq13 - hq03_23.2
  refine ⟨0, 2, by decide, hp0, hp2, huv, fun k hk0 hk2 ↦ ?_, fun v hv ↦ ?_, fun k ↦ ?_, hd0⟩
  · fin_cases k
    · exact absurd rfl hk0
    · exact hp1
    · exact absurd rfl hk2
    · exact hp3
  · rcases weight_two_cases_kc v hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hq01, hq02, hq03_23.1, hq12, hq13, hq03_23.2,
        show pairV 0 1 ≠ pairV 0 2 by decide, show pairV 0 3 ≠ pairV 0 2 by decide,
        show pairV 1 2 ≠ pairV 0 2 by decide, show pairV 1 3 ≠ pairV 0 2 by decide,
        show pairV 2 3 ≠ pairV 0 2 by decide]
  · fin_cases k <;> assumption

private theorem two_sing_03_kc {g : Vertex 4 → K} {a c d : K}
    (hsum1 : g (singV 0) + g (singV 1) + g (singV 2) + g (singV 3) = a)
    (hsum2 : g (pairV 0 1) + g (pairV 0 2) + g (pairV 0 3) +
      g (pairV 1 2) + g (pairV 1 3) + g (pairV 2 3) = c)
    (hsum3 : g (lagW3 0) + g (lagW3 1) + g (lagW3 2) + g (lagW3 3) = d)
    (hker : ∀ i : Fin 5, HasLeftKernelK g i)
    (hp0 : g (singV 0) ≠ 0) (hp1 : g (singV 1) = 0)
    (hp2 : g (singV 2) = 0) (hp3 : g (singV 3) ≠ 0) :
    IsTwoSingletonGrad a c d g := by
  obtain ⟨ht0, ht3, ht1, ht2⟩ := triples_of_hasLeftKernelK hker
  have ht1' : g (lagW3 1) = 0 := by by_contra hne; exact hp3 (ht1 hne).2.2
  have ht2' : g (lagW3 2) = 0 := by by_contra hne; exact hp0 (ht2 hne).1
  have hd0 : d = 0 := by linear_combination -hsum3 + ht0 + ht1' + ht2' + ht3
  have huv : g (singV 0) + g (singV 3) = a := by linear_combination hsum1 - hp1 - hp2
  have hq02_23 : g (pairV 0 2) = 0 ∧ g (pairV 2 3) = 0 := by
    obtain ⟨k, hk1, hknz, hkeq⟩ := hker 1
    have hs0 := kernel_sing_eq_kc hk1 hkeq 0 (by decide)
    have hs3 := kernel_sing_eq_kc hk1 hkeq 3 (by decide)
    have hs4 := kernel_sing_eq_kc hk1 hkeq 4 (by decide)
    simp only [Fin.sum_univ_five, hk1, zero_mul, add_zero, zeroDiagMat, Fin.reduceEq, ite_true,
      ite_false, zero_add, show ell 2 0 = 0 by decide, show ell 3 0 = 0 by decide,
      show ell 4 0 = 0 by decide, show ell 0 3 = 2 by decide, show ell 2 3 = 2 by decide,
      show ell 4 3 = 3 by decide, show ell 0 4 = 3 by decide, show ell 2 4 = 3 by decide,
      show ell 3 4 = 3 by decide, hp2, mul_zero] at hs0 hs3 hs4
    have hk4 : k 4 = 0 := (mul_eq_zero.mp hs3).resolve_right hp3
    have h23 : k 2 + k 3 = 0 := by
      rw [hk4, zero_mul, add_zero] at hs0
      exact (mul_eq_zero.mp (by linear_combination hs0)).resolve_right hp0
    have hk0 : k 0 = 0 := by
      have h : (k 0 + (k 2 + k 3)) * g (singV 3) = 0 := by linear_combination hs4
      rw [h23, add_zero] at h
      exact (mul_eq_zero.mp h).resolve_right hp3
    have hk3nz : k 3 ≠ 0 := by
      intro h3; have h2 : k 2 = 0 := by linear_combination h23 - h3
      apply hknz; funext j; fin_cases j <;> assumption
    have hp02 := hkeq (pairInitK 0 2) (by decide)
    have hp24 := hkeq (pairInitK 2 4) (by decide)
    simp only [Fin.sum_univ_five, hk0, hk1, hk4, zero_mul, zero_add, add_zero,
      show (pairInitK 0 2).val 2 = true by decide, show (pairInitK 0 2).val 3 = false by decide,
      show (pairInitK 2 4).val 2 = true by decide, show (pairInitK 2 4).val 3 = false by decide,
      Bool.true_eq_false, ite_true, ite_false, mul_zero,
      show (Fin.removeNth 3 (pairInitK 0 2).val : Vertex 4) = pairV 0 2 by decide,
      show (Fin.removeNth 3 (pairInitK 2 4).val : Vertex 4) = pairV 2 3 by decide] at hp02 hp24
    exact ⟨(mul_eq_zero.mp hp02).resolve_left hk3nz, (mul_eq_zero.mp hp24).resolve_left hk3nz⟩
  have hq01_13 : g (pairV 0 1) = 0 ∧ g (pairV 1 3) = 0 := by
    obtain ⟨k, hk2, hknz, hkeq⟩ := hker 2
    have hs0 := kernel_sing_eq_kc hk2 hkeq 0 (by decide)
    have hs1 := kernel_sing_eq_kc hk2 hkeq 1 (by decide)
    have hs3 := kernel_sing_eq_kc hk2 hkeq 3 (by decide)
    simp only [Fin.sum_univ_five, hk2, zero_mul, add_zero, zeroDiagMat, Fin.reduceEq,
      ite_true, ite_false, zero_add,
      show ell 1 0 = 0 by decide, show ell 3 0 = 0 by decide, show ell 4 0 = 0 by decide,
      show ell 0 1 = 0 by decide, show ell 3 1 = 1 by decide, show ell 4 1 = 1 by decide,
      show ell 0 3 = 2 by decide, show ell 1 3 = 2 by decide, show ell 4 3 = 3 by decide,
      hp1, hp2, mul_zero] at hs0 hs1 hs3
    have hk0 : k 0 = 0 := (mul_eq_zero.mp hs1).resolve_right hp0
    have hk4 : k 4 = 0 := (mul_eq_zero.mp hs3).resolve_right hp3
    have h13 : k 1 + k 3 = 0 := by
      rw [hk4, zero_mul, add_zero] at hs0
      exact (mul_eq_zero.mp (by linear_combination hs0)).resolve_right hp0
    have hk3nz : k 3 ≠ 0 := by
      intro h3; have h1 : k 1 = 0 := by linear_combination h13 - h3
      apply hknz; funext j; fin_cases j <;> assumption
    have hp01 := hkeq (pairInitK 0 1) (by decide)
    have hp14 := hkeq (pairInitK 1 4) (by decide)
    simp only [Fin.sum_univ_five, hk0, hk2, hk4, zero_mul, zero_add, add_zero,
      show (pairInitK 0 1).val 1 = true by decide, show (pairInitK 0 1).val 3 = false by decide,
      show (pairInitK 1 4).val 1 = true by decide, show (pairInitK 1 4).val 3 = false by decide,
      Bool.true_eq_false, ite_true, ite_false, mul_zero,
      show (Fin.removeNth 3 (pairInitK 0 1).val : Vertex 4) = pairV 0 1 by decide,
      show (Fin.removeNth 3 (pairInitK 1 4).val : Vertex 4) = pairV 1 3 by decide] at hp01 hp14
    exact ⟨(mul_eq_zero.mp hp01).resolve_left hk3nz, (mul_eq_zero.mp hp14).resolve_left hk3nz⟩
  have hq12 : g (pairV 1 2) = 0 := by
    have hd := det_four_eq_zero_of_hasLeftKernelK (hker 0)
      ![singInit 3, pairInitK 2 3, pairInitK 1 3, pairInitK 1 2] (fun b ↦ by fin_cases b <;> decide)
    rw [det_fin4_kc] at hd
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (0 : Fin 5).succAbove 0 = 1 by decide, show (0 : Fin 5).succAbove 1 = 2 by decide,
      show (0 : Fin 5).succAbove 2 = 3 by decide, show (0 : Fin 5).succAbove 3 = 4 by decide,
      show (singInit 3).val 1 = false by decide, show (singInit 3).val 2 = false by decide,
      show (singInit 3).val 3 = true by decide, show (singInit 3).val 4 = false by decide,
      show (pairInitK 2 3).val 1 = false by decide, show (pairInitK 2 3).val 2 = true by decide,
      show (pairInitK 2 3).val 3 = true by decide, show (pairInitK 2 3).val 4 = false by decide,
      show (pairInitK 1 3).val 1 = true by decide, show (pairInitK 1 3).val 2 = false by decide,
      show (pairInitK 1 3).val 3 = true by decide, show (pairInitK 1 3).val 4 = false by decide,
      show (pairInitK 1 2).val 1 = true by decide, show (pairInitK 1 2).val 2 = true by decide,
      show (pairInitK 1 2).val 3 = false by decide, show (pairInitK 1 2).val 4 = false by decide,
      Bool.true_eq_false, ite_true, ite_false,
      show (Fin.removeNth 1 (singInit 3).val : Vertex 4) = singV 2 by decide,
      show (Fin.removeNth 2 (singInit 3).val : Vertex 4) = singV 2 by decide,
      show (Fin.removeNth 4 (singInit 3).val : Vertex 4) = singV 3 by decide,
      show (Fin.removeNth 1 (pairInitK 2 3).val : Vertex 4) = pairV 1 2 by decide,
      show (Fin.removeNth 4 (pairInitK 2 3).val : Vertex 4) = pairV 2 3 by decide,
      show (Fin.removeNth 2 (pairInitK 1 3).val : Vertex 4) = pairV 1 2 by decide,
      show (Fin.removeNth 4 (pairInitK 1 3).val : Vertex 4) = pairV 1 3 by decide,
      show (Fin.removeNth 3 (pairInitK 1 2).val : Vertex 4) = pairV 1 2 by decide,
      show (Fin.removeNth 4 (pairInitK 1 2).val : Vertex 4) = pairV 1 2 by decide,
      hp2, hq02_23.2, hq01_13.2] at hd
    have hfac : g (singV 3) * g (pairV 1 2) ^ 3 = 0 := by linear_combination -hd
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hfac).resolve_left hp3)
  have hq03 : g (pairV 0 3) = c := by
    linear_combination hsum2 - hq01_13.1 - hq02_23.1 - hq12 - hq01_13.2 - hq02_23.2
  refine ⟨0, 3, by decide, hp0, hp3, huv, fun k hk0 hk3 ↦ ?_, fun v hv ↦ ?_, fun k ↦ ?_, hd0⟩
  · fin_cases k
    · exact absurd rfl hk0
    · exact hp1
    · exact hp2
    · exact absurd rfl hk3
  · rcases weight_two_cases_kc v hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hq01_13.1, hq02_23.1, hq03, hq12, hq01_13.2, hq02_23.2,
        show pairV 0 1 ≠ pairV 0 3 by decide, show pairV 0 2 ≠ pairV 0 3 by decide,
        show pairV 1 2 ≠ pairV 0 3 by decide, show pairV 1 3 ≠ pairV 0 3 by decide,
        show pairV 2 3 ≠ pairV 0 3 by decide]
  · fin_cases k <;> assumption

private theorem two_sing_12_kc {g : Vertex 4 → K} {a c d : K} (ha : a ≠ 0)
    (hsum1 : g (singV 0) + g (singV 1) + g (singV 2) + g (singV 3) = a)
    (hsum2 : g (pairV 0 1) + g (pairV 0 2) + g (pairV 0 3) +
      g (pairV 1 2) + g (pairV 1 3) + g (pairV 2 3) = c)
    (hsum3 : g (lagW3 0) + g (lagW3 1) + g (lagW3 2) + g (lagW3 3) = d)
    (hker : ∀ i : Fin 5, HasLeftKernelK g i)
    (hp0 : g (singV 0) = 0) (hp1 : g (singV 1) ≠ 0)
    (hp2 : g (singV 2) ≠ 0) (hp3 : g (singV 3) = 0) :
    IsTwoSingletonGrad a c d g := by
  obtain ⟨ht0, ht3, ht1, ht2⟩ := triples_of_hasLeftKernelK hker
  have ht1' : g (lagW3 1) = 0 := by by_contra hne; exact hp1 (ht1 hne).1
  have ht2' : g (lagW3 2) = 0 := by by_contra hne; exact hp1 (ht2 hne).2.1
  have hd0 : d = 0 := by linear_combination -hsum3 + ht0 + ht1' + ht2' + ht3
  have huv : g (singV 1) + g (singV 2) = a := by linear_combination hsum1 - hp0 - hp3
  have hq13_23 : g (pairV 1 3) = 0 ∧ g (pairV 2 3) = 0 := by
    obtain ⟨k, hk0, hknz, hkeq⟩ := hker 0
    have hs1 := kernel_sing_eq_kc hk0 hkeq 1 (by decide)
    have hs2 := kernel_sing_eq_kc hk0 hkeq 2 (by decide)
    have hs3 := kernel_sing_eq_kc hk0 hkeq 3 (by decide)
    simp only [Fin.sum_univ_five, hk0, zero_mul, add_zero, zeroDiagMat, Fin.reduceEq, ite_true,
      ite_false, zero_add, show ell 2 1 = 1 by decide, show ell 3 1 = 1 by decide,
      show ell 4 1 = 1 by decide, show ell 1 2 = 1 by decide, show ell 3 2 = 2 by decide,
      show ell 4 2 = 2 by decide, show ell 1 3 = 2 by decide, show ell 2 3 = 2 by decide,
      show ell 4 3 = 3 by decide, hp3, mul_zero] at hs1 hs2 hs3
    have h12 : k 1 + k 2 = 0 := (mul_eq_zero.mp (by linear_combination hs3)).resolve_right hp2
    have h234 : k 2 + k 3 + k 4 = 0 := (mul_eq_zero.mp (by linear_combination hs1)).resolve_right hp1
    have hk1 : k 1 = 0 := by
      have h : k 1 * a = 0 := by
        linear_combination hs2 - g (singV 2) * (h234 - h12) - k 1 * huv
      exact (mul_eq_zero.mp h).resolve_right ha
    have hk2 : k 2 = 0 := by linear_combination h12 - hk1
    have h34 : k 3 + k 4 = 0 := by linear_combination h234 - hk2
    have hk3nz : k 3 ≠ 0 := by
      intro h3; have h4 : k 4 = 0 := by linear_combination h34 - h3
      apply hknz; funext j; fin_cases j <;> assumption
    have hp14 := hkeq (pairInitK 1 4) (by decide)
    have hp24 := hkeq (pairInitK 2 4) (by decide)
    simp only [Fin.sum_univ_five, hk0, hk1, hk2, zero_mul, zero_add, add_zero,
      show (pairInitK 1 4).val 3 = false by decide, show (pairInitK 1 4).val 4 = true by decide,
      show (pairInitK 2 4).val 3 = false by decide, show (pairInitK 2 4).val 4 = true by decide,
      Bool.true_eq_false, ite_true, ite_false, mul_zero,
      show (Fin.removeNth 3 (pairInitK 1 4).val : Vertex 4) = pairV 1 3 by decide,
      show (Fin.removeNth 3 (pairInitK 2 4).val : Vertex 4) = pairV 2 3 by decide] at hp14 hp24
    exact ⟨(mul_eq_zero.mp hp14).resolve_left hk3nz, (mul_eq_zero.mp hp24).resolve_left hk3nz⟩
  have hq01_02 : g (pairV 0 1) = 0 ∧ g (pairV 0 2) = 0 := by
    obtain ⟨k, hk4, hknz, hkeq⟩ := hker 4
    have hs1 := kernel_sing_eq_kc hk4 hkeq 1 (by decide)
    have hs2 := kernel_sing_eq_kc hk4 hkeq 2 (by decide)
    have hs3 := kernel_sing_eq_kc hk4 hkeq 3 (by decide)
    simp only [Fin.sum_univ_five, hk4, zero_mul, add_zero, zeroDiagMat, Fin.reduceEq, ite_true,
      ite_false, zero_add, show ell 0 1 = 0 by decide, show ell 2 1 = 1 by decide,
      show ell 3 1 = 1 by decide, show ell 0 2 = 1 by decide, show ell 1 2 = 1 by decide,
      show ell 3 2 = 2 by decide, show ell 0 3 = 2 by decide, show ell 1 3 = 2 by decide,
      show ell 2 3 = 2 by decide, hp0, mul_zero] at hs1 hs2 hs3
    have h23 : k 2 + k 3 = 0 := (mul_eq_zero.mp (by linear_combination hs1)).resolve_right hp1
    have h012 : k 0 + k 1 + k 2 = 0 := (mul_eq_zero.mp (by linear_combination hs3)).resolve_right hp2
    have hk3 : k 3 = 0 := by
      have h : k 3 * a = 0 := by
        linear_combination hs2 - g (singV 1) * (h012 - h23) - k 3 * huv
      exact (mul_eq_zero.mp h).resolve_right ha
    have hk2 : k 2 = 0 := by linear_combination h23 - hk3
    have h01 : k 0 + k 1 = 0 := by linear_combination h012 - hk2
    have hk1nz : k 1 ≠ 0 := by
      intro h1; have h0 : k 0 = 0 := by linear_combination h01 - h1
      apply hknz; funext j; fin_cases j <;> assumption
    have hp02 := hkeq (pairInitK 0 2) (by decide)
    have hp03 := hkeq (pairInitK 0 3) (by decide)
    simp only [Fin.sum_univ_five, hk2, hk3, hk4, zero_mul, zero_add, add_zero,
      show (pairInitK 0 2).val 0 = true by decide, show (pairInitK 0 2).val 1 = false by decide,
      show (pairInitK 0 3).val 0 = true by decide, show (pairInitK 0 3).val 1 = false by decide,
      Bool.true_eq_false, ite_true, ite_false, mul_zero,
      show (Fin.removeNth 1 (pairInitK 0 2).val : Vertex 4) = pairV 0 1 by decide,
      show (Fin.removeNth 1 (pairInitK 0 3).val : Vertex 4) = pairV 0 2 by decide] at hp02 hp03
    exact ⟨(mul_eq_zero.mp hp02).resolve_left hk1nz, (mul_eq_zero.mp hp03).resolve_left hk1nz⟩
  have hq03 : g (pairV 0 3) = 0 := by
    have hd := det_four_eq_zero_of_hasLeftKernelK (hker 2)
      ![singInit 1, singInit 3, pairInitK 1 4, pairInitK 0 3] (fun b ↦ by fin_cases b <;> decide)
    rw [det_fin4_kc] at hd
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (2 : Fin 5).succAbove 0 = 0 by decide, show (2 : Fin 5).succAbove 1 = 1 by decide,
      show (2 : Fin 5).succAbove 2 = 3 by decide, show (2 : Fin 5).succAbove 3 = 4 by decide,
      show (singInit 1).val 0 = false by decide, show (singInit 1).val 1 = true by decide,
      show (singInit 1).val 3 = false by decide, show (singInit 1).val 4 = false by decide,
      show (singInit 3).val 0 = false by decide, show (singInit 3).val 1 = false by decide,
      show (singInit 3).val 3 = true by decide, show (singInit 3).val 4 = false by decide,
      show (pairInitK 1 4).val 0 = false by decide, show (pairInitK 1 4).val 1 = true by decide,
      show (pairInitK 1 4).val 3 = false by decide, show (pairInitK 1 4).val 4 = true by decide,
      show (pairInitK 0 3).val 0 = true by decide, show (pairInitK 0 3).val 1 = false by decide,
      show (pairInitK 0 3).val 3 = true by decide, show (pairInitK 0 3).val 4 = false by decide,
      Bool.true_eq_false, ite_true, ite_false,
      show (Fin.removeNth 0 (singInit 1).val : Vertex 4) = singV 0 by decide,
      show (Fin.removeNth 3 (singInit 1).val : Vertex 4) = singV 1 by decide,
      show (Fin.removeNth 4 (singInit 1).val : Vertex 4) = singV 1 by decide,
      show (Fin.removeNth 0 (singInit 3).val : Vertex 4) = singV 2 by decide,
      show (Fin.removeNth 1 (singInit 3).val : Vertex 4) = singV 2 by decide,
      show (Fin.removeNth 4 (singInit 3).val : Vertex 4) = singV 3 by decide,
      show (Fin.removeNth 0 (pairInitK 1 4).val : Vertex 4) = pairV 0 3 by decide,
      show (Fin.removeNth 3 (pairInitK 1 4).val : Vertex 4) = pairV 1 3 by decide,
      show (Fin.removeNth 1 (pairInitK 0 3).val : Vertex 4) = pairV 0 2 by decide,
      show (Fin.removeNth 4 (pairInitK 0 3).val : Vertex 4) = pairV 0 3 by decide,
      hp0, hp3, hq13_23.1, hq01_02.2] at hd
    have hfac : g (singV 1) * g (singV 2) * g (pairV 0 3) ^ 2 = 0 := by linear_combination -hd
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hp1 hp2))
  have hq12 : g (pairV 1 2) = c := by
    linear_combination hsum2 - hq01_02.1 - hq01_02.2 - hq03 - hq13_23.1 - hq13_23.2
  refine ⟨1, 2, by decide, hp1, hp2, huv, fun k hk1 hk2 ↦ ?_, fun v hv ↦ ?_, fun k ↦ ?_, hd0⟩
  · fin_cases k
    · exact hp0
    · exact absurd rfl hk1
    · exact absurd rfl hk2
    · exact hp3
  · rcases weight_two_cases_kc v hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hq01_02.1, hq01_02.2, hq03, hq12, hq13_23.1, hq13_23.2,
        show pairV 0 1 ≠ pairV 1 2 by decide, show pairV 0 2 ≠ pairV 1 2 by decide,
        show pairV 0 3 ≠ pairV 1 2 by decide, show pairV 1 3 ≠ pairV 1 2 by decide,
        show pairV 2 3 ≠ pairV 1 2 by decide]
  · fin_cases k <;> assumption

private theorem one_endpoint_p0_kc {g : Vertex 4 → K} {a c d : K} (ha : a ≠ 0)
    (hsum1 : g (singV 0) + g (singV 1) + g (singV 2) + g (singV 3) = a)
    (hsum2 : g (pairV 0 1) + g (pairV 0 2) + g (pairV 0 3) +
      g (pairV 1 2) + g (pairV 1 3) + g (pairV 2 3) = c)
    (hsum3 : g (lagW3 0) + g (lagW3 1) + g (lagW3 2) + g (lagW3 3) = d)
    (hker : ∀ i : Fin 5, HasLeftKernelK g i)
    (hp1 : g (singV 1) = 0) (hp2 : g (singV 2) = 0) (hp3 : g (singV 3) = 0) :
    IsEndpointSingletonGrad a c d g := by
  have hp0 : g (singV 0) = a := by linear_combination hsum1 - hp1 - hp2 - hp3
  obtain ⟨ht0, ht3, _, ht2⟩ := triples_of_hasLeftKernelK hker
  have ht2' : g (lagW3 2) = 0 := by by_contra hne; exact ha (by rw [← hp0]; exact (ht2 hne).1)
  have ht1 : g (lagW3 1) = d := by linear_combination hsum3 - ht0 - ht2' - ht3
  have hD : g (pairV 1 2) = 0 := by
    have hd := det_four_eq_zero_of_hasLeftKernelK (hker 4)
      ![singInit 1, pairInitK 2 3, pairInitK 1 3, pairInitK 1 2] (fun b ↦ by fin_cases b <;> decide)
    rw [det_fin4_kc] at hd
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (4 : Fin 5).succAbove 0 = 0 by decide, show (4 : Fin 5).succAbove 1 = 1 by decide,
      show (4 : Fin 5).succAbove 2 = 2 by decide, show (4 : Fin 5).succAbove 3 = 3 by decide,
      show (singInit 1).val 0 = false by decide, show (singInit 1).val 1 = true by decide,
      show (singInit 1).val 2 = false by decide, show (singInit 1).val 3 = false by decide,
      show (pairInitK 2 3).val 0 = false by decide, show (pairInitK 2 3).val 1 = false by decide,
      show (pairInitK 2 3).val 2 = true by decide, show (pairInitK 2 3).val 3 = true by decide,
      show (pairInitK 1 3).val 0 = false by decide, show (pairInitK 1 3).val 1 = true by decide,
      show (pairInitK 1 3).val 2 = false by decide, show (pairInitK 1 3).val 3 = true by decide,
      show (pairInitK 1 2).val 0 = false by decide, show (pairInitK 1 2).val 1 = true by decide,
      show (pairInitK 1 2).val 2 = true by decide, show (pairInitK 1 2).val 3 = false by decide,
      Bool.true_eq_false, ite_true, ite_false,
      show (Fin.removeNth 0 (singInit 1).val : Vertex 4) = singV 0 by decide,
      show (Fin.removeNth 2 (singInit 1).val : Vertex 4) = singV 1 by decide,
      show (Fin.removeNth 3 (singInit 1).val : Vertex 4) = singV 1 by decide,
      show (Fin.removeNth 0 (pairInitK 2 3).val : Vertex 4) = pairV 1 2 by decide,
      show (Fin.removeNth 1 (pairInitK 2 3).val : Vertex 4) = pairV 1 2 by decide,
      show (Fin.removeNth 0 (pairInitK 1 3).val : Vertex 4) = pairV 0 2 by decide,
      show (Fin.removeNth 2 (pairInitK 1 3).val : Vertex 4) = pairV 1 2 by decide,
      show (Fin.removeNth 0 (pairInitK 1 2).val : Vertex 4) = pairV 0 1 by decide,
      show (Fin.removeNth 3 (pairInitK 1 2).val : Vertex 4) = pairV 1 2 by decide,
      hp0, hp1] at hd
    have hfac : a * g (pairV 1 2) ^ 3 = 0 := by linear_combination hd
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hfac).resolve_left ha)
  have hE : g (pairV 1 3) = 0 := by
    have hd := det_four_eq_zero_of_hasLeftKernelK (hker 3)
      ![singInit 1, pairInitK 2 4, pairInitK 1 4, singInit 0] (fun b ↦ by fin_cases b <;> decide)
    rw [det_fin4_kc] at hd
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (3 : Fin 5).succAbove 0 = 0 by decide, show (3 : Fin 5).succAbove 1 = 1 by decide,
      show (3 : Fin 5).succAbove 2 = 2 by decide, show (3 : Fin 5).succAbove 3 = 4 by decide,
      show (singInit 1).val 0 = false by decide, show (singInit 1).val 1 = true by decide,
      show (singInit 1).val 2 = false by decide, show (singInit 1).val 4 = false by decide,
      show (pairInitK 2 4).val 0 = false by decide, show (pairInitK 2 4).val 1 = false by decide,
      show (pairInitK 2 4).val 2 = true by decide, show (pairInitK 2 4).val 4 = true by decide,
      show (pairInitK 1 4).val 0 = false by decide, show (pairInitK 1 4).val 1 = true by decide,
      show (pairInitK 1 4).val 2 = false by decide, show (pairInitK 1 4).val 4 = true by decide,
      show (singInit 0).val 0 = true by decide, show (singInit 0).val 1 = false by decide,
      show (singInit 0).val 2 = false by decide, show (singInit 0).val 4 = false by decide,
      Bool.true_eq_false, ite_true, ite_false,
      show (Fin.removeNth 0 (singInit 1).val : Vertex 4) = singV 0 by decide,
      show (Fin.removeNth 2 (singInit 1).val : Vertex 4) = singV 1 by decide,
      show (Fin.removeNth 4 (singInit 1).val : Vertex 4) = singV 1 by decide,
      show (Fin.removeNth 0 (pairInitK 2 4).val : Vertex 4) = pairV 1 3 by decide,
      show (Fin.removeNth 1 (pairInitK 2 4).val : Vertex 4) = pairV 1 3 by decide,
      show (Fin.removeNth 0 (pairInitK 1 4).val : Vertex 4) = pairV 0 3 by decide,
      show (Fin.removeNth 2 (pairInitK 1 4).val : Vertex 4) = pairV 1 3 by decide,
      show (Fin.removeNth 1 (singInit 0).val : Vertex 4) = singV 0 by decide,
      show (Fin.removeNth 2 (singInit 0).val : Vertex 4) = singV 0 by decide,
      show (Fin.removeNth 4 (singInit 0).val : Vertex 4) = singV 0 by decide,
      hp0, hp1] at hd
    have hfac : a ^ 2 * g (pairV 1 3) ^ 2 = 0 := by linear_combination hd
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 ha))
  have hF : g (pairV 2 3) = 0 := by
    have hd := det_four_eq_zero_of_hasLeftKernelK (hker 1)
      ![pairInitK 3 4, pairInitK 2 4, pairInitK 2 3, singInit 0] (fun b ↦ by fin_cases b <;> decide)
    rw [det_fin4_kc] at hd
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (1 : Fin 5).succAbove 0 = 0 by decide, show (1 : Fin 5).succAbove 1 = 2 by decide,
      show (1 : Fin 5).succAbove 2 = 3 by decide, show (1 : Fin 5).succAbove 3 = 4 by decide,
      show (pairInitK 3 4).val 0 = false by decide, show (pairInitK 3 4).val 2 = false by decide,
      show (pairInitK 3 4).val 3 = true by decide, show (pairInitK 3 4).val 4 = true by decide,
      show (pairInitK 2 4).val 0 = false by decide, show (pairInitK 2 4).val 2 = true by decide,
      show (pairInitK 2 4).val 3 = false by decide, show (pairInitK 2 4).val 4 = true by decide,
      show (pairInitK 2 3).val 0 = false by decide, show (pairInitK 2 3).val 2 = true by decide,
      show (pairInitK 2 3).val 3 = true by decide, show (pairInitK 2 3).val 4 = false by decide,
      show (singInit 0).val 0 = true by decide, show (singInit 0).val 2 = false by decide,
      show (singInit 0).val 3 = false by decide, show (singInit 0).val 4 = false by decide,
      Bool.true_eq_false, ite_true, ite_false,
      show (Fin.removeNth 0 (pairInitK 3 4).val : Vertex 4) = pairV 2 3 by decide,
      show (Fin.removeNth 2 (pairInitK 3 4).val : Vertex 4) = pairV 2 3 by decide,
      show (Fin.removeNth 0 (pairInitK 2 4).val : Vertex 4) = pairV 1 3 by decide,
      show (Fin.removeNth 3 (pairInitK 2 4).val : Vertex 4) = pairV 2 3 by decide,
      show (Fin.removeNth 0 (pairInitK 2 3).val : Vertex 4) = pairV 1 2 by decide,
      show (Fin.removeNth 4 (pairInitK 2 3).val : Vertex 4) = pairV 2 3 by decide,
      show (Fin.removeNth 2 (singInit 0).val : Vertex 4) = singV 0 by decide,
      show (Fin.removeNth 3 (singInit 0).val : Vertex 4) = singV 0 by decide,
      show (Fin.removeNth 4 (singInit 0).val : Vertex 4) = singV 0 by decide,
      hp0, hD, hE] at hd
    have hfac : a * g (pairV 2 3) ^ 3 = 0 := by linear_combination hd
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hfac).resolve_left ha)
  have hW2 : g (pairV 0 3) ≠ 0 → g (pairV 0 1) = 0 ∧ g (pairV 0 2) = 0 ∧ d = 0 := by
    intro hCnz
    obtain ⟨k, hk2, hknz, hkeq⟩ := hker 2
    have hs0 := kernel_sing_eq_kc hk2 hkeq 0 (by decide)
    have hs1 := kernel_sing_eq_kc hk2 hkeq 1 (by decide)
    simp only [Fin.sum_univ_five, hk2, zero_mul, add_zero, zeroDiagMat, Fin.reduceEq,
      ite_true, ite_false, zero_add,
      show ell 1 0 = 0 by decide, show ell 3 0 = 0 by decide, show ell 4 0 = 0 by decide,
      show ell 0 1 = 0 by decide, show ell 3 1 = 1 by decide, show ell 4 1 = 1 by decide,
      hp0, hp1, mul_zero] at hs0 hs1
    have hk0 : k 0 = 0 := (mul_eq_zero.mp hs1).resolve_right ha
    have h134 : k 1 + k 3 + k 4 = 0 := (mul_eq_zero.mp (by linear_combination hs0)).resolve_right ha
    have hp01 := hkeq (pairInitK 0 1) (by decide)
    have hp03 := hkeq (pairInitK 0 3) (by decide)
    have hp04 := hkeq (pairInitK 0 4) (by decide)
    have ht034 := hkeq (tripleInitK 0 3 4) (by decide)
    simp only [Fin.sum_univ_five, hk0, hk2, zero_mul, zero_add, add_zero,
      show (pairInitK 0 1).val 1 = true by decide, show (pairInitK 0 1).val 3 = false by decide,
      show (pairInitK 0 1).val 4 = false by decide,
      show (pairInitK 0 3).val 1 = false by decide, show (pairInitK 0 3).val 3 = true by decide,
      show (pairInitK 0 3).val 4 = false by decide,
      show (pairInitK 0 4).val 1 = false by decide, show (pairInitK 0 4).val 3 = false by decide,
      show (pairInitK 0 4).val 4 = true by decide,
      show (tripleInitK 0 3 4).val 1 = false by decide, show (tripleInitK 0 3 4).val 3 = true by decide,
      show (tripleInitK 0 3 4).val 4 = true by decide,
      Bool.true_eq_false, ite_true, ite_false, mul_zero,
      show (Fin.removeNth 3 (pairInitK 0 1).val : Vertex 4) = pairV 0 1 by decide,
      show (Fin.removeNth 4 (pairInitK 0 1).val : Vertex 4) = pairV 0 1 by decide,
      show (Fin.removeNth 1 (pairInitK 0 3).val : Vertex 4) = pairV 0 2 by decide,
      show (Fin.removeNth 4 (pairInitK 0 3).val : Vertex 4) = pairV 0 3 by decide,
      show (Fin.removeNth 1 (pairInitK 0 4).val : Vertex 4) = pairV 0 3 by decide,
      show (Fin.removeNth 3 (pairInitK 0 4).val : Vertex 4) = pairV 0 3 by decide,
      show (Fin.removeNth 1 (tripleInitK 0 3 4).val : Vertex 4) = lagW3 1 by decide, ht1] at hp01 hp03 hp04 ht034
    have hk4 : k 4 = 0 := by
      have h : k 4 * g (pairV 0 3) = 0 := by linear_combination -hp04 + g (pairV 0 3) * h134
      exact (mul_eq_zero.mp h).resolve_right hCnz
    have h13 : k 1 + k 3 = 0 := by linear_combination h134 - hk4
    have hk1nz : k 1 ≠ 0 := by
      intro h1; have h3 : k 3 = 0 := by linear_combination h13 - h1
      apply hknz; funext j; fin_cases j <;> assumption
    have hA : g (pairV 0 1) = 0 := by
      have h : k 1 * g (pairV 0 1) = 0 := by linear_combination -hp01 + g (pairV 0 1) * h134
      exact (mul_eq_zero.mp h).resolve_left hk1nz
    have hB : g (pairV 0 2) = 0 := by
      rw [hk4, zero_mul, add_zero] at hp03
      exact (mul_eq_zero.mp hp03).resolve_left hk1nz
    have hd0 : d = 0 := (mul_eq_zero.mp ht034).resolve_left hk1nz
    exact ⟨hA, hB, hd0⟩
  have hW3 : g (pairV 0 1) = 0 ∨ g (pairV 0 2) = 0 := by
    obtain ⟨k, hk3, hknz, hkeq⟩ := hker 3
    have hs0 := kernel_sing_eq_kc hk3 hkeq 0 (by decide)
    have hs1 := kernel_sing_eq_kc hk3 hkeq 1 (by decide)
    simp only [Fin.sum_univ_five, hk3, zero_mul, add_zero, zeroDiagMat, Fin.reduceEq,
      ite_true, ite_false, zero_add,
      show ell 1 0 = 0 by decide, show ell 2 0 = 0 by decide, show ell 4 0 = 0 by decide,
      show ell 0 1 = 0 by decide, show ell 2 1 = 1 by decide, show ell 4 1 = 1 by decide,
      hp0, hp1, mul_zero] at hs0 hs1
    have hk0 : k 0 = 0 := (mul_eq_zero.mp hs1).resolve_right ha
    have h124 : k 1 + k 2 + k 4 = 0 := (mul_eq_zero.mp (by linear_combination hs0)).resolve_right ha
    have hp01 := hkeq (pairInitK 0 1) (by decide)
    have hp02 := hkeq (pairInitK 0 2) (by decide)
    simp only [Fin.sum_univ_five, hk0, hk3, zero_mul, zero_add, add_zero,
      show (pairInitK 0 1).val 1 = true by decide, show (pairInitK 0 1).val 2 = false by decide,
      show (pairInitK 0 1).val 4 = false by decide,
      show (pairInitK 0 2).val 1 = false by decide, show (pairInitK 0 2).val 2 = true by decide,
      show (pairInitK 0 2).val 4 = false by decide,
      Bool.true_eq_false, ite_true, ite_false, mul_zero,
      show (Fin.removeNth 2 (pairInitK 0 1).val : Vertex 4) = pairV 0 1 by decide,
      show (Fin.removeNth 4 (pairInitK 0 1).val : Vertex 4) = pairV 0 1 by decide,
      show (Fin.removeNth 1 (pairInitK 0 2).val : Vertex 4) = pairV 0 1 by decide,
      show (Fin.removeNth 4 (pairInitK 0 2).val : Vertex 4) = pairV 0 2 by decide] at hp01 hp02
    have h1A : k 1 * g (pairV 0 1) = 0 := by linear_combination -hp01 + g (pairV 0 1) * h124
    have h4B : k 4 * g (pairV 0 2) = 0 := by linear_combination hp02 - h1A
    by_cases hk1 : k 1 = 0
    · have hk4nz : k 4 ≠ 0 := by
        intro h4; have h2 : k 2 = 0 := by linear_combination h124 - hk1 - h4
        apply hknz; funext j; fin_cases j <;> assumption
      right; exact (mul_eq_zero.mp h4B).resolve_left hk4nz
    · left; exact (mul_eq_zero.mp h1A).resolve_left hk1
  left
  refine ⟨hp0, hp1, hp2, hp3, ht0, ht1, ht2', ht3, ?_⟩
  by_cases hC : g (pairV 0 3) = 0
  · rcases hW3 with hA | hB
    · right; left; intro v hv
      have hB' : g (pairV 0 2) = c := by linear_combination hsum2 - hA - hC - hD - hE - hF
      rcases weight_two_cases_kc v hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hA, hB', hC, hD, hE, hF,
          show pairV 0 1 ≠ pairV 0 2 by decide, show pairV 0 3 ≠ pairV 0 2 by decide,
          show pairV 1 2 ≠ pairV 0 2 by decide, show pairV 1 3 ≠ pairV 0 2 by decide,
          show pairV 2 3 ≠ pairV 0 2 by decide]
    · left; intro v hv
      have hA' : g (pairV 0 1) = c := by linear_combination hsum2 - hB - hC - hD - hE - hF
      rcases weight_two_cases_kc v hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hA', hB, hC, hD, hE, hF,
          show pairV 0 2 ≠ pairV 0 1 by decide, show pairV 0 3 ≠ pairV 0 1 by decide,
          show pairV 1 2 ≠ pairV 0 1 by decide, show pairV 1 3 ≠ pairV 0 1 by decide,
          show pairV 2 3 ≠ pairV 0 1 by decide]
  · obtain ⟨hA, hB, hd0⟩ := hW2 hC
    right; right
    refine ⟨fun v hv ↦ ?_, hd0⟩
    have hC' : g (pairV 0 3) = c := by linear_combination hsum2 - hA - hB - hD - hE - hF
    rcases weight_two_cases_kc v hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hA, hB, hC', hD, hE, hF,
        show pairV 0 1 ≠ pairV 0 3 by decide, show pairV 0 2 ≠ pairV 0 3 by decide,
        show pairV 1 2 ≠ pairV 0 3 by decide, show pairV 1 3 ≠ pairV 0 3 by decide,
        show pairV 2 3 ≠ pairV 0 3 by decide]

private theorem one_interior_p1_kc {g : Vertex 4 → K} {a c d : K} (ha : a ≠ 0)
    (hsum1 : g (singV 0) + g (singV 1) + g (singV 2) + g (singV 3) = a)
    (hsum2 : g (pairV 0 1) + g (pairV 0 2) + g (pairV 0 3) +
      g (pairV 1 2) + g (pairV 1 3) + g (pairV 2 3) = c)
    (hsum3 : g (lagW3 0) + g (lagW3 1) + g (lagW3 2) + g (lagW3 3) = d)
    (hker : ∀ i : Fin 5, HasLeftKernelK g i)
    (hp0 : g (singV 0) = 0) (hp2 : g (singV 2) = 0) (hp3 : g (singV 3) = 0) :
    IsInteriorSingletonGrad a c d g := by
  have hp1 : g (singV 1) = a := by linear_combination hsum1 - hp0 - hp2 - hp3
  obtain ⟨ht0, ht3, ht1, ht2⟩ := triples_of_hasLeftKernelK hker
  have ht1' : g (lagW3 1) = 0 := by by_contra hne; exact ha (by rw [← hp1]; exact (ht1 hne).1)
  have ht2' : g (lagW3 2) = 0 := by by_contra hne; exact ha (by rw [← hp1]; exact (ht2 hne).2.1)
  have hd0 : d = 0 := by linear_combination -hsum3 + ht0 + ht1' + ht2' + ht3
  have hF : g (pairV 2 3) = 0 := by
    have hd := det_four_eq_zero_of_hasLeftKernelK (hker 0)
      ![singInit 1, singInit 2, pairInitK 2 4, pairInitK 2 3] (fun b ↦ by fin_cases b <;> decide)
    rw [det_fin4_kc] at hd
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      show (0 : Fin 5).succAbove 0 = 1 by decide, show (0 : Fin 5).succAbove 1 = 2 by decide,
      show (0 : Fin 5).succAbove 2 = 3 by decide, show (0 : Fin 5).succAbove 3 = 4 by decide,
      show (singInit 1).val 1 = true by decide, show (singInit 1).val 2 = false by decide,
      show (singInit 1).val 3 = false by decide, show (singInit 1).val 4 = false by decide,
      show (singInit 2).val 1 = false by decide, show (singInit 2).val 2 = true by decide,
      show (singInit 2).val 3 = false by decide, show (singInit 2).val 4 = false by decide,
      show (pairInitK 2 4).val 1 = false by decide, show (pairInitK 2 4).val 2 = true by decide,
      show (pairInitK 2 4).val 3 = false by decide, show (pairInitK 2 4).val 4 = true by decide,
      show (pairInitK 2 3).val 1 = false by decide, show (pairInitK 2 3).val 2 = true by decide,
      show (pairInitK 2 3).val 3 = true by decide, show (pairInitK 2 3).val 4 = false by decide,
      Bool.true_eq_false, ite_true, ite_false,
      show (Fin.removeNth 2 (singInit 1).val : Vertex 4) = singV 1 by decide,
      show (Fin.removeNth 3 (singInit 1).val : Vertex 4) = singV 1 by decide,
      show (Fin.removeNth 4 (singInit 1).val : Vertex 4) = singV 1 by decide,
      show (Fin.removeNth 1 (singInit 2).val : Vertex 4) = singV 1 by decide,
      show (Fin.removeNth 3 (singInit 2).val : Vertex 4) = singV 2 by decide,
      show (Fin.removeNth 4 (singInit 2).val : Vertex 4) = singV 2 by decide,
      show (Fin.removeNth 1 (pairInitK 2 4).val : Vertex 4) = pairV 1 3 by decide,
      show (Fin.removeNth 3 (pairInitK 2 4).val : Vertex 4) = pairV 2 3 by decide,
      show (Fin.removeNth 1 (pairInitK 2 3).val : Vertex 4) = pairV 1 2 by decide,
      show (Fin.removeNth 4 (pairInitK 2 3).val : Vertex 4) = pairV 2 3 by decide,
      hp1, hp2] at hd
    have hfac : a ^ 2 * g (pairV 2 3) ^ 2 = 0 := by linear_combination -hd
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hfac).resolve_left (pow_ne_zero 2 ha))
  have hDE : g (pairV 1 2) = 0 ∨ g (pairV 1 3) = 0 := by
    obtain ⟨k, hk0, hknz, hkeq⟩ := hker 0
    have hs1 := kernel_sing_eq_kc hk0 hkeq 1 (by decide)
    have hs2 := kernel_sing_eq_kc hk0 hkeq 2 (by decide)
    simp only [Fin.sum_univ_five, hk0, zero_mul, add_zero, zeroDiagMat, Fin.reduceEq,
      ite_true, ite_false, zero_add,
      show ell 2 1 = 1 by decide, show ell 3 1 = 1 by decide, show ell 4 1 = 1 by decide,
      show ell 1 2 = 1 by decide, show ell 3 2 = 2 by decide, show ell 4 2 = 2 by decide,
      hp1, hp2, mul_zero] at hs1 hs2
    have hk1 : k 1 = 0 := (mul_eq_zero.mp hs2).resolve_right ha
    have h234 : k 2 + k 3 + k 4 = 0 := (mul_eq_zero.mp (by linear_combination hs1)).resolve_right ha
    have hp12 := hkeq (pairInitK 1 2) (by decide)
    have hp14 := hkeq (pairInitK 1 4) (by decide)
    simp only [Fin.sum_univ_five, hk0, hk1, zero_mul, zero_add, add_zero,
      show (pairInitK 1 2).val 2 = true by decide, show (pairInitK 1 2).val 3 = false by decide,
      show (pairInitK 1 2).val 4 = false by decide,
      show (pairInitK 1 4).val 2 = false by decide, show (pairInitK 1 4).val 3 = false by decide,
      show (pairInitK 1 4).val 4 = true by decide,
      Bool.true_eq_false, ite_true, ite_false, mul_zero,
      show (Fin.removeNth 3 (pairInitK 1 2).val : Vertex 4) = pairV 1 2 by decide,
      show (Fin.removeNth 4 (pairInitK 1 2).val : Vertex 4) = pairV 1 2 by decide,
      show (Fin.removeNth 2 (pairInitK 1 4).val : Vertex 4) = pairV 1 3 by decide,
      show (Fin.removeNth 3 (pairInitK 1 4).val : Vertex 4) = pairV 1 3 by decide] at hp12 hp14
    have h2D : k 2 * g (pairV 1 2) = 0 := by linear_combination -hp12 + g (pairV 1 2) * h234
    have h4E : k 4 * g (pairV 1 3) = 0 := by linear_combination -hp14 + g (pairV 1 3) * h234
    by_cases hk2 : k 2 = 0
    · have hk4nz : k 4 ≠ 0 := by
        intro h4; have h3 : k 3 = 0 := by linear_combination h234 - hk2 - h4
        apply hknz; funext j; fin_cases j <;> assumption
      right; exact (mul_eq_zero.mp h4E).resolve_left hk4nz
    · left; exact (mul_eq_zero.mp h2D).resolve_left hk2
  have hW4 : (g (pairV 0 2) ≠ 0 → g (pairV 0 1) = -g (pairV 0 2) ∧ g (pairV 1 2) = -g (pairV 0 2)) ∧
      (g (pairV 0 2) = 0 → g (pairV 0 1) = 0 ∨ g (pairV 1 2) = 0) := by
    obtain ⟨k, hk4, hknz, hkeq⟩ := hker 4
    have hs1 := kernel_sing_eq_kc hk4 hkeq 1 (by decide)
    have hs2 := kernel_sing_eq_kc hk4 hkeq 2 (by decide)
    simp only [Fin.sum_univ_five, hk4, zero_mul, add_zero, zeroDiagMat, Fin.reduceEq,
      ite_true, ite_false, zero_add,
      show ell 0 1 = 0 by decide, show ell 2 1 = 1 by decide, show ell 3 1 = 1 by decide,
      show ell 0 2 = 1 by decide, show ell 1 2 = 1 by decide, show ell 3 2 = 2 by decide,
      hp0, hp1, hp2, mul_zero] at hs1 hs2
    have h01 : k 0 + k 1 = 0 := (mul_eq_zero.mp (by linear_combination hs2)).resolve_right ha
    have h23 : k 2 + k 3 = 0 := (mul_eq_zero.mp (by linear_combination hs1)).resolve_right ha
    have hk1 : k 1 = -k 0 := by linear_combination h01
    have hk3 : k 3 = -k 2 := by linear_combination h23
    have h02nz : k 0 ≠ 0 ∨ k 2 ≠ 0 := by
      by_contra hboth; push Not at hboth
      apply hknz; funext j; fin_cases j
      · exact hboth.1
      · change k 1 = 0; rw [hk1, hboth.1, neg_zero]
      · exact hboth.2
      · change k 3 = 0; rw [hk3, hboth.2, neg_zero]
      · exact hk4
    have hp02 := hkeq (pairInitK 0 2) (by decide)
    have hp03 := hkeq (pairInitK 0 3) (by decide)
    have hp12 := hkeq (pairInitK 1 2) (by decide)
    simp only [Fin.sum_univ_five, hk4, zero_mul, zero_add, add_zero,
      show (pairInitK 0 2).val 0 = true by decide, show (pairInitK 0 2).val 1 = false by decide,
      show (pairInitK 0 2).val 2 = true by decide, show (pairInitK 0 2).val 3 = false by decide,
      show (pairInitK 0 3).val 0 = true by decide, show (pairInitK 0 3).val 1 = false by decide,
      show (pairInitK 0 3).val 2 = false by decide, show (pairInitK 0 3).val 3 = true by decide,
      show (pairInitK 1 2).val 0 = false by decide, show (pairInitK 1 2).val 1 = true by decide,
      show (pairInitK 1 2).val 2 = true by decide, show (pairInitK 1 2).val 3 = false by decide,
      Bool.true_eq_false, ite_true, ite_false, mul_zero,
      show (Fin.removeNth 1 (pairInitK 0 2).val : Vertex 4) = pairV 0 1 by decide,
      show (Fin.removeNth 3 (pairInitK 0 2).val : Vertex 4) = pairV 0 2 by decide,
      show (Fin.removeNth 1 (pairInitK 0 3).val : Vertex 4) = pairV 0 2 by decide,
      show (Fin.removeNth 2 (pairInitK 0 3).val : Vertex 4) = pairV 0 2 by decide,
      show (Fin.removeNth 0 (pairInitK 1 2).val : Vertex 4) = pairV 0 1 by decide,
      show (Fin.removeNth 3 (pairInitK 1 2).val : Vertex 4) = pairV 1 2 by decide,
      hk1, hk3] at hp02 hp03 hp12
    constructor
    · intro hBnz
      have hvu : k 2 = k 0 := by
        have h : (k 2 - k 0) * g (pairV 0 2) = 0 := by linear_combination hp03
        exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hBnz)
      have hk0nz : k 0 ≠ 0 := by
        rcases h02nz with h | h
        · exact h
        · rwa [hvu] at h
      have hA : g (pairV 0 1) = -g (pairV 0 2) := by
        have h : k 0 * (g (pairV 0 1) + g (pairV 0 2)) = 0 := by
          rw [hvu] at hp02; linear_combination -hp02
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_left hk0nz)
      have hD : g (pairV 1 2) = -g (pairV 0 2) := by
        have h : k 0 * (g (pairV 0 1) - g (pairV 1 2)) = 0 := by
          rw [hvu] at hp12; linear_combination hp12
        have hAD : g (pairV 0 1) = g (pairV 1 2) := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hk0nz)
        rw [← hAD, hA]
      exact ⟨hA, hD⟩
    · intro hB0
      rw [hB0, mul_zero, add_zero] at hp02
      have hAu : k 0 * g (pairV 0 1) = 0 := by linear_combination -hp02
      have hDv : k 2 * g (pairV 1 2) = 0 := by linear_combination -hp12 + hAu
      rcases h02nz with hk0nz | hk2nz
      · left; exact (mul_eq_zero.mp hAu).resolve_left hk0nz
      · right; exact (mul_eq_zero.mp hDv).resolve_left hk2nz
  have hW2 : g (pairV 0 3) ≠ 0 → g (pairV 0 2) = -g (pairV 0 3) := by
    intro hCnz
    obtain ⟨k, hk2, hknz, hkeq⟩ := hker 2
    have hs1 := kernel_sing_eq_kc hk2 hkeq 1 (by decide)
    simp only [Fin.sum_univ_five, hk2, zero_mul, add_zero, zeroDiagMat, Fin.reduceEq,
      ite_true, ite_false, zero_add,
      show ell 0 1 = 0 by decide, show ell 3 1 = 1 by decide, show ell 4 1 = 1 by decide,
      hp0, hp1, mul_zero] at hs1
    have h34 : k 3 + k 4 = 0 := (mul_eq_zero.mp (by linear_combination hs1)).resolve_right ha
    have hk4 : k 4 = -k 3 := by linear_combination h34
    have hp03 := hkeq (pairInitK 0 3) (by decide)
    have hp04 := hkeq (pairInitK 0 4) (by decide)
    have hp14 := hkeq (pairInitK 1 4) (by decide)
    simp only [Fin.sum_univ_five, hk2, zero_mul, zero_add, add_zero,
      show (pairInitK 0 3).val 0 = true by decide, show (pairInitK 0 3).val 1 = false by decide,
      show (pairInitK 0 3).val 3 = true by decide, show (pairInitK 0 3).val 4 = false by decide,
      show (pairInitK 0 4).val 0 = true by decide, show (pairInitK 0 4).val 1 = false by decide,
      show (pairInitK 0 4).val 3 = false by decide, show (pairInitK 0 4).val 4 = true by decide,
      show (pairInitK 1 4).val 0 = false by decide, show (pairInitK 1 4).val 1 = true by decide,
      show (pairInitK 1 4).val 3 = false by decide, show (pairInitK 1 4).val 4 = true by decide,
      Bool.true_eq_false, ite_true, ite_false, mul_zero,
      show (Fin.removeNth 1 (pairInitK 0 3).val : Vertex 4) = pairV 0 2 by decide,
      show (Fin.removeNth 4 (pairInitK 0 3).val : Vertex 4) = pairV 0 3 by decide,
      show (Fin.removeNth 1 (pairInitK 0 4).val : Vertex 4) = pairV 0 3 by decide,
      show (Fin.removeNth 3 (pairInitK 0 4).val : Vertex 4) = pairV 0 3 by decide,
      show (Fin.removeNth 0 (pairInitK 1 4).val : Vertex 4) = pairV 0 3 by decide,
      show (Fin.removeNth 3 (pairInitK 1 4).val : Vertex 4) = pairV 1 3 by decide,
      hk4] at hp03 hp04 hp14
    have hk1 : k 1 = -k 3 := by
      have h : (k 1 + k 3) * g (pairV 0 3) = 0 := by linear_combination hp04
      exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_right hCnz)
    have hk3nz : k 3 ≠ 0 := by
      intro h3
      have h1 : k 1 = 0 := by rw [hk1, h3, neg_zero]
      have h4 : k 4 = 0 := by rw [hk4, h3, neg_zero]
      have h0 : k 0 = 0 := by
        rw [h3, zero_mul, add_zero] at hp14
        exact (mul_eq_zero.mp hp14).resolve_right hCnz
      apply hknz; funext j; fin_cases j <;> assumption
    have hBC : k 3 * (g (pairV 0 2) + g (pairV 0 3)) = 0 := by
      rw [hk1] at hp03; linear_combination -hp03
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hBC).resolve_left hk3nz)
  obtain ⟨k, hk3, hknz, hkeq⟩ := hker 3
  have hs1 := kernel_sing_eq_kc hk3 hkeq 1 (by decide)
  have hs2 := kernel_sing_eq_kc hk3 hkeq 2 (by decide)
  simp only [Fin.sum_univ_five, hk3, zero_mul, add_zero, zeroDiagMat, Fin.reduceEq,
    ite_true, ite_false, zero_add,
    show ell 0 1 = 0 by decide, show ell 2 1 = 1 by decide, show ell 4 1 = 1 by decide,
    show ell 0 2 = 1 by decide, show ell 1 2 = 1 by decide, show ell 4 2 = 2 by decide,
    hp0, hp1, hp2, mul_zero] at hs1 hs2
  have h01 : k 0 + k 1 = 0 := (mul_eq_zero.mp (by linear_combination hs2)).resolve_right ha
  have h24 : k 2 + k 4 = 0 := (mul_eq_zero.mp (by linear_combination hs1)).resolve_right ha
  have hk1 : k 1 = -k 0 := by linear_combination h01
  have hk4 : k 4 = -k 2 := by linear_combination h24
  have h02nz : k 0 ≠ 0 ∨ k 2 ≠ 0 := by
    by_contra hboth; push Not at hboth
    apply hknz; funext j; fin_cases j
    · exact hboth.1
    · change k 1 = 0; rw [hk1, hboth.1, neg_zero]
    · exact hboth.2
    · exact hk3
    · change k 4 = 0; rw [hk4, hboth.2, neg_zero]
  have hp02 := hkeq (pairInitK 0 2) (by decide)
  have hp12 := hkeq (pairInitK 1 2) (by decide)
  have hp04 := hkeq (pairInitK 0 4) (by decide)
  have hp14 := hkeq (pairInitK 1 4) (by decide)
  simp only [Fin.sum_univ_five, hk3, zero_mul, zero_add, add_zero,
    show (pairInitK 0 2).val 0 = true by decide, show (pairInitK 0 2).val 1 = false by decide,
    show (pairInitK 0 2).val 2 = true by decide, show (pairInitK 0 2).val 4 = false by decide,
    show (pairInitK 1 2).val 0 = false by decide, show (pairInitK 1 2).val 1 = true by decide,
    show (pairInitK 1 2).val 2 = true by decide, show (pairInitK 1 2).val 4 = false by decide,
    show (pairInitK 0 4).val 0 = true by decide, show (pairInitK 0 4).val 1 = false by decide,
    show (pairInitK 0 4).val 2 = false by decide, show (pairInitK 0 4).val 4 = true by decide,
    show (pairInitK 1 4).val 0 = false by decide, show (pairInitK 1 4).val 1 = true by decide,
    show (pairInitK 1 4).val 2 = false by decide, show (pairInitK 1 4).val 4 = true by decide,
    Bool.true_eq_false, ite_true, ite_false, mul_zero,
    show (Fin.removeNth 1 (pairInitK 0 2).val : Vertex 4) = pairV 0 1 by decide,
    show (Fin.removeNth 4 (pairInitK 0 2).val : Vertex 4) = pairV 0 2 by decide,
    show (Fin.removeNth 0 (pairInitK 1 2).val : Vertex 4) = pairV 0 1 by decide,
    show (Fin.removeNth 4 (pairInitK 1 2).val : Vertex 4) = pairV 1 2 by decide,
    show (Fin.removeNth 1 (pairInitK 0 4).val : Vertex 4) = pairV 0 3 by decide,
    show (Fin.removeNth 2 (pairInitK 0 4).val : Vertex 4) = pairV 0 3 by decide,
    show (Fin.removeNth 0 (pairInitK 1 4).val : Vertex 4) = pairV 0 3 by decide,
    show (Fin.removeNth 2 (pairInitK 1 4).val : Vertex 4) = pairV 1 3 by decide,
    hk1, hk4] at hp02 hp12 hp04 hp14
  have hC : g (pairV 0 3) = 0 := by
    by_contra hCnz
    have hBC : g (pairV 0 2) = -g (pairV 0 3) := hW2 hCnz
    have hvu : k 2 = k 0 := by
      have h : (k 2 - k 0) * g (pairV 0 3) = 0 := by linear_combination hp04
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hCnz)
    have hk0nz : k 0 ≠ 0 := by
      rcases h02nz with h | h
      · exact h
      · rwa [hvu] at h
    have hEC : g (pairV 1 3) = -g (pairV 0 3) := by
      have h : k 0 * (g (pairV 0 3) + g (pairV 1 3)) = 0 := by
        rw [hvu] at hp14; linear_combination hp14
      exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp h).resolve_left hk0nz)
    have hA : g (pairV 0 1) = g (pairV 0 3) := by
      have h : k 0 * (g (pairV 0 1) + g (pairV 0 2)) = 0 := by
        rw [hvu] at hp02; linear_combination -hp02
      have := eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_left hk0nz)
      rw [hBC, neg_neg] at this; exact this
    have hD : g (pairV 1 2) = g (pairV 0 3) := by
      have h : k 0 * (g (pairV 0 1) - g (pairV 1 2)) = 0 := by
        rw [hvu] at hp12; linear_combination hp12
      rw [← hA]; exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hk0nz)).symm
    rcases hDE with hD0 | hE0
    · exact hCnz (by rw [← hD, hD0])
    · exact hCnz (neg_eq_zero.mp (by rw [← hEC, hE0]))
  rw [hC, mul_zero, zero_add] at hp14
  left
  refine ⟨hp0, hp1, hp2, hp3, fun n ↦ by fin_cases n <;> assumption, hd0, ?_⟩
  by_cases hB : g (pairV 0 2) = 0
  · rcases hW4.2 hB with hA | hD
    · by_cases hD : g (pairV 1 2) = 0
      · right; right; left; intro v hv
        have hE' : g (pairV 1 3) = c := by linear_combination hsum2 - hA - hB - hC - hD - hF
        rcases weight_two_cases_kc v hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [hA, hB, hC, hD, hE', hF,
            show pairV 0 1 ≠ pairV 1 3 by decide, show pairV 0 2 ≠ pairV 1 3 by decide,
            show pairV 0 3 ≠ pairV 1 3 by decide, show pairV 1 2 ≠ pairV 1 3 by decide,
            show pairV 2 3 ≠ pairV 1 3 by decide]
      · have hE : g (pairV 1 3) = 0 := hDE.resolve_left hD
        right; left; intro v hv
        have hD' : g (pairV 1 2) = c := by linear_combination hsum2 - hA - hB - hC - hE - hF
        rcases weight_two_cases_kc v hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [hA, hB, hC, hD', hE, hF,
            show pairV 0 1 ≠ pairV 1 2 by decide, show pairV 0 2 ≠ pairV 1 2 by decide,
            show pairV 0 3 ≠ pairV 1 2 by decide, show pairV 1 3 ≠ pairV 1 2 by decide,
            show pairV 2 3 ≠ pairV 1 2 by decide]
    · by_cases hA : g (pairV 0 1) = 0
      · right; right; left; intro v hv
        have hE' : g (pairV 1 3) = c := by linear_combination hsum2 - hA - hB - hC - hD - hF
        rcases weight_two_cases_kc v hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [hA, hB, hC, hD, hE', hF,
            show pairV 0 1 ≠ pairV 1 3 by decide, show pairV 0 2 ≠ pairV 1 3 by decide,
            show pairV 0 3 ≠ pairV 1 3 by decide, show pairV 1 2 ≠ pairV 1 3 by decide,
            show pairV 2 3 ≠ pairV 1 3 by decide]
      · have hk0 : k 0 = 0 := by
          rw [hB, mul_zero, add_zero] at hp02
          exact (mul_eq_zero.mp (by linear_combination -hp02)).resolve_right hA
        have hk2nz : k 2 ≠ 0 := h02nz.resolve_left (not_not.mpr hk0)
        have hE : g (pairV 1 3) = 0 := (mul_eq_zero.mp hp14).resolve_left hk2nz
        left; intro v hv
        have hA' : g (pairV 0 1) = c := by linear_combination hsum2 - hB - hC - hD - hE - hF
        rcases weight_two_cases_kc v hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [hA', hB, hC, hD, hE, hF,
            show pairV 0 2 ≠ pairV 0 1 by decide, show pairV 0 3 ≠ pairV 0 1 by decide,
            show pairV 1 2 ≠ pairV 0 1 by decide, show pairV 1 3 ≠ pairV 0 1 by decide,
            show pairV 2 3 ≠ pairV 0 1 by decide]
  · obtain ⟨hA, hD⟩ := hW4.1 hB
    have hDnz : g (pairV 1 2) ≠ 0 := by rw [hD]; exact neg_ne_zero.mpr hB
    have hE : g (pairV 1 3) = 0 := hDE.resolve_left hDnz
    have hBc : g (pairV 0 2) = -c := by linear_combination -hsum2 + hA + hD + hC + hE + hF
    right; right; right
    refine ⟨by rw [hA, hBc, neg_neg], hBc, by rw [hD, hBc, neg_neg], hC, hE, hF⟩

end KernelClassHelpers

section MainClassification

variable {K : Type*} [Field K]

/-- **Complete `K`-Valued `HasLeftKernelK` Classification (ALL degrees `d ≤ 16`):**
any `g : Vertex 4 → K` with `∑_{wt=1} g = a ≠ 0`, `∑_{wt=2} g = c`, `∑_{wt=3} g = d`,
and `∀ i : Fin 5, HasLeftKernelK g i` belongs to one of four explicit families:
(1) the cube-root-of-unity class `p = a(1, ζ, ζ², 1)` with all weight-2/3 entries zero,
(2) `IsTwoSingletonGrad a c d g`,
(3) `IsEndpointSingletonGrad a c d g`, or
(4) `IsInteriorSingletonGrad a c d g`. -/
theorem hasLeftKernelK_classification {g : Vertex 4 → K} {a c d : K} (ha : a ≠ 0)
    (hsum1 : g (singV 0) + g (singV 1) + g (singV 2) + g (singV 3) = a)
    (hsum2 : g (pairV 0 1) + g (pairV 0 2) + g (pairV 0 3) +
      g (pairV 1 2) + g (pairV 1 3) + g (pairV 2 3) = c)
    (hsum3 : g (lagW3 0) + g (lagW3 1) + g (lagW3 2) + g (lagW3 3) = d)
    (hker : ∀ i : Fin 5, HasLeftKernelK g i) :
    (∃ ζ : K, ζ ^ 2 + ζ + 1 = 0 ∧
      g (singV 0) = a ∧ g (singV 1) = a * ζ ∧ g (singV 2) = a * ζ ^ 2 ∧ g (singV 3) = a ∧
      (∀ v : Vertex 4, weight v = 2 → g v = 0) ∧
      (∀ k : Fin 4, g (lagW3 k) = 0)) ∨
    IsTwoSingletonGrad a c d g ∨
    IsEndpointSingletonGrad a c d g ∨
    IsInteriorSingletonGrad a c d g := by
  have hsum1_rev : (g ∘ revVertex) (singV 0) + (g ∘ revVertex) (singV 1) +
      (g ∘ revVertex) (singV 2) + (g ∘ revVertex) (singV 3) = a := by
    simp only [Function.comp_def, revVertex_singV,
      show (0 : Fin 4).rev = 3 by rfl, show (1 : Fin 4).rev = 2 by rfl,
      show (2 : Fin 4).rev = 1 by rfl, show (3 : Fin 4).rev = 0 by rfl]
    linear_combination hsum1
  have hsum2_rev : (g ∘ revVertex) (pairV 0 1) + (g ∘ revVertex) (pairV 0 2) +
      (g ∘ revVertex) (pairV 0 3) + (g ∘ revVertex) (pairV 1 2) +
      (g ∘ revVertex) (pairV 1 3) + (g ∘ revVertex) (pairV 2 3) = c := by
    simp only [Function.comp_def, revVertex_pairV_kc,
      show (0 : Fin 4).rev = 3 by rfl, show (1 : Fin 4).rev = 2 by rfl,
      show (2 : Fin 4).rev = 1 by rfl, show (3 : Fin 4).rev = 0 by rfl]
    linear_combination hsum2
  have hsum3_rev : (g ∘ revVertex) (lagW3 0) + (g ∘ revVertex) (lagW3 1) +
      (g ∘ revVertex) (lagW3 2) + (g ∘ revVertex) (lagW3 3) = d := by
    simp only [Function.comp_def, revVertex_lagW3,
      show (0 : Fin 4).rev = 3 by rfl, show (1 : Fin 4).rev = 2 by rfl,
      show (2 : Fin 4).rev = 1 by rfl, show (3 : Fin 4).rev = 0 by rfl]
    linear_combination hsum3
  have hker_rev : ∀ i : Fin 5, HasLeftKernelK (g ∘ revVertex) i := hasLeftKernelK_rev hker
  by_cases h0 : g (singV 0) = 0 <;>
  by_cases h1 : g (singV 1) = 0 <;>
  by_cases h2 : g (singV 2) = 0 <;>
  by_cases h3 : g (singV 3) = 0
  · exact absurd (by linear_combination -hsum1 + h0 + h1 + h2 + h3 : a = 0) ha
  · right; right; left
    exact isEndpointSingletonGrad_of_rev_kc (one_endpoint_p0_kc ha hsum1_rev hsum2_rev hsum3_rev hker_rev
      (by simpa [Function.comp_def, revVertex_singV] using h2)
      (by simpa [Function.comp_def, revVertex_singV] using h1)
      (by simpa [Function.comp_def, revVertex_singV] using h0))
  · right; right; right
    exact isInteriorSingletonGrad_of_rev_kc (one_interior_p1_kc ha hsum1_rev hsum2_rev hsum3_rev hker_rev
      (by simpa [Function.comp_def, revVertex_singV] using h3)
      (by simpa [Function.comp_def, revVertex_singV] using h1)
      (by simpa [Function.comp_def, revVertex_singV] using h0))
  · right; left
    exact isTwoSingletonGrad_of_rev_kc (two_sing_01_kc ha hsum1_rev hsum2_rev hsum3_rev hker_rev
      (by simpa [Function.comp_def, revVertex_singV] using h3)
      (by simpa [Function.comp_def, revVertex_singV] using h2)
      (by simpa [Function.comp_def, revVertex_singV] using h1)
      (by simpa [Function.comp_def, revVertex_singV] using h0))
  · right; right; right
    exact one_interior_p1_kc ha hsum1 hsum2 hsum3 hker h0 h2 h3
  · right; left
    exact isTwoSingletonGrad_of_rev_kc (two_sing_02_kc hsum1_rev hsum2_rev hsum3_rev hker_rev
      (by simpa [Function.comp_def, revVertex_singV] using h3)
      (by simpa [Function.comp_def, revVertex_singV] using h2)
      (by simpa [Function.comp_def, revVertex_singV] using h1)
      (by simpa [Function.comp_def, revVertex_singV] using h0))
  · right; left
    exact two_sing_12_kc ha hsum1 hsum2 hsum3 hker h0 h1 h2 h3
  · exact absurd (Or.inl ⟨h0, h1, h2, h3⟩) (not_three_nonzero_singletons_K ha hsum1 hker)
  · right; right; left
    exact one_endpoint_p0_kc ha hsum1 hsum2 hsum3 hker h1 h2 h3
  · right; left
    exact two_sing_03_kc hsum1 hsum2 hsum3 hker h0 h1 h2 h3
  · right; left
    exact two_sing_02_kc hsum1 hsum2 hsum3 hker h0 h1 h2 h3
  · exact absurd (Or.inr (Or.inl ⟨h0, h1, h2, h3⟩)) (not_three_nonzero_singletons_K ha hsum1 hker)
  · right; left
    exact two_sing_01_kc ha hsum1 hsum2 hsum3 hker h0 h1 h2 h3
  · exact absurd (Or.inr (Or.inr (Or.inl ⟨h0, h1, h2, h3⟩))) (not_three_nonzero_singletons_K ha hsum1 hker)
  · exact absurd (Or.inr (Or.inr (Or.inr ⟨h0, h1, h2, h3⟩))) (not_three_nonzero_singletons_K ha hsum1 hker)
  · left
    exact four_nonzero_singletons_class_K ha hsum1 hker h0 h1 h2 h3

/-- **Corollary 1 (Case `∃ q, g (lagW3 q) ≠ 0`):**
if `g bot4V = 0`, `∑_{wt=1} g = a ≠ 0`, `∀ i, HasLeftKernelK g i`, and `∃ q, g (lagW3 q) ≠ 0`,
then EITHER `g` OR `g ∘ revVertex` satisfies `(∀ v, v 0 = false → g v = 0) ∧ g (pairV 0 3) = 0`! -/
theorem facet0_or_rev_of_lagW3_ne_zero {g : Vertex 4 → K} {a : K} (ha : a ≠ 0)
    (hbot : g bot4V = 0)
    (hsum1 : g (singV 0) + g (singV 1) + g (singV 2) + g (singV 3) = a)
    (hker : ∀ i : Fin 5, HasLeftKernelK g i)
    (hw3 : ∃ q : Fin 4, g (lagW3 q) ≠ 0) :
    ((∀ v : Vertex 4, v 0 = false → g v = 0) ∧ g (pairV 0 3) = 0) ∨
    ((∀ v : Vertex 4, v 0 = false → (g ∘ revVertex) v = 0) ∧ (g ∘ revVertex) (pairV 0 3) = 0) := by
  let c : K := g (pairV 0 1) + g (pairV 0 2) + g (pairV 0 3) +
    g (pairV 1 2) + g (pairV 1 3) + g (pairV 2 3)
  let d : K := g (lagW3 0) + g (lagW3 1) + g (lagW3 2) + g (lagW3 3)
  rcases hasLeftKernelK_classification ha hsum1 (c := c) rfl (d := d) rfl hker with
    ⟨_, _, _, _, _, _, _, ht⟩ | ⟨_, _, _, _, _, _, _, _, ht, _⟩ | hend | hint
  · obtain ⟨q, hq⟩ := hw3; exact absurd (ht q) hq
  · obtain ⟨q, hq⟩ := hw3; exact absurd (ht q) hq
  · have hcheck (g' : Vertex 4 → K)
        (hbot' : g' bot4V = 0)
        (hp1 : g' (singV 1) = 0) (hp2 : g' (singV 2) = 0) (hp3 : g' (singV 3) = 0)
        (ht0 : g' (lagW3 0) = 0) (ht2 : g' (lagW3 2) = 0) (ht3 : g' (lagW3 3) = 0)
        (hq12 : g' (pairV 1 2) = 0) (hq13 : g' (pairV 1 3) = 0) (hq23 : g' (pairV 2 3) = 0)
        (hq03 : g' (pairV 0 3) = 0) :
        (∀ v : Vertex 4, v 0 = false → g' v = 0) ∧ g' (pairV 0 3) = 0 := by
      refine ⟨fun v hv0 ↦ ?_, hq03⟩
      have hv_cases : v = bot4V ∨ v = singV 1 ∨ v = singV 2 ∨ v = singV 3 ∨
          v = pairV 1 2 ∨ v = pairV 1 3 ∨ v = pairV 2 3 ∨ v = lagW3 0 := by
        revert v hv0; decide
      rcases hv_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    rcases hend with ⟨_, hp1, hp2, hp3, ht0, ht1, ht2, ht3, hpair⟩ |
                     ⟨hp0, hp1, hp2, _, ht0, ht1, ht2, ht3, hpair⟩
    · have hd_ne : d ≠ 0 := by
        obtain ⟨q, hq⟩ := hw3
        fin_cases q
        · exact absurd ht0 hq
        · simpa [ht1] using hq
        · exact absurd ht2 hq
        · exact absurd ht3 hq
      left
      rcases hpair with hq | hq | ⟨_, hd0⟩
      · exact hcheck g hbot hp1 hp2 hp3 ht0 ht2 ht3
          (by simpa [show pairV 1 2 ≠ pairV 0 1 by decide] using hq (pairV 1 2) (by decide))
          (by simpa [show pairV 1 3 ≠ pairV 0 1 by decide] using hq (pairV 1 3) (by decide))
          (by simpa [show pairV 2 3 ≠ pairV 0 1 by decide] using hq (pairV 2 3) (by decide))
          (by simpa [show pairV 0 3 ≠ pairV 0 1 by decide] using hq (pairV 0 3) (by decide))
      · exact hcheck g hbot hp1 hp2 hp3 ht0 ht2 ht3
          (by simpa [show pairV 1 2 ≠ pairV 0 2 by decide] using hq (pairV 1 2) (by decide))
          (by simpa [show pairV 1 3 ≠ pairV 0 2 by decide] using hq (pairV 1 3) (by decide))
          (by simpa [show pairV 2 3 ≠ pairV 0 2 by decide] using hq (pairV 2 3) (by decide))
          (by simpa [show pairV 0 3 ≠ pairV 0 2 by decide] using hq (pairV 0 3) (by decide))
      · exact absurd hd0 hd_ne
    · have hd_ne : d ≠ 0 := by
        obtain ⟨q, hq⟩ := hw3
        fin_cases q
        · exact absurd ht0 hq
        · exact absurd ht1 hq
        · simpa [ht2] using hq
        · exact absurd ht3 hq
      right
      have hbot_rev : (g ∘ revVertex) bot4V = 0 := by
        have : revVertex bot4V = bot4V := by decide
        simpa [Function.comp_def, this] using hbot
      rcases hpair with hq | hq | ⟨_, hd0⟩
      · exact hcheck (g ∘ revVertex) hbot_rev
          (by simpa [Function.comp_def, revVertex_singV] using hp2)
          (by simpa [Function.comp_def, revVertex_singV] using hp1)
          (by simpa [Function.comp_def, revVertex_singV] using hp0)
          (by simpa [Function.comp_def, revVertex_lagW3] using ht3)
          (by simpa [Function.comp_def, revVertex_lagW3] using ht1)
          (by simpa [Function.comp_def, revVertex_lagW3] using ht0)
          (by simpa [Function.comp_def, revVertex_pairV_kc, show pairV 1 2 ≠ pairV 2 3 by decide] using hq (pairV 1 2) (by decide))
          (by simpa [Function.comp_def, revVertex_pairV_kc, show pairV 0 2 ≠ pairV 2 3 by decide] using hq (pairV 0 2) (by decide))
          (by simpa [Function.comp_def, revVertex_pairV_kc, show pairV 0 1 ≠ pairV 2 3 by decide] using hq (pairV 0 1) (by decide))
          (by simpa [Function.comp_def, revVertex_pairV_kc, show pairV 0 3 ≠ pairV 2 3 by decide] using hq (pairV 0 3) (by decide))
      · exact hcheck (g ∘ revVertex) hbot_rev
          (by simpa [Function.comp_def, revVertex_singV] using hp2)
          (by simpa [Function.comp_def, revVertex_singV] using hp1)
          (by simpa [Function.comp_def, revVertex_singV] using hp0)
          (by simpa [Function.comp_def, revVertex_lagW3] using ht3)
          (by simpa [Function.comp_def, revVertex_lagW3] using ht1)
          (by simpa [Function.comp_def, revVertex_lagW3] using ht0)
          (by simpa [Function.comp_def, revVertex_pairV_kc, show pairV 1 2 ≠ pairV 1 3 by decide] using hq (pairV 1 2) (by decide))
          (by simpa [Function.comp_def, revVertex_pairV_kc, show pairV 0 2 ≠ pairV 1 3 by decide] using hq (pairV 0 2) (by decide))
          (by simpa [Function.comp_def, revVertex_pairV_kc, show pairV 0 1 ≠ pairV 1 3 by decide] using hq (pairV 0 1) (by decide))
          (by simpa [Function.comp_def, revVertex_pairV_kc, show pairV 0 3 ≠ pairV 1 3 by decide] using hq (pairV 0 3) (by decide))
      · exact absurd hd0 hd_ne
  · rcases hint with ⟨_, _, _, _, ht, _, _⟩ | ⟨_, _, _, _, ht, _, _⟩ <;>
      (obtain ⟨q, hq⟩ := hw3; exact absurd (ht q) hq)

/-- **Corollary 2 (Case `c = 0` and `∀ q, g (lagW3 q) = 0`):**
EVERY weight-2 entry vanishes (`∀ v : Vertex 4, weight v = 2 → g v = 0`), AND `g` is either
the cube-root-of-unity class `p = a(1, ζ, ζ², 1)` OR has at most two nonzero singletons! -/
theorem sing_only_of_c_d_zero {g : Vertex 4 → K} {a : K} (ha : a ≠ 0)
    (hsum1 : g (singV 0) + g (singV 1) + g (singV 2) + g (singV 3) = a)
    (hsum2 : g (pairV 0 1) + g (pairV 0 2) + g (pairV 0 3) +
      g (pairV 1 2) + g (pairV 1 3) + g (pairV 2 3) = 0)
    (hsum3 : g (lagW3 0) + g (lagW3 1) + g (lagW3 2) + g (lagW3 3) = 0)
    (hker : ∀ i : Fin 5, HasLeftKernelK g i) :
    (∀ v : Vertex 4, weight v = 2 → g v = 0) ∧
    (∀ q : Fin 4, g (lagW3 q) = 0) ∧
    ((∃ ζ : K, ζ ^ 2 + ζ + 1 = 0 ∧
        g (singV 0) = a ∧ g (singV 1) = a * ζ ∧ g (singV 2) = a * ζ ^ 2 ∧ g (singV 3) = a) ∨
     (∃ k₁ k₂ : Fin 4, k₁ ≠ k₂ ∧ g (singV k₁) = 0 ∧ g (singV k₂) = 0)) := by
  rcases hasLeftKernelK_classification ha hsum1 hsum2 hsum3 hker with
    ⟨ζ, hζ, hp0, hp1, hp2, hp3, hq, ht⟩ |
    ⟨r, s, hrs, _, _, _, hother, hq, ht, _⟩ | hend | hint
  · exact ⟨hq, ht, Or.inl ⟨ζ, hζ, hp0, hp1, hp2, hp3⟩⟩
  · refine ⟨fun v hv ↦ by simpa using hq v hv, ht, Or.inr ?_⟩
    have hex : ∃ k₁ k₂ : Fin 4, k₁ ≠ k₂ ∧ k₁ ≠ r ∧ k₁ ≠ s ∧ k₂ ≠ r ∧ k₂ ≠ s :=
      (by decide : ∀ r s : Fin 4, r < s → ∃ k₁ k₂ : Fin 4, k₁ ≠ k₂ ∧ k₁ ≠ r ∧ k₁ ≠ s ∧ k₂ ≠ r ∧ k₂ ≠ s) r s hrs
    obtain ⟨k₁, k₂, hne, h1r, h1s, h2r, h2s⟩ := hex
    exact ⟨k₁, k₂, hne, hother k₁ h1r h1s, hother k₂ h2r h2s⟩
  · rcases hend with ⟨_, hp1, hp2, hp3, ht0, ht1, ht2, ht3, hq⟩ |
                     ⟨hp0, hp1, hp2, _, ht0, ht1, ht2, ht3, hq⟩
    · refine ⟨?_, fun q ↦ by fin_cases q <;> assumption, Or.inr ⟨1, 2, by decide, hp1, hp2⟩⟩
      rcases hq with hq | hq | ⟨hq, _⟩ <;> exact fun v hv ↦ by simpa using hq v hv
    · refine ⟨?_, fun q ↦ by fin_cases q <;> assumption, Or.inr ⟨0, 1, by decide, hp0, hp1⟩⟩
      rcases hq with hq | hq | ⟨hq, _⟩ <;> exact fun v hv ↦ by simpa using hq v hv
  · rcases hint with ⟨hp0, _, hp2, hp3, ht, _, hq⟩ | ⟨hp0, hp1, _, hp3, ht, _, hq⟩
    · refine ⟨?_, ht, Or.inr ⟨0, 2, by decide, hp0, hp2⟩⟩
      rcases hq with hq | hq | hq | ⟨h01, h02, h12, h03, h13, h23⟩
      · exact fun v hv ↦ by simpa using hq v hv
      · exact fun v hv ↦ by simpa using hq v hv
      · exact fun v hv ↦ by simpa using hq v hv
      · intro v hv
        rcases weight_two_cases_kc v hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [h01, h02, h12, h03, h13, h23]
    · refine ⟨?_, ht, Or.inr ⟨0, 1, by decide, hp0, hp1⟩⟩
      rcases hq with hq | hq | hq | ⟨h12, h13, h23, h01, h02, h03⟩
      · exact fun v hv ↦ by simpa using hq v hv
      · exact fun v hv ↦ by simpa using hq v hv
      · exact fun v hv ↦ by simpa using hq v hv
      · intro v hv
        rcases weight_two_cases_kc v hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [h01, h02, h03, h12, h13, h23]

end MainClassification

end IntegrableSystems.BHCC.GlobalO1Branch2
