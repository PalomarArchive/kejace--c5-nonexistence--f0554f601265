module

public import IntegrableSystems.BHCC.GlobalO1Branch2.OneStepBotTopDiscAllDeg

/-!
# World I Rank-1 Exclusion — Singleton Classification, All-Nonzero Rows, and Two-Zero Rows (`d ≤ 16`)

This module proves:
1. **`singletonBlock_eq_zero_cubeRoot_K`**: `singletonBlock r p = 0` over any field `K` forces
   `p = p₀ * (1, ζ, ζ², 1)` and `r = p₀⁻¹ * (1, ζ², ζ, 1)` with `ζ² + ζ + 1 = 0`.
2. **`rank1_M1_cases`**: every Rank-1 configuration `LFormK g h1 i = C (s i) * L₀` with
   `singletonBlock r p ≠ 0` falls into one of:
   - **(C1) All five rows nonzero:** `∀ i, s i ≠ 0`, `∀ k, p k ≠ 0`, `¬ ∃ r', singletonBlock r' p = 0`;
   - **(C2) Two zero rows (`k₀ = 1`):** `s = (0, 0, v, v, v)` (`v ≠ 0`), `r = (r₃, -r₂-r₃, r₂, r₃)`,
     `p = (r₃⁻¹, -(r₂+r₃)/(r₂ r₃), r₂⁻¹, r₃⁻¹)`;
   - **(C2') Mirror (`k₀ = 2`)** of (C2) under `revDirPoly`;
   - **(C3) Four zero rows (`k₀ = 0`, `n₀ = 0, R_bot = 0`):** `s = (u, 0, 0, 0, 0)` (`u ≠ 0`),
     `p = (0, a, -a, a)`, `r = (0, a⁻¹, -a⁻¹, a⁻¹)`;
   - **(C3') Mirror (`k₀ = 3`)** of (C3) under `revDirPoly`.
3. **`not_worldI_rank1_all_nonzero`**: closes (C1) in ALL degrees `d ≤ 16` via the five explicit
   denominator-free columns of `C(g)⁻¹` (`h_c = 0` → `E₁ × E₁` kills `b_q, Q_{q₁,q₂}` → `E₁ × E₂`
   forces `H[bot4V, singV k] * I = zeroDiagMat * C(g)`, contradicting `S₁(0) ≠ 0`).
4. **`not_worldI_rank1_zero_two`**: closes (C2) (and hence (C2') via `revDirPoly`) in ALL degrees
   `d ≤ 16` via the `4 × 4` invertible minor of `U₁(lagW3)` (`h_c = 0` → 6-line cascade `g(pairV) = 0`
   → `hessFormK i = h1(bot4V)⁻¹ * L_i * L_{m,i}` → `L_{m,2} = L_{m,3} = L_{m,4}` → `m(singV k) = 0`,
   contradicting `S₁(0) ≠ 0`).
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2

open Cube MvPolynomial Function Matrix
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
  (singV pairV ell zeroDiagMat singletonBlock singletonBlock_row_sub
   revVertex revInitVertex singInit revDirPoly revDirPoly_involutive
   eval_revDirPoly pderiv_revDirPoly degreeOf_revDirPoly isMultiAffine_revDirPoly
   revVertex_singV revVertex_lagW3 revVertex_involutive weight_revVertex
   consistent5_revDirPoly)
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1

/-! ## 1. `K`-Valued Singleton-Block Classification (`M₁ = 0` & Rank-1 Cases) -/

section SingletonBlockClass

variable {K : Type*} [Field K]

/-- General coefficient formula for `LFormK g h i` on ANY initial vertex `M : InitialVertex 4`. -/
theorem coeff_LFormK_general (g h : Vertex 4 → K) (i : Fin 5) (M : Cube.InitialVertex 4) :
    (LFormK g h i).coeff (Finsupp.single M 1) =
      (if M.val i = true then h (Fin.removeNth i M.val) else 0) -
      ∑ j ∈ Finset.univ.erase i,
        if M.val j = false then h (lagW3 (ell i j)) * g (Fin.removeNth j M.val) else 0 := by
  classical
  rw [(LFormK_isLinear g h i).coeff_eq_eval_single, LFormK_eq_sum_UFormK, map_sum]
  have hU_ev (v : Vertex 4) (hv : v ≠ top4V) :
      MvPolynomial.eval (Pi.single M 1) (UFormK g i v) =
        if hlt : weight (Fin.insertNth i true v : Vertex 5) < 4 then
          if (⟨Fin.insertNth i true v, hlt⟩ : Cube.InitialVertex 4) = M then 1 else 0
        else
          let j := missCoord (Fin.insertNth i true v)
          if M.val j = false then -g (Fin.removeNth j M.val) else 0 := by
    unfold UFormK
    by_cases hlt : weight (Fin.insertNth i true v : Vertex 5) < 4
    · rw [dite_eq_left hlt, dite_eq_left hlt, eval_X, Pi.single_apply]
    · have heq4 : weight (Fin.insertNth i true v : Vertex 5) = 4 := by
        have hwt_t : ∀ (i' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth i' true v' : Vertex 5) = weight v' + 1 := by decide
        have hle4 := Cube.CountingCompletion.weight_le v
        have hne4 : weight v ≠ 4 := fun h4 ↦ hv ((weightFin5_eq_four_iff v).mp (Fin.ext h4))
        have := hwt_t i v; omega
      rw [dite_eq_right hlt, dite_eq_right hlt, ite_eq_left heq4]
      set j := missCoord (Fin.insertNth i true v)
      rw [eval_ZFormK]
      by_cases hMj : M.val j = false
      · rw [ite_eq_left hMj]
        have hrem_ne : (Fin.removeNth j M.val : Vertex 4) ≠ top4V := by
          intro htop
          have hwt : weight M.val = weight (Fin.removeNth j M.val : Vertex 4) := by
            have hins : (Fin.insertNth j false (Fin.removeNth j M.val) : Vertex 5) = M.val := by
              rw [← hMj, Fin.insertNth_self_removeNth]
            have hwf : ∀ (j' : Fin 5) (w : Vertex 4), weight (Fin.insertNth j' false w : Vertex 5) = weight w := by decide
            conv_lhs => rw [← hins]
            exact hwf j _
          have hlt4 := M.property
          rw [htop] at hwt
          have hw4 : weight top4V = 4 := by decide
          omega
        rw [Finset.sum_eq_single (Fin.removeNth j M.val)]
        · have heq : (⟨Fin.insertNth j false (Fin.removeNth j M.val), lower4_of_ne_top j hrem_ne⟩ :
              Cube.InitialVertex 4) = M := Subtype.ext (by
                show (Fin.insertNth j false (Fin.removeNth j M.val) : Vertex 5) = M.val
                rw [← hMj, Fin.insertNth_self_removeNth])
          rw [dite_eq_left hrem_ne, heq, Pi.single_eq_same, mul_one]
        · intro w _ hwne
          by_cases hwt : w = top4V
          · subst hwt; simp
          · have hne : (⟨Fin.insertNth j false w, lower4_of_ne_top j hwt⟩ : Cube.InitialVertex 4) ≠ M := fun h0 ↦ by
              apply hwne
              have := congrArg (fun N : Cube.InitialVertex 4 ↦ Fin.removeNth j N.val) h0
              simpa using this
            simp [dite_eq_left hwt, Pi.single_eq_of_ne hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · rw [ite_eq_right hMj, neg_eq_zero]
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        by_cases hwt : w = top4V
        · subst hwt; simp
        · have hne : (⟨Fin.insertNth j false w, lower4_of_ne_top j hwt⟩ : Cube.InitialVertex 4) ≠ M := fun h0 ↦ by
            apply hMj
            have := congrArg (fun N : Cube.InitialVertex 4 ↦ N.val j) h0
            simpa using this.symm
          simp [dite_eq_left hwt, Pi.single_eq_of_ne hne]
  have hsplit : (Finset.univ : Finset (Vertex 4)).erase top4V =
      ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ weight v < 3) ∪
      Finset.image lagW3 Finset.univ := by
    ext v; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_filter, Finset.mem_image]
    revert v; decide
  have hdisj : Disjoint (((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ weight v < 3))
      (Finset.image lagW3 Finset.univ) := by decide
  rw [hsplit, Finset.sum_union hdisj]
  have hwt_true : ∀ (i' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth i' true v' : Vertex 5) = weight v' + 1 := by decide
  have hpart1 : (∑ v ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ weight v < 3),
        MvPolynomial.eval (Pi.single M 1) (C (h v) * UFormK g i v)) =
      if M.val i = true then h (Fin.removeNth i M.val) else 0 := by
    by_cases hMi : M.val i = true
    · rw [ite_eq_left hMi]
      have hrem_lt3 : weight (Fin.removeNth i M.val : Vertex 4) < 3 := by
        have hins : (Fin.insertNth i true (Fin.removeNth i M.val) : Vertex 5) = M.val := by
          rw [← hMi, Fin.insertNth_self_removeNth]
        have h1 := hwt_true i (Fin.removeNth i M.val)
        rw [hins] at h1; have := M.property; omega
      have hrem_ne : (Fin.removeNth i M.val : Vertex 4) ≠ top4V := fun h0 ↦ by
        rw [h0] at hrem_lt3
        have hw4 : weight top4V = 4 := by decide
        omega
      rw [Finset.sum_eq_single (Fin.removeNth i M.val)]
      · rw [map_mul, eval_C, hU_ev _ hrem_ne]
        have hlt4 : weight (Fin.insertNth i true (Fin.removeNth i M.val) : Vertex 5) < 4 := by
          rw [hwt_true]; omega
        rw [dite_eq_left hlt4]
        have heq : (⟨Fin.insertNth i true (Fin.removeNth i M.val), hlt4⟩ : Cube.InitialVertex 4) = M :=
          Subtype.ext (by show (Fin.insertNth i true (Fin.removeNth i M.val) : Vertex 5) = M.val
                          rw [← hMi, Fin.insertNth_self_removeNth])
        rw [ite_eq_left heq, mul_one]
      · intro v hv hvne
        have hvtop : v ≠ top4V := Finset.ne_of_mem_erase (Finset.mem_filter.mp hv).1
        have hvlt3 : weight v < 3 := (Finset.mem_filter.mp hv).2
        have hlt4 : weight (Fin.insertNth i true v : Vertex 5) < 4 := by rw [hwt_true]; omega
        rw [map_mul, eval_C, hU_ev v hvtop, dite_eq_left hlt4]
        have hne : (⟨Fin.insertNth i true v, hlt4⟩ : Cube.InitialVertex 4) ≠ M := fun h0 ↦ by
          apply hvne
          have := congrArg (fun N : Cube.InitialVertex 4 ↦ Fin.removeNth i N.val) h0
          simpa using this
        rw [ite_eq_right hne, mul_zero]
      · intro hm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hrem_ne, Finset.mem_univ _⟩, hrem_lt3⟩) hm
    · rw [ite_eq_right hMi]
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hvtop : v ≠ top4V := Finset.ne_of_mem_erase (Finset.mem_filter.mp hv).1
      have hvlt3 : weight v < 3 := (Finset.mem_filter.mp hv).2
      have hlt4 : weight (Fin.insertNth i true v : Vertex 5) < 4 := by rw [hwt_true]; omega
      rw [map_mul, eval_C, hU_ev v hvtop, dite_eq_left hlt4]
      have hne : (⟨Fin.insertNth i true v, hlt4⟩ : Cube.InitialVertex 4) ≠ M := fun h0 ↦ by
        apply hMi
        have := congrArg (fun N : Cube.InitialVertex 4 ↦ N.val i) h0
        simpa using this.symm
      rw [ite_eq_right hne, mul_zero]
  have hpart2 : (∑ v ∈ Finset.image lagW3 Finset.univ,
        MvPolynomial.eval (Pi.single M 1) (C (h v) * UFormK g i v)) =
      -(∑ j ∈ Finset.univ.erase i,
        if M.val j = false then h (lagW3 (ell i j)) * g (Fin.removeNth j M.val) else 0) := by
    have hinj : Function.Injective lagW3 := by decide
    rw [Finset.sum_image (fun a _ b _ hab ↦ hinj hab), ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun q _ ↦ i.succAbove q)
      (fun q _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne i q, Finset.mem_univ _⟩)
      (fun q₁ _ q₂ _ he ↦ Fin.succAbove_right_injective he)
      (fun j hj ↦ ⟨ell i j, Finset.mem_univ _, by
        have hji := Finset.ne_of_mem_erase hj
        have : ∀ (i' j' : Fin 5), j' ≠ i' → i'.succAbove (ell i' j') = j' := by decide
        exact this i j hji⟩)
      (fun q _ ↦ ?_)
    have htop : lagW3 q ≠ top4V := by revert q; decide
    have hnotlt : ¬ weight (Fin.insertNth i true (lagW3 q) : Vertex 5) < 4 := by
      rw [hwt_true]; have : ∀ q' : Fin 4, weight (lagW3 q') = 3 := by decide
      rw [this q]; omega
    have hmiss : ∀ (i' : Fin 5) (q' : Fin 4), missCoord (Fin.insertNth i' true (lagW3 q')) = i'.succAbove q' := by decide
    have hell : ∀ (i' : Fin 5) (q' : Fin 4), ell i' (i'.succAbove q') = q' := by decide
    rw [map_mul, eval_C, hU_ev (lagW3 q) htop, dite_eq_right hnotlt, hmiss i q, hell i q]
    by_cases hMf : M.val (i.succAbove q) = false
    · rw [ite_eq_left hMf, ite_eq_left hMf]; ring
    · rw [ite_eq_right hMf, ite_eq_right hMf, mul_zero, neg_zero]
  rw [hpart1, hpart2]; ring

/-- If `singletonBlock r p = 0` (`zeroDiagMat r * zeroDiagMat p = 1`) over any field `K`,
then `p 0 ≠ 0` and there exists `ζ : K` with `ζ² + ζ + 1 = 0`,
`p = ![p 0, p 0 * ζ, p 0 * ζ², p 0]`, and `r = ![(p 0)⁻¹, (p 0)⁻¹ * ζ², (p 0)⁻¹ * ζ, (p 0)⁻¹]`. -/
theorem singletonBlock_eq_zero_cubeRoot_K {r p : Fin 4 → K}
    (hM : singletonBlock r p = 0) :
    p 0 ≠ 0 ∧ ∃ ζ : K, ζ ^ 2 + ζ + 1 = 0 ∧
      (p 1 = p 0 * ζ ∧ p 2 = p 0 * ζ ^ 2 ∧ p 3 = p 0) ∧
      (r 0 = (p 0)⁻¹ ∧ r 1 = (p 0)⁻¹ * ζ ^ 2 ∧ r 2 = (p 0)⁻¹ * ζ ∧ r 3 = (p 0)⁻¹) := by
  have hent (i j : Fin 5) : (zeroDiagMat r * zeroDiagMat p) i j = if i = j then 1 else 0 := by
    have h := congrFun (congrFun hM i) j
    simp only [singletonBlock, Matrix.sub_apply, Matrix.one_apply, Matrix.zero_apply] at h
    exact (sub_eq_zero.mp h).symm
  have hrp (n : Fin 4) : r n * p n = 1 := by
    have h := singletonBlock_row_sub r p n n.castSucc
    have h1 := congrFun (congrFun hM n.castSucc) n.castSucc
    have h2 := congrFun (congrFun hM n.succ) n.castSucc
    simp only [Matrix.zero_apply] at h1 h2
    rw [h1, h2, sub_self, ite_eq_left rfl, ite_eq_right (Fin.ne_of_lt Fin.castSucc_lt_succ), sub_zero, mul_one] at h
    exact (sub_eq_zero.mp h.symm).symm
  have hpne (n : Fin 4) : p n ≠ 0 := fun h0 ↦ by have := hrp n; rw [h0, mul_zero] at this; exact zero_ne_one this
  have hrne (n : Fin 4) : r n ≠ 0 := fun h0 ↦ by have := hrp n; rw [h0, zero_mul] at this; exact zero_ne_one this
  have hreq (n : Fin 4) : r n = (p n)⁻¹ := by
    have := hrp n; field_simp [hpne n]; linear_combination this
  have e04 := hent 0 4; have e10 := hent 1 0; have e02 := hent 0 2
  simp only [Matrix.mul_apply, Fin.sum_univ_five, zeroDiagMat, Fin.reduceEq, ite_true, ite_false,
    zero_mul, mul_zero, add_zero, zero_add,
    show ell 0 1 = 0 by decide, show ell 0 2 = 1 by decide, show ell 0 3 = 2 by decide, show ell 0 4 = 3 by decide,
    show ell 1 0 = 0 by decide, show ell 1 2 = 1 by decide, show ell 1 3 = 2 by decide, show ell 1 4 = 3 by decide,
    show ell 2 0 = 0 by decide, show ell 2 4 = 3 by decide,
    show ell 3 0 = 0 by decide, show ell 3 2 = 2 by decide, show ell 3 4 = 3 by decide,
    show ell 4 0 = 0 by decide, show ell 4 2 = 2 by decide]
    at e04 e10 e02
  have hsum_r123 : r 1 + r 2 + r 3 = 0 := by
    have : (r 1 + r 2 + r 3) * p 0 = 0 := by linear_combination e10
    exact (mul_eq_zero.mp this).resolve_right (hpne 0)
  have hsum_r012 : r 0 + r 1 + r 2 = 0 := by
    have : (r 0 + r 1 + r 2) * p 3 = 0 := by linear_combination e04
    exact (mul_eq_zero.mp this).resolve_right (hpne 3)
  have hr3_eq : r 3 = r 0 := by linear_combination hsum_r123 - hsum_r012
  have hp3_eq : p 3 = p 0 := by
    have h1 := hrp 3; have h0 := hrp 0; rw [hr3_eq] at h1
    exact mul_left_cancel₀ (hrne 0) (h1.trans h0.symm)
  have hp12 : p 1 + p 2 = -p 0 := by
    have h2 : r 0 * (p 1 + p 2) + r 2 * p 2 = 0 := by rw [hr3_eq] at e02; linear_combination e02
    rw [hrp 2] at h2
    have h3 : r 0 * (p 1 + p 2 + p 0) = 0 := by rw [mul_add, hrp 0]; linear_combination h2
    have h4 := (mul_eq_zero.mp h3).resolve_left (hrne 0)
    linear_combination h4
  obtain ⟨ζ, hζ_def⟩ : ∃ ζ : K, ζ = p 1 / p 0 := ⟨p 1 / p 0, rfl⟩
  have hp1_eq : p 1 = p 0 * ζ := by rw [hζ_def]; field_simp [hpne 0]
  have hp2_aux : p 2 = -p 0 * (1 + ζ) := by linear_combination hp12 - hp1_eq
  have hζ_poly : ζ ^ 2 + ζ + 1 = 0 := by
    have hinv : (p 0)⁻¹ + (p 1)⁻¹ + (p 2)⁻¹ = 0 := by
      rw [← hreq 0, ← hreq 1, ← hreq 2]; exact hsum_r012
    have hclear : p 1 * p 2 + p 0 * p 2 + p 0 * p 1 = 0 := by
      field_simp [hpne 0, hpne 1, hpne 2] at hinv
      linear_combination hinv
    rw [hp1_eq, hp2_aux] at hclear
    have hfac : -(p 0 ^ 2) * (ζ ^ 2 + ζ + 1) = 0 := by linear_combination hclear
    exact (mul_eq_zero.mp hfac).resolve_left (neg_ne_zero.mpr (pow_ne_zero 2 (hpne 0)))
  have hp2_eq : p 2 = p 0 * ζ ^ 2 := by linear_combination hp2_aux - p 0 * hζ_poly
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by rw [h0] at hζ_poly; norm_num at hζ_poly
  refine ⟨hpne 0, ζ, hζ_poly, ⟨hp1_eq, hp2_eq, hp3_eq⟩, ⟨hreq 0, ?_, ?_, by rw [hr3_eq, hreq 0]⟩⟩
  · rw [hreq 1, hp1_eq]; field_simp [hpne 0, hζ_ne]; linear_combination -(ζ - 1) * hζ_poly
  · rw [hreq 2, hp2_eq]; field_simp [hpne 0, hζ_ne]; linear_combination -(ζ - 1) * hζ_poly

/-- Coefficient of `LFormK g h i` on `singInitK m` equals `h bot4V * singletonBlock r p i m`. -/
theorem coeff_LFormK_singInitK_eq_singletonBlock {g h : Vertex 4 → K} (hhb : h bot4V ≠ 0)
    (i m : Fin 5) :
    (LFormK g h i).coeff (Finsupp.single (singInitK m) 1) =
      h bot4V * singletonBlock (fun n ↦ h (lagW3 n) / h bot4V) (fun n ↦ g (singV n)) i m := by
  rw [coeff_LFormK_general]
  have hsi : ∀ (i' m' : Fin 5), (singInitK m').val i' = true ↔ i' = m' := by decide
  have hsi_f : ∀ (j' m' : Fin 5), (singInitK m').val j' = false ↔ j' ≠ m' := by decide
  have hrem_t : ∀ (m' : Fin 5), (Fin.removeNth m' (singInitK m').val : Vertex 4) = bot4V := by decide
  have hrem_f : ∀ (j' m' : Fin 5), j' ≠ m' → (Fin.removeNth j' (singInitK m').val : Vertex 4) = singV (ell j' m') := by decide
  have h1 : (if (singInitK m).val i = true then h (Fin.removeNth i (singInitK m).val) else 0) =
      if i = m then h bot4V else 0 := by
    by_cases him : i = m
    · subst him; rw [ite_eq_left ((hsi i i).mpr rfl), ite_eq_left rfl, hrem_t]
    · rw [ite_eq_right (fun ht ↦ him ((hsi i m).mp ht)), ite_eq_right him]
  rw [h1]
  simp only [singletonBlock, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, zeroDiagMat]
  rw [mul_sub]
  congr 1
  · split_ifs <;> ring
  · rw [Fin.sum_univ_succAbove
      (fun x ↦ (if i = x then 0 else h (lagW3 (ell i x)) / h bot4V) * if x = m then 0 else g (singV (ell x m))) i,
      ite_eq_left rfl, zero_mul, zero_add, Finset.mul_sum]
    refine (Finset.sum_bij (fun q _ ↦ i.succAbove q)
      (fun q _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne i q, Finset.mem_univ _⟩)
      (fun _ _ _ _ he ↦ Fin.succAbove_right_injective he)
      (fun j hj ↦ ⟨ell i j, Finset.mem_univ _, by
        have hji := Finset.ne_of_mem_erase hj
        have : ∀ (i' j' : Fin 5), j' ≠ i' → i'.succAbove (ell i' j') = j' := by decide
        exact this i j hji⟩)
      (fun q _ ↦ ?_)).symm
    have hne : i ≠ i.succAbove q := (Fin.succAbove_ne i q).symm
    rw [ite_eq_right hne]
    by_cases hqm : i.succAbove q = m
    · rw [ite_eq_left hqm, mul_zero, mul_zero, ite_eq_right (fun hf ↦ ((hsi_f _ m).mp hf) hqm)]
    · rw [ite_eq_right hqm, ite_eq_left ((hsi_f _ m).mpr hqm), hrem_f _ m hqm]
      field_simp [hhb]

/-- **Exact Rank-1 `M₁` Classification (5 cases, up to `revDirPoly`):**
if `LFormK g h1 i = C (s i) * L₀` with `h1 bot4V ≠ 0` and `singletonBlock r p ≠ 0`, then:
- **(C1)** `∀ i, s i ≠ 0` AND `∀ k, p k ≠ 0` AND `¬ ∃ r', singletonBlock r' p = 0`, OR
- **(C2)** `s 0 = 0 ∧ s 1 = 0 ∧ s 2 ≠ 0 ∧ s 3 = s 2 ∧ s 4 = s 2` (with exact `r, p` formulas), OR
- **(C2')** `revDirPoly` mirror of (C2): `s 4 = 0 ∧ s 3 = 0 ∧ s 2 ≠ 0 ∧ s 1 = s 2 ∧ s 0 = s 2`, OR
- **(C3)** `s 0 ≠ 0 ∧ s 1 = 0 ∧ s 2 = 0 ∧ s 3 = 0 ∧ s 4 = 0` (with `p = (0, a, -a, a), r = (0, a⁻¹, -a⁻¹, a⁻¹)`), OR
- **(C3')** `revDirPoly` mirror of (C3): `s 4 ≠ 0 ∧ s 0 = 0 ∧ s 1 = 0 ∧ s 2 = 0 ∧ s 3 = 0`! -/
theorem rank1_M1_cases {g h1 : Vertex 4 → K} (hhb : h1 bot4V ≠ 0)
    (hsum_p : g (singV 0) + g (singV 1) + g (singV 2) + g (singV 3) ≠ 0)
    {L₀ : MvPolynomial (Cube.InitialVertex 4) K} {s : Fin 5 → K}
    (hL : ∀ i : Fin 5, LFormK g h1 i = C (s i) * L₀)
    (hM1_ne : singletonBlock (fun n ↦ h1 (lagW3 n) / h1 bot4V) (fun n ↦ g (singV n)) ≠ 0) :
    let r : Fin 4 → K := fun n ↦ h1 (lagW3 n) / h1 bot4V
    let p : Fin 4 → K := fun n ↦ g (singV n)
    ((∀ i : Fin 5, s i ≠ 0) ∧ (∀ k : Fin 4, p k ≠ 0) ∧ (¬ ∃ r' : Fin 4 → K, singletonBlock r' p = 0)) ∨
    (s 0 = 0 ∧ s 1 = 0 ∧ s 2 ≠ 0 ∧ s 3 = s 2 ∧ s 4 = s 2 ∧
      r 2 ≠ 0 ∧ r 3 ≠ 0 ∧ r 0 = r 3 ∧ r 1 = -r 2 - r 3 ∧
      p 0 = (r 3)⁻¹ ∧ p 1 = -(r 2 + r 3) / (r 2 * r 3) ∧ p 2 = (r 2)⁻¹ ∧ p 3 = (r 3)⁻¹) ∨
    (s 4 = 0 ∧ s 3 = 0 ∧ s 2 ≠ 0 ∧ s 1 = s 2 ∧ s 0 = s 2) ∨
    (s 0 ≠ 0 ∧ s 1 = 0 ∧ s 2 = 0 ∧ s 3 = 0 ∧ s 4 = 0 ∧
      p 0 = 0 ∧ p 2 = -p 1 ∧ p 3 = p 1 ∧ p 1 ≠ 0 ∧
      r 0 = 0 ∧ r 1 = (p 1)⁻¹ ∧ r 2 = -(p 1)⁻¹ ∧ r 3 = (p 1)⁻¹) ∨
    (s 4 ≠ 0 ∧ s 0 = 0 ∧ s 1 = 0 ∧ s 2 = 0 ∧ s 3 = 0) := by
  have _ := hsum_p
  intro r p
  let c (m : Fin 5) : K := L₀.coeff (Finsupp.single (singInitK m) 1) / h1 bot4V
  have hM1_eq (i m : Fin 5) : singletonBlock r p i m = s i * c m := by
    have h1 := coeff_LFormK_singInitK_eq_singletonBlock (g := g) hhb i m
    rw [hL i, coeff_C_mul] at h1
    dsimp only [r, p, c]
    field_simp [hhb] at h1 ⊢
    linear_combination -h1
  have hc_ne : ∃ m : Fin 5, c m ≠ 0 := by
    by_contra hall; push Not at hall
    apply hM1_ne; ext i m; rw [hM1_eq i m, hall m, mul_zero]; rfl
  have hs_ne : ∃ i : Fin 5, s i ≠ 0 := by
    by_contra hall; push Not at hall
    apply hM1_ne; ext i m; rw [hM1_eq i m, hall i, zero_mul]; rfl
  -- Helper: adjacent row difference `(s k.castSucc - s k.succ) * c m = (δ_{m, k} - δ_{m, k+1}) * (1 - r k * p k)`.
  have hadj (k : Fin 4) (m : Fin 5) :
      (s k.castSucc - s k.succ) * c m =
        (if m = k.castSucc then 1 - r k * p k else if m = k.succ then -(1 - r k * p k) else 0) := by
    have h := singletonBlock_row_sub r p k m
    rw [hM1_eq k.castSucc m, hM1_eq k.succ m] at h
    by_cases h1 : m = k.castSucc
    · subst h1
      rw [ite_eq_left rfl] at h ⊢
      rw [ite_eq_right (Fin.ne_of_lt Fin.castSucc_lt_succ)] at h
      linear_combination h
    · rw [ite_eq_right h1] at h ⊢
      by_cases h2 : m = k.succ
      · subst h2; rw [ite_eq_left rfl] at h ⊢; linear_combination h
      · rw [ite_eq_right h2] at h ⊢; linear_combination h
  have hdef_at_most_one : ∀ k₁ k₂ : Fin 4, k₁ ≠ k₂ → 1 - r k₁ * p k₁ ≠ 0 → 1 - r k₂ * p k₂ ≠ 0 → False := by
    intro k₁ k₂ hne hd₁ hd₂
    refine at_most_one_defect_of_rank_le_one g h1 ⟨L₀, s, hL⟩ hne ?_ ?_
    · intro h0; apply hd₁; dsimp only [r, p]; field_simp [hhb]; linear_combination h0
    · intro h0; apply hd₂; dsimp only [r, p]; field_simp [hhb]; linear_combination h0
  by_cases hall_d0 : ∀ k : Fin 4, 1 - r k * p k = 0
  · -- Case 1: `r k * p k = 1` for ALL `k : Fin 4` → all `s i` equal and nonzero → (C1)!
    left
    have hrp (k : Fin 4) : r k * p k = 1 := sub_eq_zero.mp (hall_d0 k) |>.symm
    have hpne (k : Fin 4) : p k ≠ 0 := fun h0 ↦ by have := hrp k; rw [h0, mul_zero] at this; exact zero_ne_one this
    obtain ⟨m₀, hm₀⟩ := hc_ne
    have hs_adj (k : Fin 4) : s k.castSucc = s k.succ := by
      have h := hadj k m₀
      rw [hall_d0 k, neg_zero, ite_self, ite_self] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hm₀)
    have hs_all_eq (i : Fin 5) : s i = s 0 := by
      have h01 := hs_adj 0; have h12 := hs_adj 1; have h23 := hs_adj 2; have h34 := hs_adj 3
      fin_cases i
      · rfl
      · exact h01.symm
      · exact (h01.trans h12).symm
      · exact (h01.trans (h12.trans h23)).symm
      · exact (h01.trans (h12.trans (h23.trans h34))).symm
    obtain ⟨i₀, hi₀⟩ := hs_ne
    have hs0 : s 0 ≠ 0 := by rwa [← hs_all_eq i₀]
    refine ⟨fun i ↦ by rw [hs_all_eq i]; exact hs0, hpne, ?_⟩
    rintro ⟨r', hr'⟩
    obtain ⟨_, ζ, hζ, ⟨hp1, hp2, hp3⟩, ⟨hr0', hr1', hr2', hr3'⟩⟩ := singletonBlock_eq_zero_cubeRoot_K hr'
    have hrr' : r = r' := by
      funext k
      have hk1 : r k * p k = 1 := hrp k
      have hk2 : r' k * p k = 1 := by
        have h := singletonBlock_row_sub r' p k k.castSucc
        have h1 := congrFun (congrFun hr' k.castSucc) k.castSucc
        have h2 := congrFun (congrFun hr' k.succ) k.castSucc
        simp only [Matrix.zero_apply] at h1 h2
        rw [h1, h2, sub_self, ite_eq_left rfl, ite_eq_right (Fin.ne_of_lt Fin.castSucc_lt_succ), sub_zero, mul_one] at h
        exact (sub_eq_zero.mp h.symm).symm
      exact mul_right_cancel₀ (hpne k) (hk1.trans hk2.symm)
    exact hM1_ne (by change singletonBlock r p = 0; rw [hrr']; exact hr')
  · -- Case 2: Unique defect `k₀ : Fin 4` with `1 - r k₀ * p k₀ ≠ 0`!
    push Not at hall_d0
    obtain ⟨k₀, hk₀⟩ := hall_d0
    have hother (k : Fin 4) (hk : k ≠ k₀) : 1 - r k * p k = 0 := by
      by_contra hne; exact hdef_at_most_one k k₀ hk hne hk₀
    have hrp_other (k : Fin 4) (hk : k ≠ k₀) : r k * p k = 1 := (sub_eq_zero.mp (hother k hk)).symm
    have hck₀_ne : c k₀.castSucc ≠ 0 := by
      intro h0
      have h := hadj k₀ k₀.castSucc
      rw [h0, mul_zero, ite_eq_left rfl] at h
      exact hk₀ h.symm
    have hs_eq_other (k : Fin 4) (hk : k ≠ k₀) : s k.castSucc = s k.succ := by
      have h := hadj k k₀.castSucc
      rw [hother k hk, neg_zero, ite_self, ite_self] at h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hck₀_ne)
    have hsk₀_ne : s k₀.castSucc - s k₀.succ ≠ 0 := by
      intro h0
      have h := hadj k₀ k₀.castSucc
      rw [h0, zero_mul, ite_eq_left rfl] at h
      exact hk₀ h.symm
    have hc_other (m : Fin 5) (hm1 : m ≠ k₀.castSucc) (hm2 : m ≠ k₀.succ) : c m = 0 := by
      have h := hadj k₀ m
      rw [ite_eq_right hm1, ite_eq_right hm2] at h
      exact (mul_eq_zero.mp h).resolve_left hsk₀_ne
    have hc_pair : c k₀.succ = -c k₀.castSucc := by
      have h1 := hadj k₀ k₀.castSucc
      have h2 := hadj k₀ k₀.succ
      have hne : k₀.succ ≠ k₀.castSucc := Fin.ne_of_gt Fin.castSucc_lt_succ
      rw [ite_eq_left rfl] at h1
      rw [ite_eq_right hne, ite_eq_left rfl] at h2
      have hadd : (s k₀.castSucc - s k₀.succ) * (c k₀.castSucc + c k₀.succ) = 0 := by
        linear_combination h1 + h2
      have := (mul_eq_zero.mp hadd).resolve_left hsk₀_ne
      linear_combination this
    -- Now split on `k₀ ∈ {0, 1, 2, 3}`!
    fin_cases k₀
    · -- `k₀ = 0`: `s 1 = s 2 = s 3 = s 4`, `c 2 = c 3 = c 4 = 0`, `c 1 = -c 0`!
      have hk₀' : 1 - r 0 * p 0 ≠ 0 := hk₀
      have hck₀' : c 0 ≠ 0 := hck₀_ne
      have hc_pair' : c 1 = -c 0 := hc_pair
      have hs12 := hs_eq_other 1 (by decide)
      have hs23 := hs_eq_other 2 (by decide)
      have hs34 := hs_eq_other 3 (by decide)
      have hrp1 := hrp_other 1 (by decide)
      have hrp2 := hrp_other 2 (by decide)
      have hrp3 := hrp_other 3 (by decide)
      have hr1_ne : r 1 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hrp1; exact zero_ne_one hrp1
      have hr2_ne : r 2 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hrp2; exact zero_ne_one hrp2
      have hr3_ne : r 3 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hrp3; exact zero_ne_one hrp3
      have hp1_ne : p 1 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hrp1; exact zero_ne_one hrp1
      have hp2_ne : p 2 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hrp2; exact zero_ne_one hrp2
      have hp3_ne : p 3 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hrp3; exact zero_ne_one hrp3
      have hp1_eq : p 1 = (r 1)⁻¹ := by field_simp [hr1_ne]; linear_combination hrp1
      have hp2_eq : p 2 = (r 2)⁻¹ := by field_simp [hr2_ne]; linear_combination hrp2
      have hp3_eq : p 3 = (r 3)⁻¹ := by field_simp [hr3_ne]; linear_combination hrp3
      -- Extract `M₁[0, 4] = 0`, `M₁[0, 2] = 0`, `M₁[0, 0] + M₁[0, 1] = 0`, `M₁[1, 0]`:
      have hM04 : singletonBlock r p 0 4 = 0 := by rw [hM1_eq 0 4, hc_other 4 (by decide) (by decide), mul_zero]
      have hM02 : singletonBlock r p 0 2 = 0 := by rw [hM1_eq 0 2, hc_other 2 (by decide) (by decide), mul_zero]
      have hM001 : singletonBlock r p 0 0 + singletonBlock r p 0 1 = 0 := by
        rw [hM1_eq 0 0, hM1_eq 0 1, hc_pair']; ring
      have hM01_eq : singletonBlock r p 0 1 = -s 0 * c 0 := by
        rw [hM1_eq 0 1, hc_pair']; ring
      have hM10_eq : singletonBlock r p 1 0 = s 1 * c 0 := hM1_eq 1 0
      simp only [singletonBlock, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_five,
        zeroDiagMat, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add,
        show ell 0 1 = 0 by decide, show ell 0 2 = 1 by decide, show ell 0 3 = 2 by decide, show ell 0 4 = 3 by decide,
        show ell 1 0 = 0 by decide, show ell 1 2 = 1 by decide, show ell 1 3 = 2 by decide, show ell 1 4 = 3 by decide,
        show ell 2 0 = 0 by decide, show ell 2 1 = 1 by decide, show ell 2 4 = 3 by decide,
        show ell 3 0 = 0 by decide, show ell 3 1 = 1 by decide, show ell 3 2 = 2 by decide, show ell 3 4 = 3 by decide,
        show ell 4 0 = 0 by decide, show ell 4 1 = 1 by decide, show ell 4 2 = 2 by decide]
        at hM04 hM02 hM001 hM01_eq hM10_eq
      have hsum_r012 : r 0 + r 1 + r 2 = 0 := by
        have : -(r 0 + r 1 + r 2) * p 3 = 0 := by linear_combination hM04
        exact (mul_eq_zero.mp (neg_eq_zero.mp (by linear_combination this))).resolve_right hp3_ne
      have hr1_eq : r 1 = r 2 ^ 2 / r 3 := by
        rw [hp1_eq, hp2_eq] at hM02
        have h1 : (r 0 + r 1) * r 2 + r 1 * r 3 = 0 := by
          field_simp [hr1_ne, hr2_ne] at hM02; linear_combination -hM02
        have hr01 : r 0 + r 1 = -r 2 := by linear_combination hsum_r012
        rw [hr01] at h1
        field_simp [hr3_ne]; linear_combination h1
      have hr0_eq : r 0 = -r 2 * (r 2 + r 3) / r 3 := by
        rw [hr1_eq] at hsum_r012; field_simp [hr3_ne] at hsum_r012 ⊢; linear_combination hsum_r012
      have hp0_eq : p 0 = -(r 2 + r 3) / r 2 ^ 2 := by
        rw [hp1_eq] at hM001
        have h1 : 1 - p 0 * (r 0 + r 1 + r 2 + r 3) - (r 1 + r 2 + r 3) * (r 1)⁻¹ = 0 := by
          linear_combination hM001
        rw [show r 0 + r 1 + r 2 + r 3 = r 3 by linear_combination hsum_r012, hr1_eq] at h1
        field_simp [hr2_ne, hr3_ne] at h1 ⊢
        have hfac : r 3 * (p 0 * r 2 ^ 2 + (r 2 + r 3)) = 0 := by linear_combination -h1
        have h2 := (mul_eq_zero.mp hfac).resolve_left hr3_ne
        linear_combination h2
      have hquad_ne : r 2 ^ 2 + r 2 * r 3 + r 3 ^ 2 ≠ 0 := by
        intro hq0
        apply hk₀'
        rw [hr0_eq, hp0_eq]; field_simp [hr2_ne, hr3_ne]
        linear_combination -hq0
      have hs0_ne : s 0 ≠ 0 := by
        intro hs0
        rw [hs0, neg_zero, zero_mul, hp1_eq, hr1_eq] at hM01_eq
        field_simp [hr2_ne, hr3_ne] at hM01_eq
        exact hquad_ne (by linear_combination -hM01_eq)
      by_cases h23 : r 2 + r 3 = 0
      · -- `r 2 + r 3 = 0` → **(C3)** (`s = (u, 0, 0, 0, 0)`, `p = (0, p1, -p1, p1)`, `r = (0, p1⁻¹, -p1⁻¹, p1⁻¹)`)!
        right; right; right; left
        have hr3' : r 3 = -r 2 := by linear_combination h23
        have hp0_0 : p 0 = 0 := by rw [hp0_eq, h23, neg_zero, zero_div]
        have hr0_0 : r 0 = 0 := by rw [hr0_eq, h23, mul_zero, zero_div]
        have hs1_0 : s 1 = 0 := by
          rw [hp0_0] at hM10_eq
          have h0 : s 1 * c 0 = 0 := by linear_combination -hM10_eq
          exact (mul_eq_zero.mp h0).resolve_right hck₀'
        have hr1' : r 1 = -r 2 := by rw [hr1_eq, hr3']; field_simp [hr2_ne]
        refine ⟨hs0_ne, hs1_0, hs12.symm.trans hs1_0, (hs12.trans hs23).symm.trans hs1_0,
          (hs12.trans (hs23.trans hs34)).symm.trans hs1_0, hp0_0, ?_, ?_, hp1_ne, hr0_0, ?_, ?_, ?_⟩
        · rw [hp2_eq, hp1_eq, hr1']; field_simp [hr2_ne]
        · rw [hp3_eq, hp1_eq, hr1', hr3']
        · rw [hp1_eq, inv_inv]
        · rw [hp1_eq, inv_inv, hr1']; ring
        · rw [hp1_eq, inv_inv, hr1', hr3']
      · -- `r 2 + r 3 ≠ 0` → **(C1)** (`∀ i, s i ≠ 0`, `∀ k, p k ≠ 0`, `¬ ∃ r', singletonBlock r' p = 0`)!
        left
        have hp0_ne : p 0 ≠ 0 := by rw [hp0_eq]; exact div_ne_zero (neg_ne_zero.mpr h23) (pow_ne_zero 2 hr2_ne)
        have hs1_ne : s 1 ≠ 0 := by
          intro hs1
          rw [hs1, zero_mul, hp0_eq, hr1_eq] at hM10_eq
          field_simp [hr2_ne, hr3_ne] at hM10_eq
          have hfac : (r 2 + r 3) * (r 2 ^ 2 + r 2 * r 3 + r 3 ^ 2) = 0 := by linear_combination hM10_eq
          exact hquad_ne ((mul_eq_zero.mp hfac).resolve_left h23)
        refine ⟨fun i ↦ ?_, fun k ↦ ?_, ?_⟩
        · have hs12' : s 1 = s 2 := hs12
          have hs23' : s 2 = s 3 := hs23
          have hs34' : s 3 = s 4 := hs34
          fin_cases i
          · exact hs0_ne
          · exact hs1_ne
          · change s 2 ≠ 0; rw [← hs12']; exact hs1_ne
          · change s 3 ≠ 0; rw [← hs23', ← hs12']; exact hs1_ne
          · change s 4 ≠ 0; rw [← hs34', ← hs23', ← hs12']; exact hs1_ne
        · fin_cases k
          · exact hp0_ne
          · exact hp1_ne
          · exact hp2_ne
          · exact hp3_ne
        · rintro ⟨r', hr'⟩
          obtain ⟨_, _, _, ⟨_, _, hp30⟩, _⟩ := singletonBlock_eq_zero_cubeRoot_K hr'
          rw [hp3_eq, hp0_eq] at hp30
          field_simp [hr2_ne, hr3_ne] at hp30
          exact hquad_ne (by linear_combination hp30)
    · -- `k₀ = 1`: `s 0 = s 1`, `s 2 = s 3 = s 4`, `c 0 = c 3 = c 4 = 0`, `c 2 = -c 1` → **(C2)**!
      right; left
      have hck₀' : c 1 ≠ 0 := hck₀_ne
      have hc_pair' : c 2 = -c 1 := hc_pair
      have hsk₀' : s 1 - s 2 ≠ 0 := hsk₀_ne
      have hs01 := hs_eq_other 0 (by decide)
      have hs23 := hs_eq_other 2 (by decide)
      have hs34 := hs_eq_other 3 (by decide)
      have hrp0 := hrp_other 0 (by decide)
      have hrp2 := hrp_other 2 (by decide)
      have hrp3 := hrp_other 3 (by decide)
      have hr0_ne : r 0 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hrp0; exact zero_ne_one hrp0
      have hr2_ne : r 2 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hrp2; exact zero_ne_one hrp2
      have hr3_ne : r 3 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hrp3; exact zero_ne_one hrp3
      have hp0_eq : p 0 = (r 0)⁻¹ := by field_simp [hr0_ne]; linear_combination hrp0
      have hp2_eq : p 2 = (r 2)⁻¹ := by field_simp [hr2_ne]; linear_combination hrp2
      have hp3_eq : p 3 = (r 3)⁻¹ := by field_simp [hr3_ne]; linear_combination hrp3
      have hM00 : singletonBlock r p 0 0 = 0 := by rw [hM1_eq 0 0, hc_other 0 (by decide) (by decide), mul_zero]
      have hM04 : singletonBlock r p 0 4 = 0 := by rw [hM1_eq 0 4, hc_other 4 (by decide) (by decide), mul_zero]
      have hM01_eq : singletonBlock r p 0 1 = s 0 * c 1 := hM1_eq 0 1
      have hM212 : singletonBlock r p 2 1 + singletonBlock r p 2 2 = 0 := by
        rw [hM1_eq 2 1, hM1_eq 2 2, hc_pair']; ring
      simp only [singletonBlock, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_five,
        zeroDiagMat, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add,
        show ell 0 1 = 0 by decide, show ell 0 2 = 1 by decide, show ell 0 3 = 2 by decide, show ell 0 4 = 3 by decide,
        show ell 1 0 = 0 by decide, show ell 1 2 = 1 by decide, show ell 1 4 = 3 by decide,
        show ell 2 0 = 0 by decide, show ell 2 1 = 1 by decide, show ell 2 3 = 2 by decide, show ell 2 4 = 3 by decide,
        show ell 3 0 = 0 by decide, show ell 3 1 = 1 by decide, show ell 3 2 = 2 by decide, show ell 3 4 = 3 by decide,
        show ell 4 0 = 0 by decide, show ell 4 1 = 1 by decide, show ell 4 2 = 2 by decide]
        at hM00 hM04 hM01_eq hM212
      have hsum_r123 : r 1 + r 2 + r 3 = 0 := by
        rw [hp0_eq] at hM00; field_simp [hr0_ne] at hM00; linear_combination -hM00
      have hsum_r012 : r 0 + r 1 + r 2 = 0 := by
        rw [hp3_eq] at hM04; field_simp [hr3_ne] at hM04; linear_combination -hM04
      have hr0_eq : r 0 = r 3 := by linear_combination hsum_r012 - hsum_r123
      have hr1_eq : r 1 = -r 2 - r 3 := by linear_combination hsum_r123
      have hs0_0 : s 0 = 0 := by
        have h0 : s 0 * c 1 = -(r 1 + r 2 + r 3) * p 1 := by linear_combination -hM01_eq
        rw [hsum_r123, neg_zero, zero_mul] at h0
        exact (mul_eq_zero.mp h0).resolve_right hck₀'
      have hs1_0 : s 1 = 0 := hs01.symm.trans hs0_0
      have hs2_ne : s 2 ≠ 0 := fun hs2 ↦ hsk₀' (by rw [hs1_0, hs2, sub_self])
      have hp1_eq : p 1 = -(r 2 + r 3) / (r 2 * r 3) := by
        rw [hp0_eq, hp2_eq] at hM212
        have h1 : 1 - r 0 * (r 0)⁻¹ - (r 0 + (r 1 + r 2 + r 3)) * p 1 - (r 2 + r 3) * (r 2)⁻¹ = 0 := by
          linear_combination hM212
        rw [mul_inv_cancel₀ hr0_ne, hsum_r123, add_zero, hr0_eq] at h1
        field_simp [hr2_ne, hr3_ne] at h1 ⊢; linear_combination -h1
      exact ⟨hs0_0, hs1_0, hs2_ne, hs23.symm, (hs23.trans hs34).symm,
        hr2_ne, hr3_ne, hr0_eq, hr1_eq, by rw [hp0_eq, hr0_eq], hp1_eq, hp2_eq, hp3_eq⟩
    · -- `k₀ = 2`: `s 0 = s 1 = s 2`, `s 3 = s 4`, `c 0 = c 1 = c 4 = 0`, `c 3 = -c 2` → **(C2')**!
      right; right; left
      have hck₀' : c 2 ≠ 0 := hck₀_ne
      have hc_pair' : c 3 = -c 2 := hc_pair
      have hsk₀' : s 2 - s 3 ≠ 0 := hsk₀_ne
      have hs01 := hs_eq_other 0 (by decide)
      have hs12 := hs_eq_other 1 (by decide)
      have hs34 := hs_eq_other 3 (by decide)
      have hrp0 := hrp_other 0 (by decide)
      have hrp1 := hrp_other 1 (by decide)
      have hrp3 := hrp_other 3 (by decide)
      have hr0_ne : r 0 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hrp0; exact zero_ne_one hrp0
      have hr3_ne : r 3 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hrp3; exact zero_ne_one hrp3
      have hp0_eq : p 0 = (r 0)⁻¹ := by field_simp [hr0_ne]; linear_combination hrp0
      have hp3_eq : p 3 = (r 3)⁻¹ := by field_simp [hr3_ne]; linear_combination hrp3
      have hM00 : singletonBlock r p 0 0 = 0 := by rw [hM1_eq 0 0, hc_other 0 (by decide) (by decide), mul_zero]
      have hM04 : singletonBlock r p 0 4 = 0 := by rw [hM1_eq 0 4, hc_other 4 (by decide) (by decide), mul_zero]
      have hM43_eq : singletonBlock r p 4 3 = s 4 * c 3 := hM1_eq 4 3
      simp only [singletonBlock, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_five,
        zeroDiagMat, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add,
        show ell 0 1 = 0 by decide, show ell 0 2 = 1 by decide, show ell 0 3 = 2 by decide, show ell 0 4 = 3 by decide,
        show ell 1 0 = 0 by decide, show ell 1 3 = 2 by decide, show ell 1 4 = 3 by decide,
        show ell 2 0 = 0 by decide, show ell 2 3 = 2 by decide, show ell 2 4 = 3 by decide,
        show ell 3 0 = 0 by decide, show ell 3 4 = 3 by decide,
        show ell 4 0 = 0 by decide, show ell 4 1 = 1 by decide, show ell 4 2 = 2 by decide, show ell 4 3 = 3 by decide]
        at hM00 hM04 hM43_eq
      have hsum_r012 : r 0 + r 1 + r 2 = 0 := by
        rw [hp3_eq] at hM04; field_simp [hr3_ne] at hM04; linear_combination -hM04
      have hs4_0 : s 4 = 0 := by
        have h0 : s 4 * c 3 = -(r 0 + r 1 + r 2) * p 2 := by linear_combination -hM43_eq
        rw [hsum_r012, neg_zero, zero_mul] at h0
        have hc3_ne : c 3 ≠ 0 := by rw [hc_pair']; exact neg_ne_zero.mpr hck₀'
        exact (mul_eq_zero.mp h0).resolve_right hc3_ne
      have hs3_0 : s 3 = 0 := hs34.trans hs4_0
      have hs2_ne : s 2 ≠ 0 := fun hs2 ↦ hsk₀' (by rw [hs2, hs3_0, sub_self])
      exact ⟨hs4_0, hs3_0, hs2_ne, hs12, hs01.trans hs12⟩
    · -- `k₀ = 3`: `s 0 = s 1 = s 2 = s 3`, `c 0 = c 1 = c 2 = 0`, `c 4 = -c 3` → **(C1) or (C3')**!
      have hk₀' : 1 - r 3 * p 3 ≠ 0 := hk₀
      have hck₀' : c 3 ≠ 0 := hck₀_ne
      have hc_pair' : c 4 = -c 3 := hc_pair
      have hs01 := hs_eq_other 0 (by decide)
      have hs12 := hs_eq_other 1 (by decide)
      have hs23 := hs_eq_other 2 (by decide)
      have hrp0 := hrp_other 0 (by decide)
      have hrp1 := hrp_other 1 (by decide)
      have hrp2 := hrp_other 2 (by decide)
      have hr0_ne : r 0 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hrp0; exact zero_ne_one hrp0
      have hr1_ne : r 1 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hrp1; exact zero_ne_one hrp1
      have hr2_ne : r 2 ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hrp2; exact zero_ne_one hrp2
      have hp0_ne : p 0 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hrp0; exact zero_ne_one hrp0
      have hp1_ne : p 1 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hrp1; exact zero_ne_one hrp1
      have hp2_ne : p 2 ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hrp2; exact zero_ne_one hrp2
      have hp0_eq : p 0 = (r 0)⁻¹ := by field_simp [hr0_ne]; linear_combination hrp0
      have hp1_eq : p 1 = (r 1)⁻¹ := by field_simp [hr1_ne]; linear_combination hrp1
      have hp2_eq : p 2 = (r 2)⁻¹ := by field_simp [hr2_ne]; linear_combination hrp2
      have hM40 : singletonBlock r p 4 0 = 0 := by rw [hM1_eq 4 0, hc_other 0 (by decide) (by decide), mul_zero]
      have hM42 : singletonBlock r p 4 2 = 0 := by rw [hM1_eq 4 2, hc_other 2 (by decide) (by decide), mul_zero]
      have hM434 : singletonBlock r p 4 3 + singletonBlock r p 4 4 = 0 := by
        rw [hM1_eq 4 3, hM1_eq 4 4, hc_pair']; ring
      have hM43_eq : singletonBlock r p 4 3 = s 4 * c 3 := hM1_eq 4 3
      have hM34_eq : singletonBlock r p 3 4 = -s 3 * c 3 := by
        rw [hM1_eq 3 4, hc_pair']; ring
      simp only [singletonBlock, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_five,
        zeroDiagMat, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add,
        show ell 0 2 = 1 by decide, show ell 0 3 = 2 by decide, show ell 0 4 = 3 by decide,
        show ell 1 0 = 0 by decide, show ell 1 2 = 1 by decide, show ell 1 3 = 2 by decide, show ell 1 4 = 3 by decide,
        show ell 2 0 = 0 by decide, show ell 2 3 = 2 by decide, show ell 2 4 = 3 by decide,
        show ell 3 0 = 0 by decide, show ell 3 1 = 1 by decide, show ell 3 2 = 2 by decide, show ell 3 4 = 3 by decide,
        show ell 4 0 = 0 by decide, show ell 4 1 = 1 by decide, show ell 4 2 = 2 by decide, show ell 4 3 = 3 by decide]
        at hM40 hM42 hM434 hM43_eq hM34_eq
      have hsum_r123 : r 1 + r 2 + r 3 = 0 := by
        rw [hp0_eq] at hM40; field_simp [hr0_ne] at hM40; linear_combination -hM40
      have hr2_eq : r 2 = r 1 ^ 2 / r 0 := by
        rw [hp1_eq, hp2_eq] at hM42
        have h1 : r 2 * r 0 + (r 2 + r 3) * r 1 = 0 := by
          field_simp [hr1_ne, hr2_ne] at hM42; linear_combination -hM42
        have hr23 : r 2 + r 3 = -r 1 := by linear_combination hsum_r123
        rw [hr23] at h1
        field_simp [hr0_ne]; linear_combination h1
      have hr3_eq : r 3 = -r 1 * (r 0 + r 1) / r 0 := by
        rw [hr2_eq] at hsum_r123; field_simp [hr0_ne] at hsum_r123 ⊢; linear_combination hsum_r123
      have hp3_eq : p 3 = -(r 0 + r 1) / r 1 ^ 2 := by
        rw [hp2_eq] at hM434
        have h1 : 1 - p 3 * (r 0 + r 1 + r 2 + r 3) - (r 0 + r 1 + r 2) * (r 2)⁻¹ = 0 := by
          linear_combination hM434
        rw [show r 0 + r 1 + r 2 + r 3 = r 0 by linear_combination hsum_r123, hr2_eq] at h1
        field_simp [hr0_ne, hr1_ne] at h1 ⊢
        have hfac : r 0 * (p 3 * r 1 ^ 2 + (r 0 + r 1)) = 0 := by linear_combination -h1
        have h2 := (mul_eq_zero.mp hfac).resolve_left hr0_ne
        linear_combination h2
      have hquad_ne : r 0 ^ 2 + r 0 * r 1 + r 1 ^ 2 ≠ 0 := by
        intro hq0; apply hk₀'
        rw [hr3_eq, hp3_eq]; field_simp [hr0_ne, hr1_ne]; linear_combination -hq0
      have hs4_ne : s 4 ≠ 0 := by
        intro hs4
        rw [hs4, zero_mul, hp2_eq, hr2_eq] at hM43_eq
        field_simp [hr0_ne, hr1_ne] at hM43_eq
        exact hquad_ne (by linear_combination -hM43_eq)
      by_cases h01 : r 0 + r 1 = 0
      · -- **(C3')** (`s = (0, 0, 0, 0, v)`)!
        right; right; right; right
        have hp3_0 : p 3 = 0 := by rw [hp3_eq, h01, neg_zero, zero_div]
        have hs3_0 : s 3 = 0 := by
          rw [hp3_0] at hM34_eq
          have h0 : -s 3 * c 3 = 0 := by linear_combination -hM34_eq
          exact neg_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right hck₀')
        exact ⟨hs4_ne, hs01.trans (hs12.trans (hs23.trans hs3_0)), hs12.trans (hs23.trans hs3_0),
          hs23.trans hs3_0, hs3_0⟩
      · -- **(C1)**!
        left
        have hp3_ne : p 3 ≠ 0 := by rw [hp3_eq]; exact div_ne_zero (neg_ne_zero.mpr h01) (pow_ne_zero 2 hr1_ne)
        have hs3_ne : s 3 ≠ 0 := by
          intro hs3
          rw [hs3, neg_zero, zero_mul, hp3_eq, hr2_eq] at hM34_eq
          field_simp [hr0_ne, hr1_ne] at hM34_eq
          have hfac : (r 0 + r 1) * (r 0 ^ 2 + r 0 * r 1 + r 1 ^ 2) = 0 := by linear_combination hM34_eq
          exact hquad_ne ((mul_eq_zero.mp hfac).resolve_left h01)
        refine ⟨fun i ↦ ?_, fun k ↦ ?_, ?_⟩
        · have hs01' : s 0 = s 1 := hs01
          have hs12' : s 1 = s 2 := hs12
          have hs23' : s 2 = s 3 := hs23
          fin_cases i
          · change s 0 ≠ 0; rw [hs01', hs12', hs23']; exact hs3_ne
          · change s 1 ≠ 0; rw [hs12', hs23']; exact hs3_ne
          · change s 2 ≠ 0; rw [hs23']; exact hs3_ne
          · exact hs3_ne
          · exact hs4_ne
        · fin_cases k
          · exact hp0_ne
          · exact hp1_ne
          · exact hp2_ne
          · exact hp3_ne
        · rintro ⟨r', hr'⟩
          obtain ⟨_, _, _, ⟨_, _, hp30⟩, _⟩ := singletonBlock_eq_zero_cubeRoot_K hr'
          rw [hp3_eq, hp0_eq] at hp30
          field_simp [hr0_ne, hr1_ne] at hp30
          exact hquad_ne (by linear_combination -hp30)

end SingletonBlockClass

/-! ## 2. Exclusion of Case (C1): All Five Rows Nonzero (`∀ i, s i ≠ 0`) -/

section Rank1AllNonzero

variable {K : Type*} [Field K]

/-- Explicit denominator-free columns of `C(g)⁻¹`, supported strictly on `singInitK 0..4`. -/
private def invColVec (p : Fin 4 → K) (k : Fin 5) : Fin 5 → K :=
  let p0 := p 0; let p1 := p 1; let p2 := p 2; let p3 := p 3
  match k with
  | 0 => ![-(p1 + p2 + p3), p0, p0, p0, p0]
  | 1 => ![-p0 * (p2 + p3) + p1 * (p1 + p2 + p3), -p0 * (p1 + p2 + p3), p0 ^ 2, p0 ^ 2, p0 ^ 2]
  | 2 => ![p2 ^ 2 + p2 * p3 - p1 * p3, p2 ^ 2 + p2 * p3 - p1 * p3,
           -(p0 * p2 + p1 * p2 + p1 * p3), p0 * p1 - p0 * p2 + p1 ^ 2, p0 * p1 - p0 * p2 + p1 ^ 2]
  | 3 => ![p3 ^ 2, p3 ^ 2, p3 ^ 2, -p3 * (p0 + p1 + p2), p0 * (p2 - p3) + p1 * (p2 - p3) + p2 ^ 2]
  | 4 => ![p3, p3, p3, p3, -(p0 + p1 + p2)]

private def invColScale (p : Fin 4 → K) (k : Fin 5) : K :=
  let a := p 0 + p 1 + p 2 + p 3
  match k with
  | 0 => p 0 * a
  | 1 => p 0 * p 1 * a
  | 2 => p 1 * p 2 * a
  | 3 => p 2 * p 3 * a
  | 4 => p 3 * a

private theorem invColScale_ne_zero {p : Fin 4 → K}
    (hp : ∀ n : Fin 4, p n ≠ 0) (ha : p 0 + p 1 + p 2 + p 3 ≠ 0) (k : Fin 5) :
    invColScale p k ≠ 0 := by
  fin_cases k
  · exact mul_ne_zero (hp 0) ha
  · exact mul_ne_zero (mul_ne_zero (hp 0) (hp 1)) ha
  · exact mul_ne_zero (mul_ne_zero (hp 1) (hp 2)) ha
  · exact mul_ne_zero (mul_ne_zero (hp 2) (hp 3)) ha
  · exact mul_ne_zero (hp 3) ha

/-- Embed a weight-1 vector `w : Fin 5 → K` into `InitialData 4 K` (zero on weights 0, 2, 3). -/
private def singData (w : Fin 5 → K) : Cube.InitialData 4 K :=
  fun M ↦ ∑ m : Fin 5, if M = singInitK m then w m else 0

private theorem singData_singInitK (w : Fin 5 → K) (m : Fin 5) :
    singData w (singInitK m) = w m := by
  unfold singData
  rw [Finset.sum_eq_single m]
  · simp
  · intro k _ hkm
    have hne : singInitK m ≠ singInitK k := fun h ↦ hkm (Eq.symm (by
      have h' := congrArg (fun N : Cube.InitialVertex 4 ↦ N.val k) h
      have hk : ∀ k' : Fin 5, (singInitK k').val k' = true := by decide
      have hm : ∀ k' m' : Fin 5, k' ≠ m' → (singInitK m').val k' = false := by decide
      rw [hk k, hm k m hkm] at h'
      exact Bool.noConfusion h'))
    simp [hne]
  · intro hm; exact absurd (Finset.mem_univ m) hm

private theorem singData_of_weight_ne_one (w : Fin 5 → K) {M : Cube.InitialVertex 4}
    (hw : weight M.val ≠ 1) : singData w M = 0 := by
  unfold singData
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  have hne : M ≠ singInitK m := fun h ↦ hw (by
    rw [h]
    have hw1 : ∀ m' : Fin 5, weight (singInitK m').val = 1 := by decide
    exact hw1 m)
  simp [hne]

private theorem eval_ZFormK_singData (g : Vertex 4 → K) (w : Fin 5 → K) (j : Fin 5) :
    MvPolynomial.eval (singData w) (ZFormK g j) =
      -(∑ m ∈ Finset.univ.erase j, g (singV (ell j m)) * w m) := by
  rw [eval_ZFormK, ← Finset.add_sum_erase _ _ (Finset.mem_univ top4V),
    dite_eq_right (not_not.mpr rfl), zero_add, ← Finset.sum_neg_distrib]
  have hsplit : (Finset.univ : Finset (Vertex 4)).erase top4V =
      Finset.image singV Finset.univ ∪
      ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ weight v ≠ 1) := by
    ext v; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      Finset.mem_image, Finset.mem_filter]
    revert v; decide
  have hdisj : Disjoint (Finset.image singV Finset.univ)
      (((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ weight v ≠ 1)) := by decide
  rw [hsplit, Finset.sum_union hdisj]
  have hrest0 : ∑ v ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ weight v ≠ 1),
      -(if hv : v ≠ top4V then g v * singData w ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩ else 0) = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hvt : v ≠ top4V := Finset.ne_of_mem_erase (Finset.mem_filter.mp hv).1
    have hwf : ∀ (j' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth j' false v' : Vertex 5) = weight v' := by decide
    have hw1 : weight (Fin.insertNth j false v : Vertex 5) ≠ 1 := by
      rw [hwf j v]; exact (Finset.mem_filter.mp hv).2
    rw [dite_eq_left hvt, singData_of_weight_ne_one w hw1, mul_zero, neg_zero]
  have hinj : Function.Injective singV := by decide
  rw [hrest0, add_zero]
  rw [Finset.sum_image (f := fun v : Vertex 4 ↦ -(if hv : v ≠ top4V then g v * singData w ⟨Fin.insertNth j false v, lower4_of_ne_top j hv⟩ else (0 : K))) (fun a _ b _ hab ↦ hinj hab)]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun k _ ↦ j.succAbove k)
    (fun k _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne j k, Finset.mem_univ _⟩)
    (fun _ _ _ _ he ↦ Fin.succAbove_right_injective he)
    (fun m hm ↦ ⟨ell j m, Finset.mem_univ _, by
      have hmj := Finset.ne_of_mem_erase hm
      have : ∀ (j' m' : Fin 5), m' ≠ j' → j'.succAbove (ell j' m') = m' := by decide
      exact this j m hmj⟩)
    (fun k _ ↦ ?_)
  have hvt : singV k ≠ top4V := by revert k; decide
  have hell : ∀ (j' : Fin 5) (k' : Fin 4), ell j' (j'.succAbove k') = k' := by decide
  have hins : ∀ (j' : Fin 5) (k' : Fin 4),
      (Fin.insertNth j' false (singV k') : Vertex 5) = (singInitK (j'.succAbove k')).val := by decide
  have hsub : (⟨Fin.insertNth j false (singV k), lower4_of_ne_top j hvt⟩ : Cube.InitialVertex 4) =
      singInitK (j.succAbove k) := Subtype.ext (hins j k)
  rw [dite_eq_left hvt, hell j k, hsub, singData_singInitK]

/-- Fundamental column identity: `eval (singData (invColVec p k)) (ZFormK g j) = -(if j = k then invColScale p k else 0)`! -/
private theorem eval_ZFormK_invColVec (g : Vertex 4 → K) (k j : Fin 5) :
    MvPolynomial.eval (singData (invColVec (fun n ↦ g (singV n)) k)) (ZFormK g j) =
      -(if j = k then invColScale (fun n ↦ g (singV n)) k else 0) := by
  rw [eval_ZFormK_singData]
  congr 1
  set p : Fin 4 → K := fun n ↦ g (singV n)
  fin_cases k <;> fin_cases j <;>
    simp [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, invColVec, invColScale,
      show ell 0 1 = 0 by decide, show ell 0 2 = 1 by decide, show ell 0 3 = 2 by decide, show ell 0 4 = 3 by decide,
      show ell 1 0 = 0 by decide, show ell 1 2 = 1 by decide, show ell 1 3 = 2 by decide, show ell 1 4 = 3 by decide,
      show ell 2 0 = 0 by decide, show ell 2 1 = 1 by decide, show ell 2 3 = 2 by decide, show ell 2 4 = 3 by decide,
      show ell 3 0 = 0 by decide, show ell 3 1 = 1 by decide, show ell 3 2 = 2 by decide, show ell 3 4 = 3 by decide,
      show ell 4 0 = 0 by decide, show ell 4 1 = 1 by decide, show ell 4 2 = 2 by decide, show ell 4 3 = 3 by decide] <;>
    ring

private theorem eval_UFormK_singData (g : Vertex 4 → K) (w : Fin 5 → K) (i : Fin 5) (v : Vertex 4) :
    MvPolynomial.eval (singData w) (UFormK g i v) =
      if v = bot4V then w i
      else if _hw : weight v = 3 then
        MvPolynomial.eval (singData w) (ZFormK g (missCoord (Fin.insertNth i true v)))
      else 0 := by
  unfold UFormK
  have hwt_true : ∀ (i' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth i' true v' : Vertex 5) = weight v' + 1 := by decide
  by_cases hvb : v = bot4V
  · subst hvb
    have hlt : weight (Fin.insertNth i true bot4V : Vertex 5) < 4 := by revert i; decide
    have heq : (⟨Fin.insertNth i true bot4V, hlt⟩ : Cube.InitialVertex 4) = singInitK i :=
      Subtype.ext (by revert i; decide)
    rw [dite_eq_left hlt, ite_eq_left rfl, heq, eval_X, singData_singInitK]
  · rw [ite_eq_right hvb]
    by_cases hw3 : weight v = 3
    · have hnotlt : ¬ weight (Fin.insertNth i true v : Vertex 5) < 4 := by rw [hwt_true]; omega
      have heq4 : weight (Fin.insertNth i true v : Vertex 5) = 4 := by rw [hwt_true]; omega
      rw [dite_eq_right hnotlt, ite_eq_left heq4, dite_eq_left hw3]
    · rw [dite_eq_right hw3]
      by_cases hlt : weight (Fin.insertNth i true v : Vertex 5) < 4
      · rw [dite_eq_left hlt, eval_X]
        have hne1 : weight (Fin.insertNth i true v : Vertex 5) ≠ 1 := by
          rw [hwt_true]
          have hne0 : weight v ≠ 0 := fun h0 ↦ hvb ((weightFin5_eq_zero_iff v).mp (Fin.ext h0))
          omega
        exact singData_of_weight_ne_one w hne1
      · have hle4 : weight v ≤ 4 := Cube.CountingCompletion.weight_le v
        have hne4 : weight (Fin.insertNth i true v : Vertex 5) ≠ 4 := by rw [hwt_true]; omega
        rw [dite_eq_right hlt, ite_eq_right hne4, map_zero]

/-- Shared order-3 cross identity at a full singular point `y = oneStepProfY P x c`:
`LFormK g h1 i * hessFormK P y g j = LFormK g h1 j * hessFormK P y g i`. -/
private theorem order3_hess_cross_eq [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0) (hA1 : clearedA1 P = 0) (hB1 : clearedB1 P = 0)
    {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hA : MvPolynomial.eval x (allDegA P) ≠ 0)
    (c : K)
    (hsing : ∀ v : Vertex 4, MvPolynomial.eval (oneStepProfY P x c) (pderiv v P) = 0)
    (i j : Fin 5) :
    let g : Vertex 4 → K := fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P)
    let h1 : Vertex 4 → K := fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))
    LFormK g h1 i * hessFormK P (oneStepProfY P x c) g j =
      LFormK g h1 j * hessFormK P (oneStepProfY P x c) g i := by
  intro g h1
  let y := oneStepProfY P x c
  refine MvPolynomial.funext fun u ↦ ?_
  have hser := allDeg_oneStep_series_cross_eq hMA hc hA u i j c
  have hc3 := congrArg (PowerSeries.coeff 3) hser
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    show Finset.antidiagonal 3 = {(0, 3), (1, 2), (2, 1), (3, 0)} by decide] at hc3
  have hA0 (k : Fin 5) : PowerSeries.coeff 0 (oneStepUpASer P x u k) = 0 := by
    unfold oneStepUpASer
    rw [coeff_zero_eval₂_PS_bt, coeff_zero_oneStepUpSer hMA hΔ hα hA u k 0,
      eval_pderiv_top4V_oneStepProfY hMA]
    have h0 := congrArg (MvPolynomial.eval x) hA1
    rw [eval_clearedA1 P x hα, map_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hα)
  have hB0 (k : Fin 5) : PowerSeries.coeff 0 (oneStepUpBSer P x u k c) = 0 := by
    unfold oneStepUpBSer
    rw [coeff_zero_eval₂_PS_bt, coeff_zero_oneStepUpSer hMA hΔ hα hA u k c]
    have hlin := eval_update_of_degreeOf_le_one (hMA top4V) (oneStepProfY P x 0) c
    have hup : update (oneStepProfY P x 0) top4V c = y := oneStepProfY_update_top P x 0 c
    have hup0 : update (oneStepProfY P x 0) top4V 0 = oneStepProfY P x 0 := oneStepProfY_update_top P x 0 0
    rw [hup, hup0] at hlin
    change MvPolynomial.eval y P = 0
    rw [hlin, eval_pderiv_top4V_oneStepProfY hMA, eval_oneStepProfY_eq hMA]
    have h0A := congrArg (MvPolynomial.eval x) hA1
    rw [eval_clearedA1 P x hα, map_zero] at h0A
    have h0B := congrArg (MvPolynomial.eval x) hB1
    rw [eval_clearedB1 P x hα, map_zero] at h0B
    rw [(mul_eq_zero.mp h0A).resolve_left (pow_ne_zero _ hα),
        (mul_eq_zero.mp h0B).resolve_left (pow_ne_zero _ hα)]; ring
  have hB1' (k : Fin 5) : PowerSeries.coeff 1 (oneStepUpBSer P x u k c) = 0 := by
    unfold oneStepUpBSer
    rw [coeff_one_eval₂_PS_w1]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [coeff_zero_oneStepUpSer hMA hΔ hα hA u k c, hsing v, zero_mul]
  have hA1' (k : Fin 5) : PowerSeries.coeff 1 (oneStepUpASer P x u k) = MvPolynomial.eval u (LFormK g h1 k) := by
    unfold oneStepUpASer
    rw [coeff_one_eval₂_PS_w1, LFormK_eq_sum_UFormK, map_sum,
      coeff_zero_oneStepUpSer hMA hΔ hα hA u k 0,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ top4V)]
    have htop0 : MvPolynomial.eval (oneStepProfY P x 0) (pderiv top4V (pderiv top4V P)) = 0 := by
      have hdeg := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
      have hp0 : pderiv top4V (pderiv top4V P) = 0 := by
        ext m; rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        have hne : (pderiv top4V P).coeff (m + Finsupp.single top4V 1) = 0 := by
          by_contra h1'
          have hle := (monomial_le_degreeOf top4V (mem_support_iff.mpr h1')).trans_eq hdeg
          simp at hle
        rw [hne, zero_mul]
      rw [hp0, map_zero]
    rw [htop0, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvt : v ≠ top4V := Finset.ne_of_mem_erase hv
    rw [map_mul, eval_C]; congr 1
    unfold oneStepUpSer UFormK
    split_ifs with hlt heq
    · simp [oneStepCur]
    · exact coeff_one_oneStepLowerZ hMA hΔ hα hA u _
    · exfalso
      have hle4 := Cube.CountingCompletion.weight_le v
      have hne4 : weight v ≠ 4 := fun h4 ↦ hvt ((weightFin5_eq_four_iff v).mp (Fin.ext h4))
      have hwt : ∀ (k' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth k' true v' : Vertex 5) = weight v' + 1 := by decide
      have := hwt k v; omega
  have hB2 (k : Fin 5) : PowerSeries.coeff 2 (oneStepUpBSer P x u k c) = MvPolynomial.eval u (hessFormK P y g k) := by
    unfold oneStepUpBSer
    have htop1 : PowerSeries.coeff 1 (oneStepUpSer P x u k c top4V) = 0 := by
      unfold oneStepUpSer
      have hwt5 : weight (Fin.insertNth k true top4V : Vertex 5) = 5 := by revert k; decide
      have hlt4 : ¬ weight (Fin.insertNth k true top4V : Vertex 5) < 4 := by omega
      have heq4 : weight (Fin.insertNth k true top4V : Vertex 5) ≠ 4 := by omega
      rw [dite_eq_right hlt4, ite_eq_right heq4, PowerSeries.coeff_C]; simp
    rw [coeff_two_eval₂_PS_of_isMultiAffine_singular hMA (oneStepUpSer P x u k c)
        (fun v ↦ by rw [coeff_zero_oneStepUpSer hMA hΔ hα hA u k c]; exact hsing v) htop1,
      eval_hessFormK_eq]
    simp_rw [coeff_zero_oneStepUpSer hMA hΔ hα hA u k c]
    unfold hessPoly
    simp only [map_sum, map_mul, eval_C, eval_X]
    refine Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr rfl fun w hw ↦ ?_
    have hvt : v ≠ top4V := Finset.ne_of_mem_erase hv
    have hwt_ne : w ≠ top4V := Finset.ne_of_mem_erase (Finset.mem_filter.mp hw).1
    have hc1 (z : Vertex 4) (hzt : z ≠ top4V) :
        PowerSeries.coeff 1 (oneStepUpSer P x u k c z) = MvPolynomial.eval u (UFormK g k z) := by
      unfold oneStepUpSer UFormK
      split_ifs with hlt heq
      · simp [oneStepCur]
      · exact coeff_one_oneStepLowerZ hMA hΔ hα hA u _
      · exfalso
        have hle4 := Cube.CountingCompletion.weight_le z
        have hne4 : weight z ≠ 4 := fun h4 ↦ hzt ((weightFin5_eq_four_iff z).mp (Fin.ext h4))
        have hwt' : ∀ (k' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth k' true v' : Vertex 5) = weight v' + 1 := by decide
        have := hwt' k z; omega
    rw [hc1 v hvt, hc1 w hwt_ne]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Prod.mk.injEq, Nat.reduceEqDiff, and_false, or_self, not_false_eq_true,
    hA0, hB0, hB1', hA1', hB2, zero_mul, mul_zero, add_zero, zero_add] at hc3
  rw [map_mul, map_mul]; linear_combination -hc3

/-- Helper for Case (C1) (Steps 1–3): proves `y = oneStepProfY P x (-c₀)` is a full singular point,
`s j * hessFormK i = s i * hessFormK j`, `H[bot4V, lagW3 q] = 0`, and `H[lagW3 q₁, lagW3 q₂] = 0`. -/
private theorem rank1_all_nonzero_hess_lag [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0) (hA1 : clearedA1 P = 0) (hB1 : clearedB1 P = 0)
    {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hA : MvPolynomial.eval x (allDegA P) ≠ 0)
    (hα1 : MvPolynomial.eval (midTriple (shift4Val P x)) (allDegAlpha P) ≠ 0)
    (hW0 : MvPolynomial.eval (midTriple x) (wronskian0 P) ≠ 0)
    {L₀ : MvPolynomial (Cube.InitialVertex 4) K} {s : Fin 5 → K}
    (hL0_ne : L₀ ≠ 0)
    (hL : ∀ i : Fin 5, LFormK
      (fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P))
      (fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))) i = C (s i) * L₀)
    (hs_all : ∀ i : Fin 5, s i ≠ 0)
    (hp_all : ∀ k : Fin 4, MvPolynomial.eval (splitProfX P x) (pderiv (singV k) P) / MvPolynomial.eval x (allDegA P) ≠ 0) :
    let g : Vertex 4 → K := fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P)
    let h1 : Vertex 4 → K := fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))
    let c₀ : K := MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V P) / h1 bot4V
    let y : Vertex 4 → K := oneStepProfY P x (-c₀)
    (∀ v : Vertex 4, MvPolynomial.eval y (pderiv v P) = 0) ∧
    (∀ i j : Fin 5, C (s j) * hessFormK P y g i = C (s i) * hessFormK P y g j) ∧
    (∀ q : Fin 4, MvPolynomial.eval y (pderiv bot4V (pderiv (lagW3 q) P)) = 0) := by
  intro g h1 c₀ y
  let p : Fin 4 → K := fun n ↦ g (singV n)
  have ha_ne : p 0 + p 1 + p 2 + p 3 ≠ 0 := by
    have hsum := sum_w1_g_ne_zero_of_wronskian0_ne_zero hMA hΔ hα hA hW0
    rwa [Fin.sum_univ_four] at hsum
  have hhb : h1 bot4V ≠ 0 := by
    dsimp only [h1]; rw [eval_pderiv_bot4V_pderiv_top4V_oneStepProfY hMA]; exact hα1
  -- Step 1: Choose `c` so `h_c bot4V = 0`, and prove `h_c v = 0` for ALL `v : Vertex 4`!
  let hc_fn : Vertex 4 → K := fun v ↦ MvPolynomial.eval y (pderiv v P)
  have hhc_bot : hc_fn bot4V = 0 := by
    dsimp only [hc_fn, y]
    have hlin := eval_update_of_degreeOf_le_one ((pderiv_degreeOf_le_bt bot4V top4V P).trans (hMA top4V))
      (oneStepProfY P x 0) (-c₀)
    have hup : update (oneStepProfY P x 0) top4V (-c₀) = y := oneStepProfY_update_top P x 0 (-c₀)
    have hup0 : update (oneStepProfY P x 0) top4V 0 = oneStepProfY P x 0 := oneStepProfY_update_top P x 0 0
    rw [hup, hup0, pderiv_comm_bt] at hlin
    rw [hlin]; dsimp only [c₀, h1] at hhb ⊢; field_simp [hhb]; ring
  -- Order-2 cross identity gives `s j * LFormK g hc_fn i = s i * LFormK g hc_fn j`:
  have hLhc_prop (i j : Fin 5) : C (s j) * LFormK g hc_fn i = C (s i) * LFormK g hc_fn j := by
    have h2 := allDeg_oneStep_order2_cross_eq hMA hc hΔ hA1 hB1 hα hA i j
    -- `hc_fn v = h0 v + (-c₀) * h1 v`, so `LFormK g hc_fn i = LFormK g h0 i + C (-c₀) * LFormK g h1 i`!
    have hdecomp (k : Fin 5) : LFormK g hc_fn k =
        LFormK g (fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v P)) k + C (-c₀) * LFormK g h1 k := by
      have hpt (v : Vertex 4) : hc_fn v = MvPolynomial.eval (oneStepProfY P x 0) (pderiv v P) + (-c₀) * h1 v := by
        dsimp only [hc_fn, y, h1]
        have hlin := eval_update_of_degreeOf_le_one ((pderiv_degreeOf_le_bt v top4V P).trans (hMA top4V))
          (oneStepProfY P x 0) (-c₀)
        have hup : update (oneStepProfY P x 0) top4V (-c₀) = y := oneStepProfY_update_top P x 0 (-c₀)
        have hup0 : update (oneStepProfY P x 0) top4V 0 = oneStepProfY P x 0 := oneStepProfY_update_top P x 0 0
        rw [hup, hup0, pderiv_comm_bt] at hlin
        linear_combination hlin
      rw [LFormK_congr g hc_fn (fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v P) + (-c₀) * h1 v) k (fun v _ ↦ hpt v),
        LFormK_add, LFormK_smul]
    have hcross : LFormK g hc_fn i * LFormK g h1 j = LFormK g hc_fn j * LFormK g h1 i := by
      rw [hdecomp i, hdecomp j]; linear_combination h2
    rw [hL i, hL j] at hcross
    have hfac : (C (s j) * LFormK g hc_fn i - C (s i) * LFormK g hc_fn j) * L₀ = 0 := by
      linear_combination hcross
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hL0_ne)
  -- Evaluate `hLhc_prop` at `singData (invColVec p k)` to kill `hc_fn (lagW3 q)`!
  have hhc_lag (q : Fin 4) : hc_fn (lagW3 q) = 0 := by
    let j : Fin 5 := 0
    let k : Fin 5 := j.succAbove q
    have hev := congrArg (MvPolynomial.eval (singData (invColVec p k))) (hLhc_prop j k)
    simp only [map_mul, eval_C] at hev
    have hev_L (i : Fin 5) : MvPolynomial.eval (singData (invColVec p k)) (LFormK g hc_fn i) =
        -(if i = k then 0 else hc_fn (lagW3 (ell i k)) * invColScale p k) := by
      rw [LFormK_eq_sum_UFormK, map_sum]
      have hset : (Finset.univ : Finset (Vertex 4)).erase top4V =
          Finset.image lagW3 Finset.univ ∪
          ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ weight v ≠ 3) := by
        ext v; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
          Finset.mem_image, Finset.mem_filter]
        revert v; decide
      have hdisj : Disjoint (Finset.image lagW3 Finset.univ)
          (((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ weight v ≠ 3)) := by decide
      rw [hset, Finset.sum_union hdisj]
      have hrest0 : ∑ v ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ weight v ≠ 3),
          MvPolynomial.eval (singData (invColVec p k)) (C (hc_fn v) * UFormK g i v) = 0 := by
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        rw [map_mul, eval_C, eval_UFormK_singData]
        by_cases hvb : v = bot4V
        · subst hvb; rw [hhc_bot, zero_mul]
        · rw [ite_eq_right hvb, dite_eq_right (Finset.mem_filter.mp hv).2, mul_zero]
      have hinj : Function.Injective lagW3 := by decide
      rw [hrest0, add_zero, Finset.sum_image (fun a _ b _ hab ↦ hinj hab)]
      have hmiss : ∀ (i' : Fin 5) (q' : Fin 4), missCoord (Fin.insertNth i' true (lagW3 q')) = i'.succAbove q' := by decide
      have hw3 : ∀ q' : Fin 4, weight (lagW3 q') = 3 := by decide
      have hneb : ∀ q' : Fin 4, lagW3 q' ≠ bot4V := by decide
      by_cases hik : i = k
      · subst hik; rw [ite_eq_left rfl, neg_zero]
        refine Finset.sum_eq_zero fun q' _ ↦ ?_
        rw [map_mul, eval_C, eval_UFormK_singData, ite_eq_right (hneb q'), dite_eq_left (hw3 q'),
          hmiss k q', eval_ZFormK_invColVec, ite_eq_right (Fin.succAbove_ne k q'), neg_zero, mul_zero]
      · rw [ite_eq_right hik, Finset.sum_eq_single (ell i k)]
        · have hsucc : ∀ (i' k' : Fin 5), i' ≠ k' → i'.succAbove (ell i' k') = k' := by decide
          rw [map_mul, eval_C, eval_UFormK_singData, ite_eq_right (hneb _), dite_eq_left (hw3 _),
            hmiss i _, hsucc i k hik, eval_ZFormK_invColVec, ite_eq_left rfl]; ring
        · intro q' _ hqne
          have hne_k : i.succAbove q' ≠ k := fun h0 ↦ hqne (by
            have : ∀ (i' : Fin 5) (q'' : Fin 4), ell i' (i'.succAbove q'') = q'' := by decide
            rw [← h0, this i q'])
          rw [map_mul, eval_C, eval_UFormK_singData, ite_eq_right (hneb q'), dite_eq_left (hw3 q'),
            hmiss i q', eval_ZFormK_invColVec, ite_eq_right hne_k, neg_zero, mul_zero]
        · intro hm; exact absurd (Finset.mem_univ _) hm
    rw [hev_L j, hev_L k, ite_eq_left rfl, neg_zero, mul_zero,
      ite_eq_right (Fin.succAbove_ne j q).symm] at hev
    have hell : ell j k = q := by
      have : ∀ (j' : Fin 5) (q' : Fin 4), ell j' (j'.succAbove q') = q' := by decide
      exact this j q
    rw [hell] at hev
    have hmul0 : s k * invColScale p k * hc_fn (lagW3 q) = 0 := by linear_combination -hev
    exact (mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero (hs_all k) (invColScale_ne_zero hp_all ha_ne k))
  -- Now `hc_fn (lagW3 q) = 0` for all `q`, so `hc_fn v = 0` for ALL `v ≠ top4V` in 5 lines!
  have hhc_all (v : Vertex 4) : hc_fn v = 0 := by
    by_cases hvt : v = top4V
    · subst hvt
      dsimp only [hc_fn, y]
      rw [eval_pderiv_top4V_oneStepProfY hMA]
      have h0 := congrArg (MvPolynomial.eval x) hA1
      rw [eval_clearedA1 P x hα, map_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hα)
    · by_cases hvb : v = bot4V
      · subst hvb; exact hhc_bot
      · by_cases hw3 : weight v = 3
        · have hex : ∃ q : Fin 4, v = lagW3 q := by
            have : ∀ w : Vertex 4, weight w = 3 → ∃ q : Fin 4, w = lagW3 q := by decide
            exact this v hw3
          obtain ⟨q, rfl⟩ := hex; exact hhc_lag q
        · -- `weight v ∈ {1, 2}`: pick `i = 0`, `M = ⟨insertNth 0 true v, _⟩`, and a coordinate `j ≠ 0` with `M j = false`!
          have hwlt3 : weight v < 3 := by
            have hle4 := Cube.CountingCompletion.weight_le v
            have hne4 : weight v ≠ 4 := fun h4 ↦ hvt ((weightFin5_eq_four_iff v).mp (Fin.ext h4))
            omega
          have hwt_true : ∀ (i' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth i' true v' : Vertex 5) = weight v' + 1 := by decide
          have hlt4 : weight (Fin.insertNth 0 true v : Vertex 5) < 4 := by rw [hwt_true]; omega
          let M : Cube.InitialVertex 4 := ⟨Fin.insertNth 0 true v, hlt4⟩
          have hex_j : ∃ j : Fin 5, M.val j = false := by
            have hne_all : ∃ j : Fin 5, M.val j ≠ true := by
              by_contra hall; push Not at hall
              have htop : M.val = fun _ ↦ true := funext hall
              have hw5 : weight M.val = 5 := by rw [htop]; decide
              have := M.property; omega
            obtain ⟨j, hj⟩ := hne_all
            exact ⟨j, Bool.eq_false_iff.mpr hj⟩
          obtain ⟨j, hMj⟩ := hex_j
          have hcoef := congrArg (fun q : MvPolynomial (Cube.InitialVertex 4) K ↦ q.coeff (Finsupp.single M 1))
            (hLhc_prop 0 j)
          rw [coeff_C_mul, coeff_C_mul, coeff_LFormK_general, coeff_LFormK_general] at hcoef
          have hsum0 (k : Fin 5) : (∑ l ∈ Finset.univ.erase k,
              if M.val l = false then hc_fn (lagW3 (ell k l)) * g (Fin.removeNth l M.val) else 0) = 0 :=
            Finset.sum_eq_zero fun l _ ↦ by rw [hhc_lag, zero_mul, ite_self]
          rw [hsum0 0, hsum0 j, sub_zero, sub_zero, hMj, ite_eq_right Bool.false_ne_true, mul_zero] at hcoef
          have hM0 : M.val 0 = true := by simp [M]
          have hrem0 : (Fin.removeNth 0 M.val : Vertex 4) = v := by simp [M]
          rw [hM0, ite_eq_left rfl, hrem0] at hcoef
          exact (mul_eq_zero.mp hcoef).resolve_left (hs_all j)
  -- Step 2: Order-3 cross identity at the full singular point `y` gives `s j * hessFormK P y g i = s i * hessFormK P y g j`!
  have hhess_prop (i j : Fin 5) : C (s j) * hessFormK P y g i = C (s i) * hessFormK P y g j := by
    have hpoly := order3_hess_cross_eq hMA hc hΔ hA1 hB1 hα hA (-c₀) hhc_all i j
    dsimp only at hpoly
    rw [hL i, hL j] at hpoly
    have hfac : (C (s j) * hessFormK P y g i - C (s i) * hessFormK P y g j) * L₀ = 0 := by
      linear_combination -hpoly
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hL0_ne)
  -- Step 3 (`E₁ × E₁`): Kill `b_q := H[bot4V, lagW3 q]` and `Q_{q1, q2} := H[lagW3 q1, lagW3 q2]`!
  let H (v w : Vertex 4) : K := MvPolynomial.eval y (pderiv v (pderiv w P))
  have hH_sym (v w : Vertex 4) : H v w = H w v := by dsimp only [H]; rw [pderiv_comm_bt]
  have hH_diag (v : Vertex 4) : H v v = 0 := by
    dsimp only [H]
    have hdeg := degreeOf_pderiv_self_eq_zero_bt (hMA v)
    have hp0 : pderiv v (pderiv v P) = 0 := by
      ext m; rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      have hne : (pderiv v P).coeff (m + Finsupp.single v 1) = 0 := by
        by_contra h1'
        have hle := (monomial_le_degreeOf v (mem_support_iff.mpr h1')).trans_eq hdeg
        simp at hle
      rw [hne, zero_mul]
    rw [hp0, map_zero]
  -- Evaluate `hessFormK P y g i` on `singData (invColVec p k)`:
  have hev_hess_col (i k : Fin 5) :
      MvPolynomial.eval (singData (invColVec p k)) (hessFormK P y g i) =
        if i = k then 0 else -H bot4V (lagW3 (ell i k)) * invColVec p k i * invColScale p k := by
    -- Use `2 * eval hessFormK = ∑_{v ≠ top} ∑_{w ≠ top, w ≠ v} H v w * U_i v * U_i w`?
    -- Even better: evaluate `eval_hessFormK_eq` directly, only `v = bot4V` and `v = lagW3 (ell i k)` are nonzero!
    rw [eval_hessFormK_eq]
    have hU0 (v : Vertex 4) (hvb : v ≠ bot4V) (hvq : ∀ q : Fin 4, v = lagW3 q → i.succAbove q ≠ k) :
        MvPolynomial.eval (singData (invColVec p k)) (UFormK g i v) = 0 := by
      rw [eval_UFormK_singData, ite_eq_right hvb]
      split_ifs with hw3
      · have hex : ∃ q : Fin 4, v = lagW3 q := by
          have : ∀ w : Vertex 4, weight w = 3 → ∃ q : Fin 4, w = lagW3 q := by decide
          exact this v hw3
        obtain ⟨q, rfl⟩ := hex
        have hmiss : ∀ (i' : Fin 5) (q' : Fin 4), missCoord (Fin.insertNth i' true (lagW3 q')) = i'.succAbove q' := by decide
        rw [hmiss i q, eval_ZFormK_invColVec, ite_eq_right (hvq q rfl), neg_zero]
      · rfl
    by_cases hik : i = k
    · subst hik; rw [ite_eq_left rfl]
      refine Finset.sum_eq_zero fun v hv ↦ Finset.sum_eq_zero fun w hw ↦ ?_
      have hv0 : v ≠ bot4V → MvPolynomial.eval (singData (invColVec p i)) (UFormK g i v) = 0 :=
        fun hvb ↦ hU0 v hvb (fun q _ ↦ Fin.succAbove_ne i q)
      have hw0 : w ≠ bot4V → MvPolynomial.eval (singData (invColVec p i)) (UFormK g i w) = 0 :=
        fun hwb ↦ hU0 w hwb (fun q _ ↦ Fin.succAbove_ne i q)
      by_cases hvb : v = bot4V
      · have hwb : w ≠ bot4V := fun h ↦ by
          have hlt := (Finset.mem_filter.mp hw).2; rw [hvb, h] at hlt; exact lt_irrefl _ hlt
        rw [hw0 hwb, mul_zero]
      · rw [hv0 hvb, mul_zero, zero_mul]
    · rw [ite_eq_right hik]
      let v₀ : Vertex 4 := lagW3 (ell i k)
      have hv₀_top : v₀ ≠ top4V := by dsimp only [v₀]; generalize ell i k = q; revert q; decide
      have hv₀_bot : v₀ ≠ bot4V := by dsimp only [v₀]; generalize ell i k = q; revert q; decide
      have hU_bot : MvPolynomial.eval (singData (invColVec p k)) (UFormK g i bot4V) = invColVec p k i := by
        rw [eval_UFormK_singData, ite_eq_left rfl]
      have hU_v0 : MvPolynomial.eval (singData (invColVec p k)) (UFormK g i v₀) = -invColScale p k := by
        rw [eval_UFormK_singData, ite_eq_right hv₀_bot]
        have hw3 : weight v₀ = 3 := by dsimp only [v₀]; generalize ell i k = q; revert q; decide
        have hmiss : ∀ (i' : Fin 5) (q' : Fin 4), missCoord (Fin.insertNth i' true (lagW3 q')) = i'.succAbove q' := by decide
        have hsucc : ∀ (i' k' : Fin 5), i' ≠ k' → i'.succAbove (ell i' k') = k' := by decide
        rw [dite_eq_left hw3, hmiss i (ell i k), hsucc i k hik, eval_ZFormK_invColVec, ite_eq_left rfl]
      have hU_other (v : Vertex 4) (hvb : v ≠ bot4V) (hvv0 : v ≠ v₀) :
          MvPolynomial.eval (singData (invColVec p k)) (UFormK g i v) = 0 := by
        refine hU0 v hvb fun q hq hsk ↦ hvv0 ?_
        have hell : ∀ (i' : Fin 5) (q' : Fin 4), ell i' (i'.succAbove q') = q' := by decide
        have hqeq : q = ell i k := by rw [← hsk, hell i q]
        rw [hq, hqeq]
      -- Only the unordered pair `{bot4V, v₀}` can be nonzero!
      rcases lt_or_gt_of_ne (fun h ↦ hv₀_bot ((Fintype.equivFin (Vertex 4)).injective h).symm) with hlt | hgt
      · rw [Finset.sum_eq_single bot4V]
        · rw [Finset.sum_eq_single v₀]
          · rw [hU_bot, hU_v0]; change H bot4V v₀ * invColVec p k i * (-invColScale p k) = _; ring
          · intro w hw hwv0
            have hwb : w ≠ bot4V := fun h ↦ lt_irrefl _ (h ▸ (Finset.mem_filter.mp hw).2)
            rw [hU_other w hwb hwv0, mul_zero]
          · intro hm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hv₀_top, Finset.mem_univ _⟩, hlt⟩) hm
        · intro v hv hvb
          by_cases hvv0 : v = v₀
          · subst hvv0
            refine Finset.sum_eq_zero fun w hw ↦ ?_
            have hwb : w ≠ bot4V := fun h ↦ lt_asymm hlt (h ▸ (Finset.mem_filter.mp hw).2)
            have hwv0 : w ≠ v₀ := fun h ↦ lt_irrefl _ (h ▸ (Finset.mem_filter.mp hw).2)
            rw [hU_other w hwb hwv0, mul_zero]
          · refine Finset.sum_eq_zero fun w _ ↦ by rw [hU_other v hvb hvv0, mul_zero, zero_mul]
        · intro hm; exact absurd (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩) hm
      · rw [Finset.sum_eq_single v₀]
        · rw [Finset.sum_eq_single bot4V]
          · rw [hU_bot, hU_v0]; change H v₀ bot4V * (-invColScale p k) * invColVec p k i = _
            rw [hH_sym v₀ bot4V]; ring
          · intro w hw hwb
            have hwv0 : w ≠ v₀ := fun h ↦ lt_irrefl _ (h ▸ (Finset.mem_filter.mp hw).2)
            rw [hU_other w hwb hwv0, mul_zero]
          · intro hm
            have hbt : bot4V ≠ top4V := by decide
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hbt, Finset.mem_univ _⟩, hgt⟩) hm
        · intro v hv hvv0
          by_cases hvb : v = bot4V
          · subst hvb
            refine Finset.sum_eq_zero fun w hw ↦ ?_
            have hwb : w ≠ bot4V := fun h ↦ lt_irrefl _ (h ▸ (Finset.mem_filter.mp hw).2)
            have hwv0 : w ≠ v₀ := fun h ↦ lt_asymm hgt (h ▸ (Finset.mem_filter.mp hw).2)
            rw [hU_other w hwb hwv0, mul_zero]
          · refine Finset.sum_eq_zero fun w _ ↦ by rw [hU_other v hvb hvv0, mul_zero, zero_mul]
        · intro hm; exact absurd (Finset.mem_erase.mpr ⟨hv₀_top, Finset.mem_univ _⟩) hm
  have hb_zero (q : Fin 4) : H bot4V (lagW3 q) = 0 := by
    have hkill (i k : Fin 5) (hik : i ≠ k) (hcol_ne : invColVec p k i ≠ 0) :
        H bot4V (lagW3 (ell i k)) = 0 := by
      have hev := congrArg (MvPolynomial.eval (singData (invColVec p k))) (hhess_prop i k)
      simp only [map_mul, eval_C, hev_hess_col, ite_true, ite_eq_right hik, mul_zero] at hev
      have h0 : s k * invColVec p k i * invColScale p k * H bot4V (lagW3 (ell i k)) = 0 := by
        linear_combination -hev
      exact (mul_eq_zero.mp h0).resolve_left
        (mul_ne_zero (mul_ne_zero (hs_all k) hcol_ne) (invColScale_ne_zero hp_all ha_ne k))
    fin_cases q
    · exact hkill 1 0 (by decide) (by simp [invColVec]; exact hp_all 0)
    · exact hkill 2 1 (by decide) (by simp [invColVec]; exact hp_all 0)
    · exact hkill 0 3 (by decide) (by simp [invColVec]; exact hp_all 3)
    · exact hkill 0 4 (by decide) (by simp [invColVec]; exact hp_all 3)
  exact ⟨hhc_all, hhess_prop, hb_zero⟩

/-- Helper for Case (C1) (Step 3b): kills `H[lagW3 q₁, lagW3 q₂] = 0` for all `q₁ ≠ q₂`. -/
private theorem rank1_all_nonzero_Q_zero {P : MvPolynomial (Vertex 4) K}
    {y g : Vertex 4 → K} {s : Fin 5 → K}
    (hs_all : ∀ i : Fin 5, s i ≠ 0)
    (hp_all : ∀ k : Fin 4, g (singV k) ≠ 0)
    (ha_ne : g (singV 0) + g (singV 1) + g (singV 2) + g (singV 3) ≠ 0)
    (hhess_prop : ∀ i j : Fin 5, C (s j) * hessFormK P y g i = C (s i) * hessFormK P y g j)
    (hb_zero : ∀ q : Fin 4, MvPolynomial.eval y (pderiv bot4V (pderiv (lagW3 q) P)) = 0)
    (q₁ q₂ : Fin 4) (hqne : q₁ ≠ q₂) :
    MvPolynomial.eval y (pderiv (lagW3 q₁) (pderiv (lagW3 q₂) P)) = 0 := by
  let p : Fin 4 → K := fun n ↦ g (singV n)
  let H (v w : Vertex 4) : K := MvPolynomial.eval y (pderiv v (pderiv w P))
  have hb_zero' (q : Fin 4) : H bot4V (lagW3 q) = 0 := hb_zero q
  have hH_sym (v w : Vertex 4) : H v w = H w v := by dsimp only [H]; rw [pderiv_comm_bt]
  change H (lagW3 q₁) (lagW3 q₂) = 0
  let a : Fin 5 := (0 : Fin 5).succAbove q₁
  let b : Fin 5 := (0 : Fin 5).succAbove q₂
  have hab : a ≠ b := fun h ↦ hqne (Fin.succAbove_right_injective h)
  have ha0 : a ≠ 0 := Fin.succAbove_ne 0 q₁
  have hb0 : b ≠ 0 := Fin.succAbove_ne 0 q₂
  let w : Fin 5 → K := fun m ↦ invColVec p a m + invColVec p b m
  have hZ_w (j : Fin 5) : MvPolynomial.eval (singData w) (ZFormK g j) =
      -(if j = a then invColScale p a else 0) - (if j = b then invColScale p b else 0) := by
    rw [eval_ZFormK_singData]
    have h1 := eval_ZFormK_invColVec g a j
    have h2 := eval_ZFormK_invColVec g b j
    rw [eval_ZFormK_singData] at h1 h2
    have hsum : ∑ m ∈ Finset.univ.erase j, g (singV (ell j m)) * w m =
        (∑ m ∈ Finset.univ.erase j, g (singV (ell j m)) * invColVec p a m) +
        (∑ m ∈ Finset.univ.erase j, g (singV (ell j m)) * invColVec p b m) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ ↦ by dsimp only [w]; ring
    rw [hsum]; linear_combination h1 + h2
  have hHa_0 : MvPolynomial.eval (singData w) (hessFormK P y g a) = 0 := by
    rw [eval_hessFormK_eq]
    refine Finset.sum_eq_zero fun v hv ↦ Finset.sum_eq_zero fun v' hv' ↦ ?_
    have hzero_term (u₁ u₂ : Vertex 4) (hneq : u₁ ≠ u₂) :
        H u₁ u₂ * MvPolynomial.eval (singData w) (UFormK g a u₁) *
          MvPolynomial.eval (singData w) (UFormK g a u₂) = 0 := by
      have hU0' (u : Vertex 4) (hub : u ≠ bot4V) (huq : u ≠ lagW3 (ell a b)) :
          MvPolynomial.eval (singData w) (UFormK g a u) = 0 := by
        rw [eval_UFormK_singData, ite_eq_right hub]
        split_ifs with hw3
        · have hex : ∃ q : Fin 4, u = lagW3 q := by
            have : ∀ z : Vertex 4, weight z = 3 → ∃ q : Fin 4, z = lagW3 q := by decide
            exact this u hw3
          obtain ⟨q, rfl⟩ := hex
          have hmiss : ∀ (i' : Fin 5) (q' : Fin 4), missCoord (Fin.insertNth i' true (lagW3 q')) = i'.succAbove q' := by decide
          have hneb : a.succAbove q ≠ b := fun h0 ↦ huq (by
            have hell : ∀ (i' : Fin 5) (q' : Fin 4), ell i' (i'.succAbove q') = q' := by decide
            rw [← h0, hell a q])
          rw [hmiss a q, hZ_w, ite_eq_right (Fin.succAbove_ne a q), ite_eq_right hneb]; ring
        · rfl
      by_cases h1b : u₁ = bot4V
      · by_cases h2q : u₂ = lagW3 (ell a b)
        · rw [h1b, h2q, hb_zero', zero_mul, zero_mul]
        · rw [hU0' u₂ (fun h ↦ hneq (h1b.trans h.symm)) h2q, mul_zero]
      · by_cases h1q : u₁ = lagW3 (ell a b)
        · by_cases h2b : u₂ = bot4V
          · rw [h1q, h2b, hH_sym, hb_zero', zero_mul, zero_mul]
          · rw [hU0' u₂ h2b (fun h ↦ hneq (h1q.trans h.symm)), mul_zero]
        · rw [hU0' u₁ h1b h1q, mul_zero, zero_mul]
    exact hzero_term v v' (fun h ↦ lt_irrefl _ (h ▸ (Finset.mem_filter.mp hv').2))
  have hH0_val : MvPolynomial.eval (singData w) (hessFormK P y g 0) =
      H (lagW3 q₁) (lagW3 q₂) * invColScale p a * invColScale p b := by
    rw [eval_hessFormK_eq]
    let u₁ := lagW3 q₁; let u₂ := lagW3 q₂
    have hu₁_top : u₁ ≠ top4V := (by decide : ∀ q' : Fin 4, lagW3 q' ≠ top4V) q₁
    have hu₂_top : u₂ ≠ top4V := (by decide : ∀ q' : Fin 4, lagW3 q' ≠ top4V) q₂
    have hu₁_bot : u₁ ≠ bot4V := (by decide : ∀ q' : Fin 4, lagW3 q' ≠ bot4V) q₁
    have hu₂_bot : u₂ ≠ bot4V := (by decide : ∀ q' : Fin 4, lagW3 q' ≠ bot4V) q₂
    have hmiss : ∀ (i' : Fin 5) (q' : Fin 4), missCoord (Fin.insertNth i' true (lagW3 q')) = i'.succAbove q' := by decide
    have hw3 : ∀ q' : Fin 4, weight (lagW3 q') = 3 := by decide
    have hU_u1 : MvPolynomial.eval (singData w) (UFormK g 0 u₁) = -invColScale p a := by
      rw [eval_UFormK_singData, ite_eq_right hu₁_bot, dite_eq_left (hw3 q₁), hmiss 0 q₁, hZ_w,
        ite_eq_left rfl, ite_eq_right hab]; ring
    have hU_u2 : MvPolynomial.eval (singData w) (UFormK g 0 u₂) = -invColScale p b := by
      rw [eval_UFormK_singData, ite_eq_right hu₂_bot, dite_eq_left (hw3 q₂), hmiss 0 q₂, hZ_w,
        ite_eq_right hab.symm, ite_eq_left rfl]; ring
    have hterm0 (v v' : Vertex 4) (hvne : v ≠ v')
        (hnot : ¬ ((v = u₁ ∧ v' = u₂) ∨ (v = u₂ ∧ v' = u₁))) :
        H v v' * MvPolynomial.eval (singData w) (UFormK g 0 v) *
          MvPolynomial.eval (singData w) (UFormK g 0 v') = 0 := by
      have hU0' (u : Vertex 4) (hub : u ≠ bot4V) (h1' : u ≠ u₁) (h2' : u ≠ u₂) :
          MvPolynomial.eval (singData w) (UFormK g 0 u) = 0 := by
        rw [eval_UFormK_singData, ite_eq_right hub]
        split_ifs with hw3'
        · have hex : ∃ q : Fin 4, u = lagW3 q := by
            have : ∀ z : Vertex 4, weight z = 3 → ∃ q : Fin 4, z = lagW3 q := by decide
            exact this u hw3'
          obtain ⟨q, rfl⟩ := hex
          have hna : (0 : Fin 5).succAbove q ≠ a := fun h ↦ h1' (congrArg lagW3 (Fin.succAbove_right_injective h))
          have hnb : (0 : Fin 5).succAbove q ≠ b := fun h ↦ h2' (congrArg lagW3 (Fin.succAbove_right_injective h))
          rw [hmiss 0 q, hZ_w, ite_eq_right hna, ite_eq_right hnb]; ring
        · rfl
      by_cases hvb : v = bot4V
      · by_cases hv'1 : v' = u₁
        · rw [hvb, hv'1, hb_zero', zero_mul, zero_mul]
        · by_cases hv'2 : v' = u₂
          · rw [hvb, hv'2, hb_zero', zero_mul, zero_mul]
          · rw [hU0' v' (fun h ↦ hvne (hvb.trans h.symm)) hv'1 hv'2, mul_zero]
      · by_cases hv'b : v' = bot4V
        · by_cases hv1 : v = u₁
          · rw [hv1, hv'b, hH_sym, hb_zero', zero_mul, zero_mul]
          · by_cases hv2 : v = u₂
            · rw [hv2, hv'b, hH_sym, hb_zero', zero_mul, zero_mul]
            · rw [hU0' v hvb hv1 hv2, mul_zero, zero_mul]
        · by_cases hv1 : v = u₁
          · have hv'2 : v' ≠ u₂ := fun h ↦ hnot (Or.inl ⟨hv1, h⟩)
            rw [hU0' v' hv'b (fun h ↦ hvne (hv1.trans h.symm)) hv'2, mul_zero]
          · by_cases hv2 : v = u₂
            · have hv'1 : v' ≠ u₁ := fun h ↦ hnot (Or.inr ⟨hv2, h⟩)
              rw [hU0' v' hv'b hv'1 (fun h ↦ hvne (hv2.trans h.symm)), mul_zero]
            · rw [hU0' v hvb hv1 hv2, mul_zero, zero_mul]
    have hu_ne : u₁ ≠ u₂ := fun h ↦ hqne ((by decide : Function.Injective lagW3) h)
    rcases lt_or_gt_of_ne (fun h ↦ hu_ne ((Fintype.equivFin (Vertex 4)).injective h)) with hlt | hgt
    · rw [Finset.sum_eq_single u₁]
      · rw [Finset.sum_eq_single u₂]
        · rw [hU_u1, hU_u2]; change H u₁ u₂ * (-invColScale p a) * (-invColScale p b) = _; ring
        · intro v' hv' hv'2
          exact hterm0 u₁ v' (fun h ↦ lt_irrefl _ (h ▸ (Finset.mem_filter.mp hv').2)) (by tauto)
        · intro hm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hu₂_top, Finset.mem_univ _⟩, hlt⟩) hm
      · intro v hv hv1
        refine Finset.sum_eq_zero fun v' hv' ↦ ?_
        have hlt' := (Finset.mem_filter.mp hv').2
        refine hterm0 v v' (fun h ↦ lt_irrefl _ (h ▸ hlt')) ?_
        rintro (⟨h1', _⟩ | ⟨h1', h2'⟩)
        · exact hv1 h1'
        · rw [h1', h2'] at hlt'; exact lt_asymm hlt hlt'
      · intro hm; exact absurd (Finset.mem_erase.mpr ⟨hu₁_top, Finset.mem_univ _⟩) hm
    · rw [Finset.sum_eq_single u₂]
      · rw [Finset.sum_eq_single u₁]
        · rw [hU_u1, hU_u2]; change H u₂ u₁ * (-invColScale p b) * (-invColScale p a) = _
          rw [hH_sym u₂ u₁]; ring
        · intro v' hv' hv'1
          exact hterm0 u₂ v' (fun h ↦ lt_irrefl _ (h ▸ (Finset.mem_filter.mp hv').2)) (by tauto)
        · intro hm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hu₁_top, Finset.mem_univ _⟩, hgt⟩) hm
      · intro v hv hv2
        refine Finset.sum_eq_zero fun v' hv' ↦ ?_
        have hlt' := (Finset.mem_filter.mp hv').2
        refine hterm0 v v' (fun h ↦ lt_irrefl _ (h ▸ hlt')) ?_
        rintro (⟨h1', h2'⟩ | ⟨h1', _⟩)
        · rw [h1', h2'] at hlt'; exact lt_asymm hgt hlt'
        · exact hv2 h1'
      · intro hm; exact absurd (Finset.mem_erase.mpr ⟨hu₂_top, Finset.mem_univ _⟩) hm
  have hev := congrArg (MvPolynomial.eval (singData w)) (hhess_prop 0 a)
  simp only [map_mul, eval_C, hHa_0, hH0_val, mul_zero] at hev
  have h0 : s a * invColScale p a * invColScale p b * H (lagW3 q₁) (lagW3 q₂) = 0 := by
    linear_combination hev
  exact (mul_eq_zero.mp h0).resolve_left
    (mul_ne_zero (mul_ne_zero (hs_all a) (invColScale_ne_zero hp_all ha_ne a)) (invColScale_ne_zero hp_all ha_ne b))

/-- **Exclusion of Case (C1) (`∀ i, s i ≠ 0`, `∀ k, p k ≠ 0`, `¬ ∃ r', singletonBlock r' p = 0`):**
for EVERY `AllDegCandidate P` (`d ≤ 16`, `[Infinite K]`) at a good point `x` with `W₀(shift) ≠ 0`,
Case (C1) is impossible! -/
theorem not_worldI_rank1_all_nonzero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0) (hA1 : clearedA1 P = 0) (hB1 : clearedB1 P = 0)
    {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hA : MvPolynomial.eval x (allDegA P) ≠ 0)
    (hα1 : MvPolynomial.eval (midTriple (shift4Val P x)) (allDegAlpha P) ≠ 0)
    (hW0 : MvPolynomial.eval (midTriple x) (wronskian0 P) ≠ 0)
    (hW0sh : MvPolynomial.eval (midTriple (shift4Val P x)) (wronskian0 P) ≠ 0)
    {L₀ : MvPolynomial (Cube.InitialVertex 4) K} {s : Fin 5 → K}
    (hL0_ne : L₀ ≠ 0)
    (hL : ∀ i : Fin 5, LFormK
      (fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P))
      (fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))) i = C (s i) * L₀)
    (hs_all : ∀ i : Fin 5, s i ≠ 0)
    (hp_all : ∀ k : Fin 4, MvPolynomial.eval (splitProfX P x) (pderiv (singV k) P) / MvPolynomial.eval x (allDegA P) ≠ 0)
    (hnot_zeta : ¬ ∃ r' : Fin 4 → K,
      singletonBlock r' (fun k ↦ MvPolynomial.eval (splitProfX P x) (pderiv (singV k) P) / MvPolynomial.eval x (allDegA P)) = 0) :
    False := by
  let g : Vertex 4 → K := fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P)
  let h1 : Vertex 4 → K := fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))
  let p : Fin 4 → K := fun n ↦ g (singV n)
  let c₀ : K := MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V P) / h1 bot4V
  let y : Vertex 4 → K := oneStepProfY P x (-c₀)
  let H (v w : Vertex 4) : K := MvPolynomial.eval y (pderiv v (pderiv w P))
  have hH_sym (v w : Vertex 4) : H v w = H w v := by dsimp only [H]; rw [pderiv_comm_bt]
  have hH_diag (v : Vertex 4) : H v v = 0 := by
    dsimp only [H]
    have hdeg := degreeOf_pderiv_self_eq_zero_bt (hMA v)
    have hp0 : pderiv v (pderiv v P) = 0 := by
      ext m; rw [coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      have hne : (pderiv v P).coeff (m + Finsupp.single v 1) = 0 := by
        by_contra h1'
        have hle := (monomial_le_degreeOf v (mem_support_iff.mpr h1')).trans_eq hdeg
        simp at hle
      rw [hne, zero_mul]
    rw [hp0, map_zero]
  obtain ⟨hhc_all, hhess_prop, hb_zero'⟩ :=
    rank1_all_nonzero_hess_lag hMA hc hΔ hA1 hB1 hα hA hα1 hW0 hL0_ne hL hs_all hp_all
  have ha_ne : p 0 + p 1 + p 2 + p 3 ≠ 0 := by
    have hsum := sum_w1_g_ne_zero_of_wronskian0_ne_zero hMA hΔ hα hA hW0
    rwa [Fin.sum_univ_four] at hsum
  have hb_zero (q : Fin 4) : H bot4V (lagW3 q) = 0 := hb_zero' q
  have hQ_zero (q₁ q₂ : Fin 4) (hqne : q₁ ≠ q₂) : H (lagW3 q₁) (lagW3 q₂) = 0 :=
    rank1_all_nonzero_Q_zero hs_all hp_all ha_ne hhess_prop hb_zero' q₁ q₂ hqne
  -- Step 4 (`E₁ × E₂`): For every `k : Fin 4`, prove `H bot4V (singV k) = 0`!
  -- Because `H bot4V (lagW3 q) = 0` and `H (lagW3 q1) (lagW3 q2) = 0`, evaluating the bilinear polarization of
  -- `hessFormK` on `(e_{singInitK m}, e_{pairInit {a, b}})` (with `b = a.succAbove k`) kills ALL `g(pairV)` terms!
  have hH_bot_sing (k : Fin 4) : H bot4V (singV k) = 0 := by
    by_contra hvk_ne
    apply hnot_zeta
    refine ⟨fun q ↦ H (lagW3 q) (singV k) / H bot4V (singV k), ?_⟩
    ext a m
    -- Pick `b = a.succAbove k`, `P_M = ⟨insertNth a true (singV k), _⟩`, and `c ∉ {a, b}`!
    let b : Fin 5 := a.succAbove k
    have hlt_M : weight (Fin.insertNth a true (singV k) : Vertex 5) < 4 := by
      have : ∀ (a' : Fin 5) (k' : Fin 4), weight (Fin.insertNth a' true (singV k') : Vertex 5) < 4 := by decide
      exact this a k
    let M2 : Cube.InitialVertex 4 := ⟨Fin.insertNth a true (singV k), hlt_M⟩
    have hex_c : ∃ c : Fin 5, c ≠ a ∧ c ≠ b := by
      have : ∀ (a' b' : Fin 5), ∃ c' : Fin 5, c' ≠ a' ∧ c' ≠ b' := by decide
      exact this a b
    obtain ⟨c, hca, hcb⟩ := hex_c
    -- Polarize `hessFormK P y g i` at `u₁ = Pi.single (singInitK m) 1`, `u₂ = Pi.single M2 1` via
    -- `hess(u₁ + u₂) - hess(u₁) - hess(u₂) = ∑_{v ≠ top} ∑_{w ≠ top} H v w * U_i(v)(u₁) * U_i(w)(u₂)`!
    let u₁ : Cube.InitialData 4 K := Pi.single (singInitK m) 1
    let u₂ : Cube.InitialData 4 K := Pi.single M2 1
    let u₁₂ : Cube.InitialData 4 K := fun N ↦ u₁ N + u₂ N
    have hpol (i : Fin 5) :
        MvPolynomial.eval u₁₂ (hessFormK P y g i) - MvPolynomial.eval u₁ (hessFormK P y g i) -
          MvPolynomial.eval u₂ (hessFormK P y g i) =
        ∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
          ∑ w ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
            H v w * MvPolynomial.eval u₁ (UFormK g i v) * MvPolynomial.eval u₂ (UFormK g i w) := by
      -- Standard polarization: `hess(u₁ + u₂) - hess(u₁) - hess(u₂) = ∑_{v<w} H v w (U v u1 * U w u2 + U v u2 * U w u1)`
      -- = `∑_v ∑_{w ≠ v} H v w U v u1 U w u2` = `∑_v ∑_w H v w U v u1 U w u2` (since `H v v = 0`)!
      have hU_add (v : Vertex 4) :
          MvPolynomial.eval u₁₂ (UFormK g i v) = MvPolynomial.eval u₁ (UFormK g i v) + MvPolynomial.eval u₂ (UFormK g i v) := by
        obtain ⟨cU, hcU⟩ := UFormK_isLinear g i v
        rw [hcU, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun N _ ↦ by simp only [map_mul, eval_C, eval_X, u₁₂]; ring
      rw [eval_hessFormK_eq, eval_hessFormK_eq, eval_hessFormK_eq]
      set S := (Finset.univ : Finset (Vertex 4)).erase top4V
      have h1' : (∑ v ∈ S, ∑ w ∈ S.filter (fun w ↦ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) w),
            H v w * MvPolynomial.eval u₁₂ (UFormK g i v) * MvPolynomial.eval u₁₂ (UFormK g i w)) -
          (∑ v ∈ S, ∑ w ∈ S.filter (fun w ↦ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) w),
            H v w * MvPolynomial.eval u₁ (UFormK g i v) * MvPolynomial.eval u₁ (UFormK g i w)) -
          (∑ v ∈ S, ∑ w ∈ S.filter (fun w ↦ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) w),
            H v w * MvPolynomial.eval u₂ (UFormK g i v) * MvPolynomial.eval u₂ (UFormK g i w)) =
          ∑ v ∈ S, ∑ w ∈ S.filter (fun w ↦ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) w),
            (H v w * MvPolynomial.eval u₁ (UFormK g i v) * MvPolynomial.eval u₂ (UFormK g i w) +
             H w v * MvPolynomial.eval u₁ (UFormK g i w) * MvPolynomial.eval u₂ (UFormK g i v)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [hU_add v, hU_add w, hH_sym w v]; ring
      change (∑ v ∈ S, ∑ w ∈ S.filter (fun w ↦ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) w),
            H v w * MvPolynomial.eval u₁₂ (UFormK g i v) * MvPolynomial.eval u₁₂ (UFormK g i w)) -
          (∑ v ∈ S, ∑ w ∈ S.filter (fun w ↦ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) w),
            H v w * MvPolynomial.eval u₁ (UFormK g i v) * MvPolynomial.eval u₁ (UFormK g i w)) -
          (∑ v ∈ S, ∑ w ∈ S.filter (fun w ↦ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) w),
            H v w * MvPolynomial.eval u₂ (UFormK g i v) * MvPolynomial.eval u₂ (UFormK g i w)) = _
      rw [h1']
      -- Split RHS `∑_v ∑_w` into `v < w`, `w < v`, and `v = w` (0 since `H v v = 0`):
      let t (v w : Vertex 4) : K := H v w * MvPolynomial.eval u₁ (UFormK g i v) * MvPolynomial.eval u₂ (UFormK g i w)
      have hrhs_split (v : Vertex 4) (hv : v ∈ S) :
          ∑ w ∈ S, t v w =
            (∑ w ∈ S.filter (fun w ↦ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) w), t v w) +
            (∑ w ∈ S.filter (fun w ↦ Fintype.equivFin (Vertex 4) w < Fintype.equivFin (Vertex 4) v), t v w) := by
        rw [← Finset.add_sum_erase S (fun w ↦ t v w) hv, show t v v = 0 by simp [t, hH_diag], zero_add,
          ← Finset.sum_union (Finset.disjoint_filter.mpr fun w _ h1 h2 ↦ lt_asymm h1 h2)]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext w; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hwv, hwS⟩
          rcases lt_trichotomy (Fintype.equivFin (Vertex 4) v) (Fintype.equivFin (Vertex 4) w) with h | h | h
          · exact Or.inl ⟨hwS, h⟩
          · exact absurd ((Fintype.equivFin (Vertex 4)).injective h).symm hwv
          · exact Or.inr ⟨hwS, h⟩
        · rintro (⟨hwS, h⟩ | ⟨hwS, h⟩)
          · exact ⟨fun he ↦ lt_irrefl _ (he ▸ h), hwS⟩
          · exact ⟨fun he ↦ lt_irrefl _ (he ▸ h), hwS⟩
      rw [Finset.sum_congr rfl fun v hv ↦ hrhs_split v hv, Finset.sum_add_distrib]
      have hswap : (∑ v ∈ S, ∑ w ∈ S.filter (fun w ↦ Fintype.equivFin (Vertex 4) w < Fintype.equivFin (Vertex 4) v), t v w) =
          ∑ v ∈ S, ∑ w ∈ S.filter (fun w ↦ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) w), t w v := by
        have hA' : ∀ v ∈ S, ∑ w ∈ S.filter (fun w ↦ Fintype.equivFin (Vertex 4) w < Fintype.equivFin (Vertex 4) v), t v w =
            ∑ w ∈ S, if Fintype.equivFin (Vertex 4) w < Fintype.equivFin (Vertex 4) v then t v w else 0 := fun v _ ↦ Finset.sum_filter _ _
        have hB' : ∀ v ∈ S, ∑ w ∈ S.filter (fun w ↦ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) w), t w v =
            ∑ w ∈ S, if Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) w then t w v else 0 := fun v _ ↦ Finset.sum_filter _ _
        rw [Finset.sum_congr rfl hA', Finset.sum_congr rfl hB', Finset.sum_comm]
      rw [hswap, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ by rw [← Finset.sum_add_distrib]
    -- Compute `hpol i` for ANY `i`:
    -- Notice `u₁` (wt 1) ONLY gives nonzero `U_i v u₁` for `v = bot4V` or `v = lagW3 q`!
    -- And since `H bot4V (lagW3 _) = 0` AND `H (lagW3 _) (lagW3 _) = 0`, in `∑_v ∑_w H v w U v u1 U w u2`,
    -- `w = lagW3 _` ALWAYS contributes ZERO (because `H v (lagW3 _) = 0` for `v = bot4V` AND `v = lagW3 _`)!!
    -- And `u₂` (wt 2, `M2`) has `U_i w u₂ ≠ 0` (for `w ≠ lagW3`) ONLY when `w = singV k'` with `insertNth i true (singV k') = M2`!
    have hpol_eval (i : Fin 5) :
        (∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
          ∑ w ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
            H v w * MvPolynomial.eval u₁ (UFormK g i v) * MvPolynomial.eval u₂ (UFormK g i w)) =
        if i = a then
          H bot4V (singV k) * (if a = m then 1 else 0) -
          ∑ q : Fin 4, H (lagW3 q) (singV k) * (if a.succAbove q = m then 0 else p (ell (a.succAbove q) m))
        else if i = b then
          H bot4V (singV (ell b a)) * (if b = m then 1 else 0) -
          ∑ q : Fin 4, H (lagW3 q) (singV (ell b a)) * (if b.succAbove q = m then 0 else p (ell (b.succAbove q) m))
        else 0 := by
      have hu1_zero (v : Vertex 4) (hvb : v ≠ bot4V) (hw3 : weight v ≠ 3) :
          MvPolynomial.eval u₁ (UFormK g i v) = 0 := by
        have hsd : u₁ = singData (Pi.single m 1) := by
          funext N; by_cases hN : N = singInitK m
          · subst hN; simp [u₁, singData_singInitK]
          · simp only [u₁, Pi.single_eq_of_ne hN, singData]
            symm; refine Finset.sum_eq_zero fun l _ ↦ ?_
            by_cases hlm : l = m
            · subst hlm; simp [hN]
            · simp [Pi.single_eq_of_ne hlm]
        rw [hsd, eval_UFormK_singData, ite_eq_right hvb, dite_eq_right hw3]
      have hu2_nonlag (w : Vertex 4) (hwt : w ≠ top4V) (hw3 : weight w ≠ 3) :
          MvPolynomial.eval u₂ (UFormK g i w) =
            if h : weight (Fin.insertNth i true w : Vertex 5) < 4 then
              if (⟨Fin.insertNth i true w, h⟩ : Cube.InitialVertex 4) = M2 then 1 else 0
            else 0 := by
        have hlt4 : weight (Fin.insertNth i true w : Vertex 5) < 4 := by
          have hle4 := Cube.CountingCompletion.weight_le w
          have hne4 : weight w ≠ 4 := fun h4 ↦ hwt ((weightFin5_eq_four_iff w).mp (Fin.ext h4))
          have hwt' : ∀ (i' : Fin 5) (v' : Vertex 4), weight (Fin.insertNth i' true v' : Vertex 5) = weight v' + 1 := by decide
          have := hwt' i w; omega
        unfold UFormK; rw [dite_eq_left hlt4, dite_eq_left hlt4, eval_X]; simp [u₂, Pi.single_apply]
      -- First kill every `w` with `weight w = 3` (since `v` must be `bot4V` or `lagW3`, and `H v w = 0` for both!)
      have hterm_w3 (v w : Vertex 4) (hw3 : weight w = 3) :
          H v w * MvPolynomial.eval u₁ (UFormK g i v) * MvPolynomial.eval u₂ (UFormK g i w) = 0 := by
        have hex : ∃ q : Fin 4, w = lagW3 q := by
          have : ∀ z : Vertex 4, weight z = 3 → ∃ q : Fin 4, z = lagW3 q := by decide
          exact this w hw3
        obtain ⟨q, rfl⟩ := hex
        by_cases hvb : v = bot4V
        · rw [hvb, hb_zero, zero_mul, zero_mul]
        · by_cases hv3 : weight v = 3
          · have hex2 : ∃ q' : Fin 4, v = lagW3 q' := by
              have : ∀ z : Vertex 4, weight z = 3 → ∃ q' : Fin 4, z = lagW3 q' := by decide
              exact this v hv3
            obtain ⟨q', rfl⟩ := hex2
            by_cases hqq : q' = q
            · rw [hqq, hH_diag, zero_mul, zero_mul]
            · rw [hQ_zero q' q hqq, zero_mul, zero_mul]
          · rw [hu1_zero v hvb hv3, mul_zero, zero_mul]
      -- Now for `w` with `weight w ≠ 3`: `⟨insertNth i true w, _⟩ = M2` iff `(i = a ∧ w = singV k)` OR `(i = b ∧ w = singV (ell b a))`!
      have hins_M2 (w : Vertex 4) (hwt : w ≠ top4V) (hw3 : weight w ≠ 3) :
          (Fin.insertNth i true w : Vertex 5) = M2.val ↔
            (i = a ∧ w = singV k) ∨ (i = b ∧ w = singV (ell b a)) := by
        have h : ∀ (i' a' : Fin 5) (k' : Fin 4) (w' : Vertex 4),
            (Fin.insertNth i' true w' : Vertex 5) = Fin.insertNth a' true (singV k') ↔
              (i' = a' ∧ w' = singV k') ∨ (i' = a'.succAbove k' ∧ w' = singV (ell (a'.succAbove k') a')) := by decide
        exact h i a k w
      -- Evaluate `∑_{v ≠ top} H v w₀ * U_i(v)(u₁)`:
      have hsum_v (w₀ : Vertex 4) :
          (∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
            H v w₀ * MvPolynomial.eval u₁ (UFormK g i v)) =
          H bot4V w₀ * (if i = m then 1 else 0) -
          ∑ q : Fin 4, H (lagW3 q) w₀ * (if i.succAbove q = m then 0 else p (ell (i.succAbove q) m)) := by
        have hsplit : (Finset.univ : Finset (Vertex 4)).erase top4V =
            {bot4V} ∪ Finset.image lagW3 Finset.univ ∪
            ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ v ≠ bot4V ∧ weight v ≠ 3) := by
          ext v; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
            Finset.mem_singleton, Finset.mem_image, Finset.mem_filter]
          revert v; decide
        have hd1 : Disjoint ({bot4V} : Finset (Vertex 4)) (Finset.image lagW3 Finset.univ) := by decide
        have hd2 : Disjoint ({bot4V} ∪ Finset.image lagW3 Finset.univ)
            (((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ v ≠ bot4V ∧ weight v ≠ 3)) := by decide
        rw [hsplit, Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
        have hfilt0 : ∑ v ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ v ≠ bot4V ∧ weight v ≠ 3),
            H v w₀ * MvPolynomial.eval u₁ (UFormK g i v) = 0 :=
          Finset.sum_eq_zero fun v hv ↦ by
            have hp' := (Finset.mem_filter.mp hv).2; rw [hu1_zero v hp'.1 hp'.2, mul_zero]
        rw [hfilt0, add_zero]
        have hsd : u₁ = singData (Pi.single (M := fun _ : Fin 5 ↦ K) m 1) := by
          funext N; by_cases hN : N = singInitK m
          · subst hN; simp [u₁, singData_singInitK]
          · simp only [u₁, Pi.single_eq_of_ne hN, singData]
            symm; refine Finset.sum_eq_zero fun l _ ↦ ?_
            by_cases hlm : l = m
            · subst hlm; simp [hN]
            · simp [Pi.single_eq_of_ne hlm]
        have hUb : MvPolynomial.eval u₁ (UFormK g i bot4V) = if i = m then 1 else 0 := by
          rw [hsd, eval_UFormK_singData, ite_eq_left rfl, Pi.single_apply]
        have hinj : Function.Injective lagW3 := by decide
        rw [hUb, Finset.sum_image (fun a' _ b' _ hab' ↦ hinj hab')]
        have hmiss : ∀ (i' : Fin 5) (q' : Fin 4), missCoord (Fin.insertNth i' true (lagW3 q')) = i'.succAbove q' := by decide
        have hw3 : ∀ q' : Fin 4, weight (lagW3 q') = 3 := by decide
        have hneb : ∀ q' : Fin 4, lagW3 q' ≠ bot4V := by decide
        have hlag_sum : (∑ q : Fin 4, H (lagW3 q) w₀ * MvPolynomial.eval u₁ (UFormK g i (lagW3 q))) =
            -(∑ q : Fin 4, H (lagW3 q) w₀ * (if i.succAbove q = m then 0 else p (ell (i.succAbove q) m))) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [hsd, eval_UFormK_singData, ite_eq_right (hneb q), dite_eq_left (hw3 q),
            hmiss i q, eval_ZFormK_singData]
          by_cases hqm : i.succAbove q = m
          · rw [ite_eq_left hqm, mul_zero, neg_zero]
            have h0 : ∑ l ∈ Finset.univ.erase (i.succAbove q), g (singV (ell (i.succAbove q) l)) *
                Pi.single (M := fun _ : Fin 5 ↦ K) m 1 l = 0 :=
              Finset.sum_eq_zero fun l hl ↦ by
                rw [Pi.single_eq_of_ne (by rw [← hqm]; exact Finset.ne_of_mem_erase hl), mul_zero]
            rw [h0, neg_zero, mul_zero]
          · rw [ite_eq_right hqm, Finset.sum_eq_single m]
            · rw [Pi.single_eq_same, mul_one]; dsimp only [p]; ring
            · intro l _ hlm; rw [Pi.single_eq_of_ne hlm, mul_zero]
            · intro hm; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hqm, Finset.mem_univ _⟩) hm
        rw [hlag_sum]; ring
      rw [Finset.sum_comm]
      by_cases hia : i = a
      · subst hia; rw [ite_eq_left rfl, Finset.sum_eq_single (singV k)]
        · have hu2_1 : MvPolynomial.eval u₂ (UFormK g i (singV k)) = 1 := by
            have hsk_top : ∀ k' : Fin 4, singV k' ≠ top4V := by decide
            have hsk_w3 : ∀ k' : Fin 4, weight (singV k') ≠ 3 := by decide
            rw [hu2_nonlag (singV k) (hsk_top k) (hsk_w3 k),
              dite_eq_left hlt_M, ite_eq_left rfl]
          simp_rw [hu2_1, mul_one]; exact hsum_v (singV k)
        · intro w hw hwk
          by_cases hw3 : weight w = 3
          · exact Finset.sum_eq_zero fun v _ ↦ hterm_w3 v w hw3
          · have hwt := Finset.ne_of_mem_erase hw
            have hu2_0 : MvPolynomial.eval u₂ (UFormK g i w) = 0 := by
              rw [hu2_nonlag w hwt hw3]
              split_ifs with hlt heq
              · exfalso
                have hval : (Fin.insertNth i true w : Vertex 5) = M2.val := congrArg Subtype.val heq
                rcases (hins_M2 w hwt hw3).mp hval with ⟨_, hw'⟩ | ⟨hib, _⟩
                · exact hwk hw'
                · exact (Fin.succAbove_ne i k).symm hib
              · rfl
              · rfl
            exact Finset.sum_eq_zero fun v _ ↦ by rw [hu2_0, mul_zero]
        · intro hm
          have hsk_top : ∀ k' : Fin 4, singV k' ≠ top4V := by decide
          exact absurd (Finset.mem_erase.mpr ⟨hsk_top k, Finset.mem_univ _⟩) hm
      · rw [ite_eq_right hia]
        by_cases hib : i = b
        · subst hib; rw [ite_eq_left rfl, Finset.sum_eq_single (singV (ell b a))]
          · have hu2_1 : MvPolynomial.eval u₂ (UFormK g b (singV (ell b a))) = 1 := by
              have hlt' : weight (Fin.insertNth b true (singV (ell b a)) : Vertex 5) < 4 := by
                have : ∀ (b' : Fin 5) (q' : Fin 4), weight (Fin.insertNth b' true (singV q') : Vertex 5) < 4 := by decide
                exact this b (ell b a)
              have hsk_top : ∀ q' : Fin 4, singV q' ≠ top4V := by decide
              have hsk_w3 : ∀ q' : Fin 4, weight (singV q') ≠ 3 := by decide
              have heq' : (Fin.insertNth b true (singV (ell b a)) : Vertex 5) = M2.val :=
                (hins_M2 _ (hsk_top _) (hsk_w3 _)).mpr (Or.inr ⟨rfl, rfl⟩)
              rw [hu2_nonlag _ (hsk_top _) (hsk_w3 _),
                dite_eq_left hlt', ite_eq_left (Subtype.ext heq')]
            simp_rw [hu2_1, mul_one]; exact hsum_v (singV (ell b a))
          · intro w hw hwk
            by_cases hw3 : weight w = 3
            · exact Finset.sum_eq_zero fun v _ ↦ hterm_w3 v w hw3
            · have hwt := Finset.ne_of_mem_erase hw
              have hu2_0 : MvPolynomial.eval u₂ (UFormK g b w) = 0 := by
                rw [hu2_nonlag w hwt hw3]
                split_ifs with hlt heq
                · exfalso
                  have hval : (Fin.insertNth b true w : Vertex 5) = M2.val := congrArg Subtype.val heq
                  rcases (hins_M2 w hwt hw3).mp hval with ⟨hba, _⟩ | ⟨_, hw'⟩
                  · exact hia hba
                  · exact hwk hw'
                · rfl
                · rfl
              exact Finset.sum_eq_zero fun v _ ↦ by rw [hu2_0, mul_zero]
          · intro hm; exact absurd (Finset.mem_erase.mpr ⟨by generalize ell b a = q'; revert q'; decide, Finset.mem_univ _⟩) hm
        · rw [ite_eq_right hib]
          refine Finset.sum_eq_zero fun w hw ↦ ?_
          by_cases hw3 : weight w = 3
          · exact Finset.sum_eq_zero fun v _ ↦ hterm_w3 v w hw3
          · have hwt := Finset.ne_of_mem_erase hw
            have hu2_0 : MvPolynomial.eval u₂ (UFormK g i w) = 0 := by
              rw [hu2_nonlag w hwt hw3]
              split_ifs with hlt heq
              · exfalso
                have hval : (Fin.insertNth i true w : Vertex 5) = M2.val := congrArg Subtype.val heq
                rcases (hins_M2 w hwt hw3).mp hval with ⟨h1', _⟩ | ⟨h2', _⟩
                · exact hia h1'
                · exact hib h2'
              · rfl
              · rfl
            exact Finset.sum_eq_zero fun v _ ↦ by rw [hu2_0, mul_zero]
    -- Apply `hhess_prop a c` polarized on `(u₁, u₂)`!
    have hev12 := congrArg (MvPolynomial.eval u₁₂) (hhess_prop a c)
    have hev1 := congrArg (MvPolynomial.eval u₁) (hhess_prop a c)
    have hev2 := congrArg (MvPolynomial.eval u₂) (hhess_prop a c)
    simp only [map_mul, eval_C] at hev12 hev1 hev2
    have hpol_eq : s c * (MvPolynomial.eval u₁₂ (hessFormK P y g a) - MvPolynomial.eval u₁ (hessFormK P y g a) -
          MvPolynomial.eval u₂ (hessFormK P y g a)) =
        s a * (MvPolynomial.eval u₁₂ (hessFormK P y g c) - MvPolynomial.eval u₁ (hessFormK P y g c) -
          MvPolynomial.eval u₂ (hessFormK P y g c)) := by
      linear_combination hev12 - hev1 - hev2
    rw [hpol a, hpol c, hpol_eval a, hpol_eval c, ite_eq_left rfl, ite_eq_right hca, ite_eq_right hcb, mul_zero] at hpol_eq
    have hzero := (mul_eq_zero.mp hpol_eq).resolve_left (hs_all c)
    -- Convert `hzero` to `singletonBlock (fun q ↦ H (lagW3 q) (singV k) / H bot4V (singV k)) p a m = 0`!
    simp only [singletonBlock, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, zeroDiagMat, Matrix.zero_apply]
    rw [Fin.sum_univ_succAbove
      (fun x_1 ↦ (if a = x_1 then 0 else H (lagW3 (ell a x_1)) (singV k) / H bot4V (singV k)) *
        if x_1 = m then 0 else p (ell x_1 m)) a,
      ite_eq_left rfl, zero_mul, zero_add]
    have hsum_eq : (∑ q : Fin 4, (if a = a.succAbove q then 0 else H (lagW3 (ell a (a.succAbove q))) (singV k) / H bot4V (singV k)) *
          if a.succAbove q = m then 0 else p (ell (a.succAbove q) m)) =
        (∑ q : Fin 4, H (lagW3 q) (singV k) * (if a.succAbove q = m then 0 else p (ell (a.succAbove q) m))) /
          H bot4V (singV k) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hell : ∀ (a' : Fin 5) (q' : Fin 4), ell a' (a'.succAbove q') = q' := by decide
      rw [ite_eq_right (Fin.succAbove_ne a q).symm, hell a q]
      split_ifs <;> ring
    rw [hsum_eq]
    field_simp [hvk_ne]
    split_ifs at hzero ⊢ <;> linear_combination hzero
  -- Step 5: Contradict `S₁(0) = ∑_k H bot4V (singV k) = W₀(shift) / α_y ≠ 0`!
  have hS1 := sum_w1_pderiv_bot4V_oneStepProfY_eq_wronskian0 hMA x (-c₀) (hhc_all bot4V)
  have hsum0 : ∑ k : Fin 4, MvPolynomial.eval y (pderiv (singV k) (pderiv bot4V P)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [pderiv_comm_bt]; exact hH_bot_sing k
  rw [hsum0, mul_zero] at hS1
  exact hW0sh hS1.symm

end Rank1AllNonzero

/-! ## 3. Exclusion of Case (C2): Two Zero Rows `s = (0, 0, v, v, v)` -/

section Rank1ZeroTwo

variable {K : Type*} [Field K]

private theorem vertex4_weight2_cases (w : Vertex 4) (hw : weight w = 2) :
    w = pairV 0 1 ∨ w = pairV 0 2 ∨ w = pairV 0 3 ∨
    w = pairV 1 2 ∨ w = pairV 1 3 ∨ w = pairV 2 3 := by
  revert w hw; decide

/-- Helper for Case (C2) (Steps 0–2): proves `hker1_unique`, full singular point `y`, and `g(pairV) = 0`. -/
private theorem rank1_zero_two_setup [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0) (hA1 : clearedA1 P = 0) (hB1 : clearedB1 P = 0)
    {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hA : MvPolynomial.eval x (allDegA P) ≠ 0)
    (hα1 : MvPolynomial.eval (midTriple (shift4Val P x)) (allDegAlpha P) ≠ 0)
    {L₀ : MvPolynomial (Cube.InitialVertex 4) K} {s : Fin 5 → K}
    (hL0_ne : L₀ ≠ 0)
    (hL : ∀ i : Fin 5, LFormK
      (fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P))
      (fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))) i = C (s i) * L₀)
    (hs0 : s 0 = 0) (hs1 : s 1 = 0) (hs2 : s 2 ≠ 0) (hs3 : s 3 = s 2) (hs4 : s 4 = s 2)
    (hr2_ne : MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 2) (pderiv top4V P)) /
        MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)) ≠ 0)
    (hr3_ne : MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 3) (pderiv top4V P)) /
        MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)) ≠ 0)
    (hr0_eq : MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 0) (pderiv top4V P)) /
        MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)) =
        MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 3) (pderiv top4V P)) /
        MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)))
    (hr1_eq : MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 1) (pderiv top4V P)) /
        MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)) =
        -(MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 2) (pderiv top4V P)) /
          MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P))) -
        MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 3) (pderiv top4V P)) /
          MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)))
    (hp0_eq : MvPolynomial.eval (splitProfX P x) (pderiv (singV 0) P) / MvPolynomial.eval x (allDegA P) =
        (MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 3) (pderiv top4V P)) /
          MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)))⁻¹)
    (hp1_eq : MvPolynomial.eval (splitProfX P x) (pderiv (singV 1) P) / MvPolynomial.eval x (allDegA P) =
        -(MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 2) (pderiv top4V P)) /
            MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)) +
          MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 3) (pderiv top4V P)) /
            MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P))) /
        ((MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 2) (pderiv top4V P)) /
            MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P))) *
          (MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 3) (pderiv top4V P)) /
            MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)))))
    (hp2_eq : MvPolynomial.eval (splitProfX P x) (pderiv (singV 2) P) / MvPolynomial.eval x (allDegA P) =
        (MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 2) (pderiv top4V P)) /
          MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)))⁻¹)
    (hp3_eq : MvPolynomial.eval (splitProfX P x) (pderiv (singV 3) P) / MvPolynomial.eval x (allDegA P) =
        (MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 3) (pderiv top4V P)) /
          MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)))⁻¹) :
    let g : Vertex 4 → K := fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P)
    let h1 : Vertex 4 → K := fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))
    let c₀ : K := MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V P) / h1 bot4V
    let y : Vertex 4 → K := oneStepProfY P x (-c₀)
    (∀ f : Vertex 4 → K, f bot4V = 0 → LFormK g f 1 = 0 → ∀ v : Vertex 4, v ≠ top4V → f v = 0) ∧
    (∀ v : Vertex 4, MvPolynomial.eval y (pderiv v P) = 0) := by
  have _ := hr0_eq; have _ := hr1_eq
  intro g h1 c₀ y
  set r2 : K := h1 (lagW3 2) / h1 bot4V
  set r3 : K := h1 (lagW3 3) / h1 bot4V
  have hhb : h1 bot4V ≠ 0 := by
    dsimp only [h1]; rw [eval_pderiv_bot4V_pderiv_top4V_oneStepProfY hMA]; exact hα1
  have hL_0 : LFormK g h1 0 = 0 := by rw [hL 0, hs0, map_zero, zero_mul]
  have hL_1 : LFormK g h1 1 = 0 := by rw [hL 1, hs1, map_zero, zero_mul]
  have hL_2_ne : LFormK g h1 2 ≠ 0 := by
    rw [hL 2]; exact mul_ne_zero (fun h0 ↦ hs2 (MvPolynomial.C_eq_zero.mp h0)) hL0_ne
  have hL_32 : LFormK g h1 3 = LFormK g h1 2 := by rw [hL 3, hL 2, hs3]
  have hL_42 : LFormK g h1 4 = LFormK g h1 2 := by rw [hL 4, hL 2, hs4]
  -- Explicit 4-row invertibility of `U₁(lagW3 0..3)` on columns `singInitK {0, 1, 3, 4}`!
  -- Specifically, for ANY function `f : Vertex 4 → K` with `f bot4V = 0` and `LFormK g f 1 = 0`,
  -- we get `f v = 0` for ALL `v ≠ top4V`!
  have hker1_unique (f : Vertex 4 → K) (hfbot : f bot4V = 0) (hLf1 : LFormK g f 1 = 0) :
      ∀ v : Vertex 4, v ≠ top4V → f v = 0 := by
    have hcoeff_m (m : Fin 5) :
        ∑ q : Fin 4, f (lagW3 q) * (if (1 : Fin 5).succAbove q = m then 0 else g (singV (ell ((1 : Fin 5).succAbove q) m))) = 0 := by
      have h0 := congrArg (fun q : MvPolynomial (Cube.InitialVertex 4) K ↦ q.coeff (Finsupp.single (singInitK m) 1)) hLf1
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_LFormK_general] at h0
      have hbot0 : (if (singInitK m).val 1 = true then f (Fin.removeNth 1 (singInitK m).val) else 0) = 0 := by
        by_cases h1m : (singInitK m).val 1 = true
        · have hm1 : m = 1 := by
            have : ∀ m' : Fin 5, (singInitK m').val 1 = true → m' = 1 := by decide
            exact this m h1m
          subst hm1; rw [ite_eq_left h1m, show (Fin.removeNth 1 (singInitK 1).val : Vertex 4) = bot4V by decide, hfbot]
        · rw [ite_eq_right h1m]
      rw [hbot0, zero_sub, neg_eq_zero] at h0
      suffices heq : (∑ q : Fin 4, f (lagW3 q) * (if (1 : Fin 5).succAbove q = m then 0 else g (singV (ell ((1 : Fin 5).succAbove q) m)))) =
          ∑ j ∈ Finset.univ.erase 1,
            if (singInitK m).val j = false then f (lagW3 (ell 1 j)) * g (Fin.removeNth j (singInitK m).val) else 0 by
        rw [heq]; exact h0
      refine Finset.sum_bij (fun q _ ↦ (1 : Fin 5).succAbove q)
        (fun q _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne 1 q, Finset.mem_univ _⟩)
        (fun _ _ _ _ he ↦ Fin.succAbove_right_injective he)
        (fun j hj ↦ ⟨ell 1 j, Finset.mem_univ _, by
          have hji := Finset.ne_of_mem_erase hj
          have : ∀ j' : Fin 5, j' ≠ 1 → (1 : Fin 5).succAbove (ell 1 j') = j' := by decide
          exact this j hji⟩)
        (fun q _ ↦ ?_)
      have hell : ∀ q' : Fin 4, ell 1 ((1 : Fin 5).succAbove q') = q' := by decide
      have hsf : ∀ (j' m' : Fin 5), (singInitK m').val j' = false ↔ j' ≠ m' := by decide
      have hrem : ∀ (j' m' : Fin 5), j' ≠ m' → (Fin.removeNth j' (singInitK m').val : Vertex 4) = singV (ell j' m') := by decide
      rw [hell q]
      by_cases hqm : (1 : Fin 5).succAbove q = m
      · rw [ite_eq_left hqm, mul_zero, ite_eq_right (fun hf ↦ ((hsf _ m).mp hf) hqm)]
      · rw [ite_eq_right hqm, ite_eq_left ((hsf _ m).mpr hqm), hrem _ m hqm]
    have hm0 := hcoeff_m 0; have hm1 := hcoeff_m 1; have hm3 := hcoeff_m 3; have hm4 := hcoeff_m 4
    simp only [Fin.sum_univ_four,
      show (1 : Fin 5).succAbove 0 = 0 by decide, show (1 : Fin 5).succAbove 1 = 2 by decide,
      show (1 : Fin 5).succAbove 2 = 3 by decide, show (1 : Fin 5).succAbove 3 = 4 by decide,
      Fin.reduceEq, ite_true, ite_false, mul_zero, add_zero, zero_add,
      show ell 0 1 = 0 by decide, show ell 0 3 = 2 by decide, show ell 0 4 = 3 by decide,
      show ell 2 0 = 0 by decide, show ell 2 1 = 1 by decide, show ell 2 3 = 2 by decide, show ell 2 4 = 3 by decide,
      show ell 3 0 = 0 by decide, show ell 3 1 = 1 by decide, show ell 3 4 = 3 by decide,
      show ell 4 0 = 0 by decide, show ell 4 1 = 1 by decide, show ell 4 3 = 3 by decide]
      at hm0 hm1 hm3 hm4
    change f (lagW3 1) * g (singV 0) + f (lagW3 2) * g (singV 0) + f (lagW3 3) * g (singV 0) = 0 at hm0
    change f (lagW3 0) * g (singV 0) + f (lagW3 1) * g (singV 1) + f (lagW3 2) * g (singV 1) + f (lagW3 3) * g (singV 1) = 0 at hm1
    change f (lagW3 0) * g (singV 2) + f (lagW3 1) * g (singV 2) + f (lagW3 3) * g (singV 3) = 0 at hm3
    change f (lagW3 0) * g (singV 3) + f (lagW3 1) * g (singV 3) + f (lagW3 2) * g (singV 3) = 0 at hm4
    dsimp only [g] at hm0 hm1 hm3 hm4
    simp only [hp0_eq, hp1_eq, hp2_eq, hp3_eq] at hm0 hm1 hm3 hm4
    have hfl0 : f (lagW3 0) = 0 := by
      have h1' : f (lagW3 1) + f (lagW3 2) + f (lagW3 3) = 0 := by
        field_simp [hr3_ne] at hm0; linear_combination hm0
      field_simp [hr2_ne, hr3_ne] at hm1
      have h2' : f (lagW3 0) * r2 = (r2 + r3) * (f (lagW3 1) + f (lagW3 2) + f (lagW3 3)) := by
        linear_combination hm1
      rw [h1', mul_zero] at h2'
      exact (mul_eq_zero.mp h2').resolve_right hr2_ne
    have hfl3 : f (lagW3 3) = 0 := by
      rw [hfl0, zero_mul, zero_add] at hm4
      have h12 : f (lagW3 1) + f (lagW3 2) = 0 := by field_simp [hr3_ne] at hm4; linear_combination hm4
      have h123 : f (lagW3 1) + f (lagW3 2) + f (lagW3 3) = 0 := by
        field_simp [hr3_ne] at hm0; linear_combination hm0
      linear_combination h123 - h12
    have hfl1 : f (lagW3 1) = 0 := by
      simp only [hfl0, hfl3, zero_mul, zero_add, add_zero] at hm3
      field_simp [hr2_ne] at hm3; simpa using hm3
    have hfl2 : f (lagW3 2) = 0 := by
      simp only [hfl1, hfl3, zero_mul, zero_add, add_zero] at hm0
      field_simp [hr3_ne] at hm0; simpa using hm0
    have hfl (q : Fin 4) : f (lagW3 q) = 0 := by fin_cases q <;> assumption
    intro v hvt
    by_cases hvb : v = bot4V
    · subst hvb; exact hfbot
    · by_cases hw3 : weight v = 3
      · have hex : ∃ q : Fin 4, v = lagW3 q := by
          have : ∀ w : Vertex 4, weight w = 3 → ∃ q : Fin 4, w = lagW3 q := by decide
          exact this v hw3
        obtain ⟨q, rfl⟩ := hex; exact hfl q
      · have hwlt3 : weight v < 3 := by
          have hle4 := Cube.CountingCompletion.weight_le v
          have hne4 : weight v ≠ 4 := fun h4 ↦ hvt ((weightFin5_eq_four_iff v).mp (Fin.ext h4))
          omega
        have hwt_true : ∀ (v' : Vertex 4), weight (Fin.insertNth 1 true v' : Vertex 5) = weight v' + 1 := by decide
        have hlt4 : weight (Fin.insertNth 1 true v : Vertex 5) < 4 := by rw [hwt_true]; omega
        let M : Cube.InitialVertex 4 := ⟨Fin.insertNth 1 true v, hlt4⟩
        have h0 := congrArg (fun q : MvPolynomial (Cube.InitialVertex 4) K ↦ q.coeff (Finsupp.single M 1)) hLf1
        rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, coeff_LFormK_general] at h0
        have hsum0 : (∑ j ∈ Finset.univ.erase 1,
            if M.val j = false then f (lagW3 (ell 1 j)) * g (Fin.removeNth j M.val) else 0) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by rw [hfl, zero_mul, ite_self]
        have hM1 : M.val 1 = true := by simp [M]
        have hrem1 : (Fin.removeNth 1 M.val : Vertex 4) = v := by simp [M]
        rw [hsum0, sub_zero, hM1, ite_eq_left rfl, hrem1] at h0
        exact h0
  -- Step 1: Full singular point `y = oneStepProfY P x (-c₀)` via `LFormK g hc_fn 1 = 0`!
  let hc_fn : Vertex 4 → K := fun v ↦ MvPolynomial.eval y (pderiv v P)
  have hhc_bot : hc_fn bot4V = 0 := by
    dsimp only [hc_fn, y]
    have hlin := eval_update_of_degreeOf_le_one ((pderiv_degreeOf_le_bt bot4V top4V P).trans (hMA top4V))
      (oneStepProfY P x 0) (-c₀)
    have hup : update (oneStepProfY P x 0) top4V (-c₀) = y := oneStepProfY_update_top P x 0 (-c₀)
    have hup0 : update (oneStepProfY P x 0) top4V 0 = oneStepProfY P x 0 := oneStepProfY_update_top P x 0 0
    rw [hup, hup0, pderiv_comm_bt] at hlin
    rw [hlin]; dsimp only [c₀, h1] at hhb ⊢; field_simp [hhb]; ring
  have hLhc1 : LFormK g hc_fn 1 = 0 := by
    have h2 := allDeg_oneStep_order2_cross_eq hMA hc hΔ hA1 hB1 hα hA 1 2
    have hdecomp (k : Fin 5) : LFormK g hc_fn k =
        LFormK g (fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v P)) k + C (-c₀) * LFormK g h1 k := by
      have hpt (v : Vertex 4) : hc_fn v = MvPolynomial.eval (oneStepProfY P x 0) (pderiv v P) + (-c₀) * h1 v := by
        dsimp only [hc_fn, y, h1]
        have hlin := eval_update_of_degreeOf_le_one ((pderiv_degreeOf_le_bt v top4V P).trans (hMA top4V))
          (oneStepProfY P x 0) (-c₀)
        have hup : update (oneStepProfY P x 0) top4V (-c₀) = y := oneStepProfY_update_top P x 0 (-c₀)
        have hup0 : update (oneStepProfY P x 0) top4V 0 = oneStepProfY P x 0 := oneStepProfY_update_top P x 0 0
        rw [hup, hup0, pderiv_comm_bt] at hlin
        linear_combination hlin
      rw [LFormK_congr g hc_fn (fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v P) + (-c₀) * h1 v) k (fun v _ ↦ hpt v),
        LFormK_add, LFormK_smul]
    have hcross : LFormK g hc_fn 1 * LFormK g h1 2 = LFormK g hc_fn 2 * LFormK g h1 1 := by
      rw [hdecomp 1, hdecomp 2]; linear_combination h2
    rw [hL_1, mul_zero] at hcross
    exact (mul_eq_zero.mp hcross).resolve_right hL_2_ne
  have hhc_all (v : Vertex 4) : hc_fn v = 0 := by
    by_cases hvt : v = top4V
    · subst hvt; dsimp only [hc_fn, y]; rw [eval_pderiv_top4V_oneStepProfY hMA]
      have h0 := congrArg (MvPolynomial.eval x) hA1
      rw [eval_clearedA1 P x hα, map_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hα)
    · exact hker1_unique hc_fn hhc_bot hLhc1 v hvt
  -- Step 2: 6-line cascade proving `g v = 0` for ALL weight-2 vertices `v`!
  exact ⟨hker1_unique, hhc_all⟩

/-- Helper for Case (C2) (Step 2): 6-line cascade proving `g v = 0` for ALL weight-2 vertices `v`. -/
private theorem rank1_zero_two_g_pair {g h1 : Vertex 4 → K}
    {L₀ : MvPolynomial (Cube.InitialVertex 4) K} {s : Fin 5 → K}
    (hL : ∀ i : Fin 5, LFormK g h1 i = C (s i) * L₀)
    (hs0 : s 0 = 0) (hs1 : s 1 = 0) (hs3 : s 3 = s 2) (hs4 : s 4 = s 2)
    (hhb : h1 bot4V ≠ 0)
    (hr2_ne : h1 (lagW3 2) / h1 bot4V ≠ 0)
    (hr3_ne : h1 (lagW3 3) / h1 bot4V ≠ 0)
    (hr0_eq : h1 (lagW3 0) / h1 bot4V = h1 (lagW3 3) / h1 bot4V)
    (hr1_eq : h1 (lagW3 1) / h1 bot4V = -(h1 (lagW3 2) / h1 bot4V) - h1 (lagW3 3) / h1 bot4V) :
    ∀ v : Vertex 4, weight v = 2 → g v = 0 := by
  set r2 : K := h1 (lagW3 2) / h1 bot4V
  set r3 : K := h1 (lagW3 3) / h1 bot4V
  have hL_0 : LFormK g h1 0 = 0 := by rw [hL 0, hs0, map_zero, zero_mul]
  have hL_1 : LFormK g h1 1 = 0 := by rw [hL 1, hs1, map_zero, zero_mul]
  have hL_32 : LFormK g h1 3 = LFormK g h1 2 := by rw [hL 3, hL 2, hs3]
  have hL_42 : LFormK g h1 4 = LFormK g h1 2 := by rw [hL 4, hL 2, hs4]
  have hh1_lag (q : Fin 4) : h1 (lagW3 q) = h1 bot4V * (match q with | 0 => r3 | 1 => -r2 - r3 | 2 => r2 | 3 => r3) := by
    fin_cases q
    · change h1 (lagW3 0) = h1 bot4V * r3; rw [← hr0_eq]; field_simp [hhb]
    · change h1 (lagW3 1) = h1 bot4V * (-r2 - r3); rw [← hr1_eq]; field_simp [hhb]
    · change h1 (lagW3 2) = h1 bot4V * r2; dsimp only [r2]; field_simp [hhb]
    · change h1 (lagW3 3) = h1 bot4V * r3; dsimp only [r3]; field_simp [hhb]
  intro v hv2
  let p01 : Vertex 4 := pairV 0 1
  let p02 : Vertex 4 := pairV 0 2
  let p03 : Vertex 4 := pairV 0 3
  let p12 : Vertex 4 := pairV 1 2
  let p13 : Vertex 4 := pairV 1 3
  let p23 : Vertex 4 := pairV 2 3
  have extract_pair (i a b : Fin 5) (hab : a < b) :
      let M : Cube.InitialVertex 4 := ⟨fun k ↦ decide (k = a ∨ k = b), by revert a b hab; decide⟩
      (LFormK g h1 i).coeff (Finsupp.single M 1) =
        (if i = a ∨ i = b then h1 (Fin.removeNth i M.val) else 0) -
        ∑ j ∈ Finset.univ.erase i,
          if j ≠ a ∧ j ≠ b then h1 (lagW3 (ell i j)) * g (Fin.removeNth j M.val) else 0 := by
    intro M
    rw [coeff_LFormK_general]
    congr 1
    · simp [M]
    · refine Finset.sum_congr rfl fun j _ ↦ by simp [M]
  -- 1. `L_0[{3, 4}] = 0` gives `g p23 * (h1 bot4V * r2) = 0` ⇒ `g p23 = 0`!
  have hg23 : g p23 = 0 := by
    have h0 := extract_pair 0 3 4 (by decide)
    dsimp only at h0; rw [hL_0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq, or_self,
      ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and, ite_true,
      ite_false, zero_sub, add_zero, show ell 0 1 = 0 by decide, show ell 0 2 = 1 by decide,
      show (Fin.removeNth 1 (fun k : Fin 5 ↦ decide (k = 3 ∨ k = 4))) = p23 by decide,
      show (Fin.removeNth 2 (fun k : Fin 5 ↦ decide (k = 3 ∨ k = 4))) = p23 by decide,
      hh1_lag] at h0
    have h1' : h1 bot4V * r2 * g p23 = 0 := by linear_combination -h0
    exact (mul_eq_zero.mp h1').resolve_left (mul_ne_zero hhb hr2_ne)
  -- 2. `L_0[{2, 4}] = 0` gives `g p13 = 0`!
  have hg13 : g p13 = 0 := by
    have h0 := extract_pair 0 2 4 (by decide)
    dsimp only at h0; rw [hL_0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq, or_self,
      ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and, ite_true,
      ite_false, zero_sub, add_zero, show ell 0 1 = 0 by decide, show ell 0 3 = 2 by decide,
      show (Fin.removeNth 1 (fun k : Fin 5 ↦ decide (k = 2 ∨ k = 4))) = p13 by decide,
      show (Fin.removeNth 3 (fun k : Fin 5 ↦ decide (k = 2 ∨ k = 4))) = p23 by decide, hh1_lag, hg23,
      mul_zero] at h0
    have h1' : h1 bot4V * r3 * g p13 = 0 := by linear_combination h0
    exact (mul_eq_zero.mp h1').resolve_left (mul_ne_zero hhb hr3_ne)
  -- 3. `L_0[{2, 3}] = 0` gives `g p12 = 0`!
  have hg12 : g p12 = 0 := by
    have h0 := extract_pair 0 2 3 (by decide)
    dsimp only at h0; rw [hL_0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq, or_self,
      ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and, ite_true,
      ite_false, zero_sub, add_zero, show ell 0 1 = 0 by decide, show ell 0 4 = 3 by decide,
      show (Fin.removeNth 1 (fun k : Fin 5 ↦ decide (k = 2 ∨ k = 3))) = p12 by decide,
      show (Fin.removeNth 4 (fun k : Fin 5 ↦ decide (k = 2 ∨ k = 3))) = p23 by decide, hh1_lag, hg23,
      mul_zero] at h0
    have h1' : h1 bot4V * r3 * g p12 = 0 := by linear_combination h0
    exact (mul_eq_zero.mp h1').resolve_left (mul_ne_zero hhb hr3_ne)
  -- 4. `L_1[{0, 4}] = 0` gives `g p03 = 0`!
  have hg03 : g p03 = 0 := by
    have h0 := extract_pair 1 0 4 (by decide)
    dsimp only at h0; rw [hL_1, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq,
      or_self, ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
      ite_true, ite_false, zero_sub, add_zero, zero_add,
      show ell 1 2 = 1 by decide, show ell 1 3 = 2 by decide,
      show (Fin.removeNth 2 (fun k : Fin 5 ↦ decide (k = 0 ∨ k = 4))) = p03 by decide,
      show (Fin.removeNth 3 (fun k : Fin 5 ↦ decide (k = 0 ∨ k = 4))) = p03 by decide,
      hh1_lag] at h0
    have h1' : h1 bot4V * r3 * g p03 = 0 := by linear_combination -h0
    exact (mul_eq_zero.mp h1').resolve_left (mul_ne_zero hhb hr3_ne)
  -- 5. `L_2[{0, 3}] = L_4[{0, 3}]` gives `g p02 = 0`!
  have hg02 : g p02 = 0 := by
    have h2 := extract_pair 2 0 3 (by decide)
    have h4 := extract_pair 4 0 3 (by decide)
    dsimp only at h2 h4
    rw [hL_42] at h4
    have h0 := h2.symm.trans h4
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq,
      or_self, ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
      ite_true, ite_false, zero_sub, sub_zero, add_zero, zero_add,
      show ell 2 1 = 1 by decide, show ell 2 4 = 3 by decide,
      show ell 4 1 = 1 by decide, show ell 4 2 = 2 by decide,
      show (Fin.removeNth 1 (fun k : Fin 5 ↦ decide (k = 0 ∨ k = 3))) = p02 by decide,
      show (Fin.removeNth 4 (fun k : Fin 5 ↦ decide (k = 0 ∨ k = 3))) = p03 by decide,
      show (Fin.removeNth 2 (fun k : Fin 5 ↦ decide (k = 0 ∨ k = 3))) = p02 by decide,
      hh1_lag, hg03, mul_zero] at h0
    have h1' : h1 bot4V * r2 * g p02 = 0 := by linear_combination h0
    exact (mul_eq_zero.mp h1').resolve_left (mul_ne_zero hhb hr2_ne)
  -- 6. `L_2[{1, 2}] = L_3[{1, 2}]` gives `h1 (singV 1) = 0`, then `L_1[{1, 2}] = 0` gives `g p01 = 0`!
  have hh1_1 : h1 (singV 1) = 0 := by
    have h2 := extract_pair 2 1 2 (by decide)
    have h3 := extract_pair 3 1 2 (by decide)
    dsimp only at h2 h3
    rw [hL_32] at h3
    have h0 := h2.symm.trans h3
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq,
      or_self, or_true, ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
      ite_true, ite_false, zero_sub, sub_zero, add_zero,
      show ell 2 0 = 0 by decide, show ell 2 3 = 2 by decide, show ell 2 4 = 3 by decide,
      show ell 3 0 = 0 by decide, show ell 3 4 = 3 by decide,
      show (Fin.removeNth 2 (fun k : Fin 5 ↦ decide (k = 1 ∨ k = 2))) = singV 1 by decide,
      show (Fin.removeNth 0 (fun k : Fin 5 ↦ decide (k = 1 ∨ k = 2))) = p01 by decide,
      show (Fin.removeNth 3 (fun k : Fin 5 ↦ decide (k = 1 ∨ k = 2))) = p12 by decide,
      show (Fin.removeNth 4 (fun k : Fin 5 ↦ decide (k = 1 ∨ k = 2))) = p12 by decide,
      hh1_lag, hg12, mul_zero] at h0
    linear_combination h0
  have hg01 : g p01 = 0 := by
    have h0 := extract_pair 1 1 2 (by decide)
    dsimp only at h0; rw [hL_1, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.sum_univ_five, Fin.reduceEq,
      true_or, ne_eq, not_false_eq_true, not_true_eq_false, and_self, and_false, false_and,
      ite_true, ite_false, zero_sub, sub_zero, add_zero,
      show ell 1 0 = 0 by decide, show ell 1 3 = 2 by decide, show ell 1 4 = 3 by decide,
      show (Fin.removeNth 1 (fun k : Fin 5 ↦ decide (k = 1 ∨ k = 2))) = singV 1 by decide,
      show (Fin.removeNth 0 (fun k : Fin 5 ↦ decide (k = 1 ∨ k = 2))) = p01 by decide,
      show (Fin.removeNth 3 (fun k : Fin 5 ↦ decide (k = 1 ∨ k = 2))) = p12 by decide,
      show (Fin.removeNth 4 (fun k : Fin 5 ↦ decide (k = 1 ∨ k = 2))) = p12 by decide,
      hh1_lag, hh1_1, hg12, mul_zero] at h0
    have h1' : h1 bot4V * r3 * g p01 = 0 := by linear_combination h0
    exact (mul_eq_zero.mp h1').resolve_left (mul_ne_zero hhb hr3_ne)
  -- Every weight-2 vertex is one of `{p01, p02, p03, p12, p13, p23}`!
  have hmem : v = p01 ∨ v = p02 ∨ v = p03 ∨ v = p12 ∨ v = p13 ∨ v = p23 :=
    vertex4_weight2_cases v hv2
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- **Exclusion of Case (C2) (`s = (0, 0, v, v, v)`):**
uses the invertible `4 × 4` minor of `U₁(lagW3)` (on columns `{0, 1, 3, 4}`, det `-1 / (r₂ r₃³)`),
6-line cascade `g(pairV) = 0`, `hessFormK 1 = 0` factorization `hessFormK i = h1(bot4V)⁻¹ * L_i * L_{m, i}`,
and `L_{m, 2} = L_{m, 3} = L_{m, 4}` forcing `m(singV k) = H[bot4V, singV k] = 0` for all `k`! -/
theorem not_worldI_rank1_zero_two [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0) (hA1 : clearedA1 P = 0) (hB1 : clearedB1 P = 0)
    {x : Fin 4 → K}
    (hα : MvPolynomial.eval (midTriple x) (allDegAlpha P) ≠ 0)
    (hA : MvPolynomial.eval x (allDegA P) ≠ 0)
    (hα1 : MvPolynomial.eval (midTriple (shift4Val P x)) (allDegAlpha P) ≠ 0)
    (hW0sh : MvPolynomial.eval (midTriple (shift4Val P x)) (wronskian0 P) ≠ 0)
    {L₀ : MvPolynomial (Cube.InitialVertex 4) K} {s : Fin 5 → K}
    (hL0_ne : L₀ ≠ 0)
    (hL : ∀ i : Fin 5, LFormK
      (fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P))
      (fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))) i = C (s i) * L₀)
    (hs0 : s 0 = 0) (hs1 : s 1 = 0) (hs2 : s 2 ≠ 0) (hs3 : s 3 = s 2) (hs4 : s 4 = s 2)
    (hr2_ne : MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 2) (pderiv top4V P)) /
        MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)) ≠ 0)
    (hr3_ne : MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 3) (pderiv top4V P)) /
        MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)) ≠ 0)
    (hr0_eq : MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 0) (pderiv top4V P)) /
        MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)) =
        MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 3) (pderiv top4V P)) /
        MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)))
    (hr1_eq : MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 1) (pderiv top4V P)) /
        MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)) =
        -(MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 2) (pderiv top4V P)) /
          MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P))) -
        MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 3) (pderiv top4V P)) /
          MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)))
    (hp0_eq : MvPolynomial.eval (splitProfX P x) (pderiv (singV 0) P) / MvPolynomial.eval x (allDegA P) =
        (MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 3) (pderiv top4V P)) /
          MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)))⁻¹)
    (hp1_eq : MvPolynomial.eval (splitProfX P x) (pderiv (singV 1) P) / MvPolynomial.eval x (allDegA P) =
        -(MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 2) (pderiv top4V P)) /
            MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)) +
          MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 3) (pderiv top4V P)) /
            MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P))) /
        ((MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 2) (pderiv top4V P)) /
            MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P))) *
          (MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 3) (pderiv top4V P)) /
            MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)))))
    (hp2_eq : MvPolynomial.eval (splitProfX P x) (pderiv (singV 2) P) / MvPolynomial.eval x (allDegA P) =
        (MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 2) (pderiv top4V P)) /
          MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)))⁻¹)
    (hp3_eq : MvPolynomial.eval (splitProfX P x) (pderiv (singV 3) P) / MvPolynomial.eval x (allDegA P) =
        (MvPolynomial.eval (oneStepProfY P x 0) (pderiv (lagW3 3) (pderiv top4V P)) /
          MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V (pderiv top4V P)))⁻¹) :
    False := by
  let g : Vertex 4 → K := fun v ↦ MvPolynomial.eval (splitProfX P x) (pderiv v P) / MvPolynomial.eval x (allDegA P)
  let h1 : Vertex 4 → K := fun v ↦ MvPolynomial.eval (oneStepProfY P x 0) (pderiv v (pderiv top4V P))
  let c₀ : K := MvPolynomial.eval (oneStepProfY P x 0) (pderiv bot4V P) / h1 bot4V
  let y : Vertex 4 → K := oneStepProfY P x (-c₀)
  have hhb : h1 bot4V ≠ 0 := by
    dsimp only [h1]; rw [eval_pderiv_bot4V_pderiv_top4V_oneStepProfY hMA]; exact hα1
  have hL_1 : LFormK g h1 1 = 0 := by rw [hL 1, hs1, map_zero, zero_mul]
  have hL_2_ne : LFormK g h1 2 ≠ 0 := by
    rw [hL 2]; exact mul_ne_zero (fun h0 ↦ hs2 (MvPolynomial.C_eq_zero.mp h0)) hL0_ne
  have hL_32 : LFormK g h1 3 = LFormK g h1 2 := by rw [hL 3, hL 2, hs3]
  have hL_42 : LFormK g h1 4 = LFormK g h1 2 := by rw [hL 4, hL 2, hs4]
  obtain ⟨hker1_unique, hhc_all⟩ :=
    rank1_zero_two_setup hMA hc hΔ hA1 hB1 hα hA hα1 hL0_ne hL hs0 hs1 hs2 hs3 hs4
      hr2_ne hr3_ne hr0_eq hr1_eq hp0_eq hp1_eq hp2_eq hp3_eq
  have hg_pair := rank1_zero_two_g_pair hL hs0 hs1 hs3 hs4 hhb hr2_ne hr3_ne hr0_eq hr1_eq
  -- Step 3: Order-3 cross identity at `y` gives `hessFormK 1 = 0` and `hessFormK 2 = hessFormK 3 = hessFormK 4`!
  have hhess_cross (i j : Fin 5) : LFormK g h1 i * hessFormK P y g j = LFormK g h1 j * hessFormK P y g i :=
    order3_hess_cross_eq hMA hc hΔ hA1 hB1 hα hA (-c₀) hhc_all i j
  have hhess1 : hessFormK P y g 1 = 0 := by
    have h := hhess_cross 2 1
    rw [hL_1, zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hL_2_ne
  have hhess32 : hessFormK P y g 3 = hessFormK P y g 2 := by
    have h := hhess_cross 2 3
    rw [hL_32] at h
    exact mul_left_cancel₀ hL_2_ne h
  have hhess42 : hessFormK P y g 4 = hessFormK P y g 2 := by
    have h := hhess_cross 2 4
    rw [hL_42] at h
    exact mul_left_cancel₀ hL_2_ne h
  -- Step 4: Since the 14 linear forms `{U₁(v) : v ∈ mid4}` are linearly independent (by `hker1_unique`!),
  -- `hessFormK P y g 1 = 0` forces `H[v, w] = -(h1 bot4V)⁻¹ * (h1 v * H[bot4V, w] + h1 w * H[bot4V, v])`
  -- Wait: check sign! Eliminating `U₁(bot4V) = -(h1 bot4V)⁻¹ * ∑_{u ∈ mid4} h1 u * U₁(u)` in `hessFormK 1 = 0`:
  --   `∑_{v < w ∈ mid4} (H[v, w] - (h1 bot4V)⁻¹ * (h1 v * m w + h1 w * m v)) U₁(v) U₁(w)
  --    - ∑_{v ∈ mid4} (h1 bot4V)⁻¹ * h1 v * m v * U₁(v)² = 0`!
  -- Hence `h1 v * m v = 0` and `H[v, w] = +(h1 bot4V)⁻¹ * (h1 v * m w + h1 w * m v)`,
  -- which yields `hessFormK P y g i = C (h1 bot4V)⁻¹ * LFormK g h1 i * LFormK g m i` for ALL `i : Fin 5`!
  let H (v w : Vertex 4) : K := MvPolynomial.eval y (pderiv v (pderiv w P))
  let m : Vertex 4 → K := fun v ↦ if v = bot4V ∨ v = top4V then 0 else H bot4V v
  have hH_sym (v w : Vertex 4) : H v w = H w v := by dsimp only [H]; rw [pderiv_comm_bt]
  -- Prove the 14 linear forms `{U₁(v) : v ∈ mid4}` have a right inverse `u_basis : mid4 → InitialData 4 K`:
  -- Given `w : Vertex 4` (`w ≠ bot4V, w ≠ top4V`), construct `u_w : InitialData 4 K` with `U₁(v)(u_w) = δ_{v, w}` for all `v ∈ mid4`!
  have hex_dual (w₀ : Vertex 4) (hw₀b : w₀ ≠ bot4V) (hw₀t : w₀ ≠ top4V) :
      ∃ u : Cube.InitialData 4 K, ∀ v : Vertex 4, v ≠ bot4V → v ≠ top4V →
        MvPolynomial.eval u (UFormK g 1 v) = if v = w₀ then 1 else 0 := by
    -- By `hker1_unique`, the linear map `(f : mid4 → K) ↦ LFormK g (ext0 f) 1` is INJECTIVE,
    -- i.e. the 14 linear forms `v ↦ (M ↦ coeff_M (UFormK g 1 v))` are linearly independent in `InitialVertex 4 → K`!
    -- Therefore, the transpose linear map `(u : InitialData 4 K) ↦ (v ↦ eval u (UFormK g 1 v))` is SURJECTIVE!
    let Mid := {v : Vertex 4 // v ≠ bot4V ∧ v ≠ top4V}
    let Φ : (Cube.InitialVertex 4 → K) →ₗ[K] (Mid → K) :=
      { toFun := fun u v ↦ MvPolynomial.eval u (UFormK g 1 v.val)
        map_add' := fun u₁ u₂ ↦ by
          funext v; dsimp only [Pi.add_apply]; obtain ⟨cU, hcU⟩ := UFormK_isLinear g 1 v.val
          rw [hcU, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun M _ ↦ by simp only [map_mul, eval_C, eval_X, Pi.add_apply]; ring
        map_smul' := fun c u ↦ by
          funext v; dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul]; obtain ⟨cU, hcU⟩ := UFormK_isLinear g 1 v.val
          rw [hcU, map_sum, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun M _ ↦ by simp only [map_mul, eval_C, eval_X, Pi.smul_apply, smul_eq_mul]; ring }
    -- Show `LinearMap.range Φ = ⊤` by showing no nonzero dual functional `f : Mid → K` kills `range Φ`!
    have hsurj : Function.Surjective Φ := by
      rw [← LinearMap.range_eq_top]
      by_contra hne
      obtain ⟨ψ, hψ_ne, hψ_ker⟩ := Submodule.exists_le_ker_of_lt_top Φ.range (lt_top_iff_ne_top.mpr hne)
      let f : Vertex 4 → K := fun v ↦ if hv : v ≠ bot4V ∧ v ≠ top4V then ψ (Pi.single ⟨v, hv⟩ 1) else 0
      have hfbot : f bot4V = 0 := by simp [f]
      have hLf1 : LFormK g f 1 = 0 := by
        refine MvPolynomial.funext fun u ↦ ?_
        rw [map_zero, LFormK_eq_sum_UFormK, map_sum]
        have hsum_eq : (∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
              MvPolynomial.eval u (C (f v) * UFormK g 1 v)) = ψ (Φ u) := by
          have hΦ_eq : Φ u = ∑ v : Mid, (Φ u v) • Pi.single v (1 : K) := by
            funext w; simp [Finset.sum_apply, Pi.single_apply]
          conv_rhs => rw [hΦ_eq, map_sum]
          simp_rw [map_smul, smul_eq_mul]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ bot4V⟩),
            map_mul, eval_C, hfbot, zero_mul, zero_add]
          refine Finset.sum_bij (fun v hv ↦ ⟨v, Finset.ne_of_mem_erase hv, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv)⟩)
            (fun _ _ ↦ Finset.mem_univ _)
            (fun _ _ _ _ he ↦ congrArg Subtype.val he)
            (fun m _ ↦ ⟨m.val, Finset.mem_erase.mpr ⟨m.property.1, Finset.mem_erase.mpr ⟨m.property.2, Finset.mem_univ _⟩⟩, rfl⟩)
            (fun v hv ↦ ?_)
          have hv1 : v ≠ bot4V := Finset.ne_of_mem_erase hv
          have hv2 : v ≠ top4V := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv)
          rw [map_mul, eval_C]; dsimp only [f, Φ, LinearMap.coe_mk, AddHom.coe_mk]; rw [dite_eq_left ⟨hv1, hv2⟩]; ring
        rw [hsum_eq]; exact hψ_ker (LinearMap.mem_range_self Φ u)
      apply hψ_ne
      refine LinearMap.ext fun x_v ↦ ?_
      have hxv : x_v = ∑ v : Mid, (x_v v) • Pi.single v (1 : K) := by
        funext w; simp [Finset.sum_apply, Pi.single_apply]
      rw [hxv, map_sum, LinearMap.zero_apply]
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      rw [map_smul, smul_eq_mul]
      have hf0 := hker1_unique f hfbot hLf1 v.val v.property.2
      dsimp only [f] at hf0; rw [dite_eq_left v.property] at hf0
      rw [hf0, mul_zero]
    obtain ⟨u, hu⟩ := hsurj (Pi.single ⟨w₀, hw₀b, hw₀t⟩ 1)
    refine ⟨u, fun v hvb hvt ↦ ?_⟩
    have hv := congrFun hu ⟨v, hvb, hvt⟩
    by_cases hvw : v = w₀
    · subst hvw; simpa [Φ, Pi.single_apply] using hv
    · have hne' : (⟨v, hvb, hvt⟩ : Mid) ≠ ⟨w₀, hw₀b, hw₀t⟩ := fun h ↦ hvw (congrArg Subtype.val h)
      simpa [Φ, Pi.single_apply, hvw, hne'] using hv
  -- Extract `h1 v * m v = 0` and `H v w = (h1 bot4V)⁻¹ * (h1 v * m w + h1 w * m v)` for all `v, w ∈ mid4`!
  have hU1_bot (u : Cube.InitialData 4 K) :
      MvPolynomial.eval u (UFormK g 1 bot4V) =
        -(h1 bot4V)⁻¹ * ∑ v ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).erase bot4V,
          h1 v * MvPolynomial.eval u (UFormK g 1 v) := by
    have h0 := congrArg (MvPolynomial.eval u) hL_1
    rw [map_zero, LFormK_eq_sum_UFormK, map_sum,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ bot4V⟩)] at h0
    simp only [map_mul, eval_C] at h0
    field_simp [hhb]; linear_combination h0
  have hdiag_hm (w₀ : Vertex 4) (hw₀b : w₀ ≠ bot4V) (hw₀t : w₀ ≠ top4V) :
      h1 w₀ * m w₀ = 0 := by
    obtain ⟨u, hu⟩ := hex_dual w₀ hw₀b hw₀t
    have hUb : MvPolynomial.eval u (UFormK g 1 bot4V) = -(h1 bot4V)⁻¹ * h1 w₀ := by
      rw [hU1_bot u, Finset.sum_eq_single w₀]
      · rw [hu w₀ hw₀b hw₀t, ite_eq_left rfl, mul_one]
      · intro v hv hvw
        rw [hu v (Finset.ne_of_mem_erase hv) (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv)),
          ite_eq_right hvw, mul_zero]
      · intro hm; exact absurd (Finset.mem_erase.mpr ⟨hw₀b, Finset.mem_erase.mpr ⟨hw₀t, Finset.mem_univ _⟩⟩) hm
    have h0 := congrArg (MvPolynomial.eval u) hhess1
    rw [map_zero, eval_hessFormK_eq] at h0
    -- Only the unordered pair `{bot4V, w₀}` survives in `h0`, giving `H bot4V w₀ * (-(h1 bot4V)⁻¹ * h1 w₀) * 1 = 0`!
    have hval : (∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
        ∑ w ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun w ↦ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) w),
          H v w * MvPolynomial.eval u (UFormK g 1 v) * MvPolynomial.eval u (UFormK g 1 w)) =
        -(h1 bot4V)⁻¹ * (h1 w₀ * m w₀) := by
      have hmw : m w₀ = H bot4V w₀ := by simp [m, hw₀b, hw₀t]
      rw [hmw]
      rcases lt_or_gt_of_ne (fun h ↦ hw₀b ((Fintype.equivFin (Vertex 4)).injective h).symm) with hlt | hgt
      · rw [Finset.sum_eq_single bot4V]
        · rw [Finset.sum_eq_single w₀]
          · rw [hUb, hu w₀ hw₀b hw₀t, ite_eq_left rfl]; ring
          · intro w hw hww0
            have hwb : w ≠ bot4V := fun h ↦ lt_irrefl _ (h ▸ (Finset.mem_filter.mp hw).2)
            rw [hu w hwb (Finset.ne_of_mem_erase (Finset.mem_filter.mp hw).1), ite_eq_right hww0, mul_zero]
          · intro hm; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hw₀t, Finset.mem_univ _⟩, hlt⟩) hm
        · intro v hv hvb
          refine Finset.sum_eq_zero fun w hw ↦ ?_
          by_cases hvw0 : v = w₀
          · have hwb : w ≠ bot4V := fun h ↦ lt_asymm hlt (h ▸ hvw0 ▸ (Finset.mem_filter.mp hw).2)
            have hww0 : w ≠ w₀ := fun h ↦ lt_irrefl _ (h ▸ hvw0 ▸ (Finset.mem_filter.mp hw).2)
            rw [hu w hwb (Finset.ne_of_mem_erase (Finset.mem_filter.mp hw).1), ite_eq_right hww0, mul_zero]
          · rw [hu v hvb (Finset.ne_of_mem_erase hv), ite_eq_right hvw0, mul_zero, zero_mul]
        · intro hm; exact absurd (Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩) hm
      · rw [Finset.sum_eq_single w₀]
        · rw [Finset.sum_eq_single bot4V]
          · rw [hUb, hu w₀ hw₀b hw₀t, ite_eq_left rfl, hH_sym w₀ bot4V]; ring
          · intro w hw hwb
            have hww0 : w ≠ w₀ := fun h ↦ lt_irrefl _ (h ▸ (Finset.mem_filter.mp hw).2)
            rw [hu w hwb (Finset.ne_of_mem_erase (Finset.mem_filter.mp hw).1), ite_eq_right hww0, mul_zero]
          · intro hm
            have hbt : bot4V ≠ top4V := by decide
            exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hbt, Finset.mem_univ _⟩, hgt⟩) hm
        · intro v hv hvw0
          refine Finset.sum_eq_zero fun w hw ↦ ?_
          by_cases hvb : v = bot4V
          · have hwb : w ≠ bot4V := fun h ↦ lt_irrefl _ (h ▸ hvb ▸ (Finset.mem_filter.mp hw).2)
            have hww0 : w ≠ w₀ := fun h ↦ lt_asymm hgt (h ▸ hvb ▸ (Finset.mem_filter.mp hw).2)
            rw [hu w hwb (Finset.ne_of_mem_erase (Finset.mem_filter.mp hw).1), ite_eq_right hww0, mul_zero]
          · rw [hu v hvb (Finset.ne_of_mem_erase hv), ite_eq_right hvw0, mul_zero, zero_mul]
        · intro hm; exact absurd (Finset.mem_erase.mpr ⟨hw₀t, Finset.mem_univ _⟩) hm
    change (∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
        ∑ w ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun w ↦ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) w),
          H v w * MvPolynomial.eval u (UFormK g 1 v) * MvPolynomial.eval u (UFormK g 1 w)) = 0 at h0
    rw [hval] at h0
    exact (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr (inv_ne_zero hhb))
  have hoff_hm (v₀ w₀ : Vertex 4) (hv₀b : v₀ ≠ bot4V) (hv₀t : v₀ ≠ top4V)
      (hw₀b : w₀ ≠ bot4V) (hw₀t : w₀ ≠ top4V) (hne : v₀ ≠ w₀) :
      H v₀ w₀ = (h1 bot4V)⁻¹ * (h1 v₀ * m w₀ + h1 w₀ * m v₀) := by
    obtain ⟨u₁, hu₁⟩ := hex_dual v₀ hv₀b hv₀t
    obtain ⟨u₂, hu₂⟩ := hex_dual w₀ hw₀b hw₀t
    let u : Cube.InitialData 4 K := fun M ↦ u₁ M + u₂ M
    have hU_u (v : Vertex 4) : MvPolynomial.eval u (UFormK g 1 v) =
        MvPolynomial.eval u₁ (UFormK g 1 v) + MvPolynomial.eval u₂ (UFormK g 1 v) := by
      obtain ⟨cU, hcU⟩ := UFormK_isLinear g 1 v
      rw [hcU, map_sum, map_sum, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun M _ ↦ by simp only [map_mul, eval_C, eval_X, u]; ring
    have hU_mid (v : Vertex 4) (hvb : v ≠ bot4V) (hvt : v ≠ top4V) :
        MvPolynomial.eval u (UFormK g 1 v) = (if v = v₀ then 1 else 0) + (if v = w₀ then 1 else 0) := by
      rw [hU_u v, hu₁ v hvb hvt, hu₂ v hvb hvt]
    have hUb : MvPolynomial.eval u (UFormK g 1 bot4V) = -(h1 bot4V)⁻¹ * (h1 v₀ + h1 w₀) := by
      rw [hU1_bot u]
      have hsum : ∑ v ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).erase bot4V,
          h1 v * MvPolynomial.eval u (UFormK g 1 v) = h1 v₀ + h1 w₀ := by
        have hm1 : v₀ ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).erase bot4V :=
          Finset.mem_erase.mpr ⟨hv₀b, Finset.mem_erase.mpr ⟨hv₀t, Finset.mem_univ _⟩⟩
        have hm2 : w₀ ∈ (((Finset.univ : Finset (Vertex 4)).erase top4V).erase bot4V).erase v₀ :=
          Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_erase.mpr ⟨hw₀b, Finset.mem_erase.mpr ⟨hw₀t, Finset.mem_univ _⟩⟩⟩
        rw [← Finset.add_sum_erase _ _ hm1, ← Finset.add_sum_erase _ _ hm2]
        rw [hU_mid v₀ hv₀b hv₀t, ite_eq_left rfl, ite_eq_right hne, add_zero, mul_one,
          hU_mid w₀ hw₀b hw₀t, ite_eq_right hne.symm, ite_eq_left rfl, zero_add, mul_one]
        have hrest : ∑ v ∈ ((((Finset.univ : Finset (Vertex 4)).erase top4V).erase bot4V).erase v₀).erase w₀,
            h1 v * MvPolynomial.eval u (UFormK g 1 v) = 0 := by
          refine Finset.sum_eq_zero fun v hv ↦ ?_
          have hvw : v ≠ w₀ := Finset.ne_of_mem_erase hv
          have hv1 := Finset.mem_of_mem_erase hv
          have hvv : v ≠ v₀ := Finset.ne_of_mem_erase hv1
          have hv2 := Finset.mem_of_mem_erase hv1
          rw [hU_mid v (Finset.ne_of_mem_erase hv2) (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv2)),
            ite_eq_right hvv, ite_eq_right hvw, add_zero, mul_zero]
        rw [hrest, add_zero]
      rw [hsum]
    have h0 := congrArg (MvPolynomial.eval u) hhess1
    rw [map_zero, eval_hessFormK_eq] at h0
    -- Only the 3 pairs `{bot4V, v₀}, {bot4V, w₀}, {v₀, w₀}` survive!
    -- Use `2 * LHS = ∑_{v ≠ top} ∑_{w ≠ top, w ≠ v} H v w * U v * U w` (by `double_upper_tri_sum`? Or direct 3-term sum!)
    have h2eq : (2 : K) * (∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
        ∑ w ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun w ↦ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) w),
          H v w * MvPolynomial.eval u (UFormK g 1 v) * MvPolynomial.eval u (UFormK g 1 w)) =
        (2 : K) * (H v₀ w₀ - (h1 bot4V)⁻¹ * (h1 v₀ * m w₀ + h1 w₀ * m v₀)) := by
      have hterm_sym (a b : Vertex 4) :
          H a b * MvPolynomial.eval u (UFormK g 1 a) * MvPolynomial.eval u (UFormK g 1 b) =
          H b a * MvPolynomial.eval u (UFormK g 1 b) * MvPolynomial.eval u (UFormK g 1 a) := by
        rw [hH_sym]; ring
      -- Double sum equals `∑_v ∑_{w ≠ v}`:
      let S := (Finset.univ : Finset (Vertex 4)).erase top4V
      have hdbl : (2 : K) * (∑ v ∈ S, ∑ w ∈ S.filter (fun w ↦ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) w),
            H v w * MvPolynomial.eval u (UFormK g 1 v) * MvPolynomial.eval u (UFormK g 1 w)) =
          ∑ v ∈ S, ∑ w ∈ S.erase v, H v w * MvPolynomial.eval u (UFormK g 1 v) * MvPolynomial.eval u (UFormK g 1 w) := by
        have hsp (v : Vertex 4) :
            ∑ w ∈ S.erase v, H v w * MvPolynomial.eval u (UFormK g 1 v) * MvPolynomial.eval u (UFormK g 1 w) =
            (∑ w ∈ S.filter (fun w ↦ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) w),
              H v w * MvPolynomial.eval u (UFormK g 1 v) * MvPolynomial.eval u (UFormK g 1 w)) +
            (∑ w ∈ S.filter (fun w ↦ Fintype.equivFin (Vertex 4) w < Fintype.equivFin (Vertex 4) v),
              H v w * MvPolynomial.eval u (UFormK g 1 v) * MvPolynomial.eval u (UFormK g 1 w)) := by
          rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun w _ h1 h2 ↦ lt_asymm h1 h2)]
          refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext w; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro ⟨hwv, hwS⟩
            rcases lt_trichotomy (Fintype.equivFin (Vertex 4) v) (Fintype.equivFin (Vertex 4) w) with h | h | h
            · exact Or.inl ⟨hwS, h⟩
            · exact absurd ((Fintype.equivFin (Vertex 4)).injective h).symm hwv
            · exact Or.inr ⟨hwS, h⟩
          · rintro (⟨hwS, h⟩ | ⟨hwS, h⟩)
            · exact ⟨fun he ↦ lt_irrefl _ (he ▸ h), hwS⟩
            · exact ⟨fun he ↦ lt_irrefl _ (he ▸ h), hwS⟩
        rw [Finset.sum_congr rfl fun v _ ↦ hsp v, Finset.sum_add_distrib]
        have hsw : (∑ v ∈ S, ∑ w ∈ S.filter (fun w ↦ Fintype.equivFin (Vertex 4) w < Fintype.equivFin (Vertex 4) v),
              H v w * MvPolynomial.eval u (UFormK g 1 v) * MvPolynomial.eval u (UFormK g 1 w)) =
            ∑ v ∈ S, ∑ w ∈ S.filter (fun w ↦ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) w),
              H v w * MvPolynomial.eval u (UFormK g 1 v) * MvPolynomial.eval u (UFormK g 1 w) := by
          have h1' : ∀ v ∈ S, ∑ w ∈ S.filter (fun w ↦ Fintype.equivFin (Vertex 4) w < Fintype.equivFin (Vertex 4) v),
              H v w * MvPolynomial.eval u (UFormK g 1 v) * MvPolynomial.eval u (UFormK g 1 w) =
              ∑ w ∈ S, if Fintype.equivFin (Vertex 4) w < Fintype.equivFin (Vertex 4) v then
                H v w * MvPolynomial.eval u (UFormK g 1 v) * MvPolynomial.eval u (UFormK g 1 w) else 0 := fun v _ ↦ Finset.sum_filter _ _
          have h2' : ∀ v ∈ S, ∑ w ∈ S.filter (fun w ↦ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) w),
              H v w * MvPolynomial.eval u (UFormK g 1 v) * MvPolynomial.eval u (UFormK g 1 w) =
              ∑ w ∈ S, if Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) w then
                H v w * MvPolynomial.eval u (UFormK g 1 v) * MvPolynomial.eval u (UFormK g 1 w) else 0 := fun v _ ↦ Finset.sum_filter _ _
          rw [Finset.sum_congr rfl h1', Finset.sum_congr rfl h2', Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
          by_cases hlt : Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) w
          · simp only [hlt, ite_true, hterm_sym w v]
          · simp only [hlt, ite_false]
        rw [hsw]; ring
      rw [hdbl]
      -- Evaluate `∑ v ∈ S, ∑ w ∈ S.erase v` on `{bot4V, v₀, w₀}`:
      have hm_b : bot4V ∈ S := Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩
      have hm_v : v₀ ∈ S.erase bot4V := Finset.mem_erase.mpr ⟨hv₀b, Finset.mem_erase.mpr ⟨hv₀t, Finset.mem_univ _⟩⟩
      have hm_w : w₀ ∈ (S.erase bot4V).erase v₀ :=
        Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_erase.mpr ⟨hw₀b, Finset.mem_erase.mpr ⟨hw₀t, Finset.mem_univ _⟩⟩⟩
      have hU_v0 : MvPolynomial.eval u (UFormK g 1 v₀) = 1 := by
        rw [hU_mid v₀ hv₀b hv₀t, ite_eq_left rfl, ite_eq_right hne, add_zero]
      have hU_w0 : MvPolynomial.eval u (UFormK g 1 w₀) = 1 := by
        rw [hU_mid w₀ hw₀b hw₀t, ite_eq_right hne.symm, ite_eq_left rfl, zero_add]
      have hU_rest (z : Vertex 4) (hz : z ∈ ((S.erase bot4V).erase v₀).erase w₀) :
          MvPolynomial.eval u (UFormK g 1 z) = 0 := by
        have hzw := Finset.ne_of_mem_erase hz
        have h1' := Finset.mem_of_mem_erase hz
        have hzv := Finset.ne_of_mem_erase h1'
        have h2' := Finset.mem_of_mem_erase h1'
        rw [hU_mid z (Finset.ne_of_mem_erase h2') (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h2')),
          ite_eq_right hzv, ite_eq_right hzw, add_zero]
      have hinner_b : ∑ w ∈ S.erase bot4V, H bot4V w * MvPolynomial.eval u (UFormK g 1 bot4V) * MvPolynomial.eval u (UFormK g 1 w) =
          (H bot4V v₀ + H bot4V w₀) * MvPolynomial.eval u (UFormK g 1 bot4V) := by
        have hrb : ∑ z ∈ ((S.erase bot4V).erase v₀).erase w₀,
            H bot4V z * MvPolynomial.eval u (UFormK g 1 bot4V) * MvPolynomial.eval u (UFormK g 1 z) = 0 :=
          Finset.sum_eq_zero fun z hz ↦ by rw [hU_rest z hz, mul_zero]
        rw [← Finset.add_sum_erase _ _ hm_v, ← Finset.add_sum_erase _ _ hm_w, hrb, hU_v0, hU_w0, add_zero]; ring
      have hinner_v : ∑ w ∈ S.erase v₀, H v₀ w * MvPolynomial.eval u (UFormK g 1 v₀) * MvPolynomial.eval u (UFormK g 1 w) =
          H v₀ bot4V * MvPolynomial.eval u (UFormK g 1 bot4V) + H v₀ w₀ := by
        have hmb' : bot4V ∈ S.erase v₀ := Finset.mem_erase.mpr ⟨hv₀b.symm, hm_b⟩
        have hmw' : w₀ ∈ (S.erase v₀).erase bot4V :=
          Finset.mem_erase.mpr ⟨hw₀b, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_erase.mpr ⟨hw₀t, Finset.mem_univ _⟩⟩⟩
        have hrv : ∑ z ∈ ((S.erase v₀).erase bot4V).erase w₀,
            H v₀ z * MvPolynomial.eval u (UFormK g 1 v₀) * MvPolynomial.eval u (UFormK g 1 z) = 0 :=
          Finset.sum_eq_zero fun z hz ↦ by
            have h1 := Finset.mem_erase.mp hz
            have h2 := Finset.mem_erase.mp h1.2
            have h3 := Finset.mem_erase.mp h2.2
            have hz' : z ∈ ((S.erase bot4V).erase v₀).erase w₀ :=
              Finset.mem_erase.mpr ⟨h1.1, Finset.mem_erase.mpr ⟨h3.1, Finset.mem_erase.mpr ⟨h2.1, h3.2⟩⟩⟩
            rw [hU_rest z hz', mul_zero]
        rw [← Finset.add_sum_erase _ _ hmb', ← Finset.add_sum_erase _ _ hmw', hrv, hU_v0, hU_w0, add_zero]; ring
      have hinner_w : ∑ w ∈ S.erase w₀, H w₀ w * MvPolynomial.eval u (UFormK g 1 w₀) * MvPolynomial.eval u (UFormK g 1 w) =
          H w₀ bot4V * MvPolynomial.eval u (UFormK g 1 bot4V) + H w₀ v₀ := by
        have hmb' : bot4V ∈ S.erase w₀ := Finset.mem_erase.mpr ⟨hw₀b.symm, hm_b⟩
        have hmv' : v₀ ∈ (S.erase w₀).erase bot4V :=
          Finset.mem_erase.mpr ⟨hv₀b, Finset.mem_erase.mpr ⟨hne, Finset.mem_erase.mpr ⟨hv₀t, Finset.mem_univ _⟩⟩⟩
        have hrw : ∑ z ∈ ((S.erase w₀).erase bot4V).erase v₀,
            H w₀ z * MvPolynomial.eval u (UFormK g 1 w₀) * MvPolynomial.eval u (UFormK g 1 z) = 0 :=
          Finset.sum_eq_zero fun z hz ↦ by
            have h1 := Finset.mem_erase.mp hz
            have h2 := Finset.mem_erase.mp h1.2
            have h3 := Finset.mem_erase.mp h2.2
            have hz' : z ∈ ((S.erase bot4V).erase v₀).erase w₀ :=
              Finset.mem_erase.mpr ⟨h3.1, Finset.mem_erase.mpr ⟨h1.1, Finset.mem_erase.mpr ⟨h2.1, h3.2⟩⟩⟩
            rw [hU_rest z hz', mul_zero]
        rw [← Finset.add_sum_erase _ _ hmb', ← Finset.add_sum_erase _ _ hmv', hrw, hU_v0, hU_w0, add_zero]; ring
      have hrall : ∑ z ∈ ((S.erase bot4V).erase v₀).erase w₀,
          ∑ w ∈ S.erase z, H z w * MvPolynomial.eval u (UFormK g 1 z) * MvPolynomial.eval u (UFormK g 1 w) = 0 :=
        Finset.sum_eq_zero fun z hz ↦ Finset.sum_eq_zero fun w _ ↦ by rw [hU_rest z hz, mul_zero, zero_mul]
      rw [← Finset.add_sum_erase _ _ hm_b, hinner_b, ← Finset.add_sum_erase _ _ hm_v, hinner_v,
        ← Finset.add_sum_erase _ _ hm_w, hinner_w, hrall,
        add_zero, hUb, hH_sym v₀ bot4V, hH_sym w₀ bot4V, hH_sym w₀ v₀]
      have hmv0 : H bot4V v₀ = m v₀ := by simp [m, hv₀b, hv₀t]
      have hmw0 : H bot4V w₀ = m w₀ := by simp [m, hw₀b, hw₀t]
      have hd1 := hdiag_hm v₀ hv₀b hv₀t
      have hd2 := hdiag_hm w₀ hw₀b hw₀t
      rw [hmv0, hmw0]
      linear_combination -(2 : K) * (h1 bot4V)⁻¹ * (hd1 + hd2)
    change (∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
        ∑ w ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun w ↦ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) w),
          H v w * MvPolynomial.eval u (UFormK g 1 v) * MvPolynomial.eval u (UFormK g 1 w)) = 0 at h0
    rw [h0, mul_zero] at h2eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2eq.symm).resolve_left (two_ne_zero (α := K)))
  -- Step 5: `hessFormK P y g i = C (h1 bot4V)⁻¹ * LFormK g h1 i * LFormK g m i` for ALL `i : Fin 5`!
  have hhess_fac (i : Fin 5) :
      hessFormK P y g i = C (h1 bot4V)⁻¹ * LFormK g h1 i * LFormK g m i := by
    refine MvPolynomial.funext fun u ↦ ?_
    let S := (Finset.univ : Finset (Vertex 4)).erase top4V
    let U (v : Vertex 4) : K := MvPolynomial.eval u (UFormK g i v)
    have hH_eq (v w : Vertex 4) (hv : v ∈ S) (hw : w ∈ S) (hvw : v ≠ w) :
        H v w = (h1 bot4V)⁻¹ * (h1 v * m w + h1 w * m v) := by
      have hvt : v ≠ top4V := Finset.ne_of_mem_erase hv
      have hwt : w ≠ top4V := Finset.ne_of_mem_erase hw
      by_cases hvb : v = bot4V
      · subst hvb
        have hwb : w ≠ bot4V := hvw.symm
        have hmb : m bot4V = 0 := by simp [m]
        have hmw : m w = H bot4V w := by simp [m, hwb, hwt]
        rw [hmb, hmw]; field_simp [hhb]; ring
      · by_cases hwb : w = bot4V
        · subst hwb
          have hmb : m bot4V = 0 := by simp [m]
          have hmv : m v = H bot4V v := by simp [m, hvb, hvt]
          rw [hH_sym, hmb, hmv]; field_simp [hhb]; ring
        · exact hoff_hm v w hvb hvt hwb hwt hvw
    have hdiag_all (v : Vertex 4) (hv : v ∈ S) : h1 v * m v = 0 := by
      by_cases hvb : v = bot4V
      · subst hvb; simp [m]
      · exact hdiag_hm v hvb (Finset.ne_of_mem_erase hv)
    have h2hess : (2 : K) * MvPolynomial.eval u (hessFormK P y g i) =
        ∑ v ∈ S, ∑ w ∈ S.erase v, H v w * U v * U w := by
      rw [eval_hessFormK_eq]
      change (2 : K) * (∑ v ∈ S, ∑ w ∈ S.filter (fun w ↦ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) w),
          H v w * U v * U w) = _
      have hsp (v : Vertex 4) :
          ∑ w ∈ S.erase v, H v w * U v * U w =
          (∑ w ∈ S.filter (fun w ↦ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) w),
            H v w * U v * U w) +
          (∑ w ∈ S.filter (fun w ↦ Fintype.equivFin (Vertex 4) w < Fintype.equivFin (Vertex 4) v),
            H v w * U v * U w) := by
        rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun w _ h1' h2' ↦ lt_asymm h1' h2')]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext w; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hwv, hwS⟩
          rcases lt_trichotomy (Fintype.equivFin (Vertex 4) v) (Fintype.equivFin (Vertex 4) w) with h | h | h
          · exact Or.inl ⟨hwS, h⟩
          · exact absurd ((Fintype.equivFin (Vertex 4)).injective h).symm hwv
          · exact Or.inr ⟨hwS, h⟩
        · rintro (⟨hwS, h⟩ | ⟨hwS, h⟩)
          · exact ⟨fun he ↦ lt_irrefl _ (he ▸ h), hwS⟩
          · exact ⟨fun he ↦ lt_irrefl _ (he ▸ h), hwS⟩
      rw [Finset.sum_congr rfl fun v _ ↦ hsp v, Finset.sum_add_distrib]
      have hsw : (∑ v ∈ S, ∑ w ∈ S.filter (fun w ↦ Fintype.equivFin (Vertex 4) w < Fintype.equivFin (Vertex 4) v),
            H v w * U v * U w) =
          ∑ v ∈ S, ∑ w ∈ S.filter (fun w ↦ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) w),
            H v w * U v * U w := by
        have h1' : ∀ v ∈ S, ∑ w ∈ S.filter (fun w ↦ Fintype.equivFin (Vertex 4) w < Fintype.equivFin (Vertex 4) v),
            H v w * U v * U w =
            ∑ w ∈ S, if Fintype.equivFin (Vertex 4) w < Fintype.equivFin (Vertex 4) v then H v w * U v * U w else 0 :=
          fun v _ ↦ Finset.sum_filter _ _
        have h2' : ∀ v ∈ S, ∑ w ∈ S.filter (fun w ↦ Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) w),
            H v w * U v * U w =
            ∑ w ∈ S, if Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) w then H v w * U v * U w else 0 :=
          fun v _ ↦ Finset.sum_filter _ _
        rw [Finset.sum_congr rfl h1', Finset.sum_congr rfl h2', Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases hlt : Fintype.equivFin (Vertex 4) v < Fintype.equivFin (Vertex 4) w
        · simp only [hlt, ite_true, hH_sym w v]; ring
        · simp only [hlt, ite_false]
      rw [hsw]; change (2 : K) * _ = _ + _; ring
    have h2prod : (2 : K) * MvPolynomial.eval u (C (h1 bot4V)⁻¹ * LFormK g h1 i * LFormK g m i) =
        ∑ v ∈ S, ∑ w ∈ S.erase v, H v w * U v * U w := by
      rw [map_mul, map_mul, eval_C, LFormK_eq_sum_UFormK, LFormK_eq_sum_UFormK, map_sum, map_sum]
      simp only [map_mul, eval_C]
      have hfull : (∑ v ∈ S, ∑ w ∈ S, (h1 bot4V)⁻¹ * (h1 v * m w + h1 w * m v) * U v * U w) =
          ∑ v ∈ S, ∑ w ∈ S.erase v, H v w * U v * U w := by
        refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [← Finset.add_sum_erase S (fun w ↦ (h1 bot4V)⁻¹ * (h1 v * m w + h1 w * m v) * U v * U w) hv,
          show (h1 bot4V)⁻¹ * (h1 v * m v + h1 v * m v) * U v * U v = 0 by
            rw [hdiag_all v hv]; ring, zero_add]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        rw [hH_eq v w hv (Finset.mem_of_mem_erase hw) (Finset.ne_of_mem_erase hw).symm]
      rw [← hfull]
      have hsplit : (∑ v ∈ S, ∑ w ∈ S, (h1 bot4V)⁻¹ * (h1 v * m w + h1 w * m v) * U v * U w) =
          (h1 bot4V)⁻¹ * (∑ v ∈ S, h1 v * U v) * (∑ w ∈ S, m w * U w) +
          (h1 bot4V)⁻¹ * (∑ w ∈ S, m w * U w) * (∑ v ∈ S, h1 v * U v) := by
        have h1' : (∑ v ∈ S, ∑ w ∈ S, (h1 bot4V)⁻¹ * (h1 v * m w + h1 w * m v) * U v * U w) =
            (∑ v ∈ S, ∑ w ∈ S, (h1 bot4V)⁻¹ * (h1 v * U v) * (m w * U w)) +
            (∑ v ∈ S, ∑ w ∈ S, (h1 bot4V)⁻¹ * (m v * U v) * (h1 w * U w)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w _ ↦ by ring
        rw [h1']
        congr 1
        · rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
        · rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
      rw [hsplit]; change (2 : K) * ((h1 bot4V)⁻¹ * (∑ v ∈ S, h1 v * U v) * (∑ w ∈ S, m w * U w)) = _; ring
    exact mul_left_cancel₀ (two_ne_zero (α := K)) (h2hess.trans h2prod.symm)
  -- Step 6: Cancel `C (h1 bot4V)⁻¹ * LFormK g h1 2 ≠ 0` to get `LFormK g m 3 = LFormK g m 2 = LFormK g m 4`!
  have hfac_ne : C (h1 bot4V)⁻¹ * LFormK g h1 2 ≠ 0 :=
    mul_ne_zero (fun h0 ↦ inv_ne_zero hhb (MvPolynomial.C_eq_zero.mp h0)) hL_2_ne
  have hLm32 : LFormK g m 3 = LFormK g m 2 := by
    have h := hhess32; rw [hhess_fac 3, hhess_fac 2, hL_32] at h
    exact mul_left_cancel₀ hfac_ne h
  have hLm42 : LFormK g m 4 = LFormK g m 2 := by
    have h := hhess42; rw [hhess_fac 4, hhess_fac 2, hL_42] at h
    exact mul_left_cancel₀ hfac_ne h
  -- Step 7: On ANY weight-2 initial vertex `M`, `hg_pair` kills the entire `j`-sum in `coeff_LFormK_general`!
  have hg_pair' (v : Vertex 4) (hv2 : weight v = 2) : g v = 0 := hg_pair v hv2
  have hcoeff_m_w2 (i : Fin 5) (M : Cube.InitialVertex 4) (hMw2 : weight M.val = 2) :
      (LFormK g m i).coeff (Finsupp.single M 1) =
        if M.val i = true then m (Fin.removeNth i M.val) else 0 := by
    rw [coeff_LFormK_general]
    have hsum0 : ∑ j ∈ Finset.univ.erase i,
        (if M.val j = false then m (lagW3 (ell i j)) * g (Fin.removeNth j M.val) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with hMj
      · have hwrem : weight (Fin.removeNth j M.val : Vertex 4) = 2 := by
          have : ∀ (j' : Fin 5) (w : Vertex 5), weight w = 2 → w j' = false → weight (Fin.removeNth j' w : Vertex 4) = 2 := by decide
          exact this j M.val hMw2 hMj
        rw [hg_pair' _ hwrem, mul_zero]
      · rfl
    rw [hsum0, sub_zero]
  have hm_sing (k : Fin 4) : H bot4V (singV k) = 0 := by
    have hmk : H bot4V (singV k) = m (singV k) := by
      have hnb : singV k ≠ bot4V := by revert k; decide
      have hnt : singV k ≠ top4V := by revert k; decide
      simp [m, hnb, hnt]
    rw [hmk]
    fin_cases k
    · let M : Cube.InitialVertex 4 := ⟨fun t ↦ decide (t = 0 ∨ t = 2), by decide⟩
      have h0 := congrArg (fun q : MvPolynomial (Cube.InitialVertex 4) K ↦ q.coeff (Finsupp.single M 1)) hLm32
      rw [hcoeff_m_w2 3 M (by decide), hcoeff_m_w2 2 M (by decide)] at h0
      have hrem : (Fin.removeNth 2 M.val : Vertex 4) = singV 0 := by decide
      rw [hrem] at h0; simpa [M] using h0.symm
    · let M : Cube.InitialVertex 4 := ⟨fun t ↦ decide (t = 1 ∨ t = 2), by decide⟩
      have h0 := congrArg (fun q : MvPolynomial (Cube.InitialVertex 4) K ↦ q.coeff (Finsupp.single M 1)) hLm32
      rw [hcoeff_m_w2 3 M (by decide), hcoeff_m_w2 2 M (by decide)] at h0
      have hrem : (Fin.removeNth 2 M.val : Vertex 4) = singV 1 := by decide
      rw [hrem] at h0; simpa [M] using h0.symm
    · let M : Cube.InitialVertex 4 := ⟨fun t ↦ decide (t = 2 ∨ t = 3), by decide⟩
      have h0 := congrArg (fun q : MvPolynomial (Cube.InitialVertex 4) K ↦ q.coeff (Finsupp.single M 1)) hLm42
      rw [hcoeff_m_w2 4 M (by decide), hcoeff_m_w2 2 M (by decide)] at h0
      have hrem : (Fin.removeNth 2 M.val : Vertex 4) = singV 2 := by decide
      rw [hrem] at h0; simpa [M] using h0.symm
    · let M : Cube.InitialVertex 4 := ⟨fun t ↦ decide (t = 2 ∨ t = 4), by decide⟩
      have h0 := congrArg (fun q : MvPolynomial (Cube.InitialVertex 4) K ↦ q.coeff (Finsupp.single M 1)) hLm32
      rw [hcoeff_m_w2 3 M (by decide), hcoeff_m_w2 2 M (by decide)] at h0
      have hrem : (Fin.removeNth 2 M.val : Vertex 4) = singV 3 := by decide
      rw [hrem] at h0; simpa [M] using h0.symm
  -- Step 8: Contradict `S₁(0) = ∑_k H bot4V (singV k) = W₀(shift) / α_y ≠ 0`!
  have hS1 := sum_w1_pderiv_bot4V_oneStepProfY_eq_wronskian0 hMA x (-c₀) (hhc_all bot4V)
  have hsum0 : ∑ k : Fin 4, MvPolynomial.eval y (pderiv (singV k) (pderiv bot4V P)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [pderiv_comm_bt]; exact hm_sing k
  rw [hsum0, mul_zero] at hS1
  exact hW0sh hS1.symm

end Rank1ZeroTwo

end IntegrableSystems.BHCC.GlobalO1Branch2

end
