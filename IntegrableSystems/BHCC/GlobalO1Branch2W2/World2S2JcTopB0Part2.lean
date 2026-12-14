module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcTopB0Part1c
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcZeroMobius

/-!
# World II Subcase S2 (`G ≡ 0`, `Q ∈ J_c`) with `topB(Q) = 0`: Part 2 (Gauge, Lemma 4.1, Case 4A)

Pure-kernel formalization of Section 5 (setup `(4.0)`–`(4.2)`), Section 5.1 (Lemma 4.1), and
Section 5.3 (Case 4A: `w₁₂ ∣ A`) of `docs/conjectures/o1-s2-jc-topb0-proof.md` (accepted in
`20261202-O1-s2-jc-topb0-r3`) over **every infinite field `K` of arbitrary characteristic**:

- **Section 0:** Zero-preserving Möbius gauge preservation of `TopB0Hyp` (`topB0Hyp_zeroMobiusPoly`,
  `exists_zeroMobius_normal_4_0`), bundled `TopB0Data Q` (Theorems 2–3 + reversal), exact rational
  identities `(4.1)` and `(4.2)`, shared Zariski-density sweepers on `V₁₂ = V₄' \ {w₁₂, y₀, y₃}`,
  and the shared `b₅`-freezing lemma `indep_b_w0_w3_w03_of_U1_U2_ratio_eq` (reused by Cases 4A, 4B, 4C).
- **Section 1 (Lemma 4.1):** `lemma_4_1` (`evalZeroVar w₁₂ (topASub Q) = X y₀ * X y₃ * A₁₁`).
- **Section 2 (Case 4A):** `false_of_case4A` (eliminating `w₁₂ ∣ A` using ONLY `TopB0Data Q`, so
  Case 4C-const can invoke it directly after `zeroMobiusPoly (1 / c₀)`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc
open IntegrableSystems.BHCC.GlobalO1LevelInf

noncomputable section

section TopB0Part2

variable {K : Type*} [Field K]

/-! ## Section 0. Zero-Möbius Gauge, `TopB0Data`, Identities `(4.1)`–`(4.2)`, and Shared Sweepers -/

/-- Exact evaluation formula for `topBSub (zeroMobiusPoly lam Q)`. -/
theorem eval_topBSub_zeroMobiusPoly [Infinite K] (lam : K) {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {g : NonTop4 → K} (hg : ∀ u : NonTop4, 1 + lam * g u ≠ 0) :
    eval g (topBSub (zeroMobiusPoly lam Q)) =
      (∏ u : NonTop4, (1 + lam * g u)) *
        eval (fun u ↦ g u / (1 + lam * g u)) (topBSub Q) := by
  have hMAz := isMultiAffine_zeroMobiusPoly lam Q
  have hy : ∀ v : Vertex 4, 1 + lam * extTop4 g 0 v ≠ 0 := fun v ↦ by
    by_cases hv : v = top4V
    · subst hv; simp [extTop4]
    · simp [extTop4, hv, hg ⟨v, hv⟩]
  have hkill_eq (P : MvPolynomial (Vertex 4) K) (f : NonTop4 → K) :
      eval (extTop4 f 0) (killVarBT top4V P) = eval (extTop4 f 0) P := by
    unfold killVarBT; rw [eval_eval₂]
    have hid : (MvPolynomial.eval (extTop4 f 0)).comp C = RingHom.id K := by ext c; simp
    change eval₂ ((MvPolynomial.eval (extTop4 f 0)).comp C) _ P = eval (extTop4 f 0) P
    rw [hid]
    refine congrArg (fun x ↦ eval x P) (funext fun v ↦ ?_)
    by_cases hv : v = top4V
    · subst hv; simp [extTop4]
    · simp [hv, extTop4]
  rw [eval_topBSub_eq_eval_killVarBT, eval_topBSub_eq_eval_killVarBT, hkill_eq, hkill_eq,
    eval_zeroMobiusPoly lam hMA hy]
  have hprod : (∏ v : Vertex 4, (1 + lam * extTop4 g 0 v)) = ∏ u : NonTop4, (1 + lam * g u) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ top4V)]
    have htop : 1 + lam * extTop4 g 0 top4V = 1 := by simp [extTop4]
    rw [htop, one_mul]
    refine Finset.prod_bij (fun v hv ↦ (⟨v, Finset.ne_of_mem_erase hv⟩ : NonTop4))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun u _ ↦ ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, rfl⟩)
      (fun v hv ↦ by simp [extTop4, Finset.ne_of_mem_erase hv])
  have harg : (fun v : Vertex 4 ↦ extTop4 g 0 v / (1 + lam * extTop4 g 0 v)) =
      extTop4 (fun u ↦ g u / (1 + lam * g u)) 0 := by
    funext v; by_cases hv : v = top4V
    · subst hv; simp [extTop4]
    · simp [extTop4, hv]
  rw [hprod, harg]

/-- Exact evaluation formula for `topASub (zeroMobiusPoly lam Q)`. -/
theorem eval_topASub_zeroMobiusPoly [Infinite K] (lam : K) {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) {g : NonTop4 → K} (hg : ∀ u : NonTop4, 1 + lam * g u ≠ 0) :
    eval g (topASub (zeroMobiusPoly lam Q)) =
      (∏ u : NonTop4, (1 + lam * g u)) *
        (eval (fun u ↦ g u / (1 + lam * g u)) (topASub Q) +
          lam * eval (fun u ↦ g u / (1 + lam * g u)) (topBSub Q)) := by
  have hy : ∀ v : Vertex 4, v ≠ top4V → 1 + lam * extTop4 g 0 v ≠ 0 := fun v hv ↦ by
    simp [extTop4, hv, hg ⟨v, hv⟩]
  rw [eval_topASub_eq_eval_pderiv, eval_topASub_eq_eval_pderiv, eval_topBSub_eq_eval_killVarBT,
    eval_pderiv_top4V_zeroMobiusPoly lam hMA hy]
  have hprod : (∏ v ∈ Finset.univ.erase top4V, (1 + lam * extTop4 g 0 v)) =
      ∏ u : NonTop4, (1 + lam * g u) := by
    refine Finset.prod_bij (fun v hv ↦ (⟨v, Finset.ne_of_mem_erase hv⟩ : NonTop4))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun u _ ↦ ⟨u.1, Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩, rfl⟩)
      (fun v hv ↦ by simp [extTop4, Finset.ne_of_mem_erase hv])
  have harg : (fun v : Vertex 4 ↦ extTop4 g 0 v / (1 + lam * extTop4 g 0 v)) =
      extTop4 (fun u ↦ g u / (1 + lam * g u)) 0 := by
    funext v; by_cases hv : v = top4V
    · subst hv; simp [extTop4]
    · simp [extTop4, hv]
  rw [hprod, harg]

/-- `zeroMobiusPoly lam` preserves `rename s1Collapse4 (wronskianSub P (w3Sub 0)) = 0`. -/
private theorem s1_wy0_zero_zeroMobiusPoly [Infinite K] (lam : K) {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P)
    (hwy0 : rename s1Collapse4 (wronskianSub P (w3Sub 0)) = 0) :
    rename s1Collapse4 (wronskianSub (zeroMobiusPoly lam P) (w3Sub 0)) = 0 := by
  let nz : MvPolynomial NonTop4 K := ∏ u : NonTop4, (1 + C lam * X u)
  have hnz_ne : nz ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ h1 ↦ by
    have := congrArg (MvPolynomial.eval (0 : NonTop4 → K)) h1; simp at this
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hnz_ne fun g hg ↦ ?_
  have hg1 : ∀ u : NonTop4, 1 + lam * g u ≠ 0 := fun u ↦ by
    dsimp only [nz] at hg; rw [map_prod] at hg
    simpa [map_add, map_one, map_mul, eval_C, eval_X] using
      Finset.prod_ne_zero_iff.mp hg u (Finset.mem_univ u)
  classical
  let bad : Finset K := if lam = 0 then ∅ else {-lam⁻¹}
  obtain ⟨t₁, ht₁⟩ := Infinite.exists_notMem_finset bad
  obtain ⟨t₂, ht₂⟩ := Infinite.exists_notMem_finset (insert t₁ bad)
  have ht12 : t₁ ≠ t₂ := fun h' ↦ ht₂ (h' ▸ Finset.mem_insert_self t₁ bad)
  have hok (t : K) (ht : t ∉ bad) : 1 + lam * t ≠ 0 := by
    intro h0
    by_cases hlam0 : lam = 0
    · rw [hlam0, zero_mul, add_zero] at h0; exact one_ne_zero h0
    · apply ht; dsimp only [bad]; rw [ite_eq_right hlam0, Finset.mem_singleton]
      exact mul_left_cancel₀ hlam0 (by rw [mul_neg, mul_inv_cancel₀ hlam0]; linear_combination h0)
  have ht1_ok : 1 + lam * t₁ ≠ 0 := hok t₁ ht₁
  have ht2_ok : 1 + lam * t₂ ≠ 0 := hok t₂ fun hm ↦ ht₂ (Finset.mem_insert_of_mem hm)
  let g' : NonTop4 → K := fun u ↦ g u / (1 + lam * g u)
  let t₁' : K := t₁ / (1 + lam * t₁)
  let t₂' : K := t₂ / (1 + lam * t₂)
  have hW_lin (R : MvPolynomial (Vertex 4) K) (hMR : IsMultiAffine R) (f : NonTop4 → K) :
      eval f (wronskianSub R (w3Sub 0)) =
        eval f (pderiv (w3Sub 0) (topASub R)) * eval f (evalZeroVar (w3Sub 0) (topBSub R)) -
        eval f (evalZeroVar (w3Sub 0) (topASub R)) * eval f (pderiv (w3Sub 0) (topBSub R)) := by
    have hlinA := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMR (w3Sub 0))
    have hlinB := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMR (w3Sub 0))
    have halg : wronskianSub R (w3Sub 0) =
        pderiv (w3Sub 0) (topASub R) * evalZeroVar (w3Sub 0) (topBSub R) -
        evalZeroVar (w3Sub 0) (topASub R) * pderiv (w3Sub 0) (topBSub R) := by
      unfold wronskianSub
      linear_combination pderiv (w3Sub 0) (topASub R) * hlinB - pderiv (w3Sub 0) (topBSub R) * hlinA
    rw [halg, map_sub, map_mul, map_mul]
  have hcross_P :
      eval (update (g' ∘ s1Collapse4) (w3Sub 0) t₁') (topASub P) *
        eval (update (g' ∘ s1Collapse4) (w3Sub 0) t₂') (topBSub P) =
      eval (update (g' ∘ s1Collapse4) (w3Sub 0) t₂') (topASub P) *
        eval (update (g' ∘ s1Collapse4) (w3Sub 0) t₁') (topBSub P) := by
    rw [eval_update_linear (degreeOf_topASub_le_one hMA (w3Sub 0)),
      eval_update_linear (degreeOf_topBSub_le_one hMA (w3Sub 0)),
      eval_update_linear (degreeOf_topASub_le_one hMA (w3Sub 0)),
      eval_update_linear (degreeOf_topBSub_le_one hMA (w3Sub 0))]
    have hW0 := congrArg (MvPolynomial.eval g') hwy0
    rw [map_zero, eval_rename, hW_lin P hMA] at hW0
    linear_combination (t₁' - t₂') * hW0
  have hgt (t : K) (ht : 1 + lam * t ≠ 0) :
      ∀ u : NonTop4, 1 + lam * update (g ∘ s1Collapse4) (w3Sub 0) t u ≠ 0 := fun u ↦ by
    by_cases hu : u = w3Sub 0
    · subst hu; rwa [update_self]
    · rw [update_of_ne hu]; exact hg1 (s1Collapse4 u)
  have harg_t (t : K) :
      (fun u : NonTop4 ↦ update (g ∘ s1Collapse4) (w3Sub 0) t u /
        (1 + lam * update (g ∘ s1Collapse4) (w3Sub 0) t u)) =
      update (g' ∘ s1Collapse4) (w3Sub 0) (t / (1 + lam * t)) := by
    funext u; by_cases hu : u = w3Sub 0
    · subst hu; simp
    · simp [hu, g']
  have hcross_lam :
      eval (update (g ∘ s1Collapse4) (w3Sub 0) t₁) (topASub (zeroMobiusPoly lam P)) *
        eval (update (g ∘ s1Collapse4) (w3Sub 0) t₂) (topBSub (zeroMobiusPoly lam P)) =
      eval (update (g ∘ s1Collapse4) (w3Sub 0) t₂) (topASub (zeroMobiusPoly lam P)) *
        eval (update (g ∘ s1Collapse4) (w3Sub 0) t₁) (topBSub (zeroMobiusPoly lam P)) := by
    rw [eval_topASub_zeroMobiusPoly lam hMA (hgt t₁ ht1_ok),
      eval_topBSub_zeroMobiusPoly lam hMA (hgt t₂ ht2_ok),
      eval_topASub_zeroMobiusPoly lam hMA (hgt t₂ ht2_ok),
      eval_topBSub_zeroMobiusPoly lam hMA (hgt t₁ ht1_ok),
      harg_t t₁, harg_t t₂]
    linear_combination
      (∏ u : NonTop4, (1 + lam * update (g ∘ s1Collapse4) (w3Sub 0) t₁ u)) *
      (∏ u : NonTop4, (1 + lam * update (g ∘ s1Collapse4) (w3Sub 0) t₂ u)) * hcross_P
  have hMAz := isMultiAffine_zeroMobiusPoly lam P
  rw [eval_update_linear (degreeOf_topASub_le_one hMAz (w3Sub 0)),
    eval_update_linear (degreeOf_topBSub_le_one hMAz (w3Sub 0)),
    eval_update_linear (degreeOf_topASub_le_one hMAz (w3Sub 0)),
    eval_update_linear (degreeOf_topBSub_le_one hMAz (w3Sub 0))] at hcross_lam
  rw [eval_rename, hW_lin (zeroMobiusPoly lam P) hMAz]
  have hmul : (t₁ - t₂) * (eval (g ∘ s1Collapse4) (pderiv (w3Sub 0) (topASub (zeroMobiusPoly lam P))) *
      eval (g ∘ s1Collapse4) (evalZeroVar (w3Sub 0) (topBSub (zeroMobiusPoly lam P))) -
    eval (g ∘ s1Collapse4) (evalZeroVar (w3Sub 0) (topASub (zeroMobiusPoly lam P))) *
      eval (g ∘ s1Collapse4) (pderiv (w3Sub 0) (topBSub (zeroMobiusPoly lam P)))) = 0 := by
    linear_combination hcross_lam
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr ht12)

/-- `revDirPoly` commutes with `zeroMobiusPoly`. -/
private theorem revDirPoly_zeroMobiusPoly [Infinite K] (lam : K) {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) :
    revDirPoly (zeroMobiusPoly lam Q) = zeroMobiusPoly lam (revDirPoly Q) := by
  let nz : MvPolynomial (Vertex 4) K := ∏ v : Vertex 4, (1 + C lam * X v)
  have hnz_ne : nz ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ h1 ↦ by
    have := congrArg (MvPolynomial.eval (0 : Vertex 4 → K)) h1; simp at this
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hnz_ne fun y hy ↦ ?_)
  have hy1 : ∀ v : Vertex 4, 1 + lam * y v ≠ 0 := fun v ↦ by
    dsimp only [nz] at hy; rw [map_prod] at hy
    simpa [map_add, map_one, map_mul, eval_C, eval_X] using Finset.prod_ne_zero_iff.mp hy v (Finset.mem_univ v)
  rw [map_sub, sub_eq_zero, eval_revDirPoly,
    eval_zeroMobiusPoly lam hMA (fun v ↦ hy1 (revVertex v)),
    eval_zeroMobiusPoly lam (isMultiAffine_revDirPoly hMA) hy1, eval_revDirPoly]
  congr 1
  exact Fintype.prod_equiv ⟨revVertex, revVertex, revVertex_involutive, revVertex_involutive⟩ _ _ (fun _ ↦ rfl)

/-- `zeroMobiusPoly lam` preserves `TopB0Hyp` for **every** `lam : K`! -/
theorem topB0Hyp_zeroMobiusPoly [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (h : TopB0Hyp Q) (lam : K) :
    TopB0Hyp (zeroMobiusPoly lam Q) where
  cand := allDegCandidate_zeroMobiusPoly h.cand lam
  wLowA_ne := by
    intro h0
    -- Pick `x : Fin 4 → K` where `rename wLowCollapse (topASub Q) ≠ 0` AND `∀ i, 1 - lam * x i ≠ 0`!
    let nz : MvPolynomial (Fin 4) K :=
      rename wLowCollapse (topASub Q) * ∏ i : Fin 4, (1 - C lam * X i)
    have hnz_ne : nz ≠ 0 := by
      refine mul_ne_zero h.wLowA_ne (Finset.prod_ne_zero_iff.mpr fun i _ h1 ↦ ?_)
      have := congrArg (MvPolynomial.eval (0 : Fin 4 → K)) h1
      simp at this
    obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr hnz_ne
    dsimp only [nz] at hx
    rw [map_mul, map_prod] at hx
    have hxA : eval x (rename wLowCollapse (topASub Q)) ≠ 0 := left_ne_zero_of_mul hx
    have hx1 : ∀ i : Fin 4, 1 - lam * x i ≠ 0 := fun i ↦ by
      have := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hx) i (Finset.mem_univ i)
      simpa [map_sub, map_one, map_mul, eval_C, eval_X] using this
    let y : Fin 4 → K := fun i ↦ x i / (1 - lam * x i)
    have hy1 (i : Fin 4) : 1 + lam * y i ≠ 0 := by
      have heq : 1 + lam * y i = (1 - lam * x i)⁻¹ := by
        dsimp only [y]; field_simp [hx1 i]; ring
      rw [heq]; exact inv_ne_zero (hx1 i)
    have hy_map (i : Fin 4) : y i / (1 + lam * y i) = x i := by
      have heq : 1 + lam * y i = (1 - lam * x i)⁻¹ := by
        dsimp only [y]; field_simp [hx1 i]; ring
      rw [heq, div_inv_eq_mul]; dsimp only [y]; exact div_mul_cancel₀ (x i) (hx1 i)
    have h0y := congrArg (MvPolynomial.eval y) h0
    rw [map_zero, eval_rename, eval_topASub_zeroMobiusPoly lam h.cand.multiAffine (g := y ∘ wLowCollapse)
      (fun u ↦ hy1 (wLowCollapse u))] at h0y
    have harg : (fun u : NonTop4 ↦ (y ∘ wLowCollapse) u / (1 + lam * (y ∘ wLowCollapse) u)) =
        x ∘ wLowCollapse := funext fun u ↦ hy_map (wLowCollapse u)
    rw [harg] at h0y
    have hBw : eval (x ∘ wLowCollapse) (topBSub Q) = 0 := by
      rw [← eval_rename, h.wLowB_zero, map_zero]
    rw [hBw, mul_zero, add_zero] at h0y
    have hprod_ne : (∏ u : NonTop4, (1 + lam * (y ∘ wLowCollapse) u)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun u _ ↦ hy1 (wLowCollapse u)
    exact hxA (by rw [eval_rename]; exact (mul_eq_zero.mp h0y).resolve_left hprod_ne)
  s1_wy0_zero := s1_wy0_zero_zeroMobiusPoly lam h.cand.multiAffine h.s1_wy0_zero
  s1_wy3_zero := by
    rw [revDirPoly_zeroMobiusPoly lam h.cand.multiAffine]
    exact s1_wy0_zero_zeroMobiusPoly lam (isMultiAffine_revDirPoly h.cand.multiAffine) h.s1_wy3_zero
  topB_zero := by
    -- Show `rename topProfCollapse (topBSub (zeroMobiusPoly lam Q)) = 0` on the open locus `∏ u, (1 + C lam * X u) ≠ 0`!
    have hren0 : rename topProfCollapse (topBSub (zeroMobiusPoly lam Q)) = 0 := by
      let nz : MvPolynomial NonTop4 K := ∏ u : NonTop4, (1 + C lam * X u)
      have hnz_ne : nz ≠ 0 := Finset.prod_ne_zero_iff.mpr fun u _ h1 ↦ by
        have := congrArg (MvPolynomial.eval (0 : NonTop4 → K)) h1; simp at this
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hnz_ne fun g hg ↦ ?_
      have hg1 : ∀ u : NonTop4, 1 + lam * g u ≠ 0 := fun u ↦ by
        dsimp only [nz] at hg; rw [map_prod] at hg
        simpa [map_add, map_one, map_mul, eval_C, eval_X] using
          Finset.prod_ne_zero_iff.mp hg u (Finset.mem_univ u)
      rw [eval_rename, eval_topBSub_zeroMobiusPoly lam h.cand.multiAffine (g := g ∘ topProfCollapse)
        (fun u ↦ hg1 (topProfCollapse u))]
      have harg : (fun u : NonTop4 ↦ (g ∘ topProfCollapse) u / (1 + lam * (g ∘ topProfCollapse) u)) =
          (fun u ↦ g u / (1 + lam * g u)) ∘ topProfCollapse := rfl
      rw [harg, ← eval_rename, h.topProfB_zero, map_zero, mul_zero]
    intro x₀ x₁ x₂ yv
    let g : NonTop4 → K := fun u ↦
      if u = bSub then x₀ else if u = w1Sub 0 then x₁ else if u = w2Sub 0 1 (by decide) then x₂
      else if u = w3Sub 0 then yv 0 else if u = w3Sub 1 then yv 1
      else if u = w3Sub 2 then yv 2 else if u = w3Sub 3 then yv 3 else 0
    have h0 := congrArg (MvPolynomial.eval g) hren0
    rw [map_zero, eval_rename, eval_topBSub_eq_eval_killVarBT] at h0
    have hprof : extTop4 (g ∘ topProfCollapse) 0 = topProfile x₀ x₁ x₂ yv 0 := by
      funext v; unfold extTop4 topProfCollapse topProfile
      by_cases hv : v = top4V
      · subst hv; simp [show Cube.weight top4V = 4 by decide]
      · simp only [dite_eq_right hv, Function.comp_apply]
        have hcases : ∀ u : NonTop4,
            (if Cube.weight u.1 = 1 then w1Sub 0 else if Cube.weight u.1 = 2 then w2Sub 0 1 (by decide) else u) =
            (if Cube.weight u.1 = 0 then bSub else if Cube.weight u.1 = 1 then w1Sub 0
             else if Cube.weight u.1 = 2 then w2Sub 0 1 (by decide)
             else ![w3Sub 0, w3Sub 1, w3Sub 2, w3Sub 3] (GlobalO1LevelIdeal.lagW3Idx u.1)) := by decide
        have hu := hcases ⟨v, hv⟩
        dsimp only at hu; rw [hu]
        have hlt : Cube.weight v < 4 := (show ∀ u : NonTop4, Cube.weight u.1 < 4 by decide) ⟨v, hv⟩
        by_cases h0' : Cube.weight v = 0
        · simp [h0', g]
        · by_cases h1' : Cube.weight v = 1
          · simp [h1', g, (by decide : w1Sub 0 ≠ bSub)]
          · by_cases h2' : Cube.weight v = 2
            · simp [h2', g, (by decide : w2Sub 0 1 (by decide) ≠ bSub),
                (by decide : w2Sub 0 1 (by decide) ≠ w1Sub 0)]
            · have h3' : Cube.weight v = 3 := by omega
              simp only [h3', OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte]
              generalize GlobalO1LevelIdeal.lagW3Idx v = idx
              fin_cases idx <;> simp [g, (by decide : ∀ a b : Fin 4, a ≠ b → w3Sub a ≠ w3Sub b),
                (by decide : ∀ a : Fin 4, w3Sub a ≠ bSub),
                (by decide : ∀ a : Fin 4, w3Sub a ≠ w1Sub 0),
                (by decide : ∀ a : Fin 4, w3Sub a ≠ w2Sub 0 1 (by decide))]
    rwa [hprof] at h0

/-- **Preliminary `(4.0)` Regularization:** given `TopB0Hyp Q`, there exists `lam : K` such that
`Q' := zeroMobiusPoly lam Q` satisfies `TopB0Hyp Q'` AND `evalZeroVar v (topASub Q') ≠ 0` for all
`v ∈ {y₀, y₁, y₂, y₃, w₂₃, w₀₁}`. -/
theorem exists_zeroMobius_normal_4_0 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (h : TopB0Hyp Q) :
    ∃ lam : K,
      TopB0Hyp (zeroMobiusPoly lam Q) ∧
      evalZeroVar (w3Sub 0) (topASub (zeroMobiusPoly lam Q)) ≠ 0 ∧
      evalZeroVar (w3Sub 1) (topASub (zeroMobiusPoly lam Q)) ≠ 0 ∧
      evalZeroVar (w3Sub 2) (topASub (zeroMobiusPoly lam Q)) ≠ 0 ∧
      evalZeroVar (w3Sub 3) (topASub (zeroMobiusPoly lam Q)) ≠ 0 ∧
      evalZeroVar (w2Sub 2 3 (by decide)) (topASub (zeroMobiusPoly lam Q)) ≠ 0 ∧
      evalZeroVar (w2Sub 0 1 (by decide)) (topASub (zeroMobiusPoly lam Q)) ≠ 0 := by
  classical
  let S : Finset NonTop4 :=
    {w3Sub 1, w3Sub 2, w2Sub 2 3 (by decide), w2Sub 0 1 (by decide)}
  -- For each `v ∈ S`, `evalZeroVar v (topASub Q) ≠ 0 ∨ evalZeroVar v (topBSub Q) ≠ 0` (by `coprime_topABSub_of_topB0`):
  have hnot_both (v : NonTop4) :
      evalZeroVar v (topASub Q) ≠ 0 ∨ evalZeroVar v (topBSub Q) ≠ 0 := by
    by_contra hboth; push Not at hboth
    have hA_dvd : (X v : MvPolynomial NonTop4 K) ∣ topASub Q := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one h.cand.multiAffine v)
      rw [hboth.1, add_zero] at h1; exact ⟨_, h1⟩
    have hB_dvd : (X v : MvPolynomial NonTop4 K) ∣ topBSub Q := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one h.cand.multiAffine v)
      rw [hboth.2, add_zero] at h1; exact ⟨_, h1⟩
    exact (irreducible_X_mv (K := K) v).not_isUnit ((coprime_topABSub_of_topB0 h).2.2 _ hA_dvd hB_dvd)
  -- For each `v ∈ S`, pick a witness `g_v : NonTop4 → K` with `g_v v = 0` and `(A(g_v) ≠ 0 ∨ B(g_v) ≠ 0)`:
  have hex_w (v : NonTop4) : ∃ g : NonTop4 → K, g v = 0 ∧
      (eval g (topASub Q) ≠ 0 ∨ eval g (topBSub Q) ≠ 0) := by
    rcases hnot_both v with hA | hB
    · obtain ⟨g, hg⟩ := CubeType.exists_eval_ne_zero_iff.mpr hA
      rw [eval_evalZeroVar] at hg; exact ⟨update g v 0, update_self v 0 g, Or.inl hg⟩
    · obtain ⟨g, hg⟩ := CubeType.exists_eval_ne_zero_iff.mpr hB
      rw [eval_evalZeroVar] at hg; exact ⟨update g v 0, update_self v 0 g, Or.inr hg⟩
  choose g hg0 hgAB using hex_w
  -- Each `v ∈ S` forbids at most finitely many `lam : K` (`1 - lam * g v u = 0` or `A(g v) + lam * B(g v) = 0`)!
  let badFor (v : NonTop4) : Finset K :=
    (Finset.univ.image fun u : NonTop4 ↦ (g v u)⁻¹) ∪
      (if eval (g v) (topBSub Q) = 0 then ∅ else {-eval (g v) (topASub Q) / eval (g v) (topBSub Q)})
  obtain ⟨lam, hlam⟩ := Infinite.exists_notMem_finset (S.biUnion badFor)
  have hQ' := topB0Hyp_zeroMobiusPoly h lam
  have hne_v (v : NonTop4) (hv : v ∈ S) : evalZeroVar v (topASub (zeroMobiusPoly lam Q)) ≠ 0 := by
    have hnb : lam ∉ badFor v := fun hm ↦ hlam (Finset.mem_biUnion.mpr ⟨v, hv, hm⟩)
    have h1m (u : NonTop4) : 1 - lam * g v u ≠ 0 := by
      intro h0; apply hnb
      refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨u, Finset.mem_univ u, ?_⟩)
      have hgu : g v u ≠ 0 := fun hg' ↦ by rw [hg', mul_zero, sub_zero] at h0; exact one_ne_zero h0
      exact inv_eq_of_mul_eq_one_left (by linear_combination -h0 : lam * g v u = 1)
    have hsum : eval (g v) (topASub Q) + lam * eval (g v) (topBSub Q) ≠ 0 := by
      by_cases hB0 : eval (g v) (topBSub Q) = 0
      · rw [hB0, mul_zero, add_zero]; exact (hgAB v).resolve_right (not_not.mpr hB0)
      · intro h0; apply hnb
        refine Finset.mem_union_right _ ?_
        rw [if_neg hB0, Finset.mem_singleton]
        rw [eq_div_iff hB0]; linear_combination h0
    let y : NonTop4 → K := fun u ↦ g v u / (1 - lam * g v u)
    have hy0 : y v = 0 := by dsimp only [y]; rw [hg0 v, zero_div]
    have hy1 (u : NonTop4) : 1 + lam * y u ≠ 0 := by
      have heq : 1 + lam * y u = (1 - lam * g v u)⁻¹ := by dsimp only [y]; field_simp [h1m u]; ring
      rw [heq]; exact inv_ne_zero (h1m u)
    have hy_map : (fun u ↦ y u / (1 + lam * y u)) = g v := funext fun u ↦ by
      have heq : 1 + lam * y u = (1 - lam * g v u)⁻¹ := by dsimp only [y]; field_simp [h1m u]; ring
      rw [heq, div_inv_eq_mul]; dsimp only [y]; exact div_mul_cancel₀ (g v u) (h1m u)
    intro hzero
    have hev := congrArg (MvPolynomial.eval y) hzero
    have hy_upd : update y v 0 = y := by rw [← hy0, update_eq_self]
    rw [map_zero, eval_evalZeroVar, hy_upd,
      eval_topASub_zeroMobiusPoly lam h.cand.multiAffine hy1, hy_map] at hev
    exact hsum ((mul_eq_zero.mp hev).resolve_left (Finset.prod_ne_zero_iff.mpr fun u _ ↦ hy1 u))
  have hth2 := exists_topBSub_y0_y3_factor hQ'
  exact ⟨lam, hQ', hth2.2.2.1, hne_v (w3Sub 1) (by simp [S]), hne_v (w3Sub 2) (by simp [S]),
    hth2.2.2.2.1, hne_v (w2Sub 2 3 (by decide)) (by simp [S]),
    hne_v (w2Sub 0 1 (by decide)) (by simp [S])⟩

/-- Bundled Theorems 2–3 data for a `TopB0Hyp Q` polynomial (minimal hypothesis for Lemma 4.1 and Case 4A!). -/
structure TopB0Data (Q : MvPolynomial (Vertex 4) K) where
  hyp : TopB0Hyp Q
  Bhat : MvPolynomial NonTop4 K
  hBeq : topBSub Q = X (w3Sub 0) * X (w3Sub 3) * Bhat
  hBhat_ne : Bhat ≠ 0
  hnot0 : w3Sub 0 ∉ Bhat.vars
  hnot3 : w3Sub 3 ∉ Bhat.vars
  hBhat_deg : ∀ v : NonTop4, Bhat.degreeOf v ≤ 1
  hBhat_s1 : rename s1Collapse4 Bhat = 0
  hBhat_s1c3 : rename s1c3 Bhat = 0
  hBhat_wLow : rename wLowCollapse Bhat = 0
  hA_y0_ne : evalZeroVar (w3Sub 0) (topASub Q) ≠ 0
  hA_y3_ne : evalZeroVar (w3Sub 3) (topASub Q) ≠ 0
  hBhat_y1_ne : evalZeroVar (w3Sub 1) Bhat ≠ 0
  hBhat_y2_ne : evalZeroVar (w3Sub 2) Bhat ≠ 0

/-- Construct `TopB0Data Q` from `TopB0Hyp Q` via Theorems 2 and 3. -/
def topB0Data_of_topB0Hyp [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (h : TopB0Hyp Q) : TopB0Data Q :=
  let h2 := exists_topBSub_y0_y3_factor h
  let Bhat := h2.2.2.2.2.choose
  let hB := h2.2.2.2.2.choose_spec
  let h3 := not_dvd_y1_and_not_dvd_y2_Bhat h hB.2.2.2.2.2.2.2
  { hyp := h
    Bhat := Bhat
    hBeq := hB.2.2.2.2.2.2.2
    hBhat_ne := hB.1
    hnot0 := hB.2.1
    hnot3 := hB.2.2.1
    hBhat_deg := hB.2.2.2.1
    hBhat_s1 := hB.2.2.2.2.1
    hBhat_s1c3 := hB.2.2.2.2.2.1
    hBhat_wLow := hB.2.2.2.2.2.2.1
    hA_y0_ne := h2.2.2.1
    hA_y3_ne := h2.2.2.2.1
    hBhat_y1_ne := h3.1
    hBhat_y2_ne := h3.2 }

theorem evalZeroVar_rename_revNonTop [Infinite K] (v : NonTop4) (F : MvPolynomial NonTop4 K) :
    evalZeroVar v (rename revNonTop F) = rename revNonTop (evalZeroVar (revNonTop v) F) := by
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_)
  rw [map_sub, eval_evalZeroVar, eval_rename, eval_rename, eval_evalZeroVar]
  have harg : update g v 0 ∘ revNonTop = update (g ∘ revNonTop) (revNonTop v) 0 := by
    funext u; dsimp only [Function.comp_apply]
    by_cases hu : u = revNonTop v
    · subst hu; rw [revNonTop_involutive, update_self, update_self]
    · have hne : revNonTop u ≠ v := fun he ↦ hu (by rw [← he, revNonTop_involutive])
      rw [update_of_ne hne, update_of_ne hu]; rfl
  rw [harg, sub_self]

/-- Reversal of `TopB0Data Q` (swapping `y₀ ↔ y₃`, `y₁ ↔ y₂`, fixing `w₁₂`). -/
def TopB0Data.rev [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (d : TopB0Data Q) : TopB0Data (revDirPoly Q) where
  hyp := topB0Hyp_revDirPoly d.hyp
  Bhat := rename revNonTop d.Bhat
  hBeq := by
    rw [topBSub_revDirPoly' Q, d.hBeq, map_mul, map_mul, rename_X, rename_X,
      revNonTop_w3Sub_0, revNonTop_w3Sub_3]; ring
  hBhat_ne := fun h0 ↦
    d.hBhat_ne (rename_injective revNonTop revNonTop_injective (h0.trans (map_zero _).symm))
  hnot0 := fun hm ↦ by
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename revNonTop d.Bhat hm)
    exact d.hnot3 ((revNonTop_injective (heq.trans revNonTop_w3Sub_3.symm)) ▸ hu)
  hnot3 := fun hm ↦ by
    obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename revNonTop d.Bhat hm)
    exact d.hnot0 ((revNonTop_injective (heq.trans revNonTop_w3Sub_0.symm)) ▸ hu)
  hBhat_deg := fun v ↦ by
    have hinv : revNonTop (revNonTop v) = v := revNonTop_involutive v
    rw [← hinv, degreeOf_rename_of_injective revNonTop_injective]; exact d.hBhat_deg (revNonTop v)
  hBhat_s1 := by
    rw [rename_rename]
    have hc : s1Collapse4 ∘ revNonTop = (revNonTop ∘ s1c3Swap) ∘ s1c3 := funext s1Collapse4_revNonTop
    rw [hc, ← rename_rename, d.hBhat_s1c3, map_zero]
  hBhat_s1c3 := by
    rw [rename_rename]
    have hc : s1c3 ∘ revNonTop = (s1c3Swap ∘ revNonTop) ∘ s1Collapse4 :=
      funext (show ∀ v : NonTop4, s1c3 (revNonTop v) = s1c3Swap (revNonTop (s1Collapse4 v)) by decide)
    rw [hc, ← rename_rename, d.hBhat_s1, map_zero]
  hBhat_wLow := by
    rw [rename_rename]
    have hc : wLowCollapse ∘ revNonTop = wLowCollapse := funext (show ∀ v : NonTop4, wLowCollapse (revNonTop v) = wLowCollapse v by decide)
    rw [hc, d.hBhat_wLow]
  hA_y0_ne := fun h0 ↦ by
    rw [topASub_revDirPoly' d.hyp.cand.multiAffine, evalZeroVar_rename_revNonTop, revNonTop_w3Sub_0] at h0
    exact d.hA_y3_ne (rename_injective revNonTop revNonTop_injective (h0.trans (map_zero _).symm))
  hA_y3_ne := fun h0 ↦ by
    rw [topASub_revDirPoly' d.hyp.cand.multiAffine, evalZeroVar_rename_revNonTop, revNonTop_w3Sub_3] at h0
    exact d.hA_y0_ne (rename_injective revNonTop revNonTop_injective (h0.trans (map_zero _).symm))
  hBhat_y1_ne := fun h0 ↦ by
    rw [evalZeroVar_rename_revNonTop, revNonTop_w3Sub_1] at h0
    exact d.hBhat_y2_ne (rename_injective revNonTop revNonTop_injective (h0.trans (map_zero _).symm))
  hBhat_y2_ne := fun h0 ↦ by
    rw [evalZeroVar_rename_revNonTop, revNonTop_w3Sub_2] at h0
    exact d.hBhat_y1_ne (rename_injective revNonTop revNonTop_injective (h0.trans (map_zero _).symm))

/-- Shorthand for the 5-cube coordinate `w₁₂` and the key initial vertices `a01, a04, a14, a34, u_v, b5`. -/
def w12Sub : NonTop4 := w2Sub 1 2 (by decide)
def a01V : InitialVertex 4 := edgeY5 0 1 (by decide)
def a04V : InitialVertex 4 := edgeY5 0 4 (by decide)
def a14V : InitialVertex 4 := edgeY5 1 4 (by decide)
def a34V : InitialVertex 4 := edgeY5 3 4 (by decide)
def u5V : InitialVertex 4 := lowerInitSub 0 w12Sub
def b5V : InitialVertex 4 := lowerInitSub 0 bSub

theorem revNonTop_w12Sub : revNonTop w12Sub = w12Sub := by decide

private theorem upperInitMap_01_ne_04_14_u5 :
    ∀ (k : Fin 5), (k = 0 ∨ k = 1) → ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → x ≠ w12Sub →
      upperInitMap k x ≠ a04V ∧ upperInitMap k x ≠ a14V ∧ upperInitMap k x ≠ u5V := by decide

private theorem upperInitMap_2_eq_a04V_iff :
    ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → upperInitMap 2 x = a04V → x = w12Sub := by decide

private theorem upperInitMap_0_eq_a14V_iff :
    ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → upperInitMap 0 x = a14V → x = w12Sub := by decide

private theorem upperInitMap_1_bit1 :
    ∀ x : NonTop4, Cube.weight x.1 ≤ 2 → (upperInitMap 1 x).1 1 = true := by decide

private theorem lowerInitSub_2_eq_edgeY5 (r : Fin 5) (hr : r = 0 ∨ r = 1) :
    ∀ u : NonTop4, lowerInitSub 2 u = edgeY5 r 2 (by rcases hr with rfl | rfl <;> decide) ↔
      u = upSlot 2 r := by
  rcases hr with rfl | rfl <;> decide

private theorem lowerInitSub_3_eq_edgeY5 (r : Fin 5) (hr : r = 0 ∨ r = 1) :
    ∀ u : NonTop4, lowerInitSub 3 u = edgeY5 r 3 (by rcases hr with rfl | rfl <;> decide) ↔
      u = upSlot 3 r := by
  rcases hr with rfl | rfl <;> decide

private theorem edgeY5_01_23_ne_S0 (r : Fin 5) (hr : r = 0 ∨ r = 1) :
    (edgeY5 r 2 (by rcases hr with rfl | rfl <;> decide) ≠ a04V ∧
     edgeY5 r 2 (by rcases hr with rfl | rfl <;> decide) ≠ a14V ∧
     edgeY5 r 2 (by rcases hr with rfl | rfl <;> decide) ≠ u5V) ∧
    (edgeY5 r 3 (by rcases hr with rfl | rfl <;> decide) ≠ a04V ∧
     edgeY5 r 3 (by rcases hr with rfl | rfl <;> decide) ≠ a14V ∧
     edgeY5 r 3 (by rcases hr with rfl | rfl <;> decide) ≠ u5V) := by
  rcases hr with rfl | rfl <;> decide

/-- Exact formulas for `lowerZ Q id a m` (`m = 0, 1, 2, 3, 4`) under `TopB0Data Q`. -/
theorem lowerZ_eq_4_0 [Infinite K] {Q : MvPolynomial (Vertex 4) K} (d : TopB0Data Q) (a : InitialData 4 K) :
    lowerZ Q id a 0 = -(a a01V * a a04V * eval (a ∘ lowerInitSub 0) d.Bhat) / eval (a ∘ lowerInitSub 0) (topASub Q) ∧
    lowerZ Q id a 1 = -(a a01V * a a14V * eval (a ∘ lowerInitSub 1) d.Bhat) / eval (a ∘ lowerInitSub 1) (topASub Q) ∧
    lowerZ Q id a 2 = -(a (edgeY5 0 2 (by decide)) * a (edgeY5 2 4 (by decide)) * eval (a ∘ lowerInitSub 2) d.Bhat) / eval (a ∘ lowerInitSub 2) (topASub Q) ∧
    lowerZ Q id a 3 = -(a (edgeY5 0 3 (by decide)) * a (edgeY5 3 4 (by decide)) * eval (a ∘ lowerInitSub 3) d.Bhat) / eval (a ∘ lowerInitSub 3) (topASub Q) ∧
    lowerZ Q id a 4 = -(a a04V * a a34V * eval (a ∘ lowerInitSub 4) d.Bhat) / eval (a ∘ lowerInitSub 4) (topASub Q) := by
  have hMA := d.hyp.cand.multiAffine
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  · rw [lowerZ_id_eq hMA, d.hBeq, map_mul, map_mul, eval_X, eval_X, Function.comp_apply, Function.comp_apply]
    congr 2; congr 1; congr 1 <;> (congr 1; decide)

/-- Exact identity `(4.1)` from `(U_0, U_1)` (cancelling `z_4` and `-a01`). -/
theorem cross_U0_U1_4_1 [Infinite K] {Q : MvPolynomial (Vertex 4) K} (d : TopB0Data Q) (a : InitialData 4 K)
    (hA : ∀ m : Fin 5, eval (a ∘ lowerInitSub m) (topASub Q) ≠ 0)
    (ha01 : a a01V ≠ 0) (hz4 : lowerZ Q id a 4 ≠ 0) :
    a a04V * eval (upperProf Q a 0) (topASub Q) * eval (a ∘ lowerInitSub 0) d.Bhat *
        eval (upperProf Q a 1) d.Bhat * eval (a ∘ lowerInitSub 1) (topASub Q) =
      a a14V * eval (upperProf Q a 1) (topASub Q) * eval (a ∘ lowerInitSub 1) d.Bhat *
        eval (upperProf Q a 0) d.Bhat * eval (a ∘ lowerInitSub 0) (topASub Q) := by
  have hMA := d.hyp.cand.multiAffine
  have hA' : ∀ m : Fin 5, eval a (lowerA4 (polyFn Q) m) ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA, eval_rename]; exact hA m
  have hcross := cross_upperProf d.hyp.cand a 0 1 hA'
  have hB0 : eval (upperProf Q a 0) (topBSub Q) =
      lowerZ Q id a 1 * lowerZ Q id a 4 * eval (upperProf Q a 0) d.Bhat := by
    rw [d.hBeq, map_mul, map_mul, eval_X, eval_X,
      show w3Sub 0 = upSlot 0 1 by decide, show w3Sub 3 = upSlot 0 4 by decide,
      upperProf_upSlot Q a (by decide), upperProf_upSlot Q a (by decide)]
  have hB1 : eval (upperProf Q a 1) (topBSub Q) =
      lowerZ Q id a 0 * lowerZ Q id a 4 * eval (upperProf Q a 1) d.Bhat := by
    rw [d.hBeq, map_mul, map_mul, eval_X, eval_X,
      show w3Sub 0 = upSlot 1 0 by decide, show w3Sub 3 = upSlot 1 4 by decide,
      upperProf_upSlot Q a (by decide), upperProf_upSlot Q a (by decide)]
  rw [hB0, hB1] at hcross
  have hcz : lowerZ Q id a 1 * eval (upperProf Q a 0) d.Bhat * eval (upperProf Q a 1) (topASub Q) =
      lowerZ Q id a 0 * eval (upperProf Q a 1) d.Bhat * eval (upperProf Q a 0) (topASub Q) :=
    mul_left_cancel₀ hz4 (by linear_combination hcross)
  have hz := lowerZ_eq_4_0 d a
  rw [hz.1, hz.2.1] at hcz
  have hmul := congrArg (· * (eval (a ∘ lowerInitSub 0) (topASub Q) * eval (a ∘ lowerInitSub 1) (topASub Q))) hcz
  have hL : -(a a01V * a a14V * eval (a ∘ lowerInitSub 1) d.Bhat) / eval (a ∘ lowerInitSub 1) (topASub Q) *
        eval (upperProf Q a 0) d.Bhat * eval (upperProf Q a 1) (topASub Q) *
        (eval (a ∘ lowerInitSub 0) (topASub Q) * eval (a ∘ lowerInitSub 1) (topASub Q)) =
      -a a01V * (a a14V * eval (upperProf Q a 1) (topASub Q) * eval (a ∘ lowerInitSub 1) d.Bhat *
        eval (upperProf Q a 0) d.Bhat * eval (a ∘ lowerInitSub 0) (topASub Q)) := by
    field_simp [hA 1]
  have hR : -(a a01V * a a04V * eval (a ∘ lowerInitSub 0) d.Bhat) / eval (a ∘ lowerInitSub 0) (topASub Q) *
        eval (upperProf Q a 1) d.Bhat * eval (upperProf Q a 0) (topASub Q) *
        (eval (a ∘ lowerInitSub 0) (topASub Q) * eval (a ∘ lowerInitSub 1) (topASub Q)) =
      -a a01V * (a a04V * eval (upperProf Q a 0) (topASub Q) * eval (a ∘ lowerInitSub 0) d.Bhat *
        eval (upperProf Q a 1) d.Bhat * eval (a ∘ lowerInitSub 1) (topASub Q)) := by
    field_simp [hA 0]
  rw [hL, hR] at hmul
  exact (mul_left_cancel₀ (neg_ne_zero.mpr ha01) hmul).symm

/-- Exact identity `(4.2)` from `(U_1, U_2)` (cancelling `z_0 z_4`). -/
theorem cross_U1_U2_4_2 [Infinite K] {Q : MvPolynomial (Vertex 4) K} (d : TopB0Data Q) (a : InitialData 4 K)
    (hA : ∀ m : Fin 5, eval (a ∘ lowerInitSub m) (topASub Q) ≠ 0)
    (hz0 : lowerZ Q id a 0 ≠ 0) (hz4 : lowerZ Q id a 4 ≠ 0) :
    eval (upperProf Q a 1) d.Bhat * eval (upperProf Q a 2) (topASub Q) =
      eval (upperProf Q a 2) d.Bhat * eval (upperProf Q a 1) (topASub Q) := by
  have hMA := d.hyp.cand.multiAffine
  have hA' : ∀ m : Fin 5, eval a (lowerA4 (polyFn Q) m) ≠ 0 := fun m ↦ by
    rw [lowerA4_eq_rename_topASub hMA, eval_rename]; exact hA m
  have hcross := cross_upperProf d.hyp.cand a 1 2 hA'
  have hB1 : eval (upperProf Q a 1) (topBSub Q) =
      lowerZ Q id a 0 * lowerZ Q id a 4 * eval (upperProf Q a 1) d.Bhat := by
    rw [d.hBeq, map_mul, map_mul, eval_X, eval_X,
      show w3Sub 0 = upSlot 1 0 by decide, show w3Sub 3 = upSlot 1 4 by decide,
      upperProf_upSlot Q a (by decide), upperProf_upSlot Q a (by decide)]
  have hB2 : eval (upperProf Q a 2) (topBSub Q) =
      lowerZ Q id a 0 * lowerZ Q id a 4 * eval (upperProf Q a 2) d.Bhat := by
    rw [d.hBeq, map_mul, map_mul, eval_X, eval_X,
      show w3Sub 0 = upSlot 2 0 by decide, show w3Sub 3 = upSlot 2 4 by decide,
      upperProf_upSlot Q a (by decide), upperProf_upSlot Q a (by decide)]
  rw [hB1, hB2] at hcross
  exact mul_left_cancel₀ (mul_ne_zero hz0 hz4) (by linear_combination hcross)

/-- **Shared Zariski-Density Sweeper on `V₁₂` (`r ∈ {0, 1}`):**
If `F : MvPolynomial NonTop4 K` is multiaffine and independent of `{w₁₂, y₀, y₃}`, and
`eval (upperProf Q a r) F = 0` for all `a` outside a nonzero polynomial guard `G` (even on any
coordinate subspace setting a subset of `{a04V, a14V, u5V}` to `0`, as long as `G` does not
vanish on that subspace!), then `F = 0`! -/
theorem eq_zero_of_eval_upperProf_zero_V12 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (d : TopB0Data Q) {r : Fin 5} (hr : r = 0 ∨ r = 1)
    {F : MvPolynomial NonTop4 K} (hFdeg : ∀ u : NonTop4, F.degreeOf u ≤ 1)
    (hF_w12 : w12Sub ∉ F.vars) (hF_y0 : w3Sub 0 ∉ F.vars) (hF_y3 : w3Sub 3 ∉ F.vars)
    {S₀ : Finset (InitialVertex 4)} (hS₀ : ∀ w ∈ S₀, w = a04V ∨ w = a14V ∨ w = u5V)
    {G : MvPolynomial (InitialVertex 4) K}
    (hG_ne : ∃ a : InitialData 4 K, (∀ w ∈ S₀, a w = 0) ∧ eval a G ≠ 0)
    (hvan : ∀ a : InitialData 4 K, (∀ w ∈ S₀, a w = 0) → eval a G ≠ 0 →
      eval (upperProf Q a r) F = 0) :
    F = 0 := by
  classical
  have hMA := d.hyp.cand.multiAffine
  -- Map `zeroS : InitialData 4 K → InitialData 4 K` zeroing out `S₀`:
  let zeroS : InitialData 4 K → InitialData 4 K := fun a w ↦ if w ∈ S₀ then 0 else a w
  -- Every `w ∈ S₀` is absent from `L_2'` and `L_3'`, and distinct from `edgeY5 r 2`, `edgeY5 r 3`,
  -- and from `upperInitMap r u` for all `u ∈ V4_le2 \ {w12Sub}`!
  have hS0_not_L23 (k : Fin 5) (hk : k = 2 ∨ k = 3) (v : NonTop4) : lowerInitSub k v ∉ S₀ := fun hm ↦ by
    have hbit : (lowerInitSub k v).1 k = false := by simp [lowerInitSub, lowerInit_val_self]
    have htr : (lowerInitSub k v).1 k = true := by
      rcases hS₀ _ hm with h1 | h1 | h1 <;> rcases hk with rfl | rfl <;> (rw [h1]; decide)
    rw [hbit] at htr; exact Bool.false_ne_true htr
  have hS0_not_e2 : edgeY5 r 2 (by rcases hr with rfl | rfl <;> decide) ∉ S₀ := fun hm ↦ by
    have hne := (edgeY5_01_23_ne_S0 r hr).1
    rcases hS₀ _ hm with h1 | h1 | h1
    · exact hne.1 h1
    · exact hne.2.1 h1
    · exact hne.2.2 h1
  have hS0_not_e3 : edgeY5 r 3 (by rcases hr with rfl | rfl <;> decide) ∉ S₀ := fun hm ↦ by
    have hne := (edgeY5_01_23_ne_S0 r hr).2
    rcases hS₀ _ hm with h1 | h1 | h1
    · exact hne.1 h1
    · exact hne.2.1 h1
    · exact hne.2.2 h1
  have hS0_not_Ur (u : NonTop4) (hw : Cube.weight u.1 ≤ 2) (hu12 : u ≠ w12Sub) :
      upperInitMap r u ∉ S₀ := fun hm ↦ by
    have h1 := upperInitMap_01_ne_04_14_u5 r hr u hw hu12
    rcases hS₀ _ hm with h2 | h2 | h2
    · exact h1.1 h2
    · exact h1.2.1 h2
    · exact h1.2.2 h2
  -- Polynomial `G₀ := aeval (fun w ↦ if w ∈ S₀ then 0 else X w) G` is nonzero!
  let G₀ : MvPolynomial (InitialVertex 4) K := aeval (fun w ↦ if w ∈ S₀ then 0 else X w) G
  have hev_G0 (a : InitialData 4 K) : eval a G₀ = eval (zeroS a) G := by
    unfold G₀; rw [eval_aeval_eq]; congr 2; funext w
    dsimp only [zeroS]; split_ifs <;> simp
  have hG0_ne : G₀ ≠ 0 := by
    obtain ⟨a₀, ha₀, hGa₀⟩ := hG_ne
    intro h0; have := congrArg (MvPolynomial.eval a₀) h0
    rw [map_zero, hev_G0] at this
    have hz_eq : zeroS a₀ = a₀ := funext fun w ↦ by dsimp only [zeroS]; split_ifs with hw; exact (ha₀ w hw).symm; rfl
    rw [hz_eq] at this; exact hGa₀ this
  -- On `eval a G₀ ≠ 0`, `eval (upperProf Q (zeroS a) r) F = 0`!
  -- Now peel `z_2 = y₁` via `edgeY5 r 2` and `z_3 = y₂` via `edgeY5 r 3` using `peel_mobius_slot`!
  have hup2 : upSlot r 2 = w3Sub 1 := by rcases hr with rfl | rfl <;> decide
  have hup3 : upSlot r 3 = w3Sub 2 := by rcases hr with rfl | rfl <;> decide
  have hr2 : (2 : Fin 5) ≠ r := by rcases hr with rfl | rfl <;> decide
  have hr3 : (3 : Fin 5) ≠ r := by rcases hr with rfl | rfl <;> decide
  have hW_ne (k : Fin 5) (hkr : k ≠ r) :
      rename (id ∘ lowerInitSub k) (wronskianSub Q (upSlot k r)) ≠ 0 := fun h0 ↦
    wronskianSub_ne_zero_of_topB0 d.hyp (upSlot k r)
      (rename_injective _ (lowerInitSub_injective k) (h0.trans (map_zero _).symm))
  have hG1_van : ∃ G₁ : MvPolynomial (InitialVertex 4) K, G₁ ≠ 0 ∧
      ∀ a : InitialData 4 K, eval a G₁ ≠ 0 → ∀ z₁ : K,
        eval (update (upperProf Q (zeroS a) r) (w3Sub 1) z₁) F = 0 := by
    have hpeel := peel_mobius_slot (α := Unit) (φ := id) (k := 2)
      (e := edgeY5 r 2 hr2.symm) (s := upSlot 2 r) (u_slot := w3Sub 1) (Target := F) (G := G₀) hMA
      (lowerInitSub_2_eq_edgeY5 r hr) (hW_ne 2 hr2) hG0_ne
      (fun _ a ↦ upperProf Q (zeroS a) r)
      (fun _ a t _ ↦ by
        have harg : zeroS (update a (edgeY5 r 2 hr2.symm) t) = update (zeroS a) (edgeY5 r 2 hr2.symm) t := by
          funext w; dsimp only [zeroS]
          by_cases hw : w = edgeY5 r 2 hr2.symm
          · subst hw; rw [if_neg hS0_not_e2, update_self, update_self]
          · rw [update_of_ne hw, update_of_ne hw]
        have hL2 : update (zeroS a) (edgeY5 r 2 hr2.symm) t ∘ lowerInitSub 2 =
            update a (edgeY5 r 2 hr2.symm) t ∘ lowerInitSub 2 := by
          funext v; dsimp only [Function.comp_apply, zeroS]
          by_cases hv : lowerInitSub 2 v = edgeY5 r 2 hr2.symm
          · rw [hv, update_self, update_self]
          · rw [update_of_ne hv, update_of_ne hv, if_neg (hS0_not_L23 2 (Or.inl rfl) v)]
        rw [harg, upperProf_update_edgeY5 hMA hr2 (zeroS a) t, hup2, Function.comp_id,
          lowerZ_id_eq hMA, lowerZ_id_eq hMA, hL2])
      (fun a ha _ ↦ hvan (zeroS a) (fun w hw ↦ by simp [zeroS, hw]) (by rwa [← hev_G0]))
    obtain ⟨G₁, hG₁_ne, hG₁⟩ := hpeel
    exact ⟨G₁, hG₁_ne, fun a ha z₁ ↦ hG₁ a ha () z₁⟩
  obtain ⟨G₁, hG₁_ne, hG₁⟩ := hG1_van
  have hG2_van : ∃ G₂ : MvPolynomial (InitialVertex 4) K, G₂ ≠ 0 ∧
      ∀ a : InitialData 4 K, eval a G₂ ≠ 0 → ∀ z₁ z₂ : K,
        eval (update (update (upperProf Q (zeroS a) r) (w3Sub 1) z₁) (w3Sub 2) z₂) F = 0 := by
    have hpeel := peel_mobius_slot (α := K) (φ := id) (k := 3)
      (e := edgeY5 r 3 hr3.symm) (s := upSlot 3 r) (u_slot := w3Sub 2) (Target := F) (G := G₁) hMA
      (lowerInitSub_3_eq_edgeY5 r hr) (hW_ne 3 hr3) hG₁_ne
      (fun z₁ a ↦ update (upperProf Q (zeroS a) r) (w3Sub 1) z₁)
      (fun z₁ a t _ ↦ by
        have harg : zeroS (update a (edgeY5 r 3 hr3.symm) t) = update (zeroS a) (edgeY5 r 3 hr3.symm) t := by
          funext w; dsimp only [zeroS]
          by_cases hw : w = edgeY5 r 3 hr3.symm
          · subst hw; rw [if_neg hS0_not_e3, update_self, update_self]
          · rw [update_of_ne hw, update_of_ne hw]
        have hL3 : update (zeroS a) (edgeY5 r 3 hr3.symm) t ∘ lowerInitSub 3 =
            update a (edgeY5 r 3 hr3.symm) t ∘ lowerInitSub 3 := by
          funext v; dsimp only [Function.comp_apply, zeroS]
          by_cases hv : lowerInitSub 3 v = edgeY5 r 3 hr3.symm
          · rw [hv, update_self, update_self]
          · rw [update_of_ne hv, update_of_ne hv, if_neg (hS0_not_L23 3 (Or.inr rfl) v)]
        rw [harg, upperProf_update_edgeY5 hMA hr3 (zeroS a) t, hup3,
          Function.update_comm (by decide : w3Sub 2 ≠ w3Sub 1), Function.comp_id,
          lowerZ_id_eq hMA, lowerZ_id_eq hMA, hL3])
      (fun a ha z₁ ↦ hG₁ a ha z₁)
    obtain ⟨G₂, hG₂_ne, hG₂⟩ := hpeel
    exact ⟨G₂, hG₂_ne, fun a ha z₁ z₂ ↦ hG₂ a ha z₁ z₂⟩
  obtain ⟨G₂, hG₂_ne, hG₂⟩ := hG2_van
  -- Now for EVERY `z : Fin 4 → K`, `eval (a ∘ upperInitMap r) (evalW3 z F) = 0` whenever `eval a G₂ ≠ 0`,
  -- because `F` is independent of `{w₁₂, y₀, y₃}`!
  refine zero_dvd_iff.mp (dvd_of_dvd_evalW3_forall hFdeg fun z ↦ zero_dvd_iff.mpr ?_)
  have hren0 : rename (upperInitMap r) (evalW3 z F) = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG₂_ne fun a ha ↦ ?_
    rw [eval_rename, eval_evalW3]
    have h1 := hG₂ a ha (z 1) (z 2)
    have heq : eval (updW3 (a ∘ upperInitMap r) z) F =
        eval (update (update (upperProf Q (zeroS a) r) (w3Sub 1) (z 1)) (w3Sub 2) (z 2)) F := by
      refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      by_cases hw : Cube.weight u.1 ≤ 2
      · have hne1 : u ≠ w3Sub 1 := fun h ↦ by subst h; revert hw; decide
        have hne2 : u ≠ w3Sub 2 := fun h ↦ by subst h; revert hw; decide
        have hne12 : u ≠ w12Sub := fun h ↦ hF_w12 (h ▸ hu)
        rw [updW3_of_le2 _ _ u hw, update_of_ne hne2, update_of_ne hne1]
        have hlt := upperInitMap_weight_lt4 r u hw
        rw [upperProf_of_lt _ _ _ _ hlt, Function.comp_apply, upperInitMap_val_of_le2 r u hw]
        dsimp only [zeroS]
        rw [if_neg (by rw [← upperInitMap_val_of_le2 r u hw]; exact hS0_not_Ur u hw hne12)]
      · have hw3 : Cube.weight u.1 = 3 := by
          have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
        have hmem := (show ∀ v : NonTop4, Cube.weight v.1 = 3 →
          v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
        rcases hmem with rfl | rfl | rfl | rfl
        · exact absurd hu hF_y0
        · simp [updW3, (by decide : ∀ x y : Fin 4, x ≠ y → w3Sub x ≠ w3Sub y)]
        · simp [updW3, (by decide : ∀ x y : Fin 4, x ≠ y → w3Sub x ≠ w3Sub y)]
        · exact absurd hu hF_y3
    rw [heq]; exact h1
  let S := {u : NonTop4 // u ∈ (evalW3 z F).vars}
  obtain ⟨F', hF'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := evalW3 z F)
    (fun u hu ↦ ⟨⟨u, hu⟩, rfl⟩)
  have hinjS : Injective (fun u : S ↦ upperInitMap r u.1) := fun a b hab ↦
    Subtype.ext (upperInitMap_inj_on_le2 r a.1 b.1
      (vars_evalW3_le2 z F a.1 a.2) (vars_evalW3_le2 z F b.1 b.2) hab)
  rw [← hF', rename_rename] at hren0
  rw [← hF', rename_injective _ hinjS (hren0.trans (map_zero _).symm), map_zero]

set_option maxHeartbeats 800000 in
/-- **Shared `b₅`-Freezing Lemma (reused by Case 4A Branch 1, Case 4B-2 `λ = 0`, Case 4C 4.4a):**
If multiaffine `F, G : MvPolynomial NonTop4 K` (`G ≠ 0`) depend ONLY on
`S₈ = {b, w₀, w₃, w₀₃, w₁, w₀₁, w₁₃, y₂}` (i.e. independent of `{w₁₂, y₀, y₃, w₂₃, w₀₂, w₂, y₁}`),
and `eval (upperProf Q a 1) F * eval (upperProf Q a 2) G = eval (upperProf Q a 2) F * eval (upperProf Q a 1) G`
on a Zariski-open subset of `a : InitialData 4 K` (optionally on `{a a04V = 0}`!), then for every
`v ∈ {bSub, w1Sub 0, w1Sub 3, w2Sub 0 3 _}`, `F * pderiv v G = G * pderiv v F`! -/
theorem indep_b_w0_w3_w03_of_U1_U2_ratio_eq [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (d : TopB0Data Q) {F G : MvPolynomial NonTop4 K}
    (hFdeg : ∀ u : NonTop4, F.degreeOf u ≤ 1) (hGdeg : ∀ u : NonTop4, G.degreeOf u ≤ 1)
    (hF_S8 : ∀ u ∈ F.vars, u = bSub ∨ u = w1Sub 0 ∨ u = w1Sub 3 ∨ u = w2Sub 0 3 (by decide) ∨
      u = w1Sub 1 ∨ u = w2Sub 0 1 (by decide) ∨ u = w2Sub 1 3 (by decide) ∨ u = w3Sub 2)
    (hG_S8 : ∀ u ∈ G.vars, u = bSub ∨ u = w1Sub 0 ∨ u = w1Sub 3 ∨ u = w2Sub 0 3 (by decide) ∨
      u = w1Sub 1 ∨ u = w2Sub 0 1 (by decide) ∨ u = w2Sub 1 3 (by decide) ∨ u = w3Sub 2)
    {H : MvPolynomial (InitialVertex 4) K}
    (hH_ne : ∃ a : InitialData 4 K, a a04V = 0 ∧ eval a H ≠ 0)
    (hvan : ∀ a : InitialData 4 K, a a04V = 0 → eval a H ≠ 0 →
      eval (upperProf Q a 1) F * eval (upperProf Q a 2) G =
        eval (upperProf Q a 2) F * eval (upperProf Q a 1) G)
    {v : NonTop4} (hv : v = bSub ∨ v = w1Sub 0 ∨ v = w1Sub 3 ∨ v = w2Sub 0 3 (by decide)) :
    F * pderiv v G = G * pderiv v F := by
  classical
  have hMA := d.hyp.cand.multiAffine
  let ev : InitialVertex 4 := upperInitMap 2 v
  have hv_le2 : Cube.weight v.1 ≤ 2 := by rcases hv with rfl | rfl | rfl | rfl <;> decide
  have hev_ne_a04 : ev ≠ a04V := by rcases hv with rfl | rfl | rfl | rfl <;> decide
  have hb5_ne_a04 : b5V ≠ a04V := by decide
  have hev_ne_b5 : ev ≠ b5V := by rcases hv with rfl | rfl | rfl | rfl <;> decide
  have hb5_L3 : lowerInitSub 3 bSub = b5V := by decide
  have hev_not_bit1 : ev.1 1 = false := by rcases hv with rfl | rfl | rfl | rfl <;> decide
  have hb5_not_bit1 : b5V.1 1 = false := by decide
  have hb5_not_bit2 : b5V.1 2 = false := by decide
  -- Define `H0 := evalZeroVar a04V H` (nonzero!):
  have hH0_ne : evalZeroVar a04V H ≠ 0 := by
    obtain ⟨a₀, ha₀, hHa₀⟩ := hH_ne
    intro h0; have := congrArg (MvPolynomial.eval a₀) h0
    have hupd : update a₀ a04V 0 = a₀ := by rw [← ha₀, update_eq_self]
    rw [map_zero, eval_evalZeroVar, hupd] at this; exact hHa₀ this
  -- Also require `A(L_3') ≠ 0`, `W_{bSub}(L_3') ≠ 0`, `G(U_1') ≠ 0`? Wait: we don't even need `G(U_1') ≠ 0`!
  -- Actually `F * pderiv v G - G * pderiv v F` is linear in `z_3`? No, quadratic in `z_3`!
  -- Better: show `eval (upperProf Q (update a a04V 0) 1) G * eval (upperProf Q (update a a04V 0) 2) (F * pderiv v G - G * pderiv v F) = 0`!
  -- Wait: if `G = 0`, the claim `F * pderiv v G = G * pderiv v F` is `0 = 0` trivially!
  by_cases hG0 : G = 0
  · rw [hG0, map_zero, mul_zero, zero_mul]
  -- Now `G ≠ 0`. Show `eval (upperProf Q a 1) G` is NOT identically zero on `{a04V = 0}`:
  have hG_not_zero : ∃ a : InitialData 4 K, a a04V = 0 ∧ eval (upperProf Q a 1) G ≠ 0 := by
    by_contra hall; push Not at hall
    apply hG0
    refine eq_zero_of_eval_upperProf_zero_V12 d (r := 1) (Or.inr rfl) hGdeg
      (fun hm ↦ by rcases hG_S8 _ hm with h | h | h | h | h | h | h | h <;> revert h <;> decide)
      (fun hm ↦ by rcases hG_S8 _ hm with h | h | h | h | h | h | h | h <;> revert h <;> decide)
      (fun hm ↦ by rcases hG_S8 _ hm with h | h | h | h | h | h | h | h <;> revert h <;> decide)
      (S₀ := {a04V}) (fun w hw ↦ Or.inl (Finset.mem_singleton.mp hw))
      (G := (1 : MvPolynomial (InitialVertex 4) K)) ⟨0, by simp, by simp⟩
      fun a ha _ ↦ hall a (ha a04V (Finset.mem_singleton_self _))
  -- In `L_3'`, expand `A(L_3') = A₀ + X b₅ * A₁`, `B(L_3') = B₀ + X b₅ * B₁`:
  set A₀ := evalZeroVar bSub (topASub Q)
  set A₁ := pderiv bSub (topASub Q)
  set B₀ := evalZeroVar bSub (topBSub Q)
  set B₁ := pderiv bSub (topBSub Q)
  have hA_b : topASub Q = X bSub * A₁ + A₀ := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA bSub)
  have hB_b : topBSub Q = X bSub * B₁ + B₀ := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA bSub)
  have hWb_eq : wronskianSub Q bSub = A₁ * B₀ - B₁ * A₀ := by
    rw [wronskianSub, hA_b, hB_b]
    have hpdA : pderiv bSub (X bSub * A₁ + A₀) = A₁ := by
      rw [map_add, pderiv_mul', pderiv_X_self, mul_one,
        MvPolynomial.pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA bSub)),
        MvPolynomial.pderiv_eq_zero_of_notMem_vars (notMem_vars_evalZeroVar bSub _), mul_zero, zero_add, add_zero]
    have hpdB : pderiv bSub (X bSub * B₁ + B₀) = B₁ := by
      rw [map_add, pderiv_mul', pderiv_X_self, mul_one,
        MvPolynomial.pderiv_eq_zero_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA bSub)),
        MvPolynomial.pderiv_eq_zero_of_notMem_vars (notMem_vars_evalZeroVar bSub _), mul_zero, zero_add, add_zero]
    rw [hpdA, hpdB]; ring
  -- Look at the cleared rational polynomial `P_big` in `a` (`a a04V = 0`):
  -- For a generic `a` with `a a04V = 0`, set `z₃⁰ := lowerZ Q id a 3`.
  -- As `t` varies, set `a'(t) := update (update a ev t) b5V (s t)` where
  -- `s(t) := -(B₀(t) + z₃⁰ A₀(t)) / (B₁(t) + z₃⁰ A₁(t))`!
  -- Notice `eval (a'(t)) H` is a rational function of `t` with denominator `(B₁(t) + z₃⁰ A₁(t))^N`!
  -- Even simpler: let `D_t(t) := B₁(L_3', t) + z₃⁰ A₁(L_3', t)` and `N_t(t) := -(B₀(L_3', t) + z₃⁰ A₀(L_3', t))`!
  -- At `t = a ev`:
  -- `D_t(a ev) = B₁(a) + z₃⁰ A₁(a) = (B₁ A - A₁ B) / A = (B₁ A₀ - A₁ B₀) / A = -W_b(L_3')(a) / A(L_3')(a) ≠ 0`!!
  -- AND `s(a ev) = -(B₀ A - A₀ B) / (B₁ A - A₁ B) = a b5V`!!
  -- WHOA!! SO AT `t = a ev`, `a'(a ev) = a` EXACTLY!!
  -- Therefore the cleared numerator of `H(a'(t))` is NONZERO at `t = a ev` (whenever `H(a) ≠ 0` and `W_b(L_3')(a) ≠ 0` and `A(L_3')(a) ≠ 0`)!
  -- Hence for ALL but finitely many `t : K`, BOTH `D_t(t) ≠ 0`, `W_b(L_3', t) ≠ 0`, AND `H(a'(t)) ≠ 0`,
  -- so `a'(t)` satisfies `hvan` AND has `lowerZ Q id (a'(t)) 3 = z₃⁰` AND `upperProf Q (a'(t)) 1 = upperProf Q a 1` (on `S₈`)
  -- AND `upperProf Q (a'(t)) 2 = update (upperProf Q a 2) v t` (on `S₈`)!!
  have hL3_not_a04 : ∀ u : NonTop4, lowerInitSub 3 u ≠ a04V := fun u heq ↦ by
    have h3 := congrArg (fun x : InitialVertex 4 ↦ x.1 3) heq
    have h1 : (lowerInitSub 3 u).1 3 = false := by simp [lowerInitSub, lowerInit_val_self]
    have h2 : a04V.1 3 = true := by decide
    rw [h1, h2] at h3; exact Bool.false_ne_true h3
  have hAL3_ne : evalZeroVar a04V (rename (lowerInitSub 3) (topASub Q)) ≠ 0 := by
    have hnot : a04V ∉ (rename (lowerInitSub 3) (topASub Q)).vars := fun hm ↦ by
      obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 3) _ hm)
      exact hL3_not_a04 u heq
    rw [evalZeroVar_eq_self_of_notMem_vars hnot]
    exact fun h0 ↦ (coprime_topABSub_of_topB0 d.hyp).1
      (rename_injective _ (lowerInitSub_injective 3) (h0.trans (map_zero _).symm))
  have hWL3_ne : evalZeroVar a04V (rename (lowerInitSub 3) (wronskianSub Q bSub)) ≠ 0 := by
    have hnot : a04V ∉ (rename (lowerInitSub 3) (wronskianSub Q bSub)).vars := fun hm ↦ by
      obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 3) _ hm)
      exact hL3_not_a04 u heq
    rw [evalZeroVar_eq_self_of_notMem_vars hnot]
    exact fun h0 ↦ wronskianSub_ne_zero_of_topB0 d.hyp bSub
      (rename_injective _ (lowerInitSub_injective 3) (h0.trans (map_zero _).symm))
  let BigGuard : MvPolynomial (InitialVertex 4) K :=
    evalZeroVar a04V H * evalZeroVar a04V (rename (lowerInitSub 3) (topASub Q)) *
      evalZeroVar a04V (rename (lowerInitSub 3) (wronskianSub Q bSub))
  have hBig_ne : BigGuard ≠ 0 := mul_ne_zero (mul_ne_zero hH0_ne hAL3_ne) hWL3_ne
  -- For EVERY `a` with `a a04V = 0` and `eval a BigGuard ≠ 0`:
  -- `eval (upperProf Q a 1) F * eval (upperProf Q a 2) (pderiv v G) = eval (upperProf Q a 1) G * eval (upperProf Q a 2) (pderiv v F)`
  -- AND hence `eval (upperProf Q a 1) G * eval (upperProf Q a 2) (F * pderiv v G - G * pderiv v F) = 0`!
  have hpointwise (a : InitialData 4 K) (ha04 : a a04V = 0) (haBig : eval a BigGuard ≠ 0) :
      eval (upperProf Q a 1) F * eval (upperProf Q a 2) (pderiv v G) =
        eval (upperProf Q a 1) G * eval (upperProf Q a 2) (pderiv v F) := by
    dsimp only [BigGuard] at haBig
    have hupd : update a a04V 0 = a := by rw [← ha04, update_eq_self]
    rw [map_mul, map_mul, eval_evalZeroVar, eval_evalZeroVar, eval_evalZeroVar, hupd] at haBig
    have haH : eval a H ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul haBig)
    have haA3 : eval (a ∘ lowerInitSub 3) (topASub Q) ≠ 0 := by
      have := right_ne_zero_of_mul (left_ne_zero_of_mul haBig); rwa [eval_rename] at this
    have haW3 : eval (a ∘ lowerInitSub 3) (wronskianSub Q bSub) ≠ 0 := by
      have := right_ne_zero_of_mul haBig; rwa [eval_rename] at this
    set z30 : K := lowerZ Q id a 3
    -- Define polynomials in `t : Polynomial K` for `D_t`, `N_t`, `W_t`:
    let pA0 : Polynomial K := polyInVar ev a (rename (lowerInitSub 3) A₀)
    let pA1 : Polynomial K := polyInVar ev a (rename (lowerInitSub 3) A₁)
    let pB0 : Polynomial K := polyInVar ev a (rename (lowerInitSub 3) B₀)
    let pB1 : Polynomial K := polyInVar ev a (rename (lowerInitSub 3) B₁)
    let pD : Polynomial K := pB1 + Polynomial.C z30 * pA1
    let pN : Polynomial K := -(pB0 + Polynomial.C z30 * pA0)
    let pW : Polynomial K := polyInVar ev a (rename (lowerInitSub 3) (wronskianSub Q bSub))
    -- Evaluate `pD`, `pN`, `pW` at `t₀ := a ev`:
    have hpW_ev : pW.eval (a ev) ≠ 0 := by
      dsimp only [pW]; rw [eval_polyInVar, update_eq_self, eval_rename]; exact haW3
    have hpD_ev : pD.eval (a ev) ≠ 0 := by
      dsimp only [pD, pB1, pA1]
      rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, eval_polyInVar, eval_polyInVar,
        update_eq_self, eval_rename, eval_rename]
      have hz3_eq : z30 = -eval (a ∘ lowerInitSub 3) (topBSub Q) / eval (a ∘ lowerInitSub 3) (topASub Q) :=
        lowerZ_id_eq hMA a 3
      rw [hz3_eq]
      have hnum : eval (a ∘ lowerInitSub 3) B₁ +
            -eval (a ∘ lowerInitSub 3) (topBSub Q) / eval (a ∘ lowerInitSub 3) (topASub Q) *
              eval (a ∘ lowerInitSub 3) A₁ =
          -eval (a ∘ lowerInitSub 3) (wronskianSub Q bSub) / eval (a ∘ lowerInitSub 3) (topASub Q) := by
        have hAe : eval (a ∘ lowerInitSub 3) (topASub Q) =
            a b5V * eval (a ∘ lowerInitSub 3) A₁ + eval (a ∘ lowerInitSub 3) A₀ := by
          rw [hA_b, map_add, map_mul, eval_X, Function.comp_apply, hb5_L3]
        have hBe : eval (a ∘ lowerInitSub 3) (topBSub Q) =
            a b5V * eval (a ∘ lowerInitSub 3) B₁ + eval (a ∘ lowerInitSub 3) B₀ := by
          rw [hB_b, map_add, map_mul, eval_X, Function.comp_apply, hb5_L3]
        have hWe : eval (a ∘ lowerInitSub 3) (wronskianSub Q bSub) =
            eval (a ∘ lowerInitSub 3) A₁ * eval (a ∘ lowerInitSub 3) B₀ -
              eval (a ∘ lowerInitSub 3) B₁ * eval (a ∘ lowerInitSub 3) A₀ := by
          rw [hWb_eq, map_sub, map_mul, map_mul]
        field_simp [haA3]; rw [hAe, hBe, hWe]; ring
      rw [hnum]; exact div_ne_zero (neg_ne_zero.mpr haW3) haA3
    have hs_ev : pN.eval (a ev) / pD.eval (a ev) = a b5V := by
      rw [div_eq_iff hpD_ev]
      dsimp only [pN, pD, pB0, pA0, pB1, pA1]
      rw [Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul,
        Polynomial.eval_C, eval_polyInVar, eval_polyInVar, eval_polyInVar, eval_polyInVar,
        update_eq_self, eval_rename, eval_rename, eval_rename, eval_rename]
      have hz3_eq : eval (a ∘ lowerInitSub 3) (topBSub Q) + z30 * eval (a ∘ lowerInitSub 3) (topASub Q) = 0 := by
        have h1 : z30 = -eval (a ∘ lowerInitSub 3) (topBSub Q) / eval (a ∘ lowerInitSub 3) (topASub Q) :=
          lowerZ_id_eq hMA a 3
        rw [h1]; field_simp [haA3]; ring
      have hAe : eval (a ∘ lowerInitSub 3) (topASub Q) =
          a b5V * eval (a ∘ lowerInitSub 3) A₁ + eval (a ∘ lowerInitSub 3) A₀ := by
        rw [hA_b, map_add, map_mul, eval_X, Function.comp_apply, hb5_L3]
      have hBe : eval (a ∘ lowerInitSub 3) (topBSub Q) =
          a b5V * eval (a ∘ lowerInitSub 3) B₁ + eval (a ∘ lowerInitSub 3) B₀ := by
        rw [hB_b, map_add, map_mul, eval_X, Function.comp_apply, hb5_L3]
      rw [hAe, hBe] at hz3_eq; linear_combination -hz3_eq
    -- Build the cleared univariate polynomial `pH : Polynomial K` representing `pD^(deg) * H(update (update a ev t) b5V (pN/pD))`:
    let dH : ℕ := H.degreeOf b5V
    let pH : Polynomial K :=
      ∑ m ∈ H.support,
        Polynomial.C (H.coeff m * (m.erase b5V).prod fun w e ↦ if w = ev then 1 else a w ^ e) *
          Polynomial.X ^ (m ev) * pN ^ (m b5V) * pD ^ (dH - m b5V)
    have hpH_eval (t : K) (hDt : pD.eval t ≠ 0) :
        pH.eval t = pD.eval t ^ dH * eval (update (update a ev t) b5V (pN.eval t / pD.eval t)) H := by
      dsimp only [pH]
      rw [Polynomial.eval_finsetSum]
      conv_rhs => rw [H.as_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hle : m b5V ≤ dH := monomial_le_degreeOf b5V hm
      rw [Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_X,
        eval_monomial]
      have hprod_m : (m.prod fun w e ↦ update (update a ev t) b5V (pN.eval t / pD.eval t) w ^ e) =
          ((m.erase b5V).prod fun w e ↦ if w = ev then 1 else a w ^ e) *
            t ^ m ev * (pN.eval t / pD.eval t) ^ m b5V := by
        rw [Finsupp.prod]
        have h1 : (∏ x ∈ m.support, update (update a ev t) b5V (pN.eval t / pD.eval t) x ^ m x) =
            (∏ x ∈ m.support.erase b5V, update (update a ev t) b5V (pN.eval t / pD.eval t) x ^ m x) *
              (pN.eval t / pD.eval t) ^ m b5V := by
          by_cases hmb : b5V ∈ m.support
          · rw [← Finset.mul_prod_erase _ _ hmb, update_self, mul_comm]
          · have hm0 : m b5V = 0 := Finsupp.notMem_support_iff.mp hmb
            rw [Finset.erase_eq_of_notMem hmb, hm0, pow_zero, mul_one]
        rw [h1]; congr 1
        have h2 : (∏ x ∈ m.support.erase b5V, update (update a ev t) b5V (pN.eval t / pD.eval t) x ^ m x) =
            (∏ x ∈ (m.erase b5V).support, if x = ev then t ^ m x else a x ^ m x) := by
          have hsupp : (m.erase b5V).support = m.support.erase b5V := Finsupp.support_erase
          rw [hsupp]
          refine Finset.prod_congr rfl fun x hx ↦ ?_
          have hxb : x ≠ b5V := (Finset.mem_erase.mp hx).1
          rw [update_of_ne hxb]
          by_cases hxe : x = ev
          · subst hxe; rw [update_self, if_pos rfl]
          · rw [update_of_ne hxe, if_neg hxe]
        rw [h2, Finsupp.prod]
        by_cases hme : ev ∈ (m.erase b5V).support
        · rw [← Finset.mul_prod_erase _ _ hme, ← Finset.mul_prod_erase _ _ hme,
            if_pos rfl, if_pos rfl, one_mul, mul_comm]
          congr 1
          refine Finset.prod_congr rfl fun x hx ↦ ?_
          have hxe : x ≠ ev := (Finset.mem_erase.mp hx).1
          have hx' : x ∈ m.support.erase b5V := by
            have h1 := (Finset.mem_erase.mp hx).2
            rwa [Finsupp.support_erase] at h1
          have hxb : x ≠ b5V := (Finset.mem_erase.mp hx').1
          rw [if_neg hxe, if_neg hxe, Finsupp.erase_ne hxb]
        · have hm0 : m ev = 0 := by
            have h0 := Finsupp.notMem_support_iff.mp hme
            rwa [Finsupp.erase_ne hev_ne_b5] at h0
          rw [hm0, pow_zero, mul_one]
          refine Finset.prod_congr rfl fun x hx ↦ ?_
          have hxe : x ≠ ev := fun he ↦ hme (he ▸ hx)
          have hx' : x ∈ m.support.erase b5V := by rwa [Finsupp.support_erase] at hx
          have hxb : x ≠ b5V := (Finset.mem_erase.mp hx').1
          rw [if_neg hxe, if_neg hxe, Finsupp.erase_ne hxb]
      rw [hprod_m, div_pow]
      have hpow : pD.eval t ^ dH = pD.eval t ^ (dH - m b5V) * pD.eval t ^ m b5V := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hpow]; field_simp [hDt]
    have hpH_ne : pH ≠ 0 := fun h0 ↦ by
      have hev0 := hpH_eval (a ev) hpD_ev
      rw [h0, Polynomial.eval_zero, hs_ev, update_eq_self, update_eq_self] at hev0
      exact mul_ne_zero (pow_ne_zero dH hpD_ev) haH hev0.symm
    have hpD_ne : pD ≠ 0 := fun h0 ↦ hpD_ev (by rw [h0, Polynomial.eval_zero])
    have hpW_ne : pW ≠ 0 := fun h0 ↦ hpW_ev (by rw [h0, Polynomial.eval_zero])
    -- Pick `t₁ ≠ t₂` avoiding all roots of `pD * pW * pH` (or just show the linear polynomial in `t` vanishes at infinitely many `t`!):
    let bad : Finset K := (pD * pW * pH).roots.toFinset
    -- The target identity in `t`:
    -- `cF₁ * (G₀ + t * G₁) - cG₁ * (F₀ + t * F₁) = 0` for all `t ∉ bad`, hence its `t`-coefficient vanishes!
    have hvan_t (t : K) (ht : t ∉ bad) :
        eval (upperProf Q a 1) F * eval (update (upperProf Q a 2) v t) G =
          eval (update (upperProf Q a 2) v t) F * eval (upperProf Q a 1) G := by
      have hprod_ne : (pD * pW * pH).eval t ≠ 0 := fun h0 ↦
        ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (mul_ne_zero (mul_ne_zero hpD_ne hpW_ne) hpH_ne)).mpr h0))
      rw [Polynomial.eval_mul, Polynomial.eval_mul] at hprod_ne
      have hDt : pD.eval t ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hprod_ne)
      have hWt : pW.eval t ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hprod_ne)
      have hHt : pH.eval t ≠ 0 := right_ne_zero_of_mul hprod_ne
      set s : K := pN.eval t / pD.eval t
      let a' : InitialData 4 K := update (update a ev t) b5V s
      have ha'04 : a' a04V = 0 := by
        dsimp only [a']; rw [update_of_ne hb5_ne_a04.symm, update_of_ne hev_ne_a04.symm, ha04]
      have ha'H : eval a' H ≠ 0 := right_ne_zero_of_mul (by rw [← hpH_eval t hDt]; exact hHt)
      have hcross_a' := hvan a' ha'04 ha'H
      -- Check `lowerZ Q id a' 3 = z30`:
      have hz3_a' : lowerZ Q id a' 3 = z30 := by
        -- Neither `A₀, A₁, B₀, B₁` depends on `bSub`, so on `L_3'` they don't depend on `b5V`!
        have hev_nb (R : MvPolynomial NonTop4 K) (hnb : bSub ∉ R.vars) :
            eval (a' ∘ lowerInitSub 3) R = (polyInVar ev a (rename (lowerInitSub 3) R)).eval t := by
          rw [eval_polyInVar, eval_rename]
          refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
          dsimp only [Function.comp_apply, a']
          have hne : lowerInitSub 3 u ≠ b5V := fun he ↦
            hnb ((lowerInitSub_injective 3 (he.trans hb5_L3.symm)) ▸ hu)
          rw [update_of_ne hne]
        have hA0' := hev_nb A₀ (notMem_vars_evalZeroVar bSub _)
        have hA1' := hev_nb A₁ (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA bSub))
        have hB0' := hev_nb B₀ (notMem_vars_evalZeroVar bSub _)
        have hB1' := hev_nb B₁ (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA bSub))
        have hA3' : eval (a' ∘ lowerInitSub 3) (topASub Q) = s * pA1.eval t + pA0.eval t := by
          rw [hA_b, map_add, map_mul, eval_X, Function.comp_apply, hb5_L3, hA1', hA0']
          dsimp only [a']; rw [update_self]
        have hB3' : eval (a' ∘ lowerInitSub 3) (topBSub Q) = s * pB1.eval t + pB0.eval t := by
          rw [hB_b, map_add, map_mul, eval_X, Function.comp_apply, hb5_L3, hB1', hB0']
          dsimp only [a']; rw [update_self]
        have hW3_eq : pA1.eval t * pB0.eval t - pB1.eval t * pA0.eval t = pW.eval t := by
          dsimp only [pA1, pB0, pB1, pA0, pW]
          rw [eval_polyInVar, eval_polyInVar, eval_polyInVar, eval_polyInVar, eval_polyInVar,
            eval_rename, eval_rename, eval_rename, eval_rename, eval_rename, hWb_eq, map_sub, map_mul, map_mul]
        have hA3_ne : eval (a' ∘ lowerInitSub 3) (topASub Q) ≠ 0 := by
          rw [hA3']; dsimp only [s, pN, pD]
          rw [Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_mul,
            Polynomial.eval_mul, Polynomial.eval_C]
          have heq : -(pB0.eval t + z30 * pA0.eval t) / (pB1.eval t + z30 * pA1.eval t) * pA1.eval t + pA0.eval t =
              -pW.eval t / (pB1.eval t + z30 * pA1.eval t) := by
            have hD' : pB1.eval t + z30 * pA1.eval t ≠ 0 := by
              simpa [pD, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using hDt
            field_simp [hD']; linear_combination -hW3_eq
          rw [heq]; exact div_ne_zero (neg_ne_zero.mpr hWt) (by
            simpa [pD, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] using hDt)
        rw [lowerZ_id_eq hMA, div_eq_iff hA3_ne, hB3', hA3']
        have hrel : s * pD.eval t = pN.eval t := div_mul_cancel₀ _ hDt
        dsimp only [pD, pN] at hrel
        rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_neg, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C] at hrel
        linear_combination -hrel
      -- On `S₈`, `upperProf Q a' 1` agrees with `upperProf Q a 1`, and `upperProf Q a' 2` agrees with `update (upperProf Q a 2) v t`!
      have hU1_eq (R : MvPolynomial NonTop4 K)
          (hRS8 : ∀ u ∈ R.vars, u = bSub ∨ u = w1Sub 0 ∨ u = w1Sub 3 ∨ u = w2Sub 0 3 (by decide) ∨
            u = w1Sub 1 ∨ u = w2Sub 0 1 (by decide) ∨ u = w2Sub 1 3 (by decide) ∨ u = w3Sub 2) :
          eval (upperProf Q a' 1) R = eval (upperProf Q a 1) R := by
        refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
        by_cases hw : Cube.weight u.1 ≤ 2
        · have hlt := upperInitMap_weight_lt4 1 u hw
          rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt]
          have hbit1 : (⟨Fin.insertNth 1 true u.1, hlt⟩ : InitialVertex 4).1 1 = true := by
            simp [Fin.insertNth_apply_same]
          have hne_b5 : (⟨Fin.insertNth 1 true u.1, hlt⟩ : InitialVertex 4) ≠ b5V := fun he ↦ by
            have := congrArg (fun x : InitialVertex 4 ↦ x.1 1) he
            rw [hbit1, hb5_not_bit1] at this; exact Bool.false_ne_true this.symm
          have hne_ev : (⟨Fin.insertNth 1 true u.1, hlt⟩ : InitialVertex 4) ≠ ev := fun he ↦ by
            have := congrArg (fun x : InitialVertex 4 ↦ x.1 1) he
            rw [hbit1, hev_not_bit1] at this; exact Bool.false_ne_true this.symm
          dsimp only [a']; rw [update_of_ne hne_b5, update_of_ne hne_ev]
        · have hu2 : u = w3Sub 2 := by
            rcases hRS8 u hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              first | rfl | (exfalso; apply hw; decide)
          subst hu2
          rw [show w3Sub 2 = upSlot 1 3 by decide, upperProf_upSlot Q a' (by decide),
            upperProf_upSlot Q a (by decide), hz3_a']
      have hU2_eq (R : MvPolynomial NonTop4 K)
          (hRS8 : ∀ u ∈ R.vars, u = bSub ∨ u = w1Sub 0 ∨ u = w1Sub 3 ∨ u = w2Sub 0 3 (by decide) ∨
            u = w1Sub 1 ∨ u = w2Sub 0 1 (by decide) ∨ u = w2Sub 1 3 (by decide) ∨ u = w3Sub 2) :
          eval (upperProf Q a' 2) R = eval (update (upperProf Q a 2) v t) R := by
        refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
        by_cases hw : Cube.weight u.1 ≤ 2
        · have hlt := upperInitMap_weight_lt4 2 u hw
          rw [upperProf_of_lt _ _ _ _ hlt]
          have hbit2 : (⟨Fin.insertNth 2 true u.1, hlt⟩ : InitialVertex 4).1 2 = true := by
            simp [Fin.insertNth_apply_same]
          have hne_b5 : (⟨Fin.insertNth 2 true u.1, hlt⟩ : InitialVertex 4) ≠ b5V := fun he ↦ by
            have := congrArg (fun x : InitialVertex 4 ↦ x.1 2) he
            rw [hbit2, hb5_not_bit2] at this; exact Bool.false_ne_true this.symm
          dsimp only [a']; rw [update_of_ne hne_b5]
          by_cases huv : u = v
          · subst huv
            have heq_ev : (⟨Fin.insertNth 2 true u.1, hlt⟩ : InitialVertex 4) = ev :=
              (upperInitMap_val_of_le2 2 u hv_le2).symm
            rw [heq_ev, update_self, update_self]
          · have hne_ev : (⟨Fin.insertNth 2 true u.1, hlt⟩ : InitialVertex 4) ≠ ev := fun he ↦ huv (by
              rw [← upperInitMap_val_of_le2 2 u hw] at he
              exact upperInitMap_inj_on_le2 2 u v hw hv_le2 he)
            rw [update_of_ne hne_ev, update_of_ne huv, upperProf_of_lt _ _ _ _ hlt]
        · have hu2 : u = w3Sub 2 := by
            rcases hRS8 u hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
              first | rfl | (exfalso; apply hw; decide)
          subst hu2
          have hne_v : w3Sub 2 ≠ v := fun h ↦ by subst h; revert hv_le2; decide
          rw [update_of_ne hne_v, show w3Sub 2 = upSlot 2 3 by decide,
            upperProf_upSlot Q a' (by decide), upperProf_upSlot Q a (by decide), hz3_a']
      rwa [hU1_eq F hF_S8, hU1_eq G hG_S8, hU2_eq F hF_S8, hU2_eq G hG_S8] at hcross_a'
    -- Pick two distinct `t₁, t₂ ∉ bad` and subtract the linear relations!
    obtain ⟨t₁, ht₁⟩ := Infinite.exists_notMem_finset bad
    obtain ⟨t₂, ht₂⟩ := Infinite.exists_notMem_finset (insert t₁ bad)
    have ht₂_ne : t₂ ≠ t₁ := fun h ↦ ht₂ (h ▸ Finset.mem_insert_self t₁ bad)
    have ht₂_nb : t₂ ∉ bad := fun h ↦ ht₂ (Finset.mem_insert_of_mem h)
    have h1 := hvan_t t₁ ht₁
    have h2 := hvan_t t₂ ht₂_nb
    rw [eval_update_linear (hGdeg v), eval_update_linear (hFdeg v)] at h1 h2
    have hsub : (t₁ - t₂) * (eval (upperProf Q a 1) F * eval (upperProf Q a 2) (pderiv v G) -
        eval (upperProf Q a 1) G * eval (upperProf Q a 2) (pderiv v F)) = 0 := by linear_combination h1 - h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr ht₂_ne.symm))
  -- Combining `hpointwise` and `hvan` gives `eval (upperProf Q a 1) G * eval (upperProf Q a 2) (F * pderiv v G - G * pderiv v F) = 0`!
  -- Wait: for ANY `a` with `a a04V = 0` and `eval a BigGuard ≠ 0` and `eval (upperProf Q a 1) G ≠ 0`:
  -- `eval (upperProf Q a 2) (F * pderiv v G - G * pderiv v F) = 0`!
  -- Now prove `F * pderiv v G - G * pderiv v F = 0` by sweeping `z₃` via `edgeY5 2 3`!
  -- Better: `eval (upperProf Q a 1) G` is nonzero on a Zariski-open subset of `a` with `a a04V = 0`,
  -- AND `BigGuard` is nonzero! Wait: `eval (upperProf Q a 1) G` is a RATIONAL function of `a` (linear in `z_3`),
  -- so its numerator `numG := lowerA4 3 * G₀(U_1') - lowerB4 3 * G₁(U_1')` is a NONZERO POLYNOMIAL on `{a04V = 0}`!
  let G0_y2 := evalZeroVar (w3Sub 2) G
  let G1_y2 := pderiv (w3Sub 2) G
  have hG_y2_eq : G = X (w3Sub 2) * G1_y2 + G0_y2 := eq_X_mul_pderiv_add_evalZeroVar (hGdeg (w3Sub 2))
  have hG01_le2 : (∀ u ∈ G0_y2.vars, Cube.weight u.1 ≤ 2) ∧ (∀ u ∈ G1_y2.vars, Cube.weight u.1 ≤ 2) := by
    refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_⟩
    · rcases hG_S8 u (vars_evalZeroVar_subset _ _ hu) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | decide | exact absurd hu (notMem_vars_evalZeroVar (w3Sub 2) G)
    · rcases hG_S8 u (vars_pderiv_sub _ _ hu) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | decide | exact absurd hu (notMem_vars_pderiv_of_degreeOf_le_one (hGdeg (w3Sub 2)))
  let numG : MvPolynomial (InitialVertex 4) K :=
    evalZeroVar a04V (lowerA4 (polyFn Q) 3 * rename (upperInitMap 1) G0_y2 -
      lowerB4 (polyFn Q) 3 * rename (upperInitMap 1) G1_y2)
  have hnumG_ne : numG ≠ 0 := by
    obtain ⟨a₀, ha₀04, ha₀G⟩ := hG_not_zero
    -- Pick `a` near `a₀`? Wait: if `numG = 0`, then for ALL `a` with `a a04V = 0` and `A(L_3') ≠ 0`, `eval (upperProf Q a 1) G = 0`,
    -- contradicting `eq_zero_of_eval_upperProf_zero_V12`!
    intro h0; apply hG0
    refine eq_zero_of_eval_upperProf_zero_V12 d (r := 1) (Or.inr rfl) hGdeg
      (fun hm ↦ by rcases hG_S8 _ hm with h | h | h | h | h | h | h | h <;> revert h <;> decide)
      (fun hm ↦ by rcases hG_S8 _ hm with h | h | h | h | h | h | h | h <;> revert h <;> decide)
      (fun hm ↦ by rcases hG_S8 _ hm with h | h | h | h | h | h | h | h <;> revert h <;> decide)
      (S₀ := {a04V}) (fun w hw ↦ Or.inl (Finset.mem_singleton.mp hw))
      (G := evalZeroVar a04V (rename (lowerInitSub 3) (topASub Q)))
      (by
        obtain ⟨a, ha⟩ := CubeType.exists_eval_ne_zero_iff.mpr hAL3_ne
        rw [eval_evalZeroVar] at ha; exact ⟨update a a04V 0, fun w hw ↦ by rw [Finset.mem_singleton.mp hw, update_self],
          by rwa [eval_evalZeroVar, update_idem]⟩)
      fun a ha haA ↦ ?_
    have ha04 : a a04V = 0 := ha a04V (Finset.mem_singleton_self _)
    have hupd : update a a04V 0 = a := by rw [← ha04, update_eq_self]
    rw [eval_evalZeroVar, hupd, eval_rename] at haA
    have hev0 := congrArg (MvPolynomial.eval a) h0
    dsimp only [numG] at hev0
    rw [map_zero, eval_evalZeroVar, hupd, map_sub, map_mul, map_mul,
      lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA,
      eval_rename_upperInitMap Q a 1 hG01_le2.1, eval_rename_upperInitMap Q a 1 hG01_le2.2,
      eval_rename, eval_rename] at hev0
    rw [hG_y2_eq, map_add, map_mul, eval_X, show w3Sub 2 = upSlot 1 3 by decide,
      upperProf_upSlot Q a (by decide), lowerZ_id_eq hMA]
    refine mul_left_cancel₀ haA ?_
    rw [mul_zero, mul_add, ← mul_assoc, mul_comm (eval (a ∘ lowerInitSub 3) (topASub Q)),
      div_mul_cancel₀ _ haA]
    linear_combination hev0
  -- Now set `W := F * pderiv v G - G * pderiv v F`!
  have hW_van_z (a : InitialData 4 K) (ha04 : a a04V = 0) (haG : eval a (BigGuard * numG) ≠ 0) :
      eval (upperProf Q a 2) (F * pderiv v G - G * pderiv v F) = 0 := by
    rw [map_mul] at haG
    have haBig : eval a BigGuard ≠ 0 := left_ne_zero_of_mul haG
    have haNum : eval a numG ≠ 0 := right_ne_zero_of_mul haG
    have hupd : update a a04V 0 = a := by rw [← ha04, update_eq_self]
    have haA3 : eval (a ∘ lowerInitSub 3) (topASub Q) ≠ 0 := by
      dsimp only [BigGuard] at haBig
      rw [map_mul, map_mul, eval_evalZeroVar, eval_evalZeroVar, eval_evalZeroVar, hupd,
        eval_rename] at haBig
      exact right_ne_zero_of_mul (left_ne_zero_of_mul haBig)
    have haH : eval a H ≠ 0 := by
      dsimp only [BigGuard] at haBig
      rw [map_mul, map_mul, eval_evalZeroVar, hupd] at haBig
      exact left_ne_zero_of_mul (left_ne_zero_of_mul haBig)
    have haG1 : eval (upperProf Q a 1) G ≠ 0 := by
      dsimp only [numG] at haNum
      rw [eval_evalZeroVar, hupd, map_sub, map_mul, map_mul,
        lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA,
        eval_rename_upperInitMap Q a 1 hG01_le2.1, eval_rename_upperInitMap Q a 1 hG01_le2.2,
        eval_rename, eval_rename] at haNum
      intro h0; apply haNum
      rw [hG_y2_eq, map_add, map_mul, eval_X, show w3Sub 2 = upSlot 1 3 by decide,
        upperProf_upSlot Q a (by decide), lowerZ_id_eq hMA] at h0
      have h1 := congrArg (eval (a ∘ lowerInitSub 3) (topASub Q) * ·) h0
      rw [mul_zero, mul_add, ← mul_assoc, mul_comm (eval (a ∘ lowerInitSub 3) (topASub Q)),
        div_mul_cancel₀ _ haA3] at h1
      linear_combination h1
    have hcr := hvan a ha04 haH
    have hpt := hpointwise a ha04 haBig
    rw [map_sub, map_mul, map_mul]
    refine mul_left_cancel₀ haG1 ?_
    rw [mul_zero]
    linear_combination eval (upperProf Q a 2) G * hpt - eval (upperProf Q a 2) (pderiv v G) * hcr
  -- Now sweep `z₃` via `e23 := edgeY5 2 3`!
  let e23 : InitialVertex 4 := edgeY5 2 3 (by decide)
  have he23_ne_a04 : e23 ≠ a04V := by decide
  have he23_not_Big : a04V ∉ (rename (lowerInitSub 3) (wronskianSub Q (upSlot 3 2))).vars := fun hm ↦ by
    obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 3) _ hm); exact hL3_not_a04 u heq
  have hW23_ne : evalZeroVar a04V (rename (lowerInitSub 3) (wronskianSub Q (upSlot 3 2))) ≠ 0 := by
    rw [evalZeroVar_eq_self_of_notMem_vars he23_not_Big]
    exact fun h0 ↦ wronskianSub_ne_zero_of_topB0 d.hyp (upSlot 3 2)
      (rename_injective _ (lowerInitSub_injective 3) (h0.trans (map_zero _).symm))
  have hTot_ne : BigGuard * numG * evalZeroVar a04V (rename (lowerInitSub 3) (wronskianSub Q (upSlot 3 2))) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hBig_ne hnumG_ne) hW23_ne
  obtain ⟨G_sl, hG_sl_ne, _, _, hG_sl⟩ := exists_slice_guard_ne_zero e23 hTot_ne
  -- Wait: `G_sl` might depend on `a04V`? No! `BigGuard * numG * evalZeroVar a04V (...)` has `a04V ∉ vars`!
  have hnot_a04_Tot : a04V ∉ (BigGuard * numG *
      evalZeroVar a04V (rename (lowerInitSub 3) (wronskianSub Q (upSlot 3 2)))).vars := fun hm ↦ by
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h1 | h2
    · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1) with h11 | h12
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h11) with h111 | h112
        · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h111) with ha | hb
          · exact notMem_vars_evalZeroVar a04V H ha
          · exact notMem_vars_evalZeroVar a04V _ hb
        · exact notMem_vars_evalZeroVar a04V _ h112
      · exact notMem_vars_evalZeroVar a04V _ h12
    · exact notMem_vars_evalZeroVar a04V _ h2
  -- So `evalZeroVar a04V G_sl ≠ 0` (actually we just pass `a' := update a a04V 0` directly!):
  have hW_S8 : ∀ u ∈ (F * pderiv v G - G * pderiv v F).vars, Cube.weight u.1 ≤ 2 ∨ u = w3Sub 2 := fun u hu ↦ by
    have hmem : u ∈ F.vars ∨ u ∈ G.vars := by
      rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hu) with h1 | h2
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1) with ha | hb
        · exact Or.inl ha
        · exact Or.inr (vars_pderiv_sub v G hb)
      · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2) with ha | hb
        · exact Or.inr ha
        · exact Or.inl (vars_pderiv_sub v F hb)
    rcases hmem with hF | hG
    · rcases hF_S8 u hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inr rfl | (left; decide)
    · rcases hG_S8 u hG with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inr rfl | (left; decide)
  -- For any `z : K`, let `Wz := evalOneVar (w3Sub 2) z (F * pderiv v G - G * pderiv v F)`.
  -- Prove `Wz = 0` for ALL `z : K`, which forces `F * pderiv v G - G * pderiv v F = 0`!
  have hWz_zero (z : K) : evalOneVar (w3Sub 2) z (F * pderiv v G - G * pderiv v F) = 0 := by
    have hWz_le2 : ∀ u ∈ (evalOneVar (w3Sub 2) z (F * pderiv v G - G * pderiv v F)).vars, Cube.weight u.1 ≤ 2 := by
      intro u hu
      have hnot2 : w3Sub 2 ∉ (evalOneVar (w3Sub 2) z (F * pderiv v G - G * pderiv v F)).vars := by
        unfold evalOneVar
        generalize (F * pderiv v G - G * pderiv v F) = R
        induction R using MvPolynomial.induction_on with
        | C c => simp
        | add p q hp hq => rw [map_add]; exact fun hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hm)).elim hp hq
        | mul_X p w ih =>
          rw [map_mul, aeval_X]
          refine fun hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm)).elim ih fun hw ↦ ?_
          by_cases h2 : w = w3Sub 2
          · subst h2; simp at hw
          · rw [update_of_ne h2, MvPolynomial.vars_X, Finset.mem_singleton] at hw; exact h2 hw.symm
      have hsub : (evalOneVar (w3Sub 2) z (F * pderiv v G - G * pderiv v F)).vars ⊆ (F * pderiv v G - G * pderiv v F).vars := by
        intro w hw; by_contra hnw
        unfold evalOneVar at hw
        have hind : ∀ P : MvPolynomial NonTop4 K, (∀ x ∈ P.vars, x ≠ w) →
            w ∉ (aeval (update (X : NonTop4 → MvPolynomial NonTop4 K) (w3Sub 2) (C z)) P).vars := by
          intro P hP
          rw [P.as_sum, map_sum]
          intro hmem
          obtain ⟨d, hd, hwd⟩ := (mem_vars_iff_mem_support w).mp hmem
          have hne : (∑ m ∈ P.support, aeval (update (X : NonTop4 → MvPolynomial NonTop4 K) (w3Sub 2) (C z))
              (monomial m (P.coeff m))).coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hd
          rw [coeff_sum] at hne
          obtain ⟨m, hmP, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
          have hwm' : w ∈ (aeval (update (X : NonTop4 → MvPolynomial NonTop4 K) (w3Sub 2) (C z))
              (monomial m (P.coeff m))).vars :=
            (mem_vars_iff_mem_support w).mpr ⟨d, MvPolynomial.mem_support_iff.mpr hterm, hwd⟩
          rw [monomial_eq, map_mul, aeval_C, Finsupp.prod, map_prod] at hwm'
          rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hwm') with hC | hpr
          · simp only [MvPolynomial.algebraMap_eq, MvPolynomial.vars_C] at hC
            exact Finset.notMem_empty w hC
          · have hpr_sub : ∀ s : Finset NonTop4, (∀ x ∈ s, x ≠ w) →
                w ∉ (∏ x ∈ s, aeval (update (X : NonTop4 → MvPolynomial NonTop4 K) (w3Sub 2) (C z))
                  ((X x : MvPolynomial NonTop4 K) ^ m x)).vars := by
              intro s hs; induction s using Finset.induction_on with
              | empty => simp
              | @insert a s' has ihs =>
                rw [Finset.prod_insert has]
                intro hm'; rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm') with ha' | hs'
                · rw [map_pow, aeval_X] at ha'
                  have hpow_sub : ∀ n : ℕ, ∀ p : MvPolynomial NonTop4 K, w ∉ p.vars → w ∉ (p ^ n).vars := by
                    intro n p hp; induction n with
                    | zero => simp
                    | succ k ihk => rw [pow_succ]; exact fun h ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h)).elim ihk hp
                  apply hpow_sub (m a) _ _ ha'
                  by_cases h2 : a = w3Sub 2
                  · subst h2; simp
                  · rw [update_of_ne h2, MvPolynomial.vars_X, Finset.mem_singleton]
                    exact (hs a (Finset.mem_insert_self a s')).symm
                · exact ihs (fun x hx ↦ hs x (Finset.mem_insert_of_mem hx)) hs'
            exact hpr_sub m.support (fun x hx ↦ hP x ((mem_vars_iff_mem_support x).mpr ⟨m, hmP, hx⟩)) hpr
        exact hind _ (fun x hx he ↦ hnw (he ▸ hx)) hw
      exact (hW_S8 u (hsub hu)).resolve_right fun he ↦ hnot2 (he ▸ hu)
    have hren0 : rename (upperInitMap 2) (evalOneVar (w3Sub 2) z (F * pderiv v G - G * pderiv v F)) = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_sl_ne fun a ha ↦ ?_
      have hp_ne := hG_sl a ha
      -- At `a0 := update a a04V 0`, `polyInVar e23 a0 Tot = polyInVar e23 a Tot ≠ 0` (since `a04V ∉ Tot.vars`)!
      let a0 : InitialData 4 K := update a a04V 0
      have hp_ne0 : polyInVar e23 a0 (BigGuard * numG *
          evalZeroVar a04V (rename (lowerInitSub 3) (wronskianSub Q (upSlot 3 2)))) ≠ 0 := by
        have heq : polyInVar e23 a0 (BigGuard * numG *
            evalZeroVar a04V (rename (lowerInitSub 3) (wronskianSub Q (upSlot 3 2)))) =
            polyInVar e23 a (BigGuard * numG *
              evalZeroVar a04V (rename (lowerInitSub 3) (wronskianSub Q (upSlot 3 2)))) := by
          refine Polynomial.funext fun t ↦ ?_
          rw [eval_polyInVar, eval_polyInVar]
          dsimp only [a0]; rw [Function.update_comm he23_ne_a04.symm, eval_update_of_notMem hnot_a04_Tot]
        rw [heq]; exact hp_ne
      -- Show `eval (update (upperProf Q a0 2) (w3Sub 2) z) (F * pderiv v G - G * pderiv v F) = 0`!
      let Pz : Polynomial K := polyInVar (w3Sub 2) (upperProf Q a0 2) (F * pderiv v G - G * pderiv v F)
      have hPz0 : Pz = 0 := by
        by_contra hPz_ne
        -- As `t` avoids roots of `polyInVar e23 a0 Tot`, `lowerZ Q id (update a0 e23 t) 3` is a root of `Pz`,
        -- taking at most `Pz.roots.card` values; yet `W_{upSlot 3 2}(L_3') ≠ 0` implies injectivity in `t`!
        let badT := (polyInVar e23 a0 (BigGuard * numG *
          evalZeroVar a04V (rename (lowerInitSub 3) (wronskianSub Q (upSlot 3 2))))).roots.toFinset
        have hgood_z (t : K) (ht : t ∉ badT) :
            lowerZ Q id (update a0 e23 t) 3 ∈ Pz.roots.toFinset := by
          have hev_t : eval (update a0 e23 t) (BigGuard * numG *
              evalZeroVar a04V (rename (lowerInitSub 3) (wronskianSub Q (upSlot 3 2)))) ≠ 0 := by
            rw [← eval_polyInVar]
            exact fun h0 ↦ ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne0).mpr h0))
          have hBGt : eval (update a0 e23 t) (BigGuard * numG) ≠ 0 := left_ne_zero_of_mul (by rwa [map_mul] at hev_t)
          have h04t : update a0 e23 t a04V = 0 := by rw [update_of_ne he23_ne_a04.symm]; exact update_self a04V 0 a
          have hvan_t := hW_van_z (update a0 e23 t) h04t hBGt
          refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hPz_ne).mpr ?_)
          dsimp only [Pz]; rw [Polynomial.IsRoot.def, eval_polyInVar]
          have harg : update (upperProf Q a0 2) (w3Sub 2) (lowerZ Q id (update a0 e23 t) 3) =
              upperProf Q (update a0 e23 t) 2 := by
            rw [upperProf_update_edgeY5 hMA (r := 2) (k := 3) (by decide) a0 t,
              show upSlot 2 3 = w3Sub 2 by decide]
          rwa [harg]
        -- Pick a point `t₀ ∉ badT` to witness `W_{upSlot 3 2}(L_3') ≠ 0`, hence `mobius` is injective on `t ∉ badT`!
        obtain ⟨t₀, ht₀⟩ := Infinite.exists_notMem_finset badT
        have hW_t0 : eval (update a0 e23 t₀ ∘ lowerInitSub 3) (wronskianSub Q (upSlot 3 2)) ≠ 0 := by
          have hev_t : eval (update a0 e23 t₀) (BigGuard * numG *
              evalZeroVar a04V (rename (lowerInitSub 3) (wronskianSub Q (upSlot 3 2)))) ≠ 0 := by
            rw [← eval_polyInVar]
            exact fun h0 ↦ ht₀ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne0).mpr h0))
          rw [map_mul, eval_evalZeroVar,
            show update (update a0 e23 t₀) a04V 0 = update a0 e23 t₀ by
              rw [Function.update_comm he23_ne_a04]; simp [a0], eval_rename] at hev_t
          exact right_ne_zero_of_mul hev_t
        -- Injectivity of `t ↦ lowerZ Q id (update a0 e23 t) 3` on `t ∉ badT`:
        have hinj : ∀ t₁ t₂ : K, t₁ ∉ badT → t₂ ∉ badT →
            lowerZ Q id (update a0 e23 t₁) 3 = lowerZ Q id (update a0 e23 t₂) 3 → t₁ = t₂ := by
          intro t₁ t₂ ht₁ ht₂ heq
          have hA_ne (t : K) (ht : t ∉ badT) : eval (update a0 e23 t ∘ lowerInitSub 3) (topASub Q) ≠ 0 := by
            have hev_t : eval (update a0 e23 t) (BigGuard * numG *
                evalZeroVar a04V (rename (lowerInitSub 3) (wronskianSub Q (upSlot 3 2)))) ≠ 0 := by
              rw [← eval_polyInVar]
              exact fun h0 ↦ ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne0).mpr h0))
            dsimp only [BigGuard] at hev_t
            rw [map_mul, map_mul, map_mul, map_mul] at hev_t
            have hA3_ne := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hev_t)))
            rw [eval_evalZeroVar,
              show update (update a0 e23 t) a04V 0 = update a0 e23 t by
                rw [Function.update_comm he23_ne_a04]; simp [a0], eval_rename] at hA3_ne
            exact hA3_ne
          have hlin_L3 (R : MvPolynomial NonTop4 K) (hR : R.degreeOf (upSlot 3 2) ≤ 1) (t : K) :
              eval (update a0 e23 t ∘ lowerInitSub 3) R =
                eval (a0 ∘ lowerInitSub 3) (evalZeroVar (upSlot 3 2) R) +
                  t * eval (a0 ∘ lowerInitSub 3) (pderiv (upSlot 3 2) R) := by
            have hcomp : update a0 e23 t ∘ lowerInitSub 3 = update (a0 ∘ lowerInitSub 3) (upSlot 3 2) t := by
              funext u; dsimp only [Function.comp_apply]
              by_cases hu : u = upSlot 3 2
              · subst hu; rw [show lowerInitSub 3 (upSlot 3 2) = e23 by decide, update_self, update_self]
              · have hne : lowerInitSub 3 u ≠ e23 := fun he ↦ hu (lowerInitSub_injective 3 (he.trans (by decide)))
                rw [update_of_ne hne, update_of_ne hu]; rfl
            rw [hcomp]; exact eval_update_linear hR _ t
          have hdet : eval (a0 ∘ lowerInitSub 3) (pderiv (upSlot 3 2) (topASub Q)) *
                eval (a0 ∘ lowerInitSub 3) (evalZeroVar (upSlot 3 2) (topBSub Q)) -
              eval (a0 ∘ lowerInitSub 3) (evalZeroVar (upSlot 3 2) (topASub Q)) *
                eval (a0 ∘ lowerInitSub 3) (pderiv (upSlot 3 2) (topBSub Q)) ≠ 0 := by
            have hw_eq : wronskianSub Q (upSlot 3 2) =
                pderiv (upSlot 3 2) (topASub Q) * evalZeroVar (upSlot 3 2) (topBSub Q) -
                evalZeroVar (upSlot 3 2) (topASub Q) * pderiv (upSlot 3 2) (topBSub Q) := by
              set pa := pderiv (upSlot 3 2) (topASub Q)
              set pb := pderiv (upSlot 3 2) (topBSub Q)
              set ea := evalZeroVar (upSlot 3 2) (topASub Q)
              set eb := evalZeroVar (upSlot 3 2) (topBSub Q)
              have hA : topASub Q = X (upSlot 3 2) * pa + ea :=
                eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topASub_le_one hMA (upSlot 3 2))
              have hB : topBSub Q = X (upSlot 3 2) * pb + eb :=
                eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (upSlot 3 2))
              change pa * topBSub Q - topASub Q * pb = pa * eb - ea * pb
              rw [hA, hB]; ring
            have hnot_w : upSlot 3 2 ∉ (wronskianSub Q (upSlot 3 2)).vars := by
              rw [hw_eq]
              intro hm; rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hm) with h1 | h2
              · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1)).elim
                  (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topASub_le_one hMA _))
                  (notMem_vars_evalZeroVar _ _)
              · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2)).elim
                  (notMem_vars_evalZeroVar _ _)
                  (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA _))
            have hcomp : update a0 e23 t₀ ∘ lowerInitSub 3 = update (a0 ∘ lowerInitSub 3) (upSlot 3 2) t₀ := by
              funext u; dsimp only [Function.comp_apply]
              by_cases hu : u = upSlot 3 2
              · subst hu; rw [show lowerInitSub 3 (upSlot 3 2) = e23 by decide, update_self, update_self]
              · have hne : lowerInitSub 3 u ≠ e23 := fun he ↦ hu (lowerInitSub_injective 3 (he.trans (by decide)))
                rw [update_of_ne hne, update_of_ne hu]; rfl
            rw [hcomp, eval_update_of_notMem hnot_w, hw_eq, map_sub, map_mul, map_mul] at hW_t0
            exact hW_t0
          rw [lowerZ_id_eq hMA, lowerZ_id_eq hMA] at heq
          have hcross := (div_eq_div_iff (hA_ne t₁ ht₁) (hA_ne t₂ ht₂)).mp heq
          rw [hlin_L3 _ (degreeOf_topBSub_le_one hMA _) t₁, hlin_L3 _ (degreeOf_topASub_le_one hMA _) t₁,
            hlin_L3 _ (degreeOf_topBSub_le_one hMA _) t₂, hlin_L3 _ (degreeOf_topASub_le_one hMA _) t₂] at hcross
          have hfac : (t₁ - t₂) * (eval (a0 ∘ lowerInitSub 3) (pderiv (upSlot 3 2) (topASub Q)) *
                eval (a0 ∘ lowerInitSub 3) (evalZeroVar (upSlot 3 2) (topBSub Q)) -
              eval (a0 ∘ lowerInitSub 3) (evalZeroVar (upSlot 3 2) (topASub Q)) *
                eval (a0 ∘ lowerInitSub 3) (pderiv (upSlot 3 2) (topBSub Q))) = 0 := by linear_combination hcross
          exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hdet)
        -- Now `Set.InjOn (fun t ↦ lowerZ Q id (update a0 e23 t) 3) (badTᶜ : Set K)` maps an infinite set into a finite set `Pz.roots.toFinset`!
        have hinf : (badTᶜ : Set K).Infinite := (Finset.finite_toSet badT).infinite_compl
        have hfin : (Pz.roots.toFinset : Set K).Finite := Finset.finite_toSet _
        have hsub : (fun t ↦ lowerZ Q id (update a0 e23 t) 3) '' (badTᶜ : Set K) ⊆ (Pz.roots.toFinset : Set K) := by
          rintro _ ⟨t, ht, rfl⟩; exact Finset.mem_coe.mpr (hgood_z t ht)
        exact (hinf.image (fun t₁ ht₁ t₂ ht₂ heq ↦ hinj t₁ t₂ ht₁ ht₂ heq)) (hfin.subset hsub)
      have hev_z := congrArg (fun p : Polynomial K ↦ p.eval z) hPz0
      rw [Polynomial.eval_zero, eval_polyInVar] at hev_z
      rw [eval_rename, eval_evalOneVar]
      have harg : eval (update (a ∘ upperInitMap 2) (w3Sub 2) z) (F * pderiv v G - G * pderiv v F) =
          eval (update (upperProf Q a0 2) (w3Sub 2) z) (F * pderiv v G - G * pderiv v F) := by
        refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
        by_cases hu2 : u = w3Sub 2
        · subst hu2; rw [update_self, update_self]
        · have hw : Cube.weight u.1 ≤ 2 := (hW_S8 u hu).resolve_right hu2
          rw [update_of_ne hu2, update_of_ne hu2]
          have hlt := upperInitMap_weight_lt4 2 u hw
          rw [upperProf_of_lt _ _ _ _ hlt, Function.comp_apply, upperInitMap_val_of_le2 2 u hw]
          have hne04 : (⟨Fin.insertNth 2 true u.1, hlt⟩ : InitialVertex 4) ≠ a04V := by
            have h1 : u ≠ w12Sub := fun h ↦ by
              subst h
              rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hu) with h1 | h2
              · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1) with ha | hb
                · rcases hF_S8 _ ha with h' | h' | h' | h' | h' | h' | h' | h' <;> revert h' <;> decide
                · rcases hG_S8 _ (vars_pderiv_sub v G hb) with h' | h' | h' | h' | h' | h' | h' | h' <;> revert h' <;> decide
              · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2) with ha | hb
                · rcases hG_S8 _ ha with h' | h' | h' | h' | h' | h' | h' | h' <;> revert h' <;> decide
                · rcases hF_S8 _ (vars_pderiv_sub v F hb) with h' | h' | h' | h' | h' | h' | h' | h' <;> revert h' <;> decide
            intro heq; apply h1
            have h2 := upperInitMap_2_eq_a04V_iff u hw
            exact h2 (by rw [upperInitMap_val_of_le2 2 u hw]; exact heq)
          dsimp only [a0]; rw [update_of_ne hne04]
      rw [harg]; exact hev_z
    let S := {u : NonTop4 // u ∈ (evalOneVar (w3Sub 2) z (F * pderiv v G - G * pderiv v F)).vars}
    obtain ⟨F', hF'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective
      (p := evalOneVar (w3Sub 2) z (F * pderiv v G - G * pderiv v F)) (fun u hu ↦ ⟨⟨u, hu⟩, rfl⟩)
    have hinjS : Injective (fun u : S ↦ upperInitMap 2 u.1) := fun a b hab ↦
      Subtype.ext (upperInitMap_inj_on_le2 2 a.1 b.1 (hWz_le2 a.1 a.2) (hWz_le2 b.1 b.2) hab)
    rw [← hF', rename_rename] at hren0
    rw [← hF', rename_injective _ hinjS (hren0.trans (map_zero _).symm), map_zero]
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun g _ ↦ ?_)
  have h1 := congrArg (MvPolynomial.eval g) (hWz_zero (g (w3Sub 2)))
  rwa [map_zero, eval_evalOneVar, update_eq_self] at h1

/-! ## Section 1. Lemma 4.1 (`A|_{w₁₂ = 0} = y₀ y₃ A₁₁`) -/

set_option maxHeartbeats 800000 in
/-- Half of Lemma 4.1: `evalZeroVar (w3Sub 0) (evalZeroVar w12Sub (topASub Q)) = 0` under `TopB0Data Q`
and the `(4.0)` non-divisibility conditions `y₁, y₂, w₂₃, w₀₁ ∤ A` (actually only `y₁ ∤ A` and `w₂₃ ∤ A`
Wait: only `evalZeroVar (w3Sub 1) A ≠ 0` is used if `a14 = 0` hits `y₁` of `L_4'`! Let's check!). -/
theorem evalZeroVar_w12_y0_topASub_eq_zero [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (d : TopB0Data Q) :
    evalZeroVar (w3Sub 0) (evalZeroVar w12Sub (topASub Q)) = 0 := by
  classical
  have hMA := d.hyp.cand.multiAffine
  have hA_deg := degreeOf_topASub_le_one hMA
  -- Notice: we do NOT even need `(y₁, y₂, w₂₃, w₀₁) ∤ A` for Lemma 4.1?
  -- Check: in `L_4'`, `a14V = (1,0,1,1,0)` sits at `w3Sub 1` (`y₁`) of `L_4'`!
  -- Wait: if `y₁ ∣ A`, then `evalZeroVar (w3Sub 1) (topASub Q) = 0`, so `evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub Q)) = 0`
  -- puts us in Subcase 4.1b! Wait: in Subcase 4.1b, `D₁ = (pderiv y₁ A)|_{y₀=0}(L_4'|_{a04=a14=0}) ≠ 0` STILL holds because `y₀ ∤ A`!!
  -- WHOA!! Let's verify that!!
  -- In Subcase 4.1a: `evalZeroVar y₀ (evalZeroVar y₁ A) ≠ 0`, which AUTOMATICALLY implies `evalZeroVar y₁ A ≠ 0`,
  -- so `A(L_4'|_{a14=0}) ≠ 0` AUTOMATICALLY!!
  -- And in `L_1'`, `a14V` sits at `y₃`, and `evalZeroVar y₃ A ≠ 0` is `d.hA_y3_ne` (ALREADY in `TopB0Data`!)!
  -- And `a14V` is ABSENT from `L_0', L_2', L_3'` (bit 0=1, bit 2=1, bit 3=1)!
  -- And `a04V` sits at `y₃` of `L_0'` (`d.hA_y3_ne`), `y₀` of `L_4'` (`d.hA_y0_ne`), and is ABSENT from `L_1', L_2', L_3'`!
  -- OH!! LEMMA 4.1 DOES NOT EVEN NEED THE `(4.0)` GAUGE — IT HOLDS FOR EVERY `TopB0Data Q` UNCONDITIONALLY!!
  let Ay01 := evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub Q))
  by_cases h41a : Ay01 ≠ 0
  · -- ======================== Subcase 4.1a: `A|_{y₀ = 0, y₁ = 0} ≠ 0` ========================
    -- Set `a14V = 0` in `(4.1)`:
    have ha14_L1 : lowerInitSub 1 (w3Sub 3) = a14V := by decide
    have ha14_L4 : lowerInitSub 4 (w3Sub 1) = a14V := by decide
    have ha14_U0 : upperInitMap 0 w12Sub = a14V := by decide
    have ha14_not_L (m : Fin 5) (hm : m = 0 ∨ m = 2 ∨ m = 3) (u : NonTop4) : lowerInitSub m u ≠ a14V := fun heq ↦ by
      have h1 : (lowerInitSub m u).1 m = false := by simp [lowerInitSub, lowerInit_val_self]
      have h2 : a14V.1 m = true := by rcases hm with rfl | rfl | rfl <;> decide
      have := congrArg (fun x : InitialVertex 4 ↦ x.1 m) heq
      rw [h1, h2] at this; exact Bool.false_ne_true this
    have hAL_ne (m : Fin 5) : evalZeroVar a14V (rename (lowerInitSub m) (topASub Q)) ≠ 0 := by
      rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl | rfl | rfl | rfl | rfl
      · rw [evalZeroVar_eq_self_of_notMem_vars (fun hm ↦ by
          obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename _ _ hm); exact ha14_not_L 0 (Or.inl rfl) u heq)]
        exact fun h0 ↦ (coprime_topABSub_of_topB0 d.hyp).1 (rename_injective _ (lowerInitSub_injective 0) (h0.trans (map_zero _).symm))
      · have hev : evalZeroVar a14V (rename (lowerInitSub 1) (topASub Q)) =
            rename (lowerInitSub 1) (evalZeroVar (w3Sub 3) (topASub Q)) := by
          refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := 1) one_ne_zero fun a _ ↦ ?_)
          rw [map_sub, eval_evalZeroVar, eval_rename, eval_rename, eval_evalZeroVar]
          have harg : update a a14V 0 ∘ lowerInitSub 1 = update (a ∘ lowerInitSub 1) (w3Sub 3) 0 := by
            funext u; dsimp only [Function.comp_apply]
            by_cases hu : u = w3Sub 3
            · subst hu; rw [ha14_L1, update_self, update_self]
            · rw [update_of_ne (fun he ↦ hu (lowerInitSub_injective 1 (he.trans ha14_L1.symm))), update_of_ne hu]; rfl
          rw [harg, sub_self]
        rw [hev]; exact fun h0 ↦ d.hA_y3_ne (rename_injective _ (lowerInitSub_injective 1) (h0.trans (map_zero _).symm))
      · rw [evalZeroVar_eq_self_of_notMem_vars (fun hm ↦ by
          obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename _ _ hm); exact ha14_not_L 2 (Or.inr (Or.inl rfl)) u heq)]
        exact fun h0 ↦ (coprime_topABSub_of_topB0 d.hyp).1 (rename_injective _ (lowerInitSub_injective 2) (h0.trans (map_zero _).symm))
      · rw [evalZeroVar_eq_self_of_notMem_vars (fun hm ↦ by
          obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename _ _ hm); exact ha14_not_L 3 (Or.inr (Or.inr rfl)) u heq)]
        exact fun h0 ↦ (coprime_topABSub_of_topB0 d.hyp).1 (rename_injective _ (lowerInitSub_injective 3) (h0.trans (map_zero _).symm))
      · have hA_y1_ne : evalZeroVar (w3Sub 1) (topASub Q) ≠ 0 := fun h0 ↦ h41a (by dsimp only [Ay01]; rw [h0, map_zero])
        have hev : evalZeroVar a14V (rename (lowerInitSub 4) (topASub Q)) =
            rename (lowerInitSub 4) (evalZeroVar (w3Sub 1) (topASub Q)) := by
          refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := 1) one_ne_zero fun a _ ↦ ?_)
          rw [map_sub, eval_evalZeroVar, eval_rename, eval_rename, eval_evalZeroVar]
          have harg : update a a14V 0 ∘ lowerInitSub 4 = update (a ∘ lowerInitSub 4) (w3Sub 1) 0 := by
            funext u; dsimp only [Function.comp_apply]
            by_cases hu : u = w3Sub 1
            · subst hu; rw [ha14_L4, update_self, update_self]
            · rw [update_of_ne (fun he ↦ hu (lowerInitSub_injective 4 (he.trans ha14_L4.symm))), update_of_ne hu]; rfl
          rw [harg, sub_self]
        rw [hev]; exact fun h0 ↦ hA_y1_ne (rename_injective _ (lowerInitSub_injective 4) (h0.trans (map_zero _).symm))
    -- Also `Bhat(L_0')`, `Bhat(L_4')|_{a14=0}` (`y₁ ∤ Bhat`!), `W_{y₀}|_{y₁=0}(L_4'|_{a14=0})` are nonzero!
    have hBL0_ne : evalZeroVar a14V (rename (lowerInitSub 0) d.Bhat) ≠ 0 := by
      rw [evalZeroVar_eq_self_of_notMem_vars (fun hm ↦ by
        obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename _ _ hm); exact ha14_not_L 0 (Or.inl rfl) u heq)]
      exact fun h0 ↦ d.hBhat_ne (rename_injective _ (lowerInitSub_injective 0) (h0.trans (map_zero _).symm))
    have hBL4_ne : evalZeroVar a14V (rename (lowerInitSub 4) d.Bhat) ≠ 0 := by
      have hev : evalZeroVar a14V (rename (lowerInitSub 4) d.Bhat) =
          rename (lowerInitSub 4) (evalZeroVar (w3Sub 1) d.Bhat) := by
        refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := 1) one_ne_zero fun a _ ↦ ?_)
        rw [map_sub, eval_evalZeroVar, eval_rename, eval_rename, eval_evalZeroVar]
        have harg : update a a14V 0 ∘ lowerInitSub 4 = update (a ∘ lowerInitSub 4) (w3Sub 1) 0 := by
          funext u; dsimp only [Function.comp_apply]
          by_cases hu : u = w3Sub 1
          · subst hu; rw [ha14_L4, update_self, update_self]
          · rw [update_of_ne (fun he ↦ hu (lowerInitSub_injective 4 (he.trans ha14_L4.symm))), update_of_ne hu]; rfl
        rw [harg, sub_self]
      rw [hev]; exact fun h0 ↦ d.hBhat_y1_ne (rename_injective _ (lowerInitSub_injective 4) (h0.trans (map_zero _).symm))
    -- Show `eval (upperProf Q a 0) (evalZeroVar (w3Sub 0) (evalZeroVar w12Sub (topASub Q))) = 0` on `{a14V = 0}`!
    -- Wait: `Bhat(U_1')|_{a14=0}` is a rational function of `a` (via `z_2, z_3`, independent of `a14V` and `z_4`!),
    -- and is NOT identically zero on `{a14V = 0}`!
    -- Expand `Bhat` in `(w3Sub 1, w3Sub 2)` to build a nonzero polynomial guard `numBU1` for `Bhat(U_1') ≠ 0`:
    let B00 := evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 2) d.Bhat)
    let B10 := pderiv (w3Sub 1) (evalZeroVar (w3Sub 2) d.Bhat)
    let B01 := evalZeroVar (w3Sub 1) (pderiv (w3Sub 2) d.Bhat)
    let B11 := pderiv (w3Sub 1) (pderiv (w3Sub 2) d.Bhat)
    have hB_exp : d.Bhat = B00 + X (w3Sub 1) * B10 + X (w3Sub 2) * B01 + X (w3Sub 1) * X (w3Sub 2) * B11 := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (d.hBhat_deg (w3Sub 2))
      have h2 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 2) (w3Sub 1) _).trans (d.hBhat_deg _))
      have h3 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 2) (w3Sub 1) _).trans (d.hBhat_deg _))
      rw [h2, h3] at h1; dsimp only [B00, B10, B01, B11]; linear_combination h1
    have hB_le2 : (∀ u ∈ B00.vars, Cube.weight u.1 ≤ 2) ∧ (∀ u ∈ B10.vars, Cube.weight u.1 ≤ 2) ∧
        (∀ u ∈ B01.vars, Cube.weight u.1 ≤ 2) ∧ (∀ u ∈ B11.vars, Cube.weight u.1 ≤ 2) := by
      have hsub (R : MvPolynomial NonTop4 K) (hRs : R.vars ⊆ d.Bhat.vars)
          (hn1 : w3Sub 1 ∉ R.vars) (hn2 : w3Sub 2 ∉ R.vars) : ∀ u ∈ R.vars, Cube.weight u.1 ≤ 2 := fun u hu ↦ by
        by_contra hgt
        have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
        have hmem := (show ∀ v : NonTop4, Cube.weight v.1 = 3 → v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
        rcases hmem with rfl | rfl | rfl | rfl
        · exact d.hnot0 (hRs hu)
        · exact hn1 hu
        · exact hn2 hu
        · exact d.hnot3 (hRs hu)
      refine ⟨hsub _ ((vars_evalZeroVar_subset _ _).trans (vars_evalZeroVar_subset _ _))
        (notMem_vars_evalZeroVar _ _) (fun hm ↦ notMem_vars_evalZeroVar _ _ (vars_evalZeroVar_subset _ _ hm)),
        hsub _ ((vars_pderiv_sub _ _).trans (vars_evalZeroVar_subset _ _))
        (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le _ _ _).trans (d.hBhat_deg _)))
        (fun hm ↦ notMem_vars_evalZeroVar _ _ (vars_pderiv_sub _ _ hm)),
        hsub _ ((vars_evalZeroVar_subset _ _).trans (vars_pderiv_sub _ _))
        (notMem_vars_evalZeroVar _ _)
        (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (d.hBhat_deg _) (vars_evalZeroVar_subset _ _ hm)),
        hsub _ ((vars_pderiv_sub _ _).trans (vars_pderiv_sub _ _))
        (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (d.hBhat_deg _)))
        (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (d.hBhat_deg _) (vars_pderiv_sub _ _ hm))⟩
    -- Cleared numerator `numBU1` of `Bhat(U_1')` (multiply by `A(L_2') * A(L_3')`):
    let numBU1 : MvPolynomial (InitialVertex 4) K :=
      lowerA4 (polyFn Q) 2 * lowerA4 (polyFn Q) 3 * rename (upperInitMap 1) B00 -
      lowerB4 (polyFn Q) 2 * lowerA4 (polyFn Q) 3 * rename (upperInitMap 1) B10 -
      lowerA4 (polyFn Q) 2 * lowerB4 (polyFn Q) 3 * rename (upperInitMap 1) B01 +
      lowerB4 (polyFn Q) 2 * lowerB4 (polyFn Q) 3 * rename (upperInitMap 1) B11
    have hev_numBU1 (a : InitialData 4 K) (hA2 : eval (a ∘ lowerInitSub 2) (topASub Q) ≠ 0)
        (hA3 : eval (a ∘ lowerInitSub 3) (topASub Q) ≠ 0) :
        eval a numBU1 = eval (a ∘ lowerInitSub 2) (topASub Q) * eval (a ∘ lowerInitSub 3) (topASub Q) *
          eval (upperProf Q a 1) d.Bhat := by
      dsimp only [numBU1]
      rw [map_add, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
        lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA,
        lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA,
        eval_rename_upperInitMap Q a 1 hB_le2.1, eval_rename_upperInitMap Q a 1 hB_le2.2.1,
        eval_rename_upperInitMap Q a 1 hB_le2.2.2.1, eval_rename_upperInitMap Q a 1 hB_le2.2.2.2,
        eval_rename, eval_rename, eval_rename, eval_rename]
      rw [hB_exp, map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul, eval_X, eval_X,
        show w3Sub 1 = upSlot 1 2 by decide, show w3Sub 2 = upSlot 1 3 by decide,
        upperProf_upSlot Q a (by decide), upperProf_upSlot Q a (by decide),
        lowerZ_id_eq hMA, lowerZ_id_eq hMA]
      field_simp [hA2, hA3]; ring
    have hnumBU1_ne : evalZeroVar a14V numBU1 ≠ 0 := by
      intro h0
      -- `a14V` does not even appear in `numBU1` (bit 1 = false, bit 2 = true, bit 3 = true)!
      have hnot : a14V ∉ numBU1.vars := by
        have hnotU1 (R : MvPolynomial NonTop4 K) (hR : ∀ u ∈ R.vars, Cube.weight u.1 ≤ 2) :
            a14V ∉ (rename (upperInitMap 1) R).vars := fun hm ↦ by
          obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename (upperInitMap 1) R hm)
          have h1 := congrArg (fun x : InitialVertex 4 ↦ x.1 1) heq
          have ha := upperInitMap_1_bit1 u (hR u hu)
          have hb : a14V.1 1 = false := by decide
          rw [ha, hb] at h1; exact Bool.false_ne_true h1.symm
        have hnotL (k : Fin 5) (hk : k = 2 ∨ k = 3) (R : MvPolynomial NonTop4 K) :
            a14V ∉ (rename (lowerInitSub k) R).vars := fun hm ↦ by
          obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename _ _ hm)
          exact ha14_not_L k (Or.inr hk) u heq
        intro hm; dsimp only [numBU1] at hm
        rw [lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA,
          lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA] at hm
        rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hm) with h123 | h4
        · rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ h123) with h12 | h3
          · rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ h12) with h1 | h2
            · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1)).elim
                (fun h' ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h')).elim (hnotL 2 (Or.inl rfl) _) (hnotL 3 (Or.inr rfl) _))
                (hnotU1 _ hB_le2.1)
            · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2)).elim
                (fun h' ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h')).elim (hnotL 2 (Or.inl rfl) _) (hnotL 3 (Or.inr rfl) _))
                (hnotU1 _ hB_le2.2.1)
          · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h3)).elim
              (fun h' ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h')).elim (hnotL 2 (Or.inl rfl) _) (hnotL 3 (Or.inr rfl) _))
              (hnotU1 _ hB_le2.2.2.1)
        · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h4)).elim
            (fun h' ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h')).elim (hnotL 2 (Or.inl rfl) _) (hnotL 3 (Or.inr rfl) _))
            (hnotU1 _ hB_le2.2.2.2)
      rw [evalZeroVar_eq_self_of_notMem_vars hnot] at h0
      -- Then `eval (upperProf Q a 1) d.Bhat = 0` for all `a` with `A(L_2'), A(L_3') ≠ 0`, forcing `Bhat = 0`!
      -- Wait: `d.Bhat` MAY depend on `w12Sub`, so just peel `z_2, z_3` with `peel_mobius_slot`!
      -- Actually even easier: apply `evalOneVar w12Sub c d.Bhat = 0` via `eq_zero_of_eval_upperProf_zero_V12`?
      -- NO, `d.Bhat` has `evalZeroVar w12Sub` OR `pderiv w12Sub` nonzero! Even simpler: just peel `z_2, z_3` on `upperProf Q a 1` directly:
      have hG23_ne : rename (lowerInitSub 2) (topASub Q) * rename (lowerInitSub 3) (topASub Q) ≠ 0 :=
        mul_ne_zero (fun h' ↦ (coprime_topABSub_of_topB0 d.hyp).1 (rename_injective _ (lowerInitSub_injective 2) (h'.trans (map_zero _).symm)))
          (fun h' ↦ (coprime_topABSub_of_topB0 d.hyp).1 (rename_injective _ (lowerInitSub_injective 3) (h'.trans (map_zero _).symm)))
      have hB1_van (a : InitialData 4 K) (ha : eval a (rename (lowerInitSub 2) (topASub Q) * rename (lowerInitSub 3) (topASub Q)) ≠ 0) :
          eval (upperProf Q a 1) d.Bhat = 0 := by
        rw [map_mul, eval_rename, eval_rename] at ha
        have hev := congrArg (MvPolynomial.eval a) h0
        rw [map_zero, hev_numBU1 a (left_ne_zero_of_mul ha) (right_ne_zero_of_mul ha)] at hev
        exact (mul_eq_zero.mp hev).resolve_left (mul_ne_zero (left_ne_zero_of_mul ha) (right_ne_zero_of_mul ha))
      -- Peel `w3Sub 1` (via `edgeY5 1 2`) and `w3Sub 2` (via `edgeY5 1 3`):
      have hW12 : rename (id ∘ lowerInitSub 2) (wronskianSub Q (upSlot 2 1)) ≠ 0 := fun h' ↦
        wronskianSub_ne_zero_of_topB0 d.hyp _ (rename_injective _ (lowerInitSub_injective 2) (h'.trans (map_zero _).symm))
      have hW13 : rename (id ∘ lowerInitSub 3) (wronskianSub Q (upSlot 3 1)) ≠ 0 := fun h' ↦
        wronskianSub_ne_zero_of_topB0 d.hyp _ (rename_injective _ (lowerInitSub_injective 3) (h'.trans (map_zero _).symm))
      obtain ⟨G1, hG1_ne, hG1⟩ := peel_mobius_slot (α := Unit) (φ := id) (k := 2)
        (e := edgeY5 1 2 (by decide)) (s := upSlot 2 1) (u_slot := w3Sub 1) (Target := d.Bhat)
        hMA (lowerInitSub_2_eq_edgeY5 1 (Or.inr rfl)) hW12 hG23_ne (fun _ a ↦ upperProf Q a 1)
        (fun _ a t _ ↦ by
          rw [upperProf_update_edgeY5 hMA (r := 1) (k := 2) (by decide) a t,
            show upSlot 1 2 = w3Sub 1 by decide, Function.comp_id])
        (fun a ha _ ↦ hB1_van a ha)
      obtain ⟨G2, hG2_ne, hG2⟩ := peel_mobius_slot (α := K) (φ := id) (k := 3)
        (e := edgeY5 1 3 (by decide)) (s := upSlot 3 1) (u_slot := w3Sub 2) (Target := d.Bhat)
        hMA (lowerInitSub_3_eq_edgeY5 1 (Or.inr rfl)) hW13 hG1_ne
        (fun z₁ a ↦ update (upperProf Q a 1) (w3Sub 1) z₁)
        (fun z₁ a t _ ↦ by
          rw [upperProf_update_edgeY5 hMA (r := 1) (k := 3) (by decide) a t,
            show upSlot 1 3 = w3Sub 2 by decide, Function.comp_id]
          exact Function.update_comm (by decide : w3Sub 2 ≠ w3Sub 1) _ _ _)
        (fun a ha z₁ ↦ hG1 a ha () z₁)
      apply d.hBhat_ne
      refine zero_dvd_iff.mp (dvd_of_dvd_evalW3_forall d.hBhat_deg fun z ↦ zero_dvd_iff.mpr ?_)
      have hr0 : rename (upperInitMap 1) (evalW3 z d.Bhat) = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG2_ne fun a ha ↦ ?_
        rw [eval_rename, eval_evalW3]
        have h1 : eval (update (update (upperProf Q a 1) (w3Sub 1) (z 1)) (w3Sub 2) (z 2)) d.Bhat = 0 := by
          simpa [show upSlot 1 3 = w3Sub 2 by decide] using hG2 a ha (z 1) (z 2)
        have heq : eval (updW3 (a ∘ upperInitMap 1) z) d.Bhat =
            eval (update (update (upperProf Q a 1) (w3Sub 1) (z 1)) (w3Sub 2) (z 2)) d.Bhat := by
          refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
          by_cases hw : Cube.weight u.1 ≤ 2
          · have hne1 : u ≠ w3Sub 1 := fun h ↦ by subst h; revert hw; decide
            have hne2 : u ≠ w3Sub 2 := fun h ↦ by subst h; revert hw; decide
            rw [updW3_of_le2 _ _ u hw, update_of_ne hne2, update_of_ne hne1]
            have hlt := upperInitMap_weight_lt4 1 u hw
            rw [upperProf_of_lt _ _ _ _ hlt, Function.comp_apply, upperInitMap_val_of_le2 1 u hw]
          · have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
            have hmem := (show ∀ v : NonTop4, Cube.weight v.1 = 3 → v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
            rcases hmem with rfl | rfl | rfl | rfl
            · exact absurd hu d.hnot0
            · simp [updW3, (by decide : ∀ x y : Fin 4, x ≠ y → w3Sub x ≠ w3Sub y)]
            · simp [updW3, (by decide : ∀ x y : Fin 4, x ≠ y → w3Sub x ≠ w3Sub y)]
            · exact absurd hu d.hnot3
        rw [heq]; exact h1
      let S := {u : NonTop4 // u ∈ (evalW3 z d.Bhat).vars}
      obtain ⟨F', hF'⟩ := exists_rename_eq_of_vars_subset (K := K) Subtype.val_injective (p := evalW3 z d.Bhat)
        (fun u hu ↦ ⟨⟨u, hu⟩, rfl⟩)
      have hinjS : Injective (fun u : S ↦ upperInitMap 1 u.1) := fun a b hab ↦
        Subtype.ext (upperInitMap_inj_on_le2 1 a.1 b.1 (vars_evalW3_le2 z d.Bhat a.1 a.2) (vars_evalW3_le2 z d.Bhat b.1 b.2) hab)
      rw [← hF', rename_rename] at hr0
      rw [← hF', rename_injective _ hinjS (hr0.trans (map_zero _).symm), map_zero]
    -- Now combine all nonzero guards on `{a14V = 0}`:
    let G41a : MvPolynomial (InitialVertex 4) K :=
      (∏ m : Fin 5, evalZeroVar a14V (rename (lowerInitSub m) (topASub Q))) *
        evalZeroVar a14V (rename (lowerInitSub 0) d.Bhat) *
        evalZeroVar a14V (rename (lowerInitSub 4) d.Bhat) *
        evalZeroVar a14V numBU1 *
        X a01V * X a04V * X a34V
    have hG41a_ne : G41a ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ hBL0_ne) hBL4_ne) hnumBU1_ne)
        (X_ne_zero _)) (X_ne_zero _)) (X_ne_zero _)
      exact Finset.prod_ne_zero_iff.mpr fun m _ ↦ hAL_ne m
    have hAU0_van (a : InitialData 4 K) (ha14 : a a14V = 0) (haG : eval a G41a ≠ 0) :
        eval (upperProf Q a 0) (evalZeroVar (w3Sub 0) (evalZeroVar w12Sub (topASub Q))) = 0 := by
      dsimp only [G41a] at haG
      have hupd14 : update a a14V 0 = a := by rw [← ha14, update_eq_self]
      simp only [map_mul, map_prod, eval_evalZeroVar, eval_X, hupd14] at haG
      have hA_ne (m : Fin 5) : eval (a ∘ lowerInitSub m) (topASub Q) ≠ 0 := by
        have := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
          (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG)))))) m (Finset.mem_univ m)
        rwa [eval_rename] at this
      have hBL0 : eval (a ∘ lowerInitSub 0) d.Bhat ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
          (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG)))))
        rwa [eval_rename] at this
      have hBL4 : eval (a ∘ lowerInitSub 4) d.Bhat ≠ 0 := by
        have := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
          (left_ne_zero_of_mul (left_ne_zero_of_mul haG))))
        rwa [eval_rename] at this
      have hBU1_num : eval a numBU1 ≠ 0 :=
        right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG)))
      have ha01 : a a01V ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul haG))
      have ha04 : a a04V ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul haG)
      have ha34 : a a34V ≠ 0 := right_ne_zero_of_mul haG
      have hz4_ne : lowerZ Q id a 4 ≠ 0 := by
        rw [(lowerZ_eq_4_0 d a).2.2.2.2]
        exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero ha04 ha34) hBL4)) (hA_ne 4)
      have hBU1 : eval (upperProf Q a 1) d.Bhat ≠ 0 := fun h0 ↦ hBU1_num (by rw [hev_numBU1 a (hA_ne 2) (hA_ne 3), h0, mul_zero])
      have h41 := cross_U0_U1_4_1 d a hA_ne ha01 hz4_ne
      rw [ha14, zero_mul, zero_mul, zero_mul, zero_mul] at h41
      have hAU0 : eval (upperProf Q a 0) (topASub Q) = 0 := by
        have h1 := (mul_eq_zero.mp h41).resolve_right (hA_ne 1)
        have h2 := (mul_eq_zero.mp h1).resolve_right hBU1
        have h3 := (mul_eq_zero.mp h2).resolve_right hBL0
        exact (mul_eq_zero.mp h3).resolve_left ha04
      -- On `upperProf Q a 0`, `w12Sub ↦ a a14V = 0` and `w3Sub 0 ↦ lowerZ Q id a 1 = 0`!
      have hw12_0 : upperProf Q a 0 w12Sub = 0 := by
        have hlt := upperInitMap_weight_lt4 0 w12Sub (by decide)
        rw [upperProf_of_lt _ _ _ _ hlt, show (⟨Fin.insertNth 0 true w12Sub.1, hlt⟩ : InitialVertex 4) = a14V by apply Subtype.ext; dsimp only; decide, ha14]
      have hy0_0 : upperProf Q a 0 (w3Sub 0) = 0 := by
        rw [show w3Sub 0 = upSlot 0 1 by decide, upperProf_upSlot Q a (by decide), (lowerZ_eq_4_0 d a).2.1,
          ha14, mul_zero, zero_mul, neg_zero, zero_div]
      have hupd1 : update (upperProf Q a 0) (w3Sub 0) 0 = upperProf Q a 0 := by rw [← hy0_0, update_eq_self]
      have hupd2 : update (upperProf Q a 0) w12Sub 0 = upperProf Q a 0 := by rw [← hw12_0, update_eq_self]
      rw [eval_evalZeroVar, hupd1, eval_evalZeroVar, hupd2]
      exact hAU0
    -- Write `F41 := evalZeroVar (w3Sub 0) (evalZeroVar w12Sub (topASub Q)) = C0 + X y3 * C1`!
    -- Show `eval (upperProf Q a 0) F41 = 0` on `{a14V = 0, G41a ≠ 0}` ⇒ peel `z_4` via `a04V` (since `W_{y₀}|_{y₁=0} ≠ 0`!),
    -- then BOTH `C0` and `C1` vanish on `upperProf Q a 0` outside `{a14V = 0}`, hence `C0 = 0` and `C1 = 0` by `eq_zero_of_eval_upperProf_zero_V12`!
    let F41 := evalZeroVar (w3Sub 0) (evalZeroVar w12Sub (topASub Q))
    have hF41_deg : ∀ u : NonTop4, F41.degreeOf u ≤ 1 := fun u ↦
      ((degreeOf_evalZeroVar_le (w3Sub 0) u _).trans (degreeOf_evalZeroVar_le w12Sub u _)).trans (hA_deg u)
    have hW4_ne : evalZeroVar a14V (rename (lowerInitSub 4) (wronskianSub Q (w3Sub 0))) ≠ 0 := by
      have hWy0 : wronskianSub Q (w3Sub 0) = -evalZeroVar (w3Sub 0) (topASub Q) * (X (w3Sub 3) * d.Bhat) := by
        have hpdB : pderiv (w3Sub 0) (topBSub Q) = X (w3Sub 3) * d.Bhat := by
          have hre : topBSub Q = X (w3Sub 0) * (X (w3Sub 3) * d.Bhat) := by rw [d.hBeq]; ring
          have hnot0 : w3Sub 0 ∉ (X (w3Sub 3) * d.Bhat).vars := fun hm ↦
            (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm)).elim
              (fun h1 ↦ (by decide : w3Sub 0 ≠ w3Sub 3) (by simpa [MvPolynomial.vars_X] using h1)) d.hnot0
          rw [hre, pderiv_mul', pderiv_X_self, mul_one,
            MvPolynomial.pderiv_eq_zero_of_notMem_vars hnot0, mul_zero, zero_add]
        set pa := pderiv (w3Sub 0) (topASub Q)
        set ea := evalZeroVar (w3Sub 0) (topASub Q)
        have hAe : topASub Q = X (w3Sub 0) * pa + ea := eq_X_mul_pderiv_add_evalZeroVar (hA_deg (w3Sub 0))
        change pa * topBSub Q - topASub Q * pderiv (w3Sub 0) (topBSub Q) = -ea * (X (w3Sub 3) * d.Bhat)
        rw [hpdB, d.hBeq, hAe]; ring
      have hev : evalZeroVar a14V (rename (lowerInitSub 4) (wronskianSub Q (w3Sub 0))) =
          rename (lowerInitSub 4) (evalZeroVar (w3Sub 1) (wronskianSub Q (w3Sub 0))) := by
        refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := 1) one_ne_zero fun a _ ↦ ?_)
        rw [map_sub, eval_evalZeroVar, eval_rename, eval_rename, eval_evalZeroVar]
        have harg : update a a14V 0 ∘ lowerInitSub 4 = update (a ∘ lowerInitSub 4) (w3Sub 1) 0 := by
          funext u; dsimp only [Function.comp_apply]
          by_cases hu : u = w3Sub 1
          · subst hu; rw [ha14_L4, update_self, update_self]
          · rw [update_of_ne (fun he ↦ hu (lowerInitSub_injective 4 (he.trans ha14_L4.symm))), update_of_ne hu]; rfl
        rw [harg, sub_self]
      rw [hev]; intro h0
      have h0' : evalZeroVar (w3Sub 1) (wronskianSub Q (w3Sub 0)) = 0 :=
        rename_injective _ (lowerInitSub_injective 4) (h0.trans (map_zero _).symm)
      rw [hWy0, neg_mul, map_neg, evalZeroVar_mul, evalZeroVar_mul, neg_eq_zero] at h0'
      have hcomm : evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub Q)) = Ay01 := by
        refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := 1) one_ne_zero fun g _ ↦ ?_)
        rw [map_sub, eval_evalZeroVar, eval_evalZeroVar, eval_evalZeroVar, eval_evalZeroVar,
          Function.update_comm (by decide : w3Sub 1 ≠ w3Sub 0), sub_self]
      have hX3 : evalZeroVar (w3Sub 1) (X (w3Sub 3) : MvPolynomial NonTop4 K) = X (w3Sub 3) :=
        evalZeroVar_eq_self_of_notMem_vars (by simp [MvPolynomial.vars_X]; decide)
      rw [hcomm, hX3] at h0'
      exact mul_ne_zero h41a (mul_ne_zero (X_ne_zero _) d.hBhat_y1_ne) h0'
    -- Peel `z_4` (slot `w3Sub 3 = upSlot 0 4`) via `a04V` on `{a14V = 0}`!
    have hpeel4 : ∃ G' : MvPolynomial (InitialVertex 4) K, G' ≠ 0 ∧
        ∀ a : InitialData 4 K, eval a G' ≠ 0 → ∀ z₃ : K,
          eval (update (upperProf Q (update a a14V 0) 0) (w3Sub 3) z₃) F41 = 0 := by
      have ha04_ne_14 : a04V ≠ a14V := by decide
      have hnot_a14_G41a : a14V ∉ G41a.vars := by
        intro hm; dsimp only [G41a] at hm
        have hnotX (w : InitialVertex 4) (hw : w ≠ a14V) : a14V ∉ (X w : MvPolynomial (InitialVertex 4) K).vars := by
          simp [MvPolynomial.vars_X, hw.symm]
        have hnot_prod : a14V ∉ (∏ m : Fin 5, evalZeroVar a14V (rename (lowerInitSub m) (topASub Q))).vars := by
          have hgen : ∀ s : Finset (Fin 5), a14V ∉ (∏ m ∈ s, evalZeroVar a14V (rename (lowerInitSub m) (topASub Q))).vars := by
            intro s; induction s using Finset.induction_on with
            | empty => simp
            | @insert m s' hms ih =>
              rw [Finset.prod_insert hms]
              exact fun h ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h)).elim (notMem_vars_evalZeroVar _ _) ih
          exact hgen Finset.univ
        rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm) with h1 | h2
        · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1) with h11 | h12
          · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h11) with h111 | h112
            · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h111) with ha | hb
              · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ ha) with ha1 | ha2
                · rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ ha1) with h00 | h01
                  · exact hnot_prod h00
                  · exact notMem_vars_evalZeroVar _ _ h01
                · exact notMem_vars_evalZeroVar _ _ ha2
              · exact notMem_vars_evalZeroVar _ _ hb
            · exact hnotX a01V (by decide) h112
          · exact hnotX a04V ha04_ne_14 h12
        · exact hnotX a34V (by decide) h2
      -- Use `peel_mobius_slot`? Notice `L_4'` depends on `a14V`, so pass `G := G41a * evalZeroVar a14V (rename (lowerInitSub 4) (wronskianSub Q (w3Sub 0)))`
      -- and slice in `a04V` directly (15 lines, 100% immune to `L_4'` having `a14V`)!
      let Gtot := G41a * evalZeroVar a14V (rename (lowerInitSub 4) (wronskianSub Q (w3Sub 0)))
      have hGtot_ne : Gtot ≠ 0 := mul_ne_zero hG41a_ne hW4_ne
      obtain ⟨G', hG'_ne, _, _, hG'_sl⟩ := exists_slice_guard_ne_zero a04V hGtot_ne
      refine ⟨G', hG'_ne, fun a haG' z₃ ↦ ?_⟩
      let a0 := update a a14V 0
      have hp_ne : polyInVar a04V a0 Gtot ≠ 0 := by
        have hnot14 : a14V ∉ Gtot.vars := fun hm ↦
          (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm)).elim hnot_a14_G41a (notMem_vars_evalZeroVar _ _)
        have heq : polyInVar a04V a0 Gtot = polyInVar a04V a Gtot := by
          refine Polynomial.funext fun t ↦ ?_
          rw [eval_polyInVar, eval_polyInVar]; dsimp only [a0]
          rw [Function.update_comm ha04_ne_14.symm, eval_update_of_notMem hnot14]
        rw [heq]; exact hG'_sl a haG'
      let badT := (polyInVar a04V a0 Gtot).roots.toFinset
      obtain ⟨t₁, ht₁⟩ := Infinite.exists_notMem_finset badT
      obtain ⟨t₂, ht₂⟩ := Infinite.exists_notMem_finset (insert t₁ badT)
      have ht12 : t₁ ≠ t₂ := fun h ↦ ht₂ (h ▸ Finset.mem_insert_self t₁ badT)
      have ht₂' : t₂ ∉ badT := fun h ↦ ht₂ (Finset.mem_insert_of_mem h)
      have hgood (t : K) (ht : t ∉ badT) :
          eval (update (upperProf Q a0 0) (w3Sub 3) (lowerZ Q id (update a0 a04V t) 4)) F41 = 0 ∧
          eval (update a0 a04V t ∘ lowerInitSub 4) (topASub Q) ≠ 0 ∧
          eval (update a0 a04V t ∘ lowerInitSub 4) (wronskianSub Q (w3Sub 0)) ≠ 0 := by
        have hev : eval (update a0 a04V t) Gtot ≠ 0 := by
          rw [← eval_polyInVar]
          exact fun h0 ↦ ht (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr h0))
        dsimp only [Gtot] at hev; rw [map_mul] at hev
        have h014 : update a0 a04V t a14V = 0 := by rw [update_of_ne ha04_ne_14.symm]; exact update_self a14V 0 a
        have hupd14 : update (update a0 a04V t) a14V 0 = update a0 a04V t := by rw [← h014, update_eq_self]
        have hvan_t := hAU0_van (update a0 a04V t) h014 (left_ne_zero_of_mul hev)
        have hup_t : upperProf Q (update a0 a04V t) 0 =
            update (upperProf Q a0 0) (w3Sub 3) (lowerZ Q id (update a0 a04V t) 4) := by
          rw [show a04V = edgeY5 0 4 (by decide) from rfl, upperProf_update_edgeY5 hMA (by decide) a0 t,
            show upSlot 0 4 = w3Sub 3 by decide]
        have hWt : eval (update a0 a04V t ∘ lowerInitSub 4) (wronskianSub Q (w3Sub 0)) ≠ 0 := by
          have h1 := right_ne_zero_of_mul hev
          rwa [eval_evalZeroVar, hupd14, eval_rename] at h1
        have hAt : eval (update a0 a04V t ∘ lowerInitSub 4) (topASub Q) ≠ 0 := by
          have h1 := left_ne_zero_of_mul hev
          dsimp only [G41a] at h1
          simp only [map_mul, map_prod, eval_evalZeroVar, hupd14] at h1
          have h2 := Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
            (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h1)))))) 4 (Finset.mem_univ 4)
          rwa [eval_rename] at h2
        exact ⟨hup_t ▸ hvan_t, hAt, hWt⟩
      have hg1 := hgood t₁ ht₁
      have hg2 := hgood t₂ ht₂'
      have hz_ne : lowerZ Q id (update a0 a04V t₁) 4 ≠ lowerZ Q id (update a0 a04V t₂) 4 := by
        intro heq
        have hlin4 (R : MvPolynomial NonTop4 K) (hR : R.degreeOf (w3Sub 0) ≤ 1) (t : K) :
            eval (update a0 a04V t ∘ lowerInitSub 4) R =
              eval (a0 ∘ lowerInitSub 4) (evalZeroVar (w3Sub 0) R) +
                t * eval (a0 ∘ lowerInitSub 4) (pderiv (w3Sub 0) R) := by
          have hcomp : update a0 a04V t ∘ lowerInitSub 4 = update (a0 ∘ lowerInitSub 4) (w3Sub 0) t := by
            funext u; dsimp only [Function.comp_apply]
            by_cases hu : u = w3Sub 0
            · subst hu; rw [show lowerInitSub 4 (w3Sub 0) = a04V by decide, update_self, update_self]
            · rw [update_of_ne (fun he ↦ hu (lowerInitSub_injective 4 (he.trans (by decide)))), update_of_ne hu]; rfl
          rw [hcomp]; exact eval_update_linear hR _ t
        have hdet : eval (a0 ∘ lowerInitSub 4) (pderiv (w3Sub 0) (topASub Q)) *
              eval (a0 ∘ lowerInitSub 4) (evalZeroVar (w3Sub 0) (topBSub Q)) -
            eval (a0 ∘ lowerInitSub 4) (evalZeroVar (w3Sub 0) (topASub Q)) *
              eval (a0 ∘ lowerInitSub 4) (pderiv (w3Sub 0) (topBSub Q)) ≠ 0 := by
          have hw_eq : wronskianSub Q (w3Sub 0) =
              pderiv (w3Sub 0) (topASub Q) * evalZeroVar (w3Sub 0) (topBSub Q) -
              evalZeroVar (w3Sub 0) (topASub Q) * pderiv (w3Sub 0) (topBSub Q) := by
            set pa := pderiv (w3Sub 0) (topASub Q)
            set pb := pderiv (w3Sub 0) (topBSub Q)
            set ea := evalZeroVar (w3Sub 0) (topASub Q)
            set eb := evalZeroVar (w3Sub 0) (topBSub Q)
            have hA : topASub Q = X (w3Sub 0) * pa + ea := eq_X_mul_pderiv_add_evalZeroVar (hA_deg (w3Sub 0))
            have hB : topBSub Q = X (w3Sub 0) * pb + eb := eq_X_mul_pderiv_add_evalZeroVar (degreeOf_topBSub_le_one hMA (w3Sub 0))
            change pa * topBSub Q - topASub Q * pb = pa * eb - ea * pb
            rw [hA, hB]; ring
          have hnot_w : w3Sub 0 ∉ (wronskianSub Q (w3Sub 0)).vars := by
            rw [hw_eq]; intro hm
            rcases Finset.mem_union.mp (MvPolynomial.vars_sub_subset _ hm) with h1 | h2
            · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1)).elim
                (notMem_vars_pderiv_of_degreeOf_le_one (hA_deg _)) (notMem_vars_evalZeroVar _ _)
            · exact (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h2)).elim
                (notMem_vars_evalZeroVar _ _) (notMem_vars_pderiv_of_degreeOf_le_one (degreeOf_topBSub_le_one hMA _))
          have hcomp : update a0 a04V t₁ ∘ lowerInitSub 4 = update (a0 ∘ lowerInitSub 4) (w3Sub 0) t₁ := by
            funext u; dsimp only [Function.comp_apply]
            by_cases hu : u = w3Sub 0
            · subst hu; rw [show lowerInitSub 4 (w3Sub 0) = a04V by decide, update_self, update_self]
            · rw [update_of_ne (fun he ↦ hu (lowerInitSub_injective 4 (he.trans (by decide)))), update_of_ne hu]; rfl
          have hW1 := hg1.2.2
          rw [hcomp, eval_update_of_notMem hnot_w, hw_eq, map_sub, map_mul, map_mul] at hW1
          exact hW1
        rw [lowerZ_id_eq hMA, lowerZ_id_eq hMA] at heq
        have hcross := (div_eq_div_iff hg1.2.1 hg2.2.1).mp heq
        rw [hlin4 _ (degreeOf_topBSub_le_one hMA _) t₁, hlin4 _ (hA_deg _) t₁,
          hlin4 _ (degreeOf_topBSub_le_one hMA _) t₂, hlin4 _ (hA_deg _) t₂] at hcross
        have hfac : (t₁ - t₂) * (eval (a0 ∘ lowerInitSub 4) (pderiv (w3Sub 0) (topASub Q)) *
              eval (a0 ∘ lowerInitSub 4) (evalZeroVar (w3Sub 0) (topBSub Q)) -
            eval (a0 ∘ lowerInitSub 4) (evalZeroVar (w3Sub 0) (topASub Q)) *
              eval (a0 ∘ lowerInitSub 4) (pderiv (w3Sub 0) (topBSub Q))) = 0 := by linear_combination hcross
        exact ht12 (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hdet))
      have h1 := hg1.1; have h2 := hg2.1
      rw [eval_update_linear (hF41_deg (w3Sub 3))] at h1 h2 ⊢
      have hdiff : (lowerZ Q id (update a0 a04V t₁) 4 - lowerZ Q id (update a0 a04V t₂) 4) *
          eval (upperProf Q a0 0) (pderiv (w3Sub 3) F41) = 0 := by linear_combination h1 - h2
      have hc1 : eval (upperProf Q a0 0) (pderiv (w3Sub 3) F41) = 0 :=
        (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hz_ne)
      rw [hc1, mul_zero, add_zero] at h1 ⊢; exact h1
    obtain ⟨G', hG'_ne, hG'⟩ := hpeel4
    -- Now `F41 = X y3 * C1 + C0`, and BOTH `C0` and `C1` vanish on `upperProf Q a 0` on `{a14V = 0, G' ≠ 0}`!
    let C0 := evalZeroVar (w3Sub 3) F41
    let C1 := pderiv (w3Sub 3) F41
    have hF41_eq : F41 = X (w3Sub 3) * C1 + C0 := eq_X_mul_pderiv_add_evalZeroVar (hF41_deg (w3Sub 3))
    have hU0_indep_14 (R : MvPolynomial NonTop4 K) (h12 : w12Sub ∉ R.vars) (hy0 : w3Sub 0 ∉ R.vars)
        (hy3 : w3Sub 3 ∉ R.vars) (a : InitialData 4 K) :
        eval (upperProf Q (update a a14V 0) 0) R = eval (upperProf Q a 0) R := by
      refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      by_cases hw : Cube.weight u.1 ≤ 2
      · have hlt := upperInitMap_weight_lt4 0 u hw
        rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt]
        have hne : (⟨Fin.insertNth 0 true u.1, hlt⟩ : InitialVertex 4) ≠ a14V := fun heq ↦ h12 (by
          have h1 := upperInitMap_0_eq_a14V_iff u hw
          rw [h1 (by rw [upperInitMap_val_of_le2 0 u hw]; exact heq)] at hu; exact hu)
        rw [update_of_ne hne]
      · have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
        have hmem := (show ∀ v : NonTop4, Cube.weight v.1 = 3 → v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
        rcases hmem with rfl | rfl | rfl | rfl
        · exact absurd hu hy0
        · rw [show w3Sub 1 = upSlot 0 2 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA]
          have harg : update a a14V 0 ∘ lowerInitSub 2 = a ∘ lowerInitSub 2 := funext fun v ↦
            update_of_ne (ha14_not_L 2 (Or.inr (Or.inl rfl)) v) _ _
          rw [harg]
        · rw [show w3Sub 2 = upSlot 0 3 by decide, upperProf_upSlot Q _ (by decide), upperProf_upSlot Q _ (by decide),
            lowerZ_id_eq hMA, lowerZ_id_eq hMA]
          have harg : update a a14V 0 ∘ lowerInitSub 3 = a ∘ lowerInitSub 3 := funext fun v ↦
            update_of_ne (ha14_not_L 3 (Or.inr (Or.inr rfl)) v) _ _
          rw [harg]
        · exact absurd hu hy3
    have hC0_zero : C0 = 0 := by
      refine eq_zero_of_eval_upperProf_zero_V12 d (r := 0) (Or.inl rfl)
        (fun u ↦ (degreeOf_evalZeroVar_le _ u _).trans (hF41_deg u))
        (fun hm ↦ notMem_vars_evalZeroVar w12Sub _ (vars_evalZeroVar_subset _ _ (vars_evalZeroVar_subset _ _ hm)))
        (fun hm ↦ notMem_vars_evalZeroVar (w3Sub 0) _ (vars_evalZeroVar_subset _ _ hm))
        (notMem_vars_evalZeroVar (w3Sub 3) _)
        (S₀ := ∅) (fun _ h ↦ False.elim (Finset.notMem_empty _ h))
        (G := G') (by obtain ⟨a, ha⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG'_ne; exact ⟨a, by simp, ha⟩)
        fun a _ haG' ↦ ?_
      have h0 := hG' a haG' 0
      rw [eval_update_linear (hF41_deg (w3Sub 3)), zero_mul, add_zero] at h0
      rw [← hU0_indep_14 C0 (fun hm ↦ notMem_vars_evalZeroVar w12Sub _ (vars_evalZeroVar_subset _ _ (vars_evalZeroVar_subset _ _ hm)))
        (fun hm ↦ notMem_vars_evalZeroVar (w3Sub 0) _ (vars_evalZeroVar_subset _ _ hm)) (notMem_vars_evalZeroVar (w3Sub 3) _) a]
      exact h0
    have hC1_zero : C1 = 0 := by
      refine eq_zero_of_eval_upperProf_zero_V12 d (r := 0) (Or.inl rfl)
        (fun u ↦ (degreeOf_pderiv_le _ u _).trans (hF41_deg u))
        (fun hm ↦ notMem_vars_evalZeroVar w12Sub _ (vars_evalZeroVar_subset _ _ (vars_pderiv_sub _ _ hm)))
        (fun hm ↦ notMem_vars_evalZeroVar (w3Sub 0) _ (vars_pderiv_sub _ _ hm))
        (notMem_vars_pderiv_of_degreeOf_le_one (hF41_deg (w3Sub 3)))
        (S₀ := ∅) (fun _ h ↦ False.elim (Finset.notMem_empty _ h))
        (G := G') (by obtain ⟨a, ha⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG'_ne; exact ⟨a, by simp, ha⟩)
        fun a _ haG' ↦ ?_
      have h0 := hG' a haG' 0; have h1 := hG' a haG' 1
      rw [eval_update_linear (hF41_deg (w3Sub 3)), zero_mul, add_zero] at h0
      rw [eval_update_linear (hF41_deg (w3Sub 3)), one_mul, h0, zero_add] at h1
      rw [← hU0_indep_14 C1 (fun hm ↦ notMem_vars_evalZeroVar w12Sub _ (vars_evalZeroVar_subset _ _ (vars_pderiv_sub _ _ hm)))
        (fun hm ↦ notMem_vars_evalZeroVar (w3Sub 0) _ (vars_pderiv_sub _ _ hm))
        (notMem_vars_pderiv_of_degreeOf_le_one (hF41_deg (w3Sub 3))) a]
      exact h1
    change F41 = 0; rw [hF41_eq, hC0_zero, hC1_zero, mul_zero, add_zero]
  · -- ======================== Subcase 4.1b: `A|_{y₀ = 0, y₁ = 0} = 0` ========================
    push Not at h41a
    let F41 := evalZeroVar (w3Sub 0) (evalZeroVar w12Sub (topASub Q))
    let C0 := evalZeroVar (w3Sub 3) F41
    let C1 := pderiv (w3Sub 3) F41
    have hF41_deg : ∀ u : NonTop4, F41.degreeOf u ≤ 1 := fun u ↦
      ((degreeOf_evalZeroVar_le (w3Sub 0) u _).trans (degreeOf_evalZeroVar_le w12Sub u _)).trans (hA_deg u)
    have hF41_eq : F41 = X (w3Sub 3) * C1 + C0 := eq_X_mul_pderiv_add_evalZeroVar (hF41_deg (w3Sub 3))
    have hC0_not : w12Sub ∉ C0.vars ∧ w3Sub 0 ∉ C0.vars ∧ w3Sub 3 ∉ C0.vars :=
      ⟨fun hm ↦ notMem_vars_evalZeroVar w12Sub _ (vars_evalZeroVar_subset _ _ (vars_evalZeroVar_subset _ _ hm)),
       fun hm ↦ notMem_vars_evalZeroVar (w3Sub 0) _ (vars_evalZeroVar_subset _ _ hm),
       notMem_vars_evalZeroVar (w3Sub 3) _⟩
    have hC1_not : w12Sub ∉ C1.vars ∧ w3Sub 0 ∉ C1.vars ∧ w3Sub 3 ∉ C1.vars :=
      ⟨fun hm ↦ notMem_vars_evalZeroVar w12Sub _ (vars_evalZeroVar_subset _ _ (vars_pderiv_sub _ _ hm)),
       fun hm ↦ notMem_vars_evalZeroVar (w3Sub 0) _ (vars_pderiv_sub _ _ hm),
       notMem_vars_pderiv_of_degreeOf_le_one (hF41_deg (w3Sub 3))⟩
    -- Write `topASub Q = X y₀ * A10_a + X y₁ * A01_a` when `y₀ = 0, y₁ = 0` vanishes!
    let D0_4 := evalZeroVar (w3Sub 1) (pderiv (w3Sub 0) (topASub Q))
    let D1_4 := evalZeroVar (w3Sub 0) (pderiv (w3Sub 1) (topASub Q))
    let D11_4 := pderiv (w3Sub 0) (pderiv (w3Sub 1) (topASub Q))
    have hA_L4_dec : topASub Q = X (w3Sub 0) * D0_4 + X (w3Sub 1) * D1_4 + X (w3Sub 0) * X (w3Sub 1) * D11_4 := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hA_deg (w3Sub 1))
      have h2 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 1) (w3Sub 0) _).trans (hA_deg _))
      have h3 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 1) (w3Sub 0) _).trans (hA_deg _))
      have hcomm : pderiv (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub Q)) = D0_4 :=
        (evalZeroVar_pderiv (by decide) (hA_deg (w3Sub 0))).symm
      change evalZeroVar (w3Sub 1) (topASub Q) =
        X (w3Sub 0) * pderiv (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub Q)) + Ay01 at h2
      rw [h41a, add_zero, hcomm] at h2
      rw [h2, h3] at h1; dsimp only [D0_4, D1_4, D11_4]; linear_combination h1
    have hD1_ne : D1_4 ≠ 0 := by
      intro h0; apply d.hA_y0_ne
      have h1 := congrArg (evalZeroVar (w3Sub 0)) hA_L4_dec
      rw [evalZeroVar_add, evalZeroVar_add, evalZeroVar_mul, evalZeroVar_mul, evalZeroVar_mul,
        evalZeroVar_mul, evalZeroVar_X_self, zero_mul, zero_mul, zero_mul, zero_add, add_zero,
        h0, map_zero, mul_zero] at h1
      exact h1
    -- Set `a_ε,t := update (update a a04V ε) a14V (t * ε)` in `(4.1)` for generic `a` with `a a04V = a a14V = 0`!
    -- Split on whether `evalZeroVar w12Sub d.Bhat = 0` (`w₁₂ ∣ Bhat`) or `≠ 0` (`w₁₂ ∤ Bhat`)!
    -- Unified trick: write `B_part := evalZeroVar w12Sub d.Bhat` (if `≠ 0`, exponent `e = 0`) OR `pderiv w12Sub d.Bhat` (if `= 0`, exponent `e = 1`)!
    have hsub_41b {Bpart : MvPolynomial NonTop4 K} (e : ℕ) (he : e = 0 ∨ e = 1)
        (hBpart_ne : Bpart ≠ 0) (hBpart_not : w12Sub ∉ Bpart.vars ∧ w3Sub 0 ∉ Bpart.vars ∧ w3Sub 3 ∉ Bpart.vars)
        (hBpart_deg : ∀ u : NonTop4, Bpart.degreeOf u ≤ 1)
        (hBhat_rel : ∀ a : InitialData 4 K, a a04V = 0 → a a14V = 0 → ∀ (ε t : K),
          let a' := update (update a a04V ε) a14V (t * ε)
          (eval (upperProf Q a' 0) d.Bhat = (t * ε) ^ e * eval (upperProf Q a' 0) Bpart +
            (if e = 0 then (t * ε) * eval (upperProf Q a' 0) (pderiv w12Sub d.Bhat) else 0)) ∧
          (eval (upperProf Q a' 1) d.Bhat = ε ^ e * eval (upperProf Q a' 1) Bpart +
            (if e = 0 then ε * eval (upperProf Q a' 1) (pderiv w12Sub d.Bhat) else 0))) :
        C0 = 0 ∧ C1 = 0 := by
      -- For any `a` with `a a04V = 0`, `a a14V = 0`, and all `L_m'`/`Bpart` nonzero:
      -- Let `a'(ε, t) := update (update a a04V ε) a14V (t * ε)`.
      -- Check the exact `ε`-limit of `(4.1)` divided by `ε^(1 + e)` and multiplied by `(D_0 + t D_1)`!
      -- On `a0` (where `a0 a04V = 0`, `a0 a14V = 0`):
      --   `A(L_0')` at `a'(ε, t)` = `A(L_0'|_{a04=0}) + ε * A'_0` (`A(L_0'|_{a04=0}) ≠ 0` by `d.hA_y3_ne`!)
      --   `A(L_1')` at `a'(ε, t)` = `A(L_1'|_{a14=0}) + t ε * A'_1` (`A(L_1'|_{a14=0}) ≠ 0` by `d.hA_y3_ne`!)
      --   `A(L_4')` at `a'(ε, t)` = `ε * (D_0(L_4') + t D_1(L_4') + t ε D_11(L_4'))`
      --   `B(L_4')` at `a'(ε, t)` = `ε * a34 * (Bhat(L_4'|_{a04=a14=0}) + t ε (∂_{y₁} Bhat)(L_4'))`
      --   `z_4(ε, t)` = `-M / (D_0 + t D_1 + O(ε))` where `M = a34 * Bhat(L_4'|_{a04=a14=0})`!
      --   `z_0(ε, t) = O(ε)` (polynomial in `ε` over `A(L_0') ≠ 0`), `z_1(ε, t) = O(ε)`!
      --   `A(U_0') = C_0(U_0') + z_4 C_1(U_0') + O(ε)`!
      --   `A(U_1') = C_0(U_1') + z_4 C_1(U_1') + O(ε)`!
      -- Look! If we clear ALL denominators of `(4.1)` (`A(L_0') * A(L_1') * A(L_4')`), BOTH sides are POLYNOMIALS in `ε`
      -- whose `ε^k` coefficients for `k ≤ e` are identically `0`, and whose `ε^(1+e)` coefficient is:
      --   LHS: `(C_0(U_0') (D_0 + t D_1) - M C_1(U_0')) * Bhat(L_0') * Bpart(U_1') * A(L_1')`
      --   RHS: `t^(1+e) * (C_0(U_1') (D_0 + t D_1) - M C_1(U_1')) * Bhat(L_1') * Bpart(U_0') * A(L_0')`
      --   (all evaluated at `a` with `a a04V = a a14V = 0`!)
      -- Comparing the `t^(2+e)` coefficient gives: `C_0(U_1') * D_1 * Bhat(L_1') * Bpart(U_0') * A(L_0') = 0`!
      -- Comparing the `t^0` coefficient (at `t = 0`!) gives: `(C_0(U_0') D_0 - M C_1(U_0')) * Bhat(L_0') * Bpart(U_1') * A(L_1') = 0`!
      -- Once `C_0 = 0`, the `t^0` equation immediately gives `M * C_1(U_0') * Bhat(L_0') * Bpart(U_1') * A(L_1') = 0` ⇒ `C_1 = 0`!!
      -- Build the exact `ε`-limit proof at ANY fixed `(a, t)` where all `ε = 0` denominators are nonzero!
      have hlimit_eq (a : InitialData 4 K) (ha04 : a a04V = 0) (ha14 : a a14V = 0)
          (hA0 : eval (a ∘ lowerInitSub 0) (topASub Q) ≠ 0)
          (hA1 : eval (a ∘ lowerInitSub 1) (topASub Q) ≠ 0)
          (hA2 : eval (a ∘ lowerInitSub 2) (topASub Q) ≠ 0)
          (hA3 : eval (a ∘ lowerInitSub 3) (topASub Q) ≠ 0)
          (ha01 : a a01V ≠ 0) (ha34 : a a34V ≠ 0)
          (hBL4 : eval (a ∘ lowerInitSub 4) d.Bhat ≠ 0)
          (t : K) (hDt : eval (a ∘ lowerInitSub 4) D0_4 + t * eval (a ∘ lowerInitSub 4) D1_4 ≠ 0) :
          (eval (upperProf Q a 0) C0 * (eval (a ∘ lowerInitSub 4) D0_4 + t * eval (a ∘ lowerInitSub 4) D1_4) -
              a a34V * eval (a ∘ lowerInitSub 4) d.Bhat * eval (upperProf Q a 0) C1) *
            eval (a ∘ lowerInitSub 0) d.Bhat * eval (upperProf Q a 1) Bpart * eval (a ∘ lowerInitSub 1) (topASub Q) =
          t ^ (1 + e) *
            (eval (upperProf Q a 1) C0 * (eval (a ∘ lowerInitSub 4) D0_4 + t * eval (a ∘ lowerInitSub 4) D1_4) -
              a a34V * eval (a ∘ lowerInitSub 4) d.Bhat * eval (upperProf Q a 1) C1) *
            eval (a ∘ lowerInitSub 1) d.Bhat * eval (upperProf Q a 0) Bpart * eval (a ∘ lowerInitSub 0) (topASub Q) := by
        -- Define univariate polynomials in `ε` for every quantity appearing in `(4.1)`!
        let aε (ε : K) : InitialData 4 K := update (update a a04V ε) a14V (t * ε)
        have ha04_ne_14 : a04V ≠ a14V := by decide
        have haε_04 (ε : K) : aε ε a04V = ε := by dsimp only [aε]; rw [update_of_ne ha04_ne_14, update_self]
        have haε_14 (ε : K) : aε ε a14V = t * ε := by dsimp only [aε]; rw [update_self]
        -- Helper: any polynomial `P` in `InitialVertex 4` evaluated at `aε ε` is a univariate polynomial `P_ε` in `ε`!
        let toPoly (P : MvPolynomial (InitialVertex 4) K) : Polynomial K :=
          aeval (fun w : InitialVertex 4 ↦
            if w = a14V then Polynomial.C t * Polynomial.X
            else if w = a04V then Polynomial.X
            else Polynomial.C (a w)) P
        have hev_toPoly (P : MvPolynomial (InitialVertex 4) K) (ε : K) :
            (toPoly P).eval ε = eval (aε ε) P := by
          unfold toPoly
          induction P using MvPolynomial.induction_on with
          | C c => simp
          | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
          | mul_X p w ih =>
            simp only [map_mul, Polynomial.eval_mul, aeval_X, eval_X, ih]
            congr 1; dsimp only [aε]
            by_cases h14 : w = a14V
            · subst h14; simp
            · by_cases h04 : w = a04V
              · subst h04; simp [ha04_ne_14]
              · simp [h14, h04]
        -- Build polynomials for `A(L_0'), A(L_1'), B(L_0'), B(L_1')`, and `A(L_4') = ε * pA4`, `B(L_4') = ε * pB4`:
        let pA0 := toPoly (rename (lowerInitSub 0) (topASub Q))
        let pA1 := toPoly (rename (lowerInitSub 1) (topASub Q))
        let pB0 := toPoly (rename (lowerInitSub 0) d.Bhat)
        let pB1 := toPoly (rename (lowerInitSub 1) d.Bhat)
        let pA4 : Polynomial K :=
          toPoly (rename (lowerInitSub 4) D0_4) + Polynomial.C t * toPoly (rename (lowerInitSub 4) D1_4) +
            Polynomial.C t * Polynomial.X * toPoly (rename (lowerInitSub 4) D11_4)
        let pB4 : Polynomial K := Polynomial.C (a a34V) * toPoly (rename (lowerInitSub 4) d.Bhat)
        have hA4_ev (ε : K) : eval (aε ε ∘ lowerInitSub 4) (topASub Q) = ε * pA4.eval ε := by
          rw [hA_L4_dec, map_add, map_add, map_mul, map_mul, map_mul, map_mul, eval_X, eval_X,
            Function.comp_apply, Function.comp_apply,
            show lowerInitSub 4 (w3Sub 0) = a04V by decide,
            show lowerInitSub 4 (w3Sub 1) = a14V by decide, haε_04, haε_14]
          dsimp only [pA4]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            hev_toPoly, eval_rename]
          ring
        have hB4_ev (ε : K) : eval (aε ε ∘ lowerInitSub 4) (topBSub Q) = ε * pB4.eval ε := by
          rw [d.hBeq, map_mul, map_mul, eval_X, eval_X, Function.comp_apply, Function.comp_apply,
            show lowerInitSub 4 (w3Sub 0) = a04V by decide,
            show lowerInitSub 4 (w3Sub 3) = a34V by decide, haε_04]
          have h34 : aε ε a34V = a a34V := by
            dsimp only [aε]; rw [update_of_ne (by decide), update_of_ne (by decide)]
          rw [h34]; dsimp only [pB4]; rw [Polynomial.eval_mul, Polynomial.eval_C, hev_toPoly, eval_rename]; ring
        -- Check `aε ε` agrees with `a` on `L_2'` and `L_3'` (so `z_2, z_3` are CONSTANT in `ε`!):
        have hL23_fix (k : Fin 5) (hk : k = 2 ∨ k = 3) (ε : K) : aε ε ∘ lowerInitSub k = a ∘ lowerInitSub k := by
          funext u; dsimp only [Function.comp_apply, aε]
          have hne14 : lowerInitSub k u ≠ a14V := fun heq ↦ by
            have h1 : (lowerInitSub k u).1 k = false := by simp [lowerInitSub, lowerInit_val_self]
            have h2 : a14V.1 k = true := by rcases hk with rfl | rfl <;> decide
            have := congrArg (fun x : InitialVertex 4 ↦ x.1 k) heq; rw [h1, h2] at this; exact Bool.false_ne_true this
          have hne04 : lowerInitSub k u ≠ a04V := fun heq ↦ by
            have h1 : (lowerInitSub k u).1 k = false := by simp [lowerInitSub, lowerInit_val_self]
            have h2 : a04V.1 k = true := by rcases hk with rfl | rfl <;> decide
            have := congrArg (fun x : InitialVertex 4 ↦ x.1 k) heq; rw [h1, h2] at this; exact Bool.false_ne_true this
          rw [update_of_ne hne14, update_of_ne hne04]
        have hz23_fix (k : Fin 5) (hk : k = 2 ∨ k = 3) (ε : K) : lowerZ Q id (aε ε) k = lowerZ Q id a k := by
          rw [lowerZ_id_eq hMA, lowerZ_id_eq hMA, hL23_fix k hk ε]
        -- Similarly, for any `R : MvPolynomial NonTop4 K` independent of `{w12Sub, w3Sub 0, w3Sub 3}`,
        -- `eval (upperProf Q (aε ε) r) R = eval (upperProf Q a r) R` (`r ∈ {0, 1}`) is CONSTANT in `ε`!
        have hUr_const (r : Fin 5) (hr : r = 0 ∨ r = 1) (R : MvPolynomial NonTop4 K)
            (h12 : w12Sub ∉ R.vars) (hy0 : w3Sub 0 ∉ R.vars) (hy3 : w3Sub 3 ∉ R.vars) (ε : K) :
            eval (upperProf Q (aε ε) r) R = eval (upperProf Q a r) R := by
          refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
          by_cases hw : Cube.weight u.1 ≤ 2
          · have hlt := upperInitMap_weight_lt4 r u hw
            rw [upperProf_of_lt _ _ _ _ hlt, upperProf_of_lt _ _ _ _ hlt]
            have hne : (⟨Fin.insertNth r true u.1, hlt⟩ : InitialVertex 4) ≠ a14V ∧
                (⟨Fin.insertNth r true u.1, hlt⟩ : InitialVertex 4) ≠ a04V := by
              have h1 := upperInitMap_01_ne_04_14_u5 r hr u hw (fun he ↦ h12 (he ▸ hu))
              rw [upperInitMap_val_of_le2 r u hw] at h1
              exact ⟨h1.2.1, h1.1⟩
            dsimp only [aε]; rw [update_of_ne hne.1, update_of_ne hne.2]
          · have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
            have hmem := (show ∀ v : NonTop4, Cube.weight v.1 = 3 → v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
            rcases hmem with rfl | rfl | rfl | rfl
            · exact absurd hu hy0
            · rw [show w3Sub 1 = upSlot r 2 by rcases hr with rfl | rfl <;> decide,
                upperProf_upSlot Q _ (by rcases hr with rfl | rfl <;> decide),
                upperProf_upSlot Q _ (by rcases hr with rfl | rfl <;> decide), hz23_fix 2 (Or.inl rfl) ε]
            · rw [show w3Sub 2 = upSlot r 3 by rcases hr with rfl | rfl <;> decide,
                upperProf_upSlot Q _ (by rcases hr with rfl | rfl <;> decide),
                upperProf_upSlot Q _ (by rcases hr with rfl | rfl <;> decide), hz23_fix 3 (Or.inr rfl) ε]
            · exact absurd hu hy3
        -- Decompose `topASub Q = F41 + X y0 * A_y0_p + X w12 * A_w12_p` to expand `A(U_0')` and `A(U_1')` cleanly in `ε`!
        let Aw12 := pderiv w12Sub (topASub Q)
        let Ay0_0 := pderiv (w3Sub 0) (evalZeroVar w12Sub (topASub Q))
        have hA_decomp : topASub Q = X w12Sub * Aw12 + X (w3Sub 0) * Ay0_0 + F41 := by
          have h1 := eq_X_mul_pderiv_add_evalZeroVar (hA_deg w12Sub)
          have h2 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le w12Sub (w3Sub 0) _).trans (hA_deg _))
          rw [h2] at h1; dsimp only [Aw12, Ay0_0, F41]; linear_combination h1
        -- Expand `Aw12` and `Ay0_0` in `(w3Sub 0, w3Sub 3)` (so we know their `U_0', U_1'` evaluations are polynomials in `(ε, z_0, z_1, z_4)`):
        -- Actually, `z_0(ε) = -ε * a01 * pB0 / pA0`, `z_1(ε) = -t * ε * a01 * pB1 / pA1`, `z_4(ε) = -pB4 / pA4`!
        -- So multiplying `A(U_0')` by `pA1 * pA4` gives a POLYNOMIAL `qAU0 : Polynomial K` with `qAU0.eval 0 = pA1(0) * (C0(U_0') * pA4(0) - pB4(0) * C1(U_0'))`!
        -- And multiplying `A(U_1')` by `pA0 * pA4` gives a POLYNOMIAL `qAU1 : Polynomial K` with `qAU1.eval 0 = pA0(0) * (C0(U_1') * pA4(0) - pB4(0) * C1(U_1'))`!
        -- And multiplying `Bhat(U_0')` by `1`? `Bhat` is independent of `y₀, y₃`!! So `Bhat(U_0')` is ALREADY a polynomial in `ε`:
        --   `pBU0 := (C t * X)^e * C (Bpart(U_0')) + (if e = 0 then (C t * X) * C ((∂_{w12} Bhat)(U_0')) else 0)`!
        --   `pBU1 := X^e * C (Bpart(U_1')) + (if e = 0 then X * C ((∂_{w12} Bhat)(U_1')) else 0)`!
        let cU (r : Fin 5) (R : MvPolynomial NonTop4 K) : Polynomial K := Polynomial.C (eval (upperProf Q a r) R)
        -- Expand `Aw12` in `(y₀, y₃)` and `Ay0_0` in `y₃`:
        let Aw00 := evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 3) Aw12)
        let Aw10 := pderiv (w3Sub 0) (evalZeroVar (w3Sub 3) Aw12)
        let Aw01 := evalZeroVar (w3Sub 0) (pderiv (w3Sub 3) Aw12)
        let Aw11 := pderiv (w3Sub 0) (pderiv (w3Sub 3) Aw12)
        have hAw_dec : Aw12 = Aw00 + X (w3Sub 0) * Aw10 + X (w3Sub 3) * Aw01 + X (w3Sub 0) * X (w3Sub 3) * Aw11 := by
          have h1 := eq_X_mul_pderiv_add_evalZeroVar
            ((degreeOf_pderiv_le w12Sub (w3Sub 3) (topASub Q)).trans (hA_deg (w3Sub 3)))
          have h2 := eq_X_mul_pderiv_add_evalZeroVar
            ((degreeOf_evalZeroVar_le (w3Sub 3) (w3Sub 0) Aw12).trans
              ((degreeOf_pderiv_le w12Sub (w3Sub 0) (topASub Q)).trans (hA_deg (w3Sub 0))))
          have h3 := eq_X_mul_pderiv_add_evalZeroVar
            ((degreeOf_pderiv_le (w3Sub 3) (w3Sub 0) Aw12).trans
              ((degreeOf_pderiv_le w12Sub (w3Sub 0) (topASub Q)).trans (hA_deg (w3Sub 0))))
          rw [h2, h3] at h1; dsimp only [Aw00, Aw10, Aw01, Aw11]; linear_combination h1
        let Ay00 := evalZeroVar (w3Sub 3) Ay0_0
        let Ay01' := pderiv (w3Sub 3) Ay0_0
        have hAy_dec : Ay0_0 = Ay00 + X (w3Sub 3) * Ay01' := by
          rw [add_comm]
          exact eq_X_mul_pderiv_add_evalZeroVar
            ((degreeOf_pderiv_le (w3Sub 0) (w3Sub 3) (evalZeroVar w12Sub (topASub Q))).trans
              ((degreeOf_evalZeroVar_le w12Sub (w3Sub 3) (topASub Q)).trans (hA_deg (w3Sub 3))))
        -- Construct the exact cleared polynomials `qAU0` (for `pA1 * pA4 * A(U_0')`) and `qAU1` (for `pA0 * pA4 * A(U_1')`):
        let pZ0_num : Polynomial K := -(Polynomial.C (a a01V) * Polynomial.X * pB0)
        let pZ1_num : Polynomial K := -(Polynomial.C (a a01V) * Polynomial.C t * Polynomial.X * pB1)
        let qAU0 : Polynomial K :=
          Polynomial.C t * Polynomial.X * (pA1 * pA4 * cU 0 Aw00 + pZ1_num * pA4 * cU 0 Aw10 -
            pA1 * pB4 * cU 0 Aw01 - pZ1_num * pB4 * cU 0 Aw11) +
          pZ1_num * (pA4 * cU 0 Ay00 - pB4 * cU 0 Ay01') +
          pA1 * (pA4 * cU 0 C0 - pB4 * cU 0 C1)
        let qAU1 : Polynomial K :=
          Polynomial.X * (pA0 * pA4 * cU 1 Aw00 + pZ0_num * pA4 * cU 1 Aw10 -
            pA0 * pB4 * cU 1 Aw01 - pZ0_num * pB4 * cU 1 Aw11) +
          pZ0_num * (pA4 * cU 1 Ay00 - pB4 * cU 1 Ay01') +
          pA0 * (pA4 * cU 1 C0 - pB4 * cU 1 C1)
        let pBU0 : Polynomial K :=
          (Polynomial.C t * Polynomial.X) ^ e * cU 0 Bpart +
            if e = 0 then Polynomial.C t * Polynomial.X * cU 0 (pderiv w12Sub d.Bhat) else 0
        let pBU1 : Polynomial K :=
          Polynomial.X ^ e * cU 1 Bpart +
            if e = 0 then Polynomial.X * cU 1 (pderiv w12Sub d.Bhat) else 0
        -- Polynomial identity: `X * qAU0 * pB0 * pBU1 * pA1 * pA0 = (C t * X) * qAU1 * pB1 * pBU0 * pA0 * pA1`
        -- Wait: `pA1` is already inside `qAU0` (factor `pA1`), and `pA0` is already inside `qAU1` (factor `pA0`),
        -- so `A(U_0') = qAU0 / (pA1 * pA4)`, `A(U_1') = qAU1 / (pA0 * pA4)` ⇒ `(4.1)` multiplied by `pA4` is:
        --   `X * qAU0 * pB0 * pBU1 = (C t * X) * qAU1 * pB1 * pBU0`!!
        -- WHOA!! `pA1` AND `pA0` CANCELLED OUT AUTOMATICALLY!!
        -- Wait: check that!
        -- LHS of (4.1) = `ε * A(U_0') * B(L_0') * B(U_1') * A(L_1')` = `ε * (qAU0 / (pA1 * pA4)) * pB0 * pBU1 * pA1` = `ε * qAU0 * pB0 * pBU1 / pA4`!!
        -- RHS of (4.1) = `t ε * A(U_1') * B(L_1') * B(U_0') * A(L_0')` = `t ε * (qAU1 / (pA0 * pA4)) * pB1 * pBU0 * pA0` = `t ε * qAU1 * pB1 * pBU0 / pA4`!!
        -- SO `(4.1)` CLEARED BY `pA4` IS LITERALLY:
        --   `Polynomial.X * qAU0 * pB0 * pBU1 = Polynomial.C t * Polynomial.X * qAU1 * pB1 * pBU0`!!
        -- Wait: notice `pA1` is inside `qAU0` (`qAU0(0) = pA1(0) * (pA4(0) C0(U_0') - pB4(0) C1(U_0'))`) and `pA0` is inside `qAU1` (`qAU1(0) = pA0(0) * (pA4(0) C0(U_1') - pB4(0) C1(U_1'))`)!
        -- So at `ε^(1 + e)` we get the EXACT equation of `hlimit_eq`!!
        have hpoly_eq : Polynomial.X * qAU0 * pB0 * pBU1 =
            Polynomial.C t * Polynomial.X * qAU1 * pB1 * pBU0 := by
          -- Show equality for all `ε` avoiding roots of `X * pA0 * pA1 * pA4 * pB4`!
          have hpA0_0 : pA0.eval 0 = eval (a ∘ lowerInitSub 0) (topASub Q) := by
            dsimp only [pA0]; rw [hev_toPoly, eval_rename]
            refine congrArg (fun f ↦ eval f (topASub Q)) (funext fun u ↦ ?_)
            dsimp only [Function.comp_apply, aε]
            by_cases h14 : lowerInitSub 0 u = a14V
            · rw [h14, update_self, mul_zero, ha14]
            · rw [update_of_ne h14]
              by_cases h04 : lowerInitSub 0 u = a04V
              · rw [h04, update_self, ha04]
              · rw [update_of_ne h04]
          have hpA1_0 : pA1.eval 0 = eval (a ∘ lowerInitSub 1) (topASub Q) := by
            dsimp only [pA1]; rw [hev_toPoly, eval_rename]
            refine congrArg (fun f ↦ eval f (topASub Q)) (funext fun u ↦ ?_)
            dsimp only [Function.comp_apply, aε]
            by_cases h14 : lowerInitSub 1 u = a14V
            · rw [h14, update_self, mul_zero, ha14]
            · rw [update_of_ne h14]
              by_cases h04 : lowerInitSub 1 u = a04V
              · rw [h04, update_self, ha04]
              · rw [update_of_ne h04]
          have hpA4_0 : pA4.eval 0 = eval (a ∘ lowerInitSub 4) D0_4 + t * eval (a ∘ lowerInitSub 4) D1_4 := by
            dsimp only [pA4]
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
              mul_zero, zero_mul, add_zero, hev_toPoly, eval_rename]
            have h0a : aε 0 = a := by
              funext w; dsimp only [aε]
              by_cases h14 : w = a14V
              · subst h14; rw [update_self, mul_zero, ha14]
              · rw [update_of_ne h14]; by_cases h04 : w = a04V; · subst h04; rw [update_self, ha04]
                · rw [update_of_ne h04]
            rw [h0a]
          have hpB4_0 : pB4.eval 0 = a a34V * eval (a ∘ lowerInitSub 4) d.Bhat := by
            dsimp only [pB4]; rw [Polynomial.eval_mul, Polynomial.eval_C, hev_toPoly, eval_rename]
            have h0a : aε 0 = a := by
              funext w; dsimp only [aε]
              by_cases h14 : w = a14V
              · subst h14; rw [update_self, mul_zero, ha14]
              · rw [update_of_ne h14]; by_cases h04 : w = a04V; · subst h04; rw [update_self, ha04]
                · rw [update_of_ne h04]
            rw [h0a]
          have hguard_ne : Polynomial.X * pA0 * pA1 * pA4 * pB4 ≠ 0 :=
            mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero
              (fun h0 ↦ hA0 (by rw [← hpA0_0, h0, Polynomial.eval_zero])))
              (fun h0 ↦ hA1 (by rw [← hpA1_0, h0, Polynomial.eval_zero])))
              (fun h0 ↦ hDt (by rw [← hpA4_0, h0, Polynomial.eval_zero])))
              (fun h0 ↦ mul_ne_zero ha34 hBL4 (by rw [← hpB4_0, h0, Polynomial.eval_zero]))
          refine sub_eq_zero.mp (poly_eq_zero_of_eval_zero_outside _ _ hguard_ne fun ε hε ↦ ?_)
          simp only [Polynomial.eval_mul, Polynomial.eval_X] at hε
          have hε0 : ε ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hε)))
          have hpA0ε : pA0.eval ε ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hε)))
          have hpA1ε : pA1.eval ε ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hε))
          have hpA4ε : pA4.eval ε ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hε)
          have hpB4ε : pB4.eval ε ≠ 0 := right_ne_zero_of_mul hε
          have hA_all (m : Fin 5) : eval (aε ε ∘ lowerInitSub m) (topASub Q) ≠ 0 := by
            rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl | rfl | rfl | rfl | rfl
            · simpa [pA0, hev_toPoly, eval_rename] using hpA0ε
            · simpa [pA1, hev_toPoly, eval_rename] using hpA1ε
            · rwa [hL23_fix 2 (Or.inl rfl) ε]
            · rwa [hL23_fix 3 (Or.inr rfl) ε]
            · rw [hA4_ev ε]; exact mul_ne_zero hε0 hpA4ε
          have ha01ε : aε ε a01V = a a01V := by dsimp only [aε]; rw [update_of_ne (by decide), update_of_ne (by decide)]
          have hz4_eq : lowerZ Q id (aε ε) 4 = -pB4.eval ε / pA4.eval ε := by
            rw [lowerZ_id_eq hMA, hB4_ev ε, hA4_ev ε, ← mul_neg, mul_div_mul_left _ _ hε0]
          have hz4_ne : lowerZ Q id (aε ε) 4 ≠ 0 := by rw [hz4_eq]; exact div_ne_zero (neg_ne_zero.mpr hpB4ε) hpA4ε
          have hz0_eq : lowerZ Q id (aε ε) 0 = pZ0_num.eval ε / pA0.eval ε := by
            rw [(lowerZ_eq_4_0 d (aε ε)).1, ha01ε, haε_04]
            dsimp only [pZ0_num, pB0, pA0]
            simp only [Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
              hev_toPoly, eval_rename]
          have hz1_eq : lowerZ Q id (aε ε) 1 = pZ1_num.eval ε / pA1.eval ε := by
            rw [(lowerZ_eq_4_0 d (aε ε)).2.1, ha01ε, haε_14]
            dsimp only [pZ1_num, pB1, pA1]
            simp only [Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
              hev_toPoly, eval_rename]; ring
          -- Evaluate `qAU0`, `qAU1`, `pBU0`, `pBU1` at `ε`:
          have hqAU0_ev : qAU0.eval ε = pA1.eval ε * pA4.eval ε * eval (upperProf Q (aε ε) 0) (topASub Q) := by
            rw [hA_decomp, hAw_dec, hAy_dec, hF41_eq]
            simp only [map_add, map_mul, eval_X]
            rw [show upperProf Q (aε ε) 0 w12Sub = t * ε by
                have hlt := upperInitMap_weight_lt4 0 w12Sub (by decide)
                rw [upperProf_of_lt _ _ _ _ hlt, show (⟨Fin.insertNth 0 true w12Sub.1, hlt⟩ : InitialVertex 4) = a14V by apply Subtype.ext; dsimp only; decide, haε_14],
              show upperProf Q (aε ε) 0 (w3Sub 0) = lowerZ Q id (aε ε) 1 by
                rw [show w3Sub 0 = upSlot 0 1 by decide, upperProf_upSlot Q _ (by decide)],
              show upperProf Q (aε ε) 0 (w3Sub 3) = lowerZ Q id (aε ε) 4 by
                rw [show w3Sub 3 = upSlot 0 4 by decide, upperProf_upSlot Q _ (by decide)],
              hz1_eq, hz4_eq]
            -- All 8 coefficients `Aw00..Aw11, Ay00, Ay01', C0, C1` are independent of `{w12, y0, y3}`, so constant in `ε`!
            have hnot_Aw (R : MvPolynomial NonTop4 K) (hRs : R.vars ⊆ Aw12.vars)
                (h0 : w3Sub 0 ∉ R.vars) (h3 : w3Sub 3 ∉ R.vars) :
                eval (upperProf Q (aε ε) 0) R = eval (upperProf Q a 0) R :=
              hUr_const 0 (Or.inl rfl) R (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA_deg w12Sub) (hRs hm)) h0 h3 ε
            have hnot_Ay (R : MvPolynomial NonTop4 K) (hRs : R.vars ⊆ Ay0_0.vars) (h3 : w3Sub 3 ∉ R.vars) :
                eval (upperProf Q (aε ε) 0) R = eval (upperProf Q a 0) R :=
              hUr_const 0 (Or.inl rfl) R
                (fun hm ↦ notMem_vars_evalZeroVar w12Sub _ (vars_pderiv_sub _ _ (hRs hm)))
                (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le _ _ _).trans (hA_deg _)) (hRs hm))
                h3 ε
            rw [hnot_Aw Aw00 ((vars_evalZeroVar_subset _ _).trans (vars_evalZeroVar_subset _ _))
                (notMem_vars_evalZeroVar _ _) (fun hm ↦ notMem_vars_evalZeroVar _ _ (vars_evalZeroVar_subset _ _ hm)),
              hnot_Aw Aw10 ((vars_pderiv_sub _ _).trans (vars_evalZeroVar_subset _ _))
                (notMem_vars_pderiv_of_degreeOf_le_one (((degreeOf_evalZeroVar_le _ _ _).trans (degreeOf_pderiv_le _ _ _)).trans (hA_deg _)))
                (fun hm ↦ notMem_vars_evalZeroVar _ _ (vars_pderiv_sub _ _ hm)),
              hnot_Aw Aw01 ((vars_evalZeroVar_subset _ _).trans (vars_pderiv_sub _ _))
                (notMem_vars_evalZeroVar _ _)
                (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hA_deg _)) (vars_evalZeroVar_subset _ _ hm)),
              hnot_Aw Aw11 ((vars_pderiv_sub _ _).trans (vars_pderiv_sub _ _))
                (notMem_vars_pderiv_of_degreeOf_le_one (((degreeOf_pderiv_le _ _ _).trans (degreeOf_pderiv_le _ _ _)).trans (hA_deg _)))
                (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hA_deg _)) (vars_pderiv_sub _ _ hm)),
              hnot_Ay Ay00 (vars_evalZeroVar_subset _ _) (notMem_vars_evalZeroVar _ _),
              hnot_Ay Ay01' (vars_pderiv_sub _ _)
                (notMem_vars_pderiv_of_degreeOf_le_one (((degreeOf_pderiv_le _ _ _).trans (degreeOf_evalZeroVar_le _ _ _)).trans (hA_deg _))),
              hUr_const 0 (Or.inl rfl) C0 hC0_not.1 hC0_not.2.1 hC0_not.2.2 ε,
              hUr_const 0 (Or.inl rfl) C1 hC1_not.1 hC1_not.2.1 hC1_not.2.2 ε]
            dsimp only [qAU0, cU]
            simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
            field_simp [hpA1ε, hpA4ε]; ring
          have hqAU1_ev : qAU1.eval ε = pA0.eval ε * pA4.eval ε * eval (upperProf Q (aε ε) 1) (topASub Q) := by
            rw [hA_decomp, hAw_dec, hAy_dec, hF41_eq]
            simp only [map_add, map_mul, eval_X]
            rw [show upperProf Q (aε ε) 1 w12Sub = ε by
                have hlt := upperInitMap_weight_lt4 1 w12Sub (by decide)
                rw [upperProf_of_lt _ _ _ _ hlt, show (⟨Fin.insertNth 1 true w12Sub.1, hlt⟩ : InitialVertex 4) = a04V by apply Subtype.ext; dsimp only; decide, haε_04],
              show upperProf Q (aε ε) 1 (w3Sub 0) = lowerZ Q id (aε ε) 0 by
                rw [show w3Sub 0 = upSlot 1 0 by decide, upperProf_upSlot Q _ (by decide)],
              show upperProf Q (aε ε) 1 (w3Sub 3) = lowerZ Q id (aε ε) 4 by
                rw [show w3Sub 3 = upSlot 1 4 by decide, upperProf_upSlot Q _ (by decide)],
              hz0_eq, hz4_eq]
            have hnot_Aw (R : MvPolynomial NonTop4 K) (hRs : R.vars ⊆ Aw12.vars)
                (h0 : w3Sub 0 ∉ R.vars) (h3 : w3Sub 3 ∉ R.vars) :
                eval (upperProf Q (aε ε) 1) R = eval (upperProf Q a 1) R :=
              hUr_const 1 (Or.inr rfl) R (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA_deg w12Sub) (hRs hm)) h0 h3 ε
            have hnot_Ay (R : MvPolynomial NonTop4 K) (hRs : R.vars ⊆ Ay0_0.vars) (h3 : w3Sub 3 ∉ R.vars) :
                eval (upperProf Q (aε ε) 1) R = eval (upperProf Q a 1) R :=
              hUr_const 1 (Or.inr rfl) R
                (fun hm ↦ notMem_vars_evalZeroVar w12Sub _ (vars_pderiv_sub _ _ (hRs hm)))
                (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le _ _ _).trans (hA_deg _)) (hRs hm))
                h3 ε
            rw [hnot_Aw Aw00 ((vars_evalZeroVar_subset _ _).trans (vars_evalZeroVar_subset _ _))
                (notMem_vars_evalZeroVar _ _) (fun hm ↦ notMem_vars_evalZeroVar _ _ (vars_evalZeroVar_subset _ _ hm)),
              hnot_Aw Aw10 ((vars_pderiv_sub _ _).trans (vars_evalZeroVar_subset _ _))
                (notMem_vars_pderiv_of_degreeOf_le_one (((degreeOf_evalZeroVar_le _ _ _).trans (degreeOf_pderiv_le _ _ _)).trans (hA_deg _)))
                (fun hm ↦ notMem_vars_evalZeroVar _ _ (vars_pderiv_sub _ _ hm)),
              hnot_Aw Aw01 ((vars_evalZeroVar_subset _ _).trans (vars_pderiv_sub _ _))
                (notMem_vars_evalZeroVar _ _)
                (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hA_deg _)) (vars_evalZeroVar_subset _ _ hm)),
              hnot_Aw Aw11 ((vars_pderiv_sub _ _).trans (vars_pderiv_sub _ _))
                (notMem_vars_pderiv_of_degreeOf_le_one (((degreeOf_pderiv_le _ _ _).trans (degreeOf_pderiv_le _ _ _)).trans (hA_deg _)))
                (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hA_deg _)) (vars_pderiv_sub _ _ hm)),
              hnot_Ay Ay00 (vars_evalZeroVar_subset _ _) (notMem_vars_evalZeroVar _ _),
              hnot_Ay Ay01' (vars_pderiv_sub _ _)
                (notMem_vars_pderiv_of_degreeOf_le_one (((degreeOf_pderiv_le _ _ _).trans (degreeOf_evalZeroVar_le _ _ _)).trans (hA_deg _))),
              hUr_const 1 (Or.inr rfl) C0 hC0_not.1 hC0_not.2.1 hC0_not.2.2 ε,
              hUr_const 1 (Or.inr rfl) C1 hC1_not.1 hC1_not.2.1 hC1_not.2.2 ε]
            dsimp only [qAU1, cU]
            simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
            field_simp [hpA0ε, hpA4ε]; ring
          have hpBU_ev : pBU0.eval ε = eval (upperProf Q (aε ε) 0) d.Bhat ∧
              pBU1.eval ε = eval (upperProf Q (aε ε) 1) d.Bhat := by
            have hrel := hBhat_rel a ha04 ha14 ε t
            have hpd_const (r : Fin 5) (hr : r = 0 ∨ r = 1) :
                eval (upperProf Q (aε ε) r) (pderiv w12Sub d.Bhat) = eval (upperProf Q a r) (pderiv w12Sub d.Bhat) :=
              hUr_const r hr _ (notMem_vars_pderiv_of_degreeOf_le_one (d.hBhat_deg w12Sub))
                (fun hm ↦ d.hnot0 (vars_pderiv_sub _ _ hm)) (fun hm ↦ d.hnot3 (vars_pderiv_sub _ _ hm)) ε
            refine ⟨?_, ?_⟩
            · dsimp only [pBU0, cU]
              rw [hrel.1, hUr_const 0 (Or.inl rfl) Bpart hBpart_not.1 hBpart_not.2.1 hBpart_not.2.2 ε, hpd_const 0 (Or.inl rfl)]
              split_ifs <;> simp <;> ring
            · dsimp only [pBU1, cU]
              rw [hrel.2, hUr_const 1 (Or.inr rfl) Bpart hBpart_not.1 hBpart_not.2.1 hBpart_not.2.2 ε, hpd_const 1 (Or.inr rfl)]
              split_ifs <;> simp <;> ring
          have h41 := cross_U0_U1_4_1 d (aε ε) hA_all (ha01ε ▸ ha01) hz4_ne
          rw [haε_04, haε_14] at h41
          rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
            Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X, hqAU0_ev, hqAU1_ev, hpBU_ev.1, hpBU_ev.2]
          dsimp only [pA0, pA1, pB0, pB1]
          rw [hev_toPoly, hev_toPoly, hev_toPoly, hev_toPoly, eval_rename, eval_rename, eval_rename, eval_rename]
          linear_combination pA4.eval ε * h41
        -- Now take the `Polynomial.coeff` of degree `1 + e` of `hpoly_eq`!
        have hcoeff := congrArg (fun p : Polynomial K ↦ p.coeff (1 + e)) hpoly_eq
        -- Helper: for `e = 0` or `e = 1`, `X^(1 + e)` divides BOTH sides!
        have h0a : aε 0 = a := by
          funext w; dsimp only [aε]
          by_cases h14 : w = a14V
          · subst h14; rw [update_self, mul_zero, ha14]
          · rw [update_of_ne h14]; by_cases h04 : w = a04V; · subst h04; rw [update_self, ha04]
            · rw [update_of_ne h04]
        have hq0_0 : qAU0.eval 0 = eval (a ∘ lowerInitSub 1) (topASub Q) *
            (eval (upperProf Q a 0) C0 * (eval (a ∘ lowerInitSub 4) D0_4 + t * eval (a ∘ lowerInitSub 4) D1_4) -
              a a34V * eval (a ∘ lowerInitSub 4) d.Bhat * eval (upperProf Q a 0) C1) := by
          dsimp only [qAU0, pZ1_num, cU, pA1, pA4, pB4]
          simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_neg,
            Polynomial.eval_C, Polynomial.eval_X, mul_zero, zero_mul, neg_zero, add_zero, zero_add,
            hev_toPoly, eval_rename, h0a]; ring
        have hq1_0 : qAU1.eval 0 = eval (a ∘ lowerInitSub 0) (topASub Q) *
            (eval (upperProf Q a 1) C0 * (eval (a ∘ lowerInitSub 4) D0_4 + t * eval (a ∘ lowerInitSub 4) D1_4) -
              a a34V * eval (a ∘ lowerInitSub 4) d.Bhat * eval (upperProf Q a 1) C1) := by
          dsimp only [qAU1, pZ0_num, cU, pA0, pA4, pB4]
          simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_neg,
            Polynomial.eval_C, Polynomial.eval_X, mul_zero, zero_mul, neg_zero, add_zero, zero_add,
            hev_toPoly, eval_rename, h0a]; ring
        have hpB0_0 : pB0.eval 0 = eval (a ∘ lowerInitSub 0) d.Bhat := by
          dsimp only [pB0]; rw [hev_toPoly, eval_rename, h0a]
        have hpB1_0 : pB1.eval 0 = eval (a ∘ lowerInitSub 1) d.Bhat := by
          dsimp only [pB1]; rw [hev_toPoly, eval_rename, h0a]
        rcases he with rfl | rfl
        · -- `e = 0`: `1 + e = 1`!
          have hL1 : (Polynomial.X * qAU0 * pB0 * pBU1).coeff 1 = (qAU0 * pB0 * pBU1).eval 0 := by
            have hre : Polynomial.X * qAU0 * pB0 * pBU1 = Polynomial.X * (qAU0 * pB0 * pBU1) := by ring
            rw [hre, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero]
          have hR1 : (Polynomial.C t * Polynomial.X * qAU1 * pB1 * pBU0).coeff 1 =
              t * (qAU1 * pB1 * pBU0).eval 0 := by
            have hre : Polynomial.C t * Polynomial.X * qAU1 * pB1 * pBU0 =
                Polynomial.X * (Polynomial.C t * (qAU1 * pB1 * pBU0)) := by ring
            rw [hre, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_C]
          rw [hL1, hR1] at hcoeff
          simp only [Polynomial.eval_mul, pBU0, pBU1, cU, pow_zero, one_mul, ↓reduceIte,
            Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, mul_zero, zero_mul, add_zero] at hcoeff
          rw [hq0_0, hq1_0, hpB0_0, hpB1_0] at hcoeff
          simp only [add_zero, pow_one]; linear_combination hcoeff
        · -- `e = 1`: `1 + e = 2`!
          have hL2 : (Polynomial.X * qAU0 * pB0 * pBU1).coeff 2 =
              (qAU0 * pB0 * cU 1 Bpart).eval 0 := by
            have hre : Polynomial.X * qAU0 * pB0 * pBU1 =
                Polynomial.X * (Polynomial.X * (qAU0 * pB0 * cU 1 Bpart)) := by
              dsimp only [pBU1]; simp only [pow_one, one_ne_zero, ↓reduceIte, add_zero]; ring
            rw [hre, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero]
          have hR2 : (Polynomial.C t * Polynomial.X * qAU1 * pB1 * pBU0).coeff 2 =
              t ^ 2 * (qAU1 * pB1 * cU 0 Bpart).eval 0 := by
            have hre : Polynomial.C t * Polynomial.X * qAU1 * pB1 * pBU0 =
                Polynomial.X * (Polynomial.X * (Polynomial.C (t ^ 2) * (qAU1 * pB1 * cU 0 Bpart))) := by
              dsimp only [pBU0]; simp only [pow_one, one_ne_zero, ↓reduceIte, add_zero, map_pow]; ring
            rw [hre, Polynomial.coeff_X_mul, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero,
              Polynomial.eval_mul, Polynomial.eval_C]
          rw [hL2, hR2] at hcoeff
          simp only [Polynomial.eval_mul, cU, Polynomial.eval_C] at hcoeff
          rw [hq0_0, hq1_0, hpB0_0, hpB1_0] at hcoeff
          linear_combination hcoeff
      -- Now extract `C0 = 0` (from leading `t^(2+e)` coeff of `hlimit_eq`!) and then `C1 = 0` (from `t = 0` of `hlimit_eq`!)!
      -- First build a nonzero guard `G_41b` on `{a04V = 0, a14V = 0}` ensuring all `L_m'`/`D1_4`/`Bhat(L_4')`/`Bpart(U_0')`/`Bpart(U_1')` are nonzero!
      -- Helper: for `R ∈ {topASub Q, d.Bhat, D1_4}` on `L_m'` at `a04V = a14V = 0`:
      have hzero0414_L (m : Fin 5) (R : MvPolynomial NonTop4 K)
          (hR_ok : (m = 0 → evalZeroVar (w3Sub 3) R ≠ 0) ∧
                   (m = 1 → evalZeroVar (w3Sub 3) R ≠ 0) ∧
                   (m = 2 → R ≠ 0) ∧ (m = 3 → R ≠ 0) ∧
                   (m = 4 → evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) R) ≠ 0)) :
          evalZeroVar a04V (evalZeroVar a14V (rename (lowerInitSub m) R)) ≠ 0 := by
        rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl | rfl | rfl | rfl | rfl
        · have hev : evalZeroVar a04V (evalZeroVar a14V (rename (lowerInitSub 0) R)) =
              rename (lowerInitSub 0) (evalZeroVar (w3Sub 3) R) := by
            refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := 1) one_ne_zero fun a _ ↦ ?_)
            rw [map_sub, eval_evalZeroVar, eval_evalZeroVar, eval_rename, eval_rename, eval_evalZeroVar]
            have harg : update (update a a04V 0) a14V 0 ∘ lowerInitSub 0 = update (a ∘ lowerInitSub 0) (w3Sub 3) 0 := by
              funext u; dsimp only [Function.comp_apply]
              have hne14 : lowerInitSub 0 u ≠ a14V := fun heq ↦ by
                have := congrArg (fun x : InitialVertex 4 ↦ x.1 0) heq
                have h1 : (lowerInitSub 0 u).1 0 = false := by simp [lowerInitSub, lowerInit_val_self]
                have h2 : a14V.1 0 = true := by decide
                rw [h1, h2] at this; exact Bool.false_ne_true this
              rw [update_of_ne hne14]
              by_cases hu : u = w3Sub 3
              · subst hu; rw [show lowerInitSub 0 (w3Sub 3) = a04V by decide, update_self, update_self]
              · rw [update_of_ne (fun he ↦ hu (lowerInitSub_injective 0 (he.trans (by decide)))), update_of_ne hu]; rfl
            rw [harg, sub_self]
          rw [hev]; exact fun h0 ↦ hR_ok.1 rfl (rename_injective _ (lowerInitSub_injective 0) (h0.trans (map_zero _).symm))
        · have hev : evalZeroVar a04V (evalZeroVar a14V (rename (lowerInitSub 1) R)) =
              rename (lowerInitSub 1) (evalZeroVar (w3Sub 3) R) := by
            refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := 1) one_ne_zero fun a _ ↦ ?_)
            rw [map_sub, eval_evalZeroVar, eval_evalZeroVar, eval_rename, eval_rename, eval_evalZeroVar]
            have harg : update (update a a04V 0) a14V 0 ∘ lowerInitSub 1 = update (a ∘ lowerInitSub 1) (w3Sub 3) 0 := by
              funext u; dsimp only [Function.comp_apply]
              by_cases hu : u = w3Sub 3
              · subst hu; rw [show lowerInitSub 1 (w3Sub 3) = a14V by decide, update_self, update_self]
              · have hne04 : lowerInitSub 1 u ≠ a04V := fun heq ↦ by
                  have := congrArg (fun x : InitialVertex 4 ↦ x.1 1) heq
                  have h1 : (lowerInitSub 1 u).1 1 = false := by simp [lowerInitSub, lowerInit_val_self]
                  have h2 : a04V.1 1 = true := by decide
                  rw [h1, h2] at this; exact Bool.false_ne_true this
                rw [update_of_ne (fun he ↦ hu (lowerInitSub_injective 1 (he.trans (by decide)))),
                  update_of_ne hne04, update_of_ne hu]; rfl
            rw [harg, sub_self]
          rw [hev]; exact fun h0 ↦ hR_ok.2.1 rfl (rename_injective _ (lowerInitSub_injective 1) (h0.trans (map_zero _).symm))
        · have hev : evalZeroVar a04V (evalZeroVar a14V (rename (lowerInitSub 2) R)) = rename (lowerInitSub 2) R := by
            refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := 1) one_ne_zero fun a _ ↦ ?_)
            rw [map_sub, eval_evalZeroVar, eval_evalZeroVar, eval_rename, eval_rename]
            have harg : update (update a a04V 0) a14V 0 ∘ lowerInitSub 2 = a ∘ lowerInitSub 2 := funext fun u ↦ by
              dsimp only [Function.comp_apply]
              have hne14 : lowerInitSub 2 u ≠ a14V := fun heq ↦ by
                have := congrArg (fun x : InitialVertex 4 ↦ x.1 2) heq
                have h1 : (lowerInitSub 2 u).1 2 = false := by simp [lowerInitSub, lowerInit_val_self]
                have h2 : a14V.1 2 = true := by decide
                rw [h1, h2] at this; exact Bool.false_ne_true this
              have hne04 : lowerInitSub 2 u ≠ a04V := fun heq ↦ by
                have := congrArg (fun x : InitialVertex 4 ↦ x.1 2) heq
                have h1 : (lowerInitSub 2 u).1 2 = false := by simp [lowerInitSub, lowerInit_val_self]
                have h2 : a04V.1 2 = true := by decide
                rw [h1, h2] at this; exact Bool.false_ne_true this
              rw [update_of_ne hne14, update_of_ne hne04]
            rw [harg, sub_self]
          rw [hev]; exact fun h0 ↦ hR_ok.2.2.1 rfl (rename_injective _ (lowerInitSub_injective 2) (h0.trans (map_zero _).symm))
        · have hev : evalZeroVar a04V (evalZeroVar a14V (rename (lowerInitSub 3) R)) = rename (lowerInitSub 3) R := by
            refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := 1) one_ne_zero fun a _ ↦ ?_)
            rw [map_sub, eval_evalZeroVar, eval_evalZeroVar, eval_rename, eval_rename]
            have harg : update (update a a04V 0) a14V 0 ∘ lowerInitSub 3 = a ∘ lowerInitSub 3 := funext fun u ↦ by
              dsimp only [Function.comp_apply]
              have hne14 : lowerInitSub 3 u ≠ a14V := fun heq ↦ by
                have := congrArg (fun x : InitialVertex 4 ↦ x.1 3) heq
                have h1 : (lowerInitSub 3 u).1 3 = false := by simp [lowerInitSub, lowerInit_val_self]
                have h2 : a14V.1 3 = true := by decide
                rw [h1, h2] at this; exact Bool.false_ne_true this
              have hne04 : lowerInitSub 3 u ≠ a04V := fun heq ↦ by
                have := congrArg (fun x : InitialVertex 4 ↦ x.1 3) heq
                have h1 : (lowerInitSub 3 u).1 3 = false := by simp [lowerInitSub, lowerInit_val_self]
                have h2 : a04V.1 3 = true := by decide
                rw [h1, h2] at this; exact Bool.false_ne_true this
              rw [update_of_ne hne14, update_of_ne hne04]
            rw [harg, sub_self]
          rw [hev]; exact fun h0 ↦ hR_ok.2.2.2.1 rfl (rename_injective _ (lowerInitSub_injective 3) (h0.trans (map_zero _).symm))
        · have hev : evalZeroVar a04V (evalZeroVar a14V (rename (lowerInitSub 4) R)) =
              rename (lowerInitSub 4) (evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) R)) := by
            refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := 1) one_ne_zero fun a _ ↦ ?_)
            rw [map_sub, eval_evalZeroVar, eval_evalZeroVar, eval_rename, eval_rename, eval_evalZeroVar, eval_evalZeroVar]
            have harg : update (update a a04V 0) a14V 0 ∘ lowerInitSub 4 =
                update (update (a ∘ lowerInitSub 4) (w3Sub 0) 0) (w3Sub 1) 0 := by
              funext u; dsimp only [Function.comp_apply]
              by_cases hu1 : u = w3Sub 1
              · subst hu1; rw [show lowerInitSub 4 (w3Sub 1) = a14V by decide, update_self, update_self]
              · rw [update_of_ne (fun he ↦ hu1 (lowerInitSub_injective 4 (he.trans (by decide)))), update_of_ne hu1]
                by_cases hu0 : u = w3Sub 0
                · subst hu0; rw [show lowerInitSub 4 (w3Sub 0) = a04V by decide, update_self, update_self]
                · rw [update_of_ne (fun he ↦ hu0 (lowerInitSub_injective 4 (he.trans (by decide)))), update_of_ne hu0]; rfl
            rw [harg, sub_self]
          rw [hev]; exact fun h0 ↦ hR_ok.2.2.2.2 rfl (rename_injective _ (lowerInitSub_injective 4) (h0.trans (map_zero _).symm))
      -- Cleared numerators for `Bpart(U_0')` and `Bpart(U_1')` (multiply by `A(L_2') * A(L_3')`):
      let numBpart (r : Fin 5) : MvPolynomial (InitialVertex 4) K :=
        evalZeroVar a04V (evalZeroVar a14V (
          lowerA4 (polyFn Q) 2 * lowerA4 (polyFn Q) 3 * rename (upperInitMap r) (evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 2) Bpart)) -
          lowerB4 (polyFn Q) 2 * lowerA4 (polyFn Q) 3 * rename (upperInitMap r) (pderiv (w3Sub 1) (evalZeroVar (w3Sub 2) Bpart)) -
          lowerA4 (polyFn Q) 2 * lowerB4 (polyFn Q) 3 * rename (upperInitMap r) (evalZeroVar (w3Sub 1) (pderiv (w3Sub 2) Bpart)) +
          lowerB4 (polyFn Q) 2 * lowerB4 (polyFn Q) 3 * rename (upperInitMap r) (pderiv (w3Sub 1) (pderiv (w3Sub 2) Bpart))))
      have hnumBpart_ev (r : Fin 5) (hr : r = 0 ∨ r = 1) (a : InitialData 4 K) (ha04 : a a04V = 0) (ha14 : a a14V = 0)
          (hA2 : eval (a ∘ lowerInitSub 2) (topASub Q) ≠ 0) (hA3 : eval (a ∘ lowerInitSub 3) (topASub Q) ≠ 0) :
          eval a (numBpart r) = eval (a ∘ lowerInitSub 2) (topASub Q) * eval (a ∘ lowerInitSub 3) (topASub Q) *
            eval (upperProf Q a r) Bpart := by
        have hBp_exp : Bpart = evalZeroVar (w3Sub 1) (evalZeroVar (w3Sub 2) Bpart) +
            X (w3Sub 1) * pderiv (w3Sub 1) (evalZeroVar (w3Sub 2) Bpart) +
            X (w3Sub 2) * evalZeroVar (w3Sub 1) (pderiv (w3Sub 2) Bpart) +
            X (w3Sub 1) * X (w3Sub 2) * pderiv (w3Sub 1) (pderiv (w3Sub 2) Bpart) := by
          have h1 := eq_X_mul_pderiv_add_evalZeroVar (hBpart_deg (w3Sub 2))
          have h2 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le (w3Sub 2) (w3Sub 1) _).trans (hBpart_deg _))
          have h3 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 2) (w3Sub 1) _).trans (hBpart_deg _))
          rw [h2, h3] at h1; linear_combination h1
        have hle2_p (R : MvPolynomial NonTop4 K) (hRs : R.vars ⊆ Bpart.vars) (h1 : w3Sub 1 ∉ R.vars) (h2 : w3Sub 2 ∉ R.vars) :
            ∀ u ∈ R.vars, Cube.weight u.1 ≤ 2 := fun u hu ↦ by
          by_contra hgt
          have hw3 : Cube.weight u.1 = 3 := by have := (show ∀ v : NonTop4, Cube.weight v.1 < 4 by decide) u; omega
          have hmem := (show ∀ v : NonTop4, Cube.weight v.1 = 3 → v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 by decide) u hw3
          rcases hmem with rfl | rfl | rfl | rfl
          · exact hBpart_not.2.1 (hRs hu)
          · exact h1 hu
          · exact h2 hu
          · exact hBpart_not.2.2 (hRs hu)
        dsimp only [numBpart]
        have hupd04 : update a a04V 0 = a := by rw [← ha04, update_eq_self]
        have hupd14 : update a a14V 0 = a := by rw [← ha14, update_eq_self]
        rw [eval_evalZeroVar, hupd04, eval_evalZeroVar, hupd14,
          map_add, map_sub, map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul, map_mul,
          lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA,
          lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA,
          eval_rename_upperInitMap Q a r (hle2_p _ ((vars_evalZeroVar_subset _ _).trans (vars_evalZeroVar_subset _ _))
            (notMem_vars_evalZeroVar _ _) (fun hm ↦ notMem_vars_evalZeroVar _ _ (vars_evalZeroVar_subset _ _ hm))),
          eval_rename_upperInitMap Q a r (hle2_p _ ((vars_pderiv_sub _ _).trans (vars_evalZeroVar_subset _ _))
            (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le _ _ _).trans (hBpart_deg _)))
            (fun hm ↦ notMem_vars_evalZeroVar _ _ (vars_pderiv_sub _ _ hm))),
          eval_rename_upperInitMap Q a r (hle2_p _ ((vars_evalZeroVar_subset _ _).trans (vars_pderiv_sub _ _))
            (notMem_vars_evalZeroVar _ _)
            (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hBpart_deg _) (vars_evalZeroVar_subset _ _ hm))),
          eval_rename_upperInitMap Q a r (hle2_p _ ((vars_pderiv_sub _ _).trans (vars_pderiv_sub _ _))
            (notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le _ _ _).trans (hBpart_deg _)))
            (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hBpart_deg _) (vars_pderiv_sub _ _ hm))),
          eval_rename, eval_rename, eval_rename, eval_rename]
        conv_rhs => rw [hBp_exp]
        rw [map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul, eval_X, eval_X,
          show w3Sub 1 = upSlot r 2 by rcases hr with rfl | rfl <;> decide,
          show w3Sub 2 = upSlot r 3 by rcases hr with rfl | rfl <;> decide,
          upperProf_upSlot Q a (by rcases hr with rfl | rfl <;> decide),
          upperProf_upSlot Q a (by rcases hr with rfl | rfl <;> decide),
          lowerZ_id_eq hMA, lowerZ_id_eq hMA]
        field_simp [hA2, hA3]; ring
      have hnumBpart_ne (r : Fin 5) (hr : r = 0 ∨ r = 1) : numBpart r ≠ 0 := by
        intro h0; apply hBpart_ne
        have hA23 : evalZeroVar a04V (evalZeroVar a14V (rename (lowerInitSub 2) (topASub Q))) *
            evalZeroVar a04V (evalZeroVar a14V (rename (lowerInitSub 3) (topASub Q))) ≠ 0 :=
          mul_ne_zero (hzero0414_L 2 (topASub Q) ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun _ ↦ (coprime_topABSub_of_topB0 d.hyp).1, fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩)
            (hzero0414_L 3 (topASub Q) ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun _ ↦ (coprime_topABSub_of_topB0 d.hyp).1, fun h ↦ absurd h (by decide)⟩)
        refine eq_zero_of_eval_upperProf_zero_V12 d hr hBpart_deg hBpart_not.1 hBpart_not.2.1 hBpart_not.2.2
          (S₀ := {a04V, a14V}) (fun w hw ↦ by
            rcases Finset.mem_insert.mp hw with rfl | h1
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (Finset.mem_singleton.mp h1)))
          (G := evalZeroVar a04V (evalZeroVar a14V (rename (lowerInitSub 2) (topASub Q))) *
            evalZeroVar a04V (evalZeroVar a14V (rename (lowerInitSub 3) (topASub Q))))
          (by
            obtain ⟨a, ha⟩ := CubeType.exists_eval_ne_zero_iff.mpr hA23
            refine ⟨update (update a a04V 0) a14V 0, fun w hw ↦ ?_, ?_⟩
            · rcases Finset.mem_insert.mp hw with rfl | h1
              · rw [update_of_ne (by decide : a04V ≠ a14V), update_self]
              · rw [Finset.mem_singleton.mp h1, update_self]
            · have hidem : update (update (update (update a a04V 0) a14V 0) a04V 0) a14V 0 =
                  update (update a a04V 0) a14V 0 := by
                funext w; by_cases h1 : w = a14V <;> by_cases h2 : w = a04V <;>
                  simp [h1, h2, (by decide : a04V ≠ a14V)]
              rw [map_mul, eval_evalZeroVar, eval_evalZeroVar, eval_evalZeroVar, eval_evalZeroVar] at ha ⊢
              rwa [hidem])
          fun a ha haG ↦ ?_
        have ha04 : a a04V = 0 := ha a04V (Finset.mem_insert_self _ _)
        have ha14 : a a14V = 0 := ha a14V (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hupd04 : update a a04V 0 = a := by rw [← ha04, update_eq_self]
        have hupd14 : update a a14V 0 = a := by rw [← ha14, update_eq_self]
        rw [map_mul, eval_evalZeroVar, hupd04, eval_evalZeroVar, hupd14,
          eval_evalZeroVar, hupd04, eval_evalZeroVar, hupd14,
          eval_rename, eval_rename] at haG
        have hev := congrArg (MvPolynomial.eval a) h0
        rw [map_zero, hnumBpart_ev r hr a ha04 ha14 (left_ne_zero_of_mul haG) (right_ne_zero_of_mul haG)] at hev
        exact (mul_eq_zero.mp hev).resolve_left haG
      -- Build the full nonzero guard `G41b` on `{a04V = 0, a14V = 0}`:
      have hA0_0414 := hzero0414_L 0 (topASub Q) ⟨fun _ ↦ d.hA_y3_ne, fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
      have hA1_0414 := hzero0414_L 1 (topASub Q) ⟨fun h ↦ absurd h (by decide), fun _ ↦ d.hA_y3_ne, fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
      have hA2_0414 := hzero0414_L 2 (topASub Q) ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun _ ↦ (coprime_topABSub_of_topB0 d.hyp).1, fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
      have hA3_0414 := hzero0414_L 3 (topASub Q) ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun _ ↦ (coprime_topABSub_of_topB0 d.hyp).1, fun h ↦ absurd h (by decide)⟩
      have hB0_0414 := hzero0414_L 0 d.Bhat ⟨fun _ ↦ by rw [evalZeroVar_eq_self_of_notMem_vars d.hnot3]; exact d.hBhat_ne, fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
      have hB1_0414 := hzero0414_L 1 d.Bhat ⟨fun h ↦ absurd h (by decide), fun _ ↦ by rw [evalZeroVar_eq_self_of_notMem_vars d.hnot3]; exact d.hBhat_ne, fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
      have hB4_0414 := hzero0414_L 4 d.Bhat ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun _ ↦ by
        rw [evalZeroVar_eq_self_of_notMem_vars (fun hm ↦ d.hnot0 (vars_evalZeroVar_subset _ _ hm))]; exact d.hBhat_y1_ne⟩
      have hD1_0414 := hzero0414_L 4 D1_4 ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide), fun _ ↦ by
        rw [evalZeroVar_eq_self_of_notMem_vars (fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hA_deg (w3Sub 1)) (vars_evalZeroVar_subset _ _ hm)),
          evalZeroVar_eq_self_of_notMem_vars (notMem_vars_evalZeroVar (w3Sub 0) _)]; exact hD1_ne⟩
      let G41b : MvPolynomial (InitialVertex 4) K :=
        evalZeroVar a04V (evalZeroVar a14V (rename (lowerInitSub 0) (topASub Q))) *
        evalZeroVar a04V (evalZeroVar a14V (rename (lowerInitSub 1) (topASub Q))) *
        evalZeroVar a04V (evalZeroVar a14V (rename (lowerInitSub 2) (topASub Q))) *
        evalZeroVar a04V (evalZeroVar a14V (rename (lowerInitSub 3) (topASub Q))) *
        evalZeroVar a04V (evalZeroVar a14V (rename (lowerInitSub 0) d.Bhat)) *
        evalZeroVar a04V (evalZeroVar a14V (rename (lowerInitSub 1) d.Bhat)) *
        evalZeroVar a04V (evalZeroVar a14V (rename (lowerInitSub 4) d.Bhat)) *
        evalZeroVar a04V (evalZeroVar a14V (rename (lowerInitSub 4) D1_4)) *
        numBpart 0 * numBpart 1 * X a01V * X a34V
      have hG41b_ne : G41b ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hA0_0414 hA1_0414) hA2_0414) hA3_0414)
            hB0_0414) hB1_0414) hB4_0414) hD1_0414) (hnumBpart_ne 0 (Or.inl rfl))) (hnumBpart_ne 1 (Or.inr rfl)))
          (X_ne_zero _)) (X_ne_zero _)
      have hG41b_ex : ∃ a : InitialData 4 K, (∀ w ∈ ({a04V, a14V} : Finset (InitialVertex 4)), a w = 0) ∧
          eval a G41b ≠ 0 := by
        obtain ⟨a, ha⟩ := CubeType.exists_eval_ne_zero_iff.mpr hG41b_ne
        have hnot_mul {P₁ P₂ : MvPolynomial (InitialVertex 4) K} {w : InitialVertex 4}
            (h1 : w ∉ P₁.vars) (h2 : w ∉ P₂.vars) : w ∉ (P₁ * P₂).vars :=
          fun hm ↦ (Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hm)).elim h1 h2
        have hnot14 : a14V ∉ G41b.vars := by
          have hnot_ev (P : MvPolynomial (InitialVertex 4) K) : a14V ∉ (evalZeroVar a04V (evalZeroVar a14V P)).vars :=
            fun h ↦ notMem_vars_evalZeroVar a14V P (vars_evalZeroVar_subset a04V _ h)
          have hnotX (w : InitialVertex 4) (hw : w ≠ a14V) : a14V ∉ (X w : MvPolynomial (InitialVertex 4) K).vars := by
            simp [MvPolynomial.vars_X, hw.symm]
          exact hnot_mul (hnot_mul (hnot_mul (hnot_mul (hnot_mul (hnot_mul (hnot_mul (hnot_mul
            (hnot_mul (hnot_mul (hnot_mul (hnot_ev _) (hnot_ev _)) (hnot_ev _)) (hnot_ev _))
            (hnot_ev _)) (hnot_ev _)) (hnot_ev _)) (hnot_ev _)) (hnot_ev _)) (hnot_ev _))
            (hnotX a01V (by decide))) (hnotX a34V (by decide))
        have hnot04 : a04V ∉ G41b.vars := by
          have hnot_ev (P : MvPolynomial (InitialVertex 4) K) : a04V ∉ (evalZeroVar a04V P).vars :=
            notMem_vars_evalZeroVar a04V P
          have hnotX (w : InitialVertex 4) (hw : w ≠ a04V) : a04V ∉ (X w : MvPolynomial (InitialVertex 4) K).vars := by
            simp [MvPolynomial.vars_X, hw.symm]
          exact hnot_mul (hnot_mul (hnot_mul (hnot_mul (hnot_mul (hnot_mul (hnot_mul (hnot_mul
            (hnot_mul (hnot_mul (hnot_mul (hnot_ev _) (hnot_ev _)) (hnot_ev _)) (hnot_ev _))
            (hnot_ev _)) (hnot_ev _)) (hnot_ev _)) (hnot_ev _)) (hnot_ev _)) (hnot_ev _))
            (hnotX a01V (by decide))) (hnotX a34V (by decide))
        refine ⟨update (update a a04V 0) a14V 0, fun w hw ↦ ?_, ?_⟩
        · rcases Finset.mem_insert.mp hw with rfl | h1
          · rw [update_of_ne (by decide : a04V ≠ a14V), update_self]
          · rw [Finset.mem_singleton.mp h1, update_self]
        · rwa [eval_update_of_notMem hnot14, eval_update_of_notMem hnot04]
      -- Step 1: Prove `C0 = 0` from the leading `t^(2+e)` coefficient of `hlimit_eq`!
      have hC0_zero : C0 = 0 := by
        refine eq_zero_of_eval_upperProf_zero_V12 d (r := 1) (Or.inr rfl)
          (fun u ↦ (degreeOf_evalZeroVar_le _ u _).trans (hF41_deg u)) hC0_not.1 hC0_not.2.1 hC0_not.2.2
          (S₀ := {a04V, a14V}) (fun w hw ↦ by
            rcases Finset.mem_insert.mp hw with rfl | h1
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (Finset.mem_singleton.mp h1)))
          (G := G41b) hG41b_ex fun a ha haG ↦ ?_
        have ha04 : a a04V = 0 := ha a04V (Finset.mem_insert_self _ _)
        have ha14 : a a14V = 0 := ha a14V (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hupd04 : update a a04V 0 = a := by rw [← ha04, update_eq_self]
        have hupd14 : update a a14V 0 = a := by rw [← ha14, update_eq_self]
        dsimp only [G41b] at haG
        simp only [map_mul, eval_evalZeroVar, eval_X, hupd04, hupd14] at haG
        -- Unpack all 12 nonzero factors:
        have ha34 : a a34V ≠ 0 := right_ne_zero_of_mul haG
        have h11 := left_ne_zero_of_mul haG
        have ha01 : a a01V ≠ 0 := right_ne_zero_of_mul h11
        have h10 := left_ne_zero_of_mul h11
        have hBp1_num : eval a (numBpart 1) ≠ 0 := right_ne_zero_of_mul h10
        have h9 := left_ne_zero_of_mul h10
        have hBp0_num : eval a (numBpart 0) ≠ 0 := right_ne_zero_of_mul h9
        have h8 := left_ne_zero_of_mul h9
        have hD1 : eval (a ∘ lowerInitSub 4) D1_4 ≠ 0 := by have := right_ne_zero_of_mul h8; rwa [eval_rename] at this
        have h7 := left_ne_zero_of_mul h8
        have hBL4 : eval (a ∘ lowerInitSub 4) d.Bhat ≠ 0 := by have := right_ne_zero_of_mul h7; rwa [eval_rename] at this
        have h6 := left_ne_zero_of_mul h7
        have hBL1 : eval (a ∘ lowerInitSub 1) d.Bhat ≠ 0 := by have := right_ne_zero_of_mul h6; rwa [eval_rename] at this
        have h5 := left_ne_zero_of_mul h6
        have hBL0 : eval (a ∘ lowerInitSub 0) d.Bhat ≠ 0 := by have := right_ne_zero_of_mul h5; rwa [eval_rename] at this
        have h4 := left_ne_zero_of_mul h5
        have hA3 : eval (a ∘ lowerInitSub 3) (topASub Q) ≠ 0 := by have := right_ne_zero_of_mul h4; rwa [eval_rename] at this
        have h3 := left_ne_zero_of_mul h4
        have hA2 : eval (a ∘ lowerInitSub 2) (topASub Q) ≠ 0 := by have := right_ne_zero_of_mul h3; rwa [eval_rename] at this
        have h2 := left_ne_zero_of_mul h3
        have hA1 : eval (a ∘ lowerInitSub 1) (topASub Q) ≠ 0 := by have := right_ne_zero_of_mul h2; rwa [eval_rename] at this
        have hA0 : eval (a ∘ lowerInitSub 0) (topASub Q) ≠ 0 := by have := left_ne_zero_of_mul h2; rwa [eval_rename] at this
        have hBp0 : eval (upperProf Q a 0) Bpart ≠ 0 := fun h0 ↦ hBp0_num (by rw [hnumBpart_ev 0 (Or.inl rfl) a ha04 ha14 hA2 hA3, h0, mul_zero])
        -- Form the polynomial in `t` from `hlimit_eq`, vanishing outside the single root of `D0 + t D1`:
        let pLHS : Polynomial K :=
          (Polynomial.C (MvPolynomial.eval (upperProf Q a 0) C0) *
              (Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 4) D0_4) + Polynomial.X * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 4) D1_4)) -
            Polynomial.C (a a34V * MvPolynomial.eval (a ∘ lowerInitSub 4) d.Bhat * MvPolynomial.eval (upperProf Q a 0) C1)) *
          Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 0) d.Bhat * MvPolynomial.eval (upperProf Q a 1) Bpart * MvPolynomial.eval (a ∘ lowerInitSub 1) (topASub Q))
        let pRHS : Polynomial K :=
          Polynomial.X ^ (1 + e) *
            (Polynomial.C (MvPolynomial.eval (upperProf Q a 1) C0) *
                (Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 4) D0_4) + Polynomial.X * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 4) D1_4)) -
              Polynomial.C (a a34V * MvPolynomial.eval (a ∘ lowerInitSub 4) d.Bhat * MvPolynomial.eval (upperProf Q a 1) C1)) *
            Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) d.Bhat * MvPolynomial.eval (upperProf Q a 0) Bpart * MvPolynomial.eval (a ∘ lowerInitSub 0) (topASub Q))
        let pDen : Polynomial K :=
          Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 4) D0_4) + Polynomial.X * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 4) D1_4)
        have hpDen_ne : pDen ≠ 0 := fun h0 ↦ by
          have hc := congrArg (fun p : Polynomial K ↦ p.coeff 1) h0
          simp [pDen, Polynomial.coeff_X_mul] at hc; exact hD1 hc
        have hp_eq : pLHS = pRHS := sub_eq_zero.mp (poly_eq_zero_of_eval_zero_outside _ _ hpDen_ne fun t ht ↦ by
          simp only [pDen, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at ht
          have hlim := hlimit_eq a ha04 ha14 hA0 hA1 hA2 hA3 ha01 ha34 hBL4 t ht
          simp only [pLHS, pRHS, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
            Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
          linear_combination hlim)
        -- Take coefficient `2 + e`: LHS has degree `≤ 1 < 2 + e`, RHS has `C0(U_1') * D1 * Bhat(L_1') * Bpart(U_0') * A(L_0')`!
        have hc := congrArg (fun p : Polynomial K ↦ p.coeff (2 + e)) hp_eq
        have hLHS_0 : pLHS.coeff (2 + e) = 0 := by
          dsimp only [pLHS]
          have hre : (Polynomial.C (MvPolynomial.eval (upperProf Q a 0) C0) *
                (Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 4) D0_4) + Polynomial.X * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 4) D1_4)) -
              Polynomial.C (a a34V * MvPolynomial.eval (a ∘ lowerInitSub 4) d.Bhat * MvPolynomial.eval (upperProf Q a 0) C1)) *
            Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 0) d.Bhat * MvPolynomial.eval (upperProf Q a 1) Bpart * MvPolynomial.eval (a ∘ lowerInitSub 1) (topASub Q)) =
              Polynomial.C ((MvPolynomial.eval (upperProf Q a 0) C0 * MvPolynomial.eval (a ∘ lowerInitSub 4) D0_4 -
                a a34V * MvPolynomial.eval (a ∘ lowerInitSub 4) d.Bhat * MvPolynomial.eval (upperProf Q a 0) C1) *
                (MvPolynomial.eval (a ∘ lowerInitSub 0) d.Bhat * MvPolynomial.eval (upperProf Q a 1) Bpart * MvPolynomial.eval (a ∘ lowerInitSub 1) (topASub Q))) +
              Polynomial.C (MvPolynomial.eval (upperProf Q a 0) C0 * MvPolynomial.eval (a ∘ lowerInitSub 4) D1_4 *
                (MvPolynomial.eval (a ∘ lowerInitSub 0) d.Bhat * MvPolynomial.eval (upperProf Q a 1) Bpart * MvPolynomial.eval (a ∘ lowerInitSub 1) (topASub Q))) *
                Polynomial.X := by simp only [map_sub, map_mul]; ring
          rw [hre, Polynomial.coeff_add, Polynomial.coeff_C, if_neg (by omega), zero_add,
            Polynomial.coeff_C_mul_X, if_neg (by omega)]
        have hRHS_c : pRHS.coeff (2 + e) = MvPolynomial.eval (upperProf Q a 1) C0 * MvPolynomial.eval (a ∘ lowerInitSub 4) D1_4 *
            (MvPolynomial.eval (a ∘ lowerInitSub 1) d.Bhat * MvPolynomial.eval (upperProf Q a 0) Bpart * MvPolynomial.eval (a ∘ lowerInitSub 0) (topASub Q)) := by
          dsimp only [pRHS]
          have hre : Polynomial.X ^ (1 + e) *
                (Polynomial.C (MvPolynomial.eval (upperProf Q a 1) C0) *
                    (Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 4) D0_4) + Polynomial.X * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 4) D1_4)) -
                  Polynomial.C (a a34V * MvPolynomial.eval (a ∘ lowerInitSub 4) d.Bhat * MvPolynomial.eval (upperProf Q a 1) C1)) *
                Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 1) d.Bhat * MvPolynomial.eval (upperProf Q a 0) Bpart * MvPolynomial.eval (a ∘ lowerInitSub 0) (topASub Q)) =
              Polynomial.C ((MvPolynomial.eval (upperProf Q a 1) C0 * MvPolynomial.eval (a ∘ lowerInitSub 4) D0_4 -
                a a34V * MvPolynomial.eval (a ∘ lowerInitSub 4) d.Bhat * MvPolynomial.eval (upperProf Q a 1) C1) *
                (MvPolynomial.eval (a ∘ lowerInitSub 1) d.Bhat * MvPolynomial.eval (upperProf Q a 0) Bpart * MvPolynomial.eval (a ∘ lowerInitSub 0) (topASub Q))) *
                Polynomial.X ^ (1 + e) +
              Polynomial.C (MvPolynomial.eval (upperProf Q a 1) C0 * MvPolynomial.eval (a ∘ lowerInitSub 4) D1_4 *
                (MvPolynomial.eval (a ∘ lowerInitSub 1) d.Bhat * MvPolynomial.eval (upperProf Q a 0) Bpart * MvPolynomial.eval (a ∘ lowerInitSub 0) (topASub Q))) *
                Polynomial.X ^ (2 + e) := by
            have hpow : (Polynomial.X : Polynomial K) ^ (2 + e) = Polynomial.X ^ (1 + e) * Polynomial.X := by
              rw [show 2 + e = (1 + e) + 1 by omega, pow_succ]
            rw [hpow]; simp only [map_sub, map_mul]; ring
          rw [hre, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, if_neg (by omega), zero_add,
            Polynomial.coeff_C_mul_X_pow, if_pos rfl]
        rw [hLHS_0, hRHS_c] at hc
        have h1 := (mul_eq_zero.mp hc.symm).resolve_right (mul_ne_zero (mul_ne_zero hBL1 hBp0) hA0)
        exact (mul_eq_zero.mp h1).resolve_right hD1
      -- Step 2: Now `C0 = 0`, so `t = 0` (Wait: `coeff 0` of `pLHS = pRHS`!) immediately kills `C1`!
      have hC1_zero : C1 = 0 := by
        refine eq_zero_of_eval_upperProf_zero_V12 d (r := 0) (Or.inl rfl)
          (fun u ↦ (degreeOf_pderiv_le _ u _).trans (hF41_deg u)) hC1_not.1 hC1_not.2.1 hC1_not.2.2
          (S₀ := {a04V, a14V}) (fun w hw ↦ by
            rcases Finset.mem_insert.mp hw with rfl | h1
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (Finset.mem_singleton.mp h1)))
          (G := G41b) hG41b_ex fun a ha haG ↦ ?_
        have ha04 : a a04V = 0 := ha a04V (Finset.mem_insert_self _ _)
        have ha14 : a a14V = 0 := ha a14V (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hupd04 : update a a04V 0 = a := by rw [← ha04, update_eq_self]
        have hupd14 : update a a14V 0 = a := by rw [← ha14, update_eq_self]
        dsimp only [G41b] at haG
        simp only [map_mul, eval_evalZeroVar, eval_X, hupd04, hupd14] at haG
        have ha34 : a a34V ≠ 0 := right_ne_zero_of_mul haG
        have h11 := left_ne_zero_of_mul haG
        have ha01 : a a01V ≠ 0 := right_ne_zero_of_mul h11
        have h10 := left_ne_zero_of_mul h11
        have hBp1_num : eval a (numBpart 1) ≠ 0 := right_ne_zero_of_mul h10
        have h9 := left_ne_zero_of_mul h10
        have h8 := left_ne_zero_of_mul h9
        have hD1 : MvPolynomial.eval (a ∘ lowerInitSub 4) D1_4 ≠ 0 := by have := right_ne_zero_of_mul h8; rwa [eval_rename] at this
        have h7 := left_ne_zero_of_mul h8
        have hBL4 : MvPolynomial.eval (a ∘ lowerInitSub 4) d.Bhat ≠ 0 := by have := right_ne_zero_of_mul h7; rwa [eval_rename] at this
        have h6 := left_ne_zero_of_mul h7
        have h5 := left_ne_zero_of_mul h6
        have hBL0 : MvPolynomial.eval (a ∘ lowerInitSub 0) d.Bhat ≠ 0 := by have := right_ne_zero_of_mul h5; rwa [eval_rename] at this
        have h4 := left_ne_zero_of_mul h5
        have hA3 : MvPolynomial.eval (a ∘ lowerInitSub 3) (topASub Q) ≠ 0 := by have := right_ne_zero_of_mul h4; rwa [eval_rename] at this
        have h3 := left_ne_zero_of_mul h4
        have hA2 : MvPolynomial.eval (a ∘ lowerInitSub 2) (topASub Q) ≠ 0 := by have := right_ne_zero_of_mul h3; rwa [eval_rename] at this
        have h2 := left_ne_zero_of_mul h3
        have hA1 : MvPolynomial.eval (a ∘ lowerInitSub 1) (topASub Q) ≠ 0 := by have := right_ne_zero_of_mul h2; rwa [eval_rename] at this
        have hA0 : MvPolynomial.eval (a ∘ lowerInitSub 0) (topASub Q) ≠ 0 := by have := left_ne_zero_of_mul h2; rwa [eval_rename] at this
        have hBp1 : MvPolynomial.eval (upperProf Q a 1) Bpart ≠ 0 := fun h0 ↦ hBp1_num (by rw [hnumBpart_ev 1 (Or.inr rfl) a ha04 ha14 hA2 hA3, h0, mul_zero])
        -- With `C0 = 0`, `hlimit_eq` becomes `-M * C1(U_0') * Bhat(L_0') * Bpart(U_1') * A(L_1') = t^(1+e) * (-M * C1(U_1') * ...)`!
        let pLHS : Polynomial K :=
          Polynomial.C (-(a a34V * MvPolynomial.eval (a ∘ lowerInitSub 4) d.Bhat * MvPolynomial.eval (upperProf Q a 0) C1) *
            MvPolynomial.eval (a ∘ lowerInitSub 0) d.Bhat * MvPolynomial.eval (upperProf Q a 1) Bpart * MvPolynomial.eval (a ∘ lowerInitSub 1) (topASub Q))
        let pRHS : Polynomial K :=
          Polynomial.X ^ (1 + e) *
            Polynomial.C (-(a a34V * MvPolynomial.eval (a ∘ lowerInitSub 4) d.Bhat * MvPolynomial.eval (upperProf Q a 1) C1) *
              MvPolynomial.eval (a ∘ lowerInitSub 1) d.Bhat * MvPolynomial.eval (upperProf Q a 0) Bpart * MvPolynomial.eval (a ∘ lowerInitSub 0) (topASub Q))
        let pDen : Polynomial K :=
          Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 4) D0_4) + Polynomial.X * Polynomial.C (MvPolynomial.eval (a ∘ lowerInitSub 4) D1_4)
        have hpDen_ne : pDen ≠ 0 := fun h0 ↦ by
          have hc := congrArg (fun p : Polynomial K ↦ p.coeff 1) h0
          simp [pDen, Polynomial.coeff_X_mul] at hc; exact hD1 hc
        have hp_eq : pLHS = pRHS := sub_eq_zero.mp (poly_eq_zero_of_eval_zero_outside _ _ hpDen_ne fun t ht ↦ by
          simp only [pDen, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at ht
          have hlim := hlimit_eq a ha04 ha14 hA0 hA1 hA2 hA3 ha01 ha34 hBL4 t ht
          simp only [hC0_zero, map_zero, zero_mul, zero_sub] at hlim
          simp only [pLHS, pRHS, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_C, Polynomial.eval_X]
          linear_combination hlim)
        have hc0 := congrArg (fun p : Polynomial K ↦ p.eval 0) hp_eq
        simp only [pLHS, pRHS, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
          zero_pow (by omega : 1 + e ≠ 0), zero_mul] at hc0
        have h1 := (mul_eq_zero.mp hc0).resolve_right hA1
        have h2 := (mul_eq_zero.mp h1).resolve_right hBp1
        have h3 := (mul_eq_zero.mp h2).resolve_right hBL0
        rw [neg_eq_zero] at h3
        exact (mul_eq_zero.mp h3).resolve_left (mul_ne_zero ha34 hBL4)
      exact ⟨hC0_zero, hC1_zero⟩
    -- Now invoke `hsub_41b` for both `evalZeroVar w12Sub d.Bhat ≠ 0` (`e = 0`) and `= 0` (`e = 1`)!
    have hC01 : C0 = 0 ∧ C1 = 0 := by
      by_cases h12 : evalZeroVar w12Sub d.Bhat ≠ 0
      · refine hsub_41b (Bpart := evalZeroVar w12Sub d.Bhat) 0 (Or.inl rfl) h12
          ⟨notMem_vars_evalZeroVar w12Sub _, fun hm ↦ d.hnot0 (vars_evalZeroVar_subset _ _ hm),
            fun hm ↦ d.hnot3 (vars_evalZeroVar_subset _ _ hm)⟩
          (fun u ↦ (degreeOf_evalZeroVar_le w12Sub u _).trans (d.hBhat_deg u))
          (fun a _ _ ε t ↦ by
            have hdec := eq_X_mul_pderiv_add_evalZeroVar (d.hBhat_deg w12Sub)
            refine ⟨?_, ?_⟩ <;>
            · conv_lhs => rw [hdec]
              rw [map_add, map_mul, eval_X, pow_zero, one_mul, if_pos rfl]
              have hlt0 := upperInitMap_weight_lt4 0 w12Sub (by decide)
              have hlt1 := upperInitMap_weight_lt4 1 w12Sub (by decide)
              first
              | (rw [upperProf_of_lt _ _ _ _ hlt0, show (⟨Fin.insertNth 0 true w12Sub.1, hlt0⟩ : InitialVertex 4) = a14V by apply Subtype.ext; dsimp only; decide, update_self]; ring)
              | (rw [upperProf_of_lt _ _ _ _ hlt1, show (⟨Fin.insertNth 1 true w12Sub.1, hlt1⟩ : InitialVertex 4) = a04V by apply Subtype.ext; dsimp only; decide, update_of_ne (by decide : a04V ≠ a14V), update_self]; ring))
      · push Not at h12
        have hBhat_fac : d.Bhat = X w12Sub * pderiv w12Sub d.Bhat := by
          have hdec := eq_X_mul_pderiv_add_evalZeroVar (d.hBhat_deg w12Sub)
          rwa [h12, add_zero] at hdec
        have hpd_ne : pderiv w12Sub d.Bhat ≠ 0 := fun h0 ↦ d.hBhat_ne (by rw [hBhat_fac, h0, mul_zero])
        refine hsub_41b (Bpart := pderiv w12Sub d.Bhat) 1 (Or.inr rfl) hpd_ne
          ⟨notMem_vars_pderiv_of_degreeOf_le_one (d.hBhat_deg w12Sub),
            fun hm ↦ d.hnot0 (vars_pderiv_sub _ _ hm), fun hm ↦ d.hnot3 (vars_pderiv_sub _ _ hm)⟩
          (fun u ↦ (degreeOf_pderiv_le w12Sub u _).trans (d.hBhat_deg u))
          (fun a _ _ ε t ↦ by
            refine ⟨?_, ?_⟩ <;>
            · conv_lhs => rw [hBhat_fac]
              rw [map_mul, eval_X, pow_one, if_neg one_ne_zero, add_zero]
              have hlt0 := upperInitMap_weight_lt4 0 w12Sub (by decide)
              have hlt1 := upperInitMap_weight_lt4 1 w12Sub (by decide)
              first
              | (rw [upperProf_of_lt _ _ _ _ hlt0, show (⟨Fin.insertNth 0 true w12Sub.1, hlt0⟩ : InitialVertex 4) = a14V by apply Subtype.ext; dsimp only; decide, update_self])
              | (rw [upperProf_of_lt _ _ _ _ hlt1, show (⟨Fin.insertNth 1 true w12Sub.1, hlt1⟩ : InitialVertex 4) = a04V by apply Subtype.ext; dsimp only; decide, update_of_ne (by decide : a04V ≠ a14V), update_self]))
    change F41 = 0; rw [hF41_eq, hC01.1, hC01.2, mul_zero, add_zero]

/-- **Lemma 4.1:** Under `TopB0Data Q`, `A|_{w₁₂ = 0} = y₀ y₃ A₁₁` for a multiaffine polynomial
`A₁₁` independent of `{w₁₂, y₀, y₃}`. -/
theorem lemma_4_1 [Infinite K] {Q : MvPolynomial (Vertex 4) K} (d : TopB0Data Q) :
    ∃ A11 : MvPolynomial NonTop4 K,
      evalZeroVar w12Sub (topASub Q) = X (w3Sub 0) * X (w3Sub 3) * A11 ∧
      w12Sub ∉ A11.vars ∧ w3Sub 0 ∉ A11.vars ∧ w3Sub 3 ∉ A11.vars ∧
      (∀ u : NonTop4, A11.degreeOf u ≤ 1) := by
  have hMA := d.hyp.cand.multiAffine
  have hA_deg := degreeOf_topASub_le_one hMA
  have hy0 : evalZeroVar (w3Sub 0) (evalZeroVar w12Sub (topASub Q)) = 0 :=
    evalZeroVar_w12_y0_topASub_eq_zero d
  have hy3 : evalZeroVar (w3Sub 3) (evalZeroVar w12Sub (topASub Q)) = 0 := by
    have hrev := evalZeroVar_w12_y0_topASub_eq_zero d.rev
    rw [topASub_revDirPoly' hMA, evalZeroVar_rename_revNonTop, revNonTop_w12Sub,
      evalZeroVar_rename_revNonTop, revNonTop_w3Sub_0] at hrev
    exact rename_injective revNonTop revNonTop_injective (hrev.trans (map_zero _).symm)
  have hdeg12 : ∀ u : NonTop4, (evalZeroVar w12Sub (topASub Q)).degreeOf u ≤ 1 := fun u ↦
    (degreeOf_evalZeroVar_le w12Sub u _).trans (hA_deg u)
  have h1 := eq_X_mul_pderiv_add_evalZeroVar (hdeg12 (w3Sub 0))
  rw [hy0, add_zero] at h1
  set A1 := pderiv (w3Sub 0) (evalZeroVar w12Sub (topASub Q))
  have hA1_y3 : evalZeroVar (w3Sub 3) A1 = 0 := by
    dsimp only [A1]; rw [evalZeroVar_pderiv (by decide) (hdeg12 (w3Sub 0)), hy3, map_zero]
  have h2 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_pderiv_le (w3Sub 0) (w3Sub 3) _).trans (hdeg12 _))
  rw [hA1_y3, add_zero] at h2
  set A11 := pderiv (w3Sub 3) A1
  refine ⟨A11, ?_, ?_, ?_, ?_, fun u ↦ ((degreeOf_pderiv_le (w3Sub 3) u _).trans (degreeOf_pderiv_le (w3Sub 0) u _)).trans (hdeg12 u)⟩
  · calc evalZeroVar w12Sub (topASub Q) = X (w3Sub 0) * A1 := h1
      _ = X (w3Sub 0) * (X (w3Sub 3) * A11) := by dsimp only [A1]; rw [h2]
      _ = X (w3Sub 0) * X (w3Sub 3) * A11 := by ring
  · exact fun hm ↦ notMem_vars_evalZeroVar w12Sub (topASub Q) (vars_pderiv_sub _ _ (vars_pderiv_sub _ _ hm))
  · exact fun hm ↦ notMem_vars_pderiv_of_degreeOf_le_one (hdeg12 (w3Sub 0)) (vars_pderiv_sub _ _ hm)
  · exact notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_pderiv_le (w3Sub 0) (w3Sub 3) _).trans (hdeg12 _))

end TopB0Part2

end
end IntegrableSystems.BHCC.GlobalO1Branch2W2
