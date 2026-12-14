module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcPeel
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcPolarity

/-!
# World II, Subcase S2, `Q ∈ J_c`: Zero-Preserving Möbius Gauge & Step 2–3 Reductions (`World2S2JcZeroMobius`)

Over ANY infinite field `K` (no `[CharZero K]` needed):

1. **Zero-Preserving Diagonal Möbius Gauge (`zeroMobiusPoly`, `allDegCandidate_zeroMobiusPoly`,
   `eval_zeroMobiusPoly`, `eval_pderiv_top4V_zeroMobiusPoly`, `exists_zeroMobius_avoid_vanish`):**
   `zeroMobiusPoly lam P := invertPoly (commonTranslatePoly lam (invertPoly P))` implements
   `x_v ↦ y_v / (1 + lam * y_v)` (cleared by `∏ v, (1 + lam * y_v)`).
   - Preserves `AllDegCandidate` over every `[Infinite K]`.
   - Fixes `0` (`0 / (1 + 0) = 0`), so EVERY coordinate-subspace vanishing property
     `(∀ v ∈ S, w v = 0) → eval w P = 0` is 100% preserved.
   - For any finite family of coordinate subspaces `T i` (`top4V ∉ T i`) on which `P` does not
     vanish identically, there exists `lam : K` such that `pderiv top4V (zeroMobiusPoly lam P)` is
     simultaneously NONZERO on every `T i`!
2. **Complete `s = 4` Step 2 (`step2_div_bot4V_of_indep_lagW3`):**
   If `AllDegCandidate P` has `pderiv top4V P` nonzero on every pair `{singV m = singV n = 0}` and
   the top solve `r_P` restricted to `{bot4V = 0}` is independent of `lagW3 0..3`, then there exists
   a constant `c₀ : K` such that **`∀ w, w bot4V = 0 → eval w (topAt c₀ P) = 0`** (`X bot4V ∣ topAt c₀ P`)!
3. **`a_∅ = 0` Collapse (`step3_a_empty_w3_collapse`):**
   Whenever `∀ w, w bot4V = 0 → eval w (topAt c₀ P) = 0`, setting `b bot5V = 0` forces ALL five lower
   faces to output `c₀`, whence either `(pderiv top4V P)|_{W_3 = c₀} = 0` or there exists `d : K`
   such that **`∀ w, (∀ q : Fin 4, w (lagW3 q) = c₀) → eval w (topAt d P) = 0`**!
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

variable {K : Type*} [Field K]

/-! ### 1. Zero-Preserving Diagonal Möbius Gauge -/

/-- Zero-preserving simultaneous diagonal Möbius gauge `x_v ↦ y_v / (1 + lam * y_v)` (cleared of
denominators by `∏ v, (1 + lam * y_v)`). -/
def zeroMobiusPoly (lam : K) (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  invertPoly (commonTranslatePoly lam (invertPoly P))

/-- `zeroMobiusPoly` preserves `AllDegCandidate` over every infinite field `K`. -/
theorem allDegCandidate_zeroMobiusPoly [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate P) (lam : K) : AllDegCandidate (zeroMobiusPoly lam P) :=
  allDegCandidate_commonMobiusPoly (allDegCandidate_invertPoly hC) lam

theorem isMultiAffine_zeroMobiusPoly (lam : K) (P : MvPolynomial (Vertex 4) K) :
    IsMultiAffine (zeroMobiusPoly lam P) :=
  isMultiAffine_invertPoly _

/-- Exact cleared evaluation formula for `zeroMobiusPoly lam P` at EVERY `y` with
`∀ v, 1 + lam * y v ≠ 0` (including when some or all `y v = 0`!). -/
theorem eval_zeroMobiusPoly [Infinite K] (lam : K) {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {y : Vertex 4 → K} (hy : ∀ v : Vertex 4, 1 + lam * y v ≠ 0) :
    eval y (zeroMobiusPoly lam P) =
      (∏ v : Vertex 4, (1 + lam * y v)) * eval (fun v ↦ y v / (1 + lam * y v)) P := by
  -- Build the polynomial `R_P` in `Vertex 4` representing `(∏ v, (1 + lam * X v)) * P(X / (1 + lam * X))`!
  -- Because `P` is multiaffine, every monomial `∏_{v ∈ S} X v` becomes `(∏_{v ∈ S} X v) * (∏_{v ∉ S} (1 + C lam * X v))`.
  classical
  let R : MvPolynomial (Vertex 4) K :=
    ∑ m ∈ P.support, C (P.coeff m) *
      ∏ v : Vertex 4, if m v = 0 then (1 + C lam * X v) else X v
  have eval_R (w : Vertex 4 → K) (hw : ∀ v, 1 + lam * w v ≠ 0) :
      eval w R = (∏ v : Vertex 4, (1 + lam * w v)) * eval (fun v ↦ w v / (1 + lam * w v)) P := by
    dsimp only [R]
    conv_rhs => rw [P.as_sum, map_sum, Finset.mul_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [map_mul, eval_C, map_prod, eval_monomial, ← mul_assoc, mul_comm (∏ v, (1 + lam * w v)),
      mul_assoc]
    congr 1
    rw [Finsupp.prod]
    have hprod_eq : (∏ x ∈ m.support, (w x / (1 + lam * w x)) ^ m x) =
        ∏ v : Vertex 4, if m v = 0 then 1 else w v / (1 + lam * w v) := by
      rw [← Finset.prod_subset (Finset.subset_univ m.support)]
      · refine Finset.prod_congr rfl fun v hv ↦ ?_
        have hpos : m v ≠ 0 := Finsupp.mem_support_iff.mp hv
        have hle1 : m v ≤ 1 := (monomial_le_degreeOf v hm).trans (hMA v)
        have hm1 : m v = 1 := by omega
        rw [ite_eq_right hpos, hm1, pow_one]
      · intro v _ hv
        have hm0 : m v = 0 := Finsupp.notMem_support_iff.mp hv
        rw [ite_eq_left hm0]
    rw [hprod_eq, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases hm0 : m v = 0
    · rw [ite_eq_left hm0, ite_eq_left hm0, map_add, map_one, map_mul, eval_C, eval_X, mul_one]
    · rw [ite_eq_right hm0, ite_eq_right hm0, eval_X, mul_div_cancel₀ _ (hw v)]
  -- Show `zeroMobiusPoly lam P = R` on the Zariski-open locus `∏ v, X v * (1 + C lam * X v) ≠ 0`!
  let nz : MvPolynomial (Vertex 4) K := ∏ v : Vertex 4, (X v * (1 + C lam * X v))
  have hnz_ne : nz ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun v _ ↦ mul_ne_zero (X_ne_zero v) ?_
    intro h0
    have h1 := congrArg (MvPolynomial.eval (0 : Vertex 4 → K)) h0
    simp at h1
  have hEq : zeroMobiusPoly lam P = R := by
    rw [← sub_eq_zero]
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hnz_ne fun w hw ↦ ?_
    dsimp only [nz] at hw
    simp only [map_prod, map_mul, map_add, map_one, eval_C, eval_X, Finset.prod_ne_zero_iff,
      mul_ne_zero_iff] at hw
    have hw0 : ∀ v, w v ≠ 0 := fun v ↦ (hw v (Finset.mem_univ v)).1
    have hw1 : ∀ v, 1 + lam * w v ≠ 0 := fun v ↦ (hw v (Finset.mem_univ v)).2
    have hinv_ne : ∀ v, (w v)⁻¹ + lam ≠ 0 := fun v ↦ by
      have h1 : (w v)⁻¹ + lam = (1 + lam * w v) / w v := by
        field_simp [hw0 v]
      rw [h1]; exact div_ne_zero (hw1 v) (hw0 v)
    rw [map_sub, sub_eq_zero, eval_R w hw1]
    unfold zeroMobiusPoly
    have hMA1 : IsMultiAffine (invertPoly P) := isMultiAffine_invertPoly P
    have hMA2 : IsMultiAffine (commonTranslatePoly lam (invertPoly P)) := by
      intro v
      -- Use `degreeOf_translateAlgEquiv` via `commonTranslatePoly`
      have hle : (commonTranslatePoly lam (invertPoly P)).degreeOf v ≤ (invertPoly P).degreeOf v := by
        unfold commonTranslatePoly AffineCubeConjugacy.substitute
        classical
        conv_lhs => rw [(invertPoly P).as_sum]
        rw [map_sum]
        refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun m hm ↦ ?_)
        rw [MvPolynomial.bind₁_monomial]
        refine (degreeOf_mul_le v _ _).trans ?_
        rw [degreeOf_C, zero_add]
        refine (degreeOf_prod_le v _ _).trans ?_
        have hm_le : m v ≤ (invertPoly P).degreeOf v := monomial_le_degreeOf v hm
        have hterm : ∀ u ∈ m.support,
            ((C (1 : K) * X u + C lam : MvPolynomial (Vertex 4) K) ^ m u).degreeOf v ≤
              if u = v then m v else 0 := by
          intro u _
          refine (degreeOf_pow_le v _ _).trans ?_
          by_cases huv : u = v
          · subst huv
            rw [ite_eq_left rfl]
            have h1 : (C (1 : K) * X u + C lam : MvPolynomial (Vertex 4) K).degreeOf u ≤ 1 := by
              refine (degreeOf_add_le u _ _).trans (max_le ?_ ?_)
              · refine (degreeOf_mul_le u _ _).trans ?_
                rw [degreeOf_C, zero_add, degreeOf_X, ite_eq_left rfl]
              · rw [degreeOf_C]; exact Nat.zero_le _
            exact (Nat.mul_le_mul_left _ h1).trans (by omega)
          · rw [ite_eq_right huv]
            have h0 : (C (1 : K) * X u + C lam : MvPolynomial (Vertex 4) K).degreeOf v = 0 := by
              refine Nat.eq_zero_of_le_zero ((degreeOf_add_le v _ _).trans (max_le ?_ ?_))
              · refine (degreeOf_mul_le v _ _).trans ?_
                rw [degreeOf_C, zero_add, degreeOf_X, ite_eq_right (Ne.symm huv)]
              · rw [degreeOf_C]
            rw [h0, mul_zero]
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [Finset.sum_ite_eq']
        split_ifs <;> omega
      exact hle.trans (hMA1 v)
    rw [eval_invertPoly hMA2 w hw0, eval_commonTranslatePoly,
      eval_invertPoly hMA (fun v ↦ (w v)⁻¹ + lam) hinv_ne, ← mul_assoc, ← Finset.prod_mul_distrib]
    have hprod_eq : (∏ v : Vertex 4, w v * ((w v)⁻¹ + lam)) = ∏ v : Vertex 4, (1 + lam * w v) :=
      Finset.prod_congr rfl fun v _ ↦ by field_simp [hw0 v]
    have harg_eq : (fun v : Vertex 4 ↦ ((w v)⁻¹ + lam)⁻¹) = fun v ↦ w v / (1 + lam * w v) := by
      funext v; field_simp [hw0 v, hw1 v]
    rw [hprod_eq, harg_eq]
  rw [hEq, eval_R y hy]

/-- Exact formula for `eval y (pderiv top4V (zeroMobiusPoly lam P))` at every `y` with
`∀ v ≠ top4V, 1 + lam * y v ≠ 0`! -/
theorem eval_pderiv_top4V_zeroMobiusPoly [Infinite K] (lam : K) {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {y : Vertex 4 → K}
    (hy : ∀ v : Vertex 4, v ≠ top4V → 1 + lam * y v ≠ 0) :
    eval y (pderiv top4V (zeroMobiusPoly lam P)) =
      (∏ v ∈ Finset.univ.erase top4V, (1 + lam * y v)) *
        (eval (fun v ↦ y v / (1 + lam * y v)) (pderiv top4V P) +
          lam * eval (fun v ↦ y v / (1 + lam * y v)) (killVarBT top4V P)) := by
  have hMAz := isMultiAffine_zeroMobiusPoly lam P
  -- Pick `t : K` with `t ≠ 0` and `1 + lam * t ≠ 0` (exists since `Infinite K`!)
  classical
  let badT : Finset K := if lam = 0 then {0} else {0, -lam⁻¹}
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset badT
  have ht0 : t ≠ 0 := by
    intro h0; subst h0; apply ht; dsimp only [badT]; split_ifs <;> simp
  have ht1 : 1 + lam * t ≠ 0 := by
    by_cases hl : lam = 0
    · rw [hl, zero_mul, add_zero]; exact one_ne_zero
    · intro h0; apply ht
      dsimp only [badT]; rw [ite_eq_right hl]
      refine Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ?_)
      field_simp [hl]; linear_combination h0
  have hy_upd (s : K) (hs : 1 + lam * s ≠ 0) : ∀ v : Vertex 4, 1 + lam * update y top4V s v ≠ 0 := by
    intro v
    by_cases hv : v = top4V
    · subst hv; rwa [update_self]
    · rw [update_of_ne hv]; exact hy v hv
  have h0_eval := eval_zeroMobiusPoly lam hMA (hy_upd 0 (by simp))
  have ht_eval := eval_zeroMobiusPoly lam hMA (hy_upd t ht1)
  have hlin := eval_update_of_degreeOf_le_one (hMAz top4V) y t
  rw [h0_eval, ht_eval] at hlin
  -- Expand `eval · P` using `P = killVarBT top4V P + X top4V * pderiv top4V P`
  have hP_dec (f : Vertex 4 → K) :
      eval f P = eval f (killVarBT top4V P) + f top4V * eval f (pderiv top4V P) := by
    conv_lhs => rw [eq_killVarBT_add_X_mul_pderiv (hMA top4V)]
    simp only [map_add, map_mul, eval_X]
  have hkill_indep (f g : Vertex 4 → K) (hfg : ∀ v, v ≠ top4V → f v = g v) :
      eval f (killVarBT top4V P) = eval g (killVarBT top4V P) :=
    eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) (degreeOf_killVarBT_self top4V P) hfg
  have hpd_indep (f g : Vertex 4 → K) (hfg : ∀ v, v ≠ top4V → f v = g v) :
      eval f (pderiv top4V P) = eval g (pderiv top4V P) :=
    eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)) hfg
  have harg_agree (s : K) : ∀ v, v ≠ top4V →
      update y top4V s v / (1 + lam * update y top4V s v) = y v / (1 + lam * y v) := by
    intro v hv; rw [update_of_ne hv]
  have hprod_split (s : K) :
      (∏ v : Vertex 4, (1 + lam * update y top4V s v)) =
        (1 + lam * s) * ∏ v ∈ Finset.univ.erase top4V, (1 + lam * y v) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ top4V), update_self]
    refine congrArg ((1 + lam * s) * ·) (Finset.prod_congr rfl fun v hv ↦ ?_)
    rw [update_of_ne (Finset.ne_of_mem_erase hv)]
  rw [hprod_split t, hprod_split 0, hP_dec, hP_dec,
    hkill_indep _ _ (harg_agree t), hpd_indep _ _ (harg_agree t),
    hkill_indep _ _ (harg_agree 0), hpd_indep _ _ (harg_agree 0)] at hlin
  simp only [update_self, zero_div, zero_mul, add_zero, mul_zero, one_mul] at hlin
  have hdiv : (1 + lam * t) * (t / (1 + lam * t)) = t := mul_div_cancel₀ t ht1
  refine mul_left_cancel₀ ht0 ?_
  calc t * eval y (pderiv top4V (zeroMobiusPoly lam P))
      = (1 + lam * t) * (∏ v ∈ Finset.univ.erase top4V, (1 + lam * y v)) *
          (eval (fun v ↦ y v / (1 + lam * y v)) (killVarBT top4V P) +
            t / (1 + lam * t) * eval (fun v ↦ y v / (1 + lam * y v)) (pderiv top4V P)) -
        (∏ v ∈ Finset.univ.erase top4V, (1 + lam * y v)) *
          eval (fun v ↦ y v / (1 + lam * y v)) (killVarBT top4V P) := by linear_combination -hlin
    _ = (∏ v ∈ Finset.univ.erase top4V, (1 + lam * y v)) *
          ((1 + lam * t) * eval (fun v ↦ y v / (1 + lam * y v)) (killVarBT top4V P) +
            ((1 + lam * t) * (t / (1 + lam * t))) * eval (fun v ↦ y v / (1 + lam * y v)) (pderiv top4V P) -
            eval (fun v ↦ y v / (1 + lam * y v)) (killVarBT top4V P)) := by ring
    _ = t * ((∏ v ∈ Finset.univ.erase top4V, (1 + lam * y v)) *
          (eval (fun v ↦ y v / (1 + lam * y v)) (pderiv top4V P) +
            lam * eval (fun v ↦ y v / (1 + lam * y v)) (killVarBT top4V P))) := by
        rw [hdiv]; ring

/-- **Universal Zero-Preserving Regularization (`[Infinite K]`):**
Given an `AllDegCandidate P` and ANY finite family of coordinate subspaces `T : ι → Finset (Vertex 4)`
(`top4V ∉ T i`) on which `P` does not vanish identically, there exists `lam : K` such that
`P' := zeroMobiusPoly lam P` is an `AllDegCandidate P'` that:
- preserves EVERY coordinate-subspace vanishing condition `(∀ v ∈ S, w v = 0) → eval w P = 0`, AND
- satisfies `∀ i, ∃ y, (∀ v ∈ T i, y v = 0) ∧ eval y (pderiv top4V P') ≠ 0`! -/
theorem exists_zeroMobius_avoid_vanish [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate P) {ι : Type*} [Fintype ι] (T : ι → Finset (Vertex 4))
    (hT_top : ∀ i, top4V ∉ T i)
    (hT_ne : ∀ i, ∃ w : Vertex 4 → K, (∀ v ∈ T i, w v = 0) ∧ eval w P ≠ 0) :
    ∃ lam : K,
      AllDegCandidate (zeroMobiusPoly lam P) ∧
      (∀ (S : Finset (Vertex 4)), (∀ w : Vertex 4 → K, (∀ v ∈ S, w v = 0) → eval w P = 0) →
        ∀ y : Vertex 4 → K, (∀ v ∈ S, y v = 0) → eval y (zeroMobiusPoly lam P) = 0) ∧
      (∀ i : ι, ∃ y : Vertex 4 → K, (∀ v ∈ T i, y v = 0) ∧
        eval y (pderiv top4V (zeroMobiusPoly lam P)) ≠ 0) := by
  classical
  choose w hwZ hwP using hT_ne
  -- For each `i`, at least one of `eval (w i) A` and `eval (w i) B` is nonzero!
  have hAB_ne (i : ι) : eval (w i) (pderiv top4V P) ≠ 0 ∨ eval (w i) (killVarBT top4V P) ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have hdec := eq_killVarBT_add_X_mul_pderiv (hC.multiAffine top4V)
    have h0 := congrArg (MvPolynomial.eval (w i)) hdec
    simp only [map_add, map_mul, eval_X, hboth.1, hboth.2, mul_zero, add_zero] at h0
    exact hwP i h0
  let badDen (i : ι) : Finset K :=
    (Finset.univ.erase top4V).biUnion fun v ↦ if w i v = 0 then ∅ else {(w i v)⁻¹}
  let badLin (i : ι) : Finset K :=
    if eval (w i) (killVarBT top4V P) = 0 then ∅
    else {-eval (w i) (pderiv top4V P) / eval (w i) (killVarBT top4V P)}
  let badAll : Finset K := Finset.univ.biUnion fun i ↦ badDen i ∪ badLin i
  obtain ⟨lam, hlam⟩ := Infinite.exists_notMem_finset badAll
  refine ⟨lam, allDegCandidate_zeroMobiusPoly hC lam, ?_, ?_⟩
  · -- Preservation of every coordinate-subspace vanishing property
    intro S hS y hyS
    -- Show `eval₂ C (fun v ↦ if v ∈ S then 0 else X v) (zeroMobiusPoly lam P) = 0` via Zariski density!
    let subS : Vertex 4 → MvPolynomial (Vertex 4) K := fun v ↦ if v ∈ S then 0 else X v
    let nz : MvPolynomial (Vertex 4) K := ∏ v : Vertex 4, (1 + C lam * subS v)
    have hnz_ne : nz ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun v _ ↦ ?_
      intro h0
      have h1 := congrArg (MvPolynomial.eval (0 : Vertex 4 → K)) h0
      by_cases hv : v ∈ S <;> simp [subS, hv] at h1
    have hsub0 : eval₂ C subS (zeroMobiusPoly lam P) = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hnz_ne fun z hz ↦ ?_
      dsimp only [nz] at hz
      simp only [map_prod, map_add, map_one, map_mul, eval_C, Finset.prod_ne_zero_iff] at hz
      have hkill (v : Vertex 4) : 1 + lam * eval z (subS v) ≠ 0 := hz v (Finset.mem_univ v)
      have hev : eval z (eval₂ C subS (zeroMobiusPoly lam P)) =
          eval (fun v ↦ eval z (subS v)) (zeroMobiusPoly lam P) := by
        have hgen (F : MvPolynomial (Vertex 4) K) :
            eval z (eval₂ C subS F) = eval (fun v ↦ eval z (subS v)) F := by
          induction F using MvPolynomial.induction_on with
          | C a => simp
          | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
          | mul_X p v ih => simp only [eval₂_mul, eval₂_X, map_mul, eval_X, ih]
        exact hgen _
      rw [hev, eval_zeroMobiusPoly lam hC.multiAffine hkill]
      have hzero : eval (fun v ↦ eval z (subS v) / (1 + lam * eval z (subS v))) P = 0 := by
        refine hS _ fun v hv ↦ ?_
        simp [subS, hv]
      rw [hzero, mul_zero]
    have h1 := congrArg (MvPolynomial.eval y) hsub0
    have hevy : eval y (eval₂ C subS (zeroMobiusPoly lam P)) = eval y (zeroMobiusPoly lam P) := by
      have hgen (F : MvPolynomial (Vertex 4) K) :
          eval y (eval₂ C subS F) = eval (fun v ↦ eval y (subS v)) F := by
        induction F using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
        | mul_X p v ih => simp only [eval₂_mul, eval₂_X, map_mul, eval_X, ih]
      rw [hgen]
      refine congrArg (fun f ↦ eval f (zeroMobiusPoly lam P)) (funext fun v ↦ ?_)
      by_cases hv : v ∈ S
      · simp [subS, hv, hyS v hv]
      · simp [subS, hv]
    rw [hevy, map_zero] at h1
    exact h1
  · -- Nonvanishing of `pderiv top4V (zeroMobiusPoly lam P)` on every `T i`
    intro i
    have h1_sub_ne (v : Vertex 4) (hv : v ≠ top4V) : 1 - lam * w i v ≠ 0 := by
      by_cases hwv : w i v = 0
      · rw [hwv, mul_zero, sub_zero]; exact one_ne_zero
      · intro h0
        apply hlam
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_left _ ?_⟩
        refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩, ?_⟩
        rw [ite_eq_right hwv, Finset.mem_singleton]
        field_simp [hwv]; linear_combination -h0
    let yi : Vertex 4 → K := fun v ↦ if v = top4V then 0 else w i v / (1 - lam * w i v)
    have hyi_den (v : Vertex 4) (hv : v ≠ top4V) : 1 + lam * yi v ≠ 0 := by
      have hne := h1_sub_ne v hv
      have heq : 1 + lam * yi v = (1 - lam * w i v)⁻¹ := by
        dsimp only [yi]; rw [ite_eq_right hv]; field_simp [hne]; ring
      rw [heq]; exact inv_ne_zero hne
    have hyi_arg (v : Vertex 4) (hv : v ≠ top4V) : yi v / (1 + lam * yi v) = w i v := by
      have hne := h1_sub_ne v hv
      have hden : 1 + lam * yi v = (1 - lam * w i v)⁻¹ := by
        dsimp only [yi]; rw [ite_eq_right hv]; field_simp [hne]; ring
      rw [hden, div_inv_eq_mul]
      dsimp only [yi]; rw [ite_eq_right hv, div_mul_cancel₀ _ hne]
    refine ⟨yi, fun v hv ↦ ?_, ?_⟩
    · have hv_top : v ≠ top4V := fun h ↦ hT_top i (h ▸ hv)
      dsimp only [yi]; rw [ite_eq_right hv_top, hwZ i v hv, zero_div]
    · rw [eval_pderiv_top4V_zeroMobiusPoly lam hC.multiAffine hyi_den]
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun v hv ↦
        hyi_den v (Finset.ne_of_mem_erase hv)) ?_
      have hA_eq : eval (fun v ↦ yi v / (1 + lam * yi v)) (pderiv top4V P) =
          eval (w i) (pderiv top4V P) :=
        eval₂_eq_of_degreeOf_zero_bt (RingHom.id K)
          (degreeOf_pderiv_self_eq_zero_bt (hC.multiAffine top4V)) hyi_arg
      have hB_eq : eval (fun v ↦ yi v / (1 + lam * yi v)) (killVarBT top4V P) =
          eval (w i) (killVarBT top4V P) :=
        eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) (degreeOf_killVarBT_self top4V P) hyi_arg
      rw [hA_eq, hB_eq]
      by_cases hB0 : eval (w i) (killVarBT top4V P) = 0
      · rw [hB0, mul_zero, add_zero]
        exact (hAB_ne i).resolve_right (not_not.mpr hB0)
      · intro h0
        apply hlam
        refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_union_right _ ?_⟩
        dsimp only [badLin]
        rw [ite_eq_right hB0, Finset.mem_singleton]
        field_simp [hB0]; linear_combination h0

/-! ### 2. `s = 4` Step 2: `X bot4V ∣ topAt c₀ P` from `lagW3`-Independence on `{bot4V = 0}` -/

def initWt1 (i : Fin 5) : InitialVertex 4 :=
  ⟨fun k : Fin 5 ↦ decide (k = i), by revert i; decide⟩

private theorem ins_true_bot4V_eq_initWt1 (i : Fin 5) :
    (Fin.insertNth i true bot4V : Vertex 5) = (initWt1 i).1 := by
  revert i; decide

private theorem rem_initWt1_of_ne {m i : Fin 5} (h : m ≠ i) :
    ∃ r : Fin 4, Fin.removeNth m (initWt1 i).1 = singV r := by
  revert m i h; decide

private theorem initWt1_apply (i m : Fin 5) : (initWt1 i).1 m = decide (m = i) := rfl

private theorem wt_ins_true_lt4_zm (i : Fin 5) (v : Vertex 4) (hv : Cube.weight v ≤ 2) :
    Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by
  revert i v hv; decide

private theorem exists_other_face_false_zm (i : Fin 5) (v : Vertex 4)
    (hv : Cube.weight v = 1 ∨ Cube.weight v = 2) :
    ∃ j : Fin 5, j ≠ i ∧ (Fin.insertNth i true v : Vertex 5) j = false := by
  revert i v hv; decide

private theorem eq_bot4V_of_wt0_zm (v : Vertex 4) (h : Cube.weight v = 0) : v = bot4V := by
  revert v h; decide

private theorem eq_top4V_of_wt4_zm (v : Vertex 4) (h : Cube.weight v = 4) : v = top4V := by
  revert v h; decide

private theorem eq_lagW3_of_wt3_zm (v : Vertex 4) (h : Cube.weight v = 3) : v = lagW3 (lagW3Idx v) := by
  revert v h; decide

private theorem bot4V_wt_le2_zm : Cube.weight bot4V ≤ 2 := by decide

private theorem bot4V_ne_top4V_zm : bot4V ≠ top4V := by decide

private theorem lagW3_wt4_ins_zm (k : Fin 5) (q : Fin 4) :
    Cube.weight (Fin.insertNth k true (lagW3 q) : Vertex 5) = 4 := by
  revert k q; decide

private theorem top4V_wt5_ins_zm (k : Fin 5) :
    Cube.weight (Fin.insertNth k true top4V : Vertex 5) = 5 := by
  revert k; decide

private theorem rem_initWt1_self_zm (a : Fin 5) : Fin.removeNth a (initWt1 a).1 = bot4V := by
  revert a; decide

private theorem not_wt_ins_false_top4V_lt4_zm (l : Fin 5) :
    ¬ Cube.weight (Fin.insertNth l false top4V : Vertex 5) < 4 := by
  revert l; decide

private theorem ins_true_ne_initWt1_of_wt_ge1 (i k : Fin 5) (v : Vertex 4)
    (hv : Cube.weight v = 1 ∨ Cube.weight v = 2) :
    (Fin.insertNth i true v : Vertex 5) ≠ (initWt1 k).1 := by
  revert i k v hv; decide

private theorem initWt1_ne_of_ne_zm {i j : Fin 5} (h : i ≠ j) : initWt1 i ≠ initWt1 j := by
  intro heq
  have h1 := congrFun (congrArg Subtype.val heq) i
  simp [initWt1, h] at h1

private theorem eval_aeval_zm {σ τ : Type*} (f : σ → MvPolynomial τ K)
    (Q : MvPolynomial σ K) (x : τ → K) :
    eval x (aeval f Q) = eval (fun v ↦ eval x (f v)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v ih => simp only [map_mul, aeval_X, eval_X, ih]

/-- **UFD Factoring Lemma for `lagW3`-Independence on `{bot4V = 0}`:**
If `A₀, B₀` (`bot4V`-free, `top4V`-free, `A₀ ≠ 0`) satisfy `B₀(w₁) A₀(w₂) = B₀(w₂) A₀(w₁)` whenever
`w₁, w₂` agree on weight `≤ 2`, then writing `g = gcd B₀ A₀`, `B₀ = g * N`, `A₀ = g * D`, both `N`
and `D` have `degreeOf (lagW3 q) = 0` for all `q : Fin 4` (and `degreeOf bot4V = 0`, `degreeOf top4V = 0`)! -/
private theorem lagW3_wt_zm (q : Fin 4) : Cube.weight (lagW3 q) = 3 := by revert q; decide

private theorem lagW3_missCoord_ins_zm (k : Fin 5) (q : Fin 4) :
    missCoord (Fin.insertNth k true (lagW3 q) : Vertex 5) = k.succAbove q := by
  revert k q; decide

private theorem lagW3Idx_lagW3_zm (q : Fin 4) : lagW3Idx (lagW3 q) = q := by revert q; decide

theorem exists_coprime_indep_lagW3_of_cross [Infinite K]
    {A₀ B₀ : MvPolynomial (Vertex 4) K} (hA₀ : A₀ ≠ 0)
    (hA₀_bot : A₀.degreeOf bot4V = 0) (hA₀_top : A₀.degreeOf top4V = 0)
    (hB₀_bot : B₀.degreeOf bot4V = 0) (hB₀_top : B₀.degreeOf top4V = 0)
    (hcross : ∀ w₁ w₂ : Vertex 4 → K, (∀ v : Vertex 4, Cube.weight v ≤ 2 → w₁ v = w₂ v) →
      eval w₁ B₀ * eval w₂ A₀ = eval w₂ B₀ * eval w₁ A₀) :
    ∃ g N D : MvPolynomial (Vertex 4) K,
      B₀ = g * N ∧ A₀ = g * D ∧ D ≠ 0 ∧ g ≠ 0 ∧
      N.degreeOf bot4V = 0 ∧ N.degreeOf top4V = 0 ∧
      D.degreeOf bot4V = 0 ∧ D.degreeOf top4V = 0 ∧
      (∀ q : Fin 4, N.degreeOf (lagW3 q) = 0 ∧ D.degreeOf (lagW3 q) = 0) := by
  classical
  let _ : GCDMonoid (MvPolynomial (Vertex 4) K) :=
    UniqueFactorizationMonoid.toGCDMonoid (MvPolynomial (Vertex 4) K)
  set g := gcd B₀ A₀
  obtain ⟨N, hN⟩ := gcd_dvd_left B₀ A₀
  obtain ⟨D, hD⟩ := gcd_dvd_right B₀ A₀
  have hg_ne : g ≠ 0 := fun h0 ↦ hA₀ (by rw [hD]; change g * D = 0; rw [h0, zero_mul])
  have hD_ne : D ≠ 0 := fun h0 ↦ hA₀ (by rw [hD]; change g * D = 0; rw [h0, mul_zero])
  have hcop : IsRelPrime N D := by
    intro r hrN hrD
    have hrg : g * r ∣ gcd B₀ A₀ :=
      dvd_gcd (hN ▸ mul_dvd_mul_left g hrN) (hD ▸ mul_dvd_mul_left g hrD)
    obtain ⟨s, hs⟩ := hrg
    have h1 : g * (r * s) = g * 1 := by rw [← mul_assoc, ← hs, mul_one]
    exact isUnit_iff_exists_inv.mpr ⟨s, mul_left_cancel₀ hg_ne h1⟩
  have hD_bot : D.degreeOf bot4V = 0 := by
    have hd := hA₀_bot; rw [hD, MvPolynomial.degreeOf_mul_eq hg_ne hD_ne] at hd; omega
  have hD_top : D.degreeOf top4V = 0 := by
    have hd := hA₀_top; rw [hD, MvPolynomial.degreeOf_mul_eq hg_ne hD_ne] at hd; omega
  have hN_bot : N.degreeOf bot4V = 0 := by
    by_cases hN0 : N = 0
    · rw [hN0, degreeOf_zero]
    · have hd := hB₀_bot; rw [hN, MvPolynomial.degreeOf_mul_eq hg_ne hN0] at hd; omega
  have hN_top : N.degreeOf top4V = 0 := by
    by_cases hN0 : N = 0
    · rw [hN0, degreeOf_zero]
    · have hd := hB₀_top; rw [hN, MvPolynomial.degreeOf_mul_eq hg_ne hN0] at hd; omega
  -- For any `y : Vertex 4 → K` with `eval y g ≠ 0`, `N(w) * D(y) = N(y) * D(w)` when `w, y` agree on wt ≤ 2!
  -- Actually, lift `N(w) * D(update w (lagW3 q) t) = N(update w (lagW3 q) t) * D(w)` as polynomials in `Vertex 4`!
  have hindep_q (q : Fin 4) : N.degreeOf (lagW3 q) = 0 ∧ D.degreeOf (lagW3 q) = 0 := by
    -- Pick a scalar `t : K` such that `eval₂ C (update X (lagW3 q) (C t)) g ≠ 0` AND `eval₂ C (update X (lagW3 q) (C t)) D ≠ 0`!
    obtain ⟨w₀, hw₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hA₀
    let t : K := w₀ (lagW3 q)
    let subT : Vertex 4 → MvPolynomial (Vertex 4) K := fun v ↦ if v = lagW3 q then C t else X v
    let Nt : MvPolynomial (Vertex 4) K := aeval subT N
    let Dt : MvPolynomial (Vertex 4) K := aeval subT D
    let gt : MvPolynomial (Vertex 4) K := aeval subT g
    have hgt_ne : gt ≠ 0 := by
      intro h0
      have hev := congrArg (MvPolynomial.eval w₀) h0
      dsimp only [gt] at hev
      rw [map_zero, eval_aeval_zm] at hev
      have harg : (fun v ↦ eval w₀ (subT v)) = w₀ := funext fun v ↦ by
        dsimp only [subT]; split_ifs with hv
        · subst hv; simp [t]
        · simp
      rw [harg] at hev
      exact hw₀ (by rw [hD, map_mul, hev, zero_mul])
    have hDt_ne : Dt ≠ 0 := by
      intro h0
      have hev := congrArg (MvPolynomial.eval w₀) h0
      dsimp only [Dt] at hev
      rw [map_zero, eval_aeval_zm] at hev
      have harg : (fun v ↦ eval w₀ (subT v)) = w₀ := funext fun v ↦ by
        dsimp only [subT]; split_ifs with hv
        · subst hv; simp [t]
        · simp
      rw [harg] at hev
      exact hw₀ (by rw [hD, map_mul, hev, mul_zero])
    have hrel : N * Dt = Nt * D := by
      rw [← sub_eq_zero]
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hg_ne hgt_ne) fun w hw ↦ ?_
      rw [map_mul] at hw
      have hgw : eval w g ≠ 0 := left_ne_zero_of_mul hw
      have hgtw : eval w gt ≠ 0 := right_ne_zero_of_mul hw
      let wt : Vertex 4 → K := update w (lagW3 q) t
      have harg : (fun v ↦ eval w (subT v)) = wt := funext fun v ↦ by
        dsimp only [subT, wt]; split_ifs with hv
        · subst hv; simp
        · simp [update_of_ne hv]
      have hgt_eq : eval w gt = eval wt g := by dsimp only [gt]; rw [eval_aeval_zm, harg]
      have hNt_eq : eval w Nt = eval wt N := by dsimp only [Nt]; rw [eval_aeval_zm, harg]
      have hDt_eq : eval w Dt = eval wt D := by dsimp only [Dt]; rw [eval_aeval_zm, harg]
      have hagree : ∀ v : Vertex 4, Cube.weight v ≤ 2 → w v = wt v := fun v hv ↦ by
        have hne : v ≠ lagW3 q := fun h ↦ by
          have hw3 : Cube.weight (lagW3 q) = 3 := lagW3_wt_zm q
          rw [h, hw3] at hv; omega
        simp [wt, update_of_ne hne]
      have hcr := hcross w wt hagree
      have hB₀_eq : B₀ = g * N := hN
      have hA₀_eq : A₀ = g * D := hD
      have hcr' : eval w (g * N) * eval wt (g * D) = eval wt (g * N) * eval w (g * D) := by
        simpa only [← hB₀_eq, ← hA₀_eq] using hcr
      simp only [map_mul] at hcr'
      rw [map_sub, map_mul, map_mul, hNt_eq, hDt_eq, sub_eq_zero]
      rw [hgt_eq] at hgtw
      refine mul_left_cancel₀ (mul_ne_zero hgw hgtw) ?_
      linear_combination hcr'
    have hdeg0_sub (F : MvPolynomial (Vertex 4) K) : (aeval subT F).degreeOf (lagW3 q) = 0 := by
      induction F using MvPolynomial.induction_on with
      | C a => simp [degreeOf_C]
      | add p r hp hr =>
        rw [map_add]
        exact Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (max_le (le_of_eq hp) (le_of_eq hr)))
      | mul_X p v ih =>
        rw [map_mul, aeval_X]
        refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans ?_)
        rw [ih, zero_add]
        dsimp only [subT]
        by_cases hv : v = lagW3 q
        · subst hv; rw [ite_eq_left rfl, degreeOf_C]
        · rw [ite_eq_right hv, degreeOf_X, ite_eq_right (Ne.symm hv)]
    have hDdvd : D ∣ Dt := hcop.symm.dvd_of_dvd_mul_left ⟨Nt, by rw [hrel, mul_comm]⟩
    obtain ⟨qD, hqD⟩ := hDdvd
    have hqD_ne : qD ≠ 0 := fun h0 ↦ hDt_ne (by rw [hqD, h0, mul_zero])
    have hD_q : D.degreeOf (lagW3 q) = 0 := by
      have hd := hdeg0_sub D
      change Dt.degreeOf (lagW3 q) = 0 at hd
      rw [hqD, MvPolynomial.degreeOf_mul_eq hD_ne hqD_ne] at hd
      omega
    have hN_q : N.degreeOf (lagW3 q) = 0 := by
      by_cases hN0 : N = 0
      · rw [hN0, degreeOf_zero]
      · have hNdvd : N ∣ Nt := hcop.dvd_of_dvd_mul_right ⟨Dt, hrel.symm⟩
        obtain ⟨qN, hqN⟩ := hNdvd
        have hNt_ne : Nt ≠ 0 := fun h0 ↦ by
          rw [h0, zero_mul] at hrel
          exact mul_ne_zero hN0 hDt_ne hrel
        have hqN_ne : qN ≠ 0 := fun h0 ↦ hNt_ne (by rw [hqN, h0, mul_zero])
        have hd := hdeg0_sub N
        change Nt.degreeOf (lagW3 q) = 0 at hd
        rw [hqN, MvPolynomial.degreeOf_mul_eq hN0 hqN_ne] at hd
        omega
    exact ⟨hN_q, hD_q⟩
  exact ⟨g, N, D, hN, hD, hD_ne, hg_ne, hN_bot, hN_top, hD_bot, hD_top, hindep_q⟩

/-- **Complete `s = 4` Step 2 (`[Infinite K]`):**
If `AllDegCandidate P` has `pderiv top4V P` nonzero on `{bot4V = 0}`, the top solve `B / A`
restricted to `{bot4V = 0}` is independent of `lagW3 0..3`, and for every pair `i ≠ j : Fin 5`
there is a regular initial datum `b` with `b (initWt1 i) = b (initWt1 j) = 0` where `A(U_i), A(U_j) ≠ 0`,
then there exists `c₀ : K` such that **`∀ w, w bot4V = 0 → eval w (topAt c₀ P) = 0`**! -/
theorem step2_div_bot4V_of_indep_lagW3 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate P)
    (hA_bot : ∃ w : Vertex 4 → K, w bot4V = 0 ∧ eval w (pderiv top4V P) ≠ 0)
    (hindep_lag : ∀ w₁ w₂ : Vertex 4 → K, w₁ bot4V = 0 →
      (∀ v : Vertex 4, Cube.weight v ≤ 2 → w₁ v = w₂ v) →
      eval w₁ (killVarBT top4V P) * eval w₂ (pderiv top4V P) =
        eval w₂ (killVarBT top4V P) * eval w₁ (pderiv top4V P))
    (hA_up : ∀ i j : Fin 5, i ≠ j → ∃ b : InitialData 4 K,
      b (initWt1 i) = 0 ∧ b (initWt1 j) = 0 ∧
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) ∧
      eval (upLimB b (lowVal P b) i) (pderiv top4V P) ≠ 0 ∧
      eval (upLimB b (lowVal P b) j) (pderiv top4V P) ≠ 0) :
    ∃ c₀ : K, ∀ w : Vertex 4 → K, w bot4V = 0 → eval w (topAt c₀ P) = 0 := by
  classical
  have hMA := hC.multiAffine
  have hcross : ∀ i l : Fin 5, crossPoly4 (polyFn P) i l = 0 := fun i l ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hC.consistent i l
  set A₀ := killVarBT bot4V (pderiv top4V P)
  set B₀ := killVarBT bot4V (killVarBT top4V P)
  have hA₀_eval (w : Vertex 4 → K) : eval w A₀ = eval (update w bot4V 0) (pderiv top4V P) :=
    eval_killVarBT bot4V (pderiv top4V P) w
  have hB₀_eval (w : Vertex 4 → K) : eval w B₀ = eval (update w bot4V 0) (killVarBT top4V P) :=
    eval_killVarBT bot4V (killVarBT top4V P) w
  have hA₀_ne : A₀ ≠ 0 := by
    obtain ⟨w₀, hw₀b, hw₀A⟩ := hA_bot
    intro h0
    have hev := congrArg (MvPolynomial.eval w₀) h0
    have hupd : update w₀ bot4V 0 = w₀ := by rw [← hw₀b, update_eq_self]
    rw [map_zero, hA₀_eval, hupd] at hev
    exact hw₀A hev
  have hA₀_bot : A₀.degreeOf bot4V = 0 := degreeOf_killVarBT_self bot4V _
  have hB₀_bot : B₀.degreeOf bot4V = 0 := degreeOf_killVarBT_self bot4V _
  have hA₀_top : A₀.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_killVarBT_le bot4V top4V _).trans_eq
      (degreeOf_pderiv_self_eq_zero_bt (hMA top4V)))
  have hB₀_top : B₀.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_killVarBT_le bot4V top4V _).trans_eq
      (degreeOf_killVarBT_self top4V P))
  have hcross0 : ∀ w₁ w₂ : Vertex 4 → K, (∀ v : Vertex 4, Cube.weight v ≤ 2 → w₁ v = w₂ v) →
      eval w₁ B₀ * eval w₂ A₀ = eval w₂ B₀ * eval w₁ A₀ := by
    intro w₁ w₂ hagree
    rw [hB₀_eval, hA₀_eval, hB₀_eval, hA₀_eval]
    refine hindep_lag (update w₁ bot4V 0) (update w₂ bot4V 0) (update_self _ _ _) fun v hv ↦ ?_
    by_cases hvb : v = bot4V
    · subst hvb; simp
    · simp [update_of_ne hvb, hagree v hv]
  obtain ⟨g, N, D, hN, hD, hD_ne, hg_ne, hN_bot, hN_top, hD_bot, hD_top, hindep_q⟩ :=
    exists_coprime_indep_lagW3_of_cross hA₀_ne hA₀_bot hA₀_top hB₀_bot hB₀_top hcross0
  -- Key: `N` and `D` depend ONLY on weight-1 and weight-2 variables!
  have hND_indep_of_agree (F : MvPolynomial (Vertex 4) K)
      (hFb : F.degreeOf bot4V = 0) (hFt : F.degreeOf top4V = 0)
      (hFq : ∀ q : Fin 4, F.degreeOf (lagW3 q) = 0)
      {w₁ w₂ : Vertex 4 → K}
      (hagree : ∀ v : Vertex 4, (Cube.weight v = 1 ∨ Cube.weight v = 2) → w₁ v = w₂ v) :
      eval w₁ F = eval w₂ F := by
    have hvars : ∀ v ∈ F.vars, w₁ v = w₂ v := by
      intro v hv
      have hne0 : F.degreeOf v ≠ 0 := (mem_vars_iff_degreeOf_ne_zero.mp hv)
      have hle := Cube.CountingCompletion.weight_le v
      rcases show Cube.weight v = 0 ∨ (Cube.weight v = 1 ∨ Cube.weight v = 2) ∨
          Cube.weight v = 3 ∨ Cube.weight v = 4 by omega with h0 | hmid | h3 | h4
      · rw [eq_bot4V_of_wt0_zm v h0] at hne0; exact absurd hFb hne0
      · exact hagree v hmid
      · rw [eq_lagW3_of_wt3_zm v h3] at hne0; exact absurd (hFq (lagW3Idx v)) hne0
      · rw [eq_top4V_of_wt4_zm v h4] at hne0; exact absurd hFt hne0
    rw [F.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [eval_monomial, eval_monomial]
    congr 1
    refine Finsupp.prod_congr fun v hv ↦ ?_
    have hv_vars : v ∈ F.vars := by
      rw [mem_vars_iff_degreeOf_ne_zero]
      have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
      have hle := monomial_le_degreeOf v hm
      omega
    rw [hvars v hv_vars]
  -- For EVERY `i ≠ j : Fin 5` and EVERY `b` with `b (initWt1 i) = b (initWt1 j) = 0`,
  -- `eval (upLimB b 0 i) N * eval (upLimB b 0 j) D = eval (upLimB b 0 j) N * eval (upLimB b 0 i) D`!
  have hND_pair (i j : Fin 5) (hij : i ≠ j) :
      ∀ b : InitialData 4 K, b (initWt1 i) = 0 → b (initWt1 j) = 0 →
        eval (upLimB b 0 i) N * eval (upLimB b 0 j) D =
          eval (upLimB b 0 j) N * eval (upLimB b 0 i) D := by
    let Z : Finset (InitialVertex 4) := {initWt1 i, initWt1 j}
    let killZ (b : InitialData 4 K) : InitialData 4 K := fun M ↦ if M ∈ Z then 0 else b M
    let subZ : InitialVertex 4 → MvPolynomial (InitialVertex 4) K :=
      fun M ↦ if M ∈ Z then 0 else X M
    let lowSub (l : Fin 5) (u : Vertex 4) : MvPolynomial (InitialVertex 4) K :=
      if h : u = top4V then 0 else X ⟨Fin.insertNth l false u, lower4_of_ne_top l h⟩
    let upMidSub (k : Fin 5) (u : Vertex 4) : MvPolynomial (InitialVertex 4) K :=
      if hu : Cube.weight u ≤ 2 then subZ ⟨Fin.insertNth k true u, wt_ins_true_lt4_zm k u hu⟩ else 0
    have eval_subZ (b : InitialData 4 K) (Q : MvPolynomial (InitialVertex 4) K) :
        eval b (aeval subZ Q) = eval (killZ b) Q := by
      rw [eval_aeval_zm]; refine congrArg (fun f ↦ eval f Q) (funext fun M ↦ ?_)
      dsimp only [subZ, killZ]; split_ifs <;> simp
    have eval_lowSub (b : InitialData 4 K) (l : Fin 5) (Q : MvPolynomial (Vertex 4) K) :
        eval b (aeval (lowSub l) Q) = eval (lower4 b l) Q := by
      rw [eval_aeval_zm]; refine congrArg (fun f ↦ eval f Q) (funext fun u ↦ ?_)
      unfold lowSub lower4 ext0
      by_cases hu : u = top4V
      · subst hu; simp [not_wt_ins_false_top4V_lt4_zm l]
      · simp [hu, lower4_of_ne_top l hu]
    have eval_upMidSub (b : InitialData 4 K) (k : Fin 5) (Q : MvPolynomial (Vertex 4) K)
        (hQb : Q.degreeOf bot4V = 0) (hQt : Q.degreeOf top4V = 0)
        (hQq : ∀ q : Fin 4, Q.degreeOf (lagW3 q) = 0) :
        eval b (aeval (upMidSub k) Q) = eval (upLimB (killZ b) 0 k) Q := by
      rw [eval_aeval_zm]
      refine hND_indep_of_agree Q hQb hQt hQq fun v hv ↦ ?_
      have hv2 : Cube.weight v ≤ 2 := by omega
      have hlt := wt_ins_true_lt4_zm k v hv2
      dsimp only [upMidSub, subZ, killZ]
      unfold upLimB
      rw [dite_eq_left hv2, dite_eq_left hlt]
      by_cases hm : (⟨Fin.insertNth k true v, hlt⟩ : InitialVertex 4) ∈ Z <;> simp [hm]
    -- Build the cleared numerator polynomial of `eval (upLimB (killZ b) (lowVal P (killZ b)) k) A`!
    let lowA (l : Fin 5) : MvPolynomial (InitialVertex 4) K := aeval subZ (aeval (lowSub l) (pderiv top4V P))
    let lowB (l : Fin 5) : MvPolynomial (InitialVertex 4) K := aeval subZ (aeval (lowSub l) (killVarBT top4V P))
    -- Express `clearedUpA k` as a polynomial in `InitialVertex 4` whose value at regular `b` is
    -- `(∏ q, eval (lower4 (killZ b) (k.succAbove q)) A) * eval (upLimB (killZ b) (lowVal P (killZ b)) k) A`!
    let clearedUpA (k : Fin 5) : MvPolynomial (InitialVertex 4) K :=
      ∑ m ∈ (pderiv top4V P).support, C ((pderiv top4V P).coeff m) *
        (∏ u ∈ Finset.univ.filter (fun u : Vertex 4 ↦ Cube.weight u ≤ 2),
          (upMidSub k u) ^ m u) *
        (∏ q : Fin 4,
          if m (lagW3 q) = 0 then lowA (k.succAbove q) else -lowB (k.succAbove q))
    have eval_clearedUpA (b : InitialData 4 K) (k : Fin 5)
        (hreg : ∀ l : Fin 5, eval (lower4 (killZ b) l) (pderiv top4V P) ≠ 0) :
        eval b (clearedUpA k) =
          (∏ q : Fin 4, eval (lower4 (killZ b) (k.succAbove q)) (pderiv top4V P)) *
            eval (upLimB (killZ b) (lowVal P (killZ b)) k) (pderiv top4V P) := by
      dsimp only [clearedUpA]
      conv_rhs => rw [show eval (upLimB (killZ b) (lowVal P (killZ b)) k) (pderiv top4V P) =
          ∑ m ∈ (pderiv top4V P).support,
            eval (upLimB (killZ b) (lowVal P (killZ b)) k) (monomial m ((pderiv top4V P).coeff m)) by
        conv_lhs => rw [(pderiv top4V P).as_sum, map_sum]]
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [map_mul, map_mul, eval_C, map_prod, map_prod, eval_monomial]
      -- Split `m.prod` into `wt ≤ 2`, `wt = 3`, and `top4V` (`m top4V = 0`)!
      have hm_top : m top4V = 0 := by
        have hle := (monomial_le_degreeOf top4V hm).trans_eq (degreeOf_pderiv_self_eq_zero_bt (hMA top4V))
        omega
      have hm_le1 (u : Vertex 4) : m u ≤ 1 :=
        (monomial_le_degreeOf u hm).trans ((pderiv_degreeOf_le_bt top4V u P).trans (hMA u))
      have hprod_all : (m.prod fun u e ↦ upLimB (killZ b) (lowVal P (killZ b)) k u ^ e) =
          (∏ u ∈ Finset.univ.filter (fun u : Vertex 4 ↦ Cube.weight u ≤ 2),
            upLimB (killZ b) (lowVal P (killZ b)) k u ^ m u) *
          (∏ q : Fin 4, upLimB (killZ b) (lowVal P (killZ b)) k (lagW3 q) ^ m (lagW3 q)) := by
        rw [Finsupp.prod, Finset.prod_subset (Finset.subset_univ m.support) (fun u _ hu ↦ by
          rw [Finsupp.notMem_support_iff.mp hu, pow_zero])]
        have hpart : (Finset.univ : Finset (Vertex 4)) =
            Finset.univ.filter (fun u : Vertex 4 ↦ Cube.weight u ≤ 2) ∪
            (Finset.univ.image lagW3 ∪ {top4V}) := by
          ext u; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
            Finset.mem_image, Finset.mem_singleton, true_iff]
          have hle := Cube.CountingCompletion.weight_le u
          rcases show Cube.weight u ≤ 2 ∨ Cube.weight u = 3 ∨ Cube.weight u = 4 by omega with h2 | h3 | h4
          · exact Or.inl h2
          · exact Or.inr (Or.inl ⟨lagW3Idx u, (eq_lagW3_of_wt3_zm u h3).symm⟩)
          · exact Or.inr (Or.inr (eq_top4V_of_wt4_zm u h4))
        have hdisj1 : Disjoint (Finset.univ.filter (fun u : Vertex 4 ↦ Cube.weight u ≤ 2))
            (Finset.univ.image lagW3 ∪ {top4V}) := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          have hle2 := (Finset.mem_filter.mp hu1).2
          rcases Finset.mem_union.mp hu2 with h3 | h4
          · rcases Finset.mem_image.mp h3 with ⟨q, _, rfl⟩
            have : Cube.weight (lagW3 q) = 3 := lagW3_wt_zm q
            omega
          · rw [Finset.mem_singleton.mp h4] at hle2; exact absurd hle2 (by decide)
        have hdisj2 : Disjoint (Finset.univ.image lagW3) ({top4V} : Finset (Vertex 4)) := by
          rw [Finset.disjoint_singleton_right]
          intro hm'; rcases Finset.mem_image.mp hm' with ⟨q, _, hq⟩
          have : Cube.weight (lagW3 q) = 3 := lagW3_wt_zm q
          rw [hq] at this; exact absurd this (by decide)
        conv_lhs =>
          rw [hpart, Finset.prod_union hdisj1, Finset.prod_union hdisj2, Finset.prod_singleton,
            hm_top, pow_zero, mul_one, Finset.prod_image fun a _ b _ hab ↦ by
              have := congrArg lagW3Idx hab
              rwa [lagW3Idx_lagW3_zm a, lagW3Idx_lagW3_zm b] at this]
      rw [hprod_all]
      have hmid_eq :
          (∏ u ∈ Finset.univ.filter (fun u : Vertex 4 ↦ Cube.weight u ≤ 2),
            eval b (upMidSub k u ^ m u)) =
            ∏ u ∈ Finset.univ.filter (fun u : Vertex 4 ↦ Cube.weight u ≤ 2),
              upLimB (killZ b) (lowVal P (killZ b)) k u ^ m u := by
        refine Finset.prod_congr rfl fun u hu ↦ ?_
        have hu2 := (Finset.mem_filter.mp hu).2
        rw [map_pow]
        congr 1
        dsimp only [upMidSub, subZ, killZ]
        unfold upLimB
        rw [dite_eq_left hu2, dite_eq_left (wt_ins_true_lt4_zm k u hu2)]
        by_cases hm' : (⟨Fin.insertNth k true u, wt_ins_true_lt4_zm k u hu2⟩ : InitialVertex 4) ∈ Z <;> simp [hm']
      have hlag_eq :
          (∏ q : Fin 4, eval b (if m (lagW3 q) = 0 then lowA (k.succAbove q) else -lowB (k.succAbove q))) =
            (∏ q : Fin 4, eval (lower4 (killZ b) (k.succAbove q)) (pderiv top4V P)) *
              (∏ q : Fin 4, upLimB (killZ b) (lowVal P (killZ b)) k (lagW3 q) ^ m (lagW3 q)) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun q _ ↦ ?_
        have hlag_val : upLimB (killZ b) (lowVal P (killZ b)) k (lagW3 q) =
            lowVal P (killZ b) (k.succAbove q) := by
          have h4 := lagW3_wt4_ins_zm k q
          unfold upLimB
          rw [dite_eq_right (by omega), ite_eq_left h4, lagW3_missCoord_ins_zm k q]
        rw [hlag_val]
        by_cases hmq : m (lagW3 q) = 0
        · rw [ite_eq_left hmq, hmq, pow_zero, mul_one]
          dsimp only [lowA]; rw [eval_subZ, eval_lowSub]
        · have hmq1 : m (lagW3 q) = 1 := by have := hm_le1 (lagW3 q); omega
          rw [ite_eq_right hmq, hmq1, pow_one, map_neg]
          dsimp only [lowB]; rw [eval_subZ, eval_lowSub]
          unfold lowVal
          rw [mul_div_cancel₀ _ (hreg (k.succAbove q))]
      rw [hmid_eq, hlag_eq]
      ring
    let Gnz : MvPolynomial (InitialVertex 4) K :=
      (∏ l : Fin 5, lowA l) * clearedUpA i * clearedUpA j
    have hGnz_ne : Gnz ≠ 0 := by
      obtain ⟨b₀, hb₀i, hb₀j, hreg₀, hAi₀, hAj₀⟩ := hA_up i j hij
      have hkill0 : killZ b₀ = b₀ := funext fun M ↦ by
        dsimp only [killZ]; split_ifs with hM
        · rcases Finset.mem_insert.mp hM with rfl | hM'
          · exact hb₀i.symm
          · rw [Finset.mem_singleton.mp hM']; exact hb₀j.symm
        · rfl
      intro h0
      have hev := congrArg (MvPolynomial.eval b₀) h0
      dsimp only [Gnz] at hev
      rw [map_zero, map_mul, map_mul, map_prod] at hev
      have hreg_kill : ∀ l : Fin 5, eval (lower4 (killZ b₀) l) (pderiv top4V P) ≠ 0 := by
        rwa [hkill0]
      rw [eval_clearedUpA b₀ i hreg_kill, eval_clearedUpA b₀ j hreg_kill, hkill0] at hev
      have hprod_ne : (∏ l : Fin 5, eval b₀ (lowA l)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun l _ ↦ by
          dsimp only [lowA]; rw [eval_subZ, eval_lowSub, hkill0]; exact hreg₀ l
      have hci_ne : (∏ q : Fin 4, eval (lower4 b₀ (i.succAbove q)) (pderiv top4V P)) *
          eval (upLimB b₀ (lowVal P b₀) i) (pderiv top4V P) ≠ 0 :=
        mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun q _ ↦ hreg₀ _) hAi₀
      have hcj_ne : (∏ q : Fin 4, eval (lower4 b₀ (j.succAbove q)) (pderiv top4V P)) *
          eval (upLimB b₀ (lowVal P b₀) j) (pderiv top4V P) ≠ 0 :=
        mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun q _ ↦ hreg₀ _) hAj₀
      exact mul_ne_zero (mul_ne_zero hprod_ne hci_ne) hcj_ne hev
    let diffPoly : MvPolynomial (InitialVertex 4) K :=
      aeval (upMidSub i) N * aeval (upMidSub j) D - aeval (upMidSub j) N * aeval (upMidSub i) D
    have hdiff0 : diffPoly = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGnz_ne fun b hb ↦ ?_
      dsimp only [Gnz] at hb
      simp only [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hb
      have hreg : ∀ l : Fin 5, eval (lower4 (killZ b) l) (pderiv top4V P) ≠ 0 := fun l ↦ by
        have h1 := hb.1.1 l (Finset.mem_univ l)
        dsimp only [lowA] at h1; rwa [eval_subZ, eval_lowSub] at h1
      have hAi : eval (upLimB (killZ b) (lowVal P (killZ b)) i) (pderiv top4V P) ≠ 0 := by
        have h1 := hb.1.2; rw [eval_clearedUpA b i hreg] at h1; exact right_ne_zero_of_mul h1
      have hAj : eval (upLimB (killZ b) (lowVal P (killZ b)) j) (pderiv top4V P) ≠ 0 := by
        have h1 := hb.2; rw [eval_clearedUpA b j hreg] at h1; exact right_ne_zero_of_mul h1
      -- Both `upLimB (killZ b) (lowVal P (killZ b)) i` and `... j` have `bot4V = 0`!
      have hbot_k (k : Fin 5) (hk : initWt1 k ∈ Z) :
          upLimB (killZ b) (lowVal P (killZ b)) k bot4V = 0 := by
        have hlt := wt_ins_true_lt4_zm k bot4V bot4V_wt_le2_zm
        unfold upLimB; rw [dite_eq_left hlt]
        have hsub : (⟨Fin.insertNth k true bot4V, hlt⟩ : InitialVertex 4) = initWt1 k :=
          Subtype.ext (ins_true_bot4V_eq_initWt1 k)
        rw [hsub]; dsimp only [killZ]; exact ite_eq_left hk
      have hbot_i := hbot_k i (Finset.mem_insert_self _ _)
      have hbot_j := hbot_k j (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hcr := upLimB_topAt_cross_eq hMA hcross (killZ b) hreg 0 i j
      unfold topAt at hcr
      simp only [map_zero, zero_mul, add_zero] at hcr
      -- Rewrite `eval u (pderiv top4V P) = eval u A₀ = eval u g * eval u D` when `u bot4V = 0`!
      have hA_eq (u : Vertex 4 → K) (hu : u bot4V = 0) :
          eval u (pderiv top4V P) = eval u g * eval u D := by
        rw [← map_mul, ← hD, hA₀_eval, ← hu, update_eq_self]
      have hB_eq (u : Vertex 4 → K) (hu : u bot4V = 0) :
          eval u (killVarBT top4V P) = eval u g * eval u N := by
        rw [← map_mul, ← hN, hB₀_eval, ← hu, update_eq_self]
      rw [hA_eq _ hbot_i, hA_eq _ hbot_j, hB_eq _ hbot_i, hB_eq _ hbot_j] at hcr
      rw [hA_eq _ hbot_i] at hAi
      rw [hA_eq _ hbot_j] at hAj
      have hgi : eval (upLimB (killZ b) (lowVal P (killZ b)) i) g ≠ 0 := left_ne_zero_of_mul hAi
      have hgj : eval (upLimB (killZ b) (lowVal P (killZ b)) j) g ≠ 0 := left_ne_zero_of_mul hAj
      have hND_eq :
          eval (upLimB (killZ b) (lowVal P (killZ b)) i) N *
              eval (upLimB (killZ b) (lowVal P (killZ b)) j) D =
            eval (upLimB (killZ b) (lowVal P (killZ b)) j) N *
              eval (upLimB (killZ b) (lowVal P (killZ b)) i) D := by
        refine mul_left_cancel₀ (mul_ne_zero hgi hgj) ?_
        linear_combination hcr
      -- Replace `lowVal P (killZ b)` with `0` since `N` and `D` are independent of `lagW3 0..3`!
      have hsame_mid (k : Fin 5) (v : Vertex 4) (hv : Cube.weight v = 1 ∨ Cube.weight v = 2) :
          upLimB (killZ b) (lowVal P (killZ b)) k v = upLimB (killZ b) 0 k v := by
        have hv2 : Cube.weight v ≤ 2 := by omega
        unfold upLimB; rw [dite_eq_left (wt_ins_true_lt4_zm k v hv2),
          dite_eq_left (wt_ins_true_lt4_zm k v hv2)]
      dsimp only [diffPoly]
      rw [map_sub, map_mul, map_mul,
        eval_upMidSub b i N hN_bot hN_top (fun q ↦ (hindep_q q).1),
        eval_upMidSub b j D hD_bot hD_top (fun q ↦ (hindep_q q).2),
        eval_upMidSub b j N hN_bot hN_top (fun q ↦ (hindep_q q).1),
        eval_upMidSub b i D hD_bot hD_top (fun q ↦ (hindep_q q).2), sub_eq_zero]
      rw [← hND_indep_of_agree N hN_bot hN_top (fun q ↦ (hindep_q q).1) (hsame_mid i),
        ← hND_indep_of_agree D hD_bot hD_top (fun q ↦ (hindep_q q).2) (hsame_mid j),
        ← hND_indep_of_agree N hN_bot hN_top (fun q ↦ (hindep_q q).1) (hsame_mid j),
        ← hND_indep_of_agree D hD_bot hD_top (fun q ↦ (hindep_q q).2) (hsame_mid i)]
      exact hND_eq
    intro b hbi hbj
    have hkill : killZ b = b := funext fun M ↦ by
      dsimp only [killZ]; split_ifs with hM
      · rcases Finset.mem_insert.mp hM with rfl | hM'
        · exact hbi.symm
        · rw [Finset.mem_singleton.mp hM']; exact hbj.symm
      · rfl
    have hev := congrArg (MvPolynomial.eval b) hdiff0
    dsimp only [diffPoly] at hev
    rw [map_zero, map_sub, map_mul, map_mul,
      eval_upMidSub b i N hN_bot hN_top (fun q ↦ (hindep_q q).1),
      eval_upMidSub b j D hD_bot hD_top (fun q ↦ (hindep_q q).2),
      eval_upMidSub b j N hN_bot hN_top (fun q ↦ (hindep_q q).1),
      eval_upMidSub b i D hD_bot hD_top (fun q ↦ (hindep_q q).2), hkill, sub_eq_zero] at hev
    exact hev
  -- Now deduce `N / D` is constant on ALL of `Vertex 4 → K`!
  -- Pick `w_base : Vertex 4 → K` with `eval w_base D ≠ 0` and set `c₀ := -eval w_base N / eval w_base D`!
  obtain ⟨w_base, hw_base⟩ := CubeType.exists_eval_ne_zero_iff.mpr hD_ne
  set c₀ : K := -(eval w_base N / eval w_base D)
  -- Show `N + C c₀ * D = 0` by checking invariance along every middle coordinate `v` (`wt v ∈ {1, 2}`)!
  have hND_inv_v (v : Vertex 4) (hv : Cube.weight v = 1 ∨ Cube.weight v = 2) (t : K) :
      ∀ w : Vertex 4 → K, eval (update w v t) N * eval w D = eval w N * eval (update w v t) D := by
    obtain ⟨j, hji, hfl⟩ := exists_other_face_false_zm (0 : Fin 5) v hv
    let Sv : InitialVertex 4 := ⟨Fin.insertNth (0 : Fin 5) true v, wt_ins_true_lt4_zm 0 v (by omega)⟩
    intro w
    let Z : Finset (InitialVertex 4) := {initWt1 0, initWt1 j}
    let killZ (b : InitialData 4 K) : InitialData 4 K := fun M ↦ if M ∈ Z then 0 else b M
    let subZ : InitialVertex 4 → MvPolynomial (InitialVertex 4) K := fun M ↦ if M ∈ Z then 0 else X M
    let upMidSub (k : Fin 5) (u : Vertex 4) : MvPolynomial (InitialVertex 4) K :=
      if hu : Cube.weight u ≤ 2 then subZ ⟨Fin.insertNth k true u, wt_ins_true_lt4_zm k u hu⟩ else 0
    have eval_upMidSub (b : InitialData 4 K) (k : Fin 5) (Q : MvPolynomial (Vertex 4) K)
        (hQb : Q.degreeOf bot4V = 0) (hQt : Q.degreeOf top4V = 0)
        (hQq : ∀ q : Fin 4, Q.degreeOf (lagW3 q) = 0) :
        eval b (aeval (upMidSub k) Q) = eval (upLimB (killZ b) 0 k) Q := by
      rw [eval_aeval_zm]
      refine hND_indep_of_agree Q hQb hQt hQq fun u hu ↦ ?_
      have hu2 : Cube.weight u ≤ 2 := by omega
      dsimp only [upMidSub, subZ, killZ]
      unfold upLimB; rw [dite_eq_left hu2, dite_eq_left (wt_ins_true_lt4_zm k u hu2)]
      by_cases hm : (⟨Fin.insertNth k true u, wt_ins_true_lt4_zm k u hu2⟩ : InitialVertex 4) ∈ Z <;> simp [hm]
    have hDj_ne : aeval (upMidSub j) D ≠ 0 := by
      let bw : InitialData 4 K := fun M ↦ w_base (Fin.removeNth j M.1)
      intro h0
      have hev := congrArg (MvPolynomial.eval bw) h0
      rw [map_zero, eval_upMidSub bw j D hD_bot hD_top (fun q ↦ (hindep_q q).2)] at hev
      have hsame : eval (upLimB (killZ bw) 0 j) D = eval w_base D := by
        refine hND_indep_of_agree D hD_bot hD_top (fun q ↦ (hindep_q q).2) fun u hu ↦ ?_
        have hu2 : Cube.weight u ≤ 2 := by omega
        unfold upLimB; rw [dite_eq_left (wt_ins_true_lt4_zm j u hu2)]
        dsimp only [killZ, bw]
        have hnotZ : (⟨Fin.insertNth j true u, wt_ins_true_lt4_zm j u hu2⟩ : InitialVertex 4) ∉ Z := by
          intro hm
          rcases Finset.mem_insert.mp hm with h0' | hj'
          · exact ins_true_ne_initWt1_of_wt_ge1 j 0 u hu (congrArg Subtype.val h0')
          · exact ins_true_ne_initWt1_of_wt_ge1 j j u hu (congrArg Subtype.val (Finset.mem_singleton.mp hj'))
        rw [ite_eq_right hnotZ, Fin.removeNth_insertNth]
      rw [hsame] at hev
      exact hw_base hev
    let upMidSubT (u : Vertex 4) : MvPolynomial (InitialVertex 4) K :=
      if u = v then C t else upMidSub 0 u
    let P_inv : MvPolynomial (InitialVertex 4) K :=
      aeval upMidSubT N * aeval (upMidSub 0) D - aeval (upMidSub 0) N * aeval upMidSubT D
    have hP_inv0 : P_inv = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hDj_ne fun b hb ↦ ?_
      rw [eval_upMidSub b j D hD_bot hD_top (fun q ↦ (hindep_q q).2)] at hb
      have hkb0 : killZ b (initWt1 0) = 0 := ite_eq_left (Finset.mem_insert_self _ _)
      have hkbj : killZ b (initWt1 j) = 0 := ite_eq_left (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hSv_notZ : Sv ∉ Z := by
        intro hm; rcases Finset.mem_insert.mp hm with h0' | hj'
        · exact ins_true_ne_initWt1_of_wt_ge1 0 0 v hv (congrArg Subtype.val h0')
        · exact ins_true_ne_initWt1_of_wt_ge1 0 j v hv (congrArg Subtype.val (Finset.mem_singleton.mp hj'))
      let b' : InitialData 4 K := update (killZ b) Sv t
      have hb'0 : b' (initWt1 0) = 0 := by
        dsimp only [b']; rw [update_of_ne (fun h ↦ hSv_notZ (by rw [← h]; exact Finset.mem_insert_self _ _)), hkb0]
      have hb'j : b' (initWt1 j) = 0 := by
        dsimp only [b']; rw [update_of_ne (fun h ↦ hSv_notZ (by rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))), hkbj]
      have hp1 := hND_pair 0 j (Ne.symm hji) (killZ b) hkb0 hkbj
      have hp2 := hND_pair 0 j (Ne.symm hji) b' hb'0 hb'j
      have hupj_eq (u : Vertex 4) (hu : Cube.weight u = 1 ∨ Cube.weight u = 2) :
          upLimB b' 0 j u = upLimB (killZ b) 0 j u := by
        have hu2 : Cube.weight u ≤ 2 := by omega
        unfold upLimB; rw [dite_eq_left (wt_ins_true_lt4_zm j u hu2), dite_eq_left (wt_ins_true_lt4_zm j u hu2)]
        dsimp only [b']
        refine update_of_ne ?_ t (killZ b)
        intro heq
        have h1 := congrFun (congrArg Subtype.val heq) j
        simp only [Fin.insertNth_apply_same] at h1
        dsimp only [Sv] at h1
        rw [hfl] at h1
        exact Bool.noConfusion h1
      have hup0_eq (u : Vertex 4) (hu : Cube.weight u = 1 ∨ Cube.weight u = 2) :
          upLimB b' 0 0 u = update (upLimB (killZ b) 0 0) v t u := by
        have hu2 : Cube.weight u ≤ 2 := by omega
        by_cases huv : u = v
        · subst huv; rw [update_self]
          unfold upLimB; rw [dite_eq_left (wt_ins_true_lt4_zm 0 u hu2)]
          exact update_self Sv t (killZ b)
        · rw [update_of_ne huv]
          unfold upLimB; rw [dite_eq_left (wt_ins_true_lt4_zm 0 u hu2), dite_eq_left (wt_ins_true_lt4_zm 0 u hu2)]
          dsimp only [b']
          refine update_of_ne ?_ t (killZ b)
          intro heq
          have hrem := congrArg (Fin.removeNth (0 : Fin 5)) (congrArg Subtype.val heq)
          simp only [Fin.removeNth_insertNth] at hrem
          exact huv hrem
      have hNj_eq := hND_indep_of_agree N hN_bot hN_top (fun q ↦ (hindep_q q).1) hupj_eq
      have hDj_eq := hND_indep_of_agree D hD_bot hD_top (fun q ↦ (hindep_q q).2) hupj_eq
      have hN0_eq := hND_indep_of_agree N hN_bot hN_top (fun q ↦ (hindep_q q).1) hup0_eq
      have hD0_eq := hND_indep_of_agree D hD_bot hD_top (fun q ↦ (hindep_q q).2) hup0_eq
      rw [hNj_eq, hDj_eq, hN0_eq, hD0_eq] at hp2
      have hupT_ev (Q : MvPolynomial (Vertex 4) K)
          (hQb : Q.degreeOf bot4V = 0) (hQt : Q.degreeOf top4V = 0)
          (hQq : ∀ q : Fin 4, Q.degreeOf (lagW3 q) = 0) :
          eval b (aeval upMidSubT Q) = eval (update (upLimB (killZ b) 0 0) v t) Q := by
        rw [eval_aeval_zm]
        refine hND_indep_of_agree Q hQb hQt hQq fun u hu ↦ ?_
        have hu2 : Cube.weight u ≤ 2 := by omega
        dsimp only [upMidSubT, upMidSub, subZ, killZ]
        by_cases huv : u = v
        · subst huv; simp
        · rw [ite_eq_right huv, dite_eq_left hu2, update_of_ne huv]
          unfold upLimB; rw [dite_eq_left (wt_ins_true_lt4_zm 0 u hu2)]
          dsimp only
          split_ifs <;> simp
      dsimp only [P_inv]
      rw [map_sub, map_mul, map_mul,
        hupT_ev N hN_bot hN_top (fun q ↦ (hindep_q q).1),
        eval_upMidSub b 0 D hD_bot hD_top (fun q ↦ (hindep_q q).2),
        eval_upMidSub b 0 N hN_bot hN_top (fun q ↦ (hindep_q q).1),
        hupT_ev D hD_bot hD_top (fun q ↦ (hindep_q q).2), sub_eq_zero]
      refine mul_right_cancel₀ hb ?_
      calc eval (update (upLimB (killZ b) 0 0) v t) N * eval (upLimB (killZ b) 0 0) D *
              eval (upLimB (killZ b) 0 j) D
          = (eval (update (upLimB (killZ b) 0 0) v t) N * eval (upLimB (killZ b) 0 j) D) *
              eval (upLimB (killZ b) 0 0) D := by ring
        _ = (eval (upLimB (killZ b) 0 j) N * eval (update (upLimB (killZ b) 0 0) v t) D) *
              eval (upLimB (killZ b) 0 0) D := by rw [hp2]
        _ = (eval (upLimB (killZ b) 0 j) N * eval (upLimB (killZ b) 0 0) D) *
              eval (update (upLimB (killZ b) 0 0) v t) D := by ring
        _ = (eval (upLimB (killZ b) 0 0) N * eval (upLimB (killZ b) 0 j) D) *
              eval (update (upLimB (killZ b) 0 0) v t) D := by rw [← hp1]
        _ = eval (upLimB (killZ b) 0 0) N * eval (update (upLimB (killZ b) 0 0) v t) D *
              eval (upLimB (killZ b) 0 j) D := by ring
    -- Specialize `hP_inv0` at `bw M := w (Fin.removeNth 0 M.1)`!
    let bw : InitialData 4 K := fun M ↦ w (Fin.removeNth 0 M.1)
    have hev := congrArg (MvPolynomial.eval bw) hP_inv0
    dsimp only [P_inv] at hev
    rw [map_zero, map_sub, map_mul, map_mul, sub_eq_zero] at hev
    have hbw0 (Q : MvPolynomial (Vertex 4) K)
        (hQb : Q.degreeOf bot4V = 0) (hQt : Q.degreeOf top4V = 0)
        (hQq : ∀ q : Fin 4, Q.degreeOf (lagW3 q) = 0) :
        eval bw (aeval (upMidSub 0) Q) = eval w Q := by
      rw [eval_aeval_zm]
      refine hND_indep_of_agree Q hQb hQt hQq fun u hu ↦ ?_
      have hu2 : Cube.weight u ≤ 2 := by omega
      have hnotZ : (⟨Fin.insertNth (0 : Fin 5) true u, wt_ins_true_lt4_zm 0 u hu2⟩ : InitialVertex 4) ∉ Z := by
        intro hm; rcases Finset.mem_insert.mp hm with h0' | hj'
        · exact ins_true_ne_initWt1_of_wt_ge1 0 0 u hu (congrArg Subtype.val h0')
        · exact ins_true_ne_initWt1_of_wt_ge1 0 j u hu (congrArg Subtype.val (Finset.mem_singleton.mp hj'))
      dsimp only [upMidSub, subZ]
      rw [dite_eq_left hu2, ite_eq_right hnotZ, eval_X]
      dsimp only [bw]
      rw [Fin.removeNth_insertNth]
    have hbwT (Q : MvPolynomial (Vertex 4) K)
        (hQb : Q.degreeOf bot4V = 0) (hQt : Q.degreeOf top4V = 0)
        (hQq : ∀ q : Fin 4, Q.degreeOf (lagW3 q) = 0) :
        eval bw (aeval upMidSubT Q) = eval (update w v t) Q := by
      rw [eval_aeval_zm]
      refine hND_indep_of_agree Q hQb hQt hQq fun u hu ↦ ?_
      by_cases huv : u = v
      · subst huv; simp [upMidSubT]
      · have hu2 : Cube.weight u ≤ 2 := by omega
        have hnotZ : (⟨Fin.insertNth (0 : Fin 5) true u, wt_ins_true_lt4_zm 0 u hu2⟩ : InitialVertex 4) ∉ Z := by
          intro hm; rcases Finset.mem_insert.mp hm with h0' | hj'
          · exact ins_true_ne_initWt1_of_wt_ge1 0 0 u hu (congrArg Subtype.val h0')
          · exact ins_true_ne_initWt1_of_wt_ge1 0 j u hu (congrArg Subtype.val (Finset.mem_singleton.mp hj'))
        dsimp only [upMidSubT, upMidSub, subZ]
        rw [ite_eq_right huv, dite_eq_left hu2, ite_eq_right hnotZ, eval_X, update_of_ne huv]
        dsimp only [bw]
        rw [Fin.removeNth_insertNth]
    rw [hbwT N hN_bot hN_top (fun q ↦ (hindep_q q).1),
      hbw0 D hD_bot hD_top (fun q ↦ (hindep_q q).2),
      hbw0 N hN_bot hN_top (fun q ↦ (hindep_q q).1),
      hbwT D hD_bot hD_top (fun q ↦ (hindep_q q).2)] at hev
    exact hev
  -- Chain `hND_inv_v` across all 10 middle coordinates `W₁ ∪ W₂` to show `eval w N * eval w_base D = eval w_base N * eval w D`!
  have hND_const : ∀ w : Vertex 4 → K, eval w N * eval w_base D = eval w_base N * eval w D := by
    have hchain (s : Finset (Vertex 4)) (hs : ∀ v ∈ s, Cube.weight v = 1 ∨ Cube.weight v = 2) :
        ∀ w : Vertex 4 → K,
          eval (fun u ↦ if u ∈ s then w u else w_base u) N * eval w_base D =
            eval w_base N * eval (fun u ↦ if u ∈ s then w u else w_base u) D := by
      induction s using Finset.induction_on with
      | empty => intro w; simp
      | insert a t hat ih =>
        intro w
        -- Wait: to avoid `eval (mid) D = 0`, prove as polynomial identity on `w`!
        let mid : Vertex 4 → K := fun u ↦ if u ∈ t then w u else w_base u
        have hupd : (fun u ↦ if u ∈ insert a t then w u else w_base u) = update mid a (w a) := by
          funext u; by_cases hua : u = a
          · subst hua; simp [mid]
          · simp [mid, hua]
        -- Use polynomial Zariski density in `w` on `eval mid D ≠ 0`!
        let subMid : Vertex 4 → MvPolynomial (Vertex 4) K := fun u ↦ if u ∈ t then X u else C (w_base u)
        let subIns : Vertex 4 → MvPolynomial (Vertex 4) K := fun u ↦ if u ∈ insert a t then X u else C (w_base u)
        have hsubMid_D_ne : aeval subMid D ≠ 0 := by
          intro h0
          have hev := congrArg (MvPolynomial.eval w_base) h0
          rw [map_zero, eval_aeval_zm] at hev
          have harg : (fun u ↦ eval w_base (subMid u)) = w_base := funext fun u ↦ by
            dsimp only [subMid]; split_ifs <;> simp
          rw [harg] at hev
          exact hw_base hev
        let Q_poly : MvPolynomial (Vertex 4) K :=
          aeval subIns N * C (eval w_base D) - C (eval w_base N) * aeval subIns D
        have hQ0 : Q_poly = 0 := by
          refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hsubMid_D_ne fun x hx ↦ ?_
          rw [eval_aeval_zm] at hx
          have hargM : (fun u ↦ eval x (subMid u)) = fun u ↦ if u ∈ t then x u else w_base u :=
            funext fun u ↦ by dsimp only [subMid]; split_ifs <;> simp
          have hargI : (fun u ↦ eval x (subIns u)) = update (fun u ↦ if u ∈ t then x u else w_base u) a (x a) :=
            funext fun u ↦ by
              dsimp only [subIns]; by_cases hua : u = a
              · subst hua; simp
              · rw [update_of_ne hua]; by_cases hut : u ∈ t <;> simp [hua, hut]
          rw [hargM] at hx
          have h1 := ih (fun u hs' ↦ hs u (Finset.mem_insert_of_mem hs')) x
          have h2 := hND_inv_v a (hs a (Finset.mem_insert_self a t)) (x a) (fun u ↦ if u ∈ t then x u else w_base u)
          dsimp only [Q_poly]
          rw [map_sub, map_mul, map_mul, eval_C, eval_C, eval_aeval_zm, eval_aeval_zm, hargI, sub_eq_zero]
          refine mul_right_cancel₀ hx ?_
          calc eval (update (fun u ↦ if u ∈ t then x u else w_base u) a (x a)) N * eval w_base D *
                  eval (fun u ↦ if u ∈ t then x u else w_base u) D
              = (eval (update (fun u ↦ if u ∈ t then x u else w_base u) a (x a)) N *
                  eval (fun u ↦ if u ∈ t then x u else w_base u) D) * eval w_base D := by ring
            _ = (eval (fun u ↦ if u ∈ t then x u else w_base u) N *
                  eval (update (fun u ↦ if u ∈ t then x u else w_base u) a (x a)) D) * eval w_base D := by rw [h2]
            _ = (eval (fun u ↦ if u ∈ t then x u else w_base u) N * eval w_base D) *
                  eval (update (fun u ↦ if u ∈ t then x u else w_base u) a (x a)) D := by ring
            _ = (eval w_base N * eval (fun u ↦ if u ∈ t then x u else w_base u) D) *
                  eval (update (fun u ↦ if u ∈ t then x u else w_base u) a (x a)) D := by rw [h1]
            _ = eval w_base N * eval (update (fun u ↦ if u ∈ t then x u else w_base u) a (x a)) D *
                  eval (fun u ↦ if u ∈ t then x u else w_base u) D := by ring
        have hev := congrArg (MvPolynomial.eval w) hQ0
        dsimp only [Q_poly] at hev
        rw [map_zero, map_sub, map_mul, map_mul, eval_C, eval_C, eval_aeval_zm, eval_aeval_zm,
          sub_eq_zero] at hev
        have hargW : (fun u ↦ eval w (subIns u)) = fun u ↦ if u ∈ insert a t then w u else w_base u :=
          funext fun u ↦ by dsimp only [subIns]; split_ifs <;> simp
        rwa [hargW] at hev
    intro w
    let midSet : Finset (Vertex 4) := Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 1 ∨ Cube.weight v = 2)
    have h1 := hchain midSet (fun v hv ↦ (Finset.mem_filter.mp hv).2) w
    have hagree : ∀ v : Vertex 4, (Cube.weight v = 1 ∨ Cube.weight v = 2) →
        (if v ∈ midSet then w v else w_base v) = w v := fun v hv ↦ by
      rw [ite_eq_left (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩)]
    rw [hND_indep_of_agree N hN_bot hN_top (fun q ↦ (hindep_q q).1) hagree,
      hND_indep_of_agree D hD_bot hD_top (fun q ↦ (hindep_q q).2) hagree] at h1
    exact h1
  -- Conclude `∀ w, w bot4V = 0 → eval w (topAt c₀ P) = 0`!
  refine ⟨c₀, fun w hw_bot ↦ ?_⟩
  unfold topAt
  simp only [map_add, map_mul, eval_C]
  have hB_eq : eval w (killVarBT top4V P) = eval w g * eval w N := by
    rw [← map_mul, ← hN, hB₀_eval, ← hw_bot, update_eq_self]
  have hA_eq : eval w (pderiv top4V P) = eval w g * eval w D := by
    rw [← map_mul, ← hD, hA₀_eval, ← hw_bot, update_eq_self]
  rw [hB_eq, hA_eq]
  have h0 : eval w N + c₀ * eval w D = 0 := by
    dsimp only [c₀]
    have hc := hND_const w
    field_simp [hw_base]
    linear_combination hc
  calc eval w g * eval w N + c₀ * (eval w g * eval w D)
      = eval w g * (eval w N + c₀ * eval w D) := by ring
    _ = 0 := by rw [h0, mul_zero]

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc

