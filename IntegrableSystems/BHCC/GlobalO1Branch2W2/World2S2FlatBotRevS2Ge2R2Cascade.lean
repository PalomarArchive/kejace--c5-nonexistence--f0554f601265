/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2R2PolePathGeneric

/-!
# The top-shift cascade: a ratio lemma at every top shift excludes `R`

Write `R(U + w + s e_top) = P_c(w) + s Q(w)` around a point `U`, after moving the top coordinate
to `c` (`P_c = topAt c R` shifted to `U`, `Q = pderiv top4V R` shifted to `U`). Let `H_c` and `L`
be the lowest-order homogeneous parts of `P_c` and `Q`. A *ratio lemma* is a statement of the form
`H_c = μ • L`. If it holds at `c = 0`, giving `μ`, then at `c' = -μ` the shifted top slice is
`P_0 - μ Q`, whose lowest-order part has degree strictly above `deg L`; the ratio lemma at `c'`
then gives `H_{c'} = μ' • L` of degree `deg L`, a contradiction. The only input from `R` is that
neither `topAt c R` nor `pderiv top4V R` is zero; both follow from irreducibility, full support and
multiaffinity (otherwise `(X_top - c) ∣ R`).

This is the final step of `false_of_w3SuppEq_023_r_ge_2` (the block after `hcore`), extracted with
the cell-specific data removed.

## Main results

* `topAt_ne_zero_of_irreducible`, `pderiv_top4V_ne_zero_of_fullSupport`: the two nonvanishing facts.
* `TopShiftRatio`: the ratio-lemma conclusion at every top shift, at a point `U`.
* `false_of_topShiftRatio_leading`: the cascade, with the order `a_ord` of `L` given.
* `not_topShiftRatio`: for `R` multiaffine, irreducible, with full support, `¬ TopShiftRatio R U`.
* `PolePathPairR2`, `DpvR2RatioLemma`: the `r ≥ 2` pole-path pair identity and the open ratio lemma
  (pair identity at generic points forces `H = μ • L`).
* `false_of_dpvR2RatioLemma`: a `DoublePoleVanishData` polynomial with `r ≥ 2` satisfying
  `DpvR2RatioLemma` does not exist. The only open input is `DpvR2RatioLemma`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

variable {K : Type*} [Field K]

/-! ### Nonvanishing of the top slices -/

/-- `topAt c R ≠ 0` for `R` multiaffine, irreducible, with full support: otherwise
`R = (X_top - c) * ∂_top R`. Copied from `false_of_topAt_eq_zero` with the `AllDegCandidate`
fields made explicit. -/
theorem topAt_ne_zero_of_irreducible {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R)
    (hirr : Irreducible R) (hfull : FullSupport R) (c : K) : topAt c R ≠ 0 := by
  intro hFc
  have hdec := eq_killVarBT_add_X_mul_pderiv (hMA top4V)
  have hkill : killVarBT top4V R = -(C c * pderiv top4V R) := by
    unfold topAt at hFc; linear_combination hFc
  have hR : R = (X top4V - C c) * pderiv top4V R := by
    calc R = killVarBT top4V R + X top4V * pderiv top4V R := hdec
      _ = (X top4V - C c) * pderiv top4V R := by rw [hkill]; ring
  rcases hirr.isUnit_or_isUnit hR with hu | hu
  · obtain ⟨w, hw⟩ := hu.exists_right_inv
    have h := congrArg (MvPolynomial.eval (fun _ ↦ c)) hw
    simp at h
  · obtain ⟨r, -, hr⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp hu
    have hdeg0 : R.degreeOf bot4V = 0 := by
      rw [hR, hr]
      have h1 := degreeOf_mul_le bot4V (X top4V - C c : MvPolynomial (Vertex 4) K) (C r)
      have h2 := degreeOf_sub_le bot4V (X top4V : MvPolynomial (Vertex 4) K) (C c)
      have h3 : (X top4V : MvPolynomial (Vertex 4) K).degreeOf bot4V = 0 :=
        MvPolynomial.degreeOf_X_of_ne (by decide)
      rw [h3, degreeOf_C] at h2
      rw [degreeOf_C] at h1
      omega
    exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp (hfull bot4V)) hdeg0

/-- `∂_top R ≠ 0` for `R` multiaffine with full support. Copied from `pderiv_top4V_ne_zero_aw3`. -/
theorem pderiv_top4V_ne_zero_of_fullSupport {R : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine R) (hfull : FullSupport R) : pderiv top4V R ≠ 0 := by
  intro h0
  have hmem : top4V ∈ R.vars := hfull top4V
  rw [MvPolynomial.mem_vars_iff_mem_support] at hmem
  obtain ⟨m, hm_supp, hm_pos⟩ := hmem
  have hm1 : m top4V = 1 :=
    le_antisymm ((MvPolynomial.monomial_le_degreeOf top4V hm_supp).trans (hMA top4V))
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm_pos))
  have hcoeff : (pderiv top4V R).coeff (m - Finsupp.single top4V 1) = R.coeff m := by
    rw [MvPolynomial.coeff_pderiv]
    have hadd : m - Finsupp.single top4V 1 + Finsupp.single top4V 1 = m := by
      ext v; by_cases hv : v = top4V
      · subst hv; simp [hm1]
      · simp [hv]
    rw [hadd]; simp [hm1]
  rw [h0] at hcoeff
  change (0 : K) = R.coeff m at hcoeff
  exact (MvPolynomial.mem_support_iff.mp hm_supp) hcoeff.symm

/-! ### The cascade -/

/-- `k` is the lowest order of `P` at `U`: the degree-`k` part of `P` shifted to `U` is nonzero
and all lower parts vanish. -/
def IsLeadingOrderBT (U : Vertex 4 → K) (P : MvPolynomial (Vertex 4) K) (k : ℕ) : Prop :=
  homogPartBT k (shiftPolyBT U P) ≠ 0 ∧ ∀ n < k, homogPartBT n (shiftPolyBT U P) = 0

/-- **Ratio-lemma conclusion at every top shift.** At the point `U`, for every top value `c`, the
leading form `H_c` of `topAt c R` is a scalar multiple of the leading form `L` of `∂_top R`. -/
def TopShiftRatio (R : MvPolynomial (Vertex 4) K) (U : Vertex 4 → K) : Prop :=
  ∀ (c : K) (k a_ord : ℕ), IsLeadingOrderBT U (topAt c R) k →
    IsLeadingOrderBT U (pderiv top4V R) a_ord →
    ∃ μ : K, homogPartBT k (shiftPolyBT U (topAt c R)) =
      C μ * homogPartBT a_ord (shiftPolyBT U (pderiv top4V R))

private theorem homogPartBT_topAt_neg (R : MvPolynomial (Vertex 4) K) (U : Vertex 4 → K) (μ : K)
    (n : ℕ) : homogPartBT n (shiftPolyBT U (topAt (-μ) R)) =
      homogPartBT n (shiftPolyBT U (topAt 0 R)) -
        C μ * homogPartBT n (shiftPolyBT U (pderiv top4V R)) := by
  have hsh_eq : shiftPolyBT U (topAt (-μ) R) =
      shiftPolyBT U (topAt 0 R) - C μ * shiftPolyBT U (pderiv top4V R) := by
    have htop_eq : topAt (-μ) R = topAt 0 R - C μ * pderiv top4V R := by
      unfold topAt; simp [map_neg]; ring
    rw [htop_eq]; unfold shiftPolyBT; simp only [eval₂_sub, eval₂_mul, eval₂_C]
  rw [hsh_eq]; ext s
  rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul,
    coeff_homogPartBT, coeff_homogPartBT, coeff_homogPartBT,
    MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul]
  split_ifs <;> ring

/-- A nonzero degree-`k` part equal to `C μ * L` with `L` of degree `a_ord` forces `k = a_ord`. -/
private theorem eq_of_homogPartBT_eq_C_mul {P Q : MvPolynomial (Vertex 4) K} {k a_ord : ℕ} {μ : K}
    (hne : homogPartBT k P ≠ 0)
    (hprop : homogPartBT k P = C μ * homogPartBT a_ord Q) : k = a_ord := by
  obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hne
  have h1 := isHomog_sum_eq_s14 (homogPartBT_isHomogeneous k _) (MvPolynomial.mem_support_iff.mp hs)
  have h2' : (C μ * homogPartBT a_ord Q).IsHomogeneous a_ord := by
    simpa using (isHomogeneous_C (Vertex 4) μ).mul (homogPartBT_isHomogeneous a_ord Q)
  have h2 := isHomog_sum_eq_s14 (hprop ▸ h2') (MvPolynomial.mem_support_iff.mp hs)
  omega

/-- **The top-shift cascade, with the order of `L` given.** If `topAt c R ≠ 0` for every `c`, `L`
is the leading form of `∂_top R` at `U` (order `a_ord`), and at every shift `c` the leading form
`H_c` of `topAt c R` is `C μ * L`, then `False`. Only the shifts `c = 0` and `c = -μ` are used.
This is the closing block of `false_of_w3SuppEq_023_r_ge_2`. -/
theorem false_of_topShiftRatio_leading {R : MvPolynomial (Vertex 4) K}
    (htop_ne : ∀ c : K, topAt c R ≠ 0) (U : Vertex 4 → K) {a_ord : ℕ}
    (hL : IsLeadingOrderBT U (pderiv top4V R) a_ord)
    (hratio : ∀ (c : K) (k : ℕ), IsLeadingOrderBT U (topAt c R) k →
      ∃ μ : K, homogPartBT k (shiftPolyBT U (topAt c R)) =
        C μ * homogPartBT a_ord (shiftPolyBT U (pderiv top4V R))) :
    False := by
  classical
  obtain ⟨_, ha_lt⟩ := hL
  have hex (c : K) : ∃ k : ℕ, homogPartBT k (shiftPolyBT U (topAt c R)) ≠ 0 :=
    exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U (htop_ne c))
  have hlead (c : K) : IsLeadingOrderBT U (topAt c R) (Nat.find (hex c)) :=
    ⟨Nat.find_spec (hex c), fun n hn ↦ by by_contra hne; exact Nat.find_min (hex c) hn hne⟩
  -- Shift `c = 0`: `H_0 = C μ * L`, so `k₀ = a_ord`.
  set k₀ := Nat.find (hex 0)
  have hk0_ne : homogPartBT k₀ (shiftPolyBT U (topAt 0 R)) ≠ 0 := (hlead 0).1
  have hk0_lt : ∀ n < k₀, homogPartBT n (shiftPolyBT U (topAt 0 R)) = 0 := (hlead 0).2
  obtain ⟨μ, hprop⟩ := hratio 0 k₀ (hlead 0)
  have hk0_eq_a : k₀ = a_ord := eq_of_homogPartBT_eq_C_mul hk0_ne hprop
  -- Shift `c = -μ`: the leading order rises above `a_ord`.
  set k₁ := Nat.find (hex (-μ))
  have hk1_ne : homogPartBT k₁ (shiftPolyBT U (topAt (-μ) R)) ≠ 0 := (hlead (-μ)).1
  have hk1_gt : a_ord < k₁ := by
    by_contra hle; push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hk1_ne (by
        rw [homogPartBT_topAt_neg, hk0_lt k₁ (by omega), ha_lt k₁ hlt, mul_zero, sub_self])
    · apply hk1_ne
      rw [heq, homogPartBT_topAt_neg, ← hk0_eq_a, hprop, hk0_eq_a, sub_self]
  -- The ratio lemma at `c = -μ` forces `k₁ = a_ord`.
  obtain ⟨μ', hprop'⟩ := hratio (-μ) k₁ (hlead (-μ))
  have := eq_of_homogPartBT_eq_C_mul hk1_ne hprop'
  omega

/-- **The top-shift cascade.** For `R` multiaffine, irreducible, with full support, the ratio-lemma
conclusion cannot hold at every top shift at any point `U`. -/
theorem not_topShiftRatio {R : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine R)
    (hirr : Irreducible R) (hfull : FullSupport R) (U : Vertex 4 → K) :
    ¬ TopShiftRatio R U := by
  classical
  intro hratio
  have hexA : ∃ n : ℕ, homogPartBT n (shiftPolyBT U (pderiv top4V R)) ≠ 0 :=
    exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U (pderiv_top4V_ne_zero_of_fullSupport hMA hfull))
  have hL : IsLeadingOrderBT U (pderiv top4V R) (Nat.find hexA) :=
    ⟨Nat.find_spec hexA, fun n hn ↦ by by_contra hne; exact Nat.find_min hexA hn hne⟩
  exact false_of_topShiftRatio_leading (topAt_ne_zero_of_irreducible hMA hirr hfull) U hL
    fun c k hk ↦ hratio c k _ hk hL

/-- `not_topShiftRatio` for an `AllDegCandidate`. -/
theorem not_topShiftRatio_of_allDegCandidate {R : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate R) (U : Vertex 4 → K) : ¬ TopShiftRatio R U :=
  not_topShiftRatio hC.multiAffine hC.irreducible hC.fullSupport U

/-! ### The `r ≥ 2` pole-path pair identity and the open ratio lemma -/

/-- The corrected first-order profile `v_t m'` of the `r = 2` pole path at `x`, parameter `t`
(the `v_t` of `polePath_eval_pair_r2`). -/
def polePathVt (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (η : Vertex 5 → K) (t : K)
    (m' : Fin 5) : Vertex 4 → K := fun v ↦
  tauUp R (layB (x 0) (x 1) (x 2) (x 3)) η m' v +
    if Cube.weight v = 3 then
      -(eval (lowEta η (missCoord (Fin.insertNth m' true v)))
          (homogPartBT 2 (shiftPolyBT (midProf (midTriple x)) (botTopDisc R))) /
        (eval (midTriple x) (allDegAlpha R) * (eval (midTriple x) (allDegAlpha R) * t +
          poleCForm R (xShift0 R x 0) (missCoord (Fin.insertNth m' true v)) η)))
    else 0

/-- **The `r ≥ 2` pole-path pair identity** for a pair `(H, L)` at `x`: for all faces `i, j`, all
`η`, and every `t` off the five poles, `H(v_t i) L(v_t j) = H(v_t j) L(v_t i)`. -/
def PolePathPairR2 (R : MvPolynomial (Vertex 4) K) (x : Fin 4 → K)
    (H L : MvPolynomial (Vertex 4) K) : Prop :=
  ∀ (i j : Fin 5) (η : Vertex 5 → K) (t : K),
    (∀ m : Fin 5, eval (midTriple x) (allDegAlpha R) * t + poleCForm R (xShift0 R x 0) m η ≠ 0) →
    eval (polePathVt R x η t i) H * eval (polePathVt R x η t j) L =
      eval (polePathVt R x η t j) H * eval (polePathVt R x η t i) L

/-- **Open input: the `r ≥ 2` DPV ratio lemma.** For a `DoublePoleVanishData` polynomial `Q` with
`R := complementPoly Q`, there is a nonzero polynomial `F` such that at every `x` with
`F(x) ≠ 0`, at `U := oneStepProfY R x 0`, for every top shift `c`: if `H` (order `k`) and `L`
(order `a_ord`) are the leading forms at `U` of `topAt c R` and `∂_top R`, and `(H, L)` satisfies
the pole-path pair identity `PolePathPairR2 R x H L`, then `H = C μ * L` for some `μ`.

This is the statement targeted by the CAS and paper side (cf. the verified round lemma
`docs/research/rounds/20261204-O1-dpv-r2-residue/lemma-5.json`, which proves it under the DOM
covering hypothesis). It is **not** proved here; `false_of_dpvR2RatioLemma` shows it is the only
missing input for excluding `Q` at `r ≥ 2`. -/
def DpvR2RatioLemma {Q : MvPolynomial (Vertex 4) K} (_h : DoublePoleVanishData Q) : Prop :=
  ∃ F : MvPolynomial (Fin 4) K, F ≠ 0 ∧ ∀ x : Fin 4 → K, eval x F ≠ 0 →
    ∀ (c : K) (k a_ord : ℕ),
      IsLeadingOrderBT (oneStepProfY (complementPoly Q) x 0) (topAt c (complementPoly Q)) k →
      IsLeadingOrderBT (oneStepProfY (complementPoly Q) x 0)
        (pderiv top4V (complementPoly Q)) a_ord →
      PolePathPairR2 (complementPoly Q) x
        (homogPartBT k (shiftPolyBT (oneStepProfY (complementPoly Q) x 0)
          (topAt c (complementPoly Q))))
        (homogPartBT a_ord (shiftPolyBT (oneStepProfY (complementPoly Q) x 0)
          (pderiv top4V (complementPoly Q)))) →
      ∃ μ : K, homogPartBT k (shiftPolyBT (oneStepProfY (complementPoly Q) x 0)
          (topAt c (complementPoly Q))) =
        C μ * homogPartBT a_ord (shiftPolyBT (oneStepProfY (complementPoly Q) x 0)
          (pderiv top4V (complementPoly Q)))

/-- **DPV at `r ≥ 2` modulo the ratio lemma.** A `DoublePoleVanishData` polynomial with
`2 ≤ globalMinOrderBT (dpvCandR h)` satisfying `DpvR2RatioLemma h` does not exist: at a point `x`
generic for both the ratio lemma and `dpv_polePath_eval_pair_r2_generic`, the pair identity holds
at every top shift, so the ratio lemma gives `TopShiftRatio`, which `not_topShiftRatio` excludes. -/
theorem false_of_dpvR2RatioLemma [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : DoublePoleVanishData Q)
    (hr2 : 2 ≤ globalMinOrderBT (dpvCandR h)) (hratio : DpvR2RatioLemma h) : False := by
  classical
  obtain ⟨F₁, hF₁, hF₁x⟩ := hratio
  obtain ⟨F₂, hF₂, hF₂x⟩ := dpv_polePath_eval_pair_r2_generic h hr2
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hF₁ hF₂)
  rw [map_mul, mul_ne_zero_iff] at hx
  obtain ⟨-, hpair⟩ := hF₂x x hx.2
  refine not_topShiftRatio_of_allDegCandidate (dpvCandR h) (oneStepProfY (complementPoly Q) x 0)
    fun c k a_ord hk ha ↦ hF₁x x hx.1 c k a_ord hk ha ?_
  intro i j η t ht
  exact hpair c k a_ord hk.2 ha.2 i j η t ht

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
