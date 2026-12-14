module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSparseBase
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2AllW3Sub1b

/-!
# World II, Subcase S2: Complete `W₃`-Only `Γ`-Semi-Invariants & Unconditional `Dr` Kills (`World2S2ZSparseW3Alt`)

Completes `World2S2FlatBotRevS2AllW3Sub1b` for ALL `g : Fin 4 → K` with `∀ q, g q ≠ 0` (removing
BOTH `g 0 + g 1 + g 2 + g 3 ≠ 0` AND `hDr_van3`!), in pure-kernel Lean 4 (`[propext,
Classical.choice, Quot.sound]`, zero `sorry`):

1. **Alternating Degree-2 Invariant `P2AltPoly` & Full `Γ`-Semi-Invariant Classification (`Section 1`):**
   - `P2AltPoly g₀`: the unique 15-term multiaffine degree-2 invariant at `g = (g₀, -g₀, g₀, -g₀)`.
   - `multiaffine_gamma_semiInv_classify_all`: classifies EVERY nonzero homogeneous multiaffine
     `P : MvPolynomial (Fin 10) K` with `∀ i, aeval (A10Poly g i) P = C (c i) * aeval (A10Poly g 0) P`
     across ALL `g : Fin 4 → K` (`∀ q, g q ≠ 0`, BOTH `∑ g_q ≠ 0` AND `∑ g_q = 0`) into:
     - `d = 0`: `C α`,
     - `d = 1`: `C α * P1Poly g`,
     - `d = 2` (`g = (g₀, g₀, g₀, g₀)`): `C α * P2Poly g₀`,
     - `d = 2` (`g = (g₀, -g₀, g₀, -g₀)`): `C α * P2AltPoly g₀`.
2. **Unconditional `Dr` Kills Without `hDr_van3` (`Section 2`):**
   - Pure-`W₃` kills `pureW3_eq_zero_of_P2`, `pureW3_eq_zero_of_P2_P1`, `pureW3_eq_zero_of_P2Alt`,
     `pureW3_eq_zero_of_P2Alt_P1` (using 4-slot adjacent edge specializations on `Dr₃`, requiring
     only `2 ≤ r` and homogeneity).
   - Non-pure-`W₃` kills `false_of_dr_P2Alt`, `false_of_dr_P2Alt_P1` (via `specEta3`).
   - Combined unconditional kills `false_of_dr_P2_uncond`, `false_of_dr_P2_P1_uncond`,
     `false_of_dr_P2Alt_uncond`, `false_of_dr_P2Alt_P1_uncond` (ZERO `hDr_van3` hypothesis!).
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

variable {K : Type*} [Field K]

/-! ### Section 1: `P2AltPoly` & Full `Γ`-Semi-Invariant Classification (All `g`, Including `∑ g_q = 0`) -/

/-- The unique 15-term multiaffine degree-2 `Γ`-invariant at the alternating point
`g = (g₀, -g₀, g₀, -g₀)` (`∑ g_q = 0`). -/
def P2AltPoly (g₀ : K) : MvPolynomial (Fin 10) K :=
  C (g₀ ^ 2) * (-X 0 * X 5 + X 1 * X 4 - X 2 * X 3) +
  C g₀ * (-X 0 * X 8 + X 0 * X 9 + X 1 * X 7 - X 1 * X 9 - X 2 * X 7 + X 2 * X 8 -
    X 3 * X 6 + X 3 * X 9 + X 4 * X 6 - X 4 * X 8 - X 5 * X 6 + X 5 * X 7)

private theorem eval_P2AltPoly (g₀ : K) (w : Fin 10 → K) :
    eval w (P2AltPoly g₀) =
      g₀ ^ 2 * (-w 0 * w 5 + w 1 * w 4 - w 2 * w 3) +
      g₀ * (-w 0 * w 8 + w 0 * w 9 + w 1 * w 7 - w 1 * w 9 - w 2 * w 7 + w 2 * w 8 -
        w 3 * w 6 + w 3 * w 9 + w 4 * w 6 - w 4 * w 8 - w 5 * w 6 + w 5 * w 7) := by
  simp only [P2AltPoly, map_add, map_sub, map_mul, map_neg, eval_C, eval_X]

private theorem isHomogeneous_zero_eq_C_w3 {σ : Type*} {F : MvPolynomial σ K}
    (hF : F.IsHomogeneous 0) : F = C (F.coeff 0) := by
  classical
  ext s
  rw [coeff_C]
  by_cases hs : s = 0
  · subst hs; simp
  · rw [ite_eq_right (Ne.symm hs)]
    by_contra hne
    have h0 := hF hne
    simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one, Finsupp.sum] at h0
    apply hs
    ext k
    rw [Finsupp.coe_zero, Pi.zero_apply]
    by_contra hk
    have hle : s k ≤ ∑ j ∈ s.support, s j :=
      Finset.single_le_sum (f := fun j ↦ s j) (fun _ _ ↦ Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr hk)
    omega

private theorem eval_zero_of_isHomogeneous_pos_w3 {σ : Type*} {F : MvPolynomial σ K} {m : ℕ}
    (hm : 1 ≤ m) (hF : F.IsHomogeneous m) : MvPolynomial.eval 0 F = 0 := by
  rw [MvPolynomial.eval_zero]
  by_contra hne
  have h0 := hF hne
  simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one, Finsupp.sum_zero_index] at h0
  omega

private theorem aeval_linPoly10_isHomogeneous_w3 (M : (Fin 10 → K) → (Fin 10 → K))
    {P : MvPolynomial (Fin 10) K} {d : ℕ} (hP : P.IsHomogeneous d) :
    (aeval (linPoly10 M) P).IsHomogeneous d := by
  have hlin (k : Fin 10) : (linPoly10 M k).IsHomogeneous 1 := by
    unfold linPoly10
    refine IsHomogeneous.sum Finset.univ _ _ fun j _ ↦ ?_
    simpa using (isHomogeneous_C (σ := Fin 10) (M (e10 j) k)).mul (isHomogeneous_X K j)
  conv_lhs => rw [P.as_sum, map_sum]
  refine IsHomogeneous.sum P.support _ _ fun s hs ↦ ?_
  rw [aeval_monomial, algebraMap_eq]
  have hsum : s.sum (fun _ e ↦ e) = d := by
    have h := hP (mem_support_iff.mp hs)
    simpa only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one] using h
  have hprod : (s.prod fun k e ↦ linPoly10 M k ^ e).IsHomogeneous d := by
    rw [← hsum, Finsupp.prod, Finsupp.sum]
    have hgen : ∀ t : Finset (Fin 10),
        (∏ k ∈ t, linPoly10 M k ^ s k).IsHomogeneous (∑ k ∈ t, s k) := by
      intro t
      induction t using Finset.cons_induction with
      | empty => simpa using isHomogeneous_one (Fin 10) K
      | cons a t ha ih =>
        rw [Finset.prod_cons, Finset.sum_cons]
        exact (by simpa using (hlin a).pow (s a) : (linPoly10 M a ^ s a).IsHomogeneous (s a)).mul ih
    exact hgen s.support
  simpa using (isHomogeneous_C (σ := Fin 10) (P.coeff s)).mul hprod

private theorem edgeV_has_false_w3 : ∀ a : Fin 10, ∃ i : Fin 5, edgeV a i = false := by decide

private theorem matching_card_le_two_w3 :
    ∀ S : Finset (Fin 10),
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ i : Fin 5, ¬ (edgeV a i = false ∧ edgeV b i = false)) →
      S.card ≤ 2 := by
  intro S hdisj
  by_contra hgt
  have h3 : 3 ≤ S.card := by omega
  obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq h3
  obtain ⟨a, ha, t1, ht1_sub, hat1, ht1_card⟩ : ∃ a ∈ t, ∃ t1 : Finset (Fin 10),
      t1 ⊆ t ∧ a ∉ t1 ∧ t1.card = 2 := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < t.card)
    exact ⟨a, ha, t.erase a, Finset.erase_subset a t, Finset.notMem_erase a t,
      by rw [Finset.card_erase_of_mem ha, ht_card]⟩
  obtain ⟨b, c, hbc, ht1_eq⟩ := Finset.card_eq_two.mp ht1_card
  have hb : b ∈ t := ht1_sub (by rw [ht1_eq]; simp)
  have hc : c ∈ t := ht1_sub (by rw [ht1_eq]; simp)
  have hab : a ≠ b := fun h ↦ hat1 (by rw [ht1_eq, h]; simp)
  have hac : a ≠ c := fun h ↦ hat1 (by rw [ht1_eq, h]; simp)
  have hno : ∀ x y z : Fin 10, x ≠ y → x ≠ z → y ≠ z →
      (∃ i : Fin 5, edgeV x i = false ∧ edgeV y i = false) ∨
      (∃ i : Fin 5, edgeV x i = false ∧ edgeV z i = false) ∨
      (∃ i : Fin 5, edgeV y i = false ∧ edgeV z i = false) := by decide
  rcases hno a b c hab hac hbc with ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩ | ⟨i, h1, h2⟩
  · exact hdisj a (ht_sub ha) b (ht_sub hb) hab i ⟨h1, h2⟩
  · exact hdisj a (ht_sub ha) c (ht_sub hc) hac i ⟨h1, h2⟩
  · exact hdisj b (ht_sub hb) c (ht_sub hc) hbc i ⟨h1, h2⟩

private theorem matchPair_disjoint_iff_w3 :
    ∀ a b : Fin 10, a < b →
      ((∀ i : Fin 5, ¬ (edgeV a i = false ∧ edgeV b i = false)) ↔
        ∃ m : Fin 15, matchPair m = (a, b)) := by decide

private theorem matchPair_lt_w3 : ∀ m : Fin 15, (matchPair m).1 < (matchPair m).2 := by decide

private theorem matchPair_inj_w3 : Function.Injective matchPair := by decide

private def starQ_w3 : Fin 5 → Fin 10 → Fin 4
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3
  | 1, 0 => 0 | 1, 4 => 1 | 1, 5 => 2 | 1, 6 => 3
  | 2, 1 => 0 | 2, 4 => 1 | 2, 7 => 2 | 2, 8 => 3
  | 3, 2 => 0 | 3, 5 => 1 | 3, 7 => 2 | 3, 9 => 3
  | 4, 3 => 0 | 4, 6 => 1 | 4, 8 => 2 | 4, 9 => 3
  | _, _ => 0

set_option maxHeartbeats 800000 in
private theorem pderiv_aeval_A10Poly_star_w3 (g : Fin 4 → K) (i : Fin 5) (a : Fin 10)
    (hai : edgeV a i = false) :
    ∃ (q : Fin 4) (c : K), ∀ P : MvPolynomial (Fin 10) K,
      pderiv a (aeval (A10Poly g i) P) =
        C c * aeval (A10Poly g i) (pderiv ⟨q.1 + 6, by omega⟩ P) := by
  have hq : ∀ r : Fin 10, r ≠ ⟨(starQ_w3 i a).1 + 6, by omega⟩ →
      A10Mat g i (e10 a) r = 0 := by
    intro r hr
    fin_cases i <;> fin_cases a <;>
      first
      | exact absurd hai (by decide)
      | (fin_cases r <;> first | exact absurd rfl hr | simp [A10Mat, e10, starQ_w3])
  refine ⟨starQ_w3 i a, A10Mat g i (e10 a) ⟨(starQ_w3 i a).1 + 6, by omega⟩, fun P ↦ ?_⟩
  rw [A10Poly, pderiv_aeval_linPoly10 (A10Mat g i) P a,
    Finset.sum_eq_single ⟨(starQ_w3 i a).1 + 6, by omega⟩]
  · intro r _ hr; rw [hq r hr, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

set_option maxHeartbeats 1200000 in
/-- **Complete Multiaffine `Γ`-Semi-Invariant Classification for ALL `g` (`∀ q, g q ≠ 0`):**
Removes `g 0 + g 1 + g 2 + g 3 ≠ 0` from `World2S2FlatBotRevS2AllW3Sub1b.multiaffine_gamma_semiInv_classify`,
adding ONLY the unique alternating degree-2 invariant `P2AltPoly (g 0)` at `g = (g₀, -g₀, g₀, -g₀)`! -/
theorem multiaffine_gamma_semiInv_classify_all [CharZero K] {g : Fin 4 → K}
    (hg : ∀ q : Fin 4, g q ≠ 0)
    {P : MvPolynomial (Fin 10) K} {d : ℕ}
    (hP_ne : P ≠ 0) (hPhom : P.IsHomogeneous d) (hMA : ∀ a : Fin 10, P.degreeOf a ≤ 1)
    {c : Fin 5 → K} (hc_ne : ∀ i : Fin 5, c i ≠ 0)
    (hsemi : ∀ i : Fin 5, aeval (A10Poly g i) P = C (c i) * aeval (A10Poly g 0) P) :
    (d = 0 ∧ ∃ α : K, α ≠ 0 ∧ P = C α) ∨
    (d = 1 ∧ ∃ α : K, α ≠ 0 ∧ P = C α * P1Poly g) ∨
    (d = 2 ∧ g 0 = g 1 ∧ g 1 = g 2 ∧ g 2 = g 3 ∧ ∃ α : K, α ≠ 0 ∧ P = C α * P2Poly (g 0)) ∨
    (d = 2 ∧ g 1 = -g 0 ∧ g 2 = g 0 ∧ g 3 = -g 0 ∧
      ∃ α : K, α ≠ 0 ∧ P = C α * P2AltPoly (g 0)) := by
  by_cases hsum : g 0 + g 1 + g 2 + g 3 ≠ 0
  · rcases multiaffine_gamma_semiInv_classify hg hsum hP_ne hPhom hMA hc_ne hsemi with
      h0 | h1 | h2
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
  push Not at hsum
  have h0 := hg 0; have h1 := hg 1; have h2 := hg 2; have h3 := hg 3
  have hTsemi (i j : Fin 5) : aeval (T10Poly g i j) P = C (c i / c j) * P := by
    rw [aeval_T10Poly_eq_comp, hsemi i]
    have h0j : aeval (A10Poly g 0) P = C (c j)⁻¹ * aeval (A10Poly g j) P := by
      rw [hsemi j, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hc_ne j), map_one, one_mul]
    rw [h0j, ← mul_assoc, ← map_mul, map_mul, aeval_C, aeval_A10InvPoly_A10Poly hg j, div_eq_mul_inv]
    rfl
  have hTMA (i j : Fin 5) (k : Fin 10) : (aeval (T10Poly g i j) P).degreeOf k ≤ 1 := by
    rw [hTsemi i j]
    exact (degreeOf_mul_le k _ _).trans (by rw [degreeOf_C, zero_add]; exact hMA k)
  obtain ⟨h67, h68, h69, h78, h79, h89⟩ := pderiv_w3_w3_eq_zero_of_multiaffine_gamma hg hMA hTMA
  have hdiag (a : Fin 10) : pderiv a (pderiv a P) = 0 :=
    pderiv_pderiv_self_eq_zero_of_deg_le_one (hMA a)
  have hw3_all (q₁ q₂ : Fin 4) : pderiv ⟨q₁.1 + 6, by omega⟩ (pderiv ⟨q₂.1 + 6, by omega⟩ P) = 0 := by
    fin_cases q₁ <;> fin_cases q₂
    · exact hdiag 6
    · exact h67
    · exact h68
    · exact h69
    · rw [pderiv_comm_s1b]; exact h67
    · exact hdiag 7
    · exact h78
    · exact h79
    · rw [pderiv_comm_s1b]; exact h68
    · rw [pderiv_comm_s1b]; exact h78
    · exact hdiag 8
    · exact h89
    · rw [pderiv_comm_s1b]; exact h69
    · rw [pderiv_comm_s1b]; exact h79
    · rw [pderiv_comm_s1b]; exact h89
    · exact hdiag 9
  set Q := aeval (A10Poly g 0) P with hQ_def
  have hQ_ne : Q ≠ 0 := by
    intro h0Q; apply hP_ne
    rw [← aeval_A10InvPoly_A10Poly hg 0 P, ← hQ_def, h0Q, map_zero]
  have hQhom : Q.IsHomogeneous d := aeval_linPoly10_isHomogeneous_w3 (A10Mat g 0) hPhom
  have hQ_adj0 (a b : Fin 10) (i : Fin 5) (hai : edgeV a i = false) (hbi : edgeV b i = false) :
      pderiv a (pderiv b Q) = 0 := by
    have hQi : Q = C (c i)⁻¹ * aeval (A10Poly g i) P := by
      rw [hsemi i, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hc_ne i), map_one, one_mul]
    rw [hQi, Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
    obtain ⟨qb, cb, hpb⟩ := pderiv_aeval_A10Poly_star_w3 g i b hbi
    obtain ⟨qa, ca, hpa⟩ := pderiv_aeval_A10Poly_star_w3 g i a hai
    rw [hpb P, Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
      Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
      hpa _, hw3_all qa qb, map_zero, mul_zero, mul_zero, mul_zero]
  have hQ_supp_ma (s : Fin 10 →₀ ℕ) (hs : s ∈ Q.support) (a : Fin 10) : s a ≤ 1 := by
    by_contra hgt
    obtain ⟨i, hai⟩ := edgeV_has_false_w3 a
    let t₀ : Fin 10 →₀ ℕ := s - Finsupp.single a 2
    let t₁ : Fin 10 →₀ ℕ := t₀ + Finsupp.single a 1
    have h0' := congrArg (fun F : MvPolynomial (Fin 10) K ↦ F.coeff t₀) (hQ_adj0 a a i hai hai)
    change (pderiv a (pderiv a Q)).coeff t₀ = 0 at h0'
    rw [coeff_pderiv, coeff_pderiv] at h0'
    have hadd : t₀ + Finsupp.single a 1 + Finsupp.single a 1 = s := by
      ext r; dsimp only [t₀]; by_cases hr : r = a
      · subst hr; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · simp [hr]
    rw [hadd] at h0'
    have hcoeff : Q.coeff s ≠ 0 := mem_support_iff.mp hs
    have h1' : (((t₁ a : ℕ) : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (t₁ a)
    have h2' : (((t₀ a : ℕ) : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (t₀ a)
    exact mul_ne_zero (mul_ne_zero hcoeff h1') h2' h0'
  have hQ_supp_disj (s : Fin 10 →₀ ℕ) (hs : s ∈ Q.support) (a b : Fin 10) (hab : a ≠ b)
      (ha : a ∈ s.support) (hb : b ∈ s.support) (i : Fin 5) :
      ¬ (edgeV a i = false ∧ edgeV b i = false) := by
    rintro ⟨hai, hbi⟩
    let t₀ : Fin 10 →₀ ℕ := s - Finsupp.single a 1 - Finsupp.single b 1
    let t₁ : Fin 10 →₀ ℕ := t₀ + Finsupp.single a 1
    have h0' := congrArg (fun F : MvPolynomial (Fin 10) K ↦ F.coeff t₀) (hQ_adj0 a b i hai hbi)
    change (pderiv a (pderiv b Q)).coeff t₀ = 0 at h0'
    rw [coeff_pderiv, coeff_pderiv] at h0'
    have hsa : s a = 1 := le_antisymm (hQ_supp_ma s hs a) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha))
    have hsb : s b = 1 := le_antisymm (hQ_supp_ma s hs b) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hb))
    have hadd : t₀ + Finsupp.single a 1 + Finsupp.single b 1 = s := by
      ext r; dsimp only [t₀]; by_cases hra : r = a
      · subst hra; simp [hab, hsa]
      · by_cases hrb : r = b
        · subst hrb; simp [Ne.symm hab, hsb]
        · simp [hra, hrb]
    rw [hadd] at h0'
    have h1' : t₁ b = 0 := by dsimp only [t₁, t₀]; simp [Ne.symm hab, hsb]
    have h2' : t₀ a = 0 := by dsimp only [t₀]; simp [hab, hsa]
    change Q.coeff s * ((t₁ b : K) + 1) * ((t₀ a : K) + 1) = 0 at h0'
    rw [h1', h2', Nat.cast_zero, zero_add, mul_one, mul_one] at h0'
    exact mem_support_iff.mp hs h0'
  have hd_le2 : d ≤ 2 := by
    obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hQ_ne
    have hsd : s.sum (fun _ e ↦ e) = d := by
      have := hQhom (mem_support_iff.mp hs); simpa [Finsupp.weight_apply] using this
    have hsum_eq : s.sum (fun _ e ↦ e) = s.support.card := by
      rw [Finsupp.sum]
      calc ∑ a ∈ s.support, s a = ∑ _a ∈ s.support, 1 := Finset.sum_congr rfl fun a ha ↦
            le_antisymm (hQ_supp_ma s hs a) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha))
        _ = s.support.card := by simp
    have hcard : s.support.card ≤ 2 :=
      matching_card_le_two_w3 s.support fun a ha b hb hab i ↦ hQ_supp_disj s hs a b hab ha hb i
    omega
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl
  · -- `d = 0`
    left
    have hPC := isHomogeneous_zero_eq_C_w3 hPhom
    refine ⟨rfl, P.coeff 0, ?_, hPC⟩
    intro h0c; apply hP_ne; rw [hPC, h0c, map_zero]
  · -- `d = 1`: `P = C (u 6 / g 0) * P1Poly g` (works identically without `hsum`!)
    right; left
    let u : Fin 10 → K := fun k ↦ P.coeff (Finsupp.single k 1)
    have hP_lin : P = ∑ k : Fin 10, C (u k) * X k := by
      ext s; rw [coeff_sum]
      by_cases hs1 : s.sum (fun _ e ↦ e) = 1
      · have hcard : s.support.card = 1 := by
          have h1' : ∀ a ∈ s.support, 1 ≤ s a := fun a ha ↦
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha)
          have hsum_ge : s.support.card ≤ s.sum (fun _ e ↦ e) := by
            rw [Finsupp.sum]
            calc s.support.card = ∑ _a ∈ s.support, 1 := by simp
              _ ≤ ∑ a ∈ s.support, s a := Finset.sum_le_sum h1'
          have hne0 : s ≠ 0 := fun h0' ↦ by rw [h0'] at hs1; simp at hs1
          have hpos : 0 < s.support.card := Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr hne0)
          omega
        obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard
        have hs_eq : s = Finsupp.single k 1 := by
          ext r; by_cases hr : r = k
          · subst hr
            have hval : s r = 1 := by rw [Finsupp.sum, hk, Finset.sum_singleton] at hs1; exact hs1
            simp [hval]
          · have hnmem : r ∉ s.support := by rw [hk]; simp [hr]
            rw [Finsupp.notMem_support_iff.mp hnmem, Finsupp.single_eq_of_ne hr]
        subst hs_eq
        rw [Finset.sum_eq_single k]
        · simp [u]
        · intro r _ hrk; simp [coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero, hrk]
        · intro h; exact absurd (Finset.mem_univ k) h
      · have h0P : P.coeff s = 0 := by
          by_contra hne
          have hsd := hPhom hne
          simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one] at hsd
          exact hs1 hsd
        rw [h0P]; symm
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [coeff_C_mul, coeff_X, ite_eq_right (fun h ↦ hs1 (by rw [← h]; simp)), mul_zero]
    have hev (i : Fin 5) (j : Fin 10) :
        ∑ k : Fin 10, u k * A10Mat g i (e10 j) k =
          c i * ∑ k : Fin 10, u k * A10Mat g 0 (e10 j) k := by
      have h := congrArg (MvPolynomial.eval (e10 j)) (hsemi i)
      rw [map_mul, eval_C, eval_aeval_A10Poly, eval_aeval_A10Poly, hP_lin] at h
      simp only [map_sum, map_mul, eval_C, eval_X] at h
      exact h
    have e01_1 : g 0 * u 6 = c 1 * (g 0 * u 6) := by
      have h := hev 1 0; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
      dsimp [A10Mat, e10] at h; linear_combination h
    have e01_2 : g 0 * u 6 + g 0 * u 7 + u 0 = c 2 * (g 0 * u 6) := by
      have h := hev 2 0; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
      dsimp [A10Mat, e10] at h; linear_combination h
    have e02_2 : g 1 * u 6 = c 2 * (g 0 * u 7) := by
      have h := hev 2 1; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
      dsimp [A10Mat, e10] at h; linear_combination h
    have e02_3 : g 0 * u 8 + g 1 * u 6 + u 1 = c 3 * (g 0 * u 7) := by
      have h := hev 3 1; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
      dsimp [A10Mat, e10] at h; linear_combination h
    have e03_3 : g 2 * u 6 = c 3 * (g 0 * u 8) := by
      have h := hev 3 2; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
      dsimp [A10Mat, e10] at h; linear_combination h
    have e03_4 : g 0 * u 9 + g 2 * u 6 + u 2 = c 4 * (g 0 * u 8) := by
      have h := hev 4 2; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
      dsimp [A10Mat, e10] at h; linear_combination h
    have e04_4 : g 3 * u 6 = c 4 * (g 0 * u 9) := by
      have h := hev 4 3; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
      dsimp [A10Mat, e10] at h; linear_combination h
    have e12_1 : g 1 * u 7 = c 1 * (g 1 * u 6 + g 1 * u 7 + u 0) := by
      have h := hev 1 4; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
      dsimp [A10Mat, e10] at h; linear_combination h
    have e12_3 : g 1 * u 7 + g 1 * u 8 + u 3 = c 3 * (g 1 * u 6 + g 1 * u 7 + u 0) := by
      have h := hev 3 4; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
      dsimp [A10Mat, e10] at h; linear_combination h
    have e13_2 : g 2 * u 7 + g 1 * u 8 + u 3 = c 2 * (g 2 * u 6 + g 1 * u 8 + u 1) := by
      have h := hev 2 5; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
      dsimp [A10Mat, e10] at h; linear_combination h
    have e13_1 : g 1 * u 8 = c 1 * (g 2 * u 6 + g 1 * u 8 + u 1) := by
      have h := hev 1 5; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
      dsimp [A10Mat, e10] at h; linear_combination h
    have e14_1 : g 1 * u 9 = c 1 * (g 3 * u 6 + g 1 * u 9 + u 2) := by
      have h := hev 1 6; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
      dsimp [A10Mat, e10] at h; linear_combination h
    have e23_1 : g 2 * u 7 + g 2 * u 8 + u 3 = c 1 * (g 2 * u 7 + g 2 * u 8 + u 3) := by
      have h := hev 1 7; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
      dsimp [A10Mat, e10] at h; linear_combination h
    have e23_2 : g 2 * u 8 = c 2 * (g 2 * u 7 + g 2 * u 8 + u 3) := by
      have h := hev 2 7; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
      dsimp [A10Mat, e10] at h; linear_combination h
    have e24_2 : g 2 * u 9 = c 2 * (g 3 * u 7 + g 2 * u 9 + u 4) := by
      have h := hev 2 8; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
      dsimp [A10Mat, e10] at h; linear_combination h
    have e34_3 : g 3 * u 9 = c 3 * (g 3 * u 8 + g 3 * u 9 + u 5) := by
      have h := hev 3 9; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
      dsimp [A10Mat, e10] at h; linear_combination h
    have e34_1 : g 3 * u 8 + g 3 * u 9 + u 5 = c 1 * (g 3 * u 8 + g 3 * u 9 + u 5) := by
      have h := hev 1 9; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
      dsimp [A10Mat, e10] at h; linear_combination h
    have e14_3 : g 3 * u 7 + g 1 * u 9 + u 4 = c 3 * (g 3 * u 6 + g 1 * u 9 + u 2) := by
      have h := hev 3 6; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
      dsimp [A10Mat, e10] at h; linear_combination h
    have hu6_ne : u 6 ≠ 0 := by
      intro hu6
      have hu7 : u 7 = 0 := by
        rw [hu6, mul_zero] at e02_2
        exact (mul_eq_zero.mp ((mul_eq_zero.mp e02_2.symm).resolve_left (hc_ne 2))).resolve_left h0
      have hu8 : u 8 = 0 := by
        rw [hu6, mul_zero] at e03_3
        exact (mul_eq_zero.mp ((mul_eq_zero.mp e03_3.symm).resolve_left (hc_ne 3))).resolve_left h0
      have hu9 : u 9 = 0 := by
        rw [hu6, mul_zero] at e04_4
        exact (mul_eq_zero.mp ((mul_eq_zero.mp e04_4.symm).resolve_left (hc_ne 4))).resolve_left h0
      have hu0 : u 0 = 0 := by rw [hu6, hu7] at e01_2; linear_combination e01_2
      have hu1 : u 1 = 0 := by rw [hu6, hu7, hu8] at e02_3; linear_combination e02_3
      have hu2 : u 2 = 0 := by rw [hu6, hu8, hu9] at e03_4; linear_combination e03_4
      have hu3 : u 3 = 0 := by rw [hu6, hu7, hu8, hu0] at e12_3; linear_combination e12_3
      have hu4 : u 4 = 0 := by rw [hu6, hu7, hu9, hu2] at e14_3; linear_combination e14_3
      have hu5 : u 5 = 0 := by
        rw [hu8, hu9, mul_zero, add_zero, zero_add] at e34_3
        exact (mul_eq_zero.mp e34_3.symm).resolve_left (hc_ne 3)
      apply hP_ne; rw [hP_lin]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      fin_cases k <;> simp [hu0, hu1, hu2, hu3, hu4, hu5, hu6, hu7, hu8, hu9]
    have hc1 : c 1 = 1 := by
      have : (c 1 - 1) * (g 0 * u 6) = 0 := by linear_combination -e01_1
      linear_combination (mul_eq_zero.mp this).resolve_right (mul_ne_zero h0 hu6_ne)
    rw [hc1, one_mul] at e12_1 e13_1 e14_1
    have hu0 : u 0 = -(g 1 * u 6) := by linear_combination -e12_1
    have hu1 : u 1 = -(g 2 * u 6) := by linear_combination -e13_1
    have hu2 : u 2 = -(g 3 * u 6) := by linear_combination -e14_1
    have hc2 : c 2 = 1 := by
      by_cases hc2_eq : c 2 = 1
      · exact hc2_eq
      · have h : (c 2 - 1) * (g 0 * u 6) = g 0 * u 7 - g 1 * u 6 := by rw [hu0] at e01_2; linear_combination -e01_2
        have h' : c 2 * (g 0 * u 7) = g 1 * u 6 := e02_2.symm
        have hquad : (c 2 - 1) * (c 2 * (g 0 * u 6) + g 1 * u 6) = 0 := by
          linear_combination c 2 * h + h'
        have h13_2' : g 2 * u 7 + g 1 * u 8 + u 3 = c 2 * (g 1 * u 8) := by
          rw [hu1] at e13_2; linear_combination e13_2
        have hu3_eq : u 3 = c 2 * g 1 * u 8 - g 2 * u 7 - g 1 * u 8 := by linear_combination h13_2'
        rw [hu3_eq] at e23_2
        have he23_fac : (c 2 - 1) * (g 2 + c 2 * g 1) * u 8 = 0 := by linear_combination -e23_2
        have hu8_ne : u 8 ≠ 0 := fun h8 ↦ by rw [h8, mul_zero, mul_zero] at e03_3; exact mul_ne_zero h2 hu6_ne e03_3
        have hc2_sub_ne : c 2 - 1 ≠ 0 := sub_ne_zero.mpr hc2_eq
        have hlin : g 2 + c 2 * g 1 = 0 :=
          (mul_eq_zero.mp ((mul_eq_zero.mp he23_fac).resolve_right hu8_ne)).resolve_left hc2_sub_ne
        have hlin1 : c 2 * g 0 + g 1 = 0 :=
          (mul_eq_zero.mp (by
            have h2' := (mul_eq_zero.mp hquad).resolve_left hc2_sub_ne
            linear_combination h2' : (c 2 * g 0 + g 1) * u 6 = 0)).resolve_right hu6_ne
        have hc2_eq1 : c 2 = -g 1 / g 0 := by field_simp [h0]; linear_combination hlin1
        have hgg : g 0 * g 2 = g 1 ^ 2 := by
          rw [hc2_eq1] at hlin; field_simp [h0] at hlin; linear_combination hlin
        have hu7_eq : u 7 = -u 6 := by
          have : g 1 * (u 7 + u 6) = 0 := by
            linear_combination e02_2 + u 7 * hlin1
          linear_combination (mul_eq_zero.mp this).resolve_left h1
        have e01_3 : g 0 * u 6 + g 0 * u 7 + u 0 = c 3 * (g 0 * u 6) := by
          have h := hev 3 0; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
          dsimp [A10Mat, e10] at h; linear_combination h
        have hc32 : c 3 = c 2 := by
          have : (c 3 - c 2) * (g 0 * u 6) = 0 := by linear_combination e01_2 - e01_3
          linear_combination (mul_eq_zero.mp this).resolve_right (mul_ne_zero h0 hu6_ne)
        have hu8_eq : g 0 * u 8 = -g 1 * u 6 := by
          rw [hc32] at e03_3
          have : g 1 * (g 0 * u 8 + g 1 * u 6) = 0 := by
            linear_combination g 0 * e03_3 - u 6 * hgg + g 0 * u 8 * hlin1
          linear_combination (mul_eq_zero.mp this).resolve_left h1
        rw [hu1, hc32, hu7_eq] at e02_3
        have hg2_neg : g 2 = -g 1 := by
          have : (g 2 + g 1) * u 6 = 0 := by
            linear_combination -e02_3 + hu8_eq + u 6 * hlin1
          linear_combination (mul_eq_zero.mp this).resolve_right hu6_ne
        have hg1_neg : g 1 = -g 0 := by
          rw [hg2_neg] at hgg
          have : g 1 * (g 1 + g 0) = 0 := by linear_combination -hgg
          linear_combination (mul_eq_zero.mp this).resolve_left h1
        rw [hc2_eq1, hg1_neg]; field_simp [h0]
    -- Now `c 1 = c 2 = c 3 = c 4 = 1`!
    have e01_3 : g 0 * u 6 + g 0 * u 7 + u 0 = c 3 * (g 0 * u 6) := by
      have h := hev 3 0; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
      dsimp [A10Mat, e10] at h; linear_combination h
    have e01_4 : g 0 * u 6 + g 0 * u 7 + u 0 = c 4 * (g 0 * u 6) := by
      have h := hev 4 0; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
      dsimp [A10Mat, e10] at h; linear_combination h
    have hc3 : c 3 = 1 := by
      have : (c 3 - 1) * (g 0 * u 6) = 0 := by rw [hc2] at e01_2; linear_combination e01_2 - e01_3
      linear_combination (mul_eq_zero.mp this).resolve_right (mul_ne_zero h0 hu6_ne)
    have hc4 : c 4 = 1 := by
      have : (c 4 - 1) * (g 0 * u 6) = 0 := by rw [hc2] at e01_2; linear_combination e01_2 - e01_4
      linear_combination (mul_eq_zero.mp this).resolve_right (mul_ne_zero h0 hu6_ne)
    rw [hc2, one_mul] at e02_2 e23_2 e24_2
    rw [hc3, one_mul] at e03_3 e34_3
    rw [hc4, one_mul] at e04_4
    set α : K := u 6 / g 0
    have hα_ne : α ≠ 0 := div_ne_zero hu6_ne h0
    have hu6_eq : u 6 = α * g 0 := by dsimp only [α]; field_simp [h0]
    have hu7_eq : u 7 = α * g 1 := by rw [hu6_eq] at e02_2; apply mul_left_cancel₀ h0; linear_combination -e02_2
    have hu8_eq : u 8 = α * g 2 := by rw [hu6_eq] at e03_3; apply mul_left_cancel₀ h0; linear_combination -e03_3
    have hu9_eq : u 9 = α * g 3 := by rw [hu6_eq] at e04_4; apply mul_left_cancel₀ h0; linear_combination -e04_4
    have hu0_eq : u 0 = -(α * (g 0 * g 1)) := by rw [hu0, hu6_eq]; ring
    have hu1_eq : u 1 = -(α * (g 0 * g 2)) := by rw [hu1, hu6_eq]; ring
    have hu2_eq : u 2 = -(α * (g 0 * g 3)) := by rw [hu2, hu6_eq]; ring
    have hu3_eq : u 3 = -(α * (g 1 * g 2)) := by rw [hu7_eq] at e23_2; linear_combination -e23_2
    have hu4_eq : u 4 = -(α * (g 1 * g 3)) := by rw [hu7_eq] at e24_2; linear_combination -e24_2
    have hu5_eq : u 5 = -(α * (g 2 * g 3)) := by rw [hu8_eq] at e34_3; linear_combination -e34_3
    refine ⟨rfl, α, hα_ne, ?_⟩
    rw [hP_lin]; unfold P1Poly; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, ← map_mul]
    congr 2
    fin_cases k <;> simp [uCov10, hu0_eq, hu1_eq, hu2_eq, hu3_eq, hu4_eq, hu5_eq,
      hu6_eq, hu7_eq, hu8_eq, hu9_eq] <;> ring
  · -- `d = 2`: `g = (g₀, g₀, g₀, g₀)` (`P2Poly`) OR `g = (g₀, -g₀, g₀, -g₀)` (`P2AltPoly`)!
    right; right
    let α : Fin 15 → K := fun m ↦
      Q.coeff (Finsupp.single (matchPair m).1 1 + Finsupp.single (matchPair m).2 1)
    have hQ_match : Q = ∑ m : Fin 15, C (α m) * X (matchPair m).1 * X (matchPair m).2 := by
      ext s; rw [coeff_sum]
      by_cases hs : s ∈ Q.support
      · have hsd : s.sum (fun _ e ↦ e) = 2 := by
          have := hQhom (mem_support_iff.mp hs); simpa [Finsupp.weight_apply] using this
        have hcard : s.support.card = 2 := by
          have hsum_eq : s.sum (fun _ e ↦ e) = s.support.card := by
            rw [Finsupp.sum]
            calc ∑ a ∈ s.support, s a = ∑ _a ∈ s.support, 1 := Finset.sum_congr rfl fun a ha ↦
                  le_antisymm (hQ_supp_ma s hs a) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha))
              _ = s.support.card := by simp
          omega
        obtain ⟨a, b, hab, hs_supp⟩ := Finset.card_eq_two.mp hcard
        have ha : a ∈ s.support := by rw [hs_supp]; simp
        have hb : b ∈ s.support := by rw [hs_supp]; simp
        have hs_eq : s = Finsupp.single a 1 + Finsupp.single b 1 := by
          ext r
          by_cases hra : r = a
          · subst hra
            have := le_antisymm (hQ_supp_ma s hs r) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha))
            simp [hab, this]
          · by_cases hrb : r = b
            · subst hrb
              have := le_antisymm (hQ_supp_ma s hs r) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hb))
              simp [Ne.symm hab, this]
            · have hrn : r ∉ s.support := by rw [hs_supp]; simp [hra, hrb]
              simp [Finsupp.notMem_support_iff.mp hrn, Ne.symm hra, Ne.symm hrb]
        have hstep (u v : Fin 10) (huv : u < v) (hs_uv : s = Finsupp.single u 1 + Finsupp.single v 1)
            (hdisj_uv : ∀ i : Fin 5, ¬ (edgeV u i = false ∧ edgeV v i = false)) :
            Q.coeff s = ∑ m : Fin 15, (C (α m) * X (matchPair m).1 * X (matchPair m).2).coeff s := by
          obtain ⟨m, hm⟩ := (matchPair_disjoint_iff_w3 u v huv).mp hdisj_uv
          have hs_m : s = Finsupp.single (matchPair m).1 1 + Finsupp.single (matchPair m).2 1 := by
            rw [hm]; exact hs_uv
          rw [Finset.sum_eq_single m]
          · rw [mul_assoc, coeff_C_mul, show (X (matchPair m).1 : MvPolynomial (Fin 10) K) *
              X (matchPair m).2 = monomial (Finsupp.single (matchPair m).1 1 +
              Finsupp.single (matchPair m).2 1) 1 from by simp [X, monomial_mul_monomial],
              coeff_monomial, ite_eq_left hs_m.symm, mul_one]
            dsimp only [α]; rw [hs_m]
          · intro m' _ hm'
            rw [mul_assoc, coeff_C_mul, show (X (matchPair m').1 : MvPolynomial (Fin 10) K) *
              X (matchPair m').2 = monomial (Finsupp.single (matchPair m').1 1 +
              Finsupp.single (matchPair m').2 1) 1 from by simp [X, monomial_mul_monomial],
              coeff_monomial]
            have hne : Finsupp.single (matchPair m').1 1 + Finsupp.single (matchPair m').2 1 ≠ s := by
              rw [hs_m]; intro heq
              apply hm'; apply matchPair_inj_w3
              have hlt1 := matchPair_lt_w3 m; have hlt2 := matchPair_lt_w3 m'
              have hne2 : (matchPair m').1 ≠ (matchPair m').2 := ne_of_lt hlt2
              have hsupp_eq : ({(matchPair m').1, (matchPair m').2} : Finset (Fin 10)) =
                  {(matchPair m).1, (matchPair m).2} := by
                ext r
                have hr := congrFun (congrArg DFunLike.coe heq) r
                simp only [Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert,
                  Finset.mem_singleton] at hr ⊢
                constructor
                · rintro (rfl | rfl) <;> by_contra hno <;> push Not at hno <;>
                    simp [Ne.symm hno.1, Ne.symm hno.2] at hr <;> split_ifs at hr <;> omega
                · rintro (rfl | rfl) <;> by_contra hno <;> push Not at hno <;>
                    simp [Ne.symm hno.1, Ne.symm hno.2] at hr <;> split_ifs at hr <;> omega
              have hmem1 : (matchPair m').1 ∈ ({(matchPair m).1, (matchPair m).2} : Finset (Fin 10)) := by
                rw [← hsupp_eq]; simp
              have hmem2 : (matchPair m').2 ∈ ({(matchPair m).1, (matchPair m).2} : Finset (Fin 10)) := by
                rw [← hsupp_eq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
              rcases hmem1 with h1' | h1' <;> rcases hmem2 with h2' | h2'
              · exact absurd (h1'.trans h2'.symm) hne2
              · exact Prod.ext h1' h2'
              · omega
              · exact absurd (h1'.trans h2'.symm) hne2
            rw [ite_eq_right hne, mul_zero]
          · intro h; exact absurd (Finset.mem_univ m) h
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact hstep a b hlt hs_eq (fun i ↦ hQ_supp_disj s hs a b hab ha hb i)
        · exact hstep b a hgt (by rw [add_comm]; exact hs_eq)
            (fun i ↦ hQ_supp_disj s hs b a (Ne.symm hab) hb ha i)
      · rw [notMem_support_iff.mp hs]; symm
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [mul_assoc, coeff_C_mul, show (X (matchPair m).1 : MvPolynomial (Fin 10) K) *
            X (matchPair m).2 = monomial (Finsupp.single (matchPair m).1 1 +
            Finsupp.single (matchPair m).2 1) 1 from by simp [X, monomial_mul_monomial],
          coeff_monomial]
        split_ifs with heq
        · rw [← heq] at hs; simp [α, notMem_support_iff.mp hs]
        · rw [mul_zero]
    obtain ⟨l, hl_def⟩ : ∃ l : Fin 4 → K, ∀ k, l k = c k.succ / c k.castSucc :=
      ⟨fun k ↦ c k.succ / c k.castSucc, fun _ ↦ rfl⟩
    have hl_ne (k : Fin 4) : l k ≠ 0 := by
      rw [hl_def k]; exact div_ne_zero (hc_ne k.succ) (hc_ne k.castSucc)
    have hQ_adj (k : Fin 4) (x : Fin 10 → K) : eval (adjEdgeMat g k x) Q = l k * eval x Q := by
      have h1' := congrArg (MvPolynomial.eval (adjEdgeMat g k x)) (hsemi k.castSucc)
      have h2' := congrArg (MvPolynomial.eval x) (hsemi k.succ)
      rw [map_mul, eval_C, eval_aeval_A10Poly, A10Mat_adjEdgeMat hg k] at h1'
      rw [map_mul, eval_C, eval_aeval_A10Poly] at h2'
      have hcc := hc_ne k.castSucc
      rw [hl_def k]; field_simp [hcc]
      linear_combination h1'.symm.trans h2'
    have hdiff2 (k : Fin 4) (a b : Fin 10) :
        (eval (adjEdgeMat g k (e10 a + e10 b)) Q - l k * eval (e10 a + e10 b) Q) -
        (eval (adjEdgeMat g k (e10 a)) Q - l k * eval (e10 a) Q) -
        (eval (adjEdgeMat g k (e10 b)) Q - l k * eval (e10 b) Q) = 0 := by
      rw [hQ_adj k, hQ_adj k, hQ_adj k]; ring
    have hQ_eval (x : Fin 10 → K) : eval x Q =
        α 0 * x 0 * x 7 + α 1 * x 0 * x 8 + α 2 * x 0 * x 9 +
        α 3 * x 1 * x 5 + α 4 * x 1 * x 6 + α 5 * x 1 * x 9 +
        α 6 * x 2 * x 4 + α 7 * x 2 * x 6 + α 8 * x 2 * x 8 +
        α 9 * x 3 * x 4 + α 10 * x 3 * x 5 + α 11 * x 3 * x 7 +
        α 12 * x 4 * x 9 + α 13 * x 5 * x 8 + α 14 * x 6 * x 7 := by
      have hfr : (List.finRange 15 : List (Fin 15)) =
          [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14] := by decide
      rw [hQ_match, map_sum, Fin.sum_univ_def, hfr]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        map_mul, eval_C, eval_X, matchPair]
      ring
    have m0_07 : α 0 * (l 0 - 1) = 0 := by
      have h := hdiff2 0 0 7; simp [hQ_eval, adjEdgeMat, e10] at h; linear_combination -h
    have m1_24 : α 6 * (l 1 - 1) = 0 := by
      have h := hdiff2 1 2 4; simp [hQ_eval, adjEdgeMat, e10] at h; linear_combination -h
    have m2_07 : α 0 * (l 2 - 1) = 0 := by
      have h := hdiff2 2 0 7; simp [hQ_eval, adjEdgeMat, e10] at h; linear_combination -h
    have m3_09 : α 2 * (l 3 - 1) = 0 := by
      have h := hdiff2 3 0 9; simp [hQ_eval, adjEdgeMat, e10] at h; linear_combination -h
    have t_3_6 : α 3 * g 0 * l 0 = α 6 * g 1 := by
      have h := hdiff2 0 1 5; simp [hQ_eval, adjEdgeMat, e10] at h
      field_simp [h0] at h; linear_combination -h
    have t_6_3 : α 6 * g 0 * l 0 = α 3 * g 1 := by
      have h := hdiff2 0 2 4; simp [hQ_eval, adjEdgeMat, e10] at h
      field_simp [h0] at h; linear_combination -h
    have t_4_9 : α 4 * g 0 * l 0 = α 9 * g 1 := by
      have h := hdiff2 0 1 6; simp [hQ_eval, adjEdgeMat, e10] at h
      field_simp [h0] at h; linear_combination -h
    have t_7_10 : α 7 * g 0 * l 0 = α 10 * g 1 := by
      have h := hdiff2 0 2 6; simp [hQ_eval, adjEdgeMat, e10] at h
      field_simp [h0] at h; linear_combination -h
    have t_5_12 : α 12 * g 0 * l 0 = α 5 * g 1 := by
      have h := hdiff2 0 4 9; simp [hQ_eval, adjEdgeMat, e10] at h
      field_simp [h0] at h; linear_combination -h
    have t_8_13 : α 13 * g 0 * l 0 = α 8 * g 1 := by
      have h := hdiff2 0 5 8; simp [hQ_eval, adjEdgeMat, e10] at h
      field_simp [h0] at h; linear_combination -h
    have t_11_14 : α 14 * g 0 * l 0 = α 11 * g 1 := by
      have h := hdiff2 0 6 7; simp [hQ_eval, adjEdgeMat, e10] at h
      field_simp [h0] at h; linear_combination -h
    have t_0_3 : α 0 * g 1 * l 1 = α 3 * g 2 := by
      have h := hdiff2 1 0 7; simp [hQ_eval, adjEdgeMat, e10] at h
      field_simp [h1] at h; linear_combination -h
    have t_3_0 : α 3 * g 0 * l 1 = α 0 * g 1 := by
      have h := hdiff2 1 1 5; simp [hQ_eval, adjEdgeMat, e10] at h
      field_simp [h0] at h; linear_combination -h
    have t_1_4 : α 1 * g 1 * l 1 = α 4 * g 2 := by
      have h := hdiff2 1 0 8; simp [hQ_eval, adjEdgeMat, e10] at h
      field_simp [h1] at h; linear_combination -h
    have t_2_5 : α 5 * g 0 * l 1 = α 2 * g 1 := by
      have h := hdiff2 1 1 9; simp [hQ_eval, adjEdgeMat, e10] at h
      field_simp [h0] at h; linear_combination -h
    have t_7_8 : α 8 * g 1 * l 1 = α 7 * g 2 := by
      have h := hdiff2 1 2 8; simp [hQ_eval, adjEdgeMat, e10] at h
      field_simp [h1] at h; linear_combination -h
    have t_10_11 : α 11 * g 1 * l 1 = α 10 * g 2 := by
      have h := hdiff2 1 3 7; simp [hQ_eval, adjEdgeMat, e10] at h
      field_simp [h1] at h; linear_combination -h
    have t_13_14 : α 13 * g 1 * l 1 = α 14 * g 2 := by
      have h := hdiff2 1 5 8; simp [hQ_eval, adjEdgeMat, e10] at h
      field_simp [h1] at h; linear_combination -h
    have t_1_2 : α 2 * g 2 * l 2 = α 1 * g 3 := by
      have h := hdiff2 2 0 9; simp [hQ_eval, adjEdgeMat, e10] at h
      field_simp [h2] at h; linear_combination -h
    have t_4_7 : α 7 * g 1 * l 2 = α 4 * g 2 := by
      have h := hdiff2 2 2 6; simp [hQ_eval, adjEdgeMat, e10] at h
      field_simp [h1] at h; linear_combination -h
    have t_5_8 : α 5 * g 2 * l 2 = α 8 * g 3 := by
      have h := hdiff2 2 1 9; simp [hQ_eval, adjEdgeMat, e10] at h
      field_simp [h2] at h; linear_combination -h
    have t_8_5 : α 8 * g 1 * l 2 = α 5 * g 2 := by
      have h := hdiff2 2 2 8; simp [hQ_eval, adjEdgeMat, e10] at h
      field_simp [h1] at h; linear_combination -h
    have t_0_1 : α 1 * g 2 * l 3 = α 0 * g 3 := by
      have h := hdiff2 3 0 8; simp [hQ_eval, adjEdgeMat, e10] at h
      field_simp [h2] at h; linear_combination -h
    have hiff {x y c1 c2 : K} (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0) (heq : x * c1 = y * c2) :
        x = 0 ↔ y = 0 := by
      constructor <;> intro h <;> rw [h, zero_mul] at heq
      · exact (mul_eq_zero.mp heq.symm).resolve_right hc2
      · exact (mul_eq_zero.mp heq).resolve_right hc1
    have i01 : α 1 = 0 ↔ α 0 = 0 := hiff (mul_ne_zero h2 (hl_ne 3)) h3 (by linear_combination t_0_1)
    have i12 : α 2 = 0 ↔ α 1 = 0 := hiff (mul_ne_zero h2 (hl_ne 2)) h3 (by linear_combination t_1_2)
    have i03 : α 0 = 0 ↔ α 3 = 0 := hiff (mul_ne_zero h1 (hl_ne 1)) h2 (by linear_combination t_0_3)
    have i36 : α 3 = 0 ↔ α 6 = 0 := hiff (mul_ne_zero h0 (hl_ne 0)) h1 (by linear_combination t_3_6)
    have i14 : α 1 = 0 ↔ α 4 = 0 := hiff (mul_ne_zero h1 (hl_ne 1)) h2 (by linear_combination t_1_4)
    have i49 : α 4 = 0 ↔ α 9 = 0 := hiff (mul_ne_zero h0 (hl_ne 0)) h1 (by linear_combination t_4_9)
    have i47 : α 7 = 0 ↔ α 4 = 0 := hiff (mul_ne_zero h1 (hl_ne 2)) h2 (by linear_combination t_4_7)
    have i710 : α 7 = 0 ↔ α 10 = 0 := hiff (mul_ne_zero h0 (hl_ne 0)) h1 (by linear_combination t_7_10)
    have i25 : α 5 = 0 ↔ α 2 = 0 := hiff (mul_ne_zero h0 (hl_ne 1)) h1 (by linear_combination t_2_5)
    have i512 : α 12 = 0 ↔ α 5 = 0 := hiff (mul_ne_zero h0 (hl_ne 0)) h1 (by linear_combination t_5_12)
    have i78 : α 8 = 0 ↔ α 7 = 0 := hiff (mul_ne_zero h1 (hl_ne 1)) h2 (by linear_combination t_7_8)
    have i813 : α 13 = 0 ↔ α 8 = 0 := hiff (mul_ne_zero h0 (hl_ne 0)) h1 (by linear_combination t_8_13)
    have i1011 : α 11 = 0 ↔ α 10 = 0 := hiff (mul_ne_zero h1 (hl_ne 1)) h2 (by linear_combination t_10_11)
    have i1114 : α 14 = 0 ↔ α 11 = 0 := hiff (mul_ne_zero h0 (hl_ne 0)) h1 (by linear_combination t_11_14)
    have hα0_ne : α 0 ≠ 0 := by
      intro hα0
      have hα1 := i01.mpr hα0; have hα2 := i12.mpr hα1; have hα3 := i03.mp hα0
      have hα6 := i36.mp hα3; have hα4 := i14.mp hα1; have hα9 := i49.mp hα4
      have hα7 := i47.mpr hα4; have hα10 := i710.mp hα7; have hα5 := i25.mpr hα2
      have hα12 := i512.mpr hα5; have hα8 := i78.mpr hα7; have hα13 := i813.mpr hα8
      have hα11 := i1011.mpr hα10; have hα14 := i1114.mpr hα11
      apply hQ_ne; rw [hQ_match]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      fin_cases m <;> simp [hα0, hα1, hα2, hα3, hα4, hα5, hα6, hα7, hα8, hα9, hα10, hα11, hα12, hα13, hα14]
    have hα1_ne : α 1 ≠ 0 := fun h ↦ hα0_ne (i01.mp h)
    have hα2_ne : α 2 ≠ 0 := fun h ↦ hα1_ne (i12.mp h)
    have hα3_ne : α 3 ≠ 0 := fun h ↦ hα0_ne (i03.mpr h)
    have hα6_ne : α 6 ≠ 0 := fun h ↦ hα3_ne (i36.mpr h)
    have hα4_ne : α 4 ≠ 0 := fun h ↦ hα1_ne (i14.mpr h)
    have hα7_ne : α 7 ≠ 0 := fun h ↦ hα4_ne (i47.mp h)
    have hα8_ne : α 8 ≠ 0 := fun h ↦ hα7_ne (i78.mp h)
    have hl0 : l 0 = 1 := by linear_combination (mul_eq_zero.mp m0_07).resolve_left hα0_ne
    have hl1 : l 1 = 1 := by linear_combination (mul_eq_zero.mp m1_24).resolve_left hα6_ne
    have hl2 : l 2 = 1 := by linear_combination (mul_eq_zero.mp m2_07).resolve_left hα0_ne
    have hl3 : l 3 = 1 := by linear_combination (mul_eq_zero.mp m3_09).resolve_left hα2_ne
    rw [hl0, mul_one] at t_3_6 t_6_3 t_4_9 t_7_10 t_5_12 t_8_13 t_11_14
    rw [hl1, mul_one] at t_0_3 t_3_0 t_1_4 t_2_5 t_7_8 t_10_11 t_13_14
    rw [hl2, mul_one] at t_1_2 t_4_7 t_5_8 t_8_5
    rw [hl3, mul_one] at t_0_1
    have hg20 : g 2 = g 0 := by
      have h : α 3 * (g 2 - g 0) = 0 := by linear_combination -t_0_3 - t_3_0
      linear_combination (mul_eq_zero.mp h).resolve_left hα3_ne
    have hg31 : g 3 = g 1 := by
      have h : α 8 * (g 3 - g 1) = 0 := by linear_combination -t_5_8 - t_8_5
      linear_combination (mul_eq_zero.mp h).resolve_left hα8_ne
    have hg01_sq : (g 0 - g 1) * (g 0 + g 1) = 0 := by
      have h : α 3 * ((g 0 - g 1) * (g 0 + g 1)) = 0 := by
        linear_combination g 0 * t_3_6 + g 1 * t_6_3
      exact (mul_eq_zero.mp h).resolve_left hα3_ne
    -- Since `g 0 + g 1 + g 2 + g 3 = 0` and `g 2 = g 0, g 3 = g 1`, we MUST have `g 1 = -g 0`!
    have hg10 : g 1 = -g 0 := by
      have h2s : (2 : K) * (g 0 + g 1) = 0 := by linear_combination hsum - hg20 - hg31
      have hadd := (mul_eq_zero.mp h2s).resolve_left two_ne_zero
      linear_combination hadd
    have hg30 : g 3 = -g 0 := by rw [hg31, hg10]
    right
    have ha1 : α 1 = -α 0 := by apply mul_right_cancel₀ h0; rw [hg20, hg30] at t_0_1; linear_combination t_0_1
    have ha2 : α 2 = α 0 := by apply mul_right_cancel₀ h0; rw [hg20, hg30, ha1] at t_1_2; linear_combination t_1_2
    have ha3 : α 3 = -α 0 := by apply mul_right_cancel₀ h0; rw [hg20, hg10] at t_0_3; linear_combination -t_0_3
    have ha6 : α 6 = α 0 := by apply mul_right_cancel₀ h0; rw [hg10, ha3] at t_3_6; linear_combination t_3_6
    have ha4 : α 4 = α 0 := by apply mul_right_cancel₀ h0; rw [hg20, hg10, ha1] at t_1_4; linear_combination -t_1_4
    have ha9 : α 9 = -α 0 := by apply mul_right_cancel₀ h0; rw [hg10, ha4] at t_4_9; linear_combination t_4_9
    have ha7 : α 7 = -α 0 := by apply mul_right_cancel₀ h0; rw [hg20, hg10, ha4] at t_4_7; linear_combination -t_4_7
    have ha10 : α 10 = α 0 := by apply mul_right_cancel₀ h0; rw [hg10, ha7] at t_7_10; linear_combination t_7_10
    have ha5 : α 5 = -α 0 := by apply mul_right_cancel₀ h0; rw [hg10, ha2] at t_2_5; linear_combination t_2_5
    have ha12 : α 12 = α 0 := by apply mul_right_cancel₀ h0; rw [hg10, ha5] at t_5_12; linear_combination t_5_12
    have ha8 : α 8 = α 0 := by apply mul_right_cancel₀ h0; rw [hg20, hg10, ha7] at t_7_8; linear_combination -t_7_8
    have ha13 : α 13 = -α 0 := by apply mul_right_cancel₀ h0; rw [hg10, ha8] at t_8_13; linear_combination t_8_13
    have ha11 : α 11 = -α 0 := by apply mul_right_cancel₀ h0; rw [hg20, hg10, ha10] at t_10_11; linear_combination -t_10_11
    have ha14 : α 14 = α 0 := by apply mul_right_cancel₀ h0; rw [hg10, ha11] at t_11_14; linear_combination t_11_14
    refine ⟨rfl, hg10, hg20, hg30, -(α 0 / g 0 ^ 2),
      neg_ne_zero.mpr (div_ne_zero hα0_ne (pow_ne_zero 2 h0)), ?_⟩
    have hQ_eq_P2 : Q = C (-(α 0 / g 0 ^ 2)) * aeval (A10Poly g 0) (P2AltPoly (g 0)) := by
      refine MvPolynomial.funext fun x ↦ ?_
      rw [hQ_eval, map_mul, eval_C, eval_aeval_A10Poly, eval_P2AltPoly,
        ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10, ha11, ha12, ha13, ha14]
      dsimp [A10Mat]
      rw [hg10, hg20, hg30]
      field_simp [h0]; ring
    rw [← aeval_A10InvPoly_A10Poly hg 0 P, ← hQ_def, hQ_eq_P2, map_mul, aeval_C,
      MvPolynomial.algebraMap_eq, aeval_A10InvPoly_A10Poly hg 0]

/-! ### Section 2: Unconditional `Dr` Kills Without `hDr_van3` -/

/-- Pure-`W₃` restriction of a polynomial `Dr : MvPolynomial (Vertex 4) K` to `Fin 4`
(sending `lagW3 q ↦ X q` and all non-weight-3 vertices to `0`). -/
def restrictW3 (Dr : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 4) K :=
  aeval (fun v : Vertex 4 ↦ if Cube.weight v = 3 then X (lagW3Idx v) else (0 : MvPolynomial (Fin 4) K)) Dr

private def embedW3 (y : Fin 4 → K) : Vertex 4 → K :=
  fun v ↦ if Cube.weight v = 3 then y (lagW3Idx v) else 0

private theorem lagW3Idx_lagW3_w3 : ∀ q : Fin 4, lagW3Idx (lagW3 q) = q := by decide

private theorem eval_restrictW3 (Dr : MvPolynomial (Vertex 4) K) (y : Fin 4 → K) :
    eval y (restrictW3 Dr) = eval (embedW3 y) Dr := by
  unfold restrictW3
  induction Dr using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v ih =>
    simp only [map_mul, aeval_X, eval_X, ih, embedW3]
    split_ifs <;> simp

private theorem restrictW3_isHomogeneous {Dr : MvPolynomial (Vertex 4) K} {r : ℕ}
    (hDr : Dr.IsHomogeneous r) : (restrictW3 Dr).IsHomogeneous r := by
  unfold restrictW3
  conv_lhs => rw [Dr.as_sum, map_sum]
  refine IsHomogeneous.sum Dr.support _ _ fun s hs ↦ ?_
  rw [aeval_monomial, algebraMap_eq]
  have hsum : s.sum (fun _ e ↦ e) = r := by
    have h := hDr (mem_support_iff.mp hs)
    simpa only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one] using h
  by_cases hall : ∀ v ∈ s.support, Cube.weight v = 3
  · have hprod : (s.prod fun v e ↦ (if Cube.weight v = 3 then X (lagW3Idx v) else (0 : MvPolynomial (Fin 4) K)) ^ e).IsHomogeneous r := by
      rw [← hsum, Finsupp.prod, Finsupp.sum]
      have hgen : ∀ t : Finset (Vertex 4), (∀ v ∈ t, Cube.weight v = 3) →
          (∏ v ∈ t, (if Cube.weight v = 3 then X (lagW3Idx v) else (0 : MvPolynomial (Fin 4) K)) ^ s v).IsHomogeneous
            (∑ v ∈ t, s v) := by
        intro t ht
        induction t using Finset.cons_induction with
        | empty => simpa using isHomogeneous_one (Fin 4) K
        | cons a t ha ih =>
          rw [Finset.prod_cons, Finset.sum_cons, ite_eq_left (ht a (Finset.mem_cons_self a t))]
          have hp : ((X (lagW3Idx a) : MvPolynomial (Fin 4) K) ^ s a).IsHomogeneous (s a) := by
            simpa using (isHomogeneous_X K (lagW3Idx a)).pow (s a)
          exact hp.mul (ih fun v hv ↦ ht v (Finset.mem_cons_of_mem hv))
      exact hgen s.support hall
    simpa using (isHomogeneous_C (σ := Fin 4) (Dr.coeff s)).mul hprod
  · push Not at hall
    obtain ⟨v₀, hv₀, hne3⟩ := hall
    have hpos : s v₀ ≠ 0 := Finsupp.mem_support_iff.mp hv₀
    have hprod0 : (s.prod fun v e ↦ (if Cube.weight v = 3 then X (lagW3Idx v) else (0 : MvPolynomial (Fin 4) K)) ^ e) = 0 := by
      rw [Finsupp.prod]
      refine Finset.prod_eq_zero hv₀ ?_
      rw [ite_eq_right hne3, zero_pow hpos]
    rw [hprod0, mul_zero]; exact isHomogeneous_zero (Fin 4) K r

private theorem degreeOf_le_one_of_affine_w3 [Infinite K] {F : MvPolynomial (Fin 4) K}
    {k : Fin 4} {G : (Fin 4 → K) → K}
    (haff : ∀ (y : Fin 4 → K) (z : K), eval y F - eval (update y k z) F = (y k - z) * G (update y k 0)) :
    F.degreeOf k ≤ 1 := by
  by_contra hgt
  have hge2 : 2 ≤ F.degreeOf k := by omega
  -- Pick `y` where the leading `X k`-coefficient of `F` is nonzero!
  set d := F.degreeOf k with hd_def
  let coeffTop : MvPolynomial (Fin 4) K :=
    ∑ s ∈ F.support.filter (fun s ↦ s k = d), monomial (s - Finsupp.single k d) (F.coeff s)
  have hct_ne : coeffTop ≠ 0 := by
    have hex : ∃ s ∈ F.support, s k = d := by
      have hne_s : F.support.Nonempty := by
        by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have : F.degreeOf k = 0 := by rw [degreeOf_eq_sup, hemp]; simp
        omega
      obtain ⟨s, hs, hmax⟩ := Finset.exists_mem_eq_sup F.support hne_s (fun m ↦ m k)
      exact ⟨s, hs, by rw [hd_def, degreeOf_eq_sup]; exact hmax.symm⟩
    obtain ⟨s₀, hs₀, hs₀k⟩ := hex
    intro h0
    have hc := congrArg (fun P : MvPolynomial (Fin 4) K ↦ P.coeff (s₀ - Finsupp.single k d)) h0
    rw [AddMonoidAlgebra.coeff_zero] at hc
    dsimp only [coeffTop] at hc
    rw [coeff_sum, Finset.sum_eq_single s₀] at hc
    · rw [coeff_monomial, ite_eq_left rfl] at hc; exact mem_support_iff.mp hs₀ hc
    · intro s hs hne; rw [Finset.mem_filter] at hs; rw [coeff_monomial, ite_eq_right]
      intro heq; apply hne; ext r
      have hr := congrArg (fun f : Fin 4 →₀ ℕ ↦ f r) heq
      by_cases hrk : r = k
      · subst hrk; rw [hs.2, hs₀k]
      · simp [hrk] at hr; exact hr
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hs₀, hs₀k⟩) hnot
  obtain ⟨y, hy⟩ := CubeType.exists_eval_ne_zero_iff.mpr hct_ne
  let p : Polynomial K := aeval (fun r ↦ if r = k then Polynomial.X else Polynomial.C (y r)) F
  have hp_eval (t : K) : p.eval t = eval (update y k t) F := by
    have hall : ∀ P : MvPolynomial (Fin 4) K,
        Polynomial.eval t (aeval (fun r ↦ if r = k then Polynomial.X else Polynomial.C (y r)) P) =
          eval (update y k t) P := by
      intro P; induction P using MvPolynomial.induction_on with
      | C a => simp
      | add f g hf hg => simp only [map_add, Polynomial.eval_add, hf, hg]
      | mul_X f r ih =>
        simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, ih]
        by_cases hrk : r = k
        · subst hrk; simp
        · simp [hrk]
    exact hall F
  have hp_lin : p = Polynomial.C (G (update y k 0)) * Polynomial.X + Polynomial.C (MvPolynomial.eval (update y k 0) F) :=
    Polynomial.funext fun t ↦ by
      rw [hp_eval, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_C]
      have h := haff (update y k t) 0
      rw [update_self, update_idem, sub_zero] at h
      linear_combination h
  have hp_coeff : p.coeff d = eval y coeffTop := by
    dsimp only [p, coeffTop]
    conv_lhs => arg 1; rw [F.as_sum, map_sum]
    rw [Polynomial.finsetSum_coeff, map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [aeval_monomial, Polynomial.algebraMap_eq, Finsupp.prod]
    have hprod : (∏ r ∈ s.support, (if r = k then Polynomial.X else Polynomial.C (y r)) ^ s r) =
        Polynomial.C (∏ r ∈ s.support.erase k, y r ^ s r) * Polynomial.X ^ s k := by
      by_cases hk_mem : k ∈ s.support
      · rw [← Finset.mul_prod_erase s.support _ hk_mem, ite_eq_left rfl]
        have herase : (∏ r ∈ s.support.erase k,
            (if r = k then Polynomial.X else Polynomial.C (y r)) ^ s r) =
            Polynomial.C (∏ r ∈ s.support.erase k, y r ^ s r) := by
          rw [map_prod]; refine Finset.prod_congr rfl fun r hr ↦ ?_
          rw [ite_eq_right (Finset.ne_of_mem_erase hr), map_pow]
        rw [herase]; ring
      · have hsk0 : s k = 0 := by simpa [Finsupp.mem_support_iff] using hk_mem
        rw [hsk0, pow_zero, mul_one, Finset.erase_eq_of_notMem hk_mem, map_prod]
        refine Finset.prod_congr rfl fun r hr ↦ ?_
        rw [ite_eq_right (fun h : r = k ↦ hk_mem (h ▸ hr)), map_pow]
    rw [hprod, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
    by_cases hsk : s k = d
    · rw [ite_eq_left hsk.symm, ite_eq_left hsk, eval_monomial, Finsupp.prod]
      congr 1
      have hsupp_sub : (s - Finsupp.single k d).support = s.support.erase k := by
        ext r; simp only [Finsupp.mem_support_iff, Finset.mem_erase, Finsupp.tsub_apply]
        by_cases hrk : r = k
        · subst hrk; simp [hsk]
        · simp [hrk]
      rw [hsupp_sub]; refine Finset.prod_congr rfl fun r hr ↦ by simp [Finset.ne_of_mem_erase hr]
    · rw [ite_eq_right (Ne.symm hsk), ite_eq_right hsk]
  have hc0 : p.coeff d = 0 := by
    rw [hp_lin, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
      ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
  rw [hp_coeff] at hc0; exact hy hc0

private theorem eq_lagW3_of_wt3_w3 :
    ∀ v : Vertex 4, Cube.weight v = 3 → v = lagW3 (lagW3Idx v) := by decide

private theorem eq_bot4V_of_wt0_w3 :
    ∀ v : Vertex 4, Cube.weight v = 0 → v = bot4V := by decide

private theorem eq_top4V_of_wt4_w3 :
    ∀ v : Vertex 4, Cube.weight v = 4 → v = top4V := by decide

private theorem wt_ins_false_eq_w3 :
    ∀ (m : Fin 5) (v : Vertex 4),
      Cube.weight (Fin.insertNth m false v : Vertex 5) = Cube.weight v := by decide

private theorem vertex4_wt_cases_w3 :
    ∀ v : Vertex 4, v = bot4V ∨ (Cube.weight v = 1 ∨ Cube.weight v = 2) ∨
      Cube.weight v = 3 ∨ v = top4V := by decide

private theorem succAbove_castSucc_self_w3 :
    ∀ b : Fin 4, b.castSucc.succAbove b = b.succ := by decide

private theorem succAbove_succ_self_w3 :
    ∀ b : Fin 4, b.succ.succAbove b = b.castSucc := by decide

private theorem lagW3_inj_w3 : Function.Injective lagW3 := by decide

private theorem lowW3_embedEdge_eq (x : Fin 10 → K) (m : Fin 5) :
    (fun v ↦ embedEdge x (Fin.insertNth m false v)) =
      embedW3 (fun q ↦ x (insFalseW3Idx m q)) := by
  funext v
  unfold embedW3
  by_cases hv3 : Cube.weight v = 3
  · rw [ite_eq_left hv3]
    have hvl : v = lagW3 (lagW3Idx v) := eq_lagW3_of_wt3_w3 v hv3
    conv_lhs => rw [hvl]
    rw [ins_false_lagW3_eq_edgeV m (lagW3Idx v), embedEdge_apply_edgeV]
  · rw [ite_eq_right hv3]
    have hne3 : Cube.weight (Fin.insertNth m false v : Vertex 5) ≠ 3 := by
      rw [wt_ins_false_eq_w3]; exact hv3
    exact embedEdge_apply_of_wt_ne3 x hne3

private theorem lowW3_vals_w3 :
    (∀ m : Fin 5, ∀ q : Fin 4, insFalseW3Idx m q =
      match m, q with
      | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 3
      | 1, 0 => 0 | 1, 1 => 4 | 1, 2 => 5 | 1, 3 => 6
      | 2, 0 => 1 | 2, 1 => 4 | 2, 2 => 7 | 2, 3 => 8
      | 3, 0 => 2 | 3, 1 => 5 | 3, 2 => 7 | 3, 3 => 9
      | 4, 0 => 3 | 4, 1 => 6 | 4, 2 => 8 | 4, 3 => 9) := by decide

private theorem lowW3_vec_w3 (m : Fin 5) (x : Fin 10 → K) :
    (fun p : Fin 4 ↦ x (insFalseW3Idx m p)) =
      match m with
      | 0 => ![x 0, x 1, x 2, x 3]
      | 1 => ![x 0, x 4, x 5, x 6]
      | 2 => ![x 1, x 4, x 7, x 8]
      | 3 => ![x 2, x 5, x 7, x 9]
      | 4 => ![x 3, x 6, x 8, x 9] := by
  fin_cases m <;> (funext p; fin_cases p <;> simp [lowW3_vals_w3])

/-- Unified 4-slot pure-`W₃` kill for both `P2Poly` (`s = 1, c = 3`) and `P2AltPoly` (`s = -1, c = 1`). -/
private theorem restrictW3_eq_zero_of_four_slots [CharZero K]
    {F : MvPolynomial (Fin 4) K} {r : ℕ} (hr2 : 2 ≤ r) (hF_hom : F.IsHomogeneous r)
    {c s : K} (hc : c ≠ 0) (hs : s = 1 ∨ s = -1) (hcs : s = 1 → c = 3)
    (h1 : ∀ y₀ y₁ y₂ y₃ z t : K,
      c * t * (eval ![y₀, y₁, y₂, y₃] F - eval ![y₀, z, y₂, y₃] F) +
        (y₁ - z) * (eval ![y₂, y₂, t, t] F + s * eval ![y₃, y₃, t, t] F) = 0)
    (h2 : ∀ y₀ y₁ y₂ y₃ z t : K,
      s * c * t * (eval ![y₀, y₁, y₂, y₃] F - eval ![z, y₁, y₂, y₃] F) +
        (y₀ - z) * (eval ![t, y₂, y₂, t] F + s * eval ![t, y₃, y₃, t] F) = 0)
    (h3 : ∀ y₀ y₁ y₂ y₃ z t : K,
      c * t * (eval ![y₀, y₁, y₂, y₃] F - eval ![y₀, y₁, y₂, z] F) +
        (y₃ - z) * (eval ![t, y₀, y₀, t] F + s * eval ![t, y₁, y₁, t] F) = 0)
    (h4 : ∀ y₀ y₁ y₂ y₃ z t : K,
      s * c * t * (eval ![y₀, y₁, y₂, y₃] F - eval ![y₀, y₁, z, y₃] F) +
        (y₂ - z) * (eval ![t, t, y₀, y₀] F + s * eval ![t, t, y₁, y₁] F) = 0) :
    F = 0 := by
  have hs_ne : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  -- Multiaffinity in all 4 variables via `t = 1`!
  have hdeg1 : F.degreeOf 1 ≤ 1 := by
    refine degreeOf_le_one_of_affine_w3 (k := 1)
      (G := fun y ↦ -(eval ![y 2, y 2, 1, 1] F + s * eval ![y 3, y 3, 1, 1] F) / c) fun y z ↦ ?_
    have h := h1 (y 0) (y 1) (y 2) (y 3) z 1
    have hy : ![y 0, y 1, y 2, y 3] = y := by funext k; fin_cases k <;> rfl
    have huz : ![y 0, z, y 2, y 3] = update y 1 z := by funext k; fin_cases k <;> simp
    rw [hy, huz, mul_one] at h
    simp only [update_of_ne (by decide : (2 : Fin 4) ≠ 1), update_of_ne (by decide : (3 : Fin 4) ≠ 1)]
    field_simp [hc]; linear_combination h
  have hdeg0 : F.degreeOf 0 ≤ 1 := by
    refine degreeOf_le_one_of_affine_w3 (k := 0)
      (G := fun y ↦ -(eval ![1, y 2, y 2, 1] F + s * eval ![1, y 3, y 3, 1] F) / (s * c)) fun y z ↦ ?_
    have h := h2 (y 0) (y 1) (y 2) (y 3) z 1
    have hy : ![y 0, y 1, y 2, y 3] = y := by funext k; fin_cases k <;> rfl
    have huz : ![z, y 1, y 2, y 3] = update y 0 z := by funext k; fin_cases k <;> simp
    rw [hy, huz, mul_one] at h
    simp only [update_of_ne (by decide : (2 : Fin 4) ≠ 0), update_of_ne (by decide : (3 : Fin 4) ≠ 0)]
    field_simp [hs_ne, hc]; linear_combination h
  have hdeg3 : F.degreeOf 3 ≤ 1 := by
    refine degreeOf_le_one_of_affine_w3 (k := 3)
      (G := fun y ↦ -(eval ![1, y 0, y 0, 1] F + s * eval ![1, y 1, y 1, 1] F) / c) fun y z ↦ ?_
    have h := h3 (y 0) (y 1) (y 2) (y 3) z 1
    have hy : ![y 0, y 1, y 2, y 3] = y := by funext k; fin_cases k <;> rfl
    have huz : ![y 0, y 1, y 2, z] = update y 3 z := by funext k; fin_cases k <;> simp
    rw [hy, huz, mul_one] at h
    simp only [update_of_ne (by decide : (0 : Fin 4) ≠ 3), update_of_ne (by decide : (1 : Fin 4) ≠ 3)]
    field_simp [hc]; linear_combination h
  have hdeg2 : F.degreeOf 2 ≤ 1 := by
    refine degreeOf_le_one_of_affine_w3 (k := 2)
      (G := fun y ↦ -(eval ![1, 1, y 0, y 0] F + s * eval ![1, 1, y 1, y 1] F) / (s * c)) fun y z ↦ ?_
    have h := h4 (y 0) (y 1) (y 2) (y 3) z 1
    have hy : ![y 0, y 1, y 2, y 3] = y := by funext k; fin_cases k <;> rfl
    have huz : ![y 0, y 1, z, y 3] = update y 2 z := by funext k; fin_cases k <;> simp
    rw [hy, huz, mul_one] at h
    simp only [update_of_ne (by decide : (0 : Fin 4) ≠ 2), update_of_ne (by decide : (1 : Fin 4) ≠ 2)]
    field_simp [hs_ne, hc]; linear_combination h
  have hMA (k : Fin 4) : F.degreeOf k ≤ 1 := by fin_cases k <;> assumption
  -- Mixed second differences kill `{0, 1}` and `{2, 3}` in every monomial!
  have h01_zero : pderiv 0 (pderiv 1 F) = 0 := by
    refine MvPolynomial.funext fun y ↦ ?_
    rw [map_zero]
    have hdiff (a : K) : eval ![a, 1, y 2, y 3] F - eval ![a, 0, y 2, y 3] F =
        eval ![a, 0, y 2, y 3] (pderiv 1 F) := by
      have h' := eval_update_of_degreeOf_le_one hdeg1 ![a, 0, y 2, y 3] 1
      have hu1 : update (![a, 0, y 2, y 3] : Fin 4 → K) 1 1 = ![a, 1, y 2, y 3] := by funext k; fin_cases k <;> simp
      have hu0 : update (![a, 0, y 2, y 3] : Fin 4 → K) 1 0 = ![a, 0, y 2, y 3] := by funext k; fin_cases k <;> simp
      rw [hu1, hu0] at h'; linear_combination h'
    have h1a := h1 1 1 (y 2) (y 3) 0 1
    have h10 := h1 0 1 (y 2) (y 3) 0 1
    have heq1 : eval ![1, 0, y 2, y 3] (pderiv 1 F) = eval ![0, 0, y 2, y 3] (pderiv 1 F) := by
      have : c * (eval ![1, 0, y 2, y 3] (pderiv 1 F) - eval ![0, 0, y 2, y 3] (pderiv 1 F)) = 0 := by
        rw [← hdiff 1, ← hdiff 0]; linear_combination h1a - h10
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc)
    have hp1_deg0 : (pderiv 1 F).degreeOf 0 ≤ 1 := by
      rw [degreeOf_le_iff]; intro m hm
      rw [mem_support_iff, MvPolynomial.coeff_pderiv] at hm
      have hne : F.coeff (m + Finsupp.single 1 1) ≠ 0 := fun h0 ↦ hm (by simp [h0])
      exact (le_add_of_nonneg_right (Nat.zero_le _)).trans ((monomial_le_degreeOf 0 (mem_support_iff.mpr hne)).trans hdeg0)
    have hstep := eval_update_of_degreeOf_le_one hp1_deg0 ![0, 0, y 2, y 3] 1
    have hu1 : update (![0, 0, y 2, y 3] : Fin 4 → K) 0 1 = ![1, 0, y 2, y 3] := by funext k; fin_cases k <;> simp
    have hu0 : update (![0, 0, y 2, y 3] : Fin 4 → K) 0 0 = ![0, 0, y 2, y 3] := by funext k; fin_cases k <;> simp
    rw [hu1, hu0, heq1] at hstep
    have h0_eval : eval ![0, 0, y 2, y 3] (pderiv 0 (pderiv 1 F)) = 0 := by linear_combination -hstep
    have hdep : eval y (pderiv 0 (pderiv 1 F)) = eval ![0, 0, y 2, y 3] (pderiv 0 (pderiv 1 F)) := by
      have hd0 : (pderiv 0 (pderiv 1 F)).degreeOf 0 = 0 := by
        apply Nat.eq_zero_of_le_zero; rw [degreeOf_le_iff]; intro m hm
        rw [mem_support_iff, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv] at hm
        have hne : F.coeff (m + Finsupp.single 0 1 + Finsupp.single 1 1) ≠ 0 := fun h0 ↦ hm (by simp [h0])
        have hle := (monomial_le_degreeOf 0 (mem_support_iff.mpr hne)).trans hdeg0
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 4) ≠ 1)] at hle; omega
      have hd1 : (pderiv 0 (pderiv 1 F)).degreeOf 1 = 0 := by
        apply Nat.eq_zero_of_le_zero; rw [degreeOf_le_iff]; intro m hm
        rw [mem_support_iff, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv] at hm
        have hne : F.coeff (m + Finsupp.single 0 1 + Finsupp.single 1 1) ≠ 0 := fun h0 ↦ hm (by simp [h0])
        have hle := (monomial_le_degreeOf 1 (mem_support_iff.mpr hne)).trans hdeg1
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (1 : Fin 4) ≠ 0)] at hle; omega
      rw [(pderiv 0 (pderiv 1 F)).as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [eval_monomial, eval_monomial]; congr 1
      refine Finsupp.prod_congr fun v hv ↦ ?_
      have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
      fin_cases v
      · change 0 < m 0 at hpos; have := (monomial_le_degreeOf 0 hm).trans_eq hd0; omega
      · change 0 < m 1 at hpos; have := (monomial_le_degreeOf 1 hm).trans_eq hd1; omega
      · rfl
      · rfl
    rw [hdep, h0_eval]
  have h23_zero : pderiv 2 (pderiv 3 F) = 0 := by
    refine MvPolynomial.funext fun y ↦ ?_
    rw [map_zero]
    have hdiff (a : K) : eval ![y 0, y 1, a, 1] F - eval ![y 0, y 1, a, 0] F =
        eval ![y 0, y 1, a, 0] (pderiv 3 F) := by
      have h' := eval_update_of_degreeOf_le_one hdeg3 ![y 0, y 1, a, 0] 1
      have hu1 : update (![y 0, y 1, a, 0] : Fin 4 → K) 3 1 = ![y 0, y 1, a, 1] := by funext k; fin_cases k <;> simp
      have hu0 : update (![y 0, y 1, a, 0] : Fin 4 → K) 3 0 = ![y 0, y 1, a, 0] := by funext k; fin_cases k <;> simp
      rw [hu1, hu0] at h'; linear_combination h'
    have h3a := h3 (y 0) (y 1) 1 1 0 1
    have h30 := h3 (y 0) (y 1) 0 1 0 1
    have heq3 : eval ![y 0, y 1, 1, 0] (pderiv 3 F) = eval ![y 0, y 1, 0, 0] (pderiv 3 F) := by
      have : c * (eval ![y 0, y 1, 1, 0] (pderiv 3 F) - eval ![y 0, y 1, 0, 0] (pderiv 3 F)) = 0 := by
        rw [← hdiff 1, ← hdiff 0]; linear_combination h3a - h30
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc)
    have hp3_deg2 : (pderiv 3 F).degreeOf 2 ≤ 1 := by
      rw [degreeOf_le_iff]; intro m hm
      rw [mem_support_iff, MvPolynomial.coeff_pderiv] at hm
      have hne : F.coeff (m + Finsupp.single 3 1) ≠ 0 := fun h0 ↦ hm (by simp [h0])
      exact (le_add_of_nonneg_right (Nat.zero_le _)).trans ((monomial_le_degreeOf 2 (mem_support_iff.mpr hne)).trans hdeg2)
    have hstep := eval_update_of_degreeOf_le_one hp3_deg2 ![y 0, y 1, 0, 0] 1
    have hu1 : update (![y 0, y 1, 0, 0] : Fin 4 → K) 2 1 = ![y 0, y 1, 1, 0] := by funext k; fin_cases k <;> simp
    have hu0 : update (![y 0, y 1, 0, 0] : Fin 4 → K) 2 0 = ![y 0, y 1, 0, 0] := by funext k; fin_cases k <;> simp
    rw [hu1, hu0, heq3] at hstep
    have h0_eval : eval ![y 0, y 1, 0, 0] (pderiv 2 (pderiv 3 F)) = 0 := by linear_combination -hstep
    have hdep : eval y (pderiv 2 (pderiv 3 F)) = eval ![y 0, y 1, 0, 0] (pderiv 2 (pderiv 3 F)) := by
      have hd2 : (pderiv 2 (pderiv 3 F)).degreeOf 2 = 0 := by
        apply Nat.eq_zero_of_le_zero; rw [degreeOf_le_iff]; intro m hm
        rw [mem_support_iff, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv] at hm
        have hne : F.coeff (m + Finsupp.single 2 1 + Finsupp.single 3 1) ≠ 0 := fun h0 ↦ hm (by simp [h0])
        have hle := (monomial_le_degreeOf 2 (mem_support_iff.mpr hne)).trans hdeg2
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (2 : Fin 4) ≠ 3)] at hle; omega
      have hd3 : (pderiv 2 (pderiv 3 F)).degreeOf 3 = 0 := by
        apply Nat.eq_zero_of_le_zero; rw [degreeOf_le_iff]; intro m hm
        rw [mem_support_iff, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv] at hm
        have hne : F.coeff (m + Finsupp.single 2 1 + Finsupp.single 3 1) ≠ 0 := fun h0 ↦ hm (by simp [h0])
        have hle := (monomial_le_degreeOf 3 (mem_support_iff.mpr hne)).trans hdeg3
        simp only [Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (3 : Fin 4) ≠ 2)] at hle; omega
      rw [(pderiv 2 (pderiv 3 F)).as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [eval_monomial, eval_monomial]; congr 1
      refine Finsupp.prod_congr fun v hv ↦ ?_
      have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
      fin_cases v
      · rfl
      · rfl
      · change 0 < m 2 at hpos; have := (monomial_le_degreeOf 2 hm).trans_eq hd2; omega
      · change 0 < m 3 at hpos; have := (monomial_le_degreeOf 3 hm).trans_eq hd3; omega
    rw [hdep, h0_eval]
  -- Every `m ∈ F.support` has `m 0 + m 1 ≤ 1` and `m 2 + m 3 ≤ 1`, hence `r = m.sum ≤ 2`!
  have hsupp_bound (m : Fin 4 →₀ ℕ) (hm : m ∈ F.support) :
      m 0 + m 1 ≤ 1 ∧ m 2 + m 3 ≤ 1 := by
    have hm0 := (monomial_le_degreeOf 0 hm).trans hdeg0
    have hm1 := (monomial_le_degreeOf 1 hm).trans hdeg1
    have hm2 := (monomial_le_degreeOf 2 hm).trans hdeg2
    have hm3 := (monomial_le_degreeOf 3 hm).trans hdeg3
    constructor
    · by_contra hgt
      have h01 : m 0 = 1 ∧ m 1 = 1 := by omega
      let t : Fin 4 →₀ ℕ := m - Finsupp.single 0 1 - Finsupp.single 1 1
      have hc := congrArg (fun P : MvPolynomial (Fin 4) K ↦ P.coeff t) h01_zero
      rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv] at hc
      have hadd : t + Finsupp.single (0 : Fin 4) (1 : ℕ) + Finsupp.single (1 : Fin 4) (1 : ℕ) = m := by
        ext k; dsimp only [t]; fin_cases k <;> simp [h01.1, h01.2]
      have ht0 : t 0 = 0 := by dsimp only [t]; simp [h01.1]
      have ht1 : (t + Finsupp.single (0 : Fin 4) (1 : ℕ)) 1 = 0 := by dsimp only [t]; simp [h01.2]
      rw [hadd] at hc
      change F.coeff m * ((((t + Finsupp.single (0 : Fin 4) (1 : ℕ)) 1 : ℕ) : K) + 1) *
        (((t 0 : ℕ) : K) + 1) = 0 at hc
      rw [ht0, ht1, Nat.cast_zero, zero_add, mul_one, mul_one] at hc
      exact mem_support_iff.mp hm hc
    · by_contra hgt
      have h23 : m 2 = 1 ∧ m 3 = 1 := by omega
      let t : Fin 4 →₀ ℕ := m - Finsupp.single 2 1 - Finsupp.single 3 1
      have hc := congrArg (fun P : MvPolynomial (Fin 4) K ↦ P.coeff t) h23_zero
      rw [AddMonoidAlgebra.coeff_zero, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv] at hc
      have hadd : t + Finsupp.single (2 : Fin 4) (1 : ℕ) + Finsupp.single (3 : Fin 4) (1 : ℕ) = m := by
        ext k; dsimp only [t]; fin_cases k <;> simp [h23.1, h23.2]
      have ht2 : t 2 = 0 := by dsimp only [t]; simp [h23.1]
      have ht3 : (t + Finsupp.single (2 : Fin 4) (1 : ℕ)) 3 = 0 := by dsimp only [t]; simp [h23.2]
      rw [hadd] at hc
      change F.coeff m * ((((t + Finsupp.single (2 : Fin 4) (1 : ℕ)) 3 : ℕ) : K) + 1) *
        (((t 2 : ℕ) : K) + 1) = 0 at hc
      rw [ht2, ht3, Nat.cast_zero, zero_add, mul_one, mul_one] at hc
      exact mem_support_iff.mp hm hc
  by_cases hF_ne : F = 0
  · exact hF_ne
  obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hF_ne
  have hm₀_sum : m₀ 0 + m₀ 1 + m₀ 2 + m₀ 3 = r := by
    have hsum := hF_hom (mem_support_iff.mp hm₀)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_four] at hsum
    simp only [Pi.one_apply, smul_eq_mul, one_mul] at hsum; omega
  have hr_eq2 : r = 2 := by have hb := hsupp_bound m₀ hm₀; omega
  -- Hence `F = a02 X0 X2 + a03 X0 X3 + a12 X1 X2 + a13 X1 X3`!
  set a02 := F.coeff (Finsupp.single 0 1 + Finsupp.single 2 1)
  set a03 := F.coeff (Finsupp.single 0 1 + Finsupp.single 3 1)
  set a12 := F.coeff (Finsupp.single 1 1 + Finsupp.single 2 1)
  set a13 := F.coeff (Finsupp.single 1 1 + Finsupp.single 3 1)
  have hF_ev (y₀ y₁ y₂ y₃ : K) :
      eval ![y₀, y₁, y₂, y₃] F = a02 * y₀ * y₂ + a03 * y₀ * y₃ + a12 * y₁ * y₂ + a13 * y₁ * y₃ := by
    have hsub : F.support ⊆
        {Finsupp.single 0 1 + Finsupp.single 2 1, Finsupp.single 0 1 + Finsupp.single 3 1,
         Finsupp.single 1 1 + Finsupp.single 2 1, Finsupp.single 1 1 + Finsupp.single 3 1} := by
      intro m hm
      have hb := hsupp_bound m hm
      have hsum : m 0 + m 1 + m 2 + m 3 = 2 := by
        have hs' := hF_hom (mem_support_iff.mp hm)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_four] at hs'
        simp only [Pi.one_apply, smul_eq_mul, one_mul] at hs'; omega
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have h01 : (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by omega
      have h23 : (m 2 = 1 ∧ m 3 = 0) ∨ (m 2 = 0 ∧ m 3 = 1) := by omega
      rcases h01 with ⟨h0', h1'⟩ | ⟨h0', h1'⟩ <;> rcases h23 with ⟨h2', h3'⟩ | ⟨h2', h3'⟩
      · left; ext k; fin_cases k <;> simp [h0', h1', h2', h3']
      · right; left; ext k; fin_cases k <;> simp [h0', h1', h2', h3']
      · right; right; left; ext k; fin_cases k <;> simp [h0', h1', h2', h3']
      · right; right; right; ext k; fin_cases k <;> simp [h0', h1', h2', h3']
    rw [F.as_sum, map_sum]
    rw [Finset.sum_subset hsub (fun m _ hm ↦ by rw [notMem_support_iff.mp hm, map_zero, map_zero])]
    have hd1 : (Finsupp.single (0 : Fin 4) 1 + Finsupp.single 2 1) ∉
        ({Finsupp.single 0 1 + Finsupp.single 3 1, Finsupp.single 1 1 + Finsupp.single 2 1,
          Finsupp.single 1 1 + Finsupp.single 3 1} : Finset (Fin 4 →₀ ℕ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 2) h; simp at this
      · have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) h; simp at this
      · have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) h; simp at this
    have hd2 : (Finsupp.single (0 : Fin 4) 1 + Finsupp.single 3 1) ∉
        ({Finsupp.single 1 1 + Finsupp.single 2 1, Finsupp.single 1 1 + Finsupp.single 3 1} :
          Finset (Fin 4 →₀ ℕ)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) h; simp at this
      · have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) h; simp at this
    have hd3 : (Finsupp.single (1 : Fin 4) 1 + Finsupp.single 2 1) ∉
        ({Finsupp.single 1 1 + Finsupp.single 3 1} : Finset (Fin 4 →₀ ℕ)) := by
      simp only [Finset.mem_singleton]; intro h
      have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 2) h; simp at this
    rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3, Finset.sum_singleton]
    have hmon (i j : Fin 4) (v : Fin 4 → K) (a : K) :
        eval v (monomial (Finsupp.single i 1 + Finsupp.single j 1) a) = a * v i * v j := by
      rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_four]
      fin_cases i <;> fin_cases j <;> (simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue]; norm_num; ring)
    rw [hmon 0 2, hmon 0 3, hmon 1 2, hmon 1 3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]; ring
  have e1 := h1 0 1 1 0 0 1; simp only [hF_ev] at e1
  have e2 := h1 0 1 0 1 0 1; simp only [hF_ev] at e2
  have e3 := h2 1 0 1 0 0 1; simp only [hF_ev] at e3
  have e4 := h2 1 0 0 1 0 1; simp only [hF_ev] at e4
  have hall0 : a02 = 0 ∧ a03 = 0 ∧ a12 = 0 ∧ a13 = 0 := by
    rcases hs with rfl | rfl
    · have hc3 : c = 3 := hcs rfl
      rw [hc3] at e1 e2 e3 e4
      have hS : (26 : K) * (a02 + a03 + a12 + a13) = 0 := by
        linear_combination 4 * e1 + 4 * e2 + 4 * e3 + 2 * e4
      have hS0 : a02 + a03 + a12 + a13 = 0 := (mul_eq_zero.mp hS).resolve_left (by norm_num)
      have ha03 : a03 = 0 := by
        have : (4 : K) * a03 = 0 := by linear_combination e4 - hS0
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      have ha12 : a12 = 0 := by
        have : (3 : K) * a12 = 0 := by linear_combination e1 - hS0
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      have ha13 : a13 = 0 := by
        have : (3 : K) * a13 = 0 := by linear_combination e2 - hS0
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      have ha02 : a02 = 0 := by
        have : (3 : K) * a02 = 0 := by linear_combination e3 - hS0 - ha03
        exact (mul_eq_zero.mp this).resolve_left (by norm_num)
      exact ⟨ha02, ha03, ha12, ha13⟩
    · have e5 := h3 1 0 0 1 0 0; simp only [hF_ev] at e5
      have e6 := h3 0 1 0 1 0 1; simp only [hF_ev] at e6
      have ha12 : a12 = 0 := by linear_combination e5
      have hS0 : a02 + a03 + a12 + a13 = 0 := by linear_combination e1 - c * ha12
      have ha13 : a13 = 0 := by
        have : c * a13 = 0 := by linear_combination e2 + hS0
        exact (mul_eq_zero.mp this).resolve_left hc
      have ha03 : a03 = 0 := by linear_combination e6 - c * ha13 + hS0
      have ha02 : a02 = 0 := by
        have : c * a02 = 0 := by linear_combination -e3 + hS0 - ha03
        exact (mul_eq_zero.mp this).resolve_left hc
      exact ⟨ha02, ha03, ha12, ha13⟩
  refine MvPolynomial.funext fun y ↦ ?_
  have hy : y = ![y 0, y 1, y 2, y 3] := by funext k; fin_cases k <;> rfl
  rw [map_zero, hy, hF_ev, hall0.1, hall0.2.1, hall0.2.2.1, hall0.2.2.2]; ring

/-- Pure-`W₃` kill for `P2Poly / P1Poly` and `P2AltPoly / P1Poly`: if for every `k : Fin 4`
there exists a nonzero polynomial `Q_k(y, z)` killing `F(y) - F(update y k z)`, then `F = 0`! -/
private theorem restrictW3_eq_zero_of_four_indep [Infinite K]
    {F : MvPolynomial (Fin 4) K} {r : ℕ} (hr1 : 1 ≤ r) (hF_hom : F.IsHomogeneous r)
    (h0 : ∀ y₀ y₁ y₂ y₃ z : K, eval ![y₀, y₁, y₂, y₃] F = eval ![z, y₁, y₂, y₃] F)
    (h1 : ∀ y₀ y₁ y₂ y₃ z : K, eval ![y₀, y₁, y₂, y₃] F = eval ![y₀, z, y₂, y₃] F)
    (h2 : ∀ y₀ y₁ y₂ y₃ z : K, eval ![y₀, y₁, y₂, y₃] F = eval ![y₀, y₁, z, y₃] F)
    (h3 : ∀ y₀ y₁ y₂ y₃ z : K, eval ![y₀, y₁, y₂, y₃] F = eval ![y₀, y₁, y₂, z] F) :
    F = 0 := by
  have hF0 : eval 0 F = 0 := eval_zero_of_isHomogeneous_pos_w3 hr1 hF_hom
  refine MvPolynomial.funext fun y ↦ ?_
  have hy : y = ![y 0, y 1, y 2, y 3] := by funext k; fin_cases k <;> rfl
  have hz : (0 : Fin 4 → K) = ![0, 0, 0, 0] := by funext k; fin_cases k <;> rfl
  rw [map_zero, hy, h0 (y 0) (y 1) (y 2) (y 3) 0, h1 0 (y 1) (y 2) (y 3) 0,
    h2 0 0 (y 2) (y 3) 0, h3 0 0 0 (y 3) 0, ← hz, hF0]

private theorem poly_indep_of_quad_mul_w3 [Infinite K]
    {F : MvPolynomial (Fin 4) K} {k : Fin 4}
    {P : MvPolynomial (Fin 5) K} (hP_ne : P ≠ 0)
    (hmul : ∀ (y : Fin 4 → K) (z : K),
      eval ![y 0, y 1, y 2, y 3, z] P * (eval y F - eval (update y k z) F) = 0) :
    ∀ y₀ y₁ y₂ y₃ z : K,
      eval ![y₀, y₁, y₂, y₃] F = eval (update ![y₀, y₁, y₂, y₃] k z) F := by
  let F1 : MvPolynomial (Fin 5) K := rename Fin.castSucc F
  let F2 : MvPolynomial (Fin 5) K :=
    aeval (fun r : Fin 4 ↦ if r = k then (X 4 : MvPolynomial (Fin 5) K) else X r.castSucc) F
  have hprod0 : P * (F1 - F2) = 0 := by
    refine MvPolynomial.funext fun v ↦ ?_
    rw [map_zero, map_mul, map_sub]
    let y : Fin 4 → K := ![v 0, v 1, v 2, v 3]
    have hv : ![y 0, y 1, y 2, y 3, v 4] = v := by funext r; fin_cases r <;> rfl
    have hF1 : eval v F1 = eval y F := by
      dsimp only [F1]; rw [eval_rename]
      have hc : (v ∘ Fin.castSucc) = y := funext fun r ↦ by fin_cases r <;> rfl
      rw [hc]
    have hF2 : eval v F2 = eval (update y k (v 4)) F := by
      dsimp only [F2]
      have hall : ∀ G : MvPolynomial (Fin 4) K,
          eval v (aeval (fun r : Fin 4 ↦ if r = k then (X 4 : MvPolynomial (Fin 5) K) else X r.castSucc) G) =
            eval (update y k (v 4)) G := by
        intro G; induction G using MvPolynomial.induction_on with
        | C a => simp
        | add a b ha hb => simp only [map_add, ha, hb]
        | mul_X a r ih =>
          simp only [map_mul, aeval_X, eval_X, ih]
          by_cases hrk : r = k
          · subst hrk; simp
          · rw [ite_eq_right hrk, eval_X, update_of_ne hrk]; fin_cases r <;> rfl
      exact hall F
    rw [hF1, hF2, ← hv]; exact hmul y (v 4)
  have hsub0 : F1 - F2 = 0 := (mul_eq_zero.mp hprod0).resolve_left hP_ne
  intro y₀ y₁ y₂ y₃ z
  have h := congrArg (MvPolynomial.eval ![y₀, y₁, y₂, y₃, z]) hsub0
  rw [map_sub, map_zero] at h
  have hF1 : eval ![y₀, y₁, y₂, y₃, z] F1 = eval ![y₀, y₁, y₂, y₃] F := by
    dsimp only [F1]; rw [eval_rename]
    have hc : ((![y₀, y₁, y₂, y₃, z] : Fin 5 → K) ∘ Fin.castSucc) = ![y₀, y₁, y₂, y₃] :=
      funext fun r ↦ by fin_cases r <;> rfl
    rw [hc]
  have hF2 : eval ![y₀, y₁, y₂, y₃, z] F2 = eval (update ![y₀, y₁, y₂, y₃] k z) F := by
    dsimp only [F2]
    have hall : ∀ G : MvPolynomial (Fin 4) K,
        eval ![y₀, y₁, y₂, y₃, z] (aeval (fun r : Fin 4 ↦ if r = k then (X 4 : MvPolynomial (Fin 5) K) else X r.castSucc) G) =
          eval (update ![y₀, y₁, y₂, y₃] k z) G := by
      intro G; induction G using MvPolynomial.induction_on with
      | C a => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | mul_X a r ih =>
        simp only [map_mul, aeval_X, eval_X, ih]
        by_cases hrk : r = k
        · subst hrk; simp
        · rw [ite_eq_right hrk, eval_X, update_of_ne hrk]; fin_cases r <;> rfl
    exact hall F
  rw [hF1, hF2] at h; exact sub_eq_zero.mp h

private theorem dr_van3_of_restrictW3_eq_zero {Dr : MvPolynomial (Vertex 4) K}
    (hDr_bot : Dr.degreeOf bot4V = 0) (hDr_top : Dr.degreeOf top4V = 0)
    (hres : restrictW3 Dr = 0) :
    ∀ y : Vertex 4 → K, (∀ v : Vertex 4, Cube.weight v = 1 ∨ Cube.weight v = 2 → y v = 0) →
      eval y Dr = 0 := by
  intro y hy
  let y3 : Fin 4 → K := fun q ↦ y (lagW3 q)
  have hcongr : eval y Dr = eval (embedW3 y3) Dr := by
    rw [Dr.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [eval_monomial, eval_monomial]; congr 1
    refine Finsupp.prod_congr fun v hv ↦ ?_
    have hpos : 0 < s v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
    have hle := Cube.CountingCompletion.weight_le v
    rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
        Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with h | h | h | h | h
    · have hvb : v = bot4V := eq_bot4V_of_wt0_w3 v h
      subst hvb; have := (monomial_le_degreeOf bot4V hs).trans_eq hDr_bot; omega
    · rw [hy v (Or.inl h)]; simp [embedW3, h]
    · rw [hy v (Or.inr h)]; simp [embedW3, h]
    · have hvl : v = lagW3 (lagW3Idx v) := eq_lagW3_of_wt3_w3 v h
      simp only [embedW3, h, ↓reduceIte, y3, ← hvl]
    · have hvt : v = top4V := eq_top4V_of_wt4_w3 v h
      subst hvt; have := (monomial_le_degreeOf top4V hs).trans_eq hDr_top; omega
  rw [hcongr, ← eval_restrictW3, hres, map_zero]

/-- **Unconditional `Dr` Kill for `P2Poly` (`g 0 = g 1 = g 2 = g 3 = g₀ ≠ 0`, ZERO `hDr_van3`!):** -/
theorem false_of_dr_P2_uncond [CharZero K] {g : Fin 4 → K} {g₀ : K} (hg₀ : g₀ ≠ 0)
    (hg_eq : ∀ q : Fin 4, g q = g₀)
    {Dr : MvPolynomial (Vertex 4) K} {r : ℕ} (hr2 : 2 ≤ r)
    (hDr_ne : Dr ≠ 0) (hDr_hom : Dr.IsHomogeneous r)
    (hDr_bot : Dr.degreeOf bot4V = 0) (hDr_top : Dr.degreeOf top4V = 0)
    (hDr_id : ∀ (i j : Fin 5) (η : Vertex 5 → K),
      ∑ q : Fin 4, eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P2Poly g₀)) *
          eval (fun v ↦ η (Fin.insertNth (i.succAbove q) false v)) Dr =
        ∑ q : Fin 4, eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P2Poly g₀)) *
          eval (fun v ↦ η (Fin.insertNth (j.succAbove q) false v)) Dr) :
    False := by
  have hdP2 (q : Fin 4) (w : Fin 10 → K) :
      eval w (pderiv ⟨q.1 + 6, by omega⟩ (P2Poly g₀)) = match q with
        | 0 => -(g₀ * (w 3 + w 4 + w 5))
        | 1 => -(g₀ * (w 1 + w 2 + w 5))
        | 2 => -(g₀ * (w 0 + w 2 + w 4))
        | 3 => -(g₀ * (w 0 + w 1 + w 3)) := by
    fin_cases q <;> · dsimp only [P2Poly]; simp [Derivation.leibniz, pderiv_X]; try ring
  have hstep (i j : Fin 5) (x : Fin 10 → K) :
      ∑ q : Fin 4, eval (A10Mat g i x) (pderiv ⟨q.1 + 6, by omega⟩ (P2Poly g₀)) *
          eval (fun p ↦ x (insFalseW3Idx (i.succAbove q) p)) (restrictW3 Dr) =
        ∑ q : Fin 4, eval (A10Mat g j x) (pderiv ⟨q.1 + 6, by omega⟩ (P2Poly g₀)) *
          eval (fun p ↦ x (insFalseW3Idx (j.succAbove q) p)) (restrictW3 Dr) := by
    have h := hDr_id i j (embedEdge x)
    have hfun : (fun k : Fin 10 ↦ embedEdge x (edgeV k)) = x := funext (embedEdge_apply_edgeV x)
    rw [hfun] at h
    simpa only [lowW3_embedEdge_eq, eval_restrictW3] using h
  have hres0 : restrictW3 Dr = 0 := by
    refine restrictW3_eq_zero_of_four_slots hr2 (restrictW3_isHomogeneous hDr_hom)
      (c := 3) (s := 1) (by norm_num) (Or.inl rfl) (fun _ ↦ rfl) ?_ ?_ ?_ ?_
    · intro y₀ y₁ y₂ y₃ z t
      have h := hstep 0 1 ![y₀, y₁, y₂, y₃, z, y₂, y₃, t, t, t]
      simp only [Fin.sum_univ_four, hdP2, A10Mat,
        show (0 : Fin 5).succAbove 0 = 1 by decide, show (0 : Fin 5).succAbove 1 = 2 by decide,
        show (0 : Fin 5).succAbove 2 = 3 by decide, show (0 : Fin 5).succAbove 3 = 4 by decide,
        show (1 : Fin 5).succAbove 0 = 0 by decide, show (1 : Fin 5).succAbove 1 = 2 by decide,
        show (1 : Fin 5).succAbove 2 = 3 by decide, show (1 : Fin 5).succAbove 3 = 4 by decide,
        lowW3_vec_w3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at h
      have h' : g₀ * (3 * t * (eval ![y₀, y₁, y₂, y₃] (restrictW3 Dr) - eval ![y₀, z, y₂, y₃] (restrictW3 Dr)) +
          (y₁ - z) * (eval ![y₂, y₂, t, t] (restrictW3 Dr) + 1 * eval ![y₃, y₃, t, t] (restrictW3 Dr))) = 0 := by
        linear_combination h
      exact (mul_eq_zero.mp h').resolve_left hg₀
    · intro y₀ y₁ y₂ y₃ z t
      have h := hstep 1 2 ![y₀, z, t, t, y₁, y₂, y₃, y₂, y₃, t]
      simp only [Fin.sum_univ_four, hdP2, A10Mat,
        show (1 : Fin 5).succAbove 0 = 0 by decide, show (1 : Fin 5).succAbove 1 = 2 by decide,
        show (1 : Fin 5).succAbove 2 = 3 by decide, show (1 : Fin 5).succAbove 3 = 4 by decide,
        show (2 : Fin 5).succAbove 0 = 0 by decide, show (2 : Fin 5).succAbove 1 = 1 by decide,
        show (2 : Fin 5).succAbove 2 = 3 by decide, show (2 : Fin 5).succAbove 3 = 4 by decide,
        lowW3_vec_w3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at h
      have h' : g₀ * (1 * 3 * t * (eval ![y₀, y₁, y₂, y₃] (restrictW3 Dr) - eval ![z, y₁, y₂, y₃] (restrictW3 Dr)) +
          (y₀ - z) * (eval ![t, y₂, y₂, t] (restrictW3 Dr) + 1 * eval ![t, y₃, y₃, t] (restrictW3 Dr))) = 0 := by
        linear_combination h
      exact (mul_eq_zero.mp h').resolve_left hg₀
    · intro y₀ y₁ y₂ y₃ z t
      have h := hstep 2 3 ![t, y₀, y₀, t, y₁, y₁, t, y₂, y₃, z]
      simp only [Fin.sum_univ_four, hdP2, A10Mat,
        show (2 : Fin 5).succAbove 0 = 0 by decide, show (2 : Fin 5).succAbove 1 = 1 by decide,
        show (2 : Fin 5).succAbove 2 = 3 by decide, show (2 : Fin 5).succAbove 3 = 4 by decide,
        show (3 : Fin 5).succAbove 0 = 0 by decide, show (3 : Fin 5).succAbove 1 = 1 by decide,
        show (3 : Fin 5).succAbove 2 = 2 by decide, show (3 : Fin 5).succAbove 3 = 4 by decide,
        lowW3_vec_w3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at h
      have h' : g₀ * (3 * t * (eval ![y₀, y₁, y₂, y₃] (restrictW3 Dr) - eval ![y₀, y₁, y₂, z] (restrictW3 Dr)) +
          (y₃ - z) * (eval ![t, y₀, y₀, t] (restrictW3 Dr) + 1 * eval ![t, y₁, y₁, t] (restrictW3 Dr))) = 0 := by
        linear_combination h
      exact (mul_eq_zero.mp h').resolve_left hg₀
    · intro y₀ y₁ y₂ y₃ z t
      have h := hstep 3 4 ![t, t, y₀, y₀, t, y₁, y₁, y₂, z, y₃]
      simp only [Fin.sum_univ_four, hdP2, A10Mat,
        show (3 : Fin 5).succAbove 0 = 0 by decide, show (3 : Fin 5).succAbove 1 = 1 by decide,
        show (3 : Fin 5).succAbove 2 = 2 by decide, show (3 : Fin 5).succAbove 3 = 4 by decide,
        show (4 : Fin 5).succAbove 0 = 0 by decide, show (4 : Fin 5).succAbove 1 = 1 by decide,
        show (4 : Fin 5).succAbove 2 = 2 by decide, show (4 : Fin 5).succAbove 3 = 3 by decide,
        lowW3_vec_w3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at h
      have h' : g₀ * (1 * 3 * t * (eval ![y₀, y₁, y₂, y₃] (restrictW3 Dr) - eval ![y₀, y₁, z, y₃] (restrictW3 Dr)) +
          (y₂ - z) * (eval ![t, t, y₀, y₀] (restrictW3 Dr) + 1 * eval ![t, t, y₁, y₁] (restrictW3 Dr))) = 0 := by
        linear_combination h
      exact (mul_eq_zero.mp h').resolve_left hg₀
  exact false_of_dr_P2 hg₀ hg_eq hDr_ne hDr_bot hDr_top
    (dr_van3_of_restrictW3_eq_zero hDr_bot hDr_top hres0) hDr_id

set_option maxHeartbeats 800000 in
/-- **Unconditional `Dr` Kill for `P2Poly / P1Poly` (`g = (g₀, g₀, g₀, g₀)`, ZERO `hDr_van3`!):** -/
theorem false_of_dr_P2_P1_uncond [CharZero K] {g : Fin 4 → K} {g₀ : K} (hg₀ : g₀ ≠ 0)
    (hg_eq : ∀ q : Fin 4, g q = g₀)
    {Dr : MvPolynomial (Vertex 4) K} {r : ℕ} (hr2 : 2 ≤ r)
    (hDr_ne : Dr ≠ 0) (hDr_hom : Dr.IsHomogeneous r)
    (hDr_bot : Dr.degreeOf bot4V = 0) (hDr_top : Dr.degreeOf top4V = 0)
    (hDr_id : ∀ (i j : Fin 5) (η : Vertex 5 → K),
      ∑ q : Fin 4, eval (A10Mat g i (fun k ↦ η (edgeV k)))
            (P1Poly g * pderiv ⟨q.1 + 6, by omega⟩ (P2Poly g₀) -
              P2Poly g₀ * pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g)) *
          eval (fun v ↦ η (Fin.insertNth (i.succAbove q) false v)) Dr =
        ∑ q : Fin 4, eval (A10Mat g j (fun k ↦ η (edgeV k)))
            (P1Poly g * pderiv ⟨q.1 + 6, by omega⟩ (P2Poly g₀) -
              P2Poly g₀ * pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g)) *
          eval (fun v ↦ η (Fin.insertNth (j.succAbove q) false v)) Dr) :
    False := by
  let D : Fin 4 → MvPolynomial (Fin 10) K := fun q ↦
    P1Poly g * pderiv ⟨q.1 + 6, by omega⟩ (P2Poly g₀) -
      P2Poly g₀ * pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g)
  have hP1_eval (w : Fin 10 → K) : eval w (P1Poly g) =
      g₀ * (w 6 + w 7 + w 8 + w 9 - g₀ * (w 0 + w 1 + w 2 + w 3 + w 4 + w 5)) := by
    have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
    unfold P1Poly; rw [map_sum, Fin.sum_univ_def, hfr10]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      map_mul, eval_C, eval_X, uCov10]
    rw [hg_eq 0, hg_eq 1, hg_eq 2, hg_eq 3]; ring
  have hP2_eval (w : Fin 10 → K) : eval w (P2Poly g₀) =
      g₀ ^ 2 * (2 * w 0 * w 1 + 2 * w 0 * w 2 + 2 * w 0 * w 3 + 2 * w 0 * w 4 + 3 * w 0 * w 5 +
        2 * w 1 * w 2 + 2 * w 1 * w 3 + 3 * w 1 * w 4 + 2 * w 1 * w 5 +
        3 * w 2 * w 3 + 2 * w 2 * w 4 + 2 * w 2 * w 5 +
        2 * w 3 * w 4 + 2 * w 3 * w 5 + 2 * w 4 * w 5) -
      g₀ * (w 0 * w 8 + w 0 * w 9 + w 1 * w 7 + w 1 * w 9 + w 2 * w 7 + w 2 * w 8 +
        w 3 * w 6 + w 3 * w 9 + w 4 * w 6 + w 4 * w 8 + w 5 * w 6 + w 5 * w 7) := by
    simp only [P2Poly, map_sub, map_add, map_mul, map_pow, eval_C, eval_X, map_ofNat]
  have hdP2 (q : Fin 4) (w : Fin 10 → K) :
      eval w (pderiv ⟨q.1 + 6, by omega⟩ (P2Poly g₀)) = match q with
        | 0 => -(g₀ * (w 3 + w 4 + w 5))
        | 1 => -(g₀ * (w 1 + w 2 + w 5))
        | 2 => -(g₀ * (w 0 + w 2 + w 4))
        | 3 => -(g₀ * (w 0 + w 1 + w 3)) := by
    fin_cases q <;> · dsimp only [P2Poly]; simp [Derivation.leibniz, pderiv_X]; try ring
  have hdP1 (q : Fin 4) (w : Fin 10 → K) :
      eval w (pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g)) = g₀ := by
    unfold P1Poly; rw [map_sum, map_sum, Finset.sum_eq_single ⟨q.1 + 6, by omega⟩]
    · simp only [Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul, mul_zero, add_zero,
        Pi.single_eq_same, mul_one, eval_C]
      fin_cases q <;> simp [uCov10, hg_eq]
    · intro k _ hk
      simp only [Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul, mul_zero, add_zero,
        Pi.single_eq_of_ne hk, mul_zero, map_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hD_eval (q : Fin 4) (w : Fin 10 → K) :
      eval w (D q) = eval w (P1Poly g) * eval w (pderiv ⟨q.1 + 6, by omega⟩ (P2Poly g₀)) -
        eval w (P2Poly g₀) * g₀ := by
    dsimp only [D]; rw [map_sub, map_mul, map_mul, hdP1]
  have hstep (i j : Fin 5) (x : Fin 10 → K) :
      ∑ q : Fin 4, eval (A10Mat g i x) (D q) *
          eval (fun p ↦ x (insFalseW3Idx (i.succAbove q) p)) (restrictW3 Dr) =
        ∑ q : Fin 4, eval (A10Mat g j x) (D q) *
          eval (fun p ↦ x (insFalseW3Idx (j.succAbove q) p)) (restrictW3 Dr) := by
    have h := hDr_id i j (embedEdge x)
    have hfun : (fun k : Fin 10 ↦ embedEdge x (edgeV k)) = x := funext (embedEdge_apply_edgeV x)
    rw [hfun] at h
    simpa only [lowW3_embedEdge_eq, eval_restrictW3] using h
  have h3_ne : (3 : K) ≠ 0 := by norm_num
  have hg3_ne : g₀ ^ 3 ≠ 0 := pow_ne_zero 3 hg₀
  have hres0 : restrictW3 Dr = 0 := by
    refine restrictW3_eq_zero_of_four_indep (by omega) (restrictW3_isHomogeneous hDr_hom) ?_ ?_ ?_ ?_
    · -- Slot 0 via `(i, j) = (1, 2)` with `t = -(y₀ + y₁ + 2y₂ + 2y₃ + z)/3`
      let P0 : MvPolynomial (Fin 5) K :=
        -(C 3 * (X 0 + X 1 + C 2 * X 2 + C 2 * X 3 + X 4) ^ 2) +
        C 2 * (X 0 + X 1 + C 2 * X 2 + C 2 * X 3 + X 4) * (X 0 + C 2 * X 2 + C 2 * X 3 + X 4) +
        C 3 * (X 0 * X 2 + X 0 * X 3 + C 2 * X 2 * X 3 + X 2 * X 4 + X 3 * X 4)
      have hP0_ne : P0 ≠ 0 := fun h0 ↦ by
        have hv := congrArg (MvPolynomial.eval ![0, 1, 0, 0, 0]) h0
        simp [P0] at hv
      have hind := poly_indep_of_quad_mul_w3 (F := restrictW3 Dr) (k := 0) hP0_ne fun y z ↦ by
        let t := -(y 0 + y 1 + 2 * y 2 + 2 * y 3 + z) / 3
        have h := hstep 1 2 ![y 0, z, t, t, y 1, y 2, y 3, y 2, y 3, t]
        simp only [Fin.sum_univ_four, hD_eval, hP1_eval, hP2_eval, hdP2, A10Mat,
          hg_eq 0, hg_eq 1, hg_eq 2, hg_eq 3,
          show (1 : Fin 5).succAbove 0 = 0 by decide, show (1 : Fin 5).succAbove 1 = 2 by decide,
          show (1 : Fin 5).succAbove 2 = 3 by decide, show (1 : Fin 5).succAbove 3 = 4 by decide,
          show (2 : Fin 5).succAbove 0 = 0 by decide, show (2 : Fin 5).succAbove 1 = 1 by decide,
          show (2 : Fin 5).succAbove 2 = 3 by decide, show (2 : Fin 5).succAbove 3 = 4 by decide,
          lowW3_vec_w3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at h
        have hy : (![y 0, y 1, y 2, y 3] : Fin 4 → K) = y := by funext p; fin_cases p <;> rfl
        have hu : (![z, y 1, y 2, y 3] : Fin 4 → K) = update y 0 z := by funext p; fin_cases p <;> simp
        rw [hy, hu] at h
        have hmul_eq : g₀ ^ 3 * (eval ![y 0, y 1, y 2, y 3, z] P0 * (eval y (restrictW3 Dr) - eval (update y 0 z) (restrictW3 Dr))) = 0 := by
          simp only [P0, map_add, map_sub, map_mul, map_neg, map_pow, eval_C, eval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
          have ht3 : 3 * t = -(y 0 + y 1 + 2 * y 2 + 2 * y 3 + z) := by dsimp only [t]; field_simp [h3_ne]
          linear_combination -3 * h -
            g₀ ^ 3 * ((3 * t + (y 0 + y 1 + 2 * y 2 + 2 * y 3 + z)) *
              ((3 * t - (y 0 + y 1 + 2 * y 2 + 2 * y 3 + z) - 2 * (y 0 + 2 * y 2 + 2 * y 3 + z)) *
                (eval y (restrictW3 Dr) - eval (update y 0 z) (restrictW3 Dr)) +
               3 * (y 0 - z) *
                 (eval ![t, y 2, y 2, t] (restrictW3 Dr) + eval ![t, y 3, y 3, t] (restrictW3 Dr))))
        exact (mul_eq_zero.mp hmul_eq).resolve_left hg3_ne
      intro y₀ y₁ y₂ y₃ z
      have h := hind y₀ y₁ y₂ y₃ z
      have hu : update (![y₀, y₁, y₂, y₃] : Fin 4 → K) 0 z = ![z, y₁, y₂, y₃] := by funext k; fin_cases k <;> simp
      rwa [hu] at h
    · -- Slot 1 via `(i, j) = (0, 1)`
      let P1 : MvPolynomial (Fin 5) K :=
        -(C 3 * (X 0 + X 1 + C 2 * X 2 + C 2 * X 3 + X 4) ^ 2) +
        C 2 * (X 0 + X 1 + C 2 * X 2 + C 2 * X 3 + X 4) * (X 1 + C 2 * X 2 + C 2 * X 3 + X 4) +
        C 3 * (X 1 * X 2 + X 1 * X 3 + C 2 * X 2 * X 3 + X 2 * X 4 + X 3 * X 4)
      have hP1_ne : P1 ≠ 0 := fun h0 ↦ by
        have hv := congrArg (MvPolynomial.eval ![1, 0, 0, 0, 0]) h0; simp [P1] at hv
      have hind := poly_indep_of_quad_mul_w3 (F := restrictW3 Dr) (k := 1) hP1_ne fun y z ↦ by
        let t := -(y 0 + y 1 + 2 * y 2 + 2 * y 3 + z) / 3
        have h := hstep 0 1 ![y 0, y 1, y 2, y 3, z, y 2, y 3, t, t, t]
        simp only [Fin.sum_univ_four, hD_eval, hP1_eval, hP2_eval, hdP2, A10Mat,
          hg_eq 0, hg_eq 1, hg_eq 2, hg_eq 3,
          show (0 : Fin 5).succAbove 0 = 1 by decide, show (0 : Fin 5).succAbove 1 = 2 by decide,
          show (0 : Fin 5).succAbove 2 = 3 by decide, show (0 : Fin 5).succAbove 3 = 4 by decide,
          show (1 : Fin 5).succAbove 0 = 0 by decide, show (1 : Fin 5).succAbove 1 = 2 by decide,
          show (1 : Fin 5).succAbove 2 = 3 by decide, show (1 : Fin 5).succAbove 3 = 4 by decide,
          lowW3_vec_w3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at h
        have hy : (![y 0, y 1, y 2, y 3] : Fin 4 → K) = y := by funext p; fin_cases p <;> rfl
        have hu : (![y 0, z, y 2, y 3] : Fin 4 → K) = update y 1 z := by funext p; fin_cases p <;> simp
        rw [hy, hu] at h
        have hmul_eq : g₀ ^ 3 * (eval ![y 0, y 1, y 2, y 3, z] P1 * (eval y (restrictW3 Dr) - eval (update y 1 z) (restrictW3 Dr))) = 0 := by
          simp only [P1, map_add, map_sub, map_mul, map_neg, map_pow, eval_C, eval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
          have ht3 : 3 * t = -(y 0 + y 1 + 2 * y 2 + 2 * y 3 + z) := by dsimp only [t]; field_simp [h3_ne]
          linear_combination -3 * h -
            g₀ ^ 3 * ((3 * t + (y 0 + y 1 + 2 * y 2 + 2 * y 3 + z)) *
              ((3 * t - (y 0 + y 1 + 2 * y 2 + 2 * y 3 + z) - 2 * (y 1 + 2 * y 2 + 2 * y 3 + z)) *
                (eval y (restrictW3 Dr) - eval (update y 1 z) (restrictW3 Dr)) +
               3 * (y 1 - z) *
                 (eval ![y 2, y 2, t, t] (restrictW3 Dr) + eval ![y 3, y 3, t, t] (restrictW3 Dr))))
        exact (mul_eq_zero.mp hmul_eq).resolve_left hg3_ne
      intro y₀ y₁ y₂ y₃ z
      have h := hind y₀ y₁ y₂ y₃ z
      have hu : update (![y₀, y₁, y₂, y₃] : Fin 4 → K) 1 z = ![y₀, z, y₂, y₃] := by funext k; fin_cases k <;> simp
      rwa [hu] at h
    · -- Slot 2 via `(i, j) = (3, 4)` with `t = -(2y₀ + 2y₁ + y₂ + y₃ + z)/3`
      let P2' : MvPolynomial (Fin 5) K :=
        -(C 3 * (C 2 * X 0 + C 2 * X 1 + X 2 + X 3 + X 4) ^ 2) +
        C 2 * (C 2 * X 0 + C 2 * X 1 + X 2 + X 3 + X 4) * (C 2 * X 0 + C 2 * X 1 + X 2 + X 4) +
        C 3 * (C 2 * X 0 * X 1 + X 0 * X 2 + X 0 * X 4 + X 1 * X 2 + X 1 * X 4)
      have hP2'_ne : P2' ≠ 0 := fun h0 ↦ by
        have hv := congrArg (MvPolynomial.eval ![0, 0, 0, 1, 0]) h0; simp [P2'] at hv
      have hind := poly_indep_of_quad_mul_w3 (F := restrictW3 Dr) (k := 2) hP2'_ne fun y z ↦ by
        let t := -(2 * y 0 + 2 * y 1 + y 2 + y 3 + z) / 3
        have h := hstep 3 4 ![t, t, y 0, y 0, t, y 1, y 1, y 2, z, y 3]
        simp only [Fin.sum_univ_four, hD_eval, hP1_eval, hP2_eval, hdP2, A10Mat,
          hg_eq 0, hg_eq 1, hg_eq 2, hg_eq 3,
          show (3 : Fin 5).succAbove 0 = 0 by decide, show (3 : Fin 5).succAbove 1 = 1 by decide,
          show (3 : Fin 5).succAbove 2 = 2 by decide, show (3 : Fin 5).succAbove 3 = 4 by decide,
          show (4 : Fin 5).succAbove 0 = 0 by decide, show (4 : Fin 5).succAbove 1 = 1 by decide,
          show (4 : Fin 5).succAbove 2 = 2 by decide, show (4 : Fin 5).succAbove 3 = 3 by decide,
          lowW3_vec_w3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at h
        have hy : (![y 0, y 1, y 2, y 3] : Fin 4 → K) = y := by funext p; fin_cases p <;> rfl
        have hu : (![y 0, y 1, z, y 3] : Fin 4 → K) = update y 2 z := by funext p; fin_cases p <;> simp
        rw [hy, hu] at h
        have hmul_eq : g₀ ^ 3 * (eval ![y 0, y 1, y 2, y 3, z] P2' * (eval y (restrictW3 Dr) - eval (update y 2 z) (restrictW3 Dr))) = 0 := by
          simp only [P2', map_add, map_sub, map_mul, map_neg, map_pow, eval_C, eval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
          have ht3 : 3 * t = -(2 * y 0 + 2 * y 1 + y 2 + y 3 + z) := by dsimp only [t]; field_simp [h3_ne]
          linear_combination -3 * h -
            g₀ ^ 3 * ((3 * t + (2 * y 0 + 2 * y 1 + y 2 + y 3 + z)) *
              ((3 * t - (2 * y 0 + 2 * y 1 + y 2 + y 3 + z) - 2 * (2 * y 0 + 2 * y 1 + y 2 + z)) *
                (eval y (restrictW3 Dr) - eval (update y 2 z) (restrictW3 Dr)) +
               3 * (y 2 - z) *
                 (eval ![t, t, y 0, y 0] (restrictW3 Dr) + eval ![t, t, y 1, y 1] (restrictW3 Dr))))
        exact (mul_eq_zero.mp hmul_eq).resolve_left hg3_ne
      intro y₀ y₁ y₂ y₃ z
      have h := hind y₀ y₁ y₂ y₃ z
      have hu : update (![y₀, y₁, y₂, y₃] : Fin 4 → K) 2 z = ![y₀, y₁, z, y₃] := by funext k; fin_cases k <;> simp
      rwa [hu] at h
    · -- Slot 3 via `(i, j) = (2, 3)`
      let P3' : MvPolynomial (Fin 5) K :=
        -(C 3 * (C 2 * X 0 + C 2 * X 1 + X 2 + X 3 + X 4) ^ 2) +
        C 2 * (C 2 * X 0 + C 2 * X 1 + X 2 + X 3 + X 4) * (C 2 * X 0 + C 2 * X 1 + X 3 + X 4) +
        C 3 * (C 2 * X 0 * X 1 + X 0 * X 3 + X 0 * X 4 + X 1 * X 3 + X 1 * X 4)
      have hP3'_ne : P3' ≠ 0 := fun h0 ↦ by
        have hv := congrArg (MvPolynomial.eval ![0, 0, 1, 0, 0]) h0; simp [P3'] at hv
      have hind := poly_indep_of_quad_mul_w3 (F := restrictW3 Dr) (k := 3) hP3'_ne fun y z ↦ by
        let t := -(2 * y 0 + 2 * y 1 + y 2 + y 3 + z) / 3
        have h := hstep 2 3 ![t, y 0, y 0, t, y 1, y 1, t, y 2, y 3, z]
        simp only [Fin.sum_univ_four, hD_eval, hP1_eval, hP2_eval, hdP2, A10Mat,
          hg_eq 0, hg_eq 1, hg_eq 2, hg_eq 3,
          show (2 : Fin 5).succAbove 0 = 0 by decide, show (2 : Fin 5).succAbove 1 = 1 by decide,
          show (2 : Fin 5).succAbove 2 = 3 by decide, show (2 : Fin 5).succAbove 3 = 4 by decide,
          show (3 : Fin 5).succAbove 0 = 0 by decide, show (3 : Fin 5).succAbove 1 = 1 by decide,
          show (3 : Fin 5).succAbove 2 = 2 by decide, show (3 : Fin 5).succAbove 3 = 4 by decide,
          lowW3_vec_w3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at h
        have hy : (![y 0, y 1, y 2, y 3] : Fin 4 → K) = y := by funext p; fin_cases p <;> rfl
        have hu : (![y 0, y 1, y 2, z] : Fin 4 → K) = update y 3 z := by funext p; fin_cases p <;> simp
        rw [hy, hu] at h
        have hmul_eq : g₀ ^ 3 * (eval ![y 0, y 1, y 2, y 3, z] P3' * (eval y (restrictW3 Dr) - eval (update y 3 z) (restrictW3 Dr))) = 0 := by
          simp only [P3', map_add, map_sub, map_mul, map_neg, map_pow, eval_C, eval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
          have ht3 : 3 * t = -(2 * y 0 + 2 * y 1 + y 2 + y 3 + z) := by dsimp only [t]; field_simp [h3_ne]
          linear_combination -3 * h -
            g₀ ^ 3 * ((3 * t + (2 * y 0 + 2 * y 1 + y 2 + y 3 + z)) *
              ((3 * t - (2 * y 0 + 2 * y 1 + y 2 + y 3 + z) - 2 * (2 * y 0 + 2 * y 1 + y 3 + z)) *
                (eval y (restrictW3 Dr) - eval (update y 3 z) (restrictW3 Dr)) +
               3 * (y 3 - z) *
                 (eval ![t, y 0, y 0, t] (restrictW3 Dr) + eval ![t, y 1, y 1, t] (restrictW3 Dr))))
        exact (mul_eq_zero.mp hmul_eq).resolve_left hg3_ne
      intro y₀ y₁ y₂ y₃ z
      have h := hind y₀ y₁ y₂ y₃ z
      have hu : update (![y₀, y₁, y₂, y₃] : Fin 4 → K) 3 z = ![y₀, y₁, y₂, z] := by funext k; fin_cases k <;> simp
      rwa [hu] at h
  exact false_of_dr_P2_P1 hg₀ hg_eq hDr_ne hDr_bot hDr_top
    (dr_van3_of_restrictW3_eq_zero hDr_bot hDr_top hres0) hDr_id

-- Non-pure-`W₃` core kill (mirrored cleanly for `P2AltPoly` and `P2AltPoly / P1Poly`!):

private def w12Part_w3 (s : Vertex 4 →₀ ℕ) : Vertex 4 →₀ ℕ :=
  s.filter (fun v ↦ Cube.weight v = 1 ∨ Cube.weight v = 2)

private def w3Part_w3 (s : Vertex 4 →₀ ℕ) : Vertex 4 →₀ ℕ :=
  s.filter (fun v ↦ Cube.weight v = 3)

private def predFace_w3 (i m : Fin 5) : Fin 4 :=
  if h : m < i then ⟨m.1, by omega⟩ else ⟨m.1 - 1, by omega⟩

private theorem succAbove_predFace_w3 : ∀ (i m : Fin 5), m ≠ i → i.succAbove (predFace_w3 i m) = m := by
  decide

private theorem ins_false_inj_w3 (m : Fin 5) :
    Function.Injective (fun v : Vertex 4 ↦ (Fin.insertNth m false v : Vertex 5)) := by
  intro v₁ v₂ h; funext r
  have hr := congrFun h (m.succAbove r); simpa using hr

private theorem ins_false_succ_castSucc_w3 :
    ∀ (b : Fin 4) (v : Vertex 4), v b = true →
      (Fin.insertNth b.succ false v : Vertex 5) b.castSucc = true := by decide

private theorem w12_add_w3_w3 {Dr : MvPolynomial (Vertex 4) K}
    (hbot : Dr.degreeOf bot4V = 0) (htop : Dr.degreeOf top4V = 0)
    {s : Vertex 4 →₀ ℕ} (hs : s ∈ Dr.support) : w12Part_w3 s + w3Part_w3 s = s := by
  ext v
  simp only [Finsupp.add_apply, w12Part_w3, w3Part_w3, Finsupp.filter_apply]
  rcases vertex4_wt_cases_w3 v with rfl | h12 | h3 | rfl
  · have h0 : s bot4V = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf bot4V hs).trans_eq hbot)
    simp [h0]
  · rw [ite_eq_left h12, ite_eq_right (by omega), add_zero]
  · rw [ite_eq_right (by omega), ite_eq_left h3, zero_add]
  · have h0 : s top4V = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq htop)
    simp [h0]

set_option maxHeartbeats 800000 in
private theorem false_of_dr_core_w3 [Infinite K]
    (g : Fin 4 → K) (D : Fin 4 → MvPolynomial (Fin 10) K)
    {Dr : MvPolynomial (Vertex 4) K} (hDr_ne : Dr ≠ 0)
    (hDr_bot : Dr.degreeOf bot4V = 0) (hDr_top : Dr.degreeOf top4V = 0)
    (hDr_van3 : ∀ y : Vertex 4 → K, (∀ v : Vertex 4, Cube.weight v = 1 ∨ Cube.weight v = 2 → y v = 0) →
      eval y Dr = 0)
    (hDr_id : ∀ (i j : Fin 5) (η : Vertex 5 → K),
      ∑ q : Fin 4, eval (A10Mat g i (fun k ↦ η (edgeV k))) (D q) *
          eval (fun v ↦ η (Fin.insertNth (i.succAbove q) false v)) Dr =
        ∑ q : Fin 4, eval (A10Mat g j (fun k ↦ η (edgeV k))) (D q) *
          eval (fun v ↦ η (Fin.insertNth (j.succAbove q) false v)) Dr)
    (hη₃ : ∀ (b : Fin 4) (y₃ : Fin 4 → K), ∃ η₃ : Fin 10 → K,
      (∀ p : Fin 4, embedEdge η₃ (Fin.insertNth b.succ false (lagW3 p)) = y₃ p) ∧
      (∀ m : Fin 5, m ≠ b.castSucc → m ≠ b.succ →
        eval (A10Mat g b.castSucc η₃) (D (predFace_w3 b.castSucc m)) =
          eval (A10Mat g b.succ η₃) (D (predFace_w3 b.succ m))) ∧
      eval (A10Mat g b.castSucc η₃) (D b) ≠ 0) :
    False := by
  classical
  have hex_s : ∃ s ∈ Dr.support, (w12Part_w3 s).support.Nonempty := by
    by_contra hno; push Not at hno
    apply hDr_ne; refine MvPolynomial.funext fun y ↦ ?_
    rw [map_zero]
    let y' : Vertex 4 → K := fun v ↦ if Cube.weight v = 3 then y v else 0
    have hy' : eval y' Dr = 0 := hDr_van3 y' fun v hv ↦ by
      dsimp only [y']; rw [ite_eq_right (by omega)]
    rw [← hy', Dr.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [eval_monomial, eval_monomial]; congr 1
    refine Finsupp.prod_congr fun v hv ↦ ?_
    have h12_emp := hno s hs
    have h3 : Cube.weight v = 3 := by
      have hsum := w12_add_w3_w3 hDr_bot hDr_top hs
      have hpos : s v ≠ 0 := Finsupp.mem_support_iff.mp hv
      have hw12 : w12Part_w3 s v = 0 := by rw [← Finsupp.notMem_support_iff, h12_emp]; simp
      have hw3 : w3Part_w3 s v ≠ 0 := by
        intro hw30; apply hpos
        have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f v) hsum
        simpa [hw12, hw30] using this.symm
      rw [w3Part_w3, Finsupp.filter_apply] at hw3
      by_contra hne; rw [ite_eq_right hne] at hw3; exact hw3 rfl
    simp [y', h3]
  obtain ⟨s₀, hs₀, hv₀_ex⟩ := hex_s
  obtain ⟨v₀, hv₀⟩ := hv₀_ex
  have hv₀_12 : Cube.weight v₀ = 1 ∨ Cube.weight v₀ = 2 := by
    rw [w12Part_w3, Finsupp.mem_support_iff, Finsupp.filter_apply] at hv₀
    by_contra hne; rw [ite_eq_right hne] at hv₀; exact hv₀ rfl
  have hex_b : ∃ b : Fin 4, v₀ b = true := by
    have hne : v₀ ≠ bot4V := fun h ↦ by subst h; simp [show Cube.weight bot4V = 0 by decide] at hv₀_12
    by_contra hno; push Not at hno
    exact hne (funext fun k ↦ by cases h : v₀ k <;> [rfl; exact absurd h (hno k)])
  obtain ⟨b, hb⟩ := hex_b
  let s₁₂ := w12Part_w3 s₀
  let w3Fin4 (t : Vertex 4 →₀ ℕ) : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun p ↦ t (lagW3 p))
  let cPoly : MvPolynomial (Fin 4) K :=
    ∑ t ∈ Dr.support.filter (fun t ↦ w12Part_w3 t = s₁₂), monomial (w3Fin4 t) (Dr.coeff t)
  have hcPoly_ne : cPoly ≠ 0 := by
    intro h0
    have hc := congrArg (fun F : MvPolynomial (Fin 4) K ↦ F.coeff (w3Fin4 s₀)) h0
    rw [AddMonoidAlgebra.coeff_zero] at hc
    dsimp only [cPoly] at hc
    rw [coeff_sum, Finset.sum_eq_single s₀] at hc
    · rw [coeff_monomial, ite_eq_left rfl] at hc; exact mem_support_iff.mp hs₀ hc
    · intro t ht hts
      rw [Finset.mem_filter] at ht
      rw [coeff_monomial, ite_eq_right]
      intro h3eq; apply hts
      rw [← w12_add_w3_w3 hDr_bot hDr_top ht.1, ← w12_add_w3_w3 hDr_bot hDr_top hs₀, ht.2]
      congr 1; ext v
      simp only [w3Part_w3, Finsupp.filter_apply]
      by_cases hv3 : Cube.weight v = 3
      · rw [ite_eq_left hv3, ite_eq_left hv3]
        have hvl : v = lagW3 (lagW3Idx v) := eq_lagW3_of_wt3_w3 v hv3
        have hpt := congrArg (fun f : Fin 4 →₀ ℕ ↦ f (lagW3Idx v)) h3eq
        dsimp only [w3Fin4] at hpt
        rw [Finsupp.equivFunOnFinite_symm_apply_apply, Finsupp.equivFunOnFinite_symm_apply_apply,
          ← hvl] at hpt
        exact hpt
      · rw [ite_eq_right hv3, ite_eq_right hv3]
    · intro hnot; rw [Finset.mem_filter] at hnot; exact False.elim (hnot ⟨hs₀, rfl⟩)
  obtain ⟨y₃, hy₃⟩ := CubeType.exists_eval_ne_zero_iff.mpr hcPoly_ne
  obtain ⟨η₃, hη₃_w3, hη₃_cancel, hη₃_nz⟩ := hη₃ b y₃
  let i : Fin 5 := b.castSucc
  let j : Fin 5 := b.succ
  let subPoly (m : Fin 5) : Vertex 4 → MvPolynomial (Vertex 5) K := fun v ↦
    if Cube.weight v = 3 then C (embedEdge η₃ (Fin.insertNth m false v))
    else if Cube.weight v = 1 ∨ Cube.weight v = 2 then X (Fin.insertNth m false v)
    else 0
  have hpoly_eq : C (eval (A10Mat g i η₃) (D b)) * aeval (subPoly j) Dr =
      C (eval (A10Mat g j η₃) (D b)) * aeval (subPoly i) Dr := by
    refine MvPolynomial.funext fun ζ ↦ ?_
    let η : Vertex 5 → K := fun S ↦ if Cube.weight S = 3 then embedEdge η₃ S else ζ S
    have hη_edge : (fun k : Fin 10 ↦ η (edgeV k)) = η₃ := funext fun k ↦ by
      dsimp only [η]; rw [ite_eq_left (wt_edgeV k), embedEdge_apply_edgeV]
    have hev_m (m : Fin 5) : eval ζ (aeval (subPoly m) Dr) =
        eval (fun v ↦ η (Fin.insertNth m false v)) Dr := by
      have hall : ∀ P : MvPolynomial (Vertex 4) K, P.degreeOf bot4V = 0 → P.degreeOf top4V = 0 →
          eval ζ (aeval (subPoly m) P) = eval (fun v ↦ η (Fin.insertNth m false v)) P := by
        intro P hPb hPt
        conv_lhs => rw [P.as_sum, map_sum, map_sum]
        conv_rhs => rw [P.as_sum, map_sum]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        rw [aeval_monomial, algebraMap_eq, map_mul, eval_C, eval_monomial, Finsupp.prod, map_prod, Finsupp.prod]
        congr 1; refine Finset.prod_congr rfl fun v hv ↦ ?_
        have hpos : 0 < t v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
        have hwt_ins : Cube.weight (Fin.insertNth m false v : Vertex 5) = Cube.weight v :=
          wt_ins_false_eq_w3 m v
        have hle := Cube.CountingCompletion.weight_le v
        rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
            Cube.weight v = 3 ∨ Cube.weight v = 4 by omega) with h | h | h | h | h
        · have hvb : v = bot4V := eq_bot4V_of_wt0_w3 v h
          subst hvb; have := (monomial_le_degreeOf bot4V ht).trans_eq hPb; omega
        · rw [map_pow]; congr 1; dsimp only [subPoly, η]
          rw [ite_eq_right (by omega), ite_eq_left (Or.inl h), eval_X, ite_eq_right (by omega)]
        · rw [map_pow]; congr 1; dsimp only [subPoly, η]
          rw [ite_eq_right (by omega), ite_eq_left (Or.inr h), eval_X, ite_eq_right (by omega)]
        · rw [map_pow]; congr 1; dsimp only [subPoly, η]
          rw [ite_eq_left h, eval_C, ite_eq_left (by omega)]
        · have hvt : v = top4V := eq_top4V_of_wt4_w3 v h
          subst hvt; have := (monomial_le_degreeOf top4V ht).trans_eq hPt; omega
      exact hall Dr hDr_bot hDr_top
    have hid := hDr_id i j η
    rw [hη_edge] at hid
    simp only [map_mul, eval_C, hev_m]
    -- Rewrite both sums over `m ∈ Finset.univ.erase i` / `Finset.univ.erase j` and cancel `m ≠ i, j`!
    have hsplit (u : Fin 5) :
        ∑ q : Fin 4, eval (A10Mat g u η₃) (D q) * eval (fun v ↦ η (Fin.insertNth (u.succAbove q) false v)) Dr =
        ∑ m ∈ Finset.univ.erase u,
          eval (A10Mat g u η₃) (D (predFace_w3 u m)) * eval (fun v ↦ η (Fin.insertNth m false v)) Dr := by
      have himg : Finset.univ.erase u = Finset.univ.image u.succAbove := by
        ext m; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_image, true_and]
        exact ⟨fun h ↦ ⟨predFace_w3 u m, succAbove_predFace_w3 u m h⟩,
          fun ⟨q, hq⟩ ↦ hq ▸ Fin.succAbove_ne u q⟩
      rw [himg, Finset.sum_image (fun a _ c _ h ↦ Fin.succAbove_right_injective h)]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hp : predFace_w3 u (u.succAbove q) = q :=
        Fin.succAbove_right_injective (succAbove_predFace_w3 u (u.succAbove q) (Fin.succAbove_ne u q))
      rw [hp]
    rw [hsplit i, hsplit j] at hid
    have hji : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨by dsimp [i, j]; exact Fin.castSucc_lt_succ.ne', Finset.mem_univ _⟩
    have hij : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨by dsimp [i, j]; exact Fin.castSucc_lt_succ.ne, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ hji, ← Finset.add_sum_erase _ _ hij] at hid
    have hpi : predFace_w3 i j = b := by
      apply Fin.succAbove_right_injective (p := i)
      rw [succAbove_predFace_w3 i j (Finset.ne_of_mem_erase hji)]
      exact (succAbove_castSucc_self_w3 b).symm
    have hpj : predFace_w3 j i = b := by
      apply Fin.succAbove_right_injective (p := j)
      rw [succAbove_predFace_w3 j i (Finset.ne_of_mem_erase hij)]
      exact (succAbove_succ_self_w3 b).symm
    have herase_eq : (Finset.univ.erase i).erase j = (Finset.univ.erase j).erase i := by
      ext m; simp [and_comm, and_left_comm]
    have hrest :
        ∑ m ∈ (Finset.univ.erase i).erase j,
          eval (A10Mat g i η₃) (D (predFace_w3 i m)) * eval (fun v ↦ η (Fin.insertNth m false v)) Dr =
        ∑ m ∈ (Finset.univ.erase j).erase i,
          eval (A10Mat g j η₃) (D (predFace_w3 j m)) * eval (fun v ↦ η (Fin.insertNth m false v)) Dr := by
      rw [herase_eq]; refine Finset.sum_congr rfl fun m hm ↦ ?_
      simp only [Finset.mem_erase] at hm
      rw [hη₃_cancel m hm.1 hm.2.1]
    rw [hpi, hpj, hrest] at hid
    linear_combination hid
  let s₅ : Vertex 5 →₀ ℕ := Finsupp.mapDomain (Fin.insertNth j false) s₁₂
  have hcoeff_m (m : Fin 5) :
      (aeval (subPoly m) Dr).coeff s₅ =
        ∑ t ∈ Dr.support,
          if Finsupp.mapDomain (Fin.insertNth m false) (w12Part_w3 t) = s₅ then
            Dr.coeff t * ∏ p : Fin 4, (embedEdge η₃ (Fin.insertNth m false (lagW3 p))) ^ t (lagW3 p)
          else 0 := by
    conv_lhs => rw [Dr.as_sum, map_sum, coeff_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have ht_eq := (w12_add_w3_w3 hDr_bot hDr_top ht).symm
    have hmon : monomial t (Dr.coeff t) =
        C (Dr.coeff t) *
          (∏ v ∈ (w3Part_w3 t).support, (X v : MvPolynomial (Vertex 4) K) ^ t v) *
          (∏ v ∈ (w12Part_w3 t).support, (X v : MvPolynomial (Vertex 4) K) ^ t v) := by
      conv_lhs => arg 1; rw [ht_eq]
      rw [MvPolynomial.monomial_eq, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      simp only [Finsupp.prod, w12Part_w3, w3Part_w3]
      have h1 : ∏ v ∈ (t.filter fun v ↦ Cube.weight v = 3).support,
          (X v : MvPolynomial (Vertex 4) K) ^ (t.filter fun v ↦ Cube.weight v = 3) v =
          ∏ v ∈ (t.filter fun v ↦ Cube.weight v = 3).support, (X v) ^ t v :=
        Finset.prod_congr rfl fun v hv ↦ by
          rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hv
          by_cases h3 : Cube.weight v = 3
          · simp [h3]
          · rw [ite_eq_right h3] at hv; exact absurd rfl hv
      have h2 : ∏ v ∈ (t.filter fun v ↦ Cube.weight v = 1 ∨ Cube.weight v = 2).support,
          (X v : MvPolynomial (Vertex 4) K) ^ (t.filter fun v ↦ Cube.weight v = 1 ∨ Cube.weight v = 2) v =
          ∏ v ∈ (t.filter fun v ↦ Cube.weight v = 1 ∨ Cube.weight v = 2).support, (X v) ^ t v :=
        Finset.prod_congr rfl fun v hv ↦ by
          rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hv
          by_cases h12 : Cube.weight v = 1 ∨ Cube.weight v = 2
          · simp [h12]
          · rw [ite_eq_right h12] at hv; exact absurd rfl hv
      rw [h1, h2]; ring
    rw [hmon, map_mul, map_mul, aeval_C, map_prod, map_prod]
    have hp3 : ∏ v ∈ (w3Part_w3 t).support, aeval (subPoly m) ((X v : MvPolynomial (Vertex 4) K) ^ t v) =
        C (∏ p : Fin 4, (embedEdge η₃ (Fin.insertNth m false (lagW3 p))) ^ t (lagW3 p)) := by
      have hterm : ∀ v ∈ (w3Part_w3 t).support,
          aeval (subPoly m) ((X v : MvPolynomial (Vertex 4) K) ^ t v) =
            C ((embedEdge η₃ (Fin.insertNth m false v)) ^ t v) := fun v hv ↦ by
        have h3 : Cube.weight v = 3 := by
          rw [w3Part_w3, Finsupp.mem_support_iff, Finsupp.filter_apply] at hv
          by_contra hne; rw [ite_eq_right hne] at hv; exact hv rfl
        rw [map_pow, aeval_X]; dsimp only [subPoly]; rw [ite_eq_left h3, map_pow]
      rw [Finset.prod_congr rfl hterm, ← map_prod]; congr 1
      have hsub : (w3Part_w3 t).support ⊆ Finset.univ.image lagW3 := fun v hv ↦ by
        have h3 : Cube.weight v = 3 := by
          rw [w3Part_w3, Finsupp.mem_support_iff, Finsupp.filter_apply] at hv
          by_contra hne; rw [ite_eq_right hne] at hv; exact hv rfl
        exact Finset.mem_image.mpr ⟨lagW3Idx v, Finset.mem_univ _, (eq_lagW3_of_wt3_w3 v h3).symm⟩
      rw [Finset.prod_subset hsub]
      · rw [Finset.prod_image (fun p _ q _ h ↦ lagW3_inj_w3 h)]
      · intro v hv hnot
        have ht0 : t v = 0 := by
          obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
          by_contra hne
          exact hnot (Finsupp.mem_support_iff.mpr (by
            rw [w3Part_w3, Finsupp.filter_apply, ite_eq_left (wt_lagW3_eq3_s1a p)]; exact hne))
        rw [ht0, pow_zero]
    have hp12 : ∏ v ∈ (w12Part_w3 t).support, aeval (subPoly m) ((X v : MvPolynomial (Vertex 4) K) ^ t v) =
        monomial (Finsupp.mapDomain (Fin.insertNth m false) (w12Part_w3 t)) 1 := by
      have hterm : ∀ v ∈ (w12Part_w3 t).support,
          aeval (subPoly m) ((X v : MvPolynomial (Vertex 4) K) ^ t v) =
            (X (Fin.insertNth m false v)) ^ (w12Part_w3 t) v := fun v hv ↦ by
        have h12 : Cube.weight v = 1 ∨ Cube.weight v = 2 := by
          rw [w12Part_w3, Finsupp.mem_support_iff, Finsupp.filter_apply] at hv
          by_contra hne; rw [ite_eq_right hne] at hv; exact hv rfl
        rw [map_pow, aeval_X]; dsimp only [subPoly]
        rw [ite_eq_right (by omega), ite_eq_left h12, w12Part_w3, Finsupp.filter_apply, ite_eq_left h12]
      rw [Finset.prod_congr rfl hterm, MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_mapDomain_index_inj (ins_false_inj_w3 m)]
      rfl
    rw [hp3, hp12, MvPolynomial.algebraMap_eq, ← map_mul, coeff_C_mul, coeff_monomial]
    split_ifs <;> simp
  have hi_zero : (aeval (subPoly i) Dr).coeff s₅ = 0 := by
    rw [hcoeff_m i]
    refine Finset.sum_eq_zero fun t _ ↦ ite_eq_right fun heq ↦ ?_
    let u₀ : Vertex 5 := Fin.insertNth j false v₀
    have hu₀_pos : s₅ u₀ ≠ 0 := by
      dsimp only [s₅, u₀]
      rw [Finsupp.mapDomain_apply_of_injective (ins_false_inj_w3 j)]
      exact Finsupp.mem_support_iff.mp hv₀
    have hu₀_i : u₀ i = true := ins_false_succ_castSucc_w3 b v₀ hb
    have hval := congrFun (congrArg DFunLike.coe heq) u₀
    have hnotmem : u₀ ∉ Set.range (Fin.insertNth (α := fun _ ↦ Bool) i false) := by
      rintro ⟨v, hv⟩
      have := congrFun hv i
      rw [Fin.insertNth_apply_same (α := fun _ ↦ Bool), hu₀_i] at this
      exact Bool.noConfusion this
    rw [Finsupp.mapDomain_of_notMem_range _ _ hnotmem] at hval
    exact hu₀_pos hval.symm
  have hj_eq : (aeval (subPoly j) Dr).coeff s₅ = eval y₃ cPoly := by
    rw [hcoeff_m j]; dsimp only [cPoly]; rw [map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hinj : Finsupp.mapDomain (Fin.insertNth j false) (w12Part_w3 t) = s₅ ↔ w12Part_w3 t = s₁₂ :=
      ⟨fun h ↦ Finsupp.mapDomain_injective (ins_false_inj_w3 j) h, fun h ↦ by dsimp only [s₅]; rw [h]⟩
    by_cases ht12 : w12Part_w3 t = s₁₂
    · rw [ite_eq_left (hinj.mpr ht12), ite_eq_left ht12, eval_monomial]; congr 1
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [hη₃_w3 p]; simp [w3Fin4]
    · rw [ite_eq_right (mt hinj.mp ht12), ite_eq_right ht12]
  have hcf := congrArg (fun F : MvPolynomial (Vertex 5) K ↦ F.coeff s₅) hpoly_eq
  rw [coeff_C_mul, coeff_C_mul, hi_zero, hj_eq, mul_zero] at hcf
  exact mul_ne_zero hη₃_nz hy₃ hcf

private def specEta3_w3 (b : Fin 4) (y₃ : Fin 4 → K) (t : K) : Fin 10 → K :=
  match b with
  | 0 => ![y₃ 0, y₃ 1, y₃ 2, y₃ 3, y₃ 1, y₃ 2, y₃ 3, t, 0, 0]
  | 1 => ![y₃ 0, y₃ 0, t, 0, y₃ 1, y₃ 2, y₃ 3, y₃ 2, y₃ 3, 0]
  | 2 => ![t, y₃ 0, y₃ 0, 0, y₃ 1, y₃ 1, 0, y₃ 2, y₃ 3, y₃ 3]
  | 3 => ![t, 0, y₃ 0, y₃ 0, 0, y₃ 1, y₃ 1, y₃ 2, y₃ 2, y₃ 3]

private theorem specEta3_w3_apply (b : Fin 4) (y₃ : Fin 4 → K) (t : K) (p : Fin 4) :
    embedEdge (specEta3_w3 b y₃ t) (Fin.insertNth b.succ false (lagW3 p)) = y₃ p := by
  rw [ins_false_lagW3_eq_edgeV b.succ p, embedEdge_apply_edgeV]
  fin_cases b <;> fin_cases p <;> rfl

/-- **Unconditional `Dr` Kill for `P2AltPoly` (`g = (g₀, -g₀, g₀, -g₀)`, ZERO `hDr_van3`!):** -/
theorem false_of_dr_P2Alt_uncond [CharZero K] {g : Fin 4 → K} {g₀ : K} (hg₀ : g₀ ≠ 0)
    (hg0 : g 0 = g₀) (hg1 : g 1 = -g₀) (hg2 : g 2 = g₀) (hg3 : g 3 = -g₀)
    {Dr : MvPolynomial (Vertex 4) K} {r : ℕ} (hr2 : 2 ≤ r)
    (hDr_ne : Dr ≠ 0) (hDr_hom : Dr.IsHomogeneous r)
    (hDr_bot : Dr.degreeOf bot4V = 0) (hDr_top : Dr.degreeOf top4V = 0)
    (hDr_id : ∀ (i j : Fin 5) (η : Vertex 5 → K),
      ∑ q : Fin 4, eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P2AltPoly g₀)) *
          eval (fun v ↦ η (Fin.insertNth (i.succAbove q) false v)) Dr =
        ∑ q : Fin 4, eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P2AltPoly g₀)) *
          eval (fun v ↦ η (Fin.insertNth (j.succAbove q) false v)) Dr) :
    False := by
  let D : Fin 4 → MvPolynomial (Fin 10) K := fun q ↦ pderiv ⟨q.1 + 6, by omega⟩ (P2AltPoly g₀)
  have hD_eval (q : Fin 4) (w : Fin 10 → K) :
      eval w (D q) = match q with
        | 0 => -(g₀ * (w 3 - w 4 + w 5))
        | 1 => g₀ * (w 1 - w 2 + w 5)
        | 2 => -(g₀ * (w 0 - w 2 + w 4))
        | 3 => g₀ * (w 0 - w 1 + w 3) := by
    fin_cases q <;> · dsimp only [D, P2AltPoly]; simp [Derivation.leibniz, pderiv_X]; try ring
  have hstep (i j : Fin 5) (x : Fin 10 → K) :
      ∑ q : Fin 4, eval (A10Mat g i x) (D q) *
          eval (fun p ↦ x (insFalseW3Idx (i.succAbove q) p)) (restrictW3 Dr) =
        ∑ q : Fin 4, eval (A10Mat g j x) (D q) *
          eval (fun p ↦ x (insFalseW3Idx (j.succAbove q) p)) (restrictW3 Dr) := by
    have h := hDr_id i j (embedEdge x)
    have hfun : (fun k : Fin 10 ↦ embedEdge x (edgeV k)) = x := funext (embedEdge_apply_edgeV x)
    rw [hfun] at h
    simpa only [lowW3_embedEdge_eq, eval_restrictW3] using h
  have hres0 : restrictW3 Dr = 0 := by
    refine restrictW3_eq_zero_of_four_slots hr2 (restrictW3_isHomogeneous hDr_hom)
      (c := 1) (s := -1) one_ne_zero (Or.inr rfl) (fun h ↦ by norm_num at h) ?_ ?_ ?_ ?_
    · intro y₀ y₁ y₂ y₃ z t
      have h := hstep 0 1 ![y₀, y₁, y₂, y₃, z, y₂, y₃, t, t, t]
      simp only [Fin.sum_univ_four, hD_eval, A10Mat,
        show (0 : Fin 5).succAbove 0 = 1 by decide, show (0 : Fin 5).succAbove 1 = 2 by decide,
        show (0 : Fin 5).succAbove 2 = 3 by decide, show (0 : Fin 5).succAbove 3 = 4 by decide,
        show (1 : Fin 5).succAbove 0 = 0 by decide, show (1 : Fin 5).succAbove 1 = 2 by decide,
        show (1 : Fin 5).succAbove 2 = 3 by decide, show (1 : Fin 5).succAbove 3 = 4 by decide,
        lowW3_vec_w3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at h
      have h' : g₀ * (1 * t * (eval ![y₀, y₁, y₂, y₃] (restrictW3 Dr) - eval ![y₀, z, y₂, y₃] (restrictW3 Dr)) +
          (y₁ - z) * (eval ![y₂, y₂, t, t] (restrictW3 Dr) + (-1) * eval ![y₃, y₃, t, t] (restrictW3 Dr))) = 0 := by
        linear_combination h
      exact (mul_eq_zero.mp h').resolve_left hg₀
    · intro y₀ y₁ y₂ y₃ z t
      have h := hstep 1 2 ![y₀, z, t, t, y₁, y₂, y₃, y₂, y₃, t]
      simp only [Fin.sum_univ_four, hD_eval, A10Mat,
        show (1 : Fin 5).succAbove 0 = 0 by decide, show (1 : Fin 5).succAbove 1 = 2 by decide,
        show (1 : Fin 5).succAbove 2 = 3 by decide, show (1 : Fin 5).succAbove 3 = 4 by decide,
        show (2 : Fin 5).succAbove 0 = 0 by decide, show (2 : Fin 5).succAbove 1 = 1 by decide,
        show (2 : Fin 5).succAbove 2 = 3 by decide, show (2 : Fin 5).succAbove 3 = 4 by decide,
        lowW3_vec_w3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at h
      have h' : g₀ * ((-1) * 1 * t * (eval ![y₀, y₁, y₂, y₃] (restrictW3 Dr) - eval ![z, y₁, y₂, y₃] (restrictW3 Dr)) +
          (y₀ - z) * (eval ![t, y₂, y₂, t] (restrictW3 Dr) + (-1) * eval ![t, y₃, y₃, t] (restrictW3 Dr))) = 0 := by
        linear_combination h
      exact (mul_eq_zero.mp h').resolve_left hg₀
    · intro y₀ y₁ y₂ y₃ z t
      have h := hstep 2 3 ![t, y₀, y₀, t, y₁, y₁, t, y₂, y₃, z]
      simp only [Fin.sum_univ_four, hD_eval, A10Mat,
        show (2 : Fin 5).succAbove 0 = 0 by decide, show (2 : Fin 5).succAbove 1 = 1 by decide,
        show (2 : Fin 5).succAbove 2 = 3 by decide, show (2 : Fin 5).succAbove 3 = 4 by decide,
        show (3 : Fin 5).succAbove 0 = 0 by decide, show (3 : Fin 5).succAbove 1 = 1 by decide,
        show (3 : Fin 5).succAbove 2 = 2 by decide, show (3 : Fin 5).succAbove 3 = 4 by decide,
        lowW3_vec_w3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at h
      have h' : g₀ * (1 * t * (eval ![y₀, y₁, y₂, y₃] (restrictW3 Dr) - eval ![y₀, y₁, y₂, z] (restrictW3 Dr)) +
          (y₃ - z) * (eval ![t, y₀, y₀, t] (restrictW3 Dr) + (-1) * eval ![t, y₁, y₁, t] (restrictW3 Dr))) = 0 := by
        linear_combination h
      exact (mul_eq_zero.mp h').resolve_left hg₀
    · intro y₀ y₁ y₂ y₃ z t
      have h := hstep 3 4 ![t, t, y₀, y₀, t, y₁, y₁, y₂, z, y₃]
      simp only [Fin.sum_univ_four, hD_eval, A10Mat,
        show (3 : Fin 5).succAbove 0 = 0 by decide, show (3 : Fin 5).succAbove 1 = 1 by decide,
        show (3 : Fin 5).succAbove 2 = 2 by decide, show (3 : Fin 5).succAbove 3 = 4 by decide,
        show (4 : Fin 5).succAbove 0 = 0 by decide, show (4 : Fin 5).succAbove 1 = 1 by decide,
        show (4 : Fin 5).succAbove 2 = 2 by decide, show (4 : Fin 5).succAbove 3 = 3 by decide,
        lowW3_vec_w3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at h
      have h' : g₀ * ((-1) * 1 * t * (eval ![y₀, y₁, y₂, y₃] (restrictW3 Dr) - eval ![y₀, y₁, z, y₃] (restrictW3 Dr)) +
          (y₂ - z) * (eval ![t, t, y₀, y₀] (restrictW3 Dr) + (-1) * eval ![t, t, y₁, y₁] (restrictW3 Dr))) = 0 := by
        linear_combination h
      exact (mul_eq_zero.mp h').resolve_left hg₀
  refine false_of_dr_core_w3 g D hDr_ne hDr_bot hDr_top
    (dr_van3_of_restrictW3_eq_zero hDr_bot hDr_top hres0) hDr_id ?_
  intro b y₃
  refine ⟨specEta3_w3 b y₃ 1, specEta3_w3_apply b y₃ 1, ?_, ?_⟩
  · intro m h1 h2
    fin_cases b <;> fin_cases m <;>
      first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | (rw [hD_eval, hD_eval]; dsimp [A10Mat, specEta3_w3, predFace_w3]; try ring)
  · fin_cases b <;>
    · rw [hD_eval]; dsimp [A10Mat, specEta3_w3]
      first | (have : -(g₀ * (1 - 0 + 0)) = -g₀ := by ring; rw [this]; exact neg_ne_zero.mpr hg₀)
            | (have : g₀ * (1 - 0 + 0) = g₀ := by ring; rw [this]; exact hg₀)
            | (have : -(g₀ * (1 - y₃ 0 + y₃ 0)) = -g₀ := by ring; rw [this]; exact neg_ne_zero.mpr hg₀)
            | (have : g₀ * (1 - 0 + 0) = g₀ := by ring; rw [this]; exact hg₀)
            | (have : -(g₀ * (y₃ 1 - y₃ 1 + 1)) = -g₀ := by ring; rw [this]; exact neg_ne_zero.mpr hg₀)
            | (have : g₀ * (y₃ 0 - y₃ 0 + 1) = g₀ := by ring; rw [this]; exact hg₀)
            | (ring_nf; simp [hg₀])

set_option maxHeartbeats 800000 in
/-- **Unconditional `Dr` Kill for `P2AltPoly / P1Poly` (`g = (g₀, -g₀, g₀, -g₀)`, ZERO `hDr_van3`!):** -/
theorem false_of_dr_P2Alt_P1_uncond [CharZero K] {g : Fin 4 → K} {g₀ : K} (hg₀ : g₀ ≠ 0)
    (hg0 : g 0 = g₀) (hg1 : g 1 = -g₀) (hg2 : g 2 = g₀) (hg3 : g 3 = -g₀)
    {Dr : MvPolynomial (Vertex 4) K} {r : ℕ} (hr2 : 2 ≤ r)
    (hDr_ne : Dr ≠ 0) (hDr_hom : Dr.IsHomogeneous r)
    (hDr_bot : Dr.degreeOf bot4V = 0) (hDr_top : Dr.degreeOf top4V = 0)
    (hDr_id : ∀ (i j : Fin 5) (η : Vertex 5 → K),
      ∑ q : Fin 4, eval (A10Mat g i (fun k ↦ η (edgeV k)))
            (P1Poly g * pderiv ⟨q.1 + 6, by omega⟩ (P2AltPoly g₀) -
              P2AltPoly g₀ * pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g)) *
          eval (fun v ↦ η (Fin.insertNth (i.succAbove q) false v)) Dr =
        ∑ q : Fin 4, eval (A10Mat g j (fun k ↦ η (edgeV k)))
            (P1Poly g * pderiv ⟨q.1 + 6, by omega⟩ (P2AltPoly g₀) -
              P2AltPoly g₀ * pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g)) *
          eval (fun v ↦ η (Fin.insertNth (j.succAbove q) false v)) Dr) :
    False := by
  let D : Fin 4 → MvPolynomial (Fin 10) K := fun q ↦
    P1Poly g * pderiv ⟨q.1 + 6, by omega⟩ (P2AltPoly g₀) -
      P2AltPoly g₀ * pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g)
  have hP1_eval (w : Fin 10 → K) : eval w (P1Poly g) =
      g₀ * (w 6 - w 7 + w 8 - w 9 + g₀ * (w 0 - w 1 + w 2 + w 3 - w 4 + w 5)) := by
    have hfr10 : (List.finRange 10 : List (Fin 10)) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] := by decide
    unfold P1Poly; rw [map_sum, Fin.sum_univ_def, hfr10]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      map_mul, eval_C, eval_X, uCov10, hg0, hg1, hg2, hg3]; ring
  have hdP2 (q : Fin 4) (w : Fin 10 → K) :
      eval w (pderiv ⟨q.1 + 6, by omega⟩ (P2AltPoly g₀)) = match q with
        | 0 => -(g₀ * (w 3 - w 4 + w 5))
        | 1 => g₀ * (w 1 - w 2 + w 5)
        | 2 => -(g₀ * (w 0 - w 2 + w 4))
        | 3 => g₀ * (w 0 - w 1 + w 3) := by
    fin_cases q <;> · dsimp only [P2AltPoly]; simp [Derivation.leibniz, pderiv_X]; try ring
  have hdP1 (q : Fin 4) (w : Fin 10 → K) :
      eval w (pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g)) = g q := by
    unfold P1Poly; rw [map_sum, map_sum, Finset.sum_eq_single ⟨q.1 + 6, by omega⟩]
    · simp only [Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul, mul_zero, add_zero,
        Pi.single_eq_same, mul_one, eval_C]
      fin_cases q <;> simp [uCov10]
    · intro k _ hk
      simp only [Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul, mul_zero, add_zero,
        Pi.single_eq_of_ne hk, mul_zero, map_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hD_eval (q : Fin 4) (w : Fin 10 → K) :
      eval w (D q) = eval w (P1Poly g) * eval w (pderiv ⟨q.1 + 6, by omega⟩ (P2AltPoly g₀)) -
        eval w (P2AltPoly g₀) * g q := by
    dsimp only [D]; rw [map_sub, map_mul, map_mul, hdP1]
  have hstep (i j : Fin 5) (x : Fin 10 → K) :
      ∑ q : Fin 4, eval (A10Mat g i x) (D q) *
          eval (fun p ↦ x (insFalseW3Idx (i.succAbove q) p)) (restrictW3 Dr) =
        ∑ q : Fin 4, eval (A10Mat g j x) (D q) *
          eval (fun p ↦ x (insFalseW3Idx (j.succAbove q) p)) (restrictW3 Dr) := by
    have h := hDr_id i j (embedEdge x)
    have hfun : (fun k : Fin 10 ↦ embedEdge x (edgeV k)) = x := funext (embedEdge_apply_edgeV x)
    rw [hfun] at h
    simpa only [lowW3_embedEdge_eq, eval_restrictW3] using h
  have hg3_ne : g₀ ^ 3 ≠ 0 := pow_ne_zero 3 hg₀
  have hres0 : restrictW3 Dr = 0 := by
    refine restrictW3_eq_zero_of_four_indep (by omega) (restrictW3_isHomogeneous hDr_hom) ?_ ?_ ?_ ?_
    · -- Slot 0 via `(1, 2)` with `t = -(y₀ + y₁ - z)`
      let P0 : MvPolynomial (Fin 5) K :=
        -((X 0 + X 1 - X 4) ^ 2) + X 0 * X 2 - X 0 * X 3 - X 2 * X 4 + X 3 * X 4
      have hP0_ne : P0 ≠ 0 := fun h0 ↦ by have hv := congrArg (MvPolynomial.eval ![0, 1, 0, 0, 0]) h0; simp [P0] at hv
      have hind := poly_indep_of_quad_mul_w3 (F := restrictW3 Dr) (k := 0) hP0_ne fun y z ↦ by
        let t := -(y 0 + y 1 - z)
        have h := hstep 1 2 ![y 0, z, t, t, y 1, y 2, y 3, y 2, y 3, t]
        simp only [Fin.sum_univ_four, hD_eval, hP1_eval, eval_P2AltPoly, hdP2, A10Mat,
          hg0, hg1, hg2, hg3,
          show (1 : Fin 5).succAbove 0 = 0 by decide, show (1 : Fin 5).succAbove 1 = 2 by decide,
          show (1 : Fin 5).succAbove 2 = 3 by decide, show (1 : Fin 5).succAbove 3 = 4 by decide,
          show (2 : Fin 5).succAbove 0 = 0 by decide, show (2 : Fin 5).succAbove 1 = 1 by decide,
          show (2 : Fin 5).succAbove 2 = 3 by decide, show (2 : Fin 5).succAbove 3 = 4 by decide,
          lowW3_vec_w3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at h
        have hy : (![y 0, y 1, y 2, y 3] : Fin 4 → K) = y := by funext p; fin_cases p <;> rfl
        have hu : (![z, y 1, y 2, y 3] : Fin 4 → K) = update y 0 z := by funext p; fin_cases p <;> simp
        rw [hy, hu] at h
        have hmul_eq : g₀ ^ 3 * (eval ![y 0, y 1, y 2, y 3, z] P0 * (eval y (restrictW3 Dr) - eval (update y 0 z) (restrictW3 Dr))) = 0 := by
          simp only [P0, map_add, map_sub, map_mul, map_neg, map_pow, eval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
          have ht : t = -(y 0 + y 1 - z) := rfl
          rw [ht] at h; linear_combination h
        exact (mul_eq_zero.mp hmul_eq).resolve_left hg3_ne
      intro y₀ y₁ y₂ y₃ z
      have h := hind y₀ y₁ y₂ y₃ z
      have hu : update (![y₀, y₁, y₂, y₃] : Fin 4 → K) 0 z = ![z, y₁, y₂, y₃] := by funext k; fin_cases k <;> simp
      rwa [hu] at h
    · -- Slot 1 via `(0, 1)` with `t = -(y₀ - y₁ + z)`
      let P1 : MvPolynomial (Fin 5) K :=
        (X 0 - X 1 + X 4) ^ 2 + X 1 * X 2 - X 1 * X 3 - X 2 * X 4 + X 3 * X 4
      have hP1_ne : P1 ≠ 0 := fun h0 ↦ by have hv := congrArg (MvPolynomial.eval ![1, 0, 0, 0, 0]) h0; simp [P1] at hv
      have hind := poly_indep_of_quad_mul_w3 (F := restrictW3 Dr) (k := 1) hP1_ne fun y z ↦ by
        let t := -(y 0 - y 1 + z)
        have h := hstep 0 1 ![y 0, y 1, y 2, y 3, z, y 2, y 3, t, t, t]
        simp only [Fin.sum_univ_four, hD_eval, hP1_eval, eval_P2AltPoly, hdP2, A10Mat,
          hg0, hg1, hg2, hg3,
          show (0 : Fin 5).succAbove 0 = 1 by decide, show (0 : Fin 5).succAbove 1 = 2 by decide,
          show (0 : Fin 5).succAbove 2 = 3 by decide, show (0 : Fin 5).succAbove 3 = 4 by decide,
          show (1 : Fin 5).succAbove 0 = 0 by decide, show (1 : Fin 5).succAbove 1 = 2 by decide,
          show (1 : Fin 5).succAbove 2 = 3 by decide, show (1 : Fin 5).succAbove 3 = 4 by decide,
          lowW3_vec_w3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at h
        have hy : (![y 0, y 1, y 2, y 3] : Fin 4 → K) = y := by funext p; fin_cases p <;> rfl
        have hu : (![y 0, z, y 2, y 3] : Fin 4 → K) = update y 1 z := by funext p; fin_cases p <;> simp
        rw [hy, hu] at h
        have hmul_eq : g₀ ^ 3 * (eval ![y 0, y 1, y 2, y 3, z] P1 * (eval y (restrictW3 Dr) - eval (update y 1 z) (restrictW3 Dr))) = 0 := by
          simp only [P1, map_add, map_sub, map_mul, map_pow, eval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
          have ht : t = -(y 0 - y 1 + z) := rfl
          rw [ht] at h; linear_combination h
        exact (mul_eq_zero.mp hmul_eq).resolve_left hg3_ne
      intro y₀ y₁ y₂ y₃ z
      have h := hind y₀ y₁ y₂ y₃ z
      have hu : update (![y₀, y₁, y₂, y₃] : Fin 4 → K) 1 z = ![y₀, z, y₂, y₃] := by funext k; fin_cases k <;> simp
      rwa [hu] at h
    · -- Slot 2 via `(3, 4)` with `t = -(y₂ + y₃ - z)`
      let P2' : MvPolynomial (Fin 5) K :=
        (X 2 + X 3 - X 4) ^ 2 + X 0 * X 2 - X 0 * X 4 - X 1 * X 2 + X 1 * X 4
      have hP2'_ne : P2' ≠ 0 := fun h0 ↦ by have hv := congrArg (MvPolynomial.eval ![0, 0, 0, 1, 0]) h0; simp [P2'] at hv
      have hind := poly_indep_of_quad_mul_w3 (F := restrictW3 Dr) (k := 2) hP2'_ne fun y z ↦ by
        let t := -(y 2 + y 3 - z)
        have h := hstep 3 4 ![t, t, y 0, y 0, t, y 1, y 1, y 2, z, y 3]
        simp only [Fin.sum_univ_four, hD_eval, hP1_eval, eval_P2AltPoly, hdP2, A10Mat,
          hg0, hg1, hg2, hg3,
          show (3 : Fin 5).succAbove 0 = 0 by decide, show (3 : Fin 5).succAbove 1 = 1 by decide,
          show (3 : Fin 5).succAbove 2 = 2 by decide, show (3 : Fin 5).succAbove 3 = 4 by decide,
          show (4 : Fin 5).succAbove 0 = 0 by decide, show (4 : Fin 5).succAbove 1 = 1 by decide,
          show (4 : Fin 5).succAbove 2 = 2 by decide, show (4 : Fin 5).succAbove 3 = 3 by decide,
          lowW3_vec_w3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at h
        have hy : (![y 0, y 1, y 2, y 3] : Fin 4 → K) = y := by funext p; fin_cases p <;> rfl
        have hu : (![y 0, y 1, z, y 3] : Fin 4 → K) = update y 2 z := by funext p; fin_cases p <;> simp
        rw [hy, hu] at h
        have hmul_eq : g₀ ^ 3 * (eval ![y 0, y 1, y 2, y 3, z] P2' * (eval y (restrictW3 Dr) - eval (update y 2 z) (restrictW3 Dr))) = 0 := by
          simp only [P2', map_add, map_sub, map_mul, map_pow, eval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
          have ht : t = -(y 2 + y 3 - z) := rfl
          rw [ht] at h; linear_combination -h
        exact (mul_eq_zero.mp hmul_eq).resolve_left hg3_ne
      intro y₀ y₁ y₂ y₃ z
      have h := hind y₀ y₁ y₂ y₃ z
      have hu : update (![y₀, y₁, y₂, y₃] : Fin 4 → K) 2 z = ![y₀, y₁, z, y₃] := by funext k; fin_cases k <;> simp
      rwa [hu] at h
    · -- Slot 3 via `(2, 3)` with `t = -(y₂ - y₃ + z)`
      let P3' : MvPolynomial (Fin 5) K :=
        -((X 2 - X 3 + X 4) ^ 2) + X 0 * X 3 - X 0 * X 4 - X 1 * X 3 + X 1 * X 4
      have hP3'_ne : P3' ≠ 0 := fun h0 ↦ by have hv := congrArg (MvPolynomial.eval ![0, 0, 1, 0, 0]) h0; simp [P3'] at hv
      have hind := poly_indep_of_quad_mul_w3 (F := restrictW3 Dr) (k := 3) hP3'_ne fun y z ↦ by
        let t := -(y 2 - y 3 + z)
        have h := hstep 2 3 ![t, y 0, y 0, t, y 1, y 1, t, y 2, y 3, z]
        simp only [Fin.sum_univ_four, hD_eval, hP1_eval, eval_P2AltPoly, hdP2, A10Mat,
          hg0, hg1, hg2, hg3,
          show (2 : Fin 5).succAbove 0 = 0 by decide, show (2 : Fin 5).succAbove 1 = 1 by decide,
          show (2 : Fin 5).succAbove 2 = 3 by decide, show (2 : Fin 5).succAbove 3 = 4 by decide,
          show (3 : Fin 5).succAbove 0 = 0 by decide, show (3 : Fin 5).succAbove 1 = 1 by decide,
          show (3 : Fin 5).succAbove 2 = 2 by decide, show (3 : Fin 5).succAbove 3 = 4 by decide,
          lowW3_vec_w3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue] at h
        have hy : (![y 0, y 1, y 2, y 3] : Fin 4 → K) = y := by funext p; fin_cases p <;> rfl
        have hu : (![y 0, y 1, y 2, z] : Fin 4 → K) = update y 3 z := by funext p; fin_cases p <;> simp
        rw [hy, hu] at h
        have hmul_eq : g₀ ^ 3 * (eval ![y 0, y 1, y 2, y 3, z] P3' * (eval y (restrictW3 Dr) - eval (update y 3 z) (restrictW3 Dr))) = 0 := by
          simp only [P3', map_add, map_sub, map_mul, map_neg, map_pow, eval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
          have ht : t = -(y 2 - y 3 + z) := rfl
          rw [ht] at h; linear_combination -h
        exact (mul_eq_zero.mp hmul_eq).resolve_left hg3_ne
      intro y₀ y₁ y₂ y₃ z
      have h := hind y₀ y₁ y₂ y₃ z
      have hu : update (![y₀, y₁, y₂, y₃] : Fin 4 → K) 3 z = ![y₀, y₁, y₂, z] := by funext k; fin_cases k <;> simp
      rwa [hu] at h
  refine false_of_dr_core_w3 g D hDr_ne hDr_bot hDr_top
    (dr_van3_of_restrictW3_eq_zero hDr_bot hDr_top hres0) hDr_id ?_
  intro b y₃
  refine ⟨specEta3_w3 b y₃ 1, specEta3_w3_apply b y₃ 1, ?_, ?_⟩
  · intro m h1 h2
    fin_cases b <;> fin_cases m <;>
      first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | (rw [hD_eval, hD_eval, hP1_eval, hP1_eval, eval_P2AltPoly, eval_P2AltPoly, hdP2, hdP2];
         dsimp [A10Mat, specEta3_w3, predFace_w3]; try (simp only [hg0, hg1, hg2, hg3]; ring))
  · fin_cases b <;>
    · rw [hD_eval, hP1_eval, eval_P2AltPoly, hdP2]
      dsimp [A10Mat, specEta3_w3]; simp only [hg0, hg1, hg2, hg3]
      intro h0; apply hg3_ne
      first | linear_combination h0 | linear_combination -h0

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
