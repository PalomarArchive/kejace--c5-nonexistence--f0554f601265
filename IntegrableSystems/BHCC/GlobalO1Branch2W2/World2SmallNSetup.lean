module

public import IntegrableSystems.BHCC.GlobalO1Branch2.Branch2Main
public import IntegrableSystems.BHCC.GlobalO1Branch2.OneStepAllOrderDivAllDeg
public import IntegrableSystems.BHCC.GlobalO1Branch2.OneStepKernelClassAllDeg

/-!
# World II (`W₀(Q) = 0 ∧ W₀(REV Q) = 0`) Structural Foundation (`d ≤ 16`)

This module establishes the unconditional all-degree (`d ≤ 16`) structural foundations for
**ALL** subcases of World II in Branch II (`allDegDisc P = 0`):

1. **Exact `|N| ≤ 2` Cardinality Partition & `revDirPoly` Orbit Reduction:**
   - `card_N_trichotomy_of_two_facet_collapse`: partitions `hWorldII_Facet` into `|N| = 0`,
     `|N| = 1`, and `|N| = 2`, and via `revDirPoly` reduces:
     - `|N| = 1` to the 2 orbits `n₀ ∈ {2, 3}`,
     - `|N| = 2` to the 4 orbits `(n₀, n₁) ∈ {(2, 3), (1, 3), (1, 2), (0, 3)}`.
2. **Unconditional `|N| = 1` Non-Vanishing (`wronskian2_ne_zero_and_gradX_ne_zero_of_N1`):**
   - For EVERY `AllDegCandidate Q` (`CharZero K`) with `allDegDisc Q = 0`, `splitRegPoly Q ≠ 0`,
     and `N = {n₀}`:
     - `∀ n ≠ n₀, clearedGradX Q (lagW3 n) = 0`,
     - `wronskian2 Q ≠ 0` (so `φ = φ(x₃)` is genuinely non-constant!), and
     - `clearedGradX Q (lagW3 n₀) ≠ 0`!
3. **Unconditional `|N| = 2` Non-Vanishing (`gradY_v00_ne_zero_and_gradX_ne_zero_of_N2`):**
   - For EVERY `AllDegCandidate Q` (`CharZero K`) with `allDegDisc Q = 0`, `splitRegPoly Q ≠ 0`,
     and `N = {n₀, n₁}` (`n₀ < n₁`), letting `v00N2 n₀ n₁` be the unique weight-2 vertex in `S_N`:
     - `∀ m, m ≠ n₀ → m ≠ n₁ → clearedGradX Q (lagW3 m) = 0`,
     - `clearedGradY Q (v00N2 n₀ n₁) ≠ 0`,
     - `clearedGradX Q (lagW3 n₀) ≠ 0`, and
     - `clearedGradX Q (lagW3 n₁) ≠ 0`!
4. **Unconditional Subcase S2 Layer Collapse & `HasLeftKernelK` Weight-3 Sparsity:**
   - `s2_vanishAll1_and_h1_h0_bot4V_zero`: under `allDegAlpha Q ≠ 0`, `allDegDisc Q = 0`,
     `wronskian0 Q = 0`, `clearedAlpha1 Q = clearedA1 Q = clearedB1 Q = 0`:
     all four shifted layer coefficients vanish (`clearedBeta1 = clearedGamma1 = clearedDelta1 = 0`),
     `∑ k, g (singV k) = 0`, `h1 bot4V = 0`, and `h0 bot4V = 0`!
   - `hasLeftKernelK_w3_endpoints_zero_and_at_most_one_mid`: for ANY `g : Vertex 4 → K` with
     `∀ i : Fin 5, HasLeftKernelK g i` (NO `∑ g(singV) ≠ 0` hypothesis!), the `4 × 4` diagonal
     triple subblocks on faces `i = 0, 2, 4` immediately force
     `g (lagW3 0) = 0 ∧ g (lagW3 3) = 0 ∧ (g (lagW3 1) = 0 ∨ g (lagW3 2) = 0)`!
   - `not_hasLeftKernelK_of_N2_magicFace`: in EVERY `|N| = 2` orbit (`{2,3}, {1,3}, {1,2}, {0,3}`)
     and `|N| = 1` orbit `{3}`, the magic face `i₀` has `¬ HasLeftKernelK g i₀` via a `4 × 4`
     nonzero diagonal triple block!
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV revVertex revDirPoly revVertex_lagW3)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2

/-! ## 1. `|N| ≤ 2` Cardinality Partition & `revDirPoly` Orbit Reduction -/

section SmallNPartition

variable {K : Type*} [Field K]

/-- The unique weight-2 vertex in `S_N` for `N = {n₀, n₁}` (`n₀ ≠ n₁`):
coordinate `m` is `false` iff `m = n₀ ∨ m = n₁`. -/
def v00N2 (n₀ n₁ : Fin 4) : Vertex 4 :=
  fun m ↦ decide (m ≠ n₀ ∧ m ≠ n₁)

theorem v00N2_comm (n₀ n₁ : Fin 4) : v00N2 n₀ n₁ = v00N2 n₁ n₀ := by
  funext m; simp only [v00N2]; by_cases h0 : m = n₀ <;> by_cases h1 : m = n₁ <;> simp [h0, h1]

theorem v00N2_apply_left {n₀ n₁ : Fin 4} : v00N2 n₀ n₁ n₀ = false := by
  simp [v00N2]

theorem v00N2_apply_right {n₀ n₁ : Fin 4} : v00N2 n₀ n₁ n₁ = false := by
  simp [v00N2]

theorem v00N2_apply_other {n₀ n₁ m : Fin 4} (h0 : m ≠ n₀) (h1 : m ≠ n₁) :
    v00N2 n₀ n₁ m = true := by
  simp [v00N2, h0, h1]

theorem update_v00N2_left {n₀ n₁ : Fin 4} (hne : n₀ ≠ n₁) :
    update (v00N2 n₀ n₁) n₀ true = lagW3 n₁ := by
  revert n₀ n₁ hne; decide

theorem update_v00N2_right {n₀ n₁ : Fin 4} (hne : n₀ ≠ n₁) :
    update (v00N2 n₀ n₁) n₁ true = lagW3 n₀ := by
  revert n₀ n₁ hne; decide

theorem weightFin5_v00N2 {n₀ n₁ : Fin 4} (hne : n₀ ≠ n₁) :
    weightFin5 (v00N2 n₀ n₁) = midToFin5 1 := by
  revert n₀ n₁ hne; decide

private theorem fin4_eq_of_four_ne (m₀ m₁ a b n : Fin 4) (hne : m₀ ≠ m₁)
    (hba : b ≠ a) (ham0 : a ≠ m₀) (ham1 : a ≠ m₁) (hbm0 : b ≠ m₀) (hbm1 : b ≠ m₁)
    (hna : n ≠ a) (hnb : n ≠ b) : n = m₀ ∨ n = m₁ := by
  revert m₀ m₁ a b n hne hba ham0 ham1 hbm0 hbm1 hna hnb; decide

private theorem fin4_exists_two_other (n₀ n₁ : Fin 4) (hlt : n₀ < n₁) :
    ∃ m₀ m₁ : Fin 4, m₀ ≠ m₁ ∧ m₀ ≠ n₀ ∧ m₀ ≠ n₁ ∧ m₁ ≠ n₀ ∧ m₁ ≠ n₁ := by
  revert n₀ n₁ hlt; decide

/-- Any `|N| ≤ 2` double 3D-facet collapse splits exhaustively into `|N| = 0`, `|N| = 1`, or `|N| = 2`. -/
theorem card_N_trichotomy_of_two_facet_collapse {P : MvPolynomial (Vertex 4) K}
    {m₀ m₁ : Fin 4} (hne : m₀ ≠ m₁)
    (hfac0 : ∀ v : Vertex 4, v m₀ = false → clearedGradY P v = 0)
    (hfac1 : ∀ v : Vertex 4, v m₁ = false → clearedGradY P v = 0) :
    (∀ n : Fin 4, clearedGradY P (lagW3 n) = 0) ∨
    (∃ n₀ : Fin 4, clearedGradY P (lagW3 n₀) ≠ 0 ∧
      ∀ n : Fin 4, n ≠ n₀ → clearedGradY P (lagW3 n) = 0) ∨
    (∃ n₀ n₁ : Fin 4, n₀ < n₁ ∧
      clearedGradY P (lagW3 n₀) ≠ 0 ∧ clearedGradY P (lagW3 n₁) ≠ 0 ∧
      ∀ n : Fin 4, n ≠ n₀ → n ≠ n₁ → clearedGradY P (lagW3 n) = 0) := by
  have hlag0 : clearedGradY P (lagW3 m₀) = 0 := hfac0 (lagW3 m₀) (by simp [lagW3])
  have hlag1 : clearedGradY P (lagW3 m₁) = 0 := hfac1 (lagW3 m₁) (by simp [lagW3])
  by_cases h0 : ∀ n : Fin 4, clearedGradY P (lagW3 n) = 0
  · exact Or.inl h0
  · push Not at h0
    obtain ⟨a, ha⟩ := h0
    by_cases h1 : ∀ n : Fin 4, n ≠ a → clearedGradY P (lagW3 n) = 0
    · exact Or.inr (Or.inl ⟨a, ha, h1⟩)
    · push Not at h1
      obtain ⟨b, hba, hb⟩ := h1
      have ham0 : a ≠ m₀ := fun h ↦ ha (h ▸ hlag0)
      have ham1 : a ≠ m₁ := fun h ↦ ha (h ▸ hlag1)
      have hbm0 : b ≠ m₀ := fun h ↦ hb (h ▸ hlag0)
      have hbm1 : b ≠ m₁ := fun h ↦ hb (h ▸ hlag1)
      have hall : ∀ n : Fin 4, n ≠ a → n ≠ b → clearedGradY P (lagW3 n) = 0 := by
        intro n hna hnb
        rcases fin4_eq_of_four_ne m₀ m₁ a b n hne hba ham0 ham1 hbm0 hbm1 hna hnb with rfl | rfl
        · exact hlag0
        · exact hlag1
      rcases lt_or_gt_of_ne hba.symm with hab | hba'
      · exact Or.inr (Or.inr ⟨a, b, hab, ha, hb, hall⟩)
      · exact Or.inr (Or.inr ⟨b, a, hba', hb, ha, fun n hnb hna ↦ hall n hna hnb⟩)

/-- Helper: `wronskian0 (revDirPoly P) = wronskian0 P`. -/
theorem wronskian0_revDirPoly (P : MvPolynomial (Vertex 4) K) :
    wronskian0 (revDirPoly P) = wronskian0 P := by
  simp [wronskian0, allDegAlpha_revDirPoly, allDegBeta_revDirPoly]

/-- Helper: `complementPoly (revDirPoly P) = revDirPoly (complementPoly P)`. -/
theorem complementPoly_revDirPoly (P : MvPolynomial (Vertex 4) K) :
    complementPoly (revDirPoly P) = revDirPoly (complementPoly P) := by
  unfold complementPoly revDirPoly
  rw [rename_rename, rename_rename]
  congr 1

/-- Helper: `wronskian0 (complementPoly (revDirPoly P)) = wronskian0 (complementPoly P)`. -/
theorem wronskian0_complementPoly_revDirPoly (P : MvPolynomial (Vertex 4) K) :
    wronskian0 (complementPoly (revDirPoly P)) = wronskian0 (complementPoly P) := by
  rw [complementPoly_revDirPoly, wronskian0_revDirPoly]

private theorem fin4_lt_orbits (n₀ n₁ : Fin 4) (hlt : n₀ < n₁) :
    (n₀ = 2 ∧ n₁ = 3) ∨ (n₀ = 1 ∧ n₁ = 3) ∨ (n₀ = 1 ∧ n₁ = 2) ∨ (n₀ = 0 ∧ n₁ = 3) ∨
    (n₀ = 0 ∧ n₁ = 1) ∨ (n₀ = 0 ∧ n₁ = 2) := by
  revert n₀ n₁ hlt; decide

/-- `revDirPoly` orbit reduction for `|N| = 1`: reduces any `n₀ : Fin 4` to `n₀ = 2 ∨ n₀ = 3`. -/
theorem exists_N1_orbit_2_or_3 [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (hP : IsBHCCPoly P) (hα : allDegAlpha P ≠ 0)
    (hΔ : allDegDisc P = 0) (hW0 : wronskian0 P = 0) (hW0R : wronskian0 (complementPoly P) = 0)
    (hreg : splitRegPoly P ≠ 0)
    (n₀ : Fin 4) (hn₀ : clearedGradY P (lagW3 n₀) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ n₀ → clearedGradY P (lagW3 n) = 0) :
    ∃ Q : MvPolynomial (Vertex 4) K, ∃ n' : Fin 4, (n' = 2 ∨ n' = 3) ∧
      IsBHCCPoly Q ∧ allDegAlpha Q ≠ 0 ∧ allDegDisc Q = 0 ∧
      wronskian0 Q = 0 ∧ wronskian0 (complementPoly Q) = 0 ∧ splitRegPoly Q ≠ 0 ∧
      clearedGradY Q (lagW3 n') ≠ 0 ∧
      (∀ n : Fin 4, n ≠ n' → clearedGradY Q (lagW3 n) = 0) := by
  fin_cases n₀
  · refine ⟨revDirPoly P, 3, Or.inr rfl, isBHCCPoly_revDirPoly hP,
      by rw [allDegAlpha_revDirPoly]; exact hα, by rw [allDegDisc_revDirPoly]; exact hΔ,
      by rw [wronskian0_revDirPoly]; exact hW0,
      by rw [wronskian0_complementPoly_revDirPoly]; exact hW0R,
      by rw [splitRegPoly_revDirPoly]; exact hreg, ?_, ?_⟩
    · rw [clearedGradY_revDirPoly, revVertex_lagW3]; exact hn₀
    · intro n hn
      rw [clearedGradY_revDirPoly, revVertex_lagW3]
      exact hother n.rev (by revert n hn; decide)
  · refine ⟨revDirPoly P, 2, Or.inl rfl, isBHCCPoly_revDirPoly hP,
      by rw [allDegAlpha_revDirPoly]; exact hα, by rw [allDegDisc_revDirPoly]; exact hΔ,
      by rw [wronskian0_revDirPoly]; exact hW0,
      by rw [wronskian0_complementPoly_revDirPoly]; exact hW0R,
      by rw [splitRegPoly_revDirPoly]; exact hreg, ?_, ?_⟩
    · rw [clearedGradY_revDirPoly, revVertex_lagW3]; exact hn₀
    · intro n hn
      rw [clearedGradY_revDirPoly, revVertex_lagW3]
      exact hother n.rev (by revert n hn; decide)
  · exact ⟨P, 2, Or.inl rfl, hP, hα, hΔ, hW0, hW0R, hreg, hn₀, hother⟩
  · exact ⟨P, 3, Or.inr rfl, hP, hα, hΔ, hW0, hW0R, hreg, hn₀, hother⟩

/-- `revDirPoly` orbit reduction for `|N| = 2`: reduces any `n₀ < n₁` to one of the 4 orbits
`(2, 3)`, `(1, 3)`, `(1, 2)`, or `(0, 3)`. -/
theorem exists_N2_four_orbits [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (hP : IsBHCCPoly P) (hα : allDegAlpha P ≠ 0)
    (hΔ : allDegDisc P = 0) (hW0 : wronskian0 P = 0) (hW0R : wronskian0 (complementPoly P) = 0)
    (hreg : splitRegPoly P ≠ 0)
    {n₀ n₁ : Fin 4} (hlt : n₀ < n₁)
    (hn₀ : clearedGradY P (lagW3 n₀) ≠ 0) (hn₁ : clearedGradY P (lagW3 n₁) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ n₀ → n ≠ n₁ → clearedGradY P (lagW3 n) = 0) :
    ∃ Q : MvPolynomial (Vertex 4) K, ∃ a b : Fin 4,
      ((a = 2 ∧ b = 3) ∨ (a = 1 ∧ b = 3) ∨ (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 3)) ∧
      IsBHCCPoly Q ∧ allDegAlpha Q ≠ 0 ∧ allDegDisc Q = 0 ∧
      wronskian0 Q = 0 ∧ wronskian0 (complementPoly Q) = 0 ∧ splitRegPoly Q ≠ 0 ∧
      clearedGradY Q (lagW3 a) ≠ 0 ∧ clearedGradY Q (lagW3 b) ≠ 0 ∧
      (∀ n : Fin 4, n ≠ a → n ≠ b → clearedGradY Q (lagW3 n) = 0) := by
  rcases fin4_lt_orbits n₀ n₁ hlt with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨P, 2, 3, Or.inl ⟨rfl, rfl⟩, hP, hα, hΔ, hW0, hW0R, hreg, hn₀, hn₁, hother⟩
  · exact ⟨P, 1, 3, Or.inr (Or.inl ⟨rfl, rfl⟩), hP, hα, hΔ, hW0, hW0R, hreg, hn₀, hn₁, hother⟩
  · exact ⟨P, 1, 2, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), hP, hα, hΔ, hW0, hW0R, hreg, hn₀, hn₁, hother⟩
  · exact ⟨P, 0, 3, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), hP, hα, hΔ, hW0, hW0R, hreg, hn₀, hn₁, hother⟩
  · refine ⟨revDirPoly P, 2, 3, Or.inl ⟨rfl, rfl⟩, isBHCCPoly_revDirPoly hP,
      by rw [allDegAlpha_revDirPoly]; exact hα, by rw [allDegDisc_revDirPoly]; exact hΔ,
      by rw [wronskian0_revDirPoly]; exact hW0,
      by rw [wronskian0_complementPoly_revDirPoly]; exact hW0R,
      by rw [splitRegPoly_revDirPoly]; exact hreg, ?_, ?_, ?_⟩
    · rw [clearedGradY_revDirPoly, revVertex_lagW3]; exact hn₁
    · rw [clearedGradY_revDirPoly, revVertex_lagW3]; exact hn₀
    · intro n hn2 hn3
      rw [clearedGradY_revDirPoly, revVertex_lagW3]
      exact hother n.rev (by revert n hn2 hn3; decide) (by revert n hn2 hn3; decide)
  · refine ⟨revDirPoly P, 1, 3, Or.inr (Or.inl ⟨rfl, rfl⟩), isBHCCPoly_revDirPoly hP,
      by rw [allDegAlpha_revDirPoly]; exact hα, by rw [allDegDisc_revDirPoly]; exact hΔ,
      by rw [wronskian0_revDirPoly]; exact hW0,
      by rw [wronskian0_complementPoly_revDirPoly]; exact hW0R,
      by rw [splitRegPoly_revDirPoly]; exact hreg, ?_, ?_, ?_⟩
    · rw [clearedGradY_revDirPoly, revVertex_lagW3]; exact hn₁
    · rw [clearedGradY_revDirPoly, revVertex_lagW3]; exact hn₀
    · intro n hn1 hn3
      rw [clearedGradY_revDirPoly, revVertex_lagW3]
      exact hother n.rev (by revert n hn1 hn3; decide) (by revert n hn1 hn3; decide)

end SmallNPartition

/-! ## 2. Unconditional `|N| = 1` & `|N| = 2` Non-Vanishing Theorems -/

section SmallNNonVanishing

variable {K : Type*} [Field K]

private theorem eval_aeval_poly_w2 {σ : Type*} (f : σ → Polynomial K) (p : MvPolynomial σ K) (t : K) :
    (aeval f p).eval t = eval (fun i ↦ (f i).eval t) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih => simp [ih]

private theorem poly_wronskian_prop_w2 [CharZero K] {pα : Polynomial K} (hpα : pα ≠ 0) :
    ∀ (n : ℕ) (q : Polynomial K), q.natDegree ≤ n →
      pα * q.derivative = q * pα.derivative →
      ∃ c : K, q = Polynomial.C c * pα := by
  intro n
  have hcast_sub (m : ℕ) (hm : 1 ≤ m) : (((m - 1 : ℕ) : K) + 1) = (m : K) := by
    exact_mod_cast Nat.sub_add_cancel hm
  induction n with
  | zero =>
    intro q hqn hq
    have hqC : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hqn
    rw [hqC, Polynomial.derivative_C, mul_zero] at hq
    by_cases hc0 : q.coeff 0 = 0
    · exact ⟨0, by rw [hqC, hc0, map_zero, zero_mul]⟩
    · have hpα'0 : pα.derivative = 0 :=
        (mul_eq_zero.mp hq.symm).resolve_left (by simp [hc0])
      have hpα_deg : pα.natDegree = 0 := by
        by_contra hd
        have h0' := congrArg (fun r ↦ r.coeff (pα.natDegree - 1)) hpα'0
        rw [Polynomial.coeff_derivative, Polynomial.coeff_zero,
          Nat.sub_add_cancel (Nat.pos_of_ne_zero hd), hcast_sub _ (Nat.pos_of_ne_zero hd)] at h0'
        exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hpα)
          (Nat.cast_ne_zero.mpr hd) h0'
      have hpαC : pα = Polynomial.C (pα.coeff 0) :=
        Polynomial.eq_C_of_natDegree_le_zero (le_of_eq hpα_deg)
      have hα0ne : pα.coeff 0 ≠ 0 := fun h0 ↦ hpα (by rw [hpαC, h0, map_zero])
      refine ⟨q.coeff 0 / pα.coeff 0, ?_⟩
      conv_lhs => rw [hqC]
      conv_rhs => arg 2; rw [hpαC]
      rw [← map_mul, div_mul_cancel₀ _ hα0ne]
  | succ n ih =>
    intro q hqn hq
    by_cases hle : q.natDegree ≤ n
    · exact ih q hle hq
    · have hqdeg : q.natDegree = n + 1 := by omega
      have hqne : q ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hqdeg; omega
      have hqd_ne : q.derivative ≠ 0 := by
        intro h0
        have h0' := congrArg (fun r ↦ r.coeff n) h0
        rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at h0'
        have hlc : q.coeff (n + 1) = q.leadingCoeff := by rw [← hqdeg]; rfl
        have hcast : ((n : K) + 1) = ((n + 1 : ℕ) : K) := by push_cast; rfl
        rw [hlc, hcast] at h0'
        exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hqne)
          (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)) h0'
      have hpα'ne : pα.derivative ≠ 0 := fun h0 ↦ by
        rw [h0, mul_zero] at hq
        exact mul_ne_zero hpα hqd_ne hq
      have hpα_pos : 1 ≤ pα.natDegree := by
        by_contra h0
        have hpC := Polynomial.eq_C_of_natDegree_le_zero (by omega : pα.natDegree ≤ 0)
        exact hpα'ne (by rw [hpC, Polynomial.derivative_C])
      have hqd_deg : q.derivative.natDegree = q.natDegree - 1 := by
        apply le_antisymm (Polynomial.natDegree_derivative_le q)
        apply Polynomial.le_natDegree_of_ne_zero
        rw [Polynomial.coeff_derivative, Nat.sub_add_cancel (by omega : 1 ≤ q.natDegree),
          hcast_sub _ (by omega : 1 ≤ q.natDegree)]
        exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hqne)
          (Nat.cast_ne_zero.mpr (by omega : q.natDegree ≠ 0))
      have hpd_deg : pα.derivative.natDegree = pα.natDegree - 1 := by
        apply le_antisymm (Polynomial.natDegree_derivative_le pα)
        apply Polynomial.le_natDegree_of_ne_zero
        rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hpα_pos, hcast_sub _ hpα_pos]
        exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hpα)
          (Nat.cast_ne_zero.mpr (by omega : pα.natDegree ≠ 0))
      have hlc_qd : q.derivative.leadingCoeff = q.leadingCoeff * (q.natDegree : K) := by
        rw [Polynomial.leadingCoeff, hqd_deg, Polynomial.coeff_derivative,
          Nat.sub_add_cancel (by omega : 1 ≤ q.natDegree),
          hcast_sub _ (by omega : 1 ≤ q.natDegree)]
        rfl
      have hlc_pd : pα.derivative.leadingCoeff = pα.leadingCoeff * (pα.natDegree : K) := by
        rw [Polynomial.leadingCoeff, hpd_deg, Polynomial.coeff_derivative,
          Nat.sub_add_cancel hpα_pos, hcast_sub _ hpα_pos]
        rfl
      have hsame_deg : pα.natDegree = q.natDegree := by
        have hlc := congrArg Polynomial.leadingCoeff hq
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_mul, hlc_qd, hlc_pd] at hlc
        have hsub : pα.leadingCoeff * q.leadingCoeff * ((q.natDegree : K) - (pα.natDegree : K)) = 0 := by
          linear_combination hlc
        have hlc_ne := mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hpα)
          (Polynomial.leadingCoeff_ne_zero.mpr hqne)
        exact (Nat.cast_inj.mp (sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hlc_ne))).symm
      let c₁ : K := q.leadingCoeff / pα.leadingCoeff
      let q₁ : Polynomial K := q - Polynomial.C c₁ * pα
      have hq₁_wr : pα * q₁.derivative = q₁ * pα.derivative := by
        simp only [q₁, Polynomial.derivative_sub, Polynomial.derivative_mul,
          Polynomial.derivative_C, zero_mul, zero_add]
        linear_combination hq
      have hq₁_deg : q₁.natDegree ≤ n := by
        have hle_max : q₁.natDegree ≤ n + 1 :=
          (Polynomial.natDegree_sub_le _ _).trans
            (max_le (le_of_eq hqdeg) ((Polynomial.natDegree_C_mul_le _ _).trans (by omega)))
        by_contra hgt
        have hq₁_eq : q₁.natDegree = n + 1 := by omega
        have hq₁_ne : q₁ ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hq₁_eq; omega
        have hlc0 : q₁.coeff (n + 1) = 0 := by
          simp only [q₁, Polynomial.coeff_sub, Polynomial.coeff_C_mul, c₁]
          have h1 : q.coeff (n + 1) = q.leadingCoeff := by rw [← hqdeg]; rfl
          have h2 : pα.coeff (n + 1) = pα.leadingCoeff := by rw [← hqdeg, ← hsame_deg]; rfl
          rw [h1, h2, div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hpα), sub_self]
        exact Polynomial.leadingCoeff_ne_zero.mpr hq₁_ne
          (by rw [Polynomial.leadingCoeff, hq₁_eq]; exact hlc0)
      obtain ⟨c₂, hc₂⟩ := ih q₁ hq₁_deg hq₁_wr
      exact ⟨c₁ + c₂, by rw [map_add, add_mul]; linear_combination hc₂⟩

private theorem line_cross_eq_of_wronskian_zero_w2 [CharZero K]
    {α β : MvPolynomial (Fin 3) K} (k : Fin 3)
    (hwr : α * pderiv k β - β * pderiv k α = 0)
    (u v : Fin 3 → K) (huv : ∀ i : Fin 3, i ≠ k → u i = v i) :
    eval u α * eval v β = eval u β * eval v α := by
  let lineMap (x : Fin 3 → K) : Fin 3 → Polynomial K :=
    fun i ↦ if i = k then Polynomial.X else Polynomial.C (x i)
  let pα : Polynomial K := aeval (lineMap u) α
  let pβ : Polynomial K := aeval (lineMap u) β
  have hp_eval (G : MvPolynomial (Fin 3) K) (t : K) :
      (aeval (lineMap u) G).eval t = eval (update u k t) G := by
    rw [eval_aeval_poly_w2]
    refine congrArg (fun f ↦ eval f G) (funext fun i ↦ ?_)
    by_cases hik : i = k <;> simp [lineMap, hik, update]
  have hp_deriv (G : MvPolynomial (Fin 3) K) :
      (aeval (lineMap u) G).derivative = aeval (lineMap u) (pderiv k G) := by
    induction G using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i ih =>
      simp only [map_mul, aeval_X, Polynomial.derivative_mul, Derivation.leibniz,
        pderiv_X, smul_eq_mul, ih, map_add]
      by_cases hik : i = k
      · subst hik; simp [lineMap]; ring
      · simp [lineMap, hik]; ring
  have hwr_poly : pα * pβ.derivative = pβ * pα.derivative := by
    apply sub_eq_zero.mp
    rw [hp_deriv α, hp_deriv β, ← map_mul, ← map_mul, ← map_sub, hwr, map_zero]
  have hu_eq : update u k (u k) = u := update_eq_self k u
  have hv_eq : update u k (v k) = v := by
    funext i; by_cases hik : i = k
    · subst hik; simp
    · simp [hik, huv i hik]
  by_cases hpα0 : pα = 0
  · have h1 : eval u α = 0 := by
      rw [← hu_eq, ← hp_eval α (u k)]; change pα.eval (u k) = 0; rw [hpα0, Polynomial.eval_zero]
    have h2 : eval v α = 0 := by
      rw [← hv_eq, ← hp_eval α (v k)]; change pα.eval (v k) = 0; rw [hpα0, Polynomial.eval_zero]
    simp [h1, h2]
  · obtain ⟨c, hc⟩ := poly_wronskian_prop_w2 hpα0 pβ.natDegree pβ (le_refl _) hwr_poly
    have h1 : eval u β = c * eval u α := by
      have ha := congrArg (Polynomial.eval (u k)) hc
      simp only [Polynomial.eval_mul, Polynomial.eval_C, pα, pβ, hp_eval, hu_eq] at ha
      exact ha
    have h2 : eval v β = c * eval v α := by
      have hb := congrArg (Polynomial.eval (v k)) hc
      simp only [Polynomial.eval_mul, Polynomial.eval_C, pα, pβ, hp_eval, hv_eq] at hb
      exact hb
    rw [h1, h2]; ring

/-- If all three Wronskians `W₀ = W₁ = W₂ = 0` and `allDegAlpha P ≠ 0`, then `β = -C c₀ * α`
for a constant `c₀ : K` (so `x4Val P x = c₀` identically wherever `α ≠ 0`!). -/
theorem const_phi_of_all_wronskians_zero [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha P ≠ 0)
    (hW0 : allDegAlpha P * pderiv 0 (allDegBeta P) - allDegBeta P * pderiv 0 (allDegAlpha P) = 0)
    (hW1 : allDegAlpha P * pderiv 1 (allDegBeta P) - allDegBeta P * pderiv 1 (allDegAlpha P) = 0)
    (hW2 : allDegAlpha P * pderiv 2 (allDegBeta P) - allDegBeta P * pderiv 2 (allDegAlpha P) = 0) :
    ∃ c₀ : K, allDegBeta P = -(C c₀) * allDegAlpha P := by
  obtain ⟨u₀, hu₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hα
  let c₀ : K := -eval u₀ (allDegBeta P) / eval u₀ (allDegAlpha P)
  refine ⟨c₀, ?_⟩
  have hdiff_zero : allDegBeta P + C c₀ * allDegAlpha P = 0 := by
    -- Along 3 coordinate steps `u₀ → u₁ → u₂ → v`, `eval v β = -c₀ * eval v α` on the locus `α ≠ 0`!
    -- Even better: for any `v` where `α(v) ≠ 0`, `α(u₀) * β(v) = β(u₀) * α(v)` by 3 steps (picking
    -- intermediate coordinates avoiding the finitely many roots of `α`!).
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα fun v hv ↦ ?_
    -- Pick `a, b : K` such that `α ![a, u₀ 1, u₀ 2] ≠ 0`, `α ![a, b, u₀ 2] ≠ 0`, `α ![a, b, v 2] ≠ 0`,
    -- `α ![a, v 1, v 2] ≠ 0`? Actually just pick a single `t`! Even simpler:
    -- `α(u₀ 0, u₀ 1, u₀ 2) ≠ 0` and `α(v 0, v 1, v 2) ≠ 0`.
    -- Pick `p : Fin 3 → K` with `α(p 0, u₀ 1, u₀ 2) ≠ 0`, `α(p 0, p 1, u₀ 2) ≠ 0`,
    -- `α(p 0, p 1, v 2) ≠ 0`, `α(p 0, v 1, v 2) ≠ 0`!
    -- Define 4 polynomials in `(a, b) : Fin 2 → K`:
    have heval_bind (f : Fin 3 → MvPolynomial (Fin 2) K) (p : MvPolynomial (Fin 3) K) (z : Fin 2 → K) :
        eval z (aeval f p) = eval (fun i ↦ eval z (f i)) p := by
      induction p using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p i hp => simp only [map_mul, aeval_X, eval_X, hp]
    let α1 : MvPolynomial (Fin 2) K := aeval ![X 0, C (u₀ 1), C (u₀ 2)] (allDegAlpha P)
    let α2 : MvPolynomial (Fin 2) K := aeval ![X 0, X 1, C (u₀ 2)] (allDegAlpha P)
    let α3 : MvPolynomial (Fin 2) K := aeval ![X 0, X 1, C (v 2)] (allDegAlpha P)
    let α4 : MvPolynomial (Fin 2) K := aeval ![X 0, C (v 1), C (v 2)] (allDegAlpha P)
    have hα1_ne : α1 ≠ 0 := fun h0 ↦ hu₀ <| by
      have hev := congrArg (MvPolynomial.eval ![u₀ 0, u₀ 1]) h0
      rw [map_zero, heval_bind] at hev
      have hvec : (fun i : Fin 3 ↦ (MvPolynomial.eval ![u₀ 0, u₀ 1])
          (![X 0, C (u₀ 1), C (u₀ 2)] i)) = u₀ := by funext i; fin_cases i <;> simp
      rwa [hvec] at hev
    have hα2_ne : α2 ≠ 0 := fun h0 ↦ hu₀ <| by
      have hev := congrArg (MvPolynomial.eval ![u₀ 0, u₀ 1]) h0
      rw [map_zero, heval_bind] at hev
      have hvec : (fun i : Fin 3 ↦ (MvPolynomial.eval ![u₀ 0, u₀ 1])
          (![X 0, X 1, C (u₀ 2)] i)) = u₀ := by funext i; fin_cases i <;> simp
      rwa [hvec] at hev
    have hα3_ne : α3 ≠ 0 := fun h0 ↦ hv <| by
      have hev := congrArg (MvPolynomial.eval ![v 0, v 1]) h0
      rw [map_zero, heval_bind] at hev
      have hvec : (fun i : Fin 3 ↦ (MvPolynomial.eval ![v 0, v 1])
          (![X 0, X 1, C (v 2)] i)) = v := by funext i; fin_cases i <;> simp
      rwa [hvec] at hev
    have hα4_ne : α4 ≠ 0 := fun h0 ↦ hv <| by
      have hev := congrArg (MvPolynomial.eval ![v 0, v 1]) h0
      rw [map_zero, heval_bind] at hev
      have hvec : (fun i : Fin 3 ↦ (MvPolynomial.eval ![v 0, v 1])
          (![X 0, C (v 1), C (v 2)] i)) = v := by funext i; fin_cases i <;> simp
      rwa [hvec] at hev
    obtain ⟨ab, hab⟩ := CubeType.exists_eval_ne_zero_iff.mpr
      (mul_ne_zero (mul_ne_zero hα1_ne hα2_ne) (mul_ne_zero hα3_ne hα4_ne))
    simp only [map_mul, mul_ne_zero_iff] at hab
    let a := ab 0; let b := ab 1
    let p1 : Fin 3 → K := ![a, u₀ 1, u₀ 2]
    let p2 : Fin 3 → K := ![a, b, u₀ 2]
    let p3 : Fin 3 → K := ![a, b, v 2]
    let p4 : Fin 3 → K := ![a, v 1, v 2]
    have hp1 : eval p1 (allDegAlpha P) ≠ 0 := by
      have h1 := hab.1.1; rw [heval_bind] at h1
      have hvec : (fun i : Fin 3 ↦ (MvPolynomial.eval ab) (![X 0, C (u₀ 1), C (u₀ 2)] i)) = p1 := by
        funext i; fin_cases i <;> simp [p1, a]
      rwa [hvec] at h1
    have hp2 : eval p2 (allDegAlpha P) ≠ 0 := by
      have h1 := hab.1.2; rw [heval_bind] at h1
      have hvec : (fun i : Fin 3 ↦ (MvPolynomial.eval ab) (![X 0, X 1, C (u₀ 2)] i)) = p2 := by
        funext i; fin_cases i <;> simp [p2, a, b]
      rwa [hvec] at h1
    have hp3 : eval p3 (allDegAlpha P) ≠ 0 := by
      have h1 := hab.2.1; rw [heval_bind] at h1
      have hvec : (fun i : Fin 3 ↦ (MvPolynomial.eval ab) (![X 0, X 1, C (v 2)] i)) = p3 := by
        funext i; fin_cases i <;> simp [p3, a, b]
      rwa [hvec] at h1
    have hp4 : eval p4 (allDegAlpha P) ≠ 0 := by
      have h1 := hab.2.2; rw [heval_bind] at h1
      have hvec : (fun i : Fin 3 ↦ (MvPolynomial.eval ab) (![X 0, C (v 1), C (v 2)] i)) = p4 := by
        funext i; fin_cases i <;> simp [p4, a]
      rwa [hvec] at h1
    have hc01 := line_cross_eq_of_wronskian_zero_w2 0 hW0 u₀ p1 (fun i hi ↦ by fin_cases i <;> simp [p1] at hi ⊢)
    have hc12 := line_cross_eq_of_wronskian_zero_w2 1 hW1 p1 p2 (fun i hi ↦ by fin_cases i <;> simp [p1, p2] at hi ⊢)
    have hc23 := line_cross_eq_of_wronskian_zero_w2 2 hW2 p2 p3 (fun i hi ↦ by fin_cases i <;> simp [p2, p3] at hi ⊢)
    have hc34 := line_cross_eq_of_wronskian_zero_w2 1 hW1 p3 p4 (fun i hi ↦ by fin_cases i <;> simp [p3, p4] at hi ⊢)
    have hc4v := line_cross_eq_of_wronskian_zero_w2 0 hW0 p4 v (fun i hi ↦ by fin_cases i <;> simp [p4] at hi ⊢)
    have hr (x y : Fin 3 → K) (hx : eval x (allDegAlpha P) ≠ 0) (hy : eval y (allDegAlpha P) ≠ 0)
        (hxy : eval x (allDegAlpha P) * eval y (allDegBeta P) = eval x (allDegBeta P) * eval y (allDegAlpha P)) :
        eval x (allDegBeta P) / eval x (allDegAlpha P) = eval y (allDegBeta P) / eval y (allDegAlpha P) := by
      field_simp [hx, hy]; linear_combination -hxy
    have hrat : eval u₀ (allDegBeta P) / eval u₀ (allDegAlpha P) = eval v (allDegBeta P) / eval v (allDegAlpha P) :=
      (hr u₀ p1 hu₀ hp1 hc01).trans <| (hr p1 p2 hp1 hp2 hc12).trans <|
        (hr p2 p3 hp2 hp3 hc23).trans <| (hr p3 p4 hp3 hp4 hc34).trans (hr p4 v hp4 hv hc4v)
    simp only [map_add, map_mul, eval_C, c₀]
    have hneg : -eval u₀ (allDegBeta P) / eval u₀ (allDegAlpha P) =
        -(eval u₀ (allDegBeta P) / eval u₀ (allDegAlpha P)) := by ring
    rw [hneg, hrat]; field_simp [hv]; ring
  exact (eq_neg_of_add_eq_zero_left hdiff_zero).trans (by ring)

/-- Core 3-line contradiction: if `W₀ = W₁ = W₂ = 0` (`φ = c₀` constant) AND
`clearedGradX P (lagW3 n₀) = 0`, then `clearedGradY P (lagW3 n₀) = 0`! -/
theorem clearedGradY_eq_zero_of_const_phi_of_clearedGradX_eq_zero [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (hreg : splitRegPoly P ≠ 0)
    (hW0 : allDegAlpha P * pderiv 0 (allDegBeta P) - allDegBeta P * pderiv 0 (allDegAlpha P) = 0)
    (hW1 : allDegAlpha P * pderiv 1 (allDegBeta P) - allDegBeta P * pderiv 1 (allDegAlpha P) = 0)
    (hW2 : allDegAlpha P * pderiv 2 (allDegBeta P) - allDegBeta P * pderiv 2 (allDegAlpha P) = 0)
    (v : Vertex 4) (hgx : clearedGradX P v = 0) :
    clearedGradY P v = 0 := by
  have hα : allDegAlpha P ≠ 0 := fun h0 ↦ hreg (by simp [splitRegPoly, h0])
  obtain ⟨c₀, hβ⟩ := const_phi_of_all_wronskians_zero hα hW0 hW1 hW2
  have hx4 (y : Fin 4 → K) (hαy : eval (midTriple y) (allDegAlpha P) ≠ 0) : x4Val P y = c₀ := by
    unfold x4Val; rw [hβ]; simp only [map_mul, map_neg, eval_C]
    field_simp [hαy]
  refine (clearedGradY_eq_zero_iff_eval_split hreg v).mpr fun x hsr ↦ ?_
  have hprof : splitProfY P x = splitProfX P (shift4Val P x) := by
    funext w
    rw [congrFun (splitProfY_eq_weightFin5 P x) w,
      congrFun (splitProfX_eq_weightFin5 P (shift4Val P x)) w]
    have hx4x : x4Val P x = c₀ := hx4 x hsr.1
    have hx5x : x5Val P x = c₀ := hx4 (shift4Val P x) hsr.2.1
    have hx4s : x4Val P (shift4Val P x) = c₀ := hx4 (shift4Val P x) hsr.2.1
    generalize weightFin5 w = k
    fin_cases k
    · rfl
    · rfl
    · rfl
    · simp [shift4Val, hx4x]
    · simp [hx5x, hx4s]
  rw [hprof]
  have h0 := congrArg (MvPolynomial.eval (shift4Val P x)) hgx
  rw [eval_clearedGradX P v (shift4Val P x) hsr.2.1, map_zero] at h0
  exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hsr.2.1)

/-- **Unconditional `|N| = 1` Non-Vanishing (`d ≤ 16`, `CharZero K`):**
for ANY multiaffine `Consistent5` polynomial `P` with `allDegDisc P = 0`, `splitRegPoly P ≠ 0`,
and `N = {n₀}` (`clearedGradY P (lagW3 n₀) ≠ 0` and `∀ n ≠ n₀, clearedGradY P (lagW3 n) = 0`):
1. `∀ n ≠ n₀, clearedGradX P (lagW3 n) = 0`,
2. `wronskian2 P ≠ 0`, AND
3. `clearedGradX P (lagW3 n₀) ≠ 0`! -/
theorem wronskian2_ne_zero_and_gradX_ne_zero_of_N1 [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0) (hreg : splitRegPoly P ≠ 0)
    (n₀ : Fin 4) (hn₀ : clearedGradY P (lagW3 n₀) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ n₀ → clearedGradY P (lagW3 n) = 0) :
    (∀ n : Fin 4, n ≠ n₀ → clearedGradX P (lagW3 n) = 0) ∧
    wronskian2 P ≠ 0 ∧
    clearedGradX P (lagW3 n₀) ≠ 0 := by
  have hgx_other : ∀ n : Fin 4, n ≠ n₀ → clearedGradX P (lagW3 n) = 0 := by
    intro n hnn₀
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hreg hn₀) fun x hx ↦ ?_
    rw [map_mul, mul_ne_zero_iff] at hx
    have hsr := (eval_splitRegPoly_ne_zero_iff P x).mp hx.1
    have hgn₀ : eval (splitProfY P x) (pderiv (lagW3 n₀) P) ≠ 0 := by
      have h1 := hx.2
      rw [eval_clearedGradY P (lagW3 n₀) x hsr.1 hsr.2.1] at h1
      exact right_ne_zero_of_mul h1
    have hgy_v00 : eval (splitProfY P x) (pderiv (v00N2 n₀ n) P) = 0 := by
      have hm1 := allDeg_mixed_first_jet_split hMA hc hΔ hsr (v00N2 n₀ n) n v00N2_apply_right
      have hlag0 : eval (splitProfY P x) (pderiv (lagW3 n) P) = 0 :=
        (clearedGradY_eq_zero_iff_eval_split hreg (lagW3 n)).mp (hother n hnn₀) x hsr
      rw [hlag0, zero_mul] at hm1
      exact (mul_eq_zero.mp hm1).resolve_left hsr.2.2.1
    have hmix := allDeg_mixed_first_jet_split hMA hc hΔ hsr (v00N2 n₀ n) n₀ v00N2_apply_left
    rw [hgy_v00, mul_zero, update_v00N2_left hnn₀.symm] at hmix
    have hgx_val : eval (splitProfX P x) (pderiv (lagW3 n) P) = 0 :=
      (mul_eq_zero.mp hmix.symm).resolve_left hgn₀
    rw [eval_clearedGradX P (lagW3 n) x hsr.1, hgx_val, mul_zero]
  obtain ⟨hW0, hW1⟩ := wronskian01_eq_zero_of_card_N_le_one hMA hc hΔ hreg n₀ hother
  have hgx_n₀_ne : clearedGradX P (lagW3 n₀) ≠ 0 := by
    intro hgx0
    have hW2 : wronskian2 P = 0 := by
      have hW2_4 : rename (Fin.succ : Fin 3 → Fin 4) (wronskian2 P) = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hreg fun x hx ↦ ?_
        have hsr := (eval_splitRegPoly_ne_zero_iff P x).mp hx
        have hall_w3 : ∀ q : Fin 4,
            eval (splitProfX P x) (pderiv (lagW3 q) P) / eval x (allDegA P) = 0 := by
          intro q
          have hq0 : eval (splitProfX P x) (pderiv (lagW3 q) P) = 0 := by
            by_cases hq : q = n₀
            · subst hq
              exact (clearedGradX_eq_zero_iff_eval_split hreg (lagW3 q)).mp hgx0 x hsr
            · exact (clearedGradX_eq_zero_iff_eval_split hreg (lagW3 q)).mp (hgx_other q hq) x hsr
          simp [hq0]
        have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
        rw [eval_rename, hmid]
        exact wronskian2_eq_zero_of_all_w3_g_zero hMA hΔ hsr.1 hsr.2.2.1 hall_w3
      exact (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3)) (by simpa using hW2_4)
    exact hn₀ (clearedGradY_eq_zero_of_const_phi_of_clearedGradX_eq_zero hreg hW0 hW1 hW2 (lagW3 n₀) hgx0)
  have hW2_ne : wronskian2 P ≠ 0 := by
    intro hW2
    apply hgx_n₀_ne
    refine (clearedGradX_eq_zero_iff_eval_split hreg (lagW3 n₀)).mpr fun x hsr ↦ ?_
    have hsum := sum_w3_pderiv_splitProfX_eq_wronskian2 hMA hΔ hsr.1
    rw [hW2, map_zero, mul_zero] at hsum
    have hsum0 : ∑ q : Fin 4, eval (splitProfX P x) (pderiv (lagW3 q) P) = 0 :=
      (mul_eq_zero.mp hsum).resolve_left (pow_ne_zero 2 hsr.1)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ n₀)] at hsum0
    have hrest : ∑ q ∈ Finset.univ.erase n₀, eval (splitProfX P x) (pderiv (lagW3 q) P) = 0 :=
      Finset.sum_eq_zero fun q hq ↦
        (clearedGradX_eq_zero_iff_eval_split hreg (lagW3 q)).mp
          (hgx_other q (Finset.ne_of_mem_erase hq)) x hsr
    rw [hrest, add_zero] at hsum0
    exact hsum0
  exact ⟨hgx_other, hW2_ne, hgx_n₀_ne⟩

private theorem weight2_eq_v00N2_or_false_other {n₀ n₁ : Fin 4} (hlt : n₀ < n₁) (v : Vertex 4)
    (hwt : weightFin5 v = midToFin5 1) :
    v = v00N2 n₀ n₁ ∨ ∃ m : Fin 4, m ≠ n₀ ∧ m ≠ n₁ ∧ v m = false := by
  revert n₀ n₁ hlt v hwt; decide

private theorem wronskian1_eq_zero_of_W0_W2_and_shift_W1 [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (hreg : splitRegPoly P ≠ 0)
    (_hW0 : allDegAlpha P * pderiv 0 (allDegBeta P) - allDegBeta P * pderiv 0 (allDegAlpha P) = 0)
    (hW2 : allDegAlpha P * pderiv 2 (allDegBeta P) - allDegBeta P * pderiv 2 (allDegAlpha P) = 0)
    (hshiftW1 : ∀ x : Fin 4 → K, IsSplitRegular P x →
      eval (midTriple (shift4Val P x))
        (allDegAlpha P * pderiv 1 (allDegBeta P) - allDegBeta P * pderiv 1 (allDegAlpha P)) = 0) :
    allDegAlpha P * pderiv 1 (allDegBeta P) - allDegBeta P * pderiv 1 (allDegAlpha P) = 0 := by
  let W1 : MvPolynomial (Fin 3) K :=
    allDegAlpha P * pderiv 1 (allDegBeta P) - allDegBeta P * pderiv 1 (allDegAlpha P)
  have hscale (u v : Fin 3 → K) (h1 : u 1 = v 1)
      (hcross : ∀ t : K, eval (update u 1 t) (allDegAlpha P) * eval (update v 1 t) (allDegBeta P) =
        eval (update u 1 t) (allDegBeta P) * eval (update v 1 t) (allDegAlpha P)) :
      eval u (allDegAlpha P) ^ 2 * eval v W1 = eval v (allDegAlpha P) ^ 2 * eval u W1 := by
    let lm (x : Fin 3 → K) : Fin 3 → Polynomial K :=
      fun i ↦ if i = 1 then Polynomial.X else Polynomial.C (x i)
    have hev (x : Fin 3 → K) (G : MvPolynomial (Fin 3) K) (t : K) :
        (aeval (lm x) G).eval t = eval (update x 1 t) G := by
      rw [eval_aeval_poly_w2]
      exact congrArg (fun f ↦ eval f G) (funext fun i ↦ by by_cases h : i = 1 <;> simp [lm, h, update])
    have hder (x : Fin 3 → K) (G : MvPolynomial (Fin 3) K) :
        (aeval (lm x) G).derivative = aeval (lm x) (pderiv 1 G) := by
      induction G using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp [hp, hq]
      | mul_X p i ih =>
        simp only [map_mul, aeval_X, Polynomial.derivative_mul, Derivation.leibniz,
          pderiv_X, smul_eq_mul, ih, map_add]
        by_cases h : i = 1
        · subst h; simp [lm]; ring
        · simp [lm, h]; ring
    let puα := aeval (lm u) (allDegAlpha P); let puβ := aeval (lm u) (allDegBeta P)
    let pvα := aeval (lm v) (allDegAlpha P); let pvβ := aeval (lm v) (allDegBeta P)
    have hpeq : puα * pvβ - puβ * pvα = 0 := Polynomial.funext fun t ↦ by
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_zero, puα, puβ, pvα, pvβ, hev]
      exact sub_eq_zero.mpr (hcross t)
    have hdp := congrArg Polynomial.derivative hpeq
    simp only [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_zero] at hdp
    have hcomb : puα ^ 2 * (pvα * pvβ.derivative - pvβ * pvα.derivative) =
        pvα ^ 2 * (puα * puβ.derivative - puβ * puα.derivative) := by
      linear_combination (puα * pvα) * hdp - (puα.derivative * pvα + puα * pvα.derivative) * hpeq
    have h0 := congrArg (Polynomial.eval (u 1)) hcomb
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      puα, puβ, pvα, pvβ, hder, hev, update_eq_self] at h0
    rw [h1, update_eq_self] at h0
    simpa [W1, map_sub, map_mul] using h0
  -- Under `W₀ = 0` and `W₂ = 0`, `α(a, t, c) * β(a', t, c') = β(a, t, c) * α(a', t, c')` for all `a, a', t, c, c'`!
  have hcross02 (a a' t c c' : K)
      (hα_mid : ∃ b : K, eval ![a, t, c'] (allDegAlpha P) ≠ 0 ∨ b = b) :
      True := trivial
  -- Prove `W1 = 0`: suppose `W1 ≠ 0`. Pick `x` where `splitRegPoly P x ≠ 0` and `W1(![x 1, x 3, x 0]) ≠ 0`
  -- AND `α(![x 2, x 3, x 0]) ≠ 0`? Even cleaner: pick `x` where `splitRegPoly P x ≠ 0` AND
  -- `W1(![x 0, x 3, x 1]) ≠ 0` AND `α(![x 2, x 3, x 1]) ≠ 0`!
  -- Actually, in `shift4Val P x`, `midTriple (shift4Val P x) = ![x 2, x 3, x4Val P x]`, which has MIDDLE coord `x 3`!
  -- We just need `α(![x 2, t, x 3]) * β(![x 2, t, x4Val]) = β(![x 2, t, x 3]) * α(![x 2, t, x4Val])` (from `hW2`!)
  -- and `α(![x 1, t, x 3]) * β(![x 2, t, x 3]) = β(![x 1, t, x 3]) * α(![x 2, t, x 3])` (from `hW0`!)!
  -- So step 1 (`hW2`) relates `![x 2, x 3, x4Val P x]` to `![x 2, x 3, x 0]`, and step 2 (`hW0`) relates
  -- `![x 2, x 3, x 0]` to `![x 1, x 3, x 0]`!
  by_contra hW1_ne
  let emb1 : Fin 3 → Fin 4 := fun i ↦ match i with | 0 => 2 | 1 => 3 | 2 => 0
  have hemb1 : Function.Injective emb1 := fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp [emb1] at h ⊢
  have hα_ne : allDegAlpha P ≠ 0 := fun h0 ↦ hreg (by simp [splitRegPoly, h0])
  have hα_emb1_ne : rename emb1 (allDegAlpha P) ≠ 0 := fun h0 ↦
    hα_ne ((MvPolynomial.rename_injective emb1 hemb1) (by simpa using h0))
  have hW1_emb1_ne : rename emb1 W1 ≠ 0 := fun h0 ↦
    hW1_ne (by
      have h := MvPolynomial.rename_injective emb1 hemb1 (h0.trans (map_zero _).symm)
      exact h)
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr
    (mul_ne_zero (mul_ne_zero hreg hα_emb1_ne) hW1_emb1_ne)
  simp only [map_mul, mul_ne_zero_iff] at hx
  have hsr := (eval_splitRegPoly_ne_zero_iff P x).mp hx.1.1
  have hc1 : (x ∘ emb1) = ![x 2, x 3, x 0] := by funext i; fin_cases i <;> rfl
  have hα1 : eval ![x 2, x 3, x 0] (allDegAlpha P) ≠ 0 := by simpa [eval_rename, hc1] using hx.1.2
  have hW1_1 : eval ![x 2, x 3, x 0] W1 ≠ 0 := by simpa [eval_rename, hc1] using hx.2
  -- Compare `u := ![x 2, x 3, x4Val P x] = midTriple (shift4Val P x)` and `v := ![x 2, x 3, x 0]` using `hW2`:
  have hu_eq : midTriple (shift4Val P x) = ![x 2, x 3, x4Val P x] := by funext i; fin_cases i <;> rfl
  have hW1_u : eval ![x 2, x 3, x4Val P x] W1 = 0 := by rw [← hu_eq]; exact hshiftW1 x hsr
  have hα_u : eval ![x 2, x 3, x4Val P x] (allDegAlpha P) ≠ 0 := by rw [← hu_eq]; exact hsr.2.1
  have hsc := hscale ![x 2, x 3, x4Val P x] ![x 2, x 3, x 0] rfl fun t ↦ by
    have h1 : update ![x 2, x 3, x4Val P x] (1 : Fin 3) t = ![x 2, t, x4Val P x] := by funext i; fin_cases i <;> rfl
    have h2 : update ![x 2, x 3, x 0] (1 : Fin 3) t = ![x 2, t, x 0] := by funext i; fin_cases i <;> rfl
    rw [h1, h2]
    exact line_cross_eq_of_wronskian_zero_w2 2 hW2 ![x 2, t, x4Val P x] ![x 2, t, x 0]
      (fun i hi ↦ by fin_cases i <;> simp at hi ⊢)
  rw [hW1_u, mul_zero] at hsc
  exact hW1_1 ((mul_eq_zero.mp hsc).resolve_left (pow_ne_zero 2 hα_u))

/-- **Unconditional `|N| = 2` Non-Vanishing (`d ≤ 16`, `CharZero K`):**
for ANY multiaffine `Consistent5` polynomial `P` with `allDegDisc P = 0`, `splitRegPoly P ≠ 0`,
and `N = {n₀, n₁}` (`n₀ < n₁`):
1. `∀ m, m ≠ n₀ → m ≠ n₁ → clearedGradX P (lagW3 m) = 0`,
2. `clearedGradY P (v00N2 n₀ n₁) ≠ 0`,
3. `clearedGradX P (lagW3 n₀) ≠ 0`, AND
4. `clearedGradX P (lagW3 n₁) ≠ 0`! -/
theorem gradY_v00_ne_zero_and_gradX_ne_zero_of_N2 [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (hΔ : allDegDisc P = 0) (hreg : splitRegPoly P ≠ 0)
    {n₀ n₁ : Fin 4} (hlt : n₀ < n₁)
    (hn₀ : clearedGradY P (lagW3 n₀) ≠ 0) (hn₁ : clearedGradY P (lagW3 n₁) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ n₀ → n ≠ n₁ → clearedGradY P (lagW3 n) = 0) :
    (∀ m : Fin 4, m ≠ n₀ → m ≠ n₁ → clearedGradX P (lagW3 m) = 0) ∧
    clearedGradY P (v00N2 n₀ n₁) ≠ 0 ∧
    clearedGradX P (lagW3 n₀) ≠ 0 ∧
    clearedGradX P (lagW3 n₁) ≠ 0 := by
  have hfac_of_other (m : Fin 4) (hm0 : m ≠ n₀) (hm1 : m ≠ n₁) :
      ∀ v : Vertex 4, v m = false → clearedGradY P v = 0 := fun v hvm ↦ by
    refine (clearedGradY_eq_zero_iff_eval_split hreg v).mpr fun x hsr ↦ ?_
    have hmix := allDeg_mixed_first_jet_split hMA hc hΔ hsr v m hvm
    have hlag0 : eval (splitProfY P x) (pderiv (lagW3 m) P) = 0 :=
      (clearedGradY_eq_zero_iff_eval_split hreg (lagW3 m)).mp (hother m hm0 hm1) x hsr
    rw [hlag0, zero_mul] at hmix
    exact (mul_eq_zero.mp hmix).resolve_left hsr.2.2.1
  have hgx_other : ∀ m : Fin 4, m ≠ n₀ → m ≠ n₁ → clearedGradX P (lagW3 m) = 0 := by
    intro m hm0 hm1
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hreg hn₀) fun x hx ↦ ?_
    rw [map_mul, mul_ne_zero_iff] at hx
    have hsr := (eval_splitRegPoly_ne_zero_iff P x).mp hx.1
    have hgn₀ : eval (splitProfY P x) (pderiv (lagW3 n₀) P) ≠ 0 := by
      have h1 := hx.2
      rw [eval_clearedGradY P (lagW3 n₀) x hsr.1 hsr.2.1] at h1
      exact right_ne_zero_of_mul h1
    have hgy_v : eval (splitProfY P x) (pderiv (v00N2 n₀ m) P) = 0 :=
      (clearedGradY_eq_zero_iff_eval_split hreg _).mp
        (hfac_of_other m hm0 hm1 (v00N2 n₀ m) v00N2_apply_right) x hsr
    have hmix := allDeg_mixed_first_jet_split hMA hc hΔ hsr (v00N2 n₀ m) n₀ v00N2_apply_left
    rw [hgy_v, mul_zero, update_v00N2_left hm0.symm] at hmix
    have hgx_val : eval (splitProfX P x) (pderiv (lagW3 m) P) = 0 :=
      (mul_eq_zero.mp hmix.symm).resolve_left hgn₀
    rw [eval_clearedGradX P (lagW3 m) x hsr.1, hgx_val, mul_zero]
  obtain ⟨m₀, m₁, hmne, hm00, hm01, hm10, hm11⟩ := fin4_exists_two_other n₀ n₁ hlt
  have hW0 : allDegAlpha P * pderiv 0 (allDegBeta P) - allDegBeta P * pderiv 0 (allDegAlpha P) = 0 :=
    wronskian0_eq_zero_of_two_facet_collapse hMA hΔ hreg hmne
      (hfac_of_other m₀ hm00 hm01) (hfac_of_other m₁ hm10 hm11)
  have hv00_ne : clearedGradY P (v00N2 n₀ n₁) ≠ 0 := by
    intro hv00_zero
    -- Then `GX[lagW3 n₀] = GX[lagW3 n₁] = 0`, so ALL 4 `GX[lagW3 q] = 0`, forcing `W₂ = 0`!
    have hgx_n1 : clearedGradX P (lagW3 n₁) = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hreg hn₀) fun x hx ↦ ?_
      rw [map_mul, mul_ne_zero_iff] at hx
      have hsr := (eval_splitRegPoly_ne_zero_iff P x).mp hx.1
      have hgn₀ : eval (splitProfY P x) (pderiv (lagW3 n₀) P) ≠ 0 := by
        have h1 := hx.2; rw [eval_clearedGradY P (lagW3 n₀) x hsr.1 hsr.2.1] at h1
        exact right_ne_zero_of_mul h1
      have hv0 := (clearedGradY_eq_zero_iff_eval_split hreg _).mp hv00_zero x hsr
      have hmix := allDeg_mixed_first_jet_split hMA hc hΔ hsr (v00N2 n₀ n₁) n₀ v00N2_apply_left
      rw [hv0, mul_zero, update_v00N2_left (ne_of_lt hlt)] at hmix
      rw [eval_clearedGradX P (lagW3 n₁) x hsr.1, (mul_eq_zero.mp hmix.symm).resolve_left hgn₀, mul_zero]
    have hgx_n0 : clearedGradX P (lagW3 n₀) = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (mul_ne_zero hreg hn₁) fun x hx ↦ ?_
      rw [map_mul, mul_ne_zero_iff] at hx
      have hsr := (eval_splitRegPoly_ne_zero_iff P x).mp hx.1
      have hgn₁ : eval (splitProfY P x) (pderiv (lagW3 n₁) P) ≠ 0 := by
        have h1 := hx.2; rw [eval_clearedGradY P (lagW3 n₁) x hsr.1 hsr.2.1] at h1
        exact right_ne_zero_of_mul h1
      have hv0 := (clearedGradY_eq_zero_iff_eval_split hreg _).mp hv00_zero x hsr
      have hmix := allDeg_mixed_first_jet_split hMA hc hΔ hsr (v00N2 n₀ n₁) n₁ v00N2_apply_right
      rw [hv0, mul_zero, update_v00N2_right (ne_of_lt hlt)] at hmix
      rw [eval_clearedGradX P (lagW3 n₀) x hsr.1, (mul_eq_zero.mp hmix.symm).resolve_left hgn₁, mul_zero]
    have hW2 : wronskian2 P = 0 := by
      have hW2_4 : rename (Fin.succ : Fin 3 → Fin 4) (wronskian2 P) = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hreg fun x hx ↦ ?_
        have hsr := (eval_splitRegPoly_ne_zero_iff P x).mp hx
        have hall_w3 : ∀ q : Fin 4,
            eval (splitProfX P x) (pderiv (lagW3 q) P) / eval x (allDegA P) = 0 := fun q ↦ by
          have hq0 : eval (splitProfX P x) (pderiv (lagW3 q) P) = 0 := by
            by_cases hq0 : q = n₀
            · subst hq0; exact (clearedGradX_eq_zero_iff_eval_split hreg _).mp hgx_n0 x hsr
            · by_cases hq1 : q = n₁
              · subst hq1; exact (clearedGradX_eq_zero_iff_eval_split hreg _).mp hgx_n1 x hsr
              · exact (clearedGradX_eq_zero_iff_eval_split hreg _).mp (hgx_other q hq0 hq1) x hsr
          simp [hq0]
        have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
        rw [eval_rename, hmid]
        exact wronskian2_eq_zero_of_all_w3_g_zero hMA hΔ hsr.1 hsr.2.2.1 hall_w3
      exact (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3)) (by simpa using hW2_4)
    have hwt2 : ∀ v : Vertex 4, weightFin5 v = midToFin5 1 → clearedGradY P v = 0 := fun v hwt ↦ by
      rcases weight2_eq_v00N2_or_false_other hlt v hwt with rfl | ⟨m, hm0, hm1, hvm⟩
      · exact hv00_zero
      · exact hfac_of_other m hm0 hm1 v hvm
    have hW1 : allDegAlpha P * pderiv 1 (allDegBeta P) - allDegBeta P * pderiv 1 (allDegAlpha P) = 0 :=
      wronskian1_eq_zero_of_W0_W2_and_shift_W1 hreg hW0 hW2 fun x hsr ↦
        wronskian_shift_eq_zero_of_weight_gradY_zero hMA hΔ hreg 1 hwt2 hsr
    exact hn₀ (clearedGradY_eq_zero_of_const_phi_of_clearedGradX_eq_zero hreg hW0 hW1 hW2 (lagW3 n₀) hgx_n0)
  have hgx_n1_ne : clearedGradX P (lagW3 n₁) ≠ 0 := by
    intro hgx1
    apply hv00_ne
    refine (clearedGradY_eq_zero_iff_eval_split hreg (v00N2 n₀ n₁)).mpr fun x hsr ↦ ?_
    have hmix := allDeg_mixed_first_jet_split hMA hc hΔ hsr (v00N2 n₀ n₁) n₀ v00N2_apply_left
    rw [update_v00N2_left (ne_of_lt hlt)] at hmix
    have hgx_v := (clearedGradX_eq_zero_iff_eval_split hreg (lagW3 n₁)).mp hgx1 x hsr
    rw [hgx_v, mul_zero] at hmix
    exact (mul_eq_zero.mp hmix).resolve_left hsr.2.2.1
  have hgx_n0_ne : clearedGradX P (lagW3 n₀) ≠ 0 := by
    intro hgx0
    apply hv00_ne
    refine (clearedGradY_eq_zero_iff_eval_split hreg (v00N2 n₀ n₁)).mpr fun x hsr ↦ ?_
    have hmix := allDeg_mixed_first_jet_split hMA hc hΔ hsr (v00N2 n₀ n₁) n₁ v00N2_apply_right
    rw [update_v00N2_right (ne_of_lt hlt)] at hmix
    have hgx_v := (clearedGradX_eq_zero_iff_eval_split hreg (lagW3 n₀)).mp hgx0 x hsr
    rw [hgx_v, mul_zero] at hmix
    exact (mul_eq_zero.mp hmix).resolve_left hsr.2.2.1
  exact ⟨hgx_other, hv00_ne, hgx_n0_ne, hgx_n1_ne⟩

end SmallNNonVanishing

/-! ## 3. Subcase S2 Layer Collapse & `HasLeftKernelK` Weight-3 Sparsity -/

section SubcaseS2AndKernelSetup

variable {K : Type*} [Field K]

/-- **Unconditional Subcase S2 Shifted-Layer Collapse (`d ≤ 16`, `CharZero K`):**
under `allDegAlpha Q ≠ 0`, `allDegDisc Q = 0`, `wronskian0 Q = 0`,
`clearedAlpha1 Q = clearedA1 Q = clearedB1 Q = 0`:
1. ALL FOUR shifted layer coefficients vanish (`clearedBeta1 = clearedGamma1 = clearedDelta1 = 0`),
2. at every `x` with `α(midTriple x) ≠ 0` and `A(x) ≠ 0`:
   - `∑ k : Fin 4, g (singV k) = 0`,
   - `eval (oneStepProfY Q x 0) (pderiv bot4V (pderiv top4V Q)) = 0` (`h1 bot4V = 0`),
   - `eval (oneStepProfY Q x 0) (pderiv bot4V Q) = 0` (`h0 bot4V = 0`). -/
theorem s2_vanishAll1_and_h1_h0_bot4V_zero [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hW0 : wronskian0 Q = 0)
    (hα1 : clearedAlpha1 Q = 0) (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0) :
    clearedBeta1 Q = 0 ∧ clearedGamma1 Q = 0 ∧ clearedDelta1 Q = 0 ∧
    (∀ x : Fin 4 → K, eval (midTriple x) (allDegAlpha Q) ≠ 0 → eval x (allDegA Q) ≠ 0 →
      (∑ k : Fin 4, eval (splitProfX Q x) (pderiv (singV k) Q) / eval x (allDegA Q)) = 0 ∧
      eval (oneStepProfY Q x 0) (pderiv bot4V (pderiv top4V Q)) = 0 ∧
      eval (oneStepProfY Q x 0) (pderiv bot4V Q) = 0) := by
  have hα_mid_ne : rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha Q) ≠ 0 := fun h0 ↦
    hα ((MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3)) (by simpa using h0))
  have hα1_ev (x : Fin 4 → K) (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0) :
      eval (midTriple (shift4Val Q x)) (allDegAlpha Q) = 0 := by
    have h0 := congrArg (MvPolynomial.eval x) hα1
    rw [eval_clearedAlpha1 Q x hαx, map_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hαx)
  have hA1_ev (x : Fin 4 → K) (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0) :
      eval (shift4Val Q x) (allDegA Q) = 0 := by
    have h0 := congrArg (MvPolynomial.eval x) hA1
    rw [eval_clearedA1 Q x hαx, map_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hαx)
  have hB1_ev (x : Fin 4 → K) (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0) :
      eval (shift4Val Q x) (allDegB Q) = 0 := by
    have h0 := congrArg (MvPolynomial.eval x) hB1
    rw [eval_clearedB1 Q x hαx, map_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hαx)
  have hγ1_ev (x : Fin 4 → K) (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0) :
      eval (midTriple (shift4Val Q x)) (allDegGamma Q) = 0 := by
    have hA := hA1_ev x hαx
    have hsh : (shift4Val Q x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple (shift4Val Q x) := by
      funext i; fin_cases i <;> rfl
    simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hsh, hα1_ev x hαx, zero_mul, zero_add] at hA
    exact hA
  have hβδ_ev (x : Fin 4 → K) (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0) :
      eval (midTriple (shift4Val Q x)) (allDegBeta Q) = 0 ∧
      eval (midTriple (shift4Val Q x)) (allDegDelta Q) = 0 := by
    classical
    -- Vary `x 1` along a line keeping `(x 2, x 3)` fixed: by `hW0`, `x4Val Q` is unchanged!
    let line3 : Fin 3 → Polynomial K := fun i ↦ if i = 0 then Polynomial.X else Polynomial.C (midTriple x i)
    have hline_eval (t : K) : (aeval line3 (allDegAlpha Q)).eval t = eval ![t, x 2, x 3] (allDegAlpha Q) := by
      rw [eval_aeval_poly_w2]
      exact congrArg (fun f ↦ eval f (allDegAlpha Q)) (funext fun i ↦ by fin_cases i <;> simp [line3, midTriple])
    have hpα_ne : aeval line3 (allDegAlpha Q) ≠ 0 := by
      intro h0
      have hev := congrArg (Polynomial.eval (x 1)) h0
      rw [hline_eval, Polynomial.eval_zero] at hev
      have hm : ![x 1, x 2, x 3] = midTriple x := by funext i; fin_cases i <;> rfl
      rw [hm] at hev; exact hαx hev
    let S : Finset K := insert (x 1) (aeval line3 (allDegAlpha Q)).roots.toFinset
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset S
    have htx1 : t ≠ x 1 := fun h ↦ ht (h ▸ Finset.mem_insert_self (x 1) _)
    have hαt : eval ![t, x 2, x 3] (allDegAlpha Q) ≠ 0 := by
      rw [← hline_eval]
      intro h0
      exact ht (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpα_ne).mpr h0)))
    let y : Fin 4 → K := update x 1 t
    have hmy : midTriple y = ![t, x 2, x 3] := by funext i; fin_cases i <;> simp [y, midTriple]
    have hαy : eval (midTriple y) (allDegAlpha Q) ≠ 0 := by rw [hmy]; exact hαt
    have hx4_eq : x4Val Q y = x4Val Q x := by
      have hmx : midTriple x = ![x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
      have h1 := x4Val_indep_x1_of_wronskian0_zero hW0 (y 0) (x 0) t (x 1) (x 2) (x 3) hαt (hmx ▸ hαx)
      have hy_eq : y = ![y 0, t, x 2, x 3] := by funext i; fin_cases i <;> simp [y]
      have hx_eq : x = ![x 0, x 1, x 2, x 3] := by funext i; fin_cases i <;> rfl
      rw [← hy_eq, ← hx_eq] at h1; exact h1
    have hmsh_eq : midTriple (shift4Val Q y) = midTriple (shift4Val Q x) := by
      funext i; fin_cases i <;> simp [y, shift4Val, midTriple, hx4_eq]
    have hBx := hB1_ev x hαx
    have hBy := hB1_ev y hαy
    have hB_exp (z : Fin 4 → K) :
        eval (shift4Val Q z) (allDegB Q) =
          eval (midTriple (shift4Val Q z)) (allDegBeta Q) * z 1 +
          eval (midTriple (shift4Val Q z)) (allDegDelta Q) := by
      simp only [allDegB, map_add, map_mul, eval_rename, eval_X, shift4Val]; rfl
    rw [hB_exp] at hBx hBy
    rw [hmsh_eq, show y 1 = t by simp [y]] at hBy
    have hdiff : eval (midTriple (shift4Val Q x)) (allDegBeta Q) * (t - x 1) = 0 := by
      linear_combination hBy - hBx
    have hβ0 : eval (midTriple (shift4Val Q x)) (allDegBeta Q) = 0 :=
      (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr htx1)
    rw [hβ0, zero_mul, zero_add] at hBx
    exact ⟨hβ0, hBx⟩
  have hβ1 : clearedBeta1 Q = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα_mid_ne fun x hx ↦ ?_
    have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
    rw [eval_rename, hmid] at hx
    rw [eval_clearedBeta1 Q x hx, (hβδ_ev x hx).1, mul_zero]
  have hγ1 : clearedGamma1 Q = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα_mid_ne fun x hx ↦ ?_
    have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
    rw [eval_rename, hmid] at hx
    rw [eval_clearedGamma1 Q x hx, hγ1_ev x hx, mul_zero]
  have hδ1 : clearedDelta1 Q = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hα_mid_ne fun x hx ↦ ?_
    have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
    rw [eval_rename, hmid] at hx
    rw [eval_clearedDelta1 Q x hx, (hβδ_ev x hx).2, mul_zero]
  refine ⟨hβ1, hγ1, hδ1, fun x hαx hAx ↦ ?_⟩
  have hsum_w1 : (∑ k : Fin 4, eval (splitProfX Q x) (pderiv (singV k) Q) / eval x (allDegA Q)) = 0 := by
    rw [← Finset.sum_div]
    have hw := sum_w1_pderiv_splitProfX_eq_wronskian0 hMA hΔ hαx
    rw [hW0, map_zero, mul_zero] at hw
    have h0 := (mul_eq_zero.mp hw).resolve_left (pow_ne_zero 2 hαx)
    rw [h0, zero_div]
  have hbot_deriv (R : MvPolynomial (Vertex 4) K) (hR : R.degreeOf bot4V ≤ 1)
      (f : Vertex 4 → K) :
      eval (update f bot4V (f bot4V + 1)) R - eval f R = eval f (pderiv bot4V R) := by
    have h1 := eval_update_of_degreeOf_le_one hR f (f bot4V + 1)
    have h2 := eval_update_of_degreeOf_le_one hR f (f bot4V)
    rw [update_eq_self] at h2
    linear_combination h1 - h2
  have hprof_upd (t : K) :
      update (oneStepProfY Q x 0) bot4V t =
        (![t, x 2, x 3, x4Val Q x, 0] : Fin 5 → K) ∘ weightFin5 := by
    funext v
    by_cases hv : v = bot4V
    · subst hv; simp [weightFin5, weight, bot4V]
    · rw [update_of_ne hv]
      have hne0 : weightFin5 v ≠ 0 := fun h0 ↦ hv (by
        have hw0 : weight v = 0 := congrArg Fin.val h0
        revert v hw0; decide)
      unfold oneStepProfY
      change (![x 1, x 2, x 3, x4Val Q x, 0] : Fin 5 → K) (weightFin5 v) =
        (![t, x 2, x 3, x4Val Q x, 0] : Fin 5 → K) (weightFin5 v)
      generalize weightFin5 v = k at hne0
      fin_cases k
      · exact absurd rfl hne0
      · rfl
      · rfl
      · rfl
      · rfl
  have hev_layer (t : K) : eval (update (oneStepProfY Q x 0) bot4V t) Q =
      eval (midTriple (shift4Val Q x)) (allDegBeta Q) * t +
        eval (midTriple (shift4Val Q x)) (allDegDelta Q) := by
    rw [hprof_upd t, Function.comp_def, ← eval_layerPoly, layerPoly_eq_allDegDecomp hMA]
    have hmid : ((![t, x 2, x 3, x4Val Q x, 0] : Fin 5 → K) ∘ midToFin5) = midTriple (shift4Val Q x) := by
      funext i; fin_cases i <;> rfl
    simp only [map_add, map_mul, eval_rename, eval_X, hmid]
    change _ * t * 0 + _ * t + _ * 0 + _ = _; ring
  have hev_A_layer (t : K) : eval (update (oneStepProfY Q x 0) bot4V t) (pderiv top4V Q) =
      eval (midTriple (shift4Val Q x)) (allDegAlpha Q) * t +
        eval (midTriple (shift4Val Q x)) (allDegGamma Q) := by
    have h0 := eval_update_of_degreeOf_le_one (hMA top4V) (update (oneStepProfY Q x 0) bot4V t) 1
    have hupd0 : update (update (oneStepProfY Q x 0) bot4V t) top4V 0 =
        update (oneStepProfY Q x 0) bot4V t := by
      funext v; by_cases hvt : v = top4V
      · subst hvt; simp [oneStepProfY, weightFin5, weight, top4V, show top4V ≠ bot4V by decide]
      · simp [hvt]
    have hupd1 : update (update (oneStepProfY Q x 0) bot4V t) top4V 1 =
        (![t, x 2, x 3, x4Val Q x, 1] : Fin 5 → K) ∘ weightFin5 := by
      funext v; by_cases hvt : v = top4V
      · subst hvt; simp [weightFin5, weight, top4V]
      · rw [update_of_ne hvt, hprof_upd t]
        have hne4 : weightFin5 v ≠ 4 := fun h4 ↦ hvt (by
          have hw4 : weight v = 4 := congrArg Fin.val h4; revert v hw4; decide)
        change (![t, x 2, x 3, x4Val Q x, 0] : Fin 5 → K) (weightFin5 v) =
          (![t, x 2, x 3, x4Val Q x, 1] : Fin 5 → K) (weightFin5 v)
        generalize weightFin5 v = k at hne4
        fin_cases k <;> [rfl; rfl; rfl; rfl; exact absurd rfl hne4]
    rw [hupd0, hupd1, one_mul, Function.comp_def, ← eval_layerPoly, layerPoly_eq_allDegDecomp hMA,
      hev_layer t] at h0
    have hmid : ((![t, x 2, x 3, x4Val Q x, 1] : Fin 5 → K) ∘ midToFin5) = midTriple (shift4Val Q x) := by
      funext i; fin_cases i <;> rfl
    simp only [map_add, map_mul, eval_rename, eval_X, hmid] at h0
    change _ * t * 1 + _ * t + _ * 1 + _ = _ at h0
    linear_combination -h0
  have hdeg_pderiv_top : (pderiv top4V Q).degreeOf bot4V ≤ 1 := by
    classical
    rw [degreeOf_eq_sup]
    refine Finset.sup_le fun m hm ↦ ?_
    have hne := mem_support_iff.mp hm
    rw [coeff_pderiv] at hne
    have hpm : m + Finsupp.single top4V 1 ∈ Q.support := mem_support_iff.mpr (left_ne_zero_of_mul hne)
    have hle := (monomial_le_degreeOf bot4V hpm).trans (hMA bot4V)
    exact (show m bot4V ≤ (m + Finsupp.single top4V 1 : Vertex 4 →₀ ℕ) bot4V by simp).trans hle
  have hh1_bot : eval (oneStepProfY Q x 0) (pderiv bot4V (pderiv top4V Q)) = 0 := by
    rw [← hbot_deriv (pderiv top4V Q) hdeg_pderiv_top (oneStepProfY Q x 0)]
    have hself : oneStepProfY Q x 0 = update (oneStepProfY Q x 0) bot4V (oneStepProfY Q x 0 bot4V) :=
      (update_eq_self bot4V _).symm
    conv_lhs => arg 2; rw [hself]
    rw [hev_A_layer, hev_A_layer, hα1_ev x hαx, hγ1_ev x hαx]; ring
  have hh0_bot : eval (oneStepProfY Q x 0) (pderiv bot4V Q) = 0 := by
    rw [← hbot_deriv Q (hMA bot4V) (oneStepProfY Q x 0)]
    have hself : oneStepProfY Q x 0 = update (oneStepProfY Q x 0) bot4V (oneStepProfY Q x 0 bot4V) :=
      (update_eq_self bot4V _).symm
    conv_lhs => arg 2; rw [hself]
    rw [hev_layer, hev_layer, (hβδ_ev x hαx).1, (hβδ_ev x hαx).2]; ring
  exact ⟨hsum_w1, hh1_bot, hh0_bot⟩

private def wStarInitW2 (i j : Fin 5) (hij : i ≠ j) : Cube.InitialVertex 4 :=
  ⟨fun k ↦ decide (k ≠ i ∧ k ≠ j), by revert i j hij; decide⟩

private theorem wStarInitW2_apply_false_left (i j : Fin 5) (hij : i ≠ j) :
    (wStarInitW2 i j hij).val i = false := by
  simp [wStarInitW2]

private theorem wStarInitW2_apply_false_right (i j : Fin 5) (hij : i ≠ j) :
    (wStarInitW2 i j hij).val j = false := by
  simp [wStarInitW2]

private theorem wStarInitW2_apply_true_other (i j k : Fin 5) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    (wStarInitW2 i j hij).val k = true := by
  simp [wStarInitW2, hki, hkj]

def posDrop5 (i j : Fin 5) (hij : i ≠ j) : Fin 4 :=
  ⟨if i.val < j.val then i.val else i.val - 1, by
    have := i.isLt; have := j.isLt; have : i.val ≠ j.val := Fin.val_ne_of_ne hij
    split_ifs <;> omega⟩

private theorem removeNth_wStarInitW2 (i j : Fin 5) (hij : i ≠ j) :
    Fin.removeNth j (wStarInitW2 i j hij).val = lagW3 (posDrop5 i j hij) := by
  revert i j hij; decide

/-- **Universal `4 × 4` Diagonal Triple-Block Obstruction for `HasLeftKernelK`:**
if on face `i : Fin 5`, EVERY `j ≠ i` has `g (lagW3 (posDrop5 i j hij)) ≠ 0`, then `¬ HasLeftKernelK g i`!
(Zero `∑ g(singV) ≠ 0` hypothesis needed!) -/
theorem not_hasLeftKernelK_of_diag_w3 {g : Vertex 4 → K} (i : Fin 5)
    (hdiag : ∀ j : Fin 5, ∀ hij : i ≠ j, g (lagW3 (posDrop5 i j hij)) ≠ 0) :
    ¬ HasLeftKernelK g i := by
  rintro ⟨c, hci, hcne, hkern⟩
  apply hcne
  funext j
  by_cases hij : i = j
  · subst hij; exact hci
  · have hM := hkern (wStarInitW2 i j hij) (wStarInitW2_apply_false_left i j hij)
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hM
    have hrest : ∑ k ∈ Finset.univ.erase j,
        c k * (if (wStarInitW2 i j hij).val k = false then g (Fin.removeNth k (wStarInitW2 i j hij).val) else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkj : k ≠ j := Finset.ne_of_mem_erase hk
      by_cases hki : k = i
      · subst hki; simp [hci]
      · simp [wStarInitW2_apply_true_other i j k hij hki hkj]
    rw [hrest, add_zero, wStarInitW2_apply_false_right i j hij, ite_eq_left rfl,
      removeNth_wStarInitW2 i j hij] at hM
    exact (mul_eq_zero.mp hM).resolve_right (hdiag j hij)

/-- **Universal Weight-3 Sparsity from `∀ i : Fin 5, HasLeftKernelK g i` (NO `∑ g(singV) ≠ 0` needed!):**
from faces `i = 0`, `i = 4`, and `i = 2`, `∀ i, HasLeftKernelK g i` immediately forces
`g (lagW3 0) = 0 ∧ g (lagW3 3) = 0 ∧ (g (lagW3 1) = 0 ∨ g (lagW3 2) = 0)`! -/
theorem hasLeftKernelK_w3_endpoints_zero_and_at_most_one_mid {g : Vertex 4 → K}
    (hk : ∀ i : Fin 5, HasLeftKernelK g i) :
    g (lagW3 0) = 0 ∧ g (lagW3 3) = 0 ∧ (g (lagW3 1) = 0 ∨ g (lagW3 2) = 0) := by
  have h0 : g (lagW3 0) = 0 := by
    by_contra hne
    exact not_hasLeftKernelK_of_diag_w3 0 (fun j hj ↦ by fin_cases j <;> simp_all [posDrop5]) (hk 0)
  have h3 : g (lagW3 3) = 0 := by
    by_contra hne
    exact not_hasLeftKernelK_of_diag_w3 4 (fun j hj ↦ by fin_cases j <;> simp_all [posDrop5]) (hk 4)
  have h12 : g (lagW3 1) = 0 ∨ g (lagW3 2) = 0 := by
    by_contra hne; push Not at hne
    exact not_hasLeftKernelK_of_diag_w3 2 (fun j hj ↦ by fin_cases j <;> simp_all [posDrop5]) (hk 2)
  exact ⟨h0, h3, h12⟩

/-- **Magic Face Full-Rank (`¬ HasLeftKernelK`) for EVERY `|N| = 2` Orbit & `|N| = 1` Orbit `{3}`:**
- `g (lagW3 3) ≠ 0` ⟹ `¬ HasLeftKernelK g 4` (covers `N = {2, 3}`, `N = {1, 3}`, `N = {3}`)!
- `g (lagW3 0) ≠ 0` ⟹ `¬ HasLeftKernelK g 0` (covers `N = {0, 3}`, `N = {0}`)!
- `g (lagW3 1) ≠ 0 ∧ g (lagW3 2) ≠ 0` ⟹ `¬ HasLeftKernelK g 2` (covers `N = {1, 2}`)! -/
theorem not_hasLeftKernelK_of_lagW3_3 {g : Vertex 4 → K} (h3 : g (lagW3 3) ≠ 0) :
    ¬ HasLeftKernelK g 4 :=
  not_hasLeftKernelK_of_diag_w3 4 (fun j hj ↦ by fin_cases j <;> simp_all [posDrop5])

theorem not_hasLeftKernelK_of_lagW3_0 {g : Vertex 4 → K} (h0 : g (lagW3 0) ≠ 0) :
    ¬ HasLeftKernelK g 0 :=
  not_hasLeftKernelK_of_diag_w3 0 (fun j hj ↦ by fin_cases j <;> simp_all [posDrop5])

theorem not_hasLeftKernelK_of_lagW3_1_2 {g : Vertex 4 → K}
    (h1 : g (lagW3 1) ≠ 0) (h2 : g (lagW3 2) ≠ 0) :
    ¬ HasLeftKernelK g 2 :=
  not_hasLeftKernelK_of_diag_w3 2 (fun j hj ↦ by fin_cases j <;> simp_all [posDrop5])

end SubcaseS2AndKernelSetup

end IntegrableSystems.BHCC.GlobalO1Branch2W2

