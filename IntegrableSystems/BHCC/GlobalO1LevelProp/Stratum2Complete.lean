module

public import IntegrableSystems.BHCC.GlobalO1LevelProp.Stratum2Branches

/-!
# Stratum 2 (`(1, 1)`-Proportional) Complete Reduction: Branch 1 & Branch 2 (`d ≤ 16`)

This module proves:
1. **`branch1_top_proportional`**: Whenever `L_A ∤ Q_B` at `(x₀, x₁, x₂, x₃)` (for a translated
   `Q = commonTranslate (-λ) P` with `diagTaylor1Vec x₃ (topA Q x₀ x₁ x₂) ≠ 0` and
   `diagTaylor1Vec x₃ (topB Q x₀ x₁ x₂) = 0`), we unconditionally obtain
   `topB Q x₁ x₂ x₃ ∥ topA Q x₁ x₂ x₃` across ALL cases of `a = diagTaylor1Vec x₃ (topA Q)`
   (full-rank `≥ 3`-supp, `a₀+a₁=0`, non-adjacent `(0,2)/(0,3)/(1,3)`, alternating `(1,-1,1,-1)`,
   and adjacent `(0,1)/(1,2)/(2,3)`).
2. **Branch 2 Classification & Branch 2b Closure** (`branch2b_top_proportional` via `r = 3` cubic curves).
3. **`stratum2_reduction`**: Every Stratum 2 `AllDegCandidate P` with `layerPoly P = 0` either:
   - collapses to **Exact Top Proportionality** (`topB P x₀ x₁ x₂ ∥ topA P x₀ x₁ x₂` globally), OR
   - lies in **Branch 2a** (`topA = (X i₀ - X i₁) * F_A`, `topB = (X i₀ - X i₁) * F_B`, `F_B ∦ F_A`), OR
   - lies in **Branch 2c** (`topA = G * (a + b X q)`, `topB = G * (c + d X q)`, `ad - bc ≠ 0`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelProp

open Cube MvPolynomial Matrix
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

/-! ## Section 1: Quadratic-Curve Wrapper & Polynomial Witness Extraction -/

section Branch1Helpers

variable {K : Type*} [Field K]

/-- Quadratic-curve wrapper around `crossPoly4_w3_curve_limit` + `poly_taylor2_expansion`:
for any `u w : Edge5 → K`, `r : Fin 5 → ℕ`, `α β : Fin 5 → K` (`∀ j, α j ≠ 0`) matching either
order `1` (`L_A(u_j) = α j ≠ 0, β j = 0`) or order `2` (`L_A(u_j) = 0, L_A(w_j) + Q_A(u_j) = α j ≠ 0,
Q_B(u_j) = β j`), the ratios `z j = -β j / α j` satisfy the upper-face cross-equation at `(x₁, x₂, x₃)`! -/
theorem quad_curve_cross [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i k : Fin 5, crossPoly4 (polyFn P) i k = 0)
    (hL : layerPoly P = 0) (x₀ x₁ x₂ x₃ : K)
    (hB0 : ∀ m : Fin 4, diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m = 0)
    (u w : Edge5 → K) (r : Fin 5 → ℕ) (α β : Fin 5 → K) (hα : ∀ j : Fin 5, α j ≠ 0)
    (hspec : ∀ j : Fin 5,
      (r j = 1 ∧ linForm4 x₃ (topA P x₀ x₁ x₂) (u ∘ edge5Of j) = α j ∧ β j = 0) ∨
      (r j = 2 ∧ linForm4 x₃ (topA P x₀ x₁ x₂) (u ∘ edge5Of j) = 0 ∧
        linForm4 x₃ (topA P x₀ x₁ x₂) (w ∘ edge5Of j) + quadForm4 x₃ (topA P x₀ x₁ x₂) (u ∘ edge5Of j) = α j ∧
        quadForm4 x₃ (topB P x₀ x₁ x₂) (u ∘ edge5Of j) = β j))
    (i k : Fin 5) :
    let z : Fin 5 → K := fun j ↦ -β j / α j
    eval (fun m ↦ z (i.succAbove m)) (topB P x₁ x₂ x₃) *
      eval (fun m ↦ z (k.succAbove m)) (topA P x₁ x₂ x₃) =
    eval (fun m ↦ z (k.succAbove m)) (topB P x₁ x₂ x₃) *
      eval (fun m ↦ z (i.succAbove m)) (topA P x₁ x₂ x₃) := by
  let γ : Edge5 → Polynomial K := fun e ↦
    Polynomial.C x₃ + Polynomial.C (u e) * Polynomial.X + Polynomial.C (w e) * Polynomial.X ^ 2
  have hγ0 : ∀ e : Edge5, (γ e).eval 0 = x₃ := fun e ↦ by simp [γ]
  have hMA_A := isMultiAffine_topA hMA x₀ x₁ x₂
  have hMA_B := isMultiAffine_topB hMA x₀ x₁ x₂
  have hdA := eval_diag_topA_eq_zero hMA hL x₀ x₁ x₂
  have hdB := eval_diag_topB_eq_zero hMA hL x₀ x₁ x₂
  have hlinB (v : Fin 4 → K) : linForm4 x₃ (topB P x₀ x₁ x₂) v = 0 := by
    rw [linForm4]; refine Finset.sum_eq_zero fun m _ ↦ by rw [hB0 m, zero_mul]
  refine crossPoly4_w3_curve_limit hMA hcross x₀ x₁ x₂ x₃ γ hγ0 r α β hα ?_ ?_ i k
  · intro j
    obtain ⟨hev, hc0, hc1, hc2⟩ := poly_taylor2_expansion hMA_A hdA x₃ (u ∘ edge5Of j) (w ∘ edge5Of j)
    rcases hspec j with ⟨hr1, hα1, _⟩ | ⟨hr2, hu0, hα2, _⟩
    · rw [hr1]
      obtain ⟨qA, hq0, hqe⟩ := exists_X_pow_mul_of_coeff_lt (r := 1)
        (fun k hk ↦ by rw [Nat.lt_one_iff.mp hk]; exact hc0)
      refine ⟨qA, by rw [hq0, hc1, hα1], fun ε ↦ ?_⟩
      rw [← hqe ε, ← hev ε]; congr 2; funext m; simp [γ]
    · rw [hr2]
      obtain ⟨qA, hq0, hqe⟩ := exists_X_pow_mul_of_coeff_lt (r := 2) (fun k hk ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk1 | rfl
        · rw [Nat.lt_one_iff.mp hk1]; exact hc0
        · rw [hc1, hu0])
      refine ⟨qA, by rw [hq0, hc2, hα2], fun ε ↦ ?_⟩
      rw [← hqe ε, ← hev ε]; congr 2; funext m; simp [γ]
  · intro j
    obtain ⟨hev, hc0, hc1, hc2⟩ := poly_taylor2_expansion hMA_B hdB x₃ (u ∘ edge5Of j) (w ∘ edge5Of j)
    rcases hspec j with ⟨hr1, _, hβ1⟩ | ⟨hr2, _, _, hβ2⟩
    · rw [hr1]
      obtain ⟨qB, hq0, hqe⟩ := exists_X_pow_mul_of_coeff_lt (r := 1)
        (fun k hk ↦ by rw [Nat.lt_one_iff.mp hk]; exact hc0)
      refine ⟨qB, by rw [hq0, hc1, hlinB, hβ1], fun ε ↦ ?_⟩
      rw [← hqe ε, ← hev ε]; congr 2; funext m; simp [γ]
    · rw [hr2]
      obtain ⟨qB, hq0, hqe⟩ := exists_X_pow_mul_of_coeff_lt (r := 2) (fun k hk ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk1 | rfl
        · rw [Nat.lt_one_iff.mp hk1]; exact hc0
        · rw [hc1, hlinB])
      refine ⟨qB, by rw [hq0, hc2, hlinB, zero_add, hβ2], fun ε ↦ ?_⟩
      rw [← hqe ε, ← hev ε]; congr 2; funext m; simp [γ]

/-- Polynomial representation of `quadForm4 x₃ F` as an `MvPolynomial (Fin 4) K`. -/
noncomputable def quadForm4Poly (x₃ : K) (F : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 4) K :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin 4) ↦ S.card = 2),
    C ((diagShift4 x₃ F).coeff (sqExp4 S)) * ∏ m ∈ S, X m

theorem eval_quadForm4Poly (x₃ : K) (F : MvPolynomial (Fin 4) K) (u : Fin 4 → K) :
    eval u (quadForm4Poly x₃ F) = quadForm4 x₃ F u := by
  simp only [quadForm4Poly, quadForm4, map_sum, map_mul, eval_C, map_prod, eval_X]

/-- Full-rank `m5Lin a` + witness `u ∈ ker(m5Lin a)` with `∀ j, Q_B(u_j) ≠ 0`
immediately gives `topB P x₁ x₂ x₃ ∥ topA P x₁ x₂ x₃`! -/
theorem branch1_of_fullRank_witness [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i k : Fin 5, crossPoly4 (polyFn P) i k = 0)
    (hL : layerPoly P = 0) {x₀ x₁ x₂ x₃ : K}
    (hB0 : ∀ m : Fin 4, diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m = 0)
    (hsurj : ∀ s : Fin 5 → K, ∃ w : Edge5 → K, m5Lin (diagTaylor1Vec x₃ (topA P x₀ x₁ x₂)) w = s)
    (u : Edge5 → K) (hu_ker : m5Lin (diagTaylor1Vec x₃ (topA P x₀ x₁ x₂)) u = 0)
    (hu_QB : ∀ j : Fin 5, quadForm4 x₃ (topB P x₀ x₁ x₂) (u ∘ edge5Of j) ≠ 0) :
    ∀ y w : Fin 4 → K,
      eval y (topB P x₁ x₂ x₃) * eval w (topA P x₁ x₂ x₃) =
      eval w (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) := by
  refine proportional_of_shift4_cross ?_
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := ∏ j : Fin 5, X j) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ X_ne_zero j) fun z hz ↦ ?_)
  simp only [map_prod, eval_X, Finset.prod_ne_zero_iff] at hz
  have hznz : ∀ j : Fin 5, z j ≠ 0 := fun j ↦ hz j (Finset.mem_univ _)
  let β : Fin 5 → K := fun j ↦ quadForm4 x₃ (topB P x₀ x₁ x₂) (u ∘ edge5Of j)
  let α : Fin 5 → K := fun j ↦ -β j / z j
  have hα : ∀ j : Fin 5, α j ≠ 0 := fun j ↦ div_ne_zero (neg_ne_zero.mpr (hu_QB j)) (hznz j)
  obtain ⟨w, hw⟩ := hsurj (fun j ↦ α j - quadForm4 x₃ (topA P x₀ x₁ x₂) (u ∘ edge5Of j))
  have hc := quad_curve_cross hMA hcross hL x₀ x₁ x₂ x₃ hB0 u w (fun _ ↦ 2) α β hα (fun j ↦ Or.inr ⟨rfl,
    by simpa [linForm4, m5Lin] using congrFun hu_ker j,
    by have hj := congrFun hw j; dsimp only [m5Lin] at hj; dsimp only [linForm4, Function.comp]; rw [hj]; ring,
    rfl⟩) 4 0
  have hzeq : (fun j : Fin 5 ↦ -β j / α j) = z := funext fun j ↦ by
    have hβj : β j ≠ 0 := hu_QB j
    dsimp only [α]; field_simp [hβj, hznz j]
  rw [hzeq] at hc
  simp only [map_sub, map_mul, eval_rename]
  exact sub_eq_zero.mpr hc

/-- Full-rank `m5Lin a` + an omit-`j₀` witness `u` (`m5Lin a u j₀ ≠ 0`, `m5Lin a u j = 0` and `Q_B(u_j) ≠ 0`
for all `j ≠ j₀`) yields the exact zero-slot cross-equation on `{z j₀ = 0}`! -/
theorem branch1_zero_slot_of_omit_witness [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i k : Fin 5, crossPoly4 (polyFn P) i k = 0)
    (hL : layerPoly P = 0) {x₀ x₁ x₂ x₃ : K}
    (hB0 : ∀ m : Fin 4, diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m = 0)
    (hsurj : ∀ s : Fin 5 → K, ∃ w : Edge5 → K, m5Lin (diagTaylor1Vec x₃ (topA P x₀ x₁ x₂)) w = s)
    {j₀ : Fin 5} (u : Edge5 → K)
    (huj0 : m5Lin (diagTaylor1Vec x₃ (topA P x₀ x₁ x₂)) u j₀ ≠ 0)
    (hu_ker : ∀ j ≠ j₀, m5Lin (diagTaylor1Vec x₃ (topA P x₀ x₁ x₂)) u j = 0)
    (hu_QB : ∀ j ≠ j₀, quadForm4 x₃ (topB P x₀ x₁ x₂) (u ∘ edge5Of j) ≠ 0) :
    ∀ z : Fin 5 → K, z j₀ = 0 → (∀ j ≠ j₀, z j ≠ 0) →
      ∀ i : Fin 5,
        eval (fun m ↦ z (i.succAbove m)) (topB P x₁ x₂ x₃) *
          eval (fun m ↦ z (j₀.succAbove m)) (topA P x₁ x₂ x₃) =
        eval (fun m ↦ z (j₀.succAbove m)) (topB P x₁ x₂ x₃) *
          eval (fun m ↦ z (i.succAbove m)) (topA P x₁ x₂ x₃) := by
  intro z hzj0 hznz i
  let r : Fin 5 → ℕ := fun j ↦ if j = j₀ then 1 else 2
  let β : Fin 5 → K := fun j ↦ if j = j₀ then 0 else quadForm4 x₃ (topB P x₀ x₁ x₂) (u ∘ edge5Of j)
  let α : Fin 5 → K := fun j ↦ if j = j₀ then m5Lin (diagTaylor1Vec x₃ (topA P x₀ x₁ x₂)) u j₀ else -β j / z j
  have hα : ∀ j : Fin 5, α j ≠ 0 := fun j ↦ by
    dsimp only [α, β]; split_ifs with h
    · exact huj0
    · exact div_ne_zero (neg_ne_zero.mpr (hu_QB j h)) (hznz j h)
  obtain ⟨w, hw⟩ := hsurj (fun j ↦ α j - quadForm4 x₃ (topA P x₀ x₁ x₂) (u ∘ edge5Of j))
  have hc := quad_curve_cross hMA hcross hL x₀ x₁ x₂ x₃ hB0 u w r α β hα (fun j ↦ by
    by_cases hj : j = j₀
    · left; subst hj; exact ⟨by simp [r], by simp [α, linForm4, m5Lin], by simp [β]⟩
    · right; refine ⟨by simp [r, hj], by simpa [linForm4, m5Lin] using hu_ker j hj, ?_, by simp [β, hj]⟩
      have hwj := congrFun hw j; dsimp only [m5Lin] at hwj; dsimp only [linForm4, Function.comp]; rw [hwj]; ring) i j₀
  have hzeq : (fun j : Fin 5 ↦ -β j / α j) = z := funext fun j ↦ by
    dsimp only [α, β]; split_ifs with h
    · subst h; simp [hzj0]
    · have hqb : quadForm4 x₃ (topB P x₀ x₁ x₂) (u ∘ edge5Of j) ≠ 0 := hu_QB j h
      have hzj := hznz j h; field_simp [hqb, hzj]
  rwa [hzeq] at hc

/-- Linear right inverse extraction: if `m5Lin a` is surjective, pick a linear right inverse `R : Fin 5 → Edge5 → K`
(from 5 basis vectors `R_i` with `m5Lin a R_i = Pi.single i 1`). -/
theorem exists_linear_rightInv {a : Fin 4 → K} (hsurj : ∀ s : Fin 5 → K, ∃ w : Edge5 → K, m5Lin a w = s) :
    ∃ R : Fin 5 → Edge5 → K, ∀ s : Fin 5 → K,
      m5Lin a (fun e ↦ ∑ i : Fin 5, s i * R i e) = s := by
  choose R hR using fun i : Fin 5 ↦ hsurj (Pi.single i 1)
  refine ⟨R, fun s ↦ funext fun j ↦ ?_⟩
  simp only [m5Lin, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ i : Fin 5, ∑ m : Fin 4, a m * (s i * R i (edge5Of j m))
      = ∑ i : Fin 5, s i * m5Lin a (R i) j := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [m5Lin, Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
    _ = ∑ i : Fin 5, s i * (Pi.single i (1 : K) : Fin 5 → K) j := by
        refine Finset.sum_congr rfl fun i _ ↦ by rw [hR i]
    _ = s j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hij; simp [Ne.symm hij]
        · intro h; exact absurd (Finset.mem_univ _) h

/-- Extract a simultaneous witness `u ∈ ker(m5Lin a)` with `∀ j, Q_B(u_j) ≠ 0` from individual
face witnesses `u^{(j)} ∈ ker(m5Lin a)` with `Q_B(u^{(j)}_j) ≠ 0`, whenever `m5Lin a` is surjective! -/
theorem exists_simultaneous_ker_witness [Infinite K] {F_B : MvPolynomial (Fin 4) K} {x₃ : K}
    {a : Fin 4 → K} (hsurj : ∀ s : Fin 5 → K, ∃ w : Edge5 → K, m5Lin a w = s)
    (hface : ∀ j : Fin 5, ∃ u : Edge5 → K, m5Lin a u = 0 ∧ quadForm4 x₃ F_B (u ∘ edge5Of j) ≠ 0) :
    ∃ u : Edge5 → K, m5Lin a u = 0 ∧ ∀ j : Fin 5, quadForm4 x₃ F_B (u ∘ edge5Of j) ≠ 0 := by
  obtain ⟨R, hR⟩ := exists_linear_rightInv hsurj
  -- Define linear projection `proj : Edge5 → MvPolynomial Edge5 K` onto `ker(m5Lin a)`:
  let m5Poly (j : Fin 5) : MvPolynomial Edge5 K := ∑ m : Fin 4, C (a m) * X (edge5Of j m)
  let proj (e : Edge5) : MvPolynomial Edge5 K := X e - ∑ i : Fin 5, C (R i e) * m5Poly i
  have hproj_ev (v : Edge5 → K) (e : Edge5) :
      eval v (proj e) = v e - ∑ i : Fin 5, m5Lin a v i * R i e := by
    simp only [proj, m5Poly, map_sub, eval_X, map_sum, map_mul, eval_C, m5Lin]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hproj_ker (v : Edge5 → K) : m5Lin a (fun e ↦ eval v (proj e)) = 0 := by
    funext j
    have hlin : m5Lin a (fun e ↦ v e - ∑ i : Fin 5, m5Lin a v i * R i e) j =
        m5Lin a v j - m5Lin a (fun e ↦ ∑ i : Fin 5, m5Lin a v i * R i e) j := by
      simp only [m5Lin, mul_sub, Finset.sum_sub_distrib]
    simp_rw [hproj_ev]
    rw [hlin, hR (m5Lin a v), sub_self]; rfl
  let Pj (j : Fin 5) : MvPolynomial Edge5 K := aeval (fun m ↦ proj (edge5Of j m)) (quadForm4Poly x₃ F_B)
  have hPj_ne (j : Fin 5) : Pj j ≠ 0 := by
    obtain ⟨uj, huj_ker, huj_ne⟩ := hface j
    intro h0
    have hev := congrArg (eval uj) h0
    rw [map_zero, show Pj j = aeval (fun m ↦ proj (edge5Of j m)) (quadForm4Poly x₃ F_B) from rfl,
      eval_aeval_eq, eval_quadForm4Poly] at hev
    have heq : (fun m ↦ eval uj (proj (edge5Of j m))) = uj ∘ edge5Of j := funext fun m ↦ by
      rw [hproj_ev, huj_ker]; simp
    rw [heq] at hev; exact huj_ne hev
  have hprod_ne : (∏ j : Fin 5, Pj j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hPj_ne j
  obtain ⟨v, hv⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod_ne
  rw [map_prod, Finset.prod_ne_zero_iff] at hv
  refine ⟨fun e ↦ eval v (proj e), hproj_ker v, fun j ↦ ?_⟩
  have hvj := hv j (Finset.mem_univ _)
  rwa [show Pj j = aeval (fun m ↦ proj (edge5Of j m)) (quadForm4Poly x₃ F_B) from rfl,
    eval_aeval_eq, eval_quadForm4Poly] at hvj

/-- Extract a simultaneous omit-`j₀` witness `u` (`m5Lin a u j₀ ≠ 0`, `∀ j ≠ j₀, m5Lin a u j = 0 ∧ Q_B(u_j) ≠ 0`)
from individual witnesses `u^{(j)}` (`∀ i ≠ j₀, m5Lin a u^{(j)} i = 0 ∧ Q_B(u^{(j)}_j) ≠ 0`)! -/
theorem exists_simultaneous_omit_witness [Infinite K] {F_B : MvPolynomial (Fin 4) K} {x₃ : K}
    {a : Fin 4 → K} (hsurj : ∀ s : Fin 5 → K, ∃ w : Edge5 → K, m5Lin a w = s)
    (j₀ : Fin 5)
    (hface : ∀ j ≠ j₀, ∃ u : Edge5 → K, (∀ i ≠ j₀, m5Lin a u i = 0) ∧ quadForm4 x₃ F_B (u ∘ edge5Of j) ≠ 0) :
    ∃ u : Edge5 → K, m5Lin a u j₀ ≠ 0 ∧ (∀ j ≠ j₀, m5Lin a u j = 0) ∧
      (∀ j ≠ j₀, quadForm4 x₃ F_B (u ∘ edge5Of j) ≠ 0) := by
  obtain ⟨R, hR⟩ := exists_linear_rightInv hsurj
  let m5Poly (j : Fin 5) : MvPolynomial Edge5 K := ∑ m : Fin 4, C (a m) * X (edge5Of j m)
  let proj (e : Edge5) : MvPolynomial Edge5 K :=
    X e - ∑ i ∈ Finset.univ.erase j₀, C (R i e) * m5Poly i
  have hproj_ev (v : Edge5 → K) (e : Edge5) :
      eval v (proj e) = v e - ∑ i : Fin 5, Function.update (m5Lin a v) j₀ 0 i * R i e := by
    simp only [proj, m5Poly, map_sub, eval_X, map_sum, map_mul, eval_C]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), Function.update_self, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun i hi ↦ by
      rw [Function.update_of_ne (Finset.mem_erase.mp hi).1, m5Lin]; ring
  have hproj_m5 (v : Edge5 → K) (j : Fin 5) :
      m5Lin a (fun e ↦ eval v (proj e)) j = if j = j₀ then m5Lin a v j₀ else 0 := by
    have hlin : m5Lin a (fun e ↦ v e - ∑ i : Fin 5, Function.update (m5Lin a v) j₀ 0 i * R i e) j =
        m5Lin a v j - m5Lin a (fun e ↦ ∑ i : Fin 5, Function.update (m5Lin a v) j₀ 0 i * R i e) j := by
      simp only [m5Lin, mul_sub, Finset.sum_sub_distrib]
    simp_rw [hproj_ev]
    rw [hlin, hR (Function.update (m5Lin a v) j₀ 0)]
    by_cases hj : j = j₀
    · subst hj; simp
    · simp [hj]
  let P0 : MvPolynomial Edge5 K := m5Poly j₀
  have hP0_ne : P0 ≠ 0 := by
    obtain ⟨w, hw⟩ := hsurj (Pi.single j₀ 1)
    intro h0
    have hev := congrArg (eval w) h0
    have h1 : eval w P0 = m5Lin a w j₀ := by simp [P0, m5Poly, m5Lin]
    rw [map_zero, h1, hw, Pi.single_eq_same] at hev; exact one_ne_zero hev
  let Pj (j : Fin 5) : MvPolynomial Edge5 K := aeval (fun m ↦ proj (edge5Of j m)) (quadForm4Poly x₃ F_B)
  have hPj_ne (j : Fin 5) (hj : j ≠ j₀) : Pj j ≠ 0 := by
    obtain ⟨uj, huj_ker, huj_ne⟩ := hface j hj
    intro h0
    have hev := congrArg (eval uj) h0
    rw [map_zero, show Pj j = aeval (fun m ↦ proj (edge5Of j m)) (quadForm4Poly x₃ F_B) from rfl,
      eval_aeval_eq, eval_quadForm4Poly] at hev
    have hupd0 : Function.update (m5Lin a uj) j₀ 0 = 0 := funext fun i ↦ by
      by_cases hi : i = j₀
      · subst hi; simp
      · simp [hi, huj_ker i hi]
    have heq : (fun m ↦ eval uj (proj (edge5Of j m))) = uj ∘ edge5Of j := funext fun m ↦ by
      rw [hproj_ev, hupd0]; simp
    rw [heq] at hev; exact huj_ne hev
  have hprod_ne : P0 * ∏ j ∈ Finset.univ.erase j₀, Pj j ≠ 0 :=
    mul_ne_zero hP0_ne (Finset.prod_ne_zero_iff.mpr fun j hj ↦ hPj_ne j (Finset.mem_erase.mp hj).1)
  obtain ⟨v, hv⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod_ne
  rw [map_mul, map_prod] at hv
  have hv0 : eval v P0 ≠ 0 := left_ne_zero_of_mul hv
  have hvp : ∀ j ∈ Finset.univ.erase j₀, eval v (Pj j) ≠ 0 := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hv)
  refine ⟨fun e ↦ eval v (proj e), ?_, fun j hj ↦ by rw [hproj_m5, ite_eq_right hj], fun j hj ↦ ?_⟩
  · rw [hproj_m5, ite_eq_left rfl]; simpa [P0, m5Poly, m5Lin] using hv0
  · have hvj := hvp j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
    rwa [show Pj j = aeval (fun m ↦ proj (edge5Of j m)) (quadForm4Poly x₃ F_B) from rfl,
      eval_aeval_eq, eval_quadForm4Poly] at hvj

/-- Generic face-extension helper: given `j : Fin 5`, a subset `rows : Fin k → Fin 5` (`∀ r, rows r ≠ j`),
and columns `cols : Fin k → Fin 10` disjoint from the 4 edges touching `j` (`∀ r m, fin10OfEdge (edge5Of j m) ≠ cols r`)
with `((m5Mat a).submatrix rows cols).det ≠ 0`, ANY `u₀ : Fin 4 → K` extends to `u : Edge5 → K`
with `u ∘ edge5Of j = u₀` AND `∀ r, m5Lin a u (rows r) = 0`! -/
theorem extend_face_of_submatrix_det_ne_zero {k : ℕ} (a : Fin 4 → K) (j : Fin 5)
    (rows : Fin k → Fin 5) (cols : Fin k → Fin 10)
    (hdisj : ∀ (r : Fin k) (m : Fin 4), fin10OfEdge (edge5Of j m) ≠ cols r)
    (hdet : ((m5Mat a).submatrix rows cols).det ≠ 0) (u₀ : Fin 4 → K) :
    ∃ u : Edge5 → K, u ∘ edge5Of j = u₀ ∧ ∀ r : Fin k, m5Lin a u (rows r) = 0 := by
  classical
  -- Base vector `base : Fin 10 → K` placing `u₀ m` on `edge5Of j m` and `0` elsewhere:
  let base : Fin 10 → K := fun c ↦ ∑ m : Fin 4, if fin10OfEdge (edge5Of j m) = c then u₀ m else 0
  have hbase_j (m : Fin 4) : base (fin10OfEdge (edge5Of j m)) = u₀ m := by
    dsimp only [base]
    rw [Finset.sum_eq_single m]
    · simp
    · intro m' _ hm'
      have hne : fin10OfEdge (edge5Of j m') ≠ fin10OfEdge (edge5Of j m) := fun heq ↦
        hm' (edge5Of_injective_right j (by
          have := congrArg edgeOfFin10 heq; rwa [edgeOfFin10_fin10OfEdge, edgeOfFin10_fin10OfEdge] at this))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  let A : Matrix (Fin k) (Fin k) K := (m5Mat a).submatrix rows cols
  let rhs : Fin k → K := fun r ↦ -((m5Mat a *ᵥ base) (rows r))
  let y : Fin k → K := A.det⁻¹ • A.cramer rhs
  let corr : Fin 10 → K := fun c ↦ ∑ r : Fin k, if cols r = c then y r else 0
  have hcorr_j (m : Fin 4) : corr (fin10OfEdge (edge5Of j m)) = 0 := by
    dsimp only [corr]; refine Finset.sum_eq_zero fun r _ ↦ by simp [(hdisj r m).symm]
  have hAy : A *ᵥ y = rhs := by
    dsimp only [y]; rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  refine ⟨fun e ↦ base (fin10OfEdge e) + corr (fin10OfEdge e), ?_, ?_⟩
  · funext m; dsimp only [Function.comp]; rw [hbase_j m, hcorr_j m, add_zero]
  · intro r
    rw [← m5Mat_mulVec a (fun c ↦ base c + corr c) (rows r)]
    have hadd : (m5Mat a *ᵥ (fun c ↦ base c + corr c)) (rows r) =
        (m5Mat a *ᵥ base) (rows r) + (m5Mat a *ᵥ corr) (rows r) := by
      simp only [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
    have hrow : (m5Mat a *ᵥ corr) (rows r) = (A *ᵥ y) r := by
      simp only [Matrix.mulVec, dotProduct, A, Matrix.submatrix_apply, corr, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_eq_single (cols s)]
      · simp
      · intro c _ hc; simp [Ne.symm hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hadd, hrow, hAy]; dsimp only [rhs]; ring

end Branch1Helpers

/-! ## Section 2: Face Extenders & Complete Proof of Branch 1 (`branch1_top_proportional`) -/

section Branch1Main

variable {K : Type*} [Field K]

private lemma det4_expand (A : Matrix (Fin 4) (Fin 4) K) :
    A.det =
      A 0 0 * (A 1 1 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) +
               A 1 3 * (A 2 1 * A 3 2 - A 2 2 * A 3 1)) -
      A 0 1 * (A 1 0 * (A 2 2 * A 3 3 - A 2 3 * A 3 2) - A 1 2 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
               A 1 3 * (A 2 0 * A 3 2 - A 2 2 * A 3 0)) +
      A 0 2 * (A 1 0 * (A 2 1 * A 3 3 - A 2 3 * A 3 1) - A 1 1 * (A 2 0 * A 3 3 - A 2 3 * A 3 0) +
               A 1 3 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) -
      A 0 3 * (A 1 0 * (A 2 1 * A 3 2 - A 2 2 * A 3 1) - A 1 1 * (A 2 0 * A 3 2 - A 2 2 * A 3 0) +
               A 1 2 * (A 2 0 * A 3 1 - A 2 1 * A 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  have hs0 : (0 : Fin 4).succ = 1 := rfl
  have hs1 : (1 : Fin 4).succ = 2 := rfl
  have hs2 : (2 : Fin 4).succ = 3 := rfl
  have ha0 : ∀ k : Fin 3, (0 : Fin 4).succAbove k = ![1, 2, 3] k := by decide
  have ha1 : ∀ k : Fin 3, (1 : Fin 4).succAbove k = ![0, 2, 3] k := by decide
  have ha2 : ∀ k : Fin 3, (2 : Fin 4).succAbove k = ![0, 1, 3] k := by decide
  have ha3 : ∀ k : Fin 3, (3 : Fin 4).succAbove k = ![0, 1, 2] k := by decide
  simp only [ha0, ha1, ha2, ha3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  norm_num; ring

private lemma eval_update_of_pderiv_eq_zero [CharZero K] {G : MvPolynomial (Fin 4) K} {m : Fin 4}
    (hp0 : pderiv m G = 0) (v : Fin 4 → K) (a : K) :
    eval (Function.update v m a) G = eval v G := by
  have hdeg0 : G.degreeOf m = 0 := by
    rw [degreeOf_eq_sup]; refine Nat.eq_zero_of_le_zero (Finset.sup_le fun d hd ↦ ?_)
    by_contra hd0; push Not at hd0
    have hc := congrArg (fun p ↦ p.coeff (d - Finsupp.single m 1)) hp0
    rw [AddMonoidAlgebra.coeff_zero, coeff_pderiv] at hc
    have hadd : d - Finsupp.single m 1 + Finsupp.single m 1 = d := by
      ext q; by_cases hq : q = m
      · subst hq; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
      · simp [Ne.symm hq]
    rw [hadd] at hc
    have hpos : (((d - Finsupp.single m 1 : Fin 4 →₀ ℕ) m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hc' : G.coeff d * (((d - Finsupp.single m 1 : Fin 4 →₀ ℕ) m + 1 : ℕ) : K) = 0 := by
      simpa [Nat.cast_add, Nat.cast_one] using hc
    exact mul_ne_zero (mem_support_iff.mp hd) hpos hc'
  have u1 := eval_update_of_degreeOf_le_one (hdeg0.le.trans (Nat.zero_le 1)) v a
  have u2 := eval_update_of_degreeOf_le_one (hdeg0.le.trans (Nat.zero_le 1)) v (v m)
  rw [Function.update_eq_self] at u2
  rw [hp0, map_zero, mul_zero, zero_add] at u1 u2
  rw [u1, ← u2]

private lemma degreeOf_pderiv_le_4 (i j : Fin 4) (f : MvPolynomial (Fin 4) K) :
    (pderiv i f).degreeOf j ≤ f.degreeOf j := by
  rw [degreeOf_eq_sup]; refine Finset.sup_le fun d hd ↦ ?_
  have hm : d + Finsupp.single i 1 ∈ f.support := by
    rw [mem_support_iff] at hd ⊢; rw [coeff_pderiv] at hd; exact left_ne_zero_of_mul hd
  calc d j ≤ (d + Finsupp.single i 1 : Fin 4 →₀ ℕ) j := by simp only [Finsupp.add_apply]; omega
    _ ≤ f.degreeOf j := monomial_le_degreeOf j hm

private lemma eval_update_of_degreeOf_zero_4 {i : Fin 4} {f : MvPolynomial (Fin 4) K}
    (hf : f.degreeOf i = 0) (v : Fin 4 → K) (c : K) :
    eval (Function.update v i c) f = eval v f := by
  have hp0 : pderiv i f = 0 := by
    ext d; rw [coeff_pderiv]
    by_cases hc : f.coeff (d + Finsupp.single i 1) = 0
    · rw [hc, zero_mul]; rfl
    · exfalso
      have hle := (monomial_le_degreeOf i (mem_support_iff.mpr hc)).trans hf.le
      simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle; omega
  have u1 := eval_update_of_degreeOf_le_one (hf.le.trans (Nat.zero_le 1)) v c
  have u2 := eval_update_of_degreeOf_le_one (hf.le.trans (Nat.zero_le 1)) v (v i)
  rw [Function.update_eq_self] at u2
  rw [hp0, map_zero, mul_zero, zero_add] at u1 u2
  rw [u1, ← u2]

/-- For `a` with `∑ a = 0`, `a 0 + a 1 ≠ 0`, and `|supp(a)| ≥ 3` (not `(0,2)`, `(0,3)`, `(1,3)`, `(1,2)`),
every face `j : Fin 5` extends ANY `u₀ ∈ ker(L_A)` to `u ∈ ker(m5Lin a)`! -/
theorem extend_face_ge3Supp {a : Fin 4 → K} (hsum : a 0 + a 1 + a 2 + a 3 = 0)
    (h01 : a 0 + a 1 ≠ 0)
    (hnot02 : ¬ (a 1 = 0 ∧ a 3 = 0)) (hnot03 : ¬ (a 1 = 0 ∧ a 2 = 0))
    (hnot13 : ¬ (a 0 = 0 ∧ a 2 = 0)) (hnot12 : ¬ (a 0 = 0 ∧ a 3 = 0))
    (u₀ : Fin 4 → K) (hu₀ : ∑ m : Fin 4, a m * u₀ m = 0) (j : Fin 5) :
    ∃ u : Edge5 → K, u ∘ edge5Of j = u₀ ∧ m5Lin a u = 0 := by
  have h3 : a 3 = -(a 0 + a 1 + a 2) := by linear_combination hsum
  have hgo' (cols : Fin 4 → Fin 10)
      (hdisj : ∀ (r : Fin 4) (m : Fin 4), fin10OfEdge (edge5Of j m) ≠ cols r)
      (hdet : ((m5Mat a).submatrix j.succAbove cols).det ≠ 0) :
      ∃ u : Edge5 → K, u ∘ edge5Of j = u₀ ∧ m5Lin a u = 0 := by
    obtain ⟨u, huj, hrows⟩ := extend_face_of_submatrix_det_ne_zero a j j.succAbove cols hdisj hdet u₀
    refine ⟨u, huj, funext fun i ↦ ?_⟩
    by_cases hij : i = j
    · subst hij
      have hfu : ∀ m, u (edge5Of i m) = u₀ m := fun m ↦ congrFun huj m
      simp only [m5Lin, hfu]; exact hu₀
    · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hij
      exact hrows r
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by fin_cases j <;> simp) with rfl | rfl | rfl | rfl | rfl
  · -- j = 0: minors [4,5,6,7], [5,7,8,9], [4,5,6,8], [4,5,6,9]
    have hd1 : ((m5Mat a).submatrix (0 : Fin 5).succAbove ![4, 5, 6, 7]).det = (a 1) ^ 2 * a 2 * (a 1 + a 2) := by
      rw [det4_expand]; simp only [Matrix.submatrix_apply, m5Mat, Matrix.of_apply, Fin.sum_univ_four]
      simp [edge5Of, fin10OfEdge, h3]; ring
    have hd2 : ((m5Mat a).submatrix (0 : Fin 5).succAbove ![5, 7, 8, 9]).det = (a 2) ^ 2 * (a 0 + a 1) * a 3 := by
      rw [det4_expand]; simp only [Matrix.submatrix_apply, m5Mat, Matrix.of_apply, Fin.sum_univ_four]
      simp [edge5Of, fin10OfEdge, h3]; ring
    have hd3 : ((m5Mat a).submatrix (0 : Fin 5).succAbove ![4, 5, 6, 8]).det = (a 1) ^ 2 * (a 1 + a 2) * a 3 := by
      rw [det4_expand]; simp only [Matrix.submatrix_apply, m5Mat, Matrix.of_apply, Fin.sum_univ_four]
      simp [edge5Of, fin10OfEdge, h3]; ring
    have hd4 : ((m5Mat a).submatrix (0 : Fin 5).succAbove ![4, 5, 6, 9]).det = -(a 1) ^ 2 * (a 0 + a 1) * a 3 := by
      rw [det4_expand]; simp only [Matrix.submatrix_apply, m5Mat, Matrix.of_apply, Fin.sum_univ_four]
      simp [edge5Of, fin10OfEdge, h3]; ring
    by_cases ha1 : a 1 = 0
    · have ha2 : a 2 ≠ 0 := fun h ↦ hnot03 ⟨ha1, h⟩
      have ha3 : a 3 ≠ 0 := fun h ↦ hnot02 ⟨ha1, h⟩
      exact hgo' ![5, 7, 8, 9] (by decide) (by rw [hd2]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha2) h01) ha3)
    · by_cases ha3 : a 3 ≠ 0
      · exact hgo' ![4, 5, 6, 9] (by decide) (by rw [hd4]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 ha1)) h01) ha3)
      · push Not at ha3
        have ha0 : a 0 ≠ 0 := fun h ↦ hnot12 ⟨h, ha3⟩
        have h12 : a 1 + a 2 ≠ 0 := fun h ↦ ha0 (by linear_combination hsum - h - ha3)
        have ha2 : a 2 ≠ 0 := fun h ↦ h01 (by linear_combination hsum - h - ha3)
        exact hgo' ![4, 5, 6, 7] (by decide) (by rw [hd1]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha1) ha2) h12)
  · -- j = 1: minors [1,7,8,9], [1,2,3,7], [1,2,3,8], [1,2,3,9]
    have hd1 : ((m5Mat a).submatrix (1 : Fin 5).succAbove ![1, 7, 8, 9]).det = a 1 * a 2 * (a 0 + a 1) * a 3 := by
      rw [det4_expand]; simp only [Matrix.submatrix_apply, m5Mat, Matrix.of_apply, Fin.sum_univ_four]
      simp [edge5Of, fin10OfEdge, h3]; ring
    have hd2 : ((m5Mat a).submatrix (1 : Fin 5).succAbove ![1, 2, 3, 7]).det = (a 0) ^ 2 * a 2 * (a 1 + a 2) := by
      rw [det4_expand]; simp only [Matrix.submatrix_apply, m5Mat, Matrix.of_apply, Fin.sum_univ_four]
      simp [edge5Of, fin10OfEdge, h3]; ring
    have hd4 : ((m5Mat a).submatrix (1 : Fin 5).succAbove ![1, 2, 3, 9]).det = -(a 0) ^ 2 * (a 0 + a 1) * a 3 := by
      rw [det4_expand]; simp only [Matrix.submatrix_apply, m5Mat, Matrix.of_apply, Fin.sum_univ_four]
      simp [edge5Of, fin10OfEdge, h3]; ring
    by_cases ha0 : a 0 = 0
    · have ha1 : a 1 ≠ 0 := fun h ↦ h01 (by rw [ha0, h]; ring)
      have ha2 : a 2 ≠ 0 := fun h ↦ hnot13 ⟨ha0, h⟩
      have ha3 : a 3 ≠ 0 := fun h ↦ hnot12 ⟨ha0, h⟩
      exact hgo' ![1, 7, 8, 9] (by decide) (by rw [hd1]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha1 ha2) h01) ha3)
    · by_cases ha3 : a 3 ≠ 0
      · exact hgo' ![1, 2, 3, 9] (by decide) (by rw [hd4]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 ha0)) h01) ha3)
      · push Not at ha3
        have h12 : a 1 + a 2 ≠ 0 := fun h ↦ ha0 (by linear_combination hsum - h - ha3)
        have ha2 : a 2 ≠ 0 := fun h ↦ h01 (by linear_combination hsum - h - ha3)
        exact hgo' ![1, 2, 3, 7] (by decide) (by rw [hd2]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha0) ha2) h12)
  · -- j = 2: minors [2,5,6,9], [0,2,3,5], [0,2,3,6]
    have hd1 : ((m5Mat a).submatrix (2 : Fin 5).succAbove ![2, 5, 6, 9]).det = a 1 * a 2 * (a 0 + a 1) * a 3 := by
      rw [det4_expand]; simp only [Matrix.submatrix_apply, m5Mat, Matrix.of_apply, Fin.sum_univ_four]
      simp [edge5Of, fin10OfEdge, h3]; ring
    have hd2 : ((m5Mat a).submatrix (2 : Fin 5).succAbove ![0, 2, 3, 5]).det = (a 0) ^ 2 * a 2 * (a 0 + a 1) := by
      rw [det4_expand]; simp only [Matrix.submatrix_apply, m5Mat, Matrix.of_apply, Fin.sum_univ_four]
      simp [edge5Of, fin10OfEdge, h3]; ring
    have hd3 : ((m5Mat a).submatrix (2 : Fin 5).succAbove ![0, 2, 3, 6]).det = (a 0) ^ 2 * (a 0 + a 1) * a 3 := by
      rw [det4_expand]; simp only [Matrix.submatrix_apply, m5Mat, Matrix.of_apply, Fin.sum_univ_four]
      simp [edge5Of, fin10OfEdge, h3]; ring
    by_cases ha0 : a 0 = 0
    · have ha1 : a 1 ≠ 0 := fun h ↦ h01 (by rw [ha0, h]; ring)
      have ha2 : a 2 ≠ 0 := fun h ↦ hnot13 ⟨ha0, h⟩
      have ha3 : a 3 ≠ 0 := fun h ↦ hnot12 ⟨ha0, h⟩
      exact hgo' ![2, 5, 6, 9] (by decide) (by rw [hd1]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha1 ha2) h01) ha3)
    · by_cases ha2 : a 2 ≠ 0
      · exact hgo' ![0, 2, 3, 5] (by decide) (by rw [hd2]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha0) ha2) h01)
      · push Not at ha2
        have ha3 : a 3 ≠ 0 := fun h ↦ h01 (by linear_combination hsum - ha2 - h)
        exact hgo' ![0, 2, 3, 6] (by decide) (by rw [hd3]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha0) h01) ha3)
  · -- j = 3: minors [1,4,6,8], [0,1,3,6], [0,1,3,4]
    have hd1 : ((m5Mat a).submatrix (3 : Fin 5).succAbove ![1, 4, 6, 8]).det = -(a 1) ^ 2 * (a 1 + a 2) * a 3 := by
      rw [det4_expand]; simp only [Matrix.submatrix_apply, m5Mat, Matrix.of_apply, Fin.sum_univ_four]
      simp [edge5Of, fin10OfEdge, h3]; ring
    have hd2 : ((m5Mat a).submatrix (3 : Fin 5).succAbove ![0, 1, 3, 6]).det = (a 0) ^ 2 * (a 0 + a 1) * a 3 := by
      rw [det4_expand]; simp only [Matrix.submatrix_apply, m5Mat, Matrix.of_apply, Fin.sum_univ_four]
      simp [edge5Of, fin10OfEdge, h3]; ring
    have hd3 : ((m5Mat a).submatrix (3 : Fin 5).succAbove ![0, 1, 3, 4]).det = (a 0) ^ 2 * a 1 * (a 0 + a 1) := by
      rw [det4_expand]; simp only [Matrix.submatrix_apply, m5Mat, Matrix.of_apply, Fin.sum_univ_four]
      simp [edge5Of, fin10OfEdge, h3]; ring
    by_cases ha0 : a 0 = 0
    · have ha1 : a 1 ≠ 0 := fun h ↦ h01 (by rw [ha0, h]; ring)
      have ha3 : a 3 ≠ 0 := fun h ↦ hnot12 ⟨ha0, h⟩
      have h12 : a 1 + a 2 ≠ 0 := fun h ↦ ha3 (by linear_combination hsum - ha0 - h)
      exact hgo' ![1, 4, 6, 8] (by decide) (by rw [hd1]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 ha1)) h12) ha3)
    · by_cases ha1 : a 1 ≠ 0
      · exact hgo' ![0, 1, 3, 4] (by decide) (by rw [hd3]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha0) ha1) h01)
      · push Not at ha1
        have ha3 : a 3 ≠ 0 := fun h ↦ hnot02 ⟨ha1, h⟩
        exact hgo' ![0, 1, 3, 6] (by decide) (by rw [hd2]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha0) h01) ha3)
  · -- j = 4: minors [1,4,5,7], [0,1,2,5], [0,1,2,4]
    have hd1 : ((m5Mat a).submatrix (4 : Fin 5).succAbove ![1, 4, 5, 7]).det = -(a 1) ^ 2 * a 2 * (a 1 + a 2) := by
      rw [det4_expand]; simp only [Matrix.submatrix_apply, m5Mat, Matrix.of_apply, Fin.sum_univ_four]
      simp [edge5Of, fin10OfEdge]; ring
    have hd2 : ((m5Mat a).submatrix (4 : Fin 5).succAbove ![0, 1, 2, 5]).det = (a 0) ^ 2 * a 2 * (a 0 + a 1) := by
      rw [det4_expand]; simp only [Matrix.submatrix_apply, m5Mat, Matrix.of_apply, Fin.sum_univ_four]
      simp [edge5Of, fin10OfEdge]; ring
    have hd3 : ((m5Mat a).submatrix (4 : Fin 5).succAbove ![0, 1, 2, 4]).det = (a 0) ^ 2 * a 1 * (a 0 + a 1) := by
      rw [det4_expand]; simp only [Matrix.submatrix_apply, m5Mat, Matrix.of_apply, Fin.sum_univ_four]
      simp [edge5Of, fin10OfEdge]; ring
    by_cases ha0 : a 0 = 0
    · have ha1 : a 1 ≠ 0 := fun h ↦ h01 (by rw [ha0, h]; ring)
      have ha2 : a 2 ≠ 0 := fun h ↦ hnot13 ⟨ha0, h⟩
      have ha3 : a 3 ≠ 0 := fun h ↦ hnot12 ⟨ha0, h⟩
      have h12 : a 1 + a 2 ≠ 0 := fun h ↦ ha3 (by linear_combination hsum - ha0 - h)
      exact hgo' ![1, 4, 5, 7] (by decide) (by rw [hd1]; exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 ha1)) ha2) h12)
    · by_cases ha1 : a 1 ≠ 0
      · exact hgo' ![0, 1, 2, 4] (by decide) (by rw [hd3]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha0) ha1) h01)
      · push Not at ha1
        have ha2 : a 2 ≠ 0 := fun h ↦ hnot03 ⟨ha1, h⟩
        exact hgo' ![0, 1, 2, 5] (by decide) (by rw [hd2]; exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 ha0) ha2) h01)

/-- Helper for `3 × 3` omit-`j₀` face extensions: covers `a0+a1=0`, `nonadj(0,2)`, `nonadj(0,3)`, `nonadj(1,3)`! -/
private theorem omit_extend_of_det3 (a : Fin 4 → K) (j₀ j : Fin 5) (hj : j ≠ j₀)
    (rows : Fin 3 → Fin 5) (hrows_cov : ∀ i : Fin 5, i ≠ j₀ → i ≠ j → ∃ r : Fin 3, rows r = i)
    (cols : Fin 3 → Fin 10) (hdisj : ∀ (r : Fin 3) (m : Fin 4), fin10OfEdge (edge5Of j m) ≠ cols r)
    (hdet : ((m5Mat a).submatrix rows cols).det ≠ 0)
    (u₀ : Fin 4 → K) (hu₀ : ∑ m : Fin 4, a m * u₀ m = 0) :
    ∃ u : Edge5 → K, u ∘ edge5Of j = u₀ ∧ ∀ i ≠ j₀, m5Lin a u i = 0 := by
  obtain ⟨u, huj, hrows⟩ := extend_face_of_submatrix_det_ne_zero a j rows cols hdisj hdet u₀
  refine ⟨u, huj, fun i hi ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; have hfu : ∀ m, u (edge5Of i m) = u₀ m := fun m ↦ congrFun huj m
    simp only [m5Lin, hfu]; exact hu₀
  · obtain ⟨r, rfl⟩ := hrows_cov i hi hij; exact hrows r

set_option maxHeartbeats 800000 in
/-- **Branch 1 (`L_A ∤ Q_B`) for Alternating `a = c * (1, -1, 1, -1)`** via `proportional_of_two_zero_slot_04`! -/
theorem branch1_alt [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i k : Fin 5, crossPoly4 (polyFn P) i k = 0)
    (hL : layerPoly P = 0) {x₀ x₁ x₂ x₃ : K}
    (hB0 : ∀ m : Fin 4, diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m = 0)
    (hprop1 : ∀ (t : K) (m₁ m₂ : Fin 4),
      diagTaylor1Vec t (topA P x₀ x₁ x₂) m₁ * diagTaylor1Vec t (topB P x₀ x₁ x₂) m₂ =
      diagTaylor1Vec t (topA P x₀ x₁ x₂) m₂ * diagTaylor1Vec t (topB P x₀ x₁ x₂) m₁)
    (ha0 : diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) 0 ≠ 0)
    (ha1 : diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) 1 = -diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) 0)
    (ha2 : diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) 2 = diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) 0)
    (ha3 : diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) 3 = -diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) 0)
    {u₀ : Fin 4 → K} (hu₀_ker : linForm4 x₃ (topA P x₀ x₁ x₂) u₀ = 0)
    (hu₀_QB : quadForm4 x₃ (topB P x₀ x₁ x₂) u₀ ≠ 0) :
    ∀ y w : Fin 4 → K,
      eval y (topB P x₁ x₂ x₃) * eval w (topA P x₁ x₂ x₃) =
      eval w (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) := by
  set F_A := topA P x₀ x₁ x₂
  set F_B := topB P x₀ x₁ x₂
  set a := diagTaylor1Vec x₃ F_A
  have hMA_B := isMultiAffine_topB hMA x₀ x₁ x₂
  have hdB := eval_diag_topB_eq_zero hMA hL x₀ x₁ x₂
  have hu₀_rel : u₀ 0 - u₀ 1 + u₀ 2 - u₀ 3 = 0 := by
    have hmul : a 0 * (u₀ 0 - u₀ 1 + u₀ 2 - u₀ 3) = 0 := by
      rw [linForm4, Fin.sum_univ_four] at hu₀_ker
      linear_combination hu₀_ker - u₀ 1 * ha1 - u₀ 2 * ha2 - u₀ 3 * ha3
    exact (mul_eq_zero.mp hmul).resolve_left ha0
  -- Zero-slot `j₀ = 0`: `u_0 = 0`, 3 free params `(t 0, t 1, t 2)`!
  have hc0 : ∀ z : Fin 5 → K, z 0 = 0 → (∀ j ≠ 0, z j ≠ 0) →
      ∀ i : Fin 5,
        eval (fun m ↦ z (i.succAbove m)) (topB P x₁ x₂ x₃) *
          eval (fun m ↦ z ((0 : Fin 5).succAbove m)) (topA P x₁ x₂ x₃) =
        eval (fun m ↦ z ((0 : Fin 5).succAbove m)) (topB P x₁ x₂ x₃) *
          eval (fun m ↦ z (i.succAbove m)) (topA P x₁ x₂ x₃) := by
    let uParam (t : Fin 3 → K) : Edge5 → K := fun e ↦
      (![0, 0, 0, 0, t 0, t 1, t 1 - t 0, t 2, t 2 - t 0, t 2 - t 1] : Fin 10 → K) (fin10OfEdge e)
    let Pj (j : Fin 5) : MvPolynomial (Fin 3) K :=
      aeval (fun m ↦ (![0, 0, 0, 0, X 0, X 1, X 1 - X 0, X 2, X 2 - X 0, X 2 - X 1] : Fin 10 → MvPolynomial (Fin 3) K)
        (fin10OfEdge (edge5Of j m))) (quadForm4Poly x₃ F_B)
    have hPj_ev (j : Fin 5) (t : Fin 3 → K) : eval t (Pj j) = quadForm4 x₃ F_B (uParam t ∘ edge5Of j) := by
      dsimp only [Pj]; rw [eval_aeval_eq, eval_quadForm4Poly]
      congr 2; funext m; dsimp only [uParam, Function.comp]
      fin_cases j <;> fin_cases m <;> simp [edge5Of, fin10OfEdge]
    -- Each `j ∈ {1, 2, 3, 4}` hits `u₀ - u₀ 0`:
    have hQB_shift : quadForm4 x₃ F_B (fun m ↦ u₀ m + (-u₀ 0)) ≠ 0 := by
      rw [quadForm4_add_const_on_ker hMA_B hdB x₃ ⟨0, ha0⟩ hB0 hprop1 hu₀_ker (-u₀ 0)]
      exact hu₀_QB
    have hPj_ne (j : Fin 5) (hj : j ≠ 0) : Pj j ≠ 0 := by
      intro h0
      have hhit : ∃ t : Fin 3 → K, uParam t ∘ edge5Of j = fun m ↦ u₀ m + (-u₀ 0) := by
        fin_cases j
        · exact absurd rfl hj
        · refine ⟨![u₀ 1 - u₀ 0, u₀ 2 - u₀ 0, 0], funext fun m ↦ ?_⟩
          fin_cases m <;> simp [uParam, edge5Of, fin10OfEdge] <;> first | (ring; done) | linear_combination hu₀_rel
        · refine ⟨![u₀ 1 - u₀ 0, 0, u₀ 2 - u₀ 0], funext fun m ↦ ?_⟩
          fin_cases m <;> simp [uParam, edge5Of, fin10OfEdge] <;> first | (ring; done) | linear_combination hu₀_rel
        · refine ⟨![0, u₀ 1 - u₀ 0, u₀ 2 - u₀ 0], funext fun m ↦ ?_⟩
          fin_cases m <;> simp [uParam, edge5Of, fin10OfEdge] <;> first | (ring; done) | linear_combination hu₀_rel
        · refine ⟨![u₀ 0 - u₀ 2, u₀ 1 - u₀ 2, 0], funext fun m ↦ ?_⟩
          fin_cases m <;> simp [uParam, edge5Of, fin10OfEdge] <;> first | (ring; done) | linear_combination hu₀_rel
      obtain ⟨t, ht⟩ := hhit
      have hev := congrArg (eval t) h0
      rw [map_zero, hPj_ev, ht] at hev; exact hQB_shift hev
    obtain ⟨t, ht⟩ := CubeType.exists_eval_ne_zero_iff.mpr
      (Finset.prod_ne_zero_iff.mpr fun j hj ↦ hPj_ne j (Finset.mem_erase.mp hj).1 :
        (∏ j ∈ Finset.univ.erase (0 : Fin 5), Pj j) ≠ 0)
    rw [map_prod, Finset.prod_ne_zero_iff] at ht
    let u := uParam t
    have hu_QB (j : Fin 5) (hj : j ≠ 0) : quadForm4 x₃ F_B (u ∘ edge5Of j) ≠ 0 := by
      have h := ht j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩); rwa [hPj_ev] at h
    have hu_ker (j : Fin 5) : linForm4 x₃ F_A (u ∘ edge5Of j) = 0 := by
      have ha1' : diagTaylor1Vec x₃ F_A 1 = -diagTaylor1Vec x₃ F_A 0 := ha1
      have ha2' : diagTaylor1Vec x₃ F_A 2 = diagTaylor1Vec x₃ F_A 0 := ha2
      have ha3' : diagTaylor1Vec x₃ F_A 3 = -diagTaylor1Vec x₃ F_A 0 := ha3
      fin_cases j <;> simp [linForm4, Fin.sum_univ_four, u, uParam, edge5Of, fin10OfEdge, ha1', ha2', ha3'] <;> ring
    have hu0_zero : u ∘ edge5Of 0 = fun _ ↦ 0 := funext fun m ↦ by fin_cases m <;> rfl
    have hQA0 : quadForm4 x₃ F_A (u ∘ edge5Of 0) = 0 := by
      rw [hu0_zero, quadForm4_eq_six_pairs (isMultiAffine_topA hMA x₀ x₁ x₂)]; ring
    have hQB0 : quadForm4 x₃ F_B (u ∘ edge5Of 0) = 0 := by
      rw [hu0_zero, quadForm4_eq_six_pairs hMA_B]; ring
    -- Lift from open locus `{z₁ z₂ z₃ z₄ * (s₁ - s₂ + s₃ - s₄) ≠ 0}` to all `{z₀ = 0}`!
    let β (j : Fin 5) : K := quadForm4 x₃ F_B (u ∘ edge5Of j)
    let qA (j : Fin 5) : K := quadForm4 x₃ F_A (u ∘ edge5Of j)
    intro z hz0 hznz i
    -- Prove cross-equation on all of `Fin 4 → K` (representing `(z₁, z₂, z₃, z₄)`) by Zariski density!
    let sub_i : Fin 4 → MvPolynomial (Fin 4) K := fun m ↦
      if h0 : i.succAbove m = 0 then 0 else X ((i.succAbove m).pred h0)
    let Cpoly : MvPolynomial (Fin 4) K :=
      aeval sub_i (topB P x₁ x₂ x₃) * topA P x₁ x₂ x₃ - topB P x₁ x₂ x₃ * aeval sub_i (topA P x₁ x₂ x₃)
    -- Cleared denominator polynomial for `s₁ - s₂ + s₃ - s₄`:
    let Gpoly : MvPolynomial (Fin 4) K :=
      (∏ m : Fin 4, X m) *
        (C (-β 1) * X 1 * X 2 * X 3 - C (-β 2) * X 0 * X 2 * X 3 +
         C (-β 3) * X 0 * X 1 * X 3 - C (-β 4) * X 0 * X 1 * X 2 -
         C (qA 1 - qA 2 + qA 3 - qA 4) * (X 0 * X 1 * X 2 * X 3))
    have hG_ne : Gpoly ≠ 0 := by
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ X_ne_zero m) ?_
      intro h0
      have hev := congrArg (eval ![0, 1, 1, 1]) h0
      simp at hev
      exact hu_QB 1 (by decide) hev
    have hC0 : Cpoly = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_ne fun v hv ↦ ?_
      simp only [Gpoly, map_mul, map_prod, eval_X] at hv
      have hvnz : ∀ m : Fin 4, v m ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hv)) m (Finset.mem_univ _)
      let zv : Fin 5 → K := ![0, v 0, v 1, v 2, v 3]
      let s : Fin 5 → K := fun j ↦
        if j = 0 then (-β 1 / v 0 - qA 1) - (-β 2 / v 1 - qA 2) + (-β 3 / v 2 - qA 3) - (-β 4 / v 3 - qA 4)
        else -β j / zv j - qA j
      have hs0_ne : s 0 ≠ 0 := by
        have hr := right_ne_zero_of_mul hv
        intro h0; apply hr
        dsimp only [s] at h0; simp only [ite_true] at h0
        simp only [map_sub, map_add, map_mul, eval_C, eval_X]
        have hmul : (v 0 * v 1 * v 2 * v 3) *
            ((-β 1 / v 0 - qA 1) - (-β 2 / v 1 - qA 2) + (-β 3 / v 2 - qA 3) - (-β 4 / v 3 - qA 4)) = 0 := by
          rw [h0, mul_zero]
        have h0' := hvnz 0; have h1' := hvnz 1; have h2' := hvnz 2; have h3' := hvnz 3
        field_simp [h0', h1', h2', h3'] at hmul
        linear_combination hmul
      have hrel : s 0 - s 1 + s 2 - s 3 + s 4 = 0 := by
        simp [s, zv]; ring
      obtain ⟨w, hw⟩ := m5Lin_solve_alt ha0 ha1 ha2 ha3 hrel
      let α : Fin 5 → K := fun j ↦ s j + qA j
      have hα : ∀ j : Fin 5, α j ≠ 0 := fun j ↦ by
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by fin_cases j <;> simp) with rfl | rfl | rfl | rfl | rfl
        · dsimp only [α]; rw [show qA 0 = 0 from hQA0, add_zero]; exact hs0_ne
        · dsimp only [α, s, zv]; simp [show (1 : Fin 5) ≠ 0 by decide]; exact ⟨hu_QB 1 (by decide), hvnz 0⟩
        · dsimp only [α, s, zv]; simp [show (2 : Fin 5) ≠ 0 by decide]; exact ⟨hu_QB 2 (by decide), hvnz 1⟩
        · dsimp only [α, s, zv]; simp [show (3 : Fin 5) ≠ 0 by decide]; exact ⟨hu_QB 3 (by decide), hvnz 2⟩
        · dsimp only [α, s, zv]; simp [show (4 : Fin 5) ≠ 0 by decide]; exact ⟨hu_QB 4 (by decide), hvnz 3⟩
      have hc := quad_curve_cross hMA hcross hL x₀ x₁ x₂ x₃ hB0 u w (fun _ ↦ 2) α β hα (fun j ↦ Or.inr ⟨rfl,
        hu_ker j, by have hj := congrFun hw j; dsimp only [m5Lin] at hj; dsimp only [linForm4, Function.comp]; rw [hj], rfl⟩) i 0
      have hzeq : (fun j : Fin 5 ↦ -β j / α j) = zv := funext fun j ↦ by
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by fin_cases j <;> simp) with rfl | rfl | rfl | rfl | rfl
        · dsimp only [zv]; rw [show β 0 = 0 from hQB0]; simp
        · dsimp only [α, s, zv]; simp [show (1 : Fin 5) ≠ 0 by decide]
          have h1 : β 1 ≠ 0 := hu_QB 1 (by decide); have hv0 := hvnz 0; field_simp [h1, hv0]
        · dsimp only [α, s, zv]; simp [show (2 : Fin 5) ≠ 0 by decide]
          have h2 : β 2 ≠ 0 := hu_QB 2 (by decide); have hv1 := hvnz 1; field_simp [h2, hv1]
        · dsimp only [α, s, zv]; simp [show (3 : Fin 5) ≠ 0 by decide]
          have h3 : β 3 ≠ 0 := hu_QB 3 (by decide); have hv2 := hvnz 2; field_simp [h3, hv2]
        · dsimp only [α, s, zv]; simp [show (4 : Fin 5) ≠ 0 by decide]
          have h4 : β 4 ≠ 0 := hu_QB 4 (by decide); have hv3 := hvnz 3; field_simp [h4, hv3]
      rw [hzeq] at hc; dsimp only at hc
      have h0s : (fun m ↦ zv ((0 : Fin 5).succAbove m)) = v := funext fun m ↦ by fin_cases m <;> rfl
      have hsub_ev (Q : MvPolynomial (Fin 4) K) : eval v (aeval sub_i Q) = eval (fun m ↦ zv (i.succAbove m)) Q := by
        rw [eval_aeval_eq]; congr 2; funext m
        have hp : ∀ (j : Fin 5) (m : Fin 4) (u : Fin 4 → K),
            (if h0 : j.succAbove m = 0 then (0 : K) else u ((j.succAbove m).pred h0)) =
              (![0, u 0, u 1, u 2, u 3] : Fin 5 → K) (j.succAbove m) := fun j m u ↦ by
          fin_cases j <;> fin_cases m <;> rfl
        dsimp only [sub_i]; split_ifs with h0
        · simp [h0, zv]
        · simp only [eval_X]; have h := hp i m v; simp only [h0, ↓reduceDIte] at h; exact h
      simp only [Cpoly, map_sub, map_mul, hsub_ev]
      rw [h0s] at hc; exact sub_eq_zero.mpr hc
    have hev := congrArg (eval ![z 1, z 2, z 3, z 4]) hC0
    have hzeq' : (![0, z 1, z 2, z 3, z 4] : Fin 5 → K) = z := funext fun j ↦ by fin_cases j <;> simp [hz0]
    have hsub_ev (Q : MvPolynomial (Fin 4) K) :
        eval ![z 1, z 2, z 3, z 4] (aeval sub_i Q) = eval (fun m ↦ z (i.succAbove m)) Q := by
      rw [eval_aeval_eq]; congr 2; funext m
      have hp : ∀ (j : Fin 5) (m : Fin 4) (u : Fin 4 → K),
          (if h0 : j.succAbove m = 0 then (0 : K) else u ((j.succAbove m).pred h0)) =
            (![0, u 0, u 1, u 2, u 3] : Fin 5 → K) (j.succAbove m) := fun j m u ↦ by
        fin_cases j <;> fin_cases m <;> rfl
      dsimp only [sub_i]; split_ifs with h0
      · simp [h0, hz0]
      · simp only [eval_X]
        have h := hp i m ![z 1, z 2, z 3, z 4]
        rw [dite_eq_right h0] at h
        rw [h]; simpa using congrFun hzeq' (i.succAbove m)
    have h0s : (![z 1, z 2, z 3, z 4] : Fin 4 → K) = fun m ↦ z ((0 : Fin 5).succAbove m) := funext fun m ↦ by
      fin_cases m <;> rfl
    simp only [Cpoly, map_sub, map_mul, map_zero] at hev
    rw [hsub_ev, hsub_ev, h0s] at hev
    exact sub_eq_zero.mp hev
  -- Zero-slot `j₀ = 4`: `u_4 = 0`, 3 free params `(t 0, t 1, t 2)`!
  have hc4 : ∀ z : Fin 5 → K, z 4 = 0 → (∀ j ≠ 4, z j ≠ 0) →
      ∀ i : Fin 5,
        eval (fun m ↦ z (i.succAbove m)) (topB P x₁ x₂ x₃) *
          eval (fun m ↦ z ((4 : Fin 5).succAbove m)) (topA P x₁ x₂ x₃) =
        eval (fun m ↦ z ((4 : Fin 5).succAbove m)) (topB P x₁ x₂ x₃) *
          eval (fun m ↦ z (i.succAbove m)) (topA P x₁ x₂ x₃) := by
    let uParam (t : Fin 3 → K) : Edge5 → K := fun e ↦
      (![t 0, t 1, t 1 - t 0, 0, t 2, t 2 - t 0, 0, t 2 - t 1, 0, 0] : Fin 10 → K) (fin10OfEdge e)
    let Pj (j : Fin 5) : MvPolynomial (Fin 3) K :=
      aeval (fun m ↦ (![X 0, X 1, X 1 - X 0, 0, X 2, X 2 - X 0, 0, X 2 - X 1, 0, 0] : Fin 10 → MvPolynomial (Fin 3) K)
        (fin10OfEdge (edge5Of j m))) (quadForm4Poly x₃ F_B)
    have hPj_ev (j : Fin 5) (t : Fin 3 → K) : eval t (Pj j) = quadForm4 x₃ F_B (uParam t ∘ edge5Of j) := by
      dsimp only [Pj]; rw [eval_aeval_eq, eval_quadForm4Poly]
      congr 2; funext m; dsimp only [uParam, Function.comp]
      fin_cases j <;> fin_cases m <;> simp [edge5Of, fin10OfEdge]
    have hQB_shift : quadForm4 x₃ F_B (fun m ↦ u₀ m + (-u₀ 3)) ≠ 0 := by
      rw [quadForm4_add_const_on_ker hMA_B hdB x₃ ⟨0, ha0⟩ hB0 hprop1 hu₀_ker (-u₀ 3)]
      exact hu₀_QB
    have hPj_ne (j : Fin 5) (hj : j ≠ 4) : Pj j ≠ 0 := by
      intro h0
      have hhit : ∃ t : Fin 3 → K, uParam t ∘ edge5Of j = fun m ↦ u₀ m + (-u₀ 3) := by
        fin_cases j
        · refine ⟨![u₀ 0 - u₀ 3, u₀ 1 - u₀ 3, 0], funext fun m ↦ ?_⟩
          fin_cases m <;> simp [uParam, edge5Of, fin10OfEdge] <;> first | (ring; done) | linear_combination hu₀_rel | linear_combination -hu₀_rel
        · refine ⟨![u₀ 0 - u₀ 3, 0, u₀ 1 - u₀ 3], funext fun m ↦ ?_⟩
          fin_cases m <;> simp [uParam, edge5Of, fin10OfEdge] <;> first | (ring; done) | linear_combination hu₀_rel | linear_combination -hu₀_rel
        · refine ⟨![0, u₀ 0 - u₀ 3, u₀ 1 - u₀ 3], funext fun m ↦ ?_⟩
          fin_cases m <;> simp [uParam, edge5Of, fin10OfEdge] <;> first | (ring; done) | linear_combination hu₀_rel | linear_combination -hu₀_rel
        · refine ⟨![u₀ 3 - u₀ 1, u₀ 0 - u₀ 1, 0], funext fun m ↦ ?_⟩
          fin_cases m <;> simp [uParam, edge5Of, fin10OfEdge] <;> first | (ring; done) | linear_combination hu₀_rel | linear_combination -hu₀_rel
        · exact absurd rfl hj
      obtain ⟨t, ht⟩ := hhit
      have hev := congrArg (eval t) h0
      rw [map_zero, hPj_ev, ht] at hev; exact hQB_shift hev
    obtain ⟨t, ht⟩ := CubeType.exists_eval_ne_zero_iff.mpr
      (Finset.prod_ne_zero_iff.mpr fun j hj ↦ hPj_ne j (Finset.mem_erase.mp hj).1 :
        (∏ j ∈ Finset.univ.erase (4 : Fin 5), Pj j) ≠ 0)
    rw [map_prod, Finset.prod_ne_zero_iff] at ht
    let u := uParam t
    have hu_QB (j : Fin 5) (hj : j ≠ 4) : quadForm4 x₃ F_B (u ∘ edge5Of j) ≠ 0 := by
      have h := ht j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩); rwa [hPj_ev] at h
    have hu_ker (j : Fin 5) : linForm4 x₃ F_A (u ∘ edge5Of j) = 0 := by
      have ha1' : diagTaylor1Vec x₃ F_A 1 = -diagTaylor1Vec x₃ F_A 0 := ha1
      have ha2' : diagTaylor1Vec x₃ F_A 2 = diagTaylor1Vec x₃ F_A 0 := ha2
      have ha3' : diagTaylor1Vec x₃ F_A 3 = -diagTaylor1Vec x₃ F_A 0 := ha3
      fin_cases j <;> simp [linForm4, Fin.sum_univ_four, u, uParam, edge5Of, fin10OfEdge, ha1', ha2', ha3'] <;> ring
    have hu4_zero : u ∘ edge5Of 4 = fun _ ↦ 0 := funext fun m ↦ by fin_cases m <;> rfl
    have hQA4 : quadForm4 x₃ F_A (u ∘ edge5Of 4) = 0 := by
      rw [hu4_zero, quadForm4_eq_six_pairs (isMultiAffine_topA hMA x₀ x₁ x₂)]; ring
    have hQB4 : quadForm4 x₃ F_B (u ∘ edge5Of 4) = 0 := by
      rw [hu4_zero, quadForm4_eq_six_pairs hMA_B]; ring
    let β (j : Fin 5) : K := quadForm4 x₃ F_B (u ∘ edge5Of j)
    let qA (j : Fin 5) : K := quadForm4 x₃ F_A (u ∘ edge5Of j)
    intro z hz4 hznz i
    let sub_i : Fin 4 → MvPolynomial (Fin 4) K := fun m ↦
      if h4 : i.succAbove m = 4 then 0 else X ((i.succAbove m).castPred h4)
    let Cpoly : MvPolynomial (Fin 4) K :=
      aeval sub_i (topB P x₁ x₂ x₃) * topA P x₁ x₂ x₃ - topB P x₁ x₂ x₃ * aeval sub_i (topA P x₁ x₂ x₃)
    let Gpoly : MvPolynomial (Fin 4) K :=
      (∏ m : Fin 4, X m) *
        (C (-β 0) * X 1 * X 2 * X 3 - C (-β 1) * X 0 * X 2 * X 3 +
         C (-β 2) * X 0 * X 1 * X 3 - C (-β 3) * X 0 * X 1 * X 2 -
         C (qA 0 - qA 1 + qA 2 - qA 3) * (X 0 * X 1 * X 2 * X 3))
    have hG_ne : Gpoly ≠ 0 := by
      refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ X_ne_zero m) ?_
      intro h0
      have hev := congrArg (eval ![0, 1, 1, 1]) h0
      simp at hev
      exact hu_QB 0 (by decide) hev
    have hC0 : Cpoly = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_ne fun v hv ↦ ?_
      simp only [Gpoly, map_mul, map_prod, eval_X] at hv
      have hvnz : ∀ m : Fin 4, v m ≠ 0 := fun m ↦ (Finset.prod_ne_zero_iff.mp (left_ne_zero_of_mul hv)) m (Finset.mem_univ _)
      let zv : Fin 5 → K := ![v 0, v 1, v 2, v 3, 0]
      let s : Fin 5 → K := fun j ↦
        if j = 4 then -((-β 0 / v 0 - qA 0) - (-β 1 / v 1 - qA 1) + (-β 2 / v 2 - qA 2) - (-β 3 / v 3 - qA 3))
        else -β j / zv j - qA j
      have hs4_ne : s 4 ≠ 0 := by
        have hr := right_ne_zero_of_mul hv
        intro h0; apply hr
        dsimp only [s] at h0; simp only [ite_true] at h0
        simp only [map_sub, map_add, map_mul, eval_C, eval_X]
        have hmul : (v 0 * v 1 * v 2 * v 3) *
            (-((-β 0 / v 0 - qA 0) - (-β 1 / v 1 - qA 1) + (-β 2 / v 2 - qA 2) - (-β 3 / v 3 - qA 3))) = 0 := by
          rw [h0, mul_zero]
        have h0' := hvnz 0; have h1' := hvnz 1; have h2' := hvnz 2; have h3' := hvnz 3
        field_simp [h0', h1', h2', h3'] at hmul
        linear_combination -hmul
      have hrel : s 0 - s 1 + s 2 - s 3 + s 4 = 0 := by
        simp [s, zv]
      obtain ⟨w, hw⟩ := m5Lin_solve_alt ha0 ha1 ha2 ha3 hrel
      let α : Fin 5 → K := fun j ↦ s j + qA j
      have hα : ∀ j : Fin 5, α j ≠ 0 := fun j ↦ by
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by fin_cases j <;> simp) with rfl | rfl | rfl | rfl | rfl
        · dsimp only [α, s, zv]; simp [show (0 : Fin 5) ≠ 4 by decide]; exact ⟨hu_QB 0 (by decide), hvnz 0⟩
        · dsimp only [α, s, zv]; simp [show (1 : Fin 5) ≠ 4 by decide]; exact ⟨hu_QB 1 (by decide), hvnz 1⟩
        · dsimp only [α, s, zv]; simp [show (2 : Fin 5) ≠ 4 by decide]; exact ⟨hu_QB 2 (by decide), hvnz 2⟩
        · dsimp only [α, s, zv]; simp [show (3 : Fin 5) ≠ 4 by decide]; exact ⟨hu_QB 3 (by decide), hvnz 3⟩
        · dsimp only [α]; rw [show qA 4 = 0 from hQA4, add_zero]; exact hs4_ne
      have hc := quad_curve_cross hMA hcross hL x₀ x₁ x₂ x₃ hB0 u w (fun _ ↦ 2) α β hα (fun j ↦ Or.inr ⟨rfl,
        hu_ker j, by have hj := congrFun hw j; dsimp only [m5Lin] at hj; dsimp only [linForm4, Function.comp]; rw [hj], rfl⟩) i 4
      have hzeq : (fun j : Fin 5 ↦ -β j / α j) = zv := funext fun j ↦ by
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 by fin_cases j <;> simp) with rfl | rfl | rfl | rfl | rfl
        · dsimp only [α, s, zv]; simp [show (0 : Fin 5) ≠ 4 by decide]
          have h0 : β 0 ≠ 0 := hu_QB 0 (by decide); have hv0 := hvnz 0; field_simp [h0, hv0]
        · dsimp only [α, s, zv]; simp [show (1 : Fin 5) ≠ 4 by decide]
          have h1 : β 1 ≠ 0 := hu_QB 1 (by decide); have hv1 := hvnz 1; field_simp [h1, hv1]
        · dsimp only [α, s, zv]; simp [show (2 : Fin 5) ≠ 4 by decide]
          have h2 : β 2 ≠ 0 := hu_QB 2 (by decide); have hv2 := hvnz 2; field_simp [h2, hv2]
        · dsimp only [α, s, zv]; simp [show (3 : Fin 5) ≠ 4 by decide]
          have h3 : β 3 ≠ 0 := hu_QB 3 (by decide); have hv3 := hvnz 3; field_simp [h3, hv3]
        · dsimp only [zv]; rw [show β 4 = 0 from hQB4]; simp
      rw [hzeq] at hc; dsimp only at hc
      have h4s : (fun m ↦ zv ((4 : Fin 5).succAbove m)) = v := funext fun m ↦ by fin_cases m <;> rfl
      have hsub_ev (Q : MvPolynomial (Fin 4) K) : eval v (aeval sub_i Q) = eval (fun m ↦ zv (i.succAbove m)) Q := by
        rw [eval_aeval_eq]; congr 2; funext m
        have hp : ∀ (j : Fin 5) (m : Fin 4) (u : Fin 4 → K),
            (if h4 : j.succAbove m = 4 then (0 : K) else u ((j.succAbove m).castPred h4)) =
              (![u 0, u 1, u 2, u 3, 0] : Fin 5 → K) (j.succAbove m) := fun j m u ↦ by
          fin_cases j <;> fin_cases m <;> rfl
        dsimp only [sub_i]; split_ifs with h4
        · simp [h4, zv]
        · simp only [eval_X]; have h := hp i m v; simp only [h4, ↓reduceDIte] at h; exact h
      simp only [Cpoly, map_sub, map_mul, hsub_ev]
      rw [h4s] at hc; exact sub_eq_zero.mpr hc
    have hev := congrArg (eval ![z 0, z 1, z 2, z 3]) hC0
    have hzeq' : (![z 0, z 1, z 2, z 3, 0] : Fin 5 → K) = z := funext fun j ↦ by fin_cases j <;> simp [hz4]
    have hsub_ev (Q : MvPolynomial (Fin 4) K) :
        eval ![z 0, z 1, z 2, z 3] (aeval sub_i Q) = eval (fun m ↦ z (i.succAbove m)) Q := by
      rw [eval_aeval_eq]; congr 2; funext m
      have hp : ∀ (j : Fin 5) (m : Fin 4) (u : Fin 4 → K),
          (if h4 : j.succAbove m = 4 then (0 : K) else u ((j.succAbove m).castPred h4)) =
            (![u 0, u 1, u 2, u 3, 0] : Fin 5 → K) (j.succAbove m) := fun j m u ↦ by
        fin_cases j <;> fin_cases m <;> rfl
      dsimp only [sub_i]; split_ifs with h4
      · simp [h4, hz4]
      · simp only [eval_X]
        have h := hp i m ![z 0, z 1, z 2, z 3]
        rw [dite_eq_right h4] at h
        rw [h]; simpa using congrFun hzeq' (i.succAbove m)
    have h4s : (![z 0, z 1, z 2, z 3] : Fin 4 → K) = fun m ↦ z ((4 : Fin 5).succAbove m) := funext fun m ↦ by
      fin_cases m <;> rfl
    simp only [Cpoly, map_sub, map_mul, map_zero] at hev
    rw [hsub_ev, hsub_ev, h4s] at hev
    exact sub_eq_zero.mp hev
  exact proportional_of_two_zero_slot_04 (isMultiAffine_topA hMA x₁ x₂ x₃) (isMultiAffine_topB hMA x₁ x₂ x₃)
    (eval_diag_topA_eq_zero hMA hL x₁ x₂ x₃) (eval_diag_topB_eq_zero hMA hL x₁ x₂ x₃) hc0 hc4

/-- Generic adjacent 2-supp Branch 1 engine (handles `(0, 1)`, `(1, 2)`, `(2, 3)` uniformly!):
Given `eStar ∈ ker(m5Lin a)` touching ONLY face `jStar` among `{r0, r1, r2}` (with sign `εStar ∈ {1, -1}`
in the relation `s r0 - s r1 + s r2 = 0`), a witness `u ∈ ker(m5Lin a)` where `Q_B(u_j) ≠ 0` on all 5 faces
AND the `λ`-slope `b1` of `Q_B((u + λ eStar)_{jStar})` is nonzero, the linear `λ`-elimination hits a
nonempty Zariski-open subset of `K⁵`, forcing `topB P x₁ x₂ x₃ ∥ topA P x₁ x₂ x₃`! -/
theorem branch1_adj_engine [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i k : Fin 5, crossPoly4 (polyFn P) i k = 0)
    (hL : layerPoly P = 0) {x₀ x₁ x₂ x₃ : K}
    (hB0 : ∀ m : Fin 4, diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m = 0)
    (r0 r1 r2 jStar : Fin 5) (hjStar : jStar = r0 ∨ jStar = r1 ∨ jStar = r2)
    (hr01 : r0 ≠ r1) (hr02 : r0 ≠ r2) (hr12 : r1 ≠ r2)
    (hsolve : ∀ s : Fin 5 → K, s r0 - s r1 + s r2 = 0 →
      ∃ w : Edge5 → K, m5Lin (diagTaylor1Vec x₃ (topA P x₀ x₁ x₂)) w = s)
    (u eStar : Edge5 → K)
    (hu_ker : m5Lin (diagTaylor1Vec x₃ (topA P x₀ x₁ x₂)) u = 0)
    (he_ker : m5Lin (diagTaylor1Vec x₃ (topA P x₀ x₁ x₂)) eStar = 0)
    (he_disj : ∀ j : Fin 5, j ≠ jStar → (j = r0 ∨ j = r1 ∨ j = r2) →
      ∀ m : Fin 4, eStar (edge5Of j m) = 0)
    (hQB_lin : ∀ (j : Fin 5) (_lam : K),
      ∃ b0 b1 : K, ∀ lam' : K,
        quadForm4 x₃ (topB P x₀ x₁ x₂) (fun m ↦ u (edge5Of j m) + lam' * eStar (edge5Of j m)) = b0 + b1 * lam')
    (hQA_lin : ∀ (j : Fin 5),
      ∃ a0 a1 : K, ∀ lam' : K,
        quadForm4 x₃ (topA P x₀ x₁ x₂) (fun m ↦ u (edge5Of j m) + lam' * eStar (edge5Of j m)) = a0 + a1 * lam')
    (hu_QB : ∀ j : Fin 5, quadForm4 x₃ (topB P x₀ x₁ x₂) (u ∘ edge5Of j) ≠ 0)
    (hb1_ne : ∀ b0 b1 : K,
      (∀ lam : K, quadForm4 x₃ (topB P x₀ x₁ x₂) (fun m ↦ u (edge5Of jStar m) + lam * eStar (edge5Of jStar m)) =
        b0 + b1 * lam) → b1 ≠ 0) :
    ∀ y w : Fin 4 → K,
      eval y (topB P x₁ x₂ x₃) * eval w (topA P x₁ x₂ x₃) =
      eval w (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) := by
  classical
  set F_A := topA P x₀ x₁ x₂
  set F_B := topB P x₀ x₁ x₂
  choose b0 b1 hb_eq using fun j ↦ hQB_lin j 0
  choose a0 a1 ha_eq using hQA_lin
  have hb0_eq (j : Fin 5) : b0 j = quadForm4 x₃ F_B (u ∘ edge5Of j) := by
    have h := hb_eq j 0; simp only [zero_mul, add_zero, mul_zero] at h; exact h.symm
  have hb0_ne (j : Fin 5) : b0 j ≠ 0 := by rw [hb0_eq]; exact hu_QB j
  have hb1_star : b1 jStar ≠ 0 := hb1_ne (b0 jStar) (b1 jStar) (hb_eq jStar)
  -- On any `j ∈ {r0, r1, r2} \ {jStar}`, `b1 j = 0` and `a1 j = 0`:
  have h1_zero (j : Fin 5) (hj : j ≠ jStar) (hr : j = r0 ∨ j = r1 ∨ j = r2) :
      b1 j = 0 ∧ a1 j = 0 := by
    have h0b := hb_eq j 0; have h1b := hb_eq j 1
    have h0a := ha_eq j 0; have h1a := ha_eq j 1
    simp only [he_disj j hj hr, mul_zero, add_zero] at h0b h1b h0a h1a
    exact ⟨by linear_combination h0b - h1b, by linear_combination h0a - h1a⟩
  -- Sign of `jStar` in `s r0 - s r1 + s r2 = 0`:
  let ε : Fin 5 → K := fun j ↦ if j = r0 then 1 else if j = r1 then -1 else if j = r2 then 1 else 0
  have hrel_sum (s : Fin 5 → K) : s r0 - s r1 + s r2 = ∑ j : Fin 5, ε j * s j := by
    dsimp only [ε]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r0),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hr01.symm, Finset.mem_univ r1⟩),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hr12.symm, Finset.mem_erase.mpr ⟨hr02.symm, Finset.mem_univ r2⟩⟩)]
    have hrest : ∑ x ∈ ((Finset.univ.erase r0).erase r1).erase r2,
        (if x = r0 then (1 : K) else if x = r1 then -1 else if x = r2 then 1 else 0) * s x = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      have h2 := (Finset.mem_erase.mp hx).1
      have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
      have h0 := (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2).1
      simp [h0, h1, h2]
    rw [hrest, add_zero]; simp [hr01.symm, hr02.symm, hr12.symm]; ring
  have hε_star : ε jStar ≠ 0 := by
    dsimp only [ε]; rcases hjStar with rfl | rfl | rfl
    · simp
    · simp [hr01.symm]
    · simp [hr02.symm, hr12.symm]
  -- For `z ∈ K⁵`, solve `lam(z) = N(z) / D(z)` where:
  -- `s_j(lam) = -(b0 j + b1 j * lam) / z j - (a0 j + a1 j * lam)`
  -- In `s r0 - s r1 + s r2 = 0`:
  --   const term `C0(z) = ∑ j, ε j * (-b0 j / z j - a0 j)`
  --   lam coeff  `C1(z) = ε jStar * (-b1 jStar / z jStar - a1 jStar)`
  -- Clear denominators by multiplying by `∏ j, z j`:
  let P_all : MvPolynomial (Fin 5) K := ∏ j : Fin 5, X j
  let P_D : MvPolynomial (Fin 5) K := C (b1 jStar) + C (a1 jStar) * X jStar
  -- `lam = num / den` where `den = ε jStar * (b1 jStar + a1 jStar * z jStar) * ∏_{j ≠ jStar} z j`
  -- Wait: even simpler, write `C0_num := ∑ j, ε j * (-C (b0 j) * (∏ k ∈ univ.erase j, X k) - C (a0 j) * P_all)`
  -- and `C1_num := C (ε jStar) * (C (b1 jStar) * (∏ k ∈ univ.erase jStar, X k) + C (a1 jStar) * P_all)`!
  -- Notice `C0(z) - lam * (C1_num(z) / P_all(z)) = 0` ⇒ `lam = C0_num(z) / C1_num(z)`!
  -- Need `b0 j + b1 j * lam ≠ 0` for all `j : Fin 5`!
  -- That is `C (b0 j) * C1_num + C (b1 j) * C0_num ≠ 0` for all `j : Fin 5`!
  let prodEr (j : Fin 5) : MvPolynomial (Fin 5) K := ∏ k ∈ Finset.univ.erase j, X k
  let C0_num : MvPolynomial (Fin 5) K :=
    ∑ j : Fin 5, C (ε j) * (-C (b0 j) * prodEr j - C (a0 j) * P_all)
  let C1_num : MvPolynomial (Fin 5) K :=
    C (ε jStar) * (C (b1 jStar) * prodEr jStar + C (a1 jStar) * P_all)
  let guard : MvPolynomial (Fin 5) K :=
    P_all * C1_num * ∏ j : Fin 5, (C (b0 j) * C1_num + C (b1 j) * C0_num)
  have hP_all_ne : P_all ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ X_ne_zero j
  have hC1_ne : C1_num ≠ 0 := by
    intro h0
    have hev := congrArg (eval (Function.update (fun _ : Fin 5 ↦ (1 : K)) jStar 0)) h0
    simp only [C1_num, P_all, prodEr, map_zero, map_mul, map_add, eval_C, map_prod, eval_X] at hev
    have hp0 : (∏ j : Fin 5, Function.update (fun _ : Fin 5 ↦ (1 : K)) jStar 0 j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ jStar) (Function.update_self jStar 0 _)
    have hp1 : (∏ k ∈ Finset.univ.erase jStar, Function.update (fun _ : Fin 5 ↦ (1 : K)) jStar 0 k) = 1 :=
      Finset.prod_eq_one fun k hk ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
    rw [hp0, hp1, mul_zero, add_zero, mul_one] at hev
    exact mul_ne_zero hε_star hb1_star hev
  -- For EVERY `j : Fin 5`, `C (b0 j) * C1_num + C (b1 j) * C0_num ≠ 0`!
  -- Proof: evaluate at `z = Function.update (fun _ ↦ 1) jStar 0` if `j ≠ jStar` (wait: at `z jStar = 0`, `C0_num` has
  -- `ε jStar * (-b0 jStar)` AND `C1_num` has `ε jStar * b1 jStar`, so:
  --   `b0 j * ε jStar * b1 jStar + b1 j * ε jStar * (-b0 jStar)` — wait: if `j = jStar`, that's `0`!!
  --   FOR `j = jStar`: evaluate at `z` with `z r_other = 0` (pick ANY `r_other ∈ {r0, r1, r2} \ {jStar}`!!):
  --     at `z r_other = 0`, `C1_num = 0` AND `C0_num = ε r_other * (-b0 r_other) ≠ 0`, so the sum is `b1 jStar * ε r_other * (-b0 r_other) ≠ 0`!!
  --   FOR `j ≠ jStar`:
  --     - if `b1 j = 0`: `C (b0 j) * C1_num ≠ 0`!
  --     - if `b1 j ≠ 0`: pick `r_other ∈ {r0, r1, r2} \ {jStar, j}` (there are TWO elements in `{r0, r1, r2} \ {jStar}`,
  --       so at least ONE is `≠ j`!! Wait: even if `r_other = j`, `C1_num = 0` and `C0_num = ε r_other * (-b0 r_other) ≠ 0`,
  --       so `b0 j * 0 + b1 j * ε r_other * (-b0 r_other) ≠ 0` STILL HOLDS!!)!
  --   **OH!! MY!! GOD!! EVALUATING AT `z = Function.update (fun _ ↦ 1) r_other 0` WORKS FOR *EVERY* `j` WITH `b1 j ≠ 0` (INCLUDING `j = jStar`)!!**)
  have hother : ∃ r_other : Fin 5, r_other ≠ jStar ∧ (r_other = r0 ∨ r_other = r1 ∨ r_other = r2) := by
    rcases hjStar with rfl | rfl | rfl
    · exact ⟨r1, hr01.symm, Or.inr (Or.inl rfl)⟩
    · exact ⟨r0, hr01, Or.inl rfl⟩
    · exact ⟨r0, hr02, Or.inl rfl⟩
  obtain ⟨r_other, hro_ne, hro_in⟩ := hother
  have hε_ro : ε r_other ≠ 0 := by
    dsimp only [ε]; rcases hro_in with rfl | rfl | rfl
    · simp
    · simp [hr01.symm]
    · simp [hr02.symm, hr12.symm]
  have hguard_ne : guard ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hP_all_ne hC1_ne) (Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_)
    by_cases hb1j : b1 j = 0
    · rw [hb1j, map_zero, zero_mul, add_zero]
      exact mul_ne_zero (C_ne_zero.mpr (hb0_ne j)) hC1_ne
    · intro h0
      let v : Fin 5 → K := Function.update (fun _ : Fin 5 ↦ (1 : K)) r_other 0
      have hev := congrArg (eval v) h0
      have hP0 : eval v P_all = 0 := by
        simp only [P_all, map_prod, eval_X]
        exact Finset.prod_eq_zero (Finset.mem_univ r_other) (Function.update_self r_other 0 _)
      have hpe_ne (k : Fin 5) (hk : k ≠ r_other) : eval v (prodEr k) = 0 := by
        simp only [prodEr, map_prod, eval_X]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hk.symm, Finset.mem_univ _⟩) (Function.update_self r_other 0 _)
      have hpe_eq : eval v (prodEr r_other) = 1 := by
        simp only [prodEr, map_prod, eval_X]
        exact Finset.prod_eq_one fun k hk ↦ Function.update_of_ne (Finset.mem_erase.mp hk).1 _ _
      have hC1v : eval v C1_num = 0 := by
        simp only [C1_num, map_mul, map_add, eval_C, hpe_ne jStar hro_ne.symm, hP0, mul_zero, add_zero]
      have hC0v : eval v C0_num = ε r_other * (-b0 r_other) := by
        simp only [C0_num, map_sum, map_mul, map_sub, map_neg, eval_C, hP0, mul_zero, sub_zero]
        rw [Finset.sum_eq_single r_other]
        · rw [hpe_eq]; ring
        · intro k _ hk; rw [hpe_ne k hk]; ring
        · intro h; exact absurd (Finset.mem_univ _) h
      simp only [map_zero, map_add, map_mul, eval_C, hC1v, hC0v, mul_zero, zero_add] at hev
      exact mul_ne_zero hb1j (mul_ne_zero hε_ro (neg_ne_zero.mpr (hb0_ne r_other))) hev
  refine proportional_of_shift4_cross ?_
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hguard_ne fun z hz ↦ ?_)
  simp only [guard, map_mul, map_prod] at hz
  have hP_z : eval z P_all ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have hC1_z : eval z C1_num ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have hB_z : ∀ j : Fin 5, eval z (C (b0 j) * C1_num + C (b1 j) * C0_num) ≠ 0 := fun j ↦
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hz) j (Finset.mem_univ _)
  have hznz : ∀ j : Fin 5, z j ≠ 0 := fun j ↦ by
    simp only [P_all, map_prod, eval_X, Finset.prod_ne_zero_iff] at hP_z; exact hP_z j (Finset.mem_univ _)
  let lam : K := eval z C0_num / eval z C1_num
  let u' : Edge5 → K := fun e ↦ u e + lam * eStar e
  have hu'_ker : m5Lin (diagTaylor1Vec x₃ F_A) u' = 0 := funext fun j ↦ by
    have h1 := congrFun hu_ker j; have h2 := congrFun he_ker j
    simp only [m5Lin, u', mul_add, Finset.sum_add_distrib, ← mul_assoc, Pi.zero_apply] at h1 h2 ⊢
    have h3 : ∑ m : Fin 4, diagTaylor1Vec x₃ F_A m * lam * eStar (edge5Of j m) =
        lam * ∑ m : Fin 4, diagTaylor1Vec x₃ F_A m * eStar (edge5Of j m) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [h3, h1, h2]; ring
  let β (j : Fin 5) : K := b0 j + b1 j * lam
  let qA (j : Fin 5) : K := a0 j + a1 j * lam
  have hβ_ne (j : Fin 5) : β j ≠ 0 := by
    have h := hB_z j; simp only [map_add, map_mul, eval_C] at h
    dsimp only [β, lam]; intro h0; apply h
    have hm : eval z C1_num * (b0 j + b1 j * (eval z C0_num / eval z C1_num)) = 0 := by rw [h0, mul_zero]
    field_simp [hC1_z] at hm; linear_combination hm
  let s : Fin 5 → K := fun j ↦ -β j / z j - qA j
  -- Verify `s r0 - s r1 + s r2 = 0`!
  have hrel : s r0 - s r1 + s r2 = 0 := by
    rw [hrel_sum]
    have hpe (j : Fin 5) : eval z (prodEr j) * z j = eval z P_all := by
      simp only [prodEr, P_all, map_prod, eval_X]
      rw [mul_comm, Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hmul_P : eval z P_all * (∑ j : Fin 5, ε j * s j) = eval z C0_num - lam * eval z C1_num := by
      rw [Finset.mul_sum]
      have hterm (j : Fin 5) : eval z P_all * (ε j * s j) =
          ε j * (-b0 j * eval z (prodEr j) - a0 j * eval z P_all) -
          lam * (ε j * (b1 j * eval z (prodEr j) + a1 j * eval z P_all)) := by
        dsimp only [s, β, qA]
        have hzj := hznz j; have hpej := hpe j
        field_simp [hzj]; linear_combination (ε j * (b0 j + b1 j * lam)) * hpej
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1
      · simp only [C0_num, map_sum, map_mul, map_sub, map_neg, eval_C]
      · congr 1
        rw [Finset.sum_eq_single jStar]
        · simp only [C1_num, map_mul, map_add, eval_C]
        · intro j _ hj
          by_cases hr : j = r0 ∨ j = r1 ∨ j = r2
          · obtain ⟨hb10, ha10⟩ := h1_zero j hj hr; rw [hb10, ha10]; ring
          · have hε0 : ε j = 0 := by
              dsimp only [ε]; push Not at hr; simp [hr.1, hr.2.1, hr.2.2]
            rw [hε0]; ring
        · intro h; exact absurd (Finset.mem_univ _) h
    have hzero : eval z C0_num - lam * eval z C1_num = 0 := by
      dsimp only [lam]; field_simp [hC1_z]; ring
    rw [hzero] at hmul_P
    exact (mul_eq_zero.mp hmul_P).resolve_left hP_z
  obtain ⟨w, hw⟩ := hsolve s hrel
  let α : Fin 5 → K := fun j ↦ -β j / z j
  have hα : ∀ j : Fin 5, α j ≠ 0 := fun j ↦ div_ne_zero (neg_ne_zero.mpr (hβ_ne j)) (hznz j)
  have hc := quad_curve_cross hMA hcross hL x₀ x₁ x₂ x₃ hB0 u' w (fun _ ↦ 2) α β hα (fun j ↦ Or.inr ⟨rfl,
    by simpa [linForm4, m5Lin] using congrFun hu'_ker j,
    by have hj := congrFun hw j; dsimp only [m5Lin] at hj
       dsimp only [linForm4, Function.comp]
       rw [hj, show u' ∘ edge5Of j = fun m ↦ u (edge5Of j m) + lam * eStar (edge5Of j m) from rfl,
         ha_eq j lam]
       dsimp only [s, qA, α]; ring,
    by rw [show u' ∘ edge5Of j = fun m ↦ u (edge5Of j m) + lam * eStar (edge5Of j m) from rfl,
         hb_eq j lam]⟩) 4 0
  have hzeq : (fun j : Fin 5 ↦ -β j / α j) = z := funext fun j ↦ by
    dsimp only [α]; field_simp [hβ_ne j, hznz j]
  rw [hzeq] at hc
  simp only [map_sub, map_mul, eval_rename]
  exact sub_eq_zero.mpr hc

set_option maxHeartbeats 2000000 in
/-- **Complete Branch 1 Theorem (`branch1_top_proportional`)**:
For ANY multiaffine `P` with `crossPoly4 = 0`, `layerPoly P = 0`, and `(x₀, x₁, x₂, x₃)` where
`diagTaylor1Vec x₃ (topA P) ≠ 0`, `diagTaylor1Vec x₃ (topB P) = 0`, `d1_A(t) ∥ d1_B(t)`, and
`∃ u₀, L_A(u₀) = 0 ∧ Q_B(u₀) ≠ 0`, we unconditionally obtain
`topB P x₁ x₂ x₃ ∥ topA P x₁ x₂ x₃`! -/
theorem branch1_top_proportional [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i k : Fin 5, crossPoly4 (polyFn P) i k = 0)
    (hL : layerPoly P = 0) {x₀ x₁ x₂ x₃ : K}
    (hAne : ∃ m₀ : Fin 4, diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m₀ ≠ 0)
    (hB0 : ∀ m : Fin 4, diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m = 0)
    (hprop1 : ∀ (t : K) (m₁ m₂ : Fin 4),
      diagTaylor1Vec t (topA P x₀ x₁ x₂) m₁ * diagTaylor1Vec t (topB P x₀ x₁ x₂) m₂ =
      diagTaylor1Vec t (topA P x₀ x₁ x₂) m₂ * diagTaylor1Vec t (topB P x₀ x₁ x₂) m₁)
    {u₀ : Fin 4 → K} (hu₀_ker : linForm4 x₃ (topA P x₀ x₁ x₂) u₀ = 0)
    (hu₀_QB : quadForm4 x₃ (topB P x₀ x₁ x₂) u₀ ≠ 0) :
    ∀ y w : Fin 4 → K,
      eval y (topB P x₁ x₂ x₃) * eval w (topA P x₁ x₂ x₃) =
      eval w (topB P x₁ x₂ x₃) * eval y (topA P x₁ x₂ x₃) := by
  set F_A := topA P x₀ x₁ x₂
  set F_B := topB P x₀ x₁ x₂
  set a := diagTaylor1Vec x₃ F_A
  have hMA_A := isMultiAffine_topA hMA x₀ x₁ x₂
  have hMA_B := isMultiAffine_topB hMA x₀ x₁ x₂
  have hdA := eval_diag_topA_eq_zero hMA hL x₀ x₁ x₂
  have hdB := eval_diag_topB_eq_zero hMA hL x₀ x₁ x₂
  have hsum : a 0 + a 1 + a 2 + a 3 = 0 := by
    have h := sum_diagTaylor1Vec_eq_zero hdA x₃; rwa [Fin.sum_univ_four] at h
  have hu₀_sum : ∑ m : Fin 4, a m * u₀ m = 0 := hu₀_ker
  -- Helper: linear variation of `quadForm4` when shifting a single edge `eStar`!
  have hsingle_lin (F : MvPolynomial (Fin 4) K) (hMA_F : ∀ m, F.degreeOf m ≤ 1)
      (u : Edge5 → K) (k : Fin 10) (j : Fin 5) :
      ∃ c0 c1 : K, ∀ lam : K,
        quadForm4 x₃ F (fun m ↦ u (edge5Of j m) + lam * (if fin10OfEdge (edge5Of j m) = k then 1 else 0)) =
          c0 + c1 * lam := by
    let eS (m : Fin 4) : K := if fin10OfEdge (edge5Of j m) = k then 1 else 0
    -- At most ONE `m : Fin 4` has `fin10OfEdge (edge5Of j m) = k` (by `edge5Of_injective_right`)!
    have huniq : ∀ m₁ m₂ : Fin 4, eS m₁ ≠ 0 → eS m₂ ≠ 0 → m₁ = m₂ := fun m₁ m₂ h1 h2 ↦ by
      dsimp only [eS] at h1 h2
      have he1 : fin10OfEdge (edge5Of j m₁) = k := by by_contra h; exact h1 (by simp [h])
      have he2 : fin10OfEdge (edge5Of j m₂) = k := by by_contra h; exact h2 (by simp [h])
      exact edge5Of_injective_right j (by
        have := congrArg edgeOfFin10 (he1.trans he2.symm)
        rwa [edgeOfFin10_fin10OfEdge, edgeOfFin10_fin10OfEdge] at this)
    -- Therefore `eS p * eS q = 0` for all `p ≠ q`, so every quadratic term is linear in `lam`!
    have hmul0 : ∀ {p q : Fin 4}, p ≠ q → eS p * eS q = 0 := fun {p q} hpq ↦ by
      by_cases hp : eS p = 0
      · rw [hp, zero_mul]
      · by_cases hq : eS q = 0
        · rw [hq, mul_zero]
        · exact absurd (huniq p q hp hq) hpq
    refine ⟨quadForm4 x₃ F (u ∘ edge5Of j),
      eval (fun _ ↦ x₃) (pderiv 0 (pderiv 1 F)) * (u (edge5Of j 0) * eS 1 + eS 0 * u (edge5Of j 1)) +
      eval (fun _ ↦ x₃) (pderiv 0 (pderiv 2 F)) * (u (edge5Of j 0) * eS 2 + eS 0 * u (edge5Of j 2)) +
      eval (fun _ ↦ x₃) (pderiv 0 (pderiv 3 F)) * (u (edge5Of j 0) * eS 3 + eS 0 * u (edge5Of j 3)) +
      eval (fun _ ↦ x₃) (pderiv 1 (pderiv 2 F)) * (u (edge5Of j 1) * eS 2 + eS 1 * u (edge5Of j 2)) +
      eval (fun _ ↦ x₃) (pderiv 1 (pderiv 3 F)) * (u (edge5Of j 1) * eS 3 + eS 1 * u (edge5Of j 3)) +
      eval (fun _ ↦ x₃) (pderiv 2 (pderiv 3 F)) * (u (edge5Of j 2) * eS 3 + eS 2 * u (edge5Of j 3)),
      fun lam ↦ ?_⟩
    rw [quadForm4_eq_six_pairs hMA_F, quadForm4_eq_six_pairs hMA_F]
    have h01 := hmul0 (by decide : (0 : Fin 4) ≠ 1)
    have h02 := hmul0 (by decide : (0 : Fin 4) ≠ 2)
    have h03 := hmul0 (by decide : (0 : Fin 4) ≠ 3)
    have h12 := hmul0 (by decide : (1 : Fin 4) ≠ 2)
    have h13 := hmul0 (by decide : (1 : Fin 4) ≠ 3)
    have h23 := hmul0 (by decide : (2 : Fin 4) ≠ 3)
    dsimp only [Function.comp]
    linear_combination
      lam ^ 2 * eval (fun _ ↦ x₃) (pderiv 0 (pderiv 1 F)) * h01 +
      lam ^ 2 * eval (fun _ ↦ x₃) (pderiv 0 (pderiv 2 F)) * h02 +
      lam ^ 2 * eval (fun _ ↦ x₃) (pderiv 0 (pderiv 3 F)) * h03 +
      lam ^ 2 * eval (fun _ ↦ x₃) (pderiv 1 (pderiv 2 F)) * h12 +
      lam ^ 2 * eval (fun _ ↦ x₃) (pderiv 1 (pderiv 3 F)) * h13 +
      lam ^ 2 * eval (fun _ ↦ x₃) (pderiv 2 (pderiv 3 F)) * h23
  -- Split on `IsRank4Vec a`:
  by_cases hR4 : IsRank4Vec a
  · -- The 4 rank-4 cases: `(0,1)`, `(1,2)`, `(2,3)`, alternating `(1,-1,1,-1)`!
    rcases hR4 with ⟨ha2, ha3⟩ | ⟨ha0, ha3⟩ | ⟨ha0, ha1⟩ | ⟨h01, h12, h23⟩
    · -- Adjacent `(0, 1)`: `a 2 = 0, a 3 = 0, a 0 ≠ 0, a 1 = -a 0`!
      have ha1 : a 1 = -a 0 := by linear_combination hsum - ha2 - ha3
      have ha0 : a 0 ≠ 0 := by
        obtain ⟨m₀, hm₀⟩ := hAne; fin_cases m₀
        · exact hm₀
        · intro h0; rw [h0, neg_zero] at ha1; exact hm₀ ha1
        · exact absurd ha2 hm₀
        · exact absurd ha3 hm₀
      have hu₀01 : u₀ 0 = u₀ 1 := by
        rw [Fin.sum_univ_four] at hu₀_sum
        have hm : a 0 * (u₀ 0 - u₀ 1) = 0 := by linear_combination hu₀_sum - u₀ 1 * ha1 - u₀ 2 * ha2 - u₀ 3 * ha3
        exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left ha0)
      -- Parametrize `ker(m5Lin a)` with 6 free vars `t : Fin 6 → K`:
      -- `![t 0, t 0, t 1, t 2, t 0, t 1, t 2, t 3, t 4, t 5]`!
      let uP (t : Fin 6 → K) : Edge5 → K := fun e ↦
        (![t 0, t 0, t 1, t 2, t 0, t 1, t 2, t 3, t 4, t 5] : Fin 10 → K) (fin10OfEdge e)
      let Pj (j : Fin 5) : MvPolynomial (Fin 6) K :=
        aeval (fun m ↦ (![X 0, X 0, X 1, X 2, X 0, X 1, X 2, X 3, X 4, X 5] : Fin 10 → MvPolynomial (Fin 6) K)
          (fin10OfEdge (edge5Of j m))) (quadForm4Poly x₃ F_B)
      have hPj_ev (j : Fin 5) (t : Fin 6 → K) : eval t (Pj j) = quadForm4 x₃ F_B (uP t ∘ edge5Of j) := by
        dsimp only [Pj]; rw [eval_aeval_eq, eval_quadForm4Poly]
        congr 2; funext m; dsimp only [uP, Function.comp]
        fin_cases j <;> fin_cases m <;> simp [edge5Of, fin10OfEdge]
      have hPj_ne (j : Fin 5) : Pj j ≠ 0 := by
        intro h0
        have hhit : ∃ t : Fin 6 → K, uP t ∘ edge5Of j = u₀ := by
          fin_cases j
          · exact ⟨![u₀ 0, u₀ 2, u₀ 3, 0, 0, 0], funext fun m ↦ by fin_cases m <;> simp [uP, edge5Of, fin10OfEdge, hu₀01]⟩
          · exact ⟨![u₀ 0, u₀ 2, u₀ 3, 0, 0, 0], funext fun m ↦ by fin_cases m <;> simp [uP, edge5Of, fin10OfEdge, hu₀01]⟩
          · exact ⟨![u₀ 0, 0, 0, u₀ 2, u₀ 3, 0], funext fun m ↦ by fin_cases m <;> simp [uP, edge5Of, fin10OfEdge, hu₀01]⟩
          · exact ⟨![0, u₀ 0, 0, u₀ 2, 0, u₀ 3], funext fun m ↦ by fin_cases m <;> simp [uP, edge5Of, fin10OfEdge, hu₀01]⟩
          · exact ⟨![0, 0, u₀ 0, 0, u₀ 2, u₀ 3], funext fun m ↦ by fin_cases m <;> simp [uP, edge5Of, fin10OfEdge, hu₀01]⟩
        obtain ⟨t, ht⟩ := hhit
        have hev := congrArg (eval t) h0; rw [map_zero, hPj_ev, ht] at hev; exact hu₀_QB hev
      -- `Q_B` on `{y 0 = y 1}` must depend on `y 2` OR `y 3` (else `Q_B(u₀) = c * u₀ 0 ^ 2`, impossible since `Q_B(t,t,t,t) = 0`)!
      have hdep23 : pderiv 2 (aeval ![X 0, X 0, X 2, X 3] (quadForm4Poly x₃ F_B) : MvPolynomial (Fin 4) K) ≠ 0 ∨
          pderiv 3 (aeval ![X 0, X 0, X 2, X 3] (quadForm4Poly x₃ F_B) : MvPolynomial (Fin 4) K) ≠ 0 := by
        by_contra hboth; push Not at hboth
        let G : MvPolynomial (Fin 4) K := aeval ![X 0, X 0, X 2, X 3] (quadForm4Poly x₃ F_B)
        have hG_ev (v : Fin 4 → K) : eval v G = quadForm4 x₃ F_B ![v 0, v 0, v 2, v 3] := by
          dsimp only [G]; rw [eval_aeval_eq, eval_quadForm4Poly]
          congr 2; funext m; fin_cases m <;> simp
        have heq1 := eval_update_of_pderiv_eq_zero hboth.1 u₀ (u₀ 0)
        have heq2 := eval_update_of_pderiv_eq_zero hboth.2 (Function.update u₀ 2 (u₀ 0)) (u₀ 0)
        have hdiag_u : eval (Function.update (Function.update u₀ 2 (u₀ 0)) 3 (u₀ 0)) G = 0 := by
          rw [hG_ev]
          have hconst : (![u₀ 0, u₀ 0, u₀ 0, u₀ 0] : Fin 4 → K) = fun _ ↦ u₀ 0 := funext fun m ↦ by fin_cases m <;> rfl
          have hq := quadForm4_add_const_eq hMA_B hdB x₃ (fun _ ↦ 0) (u₀ 0)
          -- Wait: `quadForm4 x₃ F_B (fun _ ↦ c) = 0` directly from `quadForm4_add_const_eq` at `u = 0`!
          have hq0 : quadForm4 x₃ F_B (fun _ ↦ 0) = 0 := by rw [quadForm4_eq_six_pairs hMA_B]; ring
          simp only [zero_add, mul_zero, Finset.sum_const_zero] at hq
          have harg : (![Function.update (Function.update u₀ 2 (u₀ 0)) 3 (u₀ 0) 0,
              Function.update (Function.update u₀ 2 (u₀ 0)) 3 (u₀ 0) 0,
              Function.update (Function.update u₀ 2 (u₀ 0)) 3 (u₀ 0) 2,
              Function.update (Function.update u₀ 2 (u₀ 0)) 3 (u₀ 0) 3] : Fin 4 → K) = fun _ ↦ u₀ 0 := by
            funext m; fin_cases m <;> simp
          rw [harg, hq, add_zero]; exact hq0
        have huG : eval u₀ G = quadForm4 x₃ F_B u₀ := by
          rw [hG_ev]; congr 1; funext m; fin_cases m <;> simp [hu₀01]
        dsimp only [G] at huG hdiag_u
        rw [← heq1, ← heq2, hdiag_u] at huG; exact hu₀_QB huG.symm
      -- Pick `eStar = e_(2,3)` (idx 7, hits face 2 slot 2) or `e_(2,4)` (idx 8, hits face 2 slot 3)!
      rcases hdep23 with hdep2 | hdep3
      · -- Use `eStar = idx 7` (`(2, 3)`), hits face `jStar = 2` at slot 2!
        let S2 : MvPolynomial (Fin 6) K :=
          aeval ![X 0, X 0, X 3, X 4] (pderiv 2 (aeval ![X 0, X 0, X 2, X 3] (quadForm4Poly x₃ F_B) : MvPolynomial (Fin 4) K))
        have hS2_ne : S2 ≠ 0 := by
          obtain ⟨v, hv⟩ := CubeType.exists_eval_ne_zero_iff.mpr hdep2
          intro h0; have hev := congrArg (eval ![v 0, 0, 0, v 2, v 3, 0]) h0
          rw [map_zero] at hev; dsimp only [S2] at hev; rw [eval_aeval_eq] at hev
          -- Wait: `pderiv 2 (aeval ![X 0, X 0, X 2, X 3] Q)` is independent of `X 1`!
          have hind1 : (pderiv 2 (aeval ![X 0, X 0, X 2, X 3] (quadForm4Poly x₃ F_B) : MvPolynomial (Fin 4) K)).degreeOf 1 = 0 := by
            refine Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_4 2 1 _).trans ?_)
            rw [quadForm4Poly, map_sum]; refine (degreeOf_sum_le 1 _ _).trans (Finset.sup_le fun S _ ↦ ?_)
            rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq]
            refine (degreeOf_C_mul_le _ _ _).trans ?_
            rw [map_prod]; refine (degreeOf_prod_le 1 S _).trans ?_
            exact le_of_eq (Finset.sum_eq_zero fun m _ ↦ by fin_cases m <;> simp [degreeOf_X])
          have hfv : (fun m ↦ eval ![v 0, 0, 0, v 2, v 3, 0] (![X 0, X 0, X 3, X 4] m)) =
              Function.update v 1 (v 0) := funext fun m ↦ by fin_cases m <;> simp
          rw [hfv, eval_update_of_degreeOf_zero_4 hind1] at hev; exact hv hev
        obtain ⟨t, ht⟩ := CubeType.exists_eval_ne_zero_iff.mpr
          (mul_ne_zero hS2_ne (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hPj_ne j))
        rw [map_mul, map_prod] at ht
        let eStar : Edge5 → K := fun e ↦ if fin10OfEdge e = 7 then 1 else 0
        refine branch1_adj_engine hMA hcross hL hB0 0 1 2 2 (Or.inr (Or.inr rfl))
          (by decide) (by decide) (by decide) (fun s hr ↦ m5Lin_solve_adj01 ha0 ha1 ha2 ha3 hr)
          (uP t) eStar
          (funext fun j ↦ by change m5Lin a (uP t) j = 0; fin_cases j <;> simp [m5Lin, Fin.sum_univ_four, uP, edge5Of, fin10OfEdge, ha1, ha2, ha3] )
          (funext fun j ↦ by change m5Lin a eStar j = 0; fin_cases j <;> simp [m5Lin, Fin.sum_univ_four, eStar, edge5Of, fin10OfEdge, ha1, ha2, ha3])
          (fun j hj hr m ↦ by rcases hr with rfl | rfl | rfl <;> first | exact absurd rfl hj | (fin_cases m <;> simp [eStar, edge5Of, fin10OfEdge]))
          (fun j _ ↦ hsingle_lin F_B hMA_B (uP t) 7 j)
          (fun j ↦ hsingle_lin F_A hMA_A (uP t) 7 j)
          (fun j ↦ by have h := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ht) j (Finset.mem_univ _); rwa [hPj_ev] at h)
          (fun b0 b1 hb ↦ ?_)
        -- Relate `b1` to `eval t S2 ≠ 0`!
        have hS2t := left_ne_zero_of_mul ht
        intro hb10; apply hS2t
        have h1 := hb 1; have h0 := hb 0; rw [hb10, zero_mul, add_zero] at h1 h0
        have hdiff : quadForm4 x₃ F_B (fun m ↦ uP t (edge5Of 2 m) + 1 * eStar (edge5Of 2 m)) -
            quadForm4 x₃ F_B (fun m ↦ uP t (edge5Of 2 m) + 0 * eStar (edge5Of 2 m)) = 0 := by rw [h1, h0, sub_self]
        -- Compute `eval t S2` directly via `eval_update_of_degreeOf_le_one` on `G`:
        let G : MvPolynomial (Fin 4) K := aeval ![X 0, X 0, X 2, X 3] (quadForm4Poly x₃ F_B)
        have hG_deg2 : G.degreeOf 2 ≤ 1 := by
          dsimp only [G]; rw [quadForm4Poly, map_sum]; refine (degreeOf_sum_le 2 _ _).trans (Finset.sup_le fun S _ ↦ ?_)
          rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq]; refine (degreeOf_C_mul_le _ _ _).trans ?_
          rw [map_prod]; refine (degreeOf_prod_le 2 S _).trans ?_
          simp only [aeval_X]
          calc ∑ m ∈ S, ((![X 0, X 0, X 2, X 3] : Fin 4 → MvPolynomial (Fin 4) K) m).degreeOf 2
              ≤ ∑ m ∈ S, (if m = 2 then 1 else 0) := Finset.sum_le_sum fun m _ ↦ by fin_cases m <;> simp [degreeOf_X]
            _ ≤ 1 := by by_cases hm : (2 : Fin 4) ∈ S <;> simp [Finset.sum_ite_eq', hm]
        have hG_ev (v : Fin 4 → K) : eval v G = quadForm4 x₃ F_B ![v 0, v 0, v 2, v 3] := by
          dsimp only [G]; rw [eval_aeval_eq, eval_quadForm4Poly]; congr 2; funext m; fin_cases m <;> simp
        let w2 : Fin 4 → K := ![t 0, t 0, t 3, t 4]
        have hu1 := eval_update_of_degreeOf_le_one hG_deg2 w2 (t 3 + 1)
        have hu0 := eval_update_of_degreeOf_le_one hG_deg2 w2 (t 3)
        have hS2_eq : eval t S2 = eval w2 (pderiv 2 G) := by
          dsimp only [S2]; rw [eval_aeval_eq]; congr 2; funext m; fin_cases m <;> simp [w2]
        rw [hS2_eq]
        have he1 : eval (Function.update w2 2 (t 3 + 1)) G =
            quadForm4 x₃ F_B (fun m ↦ uP t (edge5Of 2 m) + 1 * eStar (edge5Of 2 m)) := by
          rw [hG_ev]; congr 1; funext m; fin_cases m <;> simp [w2, uP, eStar, edge5Of, fin10OfEdge]
        have he0 : eval (Function.update w2 2 (t 3)) G =
            quadForm4 x₃ F_B (fun m ↦ uP t (edge5Of 2 m) + 0 * eStar (edge5Of 2 m)) := by
          rw [hG_ev]; congr 1; funext m; fin_cases m <;> simp [w2, uP, eStar, edge5Of, fin10OfEdge]
        linear_combination he1 - he0 - hu1 + hu0 + hdiff
      · -- Use `eStar = idx 8` (`(2, 4)`), hits face `jStar = 2` at slot 3!
        let S3 : MvPolynomial (Fin 6) K :=
          aeval ![X 0, X 0, X 3, X 4] (pderiv 3 (aeval ![X 0, X 0, X 2, X 3] (quadForm4Poly x₃ F_B) : MvPolynomial (Fin 4) K))
        have hS3_ne : S3 ≠ 0 := by
          obtain ⟨v, hv⟩ := CubeType.exists_eval_ne_zero_iff.mpr hdep3
          intro h0; have hev := congrArg (eval ![v 0, 0, 0, v 2, v 3, 0]) h0
          rw [map_zero] at hev; dsimp only [S3] at hev; rw [eval_aeval_eq] at hev
          have hind1 : (pderiv 3 (aeval ![X 0, X 0, X 2, X 3] (quadForm4Poly x₃ F_B) : MvPolynomial (Fin 4) K)).degreeOf 1 = 0 := by
            refine Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_4 3 1 _).trans ?_)
            rw [quadForm4Poly, map_sum]; refine (degreeOf_sum_le 1 _ _).trans (Finset.sup_le fun S _ ↦ ?_)
            rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq]; refine (degreeOf_C_mul_le _ _ _).trans ?_
            rw [map_prod]; refine (degreeOf_prod_le 1 S _).trans ?_
            exact le_of_eq (Finset.sum_eq_zero fun m _ ↦ by fin_cases m <;> simp [degreeOf_X])
          have hfv : (fun m ↦ eval ![v 0, 0, 0, v 2, v 3, 0] (![X 0, X 0, X 3, X 4] m)) =
              Function.update v 1 (v 0) := funext fun m ↦ by fin_cases m <;> simp
          rw [hfv, eval_update_of_degreeOf_zero_4 hind1] at hev; exact hv hev
        obtain ⟨t, ht⟩ := CubeType.exists_eval_ne_zero_iff.mpr
          (mul_ne_zero hS3_ne (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hPj_ne j))
        rw [map_mul, map_prod] at ht
        let eStar : Edge5 → K := fun e ↦ if fin10OfEdge e = 8 then 1 else 0
        refine branch1_adj_engine hMA hcross hL hB0 0 1 2 2 (Or.inr (Or.inr rfl))
          (by decide) (by decide) (by decide) (fun s hr ↦ m5Lin_solve_adj01 ha0 ha1 ha2 ha3 hr)
          (uP t) eStar
          (funext fun j ↦ by change m5Lin a (uP t) j = 0; fin_cases j <;> simp [m5Lin, Fin.sum_univ_four, uP, edge5Of, fin10OfEdge, ha1, ha2, ha3] )
          (funext fun j ↦ by change m5Lin a eStar j = 0; fin_cases j <;> simp [m5Lin, Fin.sum_univ_four, eStar, edge5Of, fin10OfEdge, ha1, ha2, ha3])
          (fun j hj hr m ↦ by rcases hr with rfl | rfl | rfl <;> first | exact absurd rfl hj | (fin_cases m <;> simp [eStar, edge5Of, fin10OfEdge]))
          (fun j _ ↦ hsingle_lin F_B hMA_B (uP t) 8 j)
          (fun j ↦ hsingle_lin F_A hMA_A (uP t) 8 j)
          (fun j ↦ by have h := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ht) j (Finset.mem_univ _); rwa [hPj_ev] at h)
          (fun b0 b1 hb ↦ ?_)
        have hS3t := left_ne_zero_of_mul ht
        intro hb10; apply hS3t
        have h1 := hb 1; have h0 := hb 0; rw [hb10, zero_mul, add_zero] at h1 h0
        have hdiff : quadForm4 x₃ F_B (fun m ↦ uP t (edge5Of 2 m) + 1 * eStar (edge5Of 2 m)) -
            quadForm4 x₃ F_B (fun m ↦ uP t (edge5Of 2 m) + 0 * eStar (edge5Of 2 m)) = 0 := by rw [h1, h0, sub_self]
        let G : MvPolynomial (Fin 4) K := aeval ![X 0, X 0, X 2, X 3] (quadForm4Poly x₃ F_B)
        have hG_deg3 : G.degreeOf 3 ≤ 1 := by
          dsimp only [G]; rw [quadForm4Poly, map_sum]; refine (degreeOf_sum_le 3 _ _).trans (Finset.sup_le fun S _ ↦ ?_)
          rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq]; refine (degreeOf_C_mul_le _ _ _).trans ?_
          rw [map_prod]; refine (degreeOf_prod_le 3 S _).trans ?_
          simp only [aeval_X]
          calc ∑ m ∈ S, ((![X 0, X 0, X 2, X 3] : Fin 4 → MvPolynomial (Fin 4) K) m).degreeOf 3
              ≤ ∑ m ∈ S, (if m = 3 then 1 else 0) := Finset.sum_le_sum fun m _ ↦ by fin_cases m <;> simp [degreeOf_X]
            _ ≤ 1 := by by_cases hm : (3 : Fin 4) ∈ S <;> simp [Finset.sum_ite_eq', hm]
        have hG_ev (v : Fin 4 → K) : eval v G = quadForm4 x₃ F_B ![v 0, v 0, v 2, v 3] := by
          dsimp only [G]; rw [eval_aeval_eq, eval_quadForm4Poly]; congr 2; funext m; fin_cases m <;> simp
        let w2 : Fin 4 → K := ![t 0, t 0, t 3, t 4]
        have hu1 := eval_update_of_degreeOf_le_one hG_deg3 w2 (t 4 + 1)
        have hu0 := eval_update_of_degreeOf_le_one hG_deg3 w2 (t 4)
        have hS3_eq : eval t S3 = eval w2 (pderiv 3 G) := by
          dsimp only [S3]; rw [eval_aeval_eq]; congr 2; funext m; fin_cases m <;> simp [w2]
        rw [hS3_eq]
        have he1 : eval (Function.update w2 3 (t 4 + 1)) G =
            quadForm4 x₃ F_B (fun m ↦ uP t (edge5Of 2 m) + 1 * eStar (edge5Of 2 m)) := by
          rw [hG_ev]; congr 1; funext m; fin_cases m <;> simp [w2, uP, eStar, edge5Of, fin10OfEdge]
        have he0 : eval (Function.update w2 3 (t 4)) G =
            quadForm4 x₃ F_B (fun m ↦ uP t (edge5Of 2 m) + 0 * eStar (edge5Of 2 m)) := by
          rw [hG_ev]; congr 1; funext m; fin_cases m <;> simp [w2, uP, eStar, edge5Of, fin10OfEdge]
        linear_combination he1 - he0 - hu1 + hu0 + hdiff
    · -- Adjacent `(1, 2)`: `a 0 = 0, a 3 = 0, a 1 ≠ 0, a 2 = -a 1`!
      have ha2 : a 2 = -a 1 := by linear_combination hsum - ha0 - ha3
      have ha1 : a 1 ≠ 0 := by
        obtain ⟨m₀, hm₀⟩ := hAne; fin_cases m₀
        · exact absurd ha0 hm₀
        · exact hm₀
        · intro h1; rw [h1, neg_zero] at ha2; exact hm₀ ha2
        · exact absurd ha3 hm₀
      have hu₀12 : u₀ 1 = u₀ 2 := by
        rw [Fin.sum_univ_four] at hu₀_sum
        have hm : a 1 * (u₀ 1 - u₀ 2) = 0 := by linear_combination hu₀_sum - u₀ 0 * ha0 - u₀ 2 * ha2 - u₀ 3 * ha3
        exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left ha1)
      let uP (t : Fin 6 → K) : Edge5 → K := fun e ↦
        (![t 0, t 1, t 1, t 2, t 3, t 3, t 4, t 3, t 4, t 5] : Fin 10 → K) (fin10OfEdge e)
      let Pj (j : Fin 5) : MvPolynomial (Fin 6) K :=
        aeval (fun m ↦ (![X 0, X 1, X 1, X 2, X 3, X 3, X 4, X 3, X 4, X 5] : Fin 10 → MvPolynomial (Fin 6) K)
          (fin10OfEdge (edge5Of j m))) (quadForm4Poly x₃ F_B)
      have hPj_ev (j : Fin 5) (t : Fin 6 → K) : eval t (Pj j) = quadForm4 x₃ F_B (uP t ∘ edge5Of j) := by
        dsimp only [Pj]; rw [eval_aeval_eq, eval_quadForm4Poly]
        congr 2; funext m; dsimp only [uP, Function.comp]
        fin_cases j <;> fin_cases m <;> simp [edge5Of, fin10OfEdge]
      have hPj_ne (j : Fin 5) : Pj j ≠ 0 := by
        intro h0
        have hhit : ∃ t : Fin 6 → K, uP t ∘ edge5Of j = u₀ := by
          fin_cases j
          · exact ⟨![u₀ 0, u₀ 1, u₀ 3, 0, 0, 0], funext fun m ↦ by fin_cases m <;> simp [uP, edge5Of, fin10OfEdge, hu₀12]⟩
          · exact ⟨![u₀ 0, 0, 0, u₀ 1, u₀ 3, 0], funext fun m ↦ by fin_cases m <;> simp [uP, edge5Of, fin10OfEdge, hu₀12]⟩
          · exact ⟨![0, u₀ 0, 0, u₀ 1, u₀ 3, 0], funext fun m ↦ by fin_cases m <;> simp [uP, edge5Of, fin10OfEdge, hu₀12]⟩
          · exact ⟨![0, u₀ 0, 0, u₀ 1, 0, u₀ 3], funext fun m ↦ by fin_cases m <;> simp [uP, edge5Of, fin10OfEdge, hu₀12]⟩
          · exact ⟨![0, 0, u₀ 0, 0, u₀ 1, u₀ 3], funext fun m ↦ by fin_cases m <;> simp [uP, edge5Of, fin10OfEdge, hu₀12]⟩
        obtain ⟨t, ht⟩ := hhit
        have hev := congrArg (eval t) h0; rw [map_zero, hPj_ev, ht] at hev; exact hu₀_QB hev
      have hdep03 : pderiv 0 (aeval ![X 0, X 1, X 1, X 3] (quadForm4Poly x₃ F_B) : MvPolynomial (Fin 4) K) ≠ 0 ∨
          pderiv 3 (aeval ![X 0, X 1, X 1, X 3] (quadForm4Poly x₃ F_B) : MvPolynomial (Fin 4) K) ≠ 0 := by
        by_contra hboth; push Not at hboth
        let G : MvPolynomial (Fin 4) K := aeval ![X 0, X 1, X 1, X 3] (quadForm4Poly x₃ F_B)
        have hG_ev (v : Fin 4 → K) : eval v G = quadForm4 x₃ F_B ![v 0, v 1, v 1, v 3] := by
          dsimp only [G]; rw [eval_aeval_eq, eval_quadForm4Poly]; congr 2; funext m; fin_cases m <;> simp
        have heq1 := eval_update_of_pderiv_eq_zero hboth.1 u₀ (u₀ 1)
        have heq2 := eval_update_of_pderiv_eq_zero hboth.2 (Function.update u₀ 0 (u₀ 1)) (u₀ 1)
        have hdiag_u : eval (Function.update (Function.update u₀ 0 (u₀ 1)) 3 (u₀ 1)) G = 0 := by
          rw [hG_ev]
          have hq := quadForm4_add_const_eq hMA_B hdB x₃ (fun _ ↦ 0) (u₀ 1)
          have hq0 : quadForm4 x₃ F_B (fun _ ↦ 0) = 0 := by rw [quadForm4_eq_six_pairs hMA_B]; ring
          simp only [zero_add, mul_zero, Finset.sum_const_zero] at hq
          have harg : (![Function.update (Function.update u₀ 0 (u₀ 1)) 3 (u₀ 1) 0,
              Function.update (Function.update u₀ 0 (u₀ 1)) 3 (u₀ 1) 1,
              Function.update (Function.update u₀ 0 (u₀ 1)) 3 (u₀ 1) 1,
              Function.update (Function.update u₀ 0 (u₀ 1)) 3 (u₀ 1) 3] : Fin 4 → K) = fun _ ↦ u₀ 1 := by
            funext m; fin_cases m <;> simp
          rw [harg, hq, add_zero]; exact hq0
        have huG : eval u₀ G = quadForm4 x₃ F_B u₀ := by
          rw [hG_ev]; congr 1; funext m; fin_cases m <;> simp [hu₀12]
        dsimp only [G] at huG hdiag_u
        rw [← heq1, ← heq2, hdiag_u] at huG; exact hu₀_QB huG.symm
      rcases hdep03 with hdep0 | hdep3
      · -- Use `eStar = idx 0` (`(0, 1)`), hits face `jStar = 1` at slot 0!
        let S0 : MvPolynomial (Fin 6) K :=
          aeval ![X 0, X 3, X 3, X 4] (pderiv 0 (aeval ![X 0, X 1, X 1, X 3] (quadForm4Poly x₃ F_B) : MvPolynomial (Fin 4) K))
        have hS0_ne : S0 ≠ 0 := by
          obtain ⟨v, hv⟩ := CubeType.exists_eval_ne_zero_iff.mpr hdep0
          intro h0; have hev := congrArg (eval ![v 0, 0, 0, v 1, v 3, 0]) h0
          rw [map_zero] at hev; dsimp only [S0] at hev; rw [eval_aeval_eq] at hev
          have hind2 : (pderiv 0 (aeval ![X 0, X 1, X 1, X 3] (quadForm4Poly x₃ F_B) : MvPolynomial (Fin 4) K)).degreeOf 2 = 0 := by
            refine Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_4 0 2 _).trans ?_)
            rw [quadForm4Poly, map_sum]; refine (degreeOf_sum_le 2 _ _).trans (Finset.sup_le fun S _ ↦ ?_)
            rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq]; refine (degreeOf_C_mul_le _ _ _).trans ?_
            rw [map_prod]; refine (degreeOf_prod_le 2 S _).trans ?_
            exact le_of_eq (Finset.sum_eq_zero fun m _ ↦ by fin_cases m <;> simp [degreeOf_X])
          have hfv : (fun m ↦ eval ![v 0, 0, 0, v 1, v 3, 0] (![X 0, X 3, X 3, X 4] m)) =
              Function.update v 2 (v 1) := funext fun m ↦ by fin_cases m <;> simp
          rw [hfv, eval_update_of_degreeOf_zero_4 hind2] at hev; exact hv hev
        obtain ⟨t, ht⟩ := CubeType.exists_eval_ne_zero_iff.mpr
          (mul_ne_zero hS0_ne (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hPj_ne j))
        rw [map_mul, map_prod] at ht
        let eStar : Edge5 → K := fun e ↦ if fin10OfEdge e = 0 then 1 else 0
        refine branch1_adj_engine hMA hcross hL hB0 1 2 3 1 (Or.inl rfl)
          (by decide) (by decide) (by decide) (fun s hr ↦ m5Lin_solve_adj12 ha0 ha1 ha2 ha3 hr)
          (uP t) eStar
          (funext fun j ↦ by change m5Lin a (uP t) j = 0; fin_cases j <;> simp [m5Lin, Fin.sum_univ_four, uP, edge5Of, fin10OfEdge, ha0, ha2, ha3] )
          (funext fun j ↦ by change m5Lin a eStar j = 0; fin_cases j <;> simp [m5Lin, Fin.sum_univ_four, eStar, edge5Of, fin10OfEdge, ha0, ha2, ha3])
          (fun j hj hr m ↦ by rcases hr with rfl | rfl | rfl <;> first | exact absurd rfl hj | (fin_cases m <;> simp [eStar, edge5Of, fin10OfEdge]))
          (fun j _ ↦ hsingle_lin F_B hMA_B (uP t) 0 j)
          (fun j ↦ hsingle_lin F_A hMA_A (uP t) 0 j)
          (fun j ↦ by have h := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ht) j (Finset.mem_univ _); rwa [hPj_ev] at h)
          (fun b0 b1 hb ↦ ?_)
        have hS0t := left_ne_zero_of_mul ht
        intro hb10; apply hS0t
        have h1 := hb 1; have h0 := hb 0; rw [hb10, zero_mul, add_zero] at h1 h0
        have hdiff : quadForm4 x₃ F_B (fun m ↦ uP t (edge5Of 1 m) + 1 * eStar (edge5Of 1 m)) -
            quadForm4 x₃ F_B (fun m ↦ uP t (edge5Of 1 m) + 0 * eStar (edge5Of 1 m)) = 0 := by rw [h1, h0, sub_self]
        let G : MvPolynomial (Fin 4) K := aeval ![X 0, X 1, X 1, X 3] (quadForm4Poly x₃ F_B)
        have hG_deg0 : G.degreeOf 0 ≤ 1 := by
          dsimp only [G]; rw [quadForm4Poly, map_sum]; refine (degreeOf_sum_le 0 _ _).trans (Finset.sup_le fun S _ ↦ ?_)
          rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq]; refine (degreeOf_C_mul_le _ _ _).trans ?_
          rw [map_prod]; refine (degreeOf_prod_le 0 S _).trans ?_
          simp only [aeval_X]
          calc ∑ m ∈ S, ((![X 0, X 1, X 1, X 3] : Fin 4 → MvPolynomial (Fin 4) K) m).degreeOf 0
              ≤ ∑ m ∈ S, (if m = 0 then 1 else 0) := Finset.sum_le_sum fun m _ ↦ by fin_cases m <;> simp [degreeOf_X]
            _ ≤ 1 := by by_cases hm : (0 : Fin 4) ∈ S <;> simp [Finset.sum_ite_eq', hm]
        have hG_ev (v : Fin 4 → K) : eval v G = quadForm4 x₃ F_B ![v 0, v 1, v 1, v 3] := by
          dsimp only [G]; rw [eval_aeval_eq, eval_quadForm4Poly]; congr 2; funext m; fin_cases m <;> simp
        let w1 : Fin 4 → K := ![t 0, t 3, t 3, t 4]
        have hu1 := eval_update_of_degreeOf_le_one hG_deg0 w1 (t 0 + 1)
        have hu0 := eval_update_of_degreeOf_le_one hG_deg0 w1 (t 0)
        have hS0_eq : eval t S0 = eval w1 (pderiv 0 G) := by
          dsimp only [S0]; rw [eval_aeval_eq]; congr 2; funext m; fin_cases m <;> simp [w1]
        rw [hS0_eq]
        have he1 : eval (Function.update w1 0 (t 0 + 1)) G =
            quadForm4 x₃ F_B (fun m ↦ uP t (edge5Of 1 m) + 1 * eStar (edge5Of 1 m)) := by
          rw [hG_ev]; congr 1; funext m; fin_cases m <;> simp [w1, uP, eStar, edge5Of, fin10OfEdge]
        have he0 : eval (Function.update w1 0 (t 0)) G =
            quadForm4 x₃ F_B (fun m ↦ uP t (edge5Of 1 m) + 0 * eStar (edge5Of 1 m)) := by
          rw [hG_ev]; congr 1; funext m; fin_cases m <;> simp [w1, uP, eStar, edge5Of, fin10OfEdge]
        linear_combination he1 - he0 - hu1 + hu0 + hdiff
      · -- Use `eStar = idx 9` (`(3, 4)`), hits face `jStar = 3` at slot 3!
        let S3 : MvPolynomial (Fin 6) K :=
          aeval ![X 1, X 3, X 3, X 5] (pderiv 3 (aeval ![X 0, X 1, X 1, X 3] (quadForm4Poly x₃ F_B) : MvPolynomial (Fin 4) K))
        have hS3_ne : S3 ≠ 0 := by
          obtain ⟨v, hv⟩ := CubeType.exists_eval_ne_zero_iff.mpr hdep3
          intro h0; have hev := congrArg (eval ![0, v 0, 0, v 1, 0, v 3]) h0
          rw [map_zero] at hev; dsimp only [S3] at hev; rw [eval_aeval_eq] at hev
          have hind2 : (pderiv 3 (aeval ![X 0, X 1, X 1, X 3] (quadForm4Poly x₃ F_B) : MvPolynomial (Fin 4) K)).degreeOf 2 = 0 := by
            refine Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_4 3 2 _).trans ?_)
            rw [quadForm4Poly, map_sum]; refine (degreeOf_sum_le 2 _ _).trans (Finset.sup_le fun S _ ↦ ?_)
            rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq]; refine (degreeOf_C_mul_le _ _ _).trans ?_
            rw [map_prod]; refine (degreeOf_prod_le 2 S _).trans ?_
            exact le_of_eq (Finset.sum_eq_zero fun m _ ↦ by fin_cases m <;> simp [degreeOf_X])
          have hfv : (fun m ↦ eval ![0, v 0, 0, v 1, 0, v 3] (![X 1, X 3, X 3, X 5] m)) =
              Function.update v 2 (v 1) := funext fun m ↦ by fin_cases m <;> simp
          rw [hfv, eval_update_of_degreeOf_zero_4 hind2] at hev; exact hv hev
        obtain ⟨t, ht⟩ := CubeType.exists_eval_ne_zero_iff.mpr
          (mul_ne_zero hS3_ne (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hPj_ne j))
        rw [map_mul, map_prod] at ht
        let eStar : Edge5 → K := fun e ↦ if fin10OfEdge e = 9 then 1 else 0
        refine branch1_adj_engine hMA hcross hL hB0 1 2 3 3 (Or.inr (Or.inr rfl))
          (by decide) (by decide) (by decide) (fun s hr ↦ m5Lin_solve_adj12 ha0 ha1 ha2 ha3 hr)
          (uP t) eStar
          (funext fun j ↦ by change m5Lin a (uP t) j = 0; fin_cases j <;> simp [m5Lin, Fin.sum_univ_four, uP, edge5Of, fin10OfEdge, ha0, ha2, ha3] )
          (funext fun j ↦ by change m5Lin a eStar j = 0; fin_cases j <;> simp [m5Lin, Fin.sum_univ_four, eStar, edge5Of, fin10OfEdge, ha0, ha2, ha3])
          (fun j hj hr m ↦ by rcases hr with rfl | rfl | rfl <;> first | exact absurd rfl hj | (fin_cases m <;> simp [eStar, edge5Of, fin10OfEdge]))
          (fun j _ ↦ hsingle_lin F_B hMA_B (uP t) 9 j)
          (fun j ↦ hsingle_lin F_A hMA_A (uP t) 9 j)
          (fun j ↦ by have h := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ht) j (Finset.mem_univ _); rwa [hPj_ev] at h)
          (fun b0 b1 hb ↦ ?_)
        have hS3t := left_ne_zero_of_mul ht
        intro hb10; apply hS3t
        have h1 := hb 1; have h0 := hb 0; rw [hb10, zero_mul, add_zero] at h1 h0
        have hdiff : quadForm4 x₃ F_B (fun m ↦ uP t (edge5Of 3 m) + 1 * eStar (edge5Of 3 m)) -
            quadForm4 x₃ F_B (fun m ↦ uP t (edge5Of 3 m) + 0 * eStar (edge5Of 3 m)) = 0 := by rw [h1, h0, sub_self]
        let G : MvPolynomial (Fin 4) K := aeval ![X 0, X 1, X 1, X 3] (quadForm4Poly x₃ F_B)
        have hG_deg3 : G.degreeOf 3 ≤ 1 := by
          dsimp only [G]; rw [quadForm4Poly, map_sum]; refine (degreeOf_sum_le 3 _ _).trans (Finset.sup_le fun S _ ↦ ?_)
          rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq]; refine (degreeOf_C_mul_le _ _ _).trans ?_
          rw [map_prod]; refine (degreeOf_prod_le 3 S _).trans ?_
          simp only [aeval_X]
          calc ∑ m ∈ S, ((![X 0, X 1, X 1, X 3] : Fin 4 → MvPolynomial (Fin 4) K) m).degreeOf 3
              ≤ ∑ m ∈ S, (if m = 3 then 1 else 0) := Finset.sum_le_sum fun m _ ↦ by fin_cases m <;> simp [degreeOf_X]
            _ ≤ 1 := by by_cases hm : (3 : Fin 4) ∈ S <;> simp [Finset.sum_ite_eq', hm]
        have hG_ev (v : Fin 4 → K) : eval v G = quadForm4 x₃ F_B ![v 0, v 1, v 1, v 3] := by
          dsimp only [G]; rw [eval_aeval_eq, eval_quadForm4Poly]; congr 2; funext m; fin_cases m <;> simp
        let w3 : Fin 4 → K := ![t 1, t 3, t 3, t 5]
        have hu1 := eval_update_of_degreeOf_le_one hG_deg3 w3 (t 5 + 1)
        have hu0 := eval_update_of_degreeOf_le_one hG_deg3 w3 (t 5)
        have hS3_eq : eval t S3 = eval w3 (pderiv 3 G) := by
          dsimp only [S3]; rw [eval_aeval_eq]; congr 2; funext m; fin_cases m <;> simp [w3]
        rw [hS3_eq]
        have he1 : eval (Function.update w3 3 (t 5 + 1)) G =
            quadForm4 x₃ F_B (fun m ↦ uP t (edge5Of 3 m) + 1 * eStar (edge5Of 3 m)) := by
          rw [hG_ev]; congr 1; funext m; fin_cases m <;> simp [w3, uP, eStar, edge5Of, fin10OfEdge]
        have he0 : eval (Function.update w3 3 (t 5)) G =
            quadForm4 x₃ F_B (fun m ↦ uP t (edge5Of 3 m) + 0 * eStar (edge5Of 3 m)) := by
          rw [hG_ev]; congr 1; funext m; fin_cases m <;> simp [w3, uP, eStar, edge5Of, fin10OfEdge]
        linear_combination he1 - he0 - hu1 + hu0 + hdiff
    · -- Adjacent `(2, 3)`: `a 0 = 0, a 1 = 0, a 2 ≠ 0, a 3 = -a 2`!
      have ha3 : a 3 = -a 2 := by linear_combination hsum - ha0 - ha1
      have ha2 : a 2 ≠ 0 := by
        obtain ⟨m₀, hm₀⟩ := hAne; fin_cases m₀
        · exact absurd ha0 hm₀
        · exact absurd ha1 hm₀
        · exact hm₀
        · intro h2; rw [h2, neg_zero] at ha3; exact hm₀ ha3
      have hu₀23 : u₀ 2 = u₀ 3 := by
        rw [Fin.sum_univ_four] at hu₀_sum
        have hm : a 2 * (u₀ 2 - u₀ 3) = 0 := by linear_combination hu₀_sum - u₀ 0 * ha0 - u₀ 1 * ha1 - u₀ 3 * ha3
        exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left ha2)
      let uP (t : Fin 6 → K) : Edge5 → K := fun e ↦
        (![t 0, t 1, t 2, t 2, t 3, t 4, t 4, t 5, t 5, t 5] : Fin 10 → K) (fin10OfEdge e)
      let Pj (j : Fin 5) : MvPolynomial (Fin 6) K :=
        aeval (fun m ↦ (![X 0, X 1, X 2, X 2, X 3, X 4, X 4, X 5, X 5, X 5] : Fin 10 → MvPolynomial (Fin 6) K)
          (fin10OfEdge (edge5Of j m))) (quadForm4Poly x₃ F_B)
      have hPj_ev (j : Fin 5) (t : Fin 6 → K) : eval t (Pj j) = quadForm4 x₃ F_B (uP t ∘ edge5Of j) := by
        dsimp only [Pj]; rw [eval_aeval_eq, eval_quadForm4Poly]
        congr 2; funext m; dsimp only [uP, Function.comp]
        fin_cases j <;> fin_cases m <;> simp [edge5Of, fin10OfEdge]
      have hPj_ne (j : Fin 5) : Pj j ≠ 0 := by
        intro h0
        have hhit : ∃ t : Fin 6 → K, uP t ∘ edge5Of j = u₀ := by
          fin_cases j
          · exact ⟨![u₀ 0, u₀ 1, u₀ 2, 0, 0, 0], funext fun m ↦ by fin_cases m <;> simp [uP, edge5Of, fin10OfEdge, hu₀23]⟩
          · exact ⟨![u₀ 0, 0, 0, u₀ 1, u₀ 2, 0], funext fun m ↦ by fin_cases m <;> simp [uP, edge5Of, fin10OfEdge, hu₀23]⟩
          · exact ⟨![0, u₀ 0, 0, u₀ 1, 0, u₀ 2], funext fun m ↦ by fin_cases m <;> simp [uP, edge5Of, fin10OfEdge, hu₀23]⟩
          · exact ⟨![0, 0, u₀ 0, 0, u₀ 1, u₀ 2], funext fun m ↦ by fin_cases m <;> simp [uP, edge5Of, fin10OfEdge, hu₀23]⟩
          · exact ⟨![0, 0, u₀ 0, 0, u₀ 1, u₀ 2], funext fun m ↦ by fin_cases m <;> simp [uP, edge5Of, fin10OfEdge, hu₀23]⟩
        obtain ⟨t, ht⟩ := hhit
        have hev := congrArg (eval t) h0; rw [map_zero, hPj_ev, ht] at hev; exact hu₀_QB hev
      have hdep01 : pderiv 0 (aeval ![X 0, X 1, X 2, X 2] (quadForm4Poly x₃ F_B) : MvPolynomial (Fin 4) K) ≠ 0 ∨
          pderiv 1 (aeval ![X 0, X 1, X 2, X 2] (quadForm4Poly x₃ F_B) : MvPolynomial (Fin 4) K) ≠ 0 := by
        by_contra hboth; push Not at hboth
        let G : MvPolynomial (Fin 4) K := aeval ![X 0, X 1, X 2, X 2] (quadForm4Poly x₃ F_B)
        have hG_ev (v : Fin 4 → K) : eval v G = quadForm4 x₃ F_B ![v 0, v 1, v 2, v 2] := by
          dsimp only [G]; rw [eval_aeval_eq, eval_quadForm4Poly]; congr 2; funext m; fin_cases m <;> simp
        have heq1 := eval_update_of_pderiv_eq_zero hboth.1 u₀ (u₀ 2)
        have heq2 := eval_update_of_pderiv_eq_zero hboth.2 (Function.update u₀ 0 (u₀ 2)) (u₀ 2)
        have hdiag_u : eval (Function.update (Function.update u₀ 0 (u₀ 2)) 1 (u₀ 2)) G = 0 := by
          rw [hG_ev]
          have hq := quadForm4_add_const_eq hMA_B hdB x₃ (fun _ ↦ 0) (u₀ 2)
          have hq0 : quadForm4 x₃ F_B (fun _ ↦ 0) = 0 := by rw [quadForm4_eq_six_pairs hMA_B]; ring
          simp only [zero_add, mul_zero, Finset.sum_const_zero] at hq
          have harg : (![Function.update (Function.update u₀ 0 (u₀ 2)) 1 (u₀ 2) 0,
              Function.update (Function.update u₀ 0 (u₀ 2)) 1 (u₀ 2) 1,
              Function.update (Function.update u₀ 0 (u₀ 2)) 1 (u₀ 2) 2,
              Function.update (Function.update u₀ 0 (u₀ 2)) 1 (u₀ 2) 2] : Fin 4 → K) = fun _ ↦ u₀ 2 := by
            funext m; fin_cases m <;> simp
          rw [harg, hq, add_zero]; exact hq0
        have huG : eval u₀ G = quadForm4 x₃ F_B u₀ := by
          rw [hG_ev]; congr 1; funext m; fin_cases m <;> simp [hu₀23]
        dsimp only [G] at huG hdiag_u
        rw [← heq1, ← heq2, hdiag_u] at huG; exact hu₀_QB huG.symm
      rcases hdep01 with hdep0 | hdep1
      · -- Use `eStar = idx 1` (`(0, 2)`), hits face `jStar = 2` at slot 0!
        let S0 : MvPolynomial (Fin 6) K :=
          aeval ![X 1, X 3, X 5, X 5] (pderiv 0 (aeval ![X 0, X 1, X 2, X 2] (quadForm4Poly x₃ F_B) : MvPolynomial (Fin 4) K))
        have hS0_ne : S0 ≠ 0 := by
          obtain ⟨v, hv⟩ := CubeType.exists_eval_ne_zero_iff.mpr hdep0
          intro h0; have hev := congrArg (eval ![0, v 0, 0, v 1, 0, v 2]) h0
          rw [map_zero] at hev; dsimp only [S0] at hev; rw [eval_aeval_eq] at hev
          have hind3 : (pderiv 0 (aeval ![X 0, X 1, X 2, X 2] (quadForm4Poly x₃ F_B) : MvPolynomial (Fin 4) K)).degreeOf 3 = 0 := by
            refine Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_4 0 3 _).trans ?_)
            rw [quadForm4Poly, map_sum]; refine (degreeOf_sum_le 3 _ _).trans (Finset.sup_le fun S _ ↦ ?_)
            rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq]; refine (degreeOf_C_mul_le _ _ _).trans ?_
            rw [map_prod]; refine (degreeOf_prod_le 3 S _).trans ?_
            exact le_of_eq (Finset.sum_eq_zero fun m _ ↦ by fin_cases m <;> simp [degreeOf_X])
          have hfv : (fun m ↦ eval ![0, v 0, 0, v 1, 0, v 2] (![X 1, X 3, X 5, X 5] m)) =
              Function.update v 3 (v 2) := funext fun m ↦ by fin_cases m <;> simp
          rw [hfv, eval_update_of_degreeOf_zero_4 hind3] at hev; exact hv hev
        obtain ⟨t, ht⟩ := CubeType.exists_eval_ne_zero_iff.mpr
          (mul_ne_zero hS0_ne (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hPj_ne j))
        rw [map_mul, map_prod] at ht
        let eStar : Edge5 → K := fun e ↦ if fin10OfEdge e = 1 then 1 else 0
        refine branch1_adj_engine hMA hcross hL hB0 2 3 4 2 (Or.inl rfl)
          (by decide) (by decide) (by decide) (fun s hr ↦ m5Lin_solve_adj23 ha0 ha1 ha2 ha3 hr)
          (uP t) eStar
          (funext fun j ↦ by change m5Lin a (uP t) j = 0; fin_cases j <;> simp [m5Lin, Fin.sum_univ_four, uP, edge5Of, fin10OfEdge, ha0, ha1, ha3] )
          (funext fun j ↦ by change m5Lin a eStar j = 0; fin_cases j <;> simp [m5Lin, Fin.sum_univ_four, eStar, edge5Of, fin10OfEdge, ha0, ha1, ha3])
          (fun j hj hr m ↦ by rcases hr with rfl | rfl | rfl <;> first | exact absurd rfl hj | (fin_cases m <;> simp [eStar, edge5Of, fin10OfEdge]))
          (fun j _ ↦ hsingle_lin F_B hMA_B (uP t) 1 j)
          (fun j ↦ hsingle_lin F_A hMA_A (uP t) 1 j)
          (fun j ↦ by have h := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ht) j (Finset.mem_univ _); rwa [hPj_ev] at h)
          (fun b0 b1 hb ↦ ?_)
        have hS0t := left_ne_zero_of_mul ht
        intro hb10; apply hS0t
        have h1 := hb 1; have h0 := hb 0; rw [hb10, zero_mul, add_zero] at h1 h0
        have hdiff : quadForm4 x₃ F_B (fun m ↦ uP t (edge5Of 2 m) + 1 * eStar (edge5Of 2 m)) -
            quadForm4 x₃ F_B (fun m ↦ uP t (edge5Of 2 m) + 0 * eStar (edge5Of 2 m)) = 0 := by rw [h1, h0, sub_self]
        let G : MvPolynomial (Fin 4) K := aeval ![X 0, X 1, X 2, X 2] (quadForm4Poly x₃ F_B)
        have hG_deg0 : G.degreeOf 0 ≤ 1 := by
          dsimp only [G]; rw [quadForm4Poly, map_sum]; refine (degreeOf_sum_le 0 _ _).trans (Finset.sup_le fun S _ ↦ ?_)
          rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq]; refine (degreeOf_C_mul_le _ _ _).trans ?_
          rw [map_prod]; refine (degreeOf_prod_le 0 S _).trans ?_
          simp only [aeval_X]
          calc ∑ m ∈ S, ((![X 0, X 1, X 2, X 2] : Fin 4 → MvPolynomial (Fin 4) K) m).degreeOf 0
              ≤ ∑ m ∈ S, (if m = 0 then 1 else 0) := Finset.sum_le_sum fun m _ ↦ by fin_cases m <;> simp [degreeOf_X]
            _ ≤ 1 := by by_cases hm : (0 : Fin 4) ∈ S <;> simp [Finset.sum_ite_eq', hm]
        have hG_ev (v : Fin 4 → K) : eval v G = quadForm4 x₃ F_B ![v 0, v 1, v 2, v 2] := by
          dsimp only [G]; rw [eval_aeval_eq, eval_quadForm4Poly]; congr 2; funext m; fin_cases m <;> simp
        let w2 : Fin 4 → K := ![t 1, t 3, t 5, t 5]
        have hu1 := eval_update_of_degreeOf_le_one hG_deg0 w2 (t 1 + 1)
        have hu0 := eval_update_of_degreeOf_le_one hG_deg0 w2 (t 1)
        have hS0_eq : eval t S0 = eval w2 (pderiv 0 G) := by
          dsimp only [S0]; rw [eval_aeval_eq]; congr 2; funext m; fin_cases m <;> simp [w2]
        rw [hS0_eq]
        have he1 : eval (Function.update w2 0 (t 1 + 1)) G =
            quadForm4 x₃ F_B (fun m ↦ uP t (edge5Of 2 m) + 1 * eStar (edge5Of 2 m)) := by
          rw [hG_ev]; congr 1; funext m; fin_cases m <;> simp [w2, uP, eStar, edge5Of, fin10OfEdge]
        have he0 : eval (Function.update w2 0 (t 1)) G =
            quadForm4 x₃ F_B (fun m ↦ uP t (edge5Of 2 m) + 0 * eStar (edge5Of 2 m)) := by
          rw [hG_ev]; congr 1; funext m; fin_cases m <;> simp [w2, uP, eStar, edge5Of, fin10OfEdge]
        linear_combination he1 - he0 - hu1 + hu0 + hdiff
      · -- Use `eStar = idx 4` (`(1, 2)`), hits face `jStar = 2` at slot 1!
        let S1 : MvPolynomial (Fin 6) K :=
          aeval ![X 1, X 3, X 5, X 5] (pderiv 1 (aeval ![X 0, X 1, X 2, X 2] (quadForm4Poly x₃ F_B) : MvPolynomial (Fin 4) K))
        have hS1_ne : S1 ≠ 0 := by
          obtain ⟨v, hv⟩ := CubeType.exists_eval_ne_zero_iff.mpr hdep1
          intro h0; have hev := congrArg (eval ![0, v 0, 0, v 1, 0, v 2]) h0
          rw [map_zero] at hev; dsimp only [S1] at hev; rw [eval_aeval_eq] at hev
          have hind3 : (pderiv 1 (aeval ![X 0, X 1, X 2, X 2] (quadForm4Poly x₃ F_B) : MvPolynomial (Fin 4) K)).degreeOf 3 = 0 := by
            refine Nat.eq_zero_of_le_zero ((degreeOf_pderiv_le_4 1 3 _).trans ?_)
            rw [quadForm4Poly, map_sum]; refine (degreeOf_sum_le 3 _ _).trans (Finset.sup_le fun S _ ↦ ?_)
            rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq]; refine (degreeOf_C_mul_le _ _ _).trans ?_
            rw [map_prod]; refine (degreeOf_prod_le 3 S _).trans ?_
            exact le_of_eq (Finset.sum_eq_zero fun m _ ↦ by fin_cases m <;> simp [degreeOf_X])
          have hfv : (fun m ↦ eval ![0, v 0, 0, v 1, 0, v 2] (![X 1, X 3, X 5, X 5] m)) =
              Function.update v 3 (v 2) := funext fun m ↦ by fin_cases m <;> simp
          rw [hfv, eval_update_of_degreeOf_zero_4 hind3] at hev; exact hv hev
        obtain ⟨t, ht⟩ := CubeType.exists_eval_ne_zero_iff.mpr
          (mul_ne_zero hS1_ne (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hPj_ne j))
        rw [map_mul, map_prod] at ht
        let eStar : Edge5 → K := fun e ↦ if fin10OfEdge e = 4 then 1 else 0
        refine branch1_adj_engine hMA hcross hL hB0 2 3 4 2 (Or.inl rfl)
          (by decide) (by decide) (by decide) (fun s hr ↦ m5Lin_solve_adj23 ha0 ha1 ha2 ha3 hr)
          (uP t) eStar
          (funext fun j ↦ by change m5Lin a (uP t) j = 0; fin_cases j <;> simp [m5Lin, Fin.sum_univ_four, uP, edge5Of, fin10OfEdge, ha0, ha1, ha3] )
          (funext fun j ↦ by change m5Lin a eStar j = 0; fin_cases j <;> simp [m5Lin, Fin.sum_univ_four, eStar, edge5Of, fin10OfEdge, ha0, ha1, ha3])
          (fun j hj hr m ↦ by rcases hr with rfl | rfl | rfl <;> first | exact absurd rfl hj | (fin_cases m <;> simp [eStar, edge5Of, fin10OfEdge]))
          (fun j _ ↦ hsingle_lin F_B hMA_B (uP t) 4 j)
          (fun j ↦ hsingle_lin F_A hMA_A (uP t) 4 j)
          (fun j ↦ by have h := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul ht) j (Finset.mem_univ _); rwa [hPj_ev] at h)
          (fun b0 b1 hb ↦ ?_)
        have hS1t := left_ne_zero_of_mul ht
        intro hb10; apply hS1t
        have h1 := hb 1; have h0 := hb 0; rw [hb10, zero_mul, add_zero] at h1 h0
        have hdiff : quadForm4 x₃ F_B (fun m ↦ uP t (edge5Of 2 m) + 1 * eStar (edge5Of 2 m)) -
            quadForm4 x₃ F_B (fun m ↦ uP t (edge5Of 2 m) + 0 * eStar (edge5Of 2 m)) = 0 := by rw [h1, h0, sub_self]
        let G : MvPolynomial (Fin 4) K := aeval ![X 0, X 1, X 2, X 2] (quadForm4Poly x₃ F_B)
        have hG_deg1 : G.degreeOf 1 ≤ 1 := by
          dsimp only [G]; rw [quadForm4Poly, map_sum]; refine (degreeOf_sum_le 1 _ _).trans (Finset.sup_le fun S _ ↦ ?_)
          rw [map_mul, aeval_C, MvPolynomial.algebraMap_eq]; refine (degreeOf_C_mul_le _ _ _).trans ?_
          rw [map_prod]; refine (degreeOf_prod_le 1 S _).trans ?_
          simp only [aeval_X]
          calc ∑ m ∈ S, ((![X 0, X 1, X 2, X 2] : Fin 4 → MvPolynomial (Fin 4) K) m).degreeOf 1
              ≤ ∑ m ∈ S, (if m = 1 then 1 else 0) := Finset.sum_le_sum fun m _ ↦ by fin_cases m <;> simp [degreeOf_X]
            _ ≤ 1 := by by_cases hm : (1 : Fin 4) ∈ S <;> simp [Finset.sum_ite_eq', hm]
        have hG_ev (v : Fin 4 → K) : eval v G = quadForm4 x₃ F_B ![v 0, v 1, v 2, v 2] := by
          dsimp only [G]; rw [eval_aeval_eq, eval_quadForm4Poly]; congr 2; funext m; fin_cases m <;> simp
        let w2 : Fin 4 → K := ![t 1, t 3, t 5, t 5]
        have hu1 := eval_update_of_degreeOf_le_one hG_deg1 w2 (t 3 + 1)
        have hu0 := eval_update_of_degreeOf_le_one hG_deg1 w2 (t 3)
        have hS1_eq : eval t S1 = eval w2 (pderiv 1 G) := by
          dsimp only [S1]; rw [eval_aeval_eq]; congr 2; funext m; fin_cases m <;> simp [w2]
        rw [hS1_eq]
        have he1 : eval (Function.update w2 1 (t 3 + 1)) G =
            quadForm4 x₃ F_B (fun m ↦ uP t (edge5Of 2 m) + 1 * eStar (edge5Of 2 m)) := by
          rw [hG_ev]; congr 1; funext m; fin_cases m <;> simp [w2, uP, eStar, edge5Of, fin10OfEdge]
        have he0 : eval (Function.update w2 1 (t 3)) G =
            quadForm4 x₃ F_B (fun m ↦ uP t (edge5Of 2 m) + 0 * eStar (edge5Of 2 m)) := by
          rw [hG_ev]; congr 1; funext m; fin_cases m <;> simp [w2, uP, eStar, edge5Of, fin10OfEdge]
        linear_combination he1 - he0 - hu1 + hu0 + hdiff
    · -- Alternating `(1, -1, 1, -1)`:
      have ha1 : a 1 = -a 0 := by linear_combination h01
      have ha2 : a 2 = a 0 := by linear_combination h12 - h01
      have ha3 : a 3 = -a 0 := by linear_combination h23 - h12 + h01
      have ha0 : a 0 ≠ 0 := by
        obtain ⟨m₀, hm₀⟩ := hAne; fin_cases m₀
        · exact hm₀
        · intro h; rw [h, neg_zero] at ha1; exact hm₀ ha1
        · intro h; rw [h] at ha2; exact hm₀ ha2
        · intro h; rw [h, neg_zero] at ha3; exact hm₀ ha3
      exact branch1_alt hMA hcross hL hB0 hprop1 ha0 ha1 ha2 ha3 hu₀_ker hu₀_QB
  · -- Full-rank `m5Lin a`!
    have hsurj := m5Lin_surjective_of_not_rank4 hsum hAne hR4
    have hnot12 : ¬ (a 0 = 0 ∧ a 3 = 0) := fun h ↦ hR4 (Or.inr (Or.inl h))
    -- Check the 4 special omit-slot cases first, then `extend_face_ge3Supp`!
    by_cases h01 : a 0 + a 1 = 0
    · -- `a 0 + a 1 = 0` (3-4supp since not `(0,1)` and not alternating!): omit `j₀ = 0` & `j₀ = 4`!
      have ha1 : a 1 = -a 0 := by linear_combination h01
      have ha3 : a 3 = -a 2 := by linear_combination hsum - h01
      have ha0 : a 0 ≠ 0 := fun h ↦ hR4 (Or.inr (Or.inr (Or.inl ⟨h, by rw [h, neg_zero] at ha1; exact ha1⟩)))
      have ha2 : a 2 ≠ 0 := fun h ↦ hR4 (Or.inl ⟨h, by rw [h, neg_zero] at ha3; exact ha3⟩)
      have hdet3 (j₀ j : Fin 5) (hj : j ≠ j₀) (rows : Fin 3 → Fin 5)
          (hcov : ∀ i : Fin 5, i ≠ j₀ → i ≠ j → ∃ r : Fin 3, rows r = i)
          (cols : Fin 3 → Fin 10) (hdisj : ∀ (r : Fin 3) (m : Fin 4), fin10OfEdge (edge5Of j m) ≠ cols r)
          (hdet : ((m5Mat a).submatrix rows cols).det ≠ 0) :
          ∃ u : Edge5 → K, (∀ i ≠ j₀, m5Lin a u i = 0) ∧ quadForm4 x₃ F_B (u ∘ edge5Of j) ≠ 0 := by
        obtain ⟨u, huj, hi⟩ := omit_extend_of_det3 a j₀ j hj rows hcov cols hdisj hdet u₀ hu₀_sum
        exact ⟨u, hi, by rwa [huj]⟩
      have hface0 : ∀ j ≠ (0 : Fin 5), ∃ u : Edge5 → K, (∀ i ≠ 0, m5Lin a u i = 0) ∧ quadForm4 x₃ F_B (u ∘ edge5Of j) ≠ 0 := by
        intro j hj; fin_cases j
        · exact absurd rfl hj
        · exact hdet3 0 1 hj ![2,3,4] (by intro i h0 h1; fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩)
            ![1,2,3] (by decide) (by rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, m5Mat, Fin.sum_univ_four, edge5Of, fin10OfEdge, ha1, ha3, ha0])
        · exact hdet3 0 2 hj ![1,3,4] (by intro i h0 h1; fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩)
            ![0,2,3] (by decide) (by rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, m5Mat, Fin.sum_univ_four, edge5Of, fin10OfEdge, ha1, ha3, ha0])
        · exact hdet3 0 3 hj ![1,2,4] (by intro i h0 h1; fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩)
            ![0,1,3] (by decide) (by rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, m5Mat, Fin.sum_univ_four, edge5Of, fin10OfEdge, ha1, ha3, ha0])
        · exact hdet3 0 4 hj ![1,2,3] (by intro i h0 h1; fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩)
            ![0,1,2] (by decide) (by rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, m5Mat, Fin.sum_univ_four, edge5Of, fin10OfEdge, ha1, ha3, ha0])
      have hface4 : ∀ j ≠ (4 : Fin 5), ∃ u : Edge5 → K, (∀ i ≠ 4, m5Lin a u i = 0) ∧ quadForm4 x₃ F_B (u ∘ edge5Of j) ≠ 0 := by
        intro j hj; fin_cases j
        · exact hdet3 4 0 hj ![1,2,3] (by intro i h0 h1; fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩)
            ![4,5,6] (by decide) (by rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, m5Mat, Fin.sum_univ_four, edge5Of, fin10OfEdge, ha1, ha3, ha0, ha2])
        · exact hdet3 4 1 hj ![0,2,3] (by intro i h0 h1; fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩)
            ![1,2,3] (by decide) (by rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, m5Mat, Fin.sum_univ_four, edge5Of, fin10OfEdge, ha1, ha3, ha0, ha2])
        · exact hdet3 4 2 hj ![0,1,3] (by intro i h0 h1; fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩)
            ![0,2,3] (by decide) (by rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, m5Mat, Fin.sum_univ_four, edge5Of, fin10OfEdge, ha1, ha3, ha0, ha2])
        · exact hdet3 4 3 hj ![0,1,2] (by intro i h0 h1; fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩)
            ![0,1,3] (by decide) (by rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, m5Mat, Fin.sum_univ_four, edge5Of, fin10OfEdge, ha1, ha3, ha0, ha2])
        · exact absurd rfl hj
      obtain ⟨u0, hu0_j0, hu0_k, hu0_q⟩ := exists_simultaneous_omit_witness hsurj 0 hface0
      obtain ⟨u4, hu4_j0, hu4_k, hu4_q⟩ := exists_simultaneous_omit_witness hsurj 4 hface4
      exact proportional_of_two_zero_slot_04 (isMultiAffine_topA hMA x₁ x₂ x₃) (isMultiAffine_topB hMA x₁ x₂ x₃)
        (eval_diag_topA_eq_zero hMA hL x₁ x₂ x₃) (eval_diag_topB_eq_zero hMA hL x₁ x₂ x₃)
        (branch1_zero_slot_of_omit_witness hMA hcross hL hB0 hsurj u0 hu0_j0 hu0_k hu0_q)
        (branch1_zero_slot_of_omit_witness hMA hcross hL hB0 hsurj u4 hu4_j0 hu4_k hu4_q)
    · by_cases h02 : a 1 = 0 ∧ a 3 = 0
      · -- Non-adjacent `(0, 2)`: omit `j₀ = 0` & `j₀ = 3`!
        obtain ⟨ha1, ha3⟩ := h02
        have ha2 : a 2 = -a 0 := by linear_combination hsum - ha1 - ha3
        have ha0 : a 0 ≠ 0 := fun h ↦ h01 (by rw [h, ha1, add_zero])
        have hdet3 (j₀ j : Fin 5) (hj : j ≠ j₀) (rows : Fin 3 → Fin 5)
            (hcov : ∀ i : Fin 5, i ≠ j₀ → i ≠ j → ∃ r : Fin 3, rows r = i)
            (cols : Fin 3 → Fin 10) (hdisj : ∀ (r : Fin 3) (m : Fin 4), fin10OfEdge (edge5Of j m) ≠ cols r)
            (hdet : ((m5Mat a).submatrix rows cols).det ≠ 0) :
            ∃ u : Edge5 → K, (∀ i ≠ j₀, m5Lin a u i = 0) ∧ quadForm4 x₃ F_B (u ∘ edge5Of j) ≠ 0 := by
          obtain ⟨u, huj, hi⟩ := omit_extend_of_det3 a j₀ j hj rows hcov cols hdisj hdet u₀ hu₀_sum
          exact ⟨u, hi, by rwa [huj]⟩
        have hface0 : ∀ j ≠ (0 : Fin 5), ∃ u : Edge5 → K, (∀ i ≠ 0, m5Lin a u i = 0) ∧ quadForm4 x₃ F_B (u ∘ edge5Of j) ≠ 0 := by
          intro j hj; fin_cases j
          · exact absurd rfl hj
          · exact hdet3 0 1 hj ![2,3,4] (by intro i h0 h1; fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩)
              ![1,2,3] (by decide) (by rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, m5Mat, Fin.sum_univ_four, edge5Of, fin10OfEdge, ha1, ha2, ha3, ha0])
          · exact hdet3 0 2 hj ![1,3,4] (by intro i h0 h1; fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩)
              ![0,2,3] (by decide) (by rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, m5Mat, Fin.sum_univ_four, edge5Of, fin10OfEdge, ha1, ha2, ha3, ha0])
          · exact hdet3 0 3 hj ![1,2,4] (by intro i h0 h1; fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩)
              ![0,1,3] (by decide) (by rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, m5Mat, Fin.sum_univ_four, edge5Of, fin10OfEdge, ha1, ha2, ha3, ha0])
          · exact hdet3 0 4 hj ![1,2,3] (by intro i h0 h1; fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩)
              ![0,1,2] (by decide) (by rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, m5Mat, Fin.sum_univ_four, edge5Of, fin10OfEdge, ha1, ha2, ha3, ha0])
        have hface3 : ∀ j ≠ (3 : Fin 5), ∃ u : Edge5 → K, (∀ i ≠ 3, m5Lin a u i = 0) ∧ quadForm4 x₃ F_B (u ∘ edge5Of j) ≠ 0 := by
          intro j hj; fin_cases j
          · exact hdet3 3 0 hj ![1,2,4] (by intro i h0 h1; fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩)
              ![5,7,8] (by decide) (by rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, m5Mat, Fin.sum_univ_four, edge5Of, fin10OfEdge, ha1, ha2, ha3, ha0])
          · exact hdet3 3 1 hj ![0,2,4] (by intro i h0 h1; fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩)
              ![1,2,3] (by decide) (by rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, m5Mat, Fin.sum_univ_four, edge5Of, fin10OfEdge, ha1, ha2, ha3, ha0])
          · exact hdet3 3 2 hj ![0,1,4] (by intro i h0 h1; fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩)
              ![0,2,3] (by decide) (by rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, m5Mat, Fin.sum_univ_four, edge5Of, fin10OfEdge, ha1, ha2, ha3, ha0])
          · exact absurd rfl hj
          · exact hdet3 3 4 hj ![0,1,2] (by intro i h0 h1; fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩)
              ![0,1,2] (by decide) (by rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, m5Mat, Fin.sum_univ_four, edge5Of, fin10OfEdge, ha1, ha2, ha3, ha0])
        obtain ⟨u0, hu0_j0, hu0_k, hu0_q⟩ := exists_simultaneous_omit_witness hsurj 0 hface0
        obtain ⟨u3, hu3_j0, hu3_k, hu3_q⟩ := exists_simultaneous_omit_witness hsurj 3 hface3
        exact proportional_of_two_zero_slot_03 (isMultiAffine_topA hMA x₁ x₂ x₃) (isMultiAffine_topB hMA x₁ x₂ x₃)
          (eval_diag_topA_eq_zero hMA hL x₁ x₂ x₃) (eval_diag_topB_eq_zero hMA hL x₁ x₂ x₃)
          (branch1_zero_slot_of_omit_witness hMA hcross hL hB0 hsurj u0 hu0_j0 hu0_k hu0_q)
          (branch1_zero_slot_of_omit_witness hMA hcross hL hB0 hsurj u3 hu3_j0 hu3_k hu3_q)
      · by_cases h03 : a 1 = 0 ∧ a 2 = 0
        · -- Non-adjacent `(0, 3)`: omit `j₀ = 0` & `j₀ = 4`!
          obtain ⟨ha1, ha2⟩ := h03
          have ha3 : a 3 = -a 0 := by linear_combination hsum - ha1 - ha2
          have ha0 : a 0 ≠ 0 := fun h ↦ h01 (by rw [h, ha1, add_zero])
          have hdet3 (j₀ j : Fin 5) (hj : j ≠ j₀) (rows : Fin 3 → Fin 5)
              (hcov : ∀ i : Fin 5, i ≠ j₀ → i ≠ j → ∃ r : Fin 3, rows r = i)
              (cols : Fin 3 → Fin 10) (hdisj : ∀ (r : Fin 3) (m : Fin 4), fin10OfEdge (edge5Of j m) ≠ cols r)
              (hdet : ((m5Mat a).submatrix rows cols).det ≠ 0) :
              ∃ u : Edge5 → K, (∀ i ≠ j₀, m5Lin a u i = 0) ∧ quadForm4 x₃ F_B (u ∘ edge5Of j) ≠ 0 := by
            obtain ⟨u, huj, hi⟩ := omit_extend_of_det3 a j₀ j hj rows hcov cols hdisj hdet u₀ hu₀_sum
            exact ⟨u, hi, by rwa [huj]⟩
          have hface0 : ∀ j ≠ (0 : Fin 5), ∃ u : Edge5 → K, (∀ i ≠ 0, m5Lin a u i = 0) ∧ quadForm4 x₃ F_B (u ∘ edge5Of j) ≠ 0 := by
            intro j hj; fin_cases j
            · exact absurd rfl hj
            · exact hdet3 0 1 hj ![2,3,4] (by intro i h0 h1; fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩)
                ![1,2,3] (by decide) (by rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, m5Mat, Fin.sum_univ_four, edge5Of, fin10OfEdge, ha1, ha2, ha3, ha0])
            · exact hdet3 0 2 hj ![1,3,4] (by intro i h0 h1; fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩)
                ![0,2,3] (by decide) (by rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, m5Mat, Fin.sum_univ_four, edge5Of, fin10OfEdge, ha1, ha2, ha3, ha0])
            · exact hdet3 0 3 hj ![1,2,4] (by intro i h0 h1; fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩)
                ![0,1,3] (by decide) (by rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, m5Mat, Fin.sum_univ_four, edge5Of, fin10OfEdge, ha1, ha2, ha3, ha0])
            · exact hdet3 0 4 hj ![1,2,3] (by intro i h0 h1; fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩)
                ![0,1,2] (by decide) (by rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, m5Mat, Fin.sum_univ_four, edge5Of, fin10OfEdge, ha1, ha2, ha3, ha0])
          have hface4 : ∀ j ≠ (4 : Fin 5), ∃ u : Edge5 → K, (∀ i ≠ 4, m5Lin a u i = 0) ∧ quadForm4 x₃ F_B (u ∘ edge5Of j) ≠ 0 := by
            intro j hj; fin_cases j
            · exact hdet3 4 0 hj ![1,2,3] (by intro i h0 h1; fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩)
                ![6,8,9] (by decide) (by rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, m5Mat, Fin.sum_univ_four, edge5Of, fin10OfEdge, ha1, ha2, ha3, ha0])
            · exact hdet3 4 1 hj ![0,2,3] (by intro i h0 h1; fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩)
                ![1,2,3] (by decide) (by rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, m5Mat, Fin.sum_univ_four, edge5Of, fin10OfEdge, ha1, ha2, ha3, ha0])
            · exact hdet3 4 2 hj ![0,1,3] (by intro i h0 h1; fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩)
                ![0,2,3] (by decide) (by rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, m5Mat, Fin.sum_univ_four, edge5Of, fin10OfEdge, ha1, ha2, ha3, ha0])
            · exact hdet3 4 3 hj ![0,1,2] (by intro i h0 h1; fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩)
                ![0,1,3] (by decide) (by rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, m5Mat, Fin.sum_univ_four, edge5Of, fin10OfEdge, ha1, ha2, ha3, ha0])
            · exact absurd rfl hj
          obtain ⟨u0, hu0_j0, hu0_k, hu0_q⟩ := exists_simultaneous_omit_witness hsurj 0 hface0
          obtain ⟨u4, hu4_j0, hu4_k, hu4_q⟩ := exists_simultaneous_omit_witness hsurj 4 hface4
          exact proportional_of_two_zero_slot_04 (isMultiAffine_topA hMA x₁ x₂ x₃) (isMultiAffine_topB hMA x₁ x₂ x₃)
            (eval_diag_topA_eq_zero hMA hL x₁ x₂ x₃) (eval_diag_topB_eq_zero hMA hL x₁ x₂ x₃)
            (branch1_zero_slot_of_omit_witness hMA hcross hL hB0 hsurj u0 hu0_j0 hu0_k hu0_q)
            (branch1_zero_slot_of_omit_witness hMA hcross hL hB0 hsurj u4 hu4_j0 hu4_k hu4_q)
        · by_cases h13 : a 0 = 0 ∧ a 2 = 0
          · -- Non-adjacent `(1, 3)`: omit `j₀ = 1` & `j₀ = 4`!
            obtain ⟨ha0, ha2⟩ := h13
            have ha3 : a 3 = -a 1 := by linear_combination hsum - ha0 - ha2
            have ha1 : a 1 ≠ 0 := fun h ↦ h01 (by rw [ha0, h, add_zero])
            have hdet3 (j₀ j : Fin 5) (hj : j ≠ j₀) (rows : Fin 3 → Fin 5)
                (hcov : ∀ i : Fin 5, i ≠ j₀ → i ≠ j → ∃ r : Fin 3, rows r = i)
                (cols : Fin 3 → Fin 10) (hdisj : ∀ (r : Fin 3) (m : Fin 4), fin10OfEdge (edge5Of j m) ≠ cols r)
                (hdet : ((m5Mat a).submatrix rows cols).det ≠ 0) :
                ∃ u : Edge5 → K, (∀ i ≠ j₀, m5Lin a u i = 0) ∧ quadForm4 x₃ F_B (u ∘ edge5Of j) ≠ 0 := by
              obtain ⟨u, huj, hi⟩ := omit_extend_of_det3 a j₀ j hj rows hcov cols hdisj hdet u₀ hu₀_sum
              exact ⟨u, hi, by rwa [huj]⟩
            have hface1 : ∀ j ≠ (1 : Fin 5), ∃ u : Edge5 → K, (∀ i ≠ 1, m5Lin a u i = 0) ∧ quadForm4 x₃ F_B (u ∘ edge5Of j) ≠ 0 := by
              intro j hj; fin_cases j
              · exact hdet3 1 0 hj ![2,3,4] (by intro i h0 h1; fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩)
                  ![4,5,6] (by decide) (by rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, m5Mat, Fin.sum_univ_four, edge5Of, fin10OfEdge, ha0, ha2, ha3, ha1])
              · exact absurd rfl hj
              · exact hdet3 1 2 hj ![0,3,4] (by intro i h0 h1; fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩)
                  ![3,5,6] (by decide) (by rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, m5Mat, Fin.sum_univ_four, edge5Of, fin10OfEdge, ha0, ha2, ha3, ha1])
              · exact hdet3 1 3 hj ![0,2,4] (by intro i h0 h1; fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩)
                  ![1,4,6] (by decide) (by rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, m5Mat, Fin.sum_univ_four, edge5Of, fin10OfEdge, ha0, ha2, ha3, ha1])
              · exact hdet3 1 4 hj ![0,2,3] (by intro i h0 h1; fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩)
                  ![1,4,5] (by decide) (by rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, m5Mat, Fin.sum_univ_four, edge5Of, fin10OfEdge, ha0, ha2, ha3, ha1])
            have hface4 : ∀ j ≠ (4 : Fin 5), ∃ u : Edge5 → K, (∀ i ≠ 4, m5Lin a u i = 0) ∧ quadForm4 x₃ F_B (u ∘ edge5Of j) ≠ 0 := by
              intro j hj; fin_cases j
              · exact hdet3 4 0 hj ![1,2,3] (by intro i h0 h1; fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩)
                  ![4,5,6] (by decide) (by rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, m5Mat, Fin.sum_univ_four, edge5Of, fin10OfEdge, ha0, ha2, ha3, ha1])
              · exact hdet3 4 1 hj ![0,2,3] (by intro i h0 h1; fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩)
                  ![1,8,9] (by decide) (by rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, m5Mat, Fin.sum_univ_four, edge5Of, fin10OfEdge, ha0, ha2, ha3, ha1])
              · exact hdet3 4 2 hj ![0,1,3] (by intro i h0 h1; fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩)
                  ![3,5,6] (by decide) (by rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, m5Mat, Fin.sum_univ_four, edge5Of, fin10OfEdge, ha0, ha2, ha3, ha1])
              · exact hdet3 4 3 hj ![0,1,2] (by intro i h0 h1; fin_cases i <;> first | exact absurd rfl h0 | exact absurd rfl h1 | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩)
                  ![1,4,6] (by decide) (by rw [Matrix.det_fin_three]; simp [Matrix.submatrix_apply, m5Mat, Fin.sum_univ_four, edge5Of, fin10OfEdge, ha0, ha2, ha3, ha1])
              · exact absurd rfl hj
            obtain ⟨u1, hu1_j0, hu1_k, hu1_q⟩ := exists_simultaneous_omit_witness hsurj 1 hface1
            obtain ⟨u4, hu4_j0, hu4_k, hu4_q⟩ := exists_simultaneous_omit_witness hsurj 4 hface4
            exact proportional_of_two_zero_slot_14 (isMultiAffine_topA hMA x₁ x₂ x₃) (isMultiAffine_topB hMA x₁ x₂ x₃)
              (eval_diag_topA_eq_zero hMA hL x₁ x₂ x₃) (eval_diag_topB_eq_zero hMA hL x₁ x₂ x₃)
              (branch1_zero_slot_of_omit_witness hMA hcross hL hB0 hsurj u1 hu1_j0 hu1_k hu1_q)
              (branch1_zero_slot_of_omit_witness hMA hcross hL hB0 hsurj u4 hu4_j0 hu4_k hu4_q)
          · -- Generic `≥ 3`-supp with `a 0 + a 1 ≠ 0`!
            have hface : ∀ j : Fin 5, ∃ u : Edge5 → K, m5Lin a u = 0 ∧ quadForm4 x₃ F_B (u ∘ edge5Of j) ≠ 0 := fun j ↦ by
              obtain ⟨u, huj, huk⟩ := extend_face_ge3Supp hsum h01 h02 h03 h13 hnot12 u₀ hu₀_sum j
              exact ⟨u, huk, by rwa [huj]⟩
            obtain ⟨u, hu_ker, hu_QB⟩ := exists_simultaneous_ker_witness hsurj hface
            exact branch1_of_fullRank_witness hMA hcross hL hB0 hsurj u hu_ker hu_QB

end Branch1Main

end IntegrableSystems.BHCC.GlobalO1LevelProp
