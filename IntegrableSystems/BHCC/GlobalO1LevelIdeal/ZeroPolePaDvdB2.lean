module

public import IntegrableSystems.BHCC.GlobalO1LevelIdeal.ZeroPolePaDvd
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Branch 2 (`pa ∣ qb`) Master `G₂(B)` Factor Obstructions & `P_red` / `P_red_rem` Classification

For every ordered pair `(q₁, q₂)` (`q₁ < q₂`) in `Fin 4`, `k₀ = goodK0 q₁ q₂`,
`(ma, mb) = remPair q₁ q₂`, and `k₁ = secondRk2Face q₁ q₂`, when `CB` has
`CB ∅ M = lam * pairB33 q₁ q₂ M` (`lam ≠ 0`) and satisfies the layer-sum constraints:
1. `pa_dvd_B2_no_prop`: `G₂(CB; k)` CANNOT be proportional to `G₂(CB; k₀)` across all `k : Fin 5`.
2. `pa_dvd_Z3b_deg2_step1`: If `G₂(CA; k₁)*G₂(CB; k₂) = G₂(CA; k₂)*G₂(CB; k₁)` for all `k₁, k₂`,
   then `CA₃₃` must lie in `span(CB₃₃)`.
3. `pa_dvd_B2_rem_factor_unique`: If `H_rem = (r_{ma} - r_{mb}) + ∑ hr_s f_s` divides
   `G₂(N; k)` for all `k : Fin 5`, then all 4 middle pairs `(0,2),(0,3),(1,2),(1,3)` are
   impossible, and `(0,1)` / `(2,3)` are uniquely pinned to `IsPRedRemNorm q₁ q₂ N`.
4. `pa_dvd_B2_q_factor_unique`: If `H_q = (r_{q₁} - r_{q₂}) + ∑ hq_s f_s` divides
   `G₂(N; k)` for all `k : Fin 5`, then all 4 middle pairs `(0,2),(0,3),(1,2),(1,3)` are
   impossible, and `(0,1)` / `(2,3)` are uniquely pinned to `IsPRedNorm q₁ q₂ N`.
5. `pa_dvd_B2_dichotomy_of_cross`: Via `UniqueFactorizationMonoid (MvPolynomial Edge5 K)`,
   any cross-equation `F k₁ * G₂(CB; k₂) = F k₂ * G₂(CB; k₁)` with `¬(G₂(CB; k₀) ∣ F k₀)`
   forces `IsPRedNorm q₁ q₂ (normCB CB lam c) ∨ IsPRedRemNorm q₁ q₂ (normCB CB lam c)`!
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelIdeal

open Cube MvPolynomial
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg

section PaDvdB2Algebra

variable {K : Type*} [Field K]

@[simp] private theorem faceW2Edge_0_0 : faceW2Edge 0 0 = mkEdge5 1 2 (by decide) := rfl
@[simp] private theorem faceW2Edge_0_1 : faceW2Edge 0 1 = mkEdge5 1 3 (by decide) := rfl
@[simp] private theorem faceW2Edge_0_2 : faceW2Edge 0 2 = mkEdge5 1 4 (by decide) := rfl
@[simp] private theorem faceW2Edge_0_3 : faceW2Edge 0 3 = mkEdge5 2 3 (by decide) := rfl
@[simp] private theorem faceW2Edge_0_4 : faceW2Edge 0 4 = mkEdge5 2 4 (by decide) := rfl
@[simp] private theorem faceW2Edge_0_5 : faceW2Edge 0 5 = mkEdge5 3 4 (by decide) := rfl

private theorem fin4_lt_cases {q₁ q₂ : Fin 4} (hlt : q₁ < q₂) :
    (q₁ = 0 ∧ q₂ = 1) ∨ (q₁ = 0 ∧ q₂ = 2) ∨ (q₁ = 0 ∧ q₂ = 3) ∨
    (q₁ = 1 ∧ q₂ = 2) ∨ (q₁ = 1 ∧ q₂ = 3) ∨ (q₁ = 2 ∧ q₂ = 3) := by
  revert q₁ q₂ hlt; decide

private theorem fin4_card2_cases {M : Finset (Fin 4)} (hM : M.card = 2) :
    M = {0, 1} ∨ M = {0, 2} ∨ M = {0, 3} ∨ M = {1, 2} ∨ M = {1, 3} ∨ M = {2, 3} := by
  revert M hM; decide

/-- Second rank-2 face `k₁ ≠ goodK0 q₁ q₂` for each ordered pair `q₁ < q₂`. -/
def secondRk2Face (q₁ q₂ : Fin 4) : Fin 5 :=
  if q₁ = 0 then
    if q₂ = 1 then 1 else if q₂ = 2 then 3 else 4
  else if q₁ = 1 then 1
  else 3

/-- Canonical `b1/b2` linear combination `(X q₁ - X q₂) * (X ma - X mb)` for each `q₁ < q₂`,
defined via membership so `simp` evaluates concrete 2-element sets instantly. -/
def pairB33 (q₁ q₂ : Fin 4) (M : Finset (Fin 4)) : K :=
  let ma := (remPair q₁ q₂).1
  let mb := (remPair q₁ q₂).2
  if (q₁ ∈ M ∧ ma ∈ M) ∨ (q₂ ∈ M ∧ mb ∈ M) then 1
  else if (q₁ ∈ M ∧ mb ∈ M) ∨ (q₂ ∈ M ∧ ma ∈ M) then -1
  else 0

theorem pairB33_eq_b2Eval {q₁ q₂ : Fin 4} (hlt : q₁ < q₂) (v : Fin 4 → K) :
    q2Eval (pairB33 q₁ q₂ {0, 1}) (pairB33 q₁ q₂ {0, 2}) (pairB33 q₁ q₂ {0, 3})
      (pairB33 q₁ q₂ {1, 2}) (pairB33 q₁ q₂ {1, 3}) (pairB33 q₁ q₂ {2, 3}) v =
      (v q₁ - v q₂) * (v (remPair q₁ q₂).1 - v (remPair q₁ q₂).2) := by
  rcases fin4_lt_cases hlt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp [q2Eval, pairB33, remPair]; ring

/-- Explicit `sqExp4` coefficients of `b1Poly` and `b2Poly` on the 6 pairs of `Fin 4`. -/
private theorem b1Poly_coeff_sqExp4_val (M : Finset (Fin 4)) (hM : M.card = 2) :
    (b1Poly : MvPolynomial (Fin 4) K).coeff (sqExp4 M) =
      if (0 ∈ M ∧ 2 ∈ M) ∨ (1 ∈ M ∧ 3 ∈ M) then 1
      else if (0 ∈ M ∧ 3 ∈ M) ∨ (1 ∈ M ∧ 2 ∈ M) then -1 else 0 := by
  have heq : (b1Poly : MvPolynomial (Fin 4) K) =
      monomial (sqExp4 {0, 2}) 1 - monomial (sqExp4 {0, 3}) 1 -
      monomial (sqExp4 {1, 2}) 1 + monomial (sqExp4 {1, 3}) 1 := by
    have hX (i j : Fin 4) (hij : i ≠ j) :
        (X i * X j : MvPolynomial (Fin 4) K) = monomial (sqExp4 {i, j}) 1 := by
      rw [X, X, monomial_mul_monomial, one_mul]
      refine congrArg (fun d ↦ monomial d (1 : K)) ?_
      ext m; simp only [Finsupp.add_apply, Finsupp.single_apply, sqExp4_apply,
        Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : m = i
      · subst h1; simp [hij, Ne.symm hij]
      · by_cases h2 : m = j
        · subst h2; simp [hij, Ne.symm hij]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    calc (b1Poly : MvPolynomial (Fin 4) K)
        = X 0 * X 2 - X 0 * X 3 - X 1 * X 2 + X 1 * X 3 := by unfold b1Poly; ring
      _ = _ := by rw [hX 0 2 (by decide), hX 0 3 (by decide), hX 1 2 (by decide), hX 1 3 (by decide)]
  rw [heq]
  have hsq_inj : ∀ A B : Finset (Fin 4), sqExp4 A = sqExp4 B ↔ A = B := fun A B ↦
    ⟨fun h ↦ by
      ext m; have hm := congrFun (congrArg DFunLike.coe h) m
      simp only [sqExp4_apply] at hm
      by_cases h1 : m ∈ A <;> by_cases h2 : m ∈ B <;> simp [h1, h2] at hm ⊢,
     fun h ↦ h ▸ rfl⟩
  have hneq (A B : Finset (Fin 4)) (h : A ≠ B) : (if A = B then (1 : K) else 0) = 0 := ite_eq_right h
  rcases fin4_card2_cases hM with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [coeff_monomial, hsq_inj,
      hneq {0, 2} {0, 1} (by decide), hneq {0, 3} {0, 1} (by decide),
      hneq {1, 2} {0, 1} (by decide), hneq {1, 3} {0, 1} (by decide),
      hneq {0, 2} {0, 3} (by decide), hneq {0, 2} {1, 2} (by decide),
      hneq {0, 2} {1, 3} (by decide), hneq {0, 2} {2, 3} (by decide),
      hneq {0, 3} {0, 2} (by decide), hneq {0, 3} {1, 2} (by decide),
      hneq {0, 3} {1, 3} (by decide), hneq {0, 3} {2, 3} (by decide),
      hneq {1, 2} {0, 2} (by decide), hneq {1, 2} {0, 3} (by decide),
      hneq {1, 2} {1, 3} (by decide), hneq {1, 2} {2, 3} (by decide),
      hneq {1, 3} {0, 2} (by decide), hneq {1, 3} {0, 3} (by decide),
      hneq {1, 3} {1, 2} (by decide), hneq {1, 3} {2, 3} (by decide)]

private theorem b2Poly_coeff_sqExp4_val (M : Finset (Fin 4)) (hM : M.card = 2) :
    (b2Poly : MvPolynomial (Fin 4) K).coeff (sqExp4 M) =
      if (0 ∈ M ∧ 1 ∈ M) ∨ (2 ∈ M ∧ 3 ∈ M) then 1
      else if (0 ∈ M ∧ 3 ∈ M) ∨ (1 ∈ M ∧ 2 ∈ M) then -1 else 0 := by
  have heq : (b2Poly : MvPolynomial (Fin 4) K) =
      monomial (sqExp4 {0, 1}) 1 - monomial (sqExp4 {0, 3}) 1 -
      monomial (sqExp4 {1, 2}) 1 + monomial (sqExp4 {2, 3}) 1 := by
    have hX (i j : Fin 4) (hij : i ≠ j) :
        (X i * X j : MvPolynomial (Fin 4) K) = monomial (sqExp4 {i, j}) 1 := by
      rw [X, X, monomial_mul_monomial, one_mul]
      refine congrArg (fun d ↦ monomial d (1 : K)) ?_
      ext m; simp only [Finsupp.add_apply, Finsupp.single_apply, sqExp4_apply,
        Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : m = i
      · subst h1; simp [hij, Ne.symm hij]
      · by_cases h2 : m = j
        · subst h2; simp [hij, Ne.symm hij]
        · simp [h1, h2, Ne.symm h1, Ne.symm h2]
    calc (b2Poly : MvPolynomial (Fin 4) K)
        = X 0 * X 1 - X 0 * X 3 - X 1 * X 2 + X 2 * X 3 := by unfold b2Poly; ring
      _ = _ := by rw [hX 0 1 (by decide), hX 0 3 (by decide), hX 1 2 (by decide), hX 2 3 (by decide)]
  rw [heq]
  have hsq_inj : ∀ A B : Finset (Fin 4), sqExp4 A = sqExp4 B ↔ A = B := fun A B ↦
    ⟨fun h ↦ by
      ext m; have hm := congrFun (congrArg DFunLike.coe h) m
      simp only [sqExp4_apply] at hm
      by_cases h1 : m ∈ A <;> by_cases h2 : m ∈ B <;> simp [h1, h2] at hm ⊢,
     fun h ↦ h ▸ rfl⟩
  have hneq (A B : Finset (Fin 4)) (h : A ≠ B) : (if A = B then (1 : K) else 0) = 0 := ite_eq_right h
  rcases fin4_card2_cases hM with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [coeff_monomial, hsq_inj,
      hneq {0, 1} {0, 2} (by decide), hneq {0, 1} {0, 3} (by decide),
      hneq {0, 1} {1, 2} (by decide), hneq {0, 1} {1, 3} (by decide),
      hneq {0, 1} {2, 3} (by decide), hneq {0, 3} {0, 1} (by decide),
      hneq {0, 3} {0, 2} (by decide), hneq {0, 3} {1, 2} (by decide),
      hneq {0, 3} {1, 3} (by decide), hneq {0, 3} {2, 3} (by decide),
      hneq {1, 2} {0, 1} (by decide), hneq {1, 2} {0, 2} (by decide),
      hneq {1, 2} {0, 3} (by decide), hneq {1, 2} {1, 3} (by decide),
      hneq {1, 2} {2, 3} (by decide), hneq {2, 3} {0, 1} (by decide),
      hneq {2, 3} {0, 2} (by decide), hneq {2, 3} {0, 3} (by decide),
      hneq {2, 3} {1, 2} (by decide), hneq {2, 3} {1, 3} (by decide)]

/-- Normalized quadratic coefficient table dividing out `λ` and powers of `c`. -/
def normCB (CB : Finset (Fin 6) → Finset (Fin 4) → K) (lam c : K) :
    Finset (Fin 6) → Finset (Fin 4) → K :=
  fun W M ↦ CB W M / (lam * c ^ (2 - M.card))

theorem paDvdFaceG_two_eq_scale (CB : Finset (Fin 6) → Finset (Fin 4) → K)
    (q₁ q₂ : Fin 4) {lam c : K} (hlam : lam ≠ 0) (hc : c ≠ 0) (k : Fin 5) :
    paDvdFaceG 2 CB q₁ q₂ c k =
      MvPolynomial.C (lam * c ^ 2) * paDvdFaceG 2 (normCB CB lam c) q₁ q₂ 1 k := by
  unfold paDvdFaceG
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  by_cases h2 : W.card + M.card = 2
  · rw [ite_eq_left h2, ite_eq_left h2]
    have hMle : M.card ≤ 2 := by omega
    have hr (m : Fin 4) : rLin q₁ q₂ c (k.succAbove m) =
        MvPolynomial.C c * rLin q₁ q₂ 1 (k.succAbove m) := by
      simp [rLin]
    have hprod : (∏ m ∈ M, rLin q₁ q₂ c (k.succAbove m)) =
        MvPolynomial.C (c ^ M.card) * ∏ m ∈ M, rLin q₁ q₂ 1 (k.succAbove m) := by
      simp only [hr, Finset.prod_mul_distrib, Finset.prod_const, map_pow]
    rw [hprod]
    have hcoeff : lam * c ^ 2 * normCB CB lam c W M = CB W M * c ^ M.card := by
      dsimp only [normCB]
      have hne : lam * c ^ (2 - M.card) ≠ 0 := mul_ne_zero hlam (pow_ne_zero _ hc)
      field_simp [hne, hc]
      have hpow : c ^ 2 = c ^ M.card * c ^ (2 - M.card) := by
        rw [← pow_add, Nat.add_sub_of_le hMle]
      rw [hpow]; ring
    have hC := congrArg (MvPolynomial.C (σ := Edge5)) hcoeff
    simp only [map_mul] at hC
    calc MvPolynomial.C (CB W M) * (∏ s ∈ W, X (faceW2Edge k s)) *
          (MvPolynomial.C (c ^ M.card) * ∏ m ∈ M, rLin q₁ q₂ 1 (k.succAbove m))
        = (MvPolynomial.C (CB W M) * MvPolynomial.C (c ^ M.card)) *
          (∏ s ∈ W, X (faceW2Edge k s)) * ∏ m ∈ M, rLin q₁ q₂ 1 (k.succAbove m) := by ring
      _ = (MvPolynomial.C lam * MvPolynomial.C (c ^ 2) * MvPolynomial.C (normCB CB lam c W M)) *
          (∏ s ∈ W, X (faceW2Edge k s)) * ∏ m ∈ M, rLin q₁ q₂ 1 (k.succAbove m) := by rw [← hC]
      _ = MvPolynomial.C (lam * c ^ 2) *
          (MvPolynomial.C (normCB CB lam c W M) * (∏ s ∈ W, X (faceW2Edge k s)) *
            ∏ m ∈ M, rLin q₁ q₂ 1 (k.succAbove m)) := by rw [map_mul]; ring
  · rw [ite_eq_right h2, ite_eq_right h2, mul_zero]

/-- Explicit expansion of `eval u (paDvdFaceG 2 CB q₁ q₂ 1 k)` into the 15 `W.card=2`, 24 `W=1,M=1`,
and 6 `M.card=2` terms. -/
theorem eval_paDvdFaceG_two_expand (CB : Finset (Fin 6) → Finset (Fin 4) → K)
    (q₁ q₂ : Fin 4) (k : Fin 5) (u : Edge5 → K) :
    eval u (paDvdFaceG 2 CB q₁ q₂ 1 k) =
      (CB {0, 1} ∅ * u (faceW2Edge k 0) * u (faceW2Edge k 1) +
       CB {0, 2} ∅ * u (faceW2Edge k 0) * u (faceW2Edge k 2) +
       CB {0, 3} ∅ * u (faceW2Edge k 0) * u (faceW2Edge k 3) +
       CB {0, 4} ∅ * u (faceW2Edge k 0) * u (faceW2Edge k 4) +
       CB {0, 5} ∅ * u (faceW2Edge k 0) * u (faceW2Edge k 5) +
       CB {1, 2} ∅ * u (faceW2Edge k 1) * u (faceW2Edge k 2) +
       CB {1, 3} ∅ * u (faceW2Edge k 1) * u (faceW2Edge k 3) +
       CB {1, 4} ∅ * u (faceW2Edge k 1) * u (faceW2Edge k 4) +
       CB {1, 5} ∅ * u (faceW2Edge k 1) * u (faceW2Edge k 5) +
       CB {2, 3} ∅ * u (faceW2Edge k 2) * u (faceW2Edge k 3) +
       CB {2, 4} ∅ * u (faceW2Edge k 2) * u (faceW2Edge k 4) +
       CB {2, 5} ∅ * u (faceW2Edge k 2) * u (faceW2Edge k 5) +
       CB {3, 4} ∅ * u (faceW2Edge k 3) * u (faceW2Edge k 4) +
       CB {3, 5} ∅ * u (faceW2Edge k 3) * u (faceW2Edge k 5) +
       CB {4, 5} ∅ * u (faceW2Edge k 4) * u (faceW2Edge k 5)) +
      (∑ s : Fin 6, ∑ m : Fin 4,
        CB {s} {m} * u (faceW2Edge k s) * eval u (rLin q₁ q₂ 1 (k.succAbove m))) +
      (CB ∅ {0, 1} * eval u (rLin q₁ q₂ 1 (k.succAbove 0)) * eval u (rLin q₁ q₂ 1 (k.succAbove 1)) +
       CB ∅ {0, 2} * eval u (rLin q₁ q₂ 1 (k.succAbove 0)) * eval u (rLin q₁ q₂ 1 (k.succAbove 2)) +
       CB ∅ {0, 3} * eval u (rLin q₁ q₂ 1 (k.succAbove 0)) * eval u (rLin q₁ q₂ 1 (k.succAbove 3)) +
       CB ∅ {1, 2} * eval u (rLin q₁ q₂ 1 (k.succAbove 1)) * eval u (rLin q₁ q₂ 1 (k.succAbove 2)) +
       CB ∅ {1, 3} * eval u (rLin q₁ q₂ 1 (k.succAbove 1)) * eval u (rLin q₁ q₂ 1 (k.succAbove 3)) +
       CB ∅ {2, 3} * eval u (rLin q₁ q₂ 1 (k.succAbove 2)) * eval u (rLin q₁ q₂ 1 (k.succAbove 3))) := by
  unfold paDvdFaceG
  rw [map_sum]
  let L2 : List (Finset (Fin 6)) :=
    [{0,1}, {0,2}, {0,3}, {0,4}, {0,5}, {1,2}, {1,3}, {1,4}, {1,5}, {2,3}, {2,4}, {2,5}, {3,4}, {3,5}, {4,5}]
  let S2 : Finset (Finset (Fin 6)) := L2.toFinset
  let S1 : Finset (Finset (Fin 6)) := Finset.univ.image (fun s : Fin 6 ↦ ({s} : Finset (Fin 6)))
  let S0 : Finset (Finset (Fin 6)) := {∅}
  have hsub : S2 ∪ S1 ∪ S0 ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · have hd1 : Disjoint S2 S1 := by decide
    have hd2 : Disjoint (S2 ∪ S1) S0 := by decide
    rw [Finset.sum_union hd2, Finset.sum_union hd1]
    have hpart2 : (∑ W ∈ S2, eval u (∑ M : Finset (Fin 4), if W.card + M.card = 2 then
        MvPolynomial.C (CB W M) * (∏ s ∈ W, X (faceW2Edge k s)) *
          ∏ m ∈ M, rLin q₁ q₂ 1 (k.succAbove m) else 0)) =
        (CB {0, 1} ∅ * u (faceW2Edge k 0) * u (faceW2Edge k 1) +
         CB {0, 2} ∅ * u (faceW2Edge k 0) * u (faceW2Edge k 2) +
         CB {0, 3} ∅ * u (faceW2Edge k 0) * u (faceW2Edge k 3) +
         CB {0, 4} ∅ * u (faceW2Edge k 0) * u (faceW2Edge k 4) +
         CB {0, 5} ∅ * u (faceW2Edge k 0) * u (faceW2Edge k 5) +
         CB {1, 2} ∅ * u (faceW2Edge k 1) * u (faceW2Edge k 2) +
         CB {1, 3} ∅ * u (faceW2Edge k 1) * u (faceW2Edge k 3) +
         CB {1, 4} ∅ * u (faceW2Edge k 1) * u (faceW2Edge k 4) +
         CB {1, 5} ∅ * u (faceW2Edge k 1) * u (faceW2Edge k 5) +
         CB {2, 3} ∅ * u (faceW2Edge k 2) * u (faceW2Edge k 3) +
         CB {2, 4} ∅ * u (faceW2Edge k 2) * u (faceW2Edge k 4) +
         CB {2, 5} ∅ * u (faceW2Edge k 2) * u (faceW2Edge k 5) +
         CB {3, 4} ∅ * u (faceW2Edge k 3) * u (faceW2Edge k 4) +
         CB {3, 5} ∅ * u (faceW2Edge k 3) * u (faceW2Edge k 5) +
         CB {4, 5} ∅ * u (faceW2Edge k 4) * u (faceW2Edge k 5)) := by
      have hterm2 (W : Finset (Fin 6)) (hW : W.card = 2) :
          eval u (∑ M : Finset (Fin 4), if W.card + M.card = 2 then
            MvPolynomial.C (CB W M) * (∏ s ∈ W, X (faceW2Edge k s)) *
              ∏ m ∈ M, rLin q₁ q₂ 1 (k.succAbove m) else 0) =
          CB W ∅ * ∏ s ∈ W, u (faceW2Edge k s) := by
        rw [map_sum, Finset.sum_eq_single (∅ : Finset (Fin 4))]
        · simp [hW, map_mul, eval_C, map_prod, eval_X]
        · intro M _ hM
          have hpos : 0 < M.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hM)
          rw [ite_eq_right (by omega), map_zero]
        · intro h; exact absurd (Finset.mem_univ ∅) h
      have hWcard : ∀ W ∈ S2, W.card = 2 := by decide
      rw [Finset.sum_congr rfl fun W hW ↦ hterm2 W (hWcard W hW)]
      have hnodup : L2.Nodup := by decide
      rw [show S2 = L2.toFinset from rfl, List.sum_toFinset _ hnodup]
      simp only [L2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Finset.prod_pair (show (0 : Fin 6) ≠ 1 by decide), Finset.prod_pair (show (0 : Fin 6) ≠ 2 by decide),
        Finset.prod_pair (show (0 : Fin 6) ≠ 3 by decide), Finset.prod_pair (show (0 : Fin 6) ≠ 4 by decide),
        Finset.prod_pair (show (0 : Fin 6) ≠ 5 by decide), Finset.prod_pair (show (1 : Fin 6) ≠ 2 by decide),
        Finset.prod_pair (show (1 : Fin 6) ≠ 3 by decide), Finset.prod_pair (show (1 : Fin 6) ≠ 4 by decide),
        Finset.prod_pair (show (1 : Fin 6) ≠ 5 by decide), Finset.prod_pair (show (2 : Fin 6) ≠ 3 by decide),
        Finset.prod_pair (show (2 : Fin 6) ≠ 4 by decide), Finset.prod_pair (show (2 : Fin 6) ≠ 5 by decide),
        Finset.prod_pair (show (3 : Fin 6) ≠ 4 by decide), Finset.prod_pair (show (3 : Fin 6) ≠ 5 by decide),
        Finset.prod_pair (show (4 : Fin 6) ≠ 5 by decide)]
      ring
    have hpart1 : (∑ W ∈ S1, eval u (∑ M : Finset (Fin 4), if W.card + M.card = 2 then
        MvPolynomial.C (CB W M) * (∏ s ∈ W, X (faceW2Edge k s)) *
          ∏ m ∈ M, rLin q₁ q₂ 1 (k.succAbove m) else 0)) =
        ∑ s : Fin 6, ∑ m : Fin 4,
          CB {s} {m} * u (faceW2Edge k s) * eval u (rLin q₁ q₂ 1 (k.succAbove m)) := by
      dsimp only [S1]
      rw [Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [map_sum]
      let M1 : Finset (Finset (Fin 4)) := Finset.univ.image (fun m : Fin 4 ↦ ({m} : Finset (Fin 4)))
      have hMsub : M1 ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hMsub]
      · dsimp only [M1]
        rw [Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp [map_mul, eval_C, eval_X]
      · intro M _ hnot
        by_cases h1 : M.card = 1
        · obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp h1
          exact absurd (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩) hnot
        · rw [ite_eq_right (by simp; omega), map_zero]
    have hpart0 : (∑ W ∈ S0, eval u (∑ M : Finset (Fin 4), if W.card + M.card = 2 then
        MvPolynomial.C (CB W M) * (∏ s ∈ W, X (faceW2Edge k s)) *
          ∏ m ∈ M, rLin q₁ q₂ 1 (k.succAbove m) else 0)) =
        (CB ∅ {0, 1} * eval u (rLin q₁ q₂ 1 (k.succAbove 0)) * eval u (rLin q₁ q₂ 1 (k.succAbove 1)) +
         CB ∅ {0, 2} * eval u (rLin q₁ q₂ 1 (k.succAbove 0)) * eval u (rLin q₁ q₂ 1 (k.succAbove 2)) +
         CB ∅ {0, 3} * eval u (rLin q₁ q₂ 1 (k.succAbove 0)) * eval u (rLin q₁ q₂ 1 (k.succAbove 3)) +
         CB ∅ {1, 2} * eval u (rLin q₁ q₂ 1 (k.succAbove 1)) * eval u (rLin q₁ q₂ 1 (k.succAbove 2)) +
         CB ∅ {1, 3} * eval u (rLin q₁ q₂ 1 (k.succAbove 1)) * eval u (rLin q₁ q₂ 1 (k.succAbove 3)) +
         CB ∅ {2, 3} * eval u (rLin q₁ q₂ 1 (k.succAbove 2)) * eval u (rLin q₁ q₂ 1 (k.succAbove 3))) := by
      dsimp only [S0]; rw [Finset.sum_singleton, map_sum]
      let LM2 : List (Finset (Fin 4)) := [{0,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3}]
      let M2 : Finset (Finset (Fin 4)) := LM2.toFinset
      have hMsub : M2 ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hMsub]
      · have hnodup : LM2.Nodup := by decide
        rw [show M2 = LM2.toFinset from rfl, List.sum_toFinset _ hnodup]
        simp only [LM2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          Finset.card_empty, zero_add,
          show ({0,1} : Finset (Fin 4)).card = 2 by decide, show ({0,2} : Finset (Fin 4)).card = 2 by decide,
          show ({0,3} : Finset (Fin 4)).card = 2 by decide, show ({1,2} : Finset (Fin 4)).card = 2 by decide,
          show ({1,3} : Finset (Fin 4)).card = 2 by decide, show ({2,3} : Finset (Fin 4)).card = 2 by decide,
          ↓reduceIte, Finset.prod_empty, mul_one, map_mul, eval_C,
          Finset.prod_pair (show (0 : Fin 4) ≠ 1 by decide), Finset.prod_pair (show (0 : Fin 4) ≠ 2 by decide),
          Finset.prod_pair (show (0 : Fin 4) ≠ 3 by decide), Finset.prod_pair (show (1 : Fin 4) ≠ 2 by decide),
          Finset.prod_pair (show (1 : Fin 4) ≠ 3 by decide), Finset.prod_pair (show (2 : Fin 4) ≠ 3 by decide)]
        ring
      · intro M _ hnot
        by_cases h2 : M.card = 2
        · exfalso; apply hnot; revert M h2; decide
        · rw [ite_eq_right (by simp; omega), map_zero]
    rw [hpart2, hpart1, hpart0]
  · intro W _ hnot
    have hgt : 2 < W.card := by
      by_contra hle; push Not at hle
      have hmem : W ∈ S2 ∪ S1 ∪ S0 := by revert W hle; decide
      exact hnot hmem
    rw [map_sum]; refine Finset.sum_eq_zero fun M _ ↦ ?_
    rw [ite_eq_right (by omega), map_zero]

/-- Fast expansion of `eval u (paDvdFaceG 2 N q₁ q₂ 1 k)` when `N` is factored into `(hq, hr)`
(`N {s} {ma} = hq s`, `N {s} {mb} = -hq s`, `N {s} {q₁} = hr s`, `N {s} {q₂} = -hr s`, `hq s * hr s = 0`,
`N {s, t} ∅ = hq s * hr t + hq t * hr s`, `N ∅ M = pairB33 q₁ q₂ M`): equals the factored product minus
the 6 diagonal `hq s * hr s * u (f s)^2` terms (which vanish!). -/
theorem eval_paDvdFaceG_two_of_fac {q₁ q₂ : Fin 4} (hlt : q₁ < q₂)
    {N : Finset (Fin 6) → Finset (Fin 4) → K}
    (hN33 : ∀ M : Finset (Fin 4), M.card = 2 → N ∅ M = pairB33 q₁ q₂ M)
    {hq hr : Fin 6 → K}
    (h23 : ∀ s : Fin 6, N {s} {(remPair q₁ q₂).1} = hq s ∧ N {s} {(remPair q₁ q₂).2} = -hq s ∧
      N {s} {q₁} = hr s ∧ N {s} {q₂} = -hr s ∧ hq s * hr s = 0)
    (h22 : ∀ s t : Fin 6, s < t → N {s, t} ∅ = hq s * hr t + hq t * hr s)
    (k : Fin 5) (u : Edge5 → K) :
    eval u (paDvdFaceG 2 N q₁ q₂ 1 k) =
      (eval u (rLin q₁ q₂ 1 (k.succAbove q₁)) - eval u (rLin q₁ q₂ 1 (k.succAbove q₂)) +
        ∑ s : Fin 6, hq s * u (faceW2Edge k s)) *
      (eval u (rLin q₁ q₂ 1 (k.succAbove (remPair q₁ q₂).1)) -
        eval u (rLin q₁ q₂ 1 (k.succAbove (remPair q₁ q₂).2)) +
        ∑ s : Fin 6, hr s * u (faceW2Edge k s)) := by
  rw [eval_paDvdFaceG_two_expand]
  have hN01 := hN33 {0, 1} (by decide); have hN02 := hN33 {0, 2} (by decide)
  have hN03 := hN33 {0, 3} (by decide); have hN12 := hN33 {1, 2} (by decide)
  have hN13 := hN33 {1, 3} (by decide); have hN23 := hN33 {2, 3} (by decide)
  rw [hN01, hN02, hN03, hN12, hN13, hN23]
  rw [h22 0 1 (by decide), h22 0 2 (by decide), h22 0 3 (by decide), h22 0 4 (by decide),
    h22 0 5 (by decide), h22 1 2 (by decide), h22 1 3 (by decide), h22 1 4 (by decide),
    h22 1 5 (by decide), h22 2 3 (by decide), h22 2 4 (by decide), h22 2 5 (by decide),
    h22 3 4 (by decide), h22 3 5 (by decide), h22 4 5 (by decide)]
  have hs0 := (h23 0).2.2.2.2; have hs1 := (h23 1).2.2.2.2; have hs2 := (h23 2).2.2.2.2
  have hs3 := (h23 3).2.2.2.2; have hs4 := (h23 4).2.2.2.2; have hs5 := (h23 5).2.2.2.2
  rcases fin4_lt_cases hlt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp only [Fin.sum_univ_six, Fin.sum_univ_four, remPair, pairB33,
      Finset.mem_insert, Finset.mem_singleton, or_false, or_true,
      show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide,
      show (1 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
      show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 3 by decide,
      show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide,
      and_self, and_false, false_and, ↓reduceIte] at h23 ⊢
      simp only [(h23 _).1, (h23 _).2.1, (h23 _).2.2.1, (h23 _).2.2.2.1]
      linear_combination -(u (faceW2Edge k 0) ^ 2 * hs0 + u (faceW2Edge k 1) ^ 2 * hs1 +
        u (faceW2Edge k 2) ^ 2 * hs2 + u (faceW2Edge k 3) ^ 2 * hs3 +
        u (faceW2Edge k 4) ^ 2 * hs4 + u (faceW2Edge k 5) ^ 2 * hs5)

set_option maxHeartbeats 800000 in
/-- **Obstruction 1 (`pa_dvd_B2_no_prop`)**:
When `CB` has `CB ∅ M = lam * pairB33 q₁ q₂ M` (`lam ≠ 0`, `c ≠ 0`), `paDvdFaceG 2 CB q₁ q₂ c k`
CANNOT be a scalar multiple of `paDvdFaceG 2 CB q₁ q₂ c (goodK0 q₁ q₂)` for all `k : Fin 5`! -/
theorem pa_dvd_B2_no_prop {q₁ q₂ : Fin 4} (hlt : q₁ < q₂) {lam c : K} (hlam : lam ≠ 0) (hc : c ≠ 0)
    {CB : Finset (Fin 6) → Finset (Fin 4) → K}
    (hCB33 : ∀ M : Finset (Fin 4), M.card = 2 → CB ∅ M = lam * pairB33 q₁ q₂ M)
    (l : Fin 5 → K)
    (hprop : ∀ k : Fin 5, paDvdFaceG 2 CB q₁ q₂ c k =
      MvPolynomial.C (l k) * paDvdFaceG 2 CB q₁ q₂ c (goodK0 q₁ q₂)) :
    False := by
  let N := normCB CB lam c
  have hN33 (M : Finset (Fin 4)) (hM : M.card = 2) : N ∅ M = pairB33 q₁ q₂ M := by
    simp only [N, normCB, hM, Nat.sub_self, pow_zero, mul_one, hCB33 M hM, mul_div_cancel_left₀ _ hlam]
  have hN01 := hN33 {0, 1} (by decide); have hN02 := hN33 {0, 2} (by decide)
  have hN03 := hN33 {0, 3} (by decide); have hN12 := hN33 {1, 2} (by decide)
  have hN13 := hN33 {1, 3} (by decide); have hN23 := hN33 {2, 3} (by decide)
  have hpropN (k : Fin 5) : paDvdFaceG 2 N q₁ q₂ 1 k =
      MvPolynomial.C (l k) * paDvdFaceG 2 N q₁ q₂ 1 (goodK0 q₁ q₂) := by
    have h := hprop k
    rw [paDvdFaceG_two_eq_scale CB q₁ q₂ hlam hc k,
        paDvdFaceG_two_eq_scale CB q₁ q₂ hlam hc (goodK0 q₁ q₂)] at h
    have hfac : MvPolynomial.C (lam * c ^ 2) *
        (paDvdFaceG 2 N q₁ q₂ 1 k - MvPolynomial.C (l k) * paDvdFaceG 2 N q₁ q₂ 1 (goodK0 q₁ q₂)) = 0 := by
      linear_combination h
    have hCne : (MvPolynomial.C (lam * c ^ 2) : MvPolynomial Edge5 K) ≠ 0 := by
      intro h0; exact mul_ne_zero hlam (pow_ne_zero 2 hc) (MvPolynomial.C_injective Edge5 K (by simpa using h0))
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hCne)
  have hev (k : Fin 5) (v : Fin 4 → K) :
      eval (starVec (goodK0 q₁ q₂) v) (paDvdFaceG 2 N q₁ q₂ 1 k) =
        l k * eval (starVec (goodK0 q₁ q₂) v) (paDvdFaceG 2 N q₁ q₂ 1 (goodK0 q₁ q₂)) := by
    have h := congrArg (MvPolynomial.eval (starVec (goodK0 q₁ q₂) v)) (hpropN k)
    simpa [map_mul, eval_C] using h
  have hl_ne (k₁ : Fin 5) (v : Fin 4 → K)
      (h1 : eval (starVec k₁ v) (paDvdFaceG 2 N q₁ q₂ 1 k₁) ≠ 0) : l k₁ ≠ 0 := by
    intro h0
    have h := congrArg (MvPolynomial.eval (starVec k₁ v)) (hpropN k₁)
    rw [h0, map_zero, zero_mul, map_zero] at h
    exact h1 h
  rcases fin4_lt_cases hlt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- (0, 1): k0 = 0, k1 = 1
    have h1_0010 := hev 1 ![0, 0, 1, 0]; have h1_1010 := hev 1 ![1, 0, 1, 0]
    have h1_1000 := hev 1 ![1, 0, 0, 0]; have h3_0100 := hev 3 ![0, 1, 0, 0]
    simp only [eval_paDvdFaceG_two_expand, hN01, hN02, hN03, hN12, hN13, hN23, pairB33, remPair,
      goodK0, rLin, Fin.sum_univ_six, Fin.sum_univ_four, map_mul, map_sub, eval_C, eval_X,
      starVec, edge5Of, faceW2Edge_1_0, faceW2Edge_1_1, faceW2Edge_1_2, faceW2Edge_1_3, faceW2Edge_1_4, faceW2Edge_1_5, faceW2Edge_3_0, faceW2Edge_3_1, faceW2Edge_3_2, faceW2Edge_3_3, faceW2Edge_3_4, faceW2Edge_3_5, mkEdge5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Finset.mem_insert, Finset.mem_singleton] at h1_0010 h1_1010 h1_1000 h3_0100
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, mkEdge5] at h1_0010 h1_1010 h1_1000 h3_0100
    have hl1 : l 1 = 0 := by linear_combination h1_0010 - (h1_1010 - h1_0010) - h3_0100
    exact hl_ne 1 ![0, 1, 0, 1] (by
      simp only [eval_paDvdFaceG_two_expand, hN01, hN02, hN03, hN12, hN13, hN23, pairB33, remPair, rLin,
        Fin.sum_univ_six, Fin.sum_univ_four, map_mul, map_sub, eval_C, eval_X,
        starVec, edge5Of, faceW2Edge_1_0, faceW2Edge_1_1, faceW2Edge_1_2, faceW2Edge_1_3, faceW2Edge_1_4, faceW2Edge_1_5, mkEdge5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Finset.mem_insert, Finset.mem_singleton]
      simp) hl1
  · -- (0, 2): k0 = 0, k1 = 3
    have h3_0110 := hev 3 ![0, 1, 1, 0]; have h3_0100 := hev 3 ![0, 1, 0, 0]; have h3_0010 := hev 3 ![0, 0, 1, 0]
    have h1_1010 := hev 1 ![1, 0, 1, 0]; have h1_1000 := hev 1 ![1, 0, 0, 0]; have h1_0010 := hev 1 ![0, 0, 1, 0]
    simp only [eval_paDvdFaceG_two_expand, hN01, hN02, hN03, hN12, hN13, hN23, pairB33, remPair,
      goodK0, rLin, Fin.sum_univ_six, Fin.sum_univ_four, map_mul, map_sub, eval_C, eval_X,
      starVec, edge5Of, faceW2Edge_1_0, faceW2Edge_1_1, faceW2Edge_1_2, faceW2Edge_1_3, faceW2Edge_1_4, faceW2Edge_1_5, faceW2Edge_3_0, faceW2Edge_3_1, faceW2Edge_3_2, faceW2Edge_3_3, faceW2Edge_3_4, faceW2Edge_3_5, mkEdge5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Finset.mem_insert, Finset.mem_singleton] at h3_0110 h3_0100 h3_0010 h1_1010 h1_1000 h1_0010
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, mkEdge5] at h3_0110 h3_0100 h3_0010 h1_1010 h1_1000 h1_0010
    have hl3 : l 3 = 0 := by linear_combination (h3_0110 - h3_0100) + (h1_1010 - h1_0010)
    exact hl_ne 3 ![0, 1, 1, 0] (by
      simp only [eval_paDvdFaceG_two_expand, hN01, hN02, hN03, hN12, hN13, hN23, pairB33, remPair, rLin,
        Fin.sum_univ_six, Fin.sum_univ_four, map_mul, map_sub, eval_C, eval_X,
        starVec, edge5Of, faceW2Edge_3_0, faceW2Edge_3_1, faceW2Edge_3_2, faceW2Edge_3_3, faceW2Edge_3_4, faceW2Edge_3_5, mkEdge5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Finset.mem_insert, Finset.mem_singleton]
      simp) hl3
  · -- (0, 3): k0 = 0, k1 = 4
    have h4_0011 := hev 4 ![0, 0, 1, 1]; have h4_0010 := hev 4 ![0, 0, 1, 0]; have h4_0001 := hev 4 ![0, 0, 0, 1]
    have h1_1001 := hev 1 ![1, 0, 0, 1]; have h1_1000 := hev 1 ![1, 0, 0, 0]; have h1_0001 := hev 1 ![0, 0, 0, 1]
    simp only [eval_paDvdFaceG_two_expand, hN01, hN02, hN03, hN12, hN13, hN23, pairB33, remPair,
      goodK0, rLin, Fin.sum_univ_six, Fin.sum_univ_four, map_mul, map_sub, eval_C, eval_X,
      starVec, edge5Of, faceW2Edge_1_0, faceW2Edge_1_1, faceW2Edge_1_2, faceW2Edge_1_3, faceW2Edge_1_4, faceW2Edge_1_5, faceW2Edge_4_0, faceW2Edge_4_1, faceW2Edge_4_2, faceW2Edge_4_3, faceW2Edge_4_4, faceW2Edge_4_5, mkEdge5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Finset.mem_insert, Finset.mem_singleton] at h4_0011 h4_0010 h4_0001 h1_1001 h1_1000 h1_0001
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, mkEdge5] at h4_0011 h4_0010 h4_0001 h1_1001 h1_1000 h1_0001
    have hl4 : l 4 = 0 := by linear_combination -(h4_0011 - h4_0010) - (h1_1001 - h1_0001)
    exact hl_ne 4 ![0, 0, 1, 1] (by
      simp only [eval_paDvdFaceG_two_expand, hN01, hN02, hN03, hN12, hN13, hN23, pairB33, remPair, rLin,
        Fin.sum_univ_six, Fin.sum_univ_four, map_mul, map_sub, eval_C, eval_X,
        starVec, edge5Of, faceW2Edge_4_0, faceW2Edge_4_1, faceW2Edge_4_2, faceW2Edge_4_3, faceW2Edge_4_4, faceW2Edge_4_5, mkEdge5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Finset.mem_insert, Finset.mem_singleton]
      simp) hl4
  · -- (1, 2): k0 = 2, k1 = 1
    have h1_1000 := hev 1 ![1, 0, 0, 0]; have h1_0100 := hev 1 ![0, 1, 0, 0]
    have h1_1100 := hev 1 ![1, 1, 0, 0]; have h0_0100 := hev 0 ![0, 1, 0, 0]
    simp only [eval_paDvdFaceG_two_expand, hN01, hN02, hN03, hN12, hN13, hN23, pairB33, remPair,
      goodK0, rLin, Fin.sum_univ_six, Fin.sum_univ_four, map_mul, map_sub, eval_C, eval_X,
      starVec, edge5Of, faceW2Edge_0_0, faceW2Edge_0_1, faceW2Edge_0_2, faceW2Edge_0_3, faceW2Edge_0_4, faceW2Edge_0_5, faceW2Edge_1_0, faceW2Edge_1_1, faceW2Edge_1_2, faceW2Edge_1_3, faceW2Edge_1_4, faceW2Edge_1_5, mkEdge5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Finset.mem_insert, Finset.mem_singleton] at h1_1000 h1_0100 h1_1100 h0_0100
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, mkEdge5] at h1_1000 h1_0100 h1_1100 h0_0100
    have hl1 : l 1 = 0 := by linear_combination -h1_1000 - (h1_1100 - h1_1000) + h0_0100
    exact hl_ne 1 ![0, 0, 1, 1] (by
      simp only [eval_paDvdFaceG_two_expand, hN01, hN02, hN03, hN12, hN13, hN23, pairB33, remPair, rLin,
        Fin.sum_univ_six, Fin.sum_univ_four, map_mul, map_sub, eval_C, eval_X,
        starVec, edge5Of, faceW2Edge_1_0, faceW2Edge_1_1, faceW2Edge_1_2, faceW2Edge_1_3, faceW2Edge_1_4, faceW2Edge_1_5, mkEdge5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Finset.mem_insert, Finset.mem_singleton]
      simp) hl1
  · -- (1, 3): k0 = 4, k1 = 1
    have h1_0110 := hev 1 ![0, 1, 1, 0]; have h1_0100 := hev 1 ![0, 1, 0, 0]; have h1_0010 := hev 1 ![0, 0, 1, 0]
    have h3_0101 := hev 3 ![0, 1, 0, 1]; have h3_0100 := hev 3 ![0, 1, 0, 0]; have h3_0001 := hev 3 ![0, 0, 0, 1]
    simp only [eval_paDvdFaceG_two_expand, hN01, hN02, hN03, hN12, hN13, hN23, pairB33, remPair,
      goodK0, rLin, Fin.sum_univ_six, Fin.sum_univ_four, map_mul, map_sub, eval_C, eval_X,
      starVec, edge5Of, faceW2Edge_1_0, faceW2Edge_1_1, faceW2Edge_1_2, faceW2Edge_1_3, faceW2Edge_1_4, faceW2Edge_1_5, faceW2Edge_3_0, faceW2Edge_3_1, faceW2Edge_3_2, faceW2Edge_3_3, faceW2Edge_3_4, faceW2Edge_3_5, mkEdge5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Finset.mem_insert, Finset.mem_singleton] at h1_0110 h1_0100 h1_0010 h3_0101 h3_0100 h3_0001
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, mkEdge5] at h1_0110 h1_0100 h1_0010 h3_0101 h3_0100 h3_0001
    have hl1 : l 1 = 0 := by linear_combination (h1_0110 - h1_0010) + (h3_0101 - h3_0100)
    exact hl_ne 1 ![0, 0, 1, 1] (by
      simp only [eval_paDvdFaceG_two_expand, hN01, hN02, hN03, hN12, hN13, hN23, pairB33, remPair, rLin,
        Fin.sum_univ_six, Fin.sum_univ_four, map_mul, map_sub, eval_C, eval_X,
        starVec, edge5Of, faceW2Edge_1_0, faceW2Edge_1_1, faceW2Edge_1_2, faceW2Edge_1_3, faceW2Edge_1_4, faceW2Edge_1_5, mkEdge5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Finset.mem_insert, Finset.mem_singleton]
      simp) hl1
  · -- (2, 3): k0 = 4, k1 = 3
    have h3_0100 := hev 3 ![0, 1, 0, 0]; have h3_0001 := hev 3 ![0, 0, 0, 1]
    have h3_0101 := hev 3 ![0, 1, 0, 1]; have h0_0010 := hev 0 ![0, 0, 1, 0]
    simp only [eval_paDvdFaceG_two_expand, hN01, hN02, hN03, hN12, hN13, hN23, pairB33, remPair,
      goodK0, rLin, Fin.sum_univ_six, Fin.sum_univ_four, map_mul, map_sub, eval_C, eval_X,
      starVec, edge5Of, faceW2Edge_0_0, faceW2Edge_0_1, faceW2Edge_0_2, faceW2Edge_0_3, faceW2Edge_0_4, faceW2Edge_0_5, faceW2Edge_3_0, faceW2Edge_3_1, faceW2Edge_3_2, faceW2Edge_3_3, faceW2Edge_3_4, faceW2Edge_3_5, mkEdge5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Finset.mem_insert, Finset.mem_singleton] at h3_0100 h3_0001 h3_0101 h0_0010
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, mkEdge5] at h3_0100 h3_0001 h3_0101 h0_0010
    have hl3 : l 3 = 0 := by linear_combination -h3_0101 - h0_0010 - 2 * h3_0100
    exact hl_ne 3 ![0, 1, 0, 1] (by
      simp only [eval_paDvdFaceG_two_expand, hN01, hN02, hN03, hN12, hN13, hN23, pairB33, remPair, rLin,
        Fin.sum_univ_six, Fin.sum_univ_four, map_mul, map_sub, eval_C, eval_X,
        starVec, edge5Of, faceW2Edge_3_0, faceW2Edge_3_1, faceW2Edge_3_2, faceW2Edge_3_3, faceW2Edge_3_4, faceW2Edge_3_5, mkEdge5, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Finset.mem_insert, Finset.mem_singleton]
      simp) hl3

/-- Helper: Exact additivity of `totalDegree` for nonzero multivariate polynomials over a field. -/
private theorem totalDegree_mul_eq_add {σ : Type*} [DecidableEq σ]
    {a b : MvPolynomial σ K} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b).totalDegree = a.totalDegree + b.totalDegree := by
  refine le_antisymm (MvPolynomial.totalDegree_mul a b) ?_
  let da := a.totalDegree
  let db := b.totalDegree
  have htop_ne (p : MvPolynomial σ K) (hp : p ≠ 0) :
      MvPolynomial.homogeneousComponent p.totalDegree p ≠ 0 := by
    obtain ⟨d, hd, hmax⟩ := Finset.exists_mem_eq_sup' (MvPolynomial.support_nonempty.mpr hp)
      (fun d : σ →₀ ℕ ↦ d.sum fun _ n ↦ n)
    have hds : d.sum (fun _ n ↦ n) = p.totalDegree :=
      le_antisymm (MvPolynomial.le_totalDegree hd)
        (Finset.sup_le fun e he ↦ by rw [← hmax]; exact Finset.le_sup' (fun x : σ →₀ ℕ ↦ x.sum fun _ n ↦ n) he)
    intro h0
    have hc := congrArg (fun q : MvPolynomial σ K ↦ q.coeff d) h0
    rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero] at hc
    have hdeg : d.degree = p.totalDegree := by
      change ∑ i ∈ d.support, d i = p.totalDegree; simpa [Finsupp.sum] using hds
    rw [ite_eq_left hdeg] at hc
    exact MvPolynomial.mem_support_iff.mp hd hc
  have hprod_ne : MvPolynomial.homogeneousComponent da a * MvPolynomial.homogeneousComponent db b ≠ 0 :=
    mul_ne_zero (htop_ne a ha) (htop_ne b hb)
  have hex_e : ∃ e : σ →₀ ℕ,
      (MvPolynomial.homogeneousComponent da a * MvPolynomial.homogeneousComponent db b).coeff e ≠ 0 := by
    by_contra hall; push Not at hall
    exact hprod_ne (by ext e; rw [AddMonoidAlgebra.coeff_zero]; exact hall e)
  obtain ⟨e, he⟩ := hex_e
  have he_deg : Finsupp.weight (1 : σ → ℕ) e = da + db :=
    ((MvPolynomial.homogeneousComponent_isHomogeneous da a).mul
      (MvPolynomial.homogeneousComponent_isHomogeneous db b)) he
  have heq : (MvPolynomial.homogeneousComponent da a * MvPolynomial.homogeneousComponent db b).coeff e =
      (a * b).coeff e := by
    rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    by_cases hax : a.coeff x.1 = 0
    · simp [MvPolynomial.coeff_homogeneousComponent, hax]
    · by_cases hbx : b.coeff x.2 = 0
      · simp [MvPolynomial.coeff_homogeneousComponent, hbx]
      · have hle1 : Finsupp.weight (1 : σ → ℕ) x.1 ≤ da := by
          simpa [Finsupp.weight_apply, Finsupp.sum] using
            MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hax)
        have hle2 : Finsupp.weight (1 : σ → ℕ) x.2 ≤ db := by
          simpa [Finsupp.weight_apply, Finsupp.sum] using
            MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hbx)
        have hadd : Finsupp.weight (1 : σ → ℕ) x.1 + Finsupp.weight (1 : σ → ℕ) x.2 = da + db := by
          rw [← map_add, Finset.mem_antidiagonal.mp hx, he_deg]
        have hd1 : x.1.degree = da := by
          have : Finsupp.weight (1 : σ → ℕ) x.1 = da := by omega
          rw [← this]; simp [Finsupp.degree, Finsupp.weight_apply, Finsupp.sum]; rfl
        have hd2 : x.2.degree = db := by
          have : Finsupp.weight (1 : σ → ℕ) x.2 = db := by omega
          rw [← this]; simp [Finsupp.degree, Finsupp.weight_apply, Finsupp.sum]; rfl
        simp only [MvPolynomial.coeff_homogeneousComponent, hd1, hd2, ↓reduceIte]
  rw [heq] at he
  have hle := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr he)
  have hsum : e.sum (fun _ n ↦ n) = da + db := by simpa [Finsupp.weight_apply, Finsupp.sum] using he_deg
  omega

/-- Helper: If two homogeneous degree-2 polynomials `A, B ∈ MvPolynomial (Fin 4) K` are coprime
and `A * B' = A' * B` with `A', B'` homogeneous of degree 2, then `∃ μ : K, A' = C μ * A`. -/
private theorem exists_const_mul_of_coprime_cross {A B A' B' : MvPolynomial (Fin 4) K}
    (hA_ne : A ≠ 0) (hA_hom : A.IsHomogeneous 2) (hA'_hom : A'.IsHomogeneous 2)
    (hcop : ∀ f g : MvPolynomial (Fin 4) K, f * B = g * A → A ∣ f)
    (hcross : A * B' = A' * B) :
    ∃ μ : K, A' = MvPolynomial.C μ * A := by
  obtain ⟨Q, hQ⟩ := hcop A' B' (by rw [← hcross, mul_comm])
  rw [mul_comm] at hQ
  have hQ0 : Q.IsHomogeneous 0 :=
    isHomogeneous_left_of_mul (k := 0) (m := 2) hA_ne hA_hom (by simpa [hQ] using hA'_hom)
  refine ⟨Q.coeff 0, ?_⟩
  have hQC : Q = MvPolynomial.C (Q.coeff 0) := by
    ext d
    by_cases hd : d = 0
    · subst hd; simp [coeff_C]
    · have h0 : Q.coeff d = 0 := by
        by_contra hne
        have hw := hQ0 hne
        simp only [Finsupp.weight_apply, Finsupp.sum] at hw
        apply hd; ext i
        have hle : d i ≤ ∑ j ∈ d.support, d j := by
          by_cases hi : i ∈ d.support
          · exact Finset.single_le_sum (f := fun j ↦ d j) (fun _ _ ↦ Nat.zero_le _) hi
          · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
        have hsum0 : ∑ j ∈ d.support, d j = 0 := by simpa using hw
        simp; omega
      rw [h0, coeff_C, ite_eq_right (Ne.symm hd)]
  conv_lhs => rw [hQ, hQC]

/-- Helper: Any nonzero homogeneous degree-1 polynomial in `MvPolynomial σ K` is irreducible. -/
private theorem irreducible_of_isHomogeneous_one {σ : Type*} [DecidableEq σ]
    {L : MvPolynomial σ K} (hL_ne : L ≠ 0) (hL : L.IsHomogeneous 1) :
    Irreducible L := by
  have hLdeg : L.totalDegree = 1 := hL.totalDegree hL_ne
  have hnot_unit : ¬ IsUnit L := by
    intro hu
    obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
    have hv0 : v ≠ 0 := fun h ↦ one_ne_zero (α := MvPolynomial σ K) (by simpa [h] using hv.symm)
    have hadd := totalDegree_mul_eq_add hL_ne hv0
    have h1d : (1 : MvPolynomial σ K).totalDegree = 0 := by rw [← map_one (MvPolynomial.C (σ := σ))]; exact MvPolynomial.totalDegree_C 1
    rw [hv, h1d, hLdeg] at hadd
    omega
  refine ⟨hnot_unit, fun a b hab ↦ ?_⟩
  have ha0 : a ≠ 0 := fun h ↦ hL_ne (by rw [hab, h, zero_mul])
  have hb0 : b ≠ 0 := fun h ↦ hL_ne (by rw [hab, h, mul_zero])
  have hadd := totalDegree_mul_eq_add ha0 hb0
  rw [← hab, hLdeg] at hadd
  have h0 : a.totalDegree = 0 ∨ b.totalDegree = 0 := by omega
  rcases h0 with ha | hb
  · left
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ha
    have hc : a.coeff 0 ≠ 0 := fun h ↦ ha0 (by rw [hC, h, map_zero])
    exact isUnit_iff_exists_inv.mpr ⟨MvPolynomial.C (a.coeff 0)⁻¹, by
      conv_lhs => arg 1; rw [hC]
      rw [← map_mul, mul_inv_cancel₀ hc, map_one]⟩
  · right
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hb
    have hc : b.coeff 0 ≠ 0 := fun h ↦ hb0 (by rw [hC, h, map_zero])
    exact isUnit_iff_exists_inv.mpr ⟨MvPolynomial.C (b.coeff 0)⁻¹, by
      conv_lhs => arg 1; rw [hC]
      rw [← map_mul, mul_inv_cancel₀ hc, map_one]⟩

/-- Helper: If `P * Q` is homogeneous of degree 2 and neither `P` nor `Q` is a unit, then
BOTH `P` and `Q` are homogeneous of degree 1! -/
private theorem isHomogeneous_one_of_mul_isHomogeneous_two {σ : Type*} [DecidableEq σ]
    {P Q : MvPolynomial σ K} (hPQ_ne : P * Q ≠ 0) (hPQ : (P * Q).IsHomogeneous 2)
    (hP : ¬ IsUnit P) (hQ : ¬ IsUnit Q) :
    P.IsHomogeneous 1 ∧ Q.IsHomogeneous 1 := by
  have hP0 : P ≠ 0 := left_ne_zero_of_mul hPQ_ne
  have hQ0 : Q ≠ 0 := right_ne_zero_of_mul hPQ_ne
  have hdeg_pos (R : MvPolynomial σ K) (hR0 : R ≠ 0) (hRu : ¬ IsUnit R) : 1 ≤ R.totalDegree := by
    by_contra hlt; push Not at hlt
    have h0 : R.totalDegree = 0 := by omega
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
    have hc : R.coeff 0 ≠ 0 := fun h ↦ hR0 (by rw [hC, h, map_zero])
    exact hRu (isUnit_iff_exists_inv.mpr ⟨MvPolynomial.C (R.coeff 0)⁻¹, by
      conv_lhs => arg 1; rw [hC]
      rw [← map_mul, mul_inv_cancel₀ hc, map_one]⟩)
  have hP1 : 1 ≤ P.totalDegree := hdeg_pos P hP0 hP
  have hQ1 : 1 ≤ Q.totalDegree := hdeg_pos Q hQ0 hQ
  have htop_sum : P.totalDegree + Q.totalDegree = 2 := by
    rw [← totalDegree_mul_eq_add hP0 hQ0, hPQ.totalDegree hPQ_ne]
  have hPdeg1 : P.totalDegree = 1 := by omega
  have hQdeg1 : Q.totalDegree = 1 := by omega
  have h00 : P.coeff 0 * Q.coeff 0 = 0 := by
    have hmul0 : (P * Q).coeff 0 = P.coeff 0 * Q.coeff 0 := by simp [MvPolynomial.coeff_mul]
    rw [← hmul0]
    by_contra hne; have := hPQ hne; simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff] at this
  have hhom_of_c0 (R : MvPolynomial σ K) (hRd : R.totalDegree = 1) (hRc : R.coeff 0 = 0) : R.IsHomogeneous 1 := by
    intro d hd
    have hle : Finsupp.weight (1 : σ → ℕ) d ≤ 1 := by
      rw [← hRd]; simpa [Finsupp.weight_apply, Finsupp.sum] using
        MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hd)
    have hne0 : d ≠ 0 := fun h ↦ hd (h ▸ hRc)
    have hpos : 0 < Finsupp.weight (1 : σ → ℕ) d := by
      by_contra h0; push Not at h0
      have hsum0 : ∑ j ∈ d.support, d j = 0 := by
        simpa [Finsupp.weight_apply, Finsupp.sum] using Nat.eq_zero_of_le_zero h0
      apply hne0; ext i
      have : d i ≤ ∑ j ∈ d.support, d j := by
        by_cases hi : i ∈ d.support
        · exact Finset.single_le_sum (f := fun j ↦ d j) (fun _ _ ↦ Nat.zero_le _) hi
        · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
      simp; omega
    omega
  rcases mul_eq_zero.mp h00 with hPc | hQc
  · have hPh := hhom_of_c0 P hPdeg1 hPc
    have hQh : Q.IsHomogeneous 1 :=
      isHomogeneous_left_of_mul (k := 1) (m := 1) hP0 hPh (by rw [mul_comm]; exact hPQ)
    exact ⟨hPh, hQh⟩
  · have hQh := hhom_of_c0 Q hQdeg1 hQc
    have hPh : P.IsHomogeneous 1 :=
      isHomogeneous_left_of_mul (k := 1) (m := 1) hQ0 hQh hPQ
    exact ⟨hPh, hQh⟩

set_option maxHeartbeats 1600000 in
/-- **Obstruction 2 (`pa_dvd_Z3b_deg2_step1`)**:
When `CB` has `CB ∅ M = lam * pairB33 q₁ q₂ M` (`lam ≠ 0`, `c ≠ 0`) and
`CA` has `CA ∅ M` in `span(b1Poly, b2Poly)` satisfying the degree-2 cross equation
`paDvdFaceG 2 CA k₁ * paDvdFaceG 2 CB k₂ = paDvdFaceG 2 CA k₂ * paDvdFaceG 2 CB k₁`,
then `CA ∅ M` MUST lie in `span(CB ∅ M)` (`∃ μ, ∀ M, M.card = 2 → CA ∅ M = μ * CB ∅ M`)! -/
theorem pa_dvd_Z3b_deg2_step1 [CharZero K] {q₁ q₂ : Fin 4} (hlt : q₁ < q₂)
    {lam c r₁ r₂ : K} (hlam : lam ≠ 0) (hc : c ≠ 0)
    {CA CB : Finset (Fin 6) → Finset (Fin 4) → K}
    (hCA33 : ∀ M : Finset (Fin 4), M.card = 2 →
      CA ∅ M = (MvPolynomial.C r₁ * b1Poly + MvPolynomial.C r₂ * b2Poly : MvPolynomial (Fin 4) K).coeff (sqExp4 M))
    (hCB33 : ∀ M : Finset (Fin 4), M.card = 2 → CB ∅ M = lam * pairB33 q₁ q₂ M)
    (hcross : ∀ k₁ k₂ : Fin 5,
      paDvdFaceG 2 CA q₁ q₂ c k₁ * paDvdFaceG 2 CB q₁ q₂ c k₂ =
      paDvdFaceG 2 CA q₁ q₂ c k₂ * paDvdFaceG 2 CB q₁ q₂ c k₁) :
    ∃ μ : K, ∀ M : Finset (Fin 4), M.card = 2 → CA ∅ M = μ * CB ∅ M := by
  let altPoly : MvPolynomial (Fin 4) K :=
    if (q₁ = 0 ∧ q₂ = 1) ∨ (q₁ = 2 ∧ q₂ = 3) then b2Poly else b1Poly
  have hdecomp : ∃ μ α : K, ∀ M : Finset (Fin 4), M.card = 2 →
      CA ∅ M - μ * CB ∅ M = α * altPoly.coeff (sqExp4 M) := by
    have hcoeff_lin (M : Finset (Fin 4)) (hM : M.card = 2) :
        (MvPolynomial.C r₁ * b1Poly + MvPolynomial.C r₂ * b2Poly : MvPolynomial (Fin 4) K).coeff (sqExp4 M) =
          r₁ * (b1Poly : MvPolynomial (Fin 4) K).coeff (sqExp4 M) +
          r₂ * (b2Poly : MvPolynomial (Fin 4) K).coeff (sqExp4 M) := by
      simp [coeff_C_mul]
    rcases fin4_lt_cases hlt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨r₁ / lam, r₂, fun M hM ↦ ?_⟩
      rw [hCA33 M hM, hCB33 M hM, hcoeff_lin M hM]
      rcases fin4_card2_cases hM with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [altPoly, pairB33, remPair, b1Poly_coeff_sqExp4_val _ hM,
            b2Poly_coeff_sqExp4_val _ hM]
      all_goals field_simp [hlam]
      all_goals ring
    · refine ⟨r₂ / lam, r₁, fun M hM ↦ ?_⟩
      rw [hCA33 M hM, hCB33 M hM, hcoeff_lin M hM]
      rcases fin4_card2_cases hM with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [altPoly, pairB33, remPair, b1Poly_coeff_sqExp4_val _ hM,
            b2Poly_coeff_sqExp4_val _ hM]
      all_goals field_simp [hlam]
      all_goals ring
    · refine ⟨r₂ / lam, r₁ + r₂, fun M hM ↦ ?_⟩
      rw [hCA33 M hM, hCB33 M hM, hcoeff_lin M hM]
      rcases fin4_card2_cases hM with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [altPoly, pairB33, remPair, b1Poly_coeff_sqExp4_val _ hM,
            b2Poly_coeff_sqExp4_val _ hM]
      all_goals field_simp [hlam]
      all_goals ring
    · refine ⟨r₂ / lam, r₁ + r₂, fun M hM ↦ ?_⟩
      rw [hCA33 M hM, hCB33 M hM, hcoeff_lin M hM]
      rcases fin4_card2_cases hM with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [altPoly, pairB33, remPair, b1Poly_coeff_sqExp4_val _ hM,
            b2Poly_coeff_sqExp4_val _ hM]
      all_goals field_simp [hlam]
      all_goals ring
    · refine ⟨r₂ / lam, r₁, fun M hM ↦ ?_⟩
      rw [hCA33 M hM, hCB33 M hM, hcoeff_lin M hM]
      rcases fin4_card2_cases hM with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [altPoly, pairB33, remPair, b1Poly_coeff_sqExp4_val _ hM,
            b2Poly_coeff_sqExp4_val _ hM]
      all_goals field_simp [hlam]
      all_goals ring
    · refine ⟨r₁ / lam, r₂, fun M hM ↦ ?_⟩
      rw [hCA33 M hM, hCB33 M hM, hcoeff_lin M hM]
      rcases fin4_card2_cases hM with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [altPoly, pairB33, remPair, b1Poly_coeff_sqExp4_val _ hM,
            b2Poly_coeff_sqExp4_val _ hM]
      all_goals field_simp [hlam]
      all_goals ring
  obtain ⟨μ, α, hdiff⟩ := hdecomp
  by_cases hα : α = 0
  · refine ⟨μ, fun M hM ↦ ?_⟩
    have h := hdiff M hM; rw [hα, zero_mul] at h; exact sub_eq_zero.mp h
  · exfalso
    let CD : Finset (Fin 6) → Finset (Fin 4) → K := fun W M ↦ CA W M - μ * CB W M
    let ND := normCB CD α c
    let NB := normCB CB lam c
    have hND33 (M : Finset (Fin 4)) (hM : M.card = 2) : ND ∅ M = altPoly.coeff (sqExp4 M) := by
      simp only [ND, CD, normCB, hM, Nat.sub_self, pow_zero, mul_one, hdiff M hM, mul_div_cancel_left₀ _ hα]
    have hNB33 (M : Finset (Fin 4)) (hM : M.card = 2) : NB ∅ M = pairB33 q₁ q₂ M := by
      simp only [NB, normCB, hM, Nat.sub_self, pow_zero, mul_one, hCB33 M hM, mul_div_cancel_left₀ _ hlam]
    have hND01 := hND33 {0, 1} (by decide); have hND02 := hND33 {0, 2} (by decide)
    have hND03 := hND33 {0, 3} (by decide); have hND12 := hND33 {1, 2} (by decide)
    have hND13 := hND33 {1, 3} (by decide); have hND23 := hND33 {2, 3} (by decide)
    have hNB01 := hNB33 {0, 1} (by decide); have hNB02 := hNB33 {0, 2} (by decide)
    have hNB03 := hNB33 {0, 3} (by decide); have hNB12 := hNB33 {1, 2} (by decide)
    have hNB13 := hNB33 {1, 3} (by decide); have hNB23 := hNB33 {2, 3} (by decide)
    have hcrossN (k₁ k₂ : Fin 5) :
        paDvdFaceG 2 ND q₁ q₂ 1 k₁ * paDvdFaceG 2 NB q₁ q₂ 1 k₂ =
        paDvdFaceG 2 ND q₁ q₂ 1 k₂ * paDvdFaceG 2 NB q₁ q₂ 1 k₁ := by
      have hGD (k : Fin 5) : paDvdFaceG 2 CD q₁ q₂ c k =
          paDvdFaceG 2 CA q₁ q₂ c k - MvPolynomial.C μ * paDvdFaceG 2 CB q₁ q₂ c k := by
        unfold paDvdFaceG CD
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun W _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun M _ ↦ ?_
        split_ifs <;> simp [map_sub, map_mul] ; ring
      have hcrD : paDvdFaceG 2 CD q₁ q₂ c k₁ * paDvdFaceG 2 CB q₁ q₂ c k₂ =
          paDvdFaceG 2 CD q₁ q₂ c k₂ * paDvdFaceG 2 CB q₁ q₂ c k₁ := by
        rw [hGD k₁, hGD k₂]; linear_combination hcross k₁ k₂
      rw [paDvdFaceG_two_eq_scale CD q₁ q₂ hα hc k₁, paDvdFaceG_two_eq_scale CD q₁ q₂ hα hc k₂,
          paDvdFaceG_two_eq_scale CB q₁ q₂ hlam hc k₁, paDvdFaceG_two_eq_scale CB q₁ q₂ hlam hc k₂] at hcrD
      have hCne : (MvPolynomial.C (α * c ^ 2) * MvPolynomial.C (lam * c ^ 2) : MvPolynomial Edge5 K) ≠ 0 := by
        rw [← map_mul]; intro h0
        exact mul_ne_zero (mul_ne_zero hα (pow_ne_zero 2 hc)) (mul_ne_zero hlam (pow_ne_zero 2 hc))
          (MvPolynomial.C_injective Edge5 K (by simpa using h0))
      have hfac : (MvPolynomial.C (α * c ^ 2) * MvPolynomial.C (lam * c ^ 2)) *
          (paDvdFaceG 2 ND q₁ q₂ 1 k₁ * paDvdFaceG 2 NB q₁ q₂ 1 k₂ -
           paDvdFaceG 2 ND q₁ q₂ 1 k₂ * paDvdFaceG 2 NB q₁ q₂ 1 k₁) = 0 := by linear_combination hcrD
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hCne)
    have hstar_hom (N : Finset (Fin 6) → Finset (Fin 4) → K) (ks k : Fin 5) :
        (aeval (starSub (K := K) ks) (paDvdFaceG 2 N q₁ q₂ 1 k)).IsHomogeneous 2 := by
      have hG := paDvdFaceG_isHomogeneous 2 N q₁ q₂ 1 k
      have hst1 (e : Edge5) : (starSub (K := K) ks e).IsHomogeneous 1 := by
        unfold starSub; split_ifs
        · exact MvPolynomial.isHomogeneous_X K 0
        · exact MvPolynomial.isHomogeneous_X K 1
        · exact MvPolynomial.isHomogeneous_X K 2
        · exact MvPolynomial.isHomogeneous_X K 3
        · exact MvPolynomial.isHomogeneous_zero (Fin 4) K 1
      rw [(paDvdFaceG 2 N q₁ q₂ 1 k).as_sum, map_sum]
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd ↦ ?_
      have hdn : Finsupp.weight (1 : Edge5 → ℕ) d = 2 := hG (MvPolynomial.mem_support_iff.mp hd)
      rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, Finsupp.prod, map_prod]
      have hpr : (∏ i ∈ d.support, aeval (starSub (K := K) ks) ((X i : MvPolynomial Edge5 K) ^ d i)).IsHomogeneous (∑ i ∈ d.support, d i) := by
        refine MvPolynomial.IsHomogeneous.prod d.support _ (fun i ↦ d i) fun i _ ↦ ?_
        rw [map_pow, aeval_X]; simpa using (hst1 i).pow (d i)
      have hsum2 : ∑ i ∈ d.support, d i = 2 := by simpa [Finsupp.weight_apply, Finsupp.sum] using hdn
      rw [hsum2] at hpr
      simpa using (MvPolynomial.isHomogeneous_C (Fin 4) _).mul hpr
    have hcop_prod {L1 L2 M1 M2 : MvPolynomial (Fin 4) K}
        (hL1 : L1 ≠ 0) (hL2 : L2 ≠ 0) (hL1h : L1.IsHomogeneous 1) (hL2h : L2.IsHomogeneous 1)
        (hnot11 : ¬ (L1 ∣ M1)) (hnot12 : ¬ (L1 ∣ M2)) (hnot21 : ¬ (L2 ∣ M1)) (hnot22 : ¬ (L2 ∣ M2)) :
        ∀ f g : MvPolynomial (Fin 4) K, f * (M1 * M2) = g * (L1 * L2) → L1 * L2 ∣ f := by
      intro f g heq
      have hp1 : Prime L1 := UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_of_isHomogeneous_one hL1 hL1h)
      have hp2 : Prime L2 := UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_of_isHomogeneous_one hL2 hL2h)
      have h1f : L1 ∣ f := by
        have h1 : L1 ∣ f * (M1 * M2) := ⟨g * L2, by linear_combination heq⟩
        rcases hp1.dvd_or_dvd h1 with h | h
        · exact h
        · rcases hp1.dvd_or_dvd h with hm1 | hm2
          · exact absurd hm1 hnot11
          · exact absurd hm2 hnot12
      obtain ⟨f', rfl⟩ := h1f
      have h2f' : L2 ∣ f' := by
        have h2 : L2 ∣ f' * (M1 * M2) := by
          have hcancel : L1 * (f' * (M1 * M2) - g * L2) = 0 := by linear_combination heq
          have heq' : f' * (M1 * M2) = g * L2 := sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_left hL1)
          exact ⟨g, by linear_combination heq'⟩
        rcases hp2.dvd_or_dvd h2 with h | h
        · exact h
        · rcases hp2.dvd_or_dvd h with hm1 | hm2
          · exact absurd hm1 hnot21
          · exact absurd hm2 hnot22
      obtain ⟨f'', rfl⟩ := h2f'
      exact ⟨f'', by ring⟩
    have hnot_dvd_of_eval {L M : MvPolynomial (Fin 4) K} (v : Fin 4 → K)
        (hL0 : eval v L = 0) (hMne : eval v M ≠ 0) : ¬ (L ∣ M) := by
      rintro ⟨Q, hQ⟩
      have h := congrArg (MvPolynomial.eval v) hQ
      rw [map_mul, hL0, zero_mul] at h; exact hMne h
    have hget_prop (ks : Fin 5) {L1 L2 M1 M2 : MvPolynomial (Fin 4) K}
        (hA_eq : aeval (starSub (K := K) ks) (paDvdFaceG 2 ND q₁ q₂ 1 ks) = L1 * L2)
        (hB_eq : aeval (starSub (K := K) ks) (paDvdFaceG 2 NB q₁ q₂ 1 ks) = M1 * M2)
        (hL1 : L1 ≠ 0) (hL2 : L2 ≠ 0) (hL1h : L1.IsHomogeneous 1) (hL2h : L2.IsHomogeneous 1)
        (hnot11 : ¬ (L1 ∣ M1)) (hnot12 : ¬ (L1 ∣ M2)) (hnot21 : ¬ (L2 ∣ M1)) (hnot22 : ¬ (L2 ∣ M2)) :
        ∀ k : Fin 5, ∃ μ : K, ∀ v : Fin 4 → K,
          eval (starVec ks v) (paDvdFaceG 2 ND q₁ q₂ 1 k) =
            μ * eval (starVec ks v) (paDvdFaceG 2 ND q₁ q₂ 1 ks) := by
      intro k
      have hcr := congrArg (aeval (starSub (K := K) ks)) (hcrossN ks k)
      simp only [map_mul, hA_eq, hB_eq] at hcr
      obtain ⟨μ, hμ⟩ := exists_const_mul_of_coprime_cross (mul_ne_zero hL1 hL2)
        (hA_eq ▸ hstar_hom ND ks ks) (hstar_hom ND ks k)
        (hcop_prod hL1 hL2 hL1h hL2h hnot11 hnot12 hnot21 hnot22) hcr
      refine ⟨μ, fun v ↦ ?_⟩
      have hev := congrArg (MvPolynomial.eval v) hμ
      rw [map_mul, eval_C, ← hA_eq] at hev
      have hst (F : MvPolynomial Edge5 K) : eval v (aeval (starSub (K := K) ks) F) = eval (starVec ks v) F := by
        rw [eval_aeval_eq]; congr 2; funext e; unfold starSub starVec; split_ifs <;> simp
      rwa [hst, hst] at hev
    have hstar_eq_of_eval (N : Finset (Fin 6) → Finset (Fin 4) → K) (ks : Fin 5) (P : MvPolynomial (Fin 4) K)
        (h : ∀ v : Fin 4 → K, eval (starVec ks v) (paDvdFaceG 2 N q₁ q₂ 1 ks) = eval v P) :
        aeval (starSub (K := K) ks) (paDvdFaceG 2 N q₁ q₂ 1 ks) = P := by
      apply MvPolynomial.funext; intro v
      have hst : eval v (aeval (starSub (K := K) ks) (paDvdFaceG 2 N q₁ q₂ 1 ks)) =
          eval (starVec ks v) (paDvdFaceG 2 N q₁ q₂ 1 ks) := by
        rw [eval_aeval_eq]; congr 2; funext e; unfold starSub starVec; split_ifs <;> simp
      rw [hst, h v]
    have hhom1_sub (a b : Fin 4) : (X a - X b : MvPolynomial (Fin 4) K).IsHomogeneous 1 :=
      (MvPolynomial.isHomogeneous_X K a).sub (MvPolynomial.isHomogeneous_X K b)
    have hhom1_add (a b : Fin 4) : (X a + X b : MvPolynomial (Fin 4) K).IsHomogeneous 1 :=
      (MvPolynomial.isHomogeneous_X K a).add (MvPolynomial.isHomogeneous_X K b)
    have hne_of_eval {P : MvPolynomial (Fin 4) K} (v : Fin 4 → K) (hv : eval v P ≠ 0) : P ≠ 0 :=
      fun h0 ↦ hv (by rw [h0, map_zero])
    have hb1_01 := b1Poly_coeff_sqExp4_val (K := K) {0, 1} (by decide)
    have hb1_02 := b1Poly_coeff_sqExp4_val (K := K) {0, 2} (by decide)
    have hb1_03 := b1Poly_coeff_sqExp4_val (K := K) {0, 3} (by decide)
    have hb1_12 := b1Poly_coeff_sqExp4_val (K := K) {1, 2} (by decide)
    have hb1_13 := b1Poly_coeff_sqExp4_val (K := K) {1, 3} (by decide)
    have hb1_23 := b1Poly_coeff_sqExp4_val (K := K) {2, 3} (by decide)
    have hb2_01 := b2Poly_coeff_sqExp4_val (K := K) {0, 1} (by decide)
    have hb2_02 := b2Poly_coeff_sqExp4_val (K := K) {0, 2} (by decide)
    have hb2_03 := b2Poly_coeff_sqExp4_val (K := K) {0, 3} (by decide)
    have hb2_12 := b2Poly_coeff_sqExp4_val (K := K) {1, 2} (by decide)
    have hb2_13 := b2Poly_coeff_sqExp4_val (K := K) {1, 3} (by decide)
    have hb2_23 := b2Poly_coeff_sqExp4_val (K := K) {2, 3} (by decide)
    rcases fin4_lt_cases hlt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · -- (0, 1): ks ∈ {0, 1}, alt = b2, pairB33 = b1
      have halt : altPoly = b2Poly := by simp [altPoly]
      simp only [halt] at hND01 hND02 hND03 hND12 hND13 hND23
      have hA0 : aeval (starSub (K := K) 0) (paDvdFaceG 2 ND 0 1 1 0) = (X 0 - X 2) * (X 1 - X 3) :=
        hstar_eq_of_eval ND 0 _ fun v ↦ by
          simp only [eval_paDvdFaceG_two_expand, hND01, hND02, hND03, hND12, hND13, hND23,
            hb2_01, hb2_02, hb2_03, hb2_12, hb2_13, hb2_23, rLin, Fin.sum_univ_six, Fin.sum_univ_four,
            map_mul, map_sub, eval_C, eval_X, starVec, edge5Of, faceW2Edge_0_0, faceW2Edge_0_1, faceW2Edge_0_2, faceW2Edge_0_3, faceW2Edge_0_4, faceW2Edge_0_5, mkEdge5]; simp; ring
      have hB0 : aeval (starSub (K := K) 0) (paDvdFaceG 2 NB 0 1 1 0) = (X 0 - X 1) * (X 2 - X 3) :=
        hstar_eq_of_eval NB 0 _ fun v ↦ by
          simp only [eval_paDvdFaceG_two_expand, hNB01, hNB02, hNB03, hNB12, hNB13, hNB23, pairB33,
            remPair, rLin, Fin.sum_univ_six, Fin.sum_univ_four, map_mul, map_sub, eval_C, eval_X,
            starVec, edge5Of, faceW2Edge_0_0, faceW2Edge_0_1, faceW2Edge_0_2, faceW2Edge_0_3, faceW2Edge_0_4, faceW2Edge_0_5, mkEdge5]; simp; ring
      have hA1 : aeval (starSub (K := K) 1) (paDvdFaceG 2 ND 0 1 1 1) = (X 0 + X 2) * (X 3 - X 1) :=
        hstar_eq_of_eval ND 1 _ fun v ↦ by
          simp only [eval_paDvdFaceG_two_expand, hND01, hND02, hND03, hND12, hND13, hND23,
            hb2_01, hb2_02, hb2_03, hb2_12, hb2_13, hb2_23, rLin, Fin.sum_univ_six, Fin.sum_univ_four,
            map_mul, map_sub, map_add, eval_C, eval_X, starVec, edge5Of, faceW2Edge_1_0, faceW2Edge_1_1, faceW2Edge_1_2, faceW2Edge_1_3, faceW2Edge_1_4, faceW2Edge_1_5, mkEdge5]; simp; ring
      have hB1 : aeval (starSub (K := K) 1) (paDvdFaceG 2 NB 0 1 1 1) = (X 0 + X 1) * (X 3 - X 2) :=
        hstar_eq_of_eval NB 1 _ fun v ↦ by
          simp only [eval_paDvdFaceG_two_expand, hNB01, hNB02, hNB03, hNB12, hNB13, hNB23, pairB33,
            remPair, rLin, Fin.sum_univ_six, Fin.sum_univ_four, map_mul, map_sub, map_add, eval_C,
            eval_X, starVec, edge5Of, faceW2Edge_1_0, faceW2Edge_1_1, faceW2Edge_1_2, faceW2Edge_1_3, faceW2Edge_1_4, faceW2Edge_1_5, mkEdge5]; simp; ring
      obtain ⟨l01, hl01⟩ := hget_prop 0 hA0 hB0
        (hne_of_eval ![1,0,0,0] (by simp)) (hne_of_eval ![0,1,0,0] (by simp)) (hhom1_sub 0 2) (hhom1_sub 1 3)
        (hnot_dvd_of_eval ![1,0,1,0] (by simp) (by simp)) (hnot_dvd_of_eval ![1,0,1,0] (by simp) (by simp))
        (hnot_dvd_of_eval ![0,1,0,1] (by simp) (by simp)) (hnot_dvd_of_eval ![0,1,0,1] (by simp) (by simp)) 1
      obtain ⟨l02, hl02⟩ := hget_prop 0 hA0 hB0
        (hne_of_eval ![1,0,0,0] (by simp)) (hne_of_eval ![0,1,0,0] (by simp)) (hhom1_sub 0 2) (hhom1_sub 1 3)
        (hnot_dvd_of_eval ![1,0,1,0] (by simp) (by simp)) (hnot_dvd_of_eval ![1,0,1,0] (by simp) (by simp))
        (hnot_dvd_of_eval ![0,1,0,1] (by simp) (by simp)) (hnot_dvd_of_eval ![0,1,0,1] (by simp) (by simp)) 2
      obtain ⟨l10, hl10⟩ := hget_prop 1 hA1 hB1
        (hne_of_eval ![1,0,0,0] (by simp)) (hne_of_eval ![0,1,0,0] (by simp)) (hhom1_add 0 2) (hhom1_sub 3 1)
        (hnot_dvd_of_eval ![1,0,-1,0] (by simp) (by simp)) (hnot_dvd_of_eval ![1,0,-1,0] (by simp) (by simp))
        (hnot_dvd_of_eval ![0,1,0,1] (by simp) (by simp)) (hnot_dvd_of_eval ![0,1,0,1] (by simp) (by simp)) 0
      have e02_0101 := hl02 ![0,1,0,1]; have e02_0100 := hl02 ![0,1,0,0]; have e02_0001 := hl02 ![0,0,0,1]
      have e01_1100 := hl01 ![1,1,0,0]; have e01_1000 := hl01 ![1,0,0,0]; have e01_0100 := hl01 ![0,1,0,0]
      have e01_1001 := hl01 ![1,0,0,1]; have e01_0001 := hl01 ![0,0,0,1]
      have e10_0100 := hl10 ![0,1,0,0]
      simp only [eval_paDvdFaceG_two_expand, hND01, hND02, hND03, hND12, hND13, hND23,
        hb2_01, hb2_02, hb2_03, hb2_12, hb2_13, hb2_23, rLin, Fin.sum_univ_six, Fin.sum_univ_four,
        map_mul, map_sub, eval_C, eval_X, starVec, edge5Of, faceW2Edge_0_0, faceW2Edge_0_1, faceW2Edge_0_2, faceW2Edge_0_3, faceW2Edge_0_4, faceW2Edge_0_5, faceW2Edge_1_0, faceW2Edge_1_1, faceW2Edge_1_2, faceW2Edge_1_3, faceW2Edge_1_4, faceW2Edge_1_5, faceW2Edge_2_0, faceW2Edge_2_1, faceW2Edge_2_2, faceW2Edge_2_3, faceW2Edge_2_4, faceW2Edge_2_5, mkEdge5,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e02_0101 e02_0100 e02_0001 e01_1100 e01_1000 e01_0100 e01_1001 e01_0001 e10_0100
      simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff] at e02_0101 e02_0100 e02_0001 e01_1100 e01_1000 e01_0100 e01_1001 e01_0001 e10_0100
      have h20 : (2 : K) = 0 := by
        linear_combination 2 * (e02_0101 - e02_0001) + 2 * (e01_1100 - e01_0100) +
          2 * (e01_1001  - e01_0001) + e01_0100 + e10_0100
      exact two_ne_zero h20
    · -- (0, 2): ks ∈ {0, 3}, alt = b1, pairB33 = b2
      have halt : altPoly = b1Poly := by simp [altPoly]
      simp only [halt] at hND01 hND02 hND03 hND12 hND13 hND23
      have hA0 : aeval (starSub (K := K) 0) (paDvdFaceG 2 ND 0 2 1 0) = (X 0 - X 1) * (X 2 - X 3) :=
        hstar_eq_of_eval ND 0 _ fun v ↦ by
          simp only [eval_paDvdFaceG_two_expand, hND01, hND02, hND03, hND12, hND13, hND23,
            hb1_01, hb1_02, hb1_03, hb1_12, hb1_13, hb1_23, rLin, Fin.sum_univ_six, Fin.sum_univ_four,
            map_mul, map_sub, eval_C, eval_X, starVec, edge5Of, faceW2Edge_0_0, faceW2Edge_0_1, faceW2Edge_0_2, faceW2Edge_0_3, faceW2Edge_0_4, faceW2Edge_0_5, mkEdge5]; simp; ring
      have hB0 : aeval (starSub (K := K) 0) (paDvdFaceG 2 NB 0 2 1 0) = (X 0 - X 2) * (X 1 - X 3) :=
        hstar_eq_of_eval NB 0 _ fun v ↦ by
          simp only [eval_paDvdFaceG_two_expand, hNB01, hNB02, hNB03, hNB12, hNB13, hNB23, pairB33,
            remPair, rLin, Fin.sum_univ_six, Fin.sum_univ_four, map_mul, map_sub, eval_C, eval_X,
            starVec, edge5Of, faceW2Edge_0_0, faceW2Edge_0_1, faceW2Edge_0_2, faceW2Edge_0_3, faceW2Edge_0_4, faceW2Edge_0_5, mkEdge5]; simp; ring
      have hA3 : aeval (starSub (K := K) 3) (paDvdFaceG 2 ND 0 2 1 3) = (X 0 - X 1) * X 2 :=
        hstar_eq_of_eval ND 3 _ fun v ↦ by
          simp only [eval_paDvdFaceG_two_expand, hND01, hND02, hND03, hND12, hND13, hND23,
            hb1_01, hb1_02, hb1_03, hb1_12, hb1_13, hb1_23, rLin, Fin.sum_univ_six, Fin.sum_univ_four,
            map_mul, map_sub, eval_C, eval_X, starVec, edge5Of, faceW2Edge_3_0, faceW2Edge_3_1, faceW2Edge_3_2, faceW2Edge_3_3, faceW2Edge_3_4, faceW2Edge_3_5, mkEdge5]; simp; ring
      have hB3 : aeval (starSub (K := K) 3) (paDvdFaceG 2 NB 0 2 1 3) = (X 0 - X 2) * X 1 :=
        hstar_eq_of_eval NB 3 _ fun v ↦ by
          simp only [eval_paDvdFaceG_two_expand, hNB01, hNB02, hNB03, hNB12, hNB13, hNB23, pairB33,
            remPair, rLin, Fin.sum_univ_six, Fin.sum_univ_four, map_mul, map_sub, eval_C, eval_X,
            starVec, edge5Of, faceW2Edge_3_0, faceW2Edge_3_1, faceW2Edge_3_2, faceW2Edge_3_3, faceW2Edge_3_4, faceW2Edge_3_5, mkEdge5]; simp; ring
      obtain ⟨l03, hl03⟩ := hget_prop 0 hA0 hB0
        (hne_of_eval ![1,0,0,0] (by simp)) (hne_of_eval ![0,0,1,0] (by simp)) (hhom1_sub 0 1) (hhom1_sub 2 3)
        (hnot_dvd_of_eval ![1,1,0,0] (by simp) (by simp)) (hnot_dvd_of_eval ![1,1,0,0] (by simp) (by simp))
        (hnot_dvd_of_eval ![0,0,1,1] (by simp) (by simp)) (hnot_dvd_of_eval ![0,0,1,1] (by simp) (by simp)) 3
      obtain ⟨l30, hl30⟩ := hget_prop 3 hA3 hB3
        (hne_of_eval ![1,0,0,0] (by simp)) (hne_of_eval ![0,0,1,0] (by simp)) (hhom1_sub 0 1) (MvPolynomial.isHomogeneous_X K 2)
        (hnot_dvd_of_eval ![1,1,0,0] (by simp) (by simp)) (hnot_dvd_of_eval ![1,1,0,0] (by simp) (by simp))
        (hnot_dvd_of_eval ![1,1,0,0] (by simp) (by simp)) (hnot_dvd_of_eval ![1,1,0,0] (by simp) (by simp)) 0
      have e03_0100 := hl03 ![0,1,0,0]
      have e30_1100 := hl30 ![1,1,0,0]; have e30_1000 := hl30 ![1,0,0,0]; have e30_0100 := hl30 ![0,1,0,0]
      simp only [eval_paDvdFaceG_two_expand, hND01, hND02, hND03, hND12, hND13, hND23,
        hb1_01, hb1_02, hb1_03, hb1_12, hb1_13, hb1_23, rLin, Fin.sum_univ_six, Fin.sum_univ_four,
        map_mul, map_sub, eval_C, eval_X, starVec, edge5Of, faceW2Edge_0_0, faceW2Edge_0_1, faceW2Edge_0_2, faceW2Edge_0_3, faceW2Edge_0_4, faceW2Edge_0_5, faceW2Edge_3_0, faceW2Edge_3_1, faceW2Edge_3_2, faceW2Edge_3_3, faceW2Edge_3_4, faceW2Edge_3_5, mkEdge5,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e03_0100 e30_1100 e30_1000 e30_0100
      simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff] at e03_0100 e30_1100 e30_1000 e30_0100
      have h10 : (1 : K) = 0 := by linear_combination e03_0100 - e30_1100 - e30_0100
      exact one_ne_zero h10
    · -- (0, 3): ks ∈ {0, 4}, alt = b1
      have halt : altPoly = b1Poly := by simp [altPoly]
      simp only [halt] at hND01 hND02 hND03 hND12 hND13 hND23
      have hA0 : aeval (starSub (K := K) 0) (paDvdFaceG 2 ND 0 3 1 0) = (X 0 - X 1) * (X 2 - X 3) :=
        hstar_eq_of_eval ND 0 _ fun v ↦ by
          simp only [eval_paDvdFaceG_two_expand, hND01, hND02, hND03, hND12, hND13, hND23,
            hb1_01, hb1_02, hb1_03, hb1_12, hb1_13, hb1_23, rLin, Fin.sum_univ_six, Fin.sum_univ_four,
            map_mul, map_sub, eval_C, eval_X, starVec, edge5Of, faceW2Edge_0_0, faceW2Edge_0_1, faceW2Edge_0_2, faceW2Edge_0_3, faceW2Edge_0_4, faceW2Edge_0_5, mkEdge5]; simp; ring
      have hB0 : aeval (starSub (K := K) 0) (paDvdFaceG 2 NB 0 3 1 0) = (X 0 - X 3) * (X 1 - X 2) :=
        hstar_eq_of_eval NB 0 _ fun v ↦ by
          simp only [eval_paDvdFaceG_two_expand, hNB01, hNB02, hNB03, hNB12, hNB13, hNB23, pairB33,
            remPair, rLin, Fin.sum_univ_six, Fin.sum_univ_four, map_mul, map_sub, eval_C, eval_X,
            starVec, edge5Of, faceW2Edge_0_0, faceW2Edge_0_1, faceW2Edge_0_2, faceW2Edge_0_3, faceW2Edge_0_4, faceW2Edge_0_5, mkEdge5]; simp; ring
      have hA4 : aeval (starSub (K := K) 4) (paDvdFaceG 2 ND 0 3 1 4) = (X 0 - X 1) * (X 2 - X 3) :=
        hstar_eq_of_eval ND 4 _ fun v ↦ by
          simp only [eval_paDvdFaceG_two_expand, hND01, hND02, hND03, hND12, hND13, hND23,
            hb1_01, hb1_02, hb1_03, hb1_12, hb1_13, hb1_23, rLin, Fin.sum_univ_six, Fin.sum_univ_four,
            map_mul, map_sub, eval_C, eval_X, starVec, edge5Of, faceW2Edge_4_0, faceW2Edge_4_1, faceW2Edge_4_2, faceW2Edge_4_3, faceW2Edge_4_4, faceW2Edge_4_5, mkEdge5]; simp; ring
      have hB4 : aeval (starSub (K := K) 4) (paDvdFaceG 2 NB 0 3 1 4) = (X 0 - X 3) * (X 1 - X 2) :=
        hstar_eq_of_eval NB 4 _ fun v ↦ by
          simp only [eval_paDvdFaceG_two_expand, hNB01, hNB02, hNB03, hNB12, hNB13, hNB23, pairB33,
            remPair, rLin, Fin.sum_univ_six, Fin.sum_univ_four, map_mul, map_sub, eval_C, eval_X,
            starVec, edge5Of, faceW2Edge_4_0, faceW2Edge_4_1, faceW2Edge_4_2, faceW2Edge_4_3, faceW2Edge_4_4, faceW2Edge_4_5, mkEdge5]; simp; ring
      obtain ⟨l04, hl04⟩ := hget_prop 0 hA0 hB0
        (hne_of_eval ![1,0,0,0] (by simp)) (hne_of_eval ![0,0,1,0] (by simp)) (hhom1_sub 0 1) (hhom1_sub 2 3)
        (hnot_dvd_of_eval ![1,1,0,0] (by simp) (by simp)) (hnot_dvd_of_eval ![1,1,0,0] (by simp) (by simp))
        (hnot_dvd_of_eval ![0,0,1,1] (by simp) (by simp)) (hnot_dvd_of_eval ![0,0,1,1] (by simp) (by simp)) 4
      obtain ⟨l40, hl40⟩ := hget_prop 4 hA4 hB4
        (hne_of_eval ![1,0,0,0] (by simp)) (hne_of_eval ![0,0,1,0] (by simp)) (hhom1_sub 0 1) (hhom1_sub 2 3)
        (hnot_dvd_of_eval ![1,1,0,0] (by simp) (by simp)) (hnot_dvd_of_eval ![1,1,0,0] (by simp) (by simp))
        (hnot_dvd_of_eval ![0,0,1,1] (by simp) (by simp)) (hnot_dvd_of_eval ![0,0,1,1] (by simp) (by simp)) 0
      have e04_0010 := hl04 ![0,0,1,0]
      have e40_1100 := hl40 ![1,1,0,0]; have e40_1000 := hl40 ![1,0,0,0]; have e40_0100 := hl40 ![0,1,0,0]
      simp only [eval_paDvdFaceG_two_expand, hND01, hND02, hND03, hND12, hND13, hND23,
        hb1_01, hb1_02, hb1_03, hb1_12, hb1_13, hb1_23, rLin, Fin.sum_univ_six, Fin.sum_univ_four,
        map_mul, map_sub, eval_C, eval_X, starVec, edge5Of, faceW2Edge_0_0, faceW2Edge_0_1, faceW2Edge_0_2, faceW2Edge_0_3, faceW2Edge_0_4, faceW2Edge_0_5, faceW2Edge_4_0, faceW2Edge_4_1, faceW2Edge_4_2, faceW2Edge_4_3, faceW2Edge_4_4, faceW2Edge_4_5, mkEdge5,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e04_0010 e40_1100 e40_1000 e40_0100
      simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff] at e04_0010 e40_1100 e40_1000 e40_0100
      have h10 : (1 : K) = 0 := by linear_combination e40_1100 - e04_0010 + e40_0100
      exact one_ne_zero h10
    · -- (1, 2): ks = 2
      have halt : altPoly = b1Poly := by simp [altPoly]
      simp only [halt] at hND01 hND02 hND03 hND12 hND13 hND23
      have hA2 : aeval (starSub (K := K) 2) (paDvdFaceG 2 ND 1 2 1 2) = (X 1 - X 0) * (X 2 - X 3) :=
        hstar_eq_of_eval ND 2 _ fun v ↦ by
          simp only [eval_paDvdFaceG_two_expand, hND01, hND02, hND03, hND12, hND13, hND23,
            hb1_01, hb1_02, hb1_03, hb1_12, hb1_13, hb1_23, rLin, Fin.sum_univ_six, Fin.sum_univ_four,
            map_mul, map_sub, eval_C, eval_X, starVec, edge5Of, faceW2Edge_2_0, faceW2Edge_2_1, faceW2Edge_2_2, faceW2Edge_2_3, faceW2Edge_2_4, faceW2Edge_2_5, mkEdge5]; simp; ring
      have hB2 : aeval (starSub (K := K) 2) (paDvdFaceG 2 NB 1 2 1 2) = (X 1 + X 2) * (X 0 + X 3) :=
        hstar_eq_of_eval NB 2 _ fun v ↦ by
          simp only [eval_paDvdFaceG_two_expand, hNB01, hNB02, hNB03, hNB12, hNB13, hNB23, pairB33,
            remPair, rLin, Fin.sum_univ_six, Fin.sum_univ_four, map_mul, map_sub, map_add, eval_C,
            eval_X, starVec, edge5Of, faceW2Edge_2_0, faceW2Edge_2_1, faceW2Edge_2_2, faceW2Edge_2_3, faceW2Edge_2_4, faceW2Edge_2_5, mkEdge5]; simp; ring
      obtain ⟨l20, hl20⟩ := hget_prop 2 hA2 hB2
        (hne_of_eval ![0,1,0,0] (by simp)) (hne_of_eval ![0,0,1,0] (by simp)) (hhom1_sub 1 0) (hhom1_sub 2 3)
        (hnot_dvd_of_eval ![1,1,0,0] (by simp) (by simp)) (hnot_dvd_of_eval ![1,1,0,0] (by simp) (by simp))
        (hnot_dvd_of_eval ![0,0,1,1] (by simp) (by simp)) (hnot_dvd_of_eval ![0,0,1,1] (by simp) (by simp)) 0
      obtain ⟨l23, hl23⟩ := hget_prop 2 hA2 hB2
        (hne_of_eval ![0,1,0,0] (by simp)) (hne_of_eval ![0,0,1,0] (by simp)) (hhom1_sub 1 0) (hhom1_sub 2 3)
        (hnot_dvd_of_eval ![1,1,0,0] (by simp) (by simp)) (hnot_dvd_of_eval ![1,1,0,0] (by simp) (by simp))
        (hnot_dvd_of_eval ![0,0,1,1] (by simp) (by simp)) (hnot_dvd_of_eval ![0,0,1,1] (by simp) (by simp)) 3
      have e20_0010 := hl20 ![0,0,1,0]
      have e23_0100 := hl23 ![0,1,0,0]
      simp only [eval_paDvdFaceG_two_expand, hND01, hND02, hND03, hND12, hND13, hND23,
        hb1_01, hb1_02, hb1_03, hb1_12, hb1_13, hb1_23, rLin, Fin.sum_univ_six, Fin.sum_univ_four,
        map_mul, map_sub, eval_C, eval_X, starVec, edge5Of, faceW2Edge_0_0, faceW2Edge_0_1, faceW2Edge_0_2, faceW2Edge_0_3, faceW2Edge_0_4, faceW2Edge_0_5, faceW2Edge_2_0, faceW2Edge_2_1, faceW2Edge_2_2, faceW2Edge_2_3, faceW2Edge_2_4, faceW2Edge_2_5, faceW2Edge_3_0, faceW2Edge_3_1, faceW2Edge_3_2, faceW2Edge_3_3, faceW2Edge_3_4, faceW2Edge_3_5, mkEdge5,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e20_0010 e23_0100
      simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff] at e20_0010 e23_0100
      have h20 : (2 : K) = 0 := by linear_combination -e20_0010 - e23_0100
      exact two_ne_zero h20
    · -- (1, 3): ks ∈ {4, 1}, alt = b1
      have halt : altPoly = b1Poly := by simp [altPoly]
      simp only [halt] at hND01 hND02 hND03 hND12 hND13 hND23
      have hA4 : aeval (starSub (K := K) 4) (paDvdFaceG 2 ND 1 3 1 4) = (X 0 - X 1) * (X 2 - X 3) :=
        hstar_eq_of_eval ND 4 _ fun v ↦ by
          simp only [eval_paDvdFaceG_two_expand, hND01, hND02, hND03, hND12, hND13, hND23,
            hb1_01, hb1_02, hb1_03, hb1_12, hb1_13, hb1_23, rLin, Fin.sum_univ_six, Fin.sum_univ_four,
            map_mul, map_sub, eval_C, eval_X, starVec, edge5Of, faceW2Edge_4_0, faceW2Edge_4_1, faceW2Edge_4_2, faceW2Edge_4_3, faceW2Edge_4_4, faceW2Edge_4_5, mkEdge5]; simp; ring
      have hB4 : aeval (starSub (K := K) 4) (paDvdFaceG 2 NB 1 3 1 4) = (X 1 - X 3) * (X 0 - X 2) :=
        hstar_eq_of_eval NB 4 _ fun v ↦ by
          simp only [eval_paDvdFaceG_two_expand, hNB01, hNB02, hNB03, hNB12, hNB13, hNB23, pairB33,
            remPair, rLin, Fin.sum_univ_six, Fin.sum_univ_four, map_mul, map_sub, eval_C, eval_X,
            starVec, edge5Of, faceW2Edge_4_0, faceW2Edge_4_1, faceW2Edge_4_2, faceW2Edge_4_3, faceW2Edge_4_4, faceW2Edge_4_5, mkEdge5]; simp; ring
      have hA1 : aeval (starSub (K := K) 1) (paDvdFaceG 2 ND 1 3 1 1) = X 1 * (X 3 - X 2) :=
        hstar_eq_of_eval ND 1 _ fun v ↦ by
          simp only [eval_paDvdFaceG_two_expand, hND01, hND02, hND03, hND12, hND13, hND23,
            hb1_01, hb1_02, hb1_03, hb1_12, hb1_13, hb1_23, rLin, Fin.sum_univ_six, Fin.sum_univ_four,
            map_mul, map_sub, eval_C, eval_X, starVec, edge5Of, faceW2Edge_1_0, faceW2Edge_1_1, faceW2Edge_1_2, faceW2Edge_1_3, faceW2Edge_1_4, faceW2Edge_1_5, mkEdge5]; simp; ring
      have hB1 : aeval (starSub (K := K) 1) (paDvdFaceG 2 NB 1 3 1 1) = X 2 * (X 3 - X 1) :=
        hstar_eq_of_eval NB 1 _ fun v ↦ by
          simp only [eval_paDvdFaceG_two_expand, hNB01, hNB02, hNB03, hNB12, hNB13, hNB23, pairB33,
            remPair, rLin, Fin.sum_univ_six, Fin.sum_univ_four, map_mul, map_sub, eval_C, eval_X,
            starVec, edge5Of, faceW2Edge_1_0, faceW2Edge_1_1, faceW2Edge_1_2, faceW2Edge_1_3, faceW2Edge_1_4, faceW2Edge_1_5, mkEdge5]; simp; ring
      obtain ⟨l40, hl40⟩ := hget_prop 4 hA4 hB4
        (hne_of_eval ![1,0,0,0] (by simp)) (hne_of_eval ![0,0,1,0] (by simp)) (hhom1_sub 0 1) (hhom1_sub 2 3)
        (hnot_dvd_of_eval ![1,1,0,0] (by simp) (by simp)) (hnot_dvd_of_eval ![1,1,0,0] (by simp) (by simp))
        (hnot_dvd_of_eval ![0,0,1,1] (by simp) (by simp)) (hnot_dvd_of_eval ![0,0,1,1] (by simp) (by simp)) 0
      obtain ⟨l14, hl14⟩ := hget_prop 1 hA1 hB1
        (hne_of_eval ![0,1,0,0] (by simp)) (hne_of_eval ![0,0,0,1] (by simp)) (MvPolynomial.isHomogeneous_X K 1) (hhom1_sub 3 2)
        (hnot_dvd_of_eval ![0,0,1,1] (by simp) (by simp)) (hnot_dvd_of_eval ![0,0,1,1] (by simp) (by simp))
        (hnot_dvd_of_eval ![0,0,1,1] (by simp) (by simp)) (hnot_dvd_of_eval ![0,0,1,1] (by simp) (by simp)) 4
      have e40_0010 := hl40 ![0,0,1,0]
      have e14_0011 := hl14 ![0,0,1,1]; have e14_0010 := hl14 ![0,0,1,0]; have e14_0001 := hl14 ![0,0,0,1]
      simp only [eval_paDvdFaceG_two_expand, hND01, hND02, hND03, hND12, hND13, hND23,
        hb1_01, hb1_02, hb1_03, hb1_12, hb1_13, hb1_23, rLin, Fin.sum_univ_six, Fin.sum_univ_four,
        map_mul, map_sub, eval_C, eval_X, starVec, edge5Of, faceW2Edge_0_0, faceW2Edge_0_1, faceW2Edge_0_2, faceW2Edge_0_3, faceW2Edge_0_4, faceW2Edge_0_5, faceW2Edge_1_0, faceW2Edge_1_1, faceW2Edge_1_2, faceW2Edge_1_3, faceW2Edge_1_4, faceW2Edge_1_5, faceW2Edge_4_0, faceW2Edge_4_1, faceW2Edge_4_2, faceW2Edge_4_3, faceW2Edge_4_4, faceW2Edge_4_5, mkEdge5,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e40_0010 e14_0011 e14_0010 e14_0001
      simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff] at e40_0010 e14_0011 e14_0010 e14_0001
      have h10 : (1 : K) = 0 := by linear_combination e14_0010 - e14_0011 - e40_0010
      exact one_ne_zero h10
    · -- (2, 3): ks ∈ {4, 3}, alt = b2
      have halt : altPoly = b2Poly := by simp [altPoly]
      simp only [halt] at hND01 hND02 hND03 hND12 hND13 hND23
      have hA4 : aeval (starSub (K := K) 4) (paDvdFaceG 2 ND 2 3 1 4) = (X 0 - X 2) * (X 1 - X 3) :=
        hstar_eq_of_eval ND 4 _ fun v ↦ by
          simp only [eval_paDvdFaceG_two_expand, hND01, hND02, hND03, hND12, hND13, hND23,
            hb2_01, hb2_02, hb2_03, hb2_12, hb2_13, hb2_23, rLin, Fin.sum_univ_six, Fin.sum_univ_four,
            map_mul, map_sub, eval_C, eval_X, starVec, edge5Of, faceW2Edge_4_0, faceW2Edge_4_1, faceW2Edge_4_2, faceW2Edge_4_3, faceW2Edge_4_4, faceW2Edge_4_5, mkEdge5]; simp; ring
      have hB4 : aeval (starSub (K := K) 4) (paDvdFaceG 2 NB 2 3 1 4) = (X 2 - X 3) * (X 0 - X 1) :=
        hstar_eq_of_eval NB 4 _ fun v ↦ by
          simp only [eval_paDvdFaceG_two_expand, hNB01, hNB02, hNB03, hNB12, hNB13, hNB23, pairB33,
            remPair, rLin, Fin.sum_univ_six, Fin.sum_univ_four, map_mul, map_sub, eval_C, eval_X,
            starVec, edge5Of, faceW2Edge_4_0, faceW2Edge_4_1, faceW2Edge_4_2, faceW2Edge_4_3, faceW2Edge_4_4, faceW2Edge_4_5, mkEdge5]; simp; ring
      have hA3 : aeval (starSub (K := K) 3) (paDvdFaceG 2 ND 2 3 1 3) = (X 1 + X 3) * (X 0 - X 2) :=
        hstar_eq_of_eval ND 3 _ fun v ↦ by
          simp only [eval_paDvdFaceG_two_expand, hND01, hND02, hND03, hND12, hND13, hND23,
            hb2_01, hb2_02, hb2_03, hb2_12, hb2_13, hb2_23, rLin, Fin.sum_univ_six, Fin.sum_univ_four,
            map_mul, map_sub, map_add, eval_C, eval_X, starVec, edge5Of, faceW2Edge_3_0, faceW2Edge_3_1, faceW2Edge_3_2, faceW2Edge_3_3, faceW2Edge_3_4, faceW2Edge_3_5, mkEdge5]; simp; ring
      have hB3 : aeval (starSub (K := K) 3) (paDvdFaceG 2 NB 2 3 1 3) = (X 2 + X 3) * (X 0 - X 1) :=
        hstar_eq_of_eval NB 3 _ fun v ↦ by
          simp only [eval_paDvdFaceG_two_expand, hNB01, hNB02, hNB03, hNB12, hNB13, hNB23, pairB33,
            remPair, rLin, Fin.sum_univ_six, Fin.sum_univ_four, map_mul, map_sub, map_add, eval_C,
            eval_X, starVec, edge5Of, faceW2Edge_3_0, faceW2Edge_3_1, faceW2Edge_3_2, faceW2Edge_3_3, faceW2Edge_3_4, faceW2Edge_3_5, mkEdge5]; simp; ring
      obtain ⟨l43, hl43⟩ := hget_prop 4 hA4 hB4
        (hne_of_eval ![1,0,0,0] (by simp)) (hne_of_eval ![0,1,0,0] (by simp)) (hhom1_sub 0 2) (hhom1_sub 1 3)
        (hnot_dvd_of_eval ![1,0,1,0] (by simp) (by simp)) (hnot_dvd_of_eval ![1,0,1,0] (by simp) (by simp))
        (hnot_dvd_of_eval ![0,1,0,1] (by simp) (by simp)) (hnot_dvd_of_eval ![0,1,0,1] (by simp) (by simp)) 3
      obtain ⟨l42, hl42⟩ := hget_prop 4 hA4 hB4
        (hne_of_eval ![1,0,0,0] (by simp)) (hne_of_eval ![0,1,0,0] (by simp)) (hhom1_sub 0 2) (hhom1_sub 1 3)
        (hnot_dvd_of_eval ![1,0,1,0] (by simp) (by simp)) (hnot_dvd_of_eval ![1,0,1,0] (by simp) (by simp))
        (hnot_dvd_of_eval ![0,1,0,1] (by simp) (by simp)) (hnot_dvd_of_eval ![0,1,0,1] (by simp) (by simp)) 2
      obtain ⟨l40, hl40⟩ := hget_prop 4 hA4 hB4
        (hne_of_eval ![1,0,0,0] (by simp)) (hne_of_eval ![0,1,0,0] (by simp)) (hhom1_sub 0 2) (hhom1_sub 1 3)
        (hnot_dvd_of_eval ![1,0,1,0] (by simp) (by simp)) (hnot_dvd_of_eval ![1,0,1,0] (by simp) (by simp))
        (hnot_dvd_of_eval ![0,1,0,1] (by simp) (by simp)) (hnot_dvd_of_eval ![0,1,0,1] (by simp) (by simp)) 0
      obtain ⟨l32, hl32⟩ := hget_prop 3 hA3 hB3
        (hne_of_eval ![0,1,0,0] (by simp)) (hne_of_eval ![1,0,0,0] (by simp)) (hhom1_add 1 3) (hhom1_sub 0 2)
        (hnot_dvd_of_eval ![0,1,0,-1] (by simp) (by simp)) (hnot_dvd_of_eval ![0,1,0,-1] (by simp) (by simp))
        (hnot_dvd_of_eval ![1,0,1,0] (by simp) (by simp)) (hnot_dvd_of_eval ![1,0,1,0] (by simp) (by simp)) 2
      obtain ⟨l30, hl30⟩ := hget_prop 3 hA3 hB3
        (hne_of_eval ![0,1,0,0] (by simp)) (hne_of_eval ![1,0,0,0] (by simp)) (hhom1_add 1 3) (hhom1_sub 0 2)
        (hnot_dvd_of_eval ![0,1,0,-1] (by simp) (by simp)) (hnot_dvd_of_eval ![0,1,0,-1] (by simp) (by simp))
        (hnot_dvd_of_eval ![1,0,1,0] (by simp) (by simp)) (hnot_dvd_of_eval ![1,0,1,0] (by simp) (by simp)) 0
      have e43_0101 := hl43 ![0,1,0,1]; have e43_0100 := hl43 ![0,1,0,0]; have e43_0001 := hl43 ![0,0,0,1]
      have e32_0100 := hl32 ![0,1,0,0]
      have e40_0001 := hl40 ![0,0,0,1]
      have e42_0110 := hl42 ![0,1,1,0]; have e42_0100 := hl42 ![0,1,0,0]; have e42_0010 := hl42 ![0,0,1,0]
      have e42_0011 := hl42 ![0,0,1,1]; have e42_0001 := hl42 ![0,0,0,1]
      have e30_0010 := hl30 ![0,0,1,0]
      have e32_0110 := hl32 ![0,1,1,0]; have e32_0010 := hl32 ![0,0,1,0]
      have e32_0011 := hl32 ![0,0,1,1]; have e32_0001 := hl32 ![0,0,0,1]
      simp only [eval_paDvdFaceG_two_expand, hND01, hND02, hND03, hND12, hND13, hND23,
        hb2_01, hb2_02, hb2_03, hb2_12, hb2_13, hb2_23, rLin, Fin.sum_univ_six, Fin.sum_univ_four,
        map_mul, map_sub, eval_C, eval_X, starVec, edge5Of, faceW2Edge_0_0, faceW2Edge_0_1, faceW2Edge_0_2, faceW2Edge_0_3, faceW2Edge_0_4, faceW2Edge_0_5, faceW2Edge_2_0, faceW2Edge_2_1, faceW2Edge_2_2, faceW2Edge_2_3, faceW2Edge_2_4, faceW2Edge_2_5, faceW2Edge_3_0, faceW2Edge_3_1, faceW2Edge_3_2, faceW2Edge_3_3, faceW2Edge_3_4, faceW2Edge_3_5, faceW2Edge_4_0, faceW2Edge_4_1, faceW2Edge_4_2, faceW2Edge_4_3, faceW2Edge_4_4, faceW2Edge_4_5, mkEdge5,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e43_0101 e43_0100 e43_0001 e32_0100 e40_0001
      simp only [eval_paDvdFaceG_two_expand, hND01, hND02, hND03, hND12, hND13, hND23,
        hb2_01, hb2_02, hb2_03, hb2_12, hb2_13, hb2_23, rLin, Fin.sum_univ_six, Fin.sum_univ_four,
        map_mul, map_sub, eval_C, eval_X, starVec, edge5Of, faceW2Edge_2_0, faceW2Edge_2_1, faceW2Edge_2_2, faceW2Edge_2_3, faceW2Edge_2_4, faceW2Edge_2_5, faceW2Edge_4_0, faceW2Edge_4_1, faceW2Edge_4_2, faceW2Edge_4_3, faceW2Edge_4_4, faceW2Edge_4_5, mkEdge5,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e42_0110 e42_0100 e42_0010 e42_0011 e42_0001
      simp only [eval_paDvdFaceG_two_expand, hND01, hND02, hND03, hND12, hND13, hND23,
        hb2_01, hb2_02, hb2_03, hb2_12, hb2_13, hb2_23, rLin, Fin.sum_univ_six, Fin.sum_univ_four,
        map_mul, map_sub, eval_C, eval_X, starVec, edge5Of, faceW2Edge_0_0, faceW2Edge_0_1, faceW2Edge_0_2, faceW2Edge_0_3, faceW2Edge_0_4, faceW2Edge_0_5, faceW2Edge_2_0, faceW2Edge_2_1, faceW2Edge_2_2, faceW2Edge_2_3, faceW2Edge_2_4, faceW2Edge_2_5, faceW2Edge_3_0, faceW2Edge_3_1, faceW2Edge_3_2, faceW2Edge_3_3, faceW2Edge_3_4, faceW2Edge_3_5, mkEdge5,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at e30_0010 e32_0110 e32_0010 e32_0011 e32_0001
      simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff] at e43_0101 e43_0100 e43_0001 e32_0100 e40_0001
      simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff] at e42_0110 e42_0100 e42_0010 e42_0011 e42_0001
      simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff] at e30_0010 e32_0110 e32_0010 e32_0011 e32_0001
      have h10 : (1 : K) = 0 := by
        linear_combination e40_0001 - e42_0011 - e42_0110 - e43_0101 - 2 * e43_0100 +
          e32_0011 + e32_0110 - e30_0010
      exact one_ne_zero h10

/-- Explicit inverse of the `(r, f)` change of coordinates at `k₀ = goodK0 q₁ q₂`:
maps `(rv, fv)` to an `Edge5 → K` vector `u` with `u (faceW2Edge k₀ s) = fv s` and
`eval u (rLin q₁ q₂ 1 (k₀.succAbove m)) = rv m`! -/
def rfVec (q₁ q₂ : Fin 4) (rv : Fin 4 → K) (fv : Fin 6 → K) : Edge5 → K := fun e ↦
  let k₀ := goodK0 q₁ q₂
  if e = faceW2Edge k₀ 0 then fv 0
  else if e = faceW2Edge k₀ 1 then fv 1
  else if e = faceW2Edge k₀ 2 then fv 2
  else if e = faceW2Edge k₀ 3 then fv 3
  else if e = faceW2Edge k₀ 4 then fv 4
  else if e = faceW2Edge k₀ 5 then fv 5
  else if q₁ = 0 ∧ q₂ = 1 then
    if e = edge5Of 0 0 then fv 0 + rv 0
    else if e = edge5Of 0 1 then fv 0 + rv 1
    else if e = edge5Of 0 2 then fv 1 + rv 2
    else fv 2 + rv 3
  else if q₁ = 0 ∧ q₂ = 2 then
    if e = edge5Of 0 0 then fv 1 + rv 0
    else if e = edge5Of 0 1 then fv 3 + rv 1
    else if e = edge5Of 0 2 then fv 3 + rv 2
    else fv 4 + rv 3
  else if q₁ = 0 ∧ q₂ = 3 then
    if e = edge5Of 0 0 then fv 2 + rv 0
    else if e = edge5Of 0 1 then fv 4 + rv 1
    else if e = edge5Of 0 2 then fv 5 + rv 2
    else fv 5 + rv 3
  else if q₁ = 1 ∧ q₂ = 2 then
    if e = edge5Of 2 0 then fv 1 + rv 0
    else if e = edge5Of 2 1 then fv 3 + rv 1
    else if e = edge5Of 2 2 then fv 3 - rv 2
    else fv 4 - rv 3
  else if q₁ = 1 ∧ q₂ = 3 then
    if e = edge5Of 4 0 then fv 1 - rv 0
    else if e = edge5Of 4 1 then fv 3 - rv 1
    else if e = edge5Of 4 2 then fv 3 - rv 2
    else fv 4 - rv 3
  else
    if e = edge5Of 4 0 then fv 2 - rv 0
    else if e = edge5Of 4 1 then fv 4 - rv 1
    else if e = edge5Of 4 2 then fv 5 - rv 2
    else fv 5 - rv 3

private theorem rfVec_face {q₁ q₂ : Fin 4} (_hlt : q₁ < q₂) (rv : Fin 4 → K) (fv : Fin 6 → K) (s : Fin 6) :
    rfVec q₁ q₂ rv fv (faceW2Edge (goodK0 q₁ q₂) s) = fv s := by
  fin_cases s <;> simp [rfVec, (faceW2Edge_injective _).eq_iff]

private theorem rfVec_rLin {q₁ q₂ : Fin 4} (hlt : q₁ < q₂) (rv : Fin 4 → K) (fv : Fin 6 → K) (m : Fin 4) :
    eval (rfVec q₁ q₂ rv fv) (rLin q₁ q₂ 1 ((goodK0 q₁ q₂).succAbove m)) = rv m := by
  rcases fin4_lt_cases hlt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    fin_cases m <;>
    simp [rLin, rfVec, goodK0, edge5Of, mkEdge5]

/-- Parameterize a normalized `N` (`N ∅ M = pairB33 q₁ q₂ M`) from a factorization
`paDvdFaceG 2 N q₁ q₂ 1 k₀ = H_q * H_rem` in the `(r, f)` basis! -/
theorem pa_dvd_B2_param_of_fac {q₁ q₂ : Fin 4} (hlt : q₁ < q₂)
    {N : Finset (Fin 6) → Finset (Fin 4) → K}
    (hN33 : ∀ M : Finset (Fin 4), M.card = 2 → N ∅ M = pairB33 q₁ q₂ M)
    (hq hr : Fin 6 → K)
    (hfac : paDvdFaceG 2 N q₁ q₂ 1 (goodK0 q₁ q₂) =
      (rLin q₁ q₂ 1 ((goodK0 q₁ q₂).succAbove q₁) - rLin q₁ q₂ 1 ((goodK0 q₁ q₂).succAbove q₂) +
       ∑ s : Fin 6, MvPolynomial.C (hq s) * X (faceW2Edge (goodK0 q₁ q₂) s)) *
      (rLin q₁ q₂ 1 ((goodK0 q₁ q₂).succAbove (remPair q₁ q₂).1) -
       rLin q₁ q₂ 1 ((goodK0 q₁ q₂).succAbove (remPair q₁ q₂).2) +
       ∑ s : Fin 6, MvPolynomial.C (hr s) * X (faceW2Edge (goodK0 q₁ q₂) s))) :
    (∀ s : Fin 6, N {s} {(remPair q₁ q₂).1} = hq s ∧ N {s} {(remPair q₁ q₂).2} = -hq s ∧
      N {s} {q₁} = hr s ∧ N {s} {q₂} = -hr s ∧ hq s * hr s = 0) ∧
    (∀ s t : Fin 6, s < t → N {s, t} ∅ = hq s * hr t + hq t * hr s) := by
  let ma := (remPair q₁ q₂).1
  let mb := (remPair q₁ q₂).2
  have hN01 := hN33 {0, 1} (by decide); have hN02 := hN33 {0, 2} (by decide)
  have hN03 := hN33 {0, 3} (by decide); have hN12 := hN33 {1, 2} (by decide)
  have hN13 := hN33 {1, 3} (by decide); have hN23 := hN33 {2, 3} (by decide)
  have hev_rf (rv : Fin 4 → K) (fv : Fin 6 → K) :
      (N {0, 1} ∅ * fv 0 * fv 1 + N {0, 2} ∅ * fv 0 * fv 2 + N {0, 3} ∅ * fv 0 * fv 3 +
       N {0, 4} ∅ * fv 0 * fv 4 + N {0, 5} ∅ * fv 0 * fv 5 + N {1, 2} ∅ * fv 1 * fv 2 +
       N {1, 3} ∅ * fv 1 * fv 3 + N {1, 4} ∅ * fv 1 * fv 4 + N {1, 5} ∅ * fv 1 * fv 5 +
       N {2, 3} ∅ * fv 2 * fv 3 + N {2, 4} ∅ * fv 2 * fv 4 + N {2, 5} ∅ * fv 2 * fv 5 +
       N {3, 4} ∅ * fv 3 * fv 4 + N {3, 5} ∅ * fv 3 * fv 5 + N {4, 5} ∅ * fv 4 * fv 5) +
      (∑ s : Fin 6, ∑ m : Fin 4, N {s} {m} * fv s * rv m) +
      (N ∅ {0, 1} * rv 0 * rv 1 + N ∅ {0, 2} * rv 0 * rv 2 + N ∅ {0, 3} * rv 0 * rv 3 +
       N ∅ {1, 2} * rv 1 * rv 2 + N ∅ {1, 3} * rv 1 * rv 3 + N ∅ {2, 3} * rv 2 * rv 3) =
      (rv q₁ - rv q₂ + ∑ s : Fin 6, hq s * fv s) *
      (rv ma - rv mb + ∑ s : Fin 6, hr s * fv s) := by
    have h := congrArg (MvPolynomial.eval (rfVec q₁ q₂ rv fv)) hfac
    rw [eval_paDvdFaceG_two_expand] at h
    simpa only [map_mul, map_add, map_sub, map_sum, eval_C, eval_X, rfVec_face hlt, rfVec_rLin hlt] using h
  have hsq (s : Fin 6) : hq s * hr s = 0 := by
    have h := hev_rf 0 (fun i ↦ if i = s then (1 : K) else 0)
    fin_cases s <;> (simp only [Pi.zero_apply, Fin.sum_univ_six, Fin.sum_univ_four] at h; simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff] at h; exact h.symm)
  have h23 (s : Fin 6) :
      N {s} {ma} = hq s ∧ N {s} {mb} = -hq s ∧ N {s} {q₁} = hr s ∧ N {s} {q₂} = -hr s := by
    have hget (m : Fin 4) := hev_rf (fun i ↦ if i = m then (1 : K) else 0) (fun i ↦ if i = s then (1 : K) else 0)
    have hs := hsq s
    have hval (m : Fin 4) : N {s} {m} =
        ((if m = q₁ then (1 : K) else 0) - (if m = q₂ then 1 else 0) + hq s) *
        ((if m = ma then 1 else 0) - (if m = mb then 1 else 0) + hr s) - hq s * hr s := by
      have h := hget m
      have h0 : (N {0, 1} ∅ * (if (0 : Fin 6) = s then 1 else 0) * (if (1 : Fin 6) = s then 1 else 0) +
          N {0, 2} ∅ * (if (0 : Fin 6) = s then 1 else 0) * (if (2 : Fin 6) = s then 1 else 0) +
          N {0, 3} ∅ * (if (0 : Fin 6) = s then 1 else 0) * (if (3 : Fin 6) = s then 1 else 0) +
          N {0, 4} ∅ * (if (0 : Fin 6) = s then 1 else 0) * (if (4 : Fin 6) = s then 1 else 0) +
          N {0, 5} ∅ * (if (0 : Fin 6) = s then 1 else 0) * (if (5 : Fin 6) = s then 1 else 0) +
          N {1, 2} ∅ * (if (1 : Fin 6) = s then 1 else 0) * (if (2 : Fin 6) = s then 1 else 0) +
          N {1, 3} ∅ * (if (1 : Fin 6) = s then 1 else 0) * (if (3 : Fin 6) = s then 1 else 0) +
          N {1, 4} ∅ * (if (1 : Fin 6) = s then 1 else 0) * (if (4 : Fin 6) = s then 1 else 0) +
          N {1, 5} ∅ * (if (1 : Fin 6) = s then 1 else 0) * (if (5 : Fin 6) = s then 1 else 0) +
          N {2, 3} ∅ * (if (2 : Fin 6) = s then 1 else 0) * (if (3 : Fin 6) = s then 1 else 0) +
          N {2, 4} ∅ * (if (2 : Fin 6) = s then 1 else 0) * (if (4 : Fin 6) = s then 1 else 0) +
          N {2, 5} ∅ * (if (2 : Fin 6) = s then 1 else 0) * (if (5 : Fin 6) = s then 1 else 0) +
          N {3, 4} ∅ * (if (3 : Fin 6) = s then 1 else 0) * (if (4 : Fin 6) = s then 1 else 0) +
          N {3, 5} ∅ * (if (3 : Fin 6) = s then 1 else 0) * (if (5 : Fin 6) = s then 1 else 0) +
          N {4, 5} ∅ * (if (4 : Fin 6) = s then 1 else 0) * (if (5 : Fin 6) = s then 1 else 0) : K) = 0 := by
        fin_cases s <;> simp
      have h3 : (N ∅ {0, 1} * (if (0 : Fin 4) = m then 1 else 0) * (if (1 : Fin 4) = m then 1 else 0) +
          N ∅ {0, 2} * (if (0 : Fin 4) = m then 1 else 0) * (if (2 : Fin 4) = m then 1 else 0) +
          N ∅ {0, 3} * (if (0 : Fin 4) = m then 1 else 0) * (if (3 : Fin 4) = m then 1 else 0) +
          N ∅ {1, 2} * (if (1 : Fin 4) = m then 1 else 0) * (if (2 : Fin 4) = m then 1 else 0) +
          N ∅ {1, 3} * (if (1 : Fin 4) = m then 1 else 0) * (if (3 : Fin 4) = m then 1 else 0) +
          N ∅ {2, 3} * (if (2 : Fin 4) = m then 1 else 0) * (if (3 : Fin 4) = m then 1 else 0) : K) = 0 := by
        fin_cases m <;> simp
      rw [h0, zero_add, h3, add_zero] at h
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
      have heq1 : (if q₁ = m then (1 : K) else 0) = if m = q₁ then 1 else 0 := by simp [eq_comm]
      have heq2 : (if q₂ = m then (1 : K) else 0) = if m = q₂ then 1 else 0 := by simp [eq_comm]
      have heq3 : (if ma = m then (1 : K) else 0) = if m = ma then 1 else 0 := by simp [eq_comm]
      have heq4 : (if mb = m then (1 : K) else 0) = if m = mb then 1 else 0 := by simp [eq_comm]
      rw [heq1, heq2, heq3, heq4] at h
      linear_combination h + hs
    have hq1_ne_q2 : q₁ ≠ q₂ := ne_of_lt hlt
    have hma_ne_mb : ma ≠ mb := by dsimp only [ma, mb]; rcases fin4_lt_cases hlt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hma_ne_q1 : ma ≠ q₁ := by dsimp only [ma]; rcases fin4_lt_cases hlt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hma_ne_q2 : ma ≠ q₂ := by dsimp only [ma]; rcases fin4_lt_cases hlt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hmb_ne_q1 : mb ≠ q₁ := by dsimp only [mb]; rcases fin4_lt_cases hlt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hmb_ne_q2 : mb ≠ q₂ := by dsimp only [mb]; rcases fin4_lt_cases hlt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    refine ⟨?_, ?_, ?_, ?_⟩
    · have := hval ma; simp [hma_ne_q1, hma_ne_q2, hma_ne_mb] at this; linear_combination this
    · have := hval mb; simp [hmb_ne_q1, hmb_ne_q2, hma_ne_mb.symm] at this; linear_combination this
    · have := hval q₁; simp [hq1_ne_q2, hma_ne_q1.symm, hmb_ne_q1.symm] at this; linear_combination this
    · have := hval q₂; simp [hq1_ne_q2.symm, hma_ne_q2.symm, hmb_ne_q2.symm] at this; linear_combination this
  have h22 (s t : Fin 6) (hst : s < t) : N {s, t} ∅ = hq s * hr t + hq t * hr s := by
    have h := hev_rf 0 (fun i ↦ (if i = s then (1 : K) else 0) + (if i = t then 1 else 0))
    have hs := hsq s; have ht := hsq t
    have hst_cases :
        (s = 0 ∧ t = 1) ∨ (s = 0 ∧ t = 2) ∨ (s = 0 ∧ t = 3) ∨ (s = 0 ∧ t = 4) ∨ (s = 0 ∧ t = 5) ∨
        (s = 1 ∧ t = 2) ∨ (s = 1 ∧ t = 3) ∨ (s = 1 ∧ t = 4) ∨ (s = 1 ∧ t = 5) ∨
        (s = 2 ∧ t = 3) ∨ (s = 2 ∧ t = 4) ∨ (s = 2 ∧ t = 5) ∨
        (s = 3 ∧ t = 4) ∨ (s = 3 ∧ t = 5) ∨ (s = 4 ∧ t = 5) := by clear * - hst; revert s t hst; decide
    rcases hst_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · simp only [Pi.zero_apply, Fin.sum_univ_six, Fin.sum_univ_four] at h
        simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff] at h; linear_combination h + hs + ht
  exact ⟨fun s ↦ ⟨(h23 s).1, (h23 s).2.1, (h23 s).2.2.1, (h23 s).2.2.2, hsq s⟩, h22⟩

/-- Canonical `P_red_rem` normalized coefficient predicate on `(0, 1)` and `(2, 3)`:
`(z₀ - z₁ + w₁ - w₃) * (z₂ - z₃)` on `(0, 1)` and `(z₂ - z₃ - w₃ + w₄) * (z₀ - z₁)` on `(2, 3)`. -/
def IsPRedRemNorm (q₁ q₂ : Fin 4) (N : Finset (Fin 6) → Finset (Fin 4) → K) : Prop :=
  ((q₁ = 0 ∧ q₂ = 1) ∧
    (∀ s : Fin 6, N {s} {2} = (if s = 1 then 1 else if s = 3 then -1 else 0)) ∧
    (∀ s : Fin 6, N {s} {3} = -(if s = 1 then 1 else if s = 3 then -1 else 0)) ∧
    (∀ s : Fin 6, N {s} {0} = 0) ∧
    (∀ s : Fin 6, N {s} {1} = 0) ∧
    (∀ s t : Fin 6, s < t → N {s, t} ∅ = 0)) ∨
  ((q₁ = 2 ∧ q₂ = 3) ∧
    (∀ s : Fin 6, N {s} {0} = (if s = 3 then -1 else if s = 4 then 1 else 0)) ∧
    (∀ s : Fin 6, N {s} {1} = -(if s = 3 then -1 else if s = 4 then 1 else 0)) ∧
    (∀ s : Fin 6, N {s} {2} = 0) ∧
    (∀ s : Fin 6, N {s} {3} = 0) ∧
    (∀ s t : Fin 6, s < t → N {s, t} ∅ = 0))

set_option maxHeartbeats 800000 in
/-- **Obstruction 3 (`pa_dvd_B2_rem_factor_unique`)**:
If `H_rem = (r_{ma} - r_{mb}) + ∑ hr_s f_s` divides `paDvdFaceG 2 N q₁ q₂ 1 k` for all `k : Fin 5`
(under layer sums `∑ s, N {s} {m} = 0`), then all 4 middle pairs `(0,2),(0,3),(1,2),(1,3)` are
IMPOSSIBLE, and `(0,1)` / `(2,3)` are UNIQUELY pinned to `IsPRedRemNorm q₁ q₂ N`! -/
theorem pa_dvd_B2_rem_factor_unique [CharZero K] {q₁ q₂ : Fin 4} (hlt : q₁ < q₂)
    {N : Finset (Fin 6) → Finset (Fin 4) → K}
    (hN33 : ∀ M : Finset (Fin 4), M.card = 2 → N ∅ M = pairB33 q₁ q₂ M)
    (hN_lsum : ∀ m : Fin 4, ∑ s : Fin 6, N {s} {m} = 0)
    (hq hr : Fin 6 → K)
    (hfac : paDvdFaceG 2 N q₁ q₂ 1 (goodK0 q₁ q₂) =
      (rLin q₁ q₂ 1 ((goodK0 q₁ q₂).succAbove q₁) - rLin q₁ q₂ 1 ((goodK0 q₁ q₂).succAbove q₂) +
       ∑ s : Fin 6, MvPolynomial.C (hq s) * X (faceW2Edge (goodK0 q₁ q₂) s)) *
      (rLin q₁ q₂ 1 ((goodK0 q₁ q₂).succAbove (remPair q₁ q₂).1) -
       rLin q₁ q₂ 1 ((goodK0 q₁ q₂).succAbove (remPair q₁ q₂).2) +
       ∑ s : Fin 6, MvPolynomial.C (hr s) * X (faceW2Edge (goodK0 q₁ q₂) s)))
    (hdvd : ∀ k : Fin 5,
      (rLin q₁ q₂ 1 ((goodK0 q₁ q₂).succAbove (remPair q₁ q₂).1) -
       rLin q₁ q₂ 1 ((goodK0 q₁ q₂).succAbove (remPair q₁ q₂).2) +
       ∑ s : Fin 6, MvPolynomial.C (hr s) * X (faceW2Edge (goodK0 q₁ q₂) s)) ∣
      paDvdFaceG 2 N q₁ q₂ 1 k) :
    IsPRedRemNorm q₁ q₂ N := by
  obtain ⟨h23, h22⟩ := pa_dvd_B2_param_of_fac hlt hN33 hq hr hfac
  let k₀ := goodK0 q₁ q₂
  let ma := (remPair q₁ q₂).1
  let mb := (remPair q₁ q₂).2
  let Hrem : MvPolynomial Edge5 K :=
    rLin q₁ q₂ 1 (k₀.succAbove ma) - rLin q₁ q₂ 1 (k₀.succAbove mb) +
    ∑ s : Fin 6, MvPolynomial.C (hr s) * X (faceW2Edge k₀ s)
  have hzero_rem (m : Fin 4) (hm : m = ma ∨ m = mb) :
      paDvdFaceG 2 N q₁ q₂ 1 (k₀.succAbove m) = 0 := by
    obtain ⟨Q, hQ⟩ := hdvd (k₀.succAbove m)
    have hpd := congrArg (pderiv (edge5Of k₀ m)) hQ
    rw [pderiv_paDvdFaceG_rem_eq_zero hlt 1 2 N hm, pderiv_mul] at hpd
    have hne_ab : ma ≠ mb := by
      dsimp only [ma, mb]; rcases fin4_lt_cases hlt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hpd_H : pderiv (edge5Of k₀ m) Hrem =
        MvPolynomial.C (if m = ma then starSign q₁ q₂ ma else -starSign q₁ q₂ mb) := by
      rcases hm with rfl | rfl
      · simp only [Hrem, k₀, ↓reduceIte, map_add, map_sub, map_sum, pderiv_rLin_star hlt (1 : K),
          hne_ab.symm, pderiv_C_mul, pderiv_faceW2Edge_star, mul_zero, one_mul, sub_zero,
          Finset.sum_const_zero, add_zero]
      · simp only [Hrem, k₀, hne_ab, hne_ab.symm, ↓reduceIte, map_add, map_sub, map_sum, pderiv_rLin_star hlt (1 : K),
          pderiv_C_mul, pderiv_faceW2Edge_star, mul_zero, one_mul, zero_sub,
          Finset.sum_const_zero, add_zero, map_neg]
    by_cases hQ0 : Q = 0
    · rw [hQ, hQ0, mul_zero]
    · have hH_ne : Hrem ≠ 0 := by
        intro h0
        have hev := congrArg (MvPolynomial.eval (rfVec q₁ q₂ (fun i ↦ if i = ma then (1 : K) else 0) 0)) h0
        simp only [Hrem, k₀, map_zero, map_add, map_sub, map_sum, map_mul, eval_C, eval_X,
          rfVec_rLin hlt, rfVec_face hlt, Pi.zero_apply, ↓reduceIte, hne_ab.symm,
          sub_zero, mul_zero, Finset.sum_const_zero, add_zero] at hev
        exact one_ne_zero hev
      have hH_hom : Hrem.IsHomogeneous 1 := by
        have hr_hom (j : Fin 5) : (rLin (K := K) q₁ q₂ 1 j).IsHomogeneous 1 := by
          unfold rLin
          simpa using (MvPolynomial.isHomogeneous_C Edge5 (1 : K)).mul
            ((MvPolynomial.isHomogeneous_X K _).sub (MvPolynomial.isHomogeneous_X K _))
        refine ((hr_hom _).sub (hr_hom _)).add (MvPolynomial.IsHomogeneous.sum _ _ _ fun s _ ↦ ?_)
        simpa using (MvPolynomial.isHomogeneous_C Edge5 _).mul (MvPolynomial.isHomogeneous_X K _)
      have hQ_hom : Q.IsHomogeneous 1 :=
        isHomogeneous_left_of_mul (k := 1) (m := 1) hH_ne hH_hom
          (by rw [mul_comm, ← hQ]; exact paDvdFaceG_isHomogeneous 2 N q₁ q₂ 1 _)
      have hpdQ_const : pderiv (edge5Of k₀ m) (pderiv (edge5Of k₀ m) Q) = 0 := by
        have h1 : pderiv (edge5Of k₀ m) Q = MvPolynomial.C (Q.coeff (Finsupp.single (edge5Of k₀ m) 1)) := by
          conv_lhs => rw [Q.as_sum]
          rw [map_sum, Finset.sum_eq_single (Finsupp.single (edge5Of k₀ m) 1)]
          · rw [monomial_eq, Finsupp.prod_single_index (by simp), pow_one, pderiv_C_mul, pderiv_X,
              Pi.single_eq_same, mul_one]
          · intro d hd hne
            have hd1 : ∑ i ∈ d.support, d i = 1 := by
              simpa [Finsupp.weight_apply, Finsupp.sum] using hQ_hom (MvPolynomial.mem_support_iff.mp hd)
            have hde0 : d (edge5Of k₀ m) = 0 := by
              by_contra hpos
              have hmem : edge5Of k₀ m ∈ d.support := Finsupp.mem_support_iff.mpr hpos
              have hde1 : d (edge5Of k₀ m) = 1 := by have := Finset.add_sum_erase d.support d hmem; omega
              have hrest : ∑ i ∈ d.support.erase (edge5Of k₀ m), d i = 0 := by
                have := Finset.add_sum_erase d.support d hmem; omega
              apply hne; ext i
              by_cases hi : i = edge5Of k₀ m
              · subst hi; simp [hde1]
              · rw [Finsupp.single_eq_of_ne hi]; by_contra hdi
                have hle := Finset.single_le_sum (f := fun j ↦ d j) (fun _ _ ↦ Nat.zero_le _)
                  (Finset.mem_erase.mpr ⟨hi, Finsupp.mem_support_iff.mpr hdi⟩)
                omega
            rw [monomial_eq, pderiv_C_mul]
            have hpr0 : pderiv (edge5Of k₀ m) (d.prod fun n e ↦ (X n : MvPolynomial Edge5 K) ^ e) = 0 := by
              rw [Finsupp.prod]
              have hind : ∀ s : Finset Edge5, edge5Of k₀ m ∉ s →
                  pderiv (edge5Of k₀ m) (∏ i ∈ s, (X i : MvPolynomial Edge5 K) ^ d i) = 0 := by
                intro s; induction s using Finset.induction_on with
                | empty => intro _; simp
                | @insert i s hi ih =>
                  intro hnot
                  have hne_i : i ≠ edge5Of k₀ m := fun h ↦ hnot (h ▸ Finset.mem_insert_self i s)
                  have hnot_s : edge5Of k₀ m ∉ s := fun h ↦ hnot (Finset.mem_insert_of_mem h)
                  rw [Finset.prod_insert hi, pderiv_mul, ih hnot_s, mul_zero, add_zero,
                    pderiv_pow, pderiv_X, Pi.single_eq_of_ne hne_i, mul_zero, zero_mul]
              exact hind d.support (Finsupp.notMem_support_iff.mpr hde0)
            rw [hpr0, mul_zero]
          · intro hnot
            rw [MvPolynomial.notMem_support_iff.mp hnot, map_zero, map_zero]
        rw [h1, pderiv_C]
      have hpd2 := congrArg (pderiv (edge5Of k₀ m)) hpd
      rw [map_zero, map_add, pderiv_mul, pderiv_mul, hpd_H, pderiv_C, zero_mul, zero_add,
        hpdQ_const, mul_zero, add_zero] at hpd2
      have h2c : (MvPolynomial.C (2 * (if m = ma then starSign q₁ q₂ ma else -starSign q₁ q₂ mb)) :
          MvPolynomial Edge5 K) * pderiv (edge5Of k₀ m) Q = 0 := by
        simp only [map_mul, map_ofNat] at hpd2 ⊢; linear_combination -hpd2
      have hsc : (if m = ma then starSign (K := K) q₁ q₂ ma else -starSign q₁ q₂ mb) ≠ 0 := by
        split_ifs
        · exact starSign_ne_zero q₁ q₂ ma
        · exact neg_ne_zero.mpr (starSign_ne_zero q₁ q₂ mb)
      have h2ne : (MvPolynomial.C (2 * (if m = ma then starSign q₁ q₂ ma else -starSign q₁ q₂ mb)) :
          MvPolynomial Edge5 K) ≠ 0 := fun h0 ↦
        mul_ne_zero two_ne_zero hsc (MvPolynomial.C_injective Edge5 K (by simpa using h0))
      have hpdQ0 : pderiv (edge5Of k₀ m) Q = 0 := (mul_eq_zero.mp h2c).resolve_left h2ne
      rw [hpd_H, hpdQ0, mul_zero, add_zero] at hpd
      have hCne : (MvPolynomial.C (if m = ma then starSign q₁ q₂ ma else -starSign q₁ q₂ mb) :
          MvPolynomial Edge5 K) ≠ 0 := fun h0 ↦
        hsc (MvPolynomial.C_injective Edge5 K (by simpa using h0))
      exact absurd ((mul_eq_zero.mp hpd.symm).resolve_left hCne) hQ0
  have hsum_hq : ∑ s : Fin 6, hq s = 0 := by
    have h := hN_lsum ma; simpa only [ma, (h23 _).1] using h
  have hsum_hr : ∑ s : Fin 6, hr s = 0 := by
    have h := hN_lsum q₁; simpa only [(h23 _).2.2.1] using h
  have hev_rem (m : Fin 4) (hm : m = ma ∨ m = mb) (u : Edge5 → K) :
      eval u (paDvdFaceG 2 N q₁ q₂ 1 (k₀.succAbove m)) = 0 := by
    rw [hzero_rem m hm, map_zero]
  have hev_H (k : Fin 5) (u : Edge5 → K) (hu : eval u Hrem = 0) :
      eval u (paDvdFaceG 2 N q₁ q₂ 1 k) = 0 := by
    obtain ⟨Q, hQ⟩ := hdvd k; rw [hQ, map_mul, hu, zero_mul]
  have hfac_eval (k : Fin 5) (u : Edge5 → K) :=
    eval_paDvdFaceG_two_of_fac hlt hN33 h23 h22 k u
  have hs0 := (h23 0).2.2.2.2; have hs1 := (h23 1).2.2.2.2; have hs2 := (h23 2).2.2.2.2
  have hs3 := (h23 3).2.2.2.2; have hs4 := (h23 4).2.2.2.2; have hs5 := (h23 5).2.2.2.2
  rcases fin4_lt_cases hlt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- (0, 1): k0 = 0, ma = 2, mb = 3, k_ma = 3, k_mb = 4, Hrem = e2 - e3 - e5 + e6 + ∑ hr_s f_s!
    let uH (v : Edge5 → K) : Edge5 → K :=
      Function.update v (edge5Of 0 2)
        (v (edge5Of 0 3) + v (mkEdge5 1 3 (by decide)) - v (mkEdge5 1 4 (by decide)) -
          ∑ s : Fin 6, hr s * v (faceW2Edge 0 s))
    have huH (v : Edge5 → K) : eval (uH v) Hrem = 0 := by
      simp only [Hrem, uH, k₀, ma, mb, goodK0, remPair, rLin, map_add, map_sub, map_mul,
        eval_C, eval_X, Fin.sum_univ_six, edge5Of, faceW2Edge_0_0, faceW2Edge_0_1, faceW2Edge_0_2, faceW2Edge_0_3, faceW2Edge_0_4, faceW2Edge_0_5, mkEdge5]
      simp [Function.update, mkEdge5]; ring
    have r3_3 := hev_rem 2 (Or.inl rfl) (fun e ↦ if e = mkEdge5 0 4 (by decide) then 1 else 0)
    have r3_6 := hev_rem 2 (Or.inl rfl) (fun e ↦ if e = mkEdge5 1 4 (by decide) then 1 else 0)
    have r3_0 := hev_rem 2 (Or.inl rfl) (fun e ↦ if e = mkEdge5 0 1 (by decide) then 1 else 0)
    have r3_1 := hev_rem 2 (Or.inl rfl) (fun e ↦ if e = mkEdge5 0 2 (by decide) then 1 else 0)
    have r3_8 := hev_rem 2 (Or.inl rfl) (fun e ↦ if e = mkEdge5 2 4 (by decide) then 1 else 0)
    have r3_03 := hev_rem 2 (Or.inl rfl) (fun e ↦ (if e = mkEdge5 0 1 (by decide) then 1 else 0) + (if e = mkEdge5 0 4 (by decide) then 1 else 0))
    have r3_38 := hev_rem 2 (Or.inl rfl) (fun e ↦ (if e = mkEdge5 0 4 (by decide) then 1 else 0) + (if e = mkEdge5 2 4 (by decide) then 1 else 0))
    have h1_0 := hev_H 1 (uH (fun e ↦ if e = mkEdge5 0 1 (by decide) then 1 else 0)) (huH _)
    have h1_1 := hev_H 1 (uH (fun e ↦ if e = mkEdge5 0 2 (by decide) then 1 else 0)) (huH _)
    have h1_3 := hev_H 1 (uH (fun e ↦ if e = mkEdge5 0 4 (by decide) then 1 else 0)) (huH _)
    have h1_5 := hev_H 1 (uH (fun e ↦ if e = mkEdge5 1 3 (by decide) then 1 else 0)) (huH _)
    have h1_01 := hev_H 1 (uH (fun e ↦ (if e = mkEdge5 0 1 (by decide) then 1 else 0) + (if e = mkEdge5 0 2 (by decide) then 1 else 0))) (huH _)
    have h1_03 := hev_H 1 (uH (fun e ↦ (if e = mkEdge5 0 1 (by decide) then 1 else 0) + (if e = mkEdge5 0 4 (by decide) then 1 else 0))) (huH _)
    have h1_05 := hev_H 1 (uH (fun e ↦ (if e = mkEdge5 0 1 (by decide) then 1 else 0) + (if e = mkEdge5 1 3 (by decide) then 1 else 0))) (huH _)
    have h2_1 := hev_H 2 (uH (fun e ↦ if e = mkEdge5 0 2 (by decide) then 1 else 0)) (huH _)
    have h2_6 := hev_H 2 (uH (fun e ↦ if e = mkEdge5 1 4 (by decide) then 1 else 0)) (huH _)
    have h2_16 := hev_H 2 (uH (fun e ↦ (if e = mkEdge5 0 2 (by decide) then 1 else 0) + (if e = mkEdge5 1 4 (by decide) then 1 else 0))) (huH _)
    simp only [hfac_eval, remPair, goodK0, rLin, k₀, uH,
      Fin.sum_univ_six, map_mul, map_sub, eval_C, eval_X, edge5Of, faceW2Edge_0_0, faceW2Edge_0_1, faceW2Edge_0_2, faceW2Edge_0_3, faceW2Edge_0_4, faceW2Edge_0_5, faceW2Edge_1_0, faceW2Edge_1_1, faceW2Edge_1_2, faceW2Edge_1_3, faceW2Edge_1_4, faceW2Edge_1_5, faceW2Edge_2_0, faceW2Edge_2_1, faceW2Edge_2_2, faceW2Edge_2_3, faceW2Edge_2_4, faceW2Edge_2_5, mkEdge5] at r3_3 r3_6 r3_0 r3_1 r3_8 r3_03 r3_38 h1_0 h1_1 h1_3 h1_5 h1_01 h1_03 h1_05 h2_1 h2_6 h2_16 hsum_hq hsum_hr
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, Function.update, mkEdge5] at r3_3 r3_6 r3_0 r3_1 r3_8 r3_03 r3_38 h1_0 h1_1 h1_3 h1_5 h1_01 h1_03 h1_05 h2_1 h2_6 h2_16
    have hq2 : hq 2 = 0 := by linear_combination -r3_3 + hs2
    have hq4 : hq 4 = 0 := by linear_combination r3_6 - hs4
    have hr0 : hr 0 = 0 := by linear_combination h1_01 - h1_1
    have hr1 : hr 1 = 0 := by
      have hsq : hr 1 * hr 1 = 0 := by
        linear_combination -(h1_05 - h1_5)
      exact mul_self_eq_zero.mp hsq
    have hr2 : hr 2 = 0 := by
      simp only [hq2, hr1] at h1_03 h1_0 h1_3
      linear_combination h1_03 - h1_3
    have hq0 : hq 0 = 0 := by
      simp only [hq2, hr0, hr2] at r3_03 r3_0 r3_3
      linear_combination -(r3_03 - r3_0 - r3_3)
    have hq1 : hq 1 = 1 := by
      simp only [hr1] at r3_1
      linear_combination r3_1
    have hq5 : hq 5 = 0 := by
      simp only [hq2, hr2] at r3_38 r3_3 r3_8
      linear_combination -(r3_38 - r3_3 - r3_8)
    have hq3 : hq 3 = -1 := by linear_combination hsum_hq - hq0 - hq1 - hq2 - hq4 - hq5
    have hr3 : hr 3 = 0 := by rw [hq3] at hs3; linear_combination -hs3
    have hr4 : hr 4 = 0 := by
      simp only [hq1, hq4, hr0, hr1, hr2, hr3] at h2_16 h2_1 h2_6 hsum_hr
      linear_combination -(h2_16 - h2_6)
    have hr5 : hr 5 = 0 := by linear_combination hsum_hr - hr0 - hr1 - hr2 - hr3 - hr4
    left
    refine ⟨⟨rfl, rfl⟩, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s t hst ↦ ?_⟩
    · have h := (h23 s).1; simp [remPair] at h; rw [h]; fin_cases s <;> simp [hq0, hq1, hq2, hq3, hq4, hq5]
    · have h := (h23 s).2.1; simp [remPair] at h; rw [h]; fin_cases s <;> simp [hq0, hq1, hq2, hq3, hq4, hq5]
    · rw [(h23 s).2.2.1]; fin_cases s <;> simp [hr0, hr1, hr2, hr3, hr4, hr5]
    · rw [(h23 s).2.2.2.1]; fin_cases s <;> simp [hr0, hr1, hr2, hr3, hr4, hr5]
    · rw [h22 s t hst]; fin_cases s <;> fin_cases t <;> simp [hq0, hq1, hq2, hq3, hq4, hq5, hr0, hr1, hr2, hr3, hr4, hr5]
  · -- (0, 2): 3 probes on G₂(2) = 0 and G₂(4) = 0!
    exfalso
    have r2_7 := hev_rem 1 (Or.inl rfl) (fun e ↦ if e = mkEdge5 2 3 (by decide) then 1 else 0)
    have r2_8 := hev_rem 1 (Or.inl rfl) (fun e ↦ if e = mkEdge5 2 4 (by decide) then 1 else 0)
    have r2_9 := hev_rem 1 (Or.inl rfl) (fun e ↦ if e = mkEdge5 3 4 (by decide) then 1 else 0)
    have r2_79 := hev_rem 1 (Or.inl rfl) (fun e ↦ (if e = mkEdge5 2 3 (by decide) then 1 else 0) + (if e = mkEdge5 3 4 (by decide) then 1 else 0))
    have r2_89 := hev_rem 1 (Or.inl rfl) (fun e ↦ (if e = mkEdge5 2 4 (by decide) then 1 else 0) + (if e = mkEdge5 3 4 (by decide) then 1 else 0))
    have r4_7 := hev_rem 3 (Or.inr rfl) (fun e ↦ if e = mkEdge5 2 3 (by decide) then 1 else 0)
    simp only [hfac_eval, remPair, goodK0, rLin, k₀,
      Fin.sum_univ_six, map_mul, map_sub, eval_C, eval_X, edge5Of, mkEdge5] at r2_7 r2_8 r2_9 r2_79 r2_89 r4_7
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, mkEdge5] at r2_7 r2_8 r2_9 r2_79 r2_89 r4_7
    have h10 : (1 : K) = 0 := by linear_combination r4_7 - (r2_79 - r2_9) - (r2_89 - r2_9) - hs5
    exact one_ne_zero h10
  · -- (0, 3): 3 probes!
    exfalso
    let uH (v : Edge5 → K) : Edge5 → K :=
      Function.update v (edge5Of 0 1)
        (v (edge5Of 0 2) + v (mkEdge5 2 4 (by decide)) - v (mkEdge5 3 4 (by decide)) -
          ∑ s : Fin 6, hr s * v (faceW2Edge 0 s))
    have huH (v : Edge5 → K) : eval (uH v) Hrem = 0 := by
      simp only [Hrem, uH, k₀, ma, mb, goodK0, remPair, rLin, map_add, map_sub, map_mul,
        eval_C, eval_X, Fin.sum_univ_six, edge5Of, faceW2Edge_0_0, faceW2Edge_0_1, faceW2Edge_0_2, faceW2Edge_0_3, faceW2Edge_0_4, faceW2Edge_0_5, mkEdge5]
      simp [Function.update, mkEdge5]; ring
    have r2_2 := hev_rem 1 (Or.inl rfl) (fun e ↦ if e = mkEdge5 0 3 (by decide) then 1 else 0)
    have r2_3 := hev_rem 1 (Or.inl rfl) (fun e ↦ if e = mkEdge5 0 4 (by decide) then 1 else 0)
    have h4_3 := hev_H 4 (uH (fun e ↦ if e = mkEdge5 0 4 (by decide) then 1 else 0)) (huH _)
    have h4_6 := hev_H 4 (uH (fun e ↦ if e = mkEdge5 1 4 (by decide) then 1 else 0)) (huH _)
    have h4_36 := hev_H 4 (uH (fun e ↦ (if e = mkEdge5 0 4 (by decide) then 1 else 0) + (if e = mkEdge5 1 4 (by decide) then 1 else 0))) (huH _)
    simp only [hfac_eval, remPair, goodK0, rLin, k₀, uH,
      Fin.sum_univ_six, map_mul, map_sub, eval_C, eval_X, edge5Of, faceW2Edge_0_0, faceW2Edge_0_1, faceW2Edge_0_2, faceW2Edge_0_3, faceW2Edge_0_4, faceW2Edge_0_5, faceW2Edge_4_0, faceW2Edge_4_1, faceW2Edge_4_2, faceW2Edge_4_3, faceW2Edge_4_4, faceW2Edge_4_5, mkEdge5] at r2_2 r2_3 h4_3 h4_6 h4_36
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, Function.update, mkEdge5] at r2_2 r2_3 h4_3 h4_6 h4_36
    have hr2 : hr 2 = 0 := (mul_eq_zero.mp (by linear_combination -r2_3 + hs2 : (2 : K) * hr 2 = 0)).resolve_left two_ne_zero
    simp only [hr2] at h4_36 h4_3 h4_6
    have h10 : (1 : K) = 0 := by linear_combination h4_36 - h4_6
    exact one_ne_zero h10
  · -- (1, 2): 5 probes on G₂(0) = 0 and G₂(4) = 0, ZERO `uH`!
    exfalso
    have r0_5 := hev_rem 0 (Or.inl rfl) (fun e ↦ if e = mkEdge5 1 3 (by decide) then 1 else 0)
    have r0_8 := hev_rem 0 (Or.inl rfl) (fun e ↦ if e = mkEdge5 2 4 (by decide) then 1 else 0)
    have r4_1 := hev_rem 3 (Or.inr rfl) (fun e ↦ if e = mkEdge5 0 2 (by decide) then 1 else 0)
    have r4_5 := hev_rem 3 (Or.inr rfl) (fun e ↦ if e = mkEdge5 1 3 (by decide) then 1 else 0)
    have r4_15 := hev_rem 3 (Or.inr rfl) (fun e ↦ (if e = mkEdge5 0 2 (by decide) then 1 else 0) + (if e = mkEdge5 1 3 (by decide) then 1 else 0))
    simp only [hfac_eval, remPair, goodK0, rLin, k₀,
      Fin.sum_univ_six, map_mul, map_sub, eval_C, eval_X, edge5Of, mkEdge5] at r0_5 r0_8 r4_1 r4_5 r4_15
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, mkEdge5] at r0_5 r0_8 r4_1 r4_5 r4_15
    have hq4 : hq 4 = 0 := by linear_combination r0_8 - hs4
    have hq1 : hq 1 = 0 := by linear_combination r4_1 - hs1
    have hr1 : hr 1 = 1 := by linear_combination -r0_5 - hq1 + hs1
    simp only [hq1, hq4, hr1] at r4_15 r4_1 r4_5
    have h20 : (2 : K) = 0 := by linear_combination -(r4_15 - r4_1 - r4_5)
    exact two_ne_zero h20
  · -- (1, 3): ONE SINGLE PROBE `kr2_[1, 4]` gives `1 = 0`!
    exfalso
    have r2_1 := hev_rem 2 (Or.inr rfl) (fun e ↦ if e = mkEdge5 0 2 (by decide) then 1 else 0)
    have r2_4 := hev_rem 2 (Or.inr rfl) (fun e ↦ if e = mkEdge5 1 2 (by decide) then 1 else 0)
    have r2_14 := hev_rem 2 (Or.inr rfl) (fun e ↦ (if e = mkEdge5 0 2 (by decide) then 1 else 0) + (if e = mkEdge5 1 2 (by decide) then 1 else 0))
    simp only [hfac_eval, remPair, goodK0, rLin, k₀,
      Fin.sum_univ_six, map_mul, map_sub, eval_C, eval_X, edge5Of, mkEdge5] at r2_1 r2_4 r2_14
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, mkEdge5] at r2_1 r2_4 r2_14
  · -- (2, 3): k0 = 4, ma = 0, mb = 1, k_ma = 0, k_mb = 1, Hrem = e2 - e3 - e5 + e6 + ∑ hr_s f_s!
    let uH (v : Edge5 → K) : Edge5 → K :=
      Function.update v (edge5Of 4 0)
        (v (mkEdge5 0 3 (by decide)) - v (mkEdge5 1 3 (by decide)) + v (mkEdge5 1 4 (by decide)) +
          ∑ s : Fin 6, hr s * v (faceW2Edge 4 s))
    have huH (v : Edge5 → K) : eval (uH v) Hrem = 0 := by
      simp only [Hrem, uH, k₀, ma, mb, goodK0, remPair, rLin, map_add, map_sub, map_mul,
        eval_C, eval_X, Fin.sum_univ_six, edge5Of, faceW2Edge_4_0, faceW2Edge_4_1, faceW2Edge_4_2, faceW2Edge_4_3, faceW2Edge_4_4, faceW2Edge_4_5, mkEdge5]
      simp [Function.update, mkEdge5]; ring
    have r0_4 := hev_rem 0 (Or.inl rfl) (fun e ↦ if e = mkEdge5 1 2 (by decide) then 1 else 0)
    have r0_5 := hev_rem 0 (Or.inl rfl) (fun e ↦ if e = mkEdge5 1 3 (by decide) then 1 else 0)
    have r0_6 := hev_rem 0 (Or.inl rfl) (fun e ↦ if e = mkEdge5 1 4 (by decide) then 1 else 0)
    have r0_8 := hev_rem 0 (Or.inl rfl) (fun e ↦ if e = mkEdge5 2 4 (by decide) then 1 else 0)
    have r0_9 := hev_rem 0 (Or.inl rfl) (fun e ↦ if e = mkEdge5 3 4 (by decide) then 1 else 0)
    have r0_46 := hev_rem 0 (Or.inl rfl) (fun e ↦ (if e = mkEdge5 1 2 (by decide) then 1 else 0) + (if e = mkEdge5 1 4 (by decide) then 1 else 0))
    have r0_69 := hev_rem 0 (Or.inl rfl) (fun e ↦ (if e = mkEdge5 1 4 (by decide) then 1 else 0) + (if e = mkEdge5 3 4 (by decide) then 1 else 0))
    have h3_2 := hev_H 3 (uH (fun e ↦ if e = mkEdge5 0 3 (by decide) then 1 else 0)) (huH _)
    have h3_6 := hev_H 3 (uH (fun e ↦ if e = mkEdge5 1 4 (by decide) then 1 else 0)) (huH _)
    have h3_8 := hev_H 3 (uH (fun e ↦ if e = mkEdge5 2 4 (by decide) then 1 else 0)) (huH _)
    have h3_9 := hev_H 3 (uH (fun e ↦ if e = mkEdge5 3 4 (by decide) then 1 else 0)) (huH _)
    have h3_29 := hev_H 3 (uH (fun e ↦ (if e = mkEdge5 0 3 (by decide) then 1 else 0) + (if e = mkEdge5 3 4 (by decide) then 1 else 0))) (huH _)
    have h3_69 := hev_H 3 (uH (fun e ↦ (if e = mkEdge5 1 4 (by decide) then 1 else 0) + (if e = mkEdge5 3 4 (by decide) then 1 else 0))) (huH _)
    have h2_1 := hev_H 2 (uH (fun e ↦ if e = mkEdge5 0 2 (by decide) then 1 else 0)) (huH _)
    have h2_5 := hev_H 2 (uH (fun e ↦ if e = mkEdge5 1 3 (by decide) then 1 else 0)) (huH _)
    have h2_15 := hev_H 2 (uH (fun e ↦ (if e = mkEdge5 0 2 (by decide) then 1 else 0) + (if e = mkEdge5 1 3 (by decide) then 1 else 0))) (huH _)
    simp only [hfac_eval, remPair, goodK0, rLin, k₀, uH,
      Fin.sum_univ_six, map_mul, map_sub, eval_C, eval_X, edge5Of, faceW2Edge_2_0, faceW2Edge_2_1, faceW2Edge_2_2, faceW2Edge_2_3, faceW2Edge_2_4, faceW2Edge_2_5, faceW2Edge_3_0, faceW2Edge_3_1, faceW2Edge_3_2, faceW2Edge_3_3, faceW2Edge_3_4, faceW2Edge_3_5, faceW2Edge_4_0, faceW2Edge_4_1, faceW2Edge_4_2, faceW2Edge_4_3, faceW2Edge_4_4, faceW2Edge_4_5, mkEdge5] at r0_4 r0_5 r0_6 r0_8 r0_9 r0_46 r0_69 h3_2 h3_6 h3_8 h3_9 h3_29 h3_69 h2_1 h2_5 h2_15 hsum_hq hsum_hr
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, Function.update, mkEdge5] at r0_4 r0_5 r0_6 r0_8 r0_9 r0_46 r0_69 h3_2 h3_6 h3_8 h3_9 h3_29 h3_69 h2_1 h2_5 h2_15
    have hq1 : hq 1 = 0 := by linear_combination r0_5 - hs1
    have hq2 : hq 2 = 0 := by linear_combination -r0_6 + hs2
    have hr5 : hr 5 = 0 := (mul_eq_zero.mp (by linear_combination -h3_8 + hs5 : (2 : K) * hr 5 = 0)).resolve_left two_ne_zero
    have hr2 : hr 2 = 0 := by
      have hsq : hr 2 * hr 2 = 0 := by
        simp only [hq2] at h3_29 h3_2 h3_9
        linear_combination h3_29 - h3_2
      exact mul_self_eq_zero.mp hsq
    have hr4 : hr 4 = 0 := by
      simp only [hq2, hr2] at h3_69 h3_6 h3_9
      linear_combination h3_69 - h3_6
    have hq0 : hq 0 = 0 := by
      simp only [hq2, hr2] at r0_46 r0_4 r0_6
      linear_combination -(r0_46 - r0_4 - r0_6)
    have hq5 : hq 5 = 0 := by
      simp only [hq2, hr5, hr2] at r0_69 r0_6 r0_9
      linear_combination -(r0_69 - r0_6 - r0_9)
    have hq4 : hq 4 = 1 := by
      simp only [hr4] at r0_8
      linear_combination r0_8
    have hq3 : hq 3 = -1 := by linear_combination hsum_hq - hq0 - hq1 - hq2 - hq4 - hq5
    have hr3 : hr 3 = 0 := by rw [hq3] at hs3; linear_combination -hs3
    have hr0 : hr 0 = 0 := by
      simp only [hq2, hq3, hr2, hr3, hr4, hr5] at h2_15 h2_1 h2_5 hsum_hr
      have hr1 : hr 1 = -hr 0 := by linear_combination hsum_hr
      simp only [hr1] at h2_15 h2_1 h2_5
      linear_combination -(h2_15 - h2_1 - h2_5)
    have hr1 : hr 1 = 0 := by linear_combination hsum_hr - hr0 - hr2 - hr3 - hr4 - hr5
    right
    refine ⟨⟨rfl, rfl⟩, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s t hst ↦ ?_⟩
    · have h := (h23 s).1; simp [remPair] at h; rw [h]; fin_cases s <;> simp [hq0, hq1, hq2, hq3, hq4, hq5]
    · have h := (h23 s).2.1; simp [remPair] at h; rw [h]; fin_cases s <;> simp [hq0, hq1, hq2, hq3, hq4, hq5]
    · rw [(h23 s).2.2.1]; fin_cases s <;> simp [hr0, hr1, hr2, hr3, hr4, hr5]
    · rw [(h23 s).2.2.2.1]; fin_cases s <;> simp [hr0, hr1, hr2, hr3, hr4, hr5]
    · rw [h22 s t hst]; fin_cases s <;> fin_cases t <;> simp [hq0, hq1, hq2, hq3, hq4, hq5, hr0, hr1, hr2, hr3, hr4, hr5]

/-- Canonical `P_red` normalized coefficient predicate on `(0, 1)` and `(2, 3)`. -/
def IsPRedNorm (q₁ q₂ : Fin 4) (N : Finset (Fin 6) → Finset (Fin 4) → K) : Prop :=
  ((q₁ = 0 ∧ q₂ = 1) ∧
    (∀ s : Fin 6, N {s} {2} = (if s = 0 then 1 else if s = 5 then -1 else 0)) ∧
    (∀ s : Fin 6, N {s} {3} = -(if s = 0 then 1 else if s = 5 then -1 else 0)) ∧
    (∀ s : Fin 6, N {s} {0} = (if s = 1 then -1 else if s = 2 then 1 else if s = 3 then 1 else if s = 4 then -1 else 0)) ∧
    (∀ s : Fin 6, N {s} {1} = -(if s = 1 then -1 else if s = 2 then 1 else if s = 3 then 1 else if s = 4 then -1 else 0)) ∧
    (∀ s t : Fin 6, s < t → N {s, t} ∅ =
      (if s = 0 then 1 else if s = 5 then -1 else 0) *
        (if t = 1 then -1 else if t = 2 then 1 else if t = 3 then 1 else if t = 4 then -1 else 0) +
      (if t = 0 then 1 else if t = 5 then -1 else 0) *
        (if s = 1 then -1 else if s = 2 then 1 else if s = 3 then 1 else if s = 4 then -1 else 0))) ∨
  ((q₁ = 2 ∧ q₂ = 3) ∧
    (∀ s : Fin 6, N {s} {0} = (if s = 0 then -1 else if s = 5 then 1 else 0)) ∧
    (∀ s : Fin 6, N {s} {1} = -(if s = 0 then -1 else if s = 5 then 1 else 0)) ∧
    (∀ s : Fin 6, N {s} {2} = (if s = 1 then -1 else if s = 2 then 1 else if s = 3 then 1 else if s = 4 then -1 else 0)) ∧
    (∀ s : Fin 6, N {s} {3} = -(if s = 1 then -1 else if s = 2 then 1 else if s = 3 then 1 else if s = 4 then -1 else 0)) ∧
    (∀ s t : Fin 6, s < t → N {s, t} ∅ =
      (if s = 0 then -1 else if s = 5 then 1 else 0) *
        (if t = 1 then -1 else if t = 2 then 1 else if t = 3 then 1 else if t = 4 then -1 else 0) +
      (if t = 0 then -1 else if t = 5 then 1 else 0) *
        (if s = 1 then -1 else if s = 2 then 1 else if s = 3 then 1 else if s = 4 then -1 else 0)))

set_option maxHeartbeats 800000 in
/-- **Obstruction 4 (`pa_dvd_B2_q_factor_unique`)**:
If `H_q = (r_{q₁} - r_{q₂}) + ∑ hq_s f_s` divides `paDvdFaceG 2 N q₁ q₂ 1 k` for all `k : Fin 5`
(under layer sums), then all 4 middle pairs `(0,2),(0,3),(1,2),(1,3)` are IMPOSSIBLE, and
`(0,1)` / `(2,3)` are UNIQUELY pinned to `IsPRedNorm q₁ q₂ N`! -/
theorem pa_dvd_B2_q_factor_unique {q₁ q₂ : Fin 4} (hlt : q₁ < q₂)
    {N : Finset (Fin 6) → Finset (Fin 4) → K}
    (hN33 : ∀ M : Finset (Fin 4), M.card = 2 → N ∅ M = pairB33 q₁ q₂ M)
    (hN_lsum : ∀ m : Fin 4, ∑ s : Fin 6, N {s} {m} = 0)
    (hq hr : Fin 6 → K)
    (hfac : paDvdFaceG 2 N q₁ q₂ 1 (goodK0 q₁ q₂) =
      (rLin q₁ q₂ 1 ((goodK0 q₁ q₂).succAbove q₁) - rLin q₁ q₂ 1 ((goodK0 q₁ q₂).succAbove q₂) +
       ∑ s : Fin 6, MvPolynomial.C (hq s) * X (faceW2Edge (goodK0 q₁ q₂) s)) *
      (rLin q₁ q₂ 1 ((goodK0 q₁ q₂).succAbove (remPair q₁ q₂).1) -
       rLin q₁ q₂ 1 ((goodK0 q₁ q₂).succAbove (remPair q₁ q₂).2) +
       ∑ s : Fin 6, MvPolynomial.C (hr s) * X (faceW2Edge (goodK0 q₁ q₂) s)))
    (hdvd : ∀ k : Fin 5,
      (rLin q₁ q₂ 1 ((goodK0 q₁ q₂).succAbove q₁) - rLin q₁ q₂ 1 ((goodK0 q₁ q₂).succAbove q₂) +
       ∑ s : Fin 6, MvPolynomial.C (hq s) * X (faceW2Edge (goodK0 q₁ q₂) s)) ∣
      paDvdFaceG 2 N q₁ q₂ 1 k) :
    IsPRedNorm q₁ q₂ N := by
  obtain ⟨h23, h22⟩ := pa_dvd_B2_param_of_fac hlt hN33 hq hr hfac
  let k₀ := goodK0 q₁ q₂
  let ma := (remPair q₁ q₂).1
  let mb := (remPair q₁ q₂).2
  let Hq : MvPolynomial Edge5 K :=
    rLin q₁ q₂ 1 (k₀.succAbove q₁) - rLin q₁ q₂ 1 (k₀.succAbove q₂) +
    ∑ s : Fin 6, MvPolynomial.C (hq s) * X (faceW2Edge k₀ s)
  have hsum_hq : ∑ s : Fin 6, hq s = 0 := by
    have h := hN_lsum ma; simpa only [ma, (h23 _).1] using h
  have hsum_hr : ∑ s : Fin 6, hr s = 0 := by
    have h := hN_lsum q₁; simpa only [(h23 _).2.2.1] using h
  have hev_H (k : Fin 5) (u : Edge5 → K) (hu : eval u Hq = 0) :
      eval u (paDvdFaceG 2 N q₁ q₂ 1 k) = 0 := by
    obtain ⟨Q, hQ⟩ := hdvd k; rw [hQ, map_mul, hu, zero_mul]
  have hfac_eval (k : Fin 5) (u : Edge5 → K) :=
    eval_paDvdFaceG_two_of_fac hlt hN33 h23 h22 k u
  have hs0 := (h23 0).2.2.2.2; have hs1 := (h23 1).2.2.2.2; have hs2 := (h23 2).2.2.2.2
  have hs3 := (h23 3).2.2.2.2; have hs4 := (h23 4).2.2.2.2; have hs5 := (h23 5).2.2.2.2
  rcases fin4_lt_cases hlt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- (0, 1): Hq = e0 - e1 + ∑ hq_s f_s ⇒ uniquely pinned to IsPRedNorm 0 1 N!
    let uH (v : Edge5 → K) : Edge5 → K :=
      Function.update v (edge5Of 0 0) (v (edge5Of 0 1) - ∑ s : Fin 6, hq s * v (faceW2Edge 0 s))
    have huH (v : Edge5 → K) : eval (uH v) Hq = 0 := by
      simp only [Hq, uH, k₀, goodK0, rLin, map_add, map_sub, map_mul,
        eval_C, eval_X, Fin.sum_univ_six, edge5Of, faceW2Edge_0_0, faceW2Edge_0_1, faceW2Edge_0_2, faceW2Edge_0_3, faceW2Edge_0_4, faceW2Edge_0_5, mkEdge5]
      simp [Function.update, mkEdge5]; ring
    have h1_1 := hev_H 1 (uH (fun e ↦ if e = mkEdge5 0 2 (by decide) then 1 else 0)) (huH _)
    have h1_2 := hev_H 1 (uH (fun e ↦ if e = mkEdge5 0 3 (by decide) then 1 else 0)) (huH _)
    have h1_3 := hev_H 1 (uH (fun e ↦ if e = mkEdge5 0 4 (by decide) then 1 else 0)) (huH _)
    have h1_4 := hev_H 1 (uH (fun e ↦ if e = mkEdge5 1 2 (by decide) then 1 else 0)) (huH _)
    have h1_5 := hev_H 1 (uH (fun e ↦ if e = mkEdge5 1 3 (by decide) then 1 else 0)) (huH _)
    have h1_45 := hev_H 1 (uH (fun e ↦ (if e = mkEdge5 1 2 (by decide) then 1 else 0) + (if e = mkEdge5 1 3 (by decide) then 1 else 0))) (huH _)
    have h2_5 := hev_H 2 (uH (fun e ↦ if e = mkEdge5 1 3 (by decide) then 1 else 0)) (huH _)
    have h2_6 := hev_H 2 (uH (fun e ↦ if e = mkEdge5 1 4 (by decide) then 1 else 0)) (huH _)
    have h3_1 := hev_H 3 (uH (fun e ↦ if e = mkEdge5 0 2 (by decide) then 1 else 0)) (huH _)
    have h3_3 := hev_H 3 (uH (fun e ↦ if e = mkEdge5 0 4 (by decide) then 1 else 0)) (huH _)
    have h3_4 := hev_H 3 (uH (fun e ↦ if e = mkEdge5 1 2 (by decide) then 1 else 0)) (huH _)
    have h3_6 := hev_H 3 (uH (fun e ↦ if e = mkEdge5 1 4 (by decide) then 1 else 0)) (huH _)
    have h3_9 := hev_H 3 (uH (fun e ↦ if e = mkEdge5 3 4 (by decide) then 1 else 0)) (huH _)
    have h3_19 := hev_H 3 (uH (fun e ↦ (if e = mkEdge5 0 2 (by decide) then 1 else 0) + (if e = mkEdge5 3 4 (by decide) then 1 else 0))) (huH _)
    have h3_39 := hev_H 3 (uH (fun e ↦ (if e = mkEdge5 0 4 (by decide) then 1 else 0) + (if e = mkEdge5 3 4 (by decide) then 1 else 0))) (huH _)
    have h3_49 := hev_H 3 (uH (fun e ↦ (if e = mkEdge5 1 2 (by decide) then 1 else 0) + (if e = mkEdge5 3 4 (by decide) then 1 else 0))) (huH _)
    have h3_69 := hev_H 3 (uH (fun e ↦ (if e = mkEdge5 1 4 (by decide) then 1 else 0) + (if e = mkEdge5 3 4 (by decide) then 1 else 0))) (huH _)
    simp only [hfac_eval, remPair, rLin, uH,
      Fin.sum_univ_six, map_mul, map_sub, eval_C, eval_X, edge5Of, faceW2Edge_0_0, faceW2Edge_0_1, faceW2Edge_0_2, faceW2Edge_0_3, faceW2Edge_0_4, faceW2Edge_0_5, faceW2Edge_1_0, faceW2Edge_1_1, faceW2Edge_1_2, faceW2Edge_1_3, faceW2Edge_1_4, faceW2Edge_1_5, faceW2Edge_2_0, faceW2Edge_2_1, faceW2Edge_2_2, faceW2Edge_2_3, faceW2Edge_2_4, faceW2Edge_2_5, faceW2Edge_3_0, faceW2Edge_3_1, faceW2Edge_3_2, faceW2Edge_3_3, faceW2Edge_3_4, faceW2Edge_3_5, mkEdge5] at h1_1 h1_2 h1_3 h1_4 h1_5 h1_45 h2_5 h2_6 h3_1 h3_3 h3_4 h3_6 h3_9 h3_19 h3_39 h3_49 h3_69 hsum_hq hsum_hr
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, Function.update] at h1_1 h1_2 h1_3 h1_4 h1_5 h1_45 h2_5 h2_6 h3_1 h3_3 h3_4 h3_6 h3_9 h3_19 h3_39 h3_49 h3_69
    have hr0 : hr 0 = 0 := by linear_combination -h1_1 + hs0
    have hq1 : hq 1 = 0 := by linear_combination h1_2 - hs1
    have hq2 : hq 2 = 0 := by linear_combination -h1_3 + hs2
    have hq0 : hq 0 = 1 := by
      simp only [hq1] at h1_45 h1_4 h1_5; linear_combination h1_45
    have hq3 : hq 3 = 0 := by simp only [hr0, hq1, hq0] at h2_5; linear_combination -h2_5 + hs3
    have hq4 : hq 4 = 0 := by simp only [hr0, hq2, hq0] at h2_6; linear_combination h2_6 - hs4
    have hq5 : hq 5 = -1 := by linear_combination hsum_hq - hq0 - hq1 - hq2 - hq3 - hq4
    have hr5 : hr 5 = 0 := by rw [hq5] at hs5; linear_combination -hs5
    simp only [hq0, hq1, hq2, hq3, hq4, hq5, hr0] at h3_1 h3_3 h3_4 h3_6 h3_9 h3_19 h3_39 h3_49 h3_69
    have hr2 : hr 2 = 1 := by linear_combination h3_39 - h3_3 - h3_9
    have hr4 : hr 4 = -1 := by linear_combination h3_69 - h3_6 - h3_9
    have hr1 : hr 1 = -1 := by linear_combination h3_19 - h3_1 - h3_9
    have hr3 : hr 3 = 1 := by linear_combination h3_49 - h3_4 - h3_9
    left
    refine ⟨⟨rfl, rfl⟩, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s t hst ↦ ?_⟩
    · have h := (h23 s).1; simp [remPair] at h; rw [h]; fin_cases s <;> simp [hq0, hq1, hq2, hq3, hq4, hq5]
    · have h := (h23 s).2.1; simp [remPair] at h; rw [h]; fin_cases s <;> simp [hq0, hq1, hq2, hq3, hq4, hq5]
    · rw [(h23 s).2.2.1]; fin_cases s <;> simp [hr0, hr1, hr2, hr3, hr4, hr5]
    · rw [(h23 s).2.2.2.1]; fin_cases s <;> simp [hr0, hr1, hr2, hr3, hr4, hr5]
    · rw [h22 s t hst]; fin_cases s <;> fin_cases t <;> simp [hq0, hq1, hq2, hq3, hq4, hq5, hr0, hr1, hr2, hr3, hr4, hr5]
  · -- (0, 2): Hq = e0 - e2 - e5 + e7 + ∑ hq_s f_s ⇒ 1 = 0!
    exfalso
    let uH (v : Edge5 → K) : Edge5 → K :=
      Function.update v (edge5Of 0 0)
        (v (edge5Of 0 2) + v (mkEdge5 1 3 (by decide)) - v (mkEdge5 2 3 (by decide)) -
          ∑ s : Fin 6, hq s * v (faceW2Edge 0 s))
    have huH (v : Edge5 → K) : eval (uH v) Hq = 0 := by
      simp only [Hq, uH, k₀, goodK0, rLin, map_add, map_sub, map_mul,
        eval_C, eval_X, Fin.sum_univ_six, edge5Of, faceW2Edge_0_0, faceW2Edge_0_1, faceW2Edge_0_2, faceW2Edge_0_3, faceW2Edge_0_4, faceW2Edge_0_5, mkEdge5]
      simp [Function.update, mkEdge5]; ring
    have h1_1 := hev_H 1 (uH (fun e ↦ if e = mkEdge5 0 2 (by decide) then 1 else 0)) (huH _)
    have h1_2 := hev_H 1 (uH (fun e ↦ if e = mkEdge5 0 3 (by decide) then 1 else 0)) (huH _)
    have h1_3 := hev_H 1 (uH (fun e ↦ if e = mkEdge5 0 4 (by decide) then 1 else 0)) (huH _)
    have h1_8 := hev_H 1 (uH (fun e ↦ if e = mkEdge5 2 4 (by decide) then 1 else 0)) (huH _)
    have h1_12 := hev_H 1 (uH (fun e ↦ (if e = mkEdge5 0 2 (by decide) then 1 else 0) + (if e = mkEdge5 0 3 (by decide) then 1 else 0))) (huH _)
    have h1_28 := hev_H 1 (uH (fun e ↦ (if e = mkEdge5 0 3 (by decide) then 1 else 0) + (if e = mkEdge5 2 4 (by decide) then 1 else 0))) (huH _)
    have h2_2 := hev_H 2 (uH (fun e ↦ if e = mkEdge5 0 3 (by decide) then 1 else 0)) (huH _)
    have h2_3 := hev_H 2 (uH (fun e ↦ if e = mkEdge5 0 4 (by decide) then 1 else 0)) (huH _)
    have h2_5 := hev_H 2 (uH (fun e ↦ if e = mkEdge5 1 3 (by decide) then 1 else 0)) (huH _)
    have h2_7 := hev_H 2 (uH (fun e ↦ if e = mkEdge5 2 3 (by decide) then 1 else 0)) (huH _)
    have h2_8 := hev_H 2 (uH (fun e ↦ if e = mkEdge5 2 4 (by decide) then 1 else 0)) (huH _)
    have h2_27 := hev_H 2 (uH (fun e ↦ (if e = mkEdge5 0 3 (by decide) then 1 else 0) + (if e = mkEdge5 2 3 (by decide) then 1 else 0))) (huH _)
    have h2_28 := hev_H 2 (uH (fun e ↦ (if e = mkEdge5 0 3 (by decide) then 1 else 0) + (if e = mkEdge5 2 4 (by decide) then 1 else 0))) (huH _)
    have h2_37 := hev_H 2 (uH (fun e ↦ (if e = mkEdge5 0 4 (by decide) then 1 else 0) + (if e = mkEdge5 2 3 (by decide) then 1 else 0))) (huH _)
    have h3_2 := hev_H 3 (uH (fun e ↦ if e = mkEdge5 0 3 (by decide) then 1 else 0)) (huH _)
    have h3_9 := hev_H 3 (uH (fun e ↦ if e = mkEdge5 3 4 (by decide) then 1 else 0)) (huH _)
    have h3_29 := hev_H 3 (uH (fun e ↦ (if e = mkEdge5 0 3 (by decide) then 1 else 0) + (if e = mkEdge5 3 4 (by decide) then 1 else 0))) (huH _)
    have h4_2 := hev_H 4 (uH (fun e ↦ if e = mkEdge5 0 3 (by decide) then 1 else 0)) (huH _)
    have h4_7 := hev_H 4 (uH (fun e ↦ if e = mkEdge5 2 3 (by decide) then 1 else 0)) (huH _)
    have h4_9 := hev_H 4 (uH (fun e ↦ if e = mkEdge5 3 4 (by decide) then 1 else 0)) (huH _)
    have h4_29 := hev_H 4 (uH (fun e ↦ (if e = mkEdge5 0 3 (by decide) then 1 else 0) + (if e = mkEdge5 3 4 (by decide) then 1 else 0))) (huH _)
    simp only [hfac_eval, remPair, rLin, uH,
      Fin.sum_univ_six, map_mul, map_sub, eval_C, eval_X, edge5Of, faceW2Edge_0_0, faceW2Edge_0_1, faceW2Edge_0_2, faceW2Edge_0_3, faceW2Edge_0_4, faceW2Edge_0_5, faceW2Edge_1_0, faceW2Edge_1_1, faceW2Edge_1_2, faceW2Edge_1_3, faceW2Edge_1_4, faceW2Edge_1_5, faceW2Edge_2_0, faceW2Edge_2_1, faceW2Edge_2_2, faceW2Edge_2_3, faceW2Edge_2_4, faceW2Edge_2_5, faceW2Edge_3_0, faceW2Edge_3_1, faceW2Edge_3_2, faceW2Edge_3_3, faceW2Edge_3_4, faceW2Edge_3_5, faceW2Edge_4_0, faceW2Edge_4_1, faceW2Edge_4_2, faceW2Edge_4_3, faceW2Edge_4_4, faceW2Edge_4_5, mkEdge5] at h1_1 h1_2 h1_3 h1_8 h1_12 h1_28 h2_2 h2_3 h2_5 h2_7 h2_8 h2_27 h2_28 h2_37 h3_2 h3_9 h3_29 h4_2 h4_7 h4_9 h4_29 hsum_hq
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, Function.update] at h1_1 h1_2 h1_3 h1_8 h1_12 h1_28 h2_2 h2_3 h2_5 h2_7 h2_8 h2_27 h2_28 h2_37 h3_2 h3_9 h3_29 h4_2 h4_7 h4_9 h4_29
    have hq0 : hq 0 = 0 := by linear_combination h1_1 - hs0
    have hr1 : hr 1 = 0 := by linear_combination -h1_2 + hs1
    have hq2 : hq 2 = 0 := by linear_combination -h1_3 + hs2
    simp only [hq0, hr1, hq2] at h1_12 h1_1 h1_2 h1_28 h1_8 h2_2 h2_3 h2_5 h2_7 h2_8 h2_27 h2_28 h2_37 h3_2 h3_9 h3_29 h4_2 h4_7 h4_9 h4_29 hsum_hq
    by_cases hq1_eq : hq 1 = 1
    · simp only [hq1_eq] at h2_27 h2_28 h2_2 h2_7 h2_8 h3_29 h3_2 h3_9 h2_37 h2_3 h4_29 h4_2 h4_9 h2_5 h4_7 hsum_hq
      have h345 : hq 3 + hq 4 + hq 5 = -1 := by linear_combination hsum_hq
      have hr0 : hr 0 = -1 := by
        have hfac0 : (hq 3 + hq 4 + hq 5) * (hr 0 + 1) = 0 := by
          linear_combination -(h2_27 - h2_2 - h2_7) - (h2_28 - h2_2 - h2_8) - (h3_29 - h3_2 - h3_9)
        rw [h345] at hfac0; linear_combination -hfac0
      simp only [hr0] at h2_8 h2_37 h2_3 h2_7 h4_29 h4_2 h4_9 h2_5 h4_7
      have hq4 : hq 4 = 0 := by linear_combination -h2_8
      simp only [hq4] at h345 h2_37 h2_3 h2_7 h4_29 h4_2 h4_9 h2_5 h4_7
      have hr2 : hr 2 = 1 := by
        have hfac2 : (hq 3 + hq 5) * (hr 2 - 1) = 0 := by
          linear_combination -(h2_37 - h2_3 - h2_7) - (h4_29 - h4_2 - h4_9)
        have h35 : hq 3 + hq 5 = -1 := by linear_combination h345
        rw [h35] at hfac2; linear_combination -hfac2
      have hq3 : hq 3 = 0 := by linear_combination -h2_5 + hs3
      have hq5 : hq 5 = -1 := by linear_combination h345 - hq3
      have hr5 : hr 5 = 0 := by rw [hq5] at hs5; linear_combination -hs5
      simp only [hq3, hq5, hr5] at h4_7
      exact one_ne_zero (by linear_combination -h4_7)
    · have hne : hq 1 - 1 ≠ 0 := sub_ne_zero.mpr hq1_eq
      have hr0 : hr 0 = -1 := by
        have h := mul_eq_zero.mp (by linear_combination h1_12 - h1_1 - h1_2 : (hq 1 - 1) * (hr 0 + 1) = 0)
        linear_combination h.resolve_left hne
      have hr4 : hr 4 = -1 := by
        have h := mul_eq_zero.mp (by linear_combination h1_28 - h1_2 : (hq 1 - 1) * (hr 4 + 1) = 0)
        linear_combination h.resolve_left hne
      have hq4 : hq 4 = 0 := by rw [hr4] at hs4; linear_combination -hs4
      simp only [hr0, hq4] at h2_28 h2_2 h2_8
      exact hne (by linear_combination h2_28 - h2_2 - h2_8)
  · -- (0, 3): Hq = e0 - e3 - e6 + e9 + ∑ hq_s f_s ⇒ 1 = 0!
    exfalso
    let uH (v : Edge5 → K) : Edge5 → K :=
      Function.update v (edge5Of 0 0)
        (v (edge5Of 0 3) + v (mkEdge5 1 4 (by decide)) - v (mkEdge5 3 4 (by decide)) -
          ∑ s : Fin 6, hq s * v (faceW2Edge 0 s))
    have huH (v : Edge5 → K) : eval (uH v) Hq = 0 := by
      simp only [Hq, uH, k₀, goodK0, rLin, map_add, map_sub, map_mul,
        eval_C, eval_X, Fin.sum_univ_six, edge5Of, faceW2Edge_0_0, faceW2Edge_0_1, faceW2Edge_0_2, faceW2Edge_0_3, faceW2Edge_0_4, faceW2Edge_0_5, mkEdge5]
      simp [Function.update, mkEdge5]; ring
    have h1_1 := hev_H 1 (uH (fun e ↦ if e = mkEdge5 0 2 (by decide) then 1 else 0)) (huH _)
    have h1_2 := hev_H 1 (uH (fun e ↦ if e = mkEdge5 0 3 (by decide) then 1 else 0)) (huH _)
    have h1_3 := hev_H 1 (uH (fun e ↦ if e = mkEdge5 0 4 (by decide) then 1 else 0)) (huH _)
    have h1_13 := hev_H 1 (uH (fun e ↦ (if e = mkEdge5 0 2 (by decide) then 1 else 0) + (if e = mkEdge5 0 4 (by decide) then 1 else 0))) (huH _)
    have h2_2 := hev_H 2 (uH (fun e ↦ if e = mkEdge5 0 3 (by decide) then 1 else 0)) (huH _)
    have h2_3 := hev_H 2 (uH (fun e ↦ if e = mkEdge5 0 4 (by decide) then 1 else 0)) (huH _)
    have h2_7 := hev_H 2 (uH (fun e ↦ if e = mkEdge5 2 3 (by decide) then 1 else 0)) (huH _)
    have h2_8 := hev_H 2 (uH (fun e ↦ if e = mkEdge5 2 4 (by decide) then 1 else 0)) (huH _)
    have h2_27 := hev_H 2 (uH (fun e ↦ (if e = mkEdge5 0 3 (by decide) then 1 else 0) + (if e = mkEdge5 2 3 (by decide) then 1 else 0))) (huH _)
    have h2_37 := hev_H 2 (uH (fun e ↦ (if e = mkEdge5 0 4 (by decide) then 1 else 0) + (if e = mkEdge5 2 3 (by decide) then 1 else 0))) (huH _)
    have h2_38 := hev_H 2 (uH (fun e ↦ (if e = mkEdge5 0 4 (by decide) then 1 else 0) + (if e = mkEdge5 2 4 (by decide) then 1 else 0))) (huH _)
    have h3_1 := hev_H 3 (uH (fun e ↦ if e = mkEdge5 0 2 (by decide) then 1 else 0)) (huH _)
    have h3_3 := hev_H 3 (uH (fun e ↦ if e = mkEdge5 0 4 (by decide) then 1 else 0)) (huH _)
    have h3_8 := hev_H 3 (uH (fun e ↦ if e = mkEdge5 2 4 (by decide) then 1 else 0)) (huH _)
    have h3_9 := hev_H 3 (uH (fun e ↦ if e = mkEdge5 3 4 (by decide) then 1 else 0)) (huH _)
    have h3_19 := hev_H 3 (uH (fun e ↦ (if e = mkEdge5 0 2 (by decide) then 1 else 0) + (if e = mkEdge5 3 4 (by decide) then 1 else 0))) (huH _)
    have h3_39 := hev_H 3 (uH (fun e ↦ (if e = mkEdge5 0 4 (by decide) then 1 else 0) + (if e = mkEdge5 3 4 (by decide) then 1 else 0))) (huH _)
    have h4_2 := hev_H 4 (uH (fun e ↦ if e = mkEdge5 0 3 (by decide) then 1 else 0)) (huH _)
    have h4_4 := hev_H 4 (uH (fun e ↦ if e = mkEdge5 1 2 (by decide) then 1 else 0)) (huH _)
    have h4_8 := hev_H 4 (uH (fun e ↦ if e = mkEdge5 2 4 (by decide) then 1 else 0)) (huH _)
    have h4_28 := hev_H 4 (uH (fun e ↦ (if e = mkEdge5 0 3 (by decide) then 1 else 0) + (if e = mkEdge5 2 4 (by decide) then 1 else 0))) (huH _)
    have h4_48 := hev_H 4 (uH (fun e ↦ (if e = mkEdge5 1 2 (by decide) then 1 else 0) + (if e = mkEdge5 2 4 (by decide) then 1 else 0))) (huH _)
    simp only [hfac_eval, remPair, rLin, uH,
      Fin.sum_univ_six, map_mul, map_sub, eval_C, eval_X, edge5Of, faceW2Edge_0_0, faceW2Edge_0_1, faceW2Edge_0_2, faceW2Edge_0_3, faceW2Edge_0_4, faceW2Edge_0_5, faceW2Edge_1_0, faceW2Edge_1_1, faceW2Edge_1_2, faceW2Edge_1_3, faceW2Edge_1_4, faceW2Edge_1_5, faceW2Edge_2_0, faceW2Edge_2_1, faceW2Edge_2_2, faceW2Edge_2_3, faceW2Edge_2_4, faceW2Edge_2_5, faceW2Edge_3_0, faceW2Edge_3_1, faceW2Edge_3_2, faceW2Edge_3_3, faceW2Edge_3_4, faceW2Edge_3_5, faceW2Edge_4_0, faceW2Edge_4_1, faceW2Edge_4_2, faceW2Edge_4_3, faceW2Edge_4_4, faceW2Edge_4_5, mkEdge5] at h1_1 h1_2 h1_3 h1_13 h2_2 h2_3 h2_7 h2_8 h2_27 h2_37 h2_38 h3_1 h3_3 h3_8 h3_9 h3_19 h3_39 h4_2 h4_4 h4_8 h4_28 h4_48 hsum_hq
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, Function.update] at h1_1 h1_2 h1_3 h1_13 h2_2 h2_3 h2_7 h2_8 h2_27 h2_37 h2_38 h3_1 h3_3 h3_8 h3_9 h3_19 h3_39 h4_2 h4_4 h4_8 h4_28 h4_48
    have hq0 : hq 0 = 0 := by linear_combination h1_1 - hs0
    have hq1 : hq 1 = 0 := by linear_combination -h1_2 + hs1
    have hr2 : hr 2 = 0 := by linear_combination -h1_3 + hs2
    simp only [hq0, hq1, hr2] at h1_13 h1_1 h1_3 h2_2 h2_3 h2_7 h2_8 h2_27 h2_37 h2_38 h3_1 h3_3 h3_8 h3_9 h3_19 h3_39 h4_2 h4_4 h4_8 h4_28 h4_48 hsum_hq
    by_cases hq2_eq : hq 2 = 1
    · simp only [hq2_eq] at h2_37 h2_38 h2_3 h2_7 h2_8 h3_39 h3_3 h3_9 h4_8 h2_27 h2_2 h3_19 h3_1 h4_48 h4_4 h3_8 hsum_hq
      have h345 : hq 3 + hq 4 + hq 5 = -1 := by linear_combination hsum_hq
      have hr0 : hr 0 = -1 := by
        have hfac0 : (hq 3 + hq 4 + hq 5) * (hr 0 + 1) = 0 := by
          linear_combination -(h2_37 - h2_3 - h2_7) - (h2_38 - h2_3 - h2_8) - (h3_39 - h3_3 - h3_9)
        rw [h345] at hfac0; linear_combination -hfac0
      simp only [hr0] at h4_8 h2_27 h2_2 h2_7 h3_19 h3_1 h3_9 h4_48 h4_4 h3_8
      have hq4 : hq 4 = 0 := by linear_combination -h4_8
      simp only [hq4] at h345 h2_27 h2_2 h2_7 h3_19 h3_1 h3_9 h4_48 h4_4 h3_8
      have hr1 : hr 1 = 1 := by
        have hfac1 : (hq 3 + hq 5) * (hr 1 - 1) = 0 := by
          linear_combination -(h2_27 - h2_2 - h2_7) - (h3_19 - h3_1 - h3_9)
        have h35 : hq 3 + hq 5 = -1 := by linear_combination h345
        rw [h35] at hfac1; linear_combination -hfac1
      have hq3 : hq 3 = 0 := by linear_combination h4_48 - h4_4
      have hq5 : hq 5 = -1 := by linear_combination h345 - hq3
      have hr5 : hr 5 = 0 := by rw [hq5] at hs5; linear_combination -hs5
      simp only [hq5, hr5] at h3_8
      exact one_ne_zero (by linear_combination -h3_8)
    · have hne : hq 2 - 1 ≠ 0 := sub_ne_zero.mpr hq2_eq
      have hr0 : hr 0 = -1 := by
        have h := mul_eq_zero.mp (by linear_combination h1_13 - h1_1 - h1_3 : (hq 2 - 1) * (hr 0 + 1) = 0)
        linear_combination h.resolve_left hne
      simp only [hr0] at h4_28 h4_2 h4_8
      exact hne (by linear_combination h4_28 - h4_2 - h4_8)
  · -- (1, 2): Hq = e4 + e7 - 2*e5 + ∑ hq_s f_s ⇒ 1 = 0!
    exfalso
    let uH (v : Edge5 → K) : Edge5 → K :=
      Function.update v (edge5Of 2 1)
        (-v (edge5Of 2 2) + 2 * v (mkEdge5 1 3 (by decide)) - ∑ s : Fin 6, hq s * v (faceW2Edge 2 s))
    have huH (v : Edge5 → K) : eval (uH v) Hq = 0 := by
      simp only [Hq, uH, k₀, goodK0, rLin, map_add, map_sub, map_mul,
        eval_C, eval_X, Fin.sum_univ_six, edge5Of, faceW2Edge_2_0, faceW2Edge_2_1, faceW2Edge_2_2, faceW2Edge_2_3, faceW2Edge_2_4, faceW2Edge_2_5, mkEdge5]
      simp [Function.update, mkEdge5]; ring
    have h0_6 := hev_H 0 (uH (fun e ↦ if e = mkEdge5 1 4 (by decide) then 1 else 0)) (huH _)
    have h0_8 := hev_H 0 (uH (fun e ↦ if e = mkEdge5 2 4 (by decide) then 1 else 0)) (huH _)
    have h1_0 := hev_H 1 (uH (fun e ↦ if e = mkEdge5 0 1 (by decide) then 1 else 0)) (huH _)
    have h1_5 := hev_H 1 (uH (fun e ↦ if e = mkEdge5 1 3 (by decide) then 1 else 0)) (huH _)
    have h1_6 := hev_H 1 (uH (fun e ↦ if e = mkEdge5 1 4 (by decide) then 1 else 0)) (huH _)
    have h1_7 := hev_H 1 (uH (fun e ↦ if e = mkEdge5 2 3 (by decide) then 1 else 0)) (huH _)
    have h1_06 := hev_H 1 (uH (fun e ↦ (if e = mkEdge5 0 1 (by decide) then 1 else 0) + (if e = mkEdge5 1 4 (by decide) then 1 else 0))) (huH _)
    have h1_56 := hev_H 1 (uH (fun e ↦ (if e = mkEdge5 1 3 (by decide) then 1 else 0) + (if e = mkEdge5 1 4 (by decide) then 1 else 0))) (huH _)
    have h3_1 := hev_H 3 (uH (fun e ↦ if e = mkEdge5 0 2 (by decide) then 1 else 0)) (huH _)
    have h3_8 := hev_H 3 (uH (fun e ↦ if e = mkEdge5 2 4 (by decide) then 1 else 0)) (huH _)
    simp only [hfac_eval, remPair, rLin, uH,
      Fin.sum_univ_six, map_mul, map_sub, eval_C, eval_X, edge5Of, faceW2Edge_0_0, faceW2Edge_0_1, faceW2Edge_0_2, faceW2Edge_0_3, faceW2Edge_0_4, faceW2Edge_0_5, faceW2Edge_1_0, faceW2Edge_1_1, faceW2Edge_1_2, faceW2Edge_1_3, faceW2Edge_1_4, faceW2Edge_1_5, faceW2Edge_2_0, faceW2Edge_2_1, faceW2Edge_2_2, faceW2Edge_2_3, faceW2Edge_2_4, faceW2Edge_2_5, faceW2Edge_3_0, faceW2Edge_3_1, faceW2Edge_3_2, faceW2Edge_3_3, faceW2Edge_3_4, faceW2Edge_3_5, mkEdge5] at h0_6 h0_8 h1_0 h1_5 h1_6 h1_7 h1_06 h1_56 h3_1 h3_8 hsum_hq
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, Function.update] at h0_6 h0_8 h1_0 h1_5 h1_6 h1_7 h1_06 h1_56 h3_1 h3_8
    have hq4 : hq 4 = 0 := by linear_combination h0_8 - hs4
    have hq0 : hq 0 = 0 := by linear_combination h1_06 - h1_6
    have hr3 : hr 3 = 0 := by linear_combination -h1_7 + hs3
    have hq1 : hq 1 = 0 := by linear_combination h3_1 - hs1
    have hq5 : hq 5 = 0 := by linear_combination h3_8 - hs5
    have hq3 : hq 3 = 1 := by
      simp only [hq4] at h1_56 h1_5 h1_6; linear_combination h1_56
    have hq2 : hq 2 = -1 := by linear_combination hsum_hq - hq0 - hq1 - hq3 - hq4 - hq5
    have hr2 : hr 2 = 0 := by rw [hq2] at hs2; linear_combination -hs2
    simp only [hq0, hq2, hq4, hr2] at h0_6
    exact one_ne_zero (by linear_combination h0_6)
  · -- (1, 3): Hq = e4 - e5 - e6 + e9 + ∑ hq_s f_s ⇒ 1 = 0!
    exfalso
    let uH (v : Edge5 → K) : Edge5 → K :=
      Function.update v (edge5Of 4 1)
        (v (edge5Of 4 3) + v (mkEdge5 1 2 (by decide)) - v (mkEdge5 1 3 (by decide)) +
          ∑ s : Fin 6, hq s * v (faceW2Edge 4 s))
    have huH (v : Edge5 → K) : eval (uH v) Hq = 0 := by
      simp only [Hq, uH, k₀, goodK0, rLin, map_add, map_sub, map_mul,
        eval_C, eval_X, Fin.sum_univ_six, edge5Of, faceW2Edge_4_0, faceW2Edge_4_1, faceW2Edge_4_2, faceW2Edge_4_3, faceW2Edge_4_4, faceW2Edge_4_5, mkEdge5]
      simp [Function.update, mkEdge5]; ring
    have h0_5 := hev_H 0 (uH (fun e ↦ if e = mkEdge5 1 3 (by decide) then 1 else 0)) (huH _)
    have h0_8 := hev_H 0 (uH (fun e ↦ if e = mkEdge5 2 4 (by decide) then 1 else 0)) (huH _)
    have h1_0 := hev_H 1 (uH (fun e ↦ if e = mkEdge5 0 1 (by decide) then 1 else 0)) (huH _)
    have h1_3 := hev_H 1 (uH (fun e ↦ if e = mkEdge5 0 4 (by decide) then 1 else 0)) (huH _)
    have h1_4 := hev_H 1 (uH (fun e ↦ if e = mkEdge5 1 2 (by decide) then 1 else 0)) (huH _)
    have h1_5 := hev_H 1 (uH (fun e ↦ if e = mkEdge5 1 3 (by decide) then 1 else 0)) (huH _)
    have h1_9 := hev_H 1 (uH (fun e ↦ if e = mkEdge5 3 4 (by decide) then 1 else 0)) (huH _)
    have h1_05 := hev_H 1 (uH (fun e ↦ (if e = mkEdge5 0 1 (by decide) then 1 else 0) + (if e = mkEdge5 1 3 (by decide) then 1 else 0))) (huH _)
    have h1_45 := hev_H 1 (uH (fun e ↦ (if e = mkEdge5 1 2 (by decide) then 1 else 0) + (if e = mkEdge5 1 3 (by decide) then 1 else 0))) (huH _)
    simp only [hfac_eval, remPair, rLin, uH,
      Fin.sum_univ_six, map_mul, map_sub, eval_C, eval_X, edge5Of, faceW2Edge_0_0, faceW2Edge_0_1, faceW2Edge_0_2, faceW2Edge_0_3, faceW2Edge_0_4, faceW2Edge_0_5, faceW2Edge_1_0, faceW2Edge_1_1, faceW2Edge_1_2, faceW2Edge_1_3, faceW2Edge_1_4, faceW2Edge_1_5, faceW2Edge_4_0, faceW2Edge_4_1, faceW2Edge_4_2, faceW2Edge_4_3, faceW2Edge_4_4, faceW2Edge_4_5, mkEdge5] at h0_5 h0_8 h1_0 h1_3 h1_4 h1_5 h1_9 h1_05 h1_45 hsum_hq
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, Function.update] at h0_5 h0_8 h1_0 h1_3 h1_4 h1_5 h1_9 h1_05 h1_45
    have hr4 : hr 4 = 0 := by linear_combination -h0_8 + hs4
    have hq0 : hq 0 = 0 := by linear_combination h1_05 - h1_5
    have hq2 : hq 2 = 0 := by linear_combination -h1_3 + hs2
    have hq3 : hq 3 = 0 := by linear_combination h1_45 - h1_5
    have hq5 : hq 5 = 0 := by linear_combination h1_9 - hs5
    have hq4 : hq 4 = 1 := by linear_combination h1_5
    have hq1 : hq 1 = -1 := by linear_combination hsum_hq - hq0 - hq2 - hq3 - hq4 - hq5
    have hr1 : hr 1 = 0 := by rw [hq1] at hs1; linear_combination -hs1
    simp only [hq1, hq2, hq4, hr1] at h0_5
    exact one_ne_zero (by linear_combination h0_5)
  · -- (2, 3): Hq = -e8 + e9 + ∑ hq_s f_s ⇒ uniquely pinned to IsPRedNorm 2 3 N!
    let uH (v : Edge5 → K) : Edge5 → K :=
      Function.update v (edge5Of 4 2) (v (edge5Of 4 3) + ∑ s : Fin 6, hq s * v (faceW2Edge 4 s))
    have huH (v : Edge5 → K) : eval (uH v) Hq = 0 := by
      simp only [Hq, uH, k₀, goodK0, rLin, map_add, map_sub, map_mul,
        eval_C, eval_X, Fin.sum_univ_six, edge5Of, faceW2Edge_4_0, faceW2Edge_4_1, faceW2Edge_4_2, faceW2Edge_4_3, faceW2Edge_4_4, faceW2Edge_4_5, mkEdge5]
      simp [Function.update, mkEdge5]; ring
    have h0_0 := hev_H 0 (uH (fun e ↦ if e = mkEdge5 0 1 (by decide) then 1 else 0)) (huH _)
    have h0_5 := hev_H 0 (uH (fun e ↦ if e = mkEdge5 1 3 (by decide) then 1 else 0)) (huH _)
    have h0_6 := hev_H 0 (uH (fun e ↦ if e = mkEdge5 1 4 (by decide) then 1 else 0)) (huH _)
    have h0_05 := hev_H 0 (uH (fun e ↦ (if e = mkEdge5 0 1 (by decide) then 1 else 0) + (if e = mkEdge5 1 3 (by decide) then 1 else 0))) (huH _)
    have h0_06 := hev_H 0 (uH (fun e ↦ (if e = mkEdge5 0 1 (by decide) then 1 else 0) + (if e = mkEdge5 1 4 (by decide) then 1 else 0))) (huH _)
    have h2_2 := hev_H 2 (uH (fun e ↦ if e = mkEdge5 0 3 (by decide) then 1 else 0)) (huH _)
    have h2_5 := hev_H 2 (uH (fun e ↦ if e = mkEdge5 1 3 (by decide) then 1 else 0)) (huH _)
    have h2_6 := hev_H 2 (uH (fun e ↦ if e = mkEdge5 1 4 (by decide) then 1 else 0)) (huH _)
    have h2_9 := hev_H 2 (uH (fun e ↦ if e = mkEdge5 3 4 (by decide) then 1 else 0)) (huH _)
    have h3_2 := hev_H 3 (uH (fun e ↦ if e = mkEdge5 0 3 (by decide) then 1 else 0)) (huH _)
    have h3_9 := hev_H 3 (uH (fun e ↦ if e = mkEdge5 3 4 (by decide) then 1 else 0)) (huH _)
    have h3_29 := hev_H 3 (uH (fun e ↦ (if e = mkEdge5 0 3 (by decide) then 1 else 0) + (if e = mkEdge5 3 4 (by decide) then 1 else 0))) (huH _)
    simp only [hfac_eval, remPair, rLin, uH,
      Fin.sum_univ_six, map_mul, map_sub, eval_C, eval_X, edge5Of, faceW2Edge_0_0, faceW2Edge_0_1, faceW2Edge_0_2, faceW2Edge_0_3, faceW2Edge_0_4, faceW2Edge_0_5, faceW2Edge_2_0, faceW2Edge_2_1, faceW2Edge_2_2, faceW2Edge_2_3, faceW2Edge_2_4, faceW2Edge_2_5, faceW2Edge_3_0, faceW2Edge_3_1, faceW2Edge_3_2, faceW2Edge_3_3, faceW2Edge_3_4, faceW2Edge_3_5, faceW2Edge_4_0, faceW2Edge_4_1, faceW2Edge_4_2, faceW2Edge_4_3, faceW2Edge_4_4, faceW2Edge_4_5, mkEdge5] at h0_0 h0_5 h0_6 h0_05 h0_06 h2_2 h2_5 h2_6 h2_9 h3_2 h3_9 h3_29 hsum_hq hsum_hr
    simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff, Function.update] at h0_0 h0_5 h0_6 h0_05 h0_06 h2_2 h2_5 h2_6 h2_9 h3_2 h3_9 h3_29
    have hq2 : hq 2 = 0 := by linear_combination -h0_6 + hs2
    have hq4 : hq 4 = 0 := by linear_combination h2_6 - hs4
    have hr5 : hr 5 = 0 := by linear_combination -h2_9 + hs5
    have hq1 : hq 1 = 0 := by simp only [hq2] at h2_2; linear_combination h2_2 - hs1
    have hq3 : hq 3 = 0 := by simp only [hq4] at h2_5; linear_combination -h2_5 + hs3
    have hq5 : hq 5 = 1 := by simp only [hq2, hr5] at h3_29 h3_2 h3_9; linear_combination h3_29 - h3_2 - h3_9
    have hq0 : hq 0 = -1 := by linear_combination hsum_hq - hq1 - hq2 - hq3 - hq4 - hq5
    have hr0 : hr 0 = 0 := by rw [hq0] at hs0; linear_combination -hs0
    simp only [hq0, hq1, hq2, hq4, hr0, hr5] at h0_0 h0_5 h0_6 h0_05 h0_06 hsum_hr
    have hr4 : hr 4 = -1 := by linear_combination -h0_0
    have hr2 : hr 2 = 1 := by linear_combination h0_06 - h0_0 - h0_6
    have hr1 : hr 1 = -1 := by linear_combination h0_05 - h0_0 - h0_5
    have hr3 : hr 3 = 1 := by linear_combination hsum_hr - hr1 - hr2 - hr4
    right
    refine ⟨⟨rfl, rfl⟩, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s t hst ↦ ?_⟩
    · have h := (h23 s).1; simp [remPair] at h; rw [h]; fin_cases s <;> simp [hq0, hq1, hq2, hq3, hq4, hq5]
    · have h := (h23 s).2.1; simp [remPair] at h; rw [h]; fin_cases s <;> simp [hq0, hq1, hq2, hq3, hq4, hq5]
    · rw [(h23 s).2.2.1]; fin_cases s <;> simp [hr0, hr1, hr2, hr3, hr4, hr5]
    · rw [(h23 s).2.2.2.1]; fin_cases s <;> simp [hr0, hr1, hr2, hr3, hr4, hr5]
    · rw [h22 s t hst]; fin_cases s <;> fin_cases t <;> simp [hq0, hq1, hq2, hq3, hq4, hq5, hr0, hr1, hr2, hr3, hr4, hr5]

/-- **Master UFD `G₂(B)` Dichotomy (`pa_dvd_B2_dichotomy_of_cross`)**:
For ANY ordered pair `q₁ < q₂`, `CB` with `CB ∅ M = lam * pairB33 q₁ q₂ M` (`lam ≠ 0`, `c ≠ 0`)
and layer sums `∑ s, CB {s} {m} = 0`, and ANY family `F : Fin 5 → MvPolynomial Edge5 K` satisfying
`F k₁ * G₂(CB; k₂) = F k₂ * G₂(CB; k₁)` with `¬(G₂(CB; k₀) ∣ F k₀)`:
the normalized `B₂` table `normCB CB lam c` MUST satisfy either `IsPRedNorm` or `IsPRedRemNorm`
(in particular, ALL 4 middle pairs `(0,2),(0,3),(1,2),(1,3)` are UNCONDITIONALLY IMPOSSIBLE)! -/
theorem pa_dvd_B2_dichotomy_of_cross [CharZero K] {q₁ q₂ : Fin 4} (hlt : q₁ < q₂)
    {lam c : K} (hlam : lam ≠ 0) (hc : c ≠ 0)
    {CB : Finset (Fin 6) → Finset (Fin 4) → K}
    (hCB33 : ∀ M : Finset (Fin 4), M.card = 2 → CB ∅ M = lam * pairB33 q₁ q₂ M)
    (hCB_lsum : ∀ m : Fin 4, ∑ s : Fin 6, CB {s} {m} = 0)
    (F : Fin 5 → MvPolynomial Edge5 K)
    (hcross : ∀ k₁ k₂ : Fin 5,
      F k₁ * paDvdFaceG 2 CB q₁ q₂ c k₂ = F k₂ * paDvdFaceG 2 CB q₁ q₂ c k₁)
    (hndvd : ¬ (paDvdFaceG 2 CB q₁ q₂ c (goodK0 q₁ q₂) ∣ F (goodK0 q₁ q₂))) :
    IsPRedNorm q₁ q₂ (normCB CB lam c) ∨ IsPRedRemNorm q₁ q₂ (normCB CB lam c) := by
  let k₀ := goodK0 q₁ q₂
  let ma := (remPair q₁ q₂).1
  let mb := (remPair q₁ q₂).2
  let N := normCB CB lam c
  have hN33 (M : Finset (Fin 4)) (hM : M.card = 2) : N ∅ M = pairB33 q₁ q₂ M := by
    simp only [N, normCB, hM, Nat.sub_self, pow_zero, mul_one, hCB33 M hM, mul_div_cancel_left₀ _ hlam]
  have hN01 := hN33 {0, 1} (by decide); have hN02 := hN33 {0, 2} (by decide)
  have hN03 := hN33 {0, 3} (by decide); have hN12 := hN33 {1, 2} (by decide)
  have hN13 := hN33 {1, 3} (by decide); have hN23 := hN33 {2, 3} (by decide)
  have hN_lsum (m : Fin 4) : ∑ s : Fin 6, N {s} {m} = 0 := by
    have h1 : (∑ s : Fin 6, N {s} {m}) = (∑ s : Fin 6, CB {s} {m}) / (lam * c) := by
      simp only [N, normCB, Finset.card_singleton, show (2 : ℕ) - 1 = 1 by decide, pow_one, Finset.sum_div]
    rw [h1, hCB_lsum m, zero_div]
  have hG_scale (k : Fin 5) := paDvdFaceG_two_eq_scale CB q₁ q₂ hlam hc k
  have hcrossN (k₁ k₂ : Fin 5) :
      F k₁ * paDvdFaceG 2 N q₁ q₂ 1 k₂ = F k₂ * paDvdFaceG 2 N q₁ q₂ 1 k₁ := by
    have h := hcross k₁ k₂
    rw [hG_scale k₁, hG_scale k₂] at h
    have hCne : (MvPolynomial.C (lam * c ^ 2) : MvPolynomial Edge5 K) ≠ 0 := fun h0 ↦
      mul_ne_zero hlam (pow_ne_zero 2 hc) (MvPolynomial.C_injective Edge5 K (by simpa using h0))
    have hfac : MvPolynomial.C (lam * c ^ 2) *
        (F k₁ * paDvdFaceG 2 N q₁ q₂ 1 k₂ - F k₂ * paDvdFaceG 2 N q₁ q₂ 1 k₁) = 0 := by
      linear_combination h
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hCne)
  have hndvdN : ¬ (paDvdFaceG 2 N q₁ q₂ 1 k₀ ∣ F k₀) := by
    rintro ⟨Q, hQ⟩
    apply hndvd
    refine ⟨MvPolynomial.C (lam * c ^ 2)⁻¹ * Q, ?_⟩
    rw [hQ, hG_scale k₀]
    have h1 : (MvPolynomial.C (lam * c ^ 2) * MvPolynomial.C (lam * c ^ 2)⁻¹ : MvPolynomial Edge5 K) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ (mul_ne_zero hlam (pow_ne_zero 2 hc)), map_one]
    calc paDvdFaceG 2 N q₁ q₂ 1 k₀ * Q
        = 1 * (paDvdFaceG 2 N q₁ q₂ 1 k₀ * Q) := (one_mul _).symm
      _ = (MvPolynomial.C (lam * c ^ 2) * MvPolynomial.C (lam * c ^ 2)⁻¹) *
            (paDvdFaceG 2 N q₁ q₂ 1 k₀ * Q) := by rw [h1]
      _ = MvPolynomial.C (lam * c ^ 2) * paDvdFaceG 2 N q₁ q₂ 1 k₀ *
            (MvPolynomial.C (lam * c ^ 2)⁻¹ * Q) := by ring
  let G0 : MvPolynomial Edge5 K := paDvdFaceG 2 N q₁ q₂ 1 k₀
  have hG0_star : aeval (starSub (K := K) k₀) G0 =
      (MvPolynomial.C (starSign q₁ q₂ q₁) * X q₁ - MvPolynomial.C (starSign q₁ q₂ q₂) * X q₂) *
      (MvPolynomial.C (starSign q₁ q₂ ma) * X ma - MvPolynomial.C (starSign q₁ q₂ mb) * X mb) := by
    apply MvPolynomial.funext; intro v
    have hst : eval v (aeval (starSub (K := K) k₀) G0) = eval (starVec k₀ v) G0 := by
      rw [eval_aeval_eq]; congr 2; funext e; unfold starSub starVec; split_ifs <;> simp
    rw [hst]
    rcases fin4_lt_cases hlt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · simp only [G0, k₀, ma, mb, eval_paDvdFaceG_two_expand, hN01, hN02, hN03, hN12, hN13, hN23,
        pairB33, remPair, goodK0, starSign, rLin, Fin.sum_univ_six, Fin.sum_univ_four,
        map_mul, map_sub, eval_C, eval_X, starVec, edge5Of]; simp [mkEdge5]; ring
  have hG0_ne : G0 ≠ 0 := by
    intro h0; rw [h0, map_zero] at hG0_star
    have hne : (MvPolynomial.C (starSign q₁ q₂ q₁) * X q₁ - MvPolynomial.C (starSign q₁ q₂ q₂) * X q₂ :
        MvPolynomial (Fin 4) K) *
        (MvPolynomial.C (starSign q₁ q₂ ma) * X ma - MvPolynomial.C (starSign q₁ q₂ mb) * X mb) ≠ 0 := by
      intro h1
      have hev := congrArg (MvPolynomial.eval (fun m : Fin 4 ↦ if m = q₁ ∨ m = ma then (1 : K) else 0)) h1
      have hq1_ne_q2 : q₁ ≠ q₂ := ne_of_lt hlt
      have hma_ne_q2 : ma ≠ q₂ := by dsimp only [ma]; rcases fin4_lt_cases hlt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      have hmb_ne_q1 : mb ≠ q₁ := by dsimp only [mb]; rcases fin4_lt_cases hlt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      have hmb_ne_ma : mb ≠ ma := by dsimp only [ma, mb]; rcases fin4_lt_cases hlt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      simp only [map_zero, map_mul, map_sub, eval_C, eval_X, true_or, or_true, ↓reduceIte,
        hq1_ne_q2.symm, hma_ne_q2.symm, hmb_ne_q1, hmb_ne_ma, or_self, mul_one, mul_zero, sub_zero] at hev
      exact mul_ne_zero (starSign_ne_zero q₁ q₂ q₁) (starSign_ne_zero q₁ q₂ ma) hev
    exact hne hG0_star.symm
  by_cases hIrr : Irreducible G0
  · exfalso
    have hP : Prime G0 := UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrr
    have hdvd_all (k : Fin 5) : G0 ∣ paDvdFaceG 2 N q₁ q₂ 1 k := by
      have h1 : G0 ∣ F k₀ * paDvdFaceG 2 N q₁ q₂ 1 k := ⟨F k, by linear_combination hcrossN k₀ k⟩
      exact (hP.dvd_or_dvd h1).resolve_left hndvdN
    have hex_l (k : Fin 5) : ∃ l : K, paDvdFaceG 2 N q₁ q₂ 1 k = MvPolynomial.C l * G0 := by
      obtain ⟨Q, hQ⟩ := hdvd_all k
      rw [mul_comm] at hQ
      have hQ0 : Q.IsHomogeneous 0 :=
        isHomogeneous_left_of_mul (k := 0) (m := 2) hG0_ne (paDvdFaceG_isHomogeneous 2 N q₁ q₂ 1 k₀)
          (by simpa [hQ] using paDvdFaceG_isHomogeneous 2 N q₁ q₂ 1 k)
      refine ⟨Q.coeff 0, ?_⟩
      have hQC : Q = MvPolynomial.C (Q.coeff 0) := by
        ext d; by_cases hd : d = 0
        · subst hd; simp [coeff_C]
        · have h0 : Q.coeff d = 0 := by
            by_contra hne; have hw := hQ0 hne
            have hsum0 : ∑ j ∈ d.support, d j = 0 := by simpa [Finsupp.weight_apply, Finsupp.sum] using hw
            apply hd; ext i
            have hle : d i ≤ ∑ j ∈ d.support, d j := by
              by_cases hi : i ∈ d.support
              · exact Finset.single_le_sum (f := fun j ↦ d j) (fun _ _ ↦ Nat.zero_le _) hi
              · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
            simp; omega
          rw [h0, coeff_C, ite_eq_right (Ne.symm hd)]
      conv_lhs => rw [hQ, hQC]
    choose l hl using hex_l
    exact pa_dvd_B2_no_prop hlt hlam hc hCB33 l fun k ↦ by
      rw [hG_scale k, hG_scale k₀, hl k]; ring
  · have hG0_not_unit : ¬ IsUnit G0 := by
      intro hu
      obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
      have hv0 : v ≠ 0 := fun h ↦ one_ne_zero (α := MvPolynomial Edge5 K) (by simpa [h] using hv.symm)
      have hadd := totalDegree_mul_eq_add hG0_ne hv0
      have h1d : (1 : MvPolynomial Edge5 K).totalDegree = 0 := by rw [← map_one (MvPolynomial.C (σ := Edge5))]; exact MvPolynomial.totalDegree_C 1
      rw [hv, h1d, (paDvdFaceG_isHomogeneous 2 N q₁ q₂ 1 k₀).totalDegree hG0_ne] at hadd
      omega
    have hfac_ex : ∃ P Q : MvPolynomial Edge5 K, G0 = P * Q ∧ ¬ IsUnit P ∧ ¬ IsUnit Q := by
      rw [irreducible_iff] at hIrr; push Not at hIrr
      obtain ⟨P, Q, hPQ, hPu, hQu⟩ := hIrr hG0_not_unit
      exact ⟨P, Q, hPQ, hPu, hQu⟩
    obtain ⟨P, Q, hPQ, hPu, hQu⟩ := hfac_ex
    obtain ⟨hPh, hQh⟩ := isHomogeneous_one_of_mul_isHomogeneous_two (hPQ ▸ hG0_ne)
      (hPQ ▸ paDvdFaceG_isHomogeneous 2 N q₁ q₂ 1 k₀) hPu hQu
    have hP0 : P ≠ 0 := left_ne_zero_of_mul (hPQ ▸ hG0_ne)
    have hQ0 : Q ≠ 0 := right_ne_zero_of_mul (hPQ ▸ hG0_ne)
    let Lq : MvPolynomial (Fin 4) K :=
      MvPolynomial.C (starSign q₁ q₂ q₁) * X q₁ - MvPolynomial.C (starSign q₁ q₂ q₂) * X q₂
    let Lrem : MvPolynomial (Fin 4) K :=
      MvPolynomial.C (starSign q₁ q₂ ma) * X ma - MvPolynomial.C (starSign q₁ q₂ mb) * X mb
    have hLq_ne : Lq ≠ 0 := fun h0 ↦ by
      have hev := congrArg (MvPolynomial.eval (fun m : Fin 4 ↦ if m = q₁ then (1 : K) else 0)) h0
      simp [Lq, ne_of_lt hlt |>.symm] at hev; exact starSign_ne_zero q₁ q₂ q₁ hev
    have hLrem_ne : Lrem ≠ 0 := fun h0 ↦ by
      have hev := congrArg (MvPolynomial.eval (fun m : Fin 4 ↦ if m = ma then (1 : K) else 0)) h0
      have hne_ab : ma ≠ mb := by dsimp only [ma, mb]; rcases fin4_lt_cases hlt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      simp [Lrem, hne_ab.symm] at hev; exact starSign_ne_zero q₁ q₂ ma hev
    have hLq_h : Lq.IsHomogeneous 1 :=
      ((MvPolynomial.isHomogeneous_C (Fin 4) _).mul (MvPolynomial.isHomogeneous_X K q₁)).sub
        ((MvPolynomial.isHomogeneous_C (Fin 4) _).mul (MvPolynomial.isHomogeneous_X K q₂))
    have hLq_p : Prime Lq := UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_of_isHomogeneous_one hLq_ne hLq_h)
    have hst_mul : aeval (starSub (K := K) k₀) P * aeval (starSub (K := K) k₀) Q = Lq * Lrem := by
      rw [← map_mul, ← hPQ]; exact hG0_star
    have hmatch (A B : MvPolynomial Edge5 K) (hAB : G0 = A * B)
        (hAh : A.IsHomogeneous 1) (hBh : B.IsHomogeneous 1)
        (hLq_dvd : Lq ∣ aeval (starSub (K := K) k₀) A) :
        IsPRedNorm q₁ q₂ N ∨ IsPRedRemNorm q₁ q₂ N := by
      obtain ⟨C1, hC1⟩ := hLq_dvd
      have hst_hom1 (R : MvPolynomial Edge5 K) (hRh : R.IsHomogeneous 1) :
          (aeval (starSub (K := K) k₀) R).IsHomogeneous 1 := by
        rw [R.as_sum, map_sum]
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd ↦ ?_
        have hdn : Finsupp.weight (1 : Edge5 → ℕ) d = 1 := hRh (MvPolynomial.mem_support_iff.mp hd)
        rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, Finsupp.prod, map_prod]
        have hst1 (e : Edge5) : (starSub (K := K) k₀ e).IsHomogeneous 1 := by
          unfold starSub; split_ifs
          · exact MvPolynomial.isHomogeneous_X K 0
          · exact MvPolynomial.isHomogeneous_X K 1
          · exact MvPolynomial.isHomogeneous_X K 2
          · exact MvPolynomial.isHomogeneous_X K 3
          · exact MvPolynomial.isHomogeneous_zero (Fin 4) K 1
        have hpr : (∏ i ∈ d.support, aeval (starSub (K := K) k₀) ((X i : MvPolynomial Edge5 K) ^ d i)).IsHomogeneous (∑ i ∈ d.support, d i) :=
          MvPolynomial.IsHomogeneous.prod d.support _ (fun i ↦ d i) fun i _ ↦ by
            rw [map_pow, aeval_X]; simpa using (hst1 i).pow (d i)
        have hsum1 : ∑ i ∈ d.support, d i = 1 := by simpa [Finsupp.weight_apply, Finsupp.sum] using hdn
        rw [hsum1] at hpr; simpa using (MvPolynomial.isHomogeneous_C (Fin 4) _).mul hpr
      have hC1_0 : C1.IsHomogeneous 0 :=
        isHomogeneous_left_of_mul (k := 0) (m := 1) hLq_ne hLq_h
          (by rw [mul_comm, ← hC1]; simpa using hst_hom1 A hAh)
      have hC1_eq : C1 = MvPolynomial.C (C1.coeff 0) := by
        ext d; by_cases hd : d = 0
        · subst hd; simp [coeff_C]
        · have hc0 : C1.coeff d = 0 := by
            by_contra hne; have hw := hC1_0 hne
            have hsum0 : ∑ j ∈ d.support, d j = 0 := by simpa [Finsupp.weight_apply, Finsupp.sum] using hw
            apply hd; ext i
            have hle : d i ≤ ∑ j ∈ d.support, d j := by
              by_cases hi : i ∈ d.support
              · exact Finset.single_le_sum (f := fun j ↦ d j) (fun _ _ ↦ Nat.zero_le _) hi
              · rw [Finsupp.notMem_support_iff.mp hi]; exact Nat.zero_le _
            simp; omega
          rw [hc0, coeff_C, ite_eq_right (Ne.symm hd)]
      let α : K := C1.coeff 0
      have hα_ne : α ≠ 0 := by
        intro h0
        have hA_st0 : aeval (starSub (K := K) k₀) A = 0 := by
          rw [hC1, hC1_eq]; change Lq * MvPolynomial.C α = 0; rw [h0, map_zero, mul_zero]
        have hm := congrArg (aeval (starSub (K := K) k₀)) hAB
        rw [hG0_star, map_mul, hA_st0, zero_mul] at hm
        exact mul_ne_zero hLq_ne hLrem_ne hm
      let A' : MvPolynomial Edge5 K := MvPolynomial.C α⁻¹ * A
      let B' : MvPolynomial Edge5 K := MvPolynomial.C α * B
      have hAB' : G0 = A' * B' := by
        dsimp only [A', B']; rw [hAB]
        have h1 : (MvPolynomial.C α⁻¹ * MvPolynomial.C α : MvPolynomial Edge5 K) = 1 := by
          rw [← map_mul, inv_mul_cancel₀ hα_ne, map_one]
        calc A * B = 1 * (A * B) := (one_mul _).symm
          _ = (MvPolynomial.C α⁻¹ * MvPolynomial.C α) * (A * B) := by rw [h1]
          _ = MvPolynomial.C α⁻¹ * A * (MvPolynomial.C α * B) := by ring
      have hA'st : aeval (starSub (K := K) k₀) A' = Lq := by
        dsimp only [A']; rw [map_mul, aeval_C, algebraMap_eq, hC1, hC1_eq]
        rw [mul_comm Lq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hα_ne, map_one, one_mul]
      have hB'st : aeval (starSub (K := K) k₀) B' = Lrem := by
        have hm := congrArg (aeval (starSub (K := K) k₀)) hAB'
        rw [hG0_star, map_mul, hA'st] at hm
        have hfac : Lq * (Lrem - aeval (starSub (K := K) k₀) B') = 0 := by linear_combination hm
        exact (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hLq_ne)).symm
      have hlin_repr (R : MvPolynomial Edge5 K) (hRh : R.IsHomogeneous 1) :
          R = (∑ m : Fin 4, MvPolynomial.C (R.coeff (Finsupp.single (edge5Of k₀ m) 1)) * X (edge5Of k₀ m)) +
              (∑ s : Fin 6, MvPolynomial.C (R.coeff (Finsupp.single (faceW2Edge k₀ s) 1)) * X (faceW2Edge k₀ s)) := by
        have hsum_all : R = ∑ e : Edge5, MvPolynomial.C (R.coeff (Finsupp.single e 1)) * X e := by
          ext d; rw [coeff_sum]
          by_cases h1 : ∑ i ∈ d.support, d i = 1
          · obtain ⟨e, rfl⟩ : ∃ e : Edge5, d = Finsupp.single e 1 := by
              have hne : d.support.Nonempty := by
                by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; simp [he] at h1
              obtain ⟨e, he⟩ := hne
              have hde1 : d e = 1 := by
                have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he)
                have := Finset.add_sum_erase d.support d he; omega
              have hrest0 : ∑ i ∈ d.support.erase e, d i = 0 := by have := Finset.add_sum_erase d.support d he; omega
              refine ⟨e, ?_⟩; ext i; by_cases hi : i = e
              · subst hi; simp [hde1]
              · rw [Finsupp.single_eq_of_ne hi]; by_contra hdi
                have hle := Finset.single_le_sum (f := fun j ↦ d j) (fun _ _ ↦ Nat.zero_le _)
                  (Finset.mem_erase.mpr ⟨hi, Finsupp.mem_support_iff.mpr hdi⟩)
                omega
            rw [Finset.sum_eq_single e]
            · simp [coeff_C_mul, coeff_X]
            · intro e' _ hne
              have hns : Finsupp.single e' 1 ≠ Finsupp.single e 1 := fun h ↦ hne (by
                have := congrArg (fun f : Edge5 →₀ ℕ ↦ f e') h; simp [hne] at this)
              simp [coeff_C_mul, coeff_X, hns]
            · intro h; exact absurd (Finset.mem_univ e) h
          · have h0 : R.coeff d = 0 := by
              by_contra hc0; apply h1; simpa [Finsupp.weight_apply, Finsupp.sum] using hRh hc0
            rw [h0]; symm; refine Finset.sum_eq_zero fun e _ ↦ ?_
            rw [coeff_C_mul, coeff_X]
            have hne : Finsupp.single e 1 ≠ d := fun heq ↦ h1 (by rw [← heq]; simp)
            simp [hne]
        conv_lhs => rw [hsum_all]
        have hunion (k : Fin 5) : (Finset.univ.image (edge5Of k)) ∪ (Finset.univ.image (faceW2Edge k)) = Finset.univ := by
          revert k; decide
        have hdisj (k : Fin 5) : Disjoint (Finset.univ.image (edge5Of k)) (Finset.univ.image (faceW2Edge k)) := by
          revert k; decide
        rw [← hunion k₀, Finset.sum_union (hdisj k₀),
          Finset.sum_image (fun a _ b _ h ↦ edge5Of_injective_right k₀ h),
          Finset.sum_image (fun a _ b _ h ↦ faceW2Edge_injective k₀ h)]
      have hA'h : A'.IsHomogeneous 1 := by simpa using (MvPolynomial.isHomogeneous_C Edge5 α⁻¹).mul hAh
      have hB'h : B'.IsHomogeneous 1 := by simpa using (MvPolynomial.isHomogeneous_C Edge5 α).mul hBh
      have hstar_coeff (R : MvPolynomial Edge5 K) (hRh : R.IsHomogeneous 1) (m : Fin 4) :
          R.coeff (Finsupp.single (edge5Of k₀ m) 1) =
            eval (fun i : Fin 4 ↦ if i = m then (1 : K) else 0) (aeval (starSub (K := K) k₀) R) := by
        conv_rhs => rw [hlin_repr R hRh]
        simp only [map_add, map_sum, map_mul, aeval_C, algebraMap_eq, aeval_X, starSub_edge5Of,
          starSub_faceW2Edge, mul_zero, Finset.sum_const_zero, add_zero, eval_C, eval_X, mul_ite, mul_one]
        simp [Finset.sum_ite_eq']
      have hr_hom (j : Fin 5) : (rLin (K := K) q₁ q₂ 1 j).IsHomogeneous 1 := by
        unfold rLin
        simpa using (MvPolynomial.isHomogeneous_C Edge5 (1 : K)).mul
          ((MvPolynomial.isHomogeneous_X K _).sub (MvPolynomial.isHomogeneous_X K _))
      -- Express `A'` and `B'` in the `(r, f)` basis by subtracting `r_{q₁} - r_{q₂}` and `r_{ma} - r_{mb}`!
      let DA : MvPolynomial Edge5 K :=
        A' - (rLin q₁ q₂ 1 (k₀.succAbove q₁) - rLin q₁ q₂ 1 (k₀.succAbove q₂))
      let DB : MvPolynomial Edge5 K :=
        B' - (rLin q₁ q₂ 1 (k₀.succAbove ma) - rLin q₁ q₂ 1 (k₀.succAbove mb))
      have hDA_h : DA.IsHomogeneous 1 := hA'h.sub ((hr_hom _).sub (hr_hom _))
      have hDB_h : DB.IsHomogeneous 1 := hB'h.sub ((hr_hom _).sub (hr_hom _))
      have hDA_st : aeval (starSub (K := K) k₀) DA = 0 := by
        dsimp only [DA, k₀, Lq]
        rw [map_sub, map_sub, hA'st, aeval_starSub_rLin hlt (1 : K), aeval_starSub_rLin hlt (1 : K)]
        simp [Lq]
      have hDB_st : aeval (starSub (K := K) k₀) DB = 0 := by
        dsimp only [DB, k₀, Lrem]
        rw [map_sub, map_sub, hB'st, aeval_starSub_rLin hlt (1 : K), aeval_starSub_rLin hlt (1 : K)]
        simp [Lrem]
      let hq : Fin 6 → K := fun s ↦ DA.coeff (Finsupp.single (faceW2Edge k₀ s) 1)
      let hr : Fin 6 → K := fun s ↦ DB.coeff (Finsupp.single (faceW2Edge k₀ s) 1)
      have hA'_eq : A' =
          rLin q₁ q₂ 1 (k₀.succAbove q₁) - rLin q₁ q₂ 1 (k₀.succAbove q₂) +
          ∑ s : Fin 6, MvPolynomial.C (hq s) * X (faceW2Edge k₀ s) := by
        have hDA_eq : DA = ∑ s : Fin 6, MvPolynomial.C (hq s) * X (faceW2Edge k₀ s) := by
          conv_lhs => rw [hlin_repr DA hDA_h]
          have h0 : ∀ m : Fin 4, DA.coeff (Finsupp.single (edge5Of k₀ m) 1) = 0 := fun m ↦ by
            rw [hstar_coeff DA hDA_h m, hDA_st, map_zero]
          simp [h0, hq]
        linear_combination hDA_eq
      have hB'_eq : B' =
          rLin q₁ q₂ 1 (k₀.succAbove ma) - rLin q₁ q₂ 1 (k₀.succAbove mb) +
          ∑ s : Fin 6, MvPolynomial.C (hr s) * X (faceW2Edge k₀ s) := by
        have hDB_eq : DB = ∑ s : Fin 6, MvPolynomial.C (hr s) * X (faceW2Edge k₀ s) := by
          conv_lhs => rw [hlin_repr DB hDB_h]
          have h0 : ∀ m : Fin 4, DB.coeff (Finsupp.single (edge5Of k₀ m) 1) = 0 := fun m ↦ by
            rw [hstar_coeff DB hDB_h m, hDB_st, map_zero]
          simp [h0, hr]
        linear_combination hDB_eq
      have hA'ne : A' ≠ 0 := fun h0 ↦ hLq_ne (by rw [← hA'st, h0, map_zero])
      have hB'ne : B' ≠ 0 := fun h0 ↦ hLrem_ne (by rw [← hB'st, h0, map_zero])
      have hA'p : Prime A' := UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_of_isHomogeneous_one hA'ne hA'h)
      have hB'p : Prime B' := UniqueFactorizationMonoid.irreducible_iff_prime.mp (irreducible_of_isHomogeneous_one hB'ne hB'h)
      have hnot_B_dvd_A : ¬ (B' ∣ A') := by
        rintro ⟨R, hR⟩
        have hm := congrArg (aeval (starSub (K := K) k₀)) hR
        rw [hA'st, map_mul, hB'st] at hm
        have hev := congrArg (MvPolynomial.eval (fun m : Fin 4 ↦ if m = q₁ then (1 : K) else 0)) hm
        have hma_ne : ma ≠ q₁ := by dsimp only [ma]; rcases fin4_lt_cases hlt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        have hmb_ne : mb ≠ q₁ := by dsimp only [mb]; rcases fin4_lt_cases hlt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
        simp only [Lq, Lrem, map_mul, map_sub, eval_C, eval_X, ↓reduceIte, ne_of_lt hlt |>.symm,
          hma_ne, hmb_ne, mul_one, mul_zero, sub_zero, sub_self, zero_mul] at hev
        exact starSign_ne_zero q₁ q₂ q₁ hev
      have hor : ¬ (A' ∣ F k₀) ∨ ¬ (B' ∣ F k₀) := by
        by_contra hall; push Not at hall
        obtain ⟨⟨R, hR⟩, hB_dvd⟩ := hall
        rw [hR] at hB_dvd
        have hB_dvd_R : B' ∣ R := (hB'p.dvd_or_dvd hB_dvd).resolve_left hnot_B_dvd_A
        obtain ⟨S, rfl⟩ := hB_dvd_R
        exact hndvdN ⟨S, by rw [hR]; change A' * (B' * S) = G0 * S; rw [hAB']; ring⟩
      have hfac_eq : paDvdFaceG 2 N q₁ q₂ 1 k₀ =
          (rLin q₁ q₂ 1 (k₀.succAbove q₁) - rLin q₁ q₂ 1 (k₀.succAbove q₂) +
           ∑ s : Fin 6, MvPolynomial.C (hq s) * X (faceW2Edge k₀ s)) *
          (rLin q₁ q₂ 1 (k₀.succAbove ma) - rLin q₁ q₂ 1 (k₀.succAbove mb) +
           ∑ s : Fin 6, MvPolynomial.C (hr s) * X (faceW2Edge k₀ s)) := by
        rw [← hA'_eq, ← hB'_eq]; exact hAB'
      rcases hor with hnotA | hnotB
      · left
        refine pa_dvd_B2_q_factor_unique hlt hN33 hN_lsum hq hr hfac_eq fun k ↦ ?_
        rw [← hA'_eq]
        have h1 : A' ∣ F k₀ * paDvdFaceG 2 N q₁ q₂ 1 k := ⟨F k * B', by
          have h := hcrossN k₀ k; change F k₀ * _ = F k * G0 at h; rw [h, hAB']; ring⟩
        exact (hA'p.dvd_or_dvd h1).resolve_left hnotA
      · right
        refine pa_dvd_B2_rem_factor_unique hlt hN33 hN_lsum hq hr hfac_eq fun k ↦ ?_
        rw [← hB'_eq]
        have h1 : B' ∣ F k₀ * paDvdFaceG 2 N q₁ q₂ 1 k := ⟨F k * A', by
          have h := hcrossN k₀ k; change F k₀ * _ = F k * G0 at h; rw [h, hAB']; ring⟩
        exact (hB'p.dvd_or_dvd h1).resolve_left hnotB
    have hLq_dvd_mul : Lq ∣ aeval (starSub (K := K) k₀) P * aeval (starSub (K := K) k₀) Q :=
      ⟨Lrem, hst_mul⟩
    rcases hLq_p.dvd_or_dvd hLq_dvd_mul with hP_dvd | hQ_dvd
    · exact hmatch P Q hPQ hPh hQh hP_dvd
    · exact hmatch Q P (by rw [hPQ, mul_comm]) hQh hPh hQ_dvd

end PaDvdB2Algebra

end IntegrableSystems.BHCC.GlobalO1LevelIdeal
