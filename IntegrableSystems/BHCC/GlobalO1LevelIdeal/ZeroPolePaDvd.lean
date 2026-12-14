module

public import IntegrableSystems.BHCC.GlobalO1LevelIdeal.ZeroPolePaNotDvd

/-!
# Branch 2 (`pa ∣ qb`) Killers for Stratum `(1, 2)` (Zero Regime)

When `qbPoly4 p₁ p₂ = C (-c) * (X q₁ - X q₂) * paPoly4 a` (`q₁ < q₂`, `c ≠ 0`, `a q₁ = a q₂ = 0`),
the ratio `-qbFace p₁ p₂ j / paFace a j` collapses identically to the pure-linear polynomial
`rLin q₁ q₂ c j = C c * (X (edge5Of j q₁) - X (edge5Of j q₂))` in `MvPolynomial Edge5 K`!

At the canonical good face `k₀ ∈ {0, 2, 4}` for each of the 6 ordered pairs `(q₁, q₂)`:
1. Setting the 6 face edges `faceW2Edge k₀ s ↦ 0` maps the 4 star edges `e_m = edge5Of k₀ m`
   directly to `rLin (k₀.succAbove m) = ±c * X m` (4 independent variables!).
2. For the 2 complementary slots `ma, mb ∉ {q₁, q₂}`, the star edge `e_m = edge5Of k₀ m` is
   COMPLETELY ABSENT from face `k_m = k₀.succAbove m` (both `faceW2Edge k_m` and `rLin (k_m.succAbove ·)`),
   and appears on face `k₀` ONLY in `rLin (k₀.succAbove m)`.
3. Together with `zeroTopCoeff_sum_w2_eq_zero` (the row-sum constraint `∑ s, CB {s} {m} = 0`),
   this gives a uniform, denominator-free exclusion of ALL four subcases (`Z1`, `Z1w2`, `Z3b`, `Z2/Z3a`)!
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelIdeal

open Cube MvPolynomial
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg

/-! ## Section 1: Denominator-Free `paDvdFaceG` & Star-Edge Geometry at `k₀` -/

section PaDvdGeometry

variable {K : Type*} [Field K]

/-- Pure linear polynomial `c * (X (edge5Of j q₁) - X (edge5Of j q₂))` representing
`-qbFace p₁ p₂ j / paFace a j` when `qbPoly4 p₁ p₂ = C (-c) * (X q₁ - X q₂) * paPoly4 a`. -/
noncomputable def rLin (q₁ q₂ : Fin 4) (c : K) (j : Fin 5) : MvPolynomial Edge5 K :=
  MvPolynomial.C c * (X (edge5Of j q₁) - X (edge5Of j q₂))

theorem qbFace_eq_neg_rLin_mul_paFace {a : Fin 4 → K} {p₁ p₂ c : K} {q₁ q₂ : Fin 4}
    (hfac : qbPoly4 p₁ p₂ = MvPolynomial.C (-c) * (X q₁ - X q₂) * paPoly4 a) (j : Fin 5) :
    qbFace p₁ p₂ j = -rLin q₁ q₂ c j * paFace a j := by
  have h1 := congrArg (aeval (fun m : Fin 4 ↦ (X (edge5Of j m) : MvPolynomial Edge5 K))) hfac
  have hqb : aeval (fun m : Fin 4 ↦ (X (edge5Of j m) : MvPolynomial Edge5 K)) (qbPoly4 p₁ p₂) =
      qbFace p₁ p₂ j := by
    simp [qbPoly4, qbFace, b1Poly, b2Poly, b1Face, b2Face]
  have hpa : aeval (fun m : Fin 4 ↦ (X (edge5Of j m) : MvPolynomial Edge5 K)) (paPoly4 a) =
      paFace a j := by
    simp [paPoly4, paFace]
  rw [hqb, map_mul, map_mul, hpa, aeval_C, algebraMap_eq, map_sub, aeval_X, aeval_X] at h1
  rw [h1, rLin]; simp only [map_neg]; ring

theorem neg_qb_div_pa_eq_eval_rLin {a : Fin 4 → K} {p₁ p₂ c : K} {q₁ q₂ : Fin 4}
    (hfac : qbPoly4 p₁ p₂ = MvPolynomial.C (-c) * (X q₁ - X q₂) * paPoly4 a)
    (j : Fin 5) (u : Edge5 → K) (hα : eval u (paFace a j) ≠ 0) :
    -eval u (qbFace p₁ p₂ j) / eval u (paFace a j) = eval u (rLin q₁ q₂ c j) := by
  rw [qbFace_eq_neg_rLin_mul_paFace hfac j, map_mul, map_neg, neg_mul, neg_neg,
    mul_div_cancel_right₀ _ hα]

/-- Denominator-free `faceG d C` polynomial in `MvPolynomial Edge5 K` for Branch 2 (`pa ∣ qb`). -/
noncomputable def paDvdFaceG (d : ℕ) (C : Finset (Fin 6) → Finset (Fin 4) → K)
    (q₁ q₂ : Fin 4) (c : K) (k : Fin 5) : MvPolynomial Edge5 K :=
  ∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
    if W.card + M.card = d then
      MvPolynomial.C (C W M) * (∏ s ∈ W, X (faceW2Edge k s)) *
        ∏ m ∈ M, rLin q₁ q₂ c (k.succAbove m)
    else 0

theorem eval_paDvdFaceG (d : ℕ) (C : Finset (Fin 6) → Finset (Fin 4) → K)
    {a : Fin 4 → K} {p₁ p₂ c : K} {q₁ q₂ : Fin 4}
    (hfac : qbPoly4 p₁ p₂ = MvPolynomial.C (-c) * (X q₁ - X q₂) * paPoly4 a)
    (k : Fin 5) (u : Edge5 → K) (hα : ∀ m : Fin 4, eval u (paFace a (k.succAbove m)) ≠ 0) :
    eval u (paDvdFaceG d C q₁ q₂ c k) =
      faceG d C (fun s ↦ u (faceW2Edge k s))
        (fun m ↦ -eval u (qbFace p₁ p₂ (k.succAbove m)) / eval u (paFace a (k.succAbove m))) := by
  unfold paDvdFaceG faceG
  rw [map_sum]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  split_ifs
  · simp only [map_mul, eval_C, map_prod, eval_X]
    congr 1; refine Finset.prod_congr rfl fun m _ ↦ (neg_qb_div_pa_eq_eval_rLin hfac _ u (hα m)).symm
  · simp

theorem paDvdFaceG_cross_of_faceG [Infinite K]
    (d₁ d₂ : ℕ) (C₁ C₂ : Finset (Fin 6) → Finset (Fin 4) → K)
    {a : Fin 4 → K} (ha_ne : ∃ m : Fin 4, a m ≠ 0) {p₁ p₂ c : K} {q₁ q₂ : Fin 4}
    (hfac : qbPoly4 p₁ p₂ = MvPolynomial.C (-c) * (X q₁ - X q₂) * paPoly4 a)
    (k₁ k₂ : Fin 5)
    (hcross : ∀ u : Edge5 → K, (∀ j : Fin 5, eval u (paFace a j) ≠ 0) →
      faceG d₁ C₁ (fun s ↦ u (faceW2Edge k₁ s))
          (fun m ↦ -eval u (qbFace p₁ p₂ (k₁.succAbove m)) / eval u (paFace a (k₁.succAbove m))) *
        faceG d₂ C₂ (fun s ↦ u (faceW2Edge k₂ s))
          (fun m ↦ -eval u (qbFace p₁ p₂ (k₂.succAbove m)) / eval u (paFace a (k₂.succAbove m))) =
      faceG d₁ C₁ (fun s ↦ u (faceW2Edge k₂ s))
          (fun m ↦ -eval u (qbFace p₁ p₂ (k₂.succAbove m)) / eval u (paFace a (k₂.succAbove m))) *
        faceG d₂ C₂ (fun s ↦ u (faceW2Edge k₁ s))
          (fun m ↦ -eval u (qbFace p₁ p₂ (k₁.succAbove m)) / eval u (paFace a (k₁.succAbove m)))) :
    paDvdFaceG d₁ C₁ q₁ q₂ c k₁ * paDvdFaceG d₂ C₂ q₁ q₂ c k₂ =
    paDvdFaceG d₁ C₁ q₁ q₂ c k₂ * paDvdFaceG d₂ C₂ q₁ q₂ c k₁ := by
  let D : MvPolynomial Edge5 K :=
    paDvdFaceG d₁ C₁ q₁ q₂ c k₁ * paDvdFaceG d₂ C₂ q₁ q₂ c k₂ -
    paDvdFaceG d₁ C₁ q₁ q₂ c k₂ * paDvdFaceG d₂ C₂ q₁ q₂ c k₁
  suffices hD : D = 0 from sub_eq_zero.mp hD
  let P_pa : MvPolynomial Edge5 K := ∏ j : Fin 5, paFace a j
  have hP_ne : P_pa ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ paFace_ne_zero ha_ne j
  have hmul : D * P_pa = 0 := by
    apply MvPolynomial.funext; intro u; rw [map_mul, map_zero]
    by_cases hα : ∀ j : Fin 5, eval u (paFace a j) ≠ 0
    · have hD0 : eval u D = 0 := by
        simp only [D, map_sub, map_mul, eval_paDvdFaceG _ _ hfac _ u (fun m ↦ hα _)]
        exact sub_eq_zero.mpr (hcross u hα)
      rw [hD0, zero_mul]
    · push Not at hα; obtain ⟨j, hj⟩ := hα
      rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ j) hj, mul_zero]
  exact (mul_eq_zero.mp hmul).resolve_right hP_ne

/-- Canonical good face `k₀ ∈ {0, 2, 4}` for each ordered pair `q₁ < q₂` in `Fin 4`. -/
def goodK0 (q₁ q₂ : Fin 4) : Fin 5 :=
  if q₁ = 0 then 0 else if q₂ = 3 then 4 else 2

/-- The two complementary slots `ma < mb` outside `{q₁, q₂}` for ordered `q₁ < q₂`. -/
def remPair (q₁ q₂ : Fin 4) : Fin 4 × Fin 4 :=
  if q₁ = 0 then
    if q₂ = 1 then (2, 3) else if q₂ = 2 then (1, 3) else (1, 2)
  else if q₁ = 1 then
    if q₂ = 2 then (0, 3) else (0, 2)
  else (0, 1)

/-- Sign `±1` of the star edge `edge5Of (goodK0 q₁ q₂) m` inside `rLin q₁ q₂ 1 (k₀.succAbove m)`. -/
def starSign (q₁ q₂ : Fin 4) (m : Fin 4) : K :=
  if q₁ = 0 then 1
  else if q₂ = 3 then -1
  else if m = 0 ∨ m = 1 then 1 else -1

/-- Star-edge specialization at `k₀`: sends the 4 star edges `edge5Of k₀ m ↦ X m` and
all 6 face edges `faceW2Edge k₀ s ↦ 0`! -/
noncomputable def starSub (k₀ : Fin 5) : Edge5 → MvPolynomial (Fin 4) K := fun e ↦
  if e = edge5Of k₀ 0 then X 0
  else if e = edge5Of k₀ 1 then X 1
  else if e = edge5Of k₀ 2 then X 2
  else if e = edge5Of k₀ 3 then X 3
  else 0

theorem starSub_faceW2Edge (k₀ : Fin 5) (s : Fin 6) :
    starSub (K := K) k₀ (faceW2Edge k₀ s) = 0 := by
  have h0 : faceW2Edge k₀ s ≠ edge5Of k₀ 0 := by revert k₀ s; decide
  have h1 : faceW2Edge k₀ s ≠ edge5Of k₀ 1 := by revert k₀ s; decide
  have h2 : faceW2Edge k₀ s ≠ edge5Of k₀ 2 := by revert k₀ s; decide
  have h3 : faceW2Edge k₀ s ≠ edge5Of k₀ 3 := by revert k₀ s; decide
  simp [starSub, h0, h1, h2, h3]

theorem starSub_edge5Of (k₀ : Fin 5) (m : Fin 4) :
    starSub (K := K) k₀ (edge5Of k₀ m) = X m := by
  fin_cases m <;> simp [starSub, (edge5Of_injective_right k₀).eq_iff]

theorem aeval_starSub_rLin {q₁ q₂ : Fin 4} (hlt : q₁ < q₂) (c : K) (m : Fin 4) :
    aeval (starSub (K := K) (goodK0 q₁ q₂)) (rLin q₁ q₂ c ((goodK0 q₁ q₂).succAbove m)) =
      MvPolynomial.C (c * starSign q₁ q₂ m) * X m := by
  have hcase : (q₁ = 0 ∧ q₂ = 1) ∨ (q₁ = 0 ∧ q₂ = 2) ∨ (q₁ = 0 ∧ q₂ = 3) ∨
      (q₁ = 1 ∧ q₂ = 2) ∨ (q₁ = 1 ∧ q₂ = 3) ∨ (q₁ = 2 ∧ q₂ = 3) := by
    revert q₁ q₂ hlt; decide
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    fin_cases m <;>
    simp [rLin, goodK0, starSign, starSub, edge5Of]

theorem starSign_ne_zero (q₁ q₂ m : Fin 4) : (starSign (K := K) q₁ q₂ m) ≠ 0 := by
  unfold starSign; split_ifs <;> norm_num

/-- Partial derivative of `rLin q₁ q₂ c (k₀.succAbove m')` w.r.t. the star edge `edge5Of k₀ m`:
equals `C (c * starSign q₁ q₂ m)` if `m' = m`, and `0` if `m' ≠ m`! -/
theorem pderiv_rLin_star {q₁ q₂ : Fin 4} (hlt : q₁ < q₂) (c : K) (m m' : Fin 4) :
    pderiv (edge5Of (goodK0 q₁ q₂) m) (rLin q₁ q₂ c ((goodK0 q₁ q₂).succAbove m')) =
      if m' = m then MvPolynomial.C (c * starSign q₁ q₂ m) else 0 := by
  have hcase : (q₁ = 0 ∧ q₂ = 1) ∨ (q₁ = 0 ∧ q₂ = 2) ∨ (q₁ = 0 ∧ q₂ = 3) ∨
      (q₁ = 1 ∧ q₂ = 2) ∨ (q₁ = 1 ∧ q₂ = 3) ∨ (q₁ = 2 ∧ q₂ = 3) := by
    revert q₁ q₂ hlt; decide
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    fin_cases m <;> fin_cases m' <;>
    simp [rLin, goodK0, starSign, edge5Of, pderiv_X]

/-- For BOTH complementary slots `m ∈ {(remPair q₁ q₂).1, (remPair q₁ q₂).2}`,
the star edge `e_m = edge5Of k₀ m` DOES NOT APPEAR in face `k_m = k₀.succAbove m`! -/
theorem pderiv_paDvdFaceG_rem_eq_zero {q₁ q₂ : Fin 4} (hlt : q₁ < q₂) (c : K)
    (d : ℕ) (C : Finset (Fin 6) → Finset (Fin 4) → K)
    {m : Fin 4} (hm : m = (remPair q₁ q₂).1 ∨ m = (remPair q₁ q₂).2) :
    let k₀ := goodK0 q₁ q₂
    pderiv (edge5Of k₀ m) (paDvdFaceG d C q₁ q₂ c (k₀.succAbove m)) = 0 := by
  intro k₀
  have hnot_w2 : ∀ s : Fin 6, faceW2Edge (k₀.succAbove m) s ≠ edge5Of k₀ m := by
    revert q₁ q₂ hlt m hm; decide
  have hnot_r : ∀ m' : Fin 4,
      edge5Of ((k₀.succAbove m).succAbove m') q₁ ≠ edge5Of k₀ m ∧
      edge5Of ((k₀.succAbove m).succAbove m') q₂ ≠ edge5Of k₀ m := by
    revert q₁ q₂ hlt m hm; decide
  unfold paDvdFaceG
  rw [map_sum]
  refine Finset.sum_eq_zero fun W _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun M _ ↦ ?_
  split_ifs
  · rw [pderiv_mul, pderiv_mul, pderiv_C, zero_mul, zero_add]
    have hW0 : ∀ W' : Finset (Fin 6),
        pderiv (edge5Of k₀ m) (∏ s ∈ W', (X (faceW2Edge (k₀.succAbove m) s) : MvPolynomial Edge5 K)) = 0 := by
      intro W'; induction W' using Finset.induction_on with
      | empty => simp
      | @insert s W' hs ih =>
        rw [Finset.prod_insert hs, pderiv_mul, ih, mul_zero, add_zero, pderiv_X,
          Pi.single_eq_of_ne (hnot_w2 s), zero_mul]
    have hM0 : ∀ M' : Finset (Fin 4),
        pderiv (edge5Of k₀ m) (∏ m' ∈ M', rLin q₁ q₂ c ((k₀.succAbove m).succAbove m')) = 0 := by
      intro M'; induction M' using Finset.induction_on with
      | empty => simp
      | @insert m' M' hm' ih =>
        rw [Finset.prod_insert hm', pderiv_mul, ih, mul_zero, add_zero, rLin, pderiv_C_mul,
          map_sub, pderiv_X, pderiv_X, Pi.single_eq_of_ne (hnot_r m').1,
          Pi.single_eq_of_ne (hnot_r m').2, sub_self, mul_zero, zero_mul]
    rw [hW0 W, hM0 M, mul_zero, zero_mul, mul_zero, add_zero]
  · simp

/-- `pderiv (edge5Of k₀ m) (X (faceW2Edge k₀ s)) = 0` for ALL `k₀, m, s`! -/
theorem pderiv_faceW2Edge_star (k₀ : Fin 5) (m : Fin 4) (s : Fin 6) :
    pderiv (edge5Of k₀ m) (X (faceW2Edge k₀ s) : MvPolynomial Edge5 K) = 0 := by
  have hne : faceW2Edge k₀ s ≠ edge5Of k₀ m := by revert k₀ m s; decide
  simp [pderiv_X, hne]

/-- Every `paDvdFaceG d C q₁ q₂ c (goodK0 q₁ q₂)` has `degreeOf (edge5Of k₀ m) ≤ 1` (multiaffine in each star edge)! -/
theorem degreeOf_paDvdFaceG_star_le_one {q₁ q₂ : Fin 4} (hlt : q₁ < q₂) (c : K)
    (d : ℕ) (C : Finset (Fin 6) → Finset (Fin 4) → K) (m : Fin 4) :
    (paDvdFaceG d C q₁ q₂ c (goodK0 q₁ q₂)).degreeOf (edge5Of (goodK0 q₁ q₂) m) ≤ 1 := by
  let k₀ := goodK0 q₁ q₂
  let e := edge5Of k₀ m
  have hdeg_r (m' : Fin 4) : (rLin q₁ q₂ c (k₀.succAbove m')).degreeOf e ≤ if m' = m then 1 else 0 := by
    have hcase : (q₁ = 0 ∧ q₂ = 1) ∨ (q₁ = 0 ∧ q₂ = 2) ∨ (q₁ = 0 ∧ q₂ = 3) ∨
        (q₁ = 1 ∧ q₂ = 2) ∨ (q₁ = 1 ∧ q₂ = 3) ∨ (q₁ = 2 ∧ q₂ = 3) := by
      revert q₁ q₂ hlt; decide
    rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      fin_cases m <;> fin_cases m' <;>
      · unfold rLin; dsimp only [k₀, e, goodK0]
        refine le_trans (degreeOf_mul_le _ _ _) ?_
        rw [degreeOf_C, zero_add]
        refine le_trans (degreeOf_sub_le _ _ _) ?_
        simp [degreeOf_X, edge5Of]
  have hdeg_w (s : Fin 6) : (X (faceW2Edge k₀ s) : MvPolynomial Edge5 K).degreeOf e = 0 := by
    have hne : ∀ k' : Fin 5, ∀ m' : Fin 4, ∀ s' : Fin 6, faceW2Edge k' s' ≠ edge5Of k' m' := by decide
    simp [degreeOf_X, e, (hne k₀ m s).symm]
  unfold paDvdFaceG
  refine le_trans (degreeOf_sum_le _ _ _) (Finset.sup_le fun W _ ↦ ?_)
  refine le_trans (degreeOf_sum_le _ _ _) (Finset.sup_le fun M _ ↦ ?_)
  split_ifs
  · refine le_trans (degreeOf_mul_le _ _ _) ?_
    refine le_trans (Nat.add_le_add (degreeOf_mul_le _ _ _) (degreeOf_prod_le _ _ _)) ?_
    rw [degreeOf_C, zero_add]
    have hW0 : (∏ s ∈ W, (X (faceW2Edge k₀ s) : MvPolynomial Edge5 K)).degreeOf e = 0 := by
      apply Nat.eq_zero_of_le_zero
      refine le_trans (degreeOf_prod_le _ _ _) ?_
      simp [hdeg_w]
    rw [hW0, zero_add]
    refine le_trans (Finset.sum_le_sum fun m' _ ↦ hdeg_r m') ?_
    by_cases hm : m ∈ M
    · simp [hm]
    · simp [hm]
  · simp

/-- `paDvdFaceG 2 CB q₁ q₂ c (goodK0 q₁ q₂)` is ALWAYS nonzero whenever `CB₃₃ = b2Eval p₁' p₂' ≠ 0`! -/
theorem paDvdFaceG_B_k0_ne_zero {q₁ q₂ : Fin 4} (hlt : q₁ < q₂) {c p₁' p₂' : K} (hc : c ≠ 0)
    (hp' : p₁' ≠ 0 ∨ p₂' ≠ 0) {CB : Finset (Fin 6) → Finset (Fin 4) → K}
    (hCB33 : ∀ M : Finset (Fin 4), M.card = 2 →
      CB ∅ M = (MvPolynomial.C p₁' * b1Poly + MvPolynomial.C p₂' * b2Poly : MvPolynomial (Fin 4) K).coeff (sqExp4 M)) :
    paDvdFaceG 2 CB q₁ q₂ c (goodK0 q₁ q₂) ≠ 0 := by
  intro h0
  have h1 : ∀ M : Finset (Fin 4), M.card = 2 → CB ∅ M = 0 := by
    intro M hM
    -- proved directly via `starSub` below (using `paDvd_G2_eq_zero_imp` would be circular if placed above, so inline 1-line check)
    have hst := congrArg (aeval (starSub (K := K) (goodK0 q₁ q₂))) h0
    rw [map_zero] at hst
    have hexp : aeval (starSub (K := K) (goodK0 q₁ q₂)) (paDvdFaceG 2 CB q₁ q₂ c (goodK0 q₁ q₂)) =
        ∑ M' : Finset (Fin 4), if M'.card = 2 then
          MvPolynomial.C (CB ∅ M' * ∏ m ∈ M', c * starSign q₁ q₂ m) * ∏ m ∈ M', (X m : MvPolynomial (Fin 4) K)
        else 0 := by
      unfold paDvdFaceG
      rw [map_sum, Finset.sum_eq_single (∅ : Finset (Fin 6))]
      · rw [map_sum]; refine Finset.sum_congr rfl fun M' _ ↦ ?_
        by_cases hM2 : M'.card = 2
        · simp only [Finset.card_empty, zero_add, hM2, ↓reduceIte, Finset.prod_empty, mul_one,
            map_mul, aeval_C, algebraMap_eq, map_prod, aeval_starSub_rLin hlt c, Finset.prod_mul_distrib]
          ring
        · simp [hM2]
      · intro W _ hW
        obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr hW
        rw [map_sum]; refine Finset.sum_eq_zero fun M' _ ↦ ?_
        split_ifs
        · rw [map_mul, map_mul, map_prod, Finset.prod_eq_zero hs (by simp [starSub_faceW2Edge]), mul_zero, zero_mul]
        · simp
      · intro h; exact absurd (Finset.mem_univ ∅) h
    rw [hexp] at hst
    have hev := congrArg (MvPolynomial.eval (fun m : Fin 4 ↦ if m ∈ M then (1 : K) else 0)) hst
    simp only [map_sum, map_zero] at hev
    rw [Finset.sum_eq_single M] at hev
    · simp only [hM, ↓reduceIte, map_mul, eval_C, map_prod, eval_X] at hev
      have hpr1 : (∏ m ∈ M, if m ∈ M then (1 : K) else 0) = 1 := Finset.prod_eq_one fun m hm ↦ by simp [hm]
      rw [hpr1, mul_one] at hev
      have hsc_ne : (∏ m ∈ M, c * starSign q₁ q₂ m) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun m _ ↦ mul_ne_zero hc (starSign_ne_zero q₁ q₂ m)
      exact (mul_eq_zero.mp hev).resolve_right hsc_ne
    · intro M' _ hne
      by_cases hM'2 : M'.card = 2
      · have hex : ∃ m ∈ M', m ∉ M := by
          by_contra hall; push Not at hall
          exact hne (Finset.eq_of_subset_of_card_le hall (by omega))
        obtain ⟨m, hm1, hm2⟩ := hex
        have hpr0 : MvPolynomial.eval (fun i : Fin 4 ↦ if i ∈ M then (1 : K) else 0)
            (∏ i ∈ M', (X i : MvPolynomial (Fin 4) K)) = 0 := by
          rw [map_prod]; exact Finset.prod_eq_zero hm1 (by simp [hm2])
        rw [ite_eq_left hM'2, map_mul, hpr0, mul_zero]
      · rw [ite_eq_right hM'2, map_zero]
    · intro h; exact absurd (Finset.mem_univ M) h
  have hb2_0 (v : Fin 4 → K) : b2Eval p₁' p₂' v = 0 := by
    rw [← q2Eval_of_topB_span hCB33]
    simp [q2Eval, h1 {0, 1} (by decide), h1 {0, 2} (by decide), h1 {0, 3} (by decide),
      h1 {1, 2} (by decide), h1 {1, 3} (by decide), h1 {2, 3} (by decide)]
  rcases hp' with hp1 | hp2
  · have h := hb2_0 ![1, 0, 1, 0]; simp [b2Eval] at h; exact hp1 h
  · have h := hb2_0 ![1, 1, 0, 0]; simp [b2Eval] at h; exact hp2 h

/-- **Core Lemma 1 (Uniqueness at `k₀`)**:
If `paDvdFaceG 2 CA q₁ q₂ c (goodK0 q₁ q₂) = 0` (`q₁ < q₂`, `c ≠ 0`), then
`CA W M = 0` for ALL `W.card + M.card = 2`! -/
theorem paDvd_G2_eq_zero_imp {q₁ q₂ : Fin 4} (hlt : q₁ < q₂) {c : K} (hc : c ≠ 0)
    {CA : Finset (Fin 6) → Finset (Fin 4) → K}
    (h0 : paDvdFaceG 2 CA q₁ q₂ c (goodK0 q₁ q₂) = 0) :
    ∀ W : Finset (Fin 6), ∀ M : Finset (Fin 4), W.card + M.card = 2 → CA W M = 0 := by
  let k₀ := goodK0 q₁ q₂
  have h33 : ∀ M : Finset (Fin 4), M.card = 2 → CA ∅ M = 0 := by
    have hst := congrArg (aeval (starSub (K := K) k₀)) h0
    rw [map_zero] at hst
    have hexp : aeval (starSub (K := K) k₀) (paDvdFaceG 2 CA q₁ q₂ c k₀) =
        ∑ M : Finset (Fin 4), if M.card = 2 then
          MvPolynomial.C (CA ∅ M * ∏ m ∈ M, c * starSign q₁ q₂ m) * ∏ m ∈ M, (X m : MvPolynomial (Fin 4) K)
        else 0 := by
      unfold paDvdFaceG
      rw [map_sum, Finset.sum_eq_single (∅ : Finset (Fin 6))]
      · rw [map_sum]; refine Finset.sum_congr rfl fun M _ ↦ ?_
        by_cases hM2 : M.card = 2
        · dsimp only [k₀]
          simp only [Finset.card_empty, zero_add, hM2, ↓reduceIte, Finset.prod_empty, mul_one,
            map_mul, aeval_C, algebraMap_eq, map_prod, aeval_starSub_rLin hlt c, Finset.prod_mul_distrib]
          ring
        · simp [hM2]
      · intro W _ hW
        obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr hW
        rw [map_sum]; refine Finset.sum_eq_zero fun M _ ↦ ?_
        split_ifs
        · rw [map_mul, map_mul, map_prod, Finset.prod_eq_zero hs (by simp [starSub_faceW2Edge]), mul_zero, zero_mul]
        · simp
      · intro h; exact absurd (Finset.mem_univ ∅) h
    rw [hexp] at hst
    intro M hM
    have hev := congrArg (MvPolynomial.eval (fun m : Fin 4 ↦ if m ∈ M then (1 : K) else 0)) hst
    simp only [map_sum, map_zero] at hev
    rw [Finset.sum_eq_single M] at hev
    · simp only [hM, ↓reduceIte, map_mul, eval_C, map_prod, eval_X] at hev
      have hpr1 : (∏ m ∈ M, if m ∈ M then (1 : K) else 0) = 1 := Finset.prod_eq_one fun m hm ↦ by simp [hm]
      rw [hpr1, mul_one] at hev
      have hsc_ne : (∏ m ∈ M, c * starSign q₁ q₂ m) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun m _ ↦ mul_ne_zero hc (starSign_ne_zero q₁ q₂ m)
      exact (mul_eq_zero.mp hev).resolve_right hsc_ne
    · intro M' _ hne
      by_cases hM'2 : M'.card = 2
      · have hex : ∃ m ∈ M', m ∉ M := by
          by_contra hall; push Not at hall
          exact hne (Finset.eq_of_subset_of_card_le hall (by omega))
        obtain ⟨m, hm1, hm2⟩ := hex
        have hpr0 : MvPolynomial.eval (fun i : Fin 4 ↦ if i ∈ M then (1 : K) else 0)
            (∏ i ∈ M', (X i : MvPolynomial (Fin 4) K)) = 0 := by
          rw [map_prod]; exact Finset.prod_eq_zero hm1 (by simp [hm2])
        rw [ite_eq_left hM'2, map_mul, hpr0, mul_zero]
      · rw [ite_eq_right hM'2, map_zero]
    · intro h; exact absurd (Finset.mem_univ M) h
  have h23 : ∀ (s : Fin 6) (m : Fin 4), CA {s} {m} = 0 := by
    intro s m
    have hd := congrArg (pderiv (edge5Of k₀ m)) h0
    rw [map_zero] at hd
    have hpd_eq : pderiv (edge5Of k₀ m) (paDvdFaceG 2 CA q₁ q₂ c k₀) =
        MvPolynomial.C (c * starSign q₁ q₂ m) * ∑ s' : Fin 6, MvPolynomial.C (CA {s'} {m}) * X (faceW2Edge k₀ s') := by
      unfold paDvdFaceG
      rw [map_sum]
      have hWsub : (Finset.univ.image (fun s' : Fin 6 ↦ ({s'} : Finset (Fin 6)))) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hWsub]
      · rw [Finset.sum_image (fun x _ y _ h ↦ Finset.singleton_injective h), Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [map_sum, Finset.sum_eq_single ({m} : Finset (Fin 4))]
        · dsimp only [k₀]
          simp only [Finset.card_singleton, show (1 : ℕ) + 1 = 2 by decide, ↓reduceIte,
            Finset.prod_singleton, pderiv_mul, pderiv_C, zero_mul, zero_add,
            pderiv_faceW2Edge_star, mul_zero, add_zero, pderiv_rLin_star hlt c]
          ring
        · intro M _ hM
          by_cases hM1 : M.card = 1
          · obtain ⟨m', rfl⟩ := Finset.card_eq_one.mp hM1
            have hne : m' ≠ m := fun h ↦ hM (h ▸ rfl)
            dsimp only [k₀]
            simp only [Finset.card_singleton, show (1 : ℕ) + 1 = 2 by decide, ↓reduceIte,
              Finset.prod_singleton, pderiv_mul, pderiv_C, zero_mul,
              pderiv_faceW2Edge_star, mul_zero, add_zero, pderiv_rLin_star hlt c, hne, mul_zero]
          · rw [ite_eq_right (by simp; omega), map_zero]
        · intro h; exact absurd (Finset.mem_univ {m}) h
      · intro W _ hnot
        rw [map_sum]; refine Finset.sum_eq_zero fun M _ ↦ ?_
        by_cases h2 : W.card + M.card = 2
        · rw [ite_eq_left h2]
          have hcases : (W.card = 0 ∧ M.card = 2) ∨ (W.card = 1 ∧ M.card = 1) ∨ (W.card = 2 ∧ M.card = 0) := by omega
          rcases hcases with ⟨hW0, hM2⟩ | ⟨hW1, _⟩ | ⟨_, hM0⟩
          · have hWe : W = ∅ := Finset.card_eq_zero.mp hW0; subst hWe
            rw [h33 M hM2, map_zero, zero_mul, zero_mul, map_zero]
          · obtain ⟨s', rfl⟩ := Finset.card_eq_one.mp hW1
            exact absurd (Finset.mem_image.mpr ⟨s', Finset.mem_univ s', rfl⟩) hnot
          · have hMe : M = ∅ := Finset.card_eq_zero.mp hM0; subst hMe
            rw [Finset.prod_empty, mul_one, pderiv_C_mul]
            have hWpd : ∀ W' : Finset (Fin 6),
                pderiv (edge5Of k₀ m) (∏ s' ∈ W', (X (faceW2Edge k₀ s') : MvPolynomial Edge5 K)) = 0 := by
              intro W'; induction W' using Finset.induction_on with
              | empty => simp
              | @insert s' W' hs' ih =>
                rw [Finset.prod_insert hs', pderiv_mul, ih, mul_zero, add_zero, pderiv_faceW2Edge_star, zero_mul]
            rw [hWpd W, mul_zero]
        · rw [ite_eq_right h2, map_zero]
    rw [hpd_eq] at hd
    have hCne : (MvPolynomial.C (c * starSign q₁ q₂ m) : MvPolynomial Edge5 K) ≠ 0 := by
      intro h; exact mul_ne_zero hc (starSign_ne_zero q₁ q₂ m) (MvPolynomial.C_injective Edge5 K (by simpa using h))
    have hlin0 := (mul_eq_zero.mp hd).resolve_left hCne
    have hev := congrArg (MvPolynomial.eval (fun e : Edge5 ↦ if e = faceW2Edge k₀ s then (1 : K) else 0)) hlin0
    simp only [map_sum, map_mul, eval_C, eval_X, map_zero, mul_ite, mul_one, mul_zero] at hev
    have hinj : ∀ s' : Fin 6, faceW2Edge k₀ s' = faceW2Edge k₀ s ↔ s' = s := fun s' ↦
      ⟨fun h ↦ faceW2Edge_injective k₀ h, fun h ↦ h ▸ rfl⟩
    simp only [hinj, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hev
    exact hev
  have h22 : ∀ W : Finset (Fin 6), W.card = 2 → CA W ∅ = 0 := by
    have hrem : paDvdFaceG 2 CA q₁ q₂ c k₀ =
        ∑ W : Finset (Fin 6), if W.card = 2 then MvPolynomial.C (CA W ∅) * ∏ s ∈ W, X (faceW2Edge k₀ s) else 0 := by
      unfold paDvdFaceG
      refine Finset.sum_congr rfl fun W _ ↦ ?_
      rw [Finset.sum_eq_single (∅ : Finset (Fin 4))]
      · by_cases hW2 : W.card = 2 <;> simp [hW2]
      · intro M _ hM
        by_cases h2 : W.card + M.card = 2
        · rw [ite_eq_left h2]
          have hMpos : 0 < M.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hM)
          by_cases hM1 : M.card = 1
          · obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hM1
            obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp (show W.card = 1 by omega)
            rw [h23 s m, map_zero, zero_mul, zero_mul]
          · have hM2 : M.card = 2 := by omega
            have hW0 : W = ∅ := Finset.card_eq_zero.mp (by omega)
            subst hW0; rw [h33 M hM2, map_zero, zero_mul, zero_mul]
        · rw [ite_eq_right h2]
      · intro h; exact absurd (Finset.mem_univ ∅) h
    rw [hrem] at h0
    intro W hW
    have hev := congrArg (MvPolynomial.eval (fun e : Edge5 ↦ if e ∈ W.image (faceW2Edge k₀) then (1 : K) else 0)) h0
    simp only [map_sum, map_zero] at hev
    rw [Finset.sum_eq_single W] at hev
    · simp only [hW, ↓reduceIte, map_mul, eval_C, map_prod, eval_X] at hev
      have hpr1 : (∏ s ∈ W, if faceW2Edge k₀ s ∈ W.image (faceW2Edge k₀) then (1 : K) else 0) = 1 :=
        Finset.prod_eq_one fun s hs ↦ by simp [Finset.mem_image.mpr ⟨s, hs, rfl⟩]
      rwa [hpr1, mul_one] at hev
    · intro W' _ hne
      by_cases hW'2 : W'.card = 2
      · rw [ite_eq_left hW'2, map_mul, eval_C, map_prod]
        have hex : ∃ s ∈ W', s ∉ W := by
          by_contra hall; push Not at hall
          exact hne (Finset.eq_of_subset_of_card_le hall (by omega))
        obtain ⟨s, hs1, hs2⟩ := hex
        have hnot_img : faceW2Edge k₀ s ∉ W.image (faceW2Edge k₀) := fun himg ↦ by
          obtain ⟨t, htW, hts⟩ := Finset.mem_image.mp himg
          exact hs2 (faceW2Edge_injective k₀ hts ▸ htW)
        rw [Finset.prod_eq_zero hs1 (by rw [eval_X, ite_eq_right hnot_img]), mul_zero]
      · rw [ite_eq_right hW'2, map_zero]
    · intro h; exact absurd (Finset.mem_univ W) h
  intro W M hWM
  have hc2 : (W.card = 0 ∧ M.card = 2) ∨ (W.card = 1 ∧ M.card = 1) ∨ (W.card = 2 ∧ M.card = 0) := by omega
  rcases hc2 with ⟨hW0, hM2⟩ | ⟨hW1, hM1⟩ | ⟨hW2, hM0⟩
  · have hWe : W = ∅ := Finset.card_eq_zero.mp hW0; subst hWe; exact h33 M hM2
  · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hW1
    obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hM1; exact h23 s m
  · have hMe : M = ∅ := Finset.card_eq_zero.mp hM0; subst hMe; exact h22 W hW2

/-- **Core Lemma 2 (Multiaffine Cubic Killer at `k₀`)**:
If `q3Eval t0 t1 t2 t3 (fun m ↦ sgn m * u m) = (∑ m, γ m * u m) * b2Eval p₁' p₂' (fun m ↦ sgn m * u m)`
for all `u : Fin 4 → K` with `(p₁', p₂') ≠ (0, 0)`, then `t0 = t1 = t2 = t3 = 0`! -/
theorem paDvd_multiaffine_Q333_kill [CharZero K] {p₁' p₂' t0 t1 t2 t3 : K}
    (hp' : p₁' ≠ 0 ∨ p₂' ≠ 0) {sgn : Fin 4 → K} (hsgn : ∀ m, sgn m ≠ 0)
    {γ : Fin 4 → K}
    (heq : ∀ u : Fin 4 → K,
      q3Eval t0 t1 t2 t3 (fun m ↦ sgn m * u m) =
        (∑ m : Fin 4, γ m * u m) * b2Eval p₁' p₂' (fun m ↦ sgn m * u m)) :
    t0 = 0 ∧ t1 = 0 ∧ t2 = 0 ∧ t3 = 0 := by
  have hval (u : Fin 4 → K) :
      q3Eval t0 t1 t2 t3 u = (∑ m : Fin 4, (γ m / sgn m) * u m) * b2Eval p₁' p₂' u := by
    have h := heq (fun m ↦ u m / sgn m)
    have hrew : (fun m : Fin 4 ↦ sgn m * (u m / sgn m)) = u :=
      funext fun m ↦ mul_div_cancel₀ _ (hsgn m)
    rw [hrew] at h
    rw [h]; congr 1; refine Finset.sum_congr rfl fun m _ ↦ by ring
  let g (m : Fin 4) : K := γ m / sgn m
  have hkill_pair (u₁ u₂ : Fin 4 → K) (i j : Fin 4) (bval : K) (hb : bval ≠ 0)
      (h1 : (g i + g j) * bval = 0) (h2 : (2 * g i + g j) * (2 * bval) = 0) :
      g i = 0 ∧ g j = 0 := by
    have s1 : g i + g j = 0 := (mul_eq_zero.mp h1).resolve_right hb
    have s2 : 2 * g i + g j = 0 := (mul_eq_zero.mp h2).resolve_right (mul_ne_zero two_ne_zero hb)
    exact ⟨by linear_combination s2 - s1, by linear_combination 2 * s1 - s2⟩
  have hg0 : ∀ m : Fin 4, g m = 0 := by
    rcases hp' with hp1 | hp2
    · -- `p₁' ≠ 0`: pairs `(0, 2)` and `(1, 3)` have `b2Eval = p₁' ≠ 0`!
      have e02_1 := hval ![1, 0, 1, 0]; have e02_2 := hval ![2, 0, 1, 0]
      have e13_1 := hval ![0, 1, 0, 1]; have e13_2 := hval ![0, 2, 0, 1]
      simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff,
        q3Eval, b2Eval, Fin.sum_univ_four] at e02_1 e02_2 e13_1 e13_2
      have h02 := hkill_pair ![1,0,1,0] ![2,0,1,0] 0 2 p₁' hp1
        (by linear_combination -e02_1) (by linear_combination -e02_2)
      have h13 := hkill_pair ![0,1,0,1] ![0,2,0,1] 1 3 p₁' hp1
        (by linear_combination -e13_1) (by linear_combination -e13_2)
      intro m; fin_cases m <;> [exact h02.1; exact h13.1; exact h02.2; exact h13.2]
    · -- `p₂' ≠ 0`: pairs `(0, 1)` and `(2, 3)` have `b2Eval = p₂' ≠ 0`!
      have e01_1 := hval ![1, 1, 0, 0]; have e01_2 := hval ![2, 1, 0, 0]
      have e23_1 := hval ![0, 0, 1, 1]; have e23_2 := hval ![0, 0, 2, 1]
      simp [-mul_eq_zero, -zero_eq_mul, -mul_eq_mul_right_iff, -mul_eq_mul_left_iff,
        q3Eval, b2Eval, Fin.sum_univ_four] at e01_1 e01_2 e23_1 e23_2
      have h01 := hkill_pair ![1,1,0,0] ![2,1,0,0] 0 1 p₂' hp2
        (by linear_combination -e01_1) (by linear_combination -e01_2)
      have h23 := hkill_pair ![0,0,1,1] ![0,0,2,1] 2 3 p₂' hp2
        (by linear_combination -e23_1) (by linear_combination -e23_2)
      intro m; fin_cases m <;> [exact h01.1; exact h01.2; exact h23.1; exact h23.2]
  have hv0 (u : Fin 4 → K) : q3Eval t0 t1 t2 t3 u = 0 := by
    rw [hval u]
    have hs : (∑ m : Fin 4, g m * u m) = 0 := Finset.sum_eq_zero fun m _ ↦ by simp [hg0 m]
    change (∑ m : Fin 4, g m * u m) * _ = 0
    rw [hs, zero_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [q3Eval] using hv0 ![1, 1, 1, 0]
  · simpa [q3Eval] using hv0 ![1, 1, 0, 1]
  · simpa [q3Eval] using hv0 ![1, 0, 1, 1]
  · simpa [q3Eval] using hv0 ![0, 1, 1, 1]

end PaDvdGeometry

/-! ## Section 2: Branch 2 (`pa ∣ qb`) Killers — `Z1_w2`, `Z1_vs_L`, and `Z2` (`deg 2` & `deg 3`) -/

section PaDvdKillersPart1

variable {K : Type*} [Field K]

private noncomputable def q3EvalMv {σ : Type*} (t0 t1 t2 t3 : K) (f : Fin 4 → MvPolynomial σ K) :
    MvPolynomial σ K :=
  MvPolynomial.C t0 * (f 0 * f 1 * f 2) + MvPolynomial.C t1 * (f 0 * f 1 * f 3) +
  MvPolynomial.C t2 * (f 0 * f 2 * f 3) + MvPolynomial.C t3 * (f 1 * f 2 * f 3)

private noncomputable def b2EvalMv {σ : Type*} (p₁ p₂ : K) (f : Fin 4 → MvPolynomial σ K) :
    MvPolynomial σ K :=
  MvPolynomial.C p₁ * ((f 0 - f 1) * (f 2 - f 3)) +
  MvPolynomial.C p₂ * ((f 0 - f 2) * (f 1 - f 3))

/-- Direction vector on `Edge5` assigning `v m` to the 4 star edges `edge5Of k₀ m` and `0`
to the 6 face edges `faceW2Edge k₀ s`. -/
def starVec (k₀ : Fin 5) (v : Fin 4 → K) : Edge5 → K := fun e ↦
  if e = edge5Of k₀ 0 then v 0
  else if e = edge5Of k₀ 1 then v 1
  else if e = edge5Of k₀ 2 then v 2
  else if e = edge5Of k₀ 3 then v 3
  else 0

theorem starVec_faceW2Edge (k₀ : Fin 5) (v : Fin 4 → K) (s : Fin 6) :
    starVec k₀ v (faceW2Edge k₀ s) = 0 := by
  have h0 : faceW2Edge k₀ s ≠ edge5Of k₀ 0 := by revert k₀ s; decide
  have h1 : faceW2Edge k₀ s ≠ edge5Of k₀ 1 := by revert k₀ s; decide
  have h2 : faceW2Edge k₀ s ≠ edge5Of k₀ 2 := by revert k₀ s; decide
  have h3 : faceW2Edge k₀ s ≠ edge5Of k₀ 3 := by revert k₀ s; decide
  simp [starVec, h0, h1, h2, h3]

theorem starVec_edge5Of (k₀ : Fin 5) (v : Fin 4 → K) (m : Fin 4) :
    starVec k₀ v (edge5Of k₀ m) = v m := by
  fin_cases m <;> simp [starVec, (edge5Of_injective_right k₀).eq_iff]

theorem eval_starVec_rLin {q₁ q₂ : Fin 4} (hlt : q₁ < q₂) (c : K) (v : Fin 4 → K) (m : Fin 4) :
    eval (starVec (goodK0 q₁ q₂) v) (rLin q₁ q₂ c ((goodK0 q₁ q₂).succAbove m)) =
      c * starSign q₁ q₂ m * v m := by
  have hcase : (q₁ = 0 ∧ q₂ = 1) ∨ (q₁ = 0 ∧ q₂ = 2) ∨ (q₁ = 0 ∧ q₂ = 3) ∨
      (q₁ = 1 ∧ q₂ = 2) ∨ (q₁ = 1 ∧ q₂ = 3) ∨ (q₁ = 2 ∧ q₂ = 3) := by
    revert q₁ q₂ hlt; decide
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    fin_cases m <;>
    simp [rLin, goodK0, starSign, starVec, edge5Of]

theorem linePoly_starVec_rLin {q₁ q₂ : Fin 4} (hlt : q₁ < q₂) (c : K)
    (u₀ : Edge5 → K) (v : Fin 4 → K) (m : Fin 4) :
    linePoly u₀ (starVec (goodK0 q₁ q₂) v) (rLin q₁ q₂ c ((goodK0 q₁ q₂).succAbove m)) =
      Polynomial.C (eval u₀ (rLin q₁ q₂ c ((goodK0 q₁ q₂).succAbove m))) +
      Polynomial.C (c * starSign q₁ q₂ m * v m) * Polynomial.X := by
  have h1 := congrArg Polynomial.C (eval_starVec_rLin hlt c v m)
  unfold rLin at h1 ⊢
  simp only [linePoly, map_mul, map_sub, aeval_C, Polynomial.algebraMap_eq, aeval_X, eval_C, eval_X] at h1 ⊢
  rw [← h1]; ring

theorem linePoly_starVec_faceW2Edge (k₀ : Fin 5) (u₀ : Edge5 → K) (v : Fin 4 → K) (s : Fin 6) :
    linePoly u₀ (starVec k₀ v) (X (faceW2Edge k₀ s) : MvPolynomial Edge5 K) =
      Polynomial.C (u₀ (faceW2Edge k₀ s)) := by
  simp [linePoly, starVec_faceW2Edge]

theorem linePoly_starVec_paDvdFaceG_natDegree_le_and_coeff {q₁ q₂ : Fin 4} (hlt : q₁ < q₂) (c : K)
    (d : ℕ) (C : Finset (Fin 6) → Finset (Fin 4) → K) (u₀ : Edge5 → K) (v : Fin 4 → K) :
    (linePoly u₀ (starVec (goodK0 q₁ q₂) v) (paDvdFaceG d C q₁ q₂ c (goodK0 q₁ q₂))).natDegree ≤ d ∧
    (linePoly u₀ (starVec (goodK0 q₁ q₂) v) (paDvdFaceG d C q₁ q₂ c (goodK0 q₁ q₂))).coeff d =
      ∑ M : Finset (Fin 4), if M.card = d then
        C ∅ M * ∏ m ∈ M, (c * starSign q₁ q₂ m * v m)
      else 0 := by
  let k₀ := goodK0 q₁ q₂
  have hprod_deg (M : Finset (Fin 4)) :
      (∏ m ∈ M, linePoly u₀ (starVec k₀ v) (rLin q₁ q₂ c (k₀.succAbove m))).natDegree ≤ M.card := by
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    have h1 (m : Fin 4) : (linePoly u₀ (starVec k₀ v) (rLin q₁ q₂ c (k₀.succAbove m))).natDegree ≤ 1 := by
      rw [linePoly_starVec_rLin hlt c u₀ v m]
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
      exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
    exact le_trans (Finset.sum_le_sum fun m _ ↦ h1 m) (by simp)
  have hprod_coeff (M : Finset (Fin 4)) :
      (∏ m ∈ M, linePoly u₀ (starVec k₀ v) (rLin q₁ q₂ c (k₀.succAbove m))).coeff M.card =
        ∏ m ∈ M, (c * starSign q₁ q₂ m * v m) := by
    induction M using Finset.induction_on with
    | empty => simp
    | @insert m M hm ih =>
      rw [Finset.prod_insert hm, Finset.card_insert_of_notMem hm, Finset.prod_insert hm]
      rw [linePoly_starVec_rLin hlt c u₀ v m, add_mul, Polynomial.coeff_add,
        Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul]
      have hhi : (∏ m' ∈ M, linePoly u₀ (starVec k₀ v) (rLin q₁ q₂ c (k₀.succAbove m'))).coeff (M.card + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hprod_deg M) (Nat.lt_succ_self _))
      rw [hhi, mul_zero, zero_add, ih]
  have hterm_deg (W : Finset (Fin 6)) (M : Finset (Fin 4)) (hd : W.card + M.card = d) :
      (linePoly u₀ (starVec k₀ v) (MvPolynomial.C (C W M) * (∏ s ∈ W, X (faceW2Edge k₀ s)) *
        ∏ m ∈ M, rLin q₁ q₂ c (k₀.succAbove m))).natDegree ≤ M.card := by
    simp only [map_mul, map_prod, linePoly_starVec_faceW2Edge]
    have hC : linePoly u₀ (starVec k₀ v) (MvPolynomial.C (C W M)) = Polynomial.C (C W M) := by simp [linePoly]
    rw [hC, ← map_prod, ← map_mul]
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (hprod_deg M)
  constructor
  · unfold paDvdFaceG
    rw [map_sum]
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun W _ ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [map_sum]
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun M _ ↦ ?_)
    dsimp only [Function.comp_apply]
    by_cases hd : W.card + M.card = d
    · rw [ite_eq_left hd]
      exact le_trans (hterm_deg W M hd) (by omega)
    · simp [hd]
  · unfold paDvdFaceG
    rw [map_sum, Polynomial.finsetSum_coeff, Finset.sum_eq_single (∅ : Finset (Fin 6))]
    · rw [map_sum, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      by_cases hM : M.card = d
      · simp only [Finset.card_empty, zero_add, hM, ↓reduceIte, Finset.prod_empty, mul_one,
          map_mul, map_prod]
        have hC : linePoly u₀ (starVec k₀ v) (MvPolynomial.C (C ∅ M)) = Polynomial.C (C ∅ M) := by simp [linePoly]
        rw [hC, Polynomial.coeff_C_mul, ← hM, hprod_coeff M]
      · simp [hM]
    · intro W _ hW
      have hWpos : 0 < W.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hW)
      rw [map_sum, Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun M _ ↦ ?_
      by_cases hd : W.card + M.card = d
      · rw [ite_eq_left hd]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hterm_deg W M hd) (by omega))
      · simp [hd]
    · intro h; exact absurd (Finset.mem_univ ∅) h

/-- Every face edge `faceW2Edge k₀ s` is ABSENT from at least one other face `k₁ ≠ k₀`
(specifically, either endpoint of `faceW2Edge k₀ s`). -/
theorem exists_face_avoiding_faceW2Edge (k₀ : Fin 5) (s : Fin 6) :
    ∃ k₁ : Fin 5, k₁ ≠ k₀ ∧ ∀ s' : Fin 6, faceW2Edge k₁ s' ≠ faceW2Edge k₀ s := by
  revert k₀ s; decide

/-- Pure weight-2 linear form `L(k) = ∑ s, C {s} ∅ * X (faceW2Edge k s)` equals `paDvdFaceG 1`
when `∀ m, C ∅ {m} = 0`. -/
theorem paDvdFaceG_one_pure_w2 (CL : Finset (Fin 6) → Finset (Fin 4) → K)
    (hCL1m : ∀ m : Fin 4, CL ∅ {m} = 0) (q₁ q₂ : Fin 4) (c : K) (k : Fin 5) :
    paDvdFaceG 1 CL q₁ q₂ c k = ∑ s : Fin 6, MvPolynomial.C (CL {s} ∅) * X (faceW2Edge k s) := by
  unfold paDvdFaceG
  have hWsub : (Finset.univ.image (fun s : Fin 6 ↦ ({s} : Finset (Fin 6)))) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hWsub]
  · rw [Finset.sum_image (fun x _ y _ h ↦ Finset.singleton_injective h)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_eq_single (∅ : Finset (Fin 4))]
    · simp
    · intro M _ hM
      have hMpos : 0 < M.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hM)
      rw [ite_eq_right (by simp; omega)]
    · intro h; exact absurd (Finset.mem_univ ∅) h
  · intro W _ hnot
    refine Finset.sum_eq_zero fun M _ ↦ ?_
    by_cases h1 : W.card + M.card = 1
    · rw [ite_eq_left h1]
      have hW0 : W.card = 0 := by
        by_contra hne
        obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp (show W.card = 1 by omega)
        exact hnot (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩)
      have hWe : W = ∅ := Finset.card_eq_zero.mp hW0
      obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp (show M.card = 1 by omega)
      subst hWe; simp [hCL1m m]
    · rw [ite_eq_right h1]

/-- For ANY nonzero pure weight-2 linear form `L(k) = ∑ s, c_s * X (faceW2Edge k s)`,
given any face `k₀`, there exist `k₁ ≠ k₀` and `u₀ : Edge5 → K` with `eval u₀ (L k₀) = 0`
and `eval u₀ (L k₁) ≠ 0`! -/
theorem exists_w2Linear_zero_at_k0_ne_at_k1 (c : Fin 6 → K) (hc : ∃ s : Fin 6, c s ≠ 0) (k₀ : Fin 5) :
    ∃ k₁ : Fin 5, ∃ u₀ : Edge5 → K,
      (∑ s : Fin 6, c s * u₀ (faceW2Edge k₀ s)) = 0 ∧
      (∑ s : Fin 6, c s * u₀ (faceW2Edge k₁ s)) ≠ 0 := by
  obtain ⟨s₀, hs₀⟩ := hc
  obtain ⟨k₁, _, hnot⟩ := exists_face_avoiding_faceW2Edge k₀ s₀
  let e₀ := faceW2Edge k₀ s₀
  let e₁ := faceW2Edge k₁ s₀
  have he_ne : e₁ ≠ e₀ := hnot s₀
  let α : K := ∑ s : Fin 6, c s * (if faceW2Edge k₀ s = e₁ then (1 : K) else 0)
  let u₀ : Edge5 → K := fun e ↦ if e = e₁ then 1 else if e = e₀ then -α / c s₀ else 0
  refine ⟨k₁, u₀, ?_, ?_⟩
  · have hsum : (∑ s : Fin 6, c s * u₀ (faceW2Edge k₀ s)) =
        α + c s₀ * (-α / c s₀) := by
      have hsplit (s : Fin 6) :
          c s * u₀ (faceW2Edge k₀ s) =
            c s * (if faceW2Edge k₀ s = e₁ then 1 else 0) +
            (if s = s₀ then c s₀ * (-α / c s₀) else 0) := by
        by_cases h1 : faceW2Edge k₀ s = e₁
        · have hns : s ≠ s₀ := fun hs ↦ he_ne (by rw [← h1, hs])
          simp [u₀, h1, hns]
        · by_cases hs : s = s₀
          · subst hs; simp [u₀, e₀, h1]
          · have hne0 : faceW2Edge k₀ s ≠ e₀ := fun h ↦ hs (faceW2Edge_injective k₀ h)
            simp [u₀, h1, hne0, hs]
      rw [Finset.sum_congr rfl fun s _ ↦ hsplit s, Finset.sum_add_distrib]
      simp [α]
    rw [hsum, mul_div_cancel₀ _ hs₀, add_neg_cancel]
  · have hsum : (∑ s : Fin 6, c s * u₀ (faceW2Edge k₁ s)) = c s₀ := by
      rw [Finset.sum_eq_single s₀]
      · simp [u₀, e₁]
      · intro s _ hs
        have hne1 : faceW2Edge k₁ s ≠ e₁ := fun h ↦ hs (faceW2Edge_injective k₁ h)
        have hne0 : faceW2Edge k₁ s ≠ e₀ := hnot s
        simp [u₀, hne1, hne0]
      · intro h; exact absurd (Finset.mem_univ s₀) h
    rw [hsum]; exact hs₀

/-- **Branch 2 Killer for `Z1w2` (`a' = 0, w' ≠ 0` vs `B₃₃ ≠ 0`)**:
ZERO case splits on `(q₁, q₂)`! -/
theorem pa_dvd_kill_Z1_w2 {q₁ q₂ : Fin 4} (hlt : q₁ < q₂) {c p₁' p₂' : K} (hc : c ≠ 0)
    (hp' : p₁' ≠ 0 ∨ p₂' ≠ 0) {CL CB : Finset (Fin 6) → Finset (Fin 4) → K}
    (hCL1m : ∀ m : Fin 4, CL ∅ {m} = 0) (hCLw2 : ∃ s : Fin 6, CL {s} ∅ ≠ 0)
    (hCB33 : ∀ M : Finset (Fin 4), M.card = 2 →
      CB ∅ M = (MvPolynomial.C p₁' * b1Poly + MvPolynomial.C p₂' * b2Poly : MvPolynomial (Fin 4) K).coeff (sqExp4 M))
    (hcross : ∀ k₁ k₂ : Fin 5,
      paDvdFaceG 1 CL q₁ q₂ c k₁ * paDvdFaceG 2 CB q₁ q₂ c k₂ =
      paDvdFaceG 1 CL q₁ q₂ c k₂ * paDvdFaceG 2 CB q₁ q₂ c k₁) :
    False := by
  let k₀ := goodK0 q₁ q₂
  obtain ⟨k₁, u₀, hu0, hu1⟩ := exists_w2Linear_zero_at_k0_ne_at_k1 (fun s ↦ CL {s} ∅) hCLw2 k₀
  have hB2_zero (v : Fin 4 → K) :
      b2Eval p₁' p₂' (fun m ↦ c * starSign q₁ q₂ m * v m) = 0 := by
    have hcr := congrArg (linePoly u₀ (starVec k₀ v)) (hcross k₀ k₁)
    simp only [map_mul] at hcr
    have hL0 : linePoly u₀ (starVec k₀ v) (paDvdFaceG 1 CL q₁ q₂ c k₀) = 0 := by
      rw [paDvdFaceG_one_pure_w2 CL hCL1m]
      simp only [map_sum, map_mul, linePoly_starVec_faceW2Edge]
      have hC (s : Fin 6) : linePoly u₀ (starVec k₀ v) (MvPolynomial.C (CL {s} ∅)) = Polynomial.C (CL {s} ∅) := by
        simp [linePoly]
      simp only [hC, ← map_mul, ← map_sum, hu0, map_zero]
    have hL1_ne : linePoly u₀ (starVec k₀ v) (paDvdFaceG 1 CL q₁ q₂ c k₁) ≠ 0 := by
      intro h0
      have hev := congrArg (Polynomial.eval 0) h0
      rw [eval_zero_linePoly, paDvdFaceG_one_pure_w2 CL hCL1m, Polynomial.eval_zero] at hev
      simp only [map_sum, map_mul, eval_C, eval_X] at hev
      exact hu1 hev
    rw [hL0, zero_mul] at hcr
    have hG2_0 : linePoly u₀ (starVec k₀ v) (paDvdFaceG 2 CB q₁ q₂ c k₀) = 0 :=
      (mul_eq_zero.mp hcr.symm).resolve_left hL1_ne
    have hc2 := (linePoly_starVec_paDvdFaceG_natDegree_le_and_coeff hlt c 2 CB u₀ v).2
    rw [hG2_0, Polynomial.coeff_zero] at hc2
    have hb2 : b2Eval p₁' p₂' (fun m ↦ c * starSign q₁ q₂ m * v m) =
        ∑ M : Finset (Fin 4), if M.card = 2 then
          CB ∅ M * ∏ m ∈ M, (c * starSign q₁ q₂ m * v m)
        else 0 := by
      rw [← q2Eval_of_topB_span hCB33]
      have huniv : ({({0, 1} : Finset (Fin 4)), {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} : Finset (Finset (Fin 4))) ⊆
          Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset huniv]
      · unfold q2Eval
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        simp only [show ({0, 1} : Finset (Fin 4)).card = 2 by decide,
          show ({0, 2} : Finset (Fin 4)).card = 2 by decide,
          show ({0, 3} : Finset (Fin 4)).card = 2 by decide,
          show ({1, 2} : Finset (Fin 4)).card = 2 by decide,
          show ({1, 3} : Finset (Fin 4)).card = 2 by decide,
          show ({2, 3} : Finset (Fin 4)).card = 2 by decide, ↓reduceIte,
          Finset.prod_pair (show (0 : Fin 4) ≠ 1 by decide),
          Finset.prod_pair (show (0 : Fin 4) ≠ 2 by decide),
          Finset.prod_pair (show (0 : Fin 4) ≠ 3 by decide),
          Finset.prod_pair (show (1 : Fin 4) ≠ 2 by decide),
          Finset.prod_pair (show (1 : Fin 4) ≠ 3 by decide),
          Finset.prod_pair (show (2 : Fin 4) ≠ 3 by decide)]
        ring
      · intro M _ hnot
        by_cases h2 : M.card = 2
        · exfalso; apply hnot
          revert M h2; decide
        · simp [h2]
    rw [hb2, ← hc2]
  have hsgn_ne (m : Fin 4) : c * starSign q₁ q₂ m ≠ 0 := mul_ne_zero hc (starSign_ne_zero q₁ q₂ m)
  rcases hp' with hp1 | hp2
  · have h := hB2_zero (fun m ↦ (![1, 0, 1, 0] : Fin 4 → K) m / (c * starSign q₁ q₂ m))
    have hr : (fun m : Fin 4 ↦ c * starSign q₁ q₂ m * ((![1, 0, 1, 0] : Fin 4 → K) m / (c * starSign q₁ q₂ m))) =
        ![1, 0, 1, 0] := funext fun m ↦ mul_div_cancel₀ _ (hsgn_ne m)
    rw [hr] at h; simp [b2Eval] at h; exact hp1 h
  · have h := hB2_zero (fun m ↦ (![1, 1, 0, 0] : Fin 4 → K) m / (c * starSign q₁ q₂ m))
    have hr : (fun m : Fin 4 ↦ c * starSign q₁ q₂ m * ((![1, 1, 0, 0] : Fin 4 → K) m / (c * starSign q₁ q₂ m))) =
        ![1, 1, 0, 0] := funext fun m ↦ mul_div_cancel₀ _ (hsgn_ne m)
    rw [hr] at h; simp [b2Eval] at h; exact hp2 h

/-- **Branch 2 Killer for `Z1_vs_L` (`a' ≠ 0` vs pure weight-2 `L ≠ 0`)**:
ZERO case splits on `(q₁, q₂)`! -/
theorem pa_dvd_kill_Z1_vs_L {q₁ q₂ : Fin 4} (hlt : q₁ < q₂) {c : K} (hc : c ≠ 0)
    {CA CL : Finset (Fin 6) → Finset (Fin 4) → K}
    (hCA1m : ∃ m : Fin 4, CA ∅ {m} ≠ 0)
    (hCL1m : ∀ m : Fin 4, CL ∅ {m} = 0) (hCLw2 : ∃ s : Fin 6, CL {s} ∅ ≠ 0)
    (hcross : ∀ k₁ k₂ : Fin 5,
      paDvdFaceG 1 CA q₁ q₂ c k₁ * paDvdFaceG 1 CL q₁ q₂ c k₂ =
      paDvdFaceG 1 CA q₁ q₂ c k₂ * paDvdFaceG 1 CL q₁ q₂ c k₁) :
    False := by
  let k₀ := goodK0 q₁ q₂
  obtain ⟨k₁, u₀, hu0, hu1⟩ := exists_w2Linear_zero_at_k0_ne_at_k1 (fun s ↦ CL {s} ∅) hCLw2 k₀
  obtain ⟨m₀, hm₀⟩ := hCA1m
  let v : Fin 4 → K := fun m ↦ if m = m₀ then 1 else 0
  have hcr := congrArg (linePoly u₀ (starVec k₀ v)) (hcross k₀ k₁)
  simp only [map_mul] at hcr
  have hL0 : linePoly u₀ (starVec k₀ v) (paDvdFaceG 1 CL q₁ q₂ c k₀) = 0 := by
    rw [paDvdFaceG_one_pure_w2 CL hCL1m]
    simp only [map_sum, map_mul, linePoly_starVec_faceW2Edge]
    have hC (s : Fin 6) : linePoly u₀ (starVec k₀ v) (MvPolynomial.C (CL {s} ∅)) = Polynomial.C (CL {s} ∅) := by
      simp [linePoly]
    simp only [hC, ← map_mul, ← map_sum, hu0, map_zero]
  have hL1_ne : linePoly u₀ (starVec k₀ v) (paDvdFaceG 1 CL q₁ q₂ c k₁) ≠ 0 := by
    intro h0
    have hev := congrArg (Polynomial.eval 0) h0
    rw [eval_zero_linePoly, paDvdFaceG_one_pure_w2 CL hCL1m, Polynomial.eval_zero] at hev
    simp only [map_sum, map_mul, eval_C, eval_X] at hev
    exact hu1 hev
  rw [hL0, mul_zero] at hcr
  have hA0 : linePoly u₀ (starVec k₀ v) (paDvdFaceG 1 CA q₁ q₂ c k₀) = 0 :=
    (mul_eq_zero.mp hcr).resolve_right hL1_ne
  have hc1 := (linePoly_starVec_paDvdFaceG_natDegree_le_and_coeff hlt c 1 CA u₀ v).2
  rw [hA0, Polynomial.coeff_zero] at hc1
  have hsum : (∑ M : Finset (Fin 4), if M.card = 1 then
      CA ∅ M * ∏ m ∈ M, (c * starSign q₁ q₂ m * v m) else 0) =
      CA ∅ {m₀} * (c * starSign q₁ q₂ m₀) := by
    rw [Finset.sum_eq_single ({m₀} : Finset (Fin 4))]
    · simp [v]
    · intro M _ hM
      by_cases h1 : M.card = 1
      · obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp h1
        have hne : m ≠ m₀ := fun h ↦ hM (h ▸ rfl)
        simp [v, hne]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ {m₀}) h
  rw [hsum] at hc1
  exact mul_ne_zero hm₀ (mul_ne_zero hc (starSign_ne_zero q₁ q₂ m₀)) hc1.symm

private theorem faceW2Edge_rem_ne_star (q₁ q₂ : Fin 4) (hlt : q₁ < q₂) (m : Fin 4)
    (hm : m = (remPair q₁ q₂).1 ∨ m = (remPair q₁ q₂).2) (s : Fin 6) :
    faceW2Edge ((goodK0 q₁ q₂).succAbove m) s ≠ edge5Of (goodK0 q₁ q₂) m := by
  revert q₁ q₂ hlt m hm s; decide

private theorem edge5Of_ne_star_of_ne_goodK0 (q₁ q₂ : Fin 4) (hlt : q₁ < q₂)
    (j : Fin 5) (hj : j ≠ goodK0 q₁ q₂) (m : Fin 4) (hm : m ≠ q₁ ∧ m ≠ q₂) (i : Fin 4) :
    edge5Of j m ≠ edge5Of (goodK0 q₁ q₂) i := by
  revert q₁ q₂ hlt j hj m hm i; decide

theorem isHomogeneous_left_of_mul {σ : Type*} [DecidableEq σ]
    {P Q : MvPolynomial σ K} {k m : ℕ} (hQ_ne : Q ≠ 0)
    (hQ : Q.IsHomogeneous m) (hPQ : (P * Q).IsHomogeneous (k + m)) :
    P.IsHomogeneous k := by
  intro d hd
  by_contra hne
  let n : ℕ := Finsupp.weight (1 : σ → ℕ) d
  have hn : n ≠ k := hne
  let Pn : MvPolynomial σ K := MvPolynomial.homogeneousComponent n P
  have hPnQ : Pn * Q = 0 := by
    ext e
    rw [AddMonoidAlgebra.coeff_zero]
    by_cases he : Finsupp.weight (1 : σ → ℕ) e = n + m
    · have hsum : (Pn * Q).coeff e = (P * Q).coeff e := by
        rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        by_cases hQx : Q.coeff x.2 = 0
        · simp [hQx]
        · have hx2 : Finsupp.weight (1 : σ → ℕ) x.2 = m := hQ hQx
          have hadd : Finsupp.weight (1 : σ → ℕ) x.1 + Finsupp.weight (1 : σ → ℕ) x.2 =
              Finsupp.weight (1 : σ → ℕ) e := by
            rw [← map_add, Finset.mem_antidiagonal.mp hx]
          have hx1 : Finsupp.weight (1 : σ → ℕ) x.1 = n := by omega
          have hPnx : Pn.coeff x.1 = P.coeff x.1 := by
            have hdeg : x.1.degree = n := by
              rw [← hx1]; simp [Finsupp.degree, Finsupp.weight_apply, Finsupp.sum]; rfl
            simp only [Pn, MvPolynomial.coeff_homogeneousComponent, hdeg, ↓reduceIte]
          rw [hPnx]
      rw [hsum]
      by_contra h0
      have := hPQ h0
      omega
    · have hhom : (Pn * Q).IsHomogeneous (n + m) :=
        (MvPolynomial.homogeneousComponent_isHomogeneous n P).mul hQ
      by_contra h0
      exact he (hhom h0)
  have hPn0 : Pn = 0 := (mul_eq_zero.mp hPnQ).resolve_right hQ_ne
  have hcd : Pn.coeff d = P.coeff d := by
    have hdeg : d.degree = n := by simp [n, Finsupp.degree, Finsupp.weight_apply, Finsupp.sum]; rfl
    simp only [Pn, MvPolynomial.coeff_homogeneousComponent, hdeg, ↓reduceIte]
  rw [hPn0, AddMonoidAlgebra.coeff_zero] at hcd
  exact hd hcd.symm

theorem paDvdFaceG_isHomogeneous (d : ℕ) (C : Finset (Fin 6) → Finset (Fin 4) → K)
    (q₁ q₂ : Fin 4) (c : K) (k : Fin 5) :
    (paDvdFaceG d C q₁ q₂ c k).IsHomogeneous d := by
  unfold paDvdFaceG
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun W _ ↦ MvPolynomial.IsHomogeneous.sum _ _ _ fun M _ ↦ ?_
  split_ifs with hd
  · rw [← hd]
    have hW : (∏ s ∈ W, (X (faceW2Edge k s) : MvPolynomial Edge5 K)).IsHomogeneous W.card := by
      simpa using MvPolynomial.IsHomogeneous.prod W (fun s ↦ (X (faceW2Edge k s) : MvPolynomial Edge5 K))
        (fun _ ↦ 1) (fun s _ ↦ MvPolynomial.isHomogeneous_X K _)
    have hM : (∏ m ∈ M, rLin q₁ q₂ c (k.succAbove m)).IsHomogeneous M.card := by
      simpa using MvPolynomial.IsHomogeneous.prod M (fun m ↦ rLin q₁ q₂ c (k.succAbove m))
        (fun _ ↦ 1) (fun m _ ↦ by
          unfold rLin
          have h1 := (MvPolynomial.isHomogeneous_X K (edge5Of (k.succAbove m) q₁)).sub
            (MvPolynomial.isHomogeneous_X K (edge5Of (k.succAbove m) q₂))
          simpa using (MvPolynomial.isHomogeneous_C Edge5 c).mul h1)
    have hCW := (MvPolynomial.isHomogeneous_C Edge5 (C W M)).mul hW
    rw [zero_add] at hCW; exact hCW.mul hM
  · exact MvPolynomial.isHomogeneous_zero Edge5 K d

private theorem linePoly_coeff_of_isHomogeneous
    (u₀ w : Edge5 → K) (F : MvPolynomial Edge5 K) (n : ℕ) (hF : F.IsHomogeneous n) :
    (linePoly u₀ w F).coeff n = eval w F := by
  have hmul_top (p q : Polynomial K) (dp dq : ℕ) (hp : p.natDegree ≤ dp) (hq : q.natDegree ≤ dq) :
      (p * q).coeff (dp + dq) = p.coeff dp * q.coeff dq := by
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (dp, dq)]
    · intro x hx hne; rw [Finset.mem_antidiagonal] at hx
      by_cases h1 : dp < x.1
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1), zero_mul]
      · have h2 : dq < x.2 := by
          by_contra hle; exact hne (Prod.ext (by omega) (by omega))
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2), mul_zero]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (rfl : dp + dq = dp + dq)) h
  rw [F.as_sum, map_sum, Polynomial.finsetSum_coeff, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdn : ∑ i ∈ d.support, d i = n := by
    have h1 := hF (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h1
  rw [monomial_eq, map_mul, map_mul, eval_C]
  have hC : linePoly u₀ w (MvPolynomial.C (F.coeff d)) = Polynomial.C (F.coeff d) := by simp [linePoly]
  rw [hC, Polynomial.coeff_C_mul]
  congr 1
  have hprod_line : ∀ (s : Finset Edge5),
      (∏ i ∈ s, (Polynomial.C (u₀ i) + Polynomial.C (w i) * Polynomial.X) ^ d i).natDegree ≤ ∑ i ∈ s, d i ∧
      (∏ i ∈ s, (Polynomial.C (u₀ i) + Polynomial.C (w i) * Polynomial.X) ^ d i).coeff (∑ i ∈ s, d i) =
        ∏ i ∈ s, (w i) ^ d i := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
      have hlin_deg : (Polynomial.C (u₀ i) + Polynomial.C (w i) * Polynomial.X).natDegree ≤ 1 :=
        le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)))
      have hpow_deg : ((Polynomial.C (u₀ i) + Polynomial.C (w i) * Polynomial.X) ^ d i).natDegree ≤ d i :=
        le_trans Polynomial.natDegree_pow_le (by simpa using Nat.mul_le_mul_left (d i) hlin_deg)
      have hpow_c : ((Polynomial.C (u₀ i) + Polynomial.C (w i) * Polynomial.X) ^ d i).coeff (d i) = (w i) ^ d i := by
        induction d i with
        | zero => simp
        | succ m ihm =>
          have hm_deg : ((Polynomial.C (u₀ i) + Polynomial.C (w i) * Polynomial.X) ^ m).natDegree ≤ m :=
            le_trans Polynomial.natDegree_pow_le (by simpa using Nat.mul_le_mul_left m hlin_deg)
          rw [pow_succ, pow_succ, hmul_top _ _ m 1 hm_deg hlin_deg, ihm]
          simp
      exact ⟨le_trans Polynomial.natDegree_mul_le (Nat.add_le_add hpow_deg ih.1),
        by rw [hmul_top _ _ (d i) (∑ j ∈ s, d j) hpow_deg ih.1, hpow_c, ih.2]⟩
  rw [Finsupp.prod, map_prod, map_prod]
  have h2 := (hprod_line d.support).2
  rw [hdn] at h2
  simpa only [linePoly, map_pow, aeval_X, eval_X] using h2

private theorem linePoly_linear_sum {ι : Type*} (s : Finset ι) (f : ι → K) (g : ι → Edge5)
    (u₀ w : Edge5 → K) :
    linePoly u₀ w (∑ i ∈ s, MvPolynomial.C (f i) * X (g i)) =
      Polynomial.C (eval u₀ (∑ i ∈ s, MvPolynomial.C (f i) * X (g i))) +
      Polynomial.C (eval w (∑ i ∈ s, MvPolynomial.C (f i) * X (g i))) * Polynomial.X := by
  simp only [linePoly, map_sum, map_mul, aeval_C, Polynomial.algebraMap_eq, aeval_X, eval_C, eval_X,
    mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]

/-- **Branch 2 `Z2` Degree-2 Structure**:
When `B` has `CB ∅ {m} = 0`, `∃ s, CB {s} ∅ ≠ 0` (pure weight-2 linear form `L`), and
`paDvdFaceG 2 CQ k₁ * L k₂ = paDvdFaceG 2 CQ k₂ * L k₁`, then:
1. All six `CQ ∅ M` (`M.card = 2`) vanish (`Q₃₃ = 0`),
2. There exists a linear polynomial `M_lin : MvPolynomial Edge5 K` (`totalDegree ≤ 1`, with
   `M_lin` depending on `edge5Of k₀ m` only via scalar `c_m * (c * starSign q₁ q₂ m)`) such that
   `paDvdFaceG 2 CQ q₁ q₂ c k = M_lin * L k` for ALL `k : Fin 5`,
3. `CQ {s} {m} = c_m * CB {s} ∅` for all `s, m`, with `c_{ma} = c_{mb} = 0` for
   `(ma, mb) = remPair q₁ q₂`! -/
theorem pa_dvd_Z2_deg2_structure {q₁ q₂ : Fin 4} (hlt : q₁ < q₂) {c : K} (hc : c ≠ 0)
    {CQ CB : Finset (Fin 6) → Finset (Fin 4) → K}
    (hCB1m : ∀ m : Fin 4, CB ∅ {m} = 0) (hCBw2 : ∃ s : Fin 6, CB {s} ∅ ≠ 0)
    (hcross : ∀ k₁ k₂ : Fin 5,
      paDvdFaceG 2 CQ q₁ q₂ c k₁ * paDvdFaceG 1 CB q₁ q₂ c k₂ =
      paDvdFaceG 2 CQ q₁ q₂ c k₂ * paDvdFaceG 1 CB q₁ q₂ c k₁) :
    (∀ M : Finset (Fin 4), M.card = 2 → CQ ∅ M = 0) ∧
    ∃ (M_lin : MvPolynomial Edge5 K) (cm : Fin 4 → K),
      (∀ k : Fin 5, paDvdFaceG 2 CQ q₁ q₂ c k =
        M_lin * ∑ s : Fin 6, MvPolynomial.C (CB {s} ∅) * X (faceW2Edge k s)) ∧
      (∀ (s : Fin 6) (m : Fin 4), CQ {s} {m} = cm m * CB {s} ∅) ∧
      cm (remPair q₁ q₂).1 = 0 ∧ cm (remPair q₁ q₂).2 = 0 ∧
      (∀ (u₀ : Edge5 → K) (v : Fin 4 → K),
        (linePoly u₀ (starVec (goodK0 q₁ q₂) v) M_lin).natDegree ≤ 1 ∧
        (linePoly u₀ (starVec (goodK0 q₁ q₂) v) M_lin).coeff 1 =
          ∑ m : Fin 4, (cm m * (c * starSign q₁ q₂ m)) * v m) := by
  let k₀ := goodK0 q₁ q₂
  let Lpoly (k : Fin 5) : MvPolynomial Edge5 K :=
    ∑ s : Fin 6, MvPolynomial.C (CB {s} ∅) * X (faceW2Edge k s)
  have hL_eq (k : Fin 5) : paDvdFaceG 1 CB q₁ q₂ c k = Lpoly k :=
    paDvdFaceG_one_pure_w2 CB hCB1m q₁ q₂ c k
  have hL_ne (k : Fin 5) : Lpoly k ≠ 0 := by
    intro h0; obtain ⟨s₀, hs₀⟩ := hCBw2
    have hev := congrArg (MvPolynomial.eval (fun e : Edge5 ↦ if e = faceW2Edge k s₀ then (1 : K) else 0)) h0
    simp only [Lpoly, map_sum, map_mul, eval_C, eval_X, map_zero, mul_ite, mul_one, mul_zero] at hev
    have hinj : ∀ s : Fin 6, faceW2Edge k s = faceW2Edge k s₀ ↔ s = s₀ := fun s ↦
      ⟨fun h ↦ faceW2Edge_injective k h, fun h ↦ h ▸ rfl⟩
    simp only [hinj, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hev
    exact hs₀ hev
  -- Step 1: Kill `CQ ∅ M` for all `M.card = 2` via `exists_w2Linear_zero_at_k0_ne_at_k1` + `starVec`!
  have hQ33 : ∀ M : Finset (Fin 4), M.card = 2 → CQ ∅ M = 0 := by
    obtain ⟨k₁, u₀, hu0, hu1⟩ := exists_w2Linear_zero_at_k0_ne_at_k1 (fun s ↦ CB {s} ∅) hCBw2 k₀
    have hcoeff2 (v : Fin 4 → K) :
        (∑ M : Finset (Fin 4), if M.card = 2 then CQ ∅ M * ∏ m ∈ M, (c * starSign q₁ q₂ m * v m) else 0) = 0 := by
      have hcr := congrArg (linePoly u₀ (starVec k₀ v)) (hcross k₀ k₁)
      simp only [map_mul, hL_eq] at hcr
      have hL0 : linePoly u₀ (starVec k₀ v) (Lpoly k₀) = 0 := by
        simp only [Lpoly, map_sum, map_mul, linePoly_starVec_faceW2Edge]
        have hC (s : Fin 6) : linePoly u₀ (starVec k₀ v) (MvPolynomial.C (CB {s} ∅)) = Polynomial.C (CB {s} ∅) := by
          simp [linePoly]
        simp only [hC, ← map_mul, ← map_sum, hu0, map_zero]
      have hL1_ne : linePoly u₀ (starVec k₀ v) (Lpoly k₁) ≠ 0 := by
        intro h0
        have hev := congrArg (Polynomial.eval 0) h0
        rw [eval_zero_linePoly, Polynomial.eval_zero] at hev
        simp only [Lpoly, map_sum, map_mul, eval_C, eval_X] at hev
        exact hu1 hev
      rw [hL0, mul_zero] at hcr
      have hQ0 : linePoly u₀ (starVec k₀ v) (paDvdFaceG 2 CQ q₁ q₂ c k₀) = 0 :=
        (mul_eq_zero.mp hcr).resolve_right hL1_ne
      have hc2 := (linePoly_starVec_paDvdFaceG_natDegree_le_and_coeff hlt c 2 CQ u₀ v).2
      rw [hQ0, Polynomial.coeff_zero] at hc2
      exact hc2.symm
    intro M hM
    have hv := hcoeff2 (fun m ↦ if m ∈ M then 1 else 0)
    rw [Finset.sum_eq_single M] at hv
    · rw [ite_eq_left hM] at hv
      have hpr_ne : (∏ m ∈ M, (c * starSign q₁ q₂ m * if m ∈ M then (1 : K) else 0)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun m hm ↦ by simp [hm, hc, starSign_ne_zero q₁ q₂ m]
      exact (mul_eq_zero.mp hv).resolve_right hpr_ne
    · intro M' _ hne
      by_cases hM'2 : M'.card = 2
      · rw [ite_eq_left hM'2]
        have hex : ∃ m ∈ M', m ∉ M := by
          by_contra hall; push Not at hall
          exact hne (Finset.eq_of_subset_of_card_le hall (by omega))
        obtain ⟨m, hm1, hm2⟩ := hex
        rw [Finset.prod_eq_zero hm1 (by simp [hm2]), mul_zero]
      · rw [ite_eq_right hM'2]
    · intro h; exact absurd (Finset.mem_univ M) h
  -- Step 2: Explicit division of `paDvdFaceG 2 CQ k₀` by `Lpoly k₀` (ZERO UFD!):
  -- Pick `s₀` with `CB {s₀} ∅ ≠ 0`, `e₀ = faceW2Edge k₀ s₀`, and `k₁` avoiding `e₀`.
  -- Notice `paDvdFaceG 2 CQ k₀` has `degreeOf e₀ ≤ 1` (since `CQ ∅ M = 0` for `|M|=2`, and `e₀` only
  -- appears in `X (faceW2Edge k₀ s₀)` and possibly inside `rLin`? Wait: `rLin` CAN contain `e₀`, so `paDvdFaceG 2 CQ k₀`
  -- has degree `≤ 2` in `e₀`! Instead divide by `Lpoly k₀` using `aeval sub` where `sub e₀ = -(rest of Lpoly k₀)/b_{s₀}`!)
  obtain ⟨s₀, hs₀⟩ := hCBw2
  obtain ⟨k₁, _, hnot_e0⟩ := exists_face_avoiding_faceW2Edge k₀ s₀
  let e₀ : Edge5 := faceW2Edge k₀ s₀
  let restL : MvPolynomial Edge5 K :=
    ∑ s ∈ Finset.univ.erase s₀, MvPolynomial.C (CB {s} ∅) * X (faceW2Edge k₀ s)
  have hL0_split : Lpoly k₀ = MvPolynomial.C (CB {s₀} ∅) * X e₀ + restL := by
    simp only [Lpoly, restL, e₀, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀)]
  let sub : Edge5 → MvPolynomial Edge5 K := fun e ↦
    if e = e₀ then MvPolynomial.C (-(CB {s₀} ∅)⁻¹) * restL else X e
  have hsub_L0 : aeval sub (Lpoly k₀) = 0 := by
    rw [hL0_split, map_add, map_mul, aeval_C, algebraMap_eq, aeval_X]
    have hrest : aeval sub restL = restL := by
      simp only [restL, map_sum, map_mul, aeval_C, algebraMap_eq, aeval_X]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hne : faceW2Edge k₀ s ≠ e₀ := fun h ↦ (Finset.mem_erase.mp hs).1 (faceW2Edge_injective k₀ h)
      simp [sub, hne]
    rw [hrest]; simp only [sub, ↓reduceIte, ← mul_assoc, ← map_mul]
    rw [mul_neg, mul_inv_cancel₀ hs₀, map_neg, map_one]; ring
  have hsub_L1 : aeval sub (Lpoly k₁) = Lpoly k₁ := by
    simp only [Lpoly, map_sum, map_mul, aeval_C, algebraMap_eq, aeval_X]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [sub, e₀, hnot_e0 s]
  have hsub_Q0 : aeval sub (paDvdFaceG 2 CQ q₁ q₂ c k₀) = 0 := by
    have hcr := congrArg (aeval sub) (hcross k₀ k₁)
    simp only [map_mul, hL_eq, hsub_L0, hsub_L1, mul_zero] at hcr
    exact (mul_eq_zero.mp hcr).resolve_right (hL_ne k₁)
  -- Express `paDvdFaceG 2 CQ k₀` as `Q2(e₀)` (degree `≤ 2` in `e₀`, since `totalDegree ≤ 2`!):
  -- Using `p - aeval sub p = Lpoly k₀ * M_lin` for ANY polynomial `p` of `degreeOf e₀ ≤ 2`!
  -- Specifically: write `p = C2 * X e₀^2 + C1 * X e₀ + C0` where `C2, C1, C0` don't contain `e₀`!
  -- Wait: even simpler! `X e₀ - sub e₀ = C (CB {s₀} ∅)⁻¹ * Lpoly k₀`!
  have hXe0_sub : (X e₀ : MvPolynomial Edge5 K) - sub e₀ = MvPolynomial.C (CB {s₀} ∅)⁻¹ * Lpoly k₀ := by
    rw [hL0_split]; simp only [sub, ↓reduceIte, mul_add, ← mul_assoc, ← map_mul, map_neg]
    rw [inv_mul_cancel₀ hs₀, map_one]; ring
  -- By induction on `MvPolynomial`, `Lpoly k₀ ∣ (p - aeval sub p)` for EVERY `p : MvPolynomial Edge5 K`!
  have hdvd_sub (p : MvPolynomial Edge5 K) : Lpoly k₀ ∣ (p - aeval sub p) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq =>
      rw [map_add, show p + q - (aeval sub p + aeval sub q) = (p - aeval sub p) + (q - aeval sub q) by ring]
      exact dvd_add hp hq
    | mul_X p e ih =>
      rw [map_mul, aeval_X,
        show p * X e - aeval sub p * sub e = (p - aeval sub p) * X e + aeval sub p * (X e - sub e) by ring]
      refine dvd_add (dvd_mul_of_dvd_left ih _) ?_
      by_cases he : e = e₀
      · subst he; rw [hXe0_sub]; exact ⟨aeval sub p * MvPolynomial.C (CB {s₀} ∅)⁻¹, by ring⟩
      · simp [sub, he]
  obtain ⟨M_lin, hQ0_fac⟩ := hdvd_sub (paDvdFaceG 2 CQ q₁ q₂ c k₀)
  rw [hsub_Q0, sub_zero, mul_comm] at hQ0_fac
  have hQk_fac (k : Fin 5) : paDvdFaceG 2 CQ q₁ q₂ c k = M_lin * Lpoly k := by
    have hcr := hcross k k₀
    rw [hL_eq k, hL_eq k₀, hQ0_fac] at hcr
    have hfac : (paDvdFaceG 2 CQ q₁ q₂ c k - M_lin * Lpoly k) * Lpoly k₀ = 0 := by linear_combination hcr
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right (hL_ne k₀))
  -- Step 3: Extract `cm m` from `pderiv (edge5Of k₀ m)` on `k₀`!
  -- Remember `hQ33` kills `CQ ∅ M` (`|M|=2`), so `pderiv (edge5Of k₀ m) (paDvdFaceG 2 CQ k₀) = C (c * sgn_m) * ∑ s, C (CQ {s} {m}) * X (faceW2Edge k₀ s)`!
  -- AND `pderiv (edge5Of k₀ m) (Lpoly k₀) = 0` (star edge absent from `faceW2Edge k₀ s`!)!
  -- Therefore `pderiv (edge5Of k₀ m) M_lin * Lpoly k₀ = C (c * sgn_m) * ∑ s, C (CQ {s} {m}) * X (faceW2Edge k₀ s)`!
  -- Wait: since `paDvdFaceG 2 CQ k₀` is homogeneous of degree 2 and `Lpoly k₀` is homogeneous of degree 1,
  -- `M_lin` is homogeneous of degree 1 (hence `pderiv (edge5Of k₀ m) M_lin` is a CONSTANT `C (cm m * c * sgn_m)`!!)!
  -- Prove directly: for EVERY `u : Edge5 → K`, `eval (t • u) (M_lin * Lpoly k₀) = t^2 * eval u (M_lin * Lpoly k₀)`,
  -- and `eval (t • u) (Lpoly k₀) = t * eval u (Lpoly k₀)`, so `eval (t • u) M_lin = t * eval u M_lin` (homogeneous of degree 1)!
  have hM_homog1 : M_lin = ∑ e : Edge5, MvPolynomial.C (M_lin.coeff (Finsupp.single e 1)) * X e := by
    have hQ0_hom : (paDvdFaceG 2 CQ q₁ q₂ c k₀).IsHomogeneous 2 := paDvdFaceG_isHomogeneous 2 CQ q₁ q₂ c k₀
    have hL0_hom : (Lpoly k₀).IsHomogeneous 1 :=
      MvPolynomial.IsHomogeneous.sum _ _ _ fun s _ ↦ by
        simpa using (MvPolynomial.isHomogeneous_C Edge5 (CB {s} ∅)).mul (MvPolynomial.isHomogeneous_X K _)
    have hM_hom : M_lin.IsHomogeneous 1 :=
      isHomogeneous_left_of_mul (k := 1) (m := 1) (hL_ne k₀) hL0_hom (hQ0_fac ▸ hQ0_hom)
    ext d
    rw [coeff_sum]
    by_cases h1 : ∑ i ∈ d.support, d i = 1
    · obtain ⟨e, rfl⟩ : ∃ e : Edge5, d = Finsupp.single e 1 := by
        have hne : d.support.Nonempty := by
          by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
          simp [hempty] at h1
        obtain ⟨e, he⟩ := hne
        have hde_pos : 0 < d e := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he)
        have hrest0 : ∑ i ∈ d.support.erase e, d i = 0 := by
          have := Finset.add_sum_erase d.support d he; omega
        have hde1 : d e = 1 := by
          have := Finset.add_sum_erase d.support d he; omega
        refine ⟨e, ?_⟩; ext i
        by_cases hi : i = e
        · subst hi; simp [hde1]
        · rw [Finsupp.single_eq_of_ne hi]
          by_contra hdi
          have him : i ∈ d.support.erase e := Finset.mem_erase.mpr ⟨hi, Finsupp.mem_support_iff.mpr hdi⟩
          have hle : d i ≤ ∑ j ∈ d.support.erase e, d j :=
            Finset.single_le_sum (f := fun j ↦ d j) (fun _ _ ↦ Nat.zero_le _) him
          omega
      rw [Finset.sum_eq_single e]
      · simp [coeff_C_mul, coeff_X]
      · intro e' _ hne
        have hne_s : Finsupp.single e' 1 ≠ Finsupp.single e 1 := fun h ↦ hne (by
          have := congrArg (fun f : Edge5 →₀ ℕ ↦ f e') h; simp [hne] at this)
        simp [coeff_C_mul, coeff_X, hne_s]
      · intro h; exact absurd (Finset.mem_univ e) h
    · have h0 : M_lin.coeff d = 0 := by
        by_contra hc0
        have hw := hM_hom hc0
        simp [Finsupp.weight_apply, Finsupp.sum] at hw
        exact h1 hw
      rw [h0]
      symm; refine Finset.sum_eq_zero fun e _ ↦ ?_
      rw [coeff_C_mul, coeff_X]
      have hne : Finsupp.single e 1 ≠ d := fun heq ↦ h1 (by rw [← heq]; simp)
      simp [hne]
  -- Define `cm m := M_lin.coeff (Finsupp.single (edge5Of k₀ m) 1) / (c * starSign q₁ q₂ m)`!
  let cm : Fin 4 → K := fun m ↦ M_lin.coeff (Finsupp.single (edge5Of k₀ m) 1) / (c * starSign q₁ q₂ m)
  have hpd_M (e : Edge5) : pderiv e M_lin = MvPolynomial.C (M_lin.coeff (Finsupp.single e 1)) := by
    conv_lhs => rw [hM_homog1]
    rw [map_sum, Finset.sum_eq_single e]
    · simp [pderiv_X]
    · intro e' _ hne; simp [pderiv_X, Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ e) h
  have hpd_L0 (m : Fin 4) : pderiv (edge5Of k₀ m) (Lpoly k₀) = 0 := by
    simp only [Lpoly, map_sum, pderiv_C_mul, pderiv_faceW2Edge_star, mul_zero, Finset.sum_const_zero]
  have h23_eq : ∀ (s : Fin 6) (m : Fin 4), CQ {s} {m} = cm m * CB {s} ∅ := by
    intro s m
    have hpd_Q0 : pderiv (edge5Of k₀ m) (paDvdFaceG 2 CQ q₁ q₂ c k₀) =
        MvPolynomial.C (c * starSign q₁ q₂ m) * ∑ s' : Fin 6, MvPolynomial.C (CQ {s'} {m}) * X (faceW2Edge k₀ s') := by
      unfold paDvdFaceG
      rw [map_sum]
      have hWsub : (Finset.univ.image (fun s' : Fin 6 ↦ ({s'} : Finset (Fin 6)))) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hWsub]
      · rw [Finset.sum_image (fun x _ y _ h ↦ Finset.singleton_injective h), Finset.mul_sum]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [map_sum, Finset.sum_eq_single ({m} : Finset (Fin 4))]
        · dsimp only [k₀]
          simp only [Finset.card_singleton, show (1 : ℕ) + 1 = 2 by decide, ↓reduceIte,
            Finset.prod_singleton, pderiv_mul, pderiv_C, zero_mul, zero_add,
            pderiv_faceW2Edge_star, mul_zero, add_zero, pderiv_rLin_star hlt c]
          ring
        · intro M _ hM
          by_cases hM1 : M.card = 1
          · obtain ⟨m', rfl⟩ := Finset.card_eq_one.mp hM1
            have hne : m' ≠ m := fun h ↦ hM (h ▸ rfl)
            dsimp only [k₀]
            simp only [Finset.card_singleton, show (1 : ℕ) + 1 = 2 by decide, ↓reduceIte,
              Finset.prod_singleton, pderiv_mul, pderiv_C, zero_mul,
              pderiv_faceW2Edge_star, mul_zero, add_zero, pderiv_rLin_star hlt c, hne, mul_zero]
          · rw [ite_eq_right (by simp; omega), map_zero]
        · intro h; exact absurd (Finset.mem_univ {m}) h
      · intro W _ hnot
        rw [map_sum]; refine Finset.sum_eq_zero fun M _ ↦ ?_
        by_cases h2 : W.card + M.card = 2
        · rw [ite_eq_left h2]
          have hcases : (W.card = 0 ∧ M.card = 2) ∨ (W.card = 1 ∧ M.card = 1) ∨ (W.card = 2 ∧ M.card = 0) := by omega
          rcases hcases with ⟨hW0, hM2⟩ | ⟨hW1, _⟩ | ⟨_, hM0⟩
          · have hWe : W = ∅ := Finset.card_eq_zero.mp hW0; subst hWe
            rw [hQ33 M hM2, map_zero, zero_mul, zero_mul, map_zero]
          · obtain ⟨s', rfl⟩ := Finset.card_eq_one.mp hW1
            exact absurd (Finset.mem_image.mpr ⟨s', Finset.mem_univ s', rfl⟩) hnot
          · have hMe : M = ∅ := Finset.card_eq_zero.mp hM0; subst hMe
            rw [Finset.prod_empty, mul_one, pderiv_C_mul]
            have hWpd : ∀ W' : Finset (Fin 6),
                pderiv (edge5Of k₀ m) (∏ s' ∈ W', (X (faceW2Edge k₀ s') : MvPolynomial Edge5 K)) = 0 := by
              intro W'; induction W' using Finset.induction_on with
              | empty => simp
              | @insert s' W' hs' ih =>
                rw [Finset.prod_insert hs', pderiv_mul, ih, mul_zero, add_zero, pderiv_faceW2Edge_star, zero_mul]
            rw [hWpd W, mul_zero]
        · rw [ite_eq_right h2, map_zero]
    have hpd := congrArg (pderiv (edge5Of k₀ m)) hQ0_fac
    rw [hpd_Q0, pderiv_mul, hpd_M, hpd_L0, mul_zero, add_zero] at hpd
    have hev := congrArg (MvPolynomial.eval (fun e : Edge5 ↦ if e = faceW2Edge k₀ s then (1 : K) else 0)) hpd
    simp only [Lpoly, map_mul, map_sum, eval_C, eval_X, mul_ite, mul_one, mul_zero] at hev
    have hinj : ∀ s' : Fin 6, faceW2Edge k₀ s' = faceW2Edge k₀ s ↔ s' = s := fun s' ↦
      ⟨fun h ↦ faceW2Edge_injective k₀ h, fun h ↦ h ▸ rfl⟩
    simp only [hinj, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hev
    have hsc_ne : c * starSign q₁ q₂ m ≠ 0 := mul_ne_zero hc (starSign_ne_zero q₁ q₂ m)
    dsimp only [cm]; rw [div_mul_eq_mul_div, eq_div_iff hsc_ne]; linear_combination hev
  have hcm_rem (m : Fin 4) (hm : m = (remPair q₁ q₂).1 ∨ m = (remPair q₁ q₂).2) : cm m = 0 := by
    have hpd := congrArg (pderiv (edge5Of k₀ m)) (hQk_fac (k₀.succAbove m))
    have hL_pd : pderiv (edge5Of k₀ m) (Lpoly (k₀.succAbove m)) = 0 := by
      simp only [Lpoly, map_sum, pderiv_C_mul, pderiv_X]
      exact Finset.sum_eq_zero fun s _ ↦ by
        rw [Pi.single_eq_of_ne (faceW2Edge_rem_ne_star q₁ q₂ hlt m hm s), mul_zero]
    rw [pderiv_paDvdFaceG_rem_eq_zero hlt c 2 CQ hm, pderiv_mul, hpd_M, hL_pd, mul_zero, add_zero] at hpd
    have hC0 : (MvPolynomial.C (M_lin.coeff (Finsupp.single (edge5Of k₀ m) 1)) : MvPolynomial Edge5 K) = 0 :=
      (mul_eq_zero.mp hpd.symm).resolve_right (hL_ne (k₀.succAbove m))
    have hcoeff0 : M_lin.coeff (Finsupp.single (edge5Of k₀ m) 1) = 0 :=
      MvPolynomial.C_injective Edge5 K (by simpa using hC0)
    simp [cm, hcoeff0]
  refine ⟨hQ33, M_lin, cm, hQk_fac, h23_eq, hcm_rem _ (Or.inl rfl), hcm_rem _ (Or.inr rfl), fun u₀ v ↦ ?_⟩
  have hline : linePoly u₀ (starVec k₀ v) M_lin =
      Polynomial.C (eval u₀ M_lin) +
      Polynomial.C (∑ m : Fin 4, (cm m * (c * starSign q₁ q₂ m)) * v m) * Polynomial.X := by
    conv_lhs => rw [hM_homog1]
    simp only [linePoly, map_sum, map_mul, aeval_C, Polynomial.algebraMap_eq, aeval_X, mul_add, Finset.sum_add_distrib]
    congr 1
    · conv_rhs => rw [hM_homog1]
      simp [map_sum, map_mul, eval_C, eval_X]
    · simp only [← mul_assoc, ← Finset.sum_mul, ← map_mul, ← map_sum]
      congr 2
      have hsub : (Finset.univ.image (edge5Of k₀)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun x _ y _ h ↦ edge5Of_injective_right k₀ h)]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [starVec_edge5Of]
        dsimp only [cm]; field_simp [hc, starSign_ne_zero q₁ q₂ m]
      · intro e _ hnot
        have h0 : starVec k₀ v e = 0 := by
          unfold starVec
          have hne (m : Fin 4) : e ≠ edge5Of k₀ m := fun he ↦ hnot (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, he.symm⟩)
          simp [hne 0, hne 1, hne 2, hne 3]
        simp [h0]
  rw [hline]
  constructor
  · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) ?_)
    exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
  · simp

/-- **Branch 2 `Z2` Degree-3 Cubic Killer**:
Given `Q` vanishing at `|W|+|M| ≤ 1`, `B` vanishing at `∅ ∅` and `∅ {m}` with nonzero weight-2
linear form `L` (`hBw2`) and `CB₃₃ = b2Eval p₁' p₂' ≠ 0`, and a fixed quadratic polynomial `qA1Face j`
giving `(qA j).coeff 1 = eval u (qA1Face j)` (multiaffine in the 4 edges `edge5Of j m` of face `j`),
if `zeroFacePoly Q` and `zeroFacePoly B` satisfy the cross-equation for all `u` with `∀ j, pa(j) ≠ 0`,
then ALL FOUR cubic weight-3 coefficients `CQ ∅ M` (`M.card = 3`) vanish! -/
theorem pa_dvd_kill_Z2_deg3 [CharZero K] [Infinite K]
    {a : Fin 4 → K} (ha_ne : ∃ m : Fin 4, a m ≠ 0)
    {q₁ q₂ : Fin 4} (hlt : q₁ < q₂) (ha_q1 : a q₁ = 0) (ha_q2 : a q₂ = 0)
    {p₁ p₂ c p₁' p₂' : K} (hc : c ≠ 0) (hp' : p₁' ≠ 0 ∨ p₂' ≠ 0)
    (hfac : qbPoly4 p₁ p₂ = MvPolynomial.C (-c) * (X q₁ - X q₂) * paPoly4 a)
    {Q B : MvPolynomial (Vertex 4) K} (x₁ x₂ x₃ : K)
    (hQ_le1 : ∀ W M, W.card + M.card ≤ 1 → zeroTopCoeff Q x₁ x₂ x₃ W M = 0)
    (hB0 : zeroTopCoeff B x₁ x₂ x₃ ∅ ∅ = 0)
    (hB1m : ∀ m : Fin 4, zeroTopCoeff B x₁ x₂ x₃ ∅ {m} = 0)
    (hBw2 : ∃ s : Fin 6, zeroTopCoeff B x₁ x₂ x₃ {s} ∅ ≠ 0)
    (hCB33 : ∀ M : Finset (Fin 4), M.card = 2 →
      zeroTopCoeff B x₁ x₂ x₃ ∅ M =
        (MvPolynomial.C p₁' * b1Poly + MvPolynomial.C p₂' * b2Poly : MvPolynomial (Fin 4) K).coeff (sqExp4 M))
    (qA1Face : Fin 5 → MvPolynomial Edge5 K)
    (hqA1_deg : ∀ (j : Fin 5) (u₀ : Edge5 → K) (v : Fin 4 → K),
      (linePoly u₀ (starVec (goodK0 q₁ q₂) v) (qA1Face j)).natDegree ≤
        if j = goodK0 q₁ q₂ then 2 else 1)
    (hpoly : ∀ u : Edge5 → K, (∀ j : Fin 5, eval u (paFace a j) ≠ 0) →
      ∃ qA : Fin 5 → Polynomial K,
        (∀ j : Fin 5, (qA j).eval 0 = eval u (paFace a j)) ∧
        (∀ j : Fin 5, (qA j).coeff 1 = eval u (qA1Face j)) ∧
        ∀ k₁ k₂ : Fin 5,
          let qB : Fin 5 → Polynomial K := fun j ↦ Polynomial.C (eval u (qbFace p₁ p₂ j)) * Polynomial.X
          zeroFacePoly Q x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k₁ s)) (fun m ↦ qA (k₁.succAbove m)) (fun m ↦ qB (k₁.succAbove m)) *
          zeroFacePoly B x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k₂ s)) (fun m ↦ qA (k₂.succAbove m)) (fun m ↦ qB (k₂.succAbove m)) =
          zeroFacePoly Q x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k₂ s)) (fun m ↦ qA (k₂.succAbove m)) (fun m ↦ qB (k₂.succAbove m)) *
          zeroFacePoly B x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k₁ s)) (fun m ↦ qA (k₁.succAbove m)) (fun m ↦ qB (k₁.succAbove m))) :
    ∀ M : Finset (Fin 4), M.card = 3 → zeroTopCoeff Q x₁ x₂ x₃ ∅ M = 0 := by
  let CQ := zeroTopCoeff Q x₁ x₂ x₃
  let CB := zeroTopCoeff B x₁ x₂ x₃
  let k₀ := goodK0 q₁ q₂
  let Lpoly (k : Fin 5) : MvPolynomial Edge5 K :=
    ∑ s : Fin 6, MvPolynomial.C (CB {s} ∅) * X (faceW2Edge k s)
  have hL_eq (k : Fin 5) : paDvdFaceG 1 CB q₁ q₂ c k = Lpoly k :=
    paDvdFaceG_one_pure_w2 CB hB1m q₁ q₂ c k
  -- Step 1: Extract the degree-2 cross identity and apply `pa_dvd_Z2_deg2_structure`!
  have hcross21 : ∀ k₁ k₂ : Fin 5,
      paDvdFaceG 2 CQ q₁ q₂ c k₁ * paDvdFaceG 1 CB q₁ q₂ c k₂ =
      paDvdFaceG 2 CQ q₁ q₂ c k₂ * paDvdFaceG 1 CB q₁ q₂ c k₁ := by
    intro k₁ k₂
    refine paDvdFaceG_cross_of_faceG 2 1 CQ CB ha_ne hfac k₁ k₂ fun u hα ↦ ?_
    obtain ⟨qA, hqA0, _, hcr⟩ := hpoly u hα
    let qB : Fin 5 → Polynomial K := fun j ↦ Polynomial.C (eval u (qbFace p₁ p₂ j)) * Polynomial.X
    set fQ : Fin 5 → Polynomial K := fun k ↦
      zeroFacePoly Q x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k s)) (fun m ↦ qA (k.succAbove m)) (fun m ↦ qB (k.succAbove m))
    set fB : Fin 5 → Polynomial K := fun k ↦
      zeroFacePoly B x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k s)) (fun m ↦ qA (k.succAbove m)) (fun m ↦ qB (k.succAbove m))
    have hfQ (k : Fin 5) :=
      zeroFacePoly_coeff_le (Q := Q) x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k s))
        (fun m ↦ qA (k.succAbove m)) (fun m ↦ qB (k.succAbove m))
        (fun m ↦ eval u (paFace a (k.succAbove m))) (fun m ↦ eval u (qbFace p₁ p₂ (k.succAbove m)))
        (fun m ↦ hα _) (fun m ↦ hqA0 _) (fun m ↦ by simp [qB]) (fun m ↦ by simp [qB])
        2 (fun W M hlt' ↦ hQ_le1 W M (by omega))
    have hfB (k : Fin 5) :=
      zeroFacePoly_coeff_le (Q := B) x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k s))
        (fun m ↦ qA (k.succAbove m)) (fun m ↦ qB (k.succAbove m))
        (fun m ↦ eval u (paFace a (k.succAbove m))) (fun m ↦ eval u (qbFace p₁ p₂ (k.succAbove m)))
        (fun m ↦ hα _) (fun m ↦ hqA0 _) (fun m ↦ by simp [qB]) (fun m ↦ by simp [qB])
        1 (fun W M hlt' ↦ by
          have hW0 : W = ∅ := Finset.card_eq_zero.mp (by omega)
          have hM0 : M = ∅ := Finset.card_eq_zero.mp (by omega)
          subst hW0; subst hM0; exact hB0)
    have hfQ_le (k : Fin 5) : ∀ i < 2, (fQ k).coeff i = 0 := by dsimp only [fQ]; exact (hfQ k).1
    have hfB_le (k : Fin 5) : ∀ i < 1, (fB k).coeff i = 0 := by dsimp only [fB]; exact (hfB k).1
    have hcr' (a₁ a₂ : Fin 5) : fQ a₁ * fB a₂ = fQ a₂ * fB a₁ := by simpa only [fQ, fB, qB] using hcr a₁ a₂
    have hfQ_2 (k : Fin 5) : (fQ k).coeff 2 = (∏ m : Fin 4, eval u (paFace a (k.succAbove m))) *
        faceG 2 CQ (fun s ↦ u (faceW2Edge k s))
          (fun m ↦ -eval u (qbFace p₁ p₂ (k.succAbove m)) / eval u (paFace a (k.succAbove m))) := by
      dsimp only [fQ, CQ]; exact (hfQ k).2
    have hfB_1 (k : Fin 5) : (fB k).coeff 1 = (∏ m : Fin 4, eval u (paFace a (k.succAbove m))) *
        faceG 1 CB (fun s ↦ u (faceW2Edge k s))
          (fun m ↦ -eval u (qbFace p₁ p₂ (k.succAbove m)) / eval u (paFace a (k.succAbove m))) := by
      dsimp only [fB, CB]; exact (hfB k).2
    clear hfQ hfB; clear_value fQ fB
    have h21 := coeff_cross_of_vanish 2 1 (hfQ_le k₁) (hfQ_le k₂) (hfB_le k₁) (hfB_le k₂) (hcr' k₁ k₂)
    rw [hfQ_2 k₁, hfQ_2 k₂, hfB_1 k₁, hfB_1 k₂] at h21
    have hne : (∏ m : Fin 4, eval u (paFace a (k₁.succAbove m))) *
        (∏ m : Fin 4, eval u (paFace a (k₂.succAbove m))) ≠ 0 :=
      mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hα _)
        (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hα _)
    have hfac' : ((∏ m : Fin 4, eval u (paFace a (k₁.succAbove m))) *
        (∏ m : Fin 4, eval u (paFace a (k₂.succAbove m)))) *
        (faceG 2 CQ (fun s ↦ u (faceW2Edge k₁ s))
            (fun m ↦ -eval u (qbFace p₁ p₂ (k₁.succAbove m)) / eval u (paFace a (k₁.succAbove m))) *
          faceG 1 CB (fun s ↦ u (faceW2Edge k₂ s))
            (fun m ↦ -eval u (qbFace p₁ p₂ (k₂.succAbove m)) / eval u (paFace a (k₂.succAbove m))) -
         faceG 2 CQ (fun s ↦ u (faceW2Edge k₂ s))
            (fun m ↦ -eval u (qbFace p₁ p₂ (k₂.succAbove m)) / eval u (paFace a (k₂.succAbove m))) *
          faceG 1 CB (fun s ↦ u (faceW2Edge k₁ s))
            (fun m ↦ -eval u (qbFace p₁ p₂ (k₁.succAbove m)) / eval u (paFace a (k₁.succAbove m)))) = 0 := by
      linear_combination h21
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac').resolve_left hne)
  obtain ⟨hQ33, M_lin, cm, hQk_fac, h23_eq, hcm_ma, hcm_mb, hM_line⟩ :=
    pa_dvd_Z2_deg2_structure hlt hc hB1m hBw2 hcross21
  -- Step 2: Lift the cleared next-order (`coeff 3`) identity to `MvPolynomial Edge5 K`!
  let P_pa : MvPolynomial Edge5 K := ∏ j : Fin 5, paFace a j
  let R_qA (k : Fin 5) : MvPolynomial Edge5 K :=
    ∑ m : Fin 4, MvPolynomial.C (cm m) * rLin q₁ q₂ c (k.succAbove m) * qA1Face (k.succAbove m) *
      ∏ j ∈ Finset.univ.erase (k.succAbove m), paFace a j
  have hnext_poly (k₁ k₂ : Fin 5) :
      (P_pa * (paDvdFaceG 3 CQ q₁ q₂ c k₁ - M_lin * paDvdFaceG 2 CB q₁ q₂ c k₁) -
        Lpoly k₁ * R_qA k₁) * Lpoly k₂ =
      (P_pa * (paDvdFaceG 3 CQ q₁ q₂ c k₂ - M_lin * paDvdFaceG 2 CB q₁ q₂ c k₂) -
        Lpoly k₂ * R_qA k₂) * Lpoly k₁ := by
    let D : MvPolynomial Edge5 K :=
      (P_pa * (paDvdFaceG 3 CQ q₁ q₂ c k₁ - M_lin * paDvdFaceG 2 CB q₁ q₂ c k₁) -
        Lpoly k₁ * R_qA k₁) * Lpoly k₂ -
      (P_pa * (paDvdFaceG 3 CQ q₁ q₂ c k₂ - M_lin * paDvdFaceG 2 CB q₁ q₂ c k₂) -
        Lpoly k₂ * R_qA k₂) * Lpoly k₁
    suffices hD : D = 0 from sub_eq_zero.mp hD
    have hP_ne : P_pa ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ paFace_ne_zero ha_ne j
    have hmul : D * P_pa = 0 := by
      apply MvPolynomial.funext; intro u; rw [map_mul, map_zero]
      by_cases hα : ∀ j : Fin 5, eval u (paFace a j) ≠ 0
      · obtain ⟨qA, hqA0, hqA1, hcr⟩ := hpoly u hα
        let qB : Fin 5 → Polynomial K := fun j ↦ Polynomial.C (eval u (qbFace p₁ p₂ j)) * Polynomial.X
        set fQ : Fin 5 → Polynomial K := fun k ↦
          zeroFacePoly Q x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k s)) (fun m ↦ qA (k.succAbove m)) (fun m ↦ qB (k.succAbove m))
        set fB : Fin 5 → Polynomial K := fun k ↦
          zeroFacePoly B x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k s)) (fun m ↦ qA (k.succAbove m)) (fun m ↦ qB (k.succAbove m))
        have hfQ_le_eq (k : Fin 5) :=
          zeroFacePoly_coeff_le (Q := Q) x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k s))
            (fun m ↦ qA (k.succAbove m)) (fun m ↦ qB (k.succAbove m))
            (fun m ↦ eval u (paFace a (k.succAbove m))) (fun m ↦ eval u (qbFace p₁ p₂ (k.succAbove m)))
            (fun m ↦ hα _) (fun m ↦ hqA0 _) (fun m ↦ by simp [qB]) (fun m ↦ by simp [qB])
            2 (fun W M hlt' ↦ hQ_le1 W M (by omega))
        have hfB_le_eq (k : Fin 5) :=
          zeroFacePoly_coeff_le (Q := B) x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k s))
            (fun m ↦ qA (k.succAbove m)) (fun m ↦ qB (k.succAbove m))
            (fun m ↦ eval u (paFace a (k.succAbove m))) (fun m ↦ eval u (qbFace p₁ p₂ (k.succAbove m)))
            (fun m ↦ hα _) (fun m ↦ hqA0 _) (fun m ↦ by simp [qB]) (fun m ↦ by simp [qB])
            1 (fun W M hlt' ↦ by
              have hW0 : W = ∅ := Finset.card_eq_zero.mp (by omega)
              have hM0 : M = ∅ := Finset.card_eq_zero.mp (by omega)
              subst hW0; subst hM0; exact hB0)
        have hfQ_le (k : Fin 5) : ∀ i < 2, (fQ k).coeff i = 0 := by dsimp only [fQ]; exact (hfQ_le_eq k).1
        have hfB_le (k : Fin 5) : ∀ i < 1, (fB k).coeff i = 0 := by dsimp only [fB]; exact (hfB_le_eq k).1
        have hcr' (a₁ a₂ : Fin 5) : fQ a₁ * fB a₂ = fQ a₂ * fB a₁ := by simpa only [fQ, fB, qB] using hcr a₁ a₂
        have hfQ_2 (k : Fin 5) : (fQ k).coeff 2 =
            (∏ m : Fin 4, eval u (paFace a (k.succAbove m))) * (eval u M_lin * eval u (Lpoly k)) := by
          have h := (hfQ_le_eq k).2
          rw [← eval_paDvdFaceG 2 CQ hfac k u (fun m ↦ hα _), hQk_fac k, map_mul] at h
          dsimp only [fQ]; exact h
        have hfB_1 (k : Fin 5) : (fB k).coeff 1 =
            (∏ m : Fin 4, eval u (paFace a (k.succAbove m))) * eval u (Lpoly k) := by
          have h := (hfB_le_eq k).2
          rw [← eval_paDvdFaceG 1 CB hfac k u (fun m ↦ hα _), hL_eq k] at h
          dsimp only [fB]; exact h
        have hfQ_3 (k : Fin 5) : (fQ k).coeff 3 =
            (∏ m : Fin 4, eval u (paFace a (k.succAbove m))) *
              (eval u (paDvdFaceG 3 CQ q₁ q₂ c k) -
                eval u (Lpoly k) * eval u (R_qA k) / eval u P_pa) +
            (∏ m : Fin 4, qA (k.succAbove m)).coeff 1 * (eval u M_lin * eval u (Lpoly k)) := by
          have h3 := zeroFacePoly_coeff_three_of_vanish_le1_Q33 (Q := Q) x₁ x₂ x₃
            (fun s ↦ u (faceW2Edge k s)) (fun m ↦ qA (k.succAbove m))
            (fun m ↦ eval u (paFace a (k.succAbove m))) (fun m ↦ eval u (qbFace p₁ p₂ (k.succAbove m)))
            (fun m ↦ hα _) (fun m ↦ hqA0 _) hQ_le1 hQ33
          have hP_ev : eval u P_pa ≠ 0 := by
            simp only [P_pa, map_prod]; exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hα j
          have hq23_eq : (∑ s : Fin 6, ∑ m : Fin 4,
              CQ {s} {m} * u (faceW2Edge k s) *
                (-eval u (qbFace p₁ p₂ (k.succAbove m)) / eval u (paFace a (k.succAbove m))) *
                ((qA (k.succAbove m)).coeff 1 / eval u (paFace a (k.succAbove m)))) =
              eval u (Lpoly k) * eval u (R_qA k) / eval u P_pa := by
            have hterm (s : Fin 6) (m : Fin 4) :
                CQ {s} {m} * u (faceW2Edge k s) *
                  (-eval u (qbFace p₁ p₂ (k.succAbove m)) / eval u (paFace a (k.succAbove m))) *
                  ((qA (k.succAbove m)).coeff 1 / eval u (paFace a (k.succAbove m))) =
                (CB {s} ∅ * u (faceW2Edge k s)) *
                  (cm m * eval u (rLin q₁ q₂ c (k.succAbove m)) * eval u (qA1Face (k.succAbove m)) *
                    (∏ j ∈ Finset.univ.erase (k.succAbove m), eval u (paFace a j)) / eval u P_pa) := by
              rw [h23_eq s m, neg_qb_div_pa_eq_eval_rLin hfac _ u (hα _), hqA1 _]
              have hP_split : eval u P_pa =
                  eval u (paFace a (k.succAbove m)) * ∏ j ∈ Finset.univ.erase (k.succAbove m), eval u (paFace a j) := by
                simp only [P_pa, map_prod]
                exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ _)).symm
              rw [hP_split]
              have her_ne : (∏ j ∈ Finset.univ.erase (k.succAbove m), eval u (paFace a j)) ≠ 0 :=
                Finset.prod_ne_zero_iff.mpr fun j _ ↦ hα j
              field_simp [hα _, her_ne]; ring
            simp only [hterm, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div]
            have hL' : (∑ s : Fin 6, CB {s} ∅ * u (faceW2Edge k s)) = eval u (Lpoly k) := by
              simp [Lpoly, map_sum, map_mul, eval_C, eval_X]
            have hR' : (∑ m : Fin 4, cm m * eval u (rLin q₁ q₂ c (k.succAbove m)) * eval u (qA1Face (k.succAbove m)) *
                ∏ j ∈ Finset.univ.erase (k.succAbove m), eval u (paFace a j)) = eval u (R_qA k) := by
              simp [R_qA, map_sum, map_mul, eval_C, map_prod]
            rw [hL', hR', mul_div_assoc]
          have hG2_ev : faceG 2 CQ (fun s ↦ u (faceW2Edge k s))
              (fun m ↦ -eval u (qbFace p₁ p₂ (k.succAbove m)) / eval u (paFace a (k.succAbove m))) =
              eval u M_lin * eval u (Lpoly k) := by
            rw [← eval_paDvdFaceG 2 CQ hfac k u (fun m ↦ hα _), hQk_fac k, map_mul]
          have hG3_ev : faceG 3 CQ (fun s ↦ u (faceW2Edge k s))
              (fun m ↦ -eval u (qbFace p₁ p₂ (k.succAbove m)) / eval u (paFace a (k.succAbove m))) =
              eval u (paDvdFaceG 3 CQ q₁ q₂ c k) :=
            (eval_paDvdFaceG 3 CQ hfac k u (fun m ↦ hα _)).symm
          dsimp only [fQ, qB]; rw [h3]; dsimp only [CQ] at hq23_eq hG2_ev hG3_ev
          rw [hq23_eq, hG2_ev, hG3_ev]; ring
        have hfB_2 (k : Fin 5) : (fB k).coeff 2 =
            (∏ m : Fin 4, eval u (paFace a (k.succAbove m))) * eval u (paDvdFaceG 2 CB q₁ q₂ c k) +
            (∏ m : Fin 4, qA (k.succAbove m)).coeff 1 * eval u (Lpoly k) := by
          have h2 := zeroFacePoly_coeff_two_of_linear_w2 (A := B) x₁ x₂ x₃
            (fun s ↦ u (faceW2Edge k s)) (fun m ↦ qA (k.succAbove m))
            (fun m ↦ eval u (paFace a (k.succAbove m))) (fun m ↦ eval u (qbFace p₁ p₂ (k.succAbove m)))
            (fun m ↦ hα _) (fun m ↦ hqA0 _) hB0 hB1m
          have hG2_ev : faceG 2 CB (fun s ↦ u (faceW2Edge k s))
              (fun m ↦ -eval u (qbFace p₁ p₂ (k.succAbove m)) / eval u (paFace a (k.succAbove m))) =
              eval u (paDvdFaceG 2 CB q₁ q₂ c k) :=
            (eval_paDvdFaceG 2 CB hfac k u (fun m ↦ hα _)).symm
          have hL' : (∑ s : Fin 6, CB {s} ∅ * u (faceW2Edge k s)) = eval u (Lpoly k) := by
            simp [Lpoly, map_sum, map_mul, eval_C, eval_X]
          dsimp only [fB, qB]; rw [h2]; dsimp only [CB] at hG2_ev hL'
          rw [hG2_ev, hL']; ring
        clear hfQ_le_eq hfB_le_eq; clear_value fQ fB
        have hprop (k : Fin 5) : (fQ k).coeff 2 = eval u M_lin * (fB k).coeff 1 := by
          rw [hfQ_2 k, hfB_1 k]; ring
        have hnext := coeff_cross_next_of_prop 2 1 (eval u M_lin)
          (hfQ_le k₁) (hfQ_le k₂) (hfB_le k₁) (hfB_le k₂) (hprop k₁) (hprop k₂) (hcr' k₁ k₂)
        rw [hfQ_3 k₁, hfQ_3 k₂, hfB_2 k₁, hfB_2 k₂, hfB_1 k₁, hfB_1 k₂] at hnext
        have hne : (∏ m : Fin 4, eval u (paFace a (k₁.succAbove m))) *
            (∏ m : Fin 4, eval u (paFace a (k₂.succAbove m))) ≠ 0 :=
          mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hα _)
            (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hα _)
        have hP_ev : eval u P_pa ≠ 0 := by
          simp only [P_pa, map_prod]; exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hα j
        have hD0 : eval u D = 0 := by
          have hcancel : ((∏ m : Fin 4, eval u (paFace a (k₁.succAbove m))) *
              (∏ m : Fin 4, eval u (paFace a (k₂.succAbove m)))) * (eval u D / eval u P_pa) = 0 := by
            simp only [D, map_sub, map_mul]
            field_simp [hP_ev] at hnext ⊢
            linear_combination hnext
          have hdiv0 := (mul_eq_zero.mp hcancel).resolve_left hne
          exact (div_eq_zero_iff.mp hdiv0).resolve_right hP_ev
        rw [hD0, zero_mul]
      · push Not at hα; obtain ⟨j, hj⟩ := hα
        rw [show eval u P_pa = 0 by simp only [P_pa, map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ j) hj,
          mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_right hP_ne
  -- Step 3: Note `paFace a j` is CONSTANT along `starVec k₀ v` for all `j ≠ k₀` (and degree ≤ 1 for `j = k₀`)!
  have hpa_star_const (j : Fin 5) (hj : j ≠ k₀) (v : Fin 4 → K) :
      eval (starVec k₀ v) (paFace a j) = 0 := by
    simp only [paFace, map_sum, map_mul, eval_C, eval_X]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hm1 : m = q₁
    · subst hm1; simp [ha_q1]
    · by_cases hm2 : m = q₂
      · subst hm2; simp [ha_q2]
      · have h0 := edge5Of_ne_star_of_ne_goodK0 q₁ q₂ hlt j hj m ⟨hm1, hm2⟩
        dsimp only [k₀]
        simp [starVec, h0 0, h0 1, h0 2, h0 3]
  have hline_pa_const (j : Fin 5) (hj : j ≠ k₀) (u₀ : Edge5 → K) (v : Fin 4 → K) :
      linePoly u₀ (starVec k₀ v) (paFace a j) = Polynomial.C (eval u₀ (paFace a j)) := by
    unfold paFace
    rw [linePoly_linear_sum, show eval (starVec k₀ v) (∑ m : Fin 4, MvPolynomial.C (a m) * X (edge5Of j m)) = 0 from
      hpa_star_const j hj v, map_zero, zero_mul, add_zero]
  have hline_pa_k0 (u₀ : Edge5 → K) (v : Fin 4 → K) :
      linePoly u₀ (starVec k₀ v) (paFace a k₀) =
        Polynomial.C (eval u₀ (paFace a k₀)) + Polynomial.C (eval (starVec k₀ v) (paFace a k₀)) * Polynomial.X := by
    unfold paFace; exact linePoly_linear_sum _ _ _ _ _
  have hline_Ppa (u₀ : Edge5 → K) (v : Fin 4 → K) :
      linePoly u₀ (starVec k₀ v) P_pa =
        Polynomial.C (∏ j ∈ Finset.univ.erase k₀, eval u₀ (paFace a j)) *
          (Polynomial.C (eval u₀ (paFace a k₀)) + Polynomial.C (eval (starVec k₀ v) (paFace a k₀)) * Polynomial.X) := by
    simp only [P_pa, map_prod]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀), hline_pa_k0, mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun j hj ↦ hline_pa_const j (Finset.mem_erase.mp hj).1 u₀ v
  have hline_rLin_deg (j : Fin 5) (u₀ : Edge5 → K) (v : Fin 4 → K) :
      (linePoly u₀ (starVec k₀ v) (rLin q₁ q₂ c j)).natDegree ≤ 1 := by
    unfold rLin; simp only [linePoly, map_mul, map_sub, aeval_C, Polynomial.algebraMap_eq, aeval_X]
    refine le_trans (Polynomial.natDegree_C_mul_le _ _) (le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_))
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)))
    · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)))
  have hline_RqA_deg (k : Fin 5) (u₀ : Edge5 → K) (v : Fin 4 → K) :
      (linePoly u₀ (starVec k₀ v) (R_qA k)).natDegree ≤ 3 := by
    simp only [R_qA, map_sum, map_mul, map_prod]
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun m _ ↦ ?_)
    dsimp only [Function.comp_apply]
    have hC : linePoly u₀ (starVec k₀ v) (MvPolynomial.C (cm m)) = Polynomial.C (cm m) := by simp [linePoly]
    rw [hC]
    refine le_trans Polynomial.natDegree_mul_le ?_
    refine le_trans (Nat.add_le_add Polynomial.natDegree_mul_le le_rfl) ?_
    refine le_trans (Nat.add_le_add (Nat.add_le_add (Polynomial.natDegree_C_mul_le _ _) le_rfl) le_rfl) ?_
    have hr := hline_rLin_deg (k.succAbove m) u₀ v
    have hq : (linePoly u₀ (starVec k₀ v) (qA1Face (k.succAbove m))).natDegree ≤ if k.succAbove m = k₀ then 2 else 1 :=
      hqA1_deg (k.succAbove m) u₀ v
    by_cases hk : k.succAbove m = k₀
    · rw [ite_eq_left hk] at hq
      have hpr0 : (∏ j ∈ Finset.univ.erase (k.succAbove m), linePoly u₀ (starVec k₀ v) (paFace a j)).natDegree = 0 := by
        apply Nat.eq_zero_of_le_zero
        refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
        have h0 (j : Fin 5) (hj : j ∈ Finset.univ.erase (k.succAbove m)) :
            (linePoly u₀ (starVec k₀ v) (paFace a j)).natDegree = 0 := by
          rw [hline_pa_const j (by rw [← hk]; exact (Finset.mem_erase.mp hj).1)]; simp
        exact le_of_eq (Finset.sum_eq_zero fun j hj ↦ h0 j hj)
      omega
    · rw [ite_eq_right hk] at hq
      have hpr1 : (∏ j ∈ Finset.univ.erase (k.succAbove m), linePoly u₀ (starVec k₀ v) (paFace a j)).natDegree ≤ 1 := by
        refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
        rw [Finset.sum_eq_single k₀]
        · rw [hline_pa_k0]
          exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)))
        · intro j hj hne; rw [hline_pa_const j hne]; simp
        · intro hnot; exact absurd (Finset.mem_erase.mpr ⟨Ne.symm hk, Finset.mem_univ k₀⟩) hnot
      omega
  have hline_L_const (u₀ : Edge5 → K) (v : Fin 4 → K) :
      linePoly u₀ (starVec k₀ v) (Lpoly k₀) = Polynomial.C (eval u₀ (Lpoly k₀)) := by
    simp only [Lpoly, map_sum, map_mul, linePoly_starVec_faceW2Edge]
    have hC (s : Fin 6) : linePoly u₀ (starVec k₀ v) (MvPolynomial.C (CB {s} ∅)) = Polynomial.C (CB {s} ∅) := by
      simp [linePoly]
    simp only [hC, ← map_mul, ← map_sum, eval_C, eval_X]
  have hline_Lk (k : Fin 5) (u₀ : Edge5 → K) (v : Fin 4 → K) :
      linePoly u₀ (starVec k₀ v) (Lpoly k) =
        Polynomial.C (eval u₀ (Lpoly k)) + Polynomial.C (eval (starVec k₀ v) (Lpoly k)) * Polynomial.X := by
    dsimp only [Lpoly]; exact linePoly_linear_sum _ _ _ _ _
  have hline_G_deg (d : ℕ) (C : Finset (Fin 6) → Finset (Fin 4) → K) (k : Fin 5) (u₀ : Edge5 → K) (v : Fin 4 → K) :
      (linePoly u₀ (starVec k₀ v) (paDvdFaceG d C q₁ q₂ c k)).natDegree ≤ d := by
    unfold paDvdFaceG; rw [map_sum]
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun W _ ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [map_sum]
    refine le_trans (Polynomial.natDegree_sum_le _ _) (Finset.sup_le fun M _ ↦ ?_)
    dsimp only [Function.comp_apply]
    by_cases hd : W.card + M.card = d
    · rw [ite_eq_left hd, map_mul, map_mul, map_prod, map_prod]
      have hC : linePoly u₀ (starVec k₀ v) (MvPolynomial.C (C W M)) = Polynomial.C (C W M) := by simp [linePoly]
      rw [hC]
      refine le_trans Polynomial.natDegree_mul_le ?_
      refine le_trans (Nat.add_le_add (Polynomial.natDegree_C_mul_le _ _) le_rfl) ?_
      have hW : (∏ s ∈ W, linePoly u₀ (starVec k₀ v) (X (faceW2Edge k s) : MvPolynomial Edge5 K)).natDegree ≤ W.card := by
        refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
        have h1 (s : Fin 6) : (linePoly u₀ (starVec k₀ v) (X (faceW2Edge k s) : MvPolynomial Edge5 K)).natDegree ≤ 1 := by
          simp only [linePoly, aeval_X]
          exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)))
        exact le_trans (Finset.sum_le_sum fun s _ ↦ h1 s) (by simp)
      have hM : (∏ m ∈ M, linePoly u₀ (starVec k₀ v) (rLin q₁ q₂ c (k.succAbove m))).natDegree ≤ M.card := by
        refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
        exact le_trans (Finset.sum_le_sum fun m _ ↦ hline_rLin_deg _ u₀ v) (by simp)
      omega
    · simp [hd]
  -- Core polynomial identity for `Q₃₃₃(sgn • v) = (∑ γ_m v_m) * B₃₃(sgn • v)`:
  have hQ3_eq_B2 : ∀ v : Fin 4 → K,
      q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
        (fun m ↦ c * starSign q₁ q₂ m * v m) =
      (∑ m : Fin 4, (cm m * (c * starSign q₁ q₂ m)) * v m) *
        b2Eval p₁' p₂' (fun m ↦ c * starSign q₁ q₂ m * v m) := by
    have hQ3_sum (v : Fin 4 → K) :
        (∑ M : Finset (Fin 4), if M.card = 3 then CQ ∅ M * ∏ m ∈ M, (c * starSign q₁ q₂ m * v m) else 0) =
        q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
          (fun m ↦ c * starSign q₁ q₂ m * v m) := by
      have huniv : ({({0, 1, 2} : Finset (Fin 4)), {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} : Finset (Finset (Fin 4))) ⊆
          Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset huniv]
      · unfold q3Eval
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_singleton]
        simp only [show ({0, 1, 2} : Finset (Fin 4)).card = 3 by decide,
          show ({0, 1, 3} : Finset (Fin 4)).card = 3 by decide,
          show ({0, 2, 3} : Finset (Fin 4)).card = 3 by decide,
          show ({1, 2, 3} : Finset (Fin 4)).card = 3 by decide, ↓reduceIte,
          Finset.prod_insert (show (0 : Fin 4) ∉ ({1, 2} : Finset (Fin 4)) by decide),
          Finset.prod_insert (show (0 : Fin 4) ∉ ({1, 3} : Finset (Fin 4)) by decide),
          Finset.prod_insert (show (0 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) by decide),
          Finset.prod_insert (show (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4)) by decide),
          Finset.prod_pair (show (1 : Fin 4) ≠ 2 by decide),
          Finset.prod_pair (show (1 : Fin 4) ≠ 3 by decide),
          Finset.prod_pair (show (2 : Fin 4) ≠ 3 by decide)]
        ring
      · intro M _ hnot
        by_cases h3 : M.card = 3
        · exfalso; apply hnot; revert M h3; decide
        · simp [h3]
    have hB2_sum (v : Fin 4 → K) :
        (∑ M : Finset (Fin 4), if M.card = 2 then CB ∅ M * ∏ m ∈ M, (c * starSign q₁ q₂ m * v m) else 0) =
        b2Eval p₁' p₂' (fun m ↦ c * starSign q₁ q₂ m * v m) := by
      rw [← q2Eval_of_topB_span hCB33]
      have huniv : ({({0, 1} : Finset (Fin 4)), {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} : Finset (Finset (Fin 4))) ⊆
          Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset huniv]
      · unfold q2Eval
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        simp only [show ({0, 1} : Finset (Fin 4)).card = 2 by decide,
          show ({0, 2} : Finset (Fin 4)).card = 2 by decide,
          show ({0, 3} : Finset (Fin 4)).card = 2 by decide,
          show ({1, 2} : Finset (Fin 4)).card = 2 by decide,
          show ({1, 3} : Finset (Fin 4)).card = 2 by decide,
          show ({2, 3} : Finset (Fin 4)).card = 2 by decide, ↓reduceIte,
          Finset.prod_pair (show (0 : Fin 4) ≠ 1 by decide),
          Finset.prod_pair (show (0 : Fin 4) ≠ 2 by decide),
          Finset.prod_pair (show (0 : Fin 4) ≠ 3 by decide),
          Finset.prod_pair (show (1 : Fin 4) ≠ 2 by decide),
          Finset.prod_pair (show (1 : Fin 4) ≠ 3 by decide),
          Finset.prod_pair (show (2 : Fin 4) ≠ 3 by decide)]
        ring
      · intro M _ hnot
        by_cases h2 : M.card = 2
        · exfalso; apply hnot; revert M h2; decide
        · simp [h2]
    -- Split on Case A (`∃ k₂ v, eval (starVec k₀ v) (Lpoly k₂) ≠ 0`) vs Case B (`∀ k₂ v, eval (starVec k₀ v) (Lpoly k₂) = 0`)!
    by_cases hstarL : ∃ k₂ : Fin 5, ∃ v₀ : Fin 4 → K, eval (starVec k₀ v₀) (Lpoly k₂) ≠ 0
    · -- **Case A**: Pick `u₀` with `eval u₀ (Lpoly k₀) ≠ 0` and `∀ j ≠ k₀, eval u₀ (paFace a j) ≠ 0`,
      -- then compare the `t^5` coefficient of `hnext_poly k₀ k₂`!
      obtain ⟨k₂, v₀, hv₀⟩ := hstarL
      have hU_ne : (Lpoly k₀ * ∏ j ∈ Finset.univ.erase k₀, paFace a j : MvPolynomial Edge5 K) ≠ 0 :=
        mul_ne_zero (by
          intro h0; obtain ⟨s₀, hs₀⟩ := hBw2
          have hev := congrArg (MvPolynomial.eval (fun e ↦ if e = faceW2Edge k₀ s₀ then (1 : K) else 0)) h0
          simp only [Lpoly, map_sum, map_mul, eval_C, eval_X, map_zero, mul_ite, mul_one, mul_zero] at hev
          have hinj : ∀ s : Fin 6, faceW2Edge k₀ s = faceW2Edge k₀ s₀ ↔ s = s₀ := fun s ↦
            ⟨fun h ↦ faceW2Edge_injective k₀ h, fun h ↦ h ▸ rfl⟩
          simp only [hinj, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hev; exact hs₀ hev)
          (Finset.prod_ne_zero_iff.mpr fun j _ ↦ paFace_ne_zero ha_ne j)
      obtain ⟨u₀, hu₀⟩ := exists_eval_ne_zero hU_ne
      simp only [map_mul, map_prod] at hu₀
      have hLu0 : eval u₀ (Lpoly k₀) ≠ 0 := left_ne_zero_of_mul hu₀
      have hP_er_ne : (∏ j ∈ Finset.univ.erase k₀, eval u₀ (paFace a j)) ≠ 0 := right_ne_zero_of_mul hu₀
      -- Build the polynomial identity in `MvPolynomial (Fin 4) K` via `eval (starVec k₀ v)`:
      have hprod_zero (v : Fin 4 → K) :
          eval (starVec k₀ v) (paFace a k₀) *
            (q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
              (fun m ↦ c * starSign q₁ q₂ m * v m) -
             (∑ m : Fin 4, (cm m * (c * starSign q₁ q₂ m)) * v m) *
              b2Eval p₁' p₂' (fun m ↦ c * starSign q₁ q₂ m * v m)) *
            eval (starVec k₀ v) (Lpoly k₂) = 0 := by
        have hcr := congrArg (fun p ↦ (linePoly u₀ (starVec k₀ v) p).coeff 5) (hnext_poly k₀ k₂)
        -- RHS has natDegree ≤ 4: `P_pa` (≤ 1) * `(G3 - M*G2)` (≤ 3) * `Lpoly k₀` (0) has deg ≤ 4;
        -- `Lpoly k₂` (≤ 1) * `R_qA k₂` (≤ 3) * `Lpoly k₀` (0) has deg ≤ 4!
        have hdeg_P : (linePoly u₀ (starVec k₀ v) P_pa).natDegree ≤ 1 := by
          rw [hline_Ppa]
          refine le_trans (Polynomial.natDegree_C_mul_le _ _) ?_
          exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)))
        have hdeg_diff (k : Fin 5) :
            (linePoly u₀ (starVec k₀ v) (paDvdFaceG 3 CQ q₁ q₂ c k - M_lin * paDvdFaceG 2 CB q₁ q₂ c k)).natDegree ≤ 3 := by
          rw [map_sub, map_mul]
          refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (hline_G_deg 3 CQ k u₀ v) ?_)
          refine le_trans Polynomial.natDegree_mul_le ?_
          have h1 : (linePoly u₀ (starVec k₀ v) M_lin).natDegree ≤ 1 := (hM_line u₀ v).1
          have h2 := hline_G_deg 2 CB k u₀ v; omega
        have hdeg_Lk (k : Fin 5) : (linePoly u₀ (starVec k₀ v) (Lpoly k)).natDegree ≤ 1 := by
          rw [hline_Lk]
          exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)))
        have hRHS0 : (linePoly u₀ (starVec k₀ v)
            ((P_pa * (paDvdFaceG 3 CQ q₁ q₂ c k₂ - M_lin * paDvdFaceG 2 CB q₁ q₂ c k₂) -
              Lpoly k₂ * R_qA k₂) * Lpoly k₀)).coeff 5 = 0 := by
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          simp only [map_mul, map_sub, hline_L_const]
          refine lt_of_le_of_lt (Polynomial.natDegree_mul_C_le _ _) ?_
          refine lt_of_le_of_lt (Polynomial.natDegree_sub_le _ _) (max_lt ?_ ?_)
          · exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by have := hdeg_P; have := hdeg_diff k₂; simp only [map_sub, map_mul] at this; omega)
          · exact lt_of_le_of_lt Polynomial.natDegree_mul_le (by have := hdeg_Lk k₂; have := hline_RqA_deg k₂ u₀ v; omega)
        have hLR0 : (linePoly u₀ (starVec k₀ v) (Lpoly k₀ * R_qA k₀ * Lpoly k₂)).coeff 5 = 0 := by
          apply Polynomial.coeff_eq_zero_of_natDegree_lt
          simp only [map_mul, hline_L_const]
          refine lt_of_le_of_lt Polynomial.natDegree_mul_le ?_
          refine lt_of_le_of_lt (Nat.add_le_add (Polynomial.natDegree_C_mul_le _ _) le_rfl) ?_
          have := hline_RqA_deg k₀ u₀ v; have := hdeg_Lk k₂; omega
        rw [hRHS0] at hcr
        simp only [map_mul, map_sub, sub_mul, Polynomial.coeff_sub] at hcr
        rw [show (linePoly u₀ (starVec k₀ v) (Lpoly k₀) * linePoly u₀ (starVec k₀ v) (R_qA k₀) *
            linePoly u₀ (starVec k₀ v) (Lpoly k₂)).coeff 5 = 0 by simpa only [map_mul] using hLR0, sub_zero] at hcr
        -- Now compute the `coeff 5` of `P_pa * (G3(k₀) - M_lin * G2(k₀)) * Lpoly k₂`!
        have hmul_top (p q : Polynomial K) (dp dq : ℕ) (hp : p.natDegree ≤ dp) (hq : q.natDegree ≤ dq) :
            (p * q).coeff (dp + dq) = p.coeff dp * q.coeff dq := by
          rw [Polynomial.coeff_mul, Finset.sum_eq_single (dp, dq)]
          · intro x hx hne; rw [Finset.mem_antidiagonal] at hx
            by_cases h1 : dp < x.1
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1), zero_mul]
            · have h2 : dq < x.2 := by
                by_contra hle; exact hne (Prod.ext (by omega) (by omega))
              rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2), mul_zero]
          · intro h; exact absurd (Finset.mem_antidiagonal.mpr (rfl : dp + dq = dp + dq)) h
        have hc5 : ((linePoly u₀ (starVec k₀ v) P_pa *
            (linePoly u₀ (starVec k₀ v) (paDvdFaceG 3 CQ q₁ q₂ c k₀) -
             linePoly u₀ (starVec k₀ v) M_lin * linePoly u₀ (starVec k₀ v) (paDvdFaceG 2 CB q₁ q₂ c k₀))) *
            linePoly u₀ (starVec k₀ v) (Lpoly k₂)).coeff 5 =
            ((∏ j ∈ Finset.univ.erase k₀, eval u₀ (paFace a j)) * eval (starVec k₀ v) (paFace a k₀)) *
            (q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
              (fun m ↦ c * starSign q₁ q₂ m * v m) -
             (∑ m : Fin 4, (cm m * (c * starSign q₁ q₂ m)) * v m) *
              b2Eval p₁' p₂' (fun m ↦ c * starSign q₁ q₂ m * v m)) *
            eval (starVec k₀ v) (Lpoly k₂) := by
          have h1 : (linePoly u₀ (starVec k₀ v) P_pa *
              (linePoly u₀ (starVec k₀ v) (paDvdFaceG 3 CQ q₁ q₂ c k₀) -
               linePoly u₀ (starVec k₀ v) M_lin * linePoly u₀ (starVec k₀ v) (paDvdFaceG 2 CB q₁ q₂ c k₀))).natDegree ≤ 4 :=
            le_trans Polynomial.natDegree_mul_le (by have := hdeg_P; have := hdeg_diff k₀; simp only [map_sub, map_mul] at this; omega)
          have hc3_prod : (linePoly u₀ (starVec k₀ v) M_lin * linePoly u₀ (starVec k₀ v) (paDvdFaceG 2 CB q₁ q₂ c k₀)).coeff 3 =
              (linePoly u₀ (starVec k₀ v) M_lin).coeff 1 * (linePoly u₀ (starVec k₀ v) (paDvdFaceG 2 CB q₁ q₂ c k₀)).coeff 2 :=
            hmul_top _ _ 1 2 (hM_line u₀ v).1 (hline_G_deg 2 CB k₀ u₀ v)
          have hc4_prod : (linePoly u₀ (starVec k₀ v) P_pa *
              (linePoly u₀ (starVec k₀ v) (paDvdFaceG 3 CQ q₁ q₂ c k₀) -
               linePoly u₀ (starVec k₀ v) M_lin * linePoly u₀ (starVec k₀ v) (paDvdFaceG 2 CB q₁ q₂ c k₀))).coeff 4 =
              (linePoly u₀ (starVec k₀ v) P_pa).coeff 1 *
              (linePoly u₀ (starVec k₀ v) (paDvdFaceG 3 CQ q₁ q₂ c k₀) -
               linePoly u₀ (starVec k₀ v) M_lin * linePoly u₀ (starVec k₀ v) (paDvdFaceG 2 CB q₁ q₂ c k₀)).coeff 3 :=
            hmul_top _ _ 1 3 hdeg_P (by simpa only [map_sub, map_mul] using hdeg_diff k₀)
          have hc5_prod : ((linePoly u₀ (starVec k₀ v) P_pa *
              (linePoly u₀ (starVec k₀ v) (paDvdFaceG 3 CQ q₁ q₂ c k₀) -
               linePoly u₀ (starVec k₀ v) M_lin * linePoly u₀ (starVec k₀ v) (paDvdFaceG 2 CB q₁ q₂ c k₀))) *
              linePoly u₀ (starVec k₀ v) (Lpoly k₂)).coeff 5 =
              (linePoly u₀ (starVec k₀ v) P_pa *
                (linePoly u₀ (starVec k₀ v) (paDvdFaceG 3 CQ q₁ q₂ c k₀) -
                 linePoly u₀ (starVec k₀ v) M_lin * linePoly u₀ (starVec k₀ v) (paDvdFaceG 2 CB q₁ q₂ c k₀))).coeff 4 *
              (linePoly u₀ (starVec k₀ v) (Lpoly k₂)).coeff 1 :=
            hmul_top _ _ 4 1 h1 (hdeg_Lk k₂)
          rw [hc5_prod, hc4_prod, Polynomial.coeff_sub, hc3_prod]
          rw [(linePoly_starVec_paDvdFaceG_natDegree_le_and_coeff hlt c 3 CQ u₀ v).2, hQ3_sum v,
            (linePoly_starVec_paDvdFaceG_natDegree_le_and_coeff hlt c 2 CB u₀ v).2, hB2_sum v,
            (hM_line u₀ v).2, hline_Ppa, hline_Lk]
          rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_C,
            Polynomial.coeff_C_mul, Polynomial.coeff_X,
            Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X]
          simp
        rw [hc5] at hcr
        have hfac'' : (∏ j ∈ Finset.univ.erase k₀, eval u₀ (paFace a j)) *
            (eval (starVec k₀ v) (paFace a k₀) *
              (q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
                (fun m ↦ c * starSign q₁ q₂ m * v m) -
               (∑ m : Fin 4, (cm m * (c * starSign q₁ q₂ m)) * v m) *
                b2Eval p₁' p₂' (fun m ↦ c * starSign q₁ q₂ m * v m)) *
              eval (starVec k₀ v) (Lpoly k₂)) = 0 := by linear_combination hcr
        exact (mul_eq_zero.mp hfac'').resolve_left hP_er_ne
      -- Lift `hprod_zero` to `MvPolynomial (Fin 4) K` and cancel the two nonzero linear factors!
      let P_pa4 : MvPolynomial (Fin 4) K := aeval (starSub k₀) (paFace a k₀)
      let P_L4 : MvPolynomial (Fin 4) K := aeval (starSub k₀) (Lpoly k₂)
      let P_diff4 : MvPolynomial (Fin 4) K :=
        q3EvalMv (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
          (fun m ↦ MvPolynomial.C (c * starSign q₁ q₂ m) * X m) -
        (∑ m : Fin 4, MvPolynomial.C (cm m * (c * starSign q₁ q₂ m)) * X m) *
          b2EvalMv p₁' p₂' (fun m ↦ MvPolynomial.C (c * starSign q₁ q₂ m) * X m)
      have hev_star (F : MvPolynomial Edge5 K) (v : Fin 4 → K) :
          eval v (aeval (starSub k₀) F) = eval (starVec k₀ v) F := by
        rw [eval_aeval_eq]; congr 2; funext e
        unfold starSub starVec; split_ifs <;> simp
      have hP_pa4_ne : P_pa4 ≠ 0 := by
        obtain ⟨m₀, hm₀⟩ := ha_ne
        intro h0
        have hev := congrArg (MvPolynomial.eval (fun m : Fin 4 ↦ if m = m₀ then (1 : K) else 0)) h0
        rw [map_zero, hev_star] at hev
        simp only [paFace, map_sum, map_mul, eval_C, eval_X, starVec_edge5Of] at hev
        simp [Finset.sum_ite_eq'] at hev
        exact hm₀ hev
      have hP_L4_ne : P_L4 ≠ 0 := by
        intro h0
        have hev := congrArg (MvPolynomial.eval v₀) h0
        rw [map_zero, hev_star] at hev; exact hv₀ hev
      have hdiff_ev (v : Fin 4 → K) : eval v P_diff4 =
          q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
            (fun m ↦ c * starSign q₁ q₂ m * v m) -
          (∑ m : Fin 4, (cm m * (c * starSign q₁ q₂ m)) * v m) *
            b2Eval p₁' p₂' (fun m ↦ c * starSign q₁ q₂ m * v m) := by
        simp only [P_diff4, q3EvalMv, b2EvalMv, q3Eval, b2Eval, map_sub, map_add, map_mul, map_sum, eval_C, eval_X]
        ring
      have hmul4 : P_pa4 * P_diff4 * P_L4 = 0 := by
        apply MvPolynomial.funext; intro v; rw [map_zero, map_mul, map_mul, hev_star, hev_star, hdiff_ev v]
        exact hprod_zero v
      have hdiff0 : P_diff4 = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hmul4).resolve_right hP_L4_ne)).resolve_left hP_pa4_ne
      intro v
      have hev := congrArg (MvPolynomial.eval v) hdiff0
      rw [map_zero, hdiff_ev v] at hev
      exact sub_eq_zero.mp hev
    · -- **Case B**: `∀ k₂ v, eval (starVec k₀ v) (Lpoly k₂) = 0`!
      push Not at hstarL
      obtain ⟨s₀, hs₀⟩ := hBw2
      obtain ⟨k₁, _, hnot_e0⟩ := exists_face_avoiding_faceW2Edge k₀ s₀
      let e₀ := faceW2Edge k₀ s₀
      let restL : MvPolynomial Edge5 K :=
        ∑ s ∈ Finset.univ.erase s₀, MvPolynomial.C (CB {s} ∅) * X (faceW2Edge k₀ s)
      let sub : Edge5 → MvPolynomial Edge5 K := fun e ↦
        if e = e₀ then MvPolynomial.C (-(CB {s₀} ∅)⁻¹) * restL else X e
      have hsub_L0 : aeval sub (Lpoly k₀) = 0 := by
        have hsplit : Lpoly k₀ = MvPolynomial.C (CB {s₀} ∅) * X e₀ + restL := by
          simp only [Lpoly, restL, e₀, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ s₀)]
        rw [hsplit, map_add, map_mul, aeval_C, algebraMap_eq, aeval_X]
        have hrest : aeval sub restL = restL := by
          simp only [restL, map_sum, map_mul, aeval_C, algebraMap_eq, aeval_X]
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hne : faceW2Edge k₀ s ≠ e₀ := fun h ↦ (Finset.mem_erase.mp hs).1 (faceW2Edge_injective k₀ h)
          simp [sub, hne]
        rw [hrest]; simp only [sub, ↓reduceIte, ← mul_assoc, ← map_mul]
        rw [mul_neg, mul_inv_cancel₀ hs₀, map_neg, map_one]; ring
      have hsub_L1_ne : aeval sub (Lpoly k₁) ≠ 0 := by
        have heq : aeval sub (Lpoly k₁) = Lpoly k₁ := by
          simp only [Lpoly, map_sum, map_mul, aeval_C, algebraMap_eq, aeval_X]
          exact Finset.sum_congr rfl fun s _ ↦ by simp [sub, e₀, hnot_e0 s]
        rw [heq]; intro h0
        have hev := congrArg (MvPolynomial.eval (fun e ↦ if e = faceW2Edge k₁ s₀ then (1 : K) else 0)) h0
        simp only [Lpoly, map_sum, map_mul, eval_C, eval_X, map_zero, mul_ite, mul_one, mul_zero] at hev
        have hinj : ∀ s : Fin 6, faceW2Edge k₁ s = faceW2Edge k₁ s₀ ↔ s = s₀ := fun s ↦
          ⟨fun h ↦ faceW2Edge_injective k₁ h, fun h ↦ h ▸ rfl⟩
        simp only [hinj, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hev; exact hs₀ hev
      have hU_ne : (∏ j ∈ Finset.univ.erase k₀, paFace a j : MvPolynomial Edge5 K) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ paFace_ne_zero ha_ne j
      have hmul_top (p q : Polynomial K) (dp dq : ℕ) (hp : p.natDegree ≤ dp) (hq : q.natDegree ≤ dq) :
          (p * q).coeff (dp + dq) = p.coeff dp * q.coeff dq := by
        rw [Polynomial.coeff_mul, Finset.sum_eq_single (dp, dq)]
        · intro x hx hne; rw [Finset.mem_antidiagonal] at hx
          by_cases h1 : dp < x.1
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h1), zero_mul]
          · have h2 : dq < x.2 := by
              by_contra hle; exact hne (Prod.ext (by omega) (by omega))
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h2), mul_zero]
        · intro h; exact absurd (Finset.mem_antidiagonal.mpr (rfl : dp + dq = dp + dq)) h
      have hline_Lk_const (k : Fin 5) (u₀ : Edge5 → K) (v : Fin 4 → K) :
          linePoly u₀ (starVec k₀ v) (Lpoly k) = Polynomial.C (eval u₀ (Lpoly k)) := by
        rw [hline_Lk, hstarL k v, map_zero, zero_mul, add_zero]
      have hdeg_P (u₀ : Edge5 → K) (v : Fin 4 → K) : (linePoly u₀ (starVec k₀ v) P_pa).natDegree ≤ 1 := by
        rw [hline_Ppa]
        exact le_trans (Polynomial.natDegree_C_mul_le _ _)
          (le_trans (Polynomial.natDegree_add_le _ _) (max_le (by simp) (le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp))))
      have hdeg_diff (k : Fin 5) (u₀ : Edge5 → K) (v : Fin 4 → K) :
          (linePoly u₀ (starVec k₀ v) (paDvdFaceG 3 CQ q₁ q₂ c k - M_lin * paDvdFaceG 2 CB q₁ q₂ c k)).natDegree ≤ 3 := by
        rw [map_sub, map_mul]
        refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le (hline_G_deg 3 CQ k u₀ v) ?_)
        refine le_trans Polynomial.natDegree_mul_le ?_
        have h1 : (linePoly u₀ (starVec k₀ v) M_lin).natDegree ≤ 1 := (hM_line u₀ v).1
        have h2 := hline_G_deg 2 CB k u₀ v; omega
      have hdiff_c3_const (k : Fin 5) (u₀ : Edge5 → K) (v : Fin 4 → K) :
          (linePoly u₀ (starVec k₀ v) (paDvdFaceG 3 CQ q₁ q₂ c k - M_lin * paDvdFaceG 2 CB q₁ q₂ c k)).coeff 3 =
          eval (starVec k₀ v) (paDvdFaceG 3 CQ q₁ q₂ c k - M_lin * paDvdFaceG 2 CB q₁ q₂ c k) := by
        have hL0_hom : (Lpoly k₀).IsHomogeneous 1 :=
          MvPolynomial.IsHomogeneous.sum _ _ _ fun s _ ↦ by
            simpa using (MvPolynomial.isHomogeneous_C Edge5 (CB {s} ∅)).mul (MvPolynomial.isHomogeneous_X K _)
        have hL0_ne : Lpoly k₀ ≠ 0 := by
          intro h0
          have hev := congrArg (MvPolynomial.eval (fun e ↦ if e = faceW2Edge k₀ s₀ then (1 : K) else 0)) h0
          simp only [Lpoly, map_sum, map_mul, eval_C, eval_X, map_zero, mul_ite, mul_one, mul_zero] at hev
          have hinj : ∀ s : Fin 6, faceW2Edge k₀ s = faceW2Edge k₀ s₀ ↔ s = s₀ := fun s ↦
            ⟨fun h ↦ faceW2Edge_injective k₀ h, fun h ↦ h ▸ rfl⟩
          simp only [hinj, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hev; exact hs₀ hev
        have hM1 : M_lin.IsHomogeneous 1 :=
          isHomogeneous_left_of_mul (k := 1) (m := 1) hL0_ne hL0_hom
            ((hQk_fac k₀) ▸ paDvdFaceG_isHomogeneous 2 CQ q₁ q₂ c k₀)
        have hhom3 : (paDvdFaceG 3 CQ q₁ q₂ c k - M_lin * paDvdFaceG 2 CB q₁ q₂ c k).IsHomogeneous 3 :=
          (paDvdFaceG_isHomogeneous 3 CQ q₁ q₂ c k).sub
            (by simpa using hM1.mul (paDvdFaceG_isHomogeneous 2 CB q₁ q₂ c k))
        exact linePoly_coeff_of_isHomogeneous u₀ (starVec k₀ v) _ 3 hhom3
      have hpoly_u0 (v : Fin 4 → K) :
          let cL := eval (starVec k₀ v) (paFace a k₀) *
            (q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
              (fun m ↦ c * starSign q₁ q₂ m * v m) -
             (∑ m : Fin 4, (cm m * (c * starSign q₁ q₂ m)) * v m) *
              b2Eval p₁' p₂' (fun m ↦ c * starSign q₁ q₂ m * v m))
          let cR := eval (starVec k₀ v) (paFace a k₀) *
            eval (starVec k₀ v) (paDvdFaceG 3 CQ q₁ q₂ c k₁ - M_lin * paDvdFaceG 2 CB q₁ q₂ c k₁)
          MvPolynomial.C cL * Lpoly k₁ = MvPolynomial.C cR * Lpoly k₀ := by
        intro cL cR
        let D4 : MvPolynomial Edge5 K := MvPolynomial.C cL * Lpoly k₁ - MvPolynomial.C cR * Lpoly k₀
        suffices hD4 : D4 = 0 from sub_eq_zero.mp hD4
        have hmul_u : (∏ j ∈ Finset.univ.erase k₀, paFace a j) * D4 = 0 := by
          apply MvPolynomial.funext; intro u₀; rw [map_mul, map_zero]
          have hcr := congrArg (fun p ↦ (linePoly u₀ (starVec k₀ v) p).coeff 4) (hnext_poly k₀ k₁)
          have hLR_deg (k k' : Fin 5) :
              (linePoly u₀ (starVec k₀ v) (Lpoly k * R_qA k * Lpoly k')).coeff 4 = 0 := by
            apply Polynomial.coeff_eq_zero_of_natDegree_lt
            simp only [map_mul, hline_Lk_const]
            exact lt_of_le_of_lt (Polynomial.natDegree_mul_C_le _ _)
              (lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by have := hline_RqA_deg k u₀ v; omega))
          simp only [map_mul, map_sub, sub_mul, Polynomial.coeff_sub] at hcr
          rw [show (linePoly u₀ (starVec k₀ v) (Lpoly k₀) * linePoly u₀ (starVec k₀ v) (R_qA k₀) *
              linePoly u₀ (starVec k₀ v) (Lpoly k₁)).coeff 4 = 0 by simpa only [map_mul] using hLR_deg k₀ k₁,
            show (linePoly u₀ (starVec k₀ v) (Lpoly k₁) * linePoly u₀ (starVec k₀ v) (R_qA k₁) *
              linePoly u₀ (starVec k₀ v) (Lpoly k₀)).coeff 4 = 0 by simpa only [map_mul] using hLR_deg k₁ k₀,
            sub_zero, sub_zero] at hcr
          rw [hline_Lk_const k₁, hline_Lk_const k₀, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C,
            show (4 : ℕ) = 1 + 3 by rfl,
            hmul_top _ _ 1 3 (hdeg_P u₀ v) (by simpa only [map_sub, map_mul] using hdeg_diff k₀ u₀ v),
            hmul_top _ _ 1 3 (hdeg_P u₀ v) (by simpa only [map_sub, map_mul] using hdeg_diff k₁ u₀ v)] at hcr
          have hc3_k0 : (linePoly u₀ (starVec k₀ v) (paDvdFaceG 3 CQ q₁ q₂ c k₀) -
              linePoly u₀ (starVec k₀ v) M_lin * linePoly u₀ (starVec k₀ v) (paDvdFaceG 2 CB q₁ q₂ c k₀)).coeff 3 =
              q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
                (fun m ↦ c * starSign q₁ q₂ m * v m) -
              (∑ m : Fin 4, (cm m * (c * starSign q₁ q₂ m)) * v m) *
                b2Eval p₁' p₂' (fun m ↦ c * starSign q₁ q₂ m * v m) := by
            have hc3_prod : (linePoly u₀ (starVec k₀ v) M_lin * linePoly u₀ (starVec k₀ v) (paDvdFaceG 2 CB q₁ q₂ c k₀)).coeff 3 =
                (linePoly u₀ (starVec k₀ v) M_lin).coeff 1 * (linePoly u₀ (starVec k₀ v) (paDvdFaceG 2 CB q₁ q₂ c k₀)).coeff 2 :=
              hmul_top _ _ 1 2 (hM_line u₀ v).1 (hline_G_deg 2 CB k₀ u₀ v)
            rw [Polynomial.coeff_sub, hc3_prod,
              (linePoly_starVec_paDvdFaceG_natDegree_le_and_coeff hlt c 3 CQ u₀ v).2, hQ3_sum v,
              (linePoly_starVec_paDvdFaceG_natDegree_le_and_coeff hlt c 2 CB u₀ v).2, hB2_sum v,
              (hM_line u₀ v).2]
          have hc3_k1 := hdiff_c3_const k₁ u₀ v
          simp only [map_sub, map_mul] at hc3_k1
          rw [hc3_k0, hc3_k1, hline_Ppa] at hcr
          simp only [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_X,
            mul_one, zero_add, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte] at hcr
          simp only [D4, map_sub, map_mul, eval_C, map_prod, cL, cR]
          linear_combination hcr
        exact (mul_eq_zero.mp hmul_u).resolve_left hU_ne
      -- Apply `aeval sub` to `hpoly_u0 v`: `Lpoly k₀ ↦ 0` and `Lpoly k₁ ≠ 0` ⇒ `cL = 0`!
      have hcL0 (v : Fin 4 → K) :
          eval (starVec k₀ v) (paFace a k₀) *
            (q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
              (fun m ↦ c * starSign q₁ q₂ m * v m) -
             (∑ m : Fin 4, (cm m * (c * starSign q₁ q₂ m)) * v m) *
              b2Eval p₁' p₂' (fun m ↦ c * starSign q₁ q₂ m * v m)) = 0 := by
        have h := congrArg (aeval sub) (hpoly_u0 v)
        simp only [map_mul, aeval_C, algebraMap_eq, hsub_L0, mul_zero] at h
        have hC0 := (mul_eq_zero.mp h).resolve_right hsub_L1_ne
        exact MvPolynomial.C_injective Edge5 K (by simpa using hC0)
      -- Cancel `eval (starVec k₀ v) (paFace a k₀)` in `MvPolynomial (Fin 4) K`!
      let P_pa4 : MvPolynomial (Fin 4) K := aeval (starSub k₀) (paFace a k₀)
      let P_diff4 : MvPolynomial (Fin 4) K :=
        q3EvalMv (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
          (fun m ↦ MvPolynomial.C (c * starSign q₁ q₂ m) * X m) -
        (∑ m : Fin 4, MvPolynomial.C (cm m * (c * starSign q₁ q₂ m)) * X m) *
          b2EvalMv p₁' p₂' (fun m ↦ MvPolynomial.C (c * starSign q₁ q₂ m) * X m)
      have hev_star (F : MvPolynomial Edge5 K) (v : Fin 4 → K) :
          eval v (aeval (starSub k₀) F) = eval (starVec k₀ v) F := by
        rw [eval_aeval_eq]; congr 2; funext e; unfold starSub starVec; split_ifs <;> simp
      have hP_pa4_ne : P_pa4 ≠ 0 := by
        obtain ⟨m₀, hm₀⟩ := ha_ne; intro h0
        have hev := congrArg (MvPolynomial.eval (fun m : Fin 4 ↦ if m = m₀ then (1 : K) else 0)) h0
        rw [map_zero, hev_star] at hev
        simp only [paFace, map_sum, map_mul, eval_C, eval_X, starVec_edge5Of] at hev
        simp [Finset.sum_ite_eq'] at hev; exact hm₀ hev
      have hdiff_ev (v : Fin 4 → K) : eval v P_diff4 =
          q3Eval (CQ ∅ {0, 1, 2}) (CQ ∅ {0, 1, 3}) (CQ ∅ {0, 2, 3}) (CQ ∅ {1, 2, 3})
            (fun m ↦ c * starSign q₁ q₂ m * v m) -
          (∑ m : Fin 4, (cm m * (c * starSign q₁ q₂ m)) * v m) *
            b2Eval p₁' p₂' (fun m ↦ c * starSign q₁ q₂ m * v m) := by
        simp only [P_diff4, q3EvalMv, b2EvalMv, q3Eval, b2Eval, map_sub, map_add, map_mul, map_sum, eval_C, eval_X]
        ring
      have hmul4 : P_pa4 * P_diff4 = 0 := by
        apply MvPolynomial.funext; intro v; rw [map_zero, map_mul, hev_star, hdiff_ev v]
        exact hcL0 v
      have hdiff0 := (mul_eq_zero.mp hmul4).resolve_left hP_pa4_ne
      intro v
      have hev := congrArg (MvPolynomial.eval v) hdiff0
      rw [map_zero, hdiff_ev v] at hev
      exact sub_eq_zero.mp hev
  -- Step 4: Finish in ONE line via `paDvd_multiaffine_Q333_kill`!
  obtain ⟨ht0, ht1, ht2, ht3⟩ := paDvd_multiaffine_Q333_kill hp'
    (sgn := fun m ↦ c * starSign q₁ q₂ m) (fun m ↦ mul_ne_zero hc (starSign_ne_zero q₁ q₂ m))
    (γ := fun m ↦ cm m * (c * starSign q₁ q₂ m)) hQ3_eq_B2
  intro M hM
  have hMcases : M = {0, 1, 2} ∨ M = {0, 1, 3} ∨ M = {0, 2, 3} ∨ M = {1, 2, 3} := by
    revert M hM; decide
  rcases hMcases with rfl | rfl | rfl | rfl
  · exact ht0
  · exact ht1
  · exact ht2
  · exact ht3

end PaDvdKillersPart1

end IntegrableSystems.BHCC.GlobalO1LevelIdeal
