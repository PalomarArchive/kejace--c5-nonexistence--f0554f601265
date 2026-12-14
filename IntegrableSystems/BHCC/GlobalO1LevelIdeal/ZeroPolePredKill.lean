module

public import IntegrableSystems.BHCC.GlobalO1LevelIdeal.ZeroPolePaDvdB2

/-!
# Perturbation Killers for `IsPRedNorm` & `IsPRedRemNorm` (`(0, 1)` & `(2, 3)` via `revPoly`)

This module kills the two remaining Branch-2 (`pa ∣ qb`) factorized `B₂` backgrounds from
`ZeroPolePaDvdB2.pa_dvd_B2_dichotomy_of_cross` (`IsPRedNorm` and `IsPRedRemNorm` on `(0, 1)` and `(2, 3)`):

1. **Single-vertex perturbation framework (`singlePerturbInit`, `predKill_t1_eq_on_H`)**:
   Perturbing a single weight-1 or weight-2 initial vertex `v₀` of the 5-cube by `δ = t * ε^r`
   (`r ∈ {1, 2}`) preserves the `ε¹`-order of `z_j(ε)` for all `t`, so `zeroFacePoly` applies
   verbatim and yields the exact denominator-free `t¹`-coefficient identity on `{H = 0}`:
   `eval u (B1 k₀) * eval u (Q0 k) = eval u (B1 k) * eval u (Q0 k₀)`.
2. **`pa_dvd_B2_no_P_red_rem_01`**:
   Kills `IsPRedRemNorm 0 1` in ONE single perturbation `v₀ = (1, 4)` on `(k₀ = 0, k = 3)`:
   `r = 2` kills `bw_3 ≡ 0`, and `r = 1` kills `∂_{w_3} ∂_{z_2} B ≡ 0`, contradicting
   `CB {3} {2} = -lam * c ≠ 0` at `x₃ = 0`!
3. **`pa_dvd_B2_no_P_red_01`**:
   Kills `IsPRedNorm 0 1` in 5 clean steps:
   - Step 1 (`r = 2`, `v₀ ∈ {{2}, {4}, {0}}` + layer sum): `bv_m ≡ 0` for all `m : Fin 4`;
   - Step 2 (`r = 2`, `v₀ ∈ {(1,4), (1,2), (0,4), (0,2), (3,4)}` + layer sum): `bw_s ≡ 0` for all `s : Fin 6`;
   - Step 3 (`r = 1`, `v₀ = (1,2)` on `k = 3`): kills `w₂` shift identically;
   - Step 4 (`r = 1`, `v₀ = (1,2)` on `k = 1`, 2-probe difference `e₂` vs `e₂ + e₅`):
     `a 2 * zeroTopCoeff (pderiv (lagW1 1) P) x₁ x₂ x₃ ∅ {2} = lam * d_{w_5, 2}`;
   - Step 5 (`r = 1`, `v₀ ∈ {{2}, {4}, {1}}` + layer sum): `d_{v_m, 2} ≡ 0` for all `m : Fin 4`,
     forcing `d_{w_5, 2} ≡ 0` and contradicting `CB {5} {2} = -lam * c ≠ 0` at `x₃ = 0`!
4. **`revPoly` coordinate-reversal transfer (`pa_dvd_B2_no_P_red_23`, `pa_dvd_B2_no_P_red_rem_23`)**:
   Reversing the 4 cube coordinates (`revV4 v i := v (Fin.rev i)`) preserves `IsMultiAffine`,
   `layerPoly = 0`, `crossPoly4 = 0`, and maps `(2, 3), c` + `IsPRedNorm 2 3` / `IsPRedRemNorm 2 3`
   EXACTLY to `(0, 1), -c` + `IsPRedNorm 0 1` / `IsPRedRemNorm 0 1`!
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelIdeal

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg

/-! ## Section 1: Vertex Combinatorics, `diagShiftPolyMv`, and `singlePerturbInit` -/

section SinglePerturbSetup

variable {K : Type*} [Field K]

/-- Weight-1 vertex `lagW1 m` of the 4-cube (with `true` solely at coordinate `m`). -/
def lagW1 (m : Fin 4) : Vertex 4 := fun i ↦ decide (i = m)

theorem weight_lagW1 (m : Fin 4) : Cube.weight (lagW1 m) = 1 := by revert m; decide

/-- Weight-1 initial vertex `{p}` of the 5-cube. -/
def w1Init5 (p : Fin 5) : InitialVertex 4 :=
  ⟨fun i ↦ decide (i = p), by revert p; decide⟩

/-- Weight-2 initial vertex `{p, q}` (`p < q`) of the 5-cube. -/
def w2Init5 (p q : Fin 5) (hpq : p < q) : InitialVertex 4 :=
  ⟨fun i ↦ decide (i = p ∨ i = q), by revert p q hpq; decide⟩

/-- Projection of `v₀ : InitialVertex 4` onto the 4-cube face `j : Fin 5`. -/
def faceProj4 (v₀ : InitialVertex 4) (j : Fin 5) : Vertex 4 :=
  fun m ↦ v₀.1 (j.succAbove m)

theorem insertNth_faceProj4_of_false {v₀ : InitialVertex 4} {j : Fin 5} (h : v₀.1 j = false) :
    Fin.insertNth j false (faceProj4 v₀ j) = v₀.1 := by
  funext i
  by_cases hi : i = j
  · subst hi; simp [h]
  · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hi
    simp [faceProj4]

theorem insertNth_faceProj4_of_true {v₀ : InitialVertex 4} {j : Fin 5} (h : v₀.1 j = true) :
    Fin.insertNth j true (faceProj4 v₀ j) = v₀.1 := by
  funext i
  by_cases hi : i = j
  · subst hi; simp [h]
  · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hi
    simp [faceProj4]

theorem weight_faceProj4_of_false {v₀ : InitialVertex 4} {j : Fin 5} (h : v₀.1 j = false) :
    Cube.weight (faceProj4 v₀ j) = Cube.weight v₀.1 := by
  have hi := insertNth_faceProj4_of_false h
  have hw : ∀ (k : Fin 5) (v : Vertex 4), Cube.weight (Fin.insertNth k false v) = Cube.weight v := by
    decide
  rw [← hi, hw]

theorem weight_faceProj4_of_true {v₀ : InitialVertex 4} {j : Fin 5} (h : v₀.1 j = true) :
    Cube.weight (faceProj4 v₀ j) + 1 = Cube.weight v₀.1 := by
  have hi := insertNth_faceProj4_of_true h
  have hw : ∀ (k : Fin 5) (v : Vertex 4), Cube.weight (Fin.insertNth k true v) = Cube.weight v + 1 := by
    decide
  rw [← hi, hw]

/-- Single-vertex perturbation of `w3PerturbInit x₀ x₁ x₂ x₃ u ε` by `+ δ` at `v₀`. -/
def singlePerturbInit (x₀ x₁ x₂ x₃ : K) (u : Edge5 → K) (v₀ : InitialVertex 4) (δ ε : K) :
    InitialVertex 4 → K :=
  Function.update (w3PerturbInit x₀ x₁ x₂ x₃ u ε) v₀ (w3PerturbInit x₀ x₁ x₂ x₃ u ε v₀ + δ)

/-- Exact polynomial in `ε` over `MvPolynomial Edge5 K` representing
`eval (fun m ↦ x₃ + ε * u (edge5Of j m)) F` for any multiaffine `F ∈ MvPolynomial (Fin 4) K`! -/
noncomputable def diagShiftPolyMv (F : MvPolynomial (Fin 4) K) (x₃ : K) (j : Fin 5) :
    Polynomial (MvPolynomial Edge5 K) :=
  ∑ S : Finset (Fin 4),
    Polynomial.C (MvPolynomial.C (F.coeff (sqExp4 S))) *
      ∏ m ∈ S, (Polynomial.C (MvPolynomial.C x₃) + Polynomial.C (X (edge5Of j m)) * Polynomial.X)

theorem eval_map_diagShiftPolyMv {F : MvPolynomial (Fin 4) K}
    (hMA : ∀ m : Fin 4, F.degreeOf m ≤ 1) (x₃ : K) (j : Fin 5) (u : Edge5 → K) (ε : K) :
    ((diagShiftPolyMv F x₃ j).map (MvPolynomial.eval u)).eval ε =
      eval (fun m ↦ x₃ + ε * u (edge5Of j m)) F := by
  conv_rhs => rw [eq_sum_sqExp4_of_multiaffine hMA]
  simp only [diagShiftPolyMv, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_prod,
    Polynomial.map_add, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_C,
    Polynomial.eval_X, MvPolynomial.eval_C, eval_X, map_sum, map_mul, map_prod]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 1; refine Finset.prod_congr rfl fun m _ ↦ by ring

private theorem poly_coeff_mul_one {R : Type*} [Semiring R] (p q : Polynomial R) :
    (p * q).coeff 1 = p.coeff 0 * q.coeff 1 + p.coeff 1 * q.coeff 0 := by
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ]; simp

theorem pderiv_comm' {R σ : Type*} [CommSemiring R] [DecidableEq σ]
    (i j : σ) (P : MvPolynomial σ R) : pderiv i (pderiv j P) = pderiv j (pderiv i P) := by
  ext d; simp only [MvPolynomial.coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply]
  by_cases h : i = j
  · subst h; rfl
  · have h1 : d + Finsupp.single j 1 + Finsupp.single i 1 = d + Finsupp.single i 1 + Finsupp.single j 1 := by
      rw [add_assoc, add_comm (Finsupp.single j 1), ← add_assoc]
    rw [h1]; simp only [h, Ne.symm h, ↓reduceIte, add_zero]; ring

theorem eval_paDvdFaceG_direct {K : Type*} [Field K] (d : ℕ)
    (C : Finset (Fin 6) → Finset (Fin 4) → K) (q₁ q₂ : Fin 4) (c : K) (k : Fin 5) (u : Edge5 → K) :
    MvPolynomial.eval u (paDvdFaceG d C q₁ q₂ c k) =
      faceG d C (fun s ↦ u (faceW2Edge k s)) (fun m ↦ MvPolynomial.eval u (rLin q₁ q₂ c (k.succAbove m))) := by
  unfold paDvdFaceG faceG
  rw [map_sum]; refine Finset.sum_congr rfl fun W _ ↦ ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun M _ ↦ ?_
  split_ifs <;> simp

theorem diagShiftPolyMv_coeff_zero [Infinite K] {F : MvPolynomial (Fin 4) K}
    (hMA : ∀ m : Fin 4, F.degreeOf m ≤ 1) (x₃ : K) (j : Fin 5) :
    (diagShiftPolyMv F x₃ j).coeff 0 = MvPolynomial.C (eval (fun _ ↦ x₃) F) := by
  apply MvPolynomial.funext; intro u
  have h0 := eval_map_diagShiftPolyMv hMA x₃ j u 0
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map] at h0
  simpa using h0

theorem diagShiftPolyMv_coeff_one [Infinite K] {F : MvPolynomial (Fin 4) K}
    (hMA : ∀ m : Fin 4, F.degreeOf m ≤ 1) (x₃ : K) (j : Fin 5) :
    (diagShiftPolyMv F x₃ j).coeff 1 =
      ∑ m : Fin 4, MvPolynomial.C (diagTaylor1Vec x₃ F m) * X (edge5Of j m) := by
  apply MvPolynomial.funext; intro u
  let p1 : Polynomial K := (diagShiftPolyMv F x₃ j).map (MvPolynomial.eval u)
  -- `p1.eval ε = eval (x₃ + ε u_j) F` for all `ε : K`
  -- Compute the derivative at 0 via `F` expanded as squarefree sum:
  have hlin (m : Fin 4) (S : Finset (Fin 4)) :
      (∏ i ∈ S, (Polynomial.C x₃ + Polynomial.C (u (edge5Of j i)) * Polynomial.X : Polynomial K)).coeff 1 =
        ∑ i ∈ S, u (edge5Of j i) * x₃ ^ (S.card - 1) := by
    induction S using Finset.induction_on with
    | empty => simp [Polynomial.coeff_one]
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
        Nat.add_sub_cancel]
      have hc0 : (∏ i ∈ S, (Polynomial.C x₃ + Polynomial.C (u (edge5Of j i)) * Polynomial.X : Polynomial K)).coeff 0 =
          x₃ ^ S.card := by
        rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
        simp [Finset.prod_const]
      rw [poly_coeff_mul_one, ih, hc0]
      simp only [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
      by_cases hS : S.card = 0
      · rw [Finset.card_eq_zero.mp hS]; simp
      · have hpow : x₃ * x₃ ^ (S.card - 1) = x₃ ^ S.card := by
          conv_rhs => rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hS)]
          rw [pow_succ']
        rw [Finset.mul_sum, add_comm]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_assoc, mul_comm x₃, mul_assoc, hpow]
  have hp1_c1 : p1.coeff 1 = ∑ m : Fin 4, diagTaylor1Vec x₃ F m * u (edge5Of j m) := by
    have h1 : p1.coeff 1 =
        ∑ S : Finset (Fin 4), F.coeff (sqExp4 S) * ∑ i ∈ S, u (edge5Of j i) * x₃ ^ (S.card - 1) := by
      simp only [p1, diagShiftPolyMv, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_prod,
        Polynomial.map_add, Polynomial.map_C, Polynomial.map_X,
        eval_C, eval_X, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
      refine Finset.sum_congr rfl fun S _ ↦ by rw [hlin 0 S]
    rw [h1]
    have hpd (m : Fin 4) : diagTaylor1Vec x₃ F m =
        ∑ S : Finset (Fin 4), if m ∈ S then F.coeff (sqExp4 S) * x₃ ^ (S.card - 1) else 0 := by
      unfold diagTaylor1Vec
      conv_lhs => rw [eq_sum_sqExp4_of_multiaffine hMA]
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [pderiv_C_mul]
      by_cases hm : m ∈ S
      · simp only [hm, ↓reduceIte]
        have hsplit : (∏ i ∈ S, (X i : MvPolynomial (Fin 4) K)) =
            X m * ∏ i ∈ S.erase m, X i := (Finset.mul_prod_erase S _ hm).symm
        rw [hsplit, Derivation.leibniz, pderiv_X_self]
        have h0 : pderiv m (∏ i ∈ S.erase m, (X i : MvPolynomial (Fin 4) K)) = 0 := by
          apply pderiv_eq_zero_of_notMem_vars; intro hmem
          obtain ⟨w, hw, hwm⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
          rw [vars_X, Finset.mem_singleton] at hwm
          exact (Finset.mem_erase.mp hw).1 hwm.symm
        simp [h0, Finset.prod_const, Finset.card_erase_of_mem hm]
      · simp only [hm, ↓reduceIte]
        have h0 : pderiv m (∏ i ∈ S, (X i : MvPolynomial (Fin 4) K)) = 0 := by
          apply pderiv_eq_zero_of_notMem_vars; intro hmem
          obtain ⟨w, hw, hwm⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
          rw [vars_X, Finset.mem_singleton] at hwm
          exact hm (hwm ▸ hw)
        rw [h0, mul_zero, map_zero]
    simp_rw [hpd, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hmap : eval u ((diagShiftPolyMv F x₃ j).coeff 1) = p1.coeff 1 := by
    simp [p1, Polynomial.coeff_map]
  rw [hmap, hp1_c1]
  simp [map_sum, map_mul, eval_C, eval_X]

/-- Ring homomorphism evaluating `Polynomial (MvPolynomial Edge5 K)` (outer variable `t`, inner `u`)
at a pair `(u, t)`. -/
noncomputable def evUT (u : Edge5 → K) (t : K) : Polynomial (MvPolynomial Edge5 K) →+* K :=
  (Polynomial.evalRingHom t).comp (Polynomial.mapRingHom (MvPolynomial.eval u))

@[simp] theorem evUT_C (u : Edge5 → K) (t : K) (p : MvPolynomial Edge5 K) :
    evUT u t (Polynomial.C p) = eval u p := by
  simp [evUT]

@[simp] theorem evUT_X (u : Edge5 → K) (t : K) :
    evUT u t Polynomial.X = t := by
  simp [evUT]

/-- Cleared upper-face polynomial in `ε` with coefficients in `Polynomial (MvPolynomial Edge5 K)`
(where the inner `Polynomial` variable is the perturbation parameter `t`). -/
noncomputable def zeroFacePolyUT (R : MvPolynomial (Vertex 4) K) (x₁ x₂ x₃ : K) (k : Fin 5)
    (qA qB : Fin 4 → Polynomial (Polynomial (MvPolynomial Edge5 K))) :
    Polynomial (Polynomial (MvPolynomial Edge5 K)) :=
  ∑ W : Finset (Fin 6), ∑ M : Finset (Fin 4),
    Polynomial.C (Polynomial.C (MvPolynomial.C (zeroTopCoeff R x₁ x₂ x₃ W M))) *
    (∏ s ∈ W, Polynomial.C (Polynomial.C (X (faceW2Edge k s))) * Polynomial.X) *
    (∏ m : Fin 4, if m ∈ M then -qB m else qA m)

private theorem map_evUT_zeroFacePolyUT_term (R : MvPolynomial (Vertex 4) K) (x₁ x₂ x₃ : K) (k : Fin 5)
    (qA qB : Fin 4 → Polynomial (Polynomial (MvPolynomial Edge5 K))) (u : Edge5 → K) (t : K)
    (W : Finset (Fin 6)) (M : Finset (Fin 4)) :
    (Polynomial.C (Polynomial.C (MvPolynomial.C (zeroTopCoeff R x₁ x₂ x₃ W M))) *
      (∏ s ∈ W, Polynomial.C (Polynomial.C (X (faceW2Edge k s))) * Polynomial.X) *
      (∏ m : Fin 4, if m ∈ M then -qB m else qA m)).map (evUT u t) =
    Polynomial.C (zeroTopCoeff R x₁ x₂ x₃ W M) *
      (∏ s ∈ W, Polynomial.C (u (faceW2Edge k s)) * Polynomial.X) *
      (∏ m : Fin 4, if m ∈ M then -((qB m).map (evUT u t)) else (qA m).map (evUT u t)) := by
  have h1 : (Polynomial.C (Polynomial.C (MvPolynomial.C (zeroTopCoeff R x₁ x₂ x₃ W M)))).map (evUT u t) =
      Polynomial.C (zeroTopCoeff R x₁ x₂ x₃ W M) := by
    rw [Polynomial.map_C, evUT_C, eval_C]
  have h2 : (∏ s ∈ W, Polynomial.C (Polynomial.C (X (faceW2Edge k s))) * Polynomial.X).map (evUT u t) =
      ∏ s ∈ W, Polynomial.C (u (faceW2Edge k s)) * Polynomial.X := by
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [Polynomial.map_mul, Polynomial.map_C, evUT_C, eval_X, Polynomial.map_X]
  have h3 : (∏ m : Fin 4, if m ∈ M then -qB m else qA m).map (evUT u t) =
      ∏ m : Fin 4, if m ∈ M then -((qB m).map (evUT u t)) else (qA m).map (evUT u t) := by
    rw [Polynomial.map_prod]
    refine Finset.prod_congr rfl fun m _ ↦ ?_
    by_cases hm : m ∈ M
    · rw [ite_eq_left hm, ite_eq_left hm, Polynomial.map_neg]
    · rw [ite_eq_right hm, ite_eq_right hm]
  rw [Polynomial.map_mul, Polynomial.map_mul, h1, h2, h3]

theorem map_evUT_zeroFacePolyUT (R : MvPolynomial (Vertex 4) K) (x₁ x₂ x₃ : K) (k : Fin 5)
    (qA qB : Fin 4 → Polynomial (Polynomial (MvPolynomial Edge5 K))) (u : Edge5 → K) (t : K) :
    (zeroFacePolyUT R x₁ x₂ x₃ k qA qB).map (evUT u t) =
      zeroFacePoly R x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k s))
        (fun m ↦ (qA m).map (evUT u t)) (fun m ↦ (qB m).map (evUT u t)) := by
  unfold zeroFacePolyUT zeroFacePoly
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  rw [Polynomial.map_sum]
  exact Finset.sum_congr rfl fun M _ ↦ map_evUT_zeroFacePolyUT_term R x₁ x₂ x₃ k qA qB u t W M

/-- Lift a `Polynomial (MvPolynomial Edge5 K)` (in `ε`) into `Polynomial (Polynomial (MvPolynomial Edge5 K))`
(outer `ε`, inner `t`) as `t`-constant. -/
noncomputable def liftEps (p : Polynomial (MvPolynomial Edge5 K)) :
    Polynomial (Polynomial (MvPolynomial Edge5 K)) :=
  p.map Polynomial.C

/-- Lift `t * p(ε)` into `Polynomial (Polynomial (MvPolynomial Edge5 K))`. -/
noncomputable def liftEpsT (p : Polynomial (MvPolynomial Edge5 K)) :
    Polynomial (Polynomial (MvPolynomial Edge5 K)) :=
  Polynomial.C Polynomial.X * p.map Polynomial.C

theorem map_evUT_liftEps (p : Polynomial (MvPolynomial Edge5 K)) (u : Edge5 → K) (t : K) :
    (liftEps p).map (evUT u t) = p.map (MvPolynomial.eval u) := by
  unfold liftEps
  rw [Polynomial.map_map]
  congr 1; apply RingHom.ext; intro q; exact evUT_C u t q

theorem map_evUT_liftEpsT (p : Polynomial (MvPolynomial Edge5 K)) (u : Edge5 → K) (t : K) :
    (liftEpsT p).map (evUT u t) = Polynomial.C t * p.map (MvPolynomial.eval u) := by
  unfold liftEpsT
  rw [Polynomial.map_mul, Polynomial.map_C, evUT_X, Polynomial.map_map]
  congr 2; apply RingHom.ext; intro q; exact evUT_C u t q

/-- Exact `t¹`-coefficient polynomial for a single-vertex perturbation (`r ∈ {1, 2}`)
of a factorized `(0, 1)` `B₂` background `CB` with `(hq, hr)`:
computes the `t¹`-coefficient of `(zeroFacePolyUT P ...).coeff 2` directly in `MvPolynomial Edge5 K`,
WITHOUT rational fractions! -/
noncomputable def b1ShiftPoly01 (a : Fin 4 → K) (c lam : K) (hq hr : Fin 6 → K)
    (α1 β1 : Fin 5 → MvPolynomial Edge5 K) (k : Fin 5) : MvPolynomial Edge5 K :=
  let j0 := k.succAbove 0; let j1 := k.succAbove 1
  let j2 := k.succAbove 2; let j3 := k.succAbove 3
  let pa0 := paFace a j0; let pa1 := paFace a j1
  let pa2 := paFace a j2; let pa3 := paFace a j3
  let r0 := rLin 0 1 c j0; let r1 := rLin 0 1 c j1
  let r2 := rLin 0 1 c j2; let r3 := rLin 0 1 c j3
  let wq := MvPolynomial.C c * ∑ s : Fin 6, MvPolynomial.C (hq s) * X (faceW2Edge k s)
  let wr := MvPolynomial.C c * ∑ s : Fin 6, MvPolynomial.C (hr s) * X (faceW2Edge k s)
  let F1 := r0 - r1 + wq
  let F2 := r2 - r3 + wr
  let d0 := β1 j0 + r0 * α1 j0; let d1 := β1 j1 + r1 * α1 j1
  let d2 := β1 j2 + r2 * α1 j2; let d3 := β1 j3 + r3 * α1 j3
  MvPolynomial.C lam *
    (((-d0 * pa1 + d1 * pa0) + (α1 j0 * pa1 + pa0 * α1 j1) * F1) * (pa2 * pa3 * F2) +
     (pa0 * pa1 * F1) * ((-d2 * pa3 + d3 * pa2) + (α1 j2 * pa3 + pa2 * α1 j3) * F2))

/-- Evaluates `b1ShiftPoly01` when `F1 = 0` or `F2 = 0` (eliminating the `F1 * F2` term!). -/
theorem eval_b1ShiftPoly01_of_F1_zero {a : Fin 4 → K} {c lam : K} {hq hr : Fin 6 → K}
    {α1 β1 : Fin 5 → MvPolynomial Edge5 K} {k : Fin 5} {u : Edge5 → K}
    (hF1 : eval u (rLin 0 1 c (k.succAbove 0) - rLin 0 1 c (k.succAbove 1) +
      MvPolynomial.C c * ∑ s : Fin 6, MvPolynomial.C (hq s) * X (faceW2Edge k s)) = 0) :
    eval u (b1ShiftPoly01 a c lam hq hr α1 β1 k) =
      lam *
        (-(eval u (β1 (k.succAbove 0)) + eval u (rLin 0 1 c (k.succAbove 0)) * eval u (α1 (k.succAbove 0))) *
            eval u (paFace a (k.succAbove 1)) +
          (eval u (β1 (k.succAbove 1)) + eval u (rLin 0 1 c (k.succAbove 1)) * eval u (α1 (k.succAbove 1))) *
            eval u (paFace a (k.succAbove 0))) *
        eval u (paFace a (k.succAbove 2)) * eval u (paFace a (k.succAbove 3)) *
        eval u (rLin 0 1 c (k.succAbove 2) - rLin 0 1 c (k.succAbove 3) +
          MvPolynomial.C c * ∑ s : Fin 6, MvPolynomial.C (hr s) * X (faceW2Edge k s)) := by
  unfold b1ShiftPoly01
  simp only [map_mul, map_add, map_sub, map_neg, eval_C]
  simp only [map_add, map_sub, map_mul, eval_C] at hF1
  rw [hF1]; ring

theorem eval_b1ShiftPoly01_of_F2_zero {a : Fin 4 → K} {c lam : K} {hq hr : Fin 6 → K}
    {α1 β1 : Fin 5 → MvPolynomial Edge5 K} {k : Fin 5} {u : Edge5 → K}
    (hF2 : eval u (rLin 0 1 c (k.succAbove 2) - rLin 0 1 c (k.succAbove 3) +
      MvPolynomial.C c * ∑ s : Fin 6, MvPolynomial.C (hr s) * X (faceW2Edge k s)) = 0) :
    eval u (b1ShiftPoly01 a c lam hq hr α1 β1 k) =
      lam *
        (-(eval u (β1 (k.succAbove 2)) + eval u (rLin 0 1 c (k.succAbove 2)) * eval u (α1 (k.succAbove 2))) *
            eval u (paFace a (k.succAbove 3)) +
          (eval u (β1 (k.succAbove 3)) + eval u (rLin 0 1 c (k.succAbove 3)) * eval u (α1 (k.succAbove 3))) *
            eval u (paFace a (k.succAbove 2))) *
        eval u (paFace a (k.succAbove 0)) * eval u (paFace a (k.succAbove 1)) *
        eval u (rLin 0 1 c (k.succAbove 0) - rLin 0 1 c (k.succAbove 1) +
          MvPolynomial.C c * ∑ s : Fin 6, MvPolynomial.C (hq s) * X (faceW2Edge k s)) := by
  unfold b1ShiftPoly01
  simp only [map_mul, map_add, map_sub, map_neg, eval_C]
  simp only [map_add, map_sub, map_mul, eval_C] at hF2
  rw [hF2]; ring

private theorem eval_update_add_of_degreeOf_le_one {σ : Type*} [DecidableEq σ]
    {P : MvPolynomial σ K} {w : σ} (h : P.degreeOf w ≤ 1) (f : σ → K) (δ : K) :
    eval (Function.update f w (f w + δ)) P = eval f P + δ * eval f (pderiv w P) := by
  have h1 := eval_update_of_degreeOf_le_one h f (f w + δ)
  have h0 := eval_update_of_degreeOf_le_one h f (f w)
  rw [Function.update_eq_self] at h0
  linear_combination h1 - h0

/-- Factorization of `faceG 2 CB u6 z` for any `(0, 1)` factorized `CB` table (`IsPRedNorm 0 1` or `IsPRedRemNorm 0 1`). -/
theorem faceG_two_eq_mul_of_fac01 {CB : Finset (Fin 6) → Finset (Fin 4) → K}
    {lam c : K} {hq hr : Fin 6 → K}
    (h33 : ∀ M : Finset (Fin 4), M.card = 2 → CB ∅ M = lam * pairB33 0 1 M)
    (h23 : ∀ s : Fin 6, CB {s} {2} = lam * c * hq s ∧ CB {s} {3} = -(lam * c * hq s) ∧
      CB {s} {0} = lam * c * hr s ∧ CB {s} {1} = -(lam * c * hr s) ∧ hq s * hr s = 0)
    (h22 : ∀ s t : Fin 6, s < t → CB {s, t} ∅ = lam * c ^ 2 * (hq s * hr t + hq t * hr s))
    (u6 : Fin 6 → K) (z : Fin 4 → K) :
    faceG 2 CB u6 z =
      lam * (z 0 - z 1 + c * ∑ s : Fin 6, hq s * u6 s) *
        (z 2 - z 3 + c * ∑ s : Fin 6, hr s * u6 s) := by
  have hW_list : (Finset.univ : Finset (Finset (Fin 6))).filter (fun W ↦ W.card = 2) =
      ({({0, 1} : Finset (Fin 6)), {0, 2}, {0, 3}, {0, 4}, {0, 5}, {1, 2}, {1, 3}, {1, 4}, {1, 5},
        {2, 3}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}} : Finset (Finset (Fin 6))) := by decide
  have hM_list : (Finset.univ : Finset (Finset (Fin 4))).filter (fun M ↦ M.card = 2) =
      ({({0, 1} : Finset (Fin 4)), {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} : Finset (Finset (Fin 4))) := by decide
  -- Expand `faceG 2 CB u6 z` into (|W|=2, |M|=0) + (|W|=1, |M|=1) + (|W|=0, |M|=2):
  have hexp : faceG 2 CB u6 z =
      (CB {0, 1} ∅ * u6 0 * u6 1 + CB {0, 2} ∅ * u6 0 * u6 2 + CB {0, 3} ∅ * u6 0 * u6 3 +
       CB {0, 4} ∅ * u6 0 * u6 4 + CB {0, 5} ∅ * u6 0 * u6 5 + CB {1, 2} ∅ * u6 1 * u6 2 +
       CB {1, 3} ∅ * u6 1 * u6 3 + CB {1, 4} ∅ * u6 1 * u6 4 + CB {1, 5} ∅ * u6 1 * u6 5 +
       CB {2, 3} ∅ * u6 2 * u6 3 + CB {2, 4} ∅ * u6 2 * u6 4 + CB {2, 5} ∅ * u6 2 * u6 5 +
       CB {3, 4} ∅ * u6 3 * u6 4 + CB {3, 5} ∅ * u6 3 * u6 5 + CB {4, 5} ∅ * u6 4 * u6 5) +
      (∑ s : Fin 6, ∑ m : Fin 4, CB {s} {m} * u6 s * z m) +
      (CB ∅ {0, 1} * z 0 * z 1 + CB ∅ {0, 2} * z 0 * z 2 + CB ∅ {0, 3} * z 0 * z 3 +
       CB ∅ {1, 2} * z 1 * z 2 + CB ∅ {1, 3} * z 1 * z 3 + CB ∅ {2, 3} * z 2 * z 3) := by
    unfold faceG
    have hcard_split (W : Finset (Fin 6)) :
        (∑ M : Finset (Fin 4), if W.card + M.card = 2 then CB W M * (∏ s ∈ W, u6 s) * (∏ m ∈ M, z m) else 0) =
        (if W.card = 2 then CB W ∅ * ∏ s ∈ W, u6 s else 0) +
        (if W.card = 1 then ∑ m : Fin 4, CB W {m} * (∏ s ∈ W, u6 s) * z m else 0) +
        (if W.card = 0 then ∑ M ∈ (Finset.univ : Finset (Finset (Fin 4))).filter (fun M ↦ M.card = 2),
          CB ∅ M * ∏ m ∈ M, z m else 0) := by
      by_cases h2 : W.card = 2
      · simp only [h2, ↓reduceIte, show (2 : ℕ) ≠ 1 by decide, show (2 : ℕ) ≠ 0 by decide, add_zero]
        rw [Finset.sum_eq_single (∅ : Finset (Fin 4))]
        · simp
        · intro M _ hM; rw [ite_eq_right]; intro hc
          exact hM (Finset.card_eq_zero.mp (by omega))
        · intro h; exact absurd (Finset.mem_univ ∅) h
      · by_cases h1 : W.card = 1
        · simp only [h1, show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, zero_add, add_zero]
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun m : Fin 4 ↦ ({m} : Finset (Fin 4))))]
          · rw [Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
            refine Finset.sum_congr rfl fun m _ ↦ by simp
          · intro M _ hnot; rw [ite_eq_right]; intro hc
            obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp (by omega : M.card = 1)
            exact hnot (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩)
        · by_cases h0 : W.card = 0
          · obtain rfl := Finset.card_eq_zero.mp h0
            simp only [Finset.card_empty, show (0 : ℕ) ≠ 2 by decide, show (0 : ℕ) ≠ 1 by decide,
              ↓reduceIte, zero_add, Finset.prod_empty, mul_one]
            rw [Finset.sum_filter]
          · simp only [h2, h1, h0, ↓reduceIte, add_zero]
            refine Finset.sum_eq_zero fun M _ ↦ by rw [ite_eq_right]; omega
    simp_rw [hcard_split, Finset.sum_add_distrib]
    congr 1; congr 1
    · rw [← Finset.sum_filter, hW_list]
      let L : List (Finset (Fin 6)) :=
        [{0, 1}, {0, 2}, {0, 3}, {0, 4}, {0, 5}, {1, 2}, {1, 3}, {1, 4}, {1, 5},
         {2, 3}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}]
      have hnd : L.Nodup := by decide
      have hto : ({({0, 1} : Finset (Fin 6)), {0, 2}, {0, 3}, {0, 4}, {0, 5}, {1, 2}, {1, 3}, {1, 4}, {1, 5},
        {2, 3}, {2, 4}, {2, 5}, {3, 4}, {3, 5}, {4, 5}} : Finset (Finset (Fin 6))) = L.toFinset := by decide
      rw [hto, List.sum_toFinset _ hnd]
      simp [L, mul_assoc, add_assoc]
    · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun s : Fin 6 ↦ ({s} : Finset (Fin 6))))]
      · rw [Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
        refine Finset.sum_congr rfl fun s _ ↦ by simp
      · intro W _ hnot; rw [ite_eq_right]; intro hc
        obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hc
        exact hnot (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩)
    · rw [Finset.sum_eq_single (∅ : Finset (Fin 6))]
      · simp only [Finset.card_empty, ↓reduceIte, hM_list]
        let LM : List (Finset (Fin 4)) := [{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}]
        have hnd : LM.Nodup := by decide
        have hto : ({({0, 1} : Finset (Fin 4)), {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} : Finset (Finset (Fin 4))) =
            LM.toFinset := by decide
        rw [hto, List.sum_toFinset _ hnd]
        simp [LM, mul_assoc, add_assoc]
      · intro W _ hW; rw [ite_eq_right]; intro hc; exact hW (Finset.card_eq_zero.mp hc)
      · intro h; exact absurd (Finset.mem_univ ∅) h
  rw [hexp]
  have hs0 := (h23 0).2.2.2.2; have hs1 := (h23 1).2.2.2.2; have hs2 := (h23 2).2.2.2.2
  have hs3 := (h23 3).2.2.2.2; have hs4 := (h23 4).2.2.2.2; have hs5 := (h23 5).2.2.2.2
  have h33_01 := h33 {0, 1} (by decide); have h33_02 := h33 {0, 2} (by decide)
  have h33_03 := h33 {0, 3} (by decide); have h33_12 := h33 {1, 2} (by decide)
  have h33_13 := h33 {1, 3} (by decide); have h33_23 := h33 {2, 3} (by decide)
  rw [h33_01, h33_02, h33_03, h33_12, h33_13, h33_23,
    h22 0 1 (by decide), h22 0 2 (by decide), h22 0 3 (by decide), h22 0 4 (by decide), h22 0 5 (by decide),
    h22 1 2 (by decide), h22 1 3 (by decide), h22 1 4 (by decide), h22 1 5 (by decide),
    h22 2 3 (by decide), h22 2 4 (by decide), h22 2 5 (by decide),
    h22 3 4 (by decide), h22 3 5 (by decide), h22 4 5 (by decide)]
  simp only [pairB33, remPair, Fin.sum_univ_six, Fin.sum_univ_four,
    (h23 _).1, (h23 _).2.1, (h23 _).2.2.1, (h23 _).2.2.2.1,
    Finset.mem_insert, Finset.mem_singleton]
  simp only [show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide,
    show (1 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) ≠ 2 by decide, show (1 : Fin 4) ≠ 3 by decide,
    show (2 : Fin 4) ≠ 0 by decide, show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 3 by decide,
    show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide,
    or_self, or_false, or_true, and_self, and_false, false_and, ↓reduceIte]
  linear_combination -(lam * c ^ 2 * (u6 0 ^ 2 * hs0 + u6 1 ^ 2 * hs1 + u6 2 ^ 2 * hs2 +
    u6 3 ^ 2 * hs3 + u6 4 ^ 2 * hs4 + u6 5 ^ 2 * hs5))

set_option maxHeartbeats 800000 in
/-- **Master `t¹`-Perturbation Cross-Equation Theorem (`predKill_t1_cross_eq`)**:
For any multiaffine `P` with `crossPoly4 = 0`, `layerPoly P = 0`, `(0, 1)` linear cancellation
`qbPoly4 p₁ p₂ = C (-c) * (X 0 - X 1) * paPoly4 a`, factorized `B₂` (`CB` with `(hq, hr)`),
`Q = pderiv top4V P - C μ * P` vanishing below order `d ≥ 1`, and ANY single weight-1 or weight-2
perturbation `v₀` with `r ∈ {1, 2}` and `v₀.1 k₀ = false`:
for every `u : Edge5 → K` where `paDvdFaceG 2 CB 0 1 c k₀` and `paDvdFaceG 2 CB 0 1 c k` both vanish
(in particular on `{H = 0}`!), the cleared `t¹`-shifts satisfy:
  `eval u (B1 k₀) * eval u (Q0 k) = eval u (B1 k) * eval u (Q0 k₀)`! -/
theorem predKill_t1_cross_eq [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (hL : layerPoly P = 0)
    {x₀ x₁ x₂ x₃ : K}
    (hB_span : topB P x₀ x₁ x₂ =
      MvPolynomial.C ((topB P x₀ x₁ x₂).coeff (sqExp4 {0, 2})) * b1Poly +
      MvPolynomial.C ((topB P x₀ x₁ x₂).coeff (sqExp4 {0, 1})) * b2Poly)
    {c lam μ : K} (hc : c ≠ 0) (hlam : lam ≠ 0)
    (ha_ne : ∃ m : Fin 4, diagTaylor1Vec x₃ (topA P x₀ x₁ x₂) m ≠ 0)
    (hfac : qbPoly4 ((topB P x₀ x₁ x₂).coeff (sqExp4 {0, 2})) ((topB P x₀ x₁ x₂).coeff (sqExp4 {0, 1})) =
      MvPolynomial.C (-c) * (X 0 - X 1) * paPoly4 (diagTaylor1Vec x₃ (topA P x₀ x₁ x₂)))
    (hCB_van : ∀ W M, W.card + M.card < 2 → zeroTopCoeff P x₁ x₂ x₃ W M = 0)
    (hq hr : Fin 6 → K)
    (hCB33 : ∀ M : Finset (Fin 4), M.card = 2 → zeroTopCoeff P x₁ x₂ x₃ ∅ M = lam * pairB33 0 1 M)
    (hCB23 : ∀ s : Fin 6,
      zeroTopCoeff P x₁ x₂ x₃ {s} {2} = lam * c * hq s ∧
      zeroTopCoeff P x₁ x₂ x₃ {s} {3} = -(lam * c * hq s) ∧
      zeroTopCoeff P x₁ x₂ x₃ {s} {0} = lam * c * hr s ∧
      zeroTopCoeff P x₁ x₂ x₃ {s} {1} = -(lam * c * hr s) ∧ hq s * hr s = 0)
    (hCB22 : ∀ s t : Fin 6, s < t →
      zeroTopCoeff P x₁ x₂ x₃ {s, t} ∅ = lam * c ^ 2 * (hq s * hr t + hq t * hr s))
    {d : ℕ} (hd1 : 1 ≤ d)
    (hCQ_van : ∀ W M, W.card + M.card < d → zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) x₁ x₂ x₃ W M = 0)
    (v₀ : InitialVertex 4) (hw1 : 1 ≤ Cube.weight v₀.1) (hw2 : Cube.weight v₀.1 ≤ 2)
    (r : ℕ) (hr12 : r = 1 ∨ r = 2)
    (hr1_low : r = 1 → ∀ j : Fin 5, v₀.1 j = false →
      eval (fun _ ↦ x₃) (topB (pderiv (faceProj4 v₀ j) P) x₀ x₁ x₂) = 0)
    (k₀ k : Fin 5) (hk0_f : v₀.1 k₀ = false)
    (hk0_G2 : paDvdFaceG 2 (zeroTopCoeff P x₁ x₂ x₃) 0 1 c k₀ ≠ 0)
    (hk_up_r1 : v₀.1 k = true → r = 1 → zeroTopCoeff (pderiv (faceProj4 v₀ k) P) x₁ x₂ x₃ ∅ ∅ = 0)
    (hk_up_r2 : v₀.1 k = true → r = 2 → zeroTopCoeff (pderiv (faceProj4 v₀ k) P) x₁ x₂ x₃ ∅ ∅ = 0) :
    let a := diagTaylor1Vec x₃ (topA P x₀ x₁ x₂)
    let Q := pderiv top4V P - MvPolynomial.C μ * P
    let α1 : Fin 5 → MvPolynomial Edge5 K := fun j ↦
      if v₀.1 j = false ∧ r = 1 then
        MvPolynomial.C (eval (fun _ ↦ x₃) (topA (pderiv (faceProj4 v₀ j) P) x₀ x₁ x₂))
      else 0
    let β1 : Fin 5 → MvPolynomial Edge5 K := fun j ↦
      if v₀.1 j = false then
        if r = 2 then MvPolynomial.C (eval (fun _ ↦ x₃) (topB (pderiv (faceProj4 v₀ j) P) x₀ x₁ x₂))
        else ∑ m : Fin 4,
          MvPolynomial.C (diagTaylor1Vec x₃ (topB (pderiv (faceProj4 v₀ j) P) x₀ x₁ x₂) m) * X (edge5Of j m)
      else 0
    let B1 (j : Fin 5) : MvPolynomial Edge5 K :=
      b1ShiftPoly01 a c lam hq hr α1 β1 j +
        if v₀.1 j = true ∧ r = 1 then
          (∏ m : Fin 4, paFace a (j.succAbove m)) *
            paDvdFaceG 1 (zeroTopCoeff (pderiv (faceProj4 v₀ j) P) x₁ x₂ x₃) 0 1 c j
        else 0
    ∀ u : Edge5 → K,
      eval u (paDvdFaceG 2 (zeroTopCoeff P x₁ x₂ x₃) 0 1 c k₀) = 0 →
      eval u (paDvdFaceG 2 (zeroTopCoeff P x₁ x₂ x₃) 0 1 c k) = 0 →
      eval u (B1 k₀) * ((∏ m : Fin 4, eval u (paFace a (k.succAbove m))) *
          eval u (paDvdFaceG d (zeroTopCoeff Q x₁ x₂ x₃) 0 1 c k)) =
      eval u (B1 k) * ((∏ m : Fin 4, eval u (paFace a (k₀.succAbove m))) *
          eval u (paDvdFaceG d (zeroTopCoeff Q x₁ x₂ x₃) 0 1 c k₀)) := by
  have _ := And.intro hc hd1
  classical
  intro a Q α1 β1 B1
  set p₁ := (topB P x₀ x₁ x₂).coeff (sqExp4 {0, 2})
  set p₂ := (topB P x₀ x₁ x₂).coeff (sqExp4 {0, 1})
  set CB := zeroTopCoeff P x₁ x₂ x₃
  set CQ := zeroTopCoeff Q x₁ x₂ x₃
  -- Construct polynomial-valued lower-face `qA_mv, qB_mv` in `Polynomial (Polynomial (MvPolynomial Edge5 K))`!
  let qA0_mv (j : Fin 5) : Polynomial (MvPolynomial Edge5 K) :=
    Polynomial.divX (diagShiftPolyMv (topA P x₀ x₁ x₂) x₃ j)
  let qB0_mv (j : Fin 5) : Polynomial (MvPolynomial Edge5 K) :=
    Polynomial.C (qbFace p₁ p₂ j) * Polynomial.X
  let qA1_mv (j : Fin 5) : Polynomial (MvPolynomial Edge5 K) :=
    if v₀.1 j = false then
      if r = 2 then Polynomial.X * diagShiftPolyMv (topA (pderiv (faceProj4 v₀ j) P) x₀ x₁ x₂) x₃ j
      else diagShiftPolyMv (topA (pderiv (faceProj4 v₀ j) P) x₀ x₁ x₂) x₃ j
    else 0
  let qB1_mv (j : Fin 5) : Polynomial (MvPolynomial Edge5 K) :=
    if v₀.1 j = false then
      if r = 2 then Polynomial.X * diagShiftPolyMv (topB (pderiv (faceProj4 v₀ j) P) x₀ x₁ x₂) x₃ j
      else diagShiftPolyMv (topB (pderiv (faceProj4 v₀ j) P) x₀ x₁ x₂) x₃ j
    else 0
  let qA_mv (j : Fin 5) : Polynomial (Polynomial (MvPolynomial Edge5 K)) :=
    liftEps (qA0_mv j) + liftEpsT (qA1_mv j)
  let qB_mv (j : Fin 5) : Polynomial (Polynomial (MvPolynomial Edge5 K)) :=
    liftEps (qB0_mv j) + liftEpsT (qB1_mv j)
  -- Helper properties of `qA0_mv, qB0_mv, qA1_mv, qB1_mv` evaluated at `(u, t)`:
  have hMA_A : IsMultiAffine (pderiv top4V P) := fun v ↦ (degreeOf_pderiv_le' top4V v P).trans (hMA v)
  have hMA_Q : IsMultiAffine Q := fun v ↦
    le_trans (degreeOf_sub_le v _ _) (max_le (hMA_A v) (le_trans (degreeOf_C_mul_le _ v _) (hMA v)))
  have hMA_pd (w : Vertex 4) : IsMultiAffine (pderiv w P) := fun v ↦ (degreeOf_pderiv_le' w v P).trans (hMA v)
  have hMA_pdQ (w : Vertex 4) : IsMultiAffine (pderiv w Q) := fun v ↦ (degreeOf_pderiv_le' w v Q).trans (hMA_Q v)
  have hqA0_eval (j : Fin 5) (u : Edge5 → K) (ε : K) :
      ε * ((qA0_mv j).map (MvPolynomial.eval u)).eval ε =
        eval (fun m ↦ x₃ + ε * u (edge5Of j m)) (topA P x₀ x₁ x₂) := by
    have h0 : (diagShiftPolyMv (topA P x₀ x₁ x₂) x₃ j).coeff 0 = 0 := by
      rw [diagShiftPolyMv_coeff_zero (isMultiAffine_topA hMA x₀ x₁ x₂),
        eval_diag_topA_eq_zero hMA hL x₀ x₁ x₂, map_zero]
    have hdiv := Polynomial.X_mul_divX_add (diagShiftPolyMv (topA P x₀ x₁ x₂) x₃ j)
    rw [h0, map_zero, add_zero] at hdiv
    have hm := congrArg (fun q ↦ (q.map (MvPolynomial.eval u)).eval ε) hdiv
    simp only [Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_X] at hm
    rw [hm, eval_map_diagShiftPolyMv (isMultiAffine_topA hMA x₀ x₁ x₂) x₃ j u ε]
  have hqA0_c0 (j : Fin 5) : (qA0_mv j).coeff 0 = paFace a j := by
    dsimp only [qA0_mv]
    rw [Polynomial.coeff_divX, diagShiftPolyMv_coeff_one (isMultiAffine_topA hMA x₀ x₁ x₂)]
    rfl
  have hqB0_eval (j : Fin 5) (u : Edge5 → K) (ε : K) :
      ε * ((qB0_mv j).map (MvPolynomial.eval u)).eval ε =
        eval (fun m ↦ x₃ + ε * u (edge5Of j m)) (topB P x₀ x₁ x₂) := by
    rw [hB_span, map_add, map_mul, map_mul, eval_C, eval_C,
      eval_b1Poly_shift, eval_b2Poly_shift, eval_b1Poly_smul, eval_b2Poly_smul]
    dsimp only [qB0_mv]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    simp only [qbFace, map_add, map_mul, eval_C, eval_b1Face, eval_b2Face, eval_b1Poly, eval_b2Poly]
    ring
  have hqA1_c0 (j : Fin 5) : (qA1_mv j).coeff 0 = α1 j := by
    dsimp only [qA1_mv, α1]
    by_cases hj : v₀.1 j = false
    · rcases hr12 with rfl | rfl
      · simp only [hj, ↓reduceIte, show (1 : ℕ) ≠ 2 by decide, and_self]
        exact diagShiftPolyMv_coeff_zero (isMultiAffine_topA (hMA_pd _) x₀ x₁ x₂) x₃ j
      · simp [hj]
    · simp [hj]
  have hqB1_c0 (j : Fin 5) : (qB1_mv j).coeff 0 = 0 := by
    dsimp only [qB1_mv]
    by_cases hj : v₀.1 j = false
    · rcases hr12 with rfl | rfl
      · simp only [hj, ↓reduceIte, show (1 : ℕ) ≠ 2 by decide]
        rw [diagShiftPolyMv_coeff_zero (isMultiAffine_topB (hMA_pd _) x₀ x₁ x₂),
          hr1_low rfl j hj, map_zero]
      · simp [hj]
    · simp [hj]
  have hqB1_c1 (j : Fin 5) : (qB1_mv j).coeff 1 = β1 j := by
    dsimp only [qB1_mv, β1]
    by_cases hj : v₀.1 j = false
    · rcases hr12 with rfl | rfl
      · simp only [hj, ↓reduceIte, show (1 : ℕ) ≠ 2 by decide]
        exact diagShiftPolyMv_coeff_one (isMultiAffine_topB (hMA_pd _) x₀ x₁ x₂) x₃ j
      · simp only [hj, ↓reduceIte, Polynomial.coeff_X_mul]
        exact diagShiftPolyMv_coeff_zero (isMultiAffine_topB (hMA_pd _) x₀ x₁ x₂) x₃ j
    · simp [hj]
  -- Define the full upper-face polynomials `fB_mv, fQ_mv` in `Polynomial (Polynomial (MvPolynomial Edge5 K))`!
  let fB_mv (j : Fin 5) : Polynomial (Polynomial (MvPolynomial Edge5 K)) :=
    zeroFacePolyUT P x₁ x₂ x₃ j (fun m ↦ qA_mv (j.succAbove m)) (fun m ↦ qB_mv (j.succAbove m)) +
      if v₀.1 j = true then
        Polynomial.C Polynomial.X * Polynomial.X ^ r *
          zeroFacePolyUT (pderiv (faceProj4 v₀ j) P) x₁ x₂ x₃ j
            (fun m ↦ qA_mv (j.succAbove m)) (fun m ↦ qB_mv (j.succAbove m))
      else 0
  let fQ_mv (j : Fin 5) : Polynomial (Polynomial (MvPolynomial Edge5 K)) :=
    zeroFacePolyUT Q x₁ x₂ x₃ j (fun m ↦ qA_mv (j.succAbove m)) (fun m ↦ qB_mv (j.succAbove m)) +
      if v₀.1 j = true then
        Polynomial.C Polynomial.X * Polynomial.X ^ r *
          zeroFacePolyUT (pderiv (faceProj4 v₀ j) Q) x₁ x₂ x₃ j
            (fun m ↦ qA_mv (j.succAbove m)) (fun m ↦ qB_mv (j.succAbove m))
      else 0
  -- Exact cross-equation in `Polynomial K` (in `ε`) for every `(u, t)` with `∀ j, α_t(j) ≠ 0`:
  have hcross_ut (u : Edge5 → K) (t : K)
      (hαt : ∀ j : Fin 5, eval u (paFace a j) + t * eval u (α1 j) ≠ 0) :
      (fB_mv k₀).map (evUT u t) * (fQ_mv k).map (evUT u t) =
      (fB_mv k).map (evUT u t) * (fQ_mv k₀).map (evUT u t) := by
    let qA_k (j : Fin 5) : Polynomial K := (qA_mv j).map (evUT u t)
    let qB_k (j : Fin 5) : Polynomial K := (qB_mv j).map (evUT u t)
    have hqA_k0 (j : Fin 5) : (qA_k j).eval 0 = eval u (paFace a j) + t * eval u (α1 j) := by
      rw [← Polynomial.coeff_zero_eq_eval_zero]
      dsimp only [qA_k, qA_mv]
      rw [Polynomial.map_add, map_evUT_liftEps, map_evUT_liftEpsT, Polynomial.coeff_add,
        Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.coeff_map,
        hqA0_c0, hqA1_c0]
    have hqA_ne (j : Fin 5) : qA_k j ≠ 0 := fun h0 ↦
      hαt j (by rw [← hqA_k0 j, h0, Polynomial.eval_zero])
    let fB_k (j : Fin 5) := (fB_mv j).map (evUT u t)
    let fQ_k (j : Fin 5) := (fQ_mv j).map (evUT u t)
    suffices hdiff : fB_k k₀ * fQ_k k - fB_k k * fQ_k k₀ = 0 from sub_eq_zero.mp hdiff
    let badPoly : Polynomial K := Polynomial.X * ∏ j : Fin 5, qA_k j
    have hbad_ne : badPoly ≠ 0 :=
      mul_ne_zero Polynomial.X_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hqA_ne j)
    have hvan_at (ε : K) (hε : ε ≠ 0) (hqAε : ∀ j : Fin 5, (qA_k j).eval ε ≠ 0) :
        (fB_k k₀ * fQ_k k - fB_k k * fQ_k k₀).eval ε = 0 := by
      set Pfn := polyFn P
      have hPfn : MultiAffine4 Pfn := multiAffine4_polyFn hMA
      set δ : K := t * ε ^ r
      set init := singlePerturbInit x₀ x₁ x₂ x₃ u v₀ δ ε
      have hlow_eq (j : Fin 5) (R : MvPolynomial (Vertex 4) K) (hMR : IsMultiAffine R) (c4 : K) :
          eval (Function.update (lower4 init j) top4V c4) R =
            eval (topProfile x₀ x₁ x₂ (fun m ↦ x₃ + ε * u (edge5Of j m)) c4) R +
            if v₀.1 j = false then
              δ * eval (topProfile x₀ x₁ x₂ (fun m ↦ x₃ + ε * u (edge5Of j m)) c4) (pderiv (faceProj4 v₀ j) R)
            else 0 := by
        have hprof0 : Function.update (lower4 (w3PerturbInit x₀ x₁ x₂ x₃ u ε) j) top4V c4 =
            topProfile x₀ x₁ x₂ (fun m ↦ x₃ + ε * u (edge5Of j m)) c4 := by
          funext v
          by_cases hv : v = top4V
          · subst hv; simp [topProfile_top4V]
          · rw [update_of_ne hv, lower4_w3PerturbInit_of_ne_top x₀ x₁ x₂ x₃ u ε j hv]
            have hle := Cube.CountingCompletion.weight_le v
            have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv ((weight_eq_four_iff v).mp h4)
            unfold topProfile
            have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 := by omega
            rcases hcases with h | h | h | h <;> simp [h]
        by_cases hj : v₀.1 j = false
        · simp only [hj, ↓reduceIte]
          have hloc_ne : faceProj4 v₀ j ≠ top4V := by
            intro htop
            have hw := weight_faceProj4_of_false hj
            rw [htop, show Cube.weight top4V = 4 by decide] at hw; omega
          have hupd : Function.update (lower4 init j) top4V c4 =
              Function.update (topProfile x₀ x₁ x₂ (fun m ↦ x₃ + ε * u (edge5Of j m)) c4)
                (faceProj4 v₀ j)
                (topProfile x₀ x₁ x₂ (fun m ↦ x₃ + ε * u (edge5Of j m)) c4 (faceProj4 v₀ j) + δ) := by
            funext v
            by_cases hvT : v = top4V
            · subst hvT; simp [hloc_ne.symm, topProfile_top4V]
            · rw [update_of_ne hvT]
              by_cases hvl : v = faceProj4 v₀ j
              · subst hvl
                rw [update_self, ← hprof0, update_of_ne hvT]
                simp only [lower4, ext0]
                have hlt4 : Cube.weight (Fin.insertNth j false (faceProj4 v₀ j)) < 4 := by
                  rw [insertNth_faceProj4_of_false hj]; exact v₀.2
                simp only [hlt4, ↓reduceDIte, init, singlePerturbInit]
                have heq_v0 : (⟨Fin.insertNth j false (faceProj4 v₀ j), hlt4⟩ : InitialVertex 4) = v₀ :=
                  Subtype.ext (insertNth_faceProj4_of_false hj)
                rw [heq_v0, update_self]
              · rw [update_of_ne hvl, ← hprof0, update_of_ne hvT]
                simp only [lower4, ext0]
                split_ifs with hlt4
                · have hne_v0 : (⟨Fin.insertNth j false v, hlt4⟩ : InitialVertex 4) ≠ v₀ := by
                    intro h; apply hvl; funext m
                    have hm := congrFun (congrArg Subtype.val h) (j.succAbove m)
                    simpa [faceProj4] using hm
                  simp [init, singlePerturbInit, hne_v0]
                · rfl
          rw [hupd, eval_update_add_of_degreeOf_le_one (hMR (faceProj4 v₀ j))]
        · simp only [hj, Bool.true_eq_false, ↓reduceIte, add_zero]
          refine congrArg (fun f ↦ eval f R) ?_
          rw [← hprof0]; funext v
          by_cases hvT : v = top4V
          · subst hvT; simp
          · rw [update_of_ne hvT, update_of_ne hvT]
            simp only [lower4, ext0]
            split_ifs with hlt4
            · have hne_v0 : (⟨Fin.insertNth j false v, hlt4⟩ : InitialVertex 4) ≠ v₀ := by
                intro h; apply hj
                have hm := congrFun (congrArg Subtype.val h) j
                simpa using hm.symm
              simp [init, singlePerturbInit, hne_v0]
            · rfl
      have hlb (j : Fin 5) : eval init (lowerB4 Pfn j) = ε * (qB_k j).eval ε := by
        rw [eval_lowerB4 hPfn]
        dsimp only [Pfn, polyFn]
        have htop0 : lower4 init j = Function.update (lower4 init j) top4V 0 := by
          funext v; by_cases hv : v = top4V
          · subst hv
            have hw4' : ∀ j' : Fin 5, Cube.weight (Fin.insertNth j' false top4V : Vertex 5) = 4 := by decide
            simp [lower4, ext0, hw4' j]
          · simp [hv]
        conv_lhs => rw [htop0]
        rw [hlow_eq j P hMA 0]
        rw [← eval_topB, ← hqB0_eval j u ε]
        dsimp only [qB_k, qB_mv]
        rw [Polynomial.map_add, map_evUT_liftEps, map_evUT_liftEpsT, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, mul_add]
        congr 1
        by_cases hj : v₀.1 j = false
        · simp only [hj, ↓reduceIte, qB1_mv]
          rw [← eval_topB]
          rcases hr12 with rfl | rfl
          · simp only [show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, pow_one, δ,
              eval_map_diagShiftPolyMv (isMultiAffine_topB (hMA_pd _) x₀ x₁ x₂)]
            ring
          · simp only [↓reduceIte, Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul,
              Polynomial.eval_X, δ, eval_map_diagShiftPolyMv (isMultiAffine_topB (hMA_pd _) x₀ x₁ x₂)]
            ring
        · simp [hj, qB1_mv]
      have hla (j : Fin 5) : eval init (lowerA4 Pfn j) = ε * (qA_k j).eval ε := by
        rw [eval_lowerA4 hPfn, slope4]
        dsimp only [Pfn, polyFn]
        rw [hlow_eq j P hMA 1, hlow_eq j P hMA 0]
        have hsub0 : eval (topProfile x₀ x₁ x₂ (fun m ↦ x₃ + ε * u (edge5Of j m)) 1) P -
            eval (topProfile x₀ x₁ x₂ (fun m ↦ x₃ + ε * u (edge5Of j m)) 0) P =
            eval (fun m ↦ x₃ + ε * u (edge5Of j m)) (topA P x₀ x₁ x₂) := by
          rw [eval_topProfile_eq hMA, eval_topProfile_eq hMA]; ring
        have hsub1 (hj : v₀.1 j = false) :
            eval (topProfile x₀ x₁ x₂ (fun m ↦ x₃ + ε * u (edge5Of j m)) 1) (pderiv (faceProj4 v₀ j) P) -
            eval (topProfile x₀ x₁ x₂ (fun m ↦ x₃ + ε * u (edge5Of j m)) 0) (pderiv (faceProj4 v₀ j) P) =
            eval (fun m ↦ x₃ + ε * u (edge5Of j m)) (topA (pderiv (faceProj4 v₀ j) P) x₀ x₁ x₂) := by
          rw [eval_topProfile_eq (hMA_pd _), eval_topProfile_eq (hMA_pd _)]; ring
        dsimp only [qA_k, qA_mv]
        rw [Polynomial.map_add, map_evUT_liftEps, map_evUT_liftEpsT, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, mul_add, hqA0_eval j u ε]
        by_cases hj : v₀.1 j = false
        · simp only [hj, ↓reduceIte, qA1_mv]
          have hs := hsub1 hj
          rcases hr12 with rfl | rfl
          · simp only [show (1 : ℕ) ≠ 2 by decide, ↓reduceIte, pow_one, δ,
              eval_map_diagShiftPolyMv (isMultiAffine_topA (hMA_pd _) x₀ x₁ x₂)] at hs ⊢
            linear_combination hsub0 + t * ε * hs
          · simp only [↓reduceIte, Polynomial.map_mul, Polynomial.map_X, Polynomial.eval_mul,
              Polynomial.eval_X, δ, eval_map_diagShiftPolyMv (isMultiAffine_topA (hMA_pd _) x₀ x₁ x₂)] at hs ⊢
            linear_combination hsub0 + t * ε ^ 2 * hs
        · simp only [hj, Bool.true_eq_false, ↓reduceIte, qA1_mv, add_zero, Polynomial.map_zero, Polynomial.eval_zero, mul_zero]
          exact hsub0
      -- Upper face `prof0` (unperturbed) and `prof` (perturbed by `+ δ` at `faceProj4 v₀ j` when `v₀.1 j = true`):
      let prof0 (j : Fin 5) (v : Vertex 4) : K :=
        if Cube.weight v = 0 then x₁
        else if Cube.weight v = 1 then x₂
        else if Cube.weight v = 2 then x₃ + ε * u (faceW2Edge j (lagW2Idx v))
        else if Cube.weight v = 3 then -(qB_k (j.succAbove (lagW3Idx v))).eval ε / (qA_k (j.succAbove (lagW3Idx v))).eval ε
        else 0
      let prof (j : Fin 5) (v : Vertex 4) : K :=
        if v₀.1 j = true ∧ v = faceProj4 v₀ j then prof0 j v + δ else prof0 j v
      have hmatch (j : Fin 5) (v : Vertex 4) (hv : v ≠ top4V) :
          eval init (upperN4 Pfn 0 j v) = eval init (upperD4 Pfn 1 j v) * prof j v := by
        dsimp only [upperN4, upperD4]
        rcases weight_cases (Fin.insertNth j true v) with hw3 | hw4 | hw5
        · have hws : Cube.weight (Fin.insertNth j true v) = Cube.weight v + 1 := by revert j v; decide
          simp only [hw3, ↓reduceDIte, ↓reduceIte, map_one, one_mul, eval_X, init, singlePerturbInit]
          have hbase : w3PerturbInit x₀ x₁ x₂ x₃ u ε ⟨Fin.insertNth j true v, hw3⟩ = prof0 j v := by
            have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 := by omega
            rcases hcases with h | h | h
            · simp [w3PerturbInit, hws, h, prof0]
            · simp [w3PerturbInit, hws, h, prof0]
            · simp only [w3PerturbInit, hws, h, show (2 + 1 : ℕ) ≠ 0 by decide, show (2 + 1 : ℕ) ≠ 1 by decide,
                show (2 + 1 : ℕ) ≠ 2 by decide, ↓reduceIte, prof0, show (2 : ℕ) ≠ 0 by decide,
                show (2 : ℕ) ≠ 1 by decide]
              have hv2 : v = lagW2 (lagW2Idx v) := (lagW2_lagW2Idx h).symm
              congr 2; unfold faceW2Edge; congr 1; apply Subtype.ext; simp [← hv2]
          by_cases hhit : v₀.1 j = true ∧ v = faceProj4 v₀ j
          · have hv_eq' : Fin.insertNth j true v = v₀.1 := by rw [hhit.2, insertNth_faceProj4_of_true hhit.1]
            have heq : (⟨Fin.insertNth j true v, hw3⟩ : InitialVertex 4) = v₀ := Subtype.ext hv_eq'
            rw [heq, update_self, ← heq, hbase]; simp [prof, hhit]
          · have hne : (⟨Fin.insertNth j true v, hw3⟩ : InitialVertex 4) ≠ v₀ := by
              intro h; apply hhit; refine ⟨?_, ?_⟩
              · have hm := congrFun (congrArg Subtype.val h) j; simpa using hm.symm
              · funext m; have hm := congrFun (congrArg Subtype.val h) (j.succAbove m)
                simpa [faceProj4] using hm
            rw [update_of_ne hne, hbase]; simp [prof, hhit]
        · have hws : Cube.weight (Fin.insertNth j true v) = Cube.weight v + 1 :=
            (show ∀ (j' : Fin 5) (v' : Vertex 4), Cube.weight (Fin.insertNth j' true v') = Cube.weight v' + 1 by decide) j v
          have hv3 : Cube.weight v = 3 := by omega
          have hv_eq : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx hv3).symm
          have hmiss : missCoord (Fin.insertNth j true v) = j.succAbove (lagW3Idx v) := by
            conv_lhs => rw [hv_eq]
            exact (show ∀ (j' : Fin 5) (m' : Fin 4), missCoord (Fin.insertNth j' true (lagW3 m')) = j'.succAbove m' by decide) j (lagW3Idx v)
          have hnot_hit : ¬ (v₀.1 j = true ∧ v = faceProj4 v₀ j) := by
            rintro ⟨ht, rfl⟩; have := weight_faceProj4_of_true ht; omega
          simp only [hw4, lt_irrefl, ↓reduceDIte, ↓reduceIte, map_neg, hlb, hla, hmiss, prof,
            hnot_hit, prof0, hv3, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
            show (3 : ℕ) ≠ 2 by decide]
          have hqne : (qA_k (j.succAbove (lagW3Idx v))).eval ε ≠ 0 := hqAε _
          field_simp [hqne]
        · exact absurd ((insertNth_eq_top5_iff j true v).mp hw5).2 hv
      have hprodD_eq (j : Fin 5) :
          (∏ v ∈ Finset.univ.erase top4V, eval init (upperD4 Pfn 1 j v)) =
            ε ^ 4 * ∏ m : Fin 4, (qA_k (j.succAbove m)).eval ε := by
        have htopD : eval init (upperD4 Pfn 1 j top4V) = 1 := by
          have hw5 : Cube.weight (Fin.insertNth j true top4V) = 5 :=
            (show ∀ j' : Fin 5, Cube.weight (Fin.insertNth j' true top4V) = 5 by decide) j
          simp [upperD4, hw5]
        have h1 : (∏ v ∈ Finset.univ.erase top4V, eval init (upperD4 Pfn 1 j v)) =
            ∏ v : Vertex 4, eval init (upperD4 Pfn 1 j v) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ top4V), htopD, one_mul]
        rw [h1, prod_vertex4_by_weight]
        have hbot : eval init (upperD4 Pfn 1 j bot4V) = 1 := by
          have hw : Cube.weight (Fin.insertNth j true bot4V) < 4 :=
            (show ∀ j' : Fin 5, Cube.weight (Fin.insertNth j' true bot4V) < 4 by decide) j
          simp [upperD4, hw]
        have hw1' : ∏ v ∈ w1Set, eval init (upperD4 Pfn 1 j v) = 1 :=
          Finset.prod_eq_one fun v hv ↦ by
            have hwv : Cube.weight v = 1 := (Finset.mem_filter.mp hv).2
            have hws : Cube.weight (Fin.insertNth j true v) = Cube.weight v + 1 :=
              (show ∀ (j' : Fin 5) (v' : Vertex 4), Cube.weight (Fin.insertNth j' true v') = Cube.weight v' + 1 by decide) j v
            simp [upperD4, show Cube.weight (Fin.insertNth j true v) < 4 by omega]
        have hw2' : ∏ s : Fin 6, eval init (upperD4 Pfn 1 j (lagW2 s)) = 1 :=
          Finset.prod_eq_one fun s _ ↦ by
            have hw : Cube.weight (Fin.insertNth j true (lagW2 s)) < 4 :=
              (show ∀ (j' : Fin 5) (s' : Fin 6), Cube.weight (Fin.insertNth j' true (lagW2 s')) < 4 by decide) j s
            simp [upperD4, hw]
        have hw3' : (∏ m : Fin 4, eval init (upperD4 Pfn 1 j (lagW3 m))) =
            ε ^ 4 * ∏ m : Fin 4, (qA_k (j.succAbove m)).eval ε := by
          have hstep : (∏ m : Fin 4, eval init (upperD4 Pfn 1 j (lagW3 m))) =
              ∏ m : Fin 4, (ε * (qA_k (j.succAbove m)).eval ε) :=
            Finset.prod_congr rfl fun m _ ↦ by
              have hw4 : Cube.weight (Fin.insertNth j true (lagW3 m)) = 4 :=
                (show ∀ (j' : Fin 5) (m' : Fin 4), Cube.weight (Fin.insertNth j' true (lagW3 m')) = 4 by decide) j m
              have hmiss : missCoord (Fin.insertNth j true (lagW3 m)) = j.succAbove m :=
                (show ∀ (j' : Fin 5) (m' : Fin 4), missCoord (Fin.insertNth j' true (lagW3 m')) = j'.succAbove m' by decide) j m
              simp only [upperD4, hw4, lt_irrefl, ↓reduceIte, hmiss, hla]
          rw [hstep, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hbot, hw1', hw2', htopD, hw3']; ring
      have hev_prof (j : Fin 5) (R : MvPolynomial (Vertex 4) K) (hMR : IsMultiAffine R) :
          (∏ m : Fin 4, (qA_k (j.succAbove m)).eval ε) * eval (prof j) R =
            ((zeroFacePolyUT R x₁ x₂ x₃ j (fun m ↦ qA_mv (j.succAbove m)) (fun m ↦ qB_mv (j.succAbove m)) +
              if v₀.1 j = true then
                Polynomial.C Polynomial.X * Polynomial.X ^ r *
                  zeroFacePolyUT (pderiv (faceProj4 v₀ j) R) x₁ x₂ x₃ j
                    (fun m ↦ qA_mv (j.succAbove m)) (fun m ↦ qB_mv (j.succAbove m))
              else 0).map (evUT u t)).eval ε := by
        rw [Polynomial.map_add, map_evUT_zeroFacePolyUT, Polynomial.eval_add,
          eval_zeroFacePoly hMR x₁ x₂ x₃ _ _ _ (fun m ↦ hqAε _)]
        have hprof0_eq : (fun v : Vertex 4 ↦
            if Cube.weight v = 0 then x₁
            else if Cube.weight v = 1 then x₂
            else if Cube.weight v = 2 then x₃ + ε * u (faceW2Edge j (lagW2Idx v))
            else if Cube.weight v = 3 then -(qB_k (j.succAbove (lagW3Idx v))).eval ε / (qA_k (j.succAbove (lagW3Idx v))).eval ε
            else 0) = prof0 j := rfl
        by_cases hj : v₀.1 j = true
        · simp only [hj, ↓reduceIte, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
            Polynomial.map_X, evUT_X, map_evUT_zeroFacePolyUT, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
          rw [eval_zeroFacePoly (fun v ↦ (degreeOf_pderiv_le' (faceProj4 v₀ j) v R).trans (hMR v))
            x₁ x₂ x₃ _ _ _ (fun m ↦ hqAε _)]
          have hprof_upd : prof j = Function.update (prof0 j) (faceProj4 v₀ j) (prof0 j (faceProj4 v₀ j) + δ) := by
            funext v; by_cases hv : v = faceProj4 v₀ j <;> simp [prof, hj, hv]
          rw [hprof_upd, eval_update_add_of_degreeOf_le_one (hMR (faceProj4 v₀ j)), hprof0_eq]
          dsimp only [δ]; ring
        · simp only [hj, Bool.false_eq_true, ↓reduceIte, Polynomial.map_zero, Polynomial.eval_zero, add_zero]
          have hprof_eq : prof j = prof0 j := by funext v; simp [prof, hj]
          rw [hprof_eq, hprof0_eq]
      have hub_eq (j : Fin 5) : eval init (upperB4 Pfn j) = ε ^ 4 * (fB_k j).eval ε := by
        rw [upperB4, eval_homog4]
        have htop_not : ¬ (v₀.1 j = true ∧ top4V = faceProj4 v₀ j) := by
          rintro ⟨ht, heq⟩; have := weight_faceProj4_of_true ht
          rw [← heq, show Cube.weight top4V = 4 by decide] at this; omega
        have hsc := homog4_scaled hPfn (n := fun v ↦ eval init (upperN4 Pfn 0 j v))
          (d := fun v ↦ eval init (upperD4 Pfn 1 j v)) (f := prof j) (fun v ↦ by
            by_cases hv : v = top4V
            · subst hv
              have hw5 : Cube.weight (Fin.insertNth j true top4V) = 5 :=
                (show ∀ j' : Fin 5, Cube.weight (Fin.insertNth j' true top4V) = 5 by decide) j
              simp [upperN4, upperD4, hw5, prof, htop_not, prof0, show Cube.weight top4V = 4 by decide]
            · exact hmatch j v hv)
        rw [hsc]
        have hdT : eval init (upperD4 Pfn 1 j top4V) = 1 := by
          have hw5 : Cube.weight (Fin.insertNth j true top4V) = 5 :=
            (show ∀ j' : Fin 5, Cube.weight (Fin.insertNth j' true top4V) = 5 by decide) j
          simp [upperD4, hw5]
        have hpe : (∏ v : Vertex 4, eval init (upperD4 Pfn 1 j v)) =
            ∏ v ∈ Finset.univ.erase top4V, eval init (upperD4 Pfn 1 j v) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ top4V), hdT, one_mul]
        rw [hpe, hprodD_eq j, mul_assoc]
        exact congrArg (ε ^ 4 * ·) (hev_prof j P hMA)
      have hua_eq (j : Fin 5) : eval init (upperA4 Pfn j) = ε ^ 4 *
          ((zeroFacePolyUT (pderiv top4V P) x₁ x₂ x₃ j (fun m ↦ qA_mv (j.succAbove m)) (fun m ↦ qB_mv (j.succAbove m)) +
            if v₀.1 j = true then
              Polynomial.C Polynomial.X * Polynomial.X ^ r *
                zeroFacePolyUT (pderiv (faceProj4 v₀ j) (pderiv top4V P)) x₁ x₂ x₃ j
                  (fun m ↦ qA_mv (j.succAbove m)) (fun m ↦ qB_mv (j.succAbove m))
            else 0).map (evUT u t)).eval ε := by
        rw [upperA4, eval_homog4]
        have hhw5 : Cube.weight (Fin.insertNth j true top4V) = 5 := by revert j; decide
        have hne_up (v : Vertex 4) (hv : v ≠ top4V) :
            upperN4 Pfn 1 j v = upperN4 Pfn 0 j v ∧ upperD4 Pfn 0 j v = upperD4 Pfn 1 j v := by
          dsimp only [upperN4, upperD4]
          rcases weight_cases (Fin.insertNth j true v) with hw3 | hw4 | hw5
          · simp [hw3]
          · simp [hw4]
          · exact absurd ((insertNth_eq_top5_iff j true v).mp hw5).2 hv
        have h1 := homog4_scaled hPfn (n := update (fun v ↦ eval init (upperN4 Pfn 1 j v)) top4V 1)
          (d := update (fun v ↦ eval init (upperD4 Pfn 0 j v)) top4V 1)
          (f := update (prof j) top4V 1) (fun v ↦ by
            by_cases hv : v = top4V
            · subst hv; simp
            · simp only [update_of_ne hv, (hne_up v hv).1, (hne_up v hv).2]; exact hmatch j v hv)
        have h0 := homog4_scaled hPfn (n := update (fun v ↦ eval init (upperN4 Pfn 1 j v)) top4V 0)
          (d := update (fun v ↦ eval init (upperD4 Pfn 0 j v)) top4V 1)
          (f := update (prof j) top4V 0) (fun v ↦ by
            by_cases hv : v = top4V
            · subst hv; simp
            · simp only [update_of_ne hv, (hne_up v hv).1, (hne_up v hv).2]; exact hmatch j v hv)
        have hnT : eval init (upperN4 Pfn 1 j top4V) = 1 := by simp [upperN4, hhw5]
        have hdT : eval init (upperD4 Pfn 0 j top4V) = 0 := by simp [upperD4, hhw5]
        have hsub : homog4 Pfn (fun v ↦ eval init (upperN4 Pfn 1 j v)) (fun v ↦ eval init (upperD4 Pfn 0 j v)) =
            homog4 Pfn (update (fun v ↦ eval init (upperN4 Pfn 1 j v)) top4V 1)
              (update (fun v ↦ eval init (upperD4 Pfn 0 j v)) top4V 1) -
            homog4 Pfn (update (fun v ↦ eval init (upperN4 Pfn 1 j v)) top4V 0)
              (update (fun v ↦ eval init (upperD4 Pfn 0 j v)) top4V 1) := by
          unfold homog4; rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          by_cases hT : top4V ∈ S
          · have hTc : top4V ∉ Sᶜ := by simp [hT]
            have hA : (∏ v ∈ S, eval init (upperN4 Pfn 1 j v)) =
                ∏ v ∈ S.erase top4V, eval init (upperN4 Pfn 1 j v) := by
              rw [← Finset.mul_prod_erase S _ hT, hnT, one_mul]
            have hA1 : (∏ v ∈ S, update (fun v ↦ eval init (upperN4 Pfn 1 j v)) top4V 1 v) =
                ∏ v ∈ S.erase top4V, eval init (upperN4 Pfn 1 j v) := by
              rw [← Finset.mul_prod_erase S _ hT, update_self, one_mul]
              exact Finset.prod_congr rfl fun v hv ↦ update_of_ne (Finset.mem_erase.mp hv).1 _ _
            have hA0 : (∏ v ∈ S, update (fun v ↦ eval init (upperN4 Pfn 1 j v)) top4V 0 v) = 0 :=
              Finset.prod_eq_zero hT (by simp)
            have hB : (∏ v ∈ Sᶜ, (eval init (upperD4 Pfn 0 j v) - eval init (upperN4 Pfn 1 j v))) =
                ∏ v ∈ Sᶜ, (update (fun v ↦ eval init (upperD4 Pfn 0 j v)) top4V 1 v -
                  update (fun v ↦ eval init (upperN4 Pfn 1 j v)) top4V 1 v) :=
              Finset.prod_congr rfl fun v hv ↦ by
                have hne : v ≠ top4V := fun h ↦ hTc (h ▸ hv); simp [hne]
            rw [hA, hA1, hA0, hB]; ring
          · have hTc : top4V ∈ Sᶜ := by simp [hT]
            have hA : (∏ v ∈ S, update (fun v ↦ eval init (upperN4 Pfn 1 j v)) top4V 1 v) =
                ∏ v ∈ S, eval init (upperN4 Pfn 1 j v) :=
              Finset.prod_congr rfl fun v hv ↦ update_of_ne (show v ≠ top4V from fun h ↦ hT (h ▸ hv)) _ _
            have hA0 : (∏ v ∈ S, update (fun v ↦ eval init (upperN4 Pfn 1 j v)) top4V 0 v) =
                ∏ v ∈ S, eval init (upperN4 Pfn 1 j v) :=
              Finset.prod_congr rfl fun v hv ↦ update_of_ne (show v ≠ top4V from fun h ↦ hT (h ▸ hv)) _ _
            have hB : (∏ v ∈ Sᶜ, (eval init (upperD4 Pfn 0 j v) - eval init (upperN4 Pfn 1 j v))) =
                -(∏ v ∈ Sᶜ.erase top4V, (eval init (upperD4 Pfn 0 j v) - eval init (upperN4 Pfn 1 j v))) := by
              rw [← Finset.mul_prod_erase Sᶜ _ hTc, hdT, hnT]; ring
            have hB1 : (∏ v ∈ Sᶜ, (update (fun v ↦ eval init (upperD4 Pfn 0 j v)) top4V 1 v -
                update (fun v ↦ eval init (upperN4 Pfn 1 j v)) top4V 1 v)) = 0 :=
              Finset.prod_eq_zero hTc (by simp)
            have hB0 : (∏ v ∈ Sᶜ, (update (fun v ↦ eval init (upperD4 Pfn 0 j v)) top4V 1 v -
                update (fun v ↦ eval init (upperN4 Pfn 1 j v)) top4V 0 v)) =
                ∏ v ∈ Sᶜ.erase top4V, (eval init (upperD4 Pfn 0 j v) - eval init (upperN4 Pfn 1 j v)) := by
              rw [← Finset.mul_prod_erase Sᶜ _ hTc, update_self, update_self, sub_zero, one_mul]
              exact Finset.prod_congr rfl fun v hv ↦ by simp [(Finset.mem_erase.mp hv).1]
            rw [hA, hA0, hB, hB1, hB0]; ring
        have hpe : (∏ v : Vertex 4, update (fun v ↦ eval init (upperD4 Pfn 0 j v)) top4V 1 v) =
            ∏ v ∈ Finset.univ.erase top4V, eval init (upperD4 Pfn 1 j v) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ top4V), update_self, one_mul]
          refine Finset.prod_congr rfl fun v hv ↦ ?_
          rw [update_of_ne (Finset.mem_erase.mp hv).1, (hne_up v (Finset.mem_erase.mp hv).1).2]
        have hsl : Pfn (update (prof j) top4V 1) - Pfn (update (prof j) top4V 0) =
            eval (prof j) (pderiv top4V P) := by
          unfold Pfn polyFn
          have he := eval_update_of_degreeOf_le_one (hMA top4V) (prof j) 1
          have he0 := eval_update_of_degreeOf_le_one (hMA top4V) (prof j) 0
          linear_combination he - he0
        rw [hsub, h1, h0, hpe, hprodD_eq j]
        have hfac' : (ε ^ 4 * ∏ m : Fin 4, (qA_k (j.succAbove m)).eval ε) * Pfn (update (prof j) top4V 1) -
            (ε ^ 4 * ∏ m : Fin 4, (qA_k (j.succAbove m)).eval ε) * Pfn (update (prof j) top4V 0) =
            ε ^ 4 * ((∏ m : Fin 4, (qA_k (j.succAbove m)).eval ε) * eval (prof j) (pderiv top4V P)) := by
          rw [← hsl]; ring
        rw [hfac', hev_prof j (pderiv top4V P) hMA_A]
      have hQ_rel (j : Fin 5) :
          (fQ_k j).eval ε =
            ((zeroFacePolyUT (pderiv top4V P) x₁ x₂ x₃ j (fun m ↦ qA_mv (j.succAbove m)) (fun m ↦ qB_mv (j.succAbove m)) +
              if v₀.1 j = true then
                Polynomial.C Polynomial.X * Polynomial.X ^ r *
                  zeroFacePolyUT (pderiv (faceProj4 v₀ j) (pderiv top4V P)) x₁ x₂ x₃ j
                    (fun m ↦ qA_mv (j.succAbove m)) (fun m ↦ qB_mv (j.succAbove m))
              else 0).map (evUT u t)).eval ε - μ * (fB_k j).eval ε := by
        have hlin (R₁ R₂ : MvPolynomial (Vertex 4) K) :
            ((zeroFacePolyUT (R₁ - MvPolynomial.C μ * R₂) x₁ x₂ x₃ j
              (fun m ↦ qA_mv (j.succAbove m)) (fun m ↦ qB_mv (j.succAbove m))).map (evUT u t)).eval ε =
            ((zeroFacePolyUT R₁ x₁ x₂ x₃ j (fun m ↦ qA_mv (j.succAbove m)) (fun m ↦ qB_mv (j.succAbove m))).map (evUT u t)).eval ε -
            μ * ((zeroFacePolyUT R₂ x₁ x₂ x₃ j (fun m ↦ qA_mv (j.succAbove m)) (fun m ↦ qB_mv (j.succAbove m))).map (evUT u t)).eval ε := by
          rw [map_evUT_zeroFacePolyUT, map_evUT_zeroFacePolyUT, map_evUT_zeroFacePolyUT,
            zeroFacePoly_sub_smul, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
        have hpdQ : pderiv (faceProj4 v₀ j) Q =
            pderiv (faceProj4 v₀ j) (pderiv top4V P) - MvPolynomial.C μ * pderiv (faceProj4 v₀ j) P := by
          simp [Q, map_sub]
        dsimp only [fQ_k, fQ_mv, fB_k, fB_mv]
        rw [Polynomial.map_add, Polynomial.map_add, Polynomial.eval_add, Polynomial.eval_add,
          Polynomial.map_add, Polynomial.eval_add, hlin (pderiv top4V P) P]
        by_cases hj : v₀.1 j = true
        · simp only [hj, ↓reduceIte, hpdQ, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
            Polynomial.map_X, evUT_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
            Polynomial.eval_X, hlin]
          ring
        · simp [hj]
      have hc0 : eval init (crossPoly4 Pfn k₀ k) = 0 := by rw [hcross k₀ k, map_zero]
      simp only [crossPoly4, map_sub, map_mul, hub_eq, hua_eq] at hc0
      have hfac8 : ε ^ 8 * ((fB_k k₀).eval ε * (fQ_k k).eval ε - (fB_k k).eval ε * (fQ_k k₀).eval ε) = 0 := by
        rw [hQ_rel k, hQ_rel k₀]; linear_combination hc0
      have hres := (mul_eq_zero.mp hfac8).resolve_left (pow_ne_zero 8 hε)
      simpa only [Polynomial.eval_sub, Polynomial.eval_mul] using hres
    by_contra hne
    have hinf : (Set.univ : Set K).Infinite := Set.infinite_univ
    have hsub : (Set.univ : Set K) ⊆
        ((fB_k k₀ * fQ_k k - fB_k k * fQ_k k₀).roots.toFinset ∪ badPoly.roots.toFinset : Finset K) := by
      intro ε _
      by_cases hb : badPoly.eval ε = 0
      · exact Finset.mem_coe.mpr (Finset.mem_union_right _
          (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hbad_ne).mpr hb)))
      · have hε : ε ≠ 0 := fun h0 ↦ hb (by simp [badPoly, h0])
        have hqAε : ∀ j : Fin 5, (qA_k j).eval ε ≠ 0 := fun j hj ↦ hb (by
          simp only [badPoly, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_prod]
          rw [Finset.prod_eq_zero (Finset.mem_univ j) hj, mul_zero])
        exact Finset.mem_coe.mpr (Finset.mem_union_left _
          (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hvan_at ε hε hqAε))))
    exact hinf ((Finset.finite_toSet _).subset hsub)
  -- Helper: compute `(fB_mv j).coeff n` (`n = 0, 1, 2`) and `(fQ_mv k₀).coeff n` (`n < d, n = d`) at `(u, t)`!
  have hfB_van_ut (j : Fin 5) (hj_ok : j = k₀ ∨ j = k) (u : Edge5 → K) (t : K)
      (hαt : ∀ i : Fin 5, eval u (paFace a i) + t * eval u (α1 i) ≠ 0) :
      ((fB_mv j).map (evUT u t)).coeff 0 = 0 ∧
      ((fB_mv j).map (evUT u t)).coeff 1 = 0 ∧
      ((fB_mv j).map (evUT u t)).coeff 2 =
        lam *
          ((-(eval u (qbFace p₁ p₂ (j.succAbove 0)) + t * eval u (β1 (j.succAbove 0))) *
              (eval u (paFace a (j.succAbove 1)) + t * eval u (α1 (j.succAbove 1))) +
            (eval u (qbFace p₁ p₂ (j.succAbove 1)) + t * eval u (β1 (j.succAbove 1))) *
              (eval u (paFace a (j.succAbove 0)) + t * eval u (α1 (j.succAbove 0))) +
            (c * ∑ s : Fin 6, hq s * u (faceW2Edge j s)) *
              (eval u (paFace a (j.succAbove 0)) + t * eval u (α1 (j.succAbove 0))) *
              (eval u (paFace a (j.succAbove 1)) + t * eval u (α1 (j.succAbove 1)))) *
           (-(eval u (qbFace p₁ p₂ (j.succAbove 2)) + t * eval u (β1 (j.succAbove 2))) *
              (eval u (paFace a (j.succAbove 3)) + t * eval u (α1 (j.succAbove 3))) +
            (eval u (qbFace p₁ p₂ (j.succAbove 3)) + t * eval u (β1 (j.succAbove 3))) *
              (eval u (paFace a (j.succAbove 2)) + t * eval u (α1 (j.succAbove 2))) +
            (c * ∑ s : Fin 6, hr s * u (faceW2Edge j s)) *
              (eval u (paFace a (j.succAbove 2)) + t * eval u (α1 (j.succAbove 2))) *
              (eval u (paFace a (j.succAbove 3)) + t * eval u (α1 (j.succAbove 3))))) +
        if v₀.1 j = true ∧ r = 1 then
          t * (∏ m : Fin 4, (eval u (paFace a (j.succAbove m)) + t * eval u (α1 (j.succAbove m)))) *
            faceG 1 (zeroTopCoeff (pderiv (faceProj4 v₀ j) P) x₁ x₂ x₃) (fun s ↦ u (faceW2Edge j s))
              (fun m ↦ -(eval u (qbFace p₁ p₂ (j.succAbove m)) + t * eval u (β1 (j.succAbove m))) /
                (eval u (paFace a (j.succAbove m)) + t * eval u (α1 (j.succAbove m))))
        else 0 := by
    let αt (i : Fin 5) : K := eval u (paFace a i) + t * eval u (α1 i)
    let βt (i : Fin 5) : K := eval u (qbFace p₁ p₂ i) + t * eval u (β1 i)
    have hqA0 (i : Fin 5) : ((qA_mv i).map (evUT u t)).eval 0 = αt i := by
      rw [← Polynomial.coeff_zero_eq_eval_zero]
      dsimp only [qA_mv, αt]
      rw [Polynomial.map_add, map_evUT_liftEps, map_evUT_liftEpsT, Polynomial.coeff_add,
        Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.coeff_map, hqA0_c0, hqA1_c0]
    have hqB0 (i : Fin 5) : ((qB_mv i).map (evUT u t)).eval 0 = 0 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero]
      simp [qB_mv, qB0_mv, map_evUT_liftEps, map_evUT_liftEpsT, hqB1_c0]
    have hqB1 (i : Fin 5) : ((qB_mv i).map (evUT u t)).coeff 1 = βt i := by
      simp [qB_mv, qB0_mv, βt, map_evUT_liftEps, map_evUT_liftEpsT, hqB1_c1]
    have hmain := zeroFacePoly_coeff_le (Q := P) x₁ x₂ x₃ (fun s ↦ u (faceW2Edge j s))
      (fun m ↦ (qA_mv (j.succAbove m)).map (evUT u t))
      (fun m ↦ (qB_mv (j.succAbove m)).map (evUT u t))
      (fun m ↦ αt (j.succAbove m)) (fun m ↦ βt (j.succAbove m))
      (fun m ↦ hαt _) (fun m ↦ hqA0 _) (fun m ↦ hqB0 _) (fun m ↦ hqB1 _) 2 hCB_van
    have hmain2 : (∏ m : Fin 4, αt (j.succAbove m)) *
        faceG 2 CB (fun s ↦ u (faceW2Edge j s)) (fun m ↦ -βt (j.succAbove m) / αt (j.succAbove m)) =
        lam *
          ((-βt (j.succAbove 0) * αt (j.succAbove 1) + βt (j.succAbove 1) * αt (j.succAbove 0) +
            (c * ∑ s : Fin 6, hq s * u (faceW2Edge j s)) * αt (j.succAbove 0) * αt (j.succAbove 1)) *
           (-βt (j.succAbove 2) * αt (j.succAbove 3) + βt (j.succAbove 3) * αt (j.succAbove 2) +
            (c * ∑ s : Fin 6, hr s * u (faceW2Edge j s)) * αt (j.succAbove 2) * αt (j.succAbove 3))) := by
      rw [faceG_two_eq_mul_of_fac01 hCB33 hCB23 hCB22, Fin.prod_univ_four]
      have hclear : ∀ (a0 a1 a2 a3 b0 b1 b2 b3 wq wr : K), a0 ≠ 0 → a1 ≠ 0 → a2 ≠ 0 → a3 ≠ 0 →
          a0 * a1 * a2 * a3 * (lam * (-b0 / a0 - -b1 / a1 + wq) * (-b2 / a2 - -b3 / a3 + wr)) =
          lam * ((-b0 * a1 + b1 * a0 + wq * a0 * a1) * (-b2 * a3 + b3 * a2 + wr * a2 * a3)) := by
        intro a0 a1 a2 a3 b0 b1 b2 b3 wq wr ha0' ha1' ha2' ha3'
        field_simp [ha0', ha1', ha2', ha3']; ring
      exact hclear _ _ _ _ _ _ _ _ _ _ (hαt _) (hαt _) (hαt _) (hαt _)
    dsimp only [fB_mv]
    rw [Polynomial.map_add, map_evUT_zeroFacePolyUT]
    by_cases hj : v₀.1 j = true
    · have hjk : j = k := by
        rcases hj_ok with rfl | rfl
        · exact absurd hj (by rw [hk0_f]; decide)
        · rfl
      subst hjk
      simp only [hj, ↓reduceIte, true_and, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
        Polynomial.map_X, evUT_X, map_evUT_zeroFacePolyUT]
      have hup0 : zeroTopCoeff (pderiv (faceProj4 v₀ j) P) x₁ x₂ x₃ ∅ ∅ = 0 := by
        rcases hr12 with rfl | rfl
        · exact hk_up_r1 hj rfl
        · exact hk_up_r2 hj rfl
      have hup_van : ∀ W M, W.card + M.card < 1 →
          zeroTopCoeff (pderiv (faceProj4 v₀ j) P) x₁ x₂ x₃ W M = 0 := fun W M hlt ↦ by
        have hW0 : W = ∅ := Finset.card_eq_zero.mp (by omega)
        have hM0 : M = ∅ := Finset.card_eq_zero.mp (by omega)
        subst hW0; subst hM0; exact hup0
      have hup := zeroFacePoly_coeff_le (Q := pderiv (faceProj4 v₀ j) P) x₁ x₂ x₃
        (fun s ↦ u (faceW2Edge j s))
        (fun m ↦ (qA_mv (j.succAbove m)).map (evUT u t))
        (fun m ↦ (qB_mv (j.succAbove m)).map (evUT u t))
        (fun m ↦ αt (j.succAbove m)) (fun m ↦ βt (j.succAbove m))
        (fun m ↦ hαt _) (fun m ↦ hqA0 _) (fun m ↦ hqB0 _) (fun m ↦ hqB1 _) 1 hup_van
      rcases hr12 with rfl | rfl
      · simp only [↓reduceIte, pow_one, Polynomial.coeff_add, mul_assoc, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_mul_zero, Polynomial.coeff_X_mul]
        exact ⟨by rw [hmain.1 0 (by decide)]; ring,
               by rw [hmain.1 1 (by decide), hup.1 0 (by decide)]; ring,
               by rw [hmain.2, hmain2, hup.2]; dsimp only [αt, βt]; ring⟩
      · simp only [show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Polynomial.coeff_add, mul_assoc,
          Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', le_refl, ↓reduceIte]
        exact ⟨by rw [hmain.1 0 (by decide)]; simp,
               by rw [hmain.1 1 (by decide)]; simp,
               by rw [hmain.2, hmain2, show (2 : ℕ) - 2 = 0 by decide, hup.1 0 (by decide)]; dsimp only [αt, βt]; ring⟩
    · simp only [hj, Bool.false_eq_true, ↓reduceIte, false_and, Polynomial.map_zero, add_zero]
      exact ⟨hmain.1 0 (by decide), hmain.1 1 (by decide), by rw [hmain.2, hmain2]⟩
  -- For EVERY generic `u` with `∀ j, eval u (paFace a j) ≠ 0` and `eval u (G₂ k₀) ≠ 0`,
  -- extract the `t¹`-coefficient of `(fB_mv k₀).coeff 2 * (fQ_mv k).coeff d = (fB_mv k).coeff 2 * (fQ_mv k₀).coeff d`!
  let B0_poly (j : Fin 5) : MvPolynomial Edge5 K := ((fB_mv j).coeff 2).coeff 0
  let B1_poly (j : Fin 5) : MvPolynomial Edge5 K := ((fB_mv j).coeff 2).coeff 1
  let Q0_poly (j : Fin 5) : MvPolynomial Edge5 K := ((fQ_mv j).coeff d).coeff 0
  let Q1_poly (j : Fin 5) : MvPolynomial Edge5 K := ((fQ_mv j).coeff d).coeff 1
  -- Identify `B0_poly, B1_poly, Q0_poly` as exact `MvPolynomial Edge5 K` identities!
  have hP_pa_ne : (∏ j : Fin 5, paFace a j : MvPolynomial Edge5 K) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ paFace_ne_zero ha_ne j
  have hB01_eq (j : Fin 5) (hj_ok : j = k₀ ∨ j = k) :
      B0_poly j = (∏ m : Fin 4, paFace a (j.succAbove m)) * paDvdFaceG 2 CB 0 1 c j ∧
      B1_poly j = B1 j := by
    have hcoeff_u (u : Edge5 → K) (hα0 : ∀ i : Fin 5, eval u (paFace a i) ≠ 0) :
        eval u (B0_poly j) = eval u ((∏ m : Fin 4, paFace a (j.succAbove m)) * paDvdFaceG 2 CB 0 1 c j) ∧
        eval u (B1_poly j) = eval u (B1 j) := by
      let pB : Polynomial K := ((fB_mv j).coeff 2).map (MvPolynomial.eval u)
      -- Construct the explicit polynomial in `t` matching `pB` at infinitely many `t`!
      let αp (i : Fin 5) : Polynomial K := Polynomial.C (eval u (paFace a i)) + Polynomial.C (eval u (α1 i)) * Polynomial.X
      let βp (i : Fin 5) : Polynomial K := Polynomial.C (eval u (qbFace p₁ p₂ i)) + Polynomial.C (eval u (β1 i)) * Polynomial.X
      let P1t : Polynomial K :=
        -βp (j.succAbove 0) * αp (j.succAbove 1) + βp (j.succAbove 1) * αp (j.succAbove 0) +
        Polynomial.C (c * ∑ s : Fin 6, hq s * u (faceW2Edge j s)) * αp (j.succAbove 0) * αp (j.succAbove 1)
      let P2t : Polynomial K :=
        -βp (j.succAbove 2) * αp (j.succAbove 3) + βp (j.succAbove 3) * αp (j.succAbove 2) +
        Polynomial.C (c * ∑ s : Fin 6, hr s * u (faceW2Edge j s)) * αp (j.succAbove 2) * αp (j.succAbove 3)
      let Lup_t : Polynomial K :=
        if v₀.1 j = true ∧ r = 1 then
          Polynomial.X *
            ((∑ s : Fin 6, Polynomial.C (zeroTopCoeff (pderiv (faceProj4 v₀ j) P) x₁ x₂ x₃ {s} ∅ * u (faceW2Edge j s)) *
                ∏ m : Fin 4, αp (j.succAbove m)) +
             (∑ m : Fin 4, Polynomial.C (zeroTopCoeff (pderiv (faceProj4 v₀ j) P) x₁ x₂ x₃ ∅ {m}) *
                (-βp (j.succAbove m)) * ∏ m' ∈ Finset.univ.erase m, αp (j.succAbove m')))
        else 0
      let pRHS : Polynomial K := Polynomial.C lam * (P1t * P2t) + Lup_t
      have hp_eq : pB = pRHS := by
        let badT : Polynomial K := ∏ i : Fin 5, αp i
        have hbadT_ne : badT ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦
          hα0 i (by have := congrArg (fun q : Polynomial K ↦ q.eval 0) h0; simpa [αp] using this)
        by_contra hne
        have hsub : (Set.univ : Set K) ⊆ ((pB - pRHS).roots.toFinset ∪ badT.roots.toFinset : Finset K) := by
          intro t _
          by_cases hb : badT.eval t = 0
          · exact Finset.mem_coe.mpr (Finset.mem_union_right _
              (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hbadT_ne).mpr hb)))
          · have hαt : ∀ i : Fin 5, eval u (paFace a i) + t * eval u (α1 i) ≠ 0 := fun i hi ↦ hb (by
              simp only [badT, Polynomial.eval_prod]
              refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
              simp only [αp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
              linear_combination hi)
            have hval := (hfB_van_ut j hj_ok u t hαt).2.2
            have hlhs : pB.eval t = ((fB_mv j).map (evUT u t)).coeff 2 := by
              rw [Polynomial.coeff_map]; rfl
            have hrhs : pRHS.eval t =
                lam *
                  ((-(eval u (qbFace p₁ p₂ (j.succAbove 0)) + t * eval u (β1 (j.succAbove 0))) *
                      (eval u (paFace a (j.succAbove 1)) + t * eval u (α1 (j.succAbove 1))) +
                    (eval u (qbFace p₁ p₂ (j.succAbove 1)) + t * eval u (β1 (j.succAbove 1))) *
                      (eval u (paFace a (j.succAbove 0)) + t * eval u (α1 (j.succAbove 0))) +
                    (c * ∑ s : Fin 6, hq s * u (faceW2Edge j s)) *
                      (eval u (paFace a (j.succAbove 0)) + t * eval u (α1 (j.succAbove 0))) *
                      (eval u (paFace a (j.succAbove 1)) + t * eval u (α1 (j.succAbove 1)))) *
                   (-(eval u (qbFace p₁ p₂ (j.succAbove 2)) + t * eval u (β1 (j.succAbove 2))) *
                      (eval u (paFace a (j.succAbove 3)) + t * eval u (α1 (j.succAbove 3))) +
                    (eval u (qbFace p₁ p₂ (j.succAbove 3)) + t * eval u (β1 (j.succAbove 3))) *
                      (eval u (paFace a (j.succAbove 2)) + t * eval u (α1 (j.succAbove 2))) +
                    (c * ∑ s : Fin 6, hr s * u (faceW2Edge j s)) *
                      (eval u (paFace a (j.succAbove 2)) + t * eval u (α1 (j.succAbove 2))) *
                      (eval u (paFace a (j.succAbove 3)) + t * eval u (α1 (j.succAbove 3))))) +
                if v₀.1 j = true ∧ r = 1 then
                  t * (∏ m : Fin 4, (eval u (paFace a (j.succAbove m)) + t * eval u (α1 (j.succAbove m)))) *
                    faceG 1 (zeroTopCoeff (pderiv (faceProj4 v₀ j) P) x₁ x₂ x₃) (fun s ↦ u (faceW2Edge j s))
                      (fun m ↦ -(eval u (qbFace p₁ p₂ (j.succAbove m)) + t * eval u (β1 (j.succAbove m))) /
                        (eval u (paFace a (j.succAbove m)) + t * eval u (α1 (j.succAbove m))))
                else 0 := by
              have hev_α (i : Fin 5) : (αp i).eval t = eval u (paFace a i) + t * eval u (α1 i) := by
                simp only [αp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; ring
              have hev_β (i : Fin 5) : (βp i).eval t = eval u (qbFace p₁ p₂ i) + t * eval u (β1 i) := by
                simp only [βp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; ring
              simp only [pRHS, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
                P1t, P2t, Polynomial.eval_neg, hev_α, hev_β]
              congr 1
              dsimp only [Lup_t]
              split_ifs with hcond
              · simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add,
                  Polynomial.eval_finsetSum, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_neg,
                  hev_α, hev_β]
                rw [mul_assoc]; congr 1
                -- Expand `faceG 1` into `|W|=1, M=∅` plus `W=∅, |M|=1`:
                have hfg1 : faceG 1 (zeroTopCoeff (pderiv (faceProj4 v₀ j) P) x₁ x₂ x₃)
                    (fun s ↦ u (faceW2Edge j s))
                    (fun m ↦ -(eval u (qbFace p₁ p₂ (j.succAbove m)) + t * eval u (β1 (j.succAbove m))) /
                      (eval u (paFace a (j.succAbove m)) + t * eval u (α1 (j.succAbove m)))) =
                    (∑ s : Fin 6, zeroTopCoeff (pderiv (faceProj4 v₀ j) P) x₁ x₂ x₃ {s} ∅ * u (faceW2Edge j s)) +
                    (∑ m : Fin 4, zeroTopCoeff (pderiv (faceProj4 v₀ j) P) x₁ x₂ x₃ ∅ {m} *
                      (-(eval u (qbFace p₁ p₂ (j.succAbove m)) + t * eval u (β1 (j.succAbove m))) /
                        (eval u (paFace a (j.succAbove m)) + t * eval u (α1 (j.succAbove m))))) := by
                  unfold faceG
                  have hsplit (W : Finset (Fin 6)) :
                      (∑ M : Finset (Fin 4), if W.card + M.card = 1 then
                        zeroTopCoeff (pderiv (faceProj4 v₀ j) P) x₁ x₂ x₃ W M *
                          (∏ s ∈ W, u (faceW2Edge j s)) *
                          (∏ m ∈ M, -(eval u (qbFace p₁ p₂ (j.succAbove m)) + t * eval u (β1 (j.succAbove m))) /
                            (eval u (paFace a (j.succAbove m)) + t * eval u (α1 (j.succAbove m))))
                        else (0 : K)) =
                      (if W.card = 1 then zeroTopCoeff (pderiv (faceProj4 v₀ j) P) x₁ x₂ x₃ W ∅ * ∏ s ∈ W, u (faceW2Edge j s) else 0) +
                      (if W.card = 0 then ∑ m : Fin 4, zeroTopCoeff (pderiv (faceProj4 v₀ j) P) x₁ x₂ x₃ ∅ {m} *
                        (-(eval u (qbFace p₁ p₂ (j.succAbove m)) + t * eval u (β1 (j.succAbove m))) /
                          (eval u (paFace a (j.succAbove m)) + t * eval u (α1 (j.succAbove m)))) else 0) := by
                    by_cases h1 : W.card = 1
                    · simp only [h1, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, add_zero]
                      rw [Finset.sum_eq_single (∅ : Finset (Fin 4))]
                      · simp
                      · intro M _ hM; rw [ite_eq_right]; intro hc; exact hM (Finset.card_eq_zero.mp (by omega))
                      · intro h; exact absurd (Finset.mem_univ ∅) h
                    · by_cases h0 : W.card = 0
                      · obtain rfl := Finset.card_eq_zero.mp h0
                        simp only [Finset.card_empty, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, zero_add]
                        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun m : Fin 4 ↦ ({m} : Finset (Fin 4))))]
                        · rw [Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
                          refine Finset.sum_congr rfl fun m _ ↦ by simp
                        · intro M _ hnot; rw [ite_eq_right]; intro hc
                          obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp (by omega : M.card = 1)
                          exact hnot (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩)
                      · simp only [h1, h0, ↓reduceIte, add_zero]
                        refine Finset.sum_eq_zero fun M _ ↦ by rw [ite_eq_right]; omega
                  simp_rw [hsplit, Finset.sum_add_distrib]
                  congr 1
                  · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun s : Fin 6 ↦ ({s} : Finset (Fin 6))))]
                    · rw [Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
                      refine Finset.sum_congr rfl fun s _ ↦ by simp
                    · intro W _ hnot; rw [ite_eq_right]; intro hc
                      obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hc
                      exact hnot (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩)
                  · rw [Finset.sum_eq_single (∅ : Finset (Fin 6))]
                    · simp
                    · intro W _ hW; rw [ite_eq_right]; intro hc; exact hW (Finset.card_eq_zero.mp hc)
                    · intro h; exact absurd (Finset.mem_univ ∅) h
                rw [hfg1, mul_add, Finset.mul_sum, Finset.mul_sum]
                congr 1
                · refine Finset.sum_congr rfl fun s _ ↦ by ring
                · refine Finset.sum_congr rfl fun m _ ↦ ?_
                  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]
                  have hm := hαt (j.succAbove m)
                  field_simp [hm]
              · simp
            exact Finset.mem_coe.mpr (Finset.mem_union_left _
              (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (sub_ne_zero.mpr hne)).mpr
                (by change (pB - pRHS).eval t = 0; rw [Polynomial.eval_sub, hlhs, hrhs, hval, sub_self]))))
        exact Set.infinite_univ ((Finset.finite_toSet _).subset hsub)
      have hqb_rel (i : Fin 5) : eval u (qbFace p₁ p₂ i) = -eval u (rLin 0 1 c i) * eval u (paFace a i) := by
        have h := congrArg (MvPolynomial.eval u) (qbFace_eq_neg_rLin_mul_paFace hfac i)
        simpa [map_mul, map_neg] using h
      constructor
      · have hc0 := congrArg (fun q : Polynomial K ↦ q.coeff 0) hp_eq
        have hl : pB.coeff 0 = eval u (B0_poly j) := Polynomial.coeff_map (MvPolynomial.eval u) 0
        rw [hl] at hc0; rw [hc0]
        have hLup0 : Lup_t.coeff 0 = 0 := by dsimp only [Lup_t]; split_ifs <;> simp
        simp only [pRHS, P1t, P2t, αp, βp, Polynomial.coeff_add,
          Polynomial.mul_coeff_zero, Polynomial.coeff_neg, Polynomial.coeff_C, ↓reduceIte,
          Polynomial.coeff_X_zero, mul_zero, add_zero, hLup0, hqb_rel]
        have hevG2 := eval_paDvdFaceG_direct 2 CB 0 1 c j u
        rw [faceG_two_eq_mul_of_fac01 hCB33 hCB23 hCB22] at hevG2
        rw [map_mul, map_prod, hevG2, Fin.prod_univ_four]; ring
      · have hc1 := congrArg (fun q : Polynomial K ↦ q.coeff 1) hp_eq
        have hl : pB.coeff 1 = eval u (B1_poly j) := Polynomial.coeff_map (MvPolynomial.eval u) 1
        rw [hl] at hc1; rw [hc1]
        have hα_c0 (i : Fin 5) : (αp i).coeff 0 = eval u (paFace a i) := by simp [αp]
        have hα_c1 (i : Fin 5) : (αp i).coeff 1 = eval u (α1 i) := by simp [αp]
        have hβ_c0 (i : Fin 5) : (βp i).coeff 0 = -eval u (rLin 0 1 c i) * eval u (paFace a i) := by
          simp [βp, hqb_rel]
        have hβ_c1 (i : Fin 5) : (βp i).coeff 1 = eval u (β1 i) := by simp [βp]
        have hP1_0 : P1t.coeff 0 =
            eval u (paFace a (j.succAbove 0)) * eval u (paFace a (j.succAbove 1)) *
              (eval u (rLin 0 1 c (j.succAbove 0)) - eval u (rLin 0 1 c (j.succAbove 1)) +
                c * ∑ s : Fin 6, hq s * u (faceW2Edge j s)) := by
          simp only [P1t, Polynomial.coeff_add, Polynomial.mul_coeff_zero, Polynomial.coeff_neg,
            Polynomial.coeff_C_zero, hα_c0, hβ_c0]; ring
        have hP2_0 : P2t.coeff 0 =
            eval u (paFace a (j.succAbove 2)) * eval u (paFace a (j.succAbove 3)) *
              (eval u (rLin 0 1 c (j.succAbove 2)) - eval u (rLin 0 1 c (j.succAbove 3)) +
                c * ∑ s : Fin 6, hr s * u (faceW2Edge j s)) := by
          simp only [P2t, Polynomial.coeff_add, Polynomial.mul_coeff_zero, Polynomial.coeff_neg,
            Polynomial.coeff_C_zero, hα_c0, hβ_c0]; ring
        have hP1_1 : P1t.coeff 1 =
            (-(eval u (β1 (j.succAbove 0)) + eval u (rLin 0 1 c (j.succAbove 0)) * eval u (α1 (j.succAbove 0))) *
                eval u (paFace a (j.succAbove 1)) +
              (eval u (β1 (j.succAbove 1)) + eval u (rLin 0 1 c (j.succAbove 1)) * eval u (α1 (j.succAbove 1))) *
                eval u (paFace a (j.succAbove 0))) +
            (eval u (α1 (j.succAbove 0)) * eval u (paFace a (j.succAbove 1)) +
              eval u (paFace a (j.succAbove 0)) * eval u (α1 (j.succAbove 1))) *
              (eval u (rLin 0 1 c (j.succAbove 0)) - eval u (rLin 0 1 c (j.succAbove 1)) +
                c * ∑ s : Fin 6, hq s * u (faceW2Edge j s)) := by
          simp only [P1t, Polynomial.coeff_add, poly_coeff_mul_one, Polynomial.coeff_neg, Polynomial.mul_coeff_zero,
            Polynomial.coeff_C, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
            hα_c0, hα_c1, hβ_c0, hβ_c1]
          ring
        have hP2_1 : P2t.coeff 1 =
            (-(eval u (β1 (j.succAbove 2)) + eval u (rLin 0 1 c (j.succAbove 2)) * eval u (α1 (j.succAbove 2))) *
                eval u (paFace a (j.succAbove 3)) +
              (eval u (β1 (j.succAbove 3)) + eval u (rLin 0 1 c (j.succAbove 3)) * eval u (α1 (j.succAbove 3))) *
                eval u (paFace a (j.succAbove 2))) +
            (eval u (α1 (j.succAbove 2)) * eval u (paFace a (j.succAbove 3)) +
              eval u (paFace a (j.succAbove 2)) * eval u (α1 (j.succAbove 3))) *
              (eval u (rLin 0 1 c (j.succAbove 2)) - eval u (rLin 0 1 c (j.succAbove 3)) +
                c * ∑ s : Fin 6, hr s * u (faceW2Edge j s)) := by
          simp only [P2t, Polynomial.coeff_add, poly_coeff_mul_one, Polynomial.coeff_neg, Polynomial.mul_coeff_zero,
            Polynomial.coeff_C, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte,
            hα_c0, hα_c1, hβ_c0, hβ_c1]
          ring
        have hmul1 : (Polynomial.C lam * (P1t * P2t)).coeff 1 = eval u (b1ShiftPoly01 a c lam hq hr α1 β1 j) := by
          rw [Polynomial.coeff_C_mul, poly_coeff_mul_one, hP1_0, hP1_1, hP2_0, hP2_1]
          simp only [b1ShiftPoly01, map_mul, map_add, map_sub, map_neg, map_sum, eval_C, eval_X]
          ring
        rw [Polynomial.coeff_add, hmul1]
        change eval u (b1ShiftPoly01 a c lam hq hr α1 β1 j) + Lup_t.coeff 1 =
          eval u (b1ShiftPoly01 a c lam hq hr α1 β1 j +
            if v₀.1 j = true ∧ r = 1 then
              (∏ m : Fin 4, paFace a (j.succAbove m)) *
                paDvdFaceG 1 (zeroTopCoeff (pderiv (faceProj4 v₀ j) P) x₁ x₂ x₃) 0 1 c j
            else 0)
        rw [map_add]
        refine congrArg (eval u (b1ShiftPoly01 a c lam hq hr α1 β1 j) + ·) ?_
        dsimp only [Lup_t]
        split_ifs with hcond
        · rw [Polynomial.coeff_X_mul, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
            Polynomial.finsetSum_coeff]
          have hprod0 (S : Finset (Fin 4)) : (∏ m ∈ S, αp (j.succAbove m)).coeff 0 =
              ∏ m ∈ S, eval u (paFace a (j.succAbove m)) := by
            rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
            refine Finset.prod_congr rfl fun m _ ↦ ?_
            rw [← Polynomial.coeff_zero_eq_eval_zero, hα_c0]
          simp only [Polynomial.mul_coeff_zero, Polynomial.coeff_C_zero, Polynomial.coeff_neg,
            hprod0, hβ_c0]
          rw [map_mul, map_prod, eval_paDvdFaceG_direct 1 _ 0 1 c j u]
          have hfg1 : faceG 1 (zeroTopCoeff (pderiv (faceProj4 v₀ j) P) x₁ x₂ x₃)
              (fun s ↦ u (faceW2Edge j s)) (fun m ↦ eval u (rLin 0 1 c (j.succAbove m))) =
              (∑ s : Fin 6, zeroTopCoeff (pderiv (faceProj4 v₀ j) P) x₁ x₂ x₃ {s} ∅ * u (faceW2Edge j s)) +
              (∑ m : Fin 4, zeroTopCoeff (pderiv (faceProj4 v₀ j) P) x₁ x₂ x₃ ∅ {m} *
                eval u (rLin 0 1 c (j.succAbove m))) := by
            unfold faceG
            have hsplit (W : Finset (Fin 6)) :
                (∑ M : Finset (Fin 4), if W.card + M.card = 1 then
                  zeroTopCoeff (pderiv (faceProj4 v₀ j) P) x₁ x₂ x₃ W M *
                    (∏ s ∈ W, u (faceW2Edge j s)) *
                    (∏ m ∈ M, eval u (rLin 0 1 c (j.succAbove m)))
                  else (0 : K)) =
                (if W.card = 1 then zeroTopCoeff (pderiv (faceProj4 v₀ j) P) x₁ x₂ x₃ W ∅ * ∏ s ∈ W, u (faceW2Edge j s) else 0) +
                (if W.card = 0 then ∑ m : Fin 4, zeroTopCoeff (pderiv (faceProj4 v₀ j) P) x₁ x₂ x₃ ∅ {m} *
                  eval u (rLin 0 1 c (j.succAbove m)) else 0) := by
              by_cases h1 : W.card = 1
              · simp only [h1, ↓reduceIte, show (1 : ℕ) ≠ 0 by decide, add_zero]
                rw [Finset.sum_eq_single (∅ : Finset (Fin 4))]
                · simp
                · intro M _ hM; rw [ite_eq_right]; intro hc; exact hM (Finset.card_eq_zero.mp (by omega))
                · intro h; exact absurd (Finset.mem_univ ∅) h
              · by_cases h0 : W.card = 0
                · obtain rfl := Finset.card_eq_zero.mp h0
                  simp only [Finset.card_empty, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, zero_add]
                  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun m : Fin 4 ↦ ({m} : Finset (Fin 4))))]
                  · rw [Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
                    refine Finset.sum_congr rfl fun m _ ↦ by simp
                  · intro M _ hnot; rw [ite_eq_right]; intro hc
                    obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp (by omega : M.card = 1)
                    exact hnot (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩)
                · simp only [h1, h0, ↓reduceIte, add_zero]
                  refine Finset.sum_eq_zero fun M _ ↦ by rw [ite_eq_right]; omega
            simp_rw [hsplit, Finset.sum_add_distrib]
            refine congrArg₂ (· + ·) ?_ ?_
            · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun s : Fin 6 ↦ ({s} : Finset (Fin 6))))]
              · rw [Finset.sum_image (fun a _ b _ h ↦ Finset.singleton_injective h)]
                refine Finset.sum_congr rfl fun s _ ↦ by simp
              · intro W _ hnot; rw [ite_eq_right]; intro hc
                obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hc
                exact hnot (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, rfl⟩)
            · rw [Finset.sum_eq_single (∅ : Finset (Fin 6))]
              · simp
              · intro W _ hW; rw [ite_eq_right]; intro hc; exact hW (Finset.card_eq_zero.mp hc)
              · intro h; exact absurd (Finset.mem_univ ∅) h
          rw [hfg1, mul_add, Finset.mul_sum, Finset.mul_sum]
          refine congrArg₂ (· + ·) ?_ ?_
          · refine Finset.sum_congr rfl fun s _ ↦ by ring
          · refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ m)]; ring
        · simp
    have hlift (X Y : MvPolynomial Edge5 K)
        (heq : ∀ u : Edge5 → K, (∀ i : Fin 5, eval u (paFace a i) ≠ 0) → eval u X = eval u Y) :
        X = Y := by
      suffices hD : X - Y = 0 from sub_eq_zero.mp hD
      have hmul : (X - Y) * (∏ i : Fin 5, paFace a i) = 0 := by
        apply MvPolynomial.funext; intro u; rw [map_mul, map_sub, map_zero]
        by_cases hα0 : ∀ i : Fin 5, eval u (paFace a i) ≠ 0
        · rw [heq u hα0, sub_self, zero_mul]
        · push Not at hα0; obtain ⟨i, hi⟩ := hα0
          rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero]
      exact (mul_eq_zero.mp hmul).resolve_right hP_pa_ne
    exact ⟨hlift _ _ fun u hα0 ↦ (hcoeff_u u hα0).1, hlift _ _ fun u hα0 ↦ (hcoeff_u u hα0).2⟩
  have hQ0_eq (j : Fin 5) :
      Q0_poly j = (∏ m : Fin 4, paFace a (j.succAbove m)) * paDvdFaceG d CQ 0 1 c j := by
    suffices hD : Q0_poly j - (∏ m : Fin 4, paFace a (j.succAbove m)) * paDvdFaceG d CQ 0 1 c j = 0 from
      sub_eq_zero.mp hD
    have hmul : (Q0_poly j - (∏ m : Fin 4, paFace a (j.succAbove m)) * paDvdFaceG d CQ 0 1 c j) *
        (∏ i : Fin 5, paFace a i) = 0 := by
      apply MvPolynomial.funext; intro u; rw [map_mul, map_sub, map_zero]
      by_cases hα0 : ∀ i : Fin 5, eval u (paFace a i) ≠ 0
      · have hval : eval u (Q0_poly j) = ((fQ_mv j).map (evUT u 0)).coeff d := by
          rw [Polynomial.coeff_map]; dsimp only [Q0_poly, evUT]; simp [Polynomial.coeff_zero_eq_eval_zero]
        have hfQ0 : (fQ_mv j).map (evUT u 0) =
            zeroFacePoly Q x₁ x₂ x₃ (fun s ↦ u (faceW2Edge j s))
              (fun m ↦ (qA_mv (j.succAbove m)).map (evUT u 0))
              (fun m ↦ (qB_mv (j.succAbove m)).map (evUT u 0)) := by
          dsimp only [fQ_mv]; rw [Polynomial.map_add, map_evUT_zeroFacePolyUT]
          split_ifs <;> simp
        have hqA0 (i : Fin 5) : ((qA_mv i).map (evUT u 0)).eval 0 = eval u (paFace a i) := by
          rw [← Polynomial.coeff_zero_eq_eval_zero]
          dsimp only [qA_mv]
          rw [Polynomial.map_add, map_evUT_liftEps, map_evUT_liftEpsT, Polynomial.coeff_add,
            Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.coeff_map, hqA0_c0, zero_mul, add_zero]
        have hqB0 (i : Fin 5) : ((qB_mv i).map (evUT u 0)).eval 0 = 0 := by
          rw [← Polynomial.coeff_zero_eq_eval_zero]
          simp [qB_mv, qB0_mv, map_evUT_liftEps, map_evUT_liftEpsT]
        have hqB1 (i : Fin 5) : ((qB_mv i).map (evUT u 0)).coeff 1 = eval u (qbFace p₁ p₂ i) := by
          simp [qB_mv, qB0_mv, map_evUT_liftEps, map_evUT_liftEpsT]
        have hc := (zeroFacePoly_coeff_le x₁ x₂ x₃ (fun s ↦ u (faceW2Edge j s))
          (fun m ↦ (qA_mv (j.succAbove m)).map (evUT u 0))
          (fun m ↦ (qB_mv (j.succAbove m)).map (evUT u 0))
          (fun m ↦ eval u (paFace a (j.succAbove m)))
          (fun m ↦ eval u (qbFace p₁ p₂ (j.succAbove m)))
          (fun m ↦ hα0 _) (fun m ↦ hqA0 _) (fun m ↦ hqB0 _) (fun m ↦ hqB1 _) d hCQ_van).2
        have hr_eq : (fun m : Fin 4 ↦ -eval u (qbFace p₁ p₂ (j.succAbove m)) / eval u (paFace a (j.succAbove m))) =
            fun m ↦ eval u (rLin 0 1 c (j.succAbove m)) := funext fun m ↦ neg_qb_div_pa_eq_eval_rLin hfac _ u (hα0 _)
        rw [hval, hfQ0, hc, hr_eq, map_mul, map_prod, eval_paDvdFaceG_direct d CQ 0 1 c j u, sub_self, zero_mul]
      · push Not at hα0; obtain ⟨i, hi⟩ := hα0
        rw [map_prod, Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_right hP_pa_ne
  -- Now prove the exact `MvPolynomial Edge5 K` identity
  -- `B1_poly k₀ * Q0_poly k + B0_poly k₀ * Q1_poly k = B1_poly k * Q0_poly k₀ + B0_poly k * Q1_poly k₀`!
  let E_poly : MvPolynomial Edge5 K :=
    B1_poly k₀ * Q0_poly k + B0_poly k₀ * Q1_poly k - (B1_poly k * Q0_poly k₀ + B0_poly k * Q1_poly k₀)
  have hE0 : E_poly = 0 := by
    have hmul : E_poly * ((∏ i : Fin 5, paFace a i) * paDvdFaceG 2 CB 0 1 c k₀) = 0 := by
      apply MvPolynomial.funext; intro u; rw [map_mul, map_zero]
      by_cases hgood : (∀ i : Fin 5, eval u (paFace a i) ≠ 0) ∧ eval u (paDvdFaceG 2 CB 0 1 c k₀) ≠ 0
      · rcases hgood with ⟨hα0, hG20⟩
        -- For infinitely many `t : K`, `(fB_k k₀).coeff 2 * (fQ_k k).coeff d = (fB_k k).coeff 2 * (fQ_k k₀).coeff d`!
        let pLHS : Polynomial K := ((fB_mv k₀).coeff 2 * (fQ_mv k).coeff d).map (MvPolynomial.eval u)
        let pRHS : Polynomial K := ((fB_mv k).coeff 2 * (fQ_mv k₀).coeff d).map (MvPolynomial.eval u)
        have hp_eq : pLHS = pRHS := by
          let badT : Polynomial K :=
            ((fB_mv k₀).coeff 2).map (MvPolynomial.eval u) *
            ∏ i : Fin 5, (Polynomial.C (eval u (paFace a i)) + Polynomial.C (eval u (α1 i)) * Polynomial.X)
          have hbadT_ne : badT ≠ 0 := by
            refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun i _ h0 ↦
              hα0 i (by have := congrArg (fun q : Polynomial K ↦ q.eval 0) h0; simpa using this))
            intro h0
            have hc0 := congrArg (fun q : Polynomial K ↦ q.coeff 0) h0
            rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hc0
            change eval u (B0_poly k₀) = 0 at hc0
            rw [(hB01_eq k₀ (Or.inl rfl)).1, map_mul, map_prod] at hc0
            exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun m _ ↦ hα0 _) hG20 hc0
          by_contra hne
          have hsub : (Set.univ : Set K) ⊆ ((pLHS - pRHS).roots.toFinset ∪ badT.roots.toFinset : Finset K) := by
            intro t _
            by_cases hb : badT.eval t = 0
            · exact Finset.mem_coe.mpr (Finset.mem_union_right _
                (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hbadT_ne).mpr hb)))
            · have hαt : ∀ i : Fin 5, eval u (paFace a i) + t * eval u (α1 i) ≠ 0 := fun i hi ↦ hb (by
                simp only [badT, Polynomial.eval_mul, Polynomial.eval_prod]
                rw [Finset.prod_eq_zero (Finset.mem_univ i)
                  (by simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; linear_combination hi),
                  mul_zero])
              have hBk0_ne : ((fB_mv k₀).map (evUT u t)).coeff 2 ≠ 0 := fun h0 ↦ hb (by
                simp only [badT, Polynomial.eval_mul]
                have heq : (((fB_mv k₀).coeff 2).map (MvPolynomial.eval u)).eval t =
                    ((fB_mv k₀).map (evUT u t)).coeff 2 := by rw [Polynomial.coeff_map]; rfl
                rw [heq, h0, zero_mul])
              have hcr := hcross_ut u t hαt
              have hBk0_van := hfB_van_ut k₀ (Or.inl rfl) u t hαt
              have hBk_van := hfB_van_ut k (Or.inr rfl) u t hαt
              have hQk0_van : ∀ n < d, ((fQ_mv k₀).map (evUT u t)).coeff n = 0 := by
                have hfQ0 : (fQ_mv k₀).map (evUT u t) =
                    zeroFacePoly Q x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k₀ s))
                      (fun m ↦ (qA_mv (k₀.succAbove m)).map (evUT u t))
                      (fun m ↦ (qB_mv (k₀.succAbove m)).map (evUT u t)) := by
                  simp [fQ_mv, hk0_f, map_evUT_zeroFacePolyUT]
                rw [hfQ0]
                refine (zeroFacePoly_coeff_le x₁ x₂ x₃ (fun s ↦ u (faceW2Edge k₀ s)) _ _
                  (fun m ↦ eval u (paFace a (k₀.succAbove m)) + t * eval u (α1 (k₀.succAbove m)))
                  (fun m ↦ eval u (qbFace p₁ p₂ (k₀.succAbove m)) + t * eval u (β1 (k₀.succAbove m)))
                  (fun m ↦ hαt _)
                  (fun m ↦ by
                    rw [← Polynomial.coeff_zero_eq_eval_zero]
                    dsimp only [qA_mv]
                    rw [Polynomial.map_add, map_evUT_liftEps, map_evUT_liftEpsT, Polynomial.coeff_add,
                      Polynomial.coeff_map, Polynomial.coeff_C_mul, Polynomial.coeff_map, hqA0_c0, hqA1_c0])
                  (fun m ↦ by
                    rw [← Polynomial.coeff_zero_eq_eval_zero]
                    simp [qB_mv, qB0_mv, map_evUT_liftEps, map_evUT_liftEpsT, hqB1_c0])
                  (fun m ↦ by
                    simp [qB_mv, qB0_mv, map_evUT_liftEps, map_evUT_liftEpsT, hqB1_c1]) d hCQ_van).1
              -- Strong induction kills `((fQ_mv k).map (evUT u t)).coeff n = 0` for all `n < d`!
              have hQk_van : ∀ n < d, ((fQ_mv k).map (evUT u t)).coeff n = 0 := by
                intro n; induction n using Nat.strong_induction_on with
                | ind n ih =>
                  intro hn
                  have hcn := congrArg (fun p : Polynomial K ↦ p.coeff (2 + n)) hcr
                  rw [Polynomial.coeff_mul, Polynomial.coeff_mul] at hcn
                  have hlhs : (∑ x ∈ Finset.antidiagonal (2 + n),
                      ((fB_mv k₀).map (evUT u t)).coeff x.1 * ((fQ_mv k).map (evUT u t)).coeff x.2) =
                      ((fB_mv k₀).map (evUT u t)).coeff 2 * ((fQ_mv k).map (evUT u t)).coeff n := by
                    rw [Finset.sum_eq_single (2, n)]
                    · intro x hx hne; rw [Finset.mem_antidiagonal] at hx
                      by_cases h1 : x.1 < 2
                      · have : x.1 = 0 ∨ x.1 = 1 := by omega
                        rcases this with h0 | h1'
                        · rw [h0, hBk0_van.1, zero_mul]
                        · rw [h1', hBk0_van.2.1, zero_mul]
                      · have hx2 : x.2 < n := by
                          by_contra hge; exact hne (Prod.ext (by omega) (by omega))
                        rw [ih x.2 hx2 (by omega), mul_zero]
                    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (rfl : 2 + n = 2 + n)) h
                  have hrhs : (∑ x ∈ Finset.antidiagonal (2 + n),
                      ((fB_mv k).map (evUT u t)).coeff x.1 * ((fQ_mv k₀).map (evUT u t)).coeff x.2) = 0 := by
                    refine Finset.sum_eq_zero fun x hx ↦ ?_
                    rw [Finset.mem_antidiagonal] at hx
                    by_cases h1 : x.1 < 2
                    · have : x.1 = 0 ∨ x.1 = 1 := by omega
                      rcases this with h0 | h1'
                      · rw [h0, hBk_van.1, zero_mul]
                      · rw [h1', hBk_van.2.1, zero_mul]
                    · rw [hQk0_van x.2 (by omega), mul_zero]
                  rw [hlhs, hrhs] at hcn
                  exact (mul_eq_zero.mp hcn).resolve_left hBk0_ne
              -- Extract `coeff (2 + d)` of `hcr`!
              have hcd := congrArg (fun p : Polynomial K ↦ p.coeff (2 + d)) hcr
              rw [Polynomial.coeff_mul, Polynomial.coeff_mul] at hcd
              have hlhs : (∑ x ∈ Finset.antidiagonal (2 + d),
                  ((fB_mv k₀).map (evUT u t)).coeff x.1 * ((fQ_mv k).map (evUT u t)).coeff x.2) =
                  ((fB_mv k₀).map (evUT u t)).coeff 2 * ((fQ_mv k).map (evUT u t)).coeff d := by
                rw [Finset.sum_eq_single (2, d)]
                · intro x hx hne; rw [Finset.mem_antidiagonal] at hx
                  by_cases h1 : x.1 < 2
                  · have : x.1 = 0 ∨ x.1 = 1 := by omega
                    rcases this with h0 | h1'
                    · rw [h0, hBk0_van.1, zero_mul]
                    · rw [h1', hBk0_van.2.1, zero_mul]
                  · have hx2 : x.2 < d := by by_contra hge; exact hne (Prod.ext (by omega) (by omega))
                    rw [hQk_van x.2 hx2, mul_zero]
                · intro h; exact absurd (Finset.mem_antidiagonal.mpr (rfl : 2 + d = 2 + d)) h
              have hrhs : (∑ x ∈ Finset.antidiagonal (2 + d),
                  ((fB_mv k).map (evUT u t)).coeff x.1 * ((fQ_mv k₀).map (evUT u t)).coeff x.2) =
                  ((fB_mv k).map (evUT u t)).coeff 2 * ((fQ_mv k₀).map (evUT u t)).coeff d := by
                rw [Finset.sum_eq_single (2, d)]
                · intro x hx hne; rw [Finset.mem_antidiagonal] at hx
                  by_cases h1 : x.1 < 2
                  · have : x.1 = 0 ∨ x.1 = 1 := by omega
                    rcases this with h0 | h1'
                    · rw [h0, hBk_van.1, zero_mul]
                    · rw [h1', hBk_van.2.1, zero_mul]
                  · have hx2 : x.2 < d := by by_contra hge; exact hne (Prod.ext (by omega) (by omega))
                    rw [hQk0_van x.2 hx2, mul_zero]
                · intro h; exact absurd (Finset.mem_antidiagonal.mpr (rfl : 2 + d = 2 + d)) h
              rw [hlhs, hrhs] at hcd
              exact Finset.mem_coe.mpr (Finset.mem_union_left _
                (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (sub_ne_zero.mpr hne)).mpr
                  (by
                    change (pLHS - pRHS).eval t = 0
                    rw [Polynomial.eval_sub]
                    have h1 : pLHS.eval t = ((fB_mv k₀).map (evUT u t)).coeff 2 * ((fQ_mv k).map (evUT u t)).coeff d := by
                      dsimp only [pLHS]; rw [Polynomial.map_mul, Polynomial.eval_mul, Polynomial.coeff_map, Polynomial.coeff_map]; rfl
                    have h2 : pRHS.eval t = ((fB_mv k).map (evUT u t)).coeff 2 * ((fQ_mv k₀).map (evUT u t)).coeff d := by
                      dsimp only [pRHS]; rw [Polynomial.map_mul, Polynomial.eval_mul, Polynomial.coeff_map, Polynomial.coeff_map]; rfl
                    rw [h1, h2, hcd, sub_self]))))
          exact Set.infinite_univ ((Finset.finite_toSet _).subset hsub)
        have hc1 := congrArg (fun p : Polynomial K ↦ p.coeff 1) hp_eq
        simp only [pLHS, pRHS, Polynomial.map_mul, poly_coeff_mul_one, Polynomial.coeff_map] at hc1
        have hE : eval u E_poly = 0 := by
          simp only [E_poly, B0_poly, B1_poly, Q0_poly, Q1_poly, map_sub, map_add, map_mul]
          linear_combination hc1
        rw [hE, zero_mul]
      · push Not at hgood
        by_cases hα0 : ∀ i : Fin 5, eval u (paFace a i) ≠ 0
        · rw [map_mul, hgood hα0, mul_zero, mul_zero]
        · push Not at hα0; obtain ⟨i, hi⟩ := hα0
          rw [map_mul, map_prod, Finset.prod_eq_zero (Finset.mem_univ i) hi, zero_mul, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero hP_pa_ne hk0_G2)
  -- Finally evaluate `E_poly = 0` at any `u` where `G₂(k₀) = 0` and `G₂(k) = 0`!
  intro u hu0 huk
  have h := congrArg (MvPolynomial.eval u) hE0
  rw [map_zero] at h
  simp only [E_poly, (hB01_eq k₀ (Or.inl rfl)).1, (hB01_eq k₀ (Or.inl rfl)).2,
    (hB01_eq k (Or.inr rfl)).1, (hB01_eq k (Or.inr rfl)).2, hQ0_eq k₀, hQ0_eq k,
    map_sub, map_add, map_mul, map_prod, hu0, huk, mul_zero, zero_mul, add_zero] at h
  exact sub_eq_zero.mp h

end SinglePerturbSetup

/-! ## Section 2: Zariski Density & Factor Helpers for `(0, 1)` Killers -/

section ZeroOneHelpers

variable {K : Type*} [Field K]

/-- Polynomial `MvPolynomial (Fin 4) K` representing `eval (fun _ ↦ x₃) (topB (pderiv w P) x₀ x₁ x₂)`
as a function of `(x₀, x₁, x₂, x₃)`. -/
noncomputable def derivLayerBPoly (P : MvPolynomial (Vertex 4) K) (w : Vertex 4) :
    MvPolynomial (Fin 4) K :=
  aeval (fun v : Vertex 4 ↦
    if Cube.weight v = 0 then X 0
    else if Cube.weight v = 1 then X 1
    else if Cube.weight v = 2 then X 2
    else if Cube.weight v = 3 then X 3
    else 0) (pderiv w P)

theorem eval_derivLayerBPoly (P : MvPolynomial (Vertex 4) K) (w : Vertex 4) (x : Fin 4 → K) :
    eval x (derivLayerBPoly P w) = eval (fun _ ↦ x 3) (topB (pderiv w P) (x 0) (x 1) (x 2)) := by
  unfold derivLayerBPoly topB
  rw [eval_aeval_eq, eval_aeval_eq]
  congr 2; funext v; unfold topSubstVec
  split_ifs <;> simp

/-- Polynomial `MvPolynomial (Fin 4) K` representing
`diagTaylor1Vec x₃ (topB (pderiv w P) x₀ x₁ x₂) m` as a function of `(x₀, x₁, x₂, x₃)`. -/
noncomputable def derivTaylor1BPoly (P : MvPolynomial (Vertex 4) K) (w : Vertex 4) (m : Fin 4) :
    MvPolynomial (Fin 4) K :=
  aeval (fun v : Vertex 4 ↦
    if Cube.weight v = 0 then X 0
    else if Cube.weight v = 1 then X 1
    else if Cube.weight v = 2 then X 2
    else if Cube.weight v = 3 then X 3
    else 0) (pderiv (lagW3 m) (pderiv w P))

theorem mv_coeff_zero_eq_eval_zero {σ R : Type*} [CommSemiring R] (p : MvPolynomial σ R) :
    p.coeff 0 = MvPolynomial.eval 0 p := by
  rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_eq]

theorem mv_aeval_aeval {R σ τ ρ : Type*} [CommSemiring R] (g : τ → MvPolynomial ρ R)
    (f : σ → MvPolynomial τ R) (p : MvPolynomial σ R) :
    aeval g (aeval f p) = aeval (fun s ↦ aeval g (f s)) p := by
  rw [← AlgHom.comp_apply]; congr 1; apply MvPolynomial.algHom_ext; intro s; simp

theorem eval_derivTaylor1BPoly {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (w : Vertex 4) (hw : Cube.weight w < 3) (m : Fin 4) (x : Fin 4 → K) :
    eval x (derivTaylor1BPoly P w m) =
      diagTaylor1Vec (x 3) (topB (pderiv w P) (x 0) (x 1) (x 2)) m := by
  have _ := hw
  unfold derivTaylor1BPoly diagTaylor1Vec topB
  have hpd_comm : pderiv m (aeval (topSubstVec (x 0) (x 1) (x 2) (0 : K)) (pderiv w P)) =
      aeval (topSubstVec (x 0) (x 1) (x 2) (0 : K)) (pderiv (lagW3 m) (pderiv w P)) := by
    have hMA' : IsMultiAffine (pderiv w P) := fun v ↦ (degreeOf_pderiv_le' w v P).trans (hMA v)
    conv_lhs => rw [eq_sum_sqExp_of_multiaffine hMA']
    conv_rhs => rw [eq_sum_sqExp_of_multiaffine hMA']
    rw [map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [map_mul, aeval_C, algebraMap_eq, pderiv_C_mul, pderiv_C_mul, map_mul, aeval_C, algebraMap_eq]
    congr 1
    by_cases hm : lagW3 m ∈ S
    · have hsplit : (∏ v ∈ S, (X v : MvPolynomial (Vertex 4) K)) =
          X (lagW3 m) * ∏ v ∈ S.erase (lagW3 m), X v := (Finset.mul_prod_erase S _ hm).symm
      have hts : topSubstVec (x 0) (x 1) (x 2) (0 : K) (lagW3 m) = X m := by
        simp [topSubstVec, weight_lagW3, lagW3Idx_lagW3]
      rw [hsplit, map_mul, aeval_X, hts, Derivation.leibniz, Derivation.leibniz,
        pderiv_X_self, pderiv_X_self]
      have h0L : pderiv m (aeval (topSubstVec (x 0) (x 1) (x 2) (0 : K)) (∏ v ∈ S.erase (lagW3 m), (X v : MvPolynomial (Vertex 4) K))) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars; intro hmem
        rw [map_prod] at hmem
        obtain ⟨v, hv, hvm⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
        rw [aeval_X] at hvm
        unfold topSubstVec at hvm
        split_ifs at hvm with h0 h1 h2 h3
        · simp at hvm
        · simp at hvm
        · simp at hvm
        · rw [vars_X, Finset.mem_singleton] at hvm
          exact (Finset.mem_erase.mp hv).1 (by rw [hvm, lagW3_lagW3Idx h3])
        · simp at hvm
      have h0R : pderiv (lagW3 m) (∏ v ∈ S.erase (lagW3 m), (X v : MvPolynomial (Vertex 4) K)) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars; intro hmem
        obtain ⟨v, hv, hvm⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
        rw [vars_X, Finset.mem_singleton] at hvm
        exact (Finset.mem_erase.mp hv).1 hvm.symm
      rw [h0L, h0R]; simp
    · have h0L : pderiv m (aeval (topSubstVec (x 0) (x 1) (x 2) (0 : K)) (∏ v ∈ S, (X v : MvPolynomial (Vertex 4) K))) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars; intro hmem
        rw [map_prod] at hmem
        obtain ⟨v, hv, hvm⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
        rw [aeval_X] at hvm
        unfold topSubstVec at hvm
        split_ifs at hvm with h0 h1 h2 h3
        · simp at hvm
        · simp at hvm
        · simp at hvm
        · rw [vars_X, Finset.mem_singleton] at hvm
          exact hm (by rw [hvm, lagW3_lagW3Idx h3]; exact hv)
        · simp at hvm
      have h0R : pderiv (lagW3 m) (∏ v ∈ S, (X v : MvPolynomial (Vertex 4) K)) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars; intro hmem
        obtain ⟨v, hv, hvm⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
        rw [vars_X, Finset.mem_singleton] at hvm
        exact hm (hvm ▸ hv)
      rw [h0L, h0R, map_zero]
  rw [hpd_comm, eval_aeval_eq, eval_aeval_eq]
  congr 2; funext v; unfold topSubstVec
  split_ifs <;> simp

/-- Relation between `derivTaylor1BPoly` at `(x₁, x₂, x₃, 0)` and `zeroTopCoeff`:
- For `w = lagW2 s`: equals `zeroTopCoeff P x₁ x₂ x₃ {s} {m}`!
- For `w = lagW1 i`: equals `zeroTopCoeff (pderiv (lagW1 i) P) x₁ x₂ x₃ ∅ {m}`! -/
theorem eval_derivTaylor1BPoly_w2_zero {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (s : Fin 6) (m : Fin 4) (x₁ x₂ x₃ : K) :
    eval ![x₁, x₂, x₃, 0] (derivTaylor1BPoly P (lagW2 s) m) = zeroTopCoeff P x₁ x₂ x₃ {s} {m} := by
  have h1 := eval_derivTaylor1BPoly hMA (lagW2 s) (by rw [weight_lagW2]; decide) m ![x₁, x₂, x₃, 0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
  rw [h1]
  -- Both sides equal `(pderiv (Sum.inr m) (pderiv (Sum.inl s) (zeroTopSubst P x₁ x₂ x₃)))` evaluated at `0`:
  have hpd_s : aeval (topSubstVec x₁ x₂ x₃ 0) (pderiv (lagW2 s) P) =
      aeval (fun i : Fin 6 ⊕ Fin 4 ↦ match i with | Sum.inl _ => (0 : MvPolynomial (Fin 4) K) | Sum.inr j => X j)
        (pderiv (Sum.inl s) (zeroTopSubst P x₁ x₂ x₃)) := by
    conv_lhs => rw [eq_sum_sqExp_of_multiaffine hMA]
    conv_rhs => rw [zeroTopSubst, eq_sum_sqExp_of_multiaffine hMA]
    rw [map_sum, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [pderiv_C_mul, map_mul, aeval_C, algebraMap_eq, map_mul, aeval_C, algebraMap_eq,
      pderiv_C_mul, map_mul, aeval_C, algebraMap_eq]
    congr 1
    by_cases hs : lagW2 s ∈ S
    · have hsplit : (∏ v ∈ S, (X v : MvPolynomial (Vertex 4) K)) =
          X (lagW2 s) * ∏ v ∈ S.erase (lagW2 s), X v := (Finset.mul_prod_erase S _ hs).symm
      have hzs : zeroTopSubstVec x₁ x₂ x₃ (lagW2 s) = MvPolynomial.C x₃ + X (Sum.inl s) := by
        simp [zeroTopSubstVec, weight_lagW2 s, lagW2Idx_lagW2]
      rw [hsplit, Derivation.leibniz, pderiv_X_self, map_mul, aeval_X, hzs, Derivation.leibniz]
      have h0L : pderiv (lagW2 s) (∏ v ∈ S.erase (lagW2 s), (X v : MvPolynomial (Vertex 4) K)) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars; intro hmem
        obtain ⟨v, hv, hvs⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
        rw [vars_X, Finset.mem_singleton] at hvs; exact (Finset.mem_erase.mp hv).1 hvs.symm
      have h0R : pderiv (Sum.inl s) (aeval (zeroTopSubstVec x₁ x₂ x₃) (∏ v ∈ S.erase (lagW2 s), (X v : MvPolynomial (Vertex 4) K))) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars; intro hmem
        rw [map_prod] at hmem
        obtain ⟨v, hv, hvs⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
        rw [aeval_X] at hvs; unfold zeroTopSubstVec at hvs
        split_ifs at hvs with h0 h1' h2 h3
        · simp at hvs
        · simp at hvs
        · have hsub := vars_add_subset _ _ hvs
          simp only [vars_C, Finset.empty_union, vars_X, Finset.mem_singleton, Sum.inl.injEq] at hsub
          exact (Finset.mem_erase.mp hv).1 (by rw [hsub, lagW2_lagW2Idx h2])
        · simp at hvs
        · simp at hvs
      rw [h0L, h0R, map_add (pderiv (Sum.inl s)), pderiv_C, pderiv_X_self, zero_add]
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one, mv_aeval_aeval]
      congr 2; funext v; unfold zeroTopSubstVec topSubstVec; split_ifs <;> simp
    · have h0L : pderiv (lagW2 s) (∏ v ∈ S, (X v : MvPolynomial (Vertex 4) K)) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars; intro hmem
        obtain ⟨v, hv, hvs⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
        rw [vars_X, Finset.mem_singleton] at hvs; exact hs (hvs ▸ hv)
      have h0R : pderiv (Sum.inl s) (aeval (zeroTopSubstVec x₁ x₂ x₃) (∏ v ∈ S, (X v : MvPolynomial (Vertex 4) K))) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars; intro hmem
        rw [map_prod] at hmem
        obtain ⟨v, hv, hvs⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
        rw [aeval_X] at hvs; unfold zeroTopSubstVec at hvs
        split_ifs at hvs with h0 h1' h2 h3
        · simp at hvs
        · simp at hvs
        · have hsub := vars_add_subset _ _ hvs
          simp only [vars_C, Finset.empty_union, vars_X, Finset.mem_singleton, Sum.inl.injEq] at hsub
          exact hs (by rw [hsub, lagW2_lagW2Idx h2]; exact hv)
        · simp at hvs
        · simp at hvs
      rw [h0L, h0R, map_zero, map_zero]
  unfold diagTaylor1Vec topB
  rw [hpd_s, zeroTopSubst_eq_sum hMA x₁ x₂ x₃, map_sum, map_sum, map_sum, map_sum]
  rw [Finset.sum_eq_single ({s} : Finset (Fin 6))]
  · rw [map_sum, map_sum, map_sum, map_sum, Finset.sum_eq_single ({m} : Finset (Fin 4))]
    · simp [Derivation.leibniz, pderiv_X, Pi.single_eq_same, Pi.single_eq_of_ne]
    · intro M _ hM
      rw [mul_assoc, pderiv_C_mul, Derivation.leibniz, Finset.prod_singleton, pderiv_X_self]
      have h0 : pderiv (Sum.inl s) (∏ j ∈ M, (X (Sum.inr j) : MvPolynomial (Fin 6 ⊕ Fin 4) K)) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars; intro hmem
        obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem); simp at hj
      simp only [h0, smul_eq_mul, mul_zero, zero_add, mul_one, map_mul,
        aeval_C, algebraMap_eq, map_prod, aeval_X, pderiv_C_mul, eval_C]
      by_cases hm : m ∈ M
      · obtain ⟨m', hm', hne⟩ : ∃ m' ∈ M, m' ≠ m := by
          by_contra hall; push Not at hall; apply hM; ext j
          exact ⟨fun hj ↦ Finset.mem_singleton.mpr (hall j hj), fun hj ↦ Finset.mem_singleton.mp hj ▸ hm⟩
        have hsplit : (∏ j ∈ M, (X j : MvPolynomial (Fin 4) K)) = X m * ∏ j ∈ M.erase m, X j :=
          (Finset.mul_prod_erase M _ hm).symm
        rw [hsplit, Derivation.leibniz, pderiv_X_self]
        have h0M : pderiv m (∏ j ∈ M.erase m, (X j : MvPolynomial (Fin 4) K)) = 0 := by
          apply pderiv_eq_zero_of_notMem_vars; intro hmem
          obtain ⟨j, hj, hjm⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
          rw [vars_X, Finset.mem_singleton] at hjm; exact (Finset.mem_erase.mp hj).1 hjm.symm
        simp only [h0M, smul_eq_mul, mul_zero, zero_add, mul_one, map_prod, eval_X]
        rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hm'⟩) rfl, mul_zero]
      · have h0M : pderiv m (∏ j ∈ M, (X j : MvPolynomial (Fin 4) K)) = 0 := by
          apply pderiv_eq_zero_of_notMem_vars; intro hmem
          obtain ⟨j, hj, hjm⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
          rw [vars_X, Finset.mem_singleton] at hjm; exact hm (hjm ▸ hj)
        rw [h0M, map_zero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ {m}) h
  · intro W _ hW
    rw [map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun M _ ↦ ?_
    rw [mul_assoc, pderiv_C_mul, Derivation.leibniz]
    have h0M : pderiv (Sum.inl s) (∏ j ∈ M, (X (Sum.inr j) : MvPolynomial (Fin 6 ⊕ Fin 4) K)) = 0 := by
      apply pderiv_eq_zero_of_notMem_vars; intro hmem
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem); simp at hj
    rw [h0M, smul_eq_mul, mul_zero, zero_add]
    by_cases hs : s ∈ W
    · obtain ⟨s', hs', hne⟩ : ∃ s' ∈ W, s' ≠ s := by
        by_contra hall; push Not at hall; apply hW; ext j
        exact ⟨fun hj ↦ Finset.mem_singleton.mpr (hall j hj), fun hj ↦ Finset.mem_singleton.mp hj ▸ hs⟩
      have hsplit : (∏ j ∈ W, (X (Sum.inl j) : MvPolynomial (Fin 6 ⊕ Fin 4) K)) =
          X (Sum.inl s) * ∏ j ∈ W.erase s, X (Sum.inl j) := (Finset.mul_prod_erase W _ hs).symm
      rw [hsplit, Derivation.leibniz, pderiv_X_self]
      have h0W : pderiv (Sum.inl s) (∏ j ∈ W.erase s, (X (Sum.inl j) : MvPolynomial (Fin 6 ⊕ Fin 4) K)) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars; intro hmem
        obtain ⟨j, hj, hjs⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
        rw [vars_X, Finset.mem_singleton, Sum.inl.injEq] at hjs
        exact (Finset.mem_erase.mp hj).1 hjs.symm
      simp only [h0W, smul_eq_mul, mul_zero, zero_add, mul_one, map_mul, map_prod, aeval_X]
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hs'⟩) rfl]
      simp
    · have h0W : pderiv (Sum.inl s) (∏ j ∈ W, (X (Sum.inl j) : MvPolynomial (Fin 6 ⊕ Fin 4) K)) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars; intro hmem
        obtain ⟨j, hj, hjs⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
        rw [vars_X, Finset.mem_singleton, Sum.inl.injEq] at hjs; exact hs (hjs ▸ hj)
      simp [h0W]
  · intro h; exact absurd (Finset.mem_univ {s}) h

theorem eval_derivTaylor1BPoly_w1_zero {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (i m : Fin 4) (x₁ x₂ x₃ : K) :
    eval ![x₁, x₂, x₃, 0] (derivTaylor1BPoly P (lagW1 i) m) =
      zeroTopCoeff (pderiv (lagW1 i) P) x₁ x₂ x₃ ∅ {m} := by
  have h1 := eval_derivTaylor1BPoly hMA (lagW1 i) (by rw [weight_lagW1]; decide) m ![x₁, x₂, x₃, 0]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
  rw [h1, zeroTopCoeff_empty_topB (fun v ↦ (degreeOf_pderiv_le' (lagW1 i) v P).trans (hMA v))]
  -- `diagTaylor1Vec 0 F m = F.coeff (sqExp4 {m})` for any multiaffine `F ∈ K[Fin 4]`:
  have hMAF := isMultiAffine_topB (fun v ↦ (degreeOf_pderiv_le' (lagW1 i) v P).trans (hMA v)) x₁ x₂ x₃
  unfold diagTaylor1Vec
  conv_lhs => rw [eq_sum_sqExp4_of_multiaffine hMAF]
  rw [map_sum, map_sum, Finset.sum_eq_single ({m} : Finset (Fin 4))]
  · simp
  · intro S _ hS
    rw [pderiv_C_mul]
    by_cases hm : m ∈ S
    · obtain ⟨m', hm', hne⟩ : ∃ m' ∈ S, m' ≠ m := by
        by_contra hall; push Not at hall; apply hS; ext j
        exact ⟨fun hj ↦ Finset.mem_singleton.mpr (hall j hj), fun hj ↦ Finset.mem_singleton.mp hj ▸ hm⟩
      have hsplit : (∏ j ∈ S, (X j : MvPolynomial (Fin 4) K)) = X m * ∏ j ∈ S.erase m, X j :=
        (Finset.mul_prod_erase S _ hm).symm
      rw [hsplit, Derivation.leibniz, pderiv_X_self]
      have h0S : pderiv m (∏ j ∈ S.erase m, (X j : MvPolynomial (Fin 4) K)) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars; intro hmem
        obtain ⟨j, hj, hjm⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
        rw [vars_X, Finset.mem_singleton] at hjm; exact (Finset.mem_erase.mp hj).1 hjm.symm
      simp only [h0S, smul_eq_mul, mul_zero, zero_add, mul_one, map_mul, eval_C, map_prod, eval_X]
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, hm'⟩) rfl, mul_zero]
    · have h0S : pderiv m (∏ j ∈ S, (X j : MvPolynomial (Fin 4) K)) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars; intro hmem
        obtain ⟨j, hj, hjm⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
        rw [vars_X, Finset.mem_singleton] at hjm; exact hm (hjm ▸ hj)
      rw [h0S, mul_zero, map_zero]
  · intro h; exact absurd (Finset.mem_univ {m}) h

/-- Layer-sum vanishing of `derivLayerBPoly` over weight-1 and weight-2 layers when `layerPoly P = 0`! -/
theorem sum_derivLayerBPoly_w1_eq_zero {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hL : layerPoly P = 0) (x : Fin 4 → K) :
    ∑ i : Fin 4, eval x (derivLayerBPoly P (lagW1 i)) = 0 := by
  have hpd := congrArg (fun p : MvPolynomial (Fin 5) K ↦ eval ![x 0, x 1, x 2, x 3, 0] (pderiv 1 p)) hL
  rw [map_zero, map_zero] at hpd
  have hchain : eval ![x 0, x 1, x 2, x 3, 0] (pderiv 1 (layerPoly P)) =
      ∑ i : Fin 4, eval x (derivLayerBPoly P (lagW1 i)) := by
    unfold layerPoly
    conv_lhs => rw [eq_sum_sqExp_of_multiaffine hMA]
    rw [map_sum, map_sum, map_sum]
    have hsum_w1 (S : Finset (Vertex 4)) :
        eval ![x 0, x 1, x 2, x 3, 0] (pderiv 1 (MvPolynomial.C (P.coeff (sqExp S)) *
          ∏ v ∈ S, (X (⟨Cube.weight v, by have := Cube.CountingCompletion.weight_le v; omega⟩ : Fin 5) : MvPolynomial (Fin 5) K))) =
        ∑ i : Fin 4, eval x (aeval (fun v : Vertex 4 ↦
          if Cube.weight v = 0 then X 0 else if Cube.weight v = 1 then X 1
          else if Cube.weight v = 2 then X 2 else if Cube.weight v = 3 then X 3 else 0)
          (pderiv (lagW1 i) (MvPolynomial.C (P.coeff (sqExp S)) * ∏ v ∈ S, X v))) := by
      have hderiv_prod : ∀ T : Finset (Vertex 4),
          eval ![x 0, x 1, x 2, x 3, 0] (pderiv 1 (∏ v ∈ T,
            (X (⟨Cube.weight v, by have := Cube.CountingCompletion.weight_le v; omega⟩ : Fin 5) : MvPolynomial (Fin 5) K))) =
          ∑ i : Fin 4, MvPolynomial.eval x (aeval (fun v : Vertex 4 ↦
            if Cube.weight v = 0 then (X 0 : MvPolynomial (Fin 4) K) else if Cube.weight v = 1 then X 1
            else if Cube.weight v = 2 then X 2 else if Cube.weight v = 3 then X 3 else 0)
            (pderiv (lagW1 i) (∏ v ∈ T, (X v : MvPolynomial (Vertex 4) K)))) := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | @insert a T ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
            map_add, map_mul, map_mul, ih]
          simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
          have ha_eval : MvPolynomial.eval ![x 0, x 1, x 2, x 3, 0]
              (X (⟨Cube.weight a, by have := Cube.CountingCompletion.weight_le a; omega⟩ : Fin 5) : MvPolynomial (Fin 5) K) =
              MvPolynomial.eval x (aeval (fun v : Vertex 4 ↦
                if Cube.weight v = 0 then (X 0 : MvPolynomial (Fin 4) K) else if Cube.weight v = 1 then X 1
                else if Cube.weight v = 2 then X 2 else if Cube.weight v = 3 then X 3 else 0) (X a : MvPolynomial (Vertex 4) K)) := by
            have hle := Cube.CountingCompletion.weight_le a
            have hcases : Cube.weight a = 0 ∨ Cube.weight a = 1 ∨ Cube.weight a = 2 ∨
                Cube.weight a = 3 ∨ Cube.weight a = 4 := by omega
            rcases hcases with h | h | h | h | h <;> simp [h]
          have hT_eval : MvPolynomial.eval ![x 0, x 1, x 2, x 3, 0]
              (∏ v ∈ T, (X (⟨Cube.weight v, by have := Cube.CountingCompletion.weight_le v; omega⟩ : Fin 5) : MvPolynomial (Fin 5) K)) =
              MvPolynomial.eval x (aeval (fun v : Vertex 4 ↦
                if Cube.weight v = 0 then (X 0 : MvPolynomial (Fin 4) K) else if Cube.weight v = 1 then X 1
                else if Cube.weight v = 2 then X 2 else if Cube.weight v = 3 then X 3 else 0) (∏ v ∈ T, (X v : MvPolynomial (Vertex 4) K))) := by
            rw [map_prod, map_prod, map_prod]
            refine Finset.prod_congr rfl fun v _ ↦ ?_
            have hle := Cube.CountingCompletion.weight_le v
            have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
                Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
            rcases hcases with h | h | h | h | h <;> simp [h]
          have ha_pd : MvPolynomial.eval ![x 0, x 1, x 2, x 3, 0]
              (pderiv 1 (X (⟨Cube.weight a, by have := Cube.CountingCompletion.weight_le a; omega⟩ : Fin 5) : MvPolynomial (Fin 5) K)) =
              ∑ i : Fin 4, MvPolynomial.eval x (aeval (fun v : Vertex 4 ↦
                if Cube.weight v = 0 then (X 0 : MvPolynomial (Fin 4) K) else if Cube.weight v = 1 then X 1
                else if Cube.weight v = 2 then X 2 else if Cube.weight v = 3 then X 3 else 0) (pderiv (lagW1 i) (X a : MvPolynomial (Vertex 4) K))) := by
            rw [pderiv_X]
            by_cases hw1 : Cube.weight a = 1
            · obtain ⟨i₀, rfl⟩ : ∃ i₀ : Fin 4, a = lagW1 i₀ :=
                (show ∀ v : Vertex 4, Cube.weight v = 1 → ∃ i₀ : Fin 4, v = lagW1 i₀ by decide) a hw1
              simp only [weight_lagW1]
              rw [Finset.sum_eq_single i₀]
              · simp [pderiv_X]
              · intro i _ hi
                have hne : lagW1 i₀ ≠ lagW1 i := fun h ↦ hi (by
                  have := congrFun h i; simp [lagW1] at this; exact this)
                simp [pderiv_X, Pi.single_eq_of_ne hne]
              · intro h; exact absurd (Finset.mem_univ i₀) h
            · have hne1 : (⟨Cube.weight a, by have := Cube.CountingCompletion.weight_le a; omega⟩ : Fin 5) ≠ 1 := by
                intro h; apply hw1; exact congrArg Fin.val h
              rw [Pi.single_eq_of_ne hne1, map_zero]; symm
              refine Finset.sum_eq_zero fun i _ ↦ ?_
              have hne : a ≠ lagW1 i := fun h ↦ hw1 (h ▸ weight_lagW1 i)
              simp [pderiv_X, Pi.single_eq_of_ne hne]
          rw [ha_eval, hT_eval, ha_pd]
      rw [pderiv_C_mul, map_mul, eval_C, hderiv_prod S, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by
        rw [pderiv_C_mul, map_mul, aeval_C, algebraMap_eq, map_mul, eval_C]
    have hstep : (∑ S : Finset (Vertex 4), eval ![x 0, x 1, x 2, x 3, 0] (pderiv 1 (rename weightFin5
        (MvPolynomial.C (P.coeff (sqExp S)) * ∏ v ∈ S, X v)))) =
        ∑ S : Finset (Vertex 4), ∑ i : Fin 4, eval x (aeval (fun v : Vertex 4 ↦
          if Cube.weight v = 0 then X 0 else if Cube.weight v = 1 then X 1
          else if Cube.weight v = 2 then X 2 else if Cube.weight v = 3 then X 3 else 0)
          (pderiv (lagW1 i) (MvPolynomial.C (P.coeff (sqExp S)) * ∏ v ∈ S, X v))) :=
      Finset.sum_congr rfl fun S _ ↦ by
        simp only [map_mul, MvPolynomial.rename_C, map_prod, MvPolynomial.rename_X]; exact hsum_w1 S
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold derivLayerBPoly
    conv_rhs => rw [eq_sum_sqExp_of_multiaffine hMA]
    simp [map_sum]
  rw [← hchain, hpd]

theorem sum_derivLayerBPoly_w2_eq_zero {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hL : layerPoly P = 0) (x : Fin 4 → K) :
    ∑ s : Fin 6, eval x (derivLayerBPoly P (lagW2 s)) = 0 := by
  have hpd := congrArg (fun p : MvPolynomial (Fin 5) K ↦ eval ![x 0, x 1, x 2, x 3, 0] (pderiv 2 p)) hL
  rw [map_zero, map_zero] at hpd
  have hchain : eval ![x 0, x 1, x 2, x 3, 0] (pderiv 2 (layerPoly P)) =
      ∑ s : Fin 6, eval x (derivLayerBPoly P (lagW2 s)) := by
    unfold layerPoly
    conv_lhs => rw [eq_sum_sqExp_of_multiaffine hMA]
    rw [map_sum, map_sum, map_sum]
    have hsum_w2 (S : Finset (Vertex 4)) :
        eval ![x 0, x 1, x 2, x 3, 0] (pderiv 2 (MvPolynomial.C (P.coeff (sqExp S)) *
          ∏ v ∈ S, (X (⟨Cube.weight v, by have := Cube.CountingCompletion.weight_le v; omega⟩ : Fin 5) : MvPolynomial (Fin 5) K))) =
        ∑ s : Fin 6, eval x (aeval (fun v : Vertex 4 ↦
          if Cube.weight v = 0 then X 0 else if Cube.weight v = 1 then X 1
          else if Cube.weight v = 2 then X 2 else if Cube.weight v = 3 then X 3 else 0)
          (pderiv (lagW2 s) (MvPolynomial.C (P.coeff (sqExp S)) * ∏ v ∈ S, X v))) := by
      have hderiv_prod : ∀ T : Finset (Vertex 4),
          eval ![x 0, x 1, x 2, x 3, 0] (pderiv 2 (∏ v ∈ T,
            (X (⟨Cube.weight v, by have := Cube.CountingCompletion.weight_le v; omega⟩ : Fin 5) : MvPolynomial (Fin 5) K))) =
          ∑ s : Fin 6, MvPolynomial.eval x (aeval (fun v : Vertex 4 ↦
            if Cube.weight v = 0 then (X 0 : MvPolynomial (Fin 4) K) else if Cube.weight v = 1 then X 1
            else if Cube.weight v = 2 then X 2 else if Cube.weight v = 3 then X 3 else 0)
            (pderiv (lagW2 s) (∏ v ∈ T, (X v : MvPolynomial (Vertex 4) K)))) := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | @insert a T ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
            map_add, map_mul, map_mul, ih]
          simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
          have ha_eval : MvPolynomial.eval ![x 0, x 1, x 2, x 3, 0]
              (X (⟨Cube.weight a, by have := Cube.CountingCompletion.weight_le a; omega⟩ : Fin 5) : MvPolynomial (Fin 5) K) =
              MvPolynomial.eval x (aeval (fun v : Vertex 4 ↦
                if Cube.weight v = 0 then (X 0 : MvPolynomial (Fin 4) K) else if Cube.weight v = 1 then X 1
                else if Cube.weight v = 2 then X 2 else if Cube.weight v = 3 then X 3 else 0) (X a : MvPolynomial (Vertex 4) K)) := by
            have hle := Cube.CountingCompletion.weight_le a
            have hcases : Cube.weight a = 0 ∨ Cube.weight a = 1 ∨ Cube.weight a = 2 ∨
                Cube.weight a = 3 ∨ Cube.weight a = 4 := by omega
            rcases hcases with h | h | h | h | h <;> simp [h]
          have hT_eval : MvPolynomial.eval ![x 0, x 1, x 2, x 3, 0]
              (∏ v ∈ T, (X (⟨Cube.weight v, by have := Cube.CountingCompletion.weight_le v; omega⟩ : Fin 5) : MvPolynomial (Fin 5) K)) =
              MvPolynomial.eval x (aeval (fun v : Vertex 4 ↦
                if Cube.weight v = 0 then (X 0 : MvPolynomial (Fin 4) K) else if Cube.weight v = 1 then X 1
                else if Cube.weight v = 2 then X 2 else if Cube.weight v = 3 then X 3 else 0) (∏ v ∈ T, (X v : MvPolynomial (Vertex 4) K))) := by
            rw [map_prod, map_prod, map_prod]
            refine Finset.prod_congr rfl fun v _ ↦ ?_
            have hle := Cube.CountingCompletion.weight_le v
            have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
                Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
            rcases hcases with h | h | h | h | h <;> simp [h]
          have ha_pd : MvPolynomial.eval ![x 0, x 1, x 2, x 3, 0]
              (pderiv 2 (X (⟨Cube.weight a, by have := Cube.CountingCompletion.weight_le a; omega⟩ : Fin 5) : MvPolynomial (Fin 5) K)) =
              ∑ s : Fin 6, MvPolynomial.eval x (aeval (fun v : Vertex 4 ↦
                if Cube.weight v = 0 then (X 0 : MvPolynomial (Fin 4) K) else if Cube.weight v = 1 then X 1
                else if Cube.weight v = 2 then X 2 else if Cube.weight v = 3 then X 3 else 0) (pderiv (lagW2 s) (X a : MvPolynomial (Vertex 4) K))) := by
            rw [pderiv_X]
            by_cases hw2 : Cube.weight a = 2
            · obtain ⟨s₀, rfl⟩ : ∃ s₀ : Fin 6, a = lagW2 s₀ := ⟨lagW2Idx a, (lagW2_lagW2Idx hw2).symm⟩
              simp only [weight_lagW2]
              rw [Finset.sum_eq_single s₀]
              · simp [pderiv_X]
              · intro s _ hs
                have hne : lagW2 s₀ ≠ lagW2 s := fun h ↦ hs (by
                  have := congrArg lagW2Idx h; simpa [lagW2Idx_lagW2] using this.symm)
                simp [pderiv_X, Pi.single_eq_of_ne hne]
              · intro h; exact absurd (Finset.mem_univ s₀) h
            · have hne2 : (⟨Cube.weight a, by have := Cube.CountingCompletion.weight_le a; omega⟩ : Fin 5) ≠ 2 := by
                intro h; apply hw2; exact congrArg Fin.val h
              rw [Pi.single_eq_of_ne hne2, map_zero]; symm
              refine Finset.sum_eq_zero fun s _ ↦ ?_
              have hne : a ≠ lagW2 s := fun h ↦ hw2 (h ▸ weight_lagW2 s)
              simp [pderiv_X, Pi.single_eq_of_ne hne]
          rw [ha_eval, hT_eval, ha_pd]
      rw [pderiv_C_mul, map_mul, eval_C, hderiv_prod S, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ by
        rw [pderiv_C_mul, map_mul, aeval_C, algebraMap_eq, map_mul, eval_C]
    have hstep : (∑ S : Finset (Vertex 4), eval ![x 0, x 1, x 2, x 3, 0] (pderiv 2 (rename weightFin5
        (MvPolynomial.C (P.coeff (sqExp S)) * ∏ v ∈ S, X v)))) =
        ∑ S : Finset (Vertex 4), ∑ s : Fin 6, eval x (aeval (fun v : Vertex 4 ↦
          if Cube.weight v = 0 then X 0 else if Cube.weight v = 1 then X 1
          else if Cube.weight v = 2 then X 2 else if Cube.weight v = 3 then X 3 else 0)
          (pderiv (lagW2 s) (MvPolynomial.C (P.coeff (sqExp S)) * ∏ v ∈ S, X v))) :=
      Finset.sum_congr rfl fun S _ ↦ by
        simp only [map_mul, MvPolynomial.rename_C, map_prod, MvPolynomial.rename_X]; exact hsum_w2 S
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    unfold derivLayerBPoly
    conv_rhs => rw [eq_sum_sqExp_of_multiaffine hMA]
    simp [map_sum]
  rw [← hchain, hpd]

/-- Layer-sum vanishing of `derivTaylor1BPoly P (lagW1 i) m` over `i : Fin 4` when `diagTaylor1Vec (topB P) ≡ 0`! -/
theorem sum_derivTaylor1BPoly_w1_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P)
    (hB1 : ∀ x₀ x₁ x₂ x₃ m, diagTaylor1Vec x₃ (topB P x₀ x₁ x₂) m = 0)
    (m : Fin 4) (x : Fin 4 → K) :
    ∑ i : Fin 4, eval x (derivTaylor1BPoly P (lagW1 i) m) = 0 := by
  -- View `diagTaylor1Vec (x 3) (topB P (x 0) t (x 2)) m = 0` as a polynomial in `t` and take `∂/∂t` at `t = x 1`!
  let g : MvPolynomial (Fin 4) K :=
    aeval (fun v : Vertex 4 ↦
      if Cube.weight v = 0 then X 0 else if Cube.weight v = 1 then X 1
      else if Cube.weight v = 2 then X 2 else if Cube.weight v = 3 then X 3 else 0) (pderiv (lagW3 m) P)
  have hg0 : g = 0 := by
    apply MvPolynomial.funext; intro y
    have hev : eval y g = diagTaylor1Vec (y 3) (topB P (y 0) (y 1) (y 2)) m := by
      have h1 : eval y g = eval (fun _ ↦ y 3) (aeval (topSubstVec (y 0) (y 1) (y 2) 0) (pderiv (lagW3 m) P)) := by
        unfold g; rw [eval_aeval_eq, eval_aeval_eq]; congr 2; funext v; unfold topSubstVec; split_ifs <;> simp
      rw [h1]
      -- Same commutation as `eval_derivTaylor1BPoly`:
      have hpd_comm : pderiv m (topB P (y 0) (y 1) (y 2)) =
          aeval (topSubstVec (y 0) (y 1) (y 2) 0) (pderiv (lagW3 m) P) := by
        unfold topB; conv_lhs => rw [eq_sum_sqExp_of_multiaffine hMA]
        conv_rhs => rw [eq_sum_sqExp_of_multiaffine hMA]
        rw [map_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [map_mul, aeval_C, algebraMap_eq, pderiv_C_mul, pderiv_C_mul, map_mul, aeval_C, algebraMap_eq]
        congr 1
        by_cases hm : lagW3 m ∈ S
        · have hsplit : (∏ v ∈ S, (X v : MvPolynomial (Vertex 4) K)) =
              X (lagW3 m) * ∏ v ∈ S.erase (lagW3 m), X v := (Finset.mul_prod_erase S _ hm).symm
          have hts : topSubstVec (y 0) (y 1) (y 2) (0 : K) (lagW3 m) = X m := by
            simp [topSubstVec, weight_lagW3, lagW3Idx_lagW3]
          rw [hsplit, map_mul, aeval_X, hts, Derivation.leibniz, Derivation.leibniz,
            pderiv_X_self, pderiv_X_self]
          have h0L : pderiv m (aeval (topSubstVec (y 0) (y 1) (y 2) (0 : K)) (∏ v ∈ S.erase (lagW3 m), (X v : MvPolynomial (Vertex 4) K))) = 0 := by
            apply pderiv_eq_zero_of_notMem_vars; intro hmem; rw [map_prod] at hmem
            obtain ⟨v, hv, hvm⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem); rw [aeval_X] at hvm
            unfold topSubstVec at hvm; split_ifs at hvm with h0 h1' h2 h3
            · simp at hvm
            · simp at hvm
            · simp at hvm
            · rw [vars_X, Finset.mem_singleton] at hvm
              exact (Finset.mem_erase.mp hv).1 (by rw [hvm, lagW3_lagW3Idx h3])
            · simp at hvm
          have h0R : pderiv (lagW3 m) (∏ v ∈ S.erase (lagW3 m), (X v : MvPolynomial (Vertex 4) K)) = 0 := by
            apply pderiv_eq_zero_of_notMem_vars; intro hmem
            obtain ⟨v, hv, hvm⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
            rw [vars_X, Finset.mem_singleton] at hvm; exact (Finset.mem_erase.mp hv).1 hvm.symm
          rw [h0L, h0R]; simp
        · have h0L : pderiv m (aeval (topSubstVec (y 0) (y 1) (y 2) (0 : K)) (∏ v ∈ S, (X v : MvPolynomial (Vertex 4) K))) = 0 := by
            apply pderiv_eq_zero_of_notMem_vars; intro hmem; rw [map_prod] at hmem
            obtain ⟨v, hv, hvm⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem); rw [aeval_X] at hvm
            unfold topSubstVec at hvm; split_ifs at hvm with h0 h1' h2 h3
            · simp at hvm
            · simp at hvm
            · simp at hvm
            · rw [vars_X, Finset.mem_singleton] at hvm
              exact hm (by rw [hvm, lagW3_lagW3Idx h3]; exact hv)
            · simp at hvm
          have h0R : pderiv (lagW3 m) (∏ v ∈ S, (X v : MvPolynomial (Vertex 4) K)) = 0 := by
            apply pderiv_eq_zero_of_notMem_vars; intro hmem
            obtain ⟨v, hv, hvm⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
            rw [vars_X, Finset.mem_singleton] at hvm; exact hm (hvm ▸ hv)
          rw [h0L, h0R, map_zero]
      rw [← hpd_comm]; rfl
    rw [hev, hB1, map_zero]
  have hpd := congrArg (fun p : MvPolynomial (Fin 4) K ↦ eval x (pderiv 1 p)) hg0
  rw [map_zero, map_zero] at hpd
  have hchain : eval x (pderiv 1 g) = ∑ i : Fin 4, eval x (derivTaylor1BPoly P (lagW1 i) m) := by
    let Qm := pderiv (lagW3 m) P
    have hMAQ : IsMultiAffine Qm := fun v ↦ (degreeOf_pderiv_le' (lagW3 m) v P).trans (hMA v)
    have hpd_comm (i : Fin 4) : pderiv (lagW1 i) Qm = pderiv (lagW3 m) (pderiv (lagW1 i) P) :=
      pderiv_comm' (lagW1 i) (lagW3 m) P
    dsimp only [g, derivTaylor1BPoly]
    change eval x (pderiv 1 (aeval _ Qm)) = _
    conv_lhs => rw [eq_sum_sqExp_of_multiaffine hMAQ]
    rw [map_sum, map_sum, map_sum]
    have hterm (S : Finset (Vertex 4)) :
        eval x (pderiv 1 (aeval (fun v : Vertex 4 ↦
          if Cube.weight v = 0 then X 0 else if Cube.weight v = 1 then X 1
          else if Cube.weight v = 2 then X 2 else if Cube.weight v = 3 then X 3 else 0)
          (MvPolynomial.C (Qm.coeff (sqExp S)) * ∏ v ∈ S, X v))) =
        ∑ i : Fin 4, eval x (aeval (fun v : Vertex 4 ↦
          if Cube.weight v = 0 then X 0 else if Cube.weight v = 1 then X 1
          else if Cube.weight v = 2 then X 2 else if Cube.weight v = 3 then X 3 else 0)
          (pderiv (lagW1 i) (MvPolynomial.C (Qm.coeff (sqExp S)) * ∏ v ∈ S, X v))) := by
      rw [map_mul, aeval_C, algebraMap_eq, pderiv_C_mul, map_mul, eval_C]
      have hprod : ∀ T : Finset (Vertex 4),
          MvPolynomial.eval x (pderiv 1 (aeval (fun v : Vertex 4 ↦
            if Cube.weight v = 0 then (X 0 : MvPolynomial (Fin 4) K) else if Cube.weight v = 1 then X 1
            else if Cube.weight v = 2 then X 2 else if Cube.weight v = 3 then X 3 else 0) (∏ v ∈ T, (X v : MvPolynomial (Vertex 4) K)))) =
          ∑ i : Fin 4, MvPolynomial.eval x (aeval (fun v : Vertex 4 ↦
            if Cube.weight v = 0 then (X 0 : MvPolynomial (Fin 4) K) else if Cube.weight v = 1 then X 1
            else if Cube.weight v = 2 then X 2 else if Cube.weight v = 3 then X 3 else 0)
            (pderiv (lagW1 i) (∏ v ∈ T, (X v : MvPolynomial (Vertex 4) K)))) := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp [map_one]
        | @insert a T ha ih =>
          simp_rw [Finset.prod_insert ha]
          rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
            map_add, map_mul, map_mul, ih]
          simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
          have ha_pd : eval x (pderiv 1 (aeval (fun v : Vertex 4 ↦
              if Cube.weight v = 0 then (X 0 : MvPolynomial (Fin 4) K) else if Cube.weight v = 1 then X 1
              else if Cube.weight v = 2 then X 2 else if Cube.weight v = 3 then X 3 else 0) (X a : MvPolynomial (Vertex 4) K))) =
              ∑ i : Fin 4, eval x (aeval (fun v : Vertex 4 ↦
                if Cube.weight v = 0 then (X 0 : MvPolynomial (Fin 4) K) else if Cube.weight v = 1 then X 1
                else if Cube.weight v = 2 then X 2 else if Cube.weight v = 3 then X 3 else 0) (pderiv (lagW1 i) (X a : MvPolynomial (Vertex 4) K))) := by
            rw [aeval_X]
            by_cases hw1 : Cube.weight a = 1
            · obtain ⟨i₀, rfl⟩ : ∃ i₀ : Fin 4, a = lagW1 i₀ :=
                (show ∀ v : Vertex 4, Cube.weight v = 1 → ∃ i₀ : Fin 4, v = lagW1 i₀ by decide) a hw1
              simp only [weight_lagW1, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, pderiv_X_self, map_one]
              rw [Finset.sum_eq_single i₀]
              · simp [pderiv_X]
              · intro i _ hi
                have hne : lagW1 i₀ ≠ lagW1 i := fun h ↦ hi (by have := congrFun h i; simp [lagW1] at this; exact this)
                simp [pderiv_X, Pi.single_eq_of_ne hne]
              · intro h; exact absurd (Finset.mem_univ i₀) h
            · have h0 : pderiv (1 : Fin 4) (if Cube.weight a = 0 then X 0 else if Cube.weight a = 1 then X 1
                  else if Cube.weight a = 2 then X 2 else if Cube.weight a = 3 then X 3 else 0 : MvPolynomial (Fin 4) K) = 0 := by
                split_ifs <;> simp [pderiv_X]
              rw [h0, map_zero]; symm
              refine Finset.sum_eq_zero fun i _ ↦ ?_
              have hne : a ≠ lagW1 i := fun h ↦ hw1 (h ▸ weight_lagW1 i)
              simp [pderiv_X, Pi.single_eq_of_ne hne]
          rw [ha_pd]
      rw [hprod S, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by simp
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hpd_comm i]; conv_rhs => rw [eq_sum_sqExp_of_multiaffine hMAQ]
    simp [map_sum]
  rw [← hchain, hpd]

/-- Zariski-density helper on `K⁴`: if `fPoly : MvPolynomial (Fin 4) K` vanishes whenever `eval x G ≠ 0`
(for some nonzero `G`), then `fPoly = 0` identically on all of `K⁴`! -/
theorem eq_zero_of_eval_zero_on_open [Infinite K] {G f : MvPolynomial (Fin 4) K}
    (hG : G ≠ 0) (hf : ∀ x : Fin 4 → K, eval x G ≠ 0 → eval x f = 0) :
    f = 0 := by
  have hmul : f * G = 0 := by
    apply MvPolynomial.funext; intro x; rw [map_mul, map_zero]
    by_cases h : eval x G = 0
    · rw [h, mul_zero]
    · rw [hf x h, zero_mul]
  exact (mul_eq_zero.mp hmul).resolve_right hG

/-- Nonzero helper for `paDvdFaceG 2 CB 0 1 c 0` and `1` under `IsPRedNorm 0 1` or `IsPRedRemNorm 0 1`,
plus automatic `¬(H ∣ F k₀)` from `¬(G₂(k₀) ∣ F k₀)`! -/
theorem eval_zero_of_prod_zero_mod_linear [Infinite K]
    (H A B : MvPolynomial Edge5 K) (hH_hom : H.IsHomogeneous 1) (hH_ne : H ≠ 0)
    (hnotA : ¬ (H ∣ A))
    (heq : ∀ u : Edge5 → K, eval u H = 0 → eval u A * eval u B = 0) :
    H ∣ B := by
  -- Use `u` parametrization of `{H = 0}`: pick any edge `e₀` with nonzero coeff in `H`!
  have hex_e : ∃ e₀ : Edge5, H.coeff (Finsupp.single e₀ 1) ≠ 0 := by
    by_contra hall; push Not at hall
    apply hH_ne; ext d; rw [AddMonoidAlgebra.coeff_zero]
    by_contra hne
    have hd1 : ∑ i ∈ d.support, d i = 1 := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hH_hom hne
    have hsupp : d.support.Nonempty := by
      by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; simp [he] at hd1
    obtain ⟨e₀, he₀⟩ := hsupp
    have hde1 : d e₀ = 1 := by
      have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he₀)
      have := Finset.add_sum_erase d.support d he₀; omega
    have hrest : ∑ i ∈ d.support.erase e₀, d i = 0 := by
      have := Finset.add_sum_erase d.support d he₀; omega
    have hdeq : d = Finsupp.single e₀ 1 := by
      ext i; by_cases hi : i = e₀
      · subst hi; simp [hde1]
      · rw [Finsupp.single_eq_of_ne hi]; by_contra hdi
        have := Finset.single_le_sum (f := fun j ↦ d j) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_erase.mpr ⟨hi, Finsupp.mem_support_iff.mpr hdi⟩)
        omega
    exact (hdeq ▸ hne) (hall e₀)
  obtain ⟨e₀, he₀⟩ := hex_e
  let c₀ : K := H.coeff (Finsupp.single e₀ 1)
  let R : MvPolynomial Edge5 K :=
    ∑ e ∈ Finset.univ.erase e₀, MvPolynomial.C (H.coeff (Finsupp.single e 1)) * X e
  have hH_eq : H = MvPolynomial.C c₀ * X e₀ + R := by
    have hlin : H = ∑ e : Edge5, MvPolynomial.C (H.coeff (Finsupp.single e 1)) * X e := by
      ext d; rw [coeff_sum]
      by_cases h1 : ∑ i ∈ d.support, d i = 1
      · obtain ⟨e, rfl⟩ : ∃ e : Edge5, d = Finsupp.single e 1 := by
          have hne' : d.support.Nonempty := by
            by_contra he; rw [Finset.not_nonempty_iff_eq_empty] at he; simp [he] at h1
          obtain ⟨e, he⟩ := hne'
          have hde1 : d e = 1 := by
            have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he)
            have := Finset.add_sum_erase d.support d he; omega
          have hrest0 : ∑ i ∈ d.support.erase e, d i = 0 := by
            have := Finset.add_sum_erase d.support d he; omega
          refine ⟨e, ?_⟩; ext i; by_cases hi : i = e
          · subst hi; simp [hde1]
          · rw [Finsupp.single_eq_of_ne hi]; by_contra hdi
            have := Finset.single_le_sum (f := fun j ↦ d j) (fun _ _ ↦ Nat.zero_le _)
              (Finset.mem_erase.mpr ⟨hi, Finsupp.mem_support_iff.mpr hdi⟩)
            omega
        rw [Finset.sum_eq_single e]
        · simp [coeff_C_mul, coeff_X]
        · intro e' _ hne'
          have hns : Finsupp.single e' 1 ≠ Finsupp.single e 1 := fun h ↦ hne' (by
            have := congrArg (fun f : Edge5 →₀ ℕ ↦ f e') h; simp [hne'] at this)
          simp [coeff_C_mul, coeff_X, hns]
        · intro h; exact absurd (Finset.mem_univ e) h
      · have h0 : H.coeff d = 0 := by
          by_contra hc0; apply h1; simpa [Finsupp.weight_apply, Finsupp.sum] using hH_hom hc0
        rw [h0]; symm; refine Finset.sum_eq_zero fun e _ ↦ ?_
        rw [coeff_C_mul, coeff_X]
        have hne' : Finsupp.single e 1 ≠ d := fun heq' ↦ h1 (by rw [← heq']; simp)
        simp [hne']
    conv_lhs => rw [hlin]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e₀)]
  let sub : Edge5 → MvPolynomial Edge5 K := fun e ↦
    if e = e₀ then MvPolynomial.C (-c₀⁻¹) * R else X e
  have hsub_R : aeval sub R = R := by
    simp only [R, map_sum, map_mul, aeval_C, algebraMap_eq, aeval_X]
    refine Finset.sum_congr rfl fun e he ↦ by simp [sub, (Finset.mem_erase.mp he).1]
  have hsub_H : aeval sub H = 0 := by
    rw [hH_eq, map_add, map_mul, aeval_C, algebraMap_eq, aeval_X, hsub_R]
    simp only [sub, ↓reduceIte]
    rw [← mul_assoc, ← map_mul, mul_neg, mul_inv_cancel₀ he₀, map_neg, map_one]; ring
  have hdvd_iff (P : MvPolynomial Edge5 K) : H ∣ P ↔ aeval sub P = 0 := by
    constructor
    · rintro ⟨Q, rfl⟩; rw [map_mul, hsub_H, zero_mul]
    · intro h0
      -- `X e₀ - sub e₀ = C c₀⁻¹ * H`, so `P - aeval sub P` is divisible by `H`!
      have hstep : ∀ Q : MvPolynomial Edge5 K, H ∣ (Q - aeval sub Q) := by
        intro Q
        induction Q using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq =>
          rw [map_add]
          have : p + q - (aeval sub p + aeval sub q) = (p - aeval sub p) + (q - aeval sub q) := by ring
          rw [this]; exact dvd_add hp hq
        | mul_X p e ih =>
          rw [map_mul, aeval_X]
          have : p * X e - aeval sub p * sub e = (p - aeval sub p) * X e + aeval sub p * (X e - sub e) := by ring
          rw [this]
          refine dvd_add (dvd_mul_of_dvd_left ih _) (dvd_mul_of_dvd_right ?_ _)
          by_cases he : e = e₀
          · subst he; simp only [sub, ↓reduceIte]
            refine ⟨MvPolynomial.C c₀⁻¹, ?_⟩
            rw [hH_eq, add_mul, mul_assoc, mul_comm (X e), ← mul_assoc, ← map_mul, mul_inv_cancel₀ he₀,
              map_one, one_mul, map_neg]; ring
          · simp [sub, he]
      have h := hstep P; rwa [h0, sub_zero] at h
  have hsub_A : aeval sub A ≠ 0 := fun h0 ↦ hnotA ((hdvd_iff A).mpr h0)
  have hsub_AB : aeval sub A * aeval sub B = 0 := by
    apply MvPolynomial.funext; intro u; rw [map_mul, map_zero]
    rw [eval_aeval_eq, eval_aeval_eq]
    have huH : eval (fun e ↦ eval u (sub e)) H = 0 := by
      rw [← eval_aeval_eq, hsub_H, map_zero]
    exact heq (fun e ↦ eval u (sub e)) huH
  exact (hdvd_iff B).mpr ((mul_eq_zero.mp hsub_AB).resolve_left hsub_A)

/-- Multiplicativity of non-divisibility by a nonzero homogeneous linear form `H`. -/
theorem not_dvd_mul_of_linear [Infinite K]
    {H A B : MvPolynomial Edge5 K} (hH_hom : H.IsHomogeneous 1) (hH_ne : H ≠ 0)
    (hA : ¬ (H ∣ A)) (hB : ¬ (H ∣ B)) : ¬ (H ∣ A * B) := by
  intro hAB
  apply hB
  refine eval_zero_of_prod_zero_mod_linear H A B hH_hom hH_ne hA fun u hu ↦ ?_
  obtain ⟨Q, hQ⟩ := hAB
  rw [← map_mul, hQ, map_mul, hu, zero_mul]

/-- Common `Q`-order extraction at a `(0, 1)` point: if `topA ≠ C μ * topB` everywhere (`diagTaylor1Vec(topA) ≠ 0`),
then `Q = pderiv top4V P - C μ * P` has an exact lowest `zeroTopCoeff` order `d ∈ {1, 2, 3}` with
`¬(G₂(CB; 0) ∣ G_d(CQ; 0))` (or directly yields a contradiction)!
Actually even simpler: we take ANY `d ≥ 1`, `μ : K` with `∀ W M, W.card + M.card < d → CQ W M = 0` and
`¬(paDvdFaceG 2 CB 0 1 c 0 ∣ paDvdFaceG d CQ 0 1 c 0)` as direct input! -/
theorem not_H_dvd_of_not_G2_dvd_01 {CB : Finset (Fin 6) → Finset (Fin 4) → K}
    {lam c : K} (hlam : lam ≠ 0) (hc : c ≠ 0)
    (H L0 L1 : MvPolynomial Edge5 K)
    (hH_hom : H.IsHomogeneous 1) (hH_ne : H ≠ 0)
    (hL0_hom : L0.IsHomogeneous 1) (hL0_ne : L0 ≠ 0)
    (hnot_L0_L1 : ¬ (L0 ∣ L1)) (hnot_H_L0 : ¬ (H ∣ L0)) (hnot_H_L1 : ¬ (H ∣ L1))
    (hG0 : paDvdFaceG 2 CB 0 1 c 0 = MvPolynomial.C (lam * c ^ 2) * (H * L0))
    (hG1 : paDvdFaceG 2 CB 0 1 c 1 = MvPolynomial.C (lam * c ^ 2) * (H * L1))
    (F : Fin 5 → MvPolynomial Edge5 K)
    (hcross : ∀ k₁ k₂ : Fin 5,
      F k₁ * paDvdFaceG 2 CB 0 1 c k₂ = F k₂ * paDvdFaceG 2 CB 0 1 c k₁)
    (hndvd : ¬ (paDvdFaceG 2 CB 0 1 c 0 ∣ F 0)) :
    ¬ (H ∣ F 0) ∧ ¬ (H ∣ F 1) := by
  have hCne : (MvPolynomial.C (lam * c ^ 2) : MvPolynomial Edge5 K) ≠ 0 := fun h0 ↦
    mul_ne_zero hlam (pow_ne_zero 2 hc) (MvPolynomial.C_injective Edge5 K (by simpa using h0))
  have hcr01 := hcross 0 1
  rw [hG0, hG1] at hcr01
  have hfac : (MvPolynomial.C (lam * c ^ 2) * H) * (F 0 * L1 - F 1 * L0) = 0 := by linear_combination hcr01
  have hFL : F 0 * L1 = F 1 * L0 := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hCne hH_ne))
  -- Primality of `L0` and `H`:
  have hIrr (P : MvPolynomial Edge5 K) (hP0 : P ≠ 0) (hPh : P.IsHomogeneous 1) : Prime P := by
    refine UniqueFactorizationMonoid.irreducible_iff_prime.mp ?_
    have hdeg1 : P.totalDegree = 1 := hPh.totalDegree hP0
    have hnotu : ¬ IsUnit P := by
      intro hu; obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
      have hc0 : P.coeff 0 = 0 := by
        by_contra hne; have := hPh hne; simp at this
      have h10 := congrArg (MvPolynomial.eval 0) hv
      rw [map_mul, map_one, ← mv_coeff_zero_eq_eval_zero, hc0, zero_mul] at h10
      exact zero_ne_one h10
    refine ⟨hnotu, fun a b hab ↦ ?_⟩
    have ha0 : a ≠ 0 := fun h ↦ hP0 (by rw [hab, h, zero_mul])
    have hb0 : b ≠ 0 := fun h ↦ hP0 (by rw [hab, h, mul_zero])
    by_cases ha : a.totalDegree = 0
    · left; have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp ha
      have hc0 : a.coeff 0 ≠ 0 := fun h ↦ ha0 (by rw [hC, h, map_zero])
      exact isUnit_iff_exists_inv.mpr ⟨MvPolynomial.C (a.coeff 0)⁻¹, by
        conv_lhs => arg 1; rw [hC]
        rw [← map_mul, mul_inv_cancel₀ hc0, map_one]⟩
    · by_cases hb : b.totalDegree = 0
      · right; have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hb
        have hc0 : b.coeff 0 ≠ 0 := fun h ↦ hb0 (by rw [hC, h, map_zero])
        exact isUnit_iff_exists_inv.mpr ⟨MvPolynomial.C (b.coeff 0)⁻¹, by
          conv_lhs => arg 1; rw [hC]
          rw [← map_mul, mul_inv_cancel₀ hc0, map_one]⟩
      · exfalso
        -- If both `a.totalDegree ≥ 1` and `b.totalDegree ≥ 1`, top homogeneous parts multiply to nonzero deg ≥ 2!
        have htop_ne (q : MvPolynomial Edge5 K) (hq : q ≠ 0) :
            MvPolynomial.homogeneousComponent q.totalDegree q ≠ 0 := by
          obtain ⟨d, hd, hmax⟩ := Finset.exists_mem_eq_sup' (MvPolynomial.support_nonempty.mpr hq)
            (fun d : Edge5 →₀ ℕ ↦ d.sum fun _ n ↦ n)
          have hds : d.sum (fun _ n ↦ n) = q.totalDegree :=
            le_antisymm (MvPolynomial.le_totalDegree hd)
              (Finset.sup_le fun e he ↦ by rw [← hmax]; exact Finset.le_sup' (fun x : Edge5 →₀ ℕ ↦ x.sum fun _ n ↦ n) he)
          intro h0; have hc' := congrArg (fun r : MvPolynomial Edge5 K ↦ r.coeff d) h0
          rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero] at hc'
          have hdeg : d.degree = q.totalDegree := by
            change ∑ i ∈ d.support, d i = q.totalDegree; simpa [Finsupp.sum] using hds
          rw [ite_eq_left hdeg] at hc'; exact MvPolynomial.mem_support_iff.mp hd hc'
        have hpr := mul_ne_zero (htop_ne a ha0) (htop_ne b hb0)
        obtain ⟨e, he⟩ : ∃ e, (MvPolynomial.homogeneousComponent a.totalDegree a *
            MvPolynomial.homogeneousComponent b.totalDegree b).coeff e ≠ 0 := by
          by_contra hall; push Not at hall
          exact hpr (by ext e; rw [AddMonoidAlgebra.coeff_zero]; exact hall e)
        have hed := ((MvPolynomial.homogeneousComponent_isHomogeneous a.totalDegree a).mul
          (MvPolynomial.homogeneousComponent_isHomogeneous b.totalDegree b)) he
        have heq : (MvPolynomial.homogeneousComponent a.totalDegree a *
            MvPolynomial.homogeneousComponent b.totalDegree b).coeff e = (a * b).coeff e := by
          rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          by_cases hax : a.coeff x.1 = 0
          · simp [MvPolynomial.coeff_homogeneousComponent, hax]
          · by_cases hbx : b.coeff x.2 = 0
            · simp [MvPolynomial.coeff_homogeneousComponent, hbx]
            · have hle1 : Finsupp.weight (1 : Edge5 → ℕ) x.1 ≤ a.totalDegree := by
                simpa [Finsupp.weight_apply, Finsupp.sum] using
                  MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hax)
              have hle2 : Finsupp.weight (1 : Edge5 → ℕ) x.2 ≤ b.totalDegree := by
                simpa [Finsupp.weight_apply, Finsupp.sum] using
                  MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hbx)
              have hadd : Finsupp.weight (1 : Edge5 → ℕ) x.1 + Finsupp.weight (1 : Edge5 → ℕ) x.2 =
                  a.totalDegree + b.totalDegree := by
                rw [← map_add, Finset.mem_antidiagonal.mp hx, hed]
              have hd1 : x.1.degree = a.totalDegree := by
                have : Finsupp.weight (1 : Edge5 → ℕ) x.1 = a.totalDegree := by omega
                rw [← this]; simp [Finsupp.degree, Finsupp.weight_apply, Finsupp.sum]; rfl
              have hd2 : x.2.degree = b.totalDegree := by
                have : Finsupp.weight (1 : Edge5 → ℕ) x.2 = b.totalDegree := by omega
                rw [← this]; simp [Finsupp.degree, Finsupp.weight_apply, Finsupp.sum]; rfl
              simp only [MvPolynomial.coeff_homogeneousComponent, hd1, hd2, ↓reduceIte]
        rw [heq, ← hab] at he
        have := hPh he; omega
  have hpL0 : Prime L0 := hIrr L0 hL0_ne hL0_hom
  have hpH : Prime H := hIrr H hH_ne hH_hom
  have hL0_F0 : L0 ∣ F 0 := (hpL0.dvd_or_dvd ⟨F 1, by linear_combination hFL⟩).resolve_right hnot_L0_L1
  obtain ⟨M, hM⟩ := hL0_F0
  have hF1 : F 1 = M * L1 := by
    have h1 : L0 * (M * L1 - F 1) = 0 := by rw [hM] at hFL; linear_combination hFL
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hL0_ne)).symm
  have hnot_H_M : ¬ (H ∣ M) := by
    rintro ⟨Q, rfl⟩
    apply hndvd; refine ⟨MvPolynomial.C (lam * c ^ 2)⁻¹ * Q, ?_⟩
    rw [hM, hG0]
    have h1 : (MvPolynomial.C (lam * c ^ 2) * MvPolynomial.C (lam * c ^ 2)⁻¹ : MvPolynomial Edge5 K) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ (mul_ne_zero hlam (pow_ne_zero 2 hc)), map_one]
    calc L0 * (H * Q) = 1 * (L0 * (H * Q)) := (one_mul _).symm
      _ = (MvPolynomial.C (lam * c ^ 2) * MvPolynomial.C (lam * c ^ 2)⁻¹) * (L0 * (H * Q)) := by rw [h1]
      _ = MvPolynomial.C (lam * c ^ 2) * (H * L0) * (MvPolynomial.C (lam * c ^ 2)⁻¹ * Q) := by ring
  exact ⟨fun h ↦ by rcases hpH.dvd_or_dvd (hM ▸ h) with h1 | h2; exact hnot_H_L0 h1; exact hnot_H_M h2,
         fun h ↦ by rcases hpH.dvd_or_dvd (hF1 ▸ h) with h1 | h2; exact hnot_H_M h1; exact hnot_H_L1 h2⟩

/-- Extract `a 0 = 0, a 1 = 0, a 3 = -a 2, a 2 ≠ 0` from a `(0, 1)` linear cancellation
`qbPoly4 p₁ p₂ = C (-c) * (X 0 - X 1) * paPoly4 a` (`c ≠ 0`, `∃ m, a m ≠ 0`). -/
theorem pa_vec_of_fac01 {p₁ p₂ c : K} {a : Fin 4 → K} (hc : c ≠ 0)
    (ha_ne : ∃ m : Fin 4, a m ≠ 0)
    (hfac : qbPoly4 p₁ p₂ = MvPolynomial.C (-c) * (X 0 - X 1) * paPoly4 a) :
    a 0 = 0 ∧ a 1 = 0 ∧ a 3 = -a 2 ∧ a 2 ≠ 0 := by
  have hev (v : Fin 4 → K) :
      p₁ * ((v 0 - v 1) * (v 2 - v 3)) + p₂ * ((v 0 - v 2) * (v 1 - v 3)) =
        (-c) * (v 0 - v 1) * (a 0 * v 0 + a 1 * v 1 + a 2 * v 2 + a 3 * v 3) := by
    have h := congrArg (MvPolynomial.eval v) hfac
    simp only [qbPoly4, b1Poly, b2Poly, paPoly4, Fin.sum_univ_four, map_add, map_sub,
      map_mul, eval_C, eval_X] at h
    linear_combination h
  have hp2 : p₂ = 0 := by
    have h := hev ![0, 0, 1, 1]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
    linear_combination h
  have h1000 := hev ![1, 0, 0, 0]
  have h0100 := hev ![0, 1, 0, 0]
  have h1010 := hev ![1, 0, 1, 0]
  have h1001 := hev ![1, 0, 0, 1]
  simp only [hp2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1000 h0100 h1010 h1001
  have ha0 : a 0 = 0 := (mul_eq_zero.mp (show c * a 0 = 0 by linear_combination h1000)).resolve_left hc
  have ha1 : a 1 = 0 := (mul_eq_zero.mp (show c * a 1 = 0 by linear_combination -h0100)).resolve_left hc
  have ha23 : a 3 = -a 2 := by
    have hsum : c * (a 2 + a 3) = 0 := by
      rw [ha0] at h1010 h1001; linear_combination h1010 + h1001
    have h0 := (mul_eq_zero.mp hsum).resolve_left hc
    linear_combination h0
  have ha2 : a 2 ≠ 0 := by
    intro h0; obtain ⟨m, hm⟩ := ha_ne
    fin_cases m
    · exact hm ha0
    · exact hm ha1
    · exact hm h0
    · exact hm (show a 3 = 0 by rw [ha23, h0, neg_zero])
  exact ⟨ha0, ha1, ha23, ha2⟩

/-- Explicit `paFace a j` formula when `a 0 = 0, a 1 = 0, a 3 = -a 2`. -/
theorem eval_paFace_of_01 {a : Fin 4 → K} (ha0 : a 0 = 0) (ha1 : a 1 = 0) (ha3 : a 3 = -a 2)
    (j : Fin 5) (u : Edge5 → K) :
    eval u (paFace a j) = a 2 * (u (edge5Of j 2) - u (edge5Of j 3)) := by
  simp only [paFace, Fin.sum_univ_four, map_add, map_mul, eval_C, eval_X, ha0, ha1, ha3]
  ring

/-- `derivLayerBPoly P w` evaluated at `![x₁, x₂, x₃, 0]` equals `zeroTopCoeff (pderiv w P) x₁ x₂ x₃ ∅ ∅`
for any `w ≠ top4V`. -/
theorem eval_derivLayerBPoly_zero_eq_zeroTopCoeff {P : MvPolynomial (Vertex 4) K}
    (w : Vertex 4) (x₁ x₂ x₃ : K) :
    eval ![x₁, x₂, x₃, 0] (derivLayerBPoly P w) = zeroTopCoeff (pderiv w P) x₁ x₂ x₃ ∅ ∅ := by
  rw [eval_derivLayerBPoly]
  unfold zeroTopCoeff zeroTopSubst topB
  have h0 : (zeroTopExp (∅ : Finset (Fin 6)) (∅ : Finset (Fin 4)) : Fin 6 ⊕ Fin 4 →₀ ℕ) = 0 := by
    ext i; cases i <;> simp [zeroTopExp]
  rw [h0, mv_coeff_zero_eq_eval_zero, eval_aeval_eq, eval_aeval_eq]
  congr 2; funext v; unfold topSubstVec zeroTopSubstVec
  split_ifs with h0' h1' h2' h3' <;> simp

/-- `derivLayerBPoly P bot4V = 0` whenever `layerPoly P = 0` and `P` is multiaffine. -/
theorem derivLayerBPoly_bot4V_eq_zero {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hL : layerPoly P = 0) :
    derivLayerBPoly P bot4V = 0 := by
  have hsub : aeval (fun i : Fin 5 ↦ if h : i.val < 4 then (X ⟨i.val, h⟩ : MvPolynomial (Fin 4) K) else 0)
      (layerPoly P) =
      aeval (fun v : Vertex 4 ↦
        if Cube.weight v = 0 then X 0
        else if Cube.weight v = 1 then X 1
        else if Cube.weight v = 2 then X 2
        else if Cube.weight v = 3 then X 3
        else (0 : MvPolynomial (Fin 4) K)) P := by
    unfold layerPoly
    rw [MvPolynomial.aeval_rename]
    congr 2; funext v; simp only [Function.comp_apply, weightFin5]
    have hw : Cube.weight v ≤ 4 := by revert v; decide
    by_cases h0 : Cube.weight v = 0
    · simp [h0]
    · by_cases h1 : Cube.weight v = 1
      · simp [h1]
      · by_cases h2 : Cube.weight v = 2
        · simp [h2]
        · by_cases h3 : Cube.weight v = 3
          · simp [h3]
          · have h4 : Cube.weight v = 4 := by omega
            simp [h4]
  have hP0 : aeval (fun v : Vertex 4 ↦
      if Cube.weight v = 0 then X 0
      else if Cube.weight v = 1 then X 1
      else if Cube.weight v = 2 then X 2
      else if Cube.weight v = 3 then X 3
      else (0 : MvPolynomial (Fin 4) K)) P = 0 := by
    rw [← hsub, hL, map_zero]
  have hpd : pderiv (0 : Fin 4) (aeval (fun v : Vertex 4 ↦
      if Cube.weight v = 0 then X 0
      else if Cube.weight v = 1 then X 1
      else if Cube.weight v = 2 then X 2
      else if Cube.weight v = 3 then X 3
      else (0 : MvPolynomial (Fin 4) K)) P) = derivLayerBPoly P bot4V := by
    unfold derivLayerBPoly
    conv_lhs => rw [eq_sum_sqExp_of_multiaffine hMA]
    conv_rhs => rw [eq_sum_sqExp_of_multiaffine hMA]
    rw [map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [map_mul, aeval_C, algebraMap_eq, pderiv_C_mul, pderiv_C_mul, map_mul, aeval_C, algebraMap_eq]
    congr 1
    by_cases hb : bot4V ∈ S
    · have hsplit : (∏ v ∈ S, (X v : MvPolynomial (Vertex 4) K)) =
          X bot4V * ∏ v ∈ S.erase bot4V, X v := (Finset.mul_prod_erase S _ hb).symm
      rw [hsplit, map_mul, aeval_X, show Cube.weight bot4V = 0 by decide, ite_eq_left rfl,
        Derivation.leibniz, Derivation.leibniz, pderiv_X_self, pderiv_X_self]
      have h0L : pderiv (0 : Fin 4) (aeval (fun v : Vertex 4 ↦
          if Cube.weight v = 0 then X 0
          else if Cube.weight v = 1 then X 1
          else if Cube.weight v = 2 then X 2
          else if Cube.weight v = 3 then X 3
          else (0 : MvPolynomial (Fin 4) K)) (∏ v ∈ S.erase bot4V, (X v : MvPolynomial (Vertex 4) K))) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars; intro hmem
        rw [map_prod] at hmem
        obtain ⟨v, hv, hvm⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
        rw [aeval_X] at hvm
        have hwb : ∀ u : Vertex 4, Cube.weight u = 0 → u = bot4V := by decide
        have hwn0 : Cube.weight v ≠ 0 := fun hw0 ↦ (Finset.mem_erase.mp hv).1 (hwb v hw0)
        split_ifs at hvm with h0 h1 h2 h3
        · exact hwn0 h0
        · simp [vars_X] at hvm
        · simp [vars_X] at hvm
        · simp [vars_X] at hvm
        · simp at hvm
      have h0R : pderiv bot4V (∏ v ∈ S.erase bot4V, (X v : MvPolynomial (Vertex 4) K)) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars; intro hmem
        obtain ⟨v, hv, hvm⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
        rw [vars_X, Finset.mem_singleton] at hvm
        exact (Finset.mem_erase.mp hv).1 hvm.symm
      rw [h0L, h0R]; simp
    · have h0L : pderiv (0 : Fin 4) (aeval (fun v : Vertex 4 ↦
          if Cube.weight v = 0 then X 0
          else if Cube.weight v = 1 then X 1
          else if Cube.weight v = 2 then X 2
          else if Cube.weight v = 3 then X 3
          else (0 : MvPolynomial (Fin 4) K)) (∏ v ∈ S, (X v : MvPolynomial (Vertex 4) K))) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars; intro hmem
        rw [map_prod] at hmem
        obtain ⟨v, hv, hvm⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
        rw [aeval_X] at hvm
        have hwb : ∀ u : Vertex 4, Cube.weight u = 0 → u = bot4V := by decide
        have hwn0 : Cube.weight v ≠ 0 := fun hw0 ↦ hb (hwb v hw0 ▸ hv)
        split_ifs at hvm with h0 h1 h2 h3
        · exact hwn0 h0
        · simp [vars_X] at hvm
        · simp [vars_X] at hvm
        · simp [vars_X] at hvm
        · simp at hvm
      have h0R : pderiv bot4V (∏ v ∈ S, (X v : MvPolynomial (Vertex 4) K)) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars; intro hmem
        obtain ⟨v, hv, hvm⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
        rw [vars_X, Finset.mem_singleton] at hvm
        exact hb (hvm ▸ hv)
      rw [h0L, h0R, map_zero]
  rw [← hpd, hP0, map_zero]

/-- `pderiv 0 (derivLayerBPoly P w) = derivLayerBPoly (pderiv bot4V P) w` for `w ≠ bot4V`. -/
theorem pderiv_zero_derivLayerBPoly {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (w : Vertex 4) :
    pderiv (0 : Fin 4) (derivLayerBPoly P w) = derivLayerBPoly (pderiv bot4V P) w := by
  have hMAw : IsMultiAffine (pderiv w P) := fun v ↦ (degreeOf_pderiv_le' w v P).trans (hMA v)
  have hcomm : pderiv bot4V (pderiv w P) = pderiv w (pderiv bot4V P) := pderiv_comm' _ _ _
  unfold derivLayerBPoly
  rw [← hcomm]
  conv_lhs => rw [eq_sum_sqExp_of_multiaffine hMAw]
  conv_rhs => rw [eq_sum_sqExp_of_multiaffine hMAw]
  rw [map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_mul, aeval_C, algebraMap_eq, pderiv_C_mul, pderiv_C_mul, map_mul, aeval_C, algebraMap_eq]
  congr 1
  by_cases hb : bot4V ∈ S
  · have hsplit : (∏ v ∈ S, (X v : MvPolynomial (Vertex 4) K)) =
        X bot4V * ∏ v ∈ S.erase bot4V, X v := (Finset.mul_prod_erase S _ hb).symm
    rw [hsplit, map_mul, aeval_X, show Cube.weight bot4V = 0 by decide, ite_eq_left rfl,
      Derivation.leibniz, Derivation.leibniz, pderiv_X_self, pderiv_X_self]
    have h0L : pderiv (0 : Fin 4) (aeval (fun v : Vertex 4 ↦
        if Cube.weight v = 0 then X 0
        else if Cube.weight v = 1 then X 1
        else if Cube.weight v = 2 then X 2
        else if Cube.weight v = 3 then X 3
        else (0 : MvPolynomial (Fin 4) K)) (∏ v ∈ S.erase bot4V, (X v : MvPolynomial (Vertex 4) K))) = 0 := by
      apply pderiv_eq_zero_of_notMem_vars; intro hmem
      rw [map_prod] at hmem
      obtain ⟨v, hv, hvm⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
      rw [aeval_X] at hvm
      have hwb : ∀ u : Vertex 4, Cube.weight u = 0 → u = bot4V := by decide
      have hwn0 : Cube.weight v ≠ 0 := fun hw0 ↦ (Finset.mem_erase.mp hv).1 (hwb v hw0)
      split_ifs at hvm with h0 h1 h2 h3
      · exact hwn0 h0
      · simp [vars_X] at hvm
      · simp [vars_X] at hvm
      · simp [vars_X] at hvm
      · simp at hvm
    have h0R : pderiv bot4V (∏ v ∈ S.erase bot4V, (X v : MvPolynomial (Vertex 4) K)) = 0 := by
      apply pderiv_eq_zero_of_notMem_vars; intro hmem
      obtain ⟨v, hv, hvm⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
      rw [vars_X, Finset.mem_singleton] at hvm
      exact (Finset.mem_erase.mp hv).1 hvm.symm
    rw [h0L, h0R]; simp
  · have h0L : pderiv (0 : Fin 4) (aeval (fun v : Vertex 4 ↦
        if Cube.weight v = 0 then X 0
        else if Cube.weight v = 1 then X 1
        else if Cube.weight v = 2 then X 2
        else if Cube.weight v = 3 then X 3
        else (0 : MvPolynomial (Fin 4) K)) (∏ v ∈ S, (X v : MvPolynomial (Vertex 4) K))) = 0 := by
      apply pderiv_eq_zero_of_notMem_vars; intro hmem
      rw [map_prod] at hmem
      obtain ⟨v, hv, hvm⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
      rw [aeval_X] at hvm
      have hwb : ∀ u : Vertex 4, Cube.weight u = 0 → u = bot4V := by decide
      have hwn0 : Cube.weight v ≠ 0 := fun hw0 ↦ hb (hwb v hw0 ▸ hv)
      split_ifs at hvm with h0 h1 h2 h3
      · exact hwn0 h0
      · simp [vars_X] at hvm
      · simp [vars_X] at hvm
      · simp [vars_X] at hvm
      · simp at hvm
    have h0R : pderiv bot4V (∏ v ∈ S, (X v : MvPolynomial (Vertex 4) K)) = 0 := by
      apply pderiv_eq_zero_of_notMem_vars; intro hmem
      obtain ⟨v, hv, hvm⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
      rw [vars_X, Finset.mem_singleton] at hvm
      exact hb (hvm ▸ hv)
    rw [h0L, h0R, map_zero]

/-- `eval ![x₁, x₂, x₃, 0] (derivLayerBPoly Q (lagW2 s)) = zeroTopCoeff Q x₁ x₂ x₃ {s} ∅`
for any multiaffine `Q`. -/
theorem eval_derivLayerBPoly_w2_zero {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (s : Fin 6) (x₁ x₂ x₃ : K) :
    eval ![x₁, x₂, x₃, 0] (derivLayerBPoly Q (lagW2 s)) = zeroTopCoeff Q x₁ x₂ x₃ {s} ∅ := by
  have hpd_s : aeval (topSubstVec x₁ x₂ x₃ (0 : K)) (pderiv (lagW2 s) Q) =
      aeval (fun i : Fin 6 ⊕ Fin 4 ↦ match i with | Sum.inl _ => (0 : MvPolynomial (Fin 4) K) | Sum.inr j => X j)
        (pderiv (Sum.inl s) (zeroTopSubst Q x₁ x₂ x₃)) := by
    conv_lhs => rw [eq_sum_sqExp_of_multiaffine hMA]
    conv_rhs => rw [zeroTopSubst, eq_sum_sqExp_of_multiaffine hMA]
    rw [map_sum, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [pderiv_C_mul, map_mul, aeval_C, algebraMap_eq, map_mul, aeval_C, algebraMap_eq,
      pderiv_C_mul, map_mul, aeval_C, algebraMap_eq]
    congr 1
    by_cases hs : lagW2 s ∈ S
    · have hsplit : (∏ v ∈ S, (X v : MvPolynomial (Vertex 4) K)) =
          X (lagW2 s) * ∏ v ∈ S.erase (lagW2 s), X v := (Finset.mul_prod_erase S _ hs).symm
      rw [hsplit, Derivation.leibniz, pderiv_X_self, map_mul, aeval_X]
      have hwl : Cube.weight (lagW2 s) = 2 := weight_lagW2 s
      have hidx : lagW2Idx (lagW2 s) = s := lagW2Idx_lagW2 s
      simp only [zeroTopSubstVec, hwl, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, hidx]
      rw [Derivation.leibniz, map_add (pderiv (Sum.inl s)), pderiv_C, pderiv_X_self, zero_add]
      have h0L : pderiv (lagW2 s) (∏ v ∈ S.erase (lagW2 s), (X v : MvPolynomial (Vertex 4) K)) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars; intro hmem
        obtain ⟨v, hv, hvm⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
        rw [vars_X, Finset.mem_singleton] at hvm
        exact (Finset.mem_erase.mp hv).1 hvm.symm
      have h0R : pderiv (Sum.inl s) (aeval (zeroTopSubstVec x₁ x₂ x₃) (∏ v ∈ S.erase (lagW2 s), (X v : MvPolynomial (Vertex 4) K))) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars; intro hmem
        rw [map_prod] at hmem
        obtain ⟨v, hv, hvm⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
        rw [aeval_X] at hvm; unfold zeroTopSubstVec at hvm
        split_ifs at hvm with h0 h1 h2 h3
        · simp at hvm
        · simp at hvm
        · have hne : lagW2Idx v ≠ s := fun heq ↦
            (Finset.mem_erase.mp hv).1 (by rw [← heq, lagW2_lagW2Idx h2])
          have hsub := vars_add_subset (MvPolynomial.C x₃) (X (Sum.inl (lagW2Idx v))) hvm
          simp only [vars_C, Finset.empty_union, vars_X, Finset.mem_singleton, Sum.inl.injEq] at hsub
          exact hne hsub.symm
        · simp [vars_X] at hvm
        · simp at hvm
      rw [h0L, h0R, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        mul_zero, zero_add, mul_zero, zero_add, mul_one, mul_one, mv_aeval_aeval]
      congr 2; funext v
      unfold topSubstVec zeroTopSubstVec; split_ifs <;> simp
    · have h0L : pderiv (lagW2 s) (∏ v ∈ S, (X v : MvPolynomial (Vertex 4) K)) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars; intro hmem
        obtain ⟨v, hv, hvm⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
        rw [vars_X, Finset.mem_singleton] at hvm
        exact hs (hvm ▸ hv)
      have h0R : pderiv (Sum.inl s) (aeval (zeroTopSubstVec x₁ x₂ x₃) (∏ v ∈ S, (X v : MvPolynomial (Vertex 4) K))) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars; intro hmem
        rw [map_prod] at hmem
        obtain ⟨v, hv, hvm⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
        rw [aeval_X] at hvm; unfold zeroTopSubstVec at hvm
        split_ifs at hvm with h0 h1 h2 h3
        · simp at hvm
        · simp at hvm
        · have hne : lagW2Idx v ≠ s := fun heq ↦ hs (by rw [← heq, lagW2_lagW2Idx h2]; exact hv)
          have hsub := vars_add_subset (MvPolynomial.C x₃) (X (Sum.inl (lagW2Idx v))) hvm
          simp only [vars_C, Finset.empty_union, vars_X, Finset.mem_singleton, Sum.inl.injEq] at hsub
          exact hne hsub.symm
        · simp [vars_X] at hvm
        · simp at hvm
      rw [h0L, h0R, map_zero, map_zero]
  rw [eval_derivLayerBPoly]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, topB, hpd_s]
  rw [eval_aeval_eq]
  have hev0 : (fun i : Fin 6 ⊕ Fin 4 ↦ eval (fun _ ↦ (0 : K))
      (match i with | Sum.inl _ => (0 : MvPolynomial (Fin 4) K) | Sum.inr j => X j)) = 0 := by
    funext i; cases i <;> simp
  rw [hev0, ← mv_coeff_zero_eq_eval_zero, coeff_pderiv]
  simp only [Finsupp.zero_apply, Nat.cast_zero, zero_add, mul_one]
  unfold zeroTopCoeff
  exact congrArg (fun d ↦ (zeroTopSubst Q x₁ x₂ x₃).coeff d)
    (by ext i; cases i <;> simp [zeroTopExp_inl, zeroTopExp_inr, Finsupp.single_apply, eq_comm])

/-- `eval ![x₁, x₂, x₃, 0] (derivLayerBPoly Q (lagW3 m)) = zeroTopCoeff Q x₁ x₂ x₃ ∅ {m}`
for any multiaffine `Q`. -/
theorem eval_derivLayerBPoly_w3_zero {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (m : Fin 4) (x₁ x₂ x₃ : K) :
    eval ![x₁, x₂, x₃, 0] (derivLayerBPoly Q (lagW3 m)) = zeroTopCoeff Q x₁ x₂ x₃ ∅ {m} := by
  have hpd_m : aeval (topSubstVec x₁ x₂ x₃ (0 : K)) (pderiv (lagW3 m) Q) =
      aeval (fun i : Fin 6 ⊕ Fin 4 ↦ match i with | Sum.inl _ => (0 : MvPolynomial (Fin 4) K) | Sum.inr j => X j)
        (pderiv (Sum.inr m) (zeroTopSubst Q x₁ x₂ x₃)) := by
    conv_lhs => rw [eq_sum_sqExp_of_multiaffine hMA]
    conv_rhs => rw [zeroTopSubst, eq_sum_sqExp_of_multiaffine hMA]
    rw [map_sum, map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [pderiv_C_mul, map_mul, aeval_C, algebraMap_eq, map_mul, aeval_C, algebraMap_eq,
      pderiv_C_mul, map_mul, aeval_C, algebraMap_eq]
    congr 1
    by_cases hm : lagW3 m ∈ S
    · have hsplit : (∏ v ∈ S, (X v : MvPolynomial (Vertex 4) K)) =
          X (lagW3 m) * ∏ v ∈ S.erase (lagW3 m), X v := (Finset.mul_prod_erase S _ hm).symm
      rw [hsplit, Derivation.leibniz, pderiv_X_self, map_mul, aeval_X]
      have hwl : Cube.weight (lagW3 m) = 3 := weight_lagW3 m
      have hidx : lagW3Idx (lagW3 m) = m := lagW3Idx_lagW3 m
      simp only [zeroTopSubstVec, hwl, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
        show (3 : ℕ) ≠ 2 by decide, ↓reduceIte, hidx]
      rw [Derivation.leibniz, pderiv_X_self]
      have h0L : pderiv (lagW3 m) (∏ v ∈ S.erase (lagW3 m), (X v : MvPolynomial (Vertex 4) K)) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars; intro hmem
        obtain ⟨v, hv, hvm⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
        rw [vars_X, Finset.mem_singleton] at hvm
        exact (Finset.mem_erase.mp hv).1 hvm.symm
      have h0R : pderiv (Sum.inr m) (aeval (zeroTopSubstVec x₁ x₂ x₃) (∏ v ∈ S.erase (lagW3 m), (X v : MvPolynomial (Vertex 4) K))) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars; intro hmem
        rw [map_prod] at hmem
        obtain ⟨v, hv, hvm⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
        rw [aeval_X] at hvm; unfold zeroTopSubstVec at hvm
        split_ifs at hvm with h0 h1 h2 h3
        · simp at hvm
        · simp at hvm
        · have hsub := vars_add_subset (MvPolynomial.C x₃) (X (Sum.inl (lagW2Idx v))) hvm
          simp only [vars_C, Finset.empty_union, vars_X, Finset.mem_singleton] at hsub
          exact nomatch hsub
        · have hne : lagW3Idx v ≠ m := fun heq ↦
            (Finset.mem_erase.mp hv).1 (by rw [← heq, lagW3_lagW3Idx h3])
          simp [vars_X] at hvm; exact hne hvm.symm
        · simp at hvm
      rw [h0L, h0R, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        mul_zero, zero_add, mul_zero, zero_add, mul_one, mul_one, mv_aeval_aeval]
      congr 2; funext v
      unfold topSubstVec zeroTopSubstVec; split_ifs <;> simp
    · have h0L : pderiv (lagW3 m) (∏ v ∈ S, (X v : MvPolynomial (Vertex 4) K)) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars; intro hmem
        obtain ⟨v, hv, hvm⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
        rw [vars_X, Finset.mem_singleton] at hvm
        exact hm (hvm ▸ hv)
      have h0R : pderiv (Sum.inr m) (aeval (zeroTopSubstVec x₁ x₂ x₃) (∏ v ∈ S, (X v : MvPolynomial (Vertex 4) K))) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars; intro hmem
        rw [map_prod] at hmem
        obtain ⟨v, hv, hvm⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
        rw [aeval_X] at hvm; unfold zeroTopSubstVec at hvm
        split_ifs at hvm with h0 h1 h2 h3
        · simp at hvm
        · simp at hvm
        · have hsub := vars_add_subset (MvPolynomial.C x₃) (X (Sum.inl (lagW2Idx v))) hvm
          simp only [vars_C, Finset.empty_union, vars_X, Finset.mem_singleton] at hsub
          exact nomatch hsub
        · have hne : lagW3Idx v ≠ m := fun heq ↦ hm (by rw [← heq, lagW3_lagW3Idx h3]; exact hv)
          simp [vars_X] at hvm; exact hne hvm.symm
        · simp at hvm
      rw [h0L, h0R, map_zero, map_zero]
  rw [eval_derivLayerBPoly]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, topB, hpd_m]
  rw [eval_aeval_eq]
  have hev0 : (fun i : Fin 6 ⊕ Fin 4 ↦ eval (fun _ ↦ (0 : K))
      (match i with | Sum.inl _ => (0 : MvPolynomial (Fin 4) K) | Sum.inr j => X j)) = 0 := by
    funext i; cases i <;> simp
  rw [hev0, ← mv_coeff_zero_eq_eval_zero, coeff_pderiv]
  simp only [Finsupp.zero_apply, Nat.cast_zero, zero_add, mul_one]
  unfold zeroTopCoeff
  exact congrArg (fun d ↦ (zeroTopSubst Q x₁ x₂ x₃).coeff d)
    (by ext i; cases i <;> simp [zeroTopExp_inl, zeroTopExp_inr, Finsupp.single_apply, eq_comm])

/-- `eval x (derivLayerBPoly P (lagW3 m)) = diagTaylor1Vec (x 3) (topB P (x 0) (x 1) (x 2)) m`. -/
theorem eval_derivLayerBPoly_lagW3 {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (m : Fin 4) (x : Fin 4 → K) :
    eval x (derivLayerBPoly P (lagW3 m)) = diagTaylor1Vec (x 3) (topB P (x 0) (x 1) (x 2)) m := by
  unfold derivLayerBPoly diagTaylor1Vec topB
  have hpd_comm : pderiv m (aeval (topSubstVec (x 0) (x 1) (x 2) (0 : K)) P) =
      aeval (topSubstVec (x 0) (x 1) (x 2) (0 : K)) (pderiv (lagW3 m) P) := by
    conv_lhs => rw [eq_sum_sqExp_of_multiaffine hMA]
    conv_rhs => rw [eq_sum_sqExp_of_multiaffine hMA]
    rw [map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [map_mul, aeval_C, algebraMap_eq, pderiv_C_mul, pderiv_C_mul, map_mul, aeval_C, algebraMap_eq]
    congr 1
    by_cases hm : lagW3 m ∈ S
    · have hsplit : (∏ v ∈ S, (X v : MvPolynomial (Vertex 4) K)) =
          X (lagW3 m) * ∏ v ∈ S.erase (lagW3 m), X v := (Finset.mul_prod_erase S _ hm).symm
      have hts : topSubstVec (x 0) (x 1) (x 2) (0 : K) (lagW3 m) = X m := by
        simp [topSubstVec, weight_lagW3, lagW3Idx_lagW3]
      rw [hsplit, map_mul, aeval_X, hts, Derivation.leibniz, Derivation.leibniz,
        pderiv_X_self, pderiv_X_self]
      have h0L : pderiv m (aeval (topSubstVec (x 0) (x 1) (x 2) (0 : K)) (∏ v ∈ S.erase (lagW3 m), (X v : MvPolynomial (Vertex 4) K))) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars; intro hmem
        rw [map_prod] at hmem
        obtain ⟨v, hv, hvm⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
        rw [aeval_X] at hvm
        unfold topSubstVec at hvm
        split_ifs at hvm with h0 h1 h2 h3
        · simp at hvm
        · simp at hvm
        · simp at hvm
        · rw [vars_X, Finset.mem_singleton] at hvm
          exact (Finset.mem_erase.mp hv).1 (by rw [hvm, lagW3_lagW3Idx h3])
        · simp at hvm
      have h0R : pderiv (lagW3 m) (∏ v ∈ S.erase (lagW3 m), (X v : MvPolynomial (Vertex 4) K)) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars; intro hmem
        obtain ⟨v, hv, hvm⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
        rw [vars_X, Finset.mem_singleton] at hvm
        exact (Finset.mem_erase.mp hv).1 hvm.symm
      rw [h0L, h0R]; simp
    · have h0L : pderiv m (aeval (topSubstVec (x 0) (x 1) (x 2) (0 : K)) (∏ v ∈ S, (X v : MvPolynomial (Vertex 4) K))) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars; intro hmem
        rw [map_prod] at hmem
        obtain ⟨v, hv, hvm⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
        rw [aeval_X] at hvm
        unfold topSubstVec at hvm
        split_ifs at hvm with h0 h1 h2 h3
        · simp at hvm
        · simp at hvm
        · simp at hvm
        · rw [vars_X, Finset.mem_singleton] at hvm
          exact hm (by rw [hvm, lagW3_lagW3Idx h3]; exact hv)
        · simp at hvm
      have h0R : pderiv (lagW3 m) (∏ v ∈ S, (X v : MvPolynomial (Vertex 4) K)) = 0 := by
        apply pderiv_eq_zero_of_notMem_vars; intro hmem
        obtain ⟨v, hv, hvm⟩ := Finset.mem_biUnion.mp (vars_prod _ hmem)
        rw [vars_X, Finset.mem_singleton] at hvm
        exact hm (hvm ▸ hv)
      rw [h0L, h0R, map_zero]
  rw [hpd_comm, eval_aeval_eq, eval_aeval_eq]
  congr 2; funext v; unfold topSubstVec
  split_ifs <;> simp

end ZeroOneHelpers

/-! ## Section 3: Killing `IsPRedRemNorm 0 1` in ONE Perturbation (`w2Init5 0 4`) -/

section KillPRedRem01

variable {K : Type*} [Field K]

private def mkE (a b : Fin 5) (h : a < b) : Edge5 := mkEdge5 a b h

private def e0 : Edge5 := mkEdge5 0 1 (by decide)
private def e1 : Edge5 := mkEdge5 0 2 (by decide)
private def e2 : Edge5 := mkEdge5 0 3 (by decide)
private def e3 : Edge5 := mkEdge5 0 4 (by decide)
private def e4 : Edge5 := mkEdge5 1 2 (by decide)
private def e5 : Edge5 := mkEdge5 1 3 (by decide)
private def e6 : Edge5 := mkEdge5 1 4 (by decide)
private def e7 : Edge5 := mkEdge5 2 3 (by decide)
private def e8 : Edge5 := mkEdge5 2 4 (by decide)
private def e9 : Edge5 := mkEdge5 3 4 (by decide)

private def vec10 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : K) : Edge5 → K := fun e ↦
  match e.1.1.val, e.1.2.val with
  | 0, 1 => v0 | 0, 2 => v1 | 0, 3 => v2 | 0, 4 => v3
  | 1, 2 => v4 | 1, 3 => v5 | 1, 4 => v6
  | 2, 3 => v7 | 2, 4 => v8 | _, _ => v9

omit [Field K] in
@[simp] private theorem vec10_e0 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : K) : vec10 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 e0 = v0 := rfl
omit [Field K] in
@[simp] private theorem vec10_e1 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : K) : vec10 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 e1 = v1 := rfl
omit [Field K] in
@[simp] private theorem vec10_e2 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : K) : vec10 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 e2 = v2 := rfl
omit [Field K] in
@[simp] private theorem vec10_e3 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : K) : vec10 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 e3 = v3 := rfl
omit [Field K] in
@[simp] private theorem vec10_e4 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : K) : vec10 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 e4 = v4 := rfl
omit [Field K] in
@[simp] private theorem vec10_e5 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : K) : vec10 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 e5 = v5 := rfl
omit [Field K] in
@[simp] private theorem vec10_e6 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : K) : vec10 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 e6 = v6 := rfl
omit [Field K] in
@[simp] private theorem vec10_e7 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : K) : vec10 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 e7 = v7 := rfl
omit [Field K] in
@[simp] private theorem vec10_e8 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : K) : vec10 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 e8 = v8 := rfl
omit [Field K] in
@[simp] private theorem vec10_e9 (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 : K) : vec10 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 e9 = v9 := rfl

@[simp] private theorem edge5Of_0_0 : edge5Of 0 0 = e0 := rfl
@[simp] private theorem edge5Of_0_1 : edge5Of 0 1 = e1 := rfl
@[simp] private theorem edge5Of_0_2 : edge5Of 0 2 = e2 := rfl
@[simp] private theorem edge5Of_0_3 : edge5Of 0 3 = e3 := rfl
@[simp] private theorem edge5Of_1_0 : edge5Of 1 0 = e0 := rfl
@[simp] private theorem edge5Of_1_1 : edge5Of 1 1 = e4 := rfl
@[simp] private theorem edge5Of_1_2 : edge5Of 1 2 = e5 := rfl
@[simp] private theorem edge5Of_1_3 : edge5Of 1 3 = e6 := rfl
@[simp] private theorem edge5Of_2_0 : edge5Of 2 0 = e1 := rfl
@[simp] private theorem edge5Of_2_1 : edge5Of 2 1 = e4 := rfl
@[simp] private theorem edge5Of_2_2 : edge5Of 2 2 = e7 := rfl
@[simp] private theorem edge5Of_2_3 : edge5Of 2 3 = e8 := rfl
@[simp] private theorem edge5Of_3_0 : edge5Of 3 0 = e2 := rfl
@[simp] private theorem edge5Of_3_1 : edge5Of 3 1 = e5 := rfl
@[simp] private theorem edge5Of_3_2 : edge5Of 3 2 = e7 := rfl
@[simp] private theorem edge5Of_3_3 : edge5Of 3 3 = e9 := rfl
@[simp] private theorem edge5Of_4_0 : edge5Of 4 0 = e3 := rfl
@[simp] private theorem edge5Of_4_1 : edge5Of 4 1 = e6 := rfl
@[simp] private theorem edge5Of_4_2 : edge5Of 4 2 = e8 := rfl
@[simp] private theorem edge5Of_4_3 : edge5Of 4 3 = e9 := rfl

@[simp] private theorem mkEdge5_0_1 (h : (0 : Fin 5) < 1) : mkEdge5 0 1 h = e0 := rfl
@[simp] private theorem mkEdge5_0_2 (h : (0 : Fin 5) < 2) : mkEdge5 0 2 h = e1 := rfl
@[simp] private theorem mkEdge5_0_3 (h : (0 : Fin 5) < 3) : mkEdge5 0 3 h = e2 := rfl
@[simp] private theorem mkEdge5_0_4 (h : (0 : Fin 5) < 4) : mkEdge5 0 4 h = e3 := rfl
@[simp] private theorem mkEdge5_1_2 (h : (1 : Fin 5) < 2) : mkEdge5 1 2 h = e4 := rfl
@[simp] private theorem mkEdge5_1_3 (h : (1 : Fin 5) < 3) : mkEdge5 1 3 h = e5 := rfl
@[simp] private theorem mkEdge5_1_4 (h : (1 : Fin 5) < 4) : mkEdge5 1 4 h = e6 := rfl
@[simp] private theorem mkEdge5_2_3 (h : (2 : Fin 5) < 3) : mkEdge5 2 3 h = e7 := rfl
@[simp] private theorem mkEdge5_2_4 (h : (2 : Fin 5) < 4) : mkEdge5 2 4 h = e8 := rfl
@[simp] private theorem mkEdge5_3_4 (h : (3 : Fin 5) < 4) : mkEdge5 3 4 h = e9 := rfl

@[simp] private theorem fw2_0_0 : faceW2Edge 0 0 = e4 := rfl
@[simp] private theorem fw2_0_1 : faceW2Edge 0 1 = e5 := rfl
@[simp] private theorem fw2_0_2 : faceW2Edge 0 2 = e6 := rfl
@[simp] private theorem fw2_0_3 : faceW2Edge 0 3 = e7 := rfl
@[simp] private theorem fw2_0_4 : faceW2Edge 0 4 = e8 := rfl
@[simp] private theorem fw2_0_5 : faceW2Edge 0 5 = e9 := rfl
@[simp] private theorem fw2_1_0 : faceW2Edge 1 0 = e1 := rfl
@[simp] private theorem fw2_1_1 : faceW2Edge 1 1 = e2 := rfl
@[simp] private theorem fw2_1_2 : faceW2Edge 1 2 = e3 := rfl
@[simp] private theorem fw2_1_3 : faceW2Edge 1 3 = e7 := rfl
@[simp] private theorem fw2_1_4 : faceW2Edge 1 4 = e8 := rfl
@[simp] private theorem fw2_1_5 : faceW2Edge 1 5 = e9 := rfl
@[simp] private theorem fw2_2_0 : faceW2Edge 2 0 = e0 := rfl
@[simp] private theorem fw2_2_1 : faceW2Edge 2 1 = e2 := rfl
@[simp] private theorem fw2_2_2 : faceW2Edge 2 2 = e3 := rfl
@[simp] private theorem fw2_2_3 : faceW2Edge 2 3 = e5 := rfl
@[simp] private theorem fw2_2_4 : faceW2Edge 2 4 = e6 := rfl
@[simp] private theorem fw2_2_5 : faceW2Edge 2 5 = e9 := rfl
@[simp] private theorem fw2_3_0 : faceW2Edge 3 0 = e0 := rfl
@[simp] private theorem fw2_3_1 : faceW2Edge 3 1 = e1 := rfl
@[simp] private theorem fw2_3_2 : faceW2Edge 3 2 = e3 := rfl
@[simp] private theorem fw2_3_3 : faceW2Edge 3 3 = e4 := rfl
@[simp] private theorem fw2_3_4 : faceW2Edge 3 4 = e6 := rfl
@[simp] private theorem fw2_3_5 : faceW2Edge 3 5 = e8 := rfl
@[simp] private theorem fw2_4_0 : faceW2Edge 4 0 = e0 := rfl
@[simp] private theorem fw2_4_1 : faceW2Edge 4 1 = e1 := rfl
@[simp] private theorem fw2_4_2 : faceW2Edge 4 2 = e2 := rfl
@[simp] private theorem fw2_4_3 : faceW2Edge 4 3 = e4 := rfl
@[simp] private theorem fw2_4_4 : faceW2Edge 4 4 = e5 := rfl
@[simp] private theorem fw2_4_5 : faceW2Edge 4 5 = e7 := rfl

@[simp] private theorem succAbove5_0_0 : (0 : Fin 5).succAbove 0 = 1 := rfl
@[simp] private theorem succAbove5_0_1 : (0 : Fin 5).succAbove 1 = 2 := rfl
@[simp] private theorem succAbove5_0_2 : (0 : Fin 5).succAbove 2 = 3 := rfl
@[simp] private theorem succAbove5_0_3 : (0 : Fin 5).succAbove 3 = 4 := rfl
@[simp] private theorem succAbove5_1_0 : (1 : Fin 5).succAbove 0 = 0 := rfl
@[simp] private theorem succAbove5_1_1 : (1 : Fin 5).succAbove 1 = 2 := rfl
@[simp] private theorem succAbove5_1_2 : (1 : Fin 5).succAbove 2 = 3 := rfl
@[simp] private theorem succAbove5_1_3 : (1 : Fin 5).succAbove 3 = 4 := rfl
@[simp] private theorem succAbove5_2_0 : (2 : Fin 5).succAbove 0 = 0 := rfl
@[simp] private theorem succAbove5_2_1 : (2 : Fin 5).succAbove 1 = 1 := rfl
@[simp] private theorem succAbove5_2_2 : (2 : Fin 5).succAbove 2 = 3 := rfl
@[simp] private theorem succAbove5_2_3 : (2 : Fin 5).succAbove 3 = 4 := rfl
@[simp] private theorem succAbove5_3_0 : (3 : Fin 5).succAbove 0 = 0 := rfl
@[simp] private theorem succAbove5_3_1 : (3 : Fin 5).succAbove 1 = 1 := rfl
@[simp] private theorem succAbove5_3_2 : (3 : Fin 5).succAbove 2 = 2 := rfl
@[simp] private theorem succAbove5_3_3 : (3 : Fin 5).succAbove 3 = 4 := rfl
@[simp] private theorem succAbove5_4_0 : (4 : Fin 5).succAbove 0 = 0 := rfl
@[simp] private theorem succAbove5_4_1 : (4 : Fin 5).succAbove 1 = 1 := rfl
@[simp] private theorem succAbove5_4_2 : (4 : Fin 5).succAbove 2 = 2 := rfl
@[simp] private theorem succAbove5_4_3 : (4 : Fin 5).succAbove 3 = 3 := rfl

private theorem eval_paDvdFaceG_two_of_fac01 {CB : Finset (Fin 6) → Finset (Fin 4) → K}
    {lam c : K} {hq hr : Fin 6 → K}
    (h33 : ∀ M : Finset (Fin 4), M.card = 2 → CB ∅ M = lam * pairB33 0 1 M)
    (h23 : ∀ s : Fin 6, CB {s} {2} = lam * c * hq s ∧ CB {s} {3} = -(lam * c * hq s) ∧
      CB {s} {0} = lam * c * hr s ∧ CB {s} {1} = -(lam * c * hr s) ∧ hq s * hr s = 0)
    (h22 : ∀ s t : Fin 6, s < t → CB {s, t} ∅ = lam * c ^ 2 * (hq s * hr t + hq t * hr s))
    (k : Fin 5) (u : Edge5 → K) :
    eval u (paDvdFaceG 2 CB 0 1 c k) =
      lam *
        eval u (rLin 0 1 c (k.succAbove 0) - rLin 0 1 c (k.succAbove 1) +
          MvPolynomial.C c * ∑ s : Fin 6, MvPolynomial.C (hq s) * X (faceW2Edge k s)) *
        eval u (rLin 0 1 c (k.succAbove 2) - rLin 0 1 c (k.succAbove 3) +
          MvPolynomial.C c * ∑ s : Fin 6, MvPolynomial.C (hr s) * X (faceW2Edge k s)) := by
  rw [eval_paDvdFaceG_direct, faceG_two_eq_mul_of_fac01 h33 h23 h22]
  simp only [map_add, map_sub, map_mul, map_sum, eval_C, eval_X]

private theorem normCB_unpack_01 {CB : Finset (Fin 6) → Finset (Fin 4) → K}
    {lam c : K} (hlam : lam ≠ 0) (hc : c ≠ 0) :
    (∀ s m, CB {s} {m} = lam * c * normCB CB lam c {s} {m}) ∧
    (∀ s t, s < t → CB {s, t} ∅ = lam * c ^ 2 * normCB CB lam c {s, t} ∅) := by
  refine ⟨fun s m ↦ ?_, fun s t hst ↦ ?_⟩
  · simp only [normCB, Finset.card_singleton, show (2 : ℕ) - 1 = 1 by decide, pow_one]
    rw [mul_div_cancel₀ _ (mul_ne_zero hlam hc)]
  · have hcard : ({s, t} : Finset (Fin 6)).card = 2 := Finset.card_pair (ne_of_lt hst)
    simp only [normCB, Finset.card_empty, Nat.sub_zero]
    rw [mul_div_cancel₀ _ (mul_ne_zero hlam (pow_ne_zero 2 hc))]

set_option maxHeartbeats 1600000 in
/-- **Killer 1 (`pa_dvd_B2_no_P_red_rem_01`)**:
No multiaffine `P` with `crossPoly4 = 0` and `layerPoly P = 0` can lie in the `IsPRedRemNorm 0 1`
background on a nonempty Zariski open set `{G ≠ 0} ⊆ K⁴`!
Proof: single perturbation `v₀ = w2Init5 0 4` on `(k₀ = 1, k = 3)` (`r = 2` kills `bw_3 ≡ 0`,
then `r = 1` kills `∂_{w_3} ∂_{z_2} B ≡ 0`, contradicting `CB {3} {2} = -lam * c ≠ 0` at `x₃ = 0`). -/
theorem pa_dvd_B2_no_P_red_rem_01 [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (hL : layerPoly P = 0)
    (G : MvPolynomial (Fin 4) K) (hG : G ≠ 0)
    (hopen : ∀ x : Fin 4 → K, eval x G ≠ 0 →
      ∃ (c lam μ : K) (d : ℕ), c ≠ 0 ∧ lam ≠ 0 ∧ 1 ≤ d ∧
        (topB P (x 0) (x 1) (x 2) =
          MvPolynomial.C ((topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 2})) * b1Poly +
          MvPolynomial.C ((topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 1})) * b2Poly) ∧
        (∃ m : Fin 4, diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)) m ≠ 0) ∧
        (qbPoly4 ((topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 2}))
                 ((topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 1})) =
          MvPolynomial.C (-c) * (X 0 - X 1) * paPoly4 (diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)))) ∧
        (∀ W M, W.card + M.card < 2 → zeroTopCoeff P (x 1) (x 2) (x 3) W M = 0) ∧
        (∀ M : Finset (Fin 4), M.card = 2 → zeroTopCoeff P (x 1) (x 2) (x 3) ∅ M = lam * pairB33 0 1 M) ∧
        IsPRedRemNorm 0 1 (normCB (zeroTopCoeff P (x 1) (x 2) (x 3)) lam c) ∧
        (∀ W M, W.card + M.card < d →
          zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3) W M = 0) ∧
        (∀ k₁ k₂ : Fin 5,
          paDvdFaceG d (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3)) 0 1 c k₁ *
            paDvdFaceG 2 (zeroTopCoeff P (x 1) (x 2) (x 3)) 0 1 c k₂ =
          paDvdFaceG d (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3)) 0 1 c k₂ *
            paDvdFaceG 2 (zeroTopCoeff P (x 1) (x 2) (x 3)) 0 1 c k₁) ∧
        ¬ (paDvdFaceG 2 (zeroTopCoeff P (x 1) (x 2) (x 3)) 0 1 c 0 ∣
           paDvdFaceG d (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3)) 0 1 c 0)) :
    False := by
  let H_rem : MvPolynomial Edge5 K := X e2 - X e3 - X e5 + X e6
  let L0_rem : MvPolynomial Edge5 K := X e0 - X e1 + X e5 - X e7
  let L1_rem : MvPolynomial Edge5 K := X e0 - MvPolynomial.C (2 : K) * X e1 + X e2 + X e4 - X e7
  have hH_hom : H_rem.IsHomogeneous 1 := by
    refine (((MvPolynomial.isHomogeneous_X K e2).sub (MvPolynomial.isHomogeneous_X K e3)).sub
      (MvPolynomial.isHomogeneous_X K e5)).add (MvPolynomial.isHomogeneous_X K e6)
  have hL0_hom : L0_rem.IsHomogeneous 1 := by
    refine (((MvPolynomial.isHomogeneous_X K e0).sub (MvPolynomial.isHomogeneous_X K e1)).add
      (MvPolynomial.isHomogeneous_X K e5)).sub (MvPolynomial.isHomogeneous_X K e7)
  have hH_ne : H_rem ≠ 0 := fun h0 ↦ by
    have h := congrArg (MvPolynomial.eval (vec10 (0:K) 0 1 0 0 0 0 0 0 0)) h0
    simp [H_rem, vec10, e2, e3, e5, e6, mkEdge5] at h
  have hL0_ne : L0_rem ≠ 0 := fun h0 ↦ by
    have h := congrArg (MvPolynomial.eval (vec10 (1:K) 0 0 0 0 0 0 0 0 0)) h0
    simp [L0_rem, vec10, e0, e1, e5, e7, mkEdge5] at h
  have hnot_L0_L1 : ¬ (L0_rem ∣ L1_rem) := by
    rintro ⟨Q, hQ⟩
    have h := congrArg (MvPolynomial.eval (vec10 (0:K) 0 0 0 1 0 0 0 0 0)) hQ
    simp [L0_rem, L1_rem, vec10, e0, e1, e2, e4, e5, e7, mkEdge5] at h
  have hnot_H_L0 : ¬ (H_rem ∣ L0_rem) := by
    rintro ⟨Q, hQ⟩
    have h := congrArg (MvPolynomial.eval (vec10 (1:K) 0 0 0 0 0 0 0 0 0)) hQ
    simp [H_rem, L0_rem, vec10, e0, e1, e2, e3, e5, e6, e7, mkEdge5] at h
  have hnot_H_L1 : ¬ (H_rem ∣ L1_rem) := by
    rintro ⟨Q, hQ⟩
    have h := congrArg (MvPolynomial.eval (vec10 (1:K) 0 0 0 0 0 0 0 0 0)) hQ
    simp [H_rem, L1_rem, vec10, e0, e1, e2, e3, e4, e5, e6, e7, mkEdge5] at h
  let hq : Fin 6 → K := fun s ↦ if s = 1 then 1 else if s = 3 then -1 else 0
  let hr : Fin 6 → K := fun _ ↦ 0
  let v₀ : InitialVertex 4 := w2Init5 0 4 (by decide)
  -- Common per-point setup helper: yields `H_rem ∣ B1 3` for `v₀ = w2Init5 0 4` at `r = 2` or `r = 1`!
  have hget_H_dvd (x : Fin 4 → K) (hxG : eval x G ≠ 0) :
      ∃ (c lam : K), c ≠ 0 ∧ lam ≠ 0 ∧
        zeroTopCoeff P (x 1) (x 2) (x 3) {3} {2} = -(lam * c) ∧
        eval x (derivLayerBPoly P (lagW2 3)) = 0 ∧
        (eval x (derivLayerBPoly P (lagW2 3)) = 0 → eval x (derivTaylor1BPoly P (lagW2 3) 2) = 0) := by
    obtain ⟨c, lam, μ, d, hc, hlam, hd1, hB_span, ha_ne, hfac, hCB_van, hCB33, hRem, hCQ_van, hQ_cross, hndvd⟩ :=
      hopen x hxG
    rcases hRem with ⟨_, hN2, hN3, hN0, hN1, hN22⟩ | ⟨⟨h02, _⟩, _⟩
    · have hunp := normCB_unpack_01 (CB := zeroTopCoeff P (x 1) (x 2) (x 3)) hlam hc
      have hCB23 : ∀ s : Fin 6,
          zeroTopCoeff P (x 1) (x 2) (x 3) {s} {2} = lam * c * hq s ∧
          zeroTopCoeff P (x 1) (x 2) (x 3) {s} {3} = -(lam * c * hq s) ∧
          zeroTopCoeff P (x 1) (x 2) (x 3) {s} {0} = lam * c * hr s ∧
          zeroTopCoeff P (x 1) (x 2) (x 3) {s} {1} = -(lam * c * hr s) ∧ hq s * hr s = 0 := fun s ↦ by
        refine ⟨?_, ?_, ?_, ?_, by simp [hr]⟩
        · rw [hunp.1 s 2, hN2 s]
        · rw [hunp.1 s 3, hN3 s]; ring
        · simp [hunp.1, hN0, hr]
        · simp [hunp.1, hN1, hr]
      have hCB22 : ∀ s t : Fin 6, s < t →
          zeroTopCoeff P (x 1) (x 2) (x 3) {s, t} ∅ = lam * c ^ 2 * (hq s * hr t + hq t * hr s) := fun s t hst ↦ by
        simp [hunp.2 s t hst, hN22 s t hst, hr]
      set a := diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2))
      obtain ⟨ha0, ha1, ha3, ha2⟩ := pa_vec_of_fac01 hc ha_ne hfac
      set CB := zeroTopCoeff P (x 1) (x 2) (x 3)
      set CQ := zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3)
      have hG0 : paDvdFaceG 2 CB 0 1 c 0 = MvPolynomial.C (lam * c ^ 2) * (H_rem * L0_rem) := by
        apply MvPolynomial.funext; intro u
        rw [eval_paDvdFaceG_two_of_fac01 hCB33 hCB23 hCB22 0 u]
        simp [rLin, Fin.sum_univ_six, hq, hr, H_rem, L0_rem]; ring
      have hG1 : paDvdFaceG 2 CB 0 1 c 1 = MvPolynomial.C (lam * c ^ 2) * (H_rem * L1_rem) := by
        apply MvPolynomial.funext; intro u
        rw [eval_paDvdFaceG_two_of_fac01 hCB33 hCB23 hCB22 1 u]
        simp [rLin, Fin.sum_univ_six, hq, hr, H_rem, L1_rem]; ring
      have hF1_3 : ∀ u : Edge5 → K, eval u (rLin 0 1 c ((3 : Fin 5).succAbove 0) - rLin 0 1 c ((3 : Fin 5).succAbove 1) +
          MvPolynomial.C c * ∑ s : Fin 6, MvPolynomial.C (hq s) * X (faceW2Edge 3 s)) = 0 := fun u ↦ by
        simp [rLin, Fin.sum_univ_six, hq]; ring
      have hG3 : paDvdFaceG 2 CB 0 1 c 3 = 0 := by
        apply MvPolynomial.funext; intro u; rw [map_zero, eval_paDvdFaceG_two_of_fac01 hCB33 hCB23 hCB22 3 u, hF1_3 u]
        ring
      have hG1_ne : paDvdFaceG 2 CB 0 1 c 1 ≠ 0 := by
        rw [hG1]; intro h0
        have hev := congrArg (MvPolynomial.eval (vec10 (1:K) 0 1 0 0 0 0 0 0 0)) h0
        simp [H_rem, L1_rem] at hev
        rcases hev with h1 | h2
        · exact hlam h1
        · exact hc h2
      have hG0_ne : paDvdFaceG 2 CB 0 1 c 0 ≠ 0 := by
        rw [hG0]; intro h0
        have hev := congrArg (MvPolynomial.eval (vec10 (1:K) 0 1 0 0 0 0 0 0 0)) h0
        simp [H_rem, L0_rem] at hev
        rcases hev with h1 | h2
        · exact hlam h1
        · exact hc h2
      have hQ3 : paDvdFaceG d CQ 0 1 c 3 = 0 := by
        have h := hQ_cross 0 3; rw [hG3, mul_zero] at h
        exact (mul_eq_zero.mp h.symm).resolve_right hG0_ne
      have hnot_H_Q := not_H_dvd_of_not_G2_dvd_01 hlam hc H_rem L0_rem L1_rem
        hH_hom hH_ne hL0_hom hL0_ne hnot_L0_L1 hnot_H_L0 hnot_H_L1 hG0 hG1
        (paDvdFaceG d CQ 0 1 c) hQ_cross hndvd
      have hnot_H_pa (j : Fin 5) : ¬ (H_rem ∣ paFace a j) := by
        rintro ⟨Q, hQ⟩
        fin_cases j
        · have h := congrArg (MvPolynomial.eval (vec10 (0:K) 0 1 0 0 1 0 0 0 0)) hQ
          simp [H_rem, eval_paFace_of_01 ha0 ha1 ha3] at h; exact ha2 h
        · have h := congrArg (MvPolynomial.eval (vec10 (0:K) 0 1 0 0 1 0 0 0 0)) hQ
          simp [H_rem, eval_paFace_of_01 ha0 ha1 ha3] at h; exact ha2 h
        · have h := congrArg (MvPolynomial.eval (vec10 (0:K) 0 0 0 0 0 0 1 0 0)) hQ
          simp [H_rem, eval_paFace_of_01 ha0 ha1 ha3] at h; exact ha2 h
        · have h := congrArg (MvPolynomial.eval (vec10 (0:K) 0 0 0 0 0 0 1 0 0)) hQ
          simp [H_rem, eval_paFace_of_01 ha0 ha1 ha3] at h; exact ha2 h
        · have h := congrArg (MvPolynomial.eval (vec10 (0:K) 0 0 0 0 0 0 0 1 0)) hQ
          simp [H_rem, eval_paFace_of_01 ha0 ha1 ha3] at h; exact ha2 h
      have hnot_H_prod : ¬ (H_rem ∣ ((∏ m : Fin 4, paFace a ((1 : Fin 5).succAbove m)) * paDvdFaceG d CQ 0 1 c 1)) := by
        rw [Fin.prod_univ_four]
        exact not_dvd_mul_of_linear hH_hom hH_ne
          (not_dvd_mul_of_linear hH_hom hH_ne
            (not_dvd_mul_of_linear hH_hom hH_ne
              (not_dvd_mul_of_linear hH_hom hH_ne (hnot_H_pa _) (hnot_H_pa _)) (hnot_H_pa _)) (hnot_H_pa _))
          hnot_H_Q.2
      -- Reusable helper for `v₀ = w2Init5 0 4` on `(k₀ = 1, k = 3)` at `r ∈ {1, 2}`:
      have hB1_3_zero (r : ℕ) (hr12 : r = 1 ∨ r = 2)
          (hr1_low : r = 1 → ∀ j : Fin 5, v₀.1 j = false →
            eval (fun _ ↦ x 3) (topB (pderiv (faceProj4 v₀ j) P) (x 0) (x 1) (x 2)) = 0) :
          let α1 : Fin 5 → MvPolynomial Edge5 K := fun j ↦
            if v₀.1 j = false ∧ r = 1 then
              MvPolynomial.C (eval (fun _ ↦ x 3) (topA (pderiv (faceProj4 v₀ j) P) (x 0) (x 1) (x 2)))
            else 0
          let β1 : Fin 5 → MvPolynomial Edge5 K := fun j ↦
            if v₀.1 j = false then
              if r = 2 then MvPolynomial.C (eval (fun _ ↦ x 3) (topB (pderiv (faceProj4 v₀ j) P) (x 0) (x 1) (x 2)))
              else ∑ m : Fin 4,
                MvPolynomial.C (diagTaylor1Vec (x 3) (topB (pderiv (faceProj4 v₀ j) P) (x 0) (x 1) (x 2)) m) * X (edge5Of j m)
            else 0
          ∀ u : Edge5 → K, eval u H_rem = 0 → eval u (b1ShiftPoly01 a c lam hq hr α1 β1 3) = 0 := by
        intro α1 β1
        have hcr := predKill_t1_cross_eq hMA hcross hL hB_span hc hlam ha_ne hfac hCB_van hq hr
          hCB33 hCB23 hCB22 hd1 hCQ_van v₀ (by decide) (by decide) r hr12 hr1_low 1 3 (by decide) hG1_ne
          (fun ht _ ↦ absurd ht (by decide)) (fun ht _ ↦ absurd ht (by decide))
        have hv3f : v₀.1 3 = false := by decide
        have hdvd : H_rem ∣ b1ShiftPoly01 a c lam hq hr α1 β1 3 := by
          refine eval_zero_of_prod_zero_mod_linear H_rem
            ((∏ m : Fin 4, paFace a ((1 : Fin 5).succAbove m)) * paDvdFaceG d CQ 0 1 c 1)
            (b1ShiftPoly01 a c lam hq hr α1 β1 3) hH_hom hH_ne hnot_H_prod fun u huH ↦ ?_
          have hG1u : eval u (paDvdFaceG 2 CB 0 1 c 1) = 0 := by simp [hG1, huH]
          have hG3u : eval u (paDvdFaceG 2 CB 0 1 c 3) = 0 := by rw [hG3, map_zero]
          have h := hcr u hG1u hG3u
          change MvPolynomial.eval u _ * ((∏ m : Fin 4, eval u (paFace a ((3 : Fin 5).succAbove m))) *
              eval u (paDvdFaceG d CQ 0 1 c 3)) =
            eval u (b1ShiftPoly01 a c lam hq hr α1 β1 3 +
              if v₀.1 3 = true ∧ r = 1 then
                (∏ m : Fin 4, paFace a ((3 : Fin 5).succAbove m)) *
                  paDvdFaceG 1 (zeroTopCoeff (pderiv (faceProj4 v₀ 3) P) (x 1) (x 2) (x 3)) 0 1 c 3
              else 0) * ((∏ m : Fin 4, eval u (paFace a ((1 : Fin 5).succAbove m))) *
              eval u (paDvdFaceG d CQ 0 1 c 1)) at h
          simp only [hv3f, Bool.false_eq_true, false_and, ↓reduceIte, add_zero, hQ3, map_zero,
            mul_zero] at h
          rw [map_mul, map_prod]; linear_combination -h
        intro u huH
        obtain ⟨Q, hQ⟩ := hdvd; rw [hQ, map_mul, huH, zero_mul]
      let u_rem : Edge5 → K := vec10 0 1 1 0 0 1 0 1 0 1
      have hu_rem_H : eval u_rem H_rem = 0 := by
        simp [u_rem, H_rem]
      have hp1 : faceProj4 v₀ 1 = lagW2 3 := by decide
      have hp2 : faceProj4 v₀ 2 = lagW2 3 := by decide
      have hp3 : faceProj4 v₀ 3 = lagW2 3 := by decide
      have hbw3 : eval x (derivLayerBPoly P (lagW2 3)) = 0 := by
        have h0 := hB1_3_zero 2 (Or.inr rfl) (fun h ↦ by omega) u_rem hu_rem_H
        rw [eval_b1ShiftPoly01_of_F1_zero (hF1_3 u_rem)] at h0
        have hv0t : v₀.1 0 = true := by decide
        have hv1f : v₀.1 1 = false := by decide
        simp [hv0t, hv1f, hp1, eval_paFace_of_01 ha0 ha1 ha3, rLin, hr, u_rem,
          hlam, hc, ha2] at h0
        rw [eval_derivLayerBPoly]; exact h0
      have hd_w3_2 : eval x (derivLayerBPoly P (lagW2 3)) = 0 → eval x (derivTaylor1BPoly P (lagW2 3) 2) = 0 := by
        intro hbw3'
        have hr1_low : (1 : ℕ) = 1 → ∀ j : Fin 5, v₀.1 j = false →
            eval (fun _ ↦ x 3) (topB (pderiv (faceProj4 v₀ j) P) (x 0) (x 1) (x 2)) = 0 := by
          intro _ j hj
          have hcases : j = 1 ∨ j = 2 ∨ j = 3 := by revert j hj; decide
          rcases hcases with rfl | rfl | rfl
          · rw [hp1, ← eval_derivLayerBPoly]; exact hbw3'
          · rw [hp2, ← eval_derivLayerBPoly]; exact hbw3'
          · rw [hp3, ← eval_derivLayerBPoly]; exact hbw3'
        have h0 := hB1_3_zero 1 (Or.inl rfl) hr1_low u_rem hu_rem_H
        rw [eval_b1ShiftPoly01_of_F1_zero (hF1_3 u_rem)] at h0
        have hv0t : v₀.1 0 = true := by decide
        have hv1f : v₀.1 1 = false := by decide
        simp [hv0t, hv1f, Fin.sum_univ_four, hp1, eval_paFace_of_01 ha0 ha1 ha3, rLin, hr, u_rem, hlam, hc, ha2] at h0
        rw [eval_derivTaylor1BPoly hMA (lagW2 3) (by rw [weight_lagW2]; decide) 2 x]; exact h0
      exact ⟨c, lam, hc, hlam, by rw [(hCB23 3).1]; simp [hq], hbw3, hd_w3_2⟩
    · exact absurd h02 (by decide)
  have hpoly0 : derivTaylor1BPoly P (lagW2 3) 2 = 0 :=
    eq_zero_of_eval_zero_on_open hG fun x hxG ↦ by
      obtain ⟨_, _, _, _, _, hbw, hd⟩ := hget_H_dvd x hxG
      exact hd hbw
  -- Pick any `x₀` with `eval x₀ G ≠ 0` and contradict `CB {3} {2} = -(lam * c) ≠ 0`!
  have hex : ∃ x₀ : Fin 4 → K, eval x₀ G ≠ 0 := by
    by_contra hall; push Not at hall
    exact hG (MvPolynomial.funext fun x ↦ by rw [map_zero]; exact hall x)
  obtain ⟨x₀, hx₀⟩ := hex
  obtain ⟨c, lam, hc, hlam, hCB32, _, _⟩ := hget_H_dvd x₀ hx₀
  have h0 := congrArg (MvPolynomial.eval ![x₀ 1, x₀ 2, x₀ 3, 0]) hpoly0
  rw [map_zero, eval_derivTaylor1BPoly_w2_zero hMA 3 2 (x₀ 1) (x₀ 2) (x₀ 3), hCB32] at h0
  exact mul_ne_zero hlam hc (neg_eq_zero.mp h0)

end KillPRedRem01

/-! ## Section 4: Killing `IsPRedNorm 0 1` in 4 Clean Steps -/

section KillPRed01

variable {K : Type*} [Field K]

set_option maxHeartbeats 2400000 in
/-- **Killer 2 (`pa_dvd_B2_no_P_red_01`)**:
No multiaffine `P` with `crossPoly4 = 0` and `layerPoly P = 0` can lie in the `IsPRedNorm 0 1`
background on a nonempty Zariski open set `{G ≠ 0} ⊆ K⁴`! -/
theorem pa_dvd_B2_no_P_red_01 [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (hL : layerPoly P = 0)
    (G : MvPolynomial (Fin 4) K) (hG : G ≠ 0)
    (hopen : ∀ x : Fin 4 → K, eval x G ≠ 0 →
      ∃ (c lam μ : K) (d : ℕ), c ≠ 0 ∧ lam ≠ 0 ∧ 1 ≤ d ∧
        (topB P (x 0) (x 1) (x 2) =
          MvPolynomial.C ((topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 2})) * b1Poly +
          MvPolynomial.C ((topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 1})) * b2Poly) ∧
        (∃ m : Fin 4, diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)) m ≠ 0) ∧
        (qbPoly4 ((topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 2}))
                 ((topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 1})) =
          MvPolynomial.C (-c) * (X 0 - X 1) * paPoly4 (diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)))) ∧
        (∀ W M, W.card + M.card < 2 → zeroTopCoeff P (x 1) (x 2) (x 3) W M = 0) ∧
        (∀ M : Finset (Fin 4), M.card = 2 → zeroTopCoeff P (x 1) (x 2) (x 3) ∅ M = lam * pairB33 0 1 M) ∧
        IsPRedNorm 0 1 (normCB (zeroTopCoeff P (x 1) (x 2) (x 3)) lam c) ∧
        (∀ W M, W.card + M.card < d →
          zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3) W M = 0) ∧
        (∀ k₁ k₂ : Fin 5,
          paDvdFaceG d (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3)) 0 1 c k₁ *
            paDvdFaceG 2 (zeroTopCoeff P (x 1) (x 2) (x 3)) 0 1 c k₂ =
          paDvdFaceG d (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3)) 0 1 c k₂ *
            paDvdFaceG 2 (zeroTopCoeff P (x 1) (x 2) (x 3)) 0 1 c k₁) ∧
        ¬ (paDvdFaceG 2 (zeroTopCoeff P (x 1) (x 2) (x 3)) 0 1 c 0 ∣
           paDvdFaceG d (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3)) 0 1 c 0)) :
    False := by
  let H : MvPolynomial Edge5 K := X e0 - X e1 + X e4 - X e9
  let L0 : MvPolynomial Edge5 K := X e2 - X e3 - MvPolynomial.C (2 : K) * X e5 + MvPolynomial.C (2 : K) * X e6 + X e7 - X e8
  let L1 : MvPolynomial Edge5 K := -X e5 + X e6 + X e7 - X e8
  have hH_hom : H.IsHomogeneous 1 := by
    refine (((MvPolynomial.isHomogeneous_X K e0).sub (MvPolynomial.isHomogeneous_X K e1)).add
      (MvPolynomial.isHomogeneous_X K e4)).sub (MvPolynomial.isHomogeneous_X K e9)
  have hL0_hom : L0.IsHomogeneous 1 := by
    have h2 (e : Edge5) : (MvPolynomial.C (2 : K) * X e).IsHomogeneous 1 := by
      simpa using (MvPolynomial.isHomogeneous_C Edge5 (2 : K)).mul (MvPolynomial.isHomogeneous_X K e)
    refine (((((MvPolynomial.isHomogeneous_X K e2).sub (MvPolynomial.isHomogeneous_X K e3)).sub
      (h2 e5)).add (h2 e6)).add (MvPolynomial.isHomogeneous_X K e7)).sub (MvPolynomial.isHomogeneous_X K e8)
  have hH_ne : H ≠ 0 := fun h0 ↦ by
    have h := congrArg (MvPolynomial.eval (vec10 (1:K) 0 0 0 0 0 0 0 0 0)) h0
    simp [H, vec10, e0, e1, e4, e9, mkEdge5] at h
  have hL0_ne : L0 ≠ 0 := fun h0 ↦ by
    have h := congrArg (MvPolynomial.eval (vec10 (0:K) 0 1 0 0 0 0 0 0 0)) h0
    simp [L0, vec10, e2, e3, e5, e6, e7, e8, mkEdge5] at h
  have hnot_L0_L1 : ¬ (L0 ∣ L1) := by
    rintro ⟨Q, hQ⟩
    have h := congrArg (MvPolynomial.eval (vec10 (0:K) 0 2 0 0 1 0 0 0 0)) hQ
    simp [L0, L1, vec10, e2, e3, e5, e6, e7, e8, mkEdge5] at h
  have hnot_H_L0 : ¬ (H ∣ L0) := by
    rintro ⟨Q, hQ⟩
    have h := congrArg (MvPolynomial.eval (vec10 (0:K) 0 1 0 0 0 0 0 0 0)) hQ
    simp [H, L0, vec10, e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, mkEdge5] at h
  have hnot_H_L1 : ¬ (H ∣ L1) := by
    rintro ⟨Q, hQ⟩
    have h := congrArg (MvPolynomial.eval (vec10 (0:K) 0 0 0 0 0 1 0 0 0)) hQ
    simp [H, L1, vec10, e0, e1, e4, e5, e6, e7, e8, e9, mkEdge5] at h
  let hq : Fin 6 → K := fun s ↦ if s = 0 then 1 else if s = 5 then -1 else 0
  let hr : Fin 6 → K := fun s ↦ if s = 1 then -1 else if s = 2 then 1 else if s = 3 then 1 else if s = 4 then -1 else 0
  have hF1_01 (c : K) (k : Fin 5) (hk : k = 0 ∨ k = 1) (u : Edge5 → K) :
      eval u (rLin 0 1 c (k.succAbove 0) - rLin 0 1 c (k.succAbove 1) +
        MvPolynomial.C c * ∑ s : Fin 6, MvPolynomial.C (hq s) * X (faceW2Edge k s)) = c * eval u H := by
    rcases hk with rfl | rfl <;> (simp [rLin, Fin.sum_univ_six, hq, H]; ring)
  have hF2_0 (c : K) (u : Edge5 → K) :
      eval u (rLin 0 1 c ((0 : Fin 5).succAbove 2) - rLin 0 1 c ((0 : Fin 5).succAbove 3) +
        MvPolynomial.C c * ∑ s : Fin 6, MvPolynomial.C (hr s) * X (faceW2Edge 0 s)) = c * eval u L0 := by
    simp [rLin, Fin.sum_univ_six, hr, L0]; ring
  have hF2_1 (c : K) (u : Edge5 → K) :
      eval u (rLin 0 1 c ((1 : Fin 5).succAbove 2) - rLin 0 1 c ((1 : Fin 5).succAbove 3) +
        MvPolynomial.C c * ∑ s : Fin 6, MvPolynomial.C (hr s) * X (faceW2Edge 1 s)) = c * eval u L1 := by
    simp [rLin, Fin.sum_univ_six, hr, L1]; ring
  have hF2_3 (c : K) (u : Edge5 → K) :
      eval u (rLin 0 1 c ((3 : Fin 5).succAbove 2) - rLin 0 1 c ((3 : Fin 5).succAbove 3) +
        MvPolynomial.C c * ∑ s : Fin 6, MvPolynomial.C (hr s) * X (faceW2Edge 3 s)) = 0 := by
    simp [rLin, Fin.sum_univ_six, hr]; ring
  -- Master per-point perturbation engine on `{G ≠ 0}`:
  -- Gives BOTH `H ∣ B1 3` (for `k₀ ∈ {0, 1}`) and `H ∣ (B1 0 * pa0 * L1 - B1 1 * pa1 * L0)` (when `v₀.1 0 = false`)!
  have hengine (x : Fin 4 → K) (hxG : eval x G ≠ 0) :
      ∃ (c lam : K), c ≠ 0 ∧ lam ≠ 0 ∧
        diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)) 0 = 0 ∧
        diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)) 1 = 0 ∧
        diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)) 3 = -diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)) 2 ∧
        diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)) 2 ≠ 0 ∧
        zeroTopCoeff P (x 1) (x 2) (x 3) {5} {2} = -(lam * c) ∧
        (∀ (v₀ : InitialVertex 4), 1 ≤ Cube.weight v₀.1 → Cube.weight v₀.1 ≤ 2 →
          ∀ (r : ℕ), r = 1 ∨ r = 2 →
          (r = 1 → ∀ j : Fin 5, v₀.1 j = false →
            eval (fun _ ↦ x 3) (topB (pderiv (faceProj4 v₀ j) P) (x 0) (x 1) (x 2)) = 0) →
          ∀ (k₀ : Fin 5), k₀ = 0 ∨ k₀ = 1 → v₀.1 k₀ = false →
          (v₀.1 3 = true → r = 1 → zeroTopCoeff (pderiv (faceProj4 v₀ 3) P) (x 1) (x 2) (x 3) ∅ ∅ = 0) →
          (v₀.1 3 = true → r = 2 → zeroTopCoeff (pderiv (faceProj4 v₀ 3) P) (x 1) (x 2) (x 3) ∅ ∅ = 0) →
          let a := diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2))
          let α1 : Fin 5 → MvPolynomial Edge5 K := fun j ↦
            if v₀.1 j = false ∧ r = 1 then
              MvPolynomial.C (eval (fun _ ↦ x 3) (topA (pderiv (faceProj4 v₀ j) P) (x 0) (x 1) (x 2)))
            else 0
          let β1 : Fin 5 → MvPolynomial Edge5 K := fun j ↦
            if v₀.1 j = false then
              if r = 2 then MvPolynomial.C (eval (fun _ ↦ x 3) (topB (pderiv (faceProj4 v₀ j) P) (x 0) (x 1) (x 2)))
              else ∑ m : Fin 4,
                MvPolynomial.C (diagTaylor1Vec (x 3) (topB (pderiv (faceProj4 v₀ j) P) (x 0) (x 1) (x 2)) m) * X (edge5Of j m)
            else 0
          let B1 (j : Fin 5) : MvPolynomial Edge5 K :=
            b1ShiftPoly01 a c lam hq hr α1 β1 j +
              if v₀.1 j = true ∧ r = 1 then
                (∏ m : Fin 4, paFace a (j.succAbove m)) *
                  paDvdFaceG 1 (zeroTopCoeff (pderiv (faceProj4 v₀ j) P) (x 1) (x 2) (x 3)) 0 1 c j
              else 0
          ∀ u : Edge5 → K, eval u H = 0 → eval u (B1 3) = 0) ∧
        (∀ (v₀ : InitialVertex 4), 1 ≤ Cube.weight v₀.1 → Cube.weight v₀.1 ≤ 2 →
          ∀ (r : ℕ), r = 1 ∨ r = 2 →
          (r = 1 → ∀ j : Fin 5, v₀.1 j = false →
            eval (fun _ ↦ x 3) (topB (pderiv (faceProj4 v₀ j) P) (x 0) (x 1) (x 2)) = 0) →
          v₀.1 0 = false →
          (v₀.1 1 = true → r = 1 → zeroTopCoeff (pderiv (faceProj4 v₀ 1) P) (x 1) (x 2) (x 3) ∅ ∅ = 0) →
          (v₀.1 1 = true → r = 2 → zeroTopCoeff (pderiv (faceProj4 v₀ 1) P) (x 1) (x 2) (x 3) ∅ ∅ = 0) →
          let a := diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2))
          let α1 : Fin 5 → MvPolynomial Edge5 K := fun j ↦
            if v₀.1 j = false ∧ r = 1 then
              MvPolynomial.C (eval (fun _ ↦ x 3) (topA (pderiv (faceProj4 v₀ j) P) (x 0) (x 1) (x 2)))
            else 0
          let β1 : Fin 5 → MvPolynomial Edge5 K := fun j ↦
            if v₀.1 j = false then
              if r = 2 then MvPolynomial.C (eval (fun _ ↦ x 3) (topB (pderiv (faceProj4 v₀ j) P) (x 0) (x 1) (x 2)))
              else ∑ m : Fin 4,
                MvPolynomial.C (diagTaylor1Vec (x 3) (topB (pderiv (faceProj4 v₀ j) P) (x 0) (x 1) (x 2)) m) * X (edge5Of j m)
            else 0
          let B1 (j : Fin 5) : MvPolynomial Edge5 K :=
            b1ShiftPoly01 a c lam hq hr α1 β1 j +
              if v₀.1 j = true ∧ r = 1 then
                (∏ m : Fin 4, paFace a (j.succAbove m)) *
                  paDvdFaceG 1 (zeroTopCoeff (pderiv (faceProj4 v₀ j) P) (x 1) (x 2) (x 3)) 0 1 c j
              else 0
          ∀ u : Edge5 → K, eval u H = 0 →
            eval u (B1 0) * eval u (paFace a 0) * eval u L1 =
              eval u (B1 1) * eval u (paFace a 1) * eval u L0) := by
    obtain ⟨c, lam, μ, d, hc, hlam, hd1, hB_span, ha_ne, hfac, hCB_van, hCB33, hPR, hCQ_van, hQ_cross, hndvd⟩ :=
      hopen x hxG
    rcases hPR with ⟨_, hN2, hN3, hN0, hN1, hN22⟩ | ⟨⟨h02, _⟩, _⟩
    · have hunp := normCB_unpack_01 (CB := zeroTopCoeff P (x 1) (x 2) (x 3)) hlam hc
      have hCB23 : ∀ s : Fin 6,
          zeroTopCoeff P (x 1) (x 2) (x 3) {s} {2} = lam * c * hq s ∧
          zeroTopCoeff P (x 1) (x 2) (x 3) {s} {3} = -(lam * c * hq s) ∧
          zeroTopCoeff P (x 1) (x 2) (x 3) {s} {0} = lam * c * hr s ∧
          zeroTopCoeff P (x 1) (x 2) (x 3) {s} {1} = -(lam * c * hr s) ∧ hq s * hr s = 0 := fun s ↦ by
        refine ⟨?_, ?_, ?_, ?_, by fin_cases s <;> simp [hq, hr]⟩
        · rw [hunp.1 s 2, hN2 s]
        · rw [hunp.1 s 3, hN3 s]; ring
        · rw [hunp.1 s 0, hN0 s]
        · rw [hunp.1 s 1, hN1 s]; ring
      have hCB22 : ∀ s t : Fin 6, s < t →
          zeroTopCoeff P (x 1) (x 2) (x 3) {s, t} ∅ = lam * c ^ 2 * (hq s * hr t + hq t * hr s) := fun s t hst ↦ by
        rw [hunp.2 s t hst, hN22 s t hst]
      set a := diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2))
      obtain ⟨ha0, ha1, ha3, ha2⟩ := pa_vec_of_fac01 hc ha_ne hfac
      set CB := zeroTopCoeff P (x 1) (x 2) (x 3)
      set CQ := zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3)
      have hG0 : paDvdFaceG 2 CB 0 1 c 0 = MvPolynomial.C (lam * c ^ 2) * (H * L0) := by
        apply MvPolynomial.funext; intro u
        rw [eval_paDvdFaceG_two_of_fac01 hCB33 hCB23 hCB22 0 u, hF1_01 c 0 (Or.inl rfl) u, hF2_0 c u]
        simp only [map_mul, eval_C]; ring
      have hG1 : paDvdFaceG 2 CB 0 1 c 1 = MvPolynomial.C (lam * c ^ 2) * (H * L1) := by
        apply MvPolynomial.funext; intro u
        rw [eval_paDvdFaceG_two_of_fac01 hCB33 hCB23 hCB22 1 u, hF1_01 c 1 (Or.inr rfl) u, hF2_1 c u]
        simp only [map_mul, eval_C]; ring
      have hG3 : paDvdFaceG 2 CB 0 1 c 3 = 0 := by
        apply MvPolynomial.funext; intro u
        rw [map_zero, eval_paDvdFaceG_two_of_fac01 hCB33 hCB23 hCB22 3 u, hF2_3 c u]; ring
      have hG0_ne : paDvdFaceG 2 CB 0 1 c 0 ≠ 0 := by
        rw [hG0]; intro h0
        have hev := congrArg (MvPolynomial.eval (vec10 (1:K) 0 1 0 0 0 0 0 0 0)) h0
        simp [H, L0] at hev
        rcases hev with h1 | h2
        · exact hlam h1
        · exact hc h2
      have hG1_ne : paDvdFaceG 2 CB 0 1 c 1 ≠ 0 := by
        rw [hG1]; intro h0
        have hev := congrArg (MvPolynomial.eval (vec10 (1:K) 0 0 0 0 0 1 0 0 0)) h0
        simp [H, L1] at hev
        rcases hev with h1 | h2
        · exact hlam h1
        · exact hc h2
      have hQ3 : paDvdFaceG d CQ 0 1 c 3 = 0 := by
        have h := hQ_cross 0 3; rw [hG3, mul_zero] at h
        exact (mul_eq_zero.mp h.symm).resolve_right hG0_ne
      have hnot_H_Q := not_H_dvd_of_not_G2_dvd_01 hlam hc H L0 L1
        hH_hom hH_ne hL0_hom hL0_ne hnot_L0_L1 hnot_H_L0 hnot_H_L1 hG0 hG1
        (paDvdFaceG d CQ 0 1 c) hQ_cross hndvd
      have hnot_H_pa (j : Fin 5) : ¬ (H ∣ paFace a j) := by
        rintro ⟨Q, hQ⟩
        fin_cases j
        · have h := congrArg (MvPolynomial.eval (vec10 (0:K) 0 1 0 0 0 0 0 0 0)) hQ
          simp [H, eval_paFace_of_01 ha0 ha1 ha3] at h; exact ha2 h
        · have h := congrArg (MvPolynomial.eval (vec10 (0:K) 0 0 0 0 1 0 0 0 0)) hQ
          simp [H, eval_paFace_of_01 ha0 ha1 ha3] at h; exact ha2 h
        · have h := congrArg (MvPolynomial.eval (vec10 (0:K) 0 0 0 0 0 0 1 0 0)) hQ
          simp [H, eval_paFace_of_01 ha0 ha1 ha3] at h; exact ha2 h
        · have h := congrArg (MvPolynomial.eval (vec10 (0:K) 0 0 0 0 0 0 1 0 0)) hQ
          simp [H, eval_paFace_of_01 ha0 ha1 ha3] at h; exact ha2 h
        · have h := congrArg (MvPolynomial.eval (vec10 (0:K) 0 0 0 0 0 0 0 1 0)) hQ
          simp [H, eval_paFace_of_01 ha0 ha1 ha3] at h; exact ha2 h
      have hQ01 : paDvdFaceG d CQ 0 1 c 0 * L1 = paDvdFaceG d CQ 0 1 c 1 * L0 := by
        have h := hQ_cross 0 1; rw [hG0, hG1] at h
        have hCne : (MvPolynomial.C (lam * c ^ 2) : MvPolynomial Edge5 K) ≠ 0 := fun h0 ↦
          mul_ne_zero hlam (pow_ne_zero 2 hc) (MvPolynomial.C_injective Edge5 K (by simpa using h0))
        have hfac' : (MvPolynomial.C (lam * c ^ 2) * H) *
            (paDvdFaceG d CQ 0 1 c 0 * L1 - paDvdFaceG d CQ 0 1 c 1 * L0) = 0 := by linear_combination h
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac').resolve_left (mul_ne_zero hCne hH_ne))
      refine ⟨c, lam, hc, hlam, ha0, ha1, ha3, ha2, by rw [(hCB23 5).1]; simp [hq], ?_, ?_⟩
      · -- Sub-engine 1: `H ∣ B1 3` on `(k₀ ∈ {0, 1}, k = 3)`!
        intro v₀ hw1 hw2 r hr12 hr1_low k₀ hk0 hk0f hk3_r1 hk3_r2 a' α1 β1 B1
        have hk0_G2 : paDvdFaceG 2 CB 0 1 c k₀ ≠ 0 := by rcases hk0 with rfl | rfl; exact hG0_ne; exact hG1_ne
        have hcr := predKill_t1_cross_eq hMA hcross hL hB_span hc hlam ha_ne hfac hCB_van hq hr
          hCB33 hCB23 hCB22 hd1 hCQ_van v₀ hw1 hw2 r hr12 hr1_low k₀ 3 hk0f hk0_G2 hk3_r1 hk3_r2
        have hnot_Q : ¬ (H ∣ paDvdFaceG d CQ 0 1 c k₀) := by rcases hk0 with rfl | rfl; exact hnot_H_Q.1; exact hnot_H_Q.2
        have hnot_prod : ¬ (H ∣ ((∏ m : Fin 4, paFace a (k₀.succAbove m)) * paDvdFaceG d CQ 0 1 c k₀)) := by
          rw [Fin.prod_univ_four]
          exact not_dvd_mul_of_linear hH_hom hH_ne
            (not_dvd_mul_of_linear hH_hom hH_ne
              (not_dvd_mul_of_linear hH_hom hH_ne
                (not_dvd_mul_of_linear hH_hom hH_ne (hnot_H_pa _) (hnot_H_pa _)) (hnot_H_pa _)) (hnot_H_pa _))
            hnot_Q
        have hdvd : H ∣ B1 3 := by
          refine eval_zero_of_prod_zero_mod_linear H
            ((∏ m : Fin 4, paFace a (k₀.succAbove m)) * paDvdFaceG d CQ 0 1 c k₀)
            (B1 3) hH_hom hH_ne hnot_prod fun u huH ↦ ?_
          have hGk0u : eval u (paDvdFaceG 2 CB 0 1 c k₀) = 0 := by
            rcases hk0 with rfl | rfl
            · simp [hG0, huH]
            · simp [hG1, huH]
          have hG3u : eval u (paDvdFaceG 2 CB 0 1 c 3) = 0 := by rw [hG3, map_zero]
          have h := hcr u hGk0u hG3u
          change eval u (B1 k₀) * ((∏ m : Fin 4, eval u (paFace a ((3 : Fin 5).succAbove m))) *
              eval u (paDvdFaceG d CQ 0 1 c 3)) =
            eval u (B1 3) * ((∏ m : Fin 4, eval u (paFace a (k₀.succAbove m))) *
              eval u (paDvdFaceG d CQ 0 1 c k₀)) at h
          simp only [hQ3, map_zero, mul_zero] at h
          rw [map_mul, map_prod]; linear_combination -h
        intro u huH; obtain ⟨Q, hQ⟩ := hdvd; rw [hQ, map_mul, huH, zero_mul]
      · -- Sub-engine 2: `H ∣ (B1 0 * pa0 * L1 - B1 1 * pa1 * L0)` on `(k₀ = 0, k = 1)`!
        intro v₀ hw1 hw2 r hr12 hr1_low hv0f hk1_r1 hk1_r2 a' α1 β1 B1
        have hcr := predKill_t1_cross_eq hMA hcross hL hB_span hc hlam ha_ne hfac hCB_van hq hr
          hCB33 hCB23 hCB22 hd1 hCQ_van v₀ hw1 hw2 r hr12 hr1_low 0 1 hv0f hG0_ne hk1_r1 hk1_r2
        have hnot_prod : ¬ (H ∣ (paFace a 2 * paFace a 3 * paFace a 4 * paDvdFaceG d CQ 0 1 c 0)) :=
          not_dvd_mul_of_linear hH_hom hH_ne
            (not_dvd_mul_of_linear hH_hom hH_ne
              (not_dvd_mul_of_linear hH_hom hH_ne (hnot_H_pa 2) (hnot_H_pa 3)) (hnot_H_pa 4))
            hnot_H_Q.1
        have hdvd : H ∣ (B1 0 * paFace a 0 * L1 - B1 1 * paFace a 1 * L0) := by
          refine eval_zero_of_prod_zero_mod_linear H
            (paFace a 2 * paFace a 3 * paFace a 4 * paDvdFaceG d CQ 0 1 c 0)
            (B1 0 * paFace a 0 * L1 - B1 1 * paFace a 1 * L0) hH_hom hH_ne hnot_prod fun u huH ↦ ?_
          have hG0u : eval u (paDvdFaceG 2 CB 0 1 c 0) = 0 := by simp [hG0, huH]
          have hG1u : eval u (paDvdFaceG 2 CB 0 1 c 1) = 0 := by simp [hG1, huH]
          have h := hcr u hG0u hG1u
          change eval u (B1 0) * ((∏ m : Fin 4, eval u (paFace a ((1 : Fin 5).succAbove m))) *
              eval u (paDvdFaceG d CQ 0 1 c 1)) =
            eval u (B1 1) * ((∏ m : Fin 4, eval u (paFace a ((0 : Fin 5).succAbove m))) *
              eval u (paDvdFaceG d CQ 0 1 c 0)) at h
          have hq01u := congrArg (MvPolynomial.eval u) hQ01
          simp only [Fin.prod_univ_four, succAbove5_0_0, succAbove5_0_1, succAbove5_0_2, succAbove5_0_3,
            succAbove5_1_0, succAbove5_1_1, succAbove5_1_2, succAbove5_1_3] at h
          simp only [map_mul, map_sub] at hq01u ⊢
          linear_combination eval u L0 * h +
            eval u (B1 0) * eval u (paFace a 0) * eval u (paFace a 2) * eval u (paFace a 3) * eval u (paFace a 4) * hq01u
        intro u huH; obtain ⟨Q, hQ⟩ := hdvd
        have hev := congrArg (MvPolynomial.eval u) hQ
        simp only [map_sub, map_mul, huH, zero_mul] at hev
        exact sub_eq_zero.mp hev
    · exact absurd h02 (by decide)
  -- **STEP 1 (`r = 2`, weight-1):** `derivLayerBPoly P (lagW1 m) = 0` for all `m : Fin 4`!
  let u_r2 : Edge5 → K := vec10 1 0 1 0 0 1 0 4 2 1
  have hu_r2_H : eval u_r2 H = 0 := by simp [u_r2, H]
  have hbw1_all (m : Fin 4) : derivLayerBPoly P (lagW1 m) = 0 := by
    have hv_zero (m0 : Fin 4) (hm0 : m0 = 0 ∨ m0 = 2 ∨ m0 = 3) : derivLayerBPoly P (lagW1 m0) = 0 := by
      refine eq_zero_of_eval_zero_on_open hG fun x hxG ↦ ?_
      obtain ⟨c, lam, hc, hlam, ha0, ha1, ha3, ha2, _, hE3, _⟩ := hengine x hxG
      rw [eval_derivLayerBPoly]
      rcases hm0 with rfl | rfl | rfl
      · -- `m0 = 0`: `w1Init5 0`, `k₀ = 1`
        have h0 := hE3 (w1Init5 0) (by decide) (by decide) 2 (Or.inr rfl) (fun h ↦ by omega)
          1 (Or.inr rfl) (by decide) (fun ht _ ↦ absurd ht (by decide)) (fun ht _ ↦ absurd ht (by decide)) u_r2 hu_r2_H
        have hp2 : faceProj4 (w1Init5 0) 2 = lagW1 0 := by decide
        have hp4 : faceProj4 (w1Init5 0) 4 = lagW1 0 := by decide
        simp only [show (w1Init5 0).1 3 = false by decide, Bool.false_eq_true, false_and, ↓reduceIte, add_zero] at h0
        rw [eval_b1ShiftPoly01_of_F2_zero (hF2_3 c u_r2)] at h0
        simp [show (w1Init5 0).1 2 = false by decide, show (w1Init5 0).1 4 = false by decide,
          hp2, hp4, eval_paFace_of_01 ha0 ha1 ha3, rLin, Fin.sum_univ_six, hq, u_r2, hlam, hc, ha2] at h0
        rcases h0 with h1 | h2
        · have hfac' : diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)) 2 *
              eval (fun _ ↦ x 3) (topB (pderiv (lagW1 0) P) (x 0) (x 1) (x 2)) = 0 := by linear_combination h1
          exact (mul_eq_zero.mp hfac').resolve_left ha2
        · norm_num at h2
      · -- `m0 = 2`: `w1Init5 2`, `k₀ = 0`
        have h0 := hE3 (w1Init5 2) (by decide) (by decide) 2 (Or.inr rfl) (fun h ↦ by omega)
          0 (Or.inl rfl) (by decide) (fun ht _ ↦ absurd ht (by decide)) (fun ht _ ↦ absurd ht (by decide)) u_r2 hu_r2_H
        have hp4 : faceProj4 (w1Init5 2) 4 = lagW1 2 := by decide
        simp only [show (w1Init5 2).1 3 = false by decide, Bool.false_eq_true, false_and, ↓reduceIte, add_zero] at h0
        rw [eval_b1ShiftPoly01_of_F2_zero (hF2_3 c u_r2)] at h0
        simp [show (w1Init5 2).1 2 = true by decide, show (w1Init5 2).1 4 = false by decide,
          hp4, eval_paFace_of_01 ha0 ha1 ha3, rLin, Fin.sum_univ_six, hq, u_r2, hlam, hc, ha2] at h0
        rcases h0 with (h1 | h2) | h3
        · exact h1
        · norm_num at h2
        · norm_num at h3
      · -- `m0 = 3`: `w1Init5 4`, `k₀ = 0`
        have h0 := hE3 (w1Init5 4) (by decide) (by decide) 2 (Or.inr rfl) (fun h ↦ by omega)
          0 (Or.inl rfl) (by decide) (fun ht _ ↦ absurd ht (by decide)) (fun ht _ ↦ absurd ht (by decide)) u_r2 hu_r2_H
        have hp2 : faceProj4 (w1Init5 4) 2 = lagW1 3 := by decide
        simp only [show (w1Init5 4).1 3 = false by decide, Bool.false_eq_true, false_and, ↓reduceIte, add_zero] at h0
        rw [eval_b1ShiftPoly01_of_F2_zero (hF2_3 c u_r2)] at h0
        simp [show (w1Init5 4).1 2 = false by decide, show (w1Init5 4).1 4 = true by decide,
          hp2, eval_paFace_of_01 ha0 ha1 ha3, rLin, Fin.sum_univ_six, hq, u_r2, hlam, hc, ha2] at h0
        rcases h0 with h1 | h2
        · exact h1.resolve_right (by norm_num)
        · norm_num at h2
    fin_cases m
    · exact hv_zero 0 (Or.inl rfl)
    · apply MvPolynomial.funext; intro x
      have hsum := sum_derivLayerBPoly_w1_eq_zero hMA hL x
      rw [Fin.sum_univ_four, hv_zero 0 (Or.inl rfl), hv_zero 2 (Or.inr (Or.inl rfl)),
        hv_zero 3 (Or.inr (Or.inr rfl))] at hsum
      simpa using hsum
    · exact hv_zero 2 (Or.inr (Or.inl rfl))
    · exact hv_zero 3 (Or.inr (Or.inr rfl))
  -- **STEP 2 (`r = 2`, weight-2):** `derivLayerBPoly P (lagW2 s) = 0` for all `s : Fin 6`!
  let u2 : Edge5 → K := vec10 1 0 1 0 0 2 0 3 2 1
  have hu2_H : eval u2 H = 0 := by simp [u2, H]
  have hbw2_all (s : Fin 6) : derivLayerBPoly P (lagW2 s) = 0 := by
    have hw_zero (s0 : Fin 6) (hs0 : s0 = 0 ∨ s0 = 1 ∨ s0 = 2 ∨ s0 = 3 ∨ s0 = 4) :
        derivLayerBPoly P (lagW2 s0) = 0 := by
      refine eq_zero_of_eval_zero_on_open hG fun x hxG ↦ ?_
      obtain ⟨c, lam, hc, hlam, ha0, ha1, ha3, ha2, _, hE3, hE01⟩ := hengine x hxG
      rw [eval_derivLayerBPoly]
      rcases hs0 with rfl | rfl | rfl | rfl | rfl
      · -- `s0 = 0`: `w2Init5 3 4` on `(0, 1)` at `u2`!
        have h0 := hE01 (w2Init5 3 4 (by decide)) (by decide) (by decide) 2 (Or.inr rfl) (fun h ↦ by omega)
          (by decide) (fun ht _ ↦ absurd ht (by decide)) (fun ht _ ↦ absurd ht (by decide)) u2 hu2_H
        have hp0 : faceProj4 (w2Init5 3 4 (by decide)) 0 = lagW2 0 := by decide
        have hp1 : faceProj4 (w2Init5 3 4 (by decide)) 1 = lagW2 0 := by decide
        have hp2 : faceProj4 (w2Init5 3 4 (by decide)) 2 = lagW2 0 := by decide
        simp only [show (w2Init5 3 4 (by decide)).1 0 = false by decide,
          show (w2Init5 3 4 (by decide)).1 1 = false by decide,
          Bool.false_eq_true, false_and, ↓reduceIte, add_zero] at h0
        rw [eval_b1ShiftPoly01_of_F1_zero (by rw [hF1_01 c 0 (Or.inl rfl) u2, hu2_H, mul_zero]),
            eval_b1ShiftPoly01_of_F1_zero (by rw [hF1_01 c 1 (Or.inr rfl) u2, hu2_H, mul_zero]),
            hF2_0 c u2, hF2_1 c u2] at h0
        simp [show (w2Init5 3 4 (by decide)).1 0 = false by decide, show (w2Init5 3 4 (by decide)).1 1 = false by decide,
          show (w2Init5 3 4 (by decide)).1 2 = false by decide,
          hp0, hp1, hp2, eval_paFace_of_01 ha0 ha1 ha3, L0, L1, u2] at h0
        have hfac' : (4 * lam * c * diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)) 2 ^ 4) *
            eval (fun _ ↦ x 3) (topB (pderiv (lagW2 0) P) (x 0) (x 1) (x 2)) = 0 := by linear_combination h0
        exact (mul_eq_zero.mp hfac').resolve_left
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hlam) hc) (pow_ne_zero 4 ha2))
      · -- `s0 = 1`: `w2Init5 1 4`, `k₀ = 0` at `u_r2`!
        have h0 := hE3 (w2Init5 1 4 (by decide)) (by decide) (by decide) 2 (Or.inr rfl) (fun h ↦ by omega)
          0 (Or.inl rfl) (by decide) (fun ht _ ↦ absurd ht (by decide)) (fun ht _ ↦ absurd ht (by decide)) u_r2 hu_r2_H
        have hp2 : faceProj4 (w2Init5 1 4 (by decide)) 2 = lagW2 1 := by decide
        simp only [show (w2Init5 1 4 (by decide)).1 3 = false by decide, Bool.false_eq_true, false_and, ↓reduceIte, add_zero] at h0
        rw [eval_b1ShiftPoly01_of_F2_zero (hF2_3 c u_r2)] at h0
        simp [show (w2Init5 1 4 (by decide)).1 2 = false by decide, show (w2Init5 1 4 (by decide)).1 4 = true by decide,
          hp2, eval_paFace_of_01 ha0 ha1 ha3, rLin, Fin.sum_univ_six, hq, u_r2, hlam, hc, ha2] at h0
        rcases h0 with h1 | h2
        · exact h1.resolve_right (by norm_num)
        · norm_num at h2
      · -- `s0 = 2`: `w2Init5 1 2`, `k₀ = 0` at `u_r2`!
        have h0 := hE3 (w2Init5 1 2 (by decide)) (by decide) (by decide) 2 (Or.inr rfl) (fun h ↦ by omega)
          0 (Or.inl rfl) (by decide) (fun ht _ ↦ absurd ht (by decide)) (fun ht _ ↦ absurd ht (by decide)) u_r2 hu_r2_H
        have hp4 : faceProj4 (w2Init5 1 2 (by decide)) 4 = lagW2 2 := by decide
        simp only [show (w2Init5 1 2 (by decide)).1 3 = false by decide, Bool.false_eq_true, false_and, ↓reduceIte, add_zero] at h0
        rw [eval_b1ShiftPoly01_of_F2_zero (hF2_3 c u_r2)] at h0
        simp [show (w2Init5 1 2 (by decide)).1 2 = true by decide, show (w2Init5 1 2 (by decide)).1 4 = false by decide,
          hp4, eval_paFace_of_01 ha0 ha1 ha3, rLin, Fin.sum_univ_six, hq, u_r2, hlam, hc, ha2] at h0
        rcases h0 with (h1 | h2) | h3
        · exact h1
        · norm_num at h2
        · norm_num at h3
      · -- `s0 = 3`: `w2Init5 0 4`, `k₀ = 1` at `u_r2`!
        have h0 := hE3 (w2Init5 0 4 (by decide)) (by decide) (by decide) 2 (Or.inr rfl) (fun h ↦ by omega)
          1 (Or.inr rfl) (by decide) (fun ht _ ↦ absurd ht (by decide)) (fun ht _ ↦ absurd ht (by decide)) u_r2 hu_r2_H
        have hp2 : faceProj4 (w2Init5 0 4 (by decide)) 2 = lagW2 3 := by decide
        simp only [show (w2Init5 0 4 (by decide)).1 3 = false by decide, Bool.false_eq_true, false_and, ↓reduceIte, add_zero] at h0
        rw [eval_b1ShiftPoly01_of_F2_zero (hF2_3 c u_r2)] at h0
        simp [show (w2Init5 0 4 (by decide)).1 2 = false by decide, show (w2Init5 0 4 (by decide)).1 4 = true by decide,
          hp2, eval_paFace_of_01 ha0 ha1 ha3, rLin, Fin.sum_univ_six, hq, u_r2, hlam, hc, ha2] at h0
        rcases h0 with h1 | h2
        · exact h1.resolve_right (by norm_num)
        · norm_num at h2
      · -- `s0 = 4`: `w2Init5 0 2`, `k₀ = 1` at `u_r2`!
        have h0 := hE3 (w2Init5 0 2 (by decide)) (by decide) (by decide) 2 (Or.inr rfl) (fun h ↦ by omega)
          1 (Or.inr rfl) (by decide) (fun ht _ ↦ absurd ht (by decide)) (fun ht _ ↦ absurd ht (by decide)) u_r2 hu_r2_H
        have hp4 : faceProj4 (w2Init5 0 2 (by decide)) 4 = lagW2 4 := by decide
        simp only [show (w2Init5 0 2 (by decide)).1 3 = false by decide, Bool.false_eq_true, false_and, ↓reduceIte, add_zero] at h0
        rw [eval_b1ShiftPoly01_of_F2_zero (hF2_3 c u_r2)] at h0
        simp [show (w2Init5 0 2 (by decide)).1 2 = true by decide, show (w2Init5 0 2 (by decide)).1 4 = false by decide,
          hp4, eval_paFace_of_01 ha0 ha1 ha3, rLin, Fin.sum_univ_six, hq, u_r2, hlam, hc, ha2] at h0
        rcases h0 with (h1 | h2) | h3
        · exact h1
        · norm_num at h2
        · norm_num at h3
    fin_cases s
    · exact hw_zero 0 (Or.inl rfl)
    · exact hw_zero 1 (Or.inr (Or.inl rfl))
    · exact hw_zero 2 (Or.inr (Or.inr (Or.inl rfl)))
    · exact hw_zero 3 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact hw_zero 4 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · apply MvPolynomial.funext; intro x
      have hsum := sum_derivLayerBPoly_w2_eq_zero hMA hL x
      rw [Fin.sum_univ_six, hw_zero 0 (Or.inl rfl), hw_zero 1 (Or.inr (Or.inl rfl)),
        hw_zero 2 (Or.inr (Or.inr (Or.inl rfl))), hw_zero 3 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
        hw_zero 4 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))] at hsum
      simpa using hsum
  -- Universal `hr1_low`, `zeroTopCoeff (pderiv (lagW1 i) P) ∅ ∅ = 0`, and `G1(pderiv bot4V P) = 0`:
  have hbw3_all (m : Fin 4) : derivLayerBPoly P (lagW3 m) = 0 := by
    refine eq_zero_of_eval_zero_on_open hG fun x hxG ↦ ?_
    obtain ⟨_, _, _, _, _, _, _, hB_span, _⟩ := hopen x hxG
    rw [eval_derivLayerBPoly_lagW3 hMA m x, hB_span]
    unfold diagTaylor1Vec
    simp only [map_add, b1Poly, b2Poly, Derivation.leibniz, map_sub, pderiv_X]
    fin_cases m <;> simp
  have hbot_G1_zero (x₁ x₂ x₃ c : K) (k : Fin 5) :
      paDvdFaceG 1 (zeroTopCoeff (pderiv bot4V P) x₁ x₂ x₃) 0 1 c k = 0 := by
    apply MvPolynomial.funext; intro u; rw [map_zero, eval_paDvdFaceG_direct]
    unfold faceG
    refine Finset.sum_eq_zero fun W _ ↦ Finset.sum_eq_zero fun M _ ↦ ?_
    split_ifs with hWM
    · have hMAb : IsMultiAffine (pderiv bot4V P) := fun v ↦ (degreeOf_pderiv_le' bot4V v P).trans (hMA v)
      have hcases : (W.card = 1 ∧ M.card = 0) ∨ (W.card = 0 ∧ M.card = 1) := by omega
      rcases hcases with ⟨hW1, hM0⟩ | ⟨hW0, hM1⟩
      · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hW1
        obtain rfl := Finset.card_eq_zero.mp hM0
        have h0 : zeroTopCoeff (pderiv bot4V P) x₁ x₂ x₃ {s} ∅ = 0 := by
          rw [← eval_derivLayerBPoly_w2_zero hMAb s x₁ x₂ x₃, ← pderiv_zero_derivLayerBPoly hMA,
            hbw2_all s, map_zero, map_zero]
        rw [h0, zero_mul, zero_mul]
      · obtain rfl := Finset.card_eq_zero.mp hW0
        obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hM1
        have h0 : zeroTopCoeff (pderiv bot4V P) x₁ x₂ x₃ ∅ {m} = 0 := by
          rw [← eval_derivLayerBPoly_w3_zero hMAb m x₁ x₂ x₃, ← pderiv_zero_derivLayerBPoly hMA,
            hbw3_all m, map_zero, map_zero]
        rw [h0, zero_mul, zero_mul]
    · rfl
  have hbot_00 (x₁ x₂ x₃ : K) : zeroTopCoeff (pderiv bot4V P) x₁ x₂ x₃ ∅ ∅ = 0 := by
    rw [← eval_derivLayerBPoly_zero_eq_zeroTopCoeff bot4V x₁ x₂ x₃, derivLayerBPoly_bot4V_eq_zero hMA hL, map_zero]
  have hw1_00 (m : Fin 4) (x₁ x₂ x₃ : K) : zeroTopCoeff (pderiv (lagW1 m) P) x₁ x₂ x₃ ∅ ∅ = 0 := by
    rw [← eval_derivLayerBPoly_zero_eq_zeroTopCoeff (lagW1 m) x₁ x₂ x₃, hbw1_all m, map_zero]
  have hlow_zero (v₀ : InitialVertex 4) (hw1 : 1 ≤ Cube.weight v₀.1) (hw2 : Cube.weight v₀.1 ≤ 2)
      (x : Fin 4 → K) (j : Fin 5) (hj : v₀.1 j = false) :
      eval (fun _ ↦ x 3) (topB (pderiv (faceProj4 v₀ j) P) (x 0) (x 1) (x 2)) = 0 := by
    rw [← eval_derivLayerBPoly]
    have hwf := weight_faceProj4_of_false hj
    have hcases : Cube.weight (faceProj4 v₀ j) = 1 ∨ Cube.weight (faceProj4 v₀ j) = 2 := by omega
    rcases hcases with h1 | h2
    · have hw1_ex : ∀ v : Vertex 4, Cube.weight v = 1 → ∃ m : Fin 4, v = lagW1 m := by decide
      obtain ⟨m, hm⟩ := hw1_ex (faceProj4 v₀ j) h1; rw [hm, hbw1_all m, map_zero]
    · rw [← lagW2_lagW2Idx h2, hbw2_all _, map_zero]
  -- **STEP 3 (`r = 1`, weight-1):** `derivTaylor1BPoly P (lagW1 1) 2 = 0` on all of `K⁴`!
  let u_5a : Edge5 → K := vec10 0 0 1 0 0 1 0 2 1 0
  let u_5b : Edge5 → K := vec10 1 0 1 0 0 1 0 1 0 1
  let u_5c : Edge5 → K := vec10 0 0 1 0 1 1 0 5 2 1
  have hu_5a_H : eval u_5a H = 0 := by simp [u_5a, H]
  have hu_5b_H : eval u_5b H = 0 := by simp [u_5b, H]
  have hu_5c_H : eval u_5c H = 0 := by simp [u_5c, H]
  have hd_v_zero (m0 : Fin 4) (hm0 : m0 = 0 ∨ m0 = 2 ∨ m0 = 3) :
      derivTaylor1BPoly P (lagW1 m0) 2 = 0 := by
    refine eq_zero_of_eval_zero_on_open hG fun x hxG ↦ ?_
    obtain ⟨c, lam, hc, hlam, ha0, ha1, ha3, ha2, _, hE3, hE01⟩ := hengine x hxG
    rw [eval_derivTaylor1BPoly hMA (lagW1 m0) (by rw [weight_lagW1]; decide) 2 x]
    rcases hm0 with rfl | rfl | rfl
    · -- `m0 = 0`: `w1Init5 1` on `(0, 1)` at `u_5c`!
      have h0 := hE01 (w1Init5 1) (by decide) (by decide) 1 (Or.inl rfl)
        (fun _ ↦ hlow_zero (w1Init5 1) (by decide) (by decide) x) (by decide)
        (fun _ _ ↦ by rw [show faceProj4 (w1Init5 1) 1 = bot4V by decide]; exact hbot_00 (x 1) (x 2) (x 3))
        (fun _ h ↦ by omega) u_5c hu_5c_H
      have hp0 : faceProj4 (w1Init5 1) 0 = lagW1 0 := by decide
      have hp1 : faceProj4 (w1Init5 1) 1 = bot4V := by decide
      have hp2 : faceProj4 (w1Init5 1) 2 = lagW1 1 := by decide
      simp only [show (w1Init5 1).1 0 = false by decide, show (w1Init5 1).1 1 = true by decide,
        Bool.false_eq_true, false_and, true_and, ↓reduceIte, add_zero, hp1, hbot_G1_zero, mul_zero] at h0
      rw [eval_b1ShiftPoly01_of_F1_zero (by rw [hF1_01 c 0 (Or.inl rfl) u_5c, hu_5c_H, mul_zero]),
          eval_b1ShiftPoly01_of_F1_zero (by rw [hF1_01 c 1 (Or.inr rfl) u_5c, hu_5c_H, mul_zero]),
          hF2_0 c u_5c, hF2_1 c u_5c] at h0
      simp [show (w1Init5 1).1 0 = false by decide, show (w1Init5 1).1 1 = true by decide,
        show (w1Init5 1).1 2 = false by decide, Fin.sum_univ_four, hp0, hp2,
        eval_paFace_of_01 ha0 ha1 ha3, rLin, L0, L1, u_5c] at h0
      have hfac' : (48 * lam * c * diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)) 2 ^ 4) *
          diagTaylor1Vec (x 3) (topB (pderiv (lagW1 0) P) (x 0) (x 1) (x 2)) 2 = 0 := by linear_combination h0
      exact (mul_eq_zero.mp hfac').resolve_left
        (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hlam) hc) (pow_ne_zero 4 ha2))
    · -- `m0 = 2`: `w1Init5 2`, `k₀ = 0` at `u_5a`!
      have h0 := hE3 (w1Init5 2) (by decide) (by decide) 1 (Or.inl rfl)
        (fun _ ↦ hlow_zero (w1Init5 2) (by decide) (by decide) x) 0 (Or.inl rfl) (by decide)
        (fun ht _ ↦ absurd ht (by decide)) (fun ht _ ↦ absurd ht (by decide)) u_5a hu_5a_H
      have hp4 : faceProj4 (w1Init5 2) 4 = lagW1 2 := by decide
      simp only [show (w1Init5 2).1 3 = false by decide, Bool.false_eq_true, false_and, ↓reduceIte, add_zero] at h0
      rw [eval_b1ShiftPoly01_of_F2_zero (hF2_3 c u_5a)] at h0
      simp [show (w1Init5 2).1 2 = true by decide, show (w1Init5 2).1 4 = false by decide,
        Fin.sum_univ_four, hp4, eval_paFace_of_01 ha0 ha1 ha3, rLin, Fin.sum_univ_six, hq, u_5a,
        hlam, hc, ha2] at h0
      exact h0.resolve_right (by norm_num)
    · -- `m0 = 3`: `w1Init5 4`, `k₀ = 0` at `u_5b`!
      have h0 := hE3 (w1Init5 4) (by decide) (by decide) 1 (Or.inl rfl)
        (fun _ ↦ hlow_zero (w1Init5 4) (by decide) (by decide) x) 0 (Or.inl rfl) (by decide)
        (fun ht _ ↦ absurd ht (by decide)) (fun ht _ ↦ absurd ht (by decide)) u_5b hu_5b_H
      have hp2 : faceProj4 (w1Init5 4) 2 = lagW1 3 := by decide
      simp only [show (w1Init5 4).1 3 = false by decide, Bool.false_eq_true, false_and, ↓reduceIte, add_zero] at h0
      rw [eval_b1ShiftPoly01_of_F2_zero (hF2_3 c u_5b)] at h0
      simp [show (w1Init5 4).1 2 = false by decide, show (w1Init5 4).1 4 = true by decide,
        Fin.sum_univ_four, hp2, eval_paFace_of_01 ha0 ha1 ha3, rLin, Fin.sum_univ_six, hq, u_5b,
        hlam, hc, ha2] at h0
      exact h0
  have hd_v1_2 : derivTaylor1BPoly P (lagW1 1) 2 = 0 := by
    apply MvPolynomial.funext; intro x
    have hB1 : ∀ y₀ y₁ y₂ y₃ m, diagTaylor1Vec y₃ (topB P y₀ y₁ y₂) m = 0 := fun y₀ y₁ y₂ y₃ m ↦ by
      have h := eval_derivLayerBPoly_lagW3 hMA m ![y₀, y₁, y₂, y₃]
      rw [hbw3_all m, map_zero] at h; simpa using h.symm
    have hsum := sum_derivTaylor1BPoly_w1_eq_zero hMA hB1 2 x
    rw [Fin.sum_univ_four, hd_v_zero 0 (Or.inl rfl), hd_v_zero 2 (Or.inr (Or.inl rfl)),
      hd_v_zero 3 (Or.inr (Or.inr rfl))] at hsum
    simpa using hsum
  -- **STEP 4 (`r = 1`, `w2Init5 1 2` on `(0, 1)`, 2-probe `u_A` vs `u_B`):** `derivTaylor1BPoly P (lagW2 5) 2 = 0`!
  let u_A : Edge5 → K := vec10 0 0 1 0 1 0 0 4 2 1
  let u_B : Edge5 → K := vec10 0 0 1 0 1 1 0 4 2 1
  have hu_A_H : eval u_A H = 0 := by simp [u_A, H]
  have hu_B_H : eval u_B H = 0 := by simp [u_B, H]
  have hd_w5_2 : derivTaylor1BPoly P (lagW2 5) 2 = 0 := by
    refine eq_zero_of_eval_zero_on_open hG fun x hxG ↦ ?_
    obtain ⟨c, lam, hc, hlam, ha0, ha1, ha3, ha2, _, _, hE01⟩ := hengine x hxG
    have hcr12 := hE01 (w2Init5 1 2 (by decide)) (by decide) (by decide) 1 (Or.inl rfl)
      (fun _ ↦ hlow_zero (w2Init5 1 2 (by decide)) (by decide) (by decide) x) (by decide)
      (fun _ _ ↦ by rw [show faceProj4 (w2Init5 1 2 (by decide)) 1 = lagW1 1 by decide]; exact hw1_00 1 (x 1) (x 2) (x 3))
      (fun _ h ↦ by omega)
    have hp0 : faceProj4 (w2Init5 1 2 (by decide)) 0 = lagW2 5 := by decide
    have hp1 : faceProj4 (w2Init5 1 2 (by decide)) 1 = lagW1 1 := by decide
    have hCR2 : zeroTopCoeff (pderiv (lagW1 1) P) (x 1) (x 2) (x 3) ∅ {2} = 0 := by
      rw [← eval_derivTaylor1BPoly_w1_zero hMA 1 2 (x 1) (x 2) (x 3), hd_v1_2, map_zero]
    set a := diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2))
    let α1 : Fin 5 → MvPolynomial Edge5 K := fun j ↦
      if (w2Init5 1 2 (by decide)).1 j = false ∧ (1 : ℕ) = 1 then
        MvPolynomial.C (eval (fun _ ↦ x 3) (topA (pderiv (faceProj4 (w2Init5 1 2 (by decide)) j) P) (x 0) (x 1) (x 2)))
      else 0
    let β1 : Fin 5 → MvPolynomial Edge5 K := fun j ↦
      if (w2Init5 1 2 (by decide)).1 j = false then
        if (1 : ℕ) = 2 then
          MvPolynomial.C (eval (fun _ ↦ x 3) (topB (pderiv (faceProj4 (w2Init5 1 2 (by decide)) j) P) (x 0) (x 1) (x 2)))
        else ∑ m : Fin 4,
          MvPolynomial.C (diagTaylor1Vec (x 3) (topB (pderiv (faceProj4 (w2Init5 1 2 (by decide)) j) P) (x 0) (x 1) (x 2)) m) *
            X (edge5Of j m)
      else 0
    let B1_1 : MvPolynomial Edge5 K :=
      b1ShiftPoly01 a c lam hq hr α1 β1 1 +
        (∏ m : Fin 4, paFace a ((1 : Fin 5).succAbove m)) *
          paDvdFaceG 1 (zeroTopCoeff (pderiv (lagW1 1) P) (x 1) (x 2) (x 3)) 0 1 c 1
    have hnot_H_pa1 : ¬ (H ∣ paFace a 1) := by
      rintro ⟨Q, hQ⟩
      have h := congrArg (MvPolynomial.eval (vec10 (0:K) 0 0 0 0 1 0 0 0 0)) hQ
      simp [H, eval_paFace_of_01 ha0 ha1 ha3] at h; exact ha2 h
    have hB1_1_dvd : H ∣ B1_1 := by
      refine eval_zero_of_prod_zero_mod_linear H (paFace a 1 * L0) B1_1 hH_hom hH_ne
        (not_dvd_mul_of_linear hH_hom hH_ne hnot_H_pa1 hnot_H_L0) fun u huH ↦ ?_
      have h := hcr12 u huH
      have hB0 : eval u (b1ShiftPoly01 a c lam hq hr α1 β1 0) = 0 := by
        rw [eval_b1ShiftPoly01_of_F1_zero (by rw [hF1_01 c 0 (Or.inl rfl) u, huH, mul_zero])]
        simp [α1, β1, show (w2Init5 1 2 (by decide)).1 1 = true by decide,
          show (w2Init5 1 2 (by decide)).1 2 = true by decide]
      have hB0' : eval u (b1ShiftPoly01 a c lam hq hr α1 β1 0 +
          if (w2Init5 1 2 (by decide)).1 0 = true ∧ (1 : ℕ) = 1 then
            (∏ m : Fin 4, paFace a ((0 : Fin 5).succAbove m)) *
              paDvdFaceG 1 (zeroTopCoeff (pderiv (faceProj4 (w2Init5 1 2 (by decide)) 0) P) (x 1) (x 2) (x 3)) 0 1 c 0
          else 0) = 0 := by
        simp [show (w2Init5 1 2 (by decide)).1 0 = false by decide, hB0]
      have hB1' : eval u (b1ShiftPoly01 a c lam hq hr α1 β1 1 +
          if (w2Init5 1 2 (by decide)).1 1 = true ∧ (1 : ℕ) = 1 then
            (∏ m : Fin 4, paFace a ((1 : Fin 5).succAbove m)) *
              paDvdFaceG 1 (zeroTopCoeff (pderiv (faceProj4 (w2Init5 1 2 (by decide)) 1) P) (x 1) (x 2) (x 3)) 0 1 c 1
          else 0) = eval u B1_1 := by
        simp [B1_1, hp1, show (w2Init5 1 2 (by decide)).1 1 = true by decide]
      rw [hB0', hB1'] at h
      rw [map_mul]; linear_combination -h
    have hA : eval u_A B1_1 = 0 := by obtain ⟨Q, hQ⟩ := hB1_1_dvd; rw [hQ, map_mul, hu_A_H, zero_mul]
    have hB : eval u_B B1_1 = 0 := by obtain ⟨Q, hQ⟩ := hB1_1_dvd; rw [hQ, map_mul, hu_B_H, zero_mul]
    -- Expand `G1` at `u_A` and `u_B` and notice `u_A` and `u_B` agree on every edge except `e5`!
    have hG1_diff : eval u_B (paDvdFaceG 1 (zeroTopCoeff (pderiv (lagW1 1) P) (x 1) (x 2) (x 3)) 0 1 c 1) =
        eval u_A (paDvdFaceG 1 (zeroTopCoeff (pderiv (lagW1 1) P) (x 1) (x 2) (x 3)) 0 1 c 1) := by
      rw [eval_paDvdFaceG_direct, eval_paDvdFaceG_direct]
      unfold faceG
      refine Finset.sum_congr rfl fun W _ ↦ Finset.sum_congr rfl fun M _ ↦ ?_
      split_ifs with hWM
      · have hcases : (W.card = 1 ∧ M.card = 0) ∨ (W.card = 0 ∧ M.card = 1) := by omega
        rcases hcases with ⟨hW1, hM0⟩ | ⟨hW0, hM1⟩
        · obtain ⟨s, rfl⟩ := Finset.card_eq_one.mp hW1
          obtain rfl := Finset.card_eq_zero.mp hM0
          fin_cases s <;> simp [u_A, u_B]
        · obtain rfl := Finset.card_eq_zero.mp hW0
          obtain ⟨m, rfl⟩ := Finset.card_eq_one.mp hM1
          fin_cases m
          · simp [u_A, u_B, rLin]
          · simp [u_A, u_B, rLin]
          · simp [hCR2]
          · simp [u_A, u_B, rLin]
      · rfl
    simp only [B1_1, map_add, map_mul, Fin.prod_univ_four] at hA hB
    rw [eval_b1ShiftPoly01_of_F1_zero (by rw [hF1_01 c 1 (Or.inr rfl) u_A, hu_A_H, mul_zero]),
        hF2_1 c u_A] at hA
    rw [eval_b1ShiftPoly01_of_F1_zero (by rw [hF1_01 c 1 (Or.inr rfl) u_B, hu_B_H, mul_zero]),
        hF2_1 c u_B, hG1_diff] at hB
    simp [α1, β1, show (w2Init5 1 2 (by decide)).1 0 = false by decide,
      show (w2Init5 1 2 (by decide)).1 2 = true by decide, Fin.sum_univ_four,
      hp0, eval_paFace_of_01 ha0 ha1 ha3, rLin, L1, u_A, u_B] at hA hB
    have hfac' : (6 * lam * c * a 2 ^ 3) *
        diagTaylor1Vec (x 3) (topB (pderiv (lagW2 5) P) (x 0) (x 1) (x 2)) 2 = 0 := by
      linear_combination hB - hA
    rw [eval_derivTaylor1BPoly hMA (lagW2 5) (by rw [weight_lagW2]; decide) 2 x]
    exact (mul_eq_zero.mp hfac').resolve_left
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hlam) hc) (pow_ne_zero 3 ha2))
  -- Contradict `CB {5} {2} = -(lam * c) ≠ 0`!
  have hex : ∃ x₀ : Fin 4 → K, eval x₀ G ≠ 0 := by
    by_contra hall; push Not at hall
    exact hG (MvPolynomial.funext fun x ↦ by rw [map_zero]; exact hall x)
  obtain ⟨x₀, hx₀⟩ := hex
  obtain ⟨c, lam, hc, hlam, _, _, _, _, hCB52, _, _⟩ := hengine x₀ hx₀
  have h0 := congrArg (MvPolynomial.eval ![x₀ 1, x₀ 2, x₀ 3, 0]) hd_w5_2
  rw [map_zero, eval_derivTaylor1BPoly_w2_zero hMA 5 2 (x₀ 1) (x₀ 2) (x₀ 3), hCB52] at h0
  exact mul_ne_zero hlam hc (neg_eq_zero.mp h0)

end KillPRed01

/-! ## Section 5: Coordinate-Reversal Transfer `revPoly` for `(2, 3) → (0, 1)` -/

section RevPolyTransfer

variable {K : Type*} [Field K]

/-- Coordinate-reversal involution on 4-cube vertices: `(revV4 v) i = v (Fin.rev i)`. -/
def revV4 (v : Vertex 4) : Vertex 4 := fun i ↦ v (Fin.rev i)

theorem revV4_invol (v : Vertex 4) : revV4 (revV4 v) = v := by
  funext i; simp [revV4]

theorem revV4_bijective : Function.Bijective revV4 :=
  Function.Involutive.bijective revV4_invol

theorem weight_revV4 (v : Vertex 4) : Cube.weight (revV4 v) = Cube.weight v := by
  revert v; decide

/-- Induced `Fin 6` involution on `lagW2`: `0↔5, 1↔4, 2↔2, 3↔3`. -/
def revW2 : Fin 6 → Fin 6 := ![5, 4, 2, 3, 1, 0]

theorem revW2_invol (s : Fin 6) : revW2 (revW2 s) = s := by revert s; decide

theorem revV4_lagW2 (s : Fin 6) : revV4 (lagW2 s) = lagW2 (revW2 s) := by revert s; decide

theorem revV4_lagW3 (m : Fin 4) : revV4 (lagW3 m) = lagW3 (Fin.rev m) := by revert m; decide

theorem revV4_top4V : revV4 top4V = top4V := by decide

/-- Induced involution on `Edge5` (reversing `{a, b} ↦ {Fin.rev a, Fin.rev b}`). -/
def revEdge5 (e : Edge5) : Edge5 :=
  ⟨⟨min (Fin.rev e.1.1) (Fin.rev e.1.2), max (Fin.rev e.1.1) (Fin.rev e.1.2)⟩, by
    have hlt : Fin.rev e.1.2 < Fin.rev e.1.1 := Fin.rev_lt_rev.mpr e.2
    simp [min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt), hlt]⟩

theorem revEdge5_invol (e : Edge5) : revEdge5 (revEdge5 e) = e := by revert e; decide

theorem revEdge5_edge5Of (j : Fin 5) (m : Fin 4) :
    revEdge5 (edge5Of j m) = edge5Of (Fin.rev j) (Fin.rev m) := by revert j m; decide

theorem revEdge5_faceW2Edge (k : Fin 5) (s : Fin 6) :
    revEdge5 (faceW2Edge k s) = faceW2Edge (Fin.rev k) (revW2 s) := by revert k s; decide

/-- Coordinate-reversed 4-cube polynomial `revPoly P := rename revV4 P`. -/
noncomputable def revPoly (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  MvPolynomial.rename revV4 P

theorem isMultiAffine_revPoly {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) :
    IsMultiAffine (revPoly P) := by
  intro v
  rw [MvPolynomial.degreeOf_le_iff]
  intro m hm
  have hm' := MvPolynomial.mem_support_iff.mp hm
  have hmap : m = Finsupp.mapDomain revV4 (Finsupp.mapDomain revV4 m) := by
    rw [← Finsupp.mapDomain_comp]
    have hcomp : revV4 ∘ revV4 = id := funext revV4_invol
    rw [hcomp, Finsupp.mapDomain_id]
  rw [revPoly, hmap, MvPolynomial.coeff_rename_mapDomain revV4 revV4_bijective.injective] at hm'
  have hle := (MvPolynomial.degreeOf_le_iff.mp (hMA (revV4 v))) (Finsupp.mapDomain revV4 m)
    (MvPolynomial.mem_support_iff.mpr hm')
  have heq : (Finsupp.mapDomain revV4 m) (revV4 v) = m v :=
    Finsupp.mapDomain_apply_of_injective revV4_bijective.injective m v
  omega

theorem layerPoly_revPoly {P : MvPolynomial (Vertex 4) K} (hL : layerPoly P = 0) :
    layerPoly (revPoly P) = 0 := by
  unfold layerPoly revPoly
  rw [MvPolynomial.rename_rename]
  have hcomp : weightFin5 ∘ revV4 = weightFin5 := by
    funext v; simp [weightFin5, weight_revV4]
  rw [hcomp]; exact hL

/-- Coordinate reversal on 5-cube vertices `revV5 v i := v (Fin.rev i)`. -/
def revV5 (v : Vertex 5) : Vertex 5 := fun i ↦ v (Fin.rev i)

theorem revV5_invol (v : Vertex 5) : revV5 (revV5 v) = v := by funext i; simp [revV5]

theorem weight_revV5 (v : Vertex 5) : Cube.weight (revV5 v) = Cube.weight v := by revert v; decide

theorem revV5_insertNth (k : Fin 5) (b : Bool) (v : Vertex 4) :
    revV5 (Fin.insertNth k b v) = Fin.insertNth (Fin.rev k) b (revV4 v) := by
  revert k b v; decide

theorem crossPoly4_revPoly_eq_zero {P : MvPolynomial (Vertex 4) K}
    (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0) :
    ∀ i j : Fin 5, crossPoly4 (polyFn (revPoly P)) i j = 0 := by
  let revInit5 : InitialVertex 4 → InitialVertex 4 := fun v ↦ ⟨revV5 v.1, by rw [weight_revV5]; exact v.2⟩
  have hrevInit5_invol : ∀ v : InitialVertex 4, revInit5 (revInit5 v) = v := fun v ↦ Subtype.ext (revV5_invol v.1)
  have hrevInit5_inj : Function.Injective revInit5 := Function.Involutive.injective hrevInit5_invol
  have hpolyFn_rev (f : Vertex 4 → K) : polyFn (revPoly P) f = polyFn P (fun v ↦ f (revV4 v)) := by
    unfold polyFn revPoly; rw [MvPolynomial.eval_rename]; rfl
  have hhom_rev (n d : Vertex 4 → MvPolynomial (InitialVertex 4) K) :
      homog4 (polyFn (revPoly P)) n d = homog4 (polyFn P) (fun v ↦ n (revV4 v)) (fun v ↦ d (revV4 v)) := by
    unfold homog4
    let eV : Vertex 4 ≃ Vertex 4 := Equiv.ofBijective revV4 revV4_bijective
    let eS : Finset (Vertex 4) ≃ Finset (Vertex 4) :=
      { toFun := fun S ↦ S.map eV.toEmbedding
        invFun := fun S ↦ S.map eV.symm.toEmbedding
        left_inv := fun S ↦ by ext v; simp [eV]
        right_inv := fun S ↦ by ext v; simp [eV] }
    rw [← Equiv.sum_comp eS]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hbv : (fun v ↦ boolVec4 (K := K) (eS S) (revV4 v)) = boolVec4 (K := K) S := by
      funext v; simp only [boolVec4, eS, eV]
      have hiff : (∃ a ∈ S, revV4 a = revV4 v) ↔ v ∈ S :=
        ⟨fun ⟨a, ha, heq⟩ ↦ revV4_bijective.injective heq ▸ ha, fun hv ↦ ⟨v, hv, rfl⟩⟩
      simp
    have hp1 : (∏ v ∈ eS S, n v) = ∏ v ∈ S, n (revV4 v) := by simp [eS, eV]
    have hcomp_s : (eS S)ᶜ = Sᶜ.map eV.toEmbedding := by
      ext v; change v ∈ (S.map eV.toEmbedding)ᶜ ↔ v ∈ Sᶜ.map eV.toEmbedding
      simp only [Finset.mem_compl, Finset.mem_map, eV, Equiv.coe_toEmbedding, Equiv.ofBijective_apply]
      constructor
      · intro hv; exact ⟨revV4 v, fun hmem ↦ hv ⟨revV4 v, hmem, revV4_invol v⟩, revV4_invol v⟩
      · rintro ⟨w, hw, rfl⟩ ⟨u, hu, heq⟩; exact hw (revV4_bijective.injective heq ▸ hu)
    have hp2 : (∏ v ∈ (eS S)ᶜ, (d v - n v)) = ∏ v ∈ Sᶜ, (d (revV4 v) - n (revV4 v)) := by
      rw [hcomp_s, Finset.prod_map]; rfl
    rw [hpolyFn_rev, hbv, hp1, hp2]
  have hhom_map (f : MvPolynomial (InitialVertex 4) K →ₐ[K] MvPolynomial (InitialVertex 4) K)
      (Q : (Vertex 4 → K) → K) (n d : Vertex 4 → MvPolynomial (InitialVertex 4) K) :
      f (homog4 Q n d) = homog4 Q (fun v ↦ f (n v)) (fun v ↦ f (d v)) := by
    unfold homog4
    rw [map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [map_mul, AlgHom.commutes, map_mul, map_prod, map_prod]
    congr 2; refine Finset.prod_congr rfl fun v _ ↦ by rw [map_sub]
  have hlowV (c : MvPolynomial (InitialVertex 4) K) (hc : MvPolynomial.rename revInit5 c = c)
      (j : Fin 5) (v : Vertex 4) :
      MvPolynomial.rename revInit5 (lowerVec4 c j (revV4 v)) = lowerVec4 c (Fin.rev j) v := by
    unfold lowerVec4
    have hw : Cube.weight (Fin.insertNth j false (revV4 v)) = Cube.weight (Fin.insertNth (Fin.rev j) false v) := by
      rw [← weight_revV5, revV5_insertNth, revV4_invol]
    by_cases hlt : Cube.weight (Fin.insertNth j false (revV4 v)) < 4
    · have hlt' : Cube.weight (Fin.insertNth (Fin.rev j) false v) < 4 := hw ▸ hlt
      simp only [hlt, hlt', ↓reduceDIte, MvPolynomial.rename_X]
      congr 1; apply Subtype.ext; change revV5 (Fin.insertNth j false (revV4 v)) = _
      rw [revV5_insertNth, revV4_invol]
    · have hlt' : ¬ Cube.weight (Fin.insertNth (Fin.rev j) false v) < 4 := by omega
      simp only [hlt, hlt', ↓reduceDIte, hc]
  have hlowB (j : Fin 5) :
      MvPolynomial.rename revInit5 (lowerB4 (polyFn (revPoly P)) j) = lowerB4 (polyFn P) (Fin.rev j) := by
    unfold lowerB4
    rw [hhom_rev, hhom_map]
    congr 1
    · funext v; exact hlowV 0 (map_zero _) j v
    · funext v; simp
  have hlowA (j : Fin 5) :
      MvPolynomial.rename revInit5 (lowerA4 (polyFn (revPoly P)) j) = lowerA4 (polyFn P) (Fin.rev j) := by
    unfold lowerA4
    rw [map_sub, hlowB j, hhom_rev, hhom_map]
    refine congrArg (· - lowerB4 (polyFn P) (Fin.rev j)) ?_
    congr 1
    · funext v; exact hlowV 1 (map_one _) j v
    · funext v; simp
  have hmiss_rev (j : Fin 5) (v : Vertex 4) (hw4 : Cube.weight (Fin.insertNth j true (revV4 v)) = 4) :
      Fin.rev (missCoord (Fin.insertNth j true (revV4 v))) = missCoord (Fin.insertNth (Fin.rev j) true v) := by
    revert j v hw4; decide
  have hupN (c : MvPolynomial (InitialVertex 4) K) (hc : MvPolynomial.rename revInit5 c = c)
      (j : Fin 5) (v : Vertex 4) :
      MvPolynomial.rename revInit5 (upperN4 (polyFn (revPoly P)) c j (revV4 v)) =
        upperN4 (polyFn P) c (Fin.rev j) v := by
    unfold upperN4
    have hw : Cube.weight (Fin.insertNth j true (revV4 v)) = Cube.weight (Fin.insertNth (Fin.rev j) true v) := by
      rw [← weight_revV5, revV5_insertNth, revV4_invol]
    by_cases hlt : Cube.weight (Fin.insertNth j true (revV4 v)) < 4
    · have hlt' : Cube.weight (Fin.insertNth (Fin.rev j) true v) < 4 := hw ▸ hlt
      simp only [hlt, hlt', ↓reduceDIte, MvPolynomial.rename_X]
      congr 1; apply Subtype.ext; change revV5 (Fin.insertNth j true (revV4 v)) = _
      rw [revV5_insertNth, revV4_invol]
    · by_cases heq4 : Cube.weight (Fin.insertNth j true (revV4 v)) = 4
      · have hlt' : ¬ Cube.weight (Fin.insertNth (Fin.rev j) true v) < 4 := by omega
        have heq4' : Cube.weight (Fin.insertNth (Fin.rev j) true v) = 4 := hw ▸ heq4
        simp only [heq4, heq4', lt_irrefl, ↓reduceDIte, ↓reduceIte, map_neg, hlowB, hmiss_rev j v heq4]
      · have hlt' : ¬ Cube.weight (Fin.insertNth (Fin.rev j) true v) < 4 := by omega
        have heq4' : Cube.weight (Fin.insertNth (Fin.rev j) true v) ≠ 4 := by omega
        simp only [hlt, hlt', heq4, heq4', ↓reduceDIte, ↓reduceIte, hc]
  have hupD (c : MvPolynomial (InitialVertex 4) K) (hc : MvPolynomial.rename revInit5 c = c)
      (j : Fin 5) (v : Vertex 4) :
      MvPolynomial.rename revInit5 (upperD4 (polyFn (revPoly P)) c j (revV4 v)) =
        upperD4 (polyFn P) c (Fin.rev j) v := by
    unfold upperD4
    have hw : Cube.weight (Fin.insertNth j true (revV4 v)) = Cube.weight (Fin.insertNth (Fin.rev j) true v) := by
      rw [← weight_revV5, revV5_insertNth, revV4_invol]
    by_cases hlt : Cube.weight (Fin.insertNth j true (revV4 v)) < 4
    · have hlt' : Cube.weight (Fin.insertNth (Fin.rev j) true v) < 4 := hw ▸ hlt
      simp only [hlt, hlt', ↓reduceIte, map_one]
    · by_cases heq4 : Cube.weight (Fin.insertNth j true (revV4 v)) = 4
      · have hlt' : ¬ Cube.weight (Fin.insertNth (Fin.rev j) true v) < 4 := by omega
        have heq4' : Cube.weight (Fin.insertNth (Fin.rev j) true v) = 4 := hw ▸ heq4
        simp only [heq4, heq4', lt_irrefl, ↓reduceIte, hlowA, hmiss_rev j v heq4]
      · have hlt' : ¬ Cube.weight (Fin.insertNth (Fin.rev j) true v) < 4 := by omega
        have heq4' : Cube.weight (Fin.insertNth (Fin.rev j) true v) ≠ 4 := by omega
        simp only [hlt, hlt', heq4, heq4', ↓reduceIte, hc]
  have hupB (j : Fin 5) :
      MvPolynomial.rename revInit5 (upperB4 (polyFn (revPoly P)) j) = upperB4 (polyFn P) (Fin.rev j) := by
    unfold upperB4
    rw [hhom_rev, hhom_map]
    congr 1
    · funext v; exact hupN 0 (map_zero _) j v
    · funext v; exact hupD 1 (map_one _) j v
  have hupA (j : Fin 5) :
      MvPolynomial.rename revInit5 (upperA4 (polyFn (revPoly P)) j) = upperA4 (polyFn P) (Fin.rev j) := by
    unfold upperA4
    rw [hhom_rev, hhom_map]
    congr 1
    · funext v; exact hupN 1 (map_one _) j v
    · funext v; exact hupD 0 (map_zero _) j v
  intro i j
  apply MvPolynomial.rename_injective revInit5 hrevInit5_inj
  rw [map_zero, crossPoly4, map_sub, map_mul, map_mul, hupB i, hupA j, hupB j, hupA i]
  exact hcross (Fin.rev i) (Fin.rev j)

theorem topB_revPoly (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ : K) :
    topB (revPoly P) x₀ x₁ x₂ = MvPolynomial.rename Fin.rev (topB P x₀ x₁ x₂) := by
  unfold topB revPoly
  rw [MvPolynomial.aeval_rename, MvPolynomial.rename_eq_aeval, mv_aeval_aeval]
  congr 2; funext v; simp only [Function.comp_apply, topSubstVec, weight_revV4]
  split_ifs with h0 h1 h2 h3
  · simp
  · simp
  · simp
  · have hidx : lagW3Idx (revV4 v) = Fin.rev (lagW3Idx v) := by
      have hv : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx h3).symm
      conv_lhs => rw [hv, revV4_lagW3, lagW3Idx_lagW3]
    simp [hidx]
  · simp

theorem pderiv_top4V_revPoly (P : MvPolynomial (Vertex 4) K) :
    pderiv top4V (revPoly P) = revPoly (pderiv top4V P) := by
  have h := MvPolynomial.pderiv_rename (R := K) (f := revV4) revV4_bijective.injective top4V P
  rw [revV4_top4V] at h; exact h

theorem topA_revPoly (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ : K) :
    topA (revPoly P) x₀ x₁ x₂ = MvPolynomial.rename Fin.rev (topA P x₀ x₁ x₂) := by
  unfold topA; rw [pderiv_top4V_revPoly]
  have h := topB_revPoly (pderiv top4V P) x₀ x₁ x₂
  simpa [topB] using h

theorem diagTaylor1Vec_rename_rev (Q : MvPolynomial (Fin 4) K) (x₃ : K) (m : Fin 4) :
    diagTaylor1Vec x₃ (MvPolynomial.rename Fin.rev Q) m = diagTaylor1Vec x₃ Q (Fin.rev m) := by
  unfold diagTaylor1Vec
  have h := MvPolynomial.pderiv_rename (R := K) (f := Fin.rev) Fin.rev_injective (Fin.rev m) Q
  rw [Fin.rev_rev] at h
  rw [h, MvPolynomial.eval_rename]; rfl

theorem b1Poly_rename_rev : MvPolynomial.rename (Fin.rev : Fin 4 → Fin 4) (b1Poly : MvPolynomial (Fin 4) K) = b1Poly := by
  unfold b1Poly; simp only [map_mul, map_sub, MvPolynomial.rename_X,
    show Fin.rev (0 : Fin 4) = 3 by decide, show Fin.rev (1 : Fin 4) = 2 by decide,
    show Fin.rev (2 : Fin 4) = 1 by decide, show Fin.rev (3 : Fin 4) = 0 by decide]; ring

theorem b2Poly_rename_rev : MvPolynomial.rename (Fin.rev : Fin 4 → Fin 4) (b2Poly : MvPolynomial (Fin 4) K) = b2Poly := by
  unfold b2Poly; simp only [map_mul, map_sub, MvPolynomial.rename_X,
    show Fin.rev (0 : Fin 4) = 3 by decide, show Fin.rev (1 : Fin 4) = 2 by decide,
    show Fin.rev (2 : Fin 4) = 1 by decide, show Fin.rev (3 : Fin 4) = 0 by decide]; ring

theorem zeroTopCoeff_revPoly (R : MvPolynomial (Vertex 4) K) (x₁ x₂ x₃ : K)
    (W : Finset (Fin 6)) (M : Finset (Fin 4)) :
    zeroTopCoeff (revPoly R) x₁ x₂ x₃ W M = zeroTopCoeff R x₁ x₂ x₃ (W.image revW2) (M.image Fin.rev) := by
  let rev64 : Fin 6 ⊕ Fin 4 → Fin 6 ⊕ Fin 4 := Sum.map revW2 Fin.rev
  have hrev64_invol : ∀ i, rev64 (rev64 i) = i := fun i ↦ by cases i <;> simp [rev64, revW2_invol]
  have hrev64_inj : Function.Injective rev64 := Function.Involutive.injective hrev64_invol
  have hsubst : zeroTopSubst (revPoly R) x₁ x₂ x₃ = MvPolynomial.rename rev64 (zeroTopSubst R x₁ x₂ x₃) := by
    unfold zeroTopSubst revPoly
    rw [MvPolynomial.aeval_rename, MvPolynomial.rename_eq_aeval, mv_aeval_aeval]
    congr 2; funext v; simp only [Function.comp_apply, zeroTopSubstVec, weight_revV4]
    split_ifs with h0 h1 h2 h3
    · simp
    · simp
    · have hidx : lagW2Idx (revV4 v) = revW2 (lagW2Idx v) := by
        have hv : v = lagW2 (lagW2Idx v) := (lagW2_lagW2Idx h2).symm
        conv_lhs => rw [hv, revV4_lagW2, lagW2Idx_lagW2]
      simp [hidx, rev64]
    · have hidx : lagW3Idx (revV4 v) = Fin.rev (lagW3Idx v) := by
        have hv : v = lagW3 (lagW3Idx v) := (lagW3_lagW3Idx h3).symm
        conv_lhs => rw [hv, revV4_lagW3, lagW3Idx_lagW3]
      simp [hidx, rev64]
    · simp
  have hsq : zeroTopExp W M = Finsupp.mapDomain rev64 (zeroTopExp (W.image revW2) (M.image Fin.rev)) := by
    have hinv : Finsupp.mapDomain rev64 (zeroTopExp W M) = zeroTopExp (W.image revW2) (M.image Fin.rev) := by
      ext i
      rw [← hrev64_invol i]
      rw [Finsupp.mapDomain_apply_of_injective hrev64_inj]
      cases i with
      | inl s =>
        simp only [rev64, Sum.map_inl, revW2_invol, zeroTopExp_inl, Finset.mem_image]
        have hiff : (∃ a ∈ W, revW2 a = s) ↔ revW2 s ∈ W :=
          ⟨fun ⟨a, ha, heq⟩ ↦ by rw [← heq, revW2_invol]; exact ha, fun hs ↦ ⟨revW2 s, hs, revW2_invol s⟩⟩
        simp [hiff]
      | inr m =>
        simp only [rev64, Sum.map_inr, zeroTopExp_inr, Finset.mem_image]
        have hiff : (∃ a ∈ M, Fin.rev a = m) ↔ Fin.rev m ∈ M :=
          ⟨fun ⟨a, ha, heq⟩ ↦ by rw [← heq, Fin.rev_rev]; exact ha, fun hm ↦ ⟨Fin.rev m, hm, Fin.rev_rev m⟩⟩
        simp [hiff]
    rw [← hinv, ← Finsupp.mapDomain_comp, show rev64 ∘ rev64 = id from funext hrev64_invol, Finsupp.mapDomain_id]
  unfold zeroTopCoeff
  rw [hsubst, hsq, MvPolynomial.coeff_rename_mapDomain rev64 hrev64_inj]

theorem rename_revEdge5_paDvdFaceG (d : ℕ) (C : Finset (Fin 6) → Finset (Fin 4) → K)
    (c : K) (k : Fin 5) :
    MvPolynomial.rename revEdge5
      (paDvdFaceG d (fun W M ↦ C (W.image revW2) (M.image Fin.rev)) 0 1 (-c) k) =
      paDvdFaceG d C 2 3 c (Fin.rev k) := by
  have hr_rev (j : Fin 5) :
      MvPolynomial.rename revEdge5 (rLin (K := K) 0 1 (-c) j) = rLin 2 3 c (Fin.rev j) := by
    unfold rLin
    simp only [map_mul, map_sub, MvPolynomial.rename_C, MvPolynomial.rename_X, revEdge5_edge5Of]
    rw [show Fin.rev (0 : Fin 4) = 3 by decide, show Fin.rev (1 : Fin 4) = 2 by decide]
    simp only [map_neg]; ring
  have hsucc_rev (m : Fin 4) : Fin.rev (k.succAbove m) = (Fin.rev k).succAbove (Fin.rev m) := by
    revert k m; decide
  unfold paDvdFaceG
  rw [map_sum]
  let eW : Finset (Fin 6) ≃ Finset (Fin 6) :=
    { toFun := fun W ↦ W.image revW2
      invFun := fun W ↦ W.image revW2
      left_inv := fun W ↦ by ext s; simp [revW2_invol]
      right_inv := fun W ↦ by ext s; simp [revW2_invol] }
  let eM : Finset (Fin 4) ≃ Finset (Fin 4) :=
    { toFun := fun M ↦ M.image Fin.rev
      invFun := fun M ↦ M.image Fin.rev
      left_inv := fun M ↦ by ext m; simp
      right_inv := fun M ↦ by ext m; simp }
  rw [← Equiv.sum_comp eW]
  refine Finset.sum_congr rfl fun W _ ↦ ?_
  rw [map_sum, ← Equiv.sum_comp eM]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  have hcardW : (eW W).card = W.card := Finset.card_image_of_injective W (Function.Involutive.injective revW2_invol)
  have hcardM : (eM M).card = M.card := Finset.card_image_of_injective M Fin.rev_injective
  by_cases hWM : W.card + M.card = d
  · have hWM' : (eW W).card + (eM M).card = d := by omega
    simp only [hWM, hWM', ↓reduceIte, map_mul, MvPolynomial.rename_C, map_prod, MvPolynomial.rename_X,
      revEdge5_faceW2Edge, hr_rev, hsucc_rev]
    have hpW : (∏ s ∈ eW W, (X (faceW2Edge (Fin.rev k) (revW2 s)) : MvPolynomial Edge5 K)) =
        ∏ s ∈ W, X (faceW2Edge (Fin.rev k) s) := by
      simp [eW, Finset.prod_image (fun a _ b _ h ↦ Function.Involutive.injective revW2_invol h), revW2_invol]
    have hpM : (∏ m ∈ eM M, rLin (K := K) 2 3 c ((Fin.rev k).succAbove (Fin.rev m))) =
        ∏ m ∈ M, rLin 2 3 c ((Fin.rev k).succAbove m) := by
      simp [eM, Finset.prod_image (fun a _ b _ h ↦ Fin.rev_injective h)]
    have hW_inv : (eW W).image revW2 = W := eW.left_inv W
    have hM_inv : (eM M).image Fin.rev = M := eM.left_inv M
    rw [hW_inv, hM_inv, hpW, hpM]
  · have hWM' : (eW W).card + (eM M).card ≠ d := by omega
    simp [hWM, hWM']

/-- **Killer 3 (`pa_dvd_B2_no_P_red_rem_23`)**: Kills `IsPRedRemNorm 2 3` by `revPoly` transfer to `IsPRedRemNorm 0 1`. -/
theorem pa_dvd_B2_no_P_red_rem_23 [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (hL : layerPoly P = 0)
    (G : MvPolynomial (Fin 4) K) (hG : G ≠ 0)
    (hopen : ∀ x : Fin 4 → K, eval x G ≠ 0 →
      ∃ (c lam μ : K) (d : ℕ), c ≠ 0 ∧ lam ≠ 0 ∧ 1 ≤ d ∧
        (topB P (x 0) (x 1) (x 2) =
          MvPolynomial.C ((topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 2})) * b1Poly +
          MvPolynomial.C ((topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 1})) * b2Poly) ∧
        (∃ m : Fin 4, diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)) m ≠ 0) ∧
        (qbPoly4 ((topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 2}))
                 ((topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 1})) =
          MvPolynomial.C (-c) * (X 2 - X 3) * paPoly4 (diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)))) ∧
        (∀ W M, W.card + M.card < 2 → zeroTopCoeff P (x 1) (x 2) (x 3) W M = 0) ∧
        (∀ M : Finset (Fin 4), M.card = 2 → zeroTopCoeff P (x 1) (x 2) (x 3) ∅ M = lam * pairB33 2 3 M) ∧
        IsPRedRemNorm 2 3 (normCB (zeroTopCoeff P (x 1) (x 2) (x 3)) lam c) ∧
        (∀ W M, W.card + M.card < d →
          zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3) W M = 0) ∧
        (∀ k₁ k₂ : Fin 5,
          paDvdFaceG d (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3)) 2 3 c k₁ *
            paDvdFaceG 2 (zeroTopCoeff P (x 1) (x 2) (x 3)) 2 3 c k₂ =
          paDvdFaceG d (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3)) 2 3 c k₂ *
            paDvdFaceG 2 (zeroTopCoeff P (x 1) (x 2) (x 3)) 2 3 c k₁) ∧
        ¬ (paDvdFaceG 2 (zeroTopCoeff P (x 1) (x 2) (x 3)) 2 3 c 4 ∣
           paDvdFaceG d (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3)) 2 3 c 4)) :
    False := by
  refine pa_dvd_B2_no_P_red_rem_01 (P := revPoly P) (isMultiAffine_revPoly hMA)
    (crossPoly4_revPoly_eq_zero hcross) (layerPoly_revPoly hL) G hG fun x hxG ↦ ?_
  obtain ⟨c, lam, μ, d, hc, hlam, hd1, hB_span, ha_ne, hfac, hCB_van, hCB33, hRem, hCQ_van, hQ_cross, hndvd⟩ :=
    hopen x hxG
  have hB_eq : topB (revPoly P) (x 0) (x 1) (x 2) = topB P (x 0) (x 1) (x 2) := by
    rw [topB_revPoly, hB_span, map_add, map_mul, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_C,
      b1Poly_rename_rev, b2Poly_rename_rev, ← hB_span]
  have hrevA (m : Fin 4) : diagTaylor1Vec (x 3) (topA (revPoly P) (x 0) (x 1) (x 2)) m =
      diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)) (Fin.rev m) := by
    rw [topA_revPoly, diagTaylor1Vec_rename_rev]
  have hpa_rev : paPoly4 (diagTaylor1Vec (x 3) (topA (revPoly P) (x 0) (x 1) (x 2))) =
      MvPolynomial.rename Fin.rev (paPoly4 (diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)))) := by
    unfold paPoly4; rw [map_sum]
    have hcomp : ∀ m : Fin 4, MvPolynomial.rename Fin.rev
        (MvPolynomial.C (diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)) m) * X m) =
        MvPolynomial.C (diagTaylor1Vec (x 3) (topA (revPoly P) (x 0) (x 1) (x 2)) (Fin.rev m)) * X (Fin.rev m) := fun m ↦ by
      rw [map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X, hrevA, Fin.rev_rev]
    simp_rw [hcomp]
    symm; exact Fintype.sum_equiv (Equiv.ofBijective Fin.rev Fin.rev_involutive.bijective) _ _ fun _ ↦ rfl
  have hQ_rev : pderiv top4V (revPoly P) - MvPolynomial.C μ * revPoly P = revPoly (pderiv top4V P - MvPolynomial.C μ * P) := by
    rw [pderiv_top4V_revPoly]; unfold revPoly; simp [map_sub, map_mul]
  have hCB_rev : zeroTopCoeff (revPoly P) (x 1) (x 2) (x 3) =
      fun W M ↦ zeroTopCoeff P (x 1) (x 2) (x 3) (W.image revW2) (M.image Fin.rev) := by
    funext W M; exact zeroTopCoeff_revPoly P (x 1) (x 2) (x 3) W M
  have hCQ_rev : zeroTopCoeff (pderiv top4V (revPoly P) - MvPolynomial.C μ * revPoly P) (x 1) (x 2) (x 3) =
      fun W M ↦ zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3) (W.image revW2) (M.image Fin.rev) := by
    rw [hQ_rev]; funext W M; exact zeroTopCoeff_revPoly _ (x 1) (x 2) (x 3) W M
  refine ⟨-c, lam, μ, d, neg_ne_zero.mpr hc, hlam, hd1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hB_eq]; exact hB_span
  · obtain ⟨m, hm⟩ := ha_ne; exact ⟨Fin.rev m, by rw [hrevA, Fin.rev_rev]; exact hm⟩
  · rw [hB_eq, hpa_rev]
    have h1 := congrArg (MvPolynomial.rename Fin.rev) hfac
    rw [qbPoly4, map_add, map_mul, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_C,
      b1Poly_rename_rev, b2Poly_rename_rev] at h1
    simp only [map_mul, map_sub, MvPolynomial.rename_C, MvPolynomial.rename_X,
      show Fin.rev (2 : Fin 4) = 1 by decide, show Fin.rev (3 : Fin 4) = 0 by decide] at h1
    rw [qbPoly4, h1]; simp only [map_neg]; ring
  · intro W M hlt
    rw [zeroTopCoeff_revPoly]
    refine hCB_van _ _ ?_
    rw [Finset.card_image_of_injective W (Function.Involutive.injective revW2_invol),
      Finset.card_image_of_injective M Fin.rev_injective]; exact hlt
  · intro M hM
    rw [zeroTopCoeff_revPoly, Finset.image_empty, hCB33 _ (by rw [Finset.card_image_of_injective M Fin.rev_injective]; exact hM)]
    congr 1
    have hMc : M = {0, 1} ∨ M = {0, 2} ∨ M = {0, 3} ∨ M = {1, 2} ∨ M = {1, 3} ∨ M = {2, 3} := by revert M hM; decide
    rcases hMc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pairB33, remPair]
  · rcases hRem with ⟨⟨h20, _⟩, _⟩ | ⟨_, hN0, hN1, hN2, hN3, hN22⟩
    · exact absurd h20 (by decide)
    · left
      have hnorm_s (s : Fin 6) (m : Fin 4) :
          normCB (zeroTopCoeff (revPoly P) (x 1) (x 2) (x 3)) lam (-c) {s} {m} =
            -normCB (zeroTopCoeff P (x 1) (x 2) (x 3)) lam c {revW2 s} {Fin.rev m} := by
        simp only [normCB, zeroTopCoeff_revPoly, Finset.image_singleton, Finset.card_singleton,
          show (2 : ℕ) - 1 = 1 by decide, pow_one, mul_neg, div_neg]
      refine ⟨⟨rfl, rfl⟩, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s t hst ↦ ?_⟩
      · rw [hnorm_s s 2, show Fin.rev (2 : Fin 4) = 1 by decide, hN1 (revW2 s)]
        fin_cases s <;> simp [revW2]
      · rw [hnorm_s s 3, show Fin.rev (3 : Fin 4) = 0 by decide, hN0 (revW2 s)]
        fin_cases s <;> simp [revW2]
      · rw [hnorm_s s 0, show Fin.rev (0 : Fin 4) = 3 by decide, hN3 (revW2 s), neg_zero]
      · rw [hnorm_s s 1, show Fin.rev (1 : Fin 4) = 2 by decide, hN2 (revW2 s), neg_zero]
      · simp only [normCB, zeroTopCoeff_revPoly, Finset.image_empty, Finset.card_empty, Nat.sub_zero, neg_sq]
        have hne : revW2 s ≠ revW2 t := fun h ↦ ne_of_lt hst (Function.Involutive.injective revW2_invol h)
        have himg : ({s, t} : Finset (Fin 6)).image revW2 = {revW2 s, revW2 t} := by simp
        rw [himg]
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · have h0 := hN22 (revW2 s) (revW2 t) hlt'
          simp only [normCB, Finset.card_empty, Nat.sub_zero] at h0
          exact h0
        · rw [Finset.pair_comm]
          have h0 := hN22 (revW2 t) (revW2 s) hgt'
          simp only [normCB, Finset.card_empty, Nat.sub_zero] at h0
          exact h0
  · intro W M hlt
    rw [hQ_rev, zeroTopCoeff_revPoly]
    refine hCQ_van _ _ ?_
    rw [Finset.card_image_of_injective W (Function.Involutive.injective revW2_invol),
      Finset.card_image_of_injective M Fin.rev_injective]; exact hlt
  · intro k₁ k₂
    apply MvPolynomial.rename_injective revEdge5 (Function.Involutive.injective revEdge5_invol)
    rw [map_mul, map_mul, hCB_rev, hCQ_rev,
      rename_revEdge5_paDvdFaceG, rename_revEdge5_paDvdFaceG,
      rename_revEdge5_paDvdFaceG, rename_revEdge5_paDvdFaceG]
    exact hQ_cross (Fin.rev k₁) (Fin.rev k₂)
  · rintro ⟨Q, hQ⟩
    apply hndvd
    refine ⟨MvPolynomial.rename revEdge5 Q, ?_⟩
    have h := congrArg (MvPolynomial.rename revEdge5) hQ
    rw [map_mul, hCB_rev, hCQ_rev, rename_revEdge5_paDvdFaceG, rename_revEdge5_paDvdFaceG,
      show Fin.rev (0 : Fin 5) = 4 by decide] at h
    exact h

/-- **Killer 4 (`pa_dvd_B2_no_P_red_23`)**: Kills `IsPRedNorm 2 3` by `revPoly` transfer to `IsPRedNorm 0 1`. -/
theorem pa_dvd_B2_no_P_red_23 [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (hL : layerPoly P = 0)
    (G : MvPolynomial (Fin 4) K) (hG : G ≠ 0)
    (hopen : ∀ x : Fin 4 → K, eval x G ≠ 0 →
      ∃ (c lam μ : K) (d : ℕ), c ≠ 0 ∧ lam ≠ 0 ∧ 1 ≤ d ∧
        (topB P (x 0) (x 1) (x 2) =
          MvPolynomial.C ((topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 2})) * b1Poly +
          MvPolynomial.C ((topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 1})) * b2Poly) ∧
        (∃ m : Fin 4, diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)) m ≠ 0) ∧
        (qbPoly4 ((topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 2}))
                 ((topB P (x 0) (x 1) (x 2)).coeff (sqExp4 {0, 1})) =
          MvPolynomial.C (-c) * (X 2 - X 3) * paPoly4 (diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)))) ∧
        (∀ W M, W.card + M.card < 2 → zeroTopCoeff P (x 1) (x 2) (x 3) W M = 0) ∧
        (∀ M : Finset (Fin 4), M.card = 2 → zeroTopCoeff P (x 1) (x 2) (x 3) ∅ M = lam * pairB33 2 3 M) ∧
        IsPRedNorm 2 3 (normCB (zeroTopCoeff P (x 1) (x 2) (x 3)) lam c) ∧
        (∀ W M, W.card + M.card < d →
          zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3) W M = 0) ∧
        (∀ k₁ k₂ : Fin 5,
          paDvdFaceG d (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3)) 2 3 c k₁ *
            paDvdFaceG 2 (zeroTopCoeff P (x 1) (x 2) (x 3)) 2 3 c k₂ =
          paDvdFaceG d (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3)) 2 3 c k₂ *
            paDvdFaceG 2 (zeroTopCoeff P (x 1) (x 2) (x 3)) 2 3 c k₁) ∧
        ¬ (paDvdFaceG 2 (zeroTopCoeff P (x 1) (x 2) (x 3)) 2 3 c 4 ∣
           paDvdFaceG d (zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3)) 2 3 c 4)) :
    False := by
  refine pa_dvd_B2_no_P_red_01 (P := revPoly P) (isMultiAffine_revPoly hMA)
    (crossPoly4_revPoly_eq_zero hcross) (layerPoly_revPoly hL) G hG fun x hxG ↦ ?_
  obtain ⟨c, lam, μ, d, hc, hlam, hd1, hB_span, ha_ne, hfac, hCB_van, hCB33, hPR, hCQ_van, hQ_cross, hndvd⟩ :=
    hopen x hxG
  have hB_eq : topB (revPoly P) (x 0) (x 1) (x 2) = topB P (x 0) (x 1) (x 2) := by
    rw [topB_revPoly, hB_span, map_add, map_mul, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_C,
      b1Poly_rename_rev, b2Poly_rename_rev, ← hB_span]
  have hrevA (m : Fin 4) : diagTaylor1Vec (x 3) (topA (revPoly P) (x 0) (x 1) (x 2)) m =
      diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)) (Fin.rev m) := by
    rw [topA_revPoly, diagTaylor1Vec_rename_rev]
  have hpa_rev : paPoly4 (diagTaylor1Vec (x 3) (topA (revPoly P) (x 0) (x 1) (x 2))) =
      MvPolynomial.rename Fin.rev (paPoly4 (diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)))) := by
    unfold paPoly4; rw [map_sum]
    have hcomp : ∀ m : Fin 4, MvPolynomial.rename Fin.rev
        (MvPolynomial.C (diagTaylor1Vec (x 3) (topA P (x 0) (x 1) (x 2)) m) * X m) =
        MvPolynomial.C (diagTaylor1Vec (x 3) (topA (revPoly P) (x 0) (x 1) (x 2)) (Fin.rev m)) * X (Fin.rev m) := fun m ↦ by
      rw [map_mul, MvPolynomial.rename_C, MvPolynomial.rename_X, hrevA, Fin.rev_rev]
    simp_rw [hcomp]
    symm; exact Fintype.sum_equiv (Equiv.ofBijective Fin.rev Fin.rev_involutive.bijective) _ _ fun _ ↦ rfl
  have hQ_rev : pderiv top4V (revPoly P) - MvPolynomial.C μ * revPoly P = revPoly (pderiv top4V P - MvPolynomial.C μ * P) := by
    rw [pderiv_top4V_revPoly]; unfold revPoly; simp [map_sub, map_mul]
  have hCB_rev : zeroTopCoeff (revPoly P) (x 1) (x 2) (x 3) =
      fun W M ↦ zeroTopCoeff P (x 1) (x 2) (x 3) (W.image revW2) (M.image Fin.rev) := by
    funext W M; exact zeroTopCoeff_revPoly P (x 1) (x 2) (x 3) W M
  have hCQ_rev : zeroTopCoeff (pderiv top4V (revPoly P) - MvPolynomial.C μ * revPoly P) (x 1) (x 2) (x 3) =
      fun W M ↦ zeroTopCoeff (pderiv top4V P - MvPolynomial.C μ * P) (x 1) (x 2) (x 3) (W.image revW2) (M.image Fin.rev) := by
    rw [hQ_rev]; funext W M; exact zeroTopCoeff_revPoly _ (x 1) (x 2) (x 3) W M
  refine ⟨-c, lam, μ, d, neg_ne_zero.mpr hc, hlam, hd1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hB_eq]; exact hB_span
  · obtain ⟨m, hm⟩ := ha_ne; exact ⟨Fin.rev m, by rw [hrevA, Fin.rev_rev]; exact hm⟩
  · rw [hB_eq, hpa_rev]
    have h1 := congrArg (MvPolynomial.rename Fin.rev) hfac
    rw [qbPoly4, map_add, map_mul, map_mul, MvPolynomial.rename_C, MvPolynomial.rename_C,
      b1Poly_rename_rev, b2Poly_rename_rev] at h1
    simp only [map_mul, map_sub, MvPolynomial.rename_C, MvPolynomial.rename_X,
      show Fin.rev (2 : Fin 4) = 1 by decide, show Fin.rev (3 : Fin 4) = 0 by decide] at h1
    rw [qbPoly4, h1]; simp only [map_neg]; ring
  · intro W M hlt
    rw [zeroTopCoeff_revPoly]
    refine hCB_van _ _ ?_
    rw [Finset.card_image_of_injective W (Function.Involutive.injective revW2_invol),
      Finset.card_image_of_injective M Fin.rev_injective]; exact hlt
  · intro M hM
    rw [zeroTopCoeff_revPoly, Finset.image_empty, hCB33 _ (by rw [Finset.card_image_of_injective M Fin.rev_injective]; exact hM)]
    congr 1
    have hMc : M = {0, 1} ∨ M = {0, 2} ∨ M = {0, 3} ∨ M = {1, 2} ∨ M = {1, 3} ∨ M = {2, 3} := by revert M hM; decide
    rcases hMc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [pairB33, remPair]
  · rcases hPR with ⟨⟨h20, _⟩, _⟩ | ⟨_, hN0, hN1, hN2, hN3, hN22⟩
    · exact absurd h20 (by decide)
    · left
      have hnorm_s (s : Fin 6) (m : Fin 4) :
          normCB (zeroTopCoeff (revPoly P) (x 1) (x 2) (x 3)) lam (-c) {s} {m} =
            -normCB (zeroTopCoeff P (x 1) (x 2) (x 3)) lam c {revW2 s} {Fin.rev m} := by
        simp only [normCB, zeroTopCoeff_revPoly, Finset.image_singleton, Finset.card_singleton,
          show (2 : ℕ) - 1 = 1 by decide, pow_one, mul_neg, div_neg]
      refine ⟨⟨rfl, rfl⟩, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s ↦ ?_, fun s t hst ↦ ?_⟩
      · rw [hnorm_s s 2, show Fin.rev (2 : Fin 4) = 1 by decide, hN1 (revW2 s)]
        fin_cases s <;> simp [revW2]
      · rw [hnorm_s s 3, show Fin.rev (3 : Fin 4) = 0 by decide, hN0 (revW2 s)]
        fin_cases s <;> simp [revW2]
      · rw [hnorm_s s 0, show Fin.rev (0 : Fin 4) = 3 by decide, hN3 (revW2 s)]
        fin_cases s <;> simp [revW2]
      · rw [hnorm_s s 1, show Fin.rev (1 : Fin 4) = 2 by decide, hN2 (revW2 s)]
        fin_cases s <;> simp [revW2]
      · simp only [normCB, zeroTopCoeff_revPoly, Finset.image_empty, Finset.card_empty, Nat.sub_zero, neg_sq]
        have hne : revW2 s ≠ revW2 t := fun h ↦ ne_of_lt hst (Function.Involutive.injective revW2_invol h)
        have himg : ({s, t} : Finset (Fin 6)).image revW2 = {revW2 s, revW2 t} := by simp
        rw [himg]
        rcases lt_or_gt_of_ne hne with hlt' | hgt'
        · have h0 := hN22 (revW2 s) (revW2 t) hlt'
          simp only [normCB, Finset.card_empty, Nat.sub_zero] at h0
          rw [h0]; fin_cases s <;> fin_cases t <;> simp [revW2] at hst hlt' ⊢
        · rw [Finset.pair_comm]
          have h0 := hN22 (revW2 t) (revW2 s) hgt'
          simp only [normCB, Finset.card_empty, Nat.sub_zero] at h0
          rw [h0]; fin_cases s <;> fin_cases t <;> simp [revW2] at hst hgt' ⊢
  · intro W M hlt
    rw [hQ_rev, zeroTopCoeff_revPoly]
    refine hCQ_van _ _ ?_
    rw [Finset.card_image_of_injective W (Function.Involutive.injective revW2_invol),
      Finset.card_image_of_injective M Fin.rev_injective]; exact hlt
  · intro k₁ k₂
    apply MvPolynomial.rename_injective revEdge5 (Function.Involutive.injective revEdge5_invol)
    rw [map_mul, map_mul, hCB_rev, hCQ_rev,
      rename_revEdge5_paDvdFaceG, rename_revEdge5_paDvdFaceG,
      rename_revEdge5_paDvdFaceG, rename_revEdge5_paDvdFaceG]
    exact hQ_cross (Fin.rev k₁) (Fin.rev k₂)
  · rintro ⟨Q, hQ⟩
    apply hndvd
    refine ⟨MvPolynomial.rename revEdge5 Q, ?_⟩
    have h := congrArg (MvPolynomial.rename revEdge5) hQ
    rw [map_mul, hCB_rev, hCQ_rev, rename_revEdge5_paDvdFaceG, rename_revEdge5_paDvdFaceG,
      show Fin.rev (0 : Fin 5) = 4 by decide] at h
    exact h

end RevPolyTransfer

end IntegrableSystems.BHCC.GlobalO1LevelIdeal
