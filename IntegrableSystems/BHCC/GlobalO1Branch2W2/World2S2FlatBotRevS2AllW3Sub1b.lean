module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2AllW3Sub1a

/-!
# World II, Subcase S2, `DoublePoleVanish` Case 1b: Multiaffine `Γ`-Semi-Invariant Classification & 3-Line `Dr` Kills (`World2S2FlatBotRevS2AllW3Sub1b`)

Proves the pure-algebraic core of Case 1b (`W3_only`, `∀ q, g q ≠ 0`, `∑ q, g q ≠ 0`):
1. **All six `W₃ × W₃` Hessian entries vanish (`pderiv_w3_w3_eq_zero_of_multiaffine_gamma`):**
   if `P : MvPolynomial (Fin 10) K` is multiaffine and `aeval (T10Poly g i j) P` is multiaffine
   for all `i, j : Fin 5`, then `pderiv (6 + q) (pderiv (6 + q') P) = 0` for all `q < q' : Fin 4`
   (ZERO exceptions for all `g : Fin 4 → K` with `∀ q, g q ≠ 0`).
2. **Matching Pigeonhole (`totalDegree ≤ 2`):**
   setting `Q := aeval (A10Poly g 0) P`, every `aeval (A10Poly g i) P = C (c i) * Q` (`c i ≠ 0`)
   forces `Q` to be multiaffine AND `pderiv a (pderiv b Q) = 0` for EVERY pair of adjacent edges
   `a, b : Fin 10` in `K_5`. Hence every monomial of `Q` is a matching in `K_5`, which by
   pigeonhole on 5 vertices has size `≤ 2`.
3. **Complete Multiaffine `Γ`-Semi-Invariant Classification (`multiaffine_gamma_semiInv_classify`):**
   Every nonzero homogeneous multiaffine `P : MvPolynomial (Fin 10) K` of degree `d` satisfying
   `∀ i, aeval (A10Poly g i) P = C (c i) * aeval (A10Poly g 0) P` (`c i ≠ 0`, `∀ q, g q ≠ 0`,
   `g 0 + g 1 + g 2 + g 3 ≠ 0`) is one of:
   - `d = 0`: `P = C α` (`α ≠ 0`),
   - `d = 1`: `P = C α * P1Poly g` (`α ≠ 0`),
   - `d = 2`: `g 0 = g 1 ∧ g 1 = g 2 ∧ g 2 = g 3 ∧ P = C α * P2Poly (g 0)` (`α ≠ 0`).
4. **Universal `Dr` Kills (`false_of_dr_P1`, `false_of_dr_P2`, `false_of_dr_P2_P1`):**
   for ANY nonzero `Dr : MvPolynomial (Vertex 4) K` vanishing on `W₁ = W₂ = 0` (even mixed
   `(W₁ ∪ W₂) × W₃`!), the order-`(k + a + r - 1)` `Dr`-identities for `P_1`, `P_2`, and `P_2 / P_1`
   each yield `False` via one unified specialization!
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
open IntegrableSystems.BHCC.GlobalO1LevelIdeal

variable {K : Type*} [Field K]

/-! ### 1. Polynomial Maps `A10Poly`, `A10InvPoly`, `T10Poly`, `P1Poly`, `P2Poly` -/

/-- Linear polynomial substitution corresponding to a linear map `M : (Fin 10 → K) → (Fin 10 → K)`. -/
def linPoly10 (M : (Fin 10 → K) → (Fin 10 → K)) : Fin 10 → MvPolynomial (Fin 10) K :=
  fun a ↦ ∑ k : Fin 10, C (M (e10 k) a) * X k

/-- Polynomial map `A_i : K[W₂ ∪ W₃] → K[V5_w3]`. -/
def A10Poly (g : Fin 4 → K) (i : Fin 5) : Fin 10 → MvPolynomial (Fin 10) K :=
  linPoly10 (A10Mat g i)

/-- Polynomial map `A_i⁻¹ : K[V5_w3] → K[W₂ ∪ W₃]`. -/
def A10InvPoly (g : Fin 4 → K) (i : Fin 5) : Fin 10 → MvPolynomial (Fin 10) K :=
  linPoly10 (A10MatInv g i)

/-- Polynomial map `T_{i,j} = A_i A_j⁻¹ : K[W₂ ∪ W₃] → K[W₂ ∪ W₃]`. -/
def T10Poly (g : Fin 4 → K) (i j : Fin 5) : Fin 10 → MvPolynomial (Fin 10) K :=
  linPoly10 (T10 g i j)

/-- Unique degree-1 multiaffine `Γ`-invariant `P_1(w) = ∑ k, uCov10 g k * w_k`. -/
def P1Poly (g : Fin 4 → K) : MvPolynomial (Fin 10) K :=
  ∑ k : Fin 10, C (uCov10 g k) * X k

/-- Unique degree-2 multiaffine `Γ`-invariant at `g 0 = g 1 = g 2 = g 3 = g₀`. -/
def P2Poly (g₀ : K) : MvPolynomial (Fin 10) K :=
  C (g₀ ^ 2) * (
    C 2 * X 0 * X 1 + C 2 * X 0 * X 2 + C 2 * X 0 * X 3 + C 2 * X 0 * X 4 + C 3 * X 0 * X 5 +
    C 2 * X 1 * X 2 + C 2 * X 1 * X 3 + C 3 * X 1 * X 4 + C 2 * X 1 * X 5 +
    C 3 * X 2 * X 3 + C 2 * X 2 * X 4 + C 2 * X 2 * X 5 +
    C 2 * X 3 * X 4 + C 2 * X 3 * X 5 + C 2 * X 4 * X 5) -
  C g₀ * (
    X 0 * X 8 + X 0 * X 9 + X 1 * X 7 + X 1 * X 9 + X 2 * X 7 + X 2 * X 8 +
    X 3 * X 6 + X 3 * X 9 + X 4 * X 6 + X 4 * X 8 + X 5 * X 6 + X 5 * X 7)

private theorem eval_aeval_s1b {σ τ : Type*} (f : σ → MvPolynomial τ K)
    (P : MvPolynomial σ K) (x : τ → K) :
    eval x (aeval f P) = eval (fun a ↦ eval x (f a)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v ih => simp only [map_mul, aeval_X, eval_X, ih]

private theorem A10Mat_lin (g : Fin 4 → K) (i : Fin 5) (x : Fin 10 → K) (a : Fin 10) :
    ∑ k : Fin 10, A10Mat g i (e10 k) a * x k = A10Mat g i x a := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  fin_cases i <;> fin_cases a <;> dsimp [A10Mat, e10] <;> ring

private theorem A10MatInv_lin (g : Fin 4 → K) (i : Fin 5) (w : Fin 10 → K) (a : Fin 10) :
    ∑ k : Fin 10, A10MatInv g i (e10 k) a * w k = A10MatInv g i w a := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  fin_cases i <;> fin_cases a <;> dsimp [A10MatInv, e10] <;> ring

private theorem T10_lin (g : Fin 4 → K) (i j : Fin 5) (w : Fin 10 → K) (a : Fin 10) :
    ∑ k : Fin 10, T10 g i j (e10 k) a * w k = T10 g i j w a := by
  have h1 : ∀ k : Fin 10, T10 g i j (e10 k) a * w k =
      ∑ r : Fin 10, A10Mat g i (e10 r) a * (A10MatInv g j (e10 k) r * w k) := by
    intro k
    unfold T10
    rw [← A10Mat_lin g i (A10MatInv g j (e10 k)) a, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ r : Fin 10,
      ∑ k : Fin 10, A10Mat g i (e10 r) a * (A10MatInv g j (e10 k) r * w k) =
        A10Mat g i (e10 r) a * A10MatInv g j w r := by
    intro r
    rw [← Finset.mul_sum, A10MatInv_lin g j w r]
  simp_rw [h2]
  exact A10Mat_lin g i (A10MatInv g j w) a

theorem eval_aeval_A10Poly (g : Fin 4 → K) (i : Fin 5) (P : MvPolynomial (Fin 10) K)
    (x : Fin 10 → K) :
    eval x (aeval (A10Poly g i) P) = eval (A10Mat g i x) P := by
  rw [eval_aeval_s1b]
  exact congrArg (fun f ↦ eval f P) (funext fun a ↦ by
    simp only [A10Poly, linPoly10, map_sum, map_mul, eval_C, eval_X, A10Mat_lin])

theorem eval_aeval_A10InvPoly (g : Fin 4 → K) (i : Fin 5) (Q : MvPolynomial (Fin 10) K)
    (w : Fin 10 → K) :
    eval w (aeval (A10InvPoly g i) Q) = eval (A10MatInv g i w) Q := by
  rw [eval_aeval_s1b]
  exact congrArg (fun f ↦ eval f Q) (funext fun a ↦ by
    simp only [A10InvPoly, linPoly10, map_sum, map_mul, eval_C, eval_X, A10MatInv_lin])

theorem eval_aeval_T10Poly (g : Fin 4 → K) (i j : Fin 5) (P : MvPolynomial (Fin 10) K)
    (w : Fin 10 → K) :
    eval w (aeval (T10Poly g i j) P) = eval (T10 g i j w) P := by
  rw [eval_aeval_s1b]
  exact congrArg (fun f ↦ eval f P) (funext fun a ↦ by
    simp only [T10Poly, linPoly10, map_sum, map_mul, eval_C, eval_X, T10_lin])

theorem aeval_A10InvPoly_A10Poly [Infinite K] {g : Fin 4 → K} (hg : ∀ q : Fin 4, g q ≠ 0)
    (i : Fin 5) (P : MvPolynomial (Fin 10) K) :
    aeval (A10InvPoly g i) (aeval (A10Poly g i) P) = P := by
  refine MvPolynomial.funext fun w ↦ ?_
  rw [eval_aeval_A10InvPoly, eval_aeval_A10Poly, A10Mat_A10MatInv hg i]

theorem aeval_A10Poly_A10InvPoly [Infinite K] {g : Fin 4 → K} (hg : ∀ q : Fin 4, g q ≠ 0)
    (i : Fin 5) (Q : MvPolynomial (Fin 10) K) :
    aeval (A10Poly g i) (aeval (A10InvPoly g i) Q) = Q := by
  refine MvPolynomial.funext fun x ↦ ?_
  rw [eval_aeval_A10Poly, eval_aeval_A10InvPoly, A10MatInv_A10Mat hg i]

theorem aeval_T10Poly_eq_comp [Infinite K] (g : Fin 4 → K) (i j : Fin 5)
    (P : MvPolynomial (Fin 10) K) :
    aeval (T10Poly g i j) P = aeval (A10InvPoly g j) (aeval (A10Poly g i) P) := by
  refine MvPolynomial.funext fun w ↦ ?_
  rw [eval_aeval_T10Poly, eval_aeval_A10InvPoly, eval_aeval_A10Poly]; rfl

theorem aeval_T10Poly_inv [Infinite K] {g : Fin 4 → K} (hg : ∀ q : Fin 4, g q ≠ 0)
    (i j : Fin 5) (P : MvPolynomial (Fin 10) K) :
    aeval (T10Poly g j i) (aeval (T10Poly g i j) P) = P := by
  refine MvPolynomial.funext fun w ↦ ?_
  rw [eval_aeval_T10Poly, eval_aeval_T10Poly]
  unfold T10
  rw [A10MatInv_A10Mat hg j, A10Mat_A10MatInv hg i]

/-! ### 2. Chain Rule & Vanishing of All Six `W₃ × W₃` Hessian Entries -/

theorem pderiv_aeval_linPoly10 (M : (Fin 10 → K) → (Fin 10 → K))
    (P : MvPolynomial (Fin 10) K) (k : Fin 10) :
    pderiv k (aeval (linPoly10 M) P) =
      ∑ a : Fin 10, C (M (e10 k) a) * aeval (linPoly10 M) (pderiv a P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p b ih =>
    simp only [map_mul, aeval_X, Derivation.leibniz, ih, pderiv_X, smul_eq_mul, map_add]
    have hpd_lin : pderiv k (linPoly10 M b) = C (M (e10 k) b) := by
      unfold linPoly10
      rw [map_sum, Finset.sum_eq_single k]
      · simp [Derivation.leibniz, pderiv_X]
      · intro r _ hrk
        simp [Derivation.leibniz, pderiv_X,
          Pi.single_eq_of_ne (M := fun _ : Fin 10 ↦ MvPolynomial (Fin 10) K) hrk]
      · intro h; exact absurd (Finset.mem_univ k) h
    rw [hpd_lin]
    have hsum_eq :
        ∑ a : Fin 10, C (M (e10 k) a) *
          (aeval (linPoly10 M) p *
            aeval (linPoly10 M) (Pi.single (M := fun _ : Fin 10 ↦ MvPolynomial (Fin 10) K) a 1 b) +
           linPoly10 M b * aeval (linPoly10 M) (pderiv a p)) =
        ∑ a : Fin 10, ((if a = b then C (M (e10 k) b) * aeval (linPoly10 M) p else 0) +
          linPoly10 M b * (C (M (e10 k) a) * aeval (linPoly10 M) (pderiv a p))) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hab : a = b
      · subst hab; simp; ring
      · simp [hab]; ring
    rw [hsum_eq, Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ b),
      ← Finset.mul_sum]
    ring

theorem pderiv_pderiv_self_eq_zero_of_deg_le_one {σ : Type*} [DecidableEq σ]
    {P : MvPolynomial σ K} {a : σ} (hdeg : P.degreeOf a ≤ 1) :
    pderiv a (pderiv a P) = 0 := by
  ext s
  rw [coeff_pderiv, coeff_pderiv]
  change _ = 0
  by_cases hmem : s + Finsupp.single a 1 + Finsupp.single a 1 ∈ P.support
  · have hle := monomial_le_degreeOf a hmem
    simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
    omega
  · rw [notMem_support_iff.mp hmem, zero_mul, zero_mul]

theorem pderiv_comm_s1b {σ : Type*} [DecidableEq σ] (a b : σ) (P : MvPolynomial σ K) :
    pderiv a (pderiv b P) = pderiv b (pderiv a P) := by
  ext s
  rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv]
  have hadd : s + Finsupp.single a 1 + Finsupp.single b 1 =
      s + Finsupp.single b 1 + Finsupp.single a 1 := by abel
  rw [hadd]
  by_cases hab : a = b
  · subst hab; ring
  · simp [Finsupp.single_eq_of_ne hab, Finsupp.single_eq_of_ne (Ne.symm hab)]; ring

theorem hessian_T10_eq_zero [CharZero K] {g : Fin 4 → K} (hg : ∀ q : Fin 4, g q ≠ 0)
    {P : MvPolynomial (Fin 10) K}
    (hTMA : ∀ i j : Fin 5, ∀ k : Fin 10, (aeval (T10Poly g i j) P).degreeOf k ≤ 1)
    (i j : Fin 5) (k : Fin 10) :
    ∑ a : Fin 10, ∑ b : Fin 10,
      C (T10 g i j (e10 k) a * T10 g i j (e10 k) b) *
        pderiv a (pderiv b P) = 0 := by
  have h2 : pderiv k (pderiv k (aeval (T10Poly g i j) P)) = 0 :=
    pderiv_pderiv_self_eq_zero_of_deg_le_one (hTMA i j k)
  rw [T10Poly, pderiv_aeval_linPoly10, map_sum] at h2
  have hterm (a : Fin 10) :
      pderiv k (C (T10 g i j (e10 k) a) * aeval (linPoly10 (T10 g i j)) (pderiv a P)) =
      ∑ b : Fin 10, C (T10 g i j (e10 k) a * T10 g i j (e10 k) b) *
        aeval (T10Poly g i j) (pderiv b (pderiv a P)) := by
    rw [Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
      pderiv_aeval_linPoly10, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [T10Poly, map_mul]; ring
  simp_rw [hterm] at h2
  have hpull := congrArg (aeval (T10Poly g j i)) h2
  rw [map_zero, map_sum] at hpull
  have hpull_eq :
      ∑ a : Fin 10, ∑ b : Fin 10,
        C (T10 g i j (e10 k) a * T10 g i j (e10 k) b) * pderiv b (pderiv a P) = 0 := by
    refine Eq.trans ?_ hpull
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [map_mul (aeval (T10Poly g j i)), aeval_C, MvPolynomial.algebraMap_eq,
      aeval_T10Poly_inv hg i j]
  have hpull_comm :
      ∑ a : Fin 10, ∑ b : Fin 10,
        C (T10 g i j (e10 k) a * T10 g i j (e10 k) b) * pderiv a (pderiv b P) =
      ∑ a : Fin 10, ∑ b : Fin 10,
        C (T10 g i j (e10 k) a * T10 g i j (e10 k) b) * pderiv b (pderiv a P) :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [pderiv_comm_s1b a b]
  exact hpull_comm.trans hpull_eq

set_option maxHeartbeats 800000 in
/-- **All Six `W₃ × W₃` Hessian Entries Vanish Unconditionally** for every `g : Fin 4 → K`
with `∀ q, g q ≠ 0`! -/
theorem pderiv_w3_w3_eq_zero_of_multiaffine_gamma [CharZero K] {g : Fin 4 → K}
    (hg : ∀ q : Fin 4, g q ≠ 0) {P : MvPolynomial (Fin 10) K}
    (hMA : ∀ a : Fin 10, P.degreeOf a ≤ 1)
    (hTMA : ∀ i j : Fin 5, ∀ k : Fin 10, (aeval (T10Poly g i j) P).degreeOf k ≤ 1) :
    pderiv 6 (pderiv 7 P) = 0 ∧ pderiv 6 (pderiv 8 P) = 0 ∧ pderiv 6 (pderiv 9 P) = 0 ∧
    pderiv 7 (pderiv 8 P) = 0 ∧ pderiv 7 (pderiv 9 P) = 0 ∧ pderiv 8 (pderiv 9 P) = 0 := by
  have h0 := hg 0; have h1 := hg 1; have h2 := hg 2; have h3 := hg 3
  have hdiag (a : Fin 10) : pderiv a (pderiv a P) = 0 :=
    pderiv_pderiv_self_eq_zero_of_deg_le_one (hMA a)
  have htwo : (2 : K) ≠ 0 := two_ne_zero
  have hcancel {c : K} (hc : c ≠ 0) {F : MvPolynomial (Fin 10) K} (h : C c * F = 0) : F = 0 := by
    have := congrArg (fun p ↦ C c⁻¹ * p) h
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul, mul_zero] at this
    exact this
  have heq_of (i j : Fin 5) (k : Fin 10) := hessian_T10_eq_zero hg hTMA i j k
  have h3term (i j : Fin 5) (k a b d : Fin 10) (cab cad cbd : K)
      (hsupp : ∀ r : Fin 10, T10 g i j (e10 k) r ≠ 0 → r = a ∨ r = b ∨ r = d)
      (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
      (h1 : T10 g i j (e10 k) a * T10 g i j (e10 k) b = cab)
      (h2 : T10 g i j (e10 k) a * T10 g i j (e10 k) d = cad)
      (h3 : T10 g i j (e10 k) b * T10 g i j (e10 k) d = cbd) :
      C cab * pderiv a (pderiv b P) + C cad * pderiv a (pderiv d P) +
        C cbd * pderiv b (pderiv d P) = 0 := by
    have hsum := heq_of i j k
    have hsub : ∀ r : Fin 10, r ∉ ({a, b, d} : Finset (Fin 10)) →
        T10 g i j (e10 k) r = 0 := fun r hr ↦ by
      by_contra hne
      rcases hsupp r hne with rfl | rfl | rfl <;> exact hr (by simp)
    have houter : ∑ r : Fin 10, ∑ s : Fin 10,
        C (T10 g i j (e10 k) r * T10 g i j (e10 k) s) * pderiv r (pderiv s P) =
        ∑ r ∈ ({a, b, d} : Finset (Fin 10)), ∑ s ∈ ({a, b, d} : Finset (Fin 10)),
          C (T10 g i j (e10 k) r * T10 g i j (e10 k) s) * pderiv r (pderiv s P) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({a, b, d} : Finset (Fin 10)))
        (fun r _ hr ↦ Finset.sum_eq_zero fun s _ ↦ by rw [hsub r hr, zero_mul, map_zero, zero_mul])]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      exact (Finset.sum_subset (Finset.subset_univ _)
        (fun s _ hs ↦ by rw [hsub s hs, mul_zero, map_zero, zero_mul])).symm
    rw [houter] at hsum
    have habd : a ∉ ({b, d} : Finset (Fin 10)) := by simp [hab, had]
    have hbd' : b ∉ ({d} : Finset (Fin 10)) := by simp [hbd]
    simp only [Finset.sum_insert habd, Finset.sum_insert hbd',
      Finset.sum_singleton, hdiag, mul_zero, zero_add, add_zero] at hsum
    rw [pderiv_comm_s1b b a P, pderiv_comm_s1b d a P, pderiv_comm_s1b d b P,
      mul_comm (T10 g i j (e10 k) b) (T10 g i j (e10 k) a),
      mul_comm (T10 g i j (e10 k) d) (T10 g i j (e10 k) a),
      mul_comm (T10 g i j (e10 k) d) (T10 g i j (e10 k) b), h1, h2, h3] at hsum
    refine hcancel htwo ?_
    rw [← hsum, map_ofNat]; ring
  have h1term (i j : Fin 5) (k a b : Fin 10) (cab : K) (hcab : cab ≠ 0)
      (hsupp : ∀ r : Fin 10, T10 g i j (e10 k) r ≠ 0 → r = a ∨ r = b)
      (hab : a ≠ b)
      (h1 : T10 g i j (e10 k) a * T10 g i j (e10 k) b = cab) :
      pderiv a (pderiv b P) = 0 := by
    have hsum := heq_of i j k
    have hsub : ∀ r : Fin 10, r ∉ ({a, b} : Finset (Fin 10)) →
        T10 g i j (e10 k) r = 0 := fun r hr ↦ by
      by_contra hne
      rcases hsupp r hne with rfl | rfl <;> exact hr (by simp)
    have houter : ∑ r : Fin 10, ∑ s : Fin 10,
        C (T10 g i j (e10 k) r * T10 g i j (e10 k) s) * pderiv r (pderiv s P) =
        ∑ r ∈ ({a, b} : Finset (Fin 10)), ∑ s ∈ ({a, b} : Finset (Fin 10)),
          C (T10 g i j (e10 k) r * T10 g i j (e10 k) s) * pderiv r (pderiv s P) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin 10)))
        (fun r _ hr ↦ Finset.sum_eq_zero fun s _ ↦ by rw [hsub r hr, zero_mul, map_zero, zero_mul])]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      exact (Finset.sum_subset (Finset.subset_univ _)
        (fun s _ hs ↦ by rw [hsub s hs, mul_zero, map_zero, zero_mul])).symm
    rw [houter] at hsum
    rw [Finset.sum_pair hab] at hsum
    simp only [Finset.sum_pair hab, hdiag, mul_zero, zero_add, add_zero] at hsum
    rw [pderiv_comm_s1b b a P,
      mul_comm (T10 g i j (e10 k) b) (T10 g i j (e10 k) a), h1] at hsum
    refine hcancel (mul_ne_zero htwo hcab) ?_
    rw [map_mul, map_ofNat]; linear_combination hsum
  -- 1. `(6, 7)`
  have h67 : pderiv 6 (pderiv 7 P) = 0 := by
    have e1 := h3term 0 1 7 0 6 7 (1 / g 1) (1 / g 1) 1
      (fun r hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (exfalso; apply hr; ring))
      (by decide) (by decide) (by decide)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
    have e2 := h3term 2 0 6 0 6 7 (1 / g 0) (1 / g 0) 1
      (fun r hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (exfalso; apply hr; ring))
      (by decide) (by decide) (by decide)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
    by_cases h01 : g 0 = g 1
    · have h06 : pderiv 0 (pderiv 6 P) = 0 :=
        h1term 0 1 0 0 6 (g 0 * (g 0 + g 1) / g 1)
          (by rw [h01]; exact div_ne_zero (mul_ne_zero h1 (by rw [← two_mul]; exact mul_ne_zero htwo h1)) h1)
          (fun r hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; apply hr; field_simp; try ring)) (by decide)
          (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      have h07 : pderiv 0 (pderiv 7 P) = 0 :=
        h1term 0 2 0 0 7 (g 0 ^ 2 * (g 0 + g 1) / g 1 ^ 2)
          (by rw [h01]; exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 h1) (by rw [← two_mul]; exact mul_ne_zero htwo h1)) (pow_ne_zero 2 h1))
          (fun r hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; apply hr; field_simp; try ring)) (by decide)
          (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      simp only [h06, h07, mul_zero, zero_add, map_one, one_mul] at e1
      exact e1
    · refine hcancel (sub_ne_zero.mpr (Ne.symm h01)) ?_
      have s1 := congrArg (fun p ↦ C (g 1) * p) e1
      have s2 := congrArg (fun p ↦ C (g 0) * p) e2
      simp only [mul_add, ← mul_assoc, ← map_mul, mul_zero, mul_one] at s1 s2
      rw [show g 1 * (1 / g 1) = 1 by field_simp, map_one, one_mul] at s1
      rw [show g 0 * (1 / g 0) = 1 by field_simp, map_one, one_mul] at s2
      rw [map_sub]; linear_combination s1 - s2
  -- 2. `(7, 8)`
  have h78 : pderiv 7 (pderiv 8 P) = 0 := by
    have e1 := h3term 0 2 8 3 7 8 (1 / g 2) (1 / g 2) 1
      (fun r hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (exfalso; apply hr; ring))
      (by decide) (by decide) (by decide)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
    have e2 := h3term 3 1 7 3 7 8 (1 / g 1) (1 / g 1) 1
      (fun r hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (exfalso; apply hr; ring))
      (by decide) (by decide) (by decide)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
    by_cases h12 : g 1 = g 2
    · have h37 : pderiv 3 (pderiv 7 P) = 0 :=
        h1term 0 2 1 3 7 (g 0 ^ 2 * (g 1 + g 2) / (g 1 * g 2))
          (by rw [h12]; exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 h0) (by rw [← two_mul]; exact mul_ne_zero htwo h2)) (mul_ne_zero h2 h2))
          (fun r hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; apply hr; field_simp; try ring)) (by decide)
          (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      have h38 : pderiv 3 (pderiv 8 P) = 0 :=
        h1term 0 3 1 3 8 (g 0 ^ 2 * (g 1 + g 2) / g 2 ^ 2)
          (by rw [h12]; exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 h0) (by rw [← two_mul]; exact mul_ne_zero htwo h2)) (pow_ne_zero 2 h2))
          (fun r hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; apply hr; field_simp; try ring)) (by decide)
          (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      simp only [h37, h38, mul_zero, zero_add, map_one, one_mul] at e1
      exact e1
    · refine hcancel (sub_ne_zero.mpr (Ne.symm h12)) ?_
      have s1 := congrArg (fun p ↦ C (g 2) * p) e1
      have s2 := congrArg (fun p ↦ C (g 1) * p) e2
      simp only [mul_add, ← mul_assoc, ← map_mul, mul_zero, mul_one] at s1 s2
      rw [show g 2 * (1 / g 2) = 1 by field_simp, map_one, one_mul] at s1
      rw [show g 1 * (1 / g 1) = 1 by field_simp, map_one, one_mul] at s2
      rw [map_sub]; linear_combination s1 - s2
  -- 3. `(8, 9)`
  have h89 : pderiv 8 (pderiv 9 P) = 0 := by
    have e1 := h3term 0 3 9 5 8 9 (1 / g 3) (1 / g 3) 1
      (fun r hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (exfalso; apply hr; ring))
      (by decide) (by decide) (by decide)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
    have e2 := h3term 4 2 8 5 8 9 (1 / g 2) (1 / g 2) 1
      (fun r hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (exfalso; apply hr; ring))
      (by decide) (by decide) (by decide)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
    by_cases h23 : g 2 = g 3
    · have h58 : pderiv 5 (pderiv 8 P) = 0 :=
        h1term 0 3 2 5 8 (g 0 ^ 2 * (g 2 + g 3) / (g 2 * g 3))
          (by rw [h23]; exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 h0) (by rw [← two_mul]; exact mul_ne_zero htwo h3)) (mul_ne_zero h3 h3))
          (fun r hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; apply hr; field_simp; try ring)) (by decide)
          (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      have h59 : pderiv 5 (pderiv 9 P) = 0 :=
        h1term 0 4 2 5 9 (g 0 ^ 2 * (g 2 + g 3) / g 3 ^ 2)
          (by rw [h23]; exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 h0) (by rw [← two_mul]; exact mul_ne_zero htwo h3)) (pow_ne_zero 2 h3))
          (fun r hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; apply hr; field_simp; try ring)) (by decide)
          (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      simp only [h58, h59, mul_zero, zero_add, map_one, one_mul] at e1
      exact e1
    · refine hcancel (sub_ne_zero.mpr (Ne.symm h23)) ?_
      have s1 := congrArg (fun p ↦ C (g 3) * p) e1
      have s2 := congrArg (fun p ↦ C (g 2) * p) e2
      simp only [mul_add, ← mul_assoc, ← map_mul, mul_zero, mul_one] at s1 s2
      rw [show g 3 * (1 / g 3) = 1 by field_simp, map_one, one_mul] at s1
      rw [show g 2 * (1 / g 2) = 1 by field_simp, map_one, one_mul] at s2
      rw [map_sub]; linear_combination s1 - s2
  -- 4. `(6, 8)`
  have h68 : pderiv 6 (pderiv 8 P) = 0 := by
    have e1 := h3term 0 1 8 1 6 8 (g 2 / g 1 ^ 2) (1 / g 1) (g 2 / g 1)
      (fun r hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (exfalso; apply hr; ring))
      (by decide) (by decide) (by decide)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
    have e2 := h3term 1 0 8 1 6 8 (g 2 / g 0 ^ 2) (1 / g 0) (g 2 / g 0)
      (fun r hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (exfalso; apply hr; ring))
      (by decide) (by decide) (by decide)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
    have e3 := h3term 3 0 7 1 6 8 (g 1 / g 0 ^ 2) (1 / g 0) (g 1 / g 0)
      (fun r hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (exfalso; apply hr; ring))
      (by decide) (by decide) (by decide)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
    by_cases h01 : g 0 = g 1
    · have h16 : pderiv 1 (pderiv 6 P) = 0 :=
        h1term 0 1 1 1 6 (g 0 * g 2 * (g 0 + g 1) / g 1 ^ 2)
          (by rw [h01]; exact div_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) (by rw [← two_mul]; exact mul_ne_zero htwo h1)) (pow_ne_zero 2 h1))
          (fun r hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; apply hr; field_simp; try ring)) (by decide)
          (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      have h18 : pderiv 1 (pderiv 8 P) = 0 :=
        h1term 0 3 0 1 8 (g 0 ^ 2 * (g 0 + g 1) / g 2 ^ 2)
          (by rw [h01]; exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 h1) (by rw [← two_mul]; exact mul_ne_zero htwo h1)) (pow_ne_zero 2 h2))
          (fun r hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; apply hr; field_simp; try ring)) (by decide)
          (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      simp only [h16, h18, mul_zero, zero_add] at e1
      exact hcancel (div_ne_zero h2 h1) e1
    · by_cases h12 : g 1 = g 2
      · have h16 : pderiv 1 (pderiv 6 P) = 0 :=
          h1term 2 0 3 1 6 (g 2 ^ 2 * (g 1 + g 2) / g 0 ^ 2)
            (by rw [h12]; exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 h2) (by rw [← two_mul]; exact mul_ne_zero htwo h2)) (pow_ne_zero 2 h0))
            (fun r hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; apply hr; field_simp; try ring)) (by decide)
            (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
        have h18 : pderiv 1 (pderiv 8 P) = 0 :=
          h1term 2 3 1 1 8 (g 0 * g 1 * (g 1 + g 2) / g 2 ^ 2)
            (by rw [h12]; exact div_ne_zero (mul_ne_zero (mul_ne_zero h0 h2) (by rw [← two_mul]; exact mul_ne_zero htwo h2)) (pow_ne_zero 2 h2))
            (fun r hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; apply hr; field_simp; try ring)) (by decide)
            (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
        simp only [h16, h18, mul_zero, zero_add] at e1
        exact hcancel (div_ne_zero h2 h1) e1
      · have f1 : C (g 2) * pderiv 1 (pderiv 6 P) + C (g 1) * pderiv 1 (pderiv 8 P) +
            C (g 1 * g 2) * pderiv 6 (pderiv 8 P) = 0 := by
          have s := congrArg (fun p ↦ C (g 1 ^ 2) * p) e1
          simp only [mul_add, ← mul_assoc, ← map_mul, mul_zero] at s
          rw [show g 1 ^ 2 * (g 2 / g 1 ^ 2) = g 2 by field_simp,
            show g 1 ^ 2 * (1 / g 1) = g 1 by field_simp,
            show g 1 ^ 2 * (g 2 / g 1) = g 1 * g 2 by field_simp] at s
          exact s
        have f2 : C (g 2) * pderiv 1 (pderiv 6 P) + C (g 0) * pderiv 1 (pderiv 8 P) +
            C (g 0 * g 2) * pderiv 6 (pderiv 8 P) = 0 := by
          have s := congrArg (fun p ↦ C (g 0 ^ 2) * p) e2
          simp only [mul_add, ← mul_assoc, ← map_mul, mul_zero] at s
          rw [show g 0 ^ 2 * (g 2 / g 0 ^ 2) = g 2 by field_simp,
            show g 0 ^ 2 * (1 / g 0) = g 0 by field_simp,
            show g 0 ^ 2 * (g 2 / g 0) = g 0 * g 2 by field_simp] at s
          exact s
        have f3 : C (g 1) * pderiv 1 (pderiv 6 P) + C (g 0) * pderiv 1 (pderiv 8 P) +
            C (g 0 * g 1) * pderiv 6 (pderiv 8 P) = 0 := by
          have s := congrArg (fun p ↦ C (g 0 ^ 2) * p) e3
          simp only [mul_add, ← mul_assoc, ← map_mul, mul_zero] at s
          rw [show g 0 ^ 2 * (g 1 / g 0 ^ 2) = g 1 by field_simp,
            show g 0 ^ 2 * (1 / g 0) = g 0 by field_simp,
            show g 0 ^ 2 * (g 1 / g 0) = g 0 * g 1 by field_simp] at s
          exact s
        have h18_eq : pderiv 1 (pderiv 8 P) = -C (g 2) * pderiv 6 (pderiv 8 P) := by
          have hd : C (g 1 - g 0) * (pderiv 1 (pderiv 8 P) + C (g 2) * pderiv 6 (pderiv 8 P)) = 0 := by
            rw [map_sub]; rw [map_mul] at f1 f2; linear_combination f1 - f2
          linear_combination hcancel (sub_ne_zero.mpr (Ne.symm h01)) hd
        have h16_eq : pderiv 1 (pderiv 6 P) = -C (g 0) * pderiv 6 (pderiv 8 P) := by
          have hd : C (g 2 - g 1) * (pderiv 1 (pderiv 6 P) + C (g 0) * pderiv 6 (pderiv 8 P)) = 0 := by
            rw [map_sub]; rw [map_mul] at f2 f3; linear_combination f2 - f3
          linear_combination hcancel (sub_ne_zero.mpr (Ne.symm h12)) hd
        rw [h16_eq, h18_eq] at f1
        refine hcancel (neg_ne_zero.mpr (mul_ne_zero h0 h2)) ?_
        rw [map_neg, map_mul]; rw [map_mul] at f1; linear_combination f1
  -- 5. `(7, 9)`
  have h79 : pderiv 7 (pderiv 9 P) = 0 := by
    have e1 := h3term 0 2 9 4 7 9 (g 3 / g 2 ^ 2) (1 / g 2) (g 3 / g 2)
      (fun r hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (exfalso; apply hr; ring))
      (by decide) (by decide) (by decide)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
    have e2 := h3term 2 1 9 4 7 9 (g 3 / g 1 ^ 2) (1 / g 1) (g 3 / g 1)
      (fun r hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (exfalso; apply hr; ring))
      (by decide) (by decide) (by decide)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
    have e3 := h3term 4 1 8 4 7 9 (g 2 / g 1 ^ 2) (1 / g 1) (g 2 / g 1)
      (fun r hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (exfalso; apply hr; ring))
      (by decide) (by decide) (by decide)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
    by_cases h12 : g 1 = g 2
    · have h47 : pderiv 4 (pderiv 7 P) = 0 :=
        h1term 0 2 2 4 7 (g 0 ^ 2 * g 3 * (g 1 + g 2) / (g 1 * g 2 ^ 2))
          (by rw [h12]; exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h0) h3) (by rw [← two_mul]; exact mul_ne_zero htwo h2)) (mul_ne_zero h2 (pow_ne_zero 2 h2)))
          (fun r hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; apply hr; field_simp; try ring)) (by decide)
          (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      have h49 : pderiv 4 (pderiv 9 P) = 0 :=
        h1term 0 4 1 4 9 (g 0 ^ 2 * (g 1 + g 2) / g 3 ^ 2)
          (by rw [h12]; exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 h0) (by rw [← two_mul]; exact mul_ne_zero htwo h2)) (pow_ne_zero 2 h3))
          (fun r hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; apply hr; field_simp; try ring)) (by decide)
          (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      simp only [h47, h49, mul_zero, zero_add] at e1
      exact hcancel (div_ne_zero h3 h2) e1
    · by_cases h23 : g 2 = g 3
      · have h47 : pderiv 4 (pderiv 7 P) = 0 :=
          h1term 3 1 5 4 7 (g 3 ^ 2 * (g 2 + g 3) / g 1 ^ 2)
            (by rw [h23]; exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 h3) (by rw [← two_mul]; exact mul_ne_zero htwo h3)) (pow_ne_zero 2 h1))
            (fun r hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; apply hr; field_simp; try ring)) (by decide)
            (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
        have h49 : pderiv 4 (pderiv 9 P) = 0 :=
          h1term 3 4 4 4 9 (g 1 * g 2 * (g 2 + g 3) / g 3 ^ 2)
            (by rw [h23]; exact div_ne_zero (mul_ne_zero (mul_ne_zero h1 h3) (by rw [← two_mul]; exact mul_ne_zero htwo h3)) (pow_ne_zero 2 h3))
            (fun r hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; apply hr; field_simp; try ring)) (by decide)
            (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
        simp only [h47, h49, mul_zero, zero_add] at e1
        exact hcancel (div_ne_zero h3 h2) e1
      · have f1 : C (g 3) * pderiv 4 (pderiv 7 P) + C (g 2) * pderiv 4 (pderiv 9 P) +
            C (g 2 * g 3) * pderiv 7 (pderiv 9 P) = 0 := by
          have s := congrArg (fun p ↦ C (g 2 ^ 2) * p) e1
          simp only [mul_add, ← mul_assoc, ← map_mul, mul_zero] at s
          rw [show g 2 ^ 2 * (g 3 / g 2 ^ 2) = g 3 by field_simp,
            show g 2 ^ 2 * (1 / g 2) = g 2 by field_simp,
            show g 2 ^ 2 * (g 3 / g 2) = g 2 * g 3 by field_simp] at s
          exact s
        have f2 : C (g 3) * pderiv 4 (pderiv 7 P) + C (g 1) * pderiv 4 (pderiv 9 P) +
            C (g 1 * g 3) * pderiv 7 (pderiv 9 P) = 0 := by
          have s := congrArg (fun p ↦ C (g 1 ^ 2) * p) e2
          simp only [mul_add, ← mul_assoc, ← map_mul, mul_zero] at s
          rw [show g 1 ^ 2 * (g 3 / g 1 ^ 2) = g 3 by field_simp,
            show g 1 ^ 2 * (1 / g 1) = g 1 by field_simp,
            show g 1 ^ 2 * (g 3 / g 1) = g 1 * g 3 by field_simp] at s
          exact s
        have f3 : C (g 2) * pderiv 4 (pderiv 7 P) + C (g 1) * pderiv 4 (pderiv 9 P) +
            C (g 1 * g 2) * pderiv 7 (pderiv 9 P) = 0 := by
          have s := congrArg (fun p ↦ C (g 1 ^ 2) * p) e3
          simp only [mul_add, ← mul_assoc, ← map_mul, mul_zero] at s
          rw [show g 1 ^ 2 * (g 2 / g 1 ^ 2) = g 2 by field_simp,
            show g 1 ^ 2 * (1 / g 1) = g 1 by field_simp,
            show g 1 ^ 2 * (g 2 / g 1) = g 1 * g 2 by field_simp] at s
          exact s
        have h49_eq : pderiv 4 (pderiv 9 P) = -C (g 3) * pderiv 7 (pderiv 9 P) := by
          have hd : C (g 2 - g 1) * (pderiv 4 (pderiv 9 P) + C (g 3) * pderiv 7 (pderiv 9 P)) = 0 := by
            rw [map_sub]; rw [map_mul] at f1 f2; linear_combination f1 - f2
          linear_combination hcancel (sub_ne_zero.mpr (Ne.symm h12)) hd
        have h47_eq : pderiv 4 (pderiv 7 P) = -C (g 1) * pderiv 7 (pderiv 9 P) := by
          have hd : C (g 3 - g 2) * (pderiv 4 (pderiv 7 P) + C (g 1) * pderiv 7 (pderiv 9 P)) = 0 := by
            rw [map_sub]; rw [map_mul] at f2 f3; linear_combination f2 - f3
          linear_combination hcancel (sub_ne_zero.mpr (Ne.symm h23)) hd
        rw [h47_eq, h49_eq] at f1
        refine hcancel (neg_ne_zero.mpr (mul_ne_zero h1 h3)) ?_
        rw [map_neg, map_mul]; rw [map_mul] at f1; linear_combination f1
  -- 6. `(6, 9)`
  have h69 : pderiv 6 (pderiv 9 P) = 0 := by
    have e1 := h3term 0 1 9 2 6 9 (g 3 / g 1 ^ 2) (1 / g 1) (g 3 / g 1)
      (fun r hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (exfalso; apply hr; ring))
      (by decide) (by decide) (by decide)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
    have e2 := h3term 1 0 9 2 6 9 (g 3 / g 0 ^ 2) (1 / g 0) (g 3 / g 0)
      (fun r hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (exfalso; apply hr; ring))
      (by decide) (by decide) (by decide)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
    have e3 := h3term 4 0 8 2 6 9 (g 2 / g 0 ^ 2) (1 / g 0) (g 2 / g 0)
      (fun r hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (exfalso; apply hr; ring))
      (by decide) (by decide) (by decide)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
    by_cases h01 : g 0 = g 1
    · have h26 : pderiv 2 (pderiv 6 P) = 0 :=
        h1term 0 1 2 2 6 (g 0 * g 3 * (g 0 + g 1) / g 1 ^ 2)
          (by rw [h01]; exact div_ne_zero (mul_ne_zero (mul_ne_zero h1 h3) (by rw [← two_mul]; exact mul_ne_zero htwo h1)) (pow_ne_zero 2 h1))
          (fun r hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; apply hr; field_simp; try ring)) (by decide)
          (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      have h29 : pderiv 2 (pderiv 9 P) = 0 :=
        h1term 0 4 0 2 9 (g 0 ^ 2 * (g 0 + g 1) / g 3 ^ 2)
          (by rw [h01]; exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 h1) (by rw [← two_mul]; exact mul_ne_zero htwo h1)) (pow_ne_zero 2 h3))
          (fun r hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; apply hr; field_simp; try ring)) (by decide)
          (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
      simp only [h26, h29, mul_zero, zero_add] at e1
      exact hcancel (div_ne_zero h3 h1) e1
    · by_cases h23 : g 2 = g 3
      · have h26 : pderiv 2 (pderiv 6 P) = 0 :=
          h1term 3 0 5 2 6 (g 3 ^ 2 * (g 2 + g 3) / g 0 ^ 2)
            (by rw [h23]; exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 h3) (by rw [← two_mul]; exact mul_ne_zero htwo h3)) (pow_ne_zero 2 h0))
            (fun r hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; apply hr; field_simp; try ring)) (by decide)
            (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
        have h29 : pderiv 2 (pderiv 9 P) = 0 :=
          h1term 3 4 2 2 9 (g 0 * g 2 * (g 2 + g 3) / g 3 ^ 2)
            (by rw [h23]; exact div_ne_zero (mul_ne_zero (mul_ne_zero h0 h3) (by rw [← two_mul]; exact mul_ne_zero htwo h3)) (pow_ne_zero 2 h3))
            (fun r hr ↦ by fin_cases r <;> dsimp [T10, A10Mat, A10MatInv, e10] at hr ⊢ <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; apply hr; field_simp; try ring)) (by decide)
            (by dsimp [T10, A10Mat, A10MatInv, e10]; field_simp; ring)
        simp only [h26, h29, mul_zero, zero_add] at e1
        exact hcancel (div_ne_zero h3 h1) e1
      · have f1 : C (g 3) * pderiv 2 (pderiv 6 P) + C (g 1) * pderiv 2 (pderiv 9 P) +
            C (g 1 * g 3) * pderiv 6 (pderiv 9 P) = 0 := by
          have s := congrArg (fun p ↦ C (g 1 ^ 2) * p) e1
          simp only [mul_add, ← mul_assoc, ← map_mul, mul_zero] at s
          rw [show g 1 ^ 2 * (g 3 / g 1 ^ 2) = g 3 by field_simp,
            show g 1 ^ 2 * (1 / g 1) = g 1 by field_simp,
            show g 1 ^ 2 * (g 3 / g 1) = g 1 * g 3 by field_simp] at s
          exact s
        have f2 : C (g 3) * pderiv 2 (pderiv 6 P) + C (g 0) * pderiv 2 (pderiv 9 P) +
            C (g 0 * g 3) * pderiv 6 (pderiv 9 P) = 0 := by
          have s := congrArg (fun p ↦ C (g 0 ^ 2) * p) e2
          simp only [mul_add, ← mul_assoc, ← map_mul, mul_zero] at s
          rw [show g 0 ^ 2 * (g 3 / g 0 ^ 2) = g 3 by field_simp,
            show g 0 ^ 2 * (1 / g 0) = g 0 by field_simp,
            show g 0 ^ 2 * (g 3 / g 0) = g 0 * g 3 by field_simp] at s
          exact s
        have f3 : C (g 2) * pderiv 2 (pderiv 6 P) + C (g 0) * pderiv 2 (pderiv 9 P) +
            C (g 0 * g 2) * pderiv 6 (pderiv 9 P) = 0 := by
          have s := congrArg (fun p ↦ C (g 0 ^ 2) * p) e3
          simp only [mul_add, ← mul_assoc, ← map_mul, mul_zero] at s
          rw [show g 0 ^ 2 * (g 2 / g 0 ^ 2) = g 2 by field_simp,
            show g 0 ^ 2 * (1 / g 0) = g 0 by field_simp,
            show g 0 ^ 2 * (g 2 / g 0) = g 0 * g 2 by field_simp] at s
          exact s
        have h29_eq : pderiv 2 (pderiv 9 P) = -C (g 3) * pderiv 6 (pderiv 9 P) := by
          have hd : C (g 1 - g 0) * (pderiv 2 (pderiv 9 P) + C (g 3) * pderiv 6 (pderiv 9 P)) = 0 := by
            rw [map_sub]; rw [map_mul] at f1 f2; linear_combination f1 - f2
          linear_combination hcancel (sub_ne_zero.mpr (Ne.symm h01)) hd
        have h26_eq : pderiv 2 (pderiv 6 P) = -C (g 0) * pderiv 6 (pderiv 9 P) := by
          have hd : C (g 3 - g 2) * (pderiv 2 (pderiv 6 P) + C (g 0) * pderiv 6 (pderiv 9 P)) = 0 := by
            rw [map_sub]; rw [map_mul] at f2 f3; linear_combination f2 - f3
          linear_combination hcancel (sub_ne_zero.mpr (Ne.symm h23)) hd
        rw [h26_eq, h29_eq] at f1
        refine hcancel (neg_ne_zero.mpr (mul_ne_zero h0 h3)) ?_
        rw [map_neg, map_mul]; rw [map_mul] at f1; linear_combination f1
  exact ⟨h67, h68, h69, h78, h79, h89⟩

/-! ### 3. Edge-Polynomial `Q := aeval (A10Poly g 0) P`, Matching Pigeonhole & Complete Classification -/

/-- The 15 matchings (disjoint edge pairs) of `K_5`, indexed by `Fin 15`. -/
def matchPair : Fin 15 → Fin 10 × Fin 10
  | 0  => (0, 7) -- 01, 23
  | 1  => (0, 8) -- 01, 24
  | 2  => (0, 9) -- 01, 34
  | 3  => (1, 5) -- 02, 13
  | 4  => (1, 6) -- 02, 14
  | 5  => (1, 9) -- 02, 34
  | 6  => (2, 4) -- 03, 12
  | 7  => (2, 6) -- 03, 14
  | 8  => (2, 8) -- 03, 24
  | 9  => (3, 4) -- 04, 12
  | 10 => (3, 5) -- 04, 13
  | 11 => (3, 7) -- 04, 23
  | 12 => (4, 9) -- 12, 34
  | 13 => (5, 8) -- 13, 24
  | 14 => (6, 7) -- 14, 23

/-- Adjacent edge-transition maps `M_k = A_k⁻¹ A_{k+1}` on `K_5` edges (`k : Fin 4`). -/
def adjEdgeMat (g : Fin 4 → K) : Fin 4 → (Fin 10 → K) → (Fin 10 → K)
  | 0, x => ![x 0, ((g 0 - g 1) * x 1 + g 1 * x 4) / g 0,
      ((g 0 - g 1) * x 2 + g 1 * x 5) / g 0, ((g 0 - g 1) * x 3 + g 1 * x 6) / g 0,
      x 1, x 2, x 3, x 7, x 8, x 9]
  | 1, x => ![((g 0 - g 1) * x 0 + g 1 * x 1) / g 0, x 0, x 2, x 3, x 4,
      ((g 1 - g 2) * x 5 + g 2 * x 7) / g 1, ((g 1 - g 2) * x 6 + g 2 * x 8) / g 1,
      x 5, x 6, x 9]
  | 2, x => ![x 0, ((g 1 - g 2) * x 1 + g 2 * x 2) / g 1, x 1, x 3,
      ((g 1 - g 2) * x 4 + g 2 * x 5) / g 1, x 4, x 6, x 7,
      ((g 2 - g 3) * x 8 + g 3 * x 9) / g 2, x 8]
  | 3, x => ![x 0, x 1, ((g 2 - g 3) * x 2 + g 3 * x 3) / g 2, x 2, x 4,
      ((g 2 - g 3) * x 5 + g 3 * x 6) / g 2, x 5,
      ((g 2 - g 3) * x 7 + g 3 * x 8) / g 2, x 7, x 9]

theorem A10Mat_adjEdgeMat {g : Fin 4 → K} (hg : ∀ q : Fin 4, g q ≠ 0)
    (k : Fin 4) (x : Fin 10 → K) :
    A10Mat g k.castSucc (adjEdgeMat g k x) = A10Mat g k.succ x := by
  have h0 := hg 0; have h1 := hg 1; have h2 := hg 2; have h3 := hg 3
  funext a
  fin_cases k <;> fin_cases a <;> dsimp [A10Mat, adjEdgeMat] <;> field_simp <;> ring

private theorem matchPair_disjoint_iff (a b : Fin 10) (hab : a < b) :
    (∀ i : Fin 5, ¬ (edgeV a i = false ∧ edgeV b i = false)) ↔
      ∃ m : Fin 15, matchPair m = (a, b) := by
  revert a b hab; decide

private theorem edgeV_has_false (a : Fin 10) : ∃ i : Fin 5, edgeV a i = false := by
  revert a; decide

private theorem no_three_disjoint_edges (x y z : Fin 10) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (∃ i : Fin 5, edgeV x i = false ∧ edgeV y i = false) ∨
    (∃ i : Fin 5, edgeV x i = false ∧ edgeV z i = false) ∨
    (∃ i : Fin 5, edgeV y i = false ∧ edgeV z i = false) := by
  revert x y z hxy hxz hyz; decide

private theorem matching_card_le_two (S : Finset (Fin 10))
    (hdisj : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ∀ i : Fin 5, ¬ (edgeV a i = false ∧ edgeV b i = false)) :
    S.card ≤ 2 := by
  by_contra hgt
  have h3 : 3 ≤ S.card := by omega
  obtain ⟨T, hTS, hT3⟩ := Finset.exists_subset_card_eq h3
  have hTdisj : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∀ i : Fin 5, ¬ (edgeV a i = false ∧ edgeV b i = false) :=
    fun a ha b hb ↦ hdisj a (hTS ha) b (hTS hb)
  obtain ⟨a, haT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  let T1 := T.erase a
  have hT1c : T1.card = 2 := by rw [Finset.card_erase_of_mem haT, hT3]
  obtain ⟨b, hb1⟩ := Finset.card_pos.mp (by omega : 0 < T1.card)
  let T2 := T1.erase b
  have hT2c : T2.card = 1 := by rw [Finset.card_erase_of_mem hb1, hT1c]
  obtain ⟨c, hc2⟩ := Finset.card_pos.mp (by omega : 0 < T2.card)
  have hbT : b ∈ T := Finset.mem_of_mem_erase hb1
  have hab : a ≠ b := (Finset.ne_of_mem_erase hb1).symm
  have hc1 : c ∈ T1 := Finset.mem_of_mem_erase hc2
  have hcT : c ∈ T := Finset.mem_of_mem_erase hc1
  have hbc : b ≠ c := (Finset.ne_of_mem_erase hc2).symm
  have hac : a ≠ c := (Finset.ne_of_mem_erase hc1).symm
  rcases no_three_disjoint_edges a b c hab hac hbc with ⟨i, hi⟩ | ⟨i, hi⟩ | ⟨i, hi⟩
  · exact hTdisj a haT b hbT hab i hi
  · exact hTdisj a haT c hcT hac i hi
  · exact hTdisj b hbT c hcT hbc i hi

private theorem aeval_linPoly10_isHomogeneous (M : (Fin 10 → K) → (Fin 10 → K))
    {P : MvPolynomial (Fin 10) K} {d : ℕ} (hP : P.IsHomogeneous d) :
    (aeval (linPoly10 M) P).IsHomogeneous d := by
  have hlin (a : Fin 10) : (linPoly10 M a).IsHomogeneous 1 := by
    unfold linPoly10
    refine IsHomogeneous.sum _ _ _ fun k _ ↦ ?_
    simpa only [zero_add] using (isHomogeneous_C (Fin 10) (M (e10 k) a)).mul (isHomogeneous_X K k)
  rw [P.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun s hs ↦ ?_
  have hsd : s.sum (fun _ e ↦ e) = d := by
    have := hP (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply] using this
  have hmon : monomial s (P.coeff s) = C (P.coeff s) * ∏ a ∈ s.support, (X a) ^ s a := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod]
  rw [hmon, map_mul, aeval_C, map_prod]
  have hprod : (∏ a ∈ s.support, aeval (linPoly10 M) ((X a : MvPolynomial (Fin 10) K) ^ s a)).IsHomogeneous
      (∑ a ∈ s.support, s a) := by
    refine IsHomogeneous.prod _ _ _ fun a _ ↦ ?_
    rw [map_pow, aeval_X]
    simpa only [one_mul] using (hlin a).pow (s a)
  rw [show ∑ a ∈ s.support, s a = d from hsd] at hprod
  simpa only [zero_add, MvPolynomial.algebraMap_eq] using (isHomogeneous_C (Fin 10) (P.coeff s)).mul hprod

set_option maxHeartbeats 600000 in
/-- If `edgeV a i = false`, then column `a` of `A10Mat g i` has ONLY ONE nonzero entry, lying in
`W₃` (`6..9`)! -/
private theorem A10Mat_star_unique (g : Fin 4 → K) (i : Fin 5) (a : Fin 10)
    (hai : edgeV a i = false) :
    ∃ q : Fin 4, ∃ coeff : K,
      ∀ r : Fin 10, A10Mat g i (e10 a) r = if r = ⟨q.1 + 6, by omega⟩ then coeff else 0 := by
  fin_cases i <;> fin_cases a <;> simp only [edgeV] at hai <;>
    try (exfalso; revert hai; decide)
  · exact ⟨0, g 0, fun r ↦ by fin_cases r <;> simp [A10Mat, e10]⟩
  · exact ⟨1, g 0, fun r ↦ by fin_cases r <;> simp [A10Mat, e10]⟩
  · exact ⟨2, g 0, fun r ↦ by fin_cases r <;> simp [A10Mat, e10]⟩
  · exact ⟨3, g 0, fun r ↦ by fin_cases r <;> simp [A10Mat, e10]⟩
  · exact ⟨0, g 0, fun r ↦ by fin_cases r <;> simp [A10Mat, e10]⟩
  · exact ⟨1, g 1, fun r ↦ by fin_cases r <;> simp [A10Mat, e10]⟩
  · exact ⟨2, g 1, fun r ↦ by fin_cases r <;> simp [A10Mat, e10]⟩
  · exact ⟨3, g 1, fun r ↦ by fin_cases r <;> simp [A10Mat, e10]⟩
  · exact ⟨0, g 1, fun r ↦ by fin_cases r <;> simp [A10Mat, e10]⟩
  · exact ⟨1, g 1, fun r ↦ by fin_cases r <;> simp [A10Mat, e10]⟩
  · exact ⟨2, g 2, fun r ↦ by fin_cases r <;> simp [A10Mat, e10]⟩
  · exact ⟨3, g 2, fun r ↦ by fin_cases r <;> simp [A10Mat, e10]⟩
  · exact ⟨0, g 2, fun r ↦ by fin_cases r <;> simp [A10Mat, e10]⟩
  · exact ⟨1, g 2, fun r ↦ by fin_cases r <;> simp [A10Mat, e10]⟩
  · exact ⟨2, g 2, fun r ↦ by fin_cases r <;> simp [A10Mat, e10]⟩
  · exact ⟨3, g 3, fun r ↦ by fin_cases r <;> simp [A10Mat, e10]⟩
  · exact ⟨0, g 3, fun r ↦ by fin_cases r <;> simp [A10Mat, e10]⟩
  · exact ⟨1, g 3, fun r ↦ by fin_cases r <;> simp [A10Mat, e10]⟩
  · exact ⟨2, g 3, fun r ↦ by fin_cases r <;> simp [A10Mat, e10]⟩
  · exact ⟨3, g 3, fun r ↦ by fin_cases r <;> simp [A10Mat, e10]⟩

private theorem pderiv_aeval_A10Poly_star (g : Fin 4 → K) (i : Fin 5) (a : Fin 10)
    (hai : edgeV a i = false) :
    ∃ q : Fin 4, ∃ coeff : K, ∀ F : MvPolynomial (Fin 10) K,
      pderiv a (aeval (A10Poly g i) F) =
        C coeff * aeval (A10Poly g i) (pderiv ⟨q.1 + 6, by omega⟩ F) := by
  obtain ⟨q, coeff, hq⟩ := A10Mat_star_unique g i a hai
  refine ⟨q, coeff, fun F ↦ ?_⟩
  rw [A10Poly, pderiv_aeval_linPoly10, Finset.sum_eq_single ⟨q.1 + 6, by omega⟩]
  · rw [hq, ite_eq_left rfl]
  · intro r _ hr; rw [hq, ite_eq_right hr, map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

set_option maxHeartbeats 800000 in
/-- **Complete Multiaffine `Γ`-Semi-Invariant Classification (`d = 0`, `P_1`, or `P_2` at `g0=g1=g2=g3`):**
zero exceptions across all `g : Fin 4 → K` with `∀ q, g q ≠ 0` and `g 0 + g 1 + g 2 + g 3 ≠ 0`! -/
theorem multiaffine_gamma_semiInv_classify [CharZero K] {g : Fin 4 → K}
    (hg : ∀ q : Fin 4, g q ≠ 0) (hsum : g 0 + g 1 + g 2 + g 3 ≠ 0)
    {P : MvPolynomial (Fin 10) K} {d : ℕ}
    (hP_ne : P ≠ 0) (hPhom : P.IsHomogeneous d) (hMA : ∀ a : Fin 10, P.degreeOf a ≤ 1)
    {c : Fin 5 → K} (hc_ne : ∀ i : Fin 5, c i ≠ 0)
    (hsemi : ∀ i : Fin 5, aeval (A10Poly g i) P = C (c i) * aeval (A10Poly g 0) P) :
    (d = 0 ∧ ∃ α : K, α ≠ 0 ∧ P = C α) ∨
    (d = 1 ∧ ∃ α : K, α ≠ 0 ∧ P = C α * P1Poly g) ∨
    (d = 2 ∧ g 0 = g 1 ∧ g 1 = g 2 ∧ g 2 = g 3 ∧ ∃ α : K, α ≠ 0 ∧ P = C α * P2Poly (g 0)) := by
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
  have hQhom : Q.IsHomogeneous d := aeval_linPoly10_isHomogeneous (A10Mat g 0) hPhom
  -- Every pair of edges sharing a vertex `i` (including `a = b`!) has `pderiv a (pderiv b Q) = 0`!
  have hQ_adj0 (a b : Fin 10) (i : Fin 5) (hai : edgeV a i = false) (hbi : edgeV b i = false) :
      pderiv a (pderiv b Q) = 0 := by
    have hQi : Q = C (c i)⁻¹ * aeval (A10Poly g i) P := by
      rw [hsemi i, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hc_ne i), map_one, one_mul]
    rw [hQi, Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
    obtain ⟨qb, cb, hpb⟩ := pderiv_aeval_A10Poly_star g i b hbi
    obtain ⟨qa, ca, hpa⟩ := pderiv_aeval_A10Poly_star g i a hai
    rw [hpb P, Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
      Derivation.leibniz, pderiv_C, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
      hpa _, hw3_all qa qb, map_zero, mul_zero, mul_zero, mul_zero]
  -- Extract monomial constraints on every `s ∈ Q.support`!
  have hQ_supp_ma (s : Fin 10 →₀ ℕ) (hs : s ∈ Q.support) (a : Fin 10) : s a ≤ 1 := by
    by_contra hgt
    obtain ⟨i, hai⟩ := edgeV_has_false a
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
  -- Hence `d ≤ 2` by pigeonhole on `K_5`!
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
      matching_card_le_two s.support fun a ha b hb hab i ↦ hQ_supp_disj s hs a b hab ha hb i
    omega
  -- Split into `d = 0`, `d = 1`, `d = 2`!
  have hd_cases : d = 0 ∨ d = 1 ∨ d = 2 := by omega
  rcases hd_cases with rfl | rfl | rfl
  · -- **`d = 0`:** `P = C (P.coeff 0)`
    left
    refine ⟨rfl, P.coeff 0, ?_, ?_⟩
    · intro h0c; apply hP_ne
      ext s
      by_cases hs : s = 0
      · subst hs; simp [h0c]
      · change P.coeff s = 0
        by_contra hne
        have hsd := hPhom hne
        simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one] at hsd
        obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr hs
        have hpos : 1 ≤ s a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha)
        have hle : s a ≤ s.sum (fun _ e ↦ e) :=
          Finset.single_le_sum (f := fun x ↦ s x) (fun _ _ ↦ Nat.zero_le _) ha
        omega
    · ext s
      by_cases hs : s = 0
      · subst hs; simp
      · rw [coeff_C, ite_eq_right (Ne.symm hs)]
        by_contra hne
        have hsd := hPhom hne
        simp only [Finsupp.weight_apply, smul_eq_mul, Pi.one_apply, mul_one] at hsd
        obtain ⟨a, ha⟩ := Finsupp.support_nonempty_iff.mpr hs
        have hpos : 1 ≤ s a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha)
        have hle : s a ≤ s.sum (fun _ e ↦ e) :=
          Finset.single_le_sum (f := fun x ↦ s x) (fun _ _ ↦ Nat.zero_le _) ha
        omega
  · -- **`d = 1`:** `P = ∑ k, C (u k) * X k` → unique solution `P = C (u 6 / g 0) * P1Poly g`!
    right; left
    let u : Fin 10 → K := fun k ↦ P.coeff (Finsupp.single k 1)
    have hP_lin : P = ∑ k : Fin 10, C (u k) * X k := by
      ext s
      rw [coeff_sum]
      by_cases hs1 : s.sum (fun _ e ↦ e) = 1
      · have hcard : s.support.card = 1 := by
          have h1 : ∀ a ∈ s.support, 1 ≤ s a := fun a ha ↦
            Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha)
          have hsum_ge : s.support.card ≤ s.sum (fun _ e ↦ e) := by
            rw [Finsupp.sum]
            calc s.support.card = ∑ _a ∈ s.support, 1 := by simp
              _ ≤ ∑ a ∈ s.support, s a := Finset.sum_le_sum h1
          have hne0 : s ≠ 0 := fun h0' ↦ by rw [h0'] at hs1; simp at hs1
          have hpos : 0 < s.support.card := Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr hne0)
          omega
        obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard
        have hs_eq : s = Finsupp.single k 1 := by
          ext r; by_cases hr : r = k
          · subst hr
            have hmem : r ∈ s.support := by rw [hk]; simp
            have hval : s r = 1 := by
              rw [Finsupp.sum, hk, Finset.sum_singleton] at hs1; exact hs1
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
    -- Compare edge coefficients `eval (e10 j) (aeval (A10Poly g i) P) = c i * eval (e10 j) (aeval (A10Poly g 0) P)`!
    have hev (i : Fin 5) (j : Fin 10) :
        ∑ k : Fin 10, u k * A10Mat g i (e10 j) k =
          c i * ∑ k : Fin 10, u k * A10Mat g 0 (e10 j) k := by
      have h := congrArg (MvPolynomial.eval (e10 j)) (hsemi i)
      rw [map_mul, eval_C, eval_aeval_A10Poly, eval_aeval_A10Poly, hP_lin] at h
      simp only [map_sum, map_mul, eval_C, eval_X] at h
      exact h
    -- Extract the key edge equations!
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
    have e12_2 : g 1 * u 7 = c 2 * (g 1 * u 6 + g 1 * u 7 + u 0) := by
      have h := hev 2 4; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
      dsimp [A10Mat, e10] at h; linear_combination h
    have e12_3 : g 1 * u 7 + g 1 * u 8 + u 3 = c 3 * (g 1 * u 6 + g 1 * u 7 + u 0) := by
      have h := hev 3 4; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
      dsimp [A10Mat, e10] at h; linear_combination h
    have e13_4 : g 1 * u 9 + g 2 * u 7 + u 4 = c 4 * (g 1 * u 8 + g 2 * u 6 + u 1) := by
      have h := hev 4 5; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
      dsimp [A10Mat, e10] at h; linear_combination h
    have e23_2 : g 2 * u 8 = c 2 * (g 2 * u 7 + g 2 * u 8 + u 3) := by
      have h := hev 2 7; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
      dsimp [A10Mat, e10] at h; linear_combination h
    have e23_3 : g 2 * u 8 = c 3 * (g 2 * u 7 + g 2 * u 8 + u 3) := by
      have h := hev 3 7; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
      dsimp [A10Mat, e10] at h; linear_combination h
    have e23_4 : g 2 * u 8 + g 2 * u 9 + u 5 = c 4 * (g 2 * u 7 + g 2 * u 8 + u 3) := by
      have h := hev 4 7; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
      dsimp [A10Mat, e10] at h; linear_combination h
    have e34_3 : g 3 * u 9 = c 3 * (g 3 * u 8 + g 3 * u 9 + u 5) := by
      have h := hev 3 9; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
      dsimp [A10Mat, e10] at h; linear_combination h
    have e34_4 : g 3 * u 9 = c 4 * (g 3 * u 8 + g 3 * u 9 + u 5) := by
      have h := hev 4 9; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
      dsimp [A10Mat, e10] at h; linear_combination h
    -- Prove `u 6 ≠ 0`: otherwise all 10 `u k = 0`, contradicting `P ≠ 0`!
    have hu6 : u 6 ≠ 0 := by
      intro hu60
      have hu70 : u 7 = 0 := by
        rw [hu60, mul_zero] at e02_2
        exact (mul_eq_zero.mp ((mul_eq_zero.mp e02_2.symm).resolve_left (hc_ne 2))).resolve_left h0
      have hu80 : u 8 = 0 := by
        rw [hu60, mul_zero] at e03_3
        exact (mul_eq_zero.mp ((mul_eq_zero.mp e03_3.symm).resolve_left (hc_ne 3))).resolve_left h0
      have hu90 : u 9 = 0 := by
        rw [hu60, mul_zero] at e04_4
        exact (mul_eq_zero.mp ((mul_eq_zero.mp e04_4.symm).resolve_left (hc_ne 4))).resolve_left h0
      have hu00 : u 0 = 0 := by rw [hu60, hu70] at e01_2; linear_combination e01_2
      have hu10 : u 1 = 0 := by rw [hu60, hu70, hu80] at e02_3; linear_combination e02_3
      have hu20 : u 2 = 0 := by rw [hu60, hu80, hu90] at e03_4; linear_combination e03_4
      have hu30 : u 3 = 0 := by rw [hu60, hu70, hu80, hu00] at e12_3; linear_combination e12_3
      have hu40 : u 4 = 0 := by rw [hu60, hu70, hu80, hu90, hu10] at e13_4; linear_combination e13_4
      have hu50 : u 5 = 0 := by rw [hu70, hu80, hu90, hu30] at e23_4; linear_combination e23_4
      apply hP_ne; rw [hP_lin]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      fin_cases k <;> simp [hu00, hu10, hu20, hu30, hu40, hu50, hu60, hu70, hu80, hu90]
    -- Hence `u 7, u 8, u 9 ≠ 0` and `c 1 = c 2 = c 3 = c 4 = 1`!
    have hu7 : u 7 ≠ 0 := fun h ↦ by
      rw [h, mul_zero, mul_zero] at e02_2; exact mul_ne_zero h1 hu6 e02_2
    have hu8 : u 8 ≠ 0 := fun h ↦ by
      rw [h, mul_zero, mul_zero] at e03_3; exact mul_ne_zero h2 hu6 e03_3
    have hu9 : u 9 ≠ 0 := fun h ↦ by
      rw [h, mul_zero, mul_zero] at e04_4; exact mul_ne_zero h3 hu6 e04_4
    have hc1 : c 1 = 1 := by
      have h : (c 1 - 1) * (g 0 * u 6) = 0 := by linear_combination -e01_1
      linear_combination (mul_eq_zero.mp h).resolve_right (mul_ne_zero h0 hu6)
    have hc2 : c 2 = 1 := by
      have hsum_ne : g 1 * u 6 + g 1 * u 7 + u 0 ≠ 0 := fun h0' ↦ by
        rw [h0', mul_zero] at e12_1; exact mul_ne_zero h1 hu7 e12_1
      have h : (c 2 - c 1) * (g 1 * u 6 + g 1 * u 7 + u 0) = 0 := by linear_combination e12_1 - e12_2
      rw [hc1] at h; linear_combination (mul_eq_zero.mp h).resolve_right hsum_ne
    have hc3 : c 3 = 1 := by
      have hsum_ne : g 2 * u 7 + g 2 * u 8 + u 3 ≠ 0 := fun h0' ↦ by
        rw [h0', mul_zero] at e23_2; exact mul_ne_zero h2 hu8 e23_2
      have h : (c 3 - c 2) * (g 2 * u 7 + g 2 * u 8 + u 3) = 0 := by linear_combination e23_2 - e23_3
      rw [hc2] at h; linear_combination (mul_eq_zero.mp h).resolve_right hsum_ne
    have hc4 : c 4 = 1 := by
      have hsum_ne : g 3 * u 8 + g 3 * u 9 + u 5 ≠ 0 := fun h0' ↦ by
        rw [h0', mul_zero] at e34_3; exact mul_ne_zero h3 hu9 e34_3
      have h : (c 4 - c 3) * (g 3 * u 8 + g 3 * u 9 + u 5) = 0 := by linear_combination e34_3 - e34_4
      rw [hc3] at h; linear_combination (mul_eq_zero.mp h).resolve_right hsum_ne
    -- Solve all 10 coordinates `u k = (u 6 / g 0) * uCov10 g k`!
    set α : K := u 6 / g 0
    have hα_ne : α ≠ 0 := div_ne_zero hu6 h0
    have hu6_eq : u 6 = α * g 0 := by dsimp only [α]; field_simp
    have hu7_eq : u 7 = α * g 1 := by rw [hc2, one_mul] at e02_2; apply mul_left_cancel₀ h0; linear_combination -e02_2 + g 1 * hu6_eq
    have hu8_eq : u 8 = α * g 2 := by rw [hc3, one_mul] at e03_3; apply mul_left_cancel₀ h0; linear_combination -e03_3 + g 2 * hu6_eq
    have hu9_eq : u 9 = α * g 3 := by rw [hc4, one_mul] at e04_4; apply mul_left_cancel₀ h0; linear_combination -e04_4 + g 3 * hu6_eq
    have hu0_eq : u 0 = -(α * g 0 * g 1) := by rw [hc2, one_mul, hu7_eq] at e01_2; linear_combination e01_2
    have hu1_eq : u 1 = -(α * g 0 * g 2) := by
      rw [hc3, one_mul, hu6_eq, hu7_eq, hu8_eq] at e02_3; linear_combination e02_3
    have hu2_eq : u 2 = -(α * g 0 * g 3) := by
      rw [hc4, one_mul, hu6_eq, hu8_eq, hu9_eq] at e03_4; linear_combination e03_4
    have hu3_eq : u 3 = -(α * g 1 * g 2) := by
      rw [hc3, one_mul, hu6_eq, hu8_eq, hu0_eq] at e12_3; linear_combination e12_3
    have hu4_eq : u 4 = -(α * g 1 * g 3) := by
      rw [hc4, one_mul, hu6_eq, hu7_eq, hu8_eq, hu9_eq, hu1_eq] at e13_4; linear_combination e13_4
    have hu5_eq : u 5 = -(α * g 2 * g 3) := by
      rw [hc4, one_mul, hu7_eq, hu9_eq, hu3_eq] at e23_4; linear_combination e23_4
    refine ⟨rfl, α, hα_ne, ?_⟩
    rw [hP_lin, P1Poly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, ← map_mul]
    congr 2
    fin_cases k <;> dsimp [uCov10] <;>
      simp only [hu0_eq, hu1_eq, hu2_eq, hu3_eq, hu4_eq, hu5_eq, hu6_eq, hu7_eq, hu8_eq, hu9_eq] <;>
      ring
  · -- **`d = 2`:** `Q` is supported strictly on the 15 matchings `matchPair : Fin 15 → Fin 10 × Fin 10`!
    right; right
    let α : Fin 15 → K := fun m ↦
      Q.coeff (Finsupp.single (matchPair m).1 1 + Finsupp.single (matchPair m).2 1)
    have hQ_match : Q = ∑ m : Fin 15, C (α m) * X (matchPair m).1 * X (matchPair m).2 := by
      have hm_lt (m : Fin 15) : (matchPair m).1 < (matchPair m).2 := by revert m; decide
      have hm_inj : Function.Injective matchPair := by decide
      ext s
      rw [coeff_sum]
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
        -- WLOG order `a < b`!
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · obtain ⟨m, hm⟩ := (matchPair_disjoint_iff a b hlt).mp
            (fun i ↦ hQ_supp_disj s hs a b hab ha hb i)
          have hs_m : s = Finsupp.single (matchPair m).1 1 + Finsupp.single (matchPair m).2 1 := by
            rw [hm]; exact hs_eq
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
              apply hm'; apply hm_inj
              have hlt1 := hm_lt m; have hlt2 := hm_lt m'
              have hne2 : (matchPair m').1 ≠ (matchPair m').2 := ne_of_lt hlt2
              by_contra hmp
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
              · exact hne2 (h1'.trans h2'.symm)
              · exact hmp (Prod.ext h1' h2')
              · omega
              · exact hne2 (h1'.trans h2'.symm)
            rw [ite_eq_right hne, mul_zero]
          · intro h; exact absurd (Finset.mem_univ m) h
        · obtain ⟨m, hm⟩ := (matchPair_disjoint_iff b a hgt).mp
            (fun i ↦ hQ_supp_disj s hs b a (Ne.symm hab) hb ha i)
          have hs_m : s = Finsupp.single (matchPair m).1 1 + Finsupp.single (matchPair m).2 1 := by
            rw [hm, add_comm]; exact hs_eq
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
              apply hm'; apply hm_inj
              have hlt1 := hm_lt m; have hlt2 := hm_lt m'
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
      · rw [notMem_support_iff.mp hs]; symm
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [mul_assoc, coeff_C_mul, show (X (matchPair m).1 : MvPolynomial (Fin 10) K) *
            X (matchPair m).2 = monomial (Finsupp.single (matchPair m).1 1 +
            Finsupp.single (matchPair m).2 1) 1 from by simp [X, monomial_mul_monomial],
          coeff_monomial]
        split_ifs with heq
        · rw [← heq] at hs; simp [α, notMem_support_iff.mp hs]
        · rw [mul_zero]
    -- Adjacent invariance: `eval (adjEdgeMat g k x) Q = l k * eval x Q` where `l k = c k.succ / c k.castSucc ≠ 0`!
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
    -- Second-difference functional extracts the exact `x_a * x_b` equation of `eval (adjEdgeMat g k x) Q - l k * eval x Q = 0`!
    have hdiff2 (k : Fin 4) (a b : Fin 10) :
        (eval (adjEdgeMat g k (e10 a + e10 b)) Q - l k * eval (e10 a + e10 b) Q) -
        (eval (adjEdgeMat g k (e10 a)) Q - l k * eval (e10 a) Q) -
        (eval (adjEdgeMat g k (e10 b)) Q - l k * eval (e10 b) Q) = 0 := by
      rw [hQ_adj k, hQ_adj k, hQ_adj k]; ring
    -- Extract the 15 connected transitions + eigenvalue equations!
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
    -- Helper to extract clean equations via `hdiff2`!
    have m0_07 : α 0 * (l 0 - 1) = 0 := by
      have h := hdiff2 0 0 7; simp [hQ_eval, adjEdgeMat, e10] at h; linear_combination -h
    have m1_24 : α 6 * (l 1 - 1) = 0 := by
      have h := hdiff2 1 2 4; simp [hQ_eval, adjEdgeMat, e10] at h; linear_combination -h
    have m2_07 : α 0 * (l 2 - 1) = 0 := by
      have h := hdiff2 2 0 7; simp [hQ_eval, adjEdgeMat, e10] at h; linear_combination -h
    have m3_09 : α 2 * (l 3 - 1) = 0 := by
      have h := hdiff2 3 0 9; simp [hQ_eval, adjEdgeMat, e10] at h; linear_combination -h
    -- The 15 clean 2-term transition equations!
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
    -- All 15 `α m` are nonzero (if `α 0 = 0`, all 15 vanish, contradicting `Q ≠ 0`)!
    have hiff {x y c1 c2 : K} (hc1 : c1 ≠ 0) (hc2 : c2 ≠ 0) (heq : x * c1 = y * c2) :
        x = 0 ↔ y = 0 := by
      constructor <;> intro h <;> rw [h, zero_mul] at heq
      · exact (mul_eq_zero.mp heq.symm).resolve_right hc2
      · exact (mul_eq_zero.mp heq).resolve_right hc1
    have i01 : α 1 = 0 ↔ α 0 = 0 :=
      hiff (mul_ne_zero h2 (hl_ne 3)) h3 (by linear_combination t_0_1)
    have i12 : α 2 = 0 ↔ α 1 = 0 :=
      hiff (mul_ne_zero h2 (hl_ne 2)) h3 (by linear_combination t_1_2)
    have i03 : α 0 = 0 ↔ α 3 = 0 :=
      hiff (mul_ne_zero h1 (hl_ne 1)) h2 (by linear_combination t_0_3)
    have i36 : α 3 = 0 ↔ α 6 = 0 :=
      hiff (mul_ne_zero h0 (hl_ne 0)) h1 (by linear_combination t_3_6)
    have i14 : α 1 = 0 ↔ α 4 = 0 :=
      hiff (mul_ne_zero h1 (hl_ne 1)) h2 (by linear_combination t_1_4)
    have i49 : α 4 = 0 ↔ α 9 = 0 :=
      hiff (mul_ne_zero h0 (hl_ne 0)) h1 (by linear_combination t_4_9)
    have i47 : α 7 = 0 ↔ α 4 = 0 :=
      hiff (mul_ne_zero h1 (hl_ne 2)) h2 (by linear_combination t_4_7)
    have i710 : α 7 = 0 ↔ α 10 = 0 :=
      hiff (mul_ne_zero h0 (hl_ne 0)) h1 (by linear_combination t_7_10)
    have i25 : α 5 = 0 ↔ α 2 = 0 :=
      hiff (mul_ne_zero h0 (hl_ne 1)) h1 (by linear_combination t_2_5)
    have i512 : α 12 = 0 ↔ α 5 = 0 :=
      hiff (mul_ne_zero h0 (hl_ne 0)) h1 (by linear_combination t_5_12)
    have i78 : α 8 = 0 ↔ α 7 = 0 :=
      hiff (mul_ne_zero h1 (hl_ne 1)) h2 (by linear_combination t_7_8)
    have i813 : α 13 = 0 ↔ α 8 = 0 :=
      hiff (mul_ne_zero h0 (hl_ne 0)) h1 (by linear_combination t_8_13)
    have i1011 : α 11 = 0 ↔ α 10 = 0 :=
      hiff (mul_ne_zero h1 (hl_ne 1)) h2 (by linear_combination t_10_11)
    have i1114 : α 14 = 0 ↔ α 11 = 0 :=
      hiff (mul_ne_zero h0 (hl_ne 0)) h1 (by linear_combination t_11_14)
    have hα0_ne : α 0 ≠ 0 := by
      intro hα0
      have hα1 : α 1 = 0 := i01.mpr hα0
      have hα2 : α 2 = 0 := i12.mpr hα1
      have hα3 : α 3 = 0 := i03.mp hα0
      have hα6 : α 6 = 0 := i36.mp hα3
      have hα4 : α 4 = 0 := i14.mp hα1
      have hα9 : α 9 = 0 := i49.mp hα4
      have hα7 : α 7 = 0 := i47.mpr hα4
      have hα10 : α 10 = 0 := i710.mp hα7
      have hα5 : α 5 = 0 := i25.mpr hα2
      have hα12 : α 12 = 0 := i512.mpr hα5
      have hα8 : α 8 = 0 := i78.mpr hα7
      have hα13 : α 13 = 0 := i813.mpr hα8
      have hα11 : α 11 = 0 := i1011.mpr hα10
      have hα14 : α 14 = 0 := i1114.mpr hα11
      apply hQ_ne; rw [hQ_match]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      fin_cases m <;> simp [hα0, hα1, hα2, hα3, hα4, hα5, hα6, hα7, hα8, hα9, hα10, hα11, hα12, hα13, hα14]
    have hα1_ne : α 1 ≠ 0 := fun h ↦ hα0_ne (i01.mp h)
    have hα2_ne : α 2 ≠ 0 := fun h ↦ hα1_ne (i12.mp h)
    have hα3_ne : α 3 ≠ 0 := fun h ↦ hα0_ne (i03.mpr h)
    have hα6_ne : α 6 ≠ 0 := fun h ↦ hα3_ne (i36.mpr h)
    have hα5_ne : α 5 ≠ 0 := fun h ↦ hα2_ne (i25.mp h)
    have hα4_ne : α 4 ≠ 0 := fun h ↦ hα1_ne (i14.mpr h)
    have hα7_ne : α 7 ≠ 0 := fun h ↦ hα4_ne (i47.mp h)
    have hα8_ne : α 8 ≠ 0 := fun h ↦ hα7_ne (i78.mp h)
    -- Therefore `l 0 = l 1 = l 2 = l 3 = 1`!
    have hl0 : l 0 = 1 := by linear_combination (mul_eq_zero.mp m0_07).resolve_left hα0_ne
    have hl1 : l 1 = 1 := by linear_combination (mul_eq_zero.mp m1_24).resolve_left hα6_ne
    have hl2 : l 2 = 1 := by linear_combination (mul_eq_zero.mp m2_07).resolve_left hα0_ne
    have hl3 : l 3 = 1 := by linear_combination (mul_eq_zero.mp m3_09).resolve_left hα2_ne
    -- Therefore `g 2 = g 0`, `g 3 = g 1`, `g 0 ^ 2 = g 1 ^ 2`, hence `g 0 = g 1 = g 2 = g 3`!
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
    have hg01 : g 0 = g 1 := by
      rcases mul_eq_zero.mp hg01_sq with hsub | hadd
      · linear_combination hsub
      · exfalso; exact hsum (by linear_combination 2 * hadd + hg20 + hg31)
    have hg12 : g 1 = g 2 := by rw [hg20, hg01]
    have hg23 : g 2 = g 3 := by rw [hg20, hg31, hg01]
    -- All 15 `α m` equal `α 0`!
    have ha1 : α 1 = α 0 := by apply mul_right_cancel₀ h0; rw [hg20, hg31, ← hg01] at t_0_1; linear_combination t_0_1
    have ha2 : α 2 = α 0 := by apply mul_right_cancel₀ h0; rw [hg20, hg31, ← hg01, ha1] at t_1_2; linear_combination t_1_2
    have ha3 : α 3 = α 0 := by apply mul_right_cancel₀ h0; rw [hg20, ← hg01] at t_0_3; linear_combination -t_0_3
    have ha6 : α 6 = α 0 := by apply mul_right_cancel₀ h0; rw [← hg01, ha3] at t_3_6; linear_combination -t_3_6
    have ha4 : α 4 = α 0 := by apply mul_right_cancel₀ h0; rw [hg20, ← hg01, ha1] at t_1_4; linear_combination -t_1_4
    have ha9 : α 9 = α 0 := by apply mul_right_cancel₀ h0; rw [← hg01, ha4] at t_4_9; linear_combination -t_4_9
    have ha7 : α 7 = α 0 := by apply mul_right_cancel₀ h0; rw [hg20, ← hg01, ha4] at t_4_7; linear_combination t_4_7
    have ha10 : α 10 = α 0 := by apply mul_right_cancel₀ h0; rw [← hg01, ha7] at t_7_10; linear_combination -t_7_10
    have ha5 : α 5 = α 0 := by apply mul_right_cancel₀ h0; rw [← hg01, ha2] at t_2_5; linear_combination t_2_5
    have ha12 : α 12 = α 0 := by apply mul_right_cancel₀ h0; rw [← hg01, ha5] at t_5_12; linear_combination t_5_12
    have ha8 : α 8 = α 0 := by apply mul_right_cancel₀ h0; rw [hg20, ← hg01, ha7] at t_7_8; linear_combination t_7_8
    have ha13 : α 13 = α 0 := by apply mul_right_cancel₀ h0; rw [← hg01, ha8] at t_8_13; linear_combination t_8_13
    have ha11 : α 11 = α 0 := by apply mul_right_cancel₀ h0; rw [hg20, ← hg01, ha10] at t_10_11; linear_combination t_10_11
    have ha14 : α 14 = α 0 := by apply mul_right_cancel₀ h0; rw [← hg01, ha11] at t_11_14; linear_combination t_11_14
    -- Hence `Q = C (-(α 0 / g 0 ^ 2)) * aeval (A10Poly g 0) (P2Poly (g 0))` → `P = C (-(α 0 / g 0 ^ 2)) * P2Poly (g 0)`!
    refine ⟨rfl, hg01, hg12, hg23, -(α 0 / g 0 ^ 2),
      neg_ne_zero.mpr (div_ne_zero hα0_ne (pow_ne_zero 2 h0)), ?_⟩
    have hQ_eq_P2 : Q = C (-(α 0 / g 0 ^ 2)) * aeval (A10Poly g 0) (P2Poly (g 0)) := by
      refine MvPolynomial.funext fun x ↦ ?_
      rw [hQ_eval, map_mul, eval_C, eval_aeval_A10Poly, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8,
        ha9, ha10, ha11, ha12, ha13, ha14]
      simp only [P2Poly, map_sub, map_add, map_mul, map_pow, eval_C, eval_X, map_ofNat]
      dsimp [A10Mat]
      rw [← hg01, hg20, hg31, ← hg01]
      field_simp [h0]; ring
    rw [← aeval_A10InvPoly_A10Poly hg 0 P, ← hQ_def, hQ_eq_P2, map_mul, aeval_C,
      MvPolynomial.algebraMap_eq, aeval_A10InvPoly_A10Poly hg 0]

/-! ### 4. Universal 3-Line `Dr` Kills for `P_1`, `P_2`, and `P_2 / P_1` -/

/-- Extract the `W₁ ∪ W₂` part of a monomial `s : Vertex 4 →₀ ℕ`. -/
private def w12Part (s : Vertex 4 →₀ ℕ) : Vertex 4 →₀ ℕ :=
  s.filter (fun v ↦ Cube.weight v = 1 ∨ Cube.weight v = 2)

/-- Extract the `W₃` part of a monomial `s : Vertex 4 →₀ ℕ`. -/
private def w3Part (s : Vertex 4 →₀ ℕ) : Vertex 4 →₀ ℕ :=
  s.filter (fun v ↦ Cube.weight v = 3)

private theorem w12_add_w3_of_deg0 {Dr : MvPolynomial (Vertex 4) K}
    (hbot : Dr.degreeOf bot4V = 0) (htop : Dr.degreeOf top4V = 0)
    {s : Vertex 4 →₀ ℕ} (hs : s ∈ Dr.support) :
    w12Part s + w3Part s = s := by
  ext v
  simp only [Finsupp.add_apply, w12Part, w3Part, Finsupp.filter_apply]
  have hv_cases : v = bot4V ∨ (Cube.weight v = 1 ∨ Cube.weight v = 2) ∨ Cube.weight v = 3 ∨
      v = top4V := by revert v; decide
  rcases hv_cases with rfl | h12 | h3 | rfl
  · have hle := monomial_le_degreeOf bot4V hs; rw [hbot] at hle
    have h0 : s bot4V = 0 := by omega
    simp [h0]
  · rw [ite_eq_left h12, ite_eq_right (by omega), add_zero]
  · rw [ite_eq_right (by omega), ite_eq_left h3, zero_add]
  · have hle := monomial_le_degreeOf top4V hs; rw [htop] at hle
    have h0 : s top4V = 0 := by omega
    simp [h0]

private def predFace (i m : Fin 5) : Fin 4 :=
  match i, m with
  | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 2 | 0, 4 => 3
  | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 2 | 1, 4 => 3
  | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 1 | 2, 3 => 2 | 2, 4 => 3
  | 3, 0 => 0 | 3, 1 => 1 | 3, 2 => 2 | 3, 3 => 2 | 3, 4 => 3
  | 4, 0 => 0 | 4, 1 => 1 | 4, 2 => 2 | 4, 3 => 3 | 4, 4 => 3

private theorem predFace_adj_eq (b : Fin 4) (m : Fin 5) (h1 : m ≠ b.castSucc) (h2 : m ≠ b.succ) :
    predFace b.castSucc m = predFace b.succ m := by
  revert b m h1 h2; decide

private theorem exists_true_of_wt12 (v : Vertex 4) (hv : Cube.weight v = 1 ∨ Cube.weight v = 2) :
    ∃ b : Fin 4, v b = true := by
  revert v hv; decide

private def w3Fin4 (t : Vertex 4 →₀ ℕ) : Fin 4 →₀ ℕ :=
  ∑ p : Fin 4, Finsupp.single p (t (lagW3 p))

private theorem w3Fin4_apply (t : Vertex 4 →₀ ℕ) (p : Fin 4) :
    w3Fin4 t p = t (lagW3 p) := by
  unfold w3Fin4
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single p]
  · exact Finsupp.single_eq_same
  · intro q _ hqp; exact Finsupp.single_eq_of_ne (Ne.symm hqp)
  · intro h; exact absurd (Finset.mem_univ p) h

private theorem lagW3_lagW3Idx (v : Vertex 4) (h3 : Cube.weight v = 3) :
    v = lagW3 (lagW3Idx v) := by
  revert v h3; decide

private theorem succAbove_castSucc_self_s1b (b : Fin 4) :
    b.castSucc.succAbove b = b.succ := by
  revert b; decide

private theorem succAbove_succ_self_s1b (b : Fin 4) :
    b.succ.succAbove b = b.castSucc := by
  revert b; decide

private theorem succAbove_castSucc_ne_s1b (b q : Fin 4) (hqb : q ≠ b) :
    b.castSucc.succAbove q = b.succ.succAbove q ∧
    b.castSucc.succAbove q ≠ b.castSucc ∧
    b.castSucc.succAbove q ≠ b.succ ∧
    predFace b.castSucc (b.castSucc.succAbove q) = q ∧
    predFace b.succ (b.succ.succAbove q) = q := by
  revert b q hqb; decide

private theorem insertNth_false_succ_castSucc_s1b (b : Fin 4) (v₀ : Vertex 4) (hb : v₀ b = true) :
    (Fin.insertNth b.succ false v₀ : Vertex 5) b.castSucc = true := by
  revert b v₀ hb; decide

private theorem insertNth_false_injective_s1b (m : Fin 5) :
    Function.Injective (Fin.insertNth (α := fun _ ↦ Bool) m false) := by
  intro u v h
  funext k
  have h' := congrArg (Fin.removeNth m) h
  simpa using congrFun h' k

set_option maxHeartbeats 800000 in
/-- **Core Unified `Dr` Exclusion:** if `Dr ≠ 0` is independent of `bot4V`/`top4V`, vanishes when
`W₁ = W₂ = 0`, and satisfies `∑_q D_q(A_i η_3) Dr(lower4_{i↑q} η) = ∑_q D_q(A_j η_3) Dr(lower4_{j↑q} η)`
for ALL `i, j, η`, AND for EVERY `b : Fin 4` and EVERY `y₃ : Fin 4 → K` there is a specialization
`η₃ : Fin 10 → K` such that:
- `lower4_{b.succ} (embedEdge η₃)` agrees with `y₃` on `W₃`,
- `C_m(η₃) = 0` for all `m ∉ {b.castSucc, b.succ}`, and
- `C_{b.succ}(η₃) ≠ 0`,
then `False`! -/
private theorem false_of_dr_core [Infinite K]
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
    (hSpec : ∀ (b : Fin 4) (y₃ : Fin 4 → K), ∃ η₃ : Fin 10 → K,
      (∀ p : Fin 4, embedEdge η₃ (Fin.insertNth b.succ false (lagW3 p)) = y₃ p) ∧
      (∀ m : Fin 5, m ≠ b.castSucc → m ≠ b.succ →
        let qi : Fin 4 := predFace b.castSucc m
        let qj : Fin 4 := predFace b.succ m
        eval (A10Mat g b.castSucc η₃) (D qi) = eval (A10Mat g b.succ η₃) (D qj)) ∧
      eval (A10Mat g b.castSucc η₃) (D b) ≠ 0) :
    False := by
  classical
  -- Step 1: pick a monomial `s ∈ Dr.support` with `w12Part s ≠ 0`!
  have hex_s : ∃ s ∈ Dr.support, w12Part s ≠ 0 := by
    by_contra hno; push Not at hno
    apply hDr_ne
    refine MvPolynomial.funext fun y ↦ ?_
    rw [map_zero]
    let y' : Vertex 4 → K := fun v ↦ if Cube.weight v = 3 then y v else 0
    have hy' : eval y Dr = eval y' Dr := by
      rw [Dr.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [eval_monomial, eval_monomial]
      congr 1
      have hs3 : w3Part s = s := by
        have := w12_add_w3_of_deg0 hDr_bot hDr_top hs
        rw [hno s hs, zero_add] at this; exact this
      refine Finsupp.prod_congr fun v hv ↦ ?_
      have h3 : Cube.weight v = 3 := by
        rw [← hs3, w3Part, Finsupp.mem_support_iff, Finsupp.filter_apply] at hv
        by_contra hne; rw [ite_eq_right hne] at hv; exact hv rfl
      simp [y', h3]
    rw [hy']
    exact hDr_van3 y' fun v hv ↦ by dsimp only [y']; rw [ite_eq_right (by omega)]
  obtain ⟨s₀, hs₀, hs₀_12⟩ := hex_s
  obtain ⟨v₀, hv₀⟩ := Finsupp.support_nonempty_iff.mpr hs₀_12
  have hv₀_12 : Cube.weight v₀ = 1 ∨ Cube.weight v₀ = 2 := by
    rw [w12Part, Finsupp.mem_support_iff, Finsupp.filter_apply] at hv₀
    by_contra hne; rw [ite_eq_right hne] at hv₀; exact hv₀ rfl
  obtain ⟨b, hb⟩ := exists_true_of_wt12 v₀ hv₀_12
  -- Step 2: form `cPoly : MvPolynomial (Fin 4) K`, the `w12Part s₀`-coefficient of `Dr` in `W₃`!
  set s₁₂ := w12Part s₀
  let cPoly : MvPolynomial (Fin 4) K :=
    ∑ t ∈ Dr.support.filter (fun t ↦ w12Part t = s₁₂),
      monomial (w3Fin4 t) (Dr.coeff t)
  have hcPoly_ne : cPoly ≠ 0 := by
    intro h0c
    let e₃ : Fin 4 →₀ ℕ := w3Fin4 s₀
    have hcoeff := congrArg (fun F : MvPolynomial (Fin 4) K ↦ F.coeff e₃) h0c
    change cPoly.coeff e₃ = 0 at hcoeff
    rw [coeff_sum, Finset.sum_eq_single s₀] at hcoeff
    · rw [coeff_monomial, ite_eq_left rfl] at hcoeff
      exact mem_support_iff.mp hs₀ hcoeff
    · intro t ht hts₀
      rw [coeff_monomial, ite_eq_right]
      intro heq; apply hts₀
      have ht1 := (Finset.mem_filter.mp ht).1
      have ht12 := (Finset.mem_filter.mp ht).2
      rw [← w12_add_w3_of_deg0 hDr_bot hDr_top ht1, ← w12_add_w3_of_deg0 hDr_bot hDr_top hs₀, ht12]
      congr 1; ext v
      simp only [w3Part, Finsupp.filter_apply]
      split_ifs with h3
      · rw [lagW3_lagW3Idx v h3]
        have := congrFun (congrArg DFunLike.coe heq) (lagW3Idx v)
        simpa only [e₃, w3Fin4_apply] using this
      · rfl
    · intro h
      exact absurd ((Finset.mem_filter (p := fun t ↦ w12Part t = s₁₂)).mpr ⟨hs₀, rfl⟩) h
  obtain ⟨y₃, hy₃⟩ := CubeType.exists_eval_ne_zero_iff.mpr hcPoly_ne
  obtain ⟨η₃, hη₃_w3, hη₃_other, hη₃_nz⟩ := hSpec b y₃
  -- Step 3: build a polynomial in `η₁₂ : Vertex 5 → K` (fixing `V5_w3` to `η₃`), extract coeff of `s₅`!
  let i : Fin 5 := b.castSucc
  let j : Fin 5 := b.succ
  let mkEta (η₁₂ : Vertex 5 → K) : Vertex 5 → K :=
    fun u₅ ↦ if Cube.weight u₅ = 3 then embedEdge η₃ u₅
      else if Cube.weight u₅ = 1 ∨ Cube.weight u₅ = 2 then η₁₂ u₅ else 0
  have hmk_edge (η₁₂ : Vertex 5 → K) (k : Fin 10) : mkEta η₁₂ (edgeV k) = η₃ k := by
    dsimp only [mkEta]; rw [ite_eq_left (wt_edgeV k), embedEdge_apply_edgeV]
  -- Evaluate `hDr_id i j (mkEta η₁₂)`: all `m ∉ {i, j}` cancel!
  have hid_ij (η₁₂ : Vertex 5 → K) :
      eval (A10Mat g i η₃) (D b) * eval (fun v ↦ mkEta η₁₂ (Fin.insertNth j false v)) Dr =
        eval (A10Mat g j η₃) (D b) * eval (fun v ↦ mkEta η₁₂ (Fin.insertNth i false v)) Dr := by
    have h := hDr_id i j (mkEta η₁₂)
    have hfun : (fun k ↦ mkEta η₁₂ (edgeV k)) = η₃ := funext (hmk_edge η₁₂)
    rw [hfun] at h
    -- Split out `q = b` on both sides (`i.succAbove b = j` and `j.succAbove b = i`!)
    have hib : i.succAbove b = j := succAbove_castSucc_self_s1b b
    have hjb : j.succAbove b = i := succAbove_succ_self_s1b b
    have hother_q (q : Fin 4) (hqb : q ≠ b) :
        i.succAbove q = j.succAbove q ∧
        i.succAbove q ≠ i ∧ i.succAbove q ≠ j ∧
        predFace i (i.succAbove q) = q ∧ predFace j (j.succAbove q) = q :=
      succAbove_castSucc_ne_s1b b q hqb
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ b)] at h
    have hrest : ∑ q ∈ Finset.univ.erase b,
        eval (A10Mat g i η₃) (D q) * eval (fun v ↦ mkEta η₁₂ (Fin.insertNth (i.succAbove q) false v)) Dr =
        ∑ q ∈ Finset.univ.erase b,
        eval (A10Mat g j η₃) (D q) * eval (fun v ↦ mkEta η₁₂ (Fin.insertNth (j.succAbove q) false v)) Dr := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hqb := Finset.ne_of_mem_erase hq
      obtain ⟨hsucc_eq, hni, hnj, hpi, hpj⟩ := hother_q q hqb
      have hD_eq := hη₃_other (i.succAbove q) hni hnj
      dsimp only at hD_eq
      rw [hpi, hsucc_eq, hpj] at hD_eq
      rw [hD_eq, hsucc_eq]
    rw [hrest, hib, hjb] at h
    linear_combination h
  -- Rewrite `eval (fun v ↦ mkEta η₁₂ (Fin.insertNth m false v)) Dr` as `eval η₁₂ (P_m)`!
  let subPoly (m : Fin 5) (v : Vertex 4) : MvPolynomial (Vertex 5) K :=
    if Cube.weight v = 3 then C (embedEdge η₃ (Fin.insertNth m false v))
    else if Cube.weight v = 1 ∨ Cube.weight v = 2 then X (Fin.insertNth m false v)
    else 0
  have hev_sub (m : Fin 5) (η₁₂ : Vertex 5 → K) :
      eval η₁₂ (aeval (subPoly m) Dr) = eval (fun v ↦ mkEta η₁₂ (Fin.insertNth m false v)) Dr := by
    rw [eval_aeval_s1b]
    refine congrArg (fun f ↦ eval f Dr) (funext fun v ↦ ?_)
    have hwt : Cube.weight (Fin.insertNth m false v : Vertex 5) = Cube.weight v := by
      revert m v; decide
    dsimp only [subPoly, mkEta]
    rw [hwt]; split_ifs <;> simp
  have hpoly_eq : C (eval (A10Mat g i η₃) (D b)) * aeval (subPoly j) Dr =
      C (eval (A10Mat g j η₃) (D b)) * aeval (subPoly i) Dr := by
    refine MvPolynomial.funext fun η₁₂ ↦ ?_
    rw [map_mul, map_mul, eval_C, eval_C, hev_sub, hev_sub]
    exact hid_ij η₁₂
  -- Extract coefficient of `s₅ := mapDomain (Fin.insertNth j false) s₁₂`!
  let s₅ : Vertex 5 →₀ ℕ := Finsupp.mapDomain (Fin.insertNth j false) s₁₂
  have hcoeff_m (m : Fin 5) :
      (aeval (subPoly m) Dr).coeff s₅ =
        ∑ t ∈ Dr.support,
          if Finsupp.mapDomain (Fin.insertNth m false) (w12Part t) = s₅ then
            Dr.coeff t * ∏ p : Fin 4, (embedEdge η₃ (Fin.insertNth m false (lagW3 p))) ^ t (lagW3 p)
          else 0 := by
    conv_lhs => rw [Dr.as_sum, map_sum, coeff_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hmon : monomial t (Dr.coeff t) = C (Dr.coeff t) *
        (∏ v ∈ (w3Part t).support, (X v : MvPolynomial (Vertex 4) K) ^ t v) *
        (∏ v ∈ (w12Part t).support, (X v : MvPolynomial (Vertex 4) K) ^ t v) := by
      have ht_eq := (w12_add_w3_of_deg0 hDr_bot hDr_top ht).symm
      conv_lhs => arg 1; rw [ht_eq]
      rw [MvPolynomial.monomial_eq, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
      simp only [Finsupp.prod, w12Part, w3Part]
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
    have hp3 : ∏ v ∈ (w3Part t).support, aeval (subPoly m) ((X v : MvPolynomial (Vertex 4) K) ^ t v) =
        C (∏ p : Fin 4, (embedEdge η₃ (Fin.insertNth m false (lagW3 p))) ^ t (lagW3 p)) := by
      have hterm : ∀ v ∈ (w3Part t).support,
          aeval (subPoly m) ((X v : MvPolynomial (Vertex 4) K) ^ t v) =
            C ((embedEdge η₃ (Fin.insertNth m false v)) ^ t v) := fun v hv ↦ by
        have h3 : Cube.weight v = 3 := by
          rw [w3Part, Finsupp.mem_support_iff, Finsupp.filter_apply] at hv
          by_contra hne; rw [ite_eq_right hne] at hv; exact hv rfl
        rw [map_pow, aeval_X]
        dsimp only [subPoly]
        rw [ite_eq_left h3, map_pow]
      rw [Finset.prod_congr rfl hterm, ← map_prod]
      congr 1
      have hsub : (w3Part t).support ⊆ Finset.univ.image lagW3 := fun v hv ↦ by
        have h3 : Cube.weight v = 3 := by
          rw [w3Part, Finsupp.mem_support_iff, Finsupp.filter_apply] at hv
          by_contra hne; rw [ite_eq_right hne] at hv; exact hv rfl
        exact Finset.mem_image.mpr ⟨lagW3Idx v, Finset.mem_univ _, (lagW3_lagW3Idx v h3).symm⟩
      rw [Finset.prod_subset hsub]
      · rw [Finset.prod_image (fun p _ q _ h ↦ by revert p q h; decide)]
      · intro v hv hnot
        have ht0 : t v = 0 := by
          obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hv
          by_contra hne
          exact hnot (Finsupp.mem_support_iff.mpr (by rw [w3Part, Finsupp.filter_apply, ite_eq_left (wt_lagW3_eq3_s1a p)]; exact hne))
        rw [ht0, pow_zero]
    have hp12 : ∏ v ∈ (w12Part t).support, aeval (subPoly m) ((X v : MvPolynomial (Vertex 4) K) ^ t v) =
        monomial (Finsupp.mapDomain (Fin.insertNth m false) (w12Part t)) 1 := by
      have hterm : ∀ v ∈ (w12Part t).support,
          aeval (subPoly m) ((X v : MvPolynomial (Vertex 4) K) ^ t v) =
            (X (Fin.insertNth m false v)) ^ (w12Part t) v := fun v hv ↦ by
        have h12 : Cube.weight v = 1 ∨ Cube.weight v = 2 := by
          rw [w12Part, Finsupp.mem_support_iff, Finsupp.filter_apply] at hv
          by_contra hne; rw [ite_eq_right hne] at hv; exact hv rfl
        rw [map_pow, aeval_X]
        dsimp only [subPoly]
        rw [ite_eq_right (by omega), ite_eq_left h12, w12Part, Finsupp.filter_apply, ite_eq_left h12]
      rw [Finset.prod_congr rfl hterm, MvPolynomial.monomial_eq, map_one, one_mul,
        Finsupp.prod_mapDomain_index_inj (insertNth_false_injective_s1b m)]
      rfl
    rw [hp3, hp12, MvPolynomial.algebraMap_eq, ← map_mul, coeff_C_mul, coeff_monomial]
    split_ifs <;> simp
  -- On face `i`, NO `t` has `mapDomain (Fin.insertNth i false) (w12Part t) = s₅` (bit `i` of `u₀` is `true`!)
  have hi_zero : (aeval (subPoly i) Dr).coeff s₅ = 0 := by
    rw [hcoeff_m i]
    refine Finset.sum_eq_zero fun t _ ↦ ite_eq_right fun heq ↦ ?_
    let u₀ : Vertex 5 := Fin.insertNth j false v₀
    have hu₀_pos : s₅ u₀ ≠ 0 := by
      dsimp only [s₅, u₀]
      rw [Finsupp.mapDomain_apply_of_injective (insertNth_false_injective_s1b j)]
      exact Finsupp.mem_support_iff.mp hv₀
    have hu₀_i : u₀ i = true := insertNth_false_succ_castSucc_s1b b v₀ hb
    have hval := congrFun (congrArg DFunLike.coe heq) u₀
    have hnotmem : u₀ ∉ Set.range (Fin.insertNth (α := fun _ ↦ Bool) i false) := by
      rintro ⟨v, hv⟩
      have := congrFun hv i
      rw [Fin.insertNth_apply_same (α := fun _ ↦ Bool)] at this
      rw [hu₀_i] at this; exact Bool.noConfusion this
    have hlhs0 : (Finsupp.mapDomain (Fin.insertNth i false) (w12Part t)) u₀ = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ hnotmem
    rw [hlhs0] at hval
    exact hu₀_pos hval.symm
  -- On face `j`, `mapDomain (Fin.insertNth j false)` is injective, so the coeff is `eval y₃ cPoly ≠ 0`!
  have hj_eq : (aeval (subPoly j) Dr).coeff s₅ = eval y₃ cPoly := by
    rw [hcoeff_m j]
    dsimp only [cPoly]
    rw [map_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hinj : Finsupp.mapDomain (Fin.insertNth j false) (w12Part t) = s₅ ↔ w12Part t = s₁₂ :=
      ⟨fun h ↦ Finsupp.mapDomain_injective (insertNth_false_injective_s1b j) h,
       fun h ↦ by dsimp only [s₅]; rw [h]⟩
    by_cases ht12 : w12Part t = s₁₂
    · rw [ite_eq_left (hinj.mpr ht12), ite_eq_left ht12, eval_monomial]
      congr 1
      rw [Finsupp.prod]
      have hsub : (w3Fin4 t).support ⊆ Finset.univ := Finset.subset_univ _
      rw [Finset.prod_subset hsub]
      · refine Finset.prod_congr rfl fun p _ ↦ ?_
        rw [hη₃_w3 p, w3Fin4_apply]
      · intro p _ hp
        rw [Finsupp.notMem_support_iff.mp hp, pow_zero]
    · rw [ite_eq_right (mt hinj.mp ht12), ite_eq_right ht12]
  have hcf := congrArg (fun F : MvPolynomial (Vertex 5) K ↦ F.coeff s₅) hpoly_eq
  rw [coeff_C_mul, coeff_C_mul, hi_zero, hj_eq, mul_zero] at hcf
  exact mul_ne_zero hη₃_nz hy₃ hcf

/-- **3-Line `Dr` Kill for `P_1` (`D q = C (g q)`):** -/
theorem false_of_dr_P1 [Infinite K] {g : Fin 4 → K} (hg : ∀ q : Fin 4, g q ≠ 0)
    {Dr : MvPolynomial (Vertex 4) K} (hDr_ne : Dr ≠ 0)
    (hDr_bot : Dr.degreeOf bot4V = 0) (hDr_top : Dr.degreeOf top4V = 0)
    (hDr_van3 : ∀ y : Vertex 4 → K, (∀ v : Vertex 4, Cube.weight v = 1 ∨ Cube.weight v = 2 → y v = 0) →
      eval y Dr = 0)
    (hDr_id : ∀ (i j : Fin 5) (η : Vertex 5 → K),
      ∑ q : Fin 4, g q * eval (fun v ↦ η (Fin.insertNth (i.succAbove q) false v)) Dr =
        ∑ q : Fin 4, g q * eval (fun v ↦ η (Fin.insertNth (j.succAbove q) false v)) Dr) :
    False := by
  refine false_of_dr_core g (fun q ↦ C (g q)) hDr_ne hDr_bot hDr_top hDr_van3 ?_ ?_
  · intro i j η; simpa only [eval_C] using hDr_id i j η
  · intro b y₃
    let η₃ : Fin 10 → K :=
      match b with
      | 0 => ![y₃ 0, 0, 0, 0, y₃ 1, y₃ 2, y₃ 3, 0, 0, 0]
      | 1 => ![0, y₃ 0, 0, 0, y₃ 1, 0, 0, y₃ 2, y₃ 3, 0]
      | 2 => ![0, 0, y₃ 0, 0, 0, y₃ 1, 0, y₃ 2, 0, y₃ 3]
      | 3 => ![0, 0, 0, y₃ 0, 0, 0, y₃ 1, 0, y₃ 2, y₃ 3]
    refine ⟨η₃, ?_, ?_, ?_⟩
    · intro p
      have h : Fin.insertNth b.succ false (lagW3 p) = edgeV (insFalseW3Idx b.succ p) :=
        ins_false_lagW3_eq_edgeV b.succ p
      rw [h, embedEdge_apply_edgeV]
      fin_cases b <;> fin_cases p <;> rfl
    · intro m h1 h2
      dsimp only
      rw [eval_C, eval_C, predFace_adj_eq b m h1 h2]
    · rw [eval_C]; exact hg b

/-- Specialization `η₃(b, y₃, t)` with `x_{b, k} = x_{b+1, k}` for all `k ∉ {b, b+1}`,
`lower4_{b.succ} = y₃`, and the free edge `x_free = t`! -/
private def specEta3 (b : Fin 4) (y₃ : Fin 4 → K) (t : K) : Fin 10 → K :=
  match b with
  | 0 => ![y₃ 0, y₃ 1, y₃ 2, y₃ 3, y₃ 1, y₃ 2, y₃ 3, t, 0, 0]
  | 1 => ![y₃ 0, y₃ 0, t, 0, y₃ 1, y₃ 2, y₃ 3, y₃ 2, y₃ 3, 0]
  | 2 => ![t, y₃ 0, y₃ 0, 0, y₃ 1, y₃ 1, 0, y₃ 2, y₃ 3, y₃ 3]
  | 3 => ![t, 0, y₃ 0, y₃ 0, 0, y₃ 1, y₃ 1, y₃ 2, y₃ 2, y₃ 3]

private theorem specEta3_w3 (b : Fin 4) (y₃ : Fin 4 → K) (t : K) (p : Fin 4) :
    embedEdge (specEta3 b y₃ t) (Fin.insertNth b.succ false (lagW3 p)) = y₃ p := by
  rw [ins_false_lagW3_eq_edgeV b.succ p, embedEdge_apply_edgeV]
  fin_cases b <;> fin_cases p <;> rfl

/-- **3-Line `Dr` Kill for `P_2` (`g 0 = g 1 = g 2 = g 3 = g₀ ≠ 0`):** -/
theorem false_of_dr_P2 [CharZero K] {g : Fin 4 → K} {g₀ : K} (hg₀ : g₀ ≠ 0)
    (_hg_eq : ∀ q : Fin 4, g q = g₀)
    {Dr : MvPolynomial (Vertex 4) K} (hDr_ne : Dr ≠ 0)
    (hDr_bot : Dr.degreeOf bot4V = 0) (hDr_top : Dr.degreeOf top4V = 0)
    (hDr_van3 : ∀ y : Vertex 4 → K, (∀ v : Vertex 4, Cube.weight v = 1 ∨ Cube.weight v = 2 → y v = 0) →
      eval y Dr = 0)
    (hDr_id : ∀ (i j : Fin 5) (η : Vertex 5 → K),
      ∑ q : Fin 4, eval (A10Mat g i (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P2Poly g₀)) *
          eval (fun v ↦ η (Fin.insertNth (i.succAbove q) false v)) Dr =
        ∑ q : Fin 4, eval (A10Mat g j (fun k ↦ η (edgeV k))) (pderiv ⟨q.1 + 6, by omega⟩ (P2Poly g₀)) *
          eval (fun v ↦ η (Fin.insertNth (j.succAbove q) false v)) Dr) :
    False := by
  let D : Fin 4 → MvPolynomial (Fin 10) K := fun q ↦ pderiv ⟨q.1 + 6, by omega⟩ (P2Poly g₀)
  have hD_eval (q : Fin 4) (w : Fin 10 → K) :
      eval w (D q) = match q with
        | 0 => -(g₀ * (w 3 + w 4 + w 5))
        | 1 => -(g₀ * (w 1 + w 2 + w 5))
        | 2 => -(g₀ * (w 0 + w 2 + w 4))
        | 3 => -(g₀ * (w 0 + w 1 + w 3)) := by
    fin_cases q <;>
    · dsimp only [D, P2Poly]
      simp [Derivation.leibniz, pderiv_X]
      try ring
  refine false_of_dr_core g D hDr_ne hDr_bot hDr_top hDr_van3 hDr_id ?_
  intro b y₃
  -- Pick `t ∈ {0, 1}` so that `eval (A10Mat g b.castSucc (specEta3 b y₃ t)) (D b) ≠ 0`!
  have hdiff : eval (A10Mat g b.castSucc (specEta3 b y₃ 1)) (D b) -
      eval (A10Mat g b.castSucc (specEta3 b y₃ 0)) (D b) = -g₀ := by
    fin_cases b <;>
    · rw [hD_eval, hD_eval]; dsimp [A10Mat, specEta3]; ring
  have hex_t : ∃ t : K, eval (A10Mat g b.castSucc (specEta3 b y₃ t)) (D b) ≠ 0 := by
    by_cases h0 : eval (A10Mat g b.castSucc (specEta3 b y₃ 0)) (D b) ≠ 0
    · exact ⟨0, h0⟩
    · push Not at h0
      refine ⟨1, fun h1 ↦ neg_ne_zero.mpr hg₀ ?_⟩
      rw [h1, h0, sub_self] at hdiff; exact hdiff.symm
  obtain ⟨t, ht⟩ := hex_t
  refine ⟨specEta3 b y₃ t, specEta3_w3 b y₃ t, ?_, ht⟩
  intro m h1 h2
  dsimp only
  fin_cases b <;> fin_cases m <;>
    first
    | exact absurd rfl h1
    | exact absurd rfl h2
    | (rw [hD_eval, hD_eval]; dsimp [A10Mat, specEta3, predFace]; try ring)

/-- **3-Line `Dr` Kill for `P_2 / P_1` (`g 0 = g 1 = g 2 = g 3 = g₀ ≠ 0`):** -/
theorem false_of_dr_P2_P1 [CharZero K] {g : Fin 4 → K} {g₀ : K} (hg₀ : g₀ ≠ 0)
    (hg_eq : ∀ q : Fin 4, g q = g₀)
    {Dr : MvPolynomial (Vertex 4) K} (hDr_ne : Dr ≠ 0)
    (hDr_bot : Dr.degreeOf bot4V = 0) (hDr_top : Dr.degreeOf top4V = 0)
    (hDr_van3 : ∀ y : Vertex 4 → K, (∀ v : Vertex 4, Cube.weight v = 1 ∨ Cube.weight v = 2 → y v = 0) →
      eval y Dr = 0)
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
    unfold P1Poly
    rw [map_sum, Fin.sum_univ_def, hfr10]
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
    fin_cases q <;>
    · dsimp only [P2Poly]; simp [Derivation.leibniz, pderiv_X]; try ring
  have hdP1 (q : Fin 4) (w : Fin 10 → K) :
      eval w (pderiv ⟨q.1 + 6, by omega⟩ (P1Poly g)) = g₀ := by
    unfold P1Poly
    rw [map_sum, Finset.sum_eq_single ⟨q.1 + 6, by omega⟩]
    · simp only [Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul, mul_zero, add_zero,
        Pi.single_eq_same, mul_one, eval_C]
      fin_cases q <;> dsimp [uCov10] <;> exact hg_eq _
    · intro k _ hk
      simp [Derivation.leibniz, pderiv_X,
        Pi.single_eq_of_ne (M := fun _ : Fin 10 ↦ MvPolynomial (Fin 10) K) hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hD_eval (q : Fin 4) (w : Fin 10 → K) :
      eval w (D q) = eval w (P1Poly g) * eval w (pderiv ⟨q.1 + 6, by omega⟩ (P2Poly g₀)) -
        eval w (P2Poly g₀) * g₀ := by
    dsimp only [D]; rw [map_sub, map_mul, map_mul, hdP1]
  refine false_of_dr_core g D hDr_ne hDr_bot hDr_top hDr_van3 hDr_id ?_
  intro b y₃
  -- 2nd difference in `t`: `f(2) - 2 f(1) + f(0) = -2 g₀^3 ≠ 0`, so some `t ∈ {0, 1, 2}` works!
  have hdiff2 : eval (A10Mat g b.castSucc (specEta3 b y₃ 2)) (D b) -
      2 * eval (A10Mat g b.castSucc (specEta3 b y₃ 1)) (D b) +
      eval (A10Mat g b.castSucc (specEta3 b y₃ 0)) (D b) = -(2 * g₀ ^ 3) := by
    fin_cases b <;>
    · rw [hD_eval, hD_eval, hD_eval, hP1_eval, hP1_eval, hP1_eval,
        hP2_eval, hP2_eval, hP2_eval, hdP2, hdP2, hdP2]
      dsimp [A10Mat, specEta3]
      rw [hg_eq 0, hg_eq 1, hg_eq 2, hg_eq 3]; ring
  have hex_t : ∃ t : K, eval (A10Mat g b.castSucc (specEta3 b y₃ t)) (D b) ≠ 0 := by
    by_cases h0 : eval (A10Mat g b.castSucc (specEta3 b y₃ 0)) (D b) ≠ 0
    · exact ⟨0, h0⟩
    by_cases h1 : eval (A10Mat g b.castSucc (specEta3 b y₃ 1)) (D b) ≠ 0
    · exact ⟨1, h1⟩
    push Not at h0 h1
    refine ⟨2, fun h2 ↦ neg_ne_zero.mpr (mul_ne_zero two_ne_zero (pow_ne_zero 3 hg₀)) ?_⟩
    rw [h2, h1, h0] at hdiff2; linear_combination -hdiff2
  obtain ⟨t, ht⟩ := hex_t
  refine ⟨specEta3 b y₃ t, specEta3_w3 b y₃ t, ?_, ht⟩
  intro m h1 h2
  dsimp only
  fin_cases b <;> fin_cases m <;>
    first
    | exact absurd rfl h1
    | exact absurd rfl h2
    | (rw [hD_eval, hD_eval, hP1_eval, hP1_eval, hP2_eval, hP2_eval, hdP2, hdP2] <;>
       dsimp [A10Mat, specEta3, predFace] <;>
       simp only [hg_eq] <;> ring)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
