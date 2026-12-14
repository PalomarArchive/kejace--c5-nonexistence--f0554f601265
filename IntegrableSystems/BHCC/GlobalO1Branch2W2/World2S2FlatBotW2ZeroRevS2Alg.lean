module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotW2ZeroBase

/-!
# World II, Subcase S2, `FlatPropBotW2Zero`: Algebraic Proportionality Engine (`World2S2FlatBotW2ZeroRevS2Alg`)

Matrix-free, determinant-free, purely algebraic engine over any field `K` of characteristic `0`
for the quadratic 5-tuple `q5Val p q u m = p * b₁(v_m) + q * b₂(v_m)` (`m : Fin 5`) and the
associated upper 4-tuples `w5Vec p q u k = (q5Val p q u (k.succAbove m))_{m : Fin 4}`:

1. **Adjacent-pair Wronskian reduction (`wronskian_adj_of_cross`):**
   For any multiaffine `A, B : MvPolynomial (Fin 4) K`, `B(w_m) * A(w_{m+1}) = B(w_{m+1}) * A(w_m)`
   factors directly as `(q_{m+1} - q_m) * W_m(q_other) = 0`.
2. **Universal `q ≠ 0` closure (`prop_or_zero_of_q_ne_zero`):**
   Using ONLY three 1-line projective rational preimages (`u = ![0, 0, 1, t*z, t*y]`,
   `![0, 1, 0, t*z, t*y]`, `![0, 1, t*y, t*x, 0]`) + `Fin.rev` invariance, proves `W_0 = W_1 = W_2 = W_3 = 0`
   on all of `K³` for EVERY `(p, q)` with `q ≠ 0` (including `p = 0` and `p + q = 0`!), yielding:
   for multiaffine homogeneous `A` (deg `d₁`, `A ≠ 0`) and `B` (deg `d₂`, `1 ≤ d₁ ≤ d₂ ≤ 4`),
   - if `d₁ = d₂`, `∃ c : K, B = C c * A`;
   - if `d₁ < d₂`, `B = 0`.
3. **Universal `q = 0, p ≠ 0` classification (`prop_or_zero_or_twin_of_q_zero`):**
   Using the exact parametrization `(q₀, q₁, q₂, q₃, q₄) = p • (a, b, b - a, c, c - b + a)`,
   proves `W_1 = W_2 = 0` and `W_0(d, c, c - d) = W_3(a, a + d, d) = 0`, giving:
   - if `d₁ = d₂`, `∃ c : K, B = C c * A`;
   - if `d₁ < d₂`, `B = 0`, EXCEPT the sole `(d₁, d₂) = (1, 2)` twin pair
     `A = C λ * (X 0 - X 1 + X 2), B = C μ * (X 0 - X 1 + X 2) * X 3` and its `Fin.rev` twin!
4. **4-of-5-faces injectivity (`eq_zero_of_four_faces_zero`) & slope kill (`slope_eq_zero_of_shift_cross`):**
   For ALL `(p, q) ≠ (0, 0)` and ALL `d ∈ {1, 2, 3, 4}`, vanishing on any 4 of the 5 faces forces
   `P = 0`, and the `ε^{4d+1}` shifted cross equation `u_i * S_sl(w_i) * P(w_j) = u_j * S_sl(w_j) * P(w_i)`
   forces `S_sl = 0`!
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1Branch2W2

variable {K : Type*} [Field K]

/-! ### 1. Definitions, Symmetries, and Adjacent-Pair Wronskian Factoring -/

/-- The `m`-th omitted-coordinate value `p * b₁(v_m) + q * b₂(v_m)` on `u : Fin 5 → K`. -/
def q5Val (p q : K) (u : Fin 5 → K) (m : Fin 5) : K :=
  let v : Fin 4 → K := fun k ↦ u (m.succAbove k)
  p * ((v 0 - v 1) * (v 2 - v 3)) + q * ((v 0 - v 2) * (v 1 - v 3))

/-- The `k`-th upper 4-tuple `(q5Val p q u (k.succAbove m))_{m : Fin 4}`. -/
def w5Vec (p q : K) (u : Fin 5 → K) (k : Fin 5) : Fin 4 → K :=
  fun m ↦ q5Val p q u (k.succAbove m)

/-- The `m`-th multiaffine Wronskian `killVarBT m B * pderiv m A - killVarBT m A * pderiv m B` on `Fin 4`. -/
def wronskian4 (m : Fin 4) (A B : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 4) K :=
  killVarBT m B * pderiv m A - killVarBT m A * pderiv m B

private theorem rev_succAbove_alg (m : Fin 5) (k : Fin 4) :
    (m.succAbove k).rev = m.rev.succAbove k.rev := by
  revert m k; decide

private theorem succAbove_castSucc_lt_alg (m : Fin 4) (k : Fin 4) (h : k ≠ m) :
    m.castSucc.succAbove k = m.succ.succAbove k := by
  revert m k h; decide

private theorem succAbove_castSucc_self_alg (m : Fin 4) : m.castSucc.succAbove m = m.succ := by
  revert m; decide

private theorem succAbove_succ_self_alg (m : Fin 4) : m.succ.succAbove m = m.castSucc := by
  revert m; decide

theorem q5Val_add_const (p q : K) (u : Fin 5 → K) (t : K) (m : Fin 5) :
    q5Val p q (fun r ↦ u r + t) m = q5Val p q u m := by
  unfold q5Val; ring

theorem w5Vec_add_const (p q : K) (u : Fin 5 → K) (t : K) (k : Fin 5) :
    w5Vec p q (fun r ↦ u r + t) k = w5Vec p q u k := by
  funext m; exact q5Val_add_const p q u t (k.succAbove m)

theorem q5Val_comp_rev (p q : K) (u : Fin 5 → K) (m : Fin 5) :
    q5Val p q (u ∘ Fin.rev) m = q5Val p q u m.rev := by
  unfold q5Val
  simp only [Function.comp_apply, rev_succAbove_alg]
  have h0 : (0 : Fin 4).rev = 3 := by decide
  have h1 : (1 : Fin 4).rev = 2 := by decide
  have h2 : (2 : Fin 4).rev = 1 := by decide
  have h3 : (3 : Fin 4).rev = 0 := by decide
  rw [h0, h1, h2, h3]
  ring

theorem w5Vec_comp_rev (p q : K) (u : Fin 5 → K) (k : Fin 5) :
    w5Vec p q (u ∘ Fin.rev) k = w5Vec p q u k.rev ∘ Fin.rev := by
  funext m
  simp only [w5Vec, Function.comp_apply, q5Val_comp_rev, rev_succAbove_alg]

private theorem eval_eq_of_deg0_alg {σ : Type*} [DecidableEq σ] {F : MvPolynomial σ K} {m : σ}
    (hdeg : F.degreeOf m = 0) {x y : σ → K} (hxy : ∀ k, k ≠ m → x k = y k) :
    MvPolynomial.eval x F = MvPolynomial.eval y F :=
  eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hdeg hxy

private theorem degreeOf_wronskian4_self (m : Fin 4) {A B : MvPolynomial (Fin 4) K}
    (hA : A.degreeOf m ≤ 1) (hB : B.degreeOf m ≤ 1) :
    (wronskian4 m A B).degreeOf m = 0 := by
  unfold wronskian4
  refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le m _ _).trans (max_le ?_ ?_))
  · refine (degreeOf_mul_le m _ _).trans ?_
    rw [degreeOf_killVarBT_self, degreeOf_pderiv_self_eq_zero_bt hA]
  · refine (degreeOf_mul_le m _ _).trans ?_
    rw [degreeOf_killVarBT_self, degreeOf_pderiv_self_eq_zero_bt hB]

private theorem eval_cross_update_eq_wronskian4 {A B : MvPolynomial (Fin 4) K} {m : Fin 4}
    (hA : A.degreeOf m ≤ 1) (hB : B.degreeOf m ≤ 1) (x : Fin 4 → K) (a b : K) :
    MvPolynomial.eval (update x m a) B * MvPolynomial.eval (update x m b) A -
      MvPolynomial.eval (update x m b) B * MvPolynomial.eval (update x m a) A =
    (b - a) * MvPolynomial.eval x (wronskian4 m A B) := by
  have hdecA := eq_killVarBT_add_X_mul_pderiv hA
  have hdecB := eq_killVarBT_add_X_mul_pderiv hB
  have hEv (F : MvPolynomial (Fin 4) K) (hF : F.degreeOf m ≤ 1) (c : K) :
      MvPolynomial.eval (update x m c) F =
        MvPolynomial.eval x (killVarBT m F) + c * MvPolynomial.eval x (pderiv m F) := by
    have h1 := congrArg (MvPolynomial.eval (update x m c)) (eq_killVarBT_add_X_mul_pderiv hF)
    rw [map_add, map_mul, eval_X, update_self,
      eval_eq_of_deg0_alg (degreeOf_killVarBT_self m F) (fun k hk ↦ update_of_ne hk c x),
      eval_eq_of_deg0_alg (degreeOf_pderiv_self_eq_zero_bt hF) (fun k hk ↦ update_of_ne hk c x)] at h1
    exact h1
  rw [hEv A hA a, hEv A hA b, hEv B hB a, hEv B hB b]
  unfold wronskian4
  simp only [map_sub, map_mul]
  ring

private theorem w5Vec_eq_0 (p q : K) (u : Fin 5 → K) :
    w5Vec p q u 0 = ![q5Val p q u 1, q5Val p q u 2, q5Val p q u 3, q5Val p q u 4] := by
  funext i; fin_cases i <;> simp [w5Vec, Fin.succAbove]

private theorem w5Vec_eq_1 (p q : K) (u : Fin 5 → K) :
    w5Vec p q u 1 = ![q5Val p q u 0, q5Val p q u 2, q5Val p q u 3, q5Val p q u 4] := by
  funext i; fin_cases i <;> simp [w5Vec, Fin.succAbove]

private theorem w5Vec_eq_2 (p q : K) (u : Fin 5 → K) :
    w5Vec p q u 2 = ![q5Val p q u 0, q5Val p q u 1, q5Val p q u 3, q5Val p q u 4] := by
  funext i; fin_cases i <;> simp [w5Vec, Fin.succAbove]

private theorem w5Vec_eq_3 (p q : K) (u : Fin 5 → K) :
    w5Vec p q u 3 = ![q5Val p q u 0, q5Val p q u 1, q5Val p q u 2, q5Val p q u 4] := by
  funext i; fin_cases i <;> simp [w5Vec, Fin.succAbove]

private theorem w5Vec_eq_4 (p q : K) (u : Fin 5 → K) :
    w5Vec p q u 4 = ![q5Val p q u 0, q5Val p q u 1, q5Val p q u 2, q5Val p q u 3] := by
  funext i; fin_cases i <;> simp [w5Vec, Fin.succAbove]

private theorem wronskian4_adj_of_cross {A B : MvPolynomial (Fin 4) K} {m : Fin 4}
    (hA : A.degreeOf m ≤ 1) (hB : B.degreeOf m ≤ 1) {p q : K} {u : Fin 5 → K}
    (hcr : MvPolynomial.eval (w5Vec p q u m.castSucc) B * MvPolynomial.eval (w5Vec p q u m.succ) A =
      MvPolynomial.eval (w5Vec p q u m.succ) B * MvPolynomial.eval (w5Vec p q u m.castSucc) A) :
    (q5Val p q u m.castSucc - q5Val p q u m.succ) *
      MvPolynomial.eval (w5Vec p q u m.castSucc) (wronskian4 m A B) = 0 := by
  have hw0 : update (w5Vec p q u m.castSucc) m (q5Val p q u m.succ) = w5Vec p q u m.castSucc := by
    funext k
    by_cases hk : k = m
    · subst hk; simp [w5Vec]
    · rw [update_of_ne hk]
  have hw1 : update (w5Vec p q u m.castSucc) m (q5Val p q u m.castSucc) = w5Vec p q u m.succ := by
    funext k
    by_cases hk : k = m
    · subst hk; simp [w5Vec]
    · rw [update_of_ne hk]; simp [w5Vec, succAbove_castSucc_lt_alg m k hk]
  have hid := eval_cross_update_eq_wronskian4 hA hB (w5Vec p q u m.castSucc)
    (q5Val p q u m.succ) (q5Val p q u m.castSucc)
  rw [hw0, hw1, hcr, sub_self] at hid
  exact hid.symm

private theorem isHomogeneous_killVarBT_alg {σ : Type*} [DecidableEq σ] (m : σ)
    {F : MvPolynomial σ K} {d : ℕ} (hF : F.IsHomogeneous d) :
    (killVarBT m F).IsHomogeneous d := by
  intro s hs
  rw [coeff_killVarBT] at hs
  split_ifs at hs with hm
  · exact hF hs
  · exact absurd rfl hs

private theorem isHomogeneous_pderiv_alg {σ : Type*} [DecidableEq σ] (m : σ)
    {F : MvPolynomial σ K} {d : ℕ} (hF : F.IsHomogeneous d) (hd : 1 ≤ d) :
    (pderiv m F).IsHomogeneous (d - 1) := by
  intro s hs
  rw [coeff_pderiv] at hs
  have hc : F.coeff (s + Finsupp.single m 1) ≠ 0 := left_ne_zero_of_mul hs
  have hdeg := hF hc
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hdeg ⊢
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl] at hdeg
  omega

private theorem isHomogeneous_wronskian4 (m : Fin 4) {A B : MvPolynomial (Fin 4) K} {d₁ d₂ : ℕ}
    (hA : A.IsHomogeneous d₁) (hB : B.IsHomogeneous d₂) (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    (wronskian4 m A B).IsHomogeneous (d₁ + d₂ - 1) := by
  unfold wronskian4
  have h1 : (killVarBT m B * pderiv m A).IsHomogeneous (d₁ + d₂ - 1) := by
    have := (isHomogeneous_killVarBT_alg m hB).mul (isHomogeneous_pderiv_alg m hA hd₁)
    rwa [show d₂ + (d₁ - 1) = d₁ + d₂ - 1 by omega] at this
  have h2 : (killVarBT m A * pderiv m B).IsHomogeneous (d₁ + d₂ - 1) := by
    have := (isHomogeneous_killVarBT_alg m hA).mul (isHomogeneous_pderiv_alg m hB hd₂)
    rwa [show d₁ + (d₂ - 1) = d₁ + d₂ - 1 by omega] at this
  exact h1.sub h2

private theorem eval_smul_of_isHomogeneous_alg {σ : Type*} [DecidableEq σ]
    {F : MvPolynomial σ K} {d : ℕ} (hF : F.IsHomogeneous d) (c : K) (x : σ → K) :
    MvPolynomial.eval (fun i ↦ c * x i) F = c ^ d * MvPolynomial.eval x F := by
  classical
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [eval_monomial, eval_monomial]
  have hdeg : s.sum (fun _ e ↦ e) = d := by
    have h := hF (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply] using h
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [show ∑ x ∈ s.support, s x = d from hdeg]
  ring

private theorem pow_two_sub_pow_two_ne_zero [CharZero K] {a b : ℕ} (hab : a ≠ b) :
    (2 : K) ^ a - (2 : K) ^ b ≠ 0 := by
  intro h0
  have heq : ((2 ^ a : ℕ) : K) = ((2 ^ b : ℕ) : K) := by
    rw [Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    exact sub_eq_zero.mp h0
  exact hab (Nat.pow_right_injective (by norm_num : 2 ≤ 2) (Nat.cast_injective heq))

private theorem degreeOf_rename_rev_le_one {P : MvPolynomial (Fin 4) K}
    (hMA : ∀ m, P.degreeOf m ≤ 1) (m : Fin 4) :
    (rename Fin.rev P).degreeOf m ≤ 1 := by
  rw [degreeOf_le_iff]
  intro s hs
  have ht : (s.comapDomain Fin.rev Fin.rev_injective.injOn).mapDomain Fin.rev = s :=
    Finsupp.mapDomain_comapDomain Fin.rev Fin.rev_injective s (fun v _ ↦ ⟨v.rev, Fin.rev_rev v⟩)
  have hc := mem_support_iff.mp hs
  rw [← ht, coeff_rename_mapDomain Fin.rev Fin.rev_injective] at hc
  simpa [Finsupp.comapDomain_apply] using (monomial_le_degreeOf m.rev (mem_support_iff.mpr hc)).trans (hMA m.rev)

private theorem isHomogeneous_rename_rev {P : MvPolynomial (Fin 4) K} {d : ℕ}
    (hP : P.IsHomogeneous d) :
    (rename Fin.rev P).IsHomogeneous d := by
  intro s hs
  have ht : (s.comapDomain Fin.rev Fin.rev_injective.injOn).mapDomain Fin.rev = s :=
    Finsupp.mapDomain_comapDomain Fin.rev Fin.rev_injective s (fun v _ ↦ ⟨v.rev, Fin.rev_rev v⟩)
  rw [← ht, coeff_rename_mapDomain Fin.rev Fin.rev_injective] at hs
  have hdeg := hP hs
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hdeg ⊢
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hdeg ⊢
  have hsum := Equiv.sum_comp (Equiv.ofBijective Fin.rev Fin.rev_involutive.bijective) (fun v ↦ s v)
  simpa [Finsupp.comapDomain_apply] using hsum.symm.trans hdeg

private theorem eval_update_affine_alg {F : MvPolynomial (Fin 4) K} {m : Fin 4}
    (hMA : F.degreeOf m ≤ 1) (x : Fin 4 → K) (t : K) :
    MvPolynomial.eval (update x m t) F =
      MvPolynomial.eval (update x m 0) F +
        (MvPolynomial.eval (update x m 1) F - MvPolynomial.eval (update x m 0) F) * t := by
  have h1 := eval_update_of_degreeOf_le_one hMA x t
  have h2 := eval_update_of_degreeOf_le_one hMA x 1
  linear_combination h1 - t * h2

private theorem rename_rev_wronskian4 (m : Fin 4) (A B : MvPolynomial (Fin 4) K) :
    rename Fin.rev (wronskian4 m A B) = wronskian4 m.rev (rename Fin.rev A) (rename Fin.rev B) := by
  have hkill (P : MvPolynomial (Fin 4) K) :
      rename Fin.rev (killVarBT m P) = killVarBT m.rev (rename Fin.rev P) := by
    unfold killVarBT
    induction P using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, eval₂_add, hp, hq]
    | mul_X p v ih =>
      simp only [map_mul, eval₂_mul, rename_X, eval₂_X, ih]
      congr 1
      by_cases hvm : v = m
      · subst hvm; simp
      · have hne : v.rev ≠ m.rev := fun h ↦ hvm (Fin.rev_injective h)
        simp [hvm, hne]
  have hpd (P : MvPolynomial (Fin 4) K) :
      rename Fin.rev (pderiv m P) = pderiv m.rev (rename Fin.rev P) :=
    (MvPolynomial.pderiv_rename Fin.rev_injective m P).symm
  unfold wronskian4
  rw [map_sub, map_mul, map_mul, hkill, hkill, hpd, hpd]

private theorem eval_q5Val_pat1 (p q a b : K) :
    q5Val p q ![0, 0, 1, a, b] 0 = a * b * q - a * (p + q) + b * p ∧
    q5Val p q ![0, 0, 1, a, b] 1 = a * b * q - a * (p + q) + b * p ∧
    q5Val p q ![0, 0, 1, a, b] 2 = a * b * q ∧
    q5Val p q ![0, 0, 1, a, b] 3 = b * q ∧
    q5Val p q ![0, 0, 1, a, b] 4 = a * q := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (unfold q5Val; simp [Fin.succAbove]; ring)

private theorem eval_q5Val_pat2 (p q a b : K) :
    q5Val p q ![0, 1, 0, a, b] 0 = a * b * q + a * p - b * (p + q) ∧
    q5Val p q ![0, 1, 0, a, b] 1 = a * b * q ∧
    q5Val p q ![0, 1, 0, a, b] 2 = a * b * q - a * (p + q) + b * p ∧
    q5Val p q ![0, 1, 0, a, b] 3 = b * p ∧
    q5Val p q ![0, 1, 0, a, b] 4 = a * p := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (unfold q5Val; simp [Fin.succAbove]; ring)

private theorem eval_q5Val_pat3 (p q a b : K) :
    q5Val p q ![0, 1, a, b, 0] 0 = p * (1 - a) * b + q * (1 - b) * a ∧
    q5Val p q ![0, 1, a, b, 0] 1 = -(p + q) * a * b ∧
    q5Val p q ![0, 1, a, b, 0] 2 = -(p + q) * b ∧
    q5Val p q ![0, 1, a, b, 0] 3 = -(p + q) * a ∧
    q5Val p q ![0, 1, a, b, 0] 4 = a * b * q - a * (p + q) + b * p := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (unfold q5Val; simp [Fin.succAbove]; ring)

/-! ### 2. Universal `q ≠ 0` Closure (`W_0 = W_1 = W_2 = W_3 = 0`) -/

/-- For ANY `q ≠ 0`, any homogeneous multiaffine `F` of degree `d` independent of slot `1`
satisfying `(q₂ - q₁) * F(w_1 u) = 0` for all `u` vanishes identically (`F = 0`). -/
private theorem eq_zero_of_slot1_q_ne_zero [Infinite K] {p q : K} (hq : q ≠ 0)
    {F : MvPolynomial (Fin 4) K} {d : ℕ} (hF : F.IsHomogeneous d) (hdeg : F.degreeOf 1 = 0)
    (h : ∀ u : Fin 5 → K, (q5Val p q u 1 - q5Val p q u 2) * MvPolynomial.eval (w5Vec p q u 1) F = 0) :
    F = 0 := by
  let D : MvPolynomial (Fin 4) K :=
    X 2 * X 3 * (C q * X 0 + C (p + q) * X 3 - C p * X 2) * (C (p + q) * X 3 - C p * X 2)
  have hD_ne : D ≠ 0 := by
    have hlin1 : (C (p + q) * X 3 - C p * X 2 : MvPolynomial (Fin 4) K) ≠ 0 := by
      intro h0
      have h2 := congrArg (MvPolynomial.eval ![0, 0, 1, 0]) h0
      have h3 := congrArg (MvPolynomial.eval ![0, 0, 0, 1]) h0
      simp at h2 h3
      exact hq (by linear_combination h3 - h2)
    have hlin2 : (C q * X 0 + C (p + q) * X 3 - C p * X 2 : MvPolynomial (Fin 4) K) ≠ 0 := by
      intro h0
      have h1 := congrArg (MvPolynomial.eval ![1, 0, 0, 0]) h0
      simp at h1; exact hq h1
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero 2) (X_ne_zero 3)) hlin2) hlin1
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hD_ne fun x hx ↦ ?_
  simp only [D, map_mul, map_add, map_sub, eval_C, eval_X, mul_ne_zero_iff] at hx
  obtain ⟨⟨⟨hx2, hx3⟩, hnum⟩, hdiff⟩ := hx
  set t : K := (q * x 0 + (p + q) * x 3 - p * x 2) / (q * x 2 * x 3)
  have ht_ne : t ≠ 0 := div_ne_zero hnum (mul_ne_zero (mul_ne_zero hq hx2) hx3)
  have hpat := eval_q5Val_pat1 p q (t * x 3) (t * x 2)
  have hstep := h ![0, 0, 1, t * x 3, t * x 2]
  have hdiff_val : q5Val p q ![0, 0, 1, t * x 3, t * x 2] 1 -
      q5Val p q ![0, 0, 1, t * x 3, t * x 2] 2 = -(t * ((p + q) * x 3 - p * x 2)) := by
    rw [hpat.2.1, hpat.2.2.1]; ring
  have hdiff_ne : q5Val p q ![0, 0, 1, t * x 3, t * x 2] 1 -
      q5Val p q ![0, 0, 1, t * x 3, t * x 2] 2 ≠ 0 := by
    rw [hdiff_val]; exact neg_ne_zero.mpr (mul_ne_zero ht_ne hdiff)
  have hF0 : MvPolynomial.eval (w5Vec p q ![0, 0, 1, t * x 3, t * x 2] 1) F = 0 :=
    (mul_eq_zero.mp hstep).resolve_left hdiff_ne
  have hagree : MvPolynomial.eval (w5Vec p q ![0, 0, 1, t * x 3, t * x 2] 1) F =
      MvPolynomial.eval (fun i ↦ (t * q) * x i) F := by
    rw [w5Vec_eq_1]
    refine eval_eq_of_deg0_alg hdeg fun k hk ↦ ?_
    fin_cases k
    · change q5Val p q ![0, 0, 1, t * x 3, t * x 2] 0 = (t * q) * x 0
      rw [hpat.1]; dsimp only [t]; field_simp [hq, hx2, hx3]; ring
    · exact absurd rfl hk
    · change q5Val p q ![0, 0, 1, t * x 3, t * x 2] 3 = (t * q) * x 2
      rw [hpat.2.2.2.1]; ring
    · change q5Val p q ![0, 0, 1, t * x 3, t * x 2] 4 = (t * q) * x 3
      rw [hpat.2.2.2.2]; ring
  rw [hagree, eval_smul_of_isHomogeneous_alg hF] at hF0
  exact (mul_eq_zero.mp hF0).resolve_left (pow_ne_zero d (mul_ne_zero ht_ne hq))

/-- For ANY `q ≠ 0`, any homogeneous multiaffine `F` of degree `d` independent of slot `0`
satisfying `(q₀ - q₁) * F(w_0 u) = 0` for all `u` vanishes identically (`F = 0`). -/
private theorem eq_zero_of_slot0_q_ne_zero [Infinite K] {p q : K} (hq : q ≠ 0)
    {F : MvPolynomial (Fin 4) K} {d : ℕ} (hF : F.IsHomogeneous d) (hdeg : F.degreeOf 0 = 0)
    (h : ∀ u : Fin 5 → K, (q5Val p q u 0 - q5Val p q u 1) * MvPolynomial.eval (w5Vec p q u 0) F = 0) :
    F = 0 := by
  by_cases hp : p ≠ 0
  · let D : MvPolynomial (Fin 4) K :=
      X 2 * X 3 * (C p * X 1 + C (p + q) * X 3 - C p * X 2) * (C p * X 3 - C (p + q) * X 2)
    have hD_ne : D ≠ 0 := by
      have hlin1 : (C p * X 3 - C (p + q) * X 2 : MvPolynomial (Fin 4) K) ≠ 0 := by
        intro h0
        have h3 := congrArg (MvPolynomial.eval ![0, 0, 0, 1]) h0
        simp at h3; exact hp h3
      have hlin2 : (C p * X 1 + C (p + q) * X 3 - C p * X 2 : MvPolynomial (Fin 4) K) ≠ 0 := by
        intro h0
        have h1 := congrArg (MvPolynomial.eval ![0, 1, 0, 0]) h0
        simp at h1; exact hp h1
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero 2) (X_ne_zero 3)) hlin2) hlin1
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hD_ne fun x hx ↦ ?_
    simp only [D, map_mul, map_add, map_sub, eval_C, eval_X, mul_ne_zero_iff] at hx
    obtain ⟨⟨⟨hx2, hx3⟩, hnum⟩, hdiff⟩ := hx
    set t : K := (p * x 1 + (p + q) * x 3 - p * x 2) / (q * x 2 * x 3)
    have ht_ne : t ≠ 0 := div_ne_zero hnum (mul_ne_zero (mul_ne_zero hq hx2) hx3)
    have hpat := eval_q5Val_pat2 p q (t * x 3) (t * x 2)
    have hstep := h ![0, 1, 0, t * x 3, t * x 2]
    have hdiff_val : q5Val p q ![0, 1, 0, t * x 3, t * x 2] 0 -
        q5Val p q ![0, 1, 0, t * x 3, t * x 2] 1 = t * (p * x 3 - (p + q) * x 2) := by
      rw [hpat.1, hpat.2.1]; ring
    have hdiff_ne : q5Val p q ![0, 1, 0, t * x 3, t * x 2] 0 -
        q5Val p q ![0, 1, 0, t * x 3, t * x 2] 1 ≠ 0 := by
      rw [hdiff_val]; exact mul_ne_zero ht_ne hdiff
    have hF0 : MvPolynomial.eval (w5Vec p q ![0, 1, 0, t * x 3, t * x 2] 0) F = 0 :=
      (mul_eq_zero.mp hstep).resolve_left hdiff_ne
    have hagree : MvPolynomial.eval (w5Vec p q ![0, 1, 0, t * x 3, t * x 2] 0) F =
        MvPolynomial.eval (fun i ↦ (t * p) * x i) F := by
      rw [w5Vec_eq_0]
      refine eval_eq_of_deg0_alg hdeg fun k hk ↦ ?_
      fin_cases k
      · exact absurd rfl hk
      · change q5Val p q ![0, 1, 0, t * x 3, t * x 2] 2 = (t * p) * x 1
        rw [hpat.2.2.1]; dsimp only [t]; field_simp [hq, hx2, hx3]; ring
      · change q5Val p q ![0, 1, 0, t * x 3, t * x 2] 3 = (t * p) * x 2
        rw [hpat.2.2.2.1]; ring
      · change q5Val p q ![0, 1, 0, t * x 3, t * x 2] 4 = (t * p) * x 3
        rw [hpat.2.2.2.2]; ring
    rw [hagree, eval_smul_of_isHomogeneous_alg hF] at hF0
    exact (mul_eq_zero.mp hF0).resolve_left (pow_ne_zero d (mul_ne_zero ht_ne hp))
  · push Not at hp
    have hpq : p + q ≠ 0 := by rwa [hp, zero_add]
    let D : MvPolynomial (Fin 4) K :=
      X 1 * X 2 * (-(C (p + q) * X 3) + C (p + q) * X 2 - C p * X 1) * (C q * X 2 + C p * X 1)
    have hD_ne : D ≠ 0 := by
      have hlin1 : (C q * X 2 + C p * X 1 : MvPolynomial (Fin 4) K) ≠ 0 := by
        intro h0
        have h2 := congrArg (MvPolynomial.eval ![0, 0, 1, 0]) h0
        simp at h2; exact hq h2
      have hlin2 : (-(C (p + q) * X 3) + C (p + q) * X 2 - C p * X 1 : MvPolynomial (Fin 4) K) ≠ 0 := by
        intro h0
        have h3 := congrArg (MvPolynomial.eval ![0, 0, 0, 1]) h0
        simp at h3; exact hpq (by linear_combination -h3)
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (X_ne_zero 1) (X_ne_zero 2)) hlin2) hlin1
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hD_ne fun x hx ↦ ?_
    simp only [D, map_mul, map_add, map_sub, map_neg, eval_C, eval_X, mul_ne_zero_iff] at hx
    obtain ⟨⟨⟨hx1, hx2⟩, hnum⟩, hdiff⟩ := hx
    set t : K := (-(p + q) * x 3 + (p + q) * x 2 - p * x 1) / (q * x 1 * x 2)
    have ht_ne : t ≠ 0 := div_ne_zero (fun h0 ↦ hnum (by linear_combination h0)) (mul_ne_zero (mul_ne_zero hq hx1) hx2)
    have hpat := eval_q5Val_pat3 p q (t * x 2) (t * x 1)
    have hstep := h ![0, 1, t * x 2, t * x 1, 0]
    have hdiff_val : q5Val p q ![0, 1, t * x 2, t * x 1, 0] 0 -
        q5Val p q ![0, 1, t * x 2, t * x 1, 0] 1 = t * (q * x 2 + p * x 1) := by
      rw [hpat.1, hpat.2.1]; ring
    have hdiff_ne : q5Val p q ![0, 1, t * x 2, t * x 1, 0] 0 -
        q5Val p q ![0, 1, t * x 2, t * x 1, 0] 1 ≠ 0 := by
      rw [hdiff_val]; exact mul_ne_zero ht_ne hdiff
    have hF0 : MvPolynomial.eval (w5Vec p q ![0, 1, t * x 2, t * x 1, 0] 0) F = 0 :=
      (mul_eq_zero.mp hstep).resolve_left hdiff_ne
    have hagree : MvPolynomial.eval (w5Vec p q ![0, 1, t * x 2, t * x 1, 0] 0) F =
        MvPolynomial.eval (fun i ↦ (-(t * (p + q))) * x i) F := by
      rw [w5Vec_eq_0]
      refine eval_eq_of_deg0_alg hdeg fun k hk ↦ ?_
      fin_cases k
      · exact absurd rfl hk
      · change q5Val p q ![0, 1, t * x 2, t * x 1, 0] 2 = (-(t * (p + q))) * x 1
        rw [hpat.2.2.1]; ring
      · change q5Val p q ![0, 1, t * x 2, t * x 1, 0] 3 = (-(t * (p + q))) * x 2
        rw [hpat.2.2.2.1]; ring
      · change q5Val p q ![0, 1, t * x 2, t * x 1, 0] 4 = (-(t * (p + q))) * x 3
        rw [hpat.2.2.2.2]; dsimp only [t]; field_simp [hq, hx1, hx2]; ring
    rw [hagree, eval_smul_of_isHomogeneous_alg hF] at hF0
    exact (mul_eq_zero.mp hF0).resolve_left (pow_ne_zero d (neg_ne_zero.mpr (mul_ne_zero ht_ne hpq)))

/-- Coordinate-swap invariance from `wronskian4 m A B = 0`. -/
private theorem eval_cross_update_of_wronskian4_zero {A B : MvPolynomial (Fin 4) K} {m : Fin 4}
    (hA : A.degreeOf m ≤ 1) (hB : B.degreeOf m ≤ 1) (hW : wronskian4 m A B = 0)
    (x : Fin 4 → K) (a b : K) :
    MvPolynomial.eval (update x m a) B * MvPolynomial.eval (update x m b) A =
      MvPolynomial.eval (update x m b) B * MvPolynomial.eval (update x m a) A := by
  have hid := eval_cross_update_eq_wronskian4 hA hB x a b
  rw [hW, map_zero, mul_zero] at hid
  exact sub_eq_zero.mp hid

/-- 2-coordinate chaining on slots `1, 2` (from `W_1 = 0` and `W_2 = 0`). -/
private theorem eval_cross_slots12_of_W12 [Infinite K] {A B : MvPolynomial (Fin 4) K}
    (hMA_A : ∀ m, A.degreeOf m ≤ 1) (hMA_B : ∀ m, B.degreeOf m ≤ 1)
    (hW1 : wronskian4 1 A B = 0) (hW2 : wronskian4 2 A B = 0) (hA_ne : A ≠ 0)
    (x0 x1 x2 x3 y1 y2 : K) :
    MvPolynomial.eval ![x0, x1, x2, x3] B * MvPolynomial.eval ![x0, y1, y2, x3] A =
      MvPolynomial.eval ![x0, y1, y2, x3] B * MvPolynomial.eval ![x0, x1, x2, x3] A := by
  let f1 : Fin 4 → Fin 6 := ![0, 1, 2, 3]
  let f2 : Fin 4 → Fin 6 := ![0, 4, 2, 3]
  let f3 : Fin 4 → Fin 6 := ![0, 4, 5, 3]
  let P : MvPolynomial (Fin 6) K := rename f1 B * rename f3 A - rename f3 B * rename f1 A
  have hprod : P * rename f2 A = 0 := by
    refine MvPolynomial.funext fun z ↦ ?_
    rw [map_zero, map_mul, map_sub, map_mul, map_mul]
    simp only [eval_rename]
    have hc1 : (z ∘ f1) = ![z 0, z 1, z 2, z 3] := by funext i; fin_cases i <;> rfl
    have hc2 : (z ∘ f2) = ![z 0, z 4, z 2, z 3] := by funext i; fin_cases i <;> rfl
    have hc3 : (z ∘ f3) = ![z 0, z 4, z 5, z 3] := by funext i; fin_cases i <;> rfl
    rw [hc1, hc2, hc3]
    have hs1 : MvPolynomial.eval ![z 0, z 1, z 2, z 3] B * MvPolynomial.eval ![z 0, z 4, z 2, z 3] A =
        MvPolynomial.eval ![z 0, z 4, z 2, z 3] B * MvPolynomial.eval ![z 0, z 1, z 2, z 3] A := by
      have h := eval_cross_update_of_wronskian4_zero (hMA_A 1) (hMA_B 1) hW1 ![z 0, z 1, z 2, z 3] (z 1) (z 4)
      have hu1 : update ![z 0, z 1, z 2, z 3] 1 (z 1) = ![z 0, z 1, z 2, z 3] := by
        funext i; fin_cases i <;> rfl
      have hu2 : update ![z 0, z 1, z 2, z 3] 1 (z 4) = ![z 0, z 4, z 2, z 3] := by
        funext i; fin_cases i <;> rfl
      rwa [hu1, hu2] at h
    have hs2 : MvPolynomial.eval ![z 0, z 4, z 2, z 3] B * MvPolynomial.eval ![z 0, z 4, z 5, z 3] A =
        MvPolynomial.eval ![z 0, z 4, z 5, z 3] B * MvPolynomial.eval ![z 0, z 4, z 2, z 3] A := by
      have h := eval_cross_update_of_wronskian4_zero (hMA_A 2) (hMA_B 2) hW2 ![z 0, z 4, z 2, z 3] (z 2) (z 5)
      have hu1 : update ![z 0, z 4, z 2, z 3] 2 (z 2) = ![z 0, z 4, z 2, z 3] := by
        funext i; fin_cases i <;> rfl
      have hu2 : update ![z 0, z 4, z 2, z 3] 2 (z 5) = ![z 0, z 4, z 5, z 3] := by
        funext i; fin_cases i <;> rfl
      rwa [hu1, hu2] at h
    linear_combination MvPolynomial.eval ![z 0, z 4, z 5, z 3] A * hs1 +
      MvPolynomial.eval ![z 0, z 1, z 2, z 3] A * hs2
  have hf2_inj : Function.Injective f2 := by decide
  have hA2_ne : rename f2 A ≠ 0 := fun h0 ↦
    hA_ne (MvPolynomial.rename_injective f2 hf2_inj (h0.trans (map_zero _).symm))
  have hP0 : P = 0 := (mul_eq_zero.mp hprod).resolve_right hA2_ne
  have hev := congrArg (MvPolynomial.eval ![x0, x1, x2, x3, y1, y2]) hP0
  simp only [P, map_zero, map_sub, map_mul, eval_rename] at hev
  have hc1 : ((![x0, x1, x2, x3, y1, y2] : Fin 6 → K) ∘ f1) = ![x0, x1, x2, x3] := by
    funext i; fin_cases i <;> rfl
  have hc3 : ((![x0, x1, x2, x3, y1, y2] : Fin 6 → K) ∘ f3) = ![x0, y1, y2, x3] := by
    funext i; fin_cases i <;> rfl
  rw [hc1, hc3] at hev
  exact sub_eq_zero.mp hev

/-- Full 4-coordinate chaining: `W_0 = W_1 = W_2 = W_3 = 0` and `A ≠ 0` imply global proportionality! -/
private theorem eval_cross_all_of_W0123 [Infinite K] {A B : MvPolynomial (Fin 4) K}
    (hMA_A : ∀ m, A.degreeOf m ≤ 1) (hMA_B : ∀ m, B.degreeOf m ≤ 1)
    (hW : ∀ m : Fin 4, wronskian4 m A B = 0) (hA_ne : A ≠ 0) (x y : Fin 4 → K) :
    MvPolynomial.eval x B * MvPolynomial.eval y A =
      MvPolynomial.eval y B * MvPolynomial.eval x A := by
  let g0 : Fin 4 → Fin 8 := ![0, 1, 2, 3]
  let g1 : Fin 4 → Fin 8 := ![4, 1, 2, 3]
  let g2 : Fin 4 → Fin 8 := ![4, 5, 6, 3]
  let g3 : Fin 4 → Fin 8 := ![4, 5, 6, 7]
  let P : MvPolynomial (Fin 8) K := rename g0 B * rename g3 A - rename g3 B * rename g0 A
  have hprod : P * rename g1 A * rename g2 A = 0 := by
    refine MvPolynomial.funext fun z ↦ ?_
    rw [map_zero, map_mul, map_mul, map_sub, map_mul, map_mul]
    simp only [eval_rename]
    have h0 : (z ∘ g0) = ![z 0, z 1, z 2, z 3] := by funext i; fin_cases i <;> rfl
    have h1 : (z ∘ g1) = ![z 4, z 1, z 2, z 3] := by funext i; fin_cases i <;> rfl
    have h2 : (z ∘ g2) = ![z 4, z 5, z 6, z 3] := by funext i; fin_cases i <;> rfl
    have h3 : (z ∘ g3) = ![z 4, z 5, z 6, z 7] := by funext i; fin_cases i <;> rfl
    rw [h0, h1, h2, h3]
    have hs0 : MvPolynomial.eval ![z 0, z 1, z 2, z 3] B * MvPolynomial.eval ![z 4, z 1, z 2, z 3] A =
        MvPolynomial.eval ![z 4, z 1, z 2, z 3] B * MvPolynomial.eval ![z 0, z 1, z 2, z 3] A := by
      have h := eval_cross_update_of_wronskian4_zero (hMA_A 0) (hMA_B 0) (hW 0) ![z 0, z 1, z 2, z 3] (z 0) (z 4)
      have hu1 : update ![z 0, z 1, z 2, z 3] 0 (z 0) = ![z 0, z 1, z 2, z 3] := by funext i; fin_cases i <;> rfl
      have hu2 : update ![z 0, z 1, z 2, z 3] 0 (z 4) = ![z 4, z 1, z 2, z 3] := by funext i; fin_cases i <;> rfl
      rwa [hu1, hu2] at h
    have hs12 := eval_cross_slots12_of_W12 hMA_A hMA_B (hW 1) (hW 2) hA_ne (z 4) (z 1) (z 2) (z 3) (z 5) (z 6)
    have hs3 : MvPolynomial.eval ![z 4, z 5, z 6, z 3] B * MvPolynomial.eval ![z 4, z 5, z 6, z 7] A =
        MvPolynomial.eval ![z 4, z 5, z 6, z 7] B * MvPolynomial.eval ![z 4, z 5, z 6, z 3] A := by
      have h := eval_cross_update_of_wronskian4_zero (hMA_A 3) (hMA_B 3) (hW 3) ![z 4, z 5, z 6, z 3] (z 3) (z 7)
      have hu1 : update ![z 4, z 5, z 6, z 3] 3 (z 3) = ![z 4, z 5, z 6, z 3] := by funext i; fin_cases i <;> rfl
      have hu2 : update ![z 4, z 5, z 6, z 3] 3 (z 7) = ![z 4, z 5, z 6, z 7] := by funext i; fin_cases i <;> rfl
      rwa [hu1, hu2] at h
    linear_combination
      MvPolynomial.eval ![z 4, z 5, z 6, z 7] A * MvPolynomial.eval ![z 4, z 5, z 6, z 3] A * hs0 +
      MvPolynomial.eval ![z 0, z 1, z 2, z 3] A * MvPolynomial.eval ![z 4, z 5, z 6, z 7] A * hs12 +
      MvPolynomial.eval ![z 0, z 1, z 2, z 3] A * MvPolynomial.eval ![z 4, z 1, z 2, z 3] A * hs3
  have hg1_inj : Function.Injective g1 := by decide
  have hg2_inj : Function.Injective g2 := by decide
  have hA1_ne : rename g1 A ≠ 0 := fun h0 ↦
    hA_ne (MvPolynomial.rename_injective g1 hg1_inj (h0.trans (map_zero _).symm))
  have hA2_ne : rename g2 A ≠ 0 := fun h0 ↦
    hA_ne (MvPolynomial.rename_injective g2 hg2_inj (h0.trans (map_zero _).symm))
  have hP0 : P = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hA2_ne)).resolve_right hA1_ne
  have hev := congrArg (MvPolynomial.eval ![x 0, x 1, x 2, x 3, y 0, y 1, y 2, y 3]) hP0
  simp only [P, map_zero, map_sub, map_mul, eval_rename] at hev
  have hx0 : ((![x 0, x 1, x 2, x 3, y 0, y 1, y 2, y 3] : Fin 8 → K) ∘ g0) = x := by
    funext i; fin_cases i <;> rfl
  have hy0 : ((![x 0, x 1, x 2, x 3, y 0, y 1, y 2, y 3] : Fin 8 → K) ∘ g3) = y := by
    funext i; fin_cases i <;> rfl
  rw [hx0, hy0] at hev
  exact sub_eq_zero.mp hev

private theorem prop_or_zero_of_eval_cross_all [CharZero K] {A B : MvPolynomial (Fin 4) K}
    {d₁ d₂ : ℕ} (hA : A.IsHomogeneous d₁) (hB : B.IsHomogeneous d₂) (hA_ne : A ≠ 0)
    (hcr : ∀ x y : Fin 4 → K, MvPolynomial.eval x B * MvPolynomial.eval y A =
      MvPolynomial.eval y B * MvPolynomial.eval x A) :
    (d₁ = d₂ → ∃ c : K, B = C c * A) ∧ (d₁ ≠ d₂ → B = 0) := by
  obtain ⟨x₀, hx₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hA_ne
  constructor
  · intro _
    refine ⟨MvPolynomial.eval x₀ B / MvPolynomial.eval x₀ A, MvPolynomial.funext fun y ↦ ?_⟩
    rw [map_mul, eval_C]
    have h := hcr y x₀
    field_simp [hx₀]; linear_combination h
  · intro hne
    have h2 : MvPolynomial.eval (fun i ↦ (2 : K) * x₀ i) B * MvPolynomial.eval x₀ A =
        MvPolynomial.eval x₀ B * MvPolynomial.eval (fun i ↦ (2 : K) * x₀ i) A := hcr _ x₀
    rw [eval_smul_of_isHomogeneous_alg hB, eval_smul_of_isHomogeneous_alg hA] at h2
    have hpow_ne : ((2 : K) ^ d₂ - (2 : K) ^ d₁) ≠ 0 :=
      pow_two_sub_pow_two_ne_zero (Ne.symm hne)
    have hfac : ((2 : K) ^ d₂ - (2 : K) ^ d₁) * (MvPolynomial.eval x₀ B * MvPolynomial.eval x₀ A) = 0 := by
      linear_combination h2
    have hBx₀ : MvPolynomial.eval x₀ B = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hpow_ne)).resolve_right hx₀
    refine MvPolynomial.funext fun y ↦ ?_
    rw [map_zero]
    have h := hcr y x₀
    rw [hBx₀, zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_right hx₀

set_option maxHeartbeats 600000 in
/-- **Master `q ≠ 0` Proportionality & Cross-Degree Kill Theorem:**
holds for EVERY `(p, q)` with `q ≠ 0` and ALL degrees `1 ≤ d₁, d₂ ≤ 4` simultaneously! -/
theorem prop_or_zero_of_q_ne_zero [CharZero K] {p q : K} (hq : q ≠ 0)
    {A B : MvPolynomial (Fin 4) K} {d₁ d₂ : ℕ}
    (hMA_A : ∀ m, A.degreeOf m ≤ 1) (hMA_B : ∀ m, B.degreeOf m ≤ 1)
    (hA : A.IsHomogeneous d₁) (hB : B.IsHomogeneous d₂)
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) (hA_ne : A ≠ 0)
    (hcr : ∀ (u : Fin 5 → K) (i j : Fin 5),
      MvPolynomial.eval (w5Vec p q u i) B * MvPolynomial.eval (w5Vec p q u j) A =
        MvPolynomial.eval (w5Vec p q u j) B * MvPolynomial.eval (w5Vec p q u i) A) :
    (d₁ = d₂ → ∃ c : K, B = C c * A) ∧ (d₁ ≠ d₂ → B = 0) := by
  have hW0 : wronskian4 0 A B = 0 :=
    eq_zero_of_slot0_q_ne_zero hq (isHomogeneous_wronskian4 0 hA hB hd₁ hd₂)
      (degreeOf_wronskian4_self 0 (hMA_A 0) (hMA_B 0))
      (fun u ↦ wronskian4_adj_of_cross (hMA_A 0) (hMA_B 0) (hcr u 0 1))
  have hW1 : wronskian4 1 A B = 0 :=
    eq_zero_of_slot1_q_ne_zero hq (isHomogeneous_wronskian4 1 hA hB hd₁ hd₂)
      (degreeOf_wronskian4_self 1 (hMA_A 1) (hMA_B 1))
      (fun u ↦ wronskian4_adj_of_cross (hMA_A 1) (hMA_B 1) (hcr u 1 2))
  -- Transport `W_0, W_1` via `Fin.rev` to get `W_3, W_2`!
  have hcr_rev : ∀ (u : Fin 5 → K) (i j : Fin 5),
      MvPolynomial.eval (w5Vec p q u i) (rename Fin.rev B) *
        MvPolynomial.eval (w5Vec p q u j) (rename Fin.rev A) =
      MvPolynomial.eval (w5Vec p q u j) (rename Fin.rev B) *
        MvPolynomial.eval (w5Vec p q u i) (rename Fin.rev A) := by
    intro u i j
    simp only [eval_rename]
    have h1 := hcr (u ∘ Fin.rev) i.rev j.rev
    simp only [w5Vec_comp_rev, Fin.rev_rev] at h1
    exact h1
  have hW0_rev : wronskian4 0 (rename Fin.rev A) (rename Fin.rev B) = 0 :=
    eq_zero_of_slot0_q_ne_zero hq
      (isHomogeneous_wronskian4 0 (isHomogeneous_rename_rev hA) (isHomogeneous_rename_rev hB) hd₁ hd₂)
      (degreeOf_wronskian4_self 0 (degreeOf_rename_rev_le_one hMA_A 0) (degreeOf_rename_rev_le_one hMA_B 0))
      (fun u ↦ wronskian4_adj_of_cross (degreeOf_rename_rev_le_one hMA_A 0) (degreeOf_rename_rev_le_one hMA_B 0) (hcr_rev u 0 1))
  have hW1_rev : wronskian4 1 (rename Fin.rev A) (rename Fin.rev B) = 0 :=
    eq_zero_of_slot1_q_ne_zero hq
      (isHomogeneous_wronskian4 1 (isHomogeneous_rename_rev hA) (isHomogeneous_rename_rev hB) hd₁ hd₂)
      (degreeOf_wronskian4_self 1 (degreeOf_rename_rev_le_one hMA_A 1) (degreeOf_rename_rev_le_one hMA_B 1))
      (fun u ↦ wronskian4_adj_of_cross (degreeOf_rename_rev_le_one hMA_A 1) (degreeOf_rename_rev_le_one hMA_B 1) (hcr_rev u 1 2))
  have hW3 : wronskian4 3 A B = 0 := by
    have h := rename_rev_wronskian4 3 A B
    rw [show (3 : Fin 4).rev = 0 by decide, hW0_rev] at h
    exact MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h.trans (map_zero _).symm)
  have hW2 : wronskian4 2 A B = 0 := by
    have h := rename_rev_wronskian4 2 A B
    rw [show (2 : Fin 4).rev = 1 by decide, hW1_rev] at h
    exact MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h.trans (map_zero _).symm)
  have hW : ∀ m : Fin 4, wronskian4 m A B = 0 := fun m ↦ by
    fin_cases m <;> assumption
  exact prop_or_zero_of_eval_cross_all hA hB hA_ne (eval_cross_all_of_W0123 hMA_A hMA_B hW hA_ne)

/-! ### 3. Universal `q = 0, p ≠ 0` Classification (Exact `(1, 0)` Twin Structure!) -/

/-- Exact surjection at `q = 0`: for every `(a, b, c) ∈ K³` with `d := b - a ≠ 0`,
`u = ![0, 1, b/d, c + b/d - d, c + b/d]` achieves `(q₀, q₁, q₂, q₃, q₄) = p • (a, b, b - a, c, c - b + a)`. -/
private theorem q5Val_q_zero_param (p a b c : K) (hd : b - a ≠ 0) :
    let d := b - a
    let u : Fin 5 → K := ![0, 1, b / d, c + b / d - d, c + b / d]
    q5Val p 0 u 0 = p * a ∧ q5Val p 0 u 1 = p * b ∧ q5Val p 0 u 2 = p * d ∧
    q5Val p 0 u 3 = p * c ∧ q5Val p 0 u 4 = p * (c - d) := by
  intro d u
  have hd' : d ≠ 0 := hd
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (unfold q5Val; dsimp only; rw [zero_mul, add_zero]; congr 1; simp [u, Fin.succAbove]; try (field_simp [hd']; try ring))

/-- Every multiaffine homogeneous polynomial on `Fin 4` of degree `d ∈ {1, 2, 3, 4}` vanishing on
`(a, a + d, d, x₃)` is either `0`, `C λ * (X 0 - X 1 + X 2)` (`d = 1`), or
`C λ * (X 0 - X 1 + X 2) * X 3` (`d = 2`)! -/
private theorem eq_twin_of_eval_AL_zero [CharZero K] {A : MvPolynomial (Fin 4) K} {d : ℕ}
    (hMA : ∀ m, A.degreeOf m ≤ 1) (hA : A.IsHomogeneous d) (hd : 1 ≤ d)
    (hAL : ∀ a t x3 : K, MvPolynomial.eval ![a, a + t, t, x3] A = 0) :
    A = 0 ∨
    (d = 1 ∧ ∃ c : K, A = C c * (X 0 - X 1 + X 2)) ∨
    (d = 2 ∧ ∃ c : K, A = C c * (X 0 - X 1 + X 2) * X 3) := by
  -- Expand `A` explicitly in the multiaffine basis of degree `d`!
  have h16 (P : MvPolynomial (Fin 4) K) (hP : ∀ m, P.degreeOf m ≤ 1) :
      P = ∑ S : Finset (Fin 4), C (P.coeff (S.sum fun i ↦ Finsupp.single i (1 : ℕ))) *
        ∏ i ∈ S, X i := by
    classical
    ext s
    rw [coeff_sum]
    by_cases hs : ∀ i : Fin 4, s i ≤ 1
    · set S₀ : Finset (Fin 4) := Finset.univ.filter (fun i ↦ s i = 1)
      have hs_eq : s = S₀.sum fun i ↦ Finsupp.single i (1 : ℕ) := by
        ext i
        simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, S₀]
        have hi := hs i
        by_cases h1 : s i = 1
        · rw [Finset.sum_eq_single i]
          · simp [h1]
          · intro j _ hji; exact ite_eq_right fun h ↦ absurd h hji
          · intro hni; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩) hni
        · have h0 : s i = 0 := by omega
          rw [h0]; symm
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hji : j ≠ i := fun h ↦ by subst h; exact h1 (Finset.mem_filter.mp hj).2
          exact ite_eq_right fun h ↦ absurd h hji
      have hterm (S : Finset (Fin 4)) :
          (C (P.coeff (S.sum fun i ↦ Finsupp.single i (1 : ℕ))) * ∏ i ∈ S, X i : MvPolynomial (Fin 4) K) =
            monomial (S.sum fun i ↦ Finsupp.single i (1 : ℕ)) (P.coeff (S.sum fun i ↦ Finsupp.single i (1 : ℕ))) := by
        rw [monomial_eq]; congr 1
        rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        have hval (i : Fin 4) : (S.sum fun j ↦ Finsupp.single j (1 : ℕ)) i = if i ∈ S then 1 else 0 := by
          simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
          by_cases hi : i ∈ S
          · simp only [hi, ↓reduceIte]
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji; exact ite_eq_right fun h ↦ absurd h hji
            · intro hni; exact absurd hi hni
          · simp only [hi, ↓reduceIte]
            refine Finset.sum_eq_zero fun j hj ↦ ite_eq_right (fun (h : j = i) ↦ absurd (h ▸ hj) hi)
        simp_rw [hval]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ i ∈ S)]
        have h1 : (∏ x ∈ Finset.univ.filter (fun i ↦ i ∈ S), (X x : MvPolynomial (Fin 4) K) ^ (if x ∈ S then 1 else 0)) =
            ∏ x ∈ S, X x := by
          rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
          refine Finset.prod_congr rfl fun i hi ↦ by simp [hi]
        have h2 : (∏ x ∈ Finset.univ.filter (fun i ↦ ¬ i ∈ S), (X x : MvPolynomial (Fin 4) K) ^ (if x ∈ S then 1 else 0)) = 1 :=
          Finset.prod_eq_one fun i hi ↦ by simp [(Finset.mem_filter.mp hi).2]
        rw [h1, h2, mul_one]
      simp_rw [hterm, coeff_monomial]
      rw [Finset.sum_eq_single S₀]
      · simp [hs_eq]
      · intro S _ hne
        refine ite_eq_right fun heq ↦ absurd ?_ hne
        ext i
        have hi := congrArg (fun f : Fin 4 →₀ ℕ ↦ f i) (heq.trans hs_eq)
        have hval (T : Finset (Fin 4)) : (T.sum fun j ↦ Finsupp.single j (1 : ℕ)) i = if i ∈ T then 1 else 0 := by
          simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
          by_cases hi' : i ∈ T
          · simp only [hi', ↓reduceIte]
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji; exact ite_eq_right fun h ↦ absurd h hji
            · intro hni; exact absurd hi' hni
          · simp only [hi', ↓reduceIte]
            refine Finset.sum_eq_zero fun j hj ↦ ite_eq_right (fun (h : j = i) ↦ absurd (h ▸ hj) hi')
        rw [hval S, hval S₀] at hi
        by_cases hS : i ∈ S <;> by_cases hS0 : i ∈ S₀ <;> simp [hS, hS0] at hi ⊢
      · intro h; exact absurd (Finset.mem_univ S₀) h
    · push Not at hs
      obtain ⟨i, hi⟩ := hs
      have hP0 : P.coeff s = 0 := by
        by_contra hc
        have hle := (monomial_le_degreeOf i (mem_support_iff.mpr hc)).trans (hP i)
        omega
      rw [hP0]; symm
      refine Finset.sum_eq_zero fun S _ ↦ ?_
      have hterm : (C (P.coeff (S.sum fun j ↦ Finsupp.single j (1 : ℕ))) * ∏ j ∈ S, X j : MvPolynomial (Fin 4) K) =
          monomial (S.sum fun j ↦ Finsupp.single j (1 : ℕ)) (P.coeff (S.sum fun j ↦ Finsupp.single j (1 : ℕ))) := by
        rw [monomial_eq]; congr 1
        rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
        have hval (j : Fin 4) : (S.sum fun k ↦ Finsupp.single k (1 : ℕ)) j = if j ∈ S then 1 else 0 := by
          simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
          by_cases hj : j ∈ S
          · simp only [hj, ↓reduceIte]
            rw [Finset.sum_eq_single j]
            · simp
            · intro k _ hkj; exact ite_eq_right fun h ↦ absurd h hkj
            · intro hnj; exact absurd hj hnj
          · simp only [hj, ↓reduceIte]
            refine Finset.sum_eq_zero fun k hk ↦ ite_eq_right (fun (h : k = j) ↦ absurd (h ▸ hk) hj)
        simp_rw [hval]
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j ↦ j ∈ S)]
        have h1 : (∏ x ∈ Finset.univ.filter (fun j ↦ j ∈ S), (X x : MvPolynomial (Fin 4) K) ^ (if x ∈ S then 1 else 0)) =
            ∏ x ∈ S, X x := by
          rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
          refine Finset.prod_congr rfl fun j hj ↦ by simp [hj]
        have h2 : (∏ x ∈ Finset.univ.filter (fun j ↦ ¬ j ∈ S), (X x : MvPolynomial (Fin 4) K) ^ (if x ∈ S then 1 else 0)) = 1 :=
          Finset.prod_eq_one fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
        rw [h1, h2, mul_one]
      rw [hterm, coeff_monomial]
      refine ite_eq_right fun heq ↦ ?_
      have hval : (S.sum fun j ↦ Finsupp.single j (1 : ℕ)) i ≤ 1 := by
        simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
        by_cases hmem : i ∈ S
        · rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; exact ite_eq_right fun h ↦ absurd h hji
          · intro hni; exact absurd hmem hni
        · rw [Finset.sum_eq_zero (fun j hj ↦ ite_eq_right (fun (h : j = i) ↦ absurd (h ▸ hj) hmem))]; omega
      rw [heq] at hval; omega
  -- Zero out non-degree-`d` subsets in the expansion!
  have hcard_coeff (S : Finset (Fin 4)) (hS : S.card ≠ d) :
      A.coeff (S.sum fun i ↦ Finsupp.single i (1 : ℕ)) = 0 := by
    by_contra hc
    have hdeg := hA hc
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    have hsum : (S.sum fun i ↦ Finsupp.single i (1 : ℕ)).sum (fun _ e ↦ e) = S.card := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      have hval (i : Fin 4) : (S.sum fun j ↦ Finsupp.single j (1 : ℕ)) i = if i ∈ S then 1 else 0 := by
        simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte]
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hji; exact ite_eq_right fun h ↦ absurd h hji
          · intro hni; exact absurd hi hni
        · simp only [hi, ↓reduceIte]
          refine Finset.sum_eq_zero fun j hj ↦ ite_eq_right (fun (h : j = i) ↦ absurd (h ▸ hj) hi)
      simp_rw [hval]; simp
    exact hS (hsum.symm.trans hdeg)
  -- Split by `d = 1, 2, 3, 4` (or `d ≥ 5` where `A = 0`)!
  let termA (S : Finset (Fin 4)) : MvPolynomial (Fin 4) K :=
    C (A.coeff (S.sum fun i ↦ Finsupp.single i (1 : ℕ))) * ∏ i ∈ S, X i
  have hcase : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ 5 ≤ d := by omega
  rcases hcase with rfl | rfl | rfl | rfl | hd5
  · -- `d = 1`: `A = c0 X0 + c1 X1 + c2 X2 + c3 X3`
    have hA_eq : A = C (A.coeff (Finsupp.single 0 1)) * X 0 + C (A.coeff (Finsupp.single 1 1)) * X 1 +
        C (A.coeff (Finsupp.single 2 1)) * X 2 + C (A.coeff (Finsupp.single 3 1)) * X 3 := by
      conv_lhs => rw [h16 A hMA]
      have hfilt : (∑ S : Finset (Fin 4), termA S) =
          ∑ S ∈ ({({0} : Finset (Fin 4)), {1}, {2}, {3}} : Finset (Finset (Fin 4))), termA S := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS ↦ ?_
        have hne1 : S.card ≠ 1 := by
          intro h1
          obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
          fin_cases i <;> exact hS (by decide)
        dsimp only [termA]; rw [hcard_coeff S hne1, map_zero, zero_mul]
      change (∑ S : Finset (Fin 4), termA S) = _
      rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      dsimp only [termA]
      simp only [Finset.sum_singleton, Finset.prod_singleton]
      ring
    have e1 := hAL 1 0 0; have e2 := hAL 0 1 0; have e3 := hAL 0 0 1
    rw [hA_eq] at e1 e2 e3
    simp only [map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at e1 e2 e3
    set c0 := A.coeff (Finsupp.single 0 1)
    right; left; refine ⟨rfl, c0, ?_⟩
    have hc1 : A.coeff (Finsupp.single 1 1) = -c0 := by linear_combination e1
    have hc2 : A.coeff (Finsupp.single 2 1) = c0 := by linear_combination e2 - e1
    have hc3 : A.coeff (Finsupp.single 3 1) = 0 := by linear_combination e3
    conv_lhs => rw [hA_eq]
    rw [hc1, hc2, hc3]; simp only [map_neg, map_zero, zero_mul, add_zero]; ring
  · -- `d = 2`: 6 pairs!
    let e01 := Finsupp.single (0 : Fin 4) 1 + Finsupp.single 1 1
    let e02 := Finsupp.single (0 : Fin 4) 1 + Finsupp.single 2 1
    let e03 := Finsupp.single (0 : Fin 4) 1 + Finsupp.single 3 1
    let e12 := Finsupp.single (1 : Fin 4) 1 + Finsupp.single 2 1
    let e13 := Finsupp.single (1 : Fin 4) 1 + Finsupp.single 3 1
    let e23 := Finsupp.single (2 : Fin 4) 1 + Finsupp.single 3 1
    have hA_eq : A = C (A.coeff e01) * (X 0 * X 1) + C (A.coeff e02) * (X 0 * X 2) +
        C (A.coeff e03) * (X 0 * X 3) + C (A.coeff e12) * (X 1 * X 2) +
        C (A.coeff e13) * (X 1 * X 3) + C (A.coeff e23) * (X 2 * X 3) := by
      conv_lhs => rw [h16 A hMA]
      have hfilt : (∑ S : Finset (Fin 4), termA S) =
          ∑ S ∈ ({({0, 1} : Finset (Fin 4)), {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} : Finset (Finset (Fin 4))),
            termA S := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS ↦ ?_
        have hne2 : S.card ≠ 2 := by
          intro h2
          have : ∀ T : Finset (Fin 4), T.card = 2 →
              T ∈ ({({0, 1} : Finset (Fin 4)), {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} : Finset (Finset (Fin 4))) := by
            decide
          exact hS (this S h2)
        dsimp only [termA]; rw [hcard_coeff S hne2, map_zero, zero_mul]
      change (∑ S : Finset (Fin 4), termA S) = _
      rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      dsimp only [termA]
      simp only [Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1), Finset.prod_pair (by decide : (0 : Fin 4) ≠ 1),
        Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2), Finset.prod_pair (by decide : (0 : Fin 4) ≠ 2),
        Finset.sum_pair (by decide : (0 : Fin 4) ≠ 3), Finset.prod_pair (by decide : (0 : Fin 4) ≠ 3),
        Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2), Finset.prod_pair (by decide : (1 : Fin 4) ≠ 2),
        Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3), Finset.prod_pair (by decide : (1 : Fin 4) ≠ 3),
        Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3), Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3)]
      dsimp only [e01, e02, e03, e12, e13, e23]; ring
    have h1 := hAL 1 0 0; have h2 := hAL 0 1 0; have h3 := hAL 1 1 0
    have h4 := hAL 1 0 1; have h5 := hAL 0 1 1
    rw [hA_eq] at h1 h2 h3 h4 h5
    simp only [map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h1 h2 h3 h4 h5
    set c03 := A.coeff e03
    right; right; refine ⟨rfl, c03, ?_⟩
    have hc01 : A.coeff e01 = 0 := by linear_combination h1
    have hc12 : A.coeff e12 = 0 := by linear_combination h2
    have hc02 : A.coeff e02 = 0 := by linear_combination h3 - 2 * h1 - 2 * h2
    have hc13 : A.coeff e13 = -c03 := by linear_combination h4 - h1
    have hc23 : A.coeff e23 = c03 := by linear_combination h5 - h2 - (h4 - h1)
    conv_lhs => rw [hA_eq]
    rw [hc01, hc02, hc12, hc13, hc23]
    simp only [map_neg, map_zero, zero_mul, add_zero, zero_add]; ring
  · -- `d = 3`: 4 triples!
    let e012 := Finsupp.single (0 : Fin 4) 1 + Finsupp.single 1 1 + Finsupp.single 2 1
    let e013 := Finsupp.single (0 : Fin 4) 1 + Finsupp.single 1 1 + Finsupp.single 3 1
    let e023 := Finsupp.single (0 : Fin 4) 1 + Finsupp.single 2 1 + Finsupp.single 3 1
    let e123 := Finsupp.single (1 : Fin 4) 1 + Finsupp.single 2 1 + Finsupp.single 3 1
    have hA_eq : A = C (A.coeff e012) * (X 0 * X 1 * X 2) + C (A.coeff e013) * (X 0 * X 1 * X 3) +
        C (A.coeff e023) * (X 0 * X 2 * X 3) + C (A.coeff e123) * (X 1 * X 2 * X 3) := by
      conv_lhs => rw [h16 A hMA]
      have hfilt : (∑ S : Finset (Fin 4), termA S) =
          ∑ S ∈ ({({0, 1, 2} : Finset (Fin 4)), {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} : Finset (Finset (Fin 4))),
            termA S := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS ↦ ?_
        have hne3 : S.card ≠ 3 := by
          intro h3
          have : ∀ T : Finset (Fin 4), T.card = 3 →
              T ∈ ({({0, 1, 2} : Finset (Fin 4)), {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} : Finset (Finset (Fin 4))) := by
            decide
          exact hS (this S h3)
        dsimp only [termA]; rw [hcard_coeff S hne3, map_zero, zero_mul]
      change (∑ S : Finset (Fin 4), termA S) = _
      rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      dsimp only [termA]
      simp only [Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset _)),
        Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 2} : Finset _)),
        Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({1, 3} : Finset _)),
        Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({1, 3} : Finset _)),
        Finset.sum_insert (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset _)),
        Finset.prod_insert (by decide : (0 : Fin 4) ∉ ({2, 3} : Finset _)),
        Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset _)),
        Finset.prod_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset _)),
        Finset.sum_pair (by decide : (1 : Fin 4) ≠ 2), Finset.prod_pair (by decide : (1 : Fin 4) ≠ 2),
        Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3), Finset.prod_pair (by decide : (1 : Fin 4) ≠ 3),
        Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3), Finset.prod_pair (by decide : (2 : Fin 4) ≠ 3)]
      have ha1 : Finsupp.single (0 : Fin 4) 1 + (Finsupp.single 1 1 + Finsupp.single 2 1) = e012 := by
        dsimp only [e012]; abel
      have ha2 : Finsupp.single (0 : Fin 4) 1 + (Finsupp.single 1 1 + Finsupp.single 3 1) = e013 := by
        dsimp only [e013]; abel
      have ha3 : Finsupp.single (0 : Fin 4) 1 + (Finsupp.single 2 1 + Finsupp.single 3 1) = e023 := by
        dsimp only [e023]; abel
      have ha4 : Finsupp.single (1 : Fin 4) 1 + (Finsupp.single 2 1 + Finsupp.single 3 1) = e123 := by
        dsimp only [e123]; abel
      rw [ha1, ha2, ha3, ha4]; ring
    have h1 := hAL 1 0 1; have h2 := hAL 0 1 1; have h3 := hAL 1 1 0; have h4 := hAL 1 1 1
    rw [hA_eq] at h1 h2 h3 h4
    simp only [map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h1 h2 h3 h4
    left
    have hc013 : A.coeff e013 = 0 := by linear_combination h1
    have hc123 : A.coeff e123 = 0 := by linear_combination h2
    have h2ne : (2 : K) ≠ 0 := two_ne_zero
    have hc012 : A.coeff e012 = 0 :=
      (mul_eq_zero.mp (show (2 : K) * A.coeff e012 = 0 by linear_combination h3)).resolve_left h2ne
    have hc023 : A.coeff e023 = 0 := by
      linear_combination h4 - 2 * hc012 - 2 * hc013 - 2 * hc123
    rw [hA_eq, hc012, hc013, hc023, hc123]; simp
  · -- `d = 4`: `A = c * X0 X1 X2 X3`
    have hA_eq : A = C (A.coeff (Finset.univ.sum fun i : Fin 4 ↦ Finsupp.single i (1 : ℕ))) *
        (X 0 * X 1 * X 2 * X 3) := by
      conv_lhs => rw [h16 A hMA]
      rw [Finset.sum_eq_single Finset.univ]
      · simp [Fin.prod_univ_four]
      · intro S _ hne
        have hlt : S.card < 4 := by
          have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hne)
          simpa using this
        rw [hcard_coeff S (by omega), map_zero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h1 := hAL 1 1 1
    rw [hA_eq] at h1
    simp only [map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h1
    have hc : A.coeff (Finset.univ.sum fun i : Fin 4 ↦ Finsupp.single i (1 : ℕ)) = 0 :=
      (mul_eq_zero.mp (show (2 : K) * A.coeff _ = 0 by linear_combination h1)).resolve_left two_ne_zero
    left; rw [hA_eq, hc, map_zero, zero_mul]
  · left
    rw [h16 A hMA]
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    have hle : S.card ≤ 4 := by simpa using Finset.card_le_univ S
    rw [hcard_coeff S (by omega), map_zero, zero_mul]

/-- Helper: if `W₁ = W₂ = 0` and `W₀` vanishes on `(x₀, t, c, c - t)` and `A(x₀, t, c, c - t) ≠ 0`,
then `W₀ = 0` everywhere on `K⁴`! -/
private theorem wronskian4_zero_of_W12_and_diag0 [Infinite K] {A B : MvPolynomial (Fin 4) K}
    (hMA_A : ∀ m, A.degreeOf m ≤ 1) (hMA_B : ∀ m, B.degreeOf m ≤ 1)
    (hW1 : wronskian4 1 A B = 0) (hW2 : wronskian4 2 A B = 0) (hA_ne : A ≠ 0)
    (hW0d : ∀ t c : K, MvPolynomial.eval ![0, t, c, c - t] (wronskian4 0 A B) = 0)
    (hAR_ne : ∃ a t c : K, MvPolynomial.eval ![a, t, c, c - t] A ≠ 0) :
    wronskian4 0 A B = 0 := by
  -- Use `eval_cross_slots12_of_W12` to transfer `(x0, x1, x2, x3) ↔ (x0, t, x3 + t, x3)`!
  obtain ⟨a₀, t₀, c₀, ha₀⟩ := hAR_ne
  -- Define nonzero polynomial `R(x0, x3, t) = A(x0, t, x3 + t, x3)` in `Fin 3`!
  let R3 : MvPolynomial (Fin 3) K :=
    aeval (![X 0, X 2, X 1 + X 2, X 1] : Fin 4 → MvPolynomial (Fin 3) K) A
  have hR3_ev (u0 u3 t : K) : MvPolynomial.eval ![u0, u3, t] R3 = MvPolynomial.eval ![u0, t, u3 + t, u3] A := by
    dsimp only [R3]; rw [CubeType.eval_aeval_eq]
    refine congrArg (fun f ↦ MvPolynomial.eval f A) (funext fun i ↦ ?_)
    fin_cases i <;> simp
  have hR3_ne : R3 ≠ 0 := by
    intro h0
    have h := congrArg (MvPolynomial.eval ![a₀, c₀ - t₀, t₀]) h0
    rw [map_zero, hR3_ev, show c₀ - t₀ + t₀ = c₀ by ring] at h
    exact ha₀ h
  -- In `Fin 6` variables `(x0, y0, x1, x2, x3, t)`:
  let fA1 : Fin 3 → Fin 6 := ![0, 4, 5]
  let fA2 : Fin 3 → Fin 6 := ![1, 4, 5]
  have hA1_ne : rename fA1 R3 ≠ 0 := fun h0 ↦
    hR3_ne (MvPolynomial.rename_injective fA1 (by decide) (h0.trans (map_zero _).symm))
  have hA2_ne : rename fA2 R3 ≠ 0 := fun h0 ↦
    hR3_ne (MvPolynomial.rename_injective fA2 (by decide) (h0.trans (map_zero _).symm))
  let gW : Fin 4 → Fin 6 := ![0, 2, 3, 4]
  have hprod0 : (X 1 - X 0) * rename gW (wronskian4 0 A B) * rename fA1 R3 * rename fA2 R3 = 0 := by
    refine MvPolynomial.funext fun z ↦ ?_
    simp only [map_zero, map_mul, map_sub, eval_X, eval_rename]
    have hg : (z ∘ gW) = ![z 0, z 2, z 3, z 4] := by funext i; fin_cases i <;> rfl
    have hf1 : (z ∘ fA1) = ![z 0, z 4, z 5] := by funext i; fin_cases i <;> rfl
    have hf2 : (z ∘ fA2) = ![z 1, z 4, z 5] := by funext i; fin_cases i <;> rfl
    rw [hg, hf1, hf2, hR3_ev, hR3_ev]
    have hcross := eval_cross_update_eq_wronskian4 (hMA_A 0) (hMA_B 0) ![z 0, z 2, z 3, z 4] (z 0) (z 1)
    have hu0 : update ![z 0, z 2, z 3, z 4] 0 (z 0) = ![z 0, z 2, z 3, z 4] := by funext i; fin_cases i <;> rfl
    have hu1 : update ![z 0, z 2, z 3, z 4] 0 (z 1) = ![z 1, z 2, z 3, z 4] := by funext i; fin_cases i <;> rfl
    rw [hu0, hu1] at hcross
    have hsw1 := eval_cross_slots12_of_W12 hMA_A hMA_B hW1 hW2 hA_ne (z 0) (z 2) (z 3) (z 4) (z 5) (z 4 + z 5)
    have hsw2 := eval_cross_slots12_of_W12 hMA_A hMA_B hW1 hW2 hA_ne (z 1) (z 2) (z 3) (z 4) (z 5) (z 4 + z 5)
    have hdiag0 : MvPolynomial.eval ![z 0, z 5, z 4 + z 5, z 4] B * MvPolynomial.eval ![z 1, z 5, z 4 + z 5, z 4] A =
        MvPolynomial.eval ![z 1, z 5, z 4 + z 5, z 4] B * MvPolynomial.eval ![z 0, z 5, z 4 + z 5, z 4] A := by
      have hd := eval_cross_update_eq_wronskian4 (hMA_A 0) (hMA_B 0) ![0, z 5, z 4 + z 5, z 4] (z 0) (z 1)
      have hv0 : update ![0, z 5, z 4 + z 5, z 4] 0 (z 0) = ![z 0, z 5, z 4 + z 5, z 4] := by
        funext i; fin_cases i <;> rfl
      have hv1 : update ![0, z 5, z 4 + z 5, z 4] 0 (z 1) = ![z 1, z 5, z 4 + z 5, z 4] := by
        funext i; fin_cases i <;> rfl
      rw [hv0, hv1] at hd
      have h0 := hW0d (z 5) (z 4 + z 5)
      rw [show z 4 + z 5 - z 5 = z 4 by ring] at h0
      rw [h0, mul_zero] at hd
      exact sub_eq_zero.mp hd
    linear_combination
      -(MvPolynomial.eval ![z 0, z 5, z 4 + z 5, z 4] A * MvPolynomial.eval ![z 1, z 5, z 4 + z 5, z 4] A) * hcross +
      MvPolynomial.eval ![z 1, z 2, z 3, z 4] A * MvPolynomial.eval ![z 1, z 5, z 4 + z 5, z 4] A * hsw1 -
      MvPolynomial.eval ![z 0, z 2, z 3, z 4] A * MvPolynomial.eval ![z 0, z 5, z 4 + z 5, z 4] A * hsw2 +
      MvPolynomial.eval ![z 0, z 2, z 3, z 4] A * MvPolynomial.eval ![z 1, z 2, z 3, z 4] A * hdiag0
  have hXne : (X 1 - X 0 : MvPolynomial (Fin 6) K) ≠ 0 := by
    intro h0
    have h := congrArg (MvPolynomial.eval ![0, 1, 0, 0, 0, 0]) h0
    simp at h
  have hgW0 : rename gW (wronskian4 0 A B) = 0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_right hA2_ne)).resolve_right hA1_ne)).resolve_left hXne
  exact MvPolynomial.rename_injective gW (by decide) (hgW0.trans (map_zero _).symm)

set_option maxHeartbeats 1600000 in
/-- **Master `q = 0, p ≠ 0` Proportionality & Cross-Degree Classification Theorem:**
for multiaffine homogeneous `A` (deg `d₁`, `A ≠ 0`) and `B` (deg `d₂`, `1 ≤ d₁ ≤ d₂ ≤ 4`),
either `B = C c * A` (`d₁ = d₂`), or `B = 0` (`d₁ < d₂`), OR `(d₁, d₂) = (1, 2)` and `(A, B)` is
one of the two exact twin pairs `(C λ * (X 0 - X 1 + X 2), C μ * (X 0 - X 1 + X 2) * X 3)` or
`(C λ * (X 1 - X 2 + X 3), C μ * X 0 * (X 1 - X 2 + X 3))`! -/
theorem prop_or_zero_or_twin_of_q_zero [CharZero K] {p : K} (hp : p ≠ 0)
    {A B : MvPolynomial (Fin 4) K} {d₁ d₂ : ℕ}
    (hMA_A : ∀ m, A.degreeOf m ≤ 1) (hMA_B : ∀ m, B.degreeOf m ≤ 1)
    (hA : A.IsHomogeneous d₁) (hB : B.IsHomogeneous d₂)
    (hd₁ : 1 ≤ d₁) (hd₂ : d₁ ≤ d₂) (hA_ne : A ≠ 0)
    (hcr : ∀ (u : Fin 5 → K) (i j : Fin 5),
      MvPolynomial.eval (w5Vec p 0 u i) B * MvPolynomial.eval (w5Vec p 0 u j) A =
        MvPolynomial.eval (w5Vec p 0 u j) B * MvPolynomial.eval (w5Vec p 0 u i) A) :
    (d₁ = d₂ → ∃ c : K, B = C c * A) ∧
    (d₁ < d₂ → B = 0 ∨
      (d₁ = 1 ∧ d₂ = 2 ∧
        ((∃ a₀ μ₀ : K, a₀ ≠ 0 ∧ μ₀ ≠ 0 ∧
            A = C a₀ * (X 0 - X 1 + X 2) ∧ B = C μ₀ * (X 0 - X 1 + X 2) * X 3) ∨
         (∃ a₀ μ₀ : K, a₀ ≠ 0 ∧ μ₀ ≠ 0 ∧
            A = C a₀ * (X 1 - X 2 + X 3) ∧ B = C μ₀ * X 0 * (X 1 - X 2 + X 3))))) := by
  have hd₂1 : 1 ≤ d₂ := le_trans hd₁ hd₂
  -- Step 1: Extract `W₁ = 0`, `W₂ = 0`, `W₀(0, t, c, c - t) = 0`, `W₃(a, a + t, t, 0) = 0` from `q5Val_q_zero_param`!
  have hW1 : wronskian4 1 A B = 0 := by
    have hD : (X 0 * (X 2 - X 3) : MvPolynomial (Fin 4) K) ≠ 0 := by
      refine mul_ne_zero (X_ne_zero 0) ?_
      intro h0; have h := congrArg (MvPolynomial.eval ![0, 0, 1, 0]) h0; simp at h
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hD fun x hx ↦ ?_
    simp only [map_mul, map_sub, eval_X, mul_ne_zero_iff] at hx
    obtain ⟨hx0, hxd⟩ := hx
    set a := x 0; set d := x 2 - x 3; set b := a + d; set c := x 2
    have hba : b - a ≠ 0 := by dsimp only [b]; rwa [add_sub_cancel_left]
    have hpar := q5Val_q_zero_param p a b c hba
    set u : Fin 5 → K := ![0, 1, b / (b - a), c + b / (b - a) - (b - a), c + b / (b - a)]
    have hstep := wronskian4_adj_of_cross (hMA_A 1) (hMA_B 1) (hcr u 1 2)
    have hdiff_ne : q5Val p 0 u 1 - q5Val p 0 u 2 ≠ 0 := by
      rw [hpar.2.1, hpar.2.2.1]
      have : p * b - p * (b - a) = p * a := by ring
      rw [this]; exact mul_ne_zero hp hx0
    have hW0' : MvPolynomial.eval (w5Vec p 0 u 1) (wronskian4 1 A B) = 0 :=
      (mul_eq_zero.mp hstep).resolve_left hdiff_ne
    have hagree : MvPolynomial.eval (w5Vec p 0 u 1) (wronskian4 1 A B) =
        MvPolynomial.eval (fun i ↦ p * x i) (wronskian4 1 A B) := by
      rw [w5Vec_eq_1]
      refine eval_eq_of_deg0_alg (degreeOf_wronskian4_self 1 (hMA_A 1) (hMA_B 1)) fun k hk ↦ ?_
      fin_cases k
      · change q5Val p 0 u 0 = p * x 0; exact hpar.1
      · exact absurd rfl hk
      · change q5Val p 0 u 3 = p * x 2; exact hpar.2.2.2.1
      · change q5Val p 0 u 4 = p * x 3; rw [hpar.2.2.2.2]; dsimp only [b, c, d]; ring
    rw [hagree, eval_smul_of_isHomogeneous_alg (isHomogeneous_wronskian4 1 hA hB hd₁ hd₂1)] at hW0'
    exact (mul_eq_zero.mp hW0').resolve_left (pow_ne_zero _ hp)
  have hW2 : wronskian4 2 A B = 0 := by
    have hD : (X 3 * (X 1 - X 0) : MvPolynomial (Fin 4) K) ≠ 0 := by
      refine mul_ne_zero (X_ne_zero 3) ?_
      intro h0; have h := congrArg (MvPolynomial.eval ![0, 1, 0, 0]) h0; simp at h
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hD fun x hx ↦ ?_
    simp only [map_mul, map_sub, eval_X, mul_ne_zero_iff] at hx
    obtain ⟨hx3, hxd⟩ := hx
    set a := x 0; set b := x 1; set d := b - a; set c := x 3 + d
    have hpar := q5Val_q_zero_param p a b c hxd
    set u : Fin 5 → K := ![0, 1, b / (b - a), c + b / (b - a) - (b - a), c + b / (b - a)]
    have hstep := wronskian4_adj_of_cross (hMA_A 2) (hMA_B 2) (hcr u 2 3)
    have hdiff_ne : q5Val p 0 u 2 - q5Val p 0 u 3 ≠ 0 := by
      rw [hpar.2.2.1, hpar.2.2.2.1]
      have : p * (b - a) - p * c = -(p * x 3) := by dsimp only [c, d]; ring
      rw [this]; exact neg_ne_zero.mpr (mul_ne_zero hp hx3)
    have hW0' : MvPolynomial.eval (w5Vec p 0 u 2) (wronskian4 2 A B) = 0 :=
      (mul_eq_zero.mp hstep).resolve_left hdiff_ne
    have hagree : MvPolynomial.eval (w5Vec p 0 u 2) (wronskian4 2 A B) =
        MvPolynomial.eval (fun i ↦ p * x i) (wronskian4 2 A B) := by
      rw [w5Vec_eq_2]
      refine eval_eq_of_deg0_alg (degreeOf_wronskian4_self 2 (hMA_A 2) (hMA_B 2)) fun k hk ↦ ?_
      fin_cases k
      · change q5Val p 0 u 0 = p * x 0; exact hpar.1
      · change q5Val p 0 u 1 = p * x 1; exact hpar.2.1
      · exact absurd rfl hk
      · change q5Val p 0 u 4 = p * x 3; rw [hpar.2.2.2.2]; dsimp only [c, d]; ring
    rw [hagree, eval_smul_of_isHomogeneous_alg (isHomogeneous_wronskian4 2 hA hB hd₁ hd₂1)] at hW0'
    exact (mul_eq_zero.mp hW0').resolve_left (pow_ne_zero _ hp)
  have hW0d : ∀ t c : K, MvPolynomial.eval ![0, t, c, c - t] (wronskian4 0 A B) = 0 := by
    let P2 : MvPolynomial (Fin 2) K :=
      aeval (![0, X 0, X 1, X 1 - X 0] : Fin 4 → MvPolynomial (Fin 2) K) (wronskian4 0 A B)
    have hP2_ev (t c : K) : MvPolynomial.eval ![t, c] P2 = MvPolynomial.eval ![0, t, c, c - t] (wronskian4 0 A B) := by
      dsimp only [P2]; rw [CubeType.eval_aeval_eq]
      refine congrArg (fun f ↦ MvPolynomial.eval f (wronskian4 0 A B)) (funext fun i ↦ ?_)
      fin_cases i <;> simp
    suffices hP20 : P2 = 0 by intro t c; rw [← hP2_ev, hP20, map_zero]
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (X_ne_zero (0 : Fin 2)) fun z hz ↦ ?_
    simp only [eval_X] at hz
    have hz_eq : z = ![z 0, z 1] := by funext i; fin_cases i <;> rfl
    rw [hz_eq, hP2_ev]
    have hba : z 0 - 0 ≠ 0 := by simpa using hz
    have hpar := q5Val_q_zero_param p 0 (z 0) (z 1) hba
    set u : Fin 5 → K := ![0, 1, z 0 / (z 0 - 0), z 1 + z 0 / (z 0 - 0) - (z 0 - 0), z 1 + z 0 / (z 0 - 0)]
    have hstep := wronskian4_adj_of_cross (hMA_A 0) (hMA_B 0) (hcr u 0 1)
    have hdiff_ne : q5Val p 0 u 0 - q5Val p 0 u 1 ≠ 0 := by
      rw [hpar.1, hpar.2.1]; simp [hp, hz]
    have hW0' : MvPolynomial.eval (w5Vec p 0 u 0) (wronskian4 0 A B) = 0 :=
      (mul_eq_zero.mp hstep).resolve_left hdiff_ne
    have hagree : MvPolynomial.eval (w5Vec p 0 u 0) (wronskian4 0 A B) =
        MvPolynomial.eval (fun i ↦ p * (![0, z 0, z 1, z 1 - z 0] : Fin 4 → K) i) (wronskian4 0 A B) := by
      rw [w5Vec_eq_0]
      refine eval_eq_of_deg0_alg (degreeOf_wronskian4_self 0 (hMA_A 0) (hMA_B 0)) fun k hk ↦ ?_
      fin_cases k
      · exact absurd rfl hk
      · change q5Val p 0 u 2 = p * z 0; rw [hpar.2.2.1]; ring
      · change q5Val p 0 u 3 = p * z 1; exact hpar.2.2.2.1
      · change q5Val p 0 u 4 = p * (z 1 - z 0); rw [hpar.2.2.2.2]; ring
    rw [hagree, eval_smul_of_isHomogeneous_alg (isHomogeneous_wronskian4 0 hA hB hd₁ hd₂1)] at hW0'
    exact (mul_eq_zero.mp hW0').resolve_left (pow_ne_zero _ hp)
  have hW3d : ∀ a t : K, MvPolynomial.eval ![a, a + t, t, 0] (wronskian4 3 A B) = 0 := by
    let P2 : MvPolynomial (Fin 2) K :=
      aeval (![X 0, X 0 + X 1, X 1, 0] : Fin 4 → MvPolynomial (Fin 2) K) (wronskian4 3 A B)
    have hP2_ev (a t : K) : MvPolynomial.eval ![a, t] P2 = MvPolynomial.eval ![a, a + t, t, 0] (wronskian4 3 A B) := by
      dsimp only [P2]; rw [CubeType.eval_aeval_eq]
      refine congrArg (fun f ↦ MvPolynomial.eval f (wronskian4 3 A B)) (funext fun i ↦ ?_)
      fin_cases i <;> simp
    suffices hP20 : P2 = 0 by intro a t; rw [← hP2_ev, hP20, map_zero]
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (X_ne_zero (1 : Fin 2)) fun z hz ↦ ?_
    simp only [eval_X] at hz
    have hz_eq : z = ![z 0, z 1] := by funext i; fin_cases i <;> rfl
    rw [hz_eq, hP2_ev]
    have hba : (z 0 + z 1) - z 0 ≠ 0 := by rwa [add_sub_cancel_left]
    have hpar := q5Val_q_zero_param p (z 0) (z 0 + z 1) 0 hba
    set u : Fin 5 → K := ![0, 1, (z 0 + z 1) / (z 0 + z 1 - z 0),
      0 + (z 0 + z 1) / (z 0 + z 1 - z 0) - (z 0 + z 1 - z 0), 0 + (z 0 + z 1) / (z 0 + z 1 - z 0)]
    have hstep := wronskian4_adj_of_cross (hMA_A 3) (hMA_B 3) (hcr u 3 4)
    have hdiff_ne : q5Val p 0 u 3 - q5Val p 0 u 4 ≠ 0 := by
      rw [hpar.2.2.2.1, hpar.2.2.2.2]
      have : p * 0 - p * (0 - (z 0 + z 1 - z 0)) = p * z 1 := by ring
      rw [this]; exact mul_ne_zero hp hz
    have hW0' : MvPolynomial.eval (w5Vec p 0 u 3) (wronskian4 3 A B) = 0 :=
      (mul_eq_zero.mp hstep).resolve_left hdiff_ne
    have hagree : MvPolynomial.eval (w5Vec p 0 u 3) (wronskian4 3 A B) =
        MvPolynomial.eval (fun i ↦ p * (![z 0, z 0 + z 1, z 1, 0] : Fin 4 → K) i) (wronskian4 3 A B) := by
      rw [w5Vec_eq_3]
      refine eval_eq_of_deg0_alg (degreeOf_wronskian4_self 3 (hMA_A 3) (hMA_B 3)) fun k hk ↦ ?_
      fin_cases k
      · change q5Val p 0 u 0 = p * z 0; exact hpar.1
      · change q5Val p 0 u 1 = p * (z 0 + z 1); exact hpar.2.1
      · change q5Val p 0 u 2 = p * z 1; rw [hpar.2.2.1]; ring
      · exact absurd rfl hk
    rw [hagree, eval_smul_of_isHomogeneous_alg (isHomogeneous_wronskian4 3 hA hB hd₁ hd₂1)] at hW0'
    exact (mul_eq_zero.mp hW0').resolve_left (pow_ne_zero _ hp)
  -- Helper: handle the case `A = C a₀ * (X 0 - X 1 + X 2)` or `C a₀ * (X 0 - X 1 + X 2) * X 3`!
  have hhandle_L (hAL : ∀ a t x3 : K, MvPolynomial.eval ![a, a + t, t, x3] A = 0) :
      (d₁ = d₂ → ∃ c : K, B = C c * A) ∧
      (d₁ < d₂ → B = 0 ∨
        (d₁ = 1 ∧ d₂ = 2 ∧
          ∃ a₀ μ₀ : K, a₀ ≠ 0 ∧ μ₀ ≠ 0 ∧
            A = C a₀ * (X 0 - X 1 + X 2) ∧ B = C μ₀ * (X 0 - X 1 + X 2) * X 3)) := by
    rcases eq_twin_of_eval_AL_zero hMA_A hA hd₁ hAL with rfl | ⟨rfl, a₀, hA_eq⟩ | ⟨rfl, a₀, hA_eq⟩
    · exact absurd rfl hA_ne
    · have ha₀ : a₀ ≠ 0 := fun h0 ↦ hA_ne (by rw [hA_eq, h0, map_zero, zero_mul])
      have hAR_ne : ∃ a t c : K, MvPolynomial.eval ![a, t, c, c - t] A ≠ 0 :=
        ⟨1, 0, 0, by rw [hA_eq]; simp [ha₀]⟩
      have hW0 := wronskian4_zero_of_W12_and_diag0 hMA_A hMA_B hW1 hW2 hA_ne hW0d hAR_ne
      -- `B(x0, x1, x2, x3) * A(0, 0, 1, x3) = B(0, 0, 1, x3) * A(x0, x1, x2, x3)`!
      have hB_fac : B = (X 0 - X 1 + X 2) *
          (C (MvPolynomial.eval ![0, 0, 1, 0] B) +
            C (MvPolynomial.eval ![0, 0, 1, 1] B - MvPolynomial.eval ![0, 0, 1, 0] B) * X 3) := by
        refine MvPolynomial.funext fun x ↦ ?_
        have hch : MvPolynomial.eval ![x 0, x 1, x 2, x 3] B * MvPolynomial.eval ![0, 0, 1, x 3] A =
            MvPolynomial.eval ![0, 0, 1, x 3] B * MvPolynomial.eval ![x 0, x 1, x 2, x 3] A := by
          have hs0 := eval_cross_update_of_wronskian4_zero (hMA_A 0) (hMA_B 0) hW0 ![0, 0, 1, x 3] (x 0) 0
          have hu1 : update ![0, 0, 1, x 3] 0 (x 0) = ![x 0, 0, 1, x 3] := by funext i; fin_cases i <;> rfl
          have hu2 : update ![0, 0, 1, x 3] 0 0 = ![0, 0, 1, x 3] := by funext i; fin_cases i <;> rfl
          rw [hu1, hu2] at hs0
          have hs12 := eval_cross_slots12_of_W12 hMA_A hMA_B hW1 hW2 hA_ne (x 0) (x 1) (x 2) (x 3) 0 1
          have hA001 : MvPolynomial.eval ![0, 0, 1, x 3] A = a₀ := by rw [hA_eq]; simp
          have hAx01 : MvPolynomial.eval ![x 0, 0, 1, x 3] A = a₀ * (x 0 + 1) := by rw [hA_eq]; simp
          by_cases hx01 : x 0 + 1 ≠ 0
          · have hmul : (a₀ * (x 0 + 1)) * (MvPolynomial.eval ![x 0, x 1, x 2, x 3] B * MvPolynomial.eval ![0, 0, 1, x 3] A -
                MvPolynomial.eval ![0, 0, 1, x 3] B * MvPolynomial.eval ![x 0, x 1, x 2, x 3] A) = 0 := by
              rw [← hAx01]
              linear_combination MvPolynomial.eval ![0, 0, 1, x 3] A * hs12 +
                MvPolynomial.eval ![x 0, x 1, x 2, x 3] A * hs0
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero ha₀ hx01))
          · -- If `x 0 = -1`, shift through `![x 0, 0, 2, x 3]` (`x 0 + 2 = 1 ≠ 0`)!
            push Not at hx01
            have hx02 : x 0 + 2 ≠ 0 := fun h0 ↦ one_ne_zero (by linear_combination h0 - hx01)
            have hs0' := eval_cross_update_of_wronskian4_zero (hMA_A 0) (hMA_B 0) hW0 ![0, 0, 2, x 3] (x 0) 0
            have hv1 : update ![0, 0, 2, x 3] 0 (x 0) = ![x 0, 0, 2, x 3] := by funext i; fin_cases i <;> rfl
            have hv2 : update ![0, 0, 2, x 3] 0 0 = ![0, 0, 2, x 3] := by funext i; fin_cases i <;> rfl
            rw [hv1, hv2] at hs0'
            have hs12' := eval_cross_slots12_of_W12 hMA_A hMA_B hW1 hW2 hA_ne (x 0) (x 1) (x 2) (x 3) 0 2
            have hs12'' := eval_cross_slots12_of_W12 hMA_A hMA_B hW1 hW2 hA_ne 0 0 2 (x 3) 0 1
            have hA002 : MvPolynomial.eval ![0, 0, 2, x 3] A = 2 * a₀ := by rw [hA_eq]; simp; ring
            have hAx02 : MvPolynomial.eval ![x 0, 0, 2, x 3] A = a₀ * (x 0 + 2) := by rw [hA_eq]; simp
            have hmul : (a₀ * (x 0 + 2)) * (2 * a₀) *
                (MvPolynomial.eval ![x 0, x 1, x 2, x 3] B * MvPolynomial.eval ![0, 0, 1, x 3] A -
                 MvPolynomial.eval ![0, 0, 1, x 3] B * MvPolynomial.eval ![x 0, x 1, x 2, x 3] A) = 0 := by
              rw [← hAx02, ← hA002]
              linear_combination
                MvPolynomial.eval ![0, 0, 2, x 3] A * MvPolynomial.eval ![0, 0, 1, x 3] A * hs12' +
                MvPolynomial.eval ![x 0, x 1, x 2, x 3] A * MvPolynomial.eval ![0, 0, 1, x 3] A * hs0' +
                MvPolynomial.eval ![x 0, x 1, x 2, x 3] A * MvPolynomial.eval ![x 0, 0, 2, x 3] A * hs12''
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left
              (mul_ne_zero (mul_ne_zero ha₀ hx02) (mul_ne_zero two_ne_zero ha₀)))
        have hx_eq : (![x 0, x 1, x 2, x 3] : Fin 4 → K) = x := by funext i; fin_cases i <;> rfl
        rw [hx_eq] at hch
        have hA001 : MvPolynomial.eval ![0, 0, 1, x 3] A = a₀ := by rw [hA_eq]; simp
        have hAx : MvPolynomial.eval x A = a₀ * (x 0 - x 1 + x 2) := by rw [hA_eq]; simp
        have hBlin : MvPolynomial.eval ![0, 0, 1, x 3] B =
            MvPolynomial.eval ![0, 0, 1, 0] B +
              (MvPolynomial.eval ![0, 0, 1, 1] B - MvPolynomial.eval ![0, 0, 1, 0] B) * x 3 := by
          have h := eval_update_affine_alg (hMA_B 3) ![0, 0, 1, 0] (x 3)
          have hvx : update (![0, 0, 1, 0] : Fin 4 → K) 3 (x 3) = ![0, 0, 1, x 3] := by funext i; fin_cases i <;> rfl
          have hv0 : update (![0, 0, 1, 0] : Fin 4 → K) 3 0 = ![0, 0, 1, 0] := by funext i; fin_cases i <;> rfl
          have hv1 : update (![0, 0, 1, 0] : Fin 4 → K) 3 1 = ![0, 0, 1, 1] := by funext i; fin_cases i <;> rfl
          rwa [hvx, hv0, hv1] at h
        rw [hA001, hAx, hBlin] at hch
        simp only [map_mul, map_add, map_sub, eval_C, eval_X]
        exact mul_right_cancel₀ ha₀ (by linear_combination hch)
      -- Match homogeneity degree `d₂` against `hB_fac`!
      set c₀ := MvPolynomial.eval ![0, 0, 1, 0] B
      set μ₀ := MvPolynomial.eval ![0, 0, 1, 1] B - MvPolynomial.eval ![0, 0, 1, 0] B
      have hB_scale (t : K) : MvPolynomial.eval ![0, 0, t, t] B = t ^ d₂ * (c₀ + μ₀) := by
        have h := eval_smul_of_isHomogeneous_alg hB t ![0, 0, 1, 1]
        have hv : (fun i ↦ t * (![0, 0, 1, 1] : Fin 4 → K) i) = ![0, 0, t, t] := by
          funext i; fin_cases i <;> simp
        rw [hv] at h; rw [h]; dsimp only [c₀, μ₀]; ring
      have hB_scale' (t : K) : MvPolynomial.eval ![0, 0, t, t] B = t * (c₀ + μ₀ * t) := by
        rw [hB_fac]; simp [c₀, μ₀]
      have hB_scale0 (t : K) : MvPolynomial.eval ![0, 0, t, 0] B = t ^ d₂ * c₀ := by
        have h := eval_smul_of_isHomogeneous_alg hB t ![0, 0, 1, 0]
        have hv : (fun i ↦ t * (![0, 0, 1, 0] : Fin 4 → K) i) = ![0, 0, t, 0] := by
          funext i; fin_cases i <;> simp
        rw [hv] at h; exact h
      have hB_scale0' (t : K) : MvPolynomial.eval ![0, 0, t, 0] B = t * c₀ := by
        rw [hB_fac]; simp [c₀, μ₀]
      constructor
      · intro h12; subst h12
        have h2 := (hB_scale 2).symm.trans (hB_scale' 2)
        have hμ0 : μ₀ = 0 := (mul_eq_zero.mp (show (2 : K) * μ₀ = 0 by linear_combination -h2)).resolve_left two_ne_zero
        refine ⟨c₀ / a₀, ?_⟩
        rw [hB_fac, hA_eq, hμ0]; simp only [map_zero, zero_mul, add_zero, ← mul_assoc, ← map_mul]
        rw [div_mul_cancel₀ _ ha₀]; ring
      · intro h1lt
        have hc0 : c₀ = 0 := by
          have h2 := (hB_scale0 2).symm.trans (hB_scale0' 2)
          have hne : (2 : K) ^ d₂ - 2 ≠ 0 := by
            simpa [pow_one] using pow_two_sub_pow_two_ne_zero (by omega : d₂ ≠ 1)
          exact (mul_eq_zero.mp (show ((2 : K) ^ d₂ - 2) * c₀ = 0 by linear_combination h2)).resolve_left hne
        by_cases hd2 : d₂ = 2
        · subst hd2
          by_cases hμ : μ₀ = 0
          · left; rw [hB_fac, hc0, hμ]; simp
          · right; refine ⟨rfl, rfl, a₀, μ₀, ha₀, hμ, hA_eq, ?_⟩
            rw [hB_fac, hc0]; simp; ring
        · left
          have hμ0 : μ₀ = 0 := by
            have h2 := (hB_scale 2).symm.trans (hB_scale' 2)
            rw [hc0, zero_add] at h2
            have hne : (2 : K) ^ d₂ - 4 ≠ 0 := by
              have h4 : (2 : K) ^ 2 = 4 := by norm_num
              rw [← h4]; exact pow_two_sub_pow_two_ne_zero hd2
            exact (mul_eq_zero.mp (show ((2 : K) ^ d₂ - 4) * μ₀ = 0 by linear_combination h2)).resolve_left hne
          rw [hB_fac, hc0, hμ0]; simp
    · -- `d₁ = 2`, `A = C a₀ * (X 0 - X 1 + X 2) * X 3`!
      have ha₀ : a₀ ≠ 0 := fun h0 ↦ hA_ne (by rw [hA_eq, h0, map_zero, zero_mul, zero_mul])
      have hAR_ne : ∃ a t c : K, MvPolynomial.eval ![a, t, c, c - t] A ≠ 0 :=
        ⟨0, 0, 1, by rw [hA_eq]; simp [ha₀]⟩
      have hW0 := wronskian4_zero_of_W12_and_diag0 hMA_A hMA_B hW1 hW2 hA_ne hW0d hAR_ne
      -- Show `B = C μ₀ * (X 0 - X 1 + X 2) * X 3` (since `d₂ ≥ 2` and `X 3` divides `B`!)
      have hB_fac : B = (X 0 - X 1 + X 2) *
          (C (MvPolynomial.eval ![0, 0, 1, 0] B) +
            C (MvPolynomial.eval ![0, 0, 1, 1] B - MvPolynomial.eval ![0, 0, 1, 0] B) * X 3) := by
        refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (X_ne_zero (3 : Fin 4)) fun x hx ↦ ?_)
        simp only [eval_X] at hx
        simp only [map_sub]
        suffices heq : MvPolynomial.eval x B =
            (x 0 - x 1 + x 2) * (MvPolynomial.eval ![0, 0, 1, 0] B +
              (MvPolynomial.eval ![0, 0, 1, 1] B - MvPolynomial.eval ![0, 0, 1, 0] B) * x 3) by
          simp only [map_mul, map_add, map_sub, eval_C, eval_X, heq, sub_self]
        have hch : MvPolynomial.eval ![x 0, x 1, x 2, x 3] B * MvPolynomial.eval ![0, 0, 1, x 3] A =
            MvPolynomial.eval ![0, 0, 1, x 3] B * MvPolynomial.eval ![x 0, x 1, x 2, x 3] A := by
          have hs0 := eval_cross_update_of_wronskian4_zero (hMA_A 0) (hMA_B 0) hW0 ![0, 0, 1, x 3] (x 0) 0
          have hu1 : update ![0, 0, 1, x 3] 0 (x 0) = ![x 0, 0, 1, x 3] := by funext i; fin_cases i <;> rfl
          have hu2 : update ![0, 0, 1, x 3] 0 0 = ![0, 0, 1, x 3] := by funext i; fin_cases i <;> rfl
          rw [hu1, hu2] at hs0
          have hs12 := eval_cross_slots12_of_W12 hMA_A hMA_B hW1 hW2 hA_ne (x 0) (x 1) (x 2) (x 3) 0 1
          have hAx01 : MvPolynomial.eval ![x 0, 0, 1, x 3] A = a₀ * (x 0 + 1) * x 3 := by rw [hA_eq]; simp
          by_cases hx01 : x 0 + 1 ≠ 0
          · have hmul : (a₀ * (x 0 + 1) * x 3) * (MvPolynomial.eval ![x 0, x 1, x 2, x 3] B * MvPolynomial.eval ![0, 0, 1, x 3] A -
                MvPolynomial.eval ![0, 0, 1, x 3] B * MvPolynomial.eval ![x 0, x 1, x 2, x 3] A) = 0 := by
              rw [← hAx01]
              linear_combination MvPolynomial.eval ![0, 0, 1, x 3] A * hs12 +
                MvPolynomial.eval ![x 0, x 1, x 2, x 3] A * hs0
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (mul_ne_zero ha₀ hx01) hx))
          · push Not at hx01
            have hx02 : x 0 + 2 ≠ 0 := fun h0 ↦ one_ne_zero (by linear_combination h0 - hx01)
            have hs0' := eval_cross_update_of_wronskian4_zero (hMA_A 0) (hMA_B 0) hW0 ![0, 0, 2, x 3] (x 0) 0
            have hv1 : update ![0, 0, 2, x 3] 0 (x 0) = ![x 0, 0, 2, x 3] := by funext i; fin_cases i <;> rfl
            have hv2 : update ![0, 0, 2, x 3] 0 0 = ![0, 0, 2, x 3] := by funext i; fin_cases i <;> rfl
            rw [hv1, hv2] at hs0'
            have hs12' := eval_cross_slots12_of_W12 hMA_A hMA_B hW1 hW2 hA_ne (x 0) (x 1) (x 2) (x 3) 0 2
            have hs12'' := eval_cross_slots12_of_W12 hMA_A hMA_B hW1 hW2 hA_ne 0 0 2 (x 3) 0 1
            have hA002 : MvPolynomial.eval ![0, 0, 2, x 3] A = 2 * a₀ * x 3 := by
              rw [hA_eq]; simp only [map_mul, map_add, map_sub, eval_C, eval_X,
                Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
            have hAx02 : MvPolynomial.eval ![x 0, 0, 2, x 3] A = a₀ * (x 0 + 2) * x 3 := by rw [hA_eq]; simp
            have hmul : (a₀ * (x 0 + 2) * x 3) * (2 * a₀ * x 3) *
                (MvPolynomial.eval ![x 0, x 1, x 2, x 3] B * MvPolynomial.eval ![0, 0, 1, x 3] A -
                 MvPolynomial.eval ![0, 0, 1, x 3] B * MvPolynomial.eval ![x 0, x 1, x 2, x 3] A) = 0 := by
              rw [← hAx02, ← hA002]
              linear_combination
                MvPolynomial.eval ![0, 0, 2, x 3] A * MvPolynomial.eval ![0, 0, 1, x 3] A * hs12' +
                MvPolynomial.eval ![x 0, x 1, x 2, x 3] A * MvPolynomial.eval ![0, 0, 1, x 3] A * hs0' +
                MvPolynomial.eval ![x 0, x 1, x 2, x 3] A * MvPolynomial.eval ![x 0, 0, 2, x 3] A * hs12''
            exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left
              (mul_ne_zero (mul_ne_zero (mul_ne_zero ha₀ hx02) hx) (mul_ne_zero (mul_ne_zero two_ne_zero ha₀) hx)))
        have hx_eq : (![x 0, x 1, x 2, x 3] : Fin 4 → K) = x := by funext i; fin_cases i <;> rfl
        rw [hx_eq] at hch
        have hA001 : MvPolynomial.eval ![0, 0, 1, x 3] A = a₀ * x 3 := by rw [hA_eq]; simp
        have hAx : MvPolynomial.eval x A = a₀ * (x 0 - x 1 + x 2) * x 3 := by rw [hA_eq]; simp
        have hBlin : MvPolynomial.eval ![0, 0, 1, x 3] B =
            MvPolynomial.eval ![0, 0, 1, 0] B +
              (MvPolynomial.eval ![0, 0, 1, 1] B - MvPolynomial.eval ![0, 0, 1, 0] B) * x 3 := by
          have h := eval_update_affine_alg (hMA_B 3) ![0, 0, 1, 0] (x 3)
          have hvx : update (![0, 0, 1, 0] : Fin 4 → K) 3 (x 3) = ![0, 0, 1, x 3] := by funext i; fin_cases i <;> rfl
          have hv0 : update (![0, 0, 1, 0] : Fin 4 → K) 3 0 = ![0, 0, 1, 0] := by funext i; fin_cases i <;> rfl
          have hv1 : update (![0, 0, 1, 0] : Fin 4 → K) 3 1 = ![0, 0, 1, 1] := by funext i; fin_cases i <;> rfl
          rwa [hvx, hv0, hv1] at h
        rw [hA001, hAx, hBlin] at hch
        exact mul_right_cancel₀ (mul_ne_zero ha₀ hx) (by linear_combination hch)
      set c₀ := MvPolynomial.eval ![0, 0, 1, 0] B
      set μ₀ := MvPolynomial.eval ![0, 0, 1, 1] B - MvPolynomial.eval ![0, 0, 1, 0] B
      have hB_scale (t : K) : MvPolynomial.eval ![0, 0, t, t] B = t ^ d₂ * (c₀ + μ₀) := by
        have h := eval_smul_of_isHomogeneous_alg hB t ![0, 0, 1, 1]
        have hv : (fun i ↦ t * (![0, 0, 1, 1] : Fin 4 → K) i) = ![0, 0, t, t] := by
          funext i; fin_cases i <;> simp
        rw [hv] at h; rw [h]; dsimp only [c₀, μ₀]; ring
      have hB_scale' (t : K) : MvPolynomial.eval ![0, 0, t, t] B = t * (c₀ + μ₀ * t) := by
        rw [hB_fac]; simp [c₀, μ₀]
      have hB_scale0 (t : K) : MvPolynomial.eval ![0, 0, t, 0] B = t ^ d₂ * c₀ := by
        have h := eval_smul_of_isHomogeneous_alg hB t ![0, 0, 1, 0]
        have hv : (fun i ↦ t * (![0, 0, 1, 0] : Fin 4 → K) i) = ![0, 0, t, 0] := by
          funext i; fin_cases i <;> simp
        rw [hv] at h; exact h
      have hB_scale0' (t : K) : MvPolynomial.eval ![0, 0, t, 0] B = t * c₀ := by
        rw [hB_fac]; simp [c₀, μ₀]
      have hc0 : c₀ = 0 := by
        have h2 := (hB_scale0 2).symm.trans (hB_scale0' 2)
        have hne : (2 : K) ^ d₂ - 2 ≠ 0 := by
          simpa [pow_one] using pow_two_sub_pow_two_ne_zero (by omega : d₂ ≠ 1)
        exact (mul_eq_zero.mp (show ((2 : K) ^ d₂ - 2) * c₀ = 0 by linear_combination h2)).resolve_left hne
      constructor
      · intro h22; subst h22
        refine ⟨μ₀ / a₀, ?_⟩
        rw [hB_fac, hA_eq, hc0]; simp only [map_zero, zero_add]
        have h1 : (C (μ₀ / a₀) * C a₀ : MvPolynomial (Fin 4) K) = C μ₀ := by
          rw [← map_mul, div_mul_cancel₀ _ ha₀]
        calc (X (0 : Fin 4) - X 1 + X 2) * (C μ₀ * X 3)
            = (C (μ₀ / a₀) * C a₀) * (X 0 - X 1 + X 2) * X 3 := by rw [h1]; ring
          _ = C (μ₀ / a₀) * (C a₀ * (X 0 - X 1 + X 2) * X 3) := by ring
      · intro h2lt
        left
        have hμ0 : μ₀ = 0 := by
          have h2 := (hB_scale 2).symm.trans (hB_scale' 2)
          rw [hc0, zero_add] at h2
          have hne : (2 : K) ^ d₂ - 4 ≠ 0 := by
            have h4 : (2 : K) ^ 2 = 4 := by norm_num
            rw [← h4]; exact pow_two_sub_pow_two_ne_zero (by omega : d₂ ≠ 2)
          exact (mul_eq_zero.mp (show ((2 : K) ^ d₂ - 4) * μ₀ = 0 by linear_combination h2)).resolve_left hne
        rw [hB_fac, hc0, hμ0]; simp
  -- Split on whether `A_L = 0`, `A_R = 0`, or both are nonzero!
  by_cases hAL : ∀ a t x3 : K, MvPolynomial.eval ![a, a + t, t, x3] A = 0
  · obtain ⟨h1, h2⟩ := hhandle_L hAL
    exact ⟨h1, fun hlt ↦ (h2 hlt).imp id fun ⟨hd1, hd2, htw⟩ ↦ ⟨hd1, hd2, Or.inl htw⟩⟩
  · by_cases hAR : ∀ a t c : K, MvPolynomial.eval ![a, t, c, c - t] A = 0
    · -- Transport via `Fin.rev`!
      have hAL_rev : ∀ a t x3 : K, MvPolynomial.eval ![a, a + t, t, x3] (rename Fin.rev A) = 0 := by
        intro a t x3
        rw [eval_rename]
        have hc : ((![a, a + t, t, x3] : Fin 4 → K) ∘ Fin.rev) = ![x3, t, a + t, (a + t) - t] := by
          funext i; fin_cases i <;> simp
        rw [hc]; exact hAR x3 t (a + t)
      have hArev_ne : rename Fin.rev A ≠ 0 := fun h0 ↦
        hA_ne (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))
      have hW1_rev : wronskian4 1 (rename Fin.rev A) (rename Fin.rev B) = 0 := by
        have h := rename_rev_wronskian4 2 A B
        rw [show (2 : Fin 4).rev = 1 by decide, hW2, map_zero] at h; exact h.symm
      have hW2_rev : wronskian4 2 (rename Fin.rev A) (rename Fin.rev B) = 0 := by
        have h := rename_rev_wronskian4 1 A B
        rw [show (1 : Fin 4).rev = 2 by decide, hW1, map_zero] at h; exact h.symm
      have hW0d_rev : ∀ t c : K, MvPolynomial.eval ![0, t, c, c - t]
          (wronskian4 0 (rename Fin.rev A) (rename Fin.rev B)) = 0 := by
        intro t c
        have h := rename_rev_wronskian4 3 A B
        rw [show (3 : Fin 4).rev = 0 by decide] at h
        rw [← h, eval_rename]
        have hc : ((![0, t, c, c - t] : Fin 4 → K) ∘ Fin.rev) = ![c - t, (c - t) + t, t, 0] := by
          funext i; fin_cases i <;> simp
        rw [hc]; exact hW3d (c - t) t
      have hrev_inv (P : MvPolynomial (Fin 4) K) : rename Fin.rev (rename Fin.rev P) = P := by
        rw [rename_rename, show Fin.rev ∘ Fin.rev = id from funext Fin.rev_rev, rename_id]; rfl
      -- Reuse `eq_twin_of_eval_AL_zero` on `rename Fin.rev A`!
      rcases eq_twin_of_eval_AL_zero (degreeOf_rename_rev_le_one hMA_A) (isHomogeneous_rename_rev hA) hd₁ hAL_rev with h0 | ⟨rfl, a₀, hAr⟩ | ⟨rfl, a₀, hAr⟩
      · exact absurd h0 hArev_ne
      · have ha₀ : a₀ ≠ 0 := fun h0 ↦ hArev_ne (by rw [hAr, h0, map_zero, zero_mul])
        have hA_eq : A = C a₀ * (X 1 - X 2 + X 3) := by
          have h := congrArg (rename Fin.rev) hAr
          rw [hrev_inv, map_mul, rename_C, map_add, map_sub, rename_X, rename_X, rename_X,
            show (0 : Fin 4).rev = 3 by decide, show (1 : Fin 4).rev = 2 by decide,
            show (2 : Fin 4).rev = 1 by decide] at h
          rw [h]; ring
        have hW0_rev := wronskian4_zero_of_W12_and_diag0 (degreeOf_rename_rev_le_one hMA_A) (degreeOf_rename_rev_le_one hMA_B)
          hW1_rev hW2_rev hArev_ne hW0d_rev ⟨1, 0, 0, by rw [hAr]; simp [ha₀]⟩
        have hW3 : wronskian4 3 A B = 0 := by
          have h := rename_rev_wronskian4 3 A B
          rw [show (3 : Fin 4).rev = 0 by decide, hW0_rev] at h
          exact MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h.trans (map_zero _).symm)
        -- Express `B` as `(X 1 - X 2 + X 3) * (c0 + μ0 * X 0)` by evaluating at `![x 0, 1, 0, 0]`!
        have hB_fac : B = (X 1 - X 2 + X 3) *
            (C (MvPolynomial.eval ![0, 1, 0, 0] B) +
              C (MvPolynomial.eval ![1, 1, 0, 0] B - MvPolynomial.eval ![0, 1, 0, 0] B) * X 0) := by
          refine MvPolynomial.funext fun x ↦ ?_
          have hch : MvPolynomial.eval ![x 0, x 1, x 2, x 3] B * MvPolynomial.eval ![x 0, 1, 0, 0] A =
              MvPolynomial.eval ![x 0, 1, 0, 0] B * MvPolynomial.eval ![x 0, x 1, x 2, x 3] A := by
            have hs3 := eval_cross_update_of_wronskian4_zero (hMA_A 3) (hMA_B 3) hW3 ![x 0, 1, 0, 0] (x 3) 0
            have hu1 : update ![x 0, 1, 0, 0] 3 (x 3) = ![x 0, 1, 0, x 3] := by funext i; fin_cases i <;> rfl
            have hu2 : update ![x 0, 1, 0, 0] 3 0 = ![x 0, 1, 0, 0] := by funext i; fin_cases i <;> rfl
            rw [hu1, hu2] at hs3
            have hs12 := eval_cross_slots12_of_W12 hMA_A hMA_B hW1 hW2 hA_ne (x 0) (x 1) (x 2) (x 3) 1 0
            have hAx10 : MvPolynomial.eval ![x 0, 1, 0, x 3] A = a₀ * (1 + x 3) := by rw [hA_eq]; simp
            by_cases hx31 : 1 + x 3 ≠ 0
            · have hmul : (a₀ * (1 + x 3)) * (MvPolynomial.eval ![x 0, x 1, x 2, x 3] B * MvPolynomial.eval ![x 0, 1, 0, 0] A -
                  MvPolynomial.eval ![x 0, 1, 0, 0] B * MvPolynomial.eval ![x 0, x 1, x 2, x 3] A) = 0 := by
                rw [← hAx10]
                linear_combination MvPolynomial.eval ![x 0, 1, 0, 0] A * hs12 +
                  MvPolynomial.eval ![x 0, x 1, x 2, x 3] A * hs3
              exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero ha₀ hx31))
            · push Not at hx31
              have hx32 : 2 + x 3 ≠ 0 := fun h0 ↦ one_ne_zero (by linear_combination h0 - hx31)
              have hs3' := eval_cross_update_of_wronskian4_zero (hMA_A 3) (hMA_B 3) hW3 ![x 0, 2, 0, 0] (x 3) 0
              have hv1 : update ![x 0, 2, 0, 0] 3 (x 3) = ![x 0, 2, 0, x 3] := by funext i; fin_cases i <;> rfl
              have hv2 : update ![x 0, 2, 0, 0] 3 0 = ![x 0, 2, 0, 0] := by funext i; fin_cases i <;> rfl
              rw [hv1, hv2] at hs3'
              have hs12' := eval_cross_slots12_of_W12 hMA_A hMA_B hW1 hW2 hA_ne (x 0) (x 1) (x 2) (x 3) 2 0
              have hs12'' := eval_cross_slots12_of_W12 hMA_A hMA_B hW1 hW2 hA_ne (x 0) 2 0 0 1 0
              have hA020 : MvPolynomial.eval ![x 0, 2, 0, 0] A = 2 * a₀ := by rw [hA_eq]; simp; ring
              have hAx20 : MvPolynomial.eval ![x 0, 2, 0, x 3] A = a₀ * (2 + x 3) := by rw [hA_eq]; simp
              have hmul : (a₀ * (2 + x 3)) * (2 * a₀) *
                  (MvPolynomial.eval ![x 0, x 1, x 2, x 3] B * MvPolynomial.eval ![x 0, 1, 0, 0] A -
                   MvPolynomial.eval ![x 0, 1, 0, 0] B * MvPolynomial.eval ![x 0, x 1, x 2, x 3] A) = 0 := by
                rw [← hAx20, ← hA020]
                linear_combination
                  MvPolynomial.eval ![x 0, 2, 0, 0] A * MvPolynomial.eval ![x 0, 1, 0, 0] A * hs12' +
                  MvPolynomial.eval ![x 0, x 1, x 2, x 3] A * MvPolynomial.eval ![x 0, 1, 0, 0] A * hs3' +
                  MvPolynomial.eval ![x 0, x 1, x 2, x 3] A * MvPolynomial.eval ![x 0, 2, 0, x 3] A * hs12''
              exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left
                (mul_ne_zero (mul_ne_zero ha₀ hx32) (mul_ne_zero two_ne_zero ha₀)))
          have hx_eq : (![x 0, x 1, x 2, x 3] : Fin 4 → K) = x := by funext i; fin_cases i <;> rfl
          rw [hx_eq] at hch
          have hA100 : MvPolynomial.eval ![x 0, 1, 0, 0] A = a₀ := by rw [hA_eq]; simp
          have hAx : MvPolynomial.eval x A = a₀ * (x 1 - x 2 + x 3) := by rw [hA_eq]; simp
          have hBlin : MvPolynomial.eval ![x 0, 1, 0, 0] B =
              MvPolynomial.eval ![0, 1, 0, 0] B +
                (MvPolynomial.eval ![1, 1, 0, 0] B - MvPolynomial.eval ![0, 1, 0, 0] B) * x 0 := by
            have h := eval_update_affine_alg (hMA_B 0) ![0, 1, 0, 0] (x 0)
            have hvx : update (![0, 1, 0, 0] : Fin 4 → K) 0 (x 0) = ![x 0, 1, 0, 0] := by funext i; fin_cases i <;> rfl
            have hv0 : update (![0, 1, 0, 0] : Fin 4 → K) 0 0 = ![0, 1, 0, 0] := by funext i; fin_cases i <;> rfl
            have hv1 : update (![0, 1, 0, 0] : Fin 4 → K) 0 1 = ![1, 1, 0, 0] := by funext i; fin_cases i <;> rfl
            rwa [hvx, hv0, hv1] at h
          rw [hA100, hAx, hBlin] at hch
          simp only [map_mul, map_add, map_sub, eval_C, eval_X]
          exact mul_right_cancel₀ ha₀ (by linear_combination hch)
        set c₀ := MvPolynomial.eval ![0, 1, 0, 0] B
        set μ₀ := MvPolynomial.eval ![1, 1, 0, 0] B - MvPolynomial.eval ![0, 1, 0, 0] B
        have hB_scale (t : K) : MvPolynomial.eval ![t, t, 0, 0] B = t ^ d₂ * (c₀ + μ₀) := by
          have h := eval_smul_of_isHomogeneous_alg hB t ![1, 1, 0, 0]
          have hv : (fun i ↦ t * (![1, 1, 0, 0] : Fin 4 → K) i) = ![t, t, 0, 0] := by
            funext i; fin_cases i <;> simp
          rw [hv] at h; rw [h]; dsimp only [c₀, μ₀]; ring
        have hB_scale' (t : K) : MvPolynomial.eval ![t, t, 0, 0] B = t * (c₀ + μ₀ * t) := by
          rw [hB_fac]; simp [c₀, μ₀]
        have hB_scale0 (t : K) : MvPolynomial.eval ![0, t, 0, 0] B = t ^ d₂ * c₀ := by
          have h := eval_smul_of_isHomogeneous_alg hB t ![0, 1, 0, 0]
          have hv : (fun i ↦ t * (![0, 1, 0, 0] : Fin 4 → K) i) = ![0, t, 0, 0] := by
            funext i; fin_cases i <;> simp
          rw [hv] at h; exact h
        have hB_scale0' (t : K) : MvPolynomial.eval ![0, t, 0, 0] B = t * c₀ := by
          rw [hB_fac]; simp [c₀, μ₀]
        constructor
        · intro h12; subst h12
          have h2 := (hB_scale 2).symm.trans (hB_scale' 2)
          have hμ0 : μ₀ = 0 := (mul_eq_zero.mp (show (2 : K) * μ₀ = 0 by linear_combination -h2)).resolve_left two_ne_zero
          refine ⟨c₀ / a₀, ?_⟩
          rw [hB_fac, hA_eq, hμ0]; simp only [map_zero, zero_mul, add_zero, ← mul_assoc, ← map_mul]
          rw [div_mul_cancel₀ _ ha₀]; ring
        · intro h1lt
          have hc0 : c₀ = 0 := by
            have h2 := (hB_scale0 2).symm.trans (hB_scale0' 2)
            have hne : (2 : K) ^ d₂ - 2 ≠ 0 := by
              simpa [pow_one] using pow_two_sub_pow_two_ne_zero (by omega : d₂ ≠ 1)
            exact (mul_eq_zero.mp (show ((2 : K) ^ d₂ - 2) * c₀ = 0 by linear_combination h2)).resolve_left hne
          by_cases hd2 : d₂ = 2
          · subst hd2
            by_cases hμ : μ₀ = 0
            · left; rw [hB_fac, hc0, hμ]; simp
            · right; refine ⟨rfl, rfl, Or.inr ⟨a₀, μ₀, ha₀, hμ, hA_eq, ?_⟩⟩
              rw [hB_fac, hc0]; simp; ring
          · left
            have hμ0 : μ₀ = 0 := by
              have h2 := (hB_scale 2).symm.trans (hB_scale' 2)
              rw [hc0, zero_add] at h2
              have hne : (2 : K) ^ d₂ - 4 ≠ 0 := by
                have h4 : (2 : K) ^ 2 = 4 := by norm_num
                rw [← h4]; exact pow_two_sub_pow_two_ne_zero hd2
              exact (mul_eq_zero.mp (show ((2 : K) ^ d₂ - 4) * μ₀ = 0 by linear_combination h2)).resolve_left hne
            rw [hB_fac, hc0, hμ0]; simp
      · -- `d₁ = 2`, `rename Fin.rev A = C a₀ * (X 0 - X 1 + X 2) * X 3`!
        have ha₀ : a₀ ≠ 0 := fun h0 ↦ hArev_ne (by rw [hAr, h0, map_zero, zero_mul, zero_mul])
        have hA_eq : A = C a₀ * X 0 * (X 1 - X 2 + X 3) := by
          have h := congrArg (rename Fin.rev) hAr
          rw [hrev_inv, map_mul, map_mul, rename_C, map_add, map_sub, rename_X, rename_X, rename_X, rename_X,
            show (0 : Fin 4).rev = 3 by decide, show (1 : Fin 4).rev = 2 by decide,
            show (2 : Fin 4).rev = 1 by decide, show (3 : Fin 4).rev = 0 by decide] at h
          rw [h]; ring
        have hW0_rev := wronskian4_zero_of_W12_and_diag0 (degreeOf_rename_rev_le_one hMA_A) (degreeOf_rename_rev_le_one hMA_B)
          hW1_rev hW2_rev hArev_ne hW0d_rev ⟨0, 0, 1, by rw [hAr]; simp [ha₀]⟩
        have hW3 : wronskian4 3 A B = 0 := by
          have h := rename_rev_wronskian4 3 A B
          rw [show (3 : Fin 4).rev = 0 by decide, hW0_rev] at h
          exact MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h.trans (map_zero _).symm)
        have hB_fac : B = (X 1 - X 2 + X 3) *
            (C (MvPolynomial.eval ![0, 1, 0, 0] B) +
              C (MvPolynomial.eval ![1, 1, 0, 0] B - MvPolynomial.eval ![0, 1, 0, 0] B) * X 0) := by
          refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (X_ne_zero (0 : Fin 4)) fun x hx ↦ ?_)
          simp only [eval_X] at hx
          simp only [map_sub]
          suffices heq : MvPolynomial.eval x B =
              (x 1 - x 2 + x 3) * (MvPolynomial.eval ![0, 1, 0, 0] B +
                (MvPolynomial.eval ![1, 1, 0, 0] B - MvPolynomial.eval ![0, 1, 0, 0] B) * x 0) by
            simp only [map_mul, map_add, map_sub, eval_C, eval_X, heq, sub_self]
          have hch : MvPolynomial.eval ![x 0, x 1, x 2, x 3] B * MvPolynomial.eval ![x 0, 1, 0, 0] A =
              MvPolynomial.eval ![x 0, 1, 0, 0] B * MvPolynomial.eval ![x 0, x 1, x 2, x 3] A := by
            have hs3 := eval_cross_update_of_wronskian4_zero (hMA_A 3) (hMA_B 3) hW3 ![x 0, 1, 0, 0] (x 3) 0
            have hu1 : update ![x 0, 1, 0, 0] 3 (x 3) = ![x 0, 1, 0, x 3] := by funext i; fin_cases i <;> rfl
            have hu2 : update ![x 0, 1, 0, 0] 3 0 = ![x 0, 1, 0, 0] := by funext i; fin_cases i <;> rfl
            rw [hu1, hu2] at hs3
            have hs12 := eval_cross_slots12_of_W12 hMA_A hMA_B hW1 hW2 hA_ne (x 0) (x 1) (x 2) (x 3) 1 0
            have hAx10 : MvPolynomial.eval ![x 0, 1, 0, x 3] A = a₀ * x 0 * (1 + x 3) := by rw [hA_eq]; simp
            by_cases hx31 : 1 + x 3 ≠ 0
            · have hmul : (a₀ * x 0 * (1 + x 3)) * (MvPolynomial.eval ![x 0, x 1, x 2, x 3] B * MvPolynomial.eval ![x 0, 1, 0, 0] A -
                  MvPolynomial.eval ![x 0, 1, 0, 0] B * MvPolynomial.eval ![x 0, x 1, x 2, x 3] A) = 0 := by
                rw [← hAx10]
                linear_combination MvPolynomial.eval ![x 0, 1, 0, 0] A * hs12 +
                  MvPolynomial.eval ![x 0, x 1, x 2, x 3] A * hs3
              exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (mul_ne_zero ha₀ hx) hx31))
            · push Not at hx31
              have hx32 : 2 + x 3 ≠ 0 := fun h0 ↦ one_ne_zero (by linear_combination h0 - hx31)
              have hs3' := eval_cross_update_of_wronskian4_zero (hMA_A 3) (hMA_B 3) hW3 ![x 0, 2, 0, 0] (x 3) 0
              have hv1 : update ![x 0, 2, 0, 0] 3 (x 3) = ![x 0, 2, 0, x 3] := by funext i; fin_cases i <;> rfl
              have hv2 : update ![x 0, 2, 0, 0] 3 0 = ![x 0, 2, 0, 0] := by funext i; fin_cases i <;> rfl
              rw [hv1, hv2] at hs3'
              have hs12' := eval_cross_slots12_of_W12 hMA_A hMA_B hW1 hW2 hA_ne (x 0) (x 1) (x 2) (x 3) 2 0
              have hs12'' := eval_cross_slots12_of_W12 hMA_A hMA_B hW1 hW2 hA_ne (x 0) 2 0 0 1 0
              have hA020 : MvPolynomial.eval ![x 0, 2, 0, 0] A = 2 * a₀ * x 0 := by
                rw [hA_eq]; simp only [map_mul, map_add, map_sub, eval_C, eval_X,
                  Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
              have hAx20 : MvPolynomial.eval ![x 0, 2, 0, x 3] A = a₀ * x 0 * (2 + x 3) := by rw [hA_eq]; simp
              have hmul : (a₀ * x 0 * (2 + x 3)) * (2 * a₀ * x 0) *
                  (MvPolynomial.eval ![x 0, x 1, x 2, x 3] B * MvPolynomial.eval ![x 0, 1, 0, 0] A -
                   MvPolynomial.eval ![x 0, 1, 0, 0] B * MvPolynomial.eval ![x 0, x 1, x 2, x 3] A) = 0 := by
                rw [← hAx20, ← hA020]
                linear_combination
                  MvPolynomial.eval ![x 0, 2, 0, 0] A * MvPolynomial.eval ![x 0, 1, 0, 0] A * hs12' +
                  MvPolynomial.eval ![x 0, x 1, x 2, x 3] A * MvPolynomial.eval ![x 0, 1, 0, 0] A * hs3' +
                  MvPolynomial.eval ![x 0, x 1, x 2, x 3] A * MvPolynomial.eval ![x 0, 2, 0, x 3] A * hs12''
              exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left
                (mul_ne_zero (mul_ne_zero (mul_ne_zero ha₀ hx) hx32) (mul_ne_zero (mul_ne_zero two_ne_zero ha₀) hx)))
          have hx_eq : (![x 0, x 1, x 2, x 3] : Fin 4 → K) = x := by funext i; fin_cases i <;> rfl
          rw [hx_eq] at hch
          have hA100 : MvPolynomial.eval ![x 0, 1, 0, 0] A = a₀ * x 0 := by rw [hA_eq]; simp
          have hAx : MvPolynomial.eval x A = a₀ * x 0 * (x 1 - x 2 + x 3) := by rw [hA_eq]; simp
          have hBlin : MvPolynomial.eval ![x 0, 1, 0, 0] B =
              MvPolynomial.eval ![0, 1, 0, 0] B +
                (MvPolynomial.eval ![1, 1, 0, 0] B - MvPolynomial.eval ![0, 1, 0, 0] B) * x 0 := by
            have h := eval_update_affine_alg (hMA_B 0) ![0, 1, 0, 0] (x 0)
            have hvx : update (![0, 1, 0, 0] : Fin 4 → K) 0 (x 0) = ![x 0, 1, 0, 0] := by funext i; fin_cases i <;> rfl
            have hv0 : update (![0, 1, 0, 0] : Fin 4 → K) 0 0 = ![0, 1, 0, 0] := by funext i; fin_cases i <;> rfl
            have hv1 : update (![0, 1, 0, 0] : Fin 4 → K) 0 1 = ![1, 1, 0, 0] := by funext i; fin_cases i <;> rfl
            rwa [hvx, hv0, hv1] at h
          rw [hA100, hAx, hBlin] at hch
          exact mul_right_cancel₀ (mul_ne_zero ha₀ hx) (by linear_combination hch)
        set c₀ := MvPolynomial.eval ![0, 1, 0, 0] B
        set μ₀ := MvPolynomial.eval ![1, 1, 0, 0] B - MvPolynomial.eval ![0, 1, 0, 0] B
        have hB_scale (t : K) : MvPolynomial.eval ![t, t, 0, 0] B = t ^ d₂ * (c₀ + μ₀) := by
          have h := eval_smul_of_isHomogeneous_alg hB t ![1, 1, 0, 0]
          have hv : (fun i ↦ t * (![1, 1, 0, 0] : Fin 4 → K) i) = ![t, t, 0, 0] := by
            funext i; fin_cases i <;> simp
          rw [hv] at h; rw [h]; dsimp only [c₀, μ₀]; ring
        have hB_scale' (t : K) : MvPolynomial.eval ![t, t, 0, 0] B = t * (c₀ + μ₀ * t) := by
          rw [hB_fac]; simp [c₀, μ₀]
        have hB_scale0 (t : K) : MvPolynomial.eval ![0, t, 0, 0] B = t ^ d₂ * c₀ := by
          have h := eval_smul_of_isHomogeneous_alg hB t ![0, 1, 0, 0]
          have hv : (fun i ↦ t * (![0, 1, 0, 0] : Fin 4 → K) i) = ![0, t, 0, 0] := by
            funext i; fin_cases i <;> simp
          rw [hv] at h; exact h
        have hB_scale0' (t : K) : MvPolynomial.eval ![0, t, 0, 0] B = t * c₀ := by
          rw [hB_fac]; simp [c₀, μ₀]
        have hc0 : c₀ = 0 := by
          have h2 := (hB_scale0 2).symm.trans (hB_scale0' 2)
          have hne : (2 : K) ^ d₂ - 2 ≠ 0 := by
            simpa [pow_one] using pow_two_sub_pow_two_ne_zero (by omega : d₂ ≠ 1)
          exact (mul_eq_zero.mp (show ((2 : K) ^ d₂ - 2) * c₀ = 0 by linear_combination h2)).resolve_left hne
        constructor
        · intro h22; subst h22
          refine ⟨μ₀ / a₀, ?_⟩
          rw [hB_fac, hA_eq, hc0]; simp only [map_zero, zero_add]
          have h1 : (C (μ₀ / a₀) * C a₀ : MvPolynomial (Fin 4) K) = C μ₀ := by
            rw [← map_mul, div_mul_cancel₀ _ ha₀]
          calc (X (1 : Fin 4) - X 2 + X 3) * (C μ₀ * X 0)
              = (C (μ₀ / a₀) * C a₀) * X 0 * (X 1 - X 2 + X 3) := by rw [h1]; ring
            _ = C (μ₀ / a₀) * (C a₀ * X 0 * (X 1 - X 2 + X 3)) := by ring
        · intro h2lt
          left
          have hμ0 : μ₀ = 0 := by
            have h2 := (hB_scale 2).symm.trans (hB_scale' 2)
            rw [hc0, zero_add] at h2
            have hne : (2 : K) ^ d₂ - 4 ≠ 0 := by
              have h4 : (2 : K) ^ 2 = 4 := by norm_num
              rw [← h4]; exact pow_two_sub_pow_two_ne_zero (by omega : d₂ ≠ 2)
            exact (mul_eq_zero.mp (show ((2 : K) ^ d₂ - 4) * μ₀ = 0 by linear_combination h2)).resolve_left hne
          rw [hB_fac, hc0, hμ0]; simp
    · -- Both `A_L ≠ 0` and `A_R ≠ 0` ⇒ `W₀ = W₁ = W₂ = W₃ = 0`!
      push Not at hAL hAR
      have hW0 := wronskian4_zero_of_W12_and_diag0 hMA_A hMA_B hW1 hW2 hA_ne hW0d hAR
      have hArev_ne : rename Fin.rev A ≠ 0 := fun h0 ↦
        hA_ne (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))
      have hW1_rev : wronskian4 1 (rename Fin.rev A) (rename Fin.rev B) = 0 := by
        have h := rename_rev_wronskian4 2 A B
        rw [show (2 : Fin 4).rev = 1 by decide, hW2, map_zero] at h; exact h.symm
      have hW2_rev : wronskian4 2 (rename Fin.rev A) (rename Fin.rev B) = 0 := by
        have h := rename_rev_wronskian4 1 A B
        rw [show (1 : Fin 4).rev = 2 by decide, hW1, map_zero] at h; exact h.symm
      have hW0d_rev : ∀ t c : K, MvPolynomial.eval ![0, t, c, c - t]
          (wronskian4 0 (rename Fin.rev A) (rename Fin.rev B)) = 0 := by
        intro t c
        have h := rename_rev_wronskian4 3 A B
        rw [show (3 : Fin 4).rev = 0 by decide] at h
        rw [← h, eval_rename]
        have hc : ((![0, t, c, c - t] : Fin 4 → K) ∘ Fin.rev) = ![c - t, (c - t) + t, t, 0] := by
          funext i; fin_cases i <;> simp
        rw [hc]; exact hW3d (c - t) t
      have hAR_rev : ∃ a t c : K, MvPolynomial.eval ![a, t, c, c - t] (rename Fin.rev A) ≠ 0 := by
        obtain ⟨a, t, x3, hne⟩ := hAL
        refine ⟨x3, t, a + t, ?_⟩
        rw [eval_rename]
        have hc : ((![x3, t, a + t, a + t - t] : Fin 4 → K) ∘ Fin.rev) = ![a, a + t, t, x3] := by
          funext i; fin_cases i <;> simp
        rwa [hc]
      have hW0_rev := wronskian4_zero_of_W12_and_diag0 (degreeOf_rename_rev_le_one hMA_A) (degreeOf_rename_rev_le_one hMA_B)
        hW1_rev hW2_rev hArev_ne hW0d_rev hAR_rev
      have hW3 : wronskian4 3 A B = 0 := by
        have h := rename_rev_wronskian4 3 A B
        rw [show (3 : Fin 4).rev = 0 by decide, hW0_rev] at h
        exact MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h.trans (map_zero _).symm)
      have hW : ∀ m : Fin 4, wronskian4 m A B = 0 := fun m ↦ by fin_cases m <;> assumption
      obtain ⟨h1, h2⟩ := prop_or_zero_of_eval_cross_all hA hB hA_ne
        (eval_cross_all_of_W0123 hMA_A hMA_B hW hA_ne)
      exact ⟨h1, fun hlt ↦ Or.inl (h2 (ne_of_lt hlt))⟩

/-! ### 4. 4-of-5-Faces Injectivity & `ε^{4d+1}` Slope Kill (ALL `(p, q) ≠ (0, 0)`) -/

private theorem pderiv_adj_of_zero {P : MvPolynomial (Fin 4) K} {m : Fin 4}
    (hMA : P.degreeOf m ≤ 1) {p q : K} {u : Fin 5 → K}
    (h1 : MvPolynomial.eval (w5Vec p q u m.castSucc) P = 0)
    (h2 : MvPolynomial.eval (w5Vec p q u m.succ) P = 0) :
    (q5Val p q u m.castSucc - q5Val p q u m.succ) *
      MvPolynomial.eval (w5Vec p q u m.castSucc) (pderiv m P) = 0 := by
  have hw0 : update (w5Vec p q u m.castSucc) m (q5Val p q u m.succ) = w5Vec p q u m.castSucc := by
    funext k
    by_cases hk : k = m
    · subst hk; simp [w5Vec]
    · rw [update_of_ne hk]
  have hw1 : update (w5Vec p q u m.castSucc) m (q5Val p q u m.castSucc) = w5Vec p q u m.succ := by
    funext k
    by_cases hk : k = m
    · subst hk; simp [w5Vec]
    · rw [update_of_ne hk]; simp [w5Vec, succAbove_castSucc_lt_alg m k hk]
  have hEv (c : K) : MvPolynomial.eval (update (w5Vec p q u m.castSucc) m c) P =
      MvPolynomial.eval (w5Vec p q u m.castSucc) (killVarBT m P) +
        c * MvPolynomial.eval (w5Vec p q u m.castSucc) (pderiv m P) := by
    have h := congrArg (MvPolynomial.eval (update (w5Vec p q u m.castSucc) m c))
      (eq_killVarBT_add_X_mul_pderiv hMA)
    rw [map_add, map_mul, eval_X, update_self,
      eval_eq_of_deg0_alg (degreeOf_killVarBT_self m P) (fun k hk ↦ update_of_ne hk c (w5Vec p q u m.castSucc)),
      eval_eq_of_deg0_alg (degreeOf_pderiv_self_eq_zero_bt hMA) (fun k hk ↦ update_of_ne hk c (w5Vec p q u m.castSucc))] at h
    exact h
  have ha := hEv (q5Val p q u m.succ); rw [hw0, h1] at ha
  have hb := hEv (q5Val p q u m.castSucc); rw [hw1, h2] at hb
  linear_combination ha - hb

private theorem eq_zero_of_pderiv_eq_zero_homog [CharZero K] {P : MvPolynomial (Fin 4) K} {d : ℕ}
    (hP : P.IsHomogeneous d) (hd : 1 ≤ d) (hpd : ∀ m : Fin 4, pderiv m P = 0) : P = 0 := by
  ext s
  rw [AddMonoidAlgebra.coeff_zero]
  by_contra hne
  have hdeg := hP hne
  simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hdeg
  have hs0 : s ≠ 0 := fun h0 ↦ by rw [h0] at hdeg; simp at hdeg; omega
  obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.mpr hs0
  have hsm : 1 ≤ s m := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm)
  have hpd0 := congrArg (fun F : MvPolynomial (Fin 4) K ↦ F.coeff (s - Finsupp.single m 1)) (hpd m)
  rw [AddMonoidAlgebra.coeff_zero, coeff_pderiv] at hpd0
  have hadd : s - Finsupp.single m 1 + Finsupp.single m 1 = s := by
    ext k
    simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases hkm : k = m
    · subst hkm; simp; omega
    · simp [Ne.symm hkm]
  have hval : ((s - Finsupp.single m 1 : Fin 4 →₀ ℕ) m) + 1 = s m := by
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]; omega
  rw [hadd, show (((s - Finsupp.single m 1 : Fin 4 →₀ ℕ) m : K) + 1) = (s m : K) by exact_mod_cast hval] at hpd0
  have hcast : ((s m : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [Finsupp.coe_zero, Pi.zero_apply] at hpd0
  exact hne ((mul_eq_zero.mp hpd0).resolve_right hcast)

/-- Helper: if `P` is multiaffine homogeneous of degree `d ≥ 1` depending ONLY on `(X i, X j)`
(`i ≠ j`), then `P = C a * X i + C b * X j` (`d = 1`) or `C c * X i * X j` (`d = 2`) or `0`! -/
private theorem eq_two_var_of_deg0 {P : MvPolynomial (Fin 4) K} {d : ℕ}
    (hMA : ∀ m, P.degreeOf m ≤ 1) (hP : P.IsHomogeneous d) (hd : 1 ≤ d)
    {i j : Fin 4} (hij : i ≠ j) (hdeg : ∀ k : Fin 4, k ≠ i → k ≠ j → P.degreeOf k = 0) :
    (d = 1 ∧ ∃ a b : K, P = C a * X i + C b * X j) ∨
    (d = 2 ∧ ∃ c : K, P = C c * X i * X j) ∨
    P = 0 := by
  have hsupp (s : Fin 4 →₀ ℕ) (hs : P.coeff s ≠ 0) :
      s i ≤ 1 ∧ s j ≤ 1 ∧ (∀ k, k ≠ i → k ≠ j → s k = 0) ∧ s i + s j = d := by
    have hsi : s i ≤ 1 := (monomial_le_degreeOf i (mem_support_iff.mpr hs)).trans (hMA i)
    have hsj : s j ≤ 1 := (monomial_le_degreeOf j (mem_support_iff.mpr hs)).trans (hMA j)
    have hsk : ∀ k, k ≠ i → k ≠ j → s k = 0 := fun k hki hkj ↦
      Nat.eq_zero_of_le_zero ((monomial_le_degreeOf k (mem_support_iff.mpr hs)).trans_eq (hdeg k hki hkj))
    have hsum := hP hs
    simp only [Finsupp.weight_apply, Pi.one_apply, smul_eq_mul, mul_one] at hsum
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hsum
    have hpair : ∑ k : Fin 4, s k = s i + s j := by
      have hsub : ({i, j} : Finset (Fin 4)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_sdiff hsub]
      have h0 : ∑ k ∈ Finset.univ \ ({i, j} : Finset (Fin 4)), s k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_sdiff] at hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        exact hsk k hk.2.1 hk.2.2
      rw [h0, zero_add, Finset.sum_pair hij]
    exact ⟨hsi, hsj, hsk, hpair.symm.trans hsum⟩
  by_cases hd1 : d = 1
  · subst hd1; left; refine ⟨rfl, P.coeff (Finsupp.single i 1), P.coeff (Finsupp.single j 1), ?_⟩
    ext s
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_C_mul,
      MvPolynomial.coeff_X, MvPolynomial.coeff_X]
    by_cases hs : P.coeff s ≠ 0
    · obtain ⟨hsi, hsj, hsk, hsum⟩ := hsupp s hs
      have hcases : (s i = 1 ∧ s j = 0) ∨ (s i = 0 ∧ s j = 1) := by omega
      rcases hcases with ⟨hi1, hj0⟩ | ⟨hi0, hj1⟩
      · have hs_eq : s = Finsupp.single i 1 := by
          ext k; by_cases hki : k = i
          · subst hki; simp [hi1]
          · by_cases hkj : k = j
            · subst hkj; simp [hj0, Ne.symm hij]
            · simp [hsk k hki hkj, Ne.symm hki]
        subst hs_eq
        have hne_ji : Finsupp.single j (1 : ℕ) ≠ Finsupp.single i 1 := fun h ↦ by
          have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f i) h
          simp [Ne.symm hij] at this
        simp [hne_ji]
      · have hs_eq : s = Finsupp.single j 1 := by
          ext k; by_cases hkj : k = j
          · subst hkj; simp [hj1]
          · by_cases hki : k = i
            · subst hki; simp [hi0, hij]
            · simp [hsk k hki hkj, Ne.symm hkj]
        subst hs_eq
        have hne_ij : Finsupp.single i (1 : ℕ) ≠ Finsupp.single j 1 := fun h ↦ by
          have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f i) h
          simp [hij] at this
        simp [hne_ij]
    · push Not at hs
      rw [hs]
      have hne_ij : Finsupp.single i (1 : ℕ) ≠ Finsupp.single j 1 := fun h ↦ by
        have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f i) h
        simp [hij] at this
      by_cases hi : Finsupp.single i (1 : ℕ) = s
      · subst hi; simp [hs, hne_ij.symm]
      · by_cases hj : Finsupp.single j (1 : ℕ) = s
        · subst hj; simp [hs, hne_ij]
        · simp [hi, hj]
  · by_cases hd2 : d = 2
    · subst hd2; right; left; refine ⟨rfl, P.coeff (Finsupp.single i 1 + Finsupp.single j 1), ?_⟩
      ext s
      have hmon : (C (P.coeff (Finsupp.single i 1 + Finsupp.single j 1)) * X i * X j : MvPolynomial (Fin 4) K) =
          monomial (Finsupp.single i 1 + Finsupp.single j 1) (P.coeff (Finsupp.single i 1 + Finsupp.single j 1)) := by
        rw [monomial_eq, Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]
        have hi : (Finsupp.single i (1 : ℕ)).prod (fun x e ↦ (X x : MvPolynomial (Fin 4) K) ^ e) = X i := by
          simp [Finsupp.prod_single_index]
        have hj : (Finsupp.single j (1 : ℕ)).prod (fun x e ↦ (X x : MvPolynomial (Fin 4) K) ^ e) = X j := by
          simp [Finsupp.prod_single_index]
        change _ = C _ * ((Finsupp.single i (1 : ℕ)).prod (fun x e ↦ (X x : MvPolynomial (Fin 4) K) ^ e) *
          (Finsupp.single j (1 : ℕ)).prod (fun x e ↦ (X x : MvPolynomial (Fin 4) K) ^ e))
        rw [hi, hj]; ring
      rw [hmon, coeff_monomial]
      by_cases hs : P.coeff s ≠ 0
      · obtain ⟨hsi, hsj, hsk, hsum⟩ := hsupp s hs
        have hs_eq : Finsupp.single i (1 : ℕ) + Finsupp.single j 1 = s := by
          ext k; by_cases hki : k = i
          · subst hki; simp [Ne.symm hij]; omega
          · by_cases hkj : k = j
            · subst hkj; simp [hij]; omega
            · simp [hsk k hki hkj, Ne.symm hki, Ne.symm hkj]
        simp [hs_eq]
      · push Not at hs; rw [hs]
        split_ifs with heq
        · rw [heq, hs]
        · rfl
    · right; right; ext s; rw [AddMonoidAlgebra.coeff_zero]
      by_contra hs
      obtain ⟨hsi, hsj, _, hsum⟩ := hsupp s hs
      omega

set_option maxHeartbeats 800000 in
/-- **4-of-5-Faces Injectivity (ALL `(p, q) ≠ (0, 0)`, ALL `d ∈ {1, 2, 3, 4}`, ALL `j₀ : Fin 5`):**
if a multiaffine homogeneous `P` of degree `d ≥ 1` vanishes on `w5Vec p q u i` for ALL 4 faces
`i ≠ j₀`, then `P = 0`! -/
theorem eq_zero_of_four_faces_zero [CharZero K] {p q : K} (hpq : p ≠ 0 ∨ q ≠ 0)
    {P : MvPolynomial (Fin 4) K} {d : ℕ}
    (hMA : ∀ m, P.degreeOf m ≤ 1) (hP : P.IsHomogeneous d) (hd : 1 ≤ d)
    (j₀ : Fin 5) (hzero : ∀ i : Fin 5, i ≠ j₀ → ∀ u : Fin 5 → K, MvPolynomial.eval (w5Vec p q u i) P = 0) :
    P = 0 := by
  -- Helper: reduce `j₀ ∈ {3, 4}` to `j₀ ∈ {1, 0}` via `Fin.rev`!
  have hcore : ∀ (P' : MvPolynomial (Fin 4) K), (∀ m, P'.degreeOf m ≤ 1) → P'.IsHomogeneous d →
      ∀ j' : Fin 5, j' = 0 ∨ j' = 1 ∨ j' = 2 →
      (∀ i : Fin 5, i ≠ j' → ∀ u : Fin 5 → K, MvPolynomial.eval (w5Vec p q u i) P' = 0) → P' = 0 := by
    intro P' hMA' hP' j' hj' h0'
    -- Helper: `pderiv 1 P' = 0` and `pderiv 2 P' = 0` from `(1, 2)` and `(2, 3)` (works for BOTH `q ≠ 0` and `q = 0`!)
    have hpd1_of (h1 : ∀ u, MvPolynomial.eval (w5Vec p q u 1) P' = 0)
        (h2 : ∀ u, MvPolynomial.eval (w5Vec p q u 2) P' = 0) : pderiv 1 P' = 0 := by
      by_cases hq : q ≠ 0
      · exact eq_zero_of_slot1_q_ne_zero hq (isHomogeneous_pderiv_alg 1 hP' hd)
          (degreeOf_pderiv_self_eq_zero_bt (hMA' 1))
          (fun u ↦ pderiv_adj_of_zero (hMA' 1) (h1 u) (h2 u))
      · push Not at hq; subst hq
        have hp : p ≠ 0 := hpq.resolve_right (by simp)
        have hD : (X 0 * (X 2 - X 3) : MvPolynomial (Fin 4) K) ≠ 0 := by
          refine mul_ne_zero (X_ne_zero 0) ?_
          intro h0; have h := congrArg (MvPolynomial.eval ![0, 0, 1, 0]) h0; simp at h
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hD fun x hx ↦ ?_
        simp only [map_mul, map_sub, eval_X, mul_ne_zero_iff] at hx
        obtain ⟨hx0, hxd⟩ := hx
        set a := x 0; set dd := x 2 - x 3; set b := a + dd; set c := x 2
        have hba : b - a ≠ 0 := by dsimp only [b]; rwa [add_sub_cancel_left]
        have hpar := q5Val_q_zero_param p a b c hba
        set u : Fin 5 → K := ![0, 1, b / (b - a), c + b / (b - a) - (b - a), c + b / (b - a)]
        have hstep := pderiv_adj_of_zero (hMA' 1) (h1 u) (h2 u)
        have hdiff_ne : q5Val p 0 u 1 - q5Val p 0 u 2 ≠ 0 := by
          rw [hpar.2.1, hpar.2.2.1]
          have : p * b - p * (b - a) = p * a := by ring
          rw [this]; exact mul_ne_zero hp hx0
        have hpd0 : MvPolynomial.eval (w5Vec p 0 u 1) (pderiv 1 P') = 0 :=
          (mul_eq_zero.mp hstep).resolve_left hdiff_ne
        have hagree : MvPolynomial.eval (w5Vec p 0 u 1) (pderiv 1 P') =
            MvPolynomial.eval (fun i ↦ p * x i) (pderiv 1 P') := by
          rw [w5Vec_eq_1]
          refine eval_eq_of_deg0_alg (degreeOf_pderiv_self_eq_zero_bt (hMA' 1)) fun k hk ↦ ?_
          fin_cases k
          · change q5Val p 0 u 0 = p * x 0; exact hpar.1
          · exact absurd rfl hk
          · change q5Val p 0 u 3 = p * x 2; exact hpar.2.2.2.1
          · change q5Val p 0 u 4 = p * x 3; rw [hpar.2.2.2.2]; dsimp only [b, c, dd]; ring
        rw [hagree, eval_smul_of_isHomogeneous_alg (isHomogeneous_pderiv_alg 1 hP' hd)] at hpd0
        exact (mul_eq_zero.mp hpd0).resolve_left (pow_ne_zero _ hp)
    have hpd2_of (h2 : ∀ u, MvPolynomial.eval (w5Vec p q u 2) P' = 0)
        (h3 : ∀ u, MvPolynomial.eval (w5Vec p q u 3) P' = 0) : pderiv 2 P' = 0 := by
      -- Transport to `hpd1_of` via `Fin.rev`!
      have h1r (u : Fin 5 → K) : MvPolynomial.eval (w5Vec p q u 1) (rename Fin.rev P') = 0 := by
        rw [eval_rename]
        have h := h3 (u ∘ Fin.rev); rw [w5Vec_comp_rev] at h
        simpa [show (3 : Fin 5).rev = 1 by decide] using h
      have h2r (u : Fin 5 → K) : MvPolynomial.eval (w5Vec p q u 2) (rename Fin.rev P') = 0 := by
        rw [eval_rename]
        have h := h2 (u ∘ Fin.rev); rw [w5Vec_comp_rev] at h
        simpa [show (2 : Fin 5).rev = 2 by decide] using h
      have hpd1r : pderiv 1 (rename Fin.rev P') = 0 := by
        by_cases hq : q ≠ 0
        · exact eq_zero_of_slot1_q_ne_zero hq (isHomogeneous_pderiv_alg 1 (isHomogeneous_rename_rev hP') hd)
            (degreeOf_pderiv_self_eq_zero_bt (degreeOf_rename_rev_le_one hMA' 1))
            (fun u ↦ pderiv_adj_of_zero (degreeOf_rename_rev_le_one hMA' 1) (h1r u) (h2r u))
        · push Not at hq; subst hq
          have hp : p ≠ 0 := hpq.resolve_right (by simp)
          have hD : (X 0 * (X 2 - X 3) : MvPolynomial (Fin 4) K) ≠ 0 := by
            refine mul_ne_zero (X_ne_zero 0) ?_
            intro h0; have h := congrArg (MvPolynomial.eval ![0, 0, 1, 0]) h0; simp at h
          refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hD fun x hx ↦ ?_
          simp only [map_mul, map_sub, eval_X, mul_ne_zero_iff] at hx
          obtain ⟨hx0, hxd⟩ := hx
          set a := x 0; set dd := x 2 - x 3; set b := a + dd; set c := x 2
          have hba : b - a ≠ 0 := by dsimp only [b]; rwa [add_sub_cancel_left]
          have hpar := q5Val_q_zero_param p a b c hba
          set u : Fin 5 → K := ![0, 1, b / (b - a), c + b / (b - a) - (b - a), c + b / (b - a)]
          have hstep := pderiv_adj_of_zero (degreeOf_rename_rev_le_one hMA' 1) (h1r u) (h2r u)
          have hdiff_ne : q5Val p 0 u 1 - q5Val p 0 u 2 ≠ 0 := by
            rw [hpar.2.1, hpar.2.2.1]
            have : p * b - p * (b - a) = p * a := by ring
            rw [this]; exact mul_ne_zero hp hx0
          have hpd0 : MvPolynomial.eval (w5Vec p 0 u 1) (pderiv 1 (rename Fin.rev P')) = 0 :=
            (mul_eq_zero.mp hstep).resolve_left hdiff_ne
          have hagree : MvPolynomial.eval (w5Vec p 0 u 1) (pderiv 1 (rename Fin.rev P')) =
              MvPolynomial.eval (fun i ↦ p * x i) (pderiv 1 (rename Fin.rev P')) := by
            rw [w5Vec_eq_1]
            refine eval_eq_of_deg0_alg (degreeOf_pderiv_self_eq_zero_bt (degreeOf_rename_rev_le_one hMA' 1)) fun k hk ↦ ?_
            fin_cases k
            · change q5Val p 0 u 0 = p * x 0; exact hpar.1
            · exact absurd rfl hk
            · change q5Val p 0 u 3 = p * x 2; exact hpar.2.2.2.1
            · change q5Val p 0 u 4 = p * x 3; rw [hpar.2.2.2.2]; dsimp only [b, c, dd]; ring
          rw [hagree, eval_smul_of_isHomogeneous_alg (isHomogeneous_pderiv_alg 1 (isHomogeneous_rename_rev hP') hd)] at hpd0
          exact (mul_eq_zero.mp hpd0).resolve_left (pow_ne_zero _ hp)
      have hcomm := MvPolynomial.pderiv_rename Fin.rev_injective (2 : Fin 4) P'
      rw [show (2 : Fin 4).rev = 1 by decide, hpd1r] at hcomm
      exact MvPolynomial.rename_injective Fin.rev Fin.rev_injective (hcomm.symm.trans (map_zero _).symm)
    -- Helper: `pderiv m F = 0 → F.degreeOf m = 0` (over `CharZero K`, multiaffine!)
    have hdeg0_of_pd (F : MvPolynomial (Fin 4) K) (m : Fin 4) (hFMA : F.degreeOf m ≤ 1)
        (hpd : pderiv m F = 0) : F.degreeOf m = 0 := by
      have hdec := eq_killVarBT_add_X_mul_pderiv hFMA
      rw [hpd, mul_zero, add_zero] at hdec
      rw [hdec]; exact degreeOf_killVarBT_self m F
    -- Helper: `q5Val p q` is nonzero at SOME `u` for every `m`!
    have hq0_ne : ∃ u : Fin 5 → K, q5Val p q u 0 ≠ 0 := by
      by_cases hq : q ≠ 0
      · exact ⟨![0, 0, 1, 2, 2], by rw [(eval_q5Val_pat1 p q 2 2).1]; ring_nf; exact mul_ne_zero hq two_ne_zero⟩
      · push Not at hq; subst hq
        exact ⟨![0, 1, 0, 1, 0], by rw [(eval_q5Val_pat2 p 0 1 0).1]; simpa using hpq.resolve_right (by simp)⟩
    -- Helper for `pderiv 3 P' = 0` when `q ≠ 0` and faces `3, 4` vanish:
    have hpd3_of_q_ne (hq : q ≠ 0) (h3 : ∀ u, MvPolynomial.eval (w5Vec p q u 3) P' = 0)
        (h4 : ∀ u, MvPolynomial.eval (w5Vec p q u 4) P' = 0) : pderiv 3 P' = 0 := by
      have h1r : ∀ u : Fin 5 → K, (q5Val p q u 0 - q5Val p q u 1) *
          MvPolynomial.eval (w5Vec p q u 0) (rename Fin.rev (pderiv 3 P')) = 0 := by
        intro u
        rw [eval_rename]
        have hstep := pderiv_adj_of_zero (hMA' 3) (h3 (u ∘ Fin.rev)) (h4 (u ∘ Fin.rev))
        simp only [q5Val_comp_rev, w5Vec_comp_rev,
          show (Fin.castSucc (3 : Fin 4)).rev = 1 by decide,
          show (Fin.succ (3 : Fin 4)).rev = 0 by decide] at hstep
        -- Wait: `w5Vec p q u 1 ∘ Fin.rev` differs from `w5Vec p q u 0 ∘ Fin.rev` ONLY at slot `3`!
        have heq_ev : MvPolynomial.eval (w5Vec p q u 1 ∘ Fin.rev) (pderiv 3 P') =
            MvPolynomial.eval (w5Vec p q u 0 ∘ Fin.rev) (pderiv 3 P') := by
          refine eval_eq_of_deg0_alg (degreeOf_pderiv_self_eq_zero_bt (hMA' 3)) fun k hk ↦ ?_
          rw [w5Vec_eq_1, w5Vec_eq_0]
          fin_cases k
          · rfl
          · rfl
          · rfl
          · exact absurd rfl hk
        rw [heq_ev] at hstep
        linear_combination -hstep
      have hhom3 : (rename Fin.rev (pderiv 3 P')).IsHomogeneous (d - 1) :=
        isHomogeneous_rename_rev (isHomogeneous_pderiv_alg 3 hP' hd)
      have hdeg0r : (rename Fin.rev (pderiv 3 P')).degreeOf 0 = 0 := by
        refine Nat.eq_zero_of_le_zero (degreeOf_le_iff.mpr fun s hs ↦ ?_)
        have ht : (s.comapDomain Fin.rev Fin.rev_injective.injOn).mapDomain Fin.rev = s :=
          Finsupp.mapDomain_comapDomain Fin.rev Fin.rev_injective s (fun v _ ↦ ⟨v.rev, Fin.rev_rev v⟩)
        have hc := mem_support_iff.mp hs
        rw [← ht, coeff_rename_mapDomain Fin.rev Fin.rev_injective] at hc
        have hle := (monomial_le_degreeOf (3 : Fin 4) (mem_support_iff.mpr hc)).trans_eq
          (degreeOf_pderiv_self_eq_zero_bt (hMA' 3))
        simpa [Finsupp.comapDomain_apply, show (0 : Fin 4).rev = 3 by decide] using hle
      have hr0 := eq_zero_of_slot0_q_ne_zero hq hhom3 hdeg0r h1r
      exact MvPolynomial.rename_injective Fin.rev Fin.rev_injective (hr0.trans (map_zero _).symm)
    rcases hj' with rfl | rfl | rfl
    · -- `j' = 0`: faces `1, 2, 3, 4` vanish!
      have hpd1 := hpd1_of (h0' 1 (by decide)) (h0' 2 (by decide))
      have hpd2 := hpd2_of (h0' 2 (by decide)) (h0' 3 (by decide))
      have hdeg1 := hdeg0_of_pd P' 1 (hMA' 1) hpd1
      have hdeg2 := hdeg0_of_pd P' 2 (hMA' 2) hpd2
      have hpd3 : pderiv 3 P' = 0 := by
        have hdeg13 : (pderiv 3 P').degreeOf 1 = 0 :=
          Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt 3 1 P').trans_eq hdeg1)
        have hdeg23 : (pderiv 3 P').degreeOf 2 = 0 :=
          Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt 3 2 P').trans_eq hdeg2)
        have hdeg33 : (pderiv 3 P').degreeOf 3 = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA' 3)
        by_cases hq : q ≠ 0
        · exact hpd3_of_q_ne hq (h0' 3 (by decide)) (h0' 4 (by decide))
        · push Not at hq; subst hq
          have hp : p ≠ 0 := hpq.resolve_right (by simp)
          refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (X_ne_zero (0 : Fin 4)) fun x hx ↦ ?_
          simp only [eval_X] at hx
          have hba : (x 0 + 1) - x 0 ≠ 0 := by ring_nf; exact one_ne_zero
          have hpar := q5Val_q_zero_param p (x 0) (x 0 + 1) 0 hba
          set u : Fin 5 → K := ![0, 1, (x 0 + 1) / (x 0 + 1 - x 0),
            0 + (x 0 + 1) / (x 0 + 1 - x 0) - (x 0 + 1 - x 0), 0 + (x 0 + 1) / (x 0 + 1 - x 0)]
          have hstep := pderiv_adj_of_zero (hMA' 3) (h0' 3 (by decide) u) (h0' 4 (by decide) u)
          have hdiff_ne : q5Val p 0 u 3 - q5Val p 0 u 4 ≠ 0 := by
            rw [hpar.2.2.2.1, hpar.2.2.2.2]; simp [hp]
          have hpd0 : MvPolynomial.eval (w5Vec p 0 u 3) (pderiv 3 P') = 0 :=
            (mul_eq_zero.mp hstep).resolve_left hdiff_ne
          have hagree : MvPolynomial.eval (w5Vec p 0 u 3) (pderiv 3 P') =
              MvPolynomial.eval (fun i ↦ p * x i) (pderiv 3 P') := by
            have h1 := eval_eq_of_deg0_alg hdeg13 (x := w5Vec p 0 u 3)
              (y := update (w5Vec p 0 u 3) 1 (p * x 1)) (fun k hk ↦ (update_of_ne hk _ _).symm)
            have h2 := eval_eq_of_deg0_alg hdeg23 (x := update (w5Vec p 0 u 3) 1 (p * x 1))
              (y := update (update (w5Vec p 0 u 3) 1 (p * x 1)) 2 (p * x 2)) (fun k hk ↦ (update_of_ne hk _ _).symm)
            have h3 := eval_eq_of_deg0_alg hdeg33
              (x := update (update (w5Vec p 0 u 3) 1 (p * x 1)) 2 (p * x 2))
              (y := fun i ↦ p * x i) (fun k hk ↦ by
                rw [w5Vec_eq_3]
                fin_cases k
                · change q5Val p 0 u 0 = p * x 0; exact hpar.1
                · simp
                · simp
                · exact absurd rfl hk)
            exact h1.trans (h2.trans h3)
          rw [hagree, eval_smul_of_isHomogeneous_alg (isHomogeneous_pderiv_alg 3 hP' hd)] at hpd0
          exact (mul_eq_zero.mp hpd0).resolve_left (pow_ne_zero _ hp)
      have hdeg3 := hdeg0_of_pd P' 3 (hMA' 3) hpd3
      -- `P'` depends ONLY on `X 0`!
      rcases eq_two_var_of_deg0 hMA' hP' hd (by decide : (0 : Fin 4) ≠ 1)
          (fun k hk0 hk1 ↦ by fin_cases k <;> [exact absurd rfl hk0; exact absurd rfl hk1; exact hdeg2; exact hdeg3]) with
        ⟨rfl, a, b, hP_eq⟩ | ⟨rfl, c, hP_eq⟩ | hP0
      · have hb : b = 0 := by
          have h := congrArg (pderiv 1) hP_eq
          rw [hpd1] at h
          have hv := congrArg (MvPolynomial.eval 0) h
          simp [Derivation.leibniz, pderiv_X] at hv
          exact hv.symm
        obtain ⟨u, hu⟩ := hq0_ne
        have h1 := h0' 1 (by decide) u
        rw [hP_eq, hb, w5Vec_eq_1] at h1
        simp only [map_mul, map_zero, zero_mul, add_zero, eval_C, eval_X,
          Matrix.cons_val_zero] at h1
        have ha : a = 0 := (mul_eq_zero.mp h1).resolve_right hu
        rw [hP_eq, ha, hb]; simp
      · have hc : c = 0 := by
          have h := congrArg (pderiv 1) hP_eq
          rw [hpd1] at h
          have hv := congrArg (MvPolynomial.eval ![1, 0, 0, 0]) h
          simp [Derivation.leibniz, pderiv_X] at hv
          exact hv.symm
        rw [hP_eq, hc]; simp
      · exact hP0
    · -- `j' = 1`: faces `0, 2, 3, 4` vanish!
      have hpd2 := hpd2_of (h0' 2 (by decide)) (h0' 3 (by decide))
      have hdeg2 := hdeg0_of_pd P' 2 (hMA' 2) hpd2
      have hpd3 : pderiv 3 P' = 0 := by
        have hdeg23 : (pderiv 3 P').degreeOf 2 = 0 :=
          Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt 3 2 P').trans_eq hdeg2)
        have hdeg33 : (pderiv 3 P').degreeOf 3 = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA' 3)
        by_cases hq : q ≠ 0
        · exact hpd3_of_q_ne hq (h0' 3 (by decide)) (h0' 4 (by decide))
        · push Not at hq; subst hq
          have hp : p ≠ 0 := hpq.resolve_right (by simp)
          have hD : (X 1 - X 0 : MvPolynomial (Fin 4) K) ≠ 0 := by
            intro h0; have h := congrArg (MvPolynomial.eval ![0, 1, 0, 0]) h0; simp at h
          refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hD fun x hx ↦ ?_
          simp only [map_sub, eval_X] at hx
          have hpar := q5Val_q_zero_param p (x 0) (x 1) 0 hx
          set u : Fin 5 → K := ![0, 1, x 1 / (x 1 - x 0),
            0 + x 1 / (x 1 - x 0) - (x 1 - x 0), 0 + x 1 / (x 1 - x 0)]
          have hstep := pderiv_adj_of_zero (hMA' 3) (h0' 3 (by decide) u) (h0' 4 (by decide) u)
          have hdiff_ne : q5Val p 0 u 3 - q5Val p 0 u 4 ≠ 0 := by
            rw [hpar.2.2.2.1, hpar.2.2.2.2]
            have : p * 0 - p * (0 - (x 1 - x 0)) = p * (x 1 - x 0) := by ring
            rw [this]; exact mul_ne_zero hp hx
          have hpd0 : MvPolynomial.eval (w5Vec p 0 u 3) (pderiv 3 P') = 0 :=
            (mul_eq_zero.mp hstep).resolve_left hdiff_ne
          have hagree : MvPolynomial.eval (w5Vec p 0 u 3) (pderiv 3 P') =
              MvPolynomial.eval (fun i ↦ p * x i) (pderiv 3 P') := by
            have h1 := eval_eq_of_deg0_alg hdeg23 (x := w5Vec p 0 u 3)
              (y := update (w5Vec p 0 u 3) 2 (p * x 2)) (fun k hk ↦ (update_of_ne hk _ _).symm)
            have h2 := eval_eq_of_deg0_alg hdeg33 (x := update (w5Vec p 0 u 3) 2 (p * x 2))
              (y := fun i ↦ p * x i) (fun k hk ↦ by
                rw [w5Vec_eq_3]
                fin_cases k
                · change q5Val p 0 u 0 = p * x 0; exact hpar.1
                · change q5Val p 0 u 1 = p * x 1; exact hpar.2.1
                · simp
                · exact absurd rfl hk)
            exact h1.trans h2
          rw [hagree, eval_smul_of_isHomogeneous_alg (isHomogeneous_pderiv_alg 3 hP' hd)] at hpd0
          exact (mul_eq_zero.mp hpd0).resolve_left (pow_ne_zero _ hp)
      have hdeg3 := hdeg0_of_pd P' 3 (hMA' 3) hpd3
      -- Now `P'` depends ONLY on `(X 0, X 1)`!
      rcases eq_two_var_of_deg0 hMA' hP' hd (by decide : (0 : Fin 4) ≠ 1)
          (fun k hk0 hk1 ↦ by fin_cases k <;> [exact absurd rfl hk0; exact absurd rfl hk1; exact hdeg2; exact hdeg3]) with
        ⟨rfl, a, b, hP_eq⟩ | ⟨rfl, c, hP_eq⟩ | hP0
      · -- `P' = C a * X 0 + C b * X 1`, vanishes on `w_0 = (q1, q2, ...)` AND `w_2 = (q0, q1, ...)`!
        by_cases hq : q ≠ 0
        · have e1 := h0' 0 (by decide) ![0, 0, 1, 1, 0]
          have e2 := h0' 0 (by decide) ![0, 0, 1, 0, 1]
          have e3 := h0' 0 (by decide) ![0, 0, 1, 1, 2]
          rw [hP_eq, w5Vec_eq_0] at e1 e2 e3
          simp only [map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at e1 e2 e3
          have p1 := eval_q5Val_pat1 p q 1 0
          have p2 := eval_q5Val_pat1 p q 0 1
          have p3 := eval_q5Val_pat1 p q 1 2
          rw [p1.2.1, p1.2.2.1] at e1; rw [p2.2.1, p2.2.2.1] at e2; rw [p3.2.1, p3.2.2.1] at e3
          have ha : a = 0 := by
            have hsum : q * a = 0 := by linear_combination -(e1 + e2)
            exact (mul_eq_zero.mp hsum).resolve_left hq
          have hb : b = 0 := by
            rw [ha] at e3
            have h2b : (2 * q) * b = 0 := by linear_combination e3
            exact (mul_eq_zero.mp h2b).resolve_left (mul_ne_zero two_ne_zero hq)
          rw [hP_eq, ha, hb]; simp
        · push Not at hq; subst hq
          have hp : p ≠ 0 := hpq.resolve_right (by simp)
          have hpar1 := q5Val_q_zero_param p 0 1 0 (by norm_num)
          have hpar2 := q5Val_q_zero_param p 1 2 0 (by norm_num)
          have e1 := h0' 2 (by decide) ![0, 1, 1 / (1 - 0), 0 + 1 / (1 - 0) - (1 - 0), 0 + 1 / (1 - 0)]
          have e2 := h0' 2 (by decide) ![0, 1, 2 / (2 - 1), 0 + 2 / (2 - 1) - (2 - 1), 0 + 2 / (2 - 1)]
          rw [hP_eq, w5Vec_eq_2] at e1 e2
          simp only [map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
            hpar1.1, hpar1.2.1, hpar2.1, hpar2.2.1] at e1 e2
          have hb : b = 0 := (mul_eq_zero.mp (show p * b = 0 by linear_combination e1)).resolve_left hp
          have ha : a = 0 := (mul_eq_zero.mp (show p * a = 0 by linear_combination e2 - 2 * p * hb)).resolve_left hp
          rw [hP_eq, ha, hb]; simp
      · -- `P' = C c * X 0 * X 1`, vanishes on `w_0` (`q1 * q2`) and `w_2` (`q0 * q1`)!
        by_cases hq : q ≠ 0
        · have e1 := h0' 0 (by decide) ![0, 0, 1, 1, 2]
          have e3 := h0' 0 (by decide) ![0, 0, 1, 2, 1]
          rw [hP_eq, w5Vec_eq_0] at e1 e3
          simp only [map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at e1 e3
          have p1 := eval_q5Val_pat1 p q 1 2
          have p3 := eval_q5Val_pat1 p q 2 1
          rw [p1.2.1, p1.2.2.1] at e1; rw [p3.2.1, p3.2.2.1] at e3
          have hc : c = 0 := by
            by_cases hpq0 : p + q ≠ 0
            · exact (mul_eq_zero.mp (show c * (2 * q * (p + q)) = 0 by linear_combination e1)).resolve_right
                (mul_ne_zero (mul_ne_zero two_ne_zero hq) hpq0)
            · push Not at hpq0
              have hpne : p ≠ 0 := fun hp0 ↦ hq (by linear_combination hpq0 - hp0)
              have hval : c * (-2 * p * q) = 0 := by linear_combination e3
              exact (mul_eq_zero.mp hval).resolve_right (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hpne) hq)
          rw [hP_eq, hc]; simp
        · push Not at hq; subst hq
          have hp : p ≠ 0 := hpq.resolve_right (by simp)
          have hpar := q5Val_q_zero_param p 1 2 0 (by norm_num)
          have e1 := h0' 2 (by decide) ![0, 1, 2 / (2 - 1), 0 + 2 / (2 - 1) - (2 - 1), 0 + 2 / (2 - 1)]
          rw [hP_eq, w5Vec_eq_2] at e1
          simp only [map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, hpar.1, hpar.2.1] at e1
          have hc : c = 0 := (mul_eq_zero.mp (show c * (2 * p ^ 2) = 0 by linear_combination e1)).resolve_right
            (mul_ne_zero two_ne_zero (pow_ne_zero 2 hp))
          rw [hP_eq, hc]; simp
      · exact hP0
    · -- `j' = 2`: faces `0, 1, 3, 4` vanish!
      by_cases hq : q ≠ 0
      · have hpd0 : pderiv 0 P' = 0 :=
          eq_zero_of_slot0_q_ne_zero hq (isHomogeneous_pderiv_alg 0 hP' hd)
            (degreeOf_pderiv_self_eq_zero_bt (hMA' 0))
            (fun u ↦ pderiv_adj_of_zero (hMA' 0) (h0' 0 (by decide) u) (h0' 1 (by decide) u))
        have hpd3 : pderiv 3 P' = 0 := hpd3_of_q_ne hq (h0' 3 (by decide)) (h0' 4 (by decide))
        have hdeg0 := hdeg0_of_pd P' 0 (hMA' 0) hpd0
        have hdeg3 := hdeg0_of_pd P' 3 (hMA' 3) hpd3
        -- `P'` depends ONLY on `(X 1, X 2)`!
        rcases eq_two_var_of_deg0 hMA' hP' hd (by decide : (1 : Fin 4) ≠ 2)
            (fun k hk1 hk2 ↦ by fin_cases k <;> [exact hdeg0; exact absurd rfl hk1; exact absurd rfl hk2; exact hdeg3]) with
          ⟨rfl, a, b, hP_eq⟩ | ⟨rfl, c, hP_eq⟩ | hP0
        · -- `P' = C a * X 1 + C b * X 2`, vanishes on `w_0` (`(q2, q3)`)!
          have e1 := h0' 0 (by decide) ![0, 0, 1, 0, 1]
          have e2 := h0' 0 (by decide) ![0, 0, 1, 1, 1]
          rw [hP_eq, w5Vec_eq_0] at e1 e2
          simp only [map_add, map_mul, eval_C, eval_X, Matrix.cons_val_one, Matrix.cons_val] at e1 e2
          have p1 := eval_q5Val_pat1 p q 0 1; have p2 := eval_q5Val_pat1 p q 1 1
          rw [p1.2.2.1, p1.2.2.2.1] at e1; rw [p2.2.2.1, p2.2.2.2.1] at e2
          have hb : b = 0 := (mul_eq_zero.mp (show q * b = 0 by linear_combination e1)).resolve_left hq
          have ha : a = 0 := (mul_eq_zero.mp (show q * a = 0 by linear_combination e2 - q * hb)).resolve_left hq
          rw [hP_eq, ha, hb]; simp
        · -- `P' = C c * X 1 * X 2`, vanishes on `w_0` (`q2 * q3`)!
          have e1 := h0' 0 (by decide) ![0, 0, 1, 1, 1]
          rw [hP_eq, w5Vec_eq_0] at e1
          simp only [map_mul, eval_C, eval_X, Matrix.cons_val_one, Matrix.cons_val] at e1
          have p1 := eval_q5Val_pat1 p q 1 1
          rw [p1.2.2.1, p1.2.2.2.1] at e1
          have hc : c = 0 := (mul_eq_zero.mp (show c * q ^ 2 = 0 by linear_combination e1)).resolve_right
            (pow_ne_zero 2 hq)
          rw [hP_eq, hc]; simp
        · exact hP0
      · -- `q = 0, p ≠ 0`, `j' = 2`: `w_1 = (a, t, c, c - t)` AND `w_4 = (a, a + t, t, c)` BOTH vanish!
        push Not at hq; subst hq
        have hp : p ≠ 0 := hpq.resolve_right (by simp)
        have hAL : ∀ a t x3 : K, MvPolynomial.eval ![a, a + t, t, x3] P' = 0 := by
          let R3 : MvPolynomial (Fin 3) K :=
            aeval (![X 0, X 0 + X 1, X 1, X 2] : Fin 4 → MvPolynomial (Fin 3) K) P'
          have hR3_ev (a t x3 : K) : MvPolynomial.eval ![a, t, x3] R3 = MvPolynomial.eval ![a, a + t, t, x3] P' := by
            dsimp only [R3]; rw [CubeType.eval_aeval_eq]
            refine congrArg (fun f ↦ MvPolynomial.eval f P') (funext fun i ↦ ?_)
            fin_cases i <;> simp
          suffices hR0 : R3 = 0 by intro a t x3; rw [← hR3_ev, hR0, map_zero]
          refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (X_ne_zero (1 : Fin 3)) fun z hz ↦ ?_
          simp only [eval_X] at hz
          have hz_eq : z = ![z 0, z 1, z 2] := by funext i; fin_cases i <;> rfl
          rw [hz_eq, hR3_ev]
          have hba : (z 0 + z 1) - z 0 ≠ 0 := by rwa [add_sub_cancel_left]
          have hpar := q5Val_q_zero_param p (z 0) (z 0 + z 1) (z 2) hba
          set u : Fin 5 → K := ![0, 1, (z 0 + z 1) / (z 0 + z 1 - z 0),
            z 2 + (z 0 + z 1) / (z 0 + z 1 - z 0) - (z 0 + z 1 - z 0), z 2 + (z 0 + z 1) / (z 0 + z 1 - z 0)]
          have h4 := h0' 4 (by decide) u
          have hw4 : w5Vec p 0 u 4 = fun i ↦ p * (![z 0, z 0 + z 1, z 1, z 2] : Fin 4 → K) i := by
            rw [w5Vec_eq_4]
            funext i; fin_cases i
            · change q5Val p 0 u 0 = p * z 0; exact hpar.1
            · change q5Val p 0 u 1 = p * (z 0 + z 1); exact hpar.2.1
            · change q5Val p 0 u 2 = p * z 1; rw [hpar.2.2.1]; ring
            · change q5Val p 0 u 3 = p * z 2; exact hpar.2.2.2.1
          rw [hw4, eval_smul_of_isHomogeneous_alg hP'] at h4
          exact (mul_eq_zero.mp h4).resolve_left (pow_ne_zero d hp)
        have hAR_eval : MvPolynomial.eval ![1, 1, 2, 1] P' = 0 := by
          have hpar := q5Val_q_zero_param p 1 2 2 (by norm_num)
          have h1 := h0' 1 (by decide) ![0, 1, 2 / (2 - 1), 2 + 2 / (2 - 1) - (2 - 1), 2 + 2 / (2 - 1)]
          have hw1 : w5Vec p 0 ![0, 1, 2 / (2 - 1), 2 + 2 / (2 - 1) - (2 - 1), 2 + 2 / (2 - 1)] 1 =
              fun i ↦ p * (![1, 1, 2, 1] : Fin 4 → K) i := by
            rw [w5Vec_eq_1]
            funext i; fin_cases i
            · change q5Val p 0 _ 0 = p * 1; exact hpar.1
            · change q5Val p 0 _ 2 = p * 1; rw [hpar.2.2.1]; ring
            · change q5Val p 0 _ 3 = p * 2; exact hpar.2.2.2.1
            · change q5Val p 0 _ 4 = p * 1; rw [hpar.2.2.2.2]; ring
          rw [hw1, eval_smul_of_isHomogeneous_alg hP'] at h1
          exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero d hp)
        rcases eq_twin_of_eval_AL_zero hMA' hP' hd hAL with hP0 | ⟨rfl, c, hP_eq⟩ | ⟨rfl, c, hP_eq⟩
        · exact hP0
        · rw [hP_eq] at hAR_eval
          simp only [map_mul, map_add, map_sub, eval_C, eval_X, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val] at hAR_eval
          have hc : c = 0 := (mul_eq_zero.mp (show c * 2 = 0 by linear_combination hAR_eval)).resolve_right two_ne_zero
          rw [hP_eq, hc, map_zero, zero_mul]
        · rw [hP_eq] at hAR_eval
          simp only [map_mul, map_add, map_sub, eval_C, eval_X, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val] at hAR_eval
          have hc : c = 0 := (mul_eq_zero.mp (show c * 2 = 0 by linear_combination hAR_eval)).resolve_right two_ne_zero
          rw [hP_eq, hc, map_zero, zero_mul, zero_mul]
  fin_cases j₀
  · exact hcore P hMA hP 0 (Or.inl rfl) hzero
  · exact hcore P hMA hP 1 (Or.inr (Or.inl rfl)) hzero
  · exact hcore P hMA hP 2 (Or.inr (Or.inr rfl)) hzero
  · -- `j₀ = 3`: transport via `Fin.rev` to `j' = 1`!
    have hr0 := hcore (rename Fin.rev P) (degreeOf_rename_rev_le_one hMA) (isHomogeneous_rename_rev hP)
      1 (Or.inr (Or.inl rfl)) fun i hi u ↦ by
        rw [eval_rename]
        have h := hzero i.rev (fun heq ↦ hi (by have := congrArg Fin.rev heq; simpa using this)) (u ∘ Fin.rev)
        rwa [w5Vec_comp_rev, Fin.rev_rev] at h
    exact MvPolynomial.rename_injective Fin.rev Fin.rev_injective (hr0.trans (map_zero _).symm)
  · -- `j₀ = 4`: transport via `Fin.rev` to `j' = 0`!
    have hr0 := hcore (rename Fin.rev P) (degreeOf_rename_rev_le_one hMA) (isHomogeneous_rename_rev hP)
      0 (Or.inl rfl) fun i hi u ↦ by
        rw [eval_rename]
        have h := hzero i.rev (fun heq ↦ hi (by have := congrArg Fin.rev heq; simpa using this)) (u ∘ Fin.rev)
        rwa [w5Vec_comp_rev, Fin.rev_rev] at h
    exact MvPolynomial.rename_injective Fin.rev Fin.rev_injective (hr0.trans (map_zero _).symm)

/-- **`ε^{4d+1}` Slope Kill (ALL `(p, q) ≠ (0, 0)`, ALL `d ∈ {1, 2, 3, 4}`):**
if `u i * S_sl(w_i u) * P(w_j u) = u j * S_sl(w_j u) * P(w_i u)` for all `u, i, j` with `P ≠ 0`
(both multiaffine homogeneous of degree `d ≥ 1`), then `S_sl = 0`! -/
theorem slope_eq_zero_of_shift_cross [CharZero K] {p q : K} (hpq : p ≠ 0 ∨ q ≠ 0)
    {P S : MvPolynomial (Fin 4) K} {d : ℕ}
    (hMA_P : ∀ m, P.degreeOf m ≤ 1) (hMA_S : ∀ m, S.degreeOf m ≤ 1)
    (hP : P.IsHomogeneous d) (hS : S.IsHomogeneous d) (hd : 1 ≤ d) (hP_ne : P ≠ 0)
    (hsh : ∀ (u : Fin 5 → K) (i j : Fin 5),
      u i * MvPolynomial.eval (w5Vec p q u i) S * MvPolynomial.eval (w5Vec p q u j) P =
        u j * MvPolynomial.eval (w5Vec p q u j) S * MvPolynomial.eval (w5Vec p q u i) P) :
    S = 0 := by
  -- Step 1: Shift `u ↦ u + 1` (leaving `w5Vec` invariant!) to get unshifted cross identity `hcr`!
  have hcr : ∀ (u : Fin 5 → K) (i j : Fin 5),
      MvPolynomial.eval (w5Vec p q u i) S * MvPolynomial.eval (w5Vec p q u j) P =
        MvPolynomial.eval (w5Vec p q u j) S * MvPolynomial.eval (w5Vec p q u i) P := by
    intro u i j
    have h0 := hsh u i j
    have h1 := hsh (fun r ↦ u r + 1) i j
    simp only [w5Vec_add_const] at h1
    linear_combination h1 - h0
  -- Step 2: By proportionality (`q ≠ 0` or `q = 0`), `S = C c * P` for some `c : K`!
  have hprop : ∃ c : K, S = C c * P := by
    by_cases hq : q ≠ 0
    · exact (prop_or_zero_of_q_ne_zero hq hMA_P hMA_S hP hS hd hd hP_ne hcr).1 rfl
    · push Not at hq; subst hq
      exact (prop_or_zero_or_twin_of_q_zero (hpq.resolve_right (by simp)) hMA_P hMA_S hP hS hd le_rfl hP_ne hcr).1 rfl
  obtain ⟨c, rfl⟩ := hprop
  by_cases hc : c = 0
  · rw [hc, map_zero, zero_mul]
  · -- Step 3: If `c ≠ 0`, `(u i - u j) * P(w_i u) * P(w_j u) = 0` for ALL `u, i, j`,
    -- contradicting 4-of-5-faces injectivity!
    exfalso
    let q5Poly (m : Fin 5) : MvPolynomial (Fin 5) K :=
      let v : Fin 4 → MvPolynomial (Fin 5) K := fun k ↦ X (m.succAbove k)
      C p * ((v 0 - v 1) * (v 2 - v 3)) + C q * ((v 0 - v 2) * (v 1 - v 3))
    let w5Poly (k : Fin 5) : Fin 4 → MvPolynomial (Fin 5) K :=
      fun m ↦ q5Poly (k.succAbove m)
    let fP (k : Fin 5) : MvPolynomial (Fin 5) K := aeval (w5Poly k) P
    have hfP_ev (k : Fin 5) (u : Fin 5 → K) : MvPolynomial.eval u (fP k) = MvPolynomial.eval (w5Vec p q u k) P := by
      dsimp only [fP]; rw [CubeType.eval_aeval_eq]
      refine congrArg (fun f ↦ MvPolynomial.eval f P) (funext fun m ↦ ?_)
      simp [w5Poly, q5Poly, w5Vec, q5Val]
    have hpair0 (i j : Fin 5) (hij : i ≠ j) : fP i * fP j = 0 := by
      have hprod : (X i - X j) * (fP i * fP j) = 0 := by
        refine MvPolynomial.funext fun u ↦ ?_
        simp only [map_zero, map_mul, map_sub, eval_X, hfP_ev]
        have h := hsh u i j
        simp only [map_mul, eval_C] at h
        have hmul : c * ((u i - u j) * (MvPolynomial.eval (w5Vec p q u i) P * MvPolynomial.eval (w5Vec p q u j) P)) = 0 := by
          linear_combination h
        exact (mul_eq_zero.mp hmul).resolve_left hc
      have hXne : (X i - X j : MvPolynomial (Fin 5) K) ≠ 0 := by
        intro h0
        have h := congrArg (MvPolynomial.eval (Pi.single (M := fun _ : Fin 5 ↦ K) i 1)) h0
        simp [Pi.single_eq_of_ne hij.symm] at h
      exact (mul_eq_zero.mp hprod).resolve_left hXne
    -- So at most one `j₀ : Fin 5` has `fP j₀ ≠ 0`!
    by_cases hex : ∃ j₀ : Fin 5, fP j₀ ≠ 0
    · obtain ⟨j₀, hj₀⟩ := hex
      exact hP_ne (eq_zero_of_four_faces_zero hpq hMA_P hP hd j₀ fun i hi u ↦ by
        have hfi : fP i = 0 := (mul_eq_zero.mp (hpair0 i j₀ hi)).resolve_right hj₀
        rw [← hfP_ev, hfi, map_zero])
    · push Not at hex
      exact hP_ne (eq_zero_of_four_faces_zero hpq hMA_P hP hd 0 fun i _ u ↦ by
        rw [← hfP_ev, hex i, map_zero])

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

