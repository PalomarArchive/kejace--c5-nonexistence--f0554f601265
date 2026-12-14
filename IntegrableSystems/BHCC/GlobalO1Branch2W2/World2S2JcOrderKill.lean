module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcFiveVar

/-!
# World II, Subcase S2, `G ≡ 0`: One-Step `K¹¹` Closure & Order-Jump Theorem (`World2S2JcOrderKill`)

Under `G ≡ 0` (after `const_phi_of_G_zero` + `commonTranslatePoly c`, so `φ ≡ 0`), `B = killVarBT top4V Q`
vanishes to order `m ≥ 2` along the entire layered family `W_low(x₀, x₁, x₂, x₃)` and hence to order
`m_B ≥ m ≥ 2` at `U = (x₁; x₂⁴; x₃⁶; 0⁴)`. Consequently along any linear path `layB + ε η`, every
lower solve satisfies `z_l(ε) = O(ε^m)` (`m ≥ 2`).

This module establishes the pure-kernel `E₁ = K¹¹` one-step closure and general `W₃`-decoupling
order-jump theorem over ANY infinite field `K`:

1. **Weight-3 Killing (`killW3`) & Shift Commutation:**
   `killW3 P` sets every weight-3 variable `v` (`Cube.weight v = 3`) to `0`. Whenever `U` vanishes
   on weight-3 (`∀ v, Cube.weight v = 3 → U v = 0`), `shiftPolyBT U (killW3 P) = killW3 (shiftPolyBT U P)`.
2. **One-Step `K¹¹` Kernel-Image Span (`upVel_ker_span_all11`):**
   Every standard basis vector `e_v` with `Cube.weight v ≤ 2` lies in `upVel · 0 (ker (upVel · j))`
   for an explicit face `j ≠ 0` (`j` outside `Fin.insertNth 0 true v`). Hence ANY rational ratio
   `H / L` of `W₃`-free, `top4V`-free polynomials satisfying the cross identity across `upVel η i`
   for all `η` is **constant on all of `K¹¹`** (`exists_C_mul_of_upVel_cross`).
3. **General `W₃`-Decoupling Power-Series Extraction (`coeff_eval₂_PS_eq_killW3_homogPartBT`):**
   If `P` (with `P.degreeOf top4V = 0`) vanishes to order `< m_P` at `U` (where `U` vanishes on
   weight-3), and `f : Vertex 4 → PowerSeries K` has `f v = C (U v) + C (u v) * X` for `weight v ≤ 2`,
   `f top4V = 0`, and `∀ r < m_z, coeff r (f v) = 0` for `weight v = 3` (`m_z ≥ 1`), then for EVERY
   `k < m_P + m_z - 1`:
   `PowerSeries.coeff k (eval₂ PowerSeries.C f P) = eval u (homogPartBT k (shiftPolyBT U (killW3 P)))`!
   In particular, for `m_z = m ≥ 2`, `k = m_P` is ALWAYS strictly below `m_P + m - 1` — even when
   `ord_U(A) ≥ m`!
4. **Main Order-Jump Theorem (`g_zero_order_jump`):**
   At any regular layered basepoint `b = layB x₀ x₁ x₂ x₃` where `B` vanishes to order `< m` on
   `W_low` (`m ≥ 2`) and to order `< m_B` at `U` (`m_B ≥ m`), and `A` vanishes to order `< a` at `U`
   with `homogPartBT a (shiftPolyBT U (killW3 A)) ≠ 0`:
   - for EVERY `k` with `k < m_B + m - 1` and `k ≠ a`,
     `homogPartBT k (shiftPolyBT U (killW3 B)) = 0`!
   - in particular, if `a < m_B` (or `a ≠ m_B`), then `homogPartBT m_B (shiftPolyBT U (killW3 B)) = 0`,
     and when `a < m_B`, `B₀ = killW3 B` vanishes to order **`≥ m_B + m - 1 ≥ 2 m - 1`** at `U`!
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

variable {K : Type*} [Field K]

/-! ### 1. Weight-3 Killing (`killW3`) and Shift Commutation -/

/-- Set all four weight-3 variables (`Cube.weight v = 3`) of a polynomial on `Vertex 4` to `0`. -/
def killW3 (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  eval₂ C (fun v : Vertex 4 ↦ if Cube.weight v = 3 then 0 else X v) P

theorem eval_killW3 (P : MvPolynomial (Vertex 4) K) (x : Vertex 4 → K) :
    eval x (killW3 P) = eval (fun v ↦ if Cube.weight v = 3 then 0 else x v) P := by
  unfold killW3
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p v ih =>
    simp only [eval₂_mul, eval₂_X, map_mul, ih]
    by_cases hv : Cube.weight v = 3 <;> simp [hv]

theorem coeff_killW3 (P : MvPolynomial (Vertex 4) K) (s : Vertex 4 →₀ ℕ) :
    (killW3 P).coeff s = if w3Deg s = 0 then P.coeff s else 0 := by
  classical
  unfold killW3
  conv_lhs => rw [P.as_sum, eval₂_sum, coeff_sum]
  have hterm (d : Vertex 4 →₀ ℕ) :
      (eval₂ C (fun v : Vertex 4 ↦ if Cube.weight v = 3 then (0 : MvPolynomial (Vertex 4) K) else X v)
        (monomial d (P.coeff d))).coeff s =
        if w3Deg d = 0 ∧ d = s then P.coeff d else 0 := by
    rw [eval₂_monomial, Finsupp.prod]
    by_cases hw3 : w3Deg d = 0
    · have hall : ∀ v ∈ d.support, Cube.weight v ≠ 3 := by
        intro v hv h3
        have hpos : 0 < d v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
        have hmem : v ∈ Finset.univ.filter (fun u : Vertex 4 ↦ Cube.weight u = 3) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, h3⟩
        have hle : d v ≤ w3Deg d :=
          Finset.single_le_sum (f := fun u ↦ d u) (fun _ _ ↦ Nat.zero_le _) hmem
        omega
      have hprod : (∏ v ∈ d.support,
          (if Cube.weight v = 3 then (0 : MvPolynomial (Vertex 4) K) else X v) ^ d v) =
          ∏ v ∈ d.support, (X v : MvPolynomial (Vertex 4) K) ^ d v :=
        Finset.prod_congr rfl fun v hv ↦ by rw [ite_eq_right (hall v hv)]
      rw [hprod]
      have hmon : C (P.coeff d) * (∏ v ∈ d.support, (X v : MvPolynomial (Vertex 4) K) ^ d v) =
          monomial d (P.coeff d) := by
        rw [monomial_eq, Finsupp.prod]
      rw [hmon, coeff_monomial]
      by_cases hds : d = s
      · rw [ite_eq_left hds, ite_eq_left ⟨hw3, hds⟩]
      · rw [ite_eq_right hds, ite_eq_right (fun h : w3Deg d = 0 ∧ d = s ↦ hds h.2)]
    · have hex : ∃ v ∈ d.support, Cube.weight v = 3 := by
        by_contra hall
        push Not at hall
        apply hw3
        unfold w3Deg
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        have h := Finset.mem_filter.mp hv
        by_cases hvs : v ∈ d.support
        · exact absurd h.2 (hall v hvs)
        · exact Finsupp.notMem_support_iff.mp hvs
      obtain ⟨v, hv, hv3⟩ := hex
      have hdv : d v ≠ 0 := Finsupp.mem_support_iff.mp hv
      have hzero : (∏ u ∈ d.support,
          (if Cube.weight u = 3 then (0 : MvPolynomial (Vertex 4) K) else X u) ^ d u) = 0 :=
        Finset.prod_eq_zero hv (by rw [ite_eq_left hv3, zero_pow hdv])
      rw [hzero, mul_zero, ite_eq_right (fun h : w3Deg d = 0 ∧ d = s ↦ hw3 h.1)]
      rfl
  simp_rw [hterm]
  by_cases hw3 : w3Deg s = 0
  · rw [ite_eq_left hw3]
    by_cases hs : s ∈ P.support
    · rw [Finset.sum_eq_single s]
      · rw [ite_eq_left ⟨hw3, rfl⟩]
      · intro d _ hds; rw [ite_eq_right (fun h : w3Deg d = 0 ∧ d = s ↦ hds h.2)]
      · intro h; exact absurd hs h
    · rw [show P.coeff s = 0 from Classical.not_not.mp (by simpa [mem_support_iff] using hs)]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      exact ite_eq_right (fun h : w3Deg d = 0 ∧ d = s ↦ hs (h.2 ▸ hd))
  · rw [ite_eq_right hw3]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    exact ite_eq_right (fun h : w3Deg d = 0 ∧ d = s ↦ hw3 (h.2 ▸ h.1))

theorem degreeOf_killW3_of_w3 (P : MvPolynomial (Vertex 4) K) {v : Vertex 4}
    (hv : Cube.weight v = 3) : (killW3 P).degreeOf v = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun s hs ↦ ?_
  have hne := mem_support_iff.mp hs
  rw [coeff_killW3] at hne
  have hw0 : w3Deg s = 0 := by by_contra h; exact hne (ite_eq_right h)
  have hmem : v ∈ Finset.univ.filter (fun u : Vertex 4 ↦ Cube.weight u = 3) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
  have hle : s v ≤ w3Deg s :=
    Finset.single_le_sum (f := fun u ↦ s u) (fun _ _ ↦ Nat.zero_le _) hmem
  omega

theorem degreeOf_killW3_le (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    (killW3 P).degreeOf v ≤ P.degreeOf v := by
  classical
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun s hs ↦ ?_
  have hne := mem_support_iff.mp hs
  rw [coeff_killW3] at hne
  have hsp : s ∈ P.support := by
    rw [mem_support_iff]
    split_ifs at hne
    · exact hne
    · exact absurd rfl hne
  exact monomial_le_degreeOf v hsp

theorem shiftPolyBT_killW3 {U : Vertex 4 → K} (hU3 : ∀ v : Vertex 4, Cube.weight v = 3 → U v = 0)
    (P : MvPolynomial (Vertex 4) K) :
    shiftPolyBT U (killW3 P) = killW3 (shiftPolyBT U P) := by
  unfold shiftPolyBT killW3
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v ih =>
    simp only [eval₂_mul, eval₂_X, eval₂_add, eval₂_C] at ih ⊢
    rw [ih]
    by_cases hv : Cube.weight v = 3
    · rw [if_pos hv, eval₂_zero, hU3 v hv, map_zero, add_zero]
    · rw [if_neg hv, eval₂_X]

theorem homogPartBT_killW3 (d : ℕ) (P : MvPolynomial (Vertex 4) K) :
    homogPartBT d (killW3 P) = killW3 (homogPartBT d P) := by
  ext s
  rw [coeff_homogPartBT, coeff_killW3, coeff_killW3, coeff_homogPartBT]
  split_ifs <;> rfl

/-! ### 2. One-Step `K¹¹` Kernel-Image Span for `upVel` -/

private theorem weight_le_two_of_ne_top_ne_w3 (v : Vertex 4) (ht : v ≠ top4V)
    (h3 : Cube.weight v ≠ 3) : Cube.weight v ≤ 2 := by
  have hle : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
  have h4 : Cube.weight v ≠ 4 := fun h ↦ ht (by revert v h; decide)
  omega

private theorem exists_ne_zero_false_of_weight_le_two (v : Vertex 4) (hv : Cube.weight v ≤ 2) :
    ∃ j : Fin 5, j ≠ 0 ∧ (Fin.insertNth 0 true v : Vertex 5) j = false := by
  revert v hv; decide

private theorem weight_insertNth_true_lt_four (i : Fin 5) (v : Vertex 4) (hv : Cube.weight v ≤ 2) :
    Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by
  revert i v hv; decide

private theorem insertNth_true_ne_of_false {i j : Fin 5} {u v : Vertex 4}
    (hfalse : (Fin.insertNth i true v : Vertex 5) j = false) :
    Fin.insertNth j true u ≠ (Fin.insertNth i true v : Vertex 5) := by
  intro heq
  have h1 := congrFun heq j
  simp only [Fin.insertNth_apply_same] at h1
  rw [hfalse] at h1
  exact Bool.noConfusion h1

/-- **One-step `K¹¹` basis hit:** for every `v : Vertex 4` with `Cube.weight v ≤ 2`, there is a
face `j ≠ 0` and a direction `η : Vertex 5 → K` with `upVel η 0 = Pi.single v 1` and
`upVel η j = 0`. -/
theorem exists_upVel_single_ker (v : Vertex 4) (hv : Cube.weight v ≤ 2) :
    ∃ (j : Fin 5) (η : Vertex 5 → K),
      j ≠ 0 ∧ upVel η 0 = Pi.single v 1 ∧ upVel η j = 0 := by
  classical
  obtain ⟨j, hj0, hfalse⟩ := exists_ne_zero_false_of_weight_le_two v hv
  let Sv : Vertex 5 := Fin.insertNth 0 true v
  let η : Vertex 5 → K := fun w ↦ if w = Sv then 1 else 0
  refine ⟨j, η, hj0, ?_, ?_⟩
  · funext u
    unfold upVel
    by_cases huv : u = v
    · subst huv
      rw [if_pos (weight_insertNth_true_lt_four 0 u hv), Pi.single_eq_same]
      simp [η, Sv]
    · rw [Pi.single_eq_of_ne huv]
      split_ifs with hlt
      · simp only [η, Sv]
        rw [ite_eq_right]
        intro heq
        have hrem := congrArg (Fin.removeNth 0) heq
        simp only [Fin.removeNth_insertNth] at hrem
        exact huv hrem
      · rfl
  · funext u
    unfold upVel
    simp only [Pi.zero_apply]
    split_ifs with hlt
    · simp only [η, Sv]
      rw [if_neg (insertNth_true_ne_of_false hfalse)]
    · rfl

/-- `upVel · i` is surjective onto `{w : Vertex 4 → K | ∀ u, 3 ≤ Cube.weight u → w u = 0}`! -/
theorem upVel_surj_all11 (i : Fin 5) (w : Vertex 4 → K)
    (hw : ∀ u : Vertex 4, 3 ≤ Cube.weight u → w u = 0) :
    ∃ η : Vertex 5 → K, upVel η i = w := by
  classical
  let η : Vertex 5 → K := fun s ↦ if s i = true then w (Fin.removeNth i s) else 0
  refine ⟨η, funext fun u ↦ ?_⟩
  unfold upVel
  by_cases hlt : Cube.weight (Fin.insertNth i true u : Vertex 5) < 4
  · rw [if_pos hlt]
    simp only [η, Fin.insertNth_apply_same, ↓reduceIte, Fin.removeNth_insertNth]
  · rw [if_neg hlt]
    have hge : 3 ≤ Cube.weight u := by
      have : Cube.weight (Fin.insertNth i true u : Vertex 5) = Cube.weight u + 1 := by
        revert i u; decide
      omega
    exact (hw u hge).symm

private theorem upVel_add (η₁ η₂ : Vertex 5 → K) (i : Fin 5) :
    upVel (η₁ + η₂) i = upVel η₁ i + upVel η₂ i := by
  funext u
  unfold upVel
  simp only [Pi.add_apply]
  split_ifs <;> simp

private theorem upVel_smul (t : K) (η : Vertex 5 → K) (i : Fin 5) :
    upVel (t • η) i = t • upVel η i := by
  funext u
  unfold upVel
  simp only [Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private theorem eval_eq_of_deg_zero_ge3 {P : MvPolynomial (Vertex 4) K}
    (hdeg : ∀ u : Vertex 4, 3 ≤ Cube.weight u → P.degreeOf u = 0)
    {f g : Vertex 4 → K} (hfg : ∀ u : Vertex 4, Cube.weight u ≤ 2 → f u = g u) :
    eval f P = eval g P := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  conv_rhs => rw [P.as_sum, map_sum]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [eval_monomial, eval_monomial, Finsupp.prod, Finsupp.prod]
  congr 1
  refine Finset.prod_congr rfl fun u hu ↦ ?_
  by_cases hle : Cube.weight u ≤ 2
  · rw [hfg u hle]
  · exfalso
    have h0 := monomial_le_degreeOf u hs
    rw [hdeg u (by omega)] at h0
    exact Finsupp.mem_support_iff.mp hu (Nat.eq_zero_of_le_zero h0)

private theorem eval_shiftPolyBT_jk {σ : Type*} [DecidableEq σ]
    (base : σ → K) (F : MvPolynomial σ K) (w : σ → K) :
    eval w (shiftPolyBT base F) = eval (fun v ↦ w v + base v) F := by
  unfold shiftPolyBT
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p v ih => simp only [eval₂_mul, eval₂_X, map_mul, map_add, eval_X, eval_C, ih]

/-- **One-Step `K¹¹` Constancy Theorem:** if `H, L : MvPolynomial (Vertex 4) K` have `degreeOf u = 0`
for all `u` with `Cube.weight u ≥ 3`, `L ≠ 0`, and `eval (upVel η i) H * eval (upVel η j) L =
eval (upVel η j) H * eval (upVel η i) L` for all `η, i, j`, then `∃ c : K, H = C c * L`. -/
theorem exists_C_mul_of_upVel_cross [Infinite K]
    {H L : MvPolynomial (Vertex 4) K} (hL : L ≠ 0)
    (hHdeg : ∀ u : Vertex 4, 3 ≤ Cube.weight u → H.degreeOf u = 0)
    (hLdeg : ∀ u : Vertex 4, 3 ≤ Cube.weight u → L.degreeOf u = 0)
    (hcross : ∀ (η : Vertex 5 → K) (i j : Fin 5),
      eval (upVel η i) H * eval (upVel η j) L = eval (upVel η j) H * eval (upVel η i) L) :
    ∃ c : K, H = C c * L := by
  classical
  have hinv_basis : ∀ (v : Vertex 4), Cube.weight v ≤ 2 → ∀ (t : K) (w : Vertex 4 → K),
      eval (w + t • Pi.single v 1) H * eval w L = eval w H * eval (w + t • Pi.single v 1) L := by
    intro v hv t
    obtain ⟨j, η_v, _, hη0, hηj⟩ := exists_upVel_single_ker (K := K) v hv
    have htrunc (w : Vertex 4 → K) :
        eval (fun u ↦ if Cube.weight u ≤ 2 then w u else 0) H = eval w H ∧
        eval (fun u ↦ if Cube.weight u ≤ 2 then w u else 0) L = eval w L :=
      ⟨eval_eq_of_deg_zero_ge3 hHdeg (fun u hu ↦ if_pos hu),
       eval_eq_of_deg_zero_ge3 hLdeg (fun u hu ↦ if_pos hu)⟩
    let e : Vertex 4 → K := t • Pi.single v 1
    let invP : MvPolynomial (Vertex 4) K := shiftPolyBT e H * L - H * shiftPolyBT e L
    have hev_inv (w : Vertex 4 → K) :
        eval w invP = eval (w + e) H * eval w L - eval w H * eval (w + e) L := by
      simp only [invP, map_sub, map_mul, eval_shiftPolyBT_jk]; rfl
    let q_j : MvPolynomial (Vertex 5) K :=
      aeval (fun u : Vertex 4 ↦
        if Cube.weight (Fin.insertNth j true u : Vertex 5) < 4 then
          (X (Fin.insertNth j true u) : MvPolynomial (Vertex 5) K)
        else 0) L
    have hqj_eval (η : Vertex 5 → K) : eval η q_j = eval (upVel η j) L := by
      dsimp only [q_j]
      rw [eval_aeval_eq]
      congr 2; funext u; unfold upVel; split_ifs <;> simp
    have hqj_ne : q_j ≠ 0 := by
      intro h0
      apply hL
      refine MvPolynomial.funext fun w ↦ ?_
      rw [map_zero]
      let w' : Vertex 4 → K := fun u ↦ if Cube.weight u ≤ 2 then w u else 0
      obtain ⟨η, hη⟩ := upVel_surj_all11 j w' (fun u hu ↦ by simp [w', show ¬ Cube.weight u ≤ 2 by omega])
      have hev := congrArg (MvPolynomial.eval η) h0
      rw [hqj_eval, hη, map_zero] at hev
      rw [← (htrunc w).2]
      exact hev
    let q_0 : MvPolynomial (Vertex 5) K :=
      aeval (fun u : Vertex 4 ↦
        if Cube.weight (Fin.insertNth 0 true u : Vertex 5) < 4 then
          (X (Fin.insertNth 0 true u) : MvPolynomial (Vertex 5) K)
        else 0) invP
    have hq0_eval (η : Vertex 5 → K) : eval η q_0 = eval (upVel η 0) invP := by
      dsimp only [q_0]
      rw [eval_aeval_eq]
      congr 2; funext u; unfold upVel; split_ifs <;> simp
    have hq0_zero : q_0 = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hqj_ne fun η hηj_ne ↦ ?_
      rw [hqj_eval] at hηj_ne
      rw [hq0_eval, hev_inv, sub_eq_zero]
      have h1 := hcross η 0 j
      have h2 := hcross (η + t • η_v) 0 j
      rw [upVel_add, upVel_smul, hη0, upVel_add, upVel_smul, hηj, smul_zero, add_zero] at h2
      refine mul_right_cancel₀ hηj_ne ?_
      calc eval (upVel η 0 + e) H * eval (upVel η 0) L * eval (upVel η j) L
          = (eval (upVel η 0 + e) H * eval (upVel η j) L) * eval (upVel η 0) L := by ring
        _ = (eval (upVel η j) H * eval (upVel η 0 + e) L) * eval (upVel η 0) L := by rw [h2]
        _ = (eval (upVel η 0) L * eval (upVel η j) H) * eval (upVel η 0 + e) L := by ring
        _ = (eval (upVel η 0) H * eval (upVel η j) L) * eval (upVel η 0 + e) L := by
            rw [show eval (upVel η 0) L * eval (upVel η j) H =
                eval (upVel η 0) H * eval (upVel η j) L by linear_combination -h1]
        _ = eval (upVel η 0) H * eval (upVel η 0 + e) L * eval (upVel η j) L := by ring
    intro w
    let w' : Vertex 4 → K := fun u ↦ if Cube.weight u ≤ 2 then w u else 0
    obtain ⟨η, hη⟩ := upVel_surj_all11 0 w' (fun u hu ↦ by simp [w', show ¬ Cube.weight u ≤ 2 by omega])
    have hev := congrArg (MvPolynomial.eval η) hq0_zero
    rw [hq0_eval, hη, hev_inv, map_zero, sub_eq_zero] at hev
    have hwe : eval (w' + e) H = eval (w + e) H ∧ eval (w' + e) L = eval (w + e) L :=
      ⟨eval_eq_of_deg_zero_ge3 hHdeg (fun u hu ↦ by simp [w', hu]),
       eval_eq_of_deg_zero_ge3 hLdeg (fun u hu ↦ by simp [w', hu])⟩
    rw [hwe.1, hwe.2, (htrunc w).1, (htrunc w).2] at hev
    exact hev
  have hinv_sub : ∀ (S : Finset (Vertex 4)), (∀ v ∈ S, Cube.weight v ≤ 2) →
      ∀ (d w : Vertex 4 → K),
        eval (w + ∑ v ∈ S, d v • Pi.single v 1) H * eval w L =
          eval w H * eval (w + ∑ v ∈ S, d v • Pi.single v 1) L := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _ d w; simp
    | @insert a s has ih =>
      intro hS d w
      have ha : Cube.weight a ≤ 2 := hS a (Finset.mem_insert_self a s)
      have hs : ∀ v ∈ s, Cube.weight v ≤ 2 := fun v hv ↦ hS v (Finset.mem_insert_of_mem hv)
      rw [Finset.sum_insert has]
      set e₁ : Vertex 4 → K := d a • Pi.single a 1
      set e₂ : Vertex 4 → K := ∑ v ∈ s, d v • Pi.single v 1
      let P_add : MvPolynomial (Vertex 4) K :=
        shiftPolyBT (e₁ + e₂) H * L - H * shiftPolyBT (e₁ + e₂) L
      have hP0 : P_add = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (shiftPolyBT_ne_zero e₁ hL) fun u hu ↦ ?_
        rw [eval_shiftPolyBT_jk] at hu
        simp only [P_add, map_sub, map_mul, eval_shiftPolyBT_jk, sub_eq_zero]
        have h1 := hinv_basis a ha (d a) u
        have h2 := ih hs d (u + e₁)
        rw [add_assoc] at h2
        refine mul_right_cancel₀ hu ?_
        calc eval (u + (e₁ + e₂)) H * eval u L * eval (u + e₁) L
            = (eval (u + (e₁ + e₂)) H * eval (u + e₁) L) * eval u L := by ring
          _ = (eval (u + e₁) H * eval (u + (e₁ + e₂)) L) * eval u L := by rw [h2]
          _ = (eval (u + e₁) H * eval u L) * eval (u + (e₁ + e₂)) L := by ring
          _ = (eval u H * eval (u + e₁) L) * eval (u + (e₁ + e₂)) L := by rw [h1]
          _ = eval u H * eval (u + (e₁ + e₂)) L * eval (u + e₁) L := by ring
      have hev := congrArg (MvPolynomial.eval w) hP0
      simp only [P_add, map_sub, map_mul, eval_shiftPolyBT_jk, map_zero, sub_eq_zero] at hev
      exact hev
  obtain ⟨w₀, hw₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hL
  refine ⟨eval w₀ H / eval w₀ L, MvPolynomial.funext fun w ↦ ?_⟩
  rw [map_mul, eval_C]
  let S11 : Finset (Vertex 4) := Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v ≤ 2)
  have hS11 : ∀ v ∈ S11, Cube.weight v ≤ 2 := fun v hv ↦ (Finset.mem_filter.mp hv).2
  have h1 := hinv_sub S11 hS11 (fun v ↦ w v - w₀ v) w₀
  have hagree : ∀ u : Vertex 4, Cube.weight u ≤ 2 →
      (w₀ + ∑ v ∈ S11, (w v - w₀ v) • Pi.single v (1 : K) : Vertex 4 → K) u = w u := by
    intro u hu
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hvu; rw [Pi.single_eq_of_ne (Ne.symm hvu), mul_zero]
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩) h
  rw [eval_eq_of_deg_zero_ge3 hHdeg hagree, eval_eq_of_deg_zero_ge3 hLdeg hagree] at h1
  rw [div_mul_eq_mul_div, eq_div_iff hw₀]
  linear_combination h1

/-! ### 3. General `W₃`-Decoupling Power-Series Extraction (`k < m_P + m_z - 1`) -/

private theorem coeff_pow_lt_mul_eq_zero {p : PowerSeries K} {m : ℕ}
    (hp : ∀ r < m, PowerSeries.coeff r p = 0) :
    ∀ n : ℕ, ∀ r < n * m, PowerSeries.coeff r (p ^ n) = 0 := by
  intro n
  induction n with
  | zero => intro r hr; omega
  | succ n ih =>
    intro r hr
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hsum : x.1 + x.2 = r := Finset.mem_antidiagonal.mp hx
    rcases lt_or_ge x.2 m with hx2 | hx2
    · rw [hp x.2 hx2, mul_zero]
    · have hlt : x.1 < n * m := by
        have : (n + 1) * m = n * m + m := Nat.succ_mul n m
        omega
      rw [ih x.1 hlt, zero_mul]

private theorem coeff_eval₂_PS_linSer_lt_eq_zero {base v : Vertex 4 → K}
    {P : MvPolynomial (Vertex 4) K} {m : ℕ}
    (hvan : ∀ r < m, homogPartBT r (shiftPolyBT base P) = 0) :
    ∀ r < m, PowerSeries.coeff r (eval₂ PowerSeries.C (linSer base v) P) = 0 := by
  classical
  have hlin : linSer base v = fun u ↦ PowerSeries.C (base u) + PowerSeries.C (v u) * PowerSeries.X := rfl
  rw [hlin, eval₂_PS_eq_shiftPolyBT]
  set Q := shiftPolyBT base P
  intro r hr
  conv_lhs => rw [Q.as_sum, eval₂_sum, map_sum]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hge : m ≤ s.sum (fun _ e ↦ e) := by
    by_contra hlt
    have h0 := hvan (s.sum (fun _ e ↦ e)) (by omega)
    have hc := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff s) h0
    rw [coeff_homogPartBT, ite_eq_left rfl, MvPolynomial.coeff_zero] at hc
    exact mem_support_iff.mp hs hc
  rw [eval₂_monomial, Finsupp.prod]
  have hprod : (∏ u ∈ s.support, (PowerSeries.C (v u) * PowerSeries.X) ^ s u) =
      PowerSeries.C (∏ u ∈ s.support, v u ^ s u) * PowerSeries.X ^ s.sum (fun _ e ↦ e) := by
    simp_rw [mul_pow, ← map_pow]
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
    rfl
  rw [hprod, ← mul_assoc, ← map_mul, mul_comm, PowerSeries.coeff_X_pow_mul']
  rw [if_neg (by omega)]

/-- If every lower face `L_m` of `b` is regular (`A(L_m) ≠ 0`) and `B` vanishes to order `< m_z`
at `lower4 b l`, then the lower solve series `-offQB / offQA` vanishes to order `< m_z`! -/
theorem coeff_poleUpSer_w3_lt_eq_zero
    {Q : MvPolynomial (Vertex 4) K} (b : InitialData 4 K) (η : Vertex 5 → K)
    (hreg : ∀ l : Fin 5, eval (lower4 b l) (pderiv top4V Q) ≠ 0)
    {m_z : ℕ}
    (hBvan : ∀ l : Fin 5, ∀ r < m_z,
      homogPartBT r (shiftPolyBT (lower4 b l) (killVarBT top4V Q)) = 0)
    (i : Fin 5) (v : Vertex 4) (hv3 : Cube.weight v = 3) :
    ∀ r < m_z,
      PowerSeries.coeff r (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i v) = 0 := by
  have h4 : Cube.weight (Fin.insertNth i true v : Vertex 5) = 4 := by
    revert i v hv3; decide
  have hnlt : ¬ Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by omega
  intro r hr
  unfold poleUpSer
  rw [dif_neg hnlt, if_pos h4]
  set l := missCoord (Fin.insertNth i true v)
  have hnind : ¬ offInd Q b l := hreg l
  have hqb : offQB Q b η l = eval₂ PowerSeries.C (linSer (lower4 b l) (lowEta η l)) (killVarBT top4V Q) := by
    unfold offQB offSB; rw [if_neg hnind]
  rw [hqb, PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hsum : x.1 + x.2 = r := Finset.mem_antidiagonal.mp hx
  rw [map_neg, coeff_eval₂_PS_linSer_lt_eq_zero (hBvan l) x.1 (by omega), neg_zero, zero_mul]

/-- **General `W₃`-decoupling extraction theorem:** if `P` (with `P.degreeOf top4V = 0`) vanishes
to order `< m_P` at `U` (with `U` zero on weight-3), and `f` agrees with `C (U v) + C (u v) * X` on
weight `≤ 2`, vanishes at `top4V`, and vanishes to order `< m_z` on weight `3` (`1 ≤ m_z`), then for
EVERY `k < m_P + m_z - 1`:
`PowerSeries.coeff k (eval₂ PowerSeries.C f P) = eval u (homogPartBT k (shiftPolyBT U (killW3 P)))`! -/
theorem coeff_eval₂_PS_eq_killW3_homogPartBT
    {P : MvPolynomial (Vertex 4) K} (hPtop : P.degreeOf top4V = 0)
    {U u : Vertex 4 → K} (hU3 : ∀ v : Vertex 4, Cube.weight v = 3 → U v = 0)
    (hUtop : U top4V = 0)
    {m_P m_z : ℕ} (hmz : 1 ≤ m_z)
    (hPvan : ∀ r < m_P, homogPartBT r (shiftPolyBT U P) = 0)
    {f : Vertex 4 → PowerSeries K}
    (hf_le2 : ∀ v : Vertex 4, Cube.weight v ≤ 2 → f v = PowerSeries.C (U v) + PowerSeries.C (u v) * PowerSeries.X)
    (hf_w3 : ∀ v : Vertex 4, Cube.weight v = 3 → ∀ r < m_z, PowerSeries.coeff r (f v) = 0)
    (hf_top : f top4V = 0)
    {k : ℕ} (hk : k < m_P + m_z - 1) :
    PowerSeries.coeff k (eval₂ PowerSeries.C f P) =
      eval u (homogPartBT k (shiftPolyBT U (killW3 P))) := by
  classical
  let δ : Vertex 4 → PowerSeries K := fun v ↦
    if Cube.weight v ≤ 2 then PowerSeries.C (u v) * PowerSeries.X
    else if Cube.weight v = 3 then f v
    else 0
  have hf_eq : f = fun v ↦ PowerSeries.C (U v) + δ v := by
    funext v
    have hle : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
    by_cases h2 : Cube.weight v ≤ 2
    · simp only [δ, if_pos h2]; exact hf_le2 v h2
    · by_cases h3 : Cube.weight v = 3
      · simp only [δ, if_neg h2, if_pos h3, hU3 v h3, map_zero, zero_add]
      · have hvtop : v = top4V := by revert v hle h2 h3; decide
        subst hvtop
        simp only [δ, if_neg h2, if_neg h3, hUtop, map_zero, add_zero, hf_top]
  rw [hf_eq, eval₂_PS_eq_shiftPolyBT]
  set Q := shiftPolyBT U P
  have hQ_sum : eval₂ PowerSeries.C δ Q =
      ∑ s ∈ Q.support, eval₂ PowerSeries.C δ (monomial s (Q.coeff s)) := by
    conv_lhs => rw [Q.as_sum, eval₂_sum]
  rw [hQ_sum, map_sum, shiftPolyBT_killW3 hU3, homogPartBT_killW3]
  -- Evaluate RHS via `as_sum` on `Q`
  have hRHS : eval u (killW3 (homogPartBT k Q)) =
      ∑ s ∈ Q.support,
        if w3Deg s = 0 ∧ s.sum (fun _ e ↦ e) = k then eval u (monomial s (Q.coeff s)) else 0 := by
    have hsupp : (killW3 (homogPartBT k Q)).support ⊆ Q.support := by
      intro s hs
      have hne := mem_support_iff.mp hs
      rw [coeff_killW3, coeff_homogPartBT] at hne
      rw [mem_support_iff]
      split_ifs at hne
      · exact hne
      · exact absurd rfl hne
      · exact absurd rfl hne
    rw [(killW3 (homogPartBT k Q)).as_sum, map_sum, Finset.sum_subset hsupp]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [coeff_killW3, coeff_homogPartBT]
      by_cases hcond : w3Deg s = 0 ∧ s.sum (fun _ e ↦ e) = k
      · rw [ite_eq_left hcond.1, ite_eq_left hcond.2, ite_eq_left hcond]
      · rw [ite_eq_right hcond]
        by_cases h1 : w3Deg s = 0
        · have h2 : s.sum (fun _ e ↦ e) ≠ k := fun h ↦ hcond ⟨h1, h⟩
          rw [ite_eq_left h1, ite_eq_right h2, map_zero, map_zero]
        · rw [ite_eq_right h1, map_zero, map_zero]
    · intro s _ hs
      have hc : (killW3 (homogPartBT k Q)).coeff s = 0 :=
        Classical.not_not.mp (by simpa [mem_support_iff] using hs)
      rw [hc, map_zero, map_zero]
  rw [hRHS]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hQtop : Q.degreeOf top4V = 0 := degreeOf_shiftPolyBT_eq_zero U hPtop
  have hstop : s top4V = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hs).trans_eq hQtop)
  have hd_ge : m_P ≤ s.sum (fun _ e ↦ e) := by
    by_contra hlt
    have h0 := hPvan (s.sum (fun _ e ↦ e)) (by omega)
    have hc := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff s) h0
    rw [coeff_homogPartBT, ite_eq_left rfl, MvPolynomial.coeff_zero] at hc
    exact mem_support_iff.mp hs hc
  -- Split `s.support` into `weight ≤ 2` and `weight = 3` (since `s top4V = 0`).
  have hpart : ∀ v ∈ s.support, Cube.weight v ≤ 2 ∨ Cube.weight v = 3 := fun v hv ↦ by
    have hne : v ≠ top4V := fun h ↦ Finsupp.mem_support_iff.mp hv (h ▸ hstop)
    by_cases h3 : Cube.weight v = 3
    · exact Or.inr h3
    · exact Or.inl (weight_le_two_of_ne_top_ne_w3 v hne h3)
  by_cases hw3 : w3Deg s = 0
  · -- Zero weight-3 variables: every `v ∈ s.support` has `weight v ≤ 2`!
    have hall2 : ∀ v ∈ s.support, Cube.weight v ≤ 2 := fun v hv ↦ by
      rcases hpart v hv with h2 | h3
      · exact h2
      · exfalso
        have hpos : 0 < s v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
        have hmem : v ∈ Finset.univ.filter (fun w : Vertex 4 ↦ Cube.weight w = 3) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ v, h3⟩
        have hle : s v ≤ w3Deg s :=
          Finset.single_le_sum (f := fun w ↦ s w) (fun _ _ ↦ Nat.zero_le _) hmem
        omega
    rw [eval₂_monomial, Finsupp.prod]
    have hprod : (∏ v ∈ s.support, (δ v) ^ s v) =
        PowerSeries.C (∏ v ∈ s.support, u v ^ s v) * PowerSeries.X ^ s.sum (fun _ e ↦ e) := by
      have h1 : (∏ v ∈ s.support, (δ v) ^ s v) =
          ∏ v ∈ s.support, (PowerSeries.C (u v) * PowerSeries.X) ^ s v :=
        Finset.prod_congr rfl fun v hv ↦ by simp [δ, hall2 v hv]
      rw [h1]
      simp_rw [mul_pow, ← map_pow]
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
      rfl
    rw [hprod, ← mul_assoc, ← map_mul, mul_comm, PowerSeries.coeff_X_pow_mul']
    by_cases hdk : s.sum (fun _ e ↦ e) = k
    · rw [ite_eq_left (le_of_eq hdk), ite_eq_left ⟨hw3, hdk⟩, hdk, Nat.sub_self, PowerSeries.coeff_C,
        ite_eq_left rfl, eval_monomial, Finsupp.prod]
    · have hrhs0 : (if w3Deg s = 0 ∧ s.sum (fun _ e ↦ e) = k then
          eval u (monomial s (Q.coeff s)) else 0) = 0 :=
        ite_eq_right (fun h : w3Deg s = 0 ∧ s.sum (fun _ e ↦ e) = k ↦ hdk h.2)
      rw [hrhs0]
      by_cases hle : s.sum (fun _ e ↦ e) ≤ k
      · rw [ite_eq_left hle, PowerSeries.coeff_C, ite_eq_right (by omega)]
      · rw [ite_eq_right hle]
  · -- At least one weight-3 variable: `ε`-order ≥ `rest + w3s * m_z = d + w3s * (m_z - 1) ≥ m_P + m_z - 1 > k`!
    rw [ite_eq_right (fun h : w3Deg s = 0 ∧ s.sum (fun _ e ↦ e) = k ↦ hw3 h.1),
      eval₂_monomial, Finsupp.prod]
    set S2 := s.support.filter (fun v ↦ Cube.weight v ≤ 2)
    set S3 := s.support.filter (fun v ↦ Cube.weight v = 3)
    have hdisj : Disjoint S2 S3 :=
      Finset.disjoint_filter.mpr fun v _ h2 h3 ↦ by omega
    have hunion : S2 ∪ S3 = s.support := by
      ext v; simp only [S2, S3, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hv; rcases hpart v hv with h2 | h3
        · exact Or.inl ⟨hv, h2⟩
        · exact Or.inr ⟨hv, h3⟩
    rw [← hunion, Finset.prod_union hdisj]
    set d2 := ∑ v ∈ S2, s v
    set d3 := ∑ v ∈ S3, s v
    have hd_eq : d2 + d3 = s.sum (fun _ e ↦ e) := by
      have h1 : ∑ v ∈ S2 ∪ S3, s v = d2 + d3 := Finset.sum_union hdisj
      rw [hunion] at h1; exact h1.symm
    have hd3_eq_w3 : d3 = w3Deg s := by
      unfold w3Deg
      refine Finset.sum_subset (fun v hv ↦ ?_) (fun v hv hnot ↦ ?_)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, (Finset.mem_filter.mp hv).2⟩
      · by_contra hne
        have hmem : v ∈ s.support := Finsupp.mem_support_iff.mpr hne
        exact hnot (Finset.mem_filter.mpr ⟨hmem, (Finset.mem_filter.mp hv).2⟩)
    have hd3_pos : 1 ≤ d3 := by omega
    have hprod2 : (∏ v ∈ S2, (δ v) ^ s v) =
        PowerSeries.C (∏ v ∈ S2, u v ^ s v) * PowerSeries.X ^ d2 := by
      have h1 : (∏ v ∈ S2, (δ v) ^ s v) =
          ∏ v ∈ S2, (PowerSeries.C (u v) * PowerSeries.X) ^ s v :=
        Finset.prod_congr rfl fun v hv ↦ by simp [δ, (Finset.mem_filter.mp hv).2]
      rw [h1]
      simp_rw [mul_pow, ← map_pow]
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
    have hprod3_van : ∀ r < d3 * m_z, PowerSeries.coeff r (∏ v ∈ S3, (δ v) ^ s v) = 0 := by
      have hgen : ∀ T : Finset (Vertex 4), (∀ v ∈ T, Cube.weight v = 3) →
          ∀ r < (∑ v ∈ T, s v) * m_z, PowerSeries.coeff r (∏ v ∈ T, (δ v) ^ s v) = 0 := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _ r hr; simp at hr
        | @insert a t hat ih =>
          intro hT r hr
          have ha3 : Cube.weight a = 3 := hT a (Finset.mem_insert_self a t)
          have ht3 : ∀ v ∈ t, Cube.weight v = 3 := fun v hv ↦ hT v (Finset.mem_insert_of_mem hv)
          rw [Finset.prod_insert hat, PowerSeries.coeff_mul]
          rw [Finset.sum_insert hat, add_mul] at hr
          refine Finset.sum_eq_zero fun x hx ↦ ?_
          have hsum : x.1 + x.2 = r := Finset.mem_antidiagonal.mp hx
          rcases lt_or_ge x.1 (s a * m_z) with h1 | h1
          · have hδa : ∀ q < m_z, PowerSeries.coeff q (δ a) = 0 := fun q hq ↦ by
              have hnot2 : ¬ Cube.weight a ≤ 2 := by omega
              simp only [δ, ite_eq_right hnot2, ite_eq_left ha3]
              exact hf_w3 a ha3 q hq
            rw [coeff_pow_lt_mul_eq_zero hδa (s a) x.1 h1, zero_mul]
          · rw [ih ht3 x.2 (by omega), mul_zero]
      exact hgen S3 (fun v hv ↦ (Finset.mem_filter.mp hv).2)
    rw [hprod2, show PowerSeries.C (Q.coeff s) * (PowerSeries.C (∏ v ∈ S2, u v ^ s v) *
        PowerSeries.X ^ d2 * ∏ v ∈ S3, δ v ^ s v) =
        PowerSeries.X ^ d2 * (PowerSeries.C (Q.coeff s * ∏ v ∈ S2, u v ^ s v) *
          ∏ v ∈ S3, δ v ^ s v) by rw [map_mul]; ring]
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hle : d2 ≤ k
    · rw [ite_eq_left hle, PowerSeries.coeff_C_mul]
      have hlt : k - d2 < d3 * m_z := by
        have hmul : m_z - 1 ≤ d3 * (m_z - 1) := Nat.le_mul_of_pos_left (m_z - 1) hd3_pos
        have hsplit : d3 * m_z = d3 + d3 * (m_z - 1) := by
          have h1 : m_z = 1 + (m_z - 1) := by omega
          conv_lhs => rw [h1, mul_add, mul_one]
        omega
      rw [hprod3_van (k - d2) hlt, mul_zero]
    · rw [ite_eq_right hle]

/-! ### 4. Main `G ≡ 0` Order-Jump Theorem -/

private theorem lower4_top_jk (σ : InitialData 4 K) (j : Fin 5) : lower4 σ j top4V = 0 := by
  have hw4 : Cube.weight (Fin.insertNth j false top4V : Vertex 5) = 4 := by revert j; decide
  simp [lower4, ext0, hw4]

private theorem layB_lower4_eq_topProfile (x₀ x₁ x₂ x₃ : K) (l : Fin 5) :
    lower4 (layB x₀ x₁ x₂ x₃) l = topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 := by
  funext v
  by_cases hv : v = top4V
  · subst hv; rw [lower4_top_jk, topProfile_top4V]
  · rw [layB, lower4_w3PerturbInit_of_ne_top _ _ _ _ _ _ l hv]; simp

private theorem layB_upLimB_zero_eq_topProfile (x₀ x₁ x₂ x₃ : K) (i : Fin 5) :
    upLimB (layB x₀ x₁ x₂ x₃) (fun _ ↦ 0) i = topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0 := by
  funext v
  unfold upLimB layB w3PerturbInit topProfile
  have hweq : Cube.weight (Fin.insertNth i true v : Vertex 5) = Cube.weight v + 1 := by revert i v; decide
  have hle : Cube.weight v ≤ 4 := Cube.CountingCompletion.weight_le v
  have hcases : Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨
      Cube.weight v = 3 ∨ Cube.weight v = 4 := by omega
  rcases hcases with h | h | h | h | h
  · rw [dite_eq_left (by omega)]; simp [hweq, h]
  · rw [dite_eq_left (by omega)]; simp [hweq, h]
  · rw [dite_eq_left (by omega)]; simp [hweq, h]
  · rw [dite_eq_right (by omega), ite_eq_left (by omega)]; simp [h]
  · rw [dite_eq_right (by omega), ite_eq_right (by omega)]; simp [h]

private theorem poleUpSer_layB_le2 (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K)
    (η : Vertex 5 → K) (i : Fin 5) (v : Vertex 4) (hv : Cube.weight v ≤ 2) :
    poleUpSer (offPath (layB x₀ x₁ x₂ x₃) η) (offQA Q (layB x₀ x₁ x₂ x₃) η)
        (offQB Q (layB x₀ x₁ x₂ x₃) η) i v =
      PowerSeries.C (topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0 v) +
        PowerSeries.C (upVel η i v) * PowerSeries.X := by
  have hlt : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 :=
    weight_insertNth_true_lt_four i v hv
  unfold poleUpSer offPath upVel
  rw [dif_pos hlt, if_pos hlt]
  congr 2
  have hlim := congrFun (layB_upLimB_zero_eq_topProfile x₀ x₁ x₂ x₃ i) v
  unfold upLimB at hlim
  rw [dif_pos hlt] at hlim
  exact hlim

private theorem poleUpSer_top4V_eq_zero (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (η : Vertex 5 → K) (i : Fin 5) :
    poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i top4V = 0 := by
  have h5 : Cube.weight (Fin.insertNth i true top4V : Vertex 5) = 5 := by revert i; decide
  unfold poleUpSer
  rw [dif_neg (by omega), if_neg (by omega)]

private theorem homogPartBT_eq_zero_of_C_mul_ne {H L : MvPolynomial (Vertex 4) K}
    {n a : ℕ} (hna : n ≠ a) (hH : H.IsHomogeneous n) (hL : L.IsHomogeneous a)
    {c : K} (heq : H = C c * L) : H = 0 := by
  by_contra hHne
  obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hHne
  have hsH : s.sum (fun _ e ↦ e) = n := by
    have := hH (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using this
  have hneL : L.coeff s ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff s) heq
    rw [coeff_C_mul, h0, mul_zero] at hc
    exact mem_support_iff.mp hs hc
  have hsL : s.sum (fun _ e ↦ e) = a := by
    have := hL hneL
    simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using this
  exact hna (hsH.symm.trans hsL)

/-- **Master `G ≡ 0` Single-Step Extraction Lemma:**
For ANY `R : MvPolynomial (Vertex 4) K` (`R.degreeOf top4V = 0`) satisfying the cross identity
against `A = pderiv top4V Q` along `poleUpSer` at `layB x₀ x₁ x₂ x₃`, if `B` vanishes to order `< m`
on `W_low` (`m ≥ 2`), `R` vanishes to order `< m_R` at `U`, `killW3 R` vanishes to order `< n` at `U`
with `n < m_R + m - 1`, and `A` vanishes to order `< a` at `U` with `homogPartBT a (shiftPolyBT U (killW3 A)) ≠ 0`,
then `∃ c : K, homogPartBT n (shiftPolyBT U (killW3 R)) = C c * homogPartBT a (shiftPolyBT U (killW3 A))`
(and hence `homogPartBT n (shiftPolyBT U (killW3 R)) = 0` whenever `n ≠ a`)! -/
theorem g_zero_kill_step [Infinite K] {Q R : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q)
    (hRtop : R.degreeOf top4V = 0)
    (x₀ x₁ x₂ x₃ : K)
    (hA_reg : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V Q) ≠ 0)
    {m m_R a n : ℕ} (hm : 2 ≤ m)
    (hB_Wlow : ∀ r < m,
      homogPartBT r (shiftPolyBT (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (killVarBT top4V Q)) = 0)
    (hR_U : ∀ r < m_R,
      homogPartBT r (shiftPolyBT (topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0) R) = 0)
    (hR0_lt : ∀ r < n,
      homogPartBT r (shiftPolyBT (topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0) (killW3 R)) = 0)
    (hA_U : ∀ r < a,
      homogPartBT r (shiftPolyBT (topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0) (pderiv top4V Q)) = 0)
    (hA0_ne : homogPartBT a (shiftPolyBT (topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0)
      (killW3 (pderiv top4V Q))) ≠ 0)
    (hn : n < m_R + m - 1)
    (hser : ∀ (η : Vertex 5 → K) (i l : Fin 5),
      eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ x₃) η)
            (offQA Q (layB x₀ x₁ x₂ x₃) η) (offQB Q (layB x₀ x₁ x₂ x₃) η) i) R *
          eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ x₃) η)
            (offQA Q (layB x₀ x₁ x₂ x₃) η) (offQB Q (layB x₀ x₁ x₂ x₃) η) l) (pderiv top4V Q) =
        eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ x₃) η)
            (offQA Q (layB x₀ x₁ x₂ x₃) η) (offQB Q (layB x₀ x₁ x₂ x₃) η) l) R *
          eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ x₃) η)
            (offQA Q (layB x₀ x₁ x₂ x₃) η) (offQB Q (layB x₀ x₁ x₂ x₃) η) i) (pderiv top4V Q)) :
    ∃ c : K,
      homogPartBT n (shiftPolyBT (topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0) (killW3 R)) =
        C c * homogPartBT a (shiftPolyBT (topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0)
          (killW3 (pderiv top4V Q))) := by
  set b := layB x₀ x₁ x₂ x₃
  set U := topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0
  set A := pderiv top4V Q
  set B := killVarBT top4V Q
  set L := homogPartBT a (shiftPolyBT U (killW3 A))
  set H := homogPartBT n (shiftPolyBT U (killW3 R))
  have hreg : ∀ l : Fin 5, eval (lower4 b l) A ≠ 0 := fun l ↦ by
    rw [layB_lower4_eq_topProfile]; exact hA_reg
  have hBvan_l : ∀ l : Fin 5, ∀ r < m, homogPartBT r (shiftPolyBT (lower4 b l) B) = 0 := fun l ↦ by
    rw [layB_lower4_eq_topProfile]; exact hB_Wlow
  have hU3 : ∀ v : Vertex 4, Cube.weight v = 3 → U v = 0 := fun v hv ↦ by
    simp [U, topProfile, hv]
  have hUtop : U top4V = 0 := by simp [U, topProfile, show Cube.weight top4V = 4 by decide]
  have hAtop : A.degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
  have hdeg_kill (F : MvPolynomial (Vertex 4) K) (hFtop : F.degreeOf top4V = 0) (d : ℕ)
      (u : Vertex 4) (hu : 3 ≤ Cube.weight u) :
      (homogPartBT d (shiftPolyBT U (killW3 F))).degreeOf u = 0 := by
    apply Nat.eq_zero_of_le_zero
    refine (degreeOf_homogPartBT_le d u _).trans ?_
    by_cases hu3 : Cube.weight u = 3
    · rw [shiftPolyBT_killW3 hU3, degreeOf_killW3_of_w3 _ hu3]
    · have hutop : u = top4V := by
        have hle := Cube.CountingCompletion.weight_le u
        have h4 : Cube.weight u = 4 := by omega
        revert u h4; decide
      subst hutop
      rw [degreeOf_shiftPolyBT_eq_zero U (Nat.eq_zero_of_le_zero ((degreeOf_killW3_le F top4V).trans_eq hFtop))]
  refine exists_C_mul_of_upVel_cross hA0_ne (hdeg_kill R hRtop n) (hdeg_kill A hAtop a) fun η i j ↦ ?_
  let f : Fin 5 → Vertex 4 → PowerSeries K :=
    fun k ↦ poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) k
  have hR_lt (k : Fin 5) (r : ℕ) (hr : r < n) :
      PowerSeries.coeff r (eval₂ PowerSeries.C (f k) R) = 0 := by
    rw [coeff_eval₂_PS_eq_killW3_homogPartBT hRtop hU3 hUtop (by omega : 1 ≤ m) hR_U
      (poleUpSer_layB_le2 Q x₀ x₁ x₂ x₃ η k)
      (coeff_poleUpSer_w3_lt_eq_zero b η hreg hBvan_l k)
      (poleUpSer_top4V_eq_zero Q b η k) (by omega), hR0_lt r hr, map_zero]
  have hR_eq (k : Fin 5) :
      PowerSeries.coeff n (eval₂ PowerSeries.C (f k) R) = eval (upVel η k) H :=
    coeff_eval₂_PS_eq_killW3_homogPartBT hRtop hU3 hUtop (by omega : 1 ≤ m) hR_U
      (poleUpSer_layB_le2 Q x₀ x₁ x₂ x₃ η k)
      (coeff_poleUpSer_w3_lt_eq_zero b η hreg hBvan_l k)
      (poleUpSer_top4V_eq_zero Q b η k) hn
  have hA_lt (k : Fin 5) (r : ℕ) (hr : r < a) :
      PowerSeries.coeff r (eval₂ PowerSeries.C (f k) A) = 0 := by
    rw [coeff_eval₂_PS_eq_killW3_homogPartBT hAtop hU3 hUtop (by omega : 1 ≤ m) hA_U
      (poleUpSer_layB_le2 Q x₀ x₁ x₂ x₃ η k)
      (coeff_poleUpSer_w3_lt_eq_zero b η hreg hBvan_l k)
      (poleUpSer_top4V_eq_zero Q b η k) (by omega),
      shiftPolyBT_killW3 hU3, homogPartBT_killW3, hA_U r hr]
    simp [killW3]
  have hA_eq (k : Fin 5) :
      PowerSeries.coeff a (eval₂ PowerSeries.C (f k) A) = eval (upVel η k) L :=
    coeff_eval₂_PS_eq_killW3_homogPartBT hAtop hU3 hUtop (by omega : 1 ≤ m) hA_U
      (poleUpSer_layB_le2 Q x₀ x₁ x₂ x₃ η k)
      (coeff_poleUpSer_w3_lt_eq_zero b η hreg hBvan_l k)
      (poleUpSer_top4V_eq_zero Q b η k) (by omega)
  have hextract (k₁ k₂ : Fin 5) :
      PowerSeries.coeff (n + a) (eval₂ PowerSeries.C (f k₁) R * eval₂ PowerSeries.C (f k₂) A) =
        eval (upVel η k₁) H * eval (upVel η k₂) L := by
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (n, a)]
    · rw [hR_eq k₁, hA_eq k₂]
    · rintro ⟨p, q⟩ hpq hne
      have hsum : p + q = n + a := Finset.mem_antidiagonal.mp hpq
      rcases lt_or_ge p n with hp | hp
      · rw [hR_lt k₁ p hp, zero_mul]
      · have hq : q < a := by by_contra hge; apply hne; simp only [Prod.mk.injEq]; omega
        rw [hA_lt k₂ q hq, mul_zero]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (rfl : n + a = n + a)) h
  have hc := congrArg (PowerSeries.coeff (n + a)) (hser η i j)
  rw [hextract i j, hextract j i] at hc
  exact hc

/-- **Order-Jump Theorem (`a < m_B`):** under `G ≡ 0` (after `c ↦ 0`), if `ord_{W_low}(B) ≥ m ≥ 2`,
`ord_U(B) ≥ m_B`, and `ord_U(A) = ord_U(killW3 A) = a < m_B`, then `killW3 B` vanishes at `U` to
order **`≥ m_B + m - 1`** (strictly jumping past `m_B` to `≥ 2 m - 1`!). -/
theorem g_zero_order_jump_of_a_lt [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate Q)
    (x₀ x₁ x₂ x₃ : K)
    (hA_reg : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V Q) ≠ 0)
    {m m_B a : ℕ} (hm : 2 ≤ m) (ham : a < m_B)
    (hB_Wlow : ∀ r < m,
      homogPartBT r (shiftPolyBT (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (killVarBT top4V Q)) = 0)
    (hB_U : ∀ r < m_B,
      homogPartBT r (shiftPolyBT (topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0) (killVarBT top4V Q)) = 0)
    (hA_U : ∀ r < a,
      homogPartBT r (shiftPolyBT (topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0) (pderiv top4V Q)) = 0)
    (hA0_ne : homogPartBT a (shiftPolyBT (topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0)
      (killW3 (pderiv top4V Q))) ≠ 0) :
    ∀ k < m_B + m - 1,
      homogPartBT k (shiftPolyBT (topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0)
        (killW3 (killVarBT top4V Q))) = 0 := by
  have hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0 := fun i l ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn h.multiAffine) h.consistent i l
  have hreg : ∀ l : Fin 5, eval (lower4 (layB x₀ x₁ x₂ x₃) l) (pderiv top4V Q) ≠ 0 := fun l ↦ by
    rw [layB_lower4_eq_topProfile]; exact hA_reg
  have hser : ∀ (η : Vertex 5 → K) (i l : Fin 5),
      eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ x₃) η)
            (offQA Q (layB x₀ x₁ x₂ x₃) η) (offQB Q (layB x₀ x₁ x₂ x₃) η) i) (killVarBT top4V Q) *
          eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ x₃) η)
            (offQA Q (layB x₀ x₁ x₂ x₃) η) (offQB Q (layB x₀ x₁ x₂ x₃) η) l) (pderiv top4V Q) =
        eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ x₃) η)
            (offQA Q (layB x₀ x₁ x₂ x₃) η) (offQB Q (layB x₀ x₁ x₂ x₃) η) l) (killVarBT top4V Q) *
          eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ x₃) η)
            (offQA Q (layB x₀ x₁ x₂ x₃) η) (offQB Q (layB x₀ x₁ x₂ x₃) η) i) (pderiv top4V Q) :=
    fun η i l ↦ off_series_cross h.multiAffine hcross (layB x₀ x₁ x₂ x₃)
      (fun l' hl' ↦ absurd hl' (hreg l')) η (fun l' hl' ↦ absurd hl' (hreg l')) i l
  have hU3 : ∀ v : Vertex 4, Cube.weight v = 3 → topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0 v = 0 :=
    fun v hv ↦ by simp [topProfile, hv]
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_cases hlt : k < m_B
    · rw [shiftPolyBT_killW3 hU3, homogPartBT_killW3, hB_U k hlt]; simp [killW3]
    · obtain ⟨c, hc⟩ := g_zero_kill_step h.multiAffine (degreeOf_killVarBT_self top4V Q)
        x₀ x₁ x₂ x₃ hA_reg hm hB_Wlow hB_U (fun r hr ↦ ih r hr (by omega)) hA_U hA0_ne hk hser
      exact homogPartBT_eq_zero_of_C_mul_ne (by omega : k ≠ a)
        (homogPartBT_isHomogeneous k _) (homogPartBT_isHomogeneous a _) hc

/-- **Order-Jump Theorem (`m_B < a`):** under `G ≡ 0` (after `c ↦ 0`), if `ord_{W_low}(B) ≥ m ≥ 2`,
`ord_U(B) ≥ m_B`, and `ord_U(A) = ord_U(killW3 A) = a > m_B`, then `killW3 B` vanishes at `U` to
order **`≥ min a (m_B + m - 1)`** (in particular `[killW3 B]_{m_B} = 0`!). -/
theorem g_zero_order_jump_of_lt_a [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate Q)
    (x₀ x₁ x₂ x₃ : K)
    (hA_reg : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V Q) ≠ 0)
    {m m_B a : ℕ} (hm : 2 ≤ m)
    (hB_Wlow : ∀ r < m,
      homogPartBT r (shiftPolyBT (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (killVarBT top4V Q)) = 0)
    (hB_U : ∀ r < m_B,
      homogPartBT r (shiftPolyBT (topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0) (killVarBT top4V Q)) = 0)
    (hA_U : ∀ r < a,
      homogPartBT r (shiftPolyBT (topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0) (pderiv top4V Q)) = 0)
    (hA0_ne : homogPartBT a (shiftPolyBT (topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0)
      (killW3 (pderiv top4V Q))) ≠ 0) :
    ∀ k < min a (m_B + m - 1),
      homogPartBT k (shiftPolyBT (topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0)
        (killW3 (killVarBT top4V Q))) = 0 := by
  have hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0 := fun i l ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn h.multiAffine) h.consistent i l
  have hreg : ∀ l : Fin 5, eval (lower4 (layB x₀ x₁ x₂ x₃) l) (pderiv top4V Q) ≠ 0 := fun l ↦ by
    rw [layB_lower4_eq_topProfile]; exact hA_reg
  have hser : ∀ (η : Vertex 5 → K) (i l : Fin 5),
      eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ x₃) η)
            (offQA Q (layB x₀ x₁ x₂ x₃) η) (offQB Q (layB x₀ x₁ x₂ x₃) η) i) (killVarBT top4V Q) *
          eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ x₃) η)
            (offQA Q (layB x₀ x₁ x₂ x₃) η) (offQB Q (layB x₀ x₁ x₂ x₃) η) l) (pderiv top4V Q) =
        eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ x₃) η)
            (offQA Q (layB x₀ x₁ x₂ x₃) η) (offQB Q (layB x₀ x₁ x₂ x₃) η) l) (killVarBT top4V Q) *
          eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ x₃) η)
            (offQA Q (layB x₀ x₁ x₂ x₃) η) (offQB Q (layB x₀ x₁ x₂ x₃) η) i) (pderiv top4V Q) :=
    fun η i l ↦ off_series_cross h.multiAffine hcross (layB x₀ x₁ x₂ x₃)
      (fun l' hl' ↦ absurd hl' (hreg l')) η (fun l' hl' ↦ absurd hl' (hreg l')) i l
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have hka : k < a := lt_of_lt_of_le hk (min_le_left _ _)
    have hkm : k < m_B + m - 1 := lt_of_lt_of_le hk (min_le_right _ _)
    obtain ⟨c, hc⟩ := g_zero_kill_step h.multiAffine (degreeOf_killVarBT_self top4V Q)
      x₀ x₁ x₂ x₃ hA_reg hm hB_Wlow hB_U (fun r hr ↦ ih r hr (lt_trans hr hk)) hA_U hA0_ne hkm hser
    exact homogPartBT_eq_zero_of_C_mul_ne (by omega : k ≠ a)
      (homogPartBT_isHomogeneous k _) (homogPartBT_isHomogeneous a _) hc

/-- **Equal-Order Proportionality & Order-Jump (`a = m_B`):** under `G ≡ 0` (after `c ↦ 0`), if
`ord_{W_low}(B) ≥ m ≥ 2` and `ord_U(A) = ord_U(killW3 A) = a ≤ ord_U(B)`, then there exists a
single scalar `c₀ : K` such that `killW3 (B - C c₀ * A)` vanishes at `U` to order **`≥ a + m - 1`**! -/
theorem g_zero_leading_prop_and_jump_of_eq [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate Q)
    (x₀ x₁ x₂ x₃ : K)
    (hA_reg : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V Q) ≠ 0)
    {m a : ℕ} (hm : 2 ≤ m)
    (hB_Wlow : ∀ r < m,
      homogPartBT r (shiftPolyBT (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (killVarBT top4V Q)) = 0)
    (hB_U : ∀ r < a,
      homogPartBT r (shiftPolyBT (topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0) (killVarBT top4V Q)) = 0)
    (hA_U : ∀ r < a,
      homogPartBT r (shiftPolyBT (topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0) (pderiv top4V Q)) = 0)
    (hA0_ne : homogPartBT a (shiftPolyBT (topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0)
      (killW3 (pderiv top4V Q))) ≠ 0) :
    ∃ c₀ : K, ∀ k < a + m - 1,
      homogPartBT k (shiftPolyBT (topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0)
        (killW3 (killVarBT top4V Q - C c₀ * pderiv top4V Q))) = 0 := by
  have hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0 := fun i l ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn h.multiAffine) h.consistent i l
  have hreg : ∀ l : Fin 5, eval (lower4 (layB x₀ x₁ x₂ x₃) l) (pderiv top4V Q) ≠ 0 := fun l ↦ by
    rw [layB_lower4_eq_topProfile]; exact hA_reg
  have hserB : ∀ (η : Vertex 5 → K) (i l : Fin 5),
      eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ x₃) η)
            (offQA Q (layB x₀ x₁ x₂ x₃) η) (offQB Q (layB x₀ x₁ x₂ x₃) η) i) (killVarBT top4V Q) *
          eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ x₃) η)
            (offQA Q (layB x₀ x₁ x₂ x₃) η) (offQB Q (layB x₀ x₁ x₂ x₃) η) l) (pderiv top4V Q) =
        eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ x₃) η)
            (offQA Q (layB x₀ x₁ x₂ x₃) η) (offQB Q (layB x₀ x₁ x₂ x₃) η) l) (killVarBT top4V Q) *
          eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ x₃) η)
            (offQA Q (layB x₀ x₁ x₂ x₃) η) (offQB Q (layB x₀ x₁ x₂ x₃) η) i) (pderiv top4V Q) :=
    fun η i l ↦ off_series_cross h.multiAffine hcross (layB x₀ x₁ x₂ x₃)
      (fun l' hl' ↦ absurd hl' (hreg l')) η (fun l' hl' ↦ absurd hl' (hreg l')) i l
  have hU3 : ∀ v : Vertex 4, Cube.weight v = 3 → topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0 v = 0 :=
    fun v hv ↦ by simp [topProfile, hv]
  have hB0_lt : ∀ r < a,
      homogPartBT r (shiftPolyBT (topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0)
        (killW3 (killVarBT top4V Q))) = 0 := fun r hr ↦ by
    rw [shiftPolyBT_killW3 hU3, homogPartBT_killW3, hB_U r hr]; simp [killW3]
  obtain ⟨c₀, hc₀⟩ := g_zero_kill_step h.multiAffine (degreeOf_killVarBT_self top4V Q)
    x₀ x₁ x₂ x₃ hA_reg hm hB_Wlow hB_U hB0_lt hA_U hA0_ne (by omega : a < a + m - 1) hserB
  refine ⟨c₀, ?_⟩
  set R := killVarBT top4V Q - C c₀ * pderiv top4V Q
  have hRtop : R.degreeOf top4V = 0 := by
    apply Nat.eq_zero_of_le_zero
    refine (degreeOf_sub_le top4V _ _).trans (max_le ?_ ?_)
    · rw [degreeOf_killVarBT_self]
    · refine (degreeOf_mul_le top4V _ _).trans ?_
      rw [degreeOf_C, degreeOf_pderiv_self_eq_zero_bt (h.multiAffine top4V), add_zero]
  have hR_U : ∀ r < a,
      homogPartBT r (shiftPolyBT (topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0) R) = 0 := by
    intro r hr
    ext s
    have hsh : shiftPolyBT (topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0) R =
        shiftPolyBT (topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0) (killVarBT top4V Q) -
          C c₀ * shiftPolyBT (topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0) (pderiv top4V Q) := by
      simp [R, shiftPolyBT]
    have hcz : (0 : MvPolynomial (Vertex 4) K).coeff s = 0 := rfl
    rw [hsh, coeff_homogPartBT, hcz]
    split_ifs with hs
    · rw [coeff_sub, coeff_C_mul]
      have h1 := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff s) (hB_U r hr)
      have h2 := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff s) (hA_U r hr)
      rw [coeff_homogPartBT, ite_eq_left hs, hcz] at h1 h2
      rw [h1, h2, mul_zero, sub_zero]
    · rfl
  have hR0_a : homogPartBT a (shiftPolyBT (topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0) (killW3 R)) = 0 := by
    ext s
    have hsh : shiftPolyBT (topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0) (killW3 R) =
        shiftPolyBT (topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0) (killW3 (killVarBT top4V Q)) -
          C c₀ * shiftPolyBT (topProfile x₁ x₂ x₃ (fun _ ↦ 0) 0) (killW3 (pderiv top4V Q)) := by
      simp [R, killW3, shiftPolyBT]
    have hcz : (0 : MvPolynomial (Vertex 4) K).coeff s = 0 := rfl
    rw [hsh, coeff_homogPartBT, hcz]
    split_ifs with hs
    · rw [coeff_sub, coeff_C_mul]
      have h1 := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff s) hc₀
      rw [coeff_homogPartBT, ite_eq_left hs, coeff_C_mul, coeff_homogPartBT, ite_eq_left hs] at h1
      linear_combination h1
    · rfl
  have hserR : ∀ (η : Vertex 5 → K) (i l : Fin 5),
      eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ x₃) η)
            (offQA Q (layB x₀ x₁ x₂ x₃) η) (offQB Q (layB x₀ x₁ x₂ x₃) η) i) R *
          eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ x₃) η)
            (offQA Q (layB x₀ x₁ x₂ x₃) η) (offQB Q (layB x₀ x₁ x₂ x₃) η) l) (pderiv top4V Q) =
        eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ x₃) η)
            (offQA Q (layB x₀ x₁ x₂ x₃) η) (offQB Q (layB x₀ x₁ x₂ x₃) η) l) R *
          eval₂ PowerSeries.C (poleUpSer (offPath (layB x₀ x₁ x₂ x₃) η)
            (offQA Q (layB x₀ x₁ x₂ x₃) η) (offQB Q (layB x₀ x₁ x₂ x₃) η) i) (pderiv top4V Q) := by
    intro η i l
    simp only [R, eval₂_sub, eval₂_mul, eval₂_C]
    have h1 := hserB η i l
    linear_combination h1
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    by_cases hlt : k < a
    · rw [shiftPolyBT_killW3 hU3, homogPartBT_killW3, hR_U k hlt]; simp [killW3]
    · by_cases heq : k = a
      · subst heq; exact hR0_a
      · obtain ⟨c, hc⟩ := g_zero_kill_step h.multiAffine hRtop x₀ x₁ x₂ x₃ hA_reg hm
          hB_Wlow hR_U (fun r hr ↦ ih r hr (by omega)) hA_U hA0_ne hk hserR
        exact homogPartBT_eq_zero_of_C_mul_ne heq
          (homogPartBT_isHomogeneous k _) (homogPartBT_isHomogeneous a _) hc

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc
