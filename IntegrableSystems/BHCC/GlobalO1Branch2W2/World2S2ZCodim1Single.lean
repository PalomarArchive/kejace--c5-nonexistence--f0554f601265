module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZReduction

/-!
# World II, Subcase S2: Codimension-1 Single-Coordinate `E_∞(S)` Exclusion (`World2S2ZCodim1Single`)

Eliminates True Obstruction 1 of `docs/conjectures/o1-s2-degenerate-upper-s2z.md` §7.2:
partial-`W3` patterns with converged `dim E_∞(S) = 14` whose normal covector has support size `1`
(`v = e_{lagW3 0}` when `0 ∉ S`, `v = e_{lagW3 3}` when `4 ∉ S`, or more generally any single
coordinate `u ≠ top4V` with `∀ i ∈ S, ∀ j ∈ S, Fin.insertNth i true u = Fin.insertNth j true u`).

1. **`false_of_kerImgClosure_codim1_single`**: over ANY infinite field `K` (no `[CharZero K]`
   needed), if an `AllDegCandidate Q` has all lower faces regular, common upper degenerate zero `U`,
   `hSURJ_S` on a face subset `S`, and `kerImgClosure S Q b` contains `{w | w top4V = 0 ∧ w u = 0}`
   for a vertex `u ≠ top4V` mapped to the same 5-cube vertex across all `i ∈ S`, then `False`.
   - Proof: `Fin.insertNth i true u = Fin.insertNth j true u` gives exact all-order power-series
     equality `f η i u = f η j u` in `K⟦ε⟧` on `S`. Ordering `(P, R) ∈ {(A, B), (B, A)}` so
     `a := ord_U(P) ≤ ord_U(R)`, subtracting `C (ρ j) * (X u - C (U u))^j * P` preserves the cross
     identity on `S` at every step `j = 0, …, 16`, producing `R_17` vanishing to order `< a + 17`
     at `U`. Decomposing `shiftPolyBT U P = P₀ + X u * P₁` and `shiftPolyBT U R = R₀ + X u * R₁`
     (total degree `≤ 14` in the remaining 14 variables) and reading off `u`-degrees `0, 1, 2`
     forces `R₀ = ρ₀ P₀`, `R₁ = ρ₀ P₁ + ρ₁ P₀`, and `ρ₁ P₁ + ρ₂ P₀ = 0`. Either `ρ₁ = 0`
     (`topAt c Q = 0`) or `F := shiftPolyBT (-U) P₀` divides `Q = G * F` with `G` depending only
     on `{X u, X top4V}` and `pderiv top4V G ≠ 0`, contradicting `hC.irreducible` and `hC.fullSupport`.
2. **`false_of_kerImgClosure_codim1_lagW3_zero` / `…_lagW3_three`**: explicit corollaries for
   `u = lagW3 0` (`0 ∉ S`) and `u = lagW3 3` (`4 ∉ S`).
3. **`S2ZClosureBlockedStrong` & `s2ZClosureBlockedStrong_of_S2`**: strengthens
   `S2ZClosureBlocked` with the single-coordinate codimension-1 exclusion, together with strictly
   narrower residuals `HypWorldIIS2FifthSingStrong` and `HypWorldIIS2FifthFlatPropBotStrong`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

variable {K : Type*} [Field K]

/-! ### 1. Generic pair cross-order, shift, and `X u`-power coefficient helpers -/

private theorem lowestPart_cross_pair (R P : MvPolynomial (Vertex 4) K) (U : Vertex 4 → K)
    (k a : ℕ)
    (hk : ∀ m < k, homogPartBT m (shiftPolyBT U R) = 0)
    (ha : ∀ m < a, homogPartBT m (shiftPolyBT U P) = 0)
    (f g : Vertex 4 → PowerSeries K)
    (hf0 : ∀ v, PowerSeries.coeff 0 (f v) = U v) (hg0 : ∀ v, PowerSeries.coeff 0 (g v) = U v)
    (hcross : eval₂ PowerSeries.C f R * eval₂ PowerSeries.C g P =
      eval₂ PowerSeries.C g R * eval₂ PowerSeries.C f P) :
    eval (fun v ↦ PowerSeries.coeff 1 (f v)) (homogPartBT k (shiftPolyBT U R)) *
        eval (fun v ↦ PowerSeries.coeff 1 (g v)) (homogPartBT a (shiftPolyBT U P)) =
      eval (fun v ↦ PowerSeries.coeff 1 (g v)) (homogPartBT k (shiftPolyBT U R)) *
        eval (fun v ↦ PowerSeries.coeff 1 (f v)) (homogPartBT a (shiftPolyBT U P)) := by
  have hkey : ∀ (f g : Vertex 4 → PowerSeries K), (∀ v, PowerSeries.coeff 0 (f v) = U v) →
      (∀ v, PowerSeries.coeff 0 (g v) = U v) →
      PowerSeries.coeff (k + a) (eval₂ PowerSeries.C f R * eval₂ PowerSeries.C g P) =
        eval (fun v ↦ PowerSeries.coeff 1 (f v)) (homogPartBT k (shiftPolyBT U R)) *
          eval (fun v ↦ PowerSeries.coeff 1 (g v)) (homogPartBT a (shiftPolyBT U P)) := by
    intro f g hf0 hg0
    have hsh (F : MvPolynomial (Vertex 4) K) (h : Vertex 4 → PowerSeries K)
        (hh : ∀ v, PowerSeries.coeff 0 (h v) = U v) :
        eval₂ PowerSeries.C h F =
          eval₂ PowerSeries.C (fun v ↦ h v - PowerSeries.C (U v)) (shiftPolyBT U F) := by
      rw [← eval₂_PS_eq_shiftPolyBT]; congr 1; funext v; ring
    rw [hsh R f hf0, hsh P g hg0]
    have hd0 (h : Vertex 4 → PowerSeries K) (hh : ∀ v, PowerSeries.coeff 0 (h v) = U v) :
        ∀ v, PowerSeries.coeff 0 (h v - PowerSeries.C (U v)) = 0 := by
      intro v; rw [map_sub, PowerSeries.coeff_C, ite_eq_left rfl, hh, sub_self]
    have hd1 (h : Vertex 4 → PowerSeries K) :
        (fun v ↦ PowerSeries.coeff 1 (h v - PowerSeries.C (U v))) =
          fun v ↦ PowerSeries.coeff 1 (h v) := by
      funext v; rw [map_sub, PowerSeries.coeff_C, ite_eq_right one_ne_zero, sub_zero]
    obtain ⟨hlowR, hkR⟩ := coeff_eval₂_PS_of_minOrder hk (hd0 f hf0)
    obtain ⟨hlowP, haP⟩ := coeff_eval₂_PS_of_minOrder ha (hd0 g hg0)
    rw [hd1] at hkR haP
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (k, a)]
    · rw [hkR, haP]
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij
      rcases Nat.lt_or_ge i k with hi | hi
      · rw [hlowR i hi, zero_mul]
      · have hj : j < a := by
          by_contra hge; apply hne; simp only [Prod.mk.injEq]; omega
        rw [hlowP j hj, mul_zero]
    · intro h
      exact absurd (Finset.mem_antidiagonal.mpr (rfl : k + a = k + a)) h
  have h1 := congrArg (PowerSeries.coeff (k + a)) hcross
  rw [hkey f g hf0 hg0, hkey g f hg0 hf0] at h1
  linear_combination h1

private theorem shiftPolyBT_add_cs (U : Vertex 4 → K) (F G : MvPolynomial (Vertex 4) K) :
    shiftPolyBT U (F + G) = shiftPolyBT U F + shiftPolyBT U G :=
  eval₂_add _ _

private theorem shiftPolyBT_sub_cs (U : Vertex 4 → K) (F G : MvPolynomial (Vertex 4) K) :
    shiftPolyBT U (F - G) = shiftPolyBT U F - shiftPolyBT U G := by
  unfold shiftPolyBT
  exact eval₂_sub _ _ _

private theorem shiftPolyBT_mul_cs (U : Vertex 4 → K) (F G : MvPolynomial (Vertex 4) K) :
    shiftPolyBT U (F * G) = shiftPolyBT U F * shiftPolyBT U G :=
  eval₂_mul _ _

private theorem shiftPolyBT_C_cs (U : Vertex 4 → K) (c : K) :
    shiftPolyBT U (C c) = C c :=
  eval₂_C _ _ _

private theorem shiftPolyBT_X_sub_C_cs (U : Vertex 4 → K) (u : Vertex 4) :
    shiftPolyBT U (X u - C (U u)) = X u := by
  unfold shiftPolyBT
  rw [eval₂_sub, eval₂_X, eval₂_C]
  ring

private theorem shiftPolyBT_neg_cancel_cs (U : Vertex 4 → K) (F : MvPolynomial (Vertex 4) K) :
    shiftPolyBT (-U) (shiftPolyBT U F) = F := by
  induction F using MvPolynomial.induction_on with
  | C a => rw [shiftPolyBT_C_cs, shiftPolyBT_C_cs]
  | add p q hp hq => rw [shiftPolyBT_add_cs, shiftPolyBT_add_cs, hp, hq]
  | mul_X p v ih =>
    rw [shiftPolyBT_mul_cs, shiftPolyBT_mul_cs, ih]
    congr 1
    unfold shiftPolyBT
    rw [eval₂_X, eval₂_add, eval₂_X, eval₂_C]
    simp

private theorem shiftPolyBT_neg_X_cs (U : Vertex 4 → K) (u : Vertex 4) :
    shiftPolyBT (-U) (X u) = X u - C (U u) := by
  unfold shiftPolyBT
  rw [eval₂_X, Pi.neg_apply, map_neg]
  ring

private theorem degreeOf_shiftPolyBT_le_cs (U : Vertex 4 → K) {F : MvPolynomial (Vertex 4) K}
    {v : Vertex 4} (hF : F.degreeOf v ≤ 1) : (shiftPolyBT U F).degreeOf v ≤ 1 := by
  classical
  unfold shiftPolyBT
  conv_lhs => rw [F.as_sum]
  rw [eval₂_sum]
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun s hs ↦ ?_)
  rw [eval₂_monomial]
  refine (degreeOf_mul_le v _ _).trans ?_
  rw [degreeOf_C, zero_add, Finsupp.prod]
  refine (degreeOf_prod_le v _ _).trans ?_
  have hterm : ∀ w ∈ s.support, ((X w + C (U w) : MvPolynomial (Vertex 4) K) ^ s w).degreeOf v ≤
      if w = v then s v else 0 := by
    intro w _
    refine (degreeOf_pow_le v _ _).trans ?_
    have h1 : (X w + C (U w) : MvPolynomial (Vertex 4) K).degreeOf v ≤
        if w = v then 1 else 0 := by
      refine (degreeOf_add_le v _ _).trans (max_le ?_ (by rw [degreeOf_C]; omega))
      rw [degreeOf_X]
      by_cases hwv : w = v
      · subst hwv; simp
      · simp [hwv, Ne.symm hwv]
    by_cases hwv : w = v
    · subst hwv
      simp only [ite_true] at h1 ⊢
      exact (Nat.mul_le_mul_left _ h1).trans (by simp)
    · simp only [hwv, ite_false] at h1 ⊢
      have h0 : (X w + C (U w) : MvPolynomial (Vertex 4) K).degreeOf v = 0 :=
        Nat.eq_zero_of_le_zero h1
      rw [h0, mul_zero]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_ite_eq']
  split_ifs
  · exact (monomial_le_degreeOf v hs).trans hF
  · exact Nat.zero_le 1

private theorem eval_homogPartBT_update_of_deg0 {F : MvPolynomial (Vertex 4) K}
    (hF : F.degreeOf top4V = 0) (U w : Vertex 4 → K) (k : ℕ) :
    eval w (homogPartBT k (shiftPolyBT U F)) =
      eval (update w top4V 0) (homogPartBT k (shiftPolyBT U F)) := by
  have hdeg0 : (homogPartBT k (shiftPolyBT U F)).degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_homogPartBT_le k top4V _).trans_eq
      (degreeOf_shiftPolyBT_eq_zero U hF))
  have hsupp : ∀ μ ∈ (homogPartBT k (shiftPolyBT U F)).support, μ top4V = 0 := fun μ hμ ↦
    Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hμ).trans_eq hdeg0)
  exact (eval_update_of_support (homogPartBT k (shiftPolyBT U F)) top4V hsupp w 0).symm

private theorem coeff_X_pow_mul_cs (u : Vertex 4) (j : ℕ) (p : MvPolynomial (Vertex 4) K)
    (m : Vertex 4 →₀ ℕ) :
    ((X u) ^ j * p).coeff m = if j ≤ m u then p.coeff (m - Finsupp.single u j) else 0 := by
  classical
  induction j generalizing m with
  | zero => simp
  | succ j ih =>
    have hmul : (X u : MvPolynomial (Vertex 4) K) ^ (j + 1) * p = ((X u) ^ j * p) * X u := by
      rw [pow_succ]; ring
    rw [hmul, coeff_mul_X']
    by_cases hmem : u ∈ m.support
    · rw [ite_eq_left hmem, ih]
      have hpos : 1 ≤ m u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
      have hsub_u : (m - Finsupp.single u 1 : Vertex 4 →₀ ℕ) u = m u - 1 := by simp
      have hsub_eq : m - Finsupp.single u 1 - Finsupp.single u j = m - Finsupp.single u (j + 1) := by
        ext w
        by_cases hw : w = u
        · subst hw; simp; omega
        · simp [hw]
      rw [hsub_u, hsub_eq]
      by_cases hle : j + 1 ≤ m u
      · rw [ite_eq_left (by omega), ite_eq_left hle]
      · rw [ite_eq_right (by omega), ite_eq_right hle]
    · rw [ite_eq_right hmem]
      have hm0 : m u = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [ite_eq_right (by omega)]

private theorem coeff_X_pow_mul_of_deg0 {F : MvPolynomial (Vertex 4) K} {u : Vertex 4}
    (hFu : F.degreeOf u = 0) (e : ℕ) {μ : Vertex 4 →₀ ℕ} (hμu : μ u = 0) (r : ℕ) :
    ((X u) ^ e * F).coeff (μ + Finsupp.single u r) = if e = r then F.coeff μ else 0 := by
  rw [coeff_X_pow_mul_cs]
  have hru : (μ + Finsupp.single u r) u = r := by simp [hμu]
  rw [hru]
  by_cases her : e = r
  · subst her
    rw [ite_eq_left le_rfl, ite_eq_left rfl]
    have hcancel : μ + Finsupp.single u e - Finsupp.single u e = μ := by
      ext w; by_cases hw : w = u <;> simp [hw]
    rw [hcancel]
  · rw [ite_eq_right her]
    by_cases hle : e ≤ r
    · rw [ite_eq_left hle]
      by_contra hne
      have hsupp : μ + Finsupp.single u r - Finsupp.single u e ∈ F.support :=
        mem_support_iff.mpr hne
      have hle0 := (monomial_le_degreeOf u hsupp).trans_eq hFu
      simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.single_eq_same, hμu, zero_add] at hle0
      omega
    · rw [ite_eq_right hle]

private theorem homogPartBT_C_mul_X_pow_mul_cs (ρ : K) (u : Vertex 4) (m k : ℕ)
    (F : MvPolynomial (Vertex 4) K) :
    homogPartBT k (C ρ * (X u) ^ m * F) =
      if m ≤ k then C ρ * (X u) ^ m * homogPartBT (k - m) F else 0 := by
  classical
  ext μ
  have hCpow (G : MvPolynomial (Vertex 4) K) : (C ρ * (X u) ^ m * G).coeff μ =
      if m ≤ μ u then ρ * G.coeff (μ - Finsupp.single u m) else 0 := by
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul_cs]
    split_ifs <;> simp
  by_cases hmk : m ≤ k
  · rw [ite_eq_left hmk, coeff_homogPartBT, hCpow (homogPartBT (k - m) F)]
    by_cases hdeg : μ.sum (fun _ e ↦ e) = k
    · rw [ite_eq_left hdeg, hCpow F]
      by_cases hmu : m ≤ μ u
      · rw [ite_eq_left hmu, ite_eq_left hmu, coeff_homogPartBT]
        have hsum : (μ - Finsupp.single u m).sum (fun _ e ↦ e) = k - m := by
          have hadd : μ - Finsupp.single u m + Finsupp.single u m = μ := by
            ext w; by_cases hw : w = u
            · subst hw; simp; omega
            · simp [hw]
          have hs := congrArg (fun d : Vertex 4 →₀ ℕ ↦ d.sum (fun _ e ↦ e)) hadd
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_single_index rfl, hdeg] at hs
          omega
        rw [ite_eq_left hsum]
      · rw [ite_eq_right hmu, ite_eq_right hmu]
    · rw [ite_eq_right hdeg]
      by_cases hmu : m ≤ μ u
      · rw [ite_eq_left hmu, coeff_homogPartBT]
        have hne : (μ - Finsupp.single u m).sum (fun _ e ↦ e) ≠ k - m := by
          intro hsum
          apply hdeg
          have hadd : μ - Finsupp.single u m + Finsupp.single u m = μ := by
            ext w; by_cases hw : w = u
            · subst hw; simp; omega
            · simp [hw]
          have hs := congrArg (fun d : Vertex 4 →₀ ℕ ↦ d.sum (fun _ e ↦ e)) hadd
          rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_single_index rfl, hsum] at hs
          omega
        rw [ite_eq_right hne, mul_zero]
      · rw [ite_eq_right hmu]
  · rw [ite_eq_right hmk, coeff_homogPartBT]
    change (if μ.sum (fun _ e ↦ e) = k then (C ρ * (X u) ^ m * F).coeff μ else 0) = 0
    by_cases hdeg : μ.sum (fun _ e ↦ e) = k
    · rw [ite_eq_left hdeg, hCpow F]
      have hnot : ¬ (m ≤ μ u) := by
        intro hle
        have hsingle : μ u ≤ μ.sum (fun _ e ↦ e) := by
          by_cases h0 : μ u = 0
          · omega
          · exact Finset.single_le_sum (f := fun v ↦ μ v) (fun _ _ ↦ Nat.zero_le _)
              (Finsupp.mem_support_iff.mpr h0)
        omega
      rw [ite_eq_right hnot]
    · rw [ite_eq_right hdeg]

private theorem sum_le_14_of_support {F : MvPolynomial (Vertex 4) K} {u : Vertex 4}
    (hu : u ≠ top4V) (hFu : F.degreeOf u = 0) (hFt : F.degreeOf top4V = 0)
    (hMA : ∀ v, F.degreeOf v ≤ 1) {μ : Vertex 4 →₀ ℕ} (hμ : μ ∈ F.support) :
    μ.sum (fun _ e ↦ e) ≤ 14 := by
  classical
  have hμu : μ u = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf u hμ).trans_eq hFu)
  have hμt : μ top4V = 0 := Nat.eq_zero_of_le_zero ((monomial_le_degreeOf top4V hμ).trans_eq hFt)
  have hsub : μ.support ⊆ (Finset.univ.erase u).erase top4V := by
    intro v hv
    have hv0 : μ v ≠ 0 := Finsupp.mem_support_iff.mp hv
    refine Finset.mem_erase.mpr ⟨fun h ↦ hv0 (h ▸ hμt),
      Finset.mem_erase.mpr ⟨fun h ↦ hv0 (h ▸ hμu), Finset.mem_univ v⟩⟩
  have hle1 : ∀ v ∈ μ.support, μ v ≤ 1 := fun v _ ↦ (monomial_le_degreeOf v hμ).trans (hMA v)
  calc μ.sum (fun _ e ↦ e)
      = ∑ v ∈ μ.support, μ v := rfl
    _ ≤ ∑ _v ∈ μ.support, 1 := Finset.sum_le_sum hle1
    _ = μ.support.card := by simp
    _ ≤ ((Finset.univ.erase u).erase top4V).card := Finset.card_le_card hsub
    _ = 14 := by
      have hcard16 : (Finset.univ : Finset (Vertex 4)).card = 16 := by decide
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hu, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), hcard16]

private theorem coeff_eq_zero_of_u_or_sum {F : MvPolynomial (Vertex 4) K} {u : Vertex 4}
    (hu : u ≠ top4V) (hFu : F.degreeOf u = 0) (hFt : F.degreeOf top4V = 0)
    (hMA : ∀ v, F.degreeOf v ≤ 1) {μ : Vertex 4 →₀ ℕ}
    (hbad : μ u ≠ 0 ∨ 14 < μ.sum (fun _ e ↦ e)) : F.coeff μ = 0 := by
  by_contra hne
  have hμ : μ ∈ F.support := mem_support_iff.mpr hne
  rcases hbad with h1 | h2
  · exact h1 (Nat.eq_zero_of_le_zero ((monomial_le_degreeOf u hμ).trans_eq hFu))
  · have := sum_le_14_of_support hu hFu hFt hMA hμ; omega

/-! ### 2. Core pair induction & finite-truncation factorization -/

/-- **Core codimension-1 single-coordinate factorization theorem.**
For a multiaffine pair `(P, R)` off `top4V` with `ord_U(P) ≤ ord_U(R)` satisfying the cross
identity across all pairs in `S`, if `u ≠ top4V` maps to the same 5-cube vertex on all `i ∈ S`
and `kerImgClosure S Q b` contains `{w | w top4V = 0 ∧ w u = 0}`, then either `R = C c * P` or
`P` and `R` share a common factor `F` with cofactors affine in `X u` alone. -/
private theorem exists_rel_of_codim1_single [Infinite K]
    {S : Finset (Fin 5)} {Q : MvPolynomial (Vertex 4) K}
    (b : InitialData 4 K) (hreg : ∀ m, eval (lower4 b m) (pderiv top4V Q) ≠ 0)
    (U : Vertex 4 → K) (hU : ∀ i, upLimB b (lowVal Q b) i = U)
    (hSURJ_S : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q b η i v = w v)
    (u : Vertex 4) (hu_ne_top : u ≠ top4V)
    (hu_same : ∀ i ∈ S, ∀ j ∈ S,
      (Fin.insertNth i true u : Vertex 5) = (Fin.insertNth j true u : Vertex 5))
    (hCodim1_u : ∀ w : Vertex 4 → K, w top4V = 0 → w u = 0 → w ∈ kerImgClosure S Q b)
    {P R : MvPolynomial (Vertex 4) K}
    (hP_ne : P ≠ 0) (hP_U : eval U P = 0)
    (hP_top : P.degreeOf top4V = 0) (hR_top : R.degreeOf top4V = 0)
    (hP_ma : ∀ v, P.degreeOf v ≤ 1) (hR_ma : ∀ v, R.degreeOf v ≤ 1)
    (hord : ∀ m, (∀ j < m, homogPartBT j (shiftPolyBT U P) = 0) →
      homogPartBT m (shiftPolyBT U P) ≠ 0 →
      ∀ j < m, homogPartBT j (shiftPolyBT U R) = 0)
    (hcross : ∀ η i l,
      eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i) R *
        eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) l) P =
      eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) l) R *
        eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i) P) :
    (∃ c : K, R = C c * P) ∨
    (∃ (F : MvPolynomial (Vertex 4) K) (lam ρ₀ ρ₁ : K),
      P = (1 + C lam * (X u - C (U u))) * F ∧
      R = (C ρ₀ + C (ρ₀ * lam + ρ₁) * (X u - C (U u))) * F) := by
  classical
  have hexP : ∃ m : ℕ, homogPartBT m (shiftPolyBT U P) ≠ 0 :=
    exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U hP_ne)
  set a : ℕ := Nat.find hexP
  have hLa_ne : homogPartBT a (shiftPolyBT U P) ≠ 0 := Nat.find_spec hexP
  have hPmin : ∀ m < a, homogPartBT m (shiftPolyBT U P) = 0 := fun m hm ↦ by
    by_contra hne; exact Nat.find_min hexP hm hne
  have ha_pos : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0] at hLa_ne
    exact hLa_ne (homogPart_zero_shift_eq_zero _ U hP_U)
  set L := homogPartBT a (shiftPolyBT U P) with hL
  set f : (Vertex 5 → K) → Fin 5 → Vertex 4 → PowerSeries K :=
    fun η i ↦ poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i with hf
  have hlim : ∀ η, offLim Q b η = lowVal Q b := by
    intro η; funext m; unfold offLim lowVal; rw [ite_eq_right (show ¬ offInd Q b m from hreg m)]
  have hf0 : ∀ η i v, PowerSeries.coeff 0 (f η i v) = U v := by
    intro η i v
    have h := congrFun (coeff_zero_offUpSer Q b η i) v
    simp only [hf] at h ⊢
    rw [h, hlim, hU]
  have hf1 : ∀ η i, (fun v ↦ PowerSeries.coeff 1 (f η i v)) = tauUp Q b η i := by
    intro η i; funext v; exact coeff_one_upSer Q b hreg η i v
  have hf_same_u : ∀ η, ∀ i ∈ S, ∀ j ∈ S, f η i u = f η j u := by
    intro η i hi j hj
    dsimp only [f]
    unfold poleUpSer
    rw [hu_same i hi j hj]
  -- Pick `w₁` with `w₁ top4V = 0`, `w₁ u = 1`, and `eval w₁ L ≠ 0`
  have hXu_ne : (X u : MvPolynomial (Vertex 4) K) ≠ 0 := MvPolynomial.X_ne_zero u
  obtain ⟨w₁_raw, hw₁_raw⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hXu_ne hLa_ne)
  rw [map_mul, eval_X] at hw₁_raw
  have hwu_ne : w₁_raw u ≠ 0 := (mul_ne_zero_iff.mp hw₁_raw).1
  have hLw_ne : eval w₁_raw L ≠ 0 := (mul_ne_zero_iff.mp hw₁_raw).2
  set s₀ : K := (w₁_raw u)⁻¹
  set w₁ : Vertex 4 → K := update (fun r ↦ s₀ * w₁_raw r) top4V 0
  have hw₁_top : w₁ top4V = 0 := by simp [w₁]
  have hw₁_u : w₁ u = 1 := by
    simp [w₁, update_of_ne hu_ne_top, s₀, inv_mul_cancel₀ hwu_ne]
  have hw₁_L : eval w₁ L ≠ 0 := by
    rw [show eval w₁ L = eval (fun r ↦ s₀ * w₁_raw r) L from
      (eval_homogPartBT_update_of_deg0 hP_top U (fun r ↦ s₀ * w₁_raw r) a).symm,
      hL, eval_smul_homogPartBT]
    exact mul_ne_zero (pow_ne_zero a (inv_ne_zero hwu_ne)) hLw_ne
  -- Scaling relation: any `R'` off `top4V` satisfying the cross identity on `S` and vanishing
  -- below order `a + d` has `[R']_{a + d} = C ρ * (X u)^d * L`.
  have hscale : ∀ (R' : MvPolynomial (Vertex 4) K) (d : ℕ),
      R'.degreeOf top4V = 0 →
      (∀ η, ∀ i ∈ S, ∀ j ∈ S,
        eval₂ PowerSeries.C (f η i) R' * eval₂ PowerSeries.C (f η j) P =
          eval₂ PowerSeries.C (f η j) R' * eval₂ PowerSeries.C (f η i) P) →
      (∀ m < a + d, homogPartBT m (shiftPolyBT U R') = 0) →
      ∃ ρ : K, homogPartBT (a + d) (shiftPolyBT U R') = C ρ * (X u) ^ d * L := by
    intro R' d hR'_top hR'_cross hR'_min
    set H := homogPartBT (a + d) (shiftPolyBT U R') with hH
    have hpair : ∀ i ∈ S, ∀ j ∈ S, ∀ η : Vertex 5 → K,
        eval (tauUp Q b η i) H * eval (tauUp Q b η j) L =
          eval (tauUp Q b η j) H * eval (tauUp Q b η i) L := by
      intro i hi j hj η
      have h := lowestPart_cross_pair R' P U (a + d) a hR'_min hPmin (f η i) (f η j)
        (hf0 η i) (hf0 η j) (hR'_cross η i hi j hj)
      rw [hf1, hf1] at h
      exact h
    set ρ : K := eval w₁ H / eval w₁ L
    have hmul_eq : (X u) ^ a * H = C ρ * (X u) ^ (a + d) * L := by
      refine MvPolynomial.funext fun w ↦ ?_
      simp only [map_mul, map_pow, eval_C, eval_X]
      set t : K := w u
      set w' : Vertex 4 → K := update w top4V 0
      set e : Vertex 4 → K := fun r ↦ w' r - t * w₁ r
      have he_top : e top4V = 0 := by simp [e, w', hw₁_top]
      have he_u : e u = 0 := by
        simp [e, w', update_of_ne hu_ne_top, hw₁_u, t]
      have he_mem : e ∈ kerImgClosure S Q b := hCodim1_u e he_top he_u
      have hinv := invariant_of_mem_kerImgClosure b hLa_ne
        (fun w₀ ↦ eval_homogPartBT_update_of_deg0 hR'_top U w₀ (a + d))
        (fun w₀ ↦ eval_homogPartBT_update_of_deg0 hP_top U w₀ a)
        hSURJ_S hpair he_mem (fun r ↦ t * w₁ r)
      have hsum : (fun r ↦ t * w₁ r) + e = w' := by funext r; simp [e]
      rw [hsum] at hinv
      have hHtw : eval (fun r ↦ t * w₁ r) H = t ^ (a + d) * eval w₁ H := by
        rw [hH, eval_smul_homogPartBT]
      have hLtw : eval (fun r ↦ t * w₁ r) L = t ^ a * eval w₁ L := by
        rw [hL, eval_smul_homogPartBT]
      rw [hHtw, hLtw] at hinv
      rw [eval_homogPartBT_update_of_deg0 hR'_top U w (a + d),
        eval_homogPartBT_update_of_deg0 hP_top U w a]
      change t ^ a * eval w' H = (eval w₁ H / eval w₁ L) * t ^ (a + d) * eval w' L
      field_simp [hw₁_L]
      linear_combination hinv
    refine ⟨ρ, mul_left_cancel₀ (pow_ne_zero a hXu_ne) ?_⟩
    rw [pow_add] at hmul_eq
    linear_combination hmul_eq
  -- Build `ρ : ℕ → K` by induction on `N` so `R_N` vanishes below order `a + N`
  have hiter : ∀ N : ℕ, ∃ ρ : ℕ → K,
      ∀ m < a + N,
        homogPartBT m (shiftPolyBT U
          (R - (∑ j ∈ Finset.range N, C (ρ j) * (X u - C (U u)) ^ j) * P)) = 0 := by
    intro N
    induction N with
    | zero =>
      refine ⟨fun _ ↦ 0, fun m hm ↦ ?_⟩
      simp only [Finset.range_zero, Finset.sum_empty, zero_mul, sub_zero]
      exact hord a hPmin hLa_ne m (by omega)
    | succ N ih =>
      obtain ⟨ρ, hρ⟩ := ih
      set polyN : MvPolynomial (Vertex 4) K :=
        ∑ j ∈ Finset.range N, C (ρ j) * (X u - C (U u)) ^ j
      set RN : MvPolynomial (Vertex 4) K := R - polyN * P
      have hpolyN_top : polyN.degreeOf top4V = 0 := by
        refine Nat.eq_zero_of_le_zero ((degreeOf_sum_le top4V _ _).trans (Finset.sup_le fun j _ ↦ ?_))
        refine (degreeOf_mul_le top4V _ _).trans ?_
        rw [degreeOf_C, zero_add]
        refine (degreeOf_pow_le top4V _ _).trans ?_
        have hxu0 : (X u - C (U u) : MvPolynomial (Vertex 4) K).degreeOf top4V = 0 := by
          refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le top4V _ _).trans (max_le ?_ (by rw [degreeOf_C])))
          simp [degreeOf_X, hu_ne_top, Ne.symm hu_ne_top]
        rw [hxu0, mul_zero]
      have hRN_top : RN.degreeOf top4V = 0 := by
        refine Nat.eq_zero_of_le_zero ((degreeOf_sub_le top4V _ _).trans
          (max_le (le_of_eq hR_top) ?_))
        exact (degreeOf_mul_le top4V _ _).trans (by rw [hpolyN_top, hP_top])
      have hpolyN_eq : ∀ η, ∀ i ∈ S, ∀ j ∈ S,
          eval₂ PowerSeries.C (f η i) polyN = eval₂ PowerSeries.C (f η j) polyN := by
        intro η i hi j hj
        dsimp only [polyN]
        rw [eval₂_sum, eval₂_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [eval₂_mul, eval₂_pow, eval₂_sub, eval₂_X, eval₂_C, hf_same_u η i hi j hj]
      have hRN_cross : ∀ η, ∀ i ∈ S, ∀ j ∈ S,
          eval₂ PowerSeries.C (f η i) RN * eval₂ PowerSeries.C (f η j) P =
            eval₂ PowerSeries.C (f η j) RN * eval₂ PowerSeries.C (f η i) P := by
        intro η i hi j hj
        dsimp only [RN]
        rw [eval₂_sub, eval₂_sub, eval₂_mul, eval₂_mul, hpolyN_eq η i hi j hj]
        have hc := hcross η i j
        dsimp only [f]
        linear_combination hc
      obtain ⟨cN, hcN⟩ := hscale RN N hRN_top hRN_cross hρ
      refine ⟨Function.update ρ N cN, fun m hm ↦ ?_⟩
      have hsum_eq :
          ∑ j ∈ Finset.range (N + 1), C (Function.update ρ N cN j) * (X u - C (U u)) ^ j =
            polyN + C cN * (X u - C (U u)) ^ N := by
        rw [Finset.sum_range_succ, Function.update_self]
        congr 1
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hne : j ≠ N := ne_of_lt (Finset.mem_range.mp hj)
        rw [Function.update_of_ne hne]
      have hRN1 : R - (∑ j ∈ Finset.range (N + 1),
            C (Function.update ρ N cN j) * (X u - C (U u)) ^ j) * P =
          RN - C cN * (X u - C (U u)) ^ N * P := by
        rw [hsum_eq]; dsimp only [RN]; ring
      rw [hRN1, shiftPolyBT_sub_cs, homogPartBT_sub, shiftPolyBT_mul_cs, shiftPolyBT_mul_cs,
        shiftPolyBT_C_cs, show shiftPolyBT U ((X u - C (U u)) ^ N) = (X u) ^ N by
          unfold shiftPolyBT; rw [eval₂_pow]; exact congrArg (· ^ N) (shiftPolyBT_X_sub_C_cs U u),
        homogPartBT_C_mul_X_pow_mul_cs]
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (show m < (a + N) + 1 by omega)) with hlt | rfl
      · rw [hρ m hlt, zero_sub]
        by_cases hNm : N ≤ m
        · rw [ite_eq_left hNm, hPmin (m - N) (by omega), mul_zero, neg_zero]
        · rw [ite_eq_right hNm, neg_zero]
      · rw [ite_eq_left (by omega), Nat.add_sub_cancel, hcN, hL, sub_self]
  -- Truncate at `N = 17` and read off `u`-degrees `0, 1, 2`
  obtain ⟨ρ, hρ17⟩ := hiter 17
  set P' := shiftPolyBT U P
  set R' := shiftPolyBT U R
  have hP'_ma : ∀ v, P'.degreeOf v ≤ 1 := fun v ↦ degreeOf_shiftPolyBT_le_cs U (hP_ma v)
  have hR'_ma : ∀ v, R'.degreeOf v ≤ 1 := fun v ↦ degreeOf_shiftPolyBT_le_cs U (hR_ma v)
  have hP'_top : P'.degreeOf top4V = 0 := degreeOf_shiftPolyBT_eq_zero U hP_top
  have hR'_top : R'.degreeOf top4V = 0 := degreeOf_shiftPolyBT_eq_zero U hR_top
  set P₀ := killVarBT u P'
  set P₁ := pderiv u P'
  set R₀ := killVarBT u R'
  set R₁ := pderiv u R'
  have hP'_eq : P' = P₀ + X u * P₁ := eq_killVarBT_add_X_mul_pderiv (hP'_ma u)
  have hR'_eq : R' = R₀ + X u * R₁ := eq_killVarBT_add_X_mul_pderiv (hR'_ma u)
  have hP₀u : P₀.degreeOf u = 0 := degreeOf_killVarBT_self u P'
  have hP₁u : P₁.degreeOf u = 0 := degreeOf_pderiv_self_eq_zero_bt (hP'_ma u)
  have hR₀u : R₀.degreeOf u = 0 := degreeOf_killVarBT_self u R'
  have hR₁u : R₁.degreeOf u = 0 := degreeOf_pderiv_self_eq_zero_bt (hR'_ma u)
  have hP₀t : P₀.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_killVarBT_le u top4V P').trans_eq hP'_top)
  have hP₁t : P₁.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt u top4V P').trans_eq hP'_top)
  have hR₀t : R₀.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_killVarBT_le u top4V R').trans_eq hR'_top)
  have hR₁t : R₁.degreeOf top4V = 0 :=
    Nat.eq_zero_of_le_zero ((pderiv_degreeOf_le_bt u top4V R').trans_eq hR'_top)
  have hP₀ma : ∀ v, P₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_killVarBT_le u v P').trans (hP'_ma v)
  have hP₁ma : ∀ v, P₁.degreeOf v ≤ 1 := fun v ↦ (pderiv_degreeOf_le_bt u v P').trans (hP'_ma v)
  have hR₀ma : ∀ v, R₀.degreeOf v ≤ 1 := fun v ↦ (degreeOf_killVarBT_le u v R').trans (hR'_ma v)
  have hR₁ma : ∀ v, R₁.degreeOf v ≤ 1 := fun v ↦ (pderiv_degreeOf_le_bt u v R').trans (hR'_ma v)
  set D : MvPolynomial (Vertex 4) K :=
    R' - (∑ j ∈ Finset.range 17, C (ρ j) * (X u) ^ j) * P'
  have hD_eq : D = shiftPolyBT U (R - (∑ j ∈ Finset.range 17, C (ρ j) * (X u - C (U u)) ^ j) * P) := by
    rw [shiftPolyBT_sub_cs, shiftPolyBT_mul_cs]
    have hsum_sh : shiftPolyBT U (∑ j ∈ Finset.range 17, C (ρ j) * (X u - C (U u)) ^ j) =
        ∑ j ∈ Finset.range 17, C (ρ j) * (X u) ^ j := by
      unfold shiftPolyBT
      rw [eval₂_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [eval₂_mul, eval₂_C, eval₂_pow]
      congr 1
      exact congrArg (· ^ j) (shiftPolyBT_X_sub_C_cs U u)
    rw [hsum_sh]
  have hD_coeff0 : ∀ (ν : Vertex 4 →₀ ℕ), ν.sum (fun _ e ↦ e) < a + 17 → D.coeff ν = 0 := by
    intro ν hν
    have h0 := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff ν) (hρ17 (ν.sum (fun _ e ↦ e)) hν)
    rw [coeff_homogPartBT, if_pos rfl, MvPolynomial.coeff_zero, ← hD_eq] at h0
    exact h0
  have hD_formula (μ : Vertex 4 →₀ ℕ) (hμu : μ u = 0) (r : ℕ) :
      D.coeff (μ + Finsupp.single u r) =
        (if 0 = r then R₀.coeff μ else 0) + (if 1 = r then R₁.coeff μ else 0) -
          ∑ j ∈ Finset.range 17,
            ρ j * ((if j = r then P₀.coeff μ else 0) + (if j + 1 = r then P₁.coeff μ else 0)) := by
    dsimp only [D]
    rw [MvPolynomial.coeff_sub, Finset.sum_mul, MvPolynomial.coeff_sum]
    congr 1
    · have h1 := coeff_X_pow_mul_of_deg0 hR₀u 0 hμu r
      simp only [pow_zero, one_mul] at h1
      have h2 := coeff_X_pow_mul_of_deg0 hR₁u 1 hμu r
      simp only [pow_one] at h2
      rw [hR'_eq, MvPolynomial.coeff_add, h1, h2]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hP'_eq, mul_assoc, coeff_C_mul, mul_add, MvPolynomial.coeff_add,
        show (X u) ^ j * (X u * P₁) = (X u) ^ (j + 1) * P₁ by rw [pow_succ]; ring,
        coeff_X_pow_mul_of_deg0 hP₀u j hμu r,
        coeff_X_pow_mul_of_deg0 hP₁u (j + 1) hμu r]
  have hsum_deg (μ : Vertex 4 →₀ ℕ) (r : ℕ) :
      (μ + Finsupp.single u r).sum (fun _ e ↦ e) = μ.sum (fun _ e ↦ e) + r := by
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
  have hsum_single_eq (g : ℕ → K) (c : ℕ) (hc : c < 17) :
      (∑ j ∈ Finset.range 17, if j = c then g j else 0) = g c := by
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr hc)]
  have hsum_succ_eq (g : ℕ → K) (c : ℕ) (hc1 : 1 ≤ c) (hc2 : c ≤ 17) :
      (∑ j ∈ Finset.range 17, if j + 1 = c then g j else 0) = g (c - 1) := by
    rw [Finset.sum_eq_single (c - 1)]
    · rw [if_pos (by omega)]
    · intro j _ hne; rw [if_neg (by omega)]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  -- Identity 1: `R₀ = C (ρ 0) * P₀`
  have hId0 : R₀ = C (ρ 0) * P₀ := by
    ext μ
    rw [coeff_C_mul]
    by_cases hbad : μ u ≠ 0 ∨ 14 < μ.sum (fun _ e ↦ e)
    · rw [coeff_eq_zero_of_u_or_sum hu_ne_top hR₀u hR₀t hR₀ma hbad,
        coeff_eq_zero_of_u_or_sum hu_ne_top hP₀u hP₀t hP₀ma hbad, mul_zero]
    · push Not at hbad
      have h0 := hD_coeff0 (μ + Finsupp.single u 0) (by rw [hsum_deg]; omega)
      rw [hD_formula μ hbad.1 0] at h0
      have hsimp : (∑ j ∈ Finset.range 17,
          ρ j * ((if j = 0 then P₀.coeff μ else 0) + (if j + 1 = 0 then P₁.coeff μ else 0))) =
          ρ 0 * P₀.coeff μ := by
        have hterm (j : ℕ) :
            ρ j * ((if j = 0 then P₀.coeff μ else 0) + (if j + 1 = 0 then P₁.coeff μ else 0)) =
              if j = 0 then ρ j * P₀.coeff μ else 0 := by
          by_cases hj : j = 0 <;> simp [hj]
        simp_rw [hterm]
        exact hsum_single_eq (fun j ↦ ρ j * P₀.coeff μ) 0 (by omega)
      rw [hsimp] at h0
      simp only [ite_true, one_ne_zero, ite_false, add_zero] at h0
      linear_combination h0
  -- Identity 2: `R₁ = C (ρ 0) * P₁ + C (ρ 1) * P₀`
  have hId1 : R₁ = C (ρ 0) * P₁ + C (ρ 1) * P₀ := by
    ext μ
    rw [MvPolynomial.coeff_add, coeff_C_mul, coeff_C_mul]
    by_cases hbad : μ u ≠ 0 ∨ 14 < μ.sum (fun _ e ↦ e)
    · rw [coeff_eq_zero_of_u_or_sum hu_ne_top hR₁u hR₁t hR₁ma hbad,
        coeff_eq_zero_of_u_or_sum hu_ne_top hP₁u hP₁t hP₁ma hbad,
        coeff_eq_zero_of_u_or_sum hu_ne_top hP₀u hP₀t hP₀ma hbad]
      ring
    · push Not at hbad
      have h1 := hD_coeff0 (μ + Finsupp.single u 1) (by rw [hsum_deg]; omega)
      rw [hD_formula μ hbad.1 1] at h1
      have hsimp : (∑ j ∈ Finset.range 17,
          ρ j * ((if j = 1 then P₀.coeff μ else 0) + (if j + 1 = 1 then P₁.coeff μ else 0))) =
          ρ 1 * P₀.coeff μ + ρ 0 * P₁.coeff μ := by
        have hterm (j : ℕ) :
            ρ j * ((if j = 1 then P₀.coeff μ else 0) + (if j + 1 = 1 then P₁.coeff μ else 0)) =
              (if j = 1 then ρ j * P₀.coeff μ else 0) + (if j + 1 = 1 then ρ j * P₁.coeff μ else 0) := by
          split_ifs <;> ring
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, hsum_single_eq _ 1 (by omega),
          hsum_succ_eq _ 1 (by omega) (by omega)]
      rw [hsimp] at h1
      simp only [zero_ne_one, ite_false, ite_true, zero_add] at h1
      linear_combination h1
  -- Identity 3: `C (ρ 1) * P₁ + C (ρ 2) * P₀ = 0`
  have hId2 : C (ρ 1) * P₁ + C (ρ 2) * P₀ = 0 := by
    ext μ
    rw [MvPolynomial.coeff_add, coeff_C_mul, coeff_C_mul]
    change ρ 1 * P₁.coeff μ + ρ 2 * P₀.coeff μ = 0
    by_cases hbad : μ u ≠ 0 ∨ 14 < μ.sum (fun _ e ↦ e)
    · rw [coeff_eq_zero_of_u_or_sum hu_ne_top hP₁u hP₁t hP₁ma hbad,
        coeff_eq_zero_of_u_or_sum hu_ne_top hP₀u hP₀t hP₀ma hbad]
      ring
    · push Not at hbad
      have h2 := hD_coeff0 (μ + Finsupp.single u 2) (by rw [hsum_deg]; omega)
      rw [hD_formula μ hbad.1 2] at h2
      have hsimp : (∑ j ∈ Finset.range 17,
          ρ j * ((if j = 2 then P₀.coeff μ else 0) + (if j + 1 = 2 then P₁.coeff μ else 0))) =
          ρ 2 * P₀.coeff μ + ρ 1 * P₁.coeff μ := by
        have hterm (j : ℕ) :
            ρ j * ((if j = 2 then P₀.coeff μ else 0) + (if j + 1 = 2 then P₁.coeff μ else 0)) =
              (if j = 2 then ρ j * P₀.coeff μ else 0) + (if j + 1 = 2 then ρ j * P₁.coeff μ else 0) := by
          split_ifs <;> ring
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, hsum_single_eq _ 2 (by omega),
          hsum_succ_eq _ 2 (by omega) (by omega)]
      rw [hsimp] at h2
      simp only [show (0 : ℕ) ≠ 2 by omega, show (1 : ℕ) ≠ 2 by omega, ite_false, add_zero, zero_sub,
        neg_eq_zero] at h2
      linear_combination h2
  -- Split on `ρ 1 = 0`
  by_cases hρ1 : ρ 1 = 0
  · left
    refine ⟨ρ 0, ?_⟩
    have hsh : R' = C (ρ 0) * P' := by
      rw [hR'_eq, hP'_eq, hId0, hId1, hρ1, map_zero, zero_mul, add_zero]
      ring
    have hback := congrArg (shiftPolyBT (-U)) hsh
    rw [shiftPolyBT_neg_cancel_cs, shiftPolyBT_mul_cs, shiftPolyBT_C_cs,
      shiftPolyBT_neg_cancel_cs] at hback
    exact hback
  · right
    set lam : K := -(ρ 2 / ρ 1)
    have hP₁_eq : P₁ = C lam * P₀ := by
      have h1 := congrArg (fun p ↦ C (ρ 1)⁻¹ * p) hId2
      rw [mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel₀ hρ1,
        map_one, one_mul, mul_zero] at h1
      have hlam : -(C ((ρ 1)⁻¹ * ρ 2) : MvPolynomial (Vertex 4) K) = C lam := by
        rw [← map_neg]; congr 1; simp only [lam]; ring
      rw [← hlam]
      linear_combination h1
    have hP'_fac : P' = (1 + C lam * X u) * P₀ := by
      rw [hP'_eq, hP₁_eq]; ring
    have hR'_fac : R' = (C (ρ 0) + C (ρ 0 * lam + ρ 1) * X u) * P₀ := by
      rw [hR'_eq, hId0, hId1, hP₁_eq, map_add, map_mul]; ring
    refine ⟨shiftPolyBT (-U) P₀, lam, ρ 0, ρ 1, ?_, ?_⟩
    · have hback := congrArg (shiftPolyBT (-U)) hP'_fac
      rw [shiftPolyBT_neg_cancel_cs, shiftPolyBT_mul_cs, shiftPolyBT_add_cs,
        show shiftPolyBT (-U) (1 : MvPolynomial (Vertex 4) K) = 1 by unfold shiftPolyBT; simp,
        shiftPolyBT_mul_cs, shiftPolyBT_C_cs, shiftPolyBT_neg_X_cs] at hback
      exact hback
    · have hback := congrArg (shiftPolyBT (-U)) hR'_fac
      rw [shiftPolyBT_neg_cancel_cs, shiftPolyBT_mul_cs, shiftPolyBT_add_cs,
        shiftPolyBT_C_cs, shiftPolyBT_mul_cs, shiftPolyBT_C_cs, shiftPolyBT_neg_X_cs] at hback
      exact hback

/-! ### 3. Main exclusion theorem for `AllDegCandidate` and `lagW3 0` / `lagW3 3` corollaries -/

private theorem pderiv_top_ne_zero_cs {Q : MvPolynomial (Vertex 4) K} (hC : AllDegCandidate Q) :
    pderiv top4V Q ≠ 0 := by
  intro h0
  have hmem : top4V ∈ Q.vars := hC.fullSupport top4V
  rw [MvPolynomial.mem_vars_iff_mem_support] at hmem
  obtain ⟨m, hm_supp, hm_pos⟩ := hmem
  have hm1 : m top4V = 1 :=
    le_antisymm ((MvPolynomial.monomial_le_degreeOf top4V hm_supp).trans (hC.multiAffine top4V))
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm_pos))
  have hcoeff : (pderiv top4V Q).coeff (m - Finsupp.single top4V 1) = Q.coeff m := by
    rw [MvPolynomial.coeff_pderiv]
    have hadd : m - Finsupp.single top4V 1 + Finsupp.single top4V 1 = m := by
      ext v; by_cases hv : v = top4V
      · subst hv; simp [hm1]
      · simp [hv]
    rw [hadd]; simp [hm1]
  rw [h0] at hcoeff
  simp only [AddMonoidAlgebra.coeff_zero] at hcoeff
  exact (MvPolynomial.mem_support_iff.mp hm_supp) hcoeff.symm

private theorem false_of_factor_in_u_top {Q F gA gB : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q) {u : Vertex 4} (hu_ne_top : u ≠ top4V)
    (hA_eq : pderiv top4V Q = gA * F) (hB_eq : killVarBT top4V Q = gB * F)
    (hg_deg : ∀ v : Vertex 4, v ≠ u → gA.degreeOf v = 0 ∧ gB.degreeOf v = 0) : False := by
  have hA_ne : pderiv top4V Q ≠ 0 := pderiv_top_ne_zero_cs hC
  have hgA_ne : gA ≠ 0 := fun h0 ↦ hA_ne (by rw [hA_eq, h0, zero_mul])
  set G : MvPolynomial (Vertex 4) K := gB + X top4V * gA
  have hQ_eq : Q = G * F := by
    calc Q = killVarBT top4V Q + X top4V * pderiv top4V Q :=
          eq_killVarBT_add_X_mul_pderiv (hC.multiAffine top4V)
      _ = gB * F + X top4V * (gA * F) := by rw [hA_eq, hB_eq]
      _ = G * F := by dsimp only [G]; ring
  have hG_not_unit : ¬ IsUnit G := by
    intro hG_u
    obtain ⟨c, -, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hG_u
    have hpdG : pderiv top4V G = 0 := by rw [hc, pderiv_C]
    have hgA_top : pderiv top4V gA = 0 :=
      pderiv_eq_zero_of_notMem_vars (fun hm ↦
        (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hm) (hg_deg top4V (Ne.symm hu_ne_top)).1)
    have hgB_top : pderiv top4V gB = 0 :=
      pderiv_eq_zero_of_notMem_vars (fun hm ↦
        (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp hm) (hg_deg top4V (Ne.symm hu_ne_top)).2)
    have hpdG' : pderiv top4V G = gA := by
      dsimp only [G]
      rw [map_add, hgB_top, zero_add, Derivation.leibniz, pderiv_X, Pi.single_eq_same,
        hgA_top, smul_zero, zero_add, smul_eq_mul, mul_one]
    exact hgA_ne (hpdG'.symm.trans hpdG)
  rcases hC.irreducible.isUnit_or_isUnit hQ_eq with hGu | hFu
  · exact hG_not_unit hGu
  · obtain ⟨c, -, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hFu
    set w₀ : Vertex 4 := if u = bot4V then singV 0 else bot4V
    have hw₀_top : w₀ ≠ top4V := by
      dsimp only [w₀]; split_ifs <;> decide
    have hw₀_u : w₀ ≠ u := by
      dsimp only [w₀]
      by_cases hu : u = bot4V
      · subst hu; simp only [ite_true]; decide
      · simp only [hu, ite_false]; exact Ne.symm hu
    have hG_deg0 : G.degreeOf w₀ = 0 := by
      dsimp only [G]
      refine Nat.eq_zero_of_le_zero ((degreeOf_add_le w₀ _ _).trans
        (max_le (le_of_eq (hg_deg w₀ hw₀_u).2) ?_))
      refine (degreeOf_mul_le w₀ _ _).trans ?_
      simp [degreeOf_X, hw₀_top, Ne.symm hw₀_top, (hg_deg w₀ hw₀_u).1]
    have hQ_deg0 : Q.degreeOf w₀ = 0 := by
      rw [hQ_eq, hc]
      exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le w₀ _ _).trans
        (by rw [hG_deg0, degreeOf_C]))
    exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp (hC.fullSupport w₀)) hQ_deg0

/-- **Theorem S2Z-Closure (codimension-1 `E_∞(S)` with single-coordinate normal `v = e_u` shared
across `S`) for an `AllDegCandidate`.** Works over any infinite field `K` (no `[CharZero K]`
needed). -/
theorem false_of_kerImgClosure_codim1_single [Infinite K]
    {S : Finset (Fin 5)} {Q : MvPolynomial (Vertex 4) K} (hC : AllDegCandidate Q)
    (b : InitialData 4 K) (hreg : ∀ m, eval (lower4 b m) (pderiv top4V Q) ≠ 0)
    (U : Vertex 4 → K) (hU : ∀ i, upLimB b (lowVal Q b) i = U)
    (hA : eval U (pderiv top4V Q) = 0) (hB : eval U (killVarBT top4V Q) = 0)
    (hSURJ_S : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q b η i v = w v)
    (u : Vertex 4) (hu_ne_top : u ≠ top4V)
    (hu_same : ∀ i ∈ S, ∀ j ∈ S,
      (Fin.insertNth i true u : Vertex 5) = (Fin.insertNth j true u : Vertex 5))
    (hCodim1_u : ∀ w : Vertex 4 → K, w top4V = 0 → w u = 0 → w ∈ kerImgClosure S Q b) :
    False := by
  classical
  have hMA := hC.multiAffine
  have hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0 := fun i l ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hC.consistent i l
  set A := pderiv top4V Q
  set B := killVarBT top4V Q
  have hA_ne : A ≠ 0 := pderiv_top_ne_zero_cs hC
  by_cases hB0 : B = 0
  · refine false_of_topAt_eq_zero hC 0 ?_
    unfold topAt
    simp only [map_zero, zero_mul, add_zero]
    exact hB0
  have hA_top : A.degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
  have hB_top : B.degreeOf top4V = 0 := degreeOf_killVarBT_self top4V Q
  have hA_ma : ∀ v, A.degreeOf v ≤ 1 := fun v ↦ (pderiv_degreeOf_le_bt top4V v Q).trans (hMA v)
  have hB_ma : ∀ v, B.degreeOf v ≤ 1 := fun v ↦ (degreeOf_killVarBT_le top4V v Q).trans (hMA v)
  have hser : ∀ η i l,
      eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i) B *
        eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) l) A =
      eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) l) B *
        eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i) A :=
    fun η i l ↦ off_series_cross hMA hcross b (fun m hm ↦ absurd hm (hreg m)) η
      (fun m hm ↦ absurd hm (hreg m)) i l
  have hexA := exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U hA_ne)
  have hexB := exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U hB0)
  set aA := Nat.find hexA
  set aB := Nat.find hexB
  have hAmin : ∀ m < aA, homogPartBT m (shiftPolyBT U A) = 0 := fun m hm ↦ by
    by_contra hne; exact Nat.find_min hexA hm hne
  have hBmin : ∀ m < aB, homogPartBT m (shiftPolyBT U B) = 0 := fun m hm ↦ by
    by_contra hne; exact Nat.find_min hexB hm hne
  have hlin_deg (c₀ c₁ : K) (v : Vertex 4) (hv : v ≠ u) :
      (C c₀ + C c₁ * (X u - C (U u)) : MvPolynomial (Vertex 4) K).degreeOf v = 0 := by
    refine Nat.eq_zero_of_le_zero ((degreeOf_add_le v _ _).trans (max_le (by rw [degreeOf_C]) ?_))
    refine (degreeOf_mul_le v _ _).trans ?_
    rw [degreeOf_C, zero_add]
    refine (degreeOf_sub_le v _ _).trans (max_le ?_ (by rw [degreeOf_C]))
    simp [degreeOf_X, hv, Ne.symm hv]
  rcases le_total aA aB with hAB | hBA
  · have hord : ∀ m, (∀ j < m, homogPartBT j (shiftPolyBT U A) = 0) →
        homogPartBT m (shiftPolyBT U A) ≠ 0 →
        ∀ j < m, homogPartBT j (shiftPolyBT U B) = 0 := by
      intro m hlt hne j hj
      have hm_eq : m = aA := by
        rcases lt_trichotomy m aA with h1 | h2 | h3
        · exact absurd (hAmin m h1) hne
        · exact h2
        · exact absurd (hlt aA h3) (Nat.find_spec hexA)
      exact hBmin j (by omega)
    rcases exists_rel_of_codim1_single b hreg U hU hSURJ_S u hu_ne_top hu_same hCodim1_u
        hA_ne hA hA_top hB_top hA_ma hB_ma hord hser with
      ⟨c, hc⟩ | ⟨F, lam, ρ₀, ρ₁, hAF, hBF⟩
    · refine false_of_topAt_eq_zero hC (-c) ?_
      change B + C (-c) * A = 0
      rw [hc, map_neg]; ring
    · exact false_of_factor_in_u_top hC hu_ne_top hAF hBF fun v hv ↦
        ⟨by simpa using hlin_deg 1 lam v hv, hlin_deg ρ₀ (ρ₀ * lam + ρ₁) v hv⟩
  · have hord : ∀ m, (∀ j < m, homogPartBT j (shiftPolyBT U B) = 0) →
        homogPartBT m (shiftPolyBT U B) ≠ 0 →
        ∀ j < m, homogPartBT j (shiftPolyBT U A) = 0 := by
      intro m hlt hne j hj
      have hm_eq : m = aB := by
        rcases lt_trichotomy m aB with h1 | h2 | h3
        · exact absurd (hBmin m h1) hne
        · exact h2
        · exact absurd (hlt aB h3) (Nat.find_spec hexB)
      exact hAmin j (by omega)
    have hser_swap : ∀ η i l,
        eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i) A *
          eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) l) B =
        eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) l) A *
          eval₂ PowerSeries.C (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i) B :=
      fun η i l ↦ by linear_combination -(hser η i l)
    rcases exists_rel_of_codim1_single b hreg U hU hSURJ_S u hu_ne_top hu_same hCodim1_u
        hB0 hB hB_top hA_top hB_ma hA_ma hord hser_swap with
      ⟨c, hc⟩ | ⟨F, lam, ρ₀, ρ₁, hBF, hAF⟩
    · have hc_ne : c ≠ 0 := fun h0 ↦ hA_ne (by rw [hc, h0, map_zero, zero_mul])
      refine false_of_topAt_eq_zero hC (-c⁻¹) ?_
      change B + C (-c⁻¹) * A = 0
      rw [hc, ← mul_assoc, ← map_mul, neg_mul, inv_mul_cancel₀ hc_ne, map_neg, map_one]
      ring
    · exact false_of_factor_in_u_top hC hu_ne_top hAF hBF fun v hv ↦
        ⟨hlin_deg ρ₀ (ρ₀ * lam + ρ₁) v hv, by simpa using hlin_deg 1 lam v hv⟩

theorem insertNth_lagW3_zero_same {S : Finset (Fin 5)} (h0 : (0 : Fin 5) ∉ S) :
    ∀ i ∈ S, ∀ j ∈ S,
      (Fin.insertNth i true (lagW3 0) : Vertex 5) = (Fin.insertNth j true (lagW3 0) : Vertex 5) := by
  intro i hi j hj
  have hi0 : i ≠ 0 := fun h ↦ h0 (h ▸ hi)
  have hj0 : j ≠ 0 := fun h ↦ h0 (h ▸ hj)
  exact (by decide : ∀ i j : Fin 5, i ≠ 0 → j ≠ 0 →
    (Fin.insertNth i true (lagW3 0) : Vertex 5) = (Fin.insertNth j true (lagW3 0) : Vertex 5)) i j hi0 hj0

theorem insertNth_lagW3_three_same {S : Finset (Fin 5)} (h4 : (4 : Fin 5) ∉ S) :
    ∀ i ∈ S, ∀ j ∈ S,
      (Fin.insertNth i true (lagW3 3) : Vertex 5) = (Fin.insertNth j true (lagW3 3) : Vertex 5) := by
  intro i hi j hj
  have hi4 : i ≠ 4 := fun h ↦ h4 (h ▸ hi)
  have hj4 : j ≠ 4 := fun h ↦ h4 (h ▸ hj)
  exact (by decide : ∀ i j : Fin 5, i ≠ 4 → j ≠ 4 →
    (Fin.insertNth i true (lagW3 3) : Vertex 5) = (Fin.insertNth j true (lagW3 3) : Vertex 5)) i j hi4 hj4

/-- Corollary: `v = e_{lagW3 0}` (`e_{123}`) is impossible whenever `0 ∉ S`. -/
theorem false_of_kerImgClosure_codim1_lagW3_zero [Infinite K]
    {S : Finset (Fin 5)} {Q : MvPolynomial (Vertex 4) K} (hC : AllDegCandidate Q)
    (b : InitialData 4 K) (hreg : ∀ m, eval (lower4 b m) (pderiv top4V Q) ≠ 0)
    (U : Vertex 4 → K) (hU : ∀ i, upLimB b (lowVal Q b) i = U)
    (hA : eval U (pderiv top4V Q) = 0) (hB : eval U (killVarBT top4V Q) = 0)
    (hSURJ_S : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q b η i v = w v)
    (h0 : (0 : Fin 5) ∉ S)
    (hCodim1 : ∀ w : Vertex 4 → K, w top4V = 0 → w (lagW3 0) = 0 → w ∈ kerImgClosure S Q b) :
    False :=
  false_of_kerImgClosure_codim1_single hC b hreg U hU hA hB hSURJ_S (lagW3 0) (by decide)
    (insertNth_lagW3_zero_same h0) hCodim1

/-- Corollary: `v = e_{lagW3 3}` (`e_{012}`) is impossible whenever `4 ∉ S`. -/
theorem false_of_kerImgClosure_codim1_lagW3_three [Infinite K]
    {S : Finset (Fin 5)} {Q : MvPolynomial (Vertex 4) K} (hC : AllDegCandidate Q)
    (b : InitialData 4 K) (hreg : ∀ m, eval (lower4 b m) (pderiv top4V Q) ≠ 0)
    (U : Vertex 4 → K) (hU : ∀ i, upLimB b (lowVal Q b) i = U)
    (hA : eval U (pderiv top4V Q) = 0) (hB : eval U (killVarBT top4V Q) = 0)
    (hSURJ_S : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q b η i v = w v)
    (h4 : (4 : Fin 5) ∉ S)
    (hCodim1 : ∀ w : Vertex 4 → K, w top4V = 0 → w (lagW3 3) = 0 → w ∈ kerImgClosure S Q b) :
    False :=
  false_of_kerImgClosure_codim1_single hC b hreg U hU hA hB hSURJ_S (lagW3 3) (by decide)
    (insertNth_lagW3_three_same h4) hCodim1

/-! ### 4. Strengthened `S2ZClosureBlockedStrong` & strictly narrower S2 residuals -/

/-- **Strengthened S2Z-Closure obstruction:** `S2ZClosureBlocked Q` together with the exclusion of
every codimension-1 single-coordinate hyperplane `{w | w top4V = 0 ∧ w u = 0}` where `u ≠ top4V`
maps to the same 5-cube vertex across `S` (eliminating `v = e_{lagW3 0}` for `0 ∉ S` and
`v = e_{lagW3 3}` for `4 ∉ S`). -/
def S2ZClosureBlockedStrong (Q : MvPolynomial (Vertex 4) K) : Prop :=
  S2ZClosureBlocked Q ∧
  ∀ x₀ x₁ x₂ x₃ : K,
    eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0 →
    eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0 →
    ∀ S : Finset (Fin 5),
      (∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
        ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v) →
      ¬ ∃ u : Vertex 4, u ≠ top4V ∧
        (∀ i ∈ S, ∀ j ∈ S,
          (Fin.insertNth i true u : Vertex 5) = (Fin.insertNth j true u : Vertex 5)) ∧
        ∀ w : Vertex 4 → K, w top4V = 0 → w u = 0 →
          w ∈ kerImgClosure S Q (layB x₀ x₁ x₂ x₃)

theorem s2ZClosureBlocked_of_strong {Q : MvPolynomial (Vertex 4) K}
    (h : S2ZClosureBlockedStrong Q) : S2ZClosureBlocked Q :=
  h.1

private theorem lower4_top_cs (σ : InitialData 4 K) (j : Fin 5) : lower4 σ j top4V = 0 := by
  have hw4 : Cube.weight (Fin.insertNth j false top4V : Vertex 5) = 4 := by revert j; decide
  simp [lower4, ext0, hw4]

private theorem lower4_layB_cs (x₀ x₁ x₂ x₃ : K) (m : Fin 5) :
    lower4 (layB x₀ x₁ x₂ x₃) m = topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 := by
  funext v
  by_cases hv : v = top4V
  · subst hv; rw [lower4_top_cs, topProfile_top4V]
  · rw [layB, lower4_w3PerturbInit_of_ne_top _ _ _ _ _ _ m hv]; simp

private theorem eval_layer_A_cs {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (a b c t : K) : eval (topProfile a b c (fun _ ↦ t) 0) (pderiv top4V Q) =
      eval ![a, b, c, t] (allDegA Q) := by
  rw [← eval_topA]; exact (eval_diag_topA_topB_eq_allDeg hMA a b c t).1

private theorem eval_layer_B_cs {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (a b c t : K) : eval (topProfile a b c (fun _ ↦ t) 0) (killVarBT top4V Q) =
      eval ![a, b, c, t] (allDegB Q) := by
  rw [eval_killVarBT, topProfile_update_top4V, ← eval_topB]
  exact (eval_diag_topA_topB_eq_allDeg hMA a b c t).2

private theorem eval_allDegA_cs (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegA Q) =
      eval ![x₁, x₂, t] (allDegAlpha Q) * x₀ + eval ![x₁, x₂, t] (allDegGamma Q) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]; rfl

private theorem eval_allDegB_cs (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegB Q) =
      eval ![x₁, x₂, t] (allDegBeta Q) * x₀ + eval ![x₁, x₂, t] (allDegDelta Q) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegB, map_add, map_mul, eval_rename, eval_X, hs]; rfl

private theorem wt_ins_true_cs (k : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth k true v : Vertex 5) = Cube.weight v + 1 := by
  revert k v; decide

private theorem upLimB_layB_cs (x₀ x₁ x₂ x₃ φ : K) (i : Fin 5) :
    upLimB (layB x₀ x₁ x₂ x₃) (fun _ ↦ φ) i = topProfile x₁ x₂ x₃ (fun _ ↦ φ) 0 := by
  funext v
  have hw := wt_ins_true_cs i v
  have hle := Cube.CountingCompletion.weight_le v
  unfold upLimB topProfile
  rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 ∨
      Cube.weight v = 4 by omega) with h | h | h | h | h
  · rw [dite_eq_left (by omega)]; simp [layB, w3PerturbInit, hw, h]
  · rw [dite_eq_left (by omega)]; simp [layB, w3PerturbInit, hw, h]
  · rw [dite_eq_left (by omega)]; simp [layB, w3PerturbInit, hw, h]
  · rw [dite_eq_right (by omega), ite_eq_left (by omega)]; simp [h]
  · rw [dite_eq_right (by omega), ite_eq_right (by omega)]; simp [h]

private theorem s2_layered_setup_cs {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q)
    (hΔ : allDegDisc Q = 0) (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0)
    {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0) :
    (∀ m, eval (lower4 (layB x₀ x₁ x₂ x₃) m) (pderiv top4V Q) ≠ 0) ∧
    (∀ i, upLimB (layB x₀ x₁ x₂ x₃) (lowVal Q (layB x₀ x₁ x₂ x₃)) i = layU Q x₀ x₁ x₂ x₃) ∧
    eval (layU Q x₀ x₁ x₂ x₃) (pderiv top4V Q) = 0 ∧
    eval (layU Q x₀ x₁ x₂ x₃) (killVarBT top4V Q) = 0 := by
  have hMA := hC.multiAffine
  set x : Fin 4 → K := ![x₀, x₁, x₂, x₃]
  set φ := x4Val Q x
  have hreg : ∀ m, eval (lower4 (layB x₀ x₁ x₂ x₃) m) (pderiv top4V Q) ≠ 0 := by
    intro m; rw [lower4_layB_cs, eval_layer_A_cs hMA]; exact hN
  have hlow : lowVal Q (layB x₀ x₁ x₂ x₃) = fun _ ↦ φ := by
    funext m
    unfold lowVal
    rw [lower4_layB_cs, eval_layer_A_cs hMA, eval_layer_B_cs hMA]
    have hN' := hN
    rw [eval_allDegA_cs] at hN' ⊢
    rw [eval_allDegB_cs]
    have hd : eval ![x₁, x₂, x₃] (allDegDisc Q) = 0 := by rw [hΔ, map_zero]
    simp only [allDegDisc, map_sub, map_mul] at hd
    show _ = -eval ![x₁, x₂, x₃] (allDegBeta Q) / eval ![x₁, x₂, x₃] (allDegAlpha Q)
    rw [div_eq_div_iff hN' hα]
    linear_combination (-1 : K) * hd
  have hU : ∀ i, upLimB (layB x₀ x₁ x₂ x₃) (lowVal Q (layB x₀ x₁ x₂ x₃)) i =
      layU Q x₀ x₁ x₂ x₃ := by
    intro i; rw [hlow, upLimB_layB_cs]; rfl
  have hmid : midTriple x = ![x₁, x₂, x₃] := by
    funext i; fin_cases i <;> rfl
  have hshift : shift4Val Q x = ![x₁, x₂, x₃, φ] := rfl
  have hαm : eval (midTriple x) (allDegAlpha Q) ≠ 0 := by rw [hmid]; exact hα
  have hAU : eval (layU Q x₀ x₁ x₂ x₃) (pderiv top4V Q) = 0 := by
    have h := eval_clearedA1 Q x hαm
    rw [hA1, map_zero, hshift] at h
    unfold layU
    rw [eval_layer_A_cs hMA]
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hαm)
  have hBU : eval (layU Q x₀ x₁ x₂ x₃) (killVarBT top4V Q) = 0 := by
    have h := eval_clearedB1 Q x hαm
    rw [hB1, map_zero, hshift] at h
    unfold layU
    rw [eval_layer_B_cs hMA]
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hαm)
  exact ⟨hreg, hU, hAU, hBU⟩

/-- **Strengthened S2Z-Closure obstruction for every S2 candidate.** -/
theorem s2ZClosureBlockedStrong_of_S2 [Infinite K] [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q)
    (hΔ : allDegDisc Q = 0) (hA1 : clearedA1 Q = 0) (hB1 : clearedB1 Q = 0) :
    S2ZClosureBlockedStrong Q := by
  refine ⟨s2ZClosureBlocked_of_S2 hC hΔ hA1 hB1, ?_⟩
  intro x₀ x₁ x₂ x₃ hα hN S hSURJ ⟨u, hu_ne, hu_same, hCodim1⟩
  obtain ⟨hreg, hU, hAU, hBU⟩ := s2_layered_setup_cs hC hΔ hA1 hB1 hα hN
  exact false_of_kerImgClosure_codim1_single hC (layB x₀ x₁ x₂ x₃) hreg (layU Q x₀ x₁ x₂ x₃)
    hU hAU hBU hSURJ u hu_ne hu_same hCodim1

/-- **Strictly narrower S2 residual (G):** `HypWorldIIS2FifthSingNarrow` upgraded to
`S2ZClosureBlockedStrong Q`. -/
def HypWorldIIS2FifthSingStrong (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 →
    (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ v₂ : Vertex 4, Cube.weight v₂ = 2 →
      layeredGradA Q x₀ x₁ x₂ x₃ bot4V * layeredGradB Q x₀ x₁ x₂ x₃ v₂ -
        layeredGradB Q x₀ x₁ x₂ x₃ bot4V * layeredGradA Q x₀ x₁ x₂ x₃ v₂ = 0) →
    S2ZClosureBlockedStrong Q →
    False

/-- **Strictly narrower S2 residual (A), proportional-bottom stratum:**
`HypWorldIIS2FifthFlatPropBotNarrow` upgraded to `S2ZClosureBlockedStrong Q`. -/
def HypWorldIIS2FifthFlatPropBotStrong (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    clearedAlpha1 Q = 0 → clearedA1 Q = 0 → clearedB1 Q = 0 →
    (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ n : Fin 4,
      layeredGradA Q x₀ x₁ x₂ x₃ (lagW3 n) = 0 ∧ layeredGradB Q x₀ x₁ x₂ x₃ (lagW3 n) = 0) →
    (∀ x₀ x₁ x₂ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ y w : Fin 4 → K,
      eval y (topB Q x₀ x₁ x₂) * eval w (topA Q x₀ x₁ x₂) =
        eval w (topB Q x₀ x₁ x₂) * eval y (topA Q x₀ x₁ x₂)) →
    (∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → ∀ y : Fin 4 → K,
      eval ![x₁, x₂, x₃] (allDegBeta Q) * eval y (topA Q x₀ x₁ x₂) =
        eval ![x₁, x₂, x₃] (allDegAlpha Q) * eval y (topB Q x₀ x₁ x₂)) →
    S2ZClosureBlockedStrong Q →
    False

theorem hypWorldIIS2FifthSingNarrow_of_strong [IsAlgClosed K] [CharZero K]
    (h : HypWorldIIS2FifthSingStrong K) : HypWorldIIS2FifthSingNarrow K := by
  intro Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hSing _
  exact h Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hSing
    (s2ZClosureBlockedStrong_of_S2 (allDegCandidate_of_isBHCCPoly hQ).1 hΔ hA1 hB1)

theorem hypWorldIIS2FifthFlatPropBotNarrow_of_strong [IsAlgClosed K] [CharZero K]
    (h : HypWorldIIS2FifthFlatPropBotStrong K) : HypWorldIIS2FifthFlatPropBotNarrow K := by
  intro Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hflat hprop hbot _
  exact h Q hQ hα hΔ hW0 hW0R hα1 hA1 hB1 hflat hprop hbot
    (s2ZClosureBlockedStrong_of_S2 (allDegCandidate_of_isBHCCPoly hQ).1 hΔ hA1 hB1)

theorem hypWorldIIS2FifthSing_of_strong [IsAlgClosed K] [CharZero K]
    (h : HypWorldIIS2FifthSingStrong K) : HypWorldIIS2FifthSing K :=
  hypWorldIIS2FifthSing_of_narrow (hypWorldIIS2FifthSingNarrow_of_strong h)

theorem hypWorldIIS2FifthFlatPropBot_of_strong [IsAlgClosed K] [CharZero K]
    (h : HypWorldIIS2FifthFlatPropBotStrong K) : HypWorldIIS2FifthFlatPropBot K :=
  hypWorldIIS2FifthFlatPropBot_of_narrow (hypWorldIIS2FifthFlatPropBotNarrow_of_strong h)

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
