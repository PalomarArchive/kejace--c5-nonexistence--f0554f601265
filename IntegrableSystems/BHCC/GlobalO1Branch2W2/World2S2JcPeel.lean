module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSameLift

/-!
# World II, Subcase S2, `Q ∈ J_c`: General Triangular Multiaffine Peeling Engine (`World2S2JcPeel`)

Provides a 100% elementary, pure-algebra sequential peeling theorem over ANY infinite field `K`
(no `[CharZero K]`, no analytic implicit function theorem, no Jacobians):

1. **`upLimB_topAt_cross_eq`**: at any 5-cube initial data `b` with all five lower faces regular,
   `eval (upLimB b (lowVal P b) i) (topAt c P) * eval (upLimB b (lowVal P b) j) (pderiv top4V P) =`
   `eval (upLimB b (lowVal P b) j) (topAt c P) * eval (upLimB b (lowVal P b) i) (pderiv top4V P)`.
2. **`eval_update_eq_zero_of_two_vals`**: a multiaffine polynomial vanishing at two distinct values
   of coordinate `q` vanishes for ALL values of coordinate `q`.
3. **`exists_two_mobius_vals_avoiding`**: if `A, B` have degree `≤ 1` in `v` and
   `eval x (pderiv v B * A - B * pderiv v A) ≠ 0`, then avoiding any finite set `bad : Finset K`,
   there exist `t₁, t₂ ∉ bad` with `eval (update x v t₁) A ≠ 0`, `eval (update x v t₂) A ≠ 0`, and
   `-eval (update x v t₁) B / eval (update x v t₁) A ≠ -eval (update x v t₂) B / eval (update x v t₂) A`.
4. **`mobiusDisc_ne_zero_of_allDegCandidate`**: for every `AllDegCandidate P` and every `v ≠ top4V`,
   `mobiusDisc P v := pderiv v (killVarBT top4V P) * pderiv top4V P - killVarBT top4V P * pderiv v (pderiv top4V P) ≠ 0`.
5. **`peel_four_lower_faces`**: given any face `k_hit : Fin 5`, any zeroed set `Z : Finset (InitialVertex 4)`
   disjoint from `U_{k_hit}`, and any triangular 4-tuple `(m_r, S_r)_{r < 4}` outside `U_{k_hit} ∪ Z`
   where `S_r` enters `L_{m_r}` and misses `L_{m_s}` for `s > r`, if `F` (multiaffine, `top4V`-free)
   vanishes on `upLimB b (lowVal P b) k_hit` for all regular `b` zero on `Z` and each `mobiusDisc P`
   is nonzero on `{b|_Z = 0}` at `L_{m_r}`, then **`F = 0` identically**!
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

variable {K : Type*} [Field K]

/-! ### 1. Pointwise Cross Identity on `upLimB` -/

/-- At any initial data `b` with all five lower faces regular, `upLimB b (lowVal P b)` satisfies
the `topAt c P` cross identity across any two upper faces `i, j : Fin 5`. -/
theorem upLimB_topAt_cross_eq [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn P) i l = 0)
    (b : InitialData 4 K) (hreg : ∀ m : Fin 5, eval (lower4 b m) (pderiv top4V P) ≠ 0)
    (c : K) (i j : Fin 5) :
    eval (upLimB b (lowVal P b) i) (topAt c P) * eval (upLimB b (lowVal P b) j) (pderiv top4V P) =
      eval (upLimB b (lowVal P b) j) (topAt c P) * eval (upLimB b (lowVal P b) i) (pderiv top4V P) := by
  let η0 : Vertex 5 → K := 0
  have hser := off_series_cross hMA hcross b (fun m hm ↦ absurd hm (hreg m)) η0
    (fun m hm ↦ absurd hm (hreg m)) i j
  have h0 := congrArg (PowerSeries.coeff 0) hser
  have hlim : offLim P b η0 = lowVal P b := by
    funext m; unfold offLim lowVal
    rw [ite_eq_right (show ¬ offInd P b m from hreg m)]
  have hmul0 (f g : PowerSeries K) :
      PowerSeries.coeff 0 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 0 g := by
    simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul]
  have hcoeff0 (F : MvPolynomial (Vertex 4) K) (k : Fin 5) :
      PowerSeries.coeff 0 (eval₂ PowerSeries.C (poleUpSer (offPath b η0) (offQA P b η0)
        (offQB P b η0) k) F) = eval (upLimB b (lowVal P b) k) F := by
    induction F using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
    | mul_X p v ih =>
      simp only [eval₂_mul, eval₂_X, hmul0, map_mul, eval_X, ih]
      congr 1
      have := congrFun (coeff_zero_offUpSer P b η0 k) v
      rwa [hlim] at this
  simp only [hmul0, hcoeff0] at h0
  unfold topAt
  simp only [map_add, map_mul, eval_C]
  linear_combination h0

/-! ### 2. Two-Value Multiaffine Vanishing & Möbius Discriminant -/

/-- A polynomial of degree `≤ 1` in `q` that vanishes at two distinct values `y₁ ≠ y₂` of `q`
vanishes for ALL values `y : K` of `q`! -/
theorem eval_update_eq_zero_of_two_vals {F : MvPolynomial (Vertex 4) K} {q : Vertex 4}
    (hdeg : F.degreeOf q ≤ 1) (w : Vertex 4 → K) {y₁ y₂ : K} (hne : y₁ ≠ y₂)
    (h1 : eval (update w q y₁) F = 0) (h2 : eval (update w q y₂) F = 0) :
    ∀ y : K, eval (update w q y) F = 0 := by
  have he1 := eval_update_of_degreeOf_le_one hdeg w y₁
  have he2 := eval_update_of_degreeOf_le_one hdeg w y₂
  rw [h1] at he1
  rw [h2] at he2
  have hsub : (y₁ - y₂) * eval w (pderiv q F) = 0 := by linear_combination he2 - he1
  have hpd0 : eval w (pderiv q F) = 0 := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)
  have h0 : eval (update w q 0) F = 0 := by rw [hpd0, mul_zero, zero_add] at he1; exact he1.symm
  intro y
  rw [eval_update_of_degreeOf_le_one hdeg w y, hpd0, h0, mul_zero, add_zero]

/-- The Möbius discriminant `∂_v B · A - B · ∂_v A` measuring dependence of `-B / A` on coordinate `v`. -/
def mobiusDisc (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) : MvPolynomial (Vertex 4) K :=
  pderiv v (killVarBT top4V P) * pderiv top4V P -
    killVarBT top4V P * pderiv v (pderiv top4V P)

/-- If `A, B` have degree `≤ 1` in `v` and `eval x (pderiv v B * A - B * pderiv v A) ≠ 0`, then
avoiding any finite set `bad : Finset K`, there exist `t₁, t₂ ∉ bad` where `A` is nonzero and the
Möbius values `-B/A` are distinct! -/
theorem exists_two_mobius_vals_avoiding [Infinite K] {A B : MvPolynomial (Vertex 4) K}
    {v : Vertex 4} (hA : A.degreeOf v ≤ 1) (hB : B.degreeOf v ≤ 1)
    {x : Vertex 4 → K} (hdisc : eval x (pderiv v B * A - B * pderiv v A) ≠ 0)
    (bad : Finset K) :
    ∃ t₁ t₂ : K, t₁ ∉ bad ∧ t₂ ∉ bad ∧
      eval (update x v t₁) A ≠ 0 ∧ eval (update x v t₂) A ≠ 0 ∧
      (-eval (update x v t₁) B / eval (update x v t₁) A) ≠
        (-eval (update x v t₂) B / eval (update x v t₂) A) := by
  classical
  set a₁ := eval x (pderiv v A)
  set a₀ := eval (update x v 0) A
  set b₁ := eval x (pderiv v B)
  set b₀ := eval (update x v 0) B
  have hA_eq (t : K) : eval (update x v t) A = t * a₁ + a₀ := eval_update_of_degreeOf_le_one hA x t
  have hB_eq (t : K) : eval (update x v t) B = t * b₁ + b₀ := eval_update_of_degreeOf_le_one hB x t
  have hdet : b₁ * a₀ - b₀ * a₁ ≠ 0 := by
    have hAx : eval x A = x v * a₁ + a₀ := by
      have := hA_eq (x v); rwa [update_eq_self] at this
    have hBx : eval x B = x v * b₁ + b₀ := by
      have := hB_eq (x v); rwa [update_eq_self] at this
    simp only [map_sub, map_mul, hAx, hBx] at hdisc
    have : b₁ * (x v * a₁ + a₀) - (x v * b₁ + b₀) * a₁ = b₁ * a₀ - b₀ * a₁ := by ring
    rwa [this] at hdisc
  -- At most one root of `t * a₁ + a₀ = 0`!
  let badA : Finset K := if a₁ = 0 then bad else insert (-a₀ / a₁) bad
  have hne_of_notMem : ∀ t ∉ badA, eval (update x v t) A ≠ 0 := by
    intro t ht
    rw [hA_eq]
    by_cases ha1 : a₁ = 0
    · rw [ha1, mul_zero, zero_add]
      intro ha0; exact hdet (by rw [ha1, ha0]; ring)
    · simp only [badA, ite_eq_right ha1, Finset.mem_insert, not_or] at ht
      intro h0
      apply ht.1
      rw [eq_div_iff ha1]
      linear_combination h0
  obtain ⟨t₁, ht₁⟩ := Infinite.exists_notMem_finset badA
  obtain ⟨t₂, ht₂⟩ := Infinite.exists_notMem_finset (insert t₁ badA)
  have ht₁_bad : t₁ ∉ bad := by
    by_cases ha1 : a₁ = 0
    · simpa [badA, ha1] using ht₁
    · simp only [badA, ite_eq_right ha1, Finset.mem_insert, not_or] at ht₁; exact ht₁.2
  have ht₂_ne : t₂ ≠ t₁ := by simp only [Finset.mem_insert, not_or] at ht₂; exact ht₂.1
  have ht₂_badA : t₂ ∉ badA := by simp only [Finset.mem_insert, not_or] at ht₂; exact ht₂.2
  have ht₂_bad : t₂ ∉ bad := by
    by_cases ha1 : a₁ = 0
    · simpa [badA, ha1] using ht₂_badA
    · simp only [badA, ite_eq_right ha1, Finset.mem_insert, not_or] at ht₂_badA; exact ht₂_badA.2
  have hA1 : eval (update x v t₁) A ≠ 0 := hne_of_notMem t₁ ht₁
  have hA2 : eval (update x v t₂) A ≠ 0 := hne_of_notMem t₂ ht₂_badA
  refine ⟨t₁, t₂, ht₁_bad, ht₂_bad, hA1, hA2, fun heq ↦ ?_⟩
  have hcross : (-eval (update x v t₁) B) * eval (update x v t₂) A =
      (-eval (update x v t₂) B) * eval (update x v t₁) A := by
    rwa [div_eq_div_iff hA1 hA2] at heq
  rw [hA_eq, hA_eq, hB_eq, hB_eq] at hcross
  have hfac : (t₂ - t₁) * (b₁ * a₀ - b₀ * a₁) = 0 := by linear_combination hcross
  exact (mul_ne_zero (sub_ne_zero.mpr ht₂_ne) hdet) hfac

private theorem pderiv_eq_zero_of_degreeOf_zero_peel {P : MvPolynomial (Vertex 4) K}
    {v : Vertex 4} (h : P.degreeOf v = 0) : pderiv v P = 0 := by
  ext s
  have hcz : (0 : MvPolynomial (Vertex 4) K).coeff s = 0 := rfl
  rw [coeff_pderiv, hcz]
  have hc0 : P.coeff (s + Finsupp.single v 1) = 0 := by
    by_contra hne
    have hle := MvPolynomial.monomial_le_degreeOf v
      (MvPolynomial.mem_support_iff.mpr hne)
    simp [h] at hle
  rw [hc0, zero_mul]

/-- For every `AllDegCandidate P` and every `v ≠ top4V`, `mobiusDisc P v ≠ 0`! -/
theorem mobiusDisc_ne_zero_of_allDegCandidate [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate P) {v : Vertex 4} (hv : v ≠ top4V) :
    mobiusDisc P v ≠ 0 := by
  intro h0
  have hMA := hC.multiAffine
  set A := pderiv top4V P
  set B := killVarBT top4V P
  have hA_ne : A ≠ 0 := (not_dvd_pderiv_of_multiaffine (hMA top4V) (hC.fullSupport top4V)).1
  have hpdv_ne : pderiv v P ≠ 0 := (not_dvd_pderiv_of_multiaffine (hMA v) (hC.fullSupport v)).1
  have hdegA : A.degreeOf v ≤ 1 := (pderiv_degreeOf_le_bt top4V v P).trans (hMA v)
  have hdegB : B.degreeOf v ≤ 1 := (degreeOf_killVarBT_le top4V v P).trans (hMA v)
  have hmul : pderiv v A * B = pderiv v B * A := by
    have : pderiv v B * A - B * pderiv v A = 0 := h0
    linear_combination -this
  -- Express `pderiv v P = X top4V * pderiv v A + pderiv v B` and `P = X top4V * A + B`
  have hP_eq : P = B + X top4V * A := eq_killVarBT_add_X_mul_pderiv (hMA top4V)
  have hmulP : pderiv v A * P = A * (pderiv v B + X top4V * pderiv v A) := by
    rw [hP_eq]; linear_combination hmul
  -- By irreducibility of `P` (`Prime P` in UFD `MvPolynomial`), `P ∣ A` or `P ∣ (pderiv v B + X top4V * pderiv v A)`
  have hP_prime : Prime P := (UniqueFactorizationMonoid.irreducible_iff_prime).mp hC.irreducible
  have hdvd : P ∣ A * (pderiv v B + X top4V * pderiv v A) := ⟨pderiv v A, by rw [← hmulP]; ring⟩
  rcases hP_prime.dvd_or_dvd hdvd with ⟨q, hq⟩ | ⟨q, hq⟩
  · -- `A = P * q` contradicts `A.degreeOf top4V = 0 < 1 = P.degreeOf top4V`
    have hq_ne : q ≠ 0 := by intro h; rw [h, mul_zero] at hq; exact hA_ne hq
    have htopA : A.degreeOf top4V = 0 := degreeOf_pderiv_self_eq_zero_bt (hMA top4V)
    have htopP : 1 ≤ P.degreeOf top4V := by
      by_contra hlt
      have h0' : P.degreeOf top4V = 0 := by omega
      exact hA_ne (pderiv_eq_zero_of_degreeOf_zero_peel h0')
    have hdeg_add : (P * q).degreeOf top4V = P.degreeOf top4V + q.degreeOf top4V :=
      degreeOf_mul_eq hC.irreducible.ne_zero hq_ne
    rw [← hq, htopA] at hdeg_add
    omega
  · -- `pderiv v B + X top4V * pderiv v A = P * q`: since `degreeOf v` of LHS is `0` while `P.degreeOf v = 1`, `q = 0`!
    have hlhs_deg : (pderiv v B + X top4V * pderiv v A).degreeOf v = 0 := by
      apply Nat.eq_zero_of_le_zero
      refine (degreeOf_add_le v _ _).trans (max_le ?_ ?_)
      · rw [degreeOf_pderiv_self_eq_zero_bt hdegB]
      · refine (degreeOf_mul_le v _ _).trans ?_
        rw [degreeOf_X, ite_eq_right hv, degreeOf_pderiv_self_eq_zero_bt hdegA]
    by_cases hq0 : q = 0
    · rw [hq0, mul_zero] at hq
      -- `pderiv v B + X top4V * pderiv v A = 0` forces `pderiv v P = 0`!
      have hpd_kill : pderiv v B = killVarBT top4V (pderiv v P) := by
        ext s; dsimp only [B]; rw [coeff_pderiv, coeff_killVarBT, coeff_killVarBT, coeff_pderiv]
        have htop : (s + Finsupp.single v 1 : Vertex 4 →₀ ℕ) top4V = s top4V := by
          simp [Finsupp.single_eq_of_ne hv.symm]
        rw [htop]; split_ifs <;> simp
      have hpd_comm : pderiv v A = pderiv top4V (pderiv v P) := by
        ext s; dsimp only [A]; simp only [coeff_pderiv]
        have hadd : s + Finsupp.single v 1 + Finsupp.single top4V 1 =
            s + Finsupp.single top4V 1 + Finsupp.single v 1 := by abel
        rw [hadd]
        have h1 : (s + Finsupp.single v 1 : Vertex 4 →₀ ℕ) top4V = s top4V := by
          simp [Finsupp.single_eq_of_ne hv.symm]
        have h2 : (s + Finsupp.single top4V 1 : Vertex 4 →₀ ℕ) v = s v := by
          simp [Finsupp.single_eq_of_ne hv]
        rw [h1, h2]; ring
      have hpd_eq : pderiv v P = pderiv v B + X top4V * pderiv v A := by
        rw [hpd_kill, hpd_comm]
        exact eq_killVarBT_add_X_mul_pderiv ((pderiv_degreeOf_le_bt v top4V P).trans (hMA top4V))
      exact hpdv_ne (by rw [hpd_eq, hq])
    · have htopP : 1 ≤ P.degreeOf v := by
        by_contra hlt
        have h0' : P.degreeOf v = 0 := by omega
        exact hpdv_ne (pderiv_eq_zero_of_degreeOf_zero_peel h0')
      have hdeg_add : (P * q).degreeOf v = P.degreeOf v + q.degreeOf v :=
        degreeOf_mul_eq hC.irreducible.ne_zero hq0
      rw [← hq, hlhs_deg] at hdeg_add
      omega

/-! ### 3. General 4-Step Triangular Sequential Peeling Theorem -/

private theorem not_wt_ins_false_top4V_lt4 (l : Fin 5) :
    ¬ Cube.weight (Fin.insertNth l false top4V : Vertex 5) < 4 := by
  revert l; decide

private theorem lagW3_wt_peel (a : Fin 4) : Cube.weight (lagW3 a) = 3 := by revert a; decide
private theorem lagW3_idx_peel (a : Fin 4) : lagW3Idx (lagW3 a) = a := by revert a; decide
private theorem eq_lagW3_of_wt3_peel (u : Vertex 4) (h : Cube.weight u = 3) : u = lagW3 (lagW3Idx u) := by
  revert u h; decide
private theorem eq_top4V_of_wt4_peel (u : Vertex 4) (h : Cube.weight u = 4) : u = top4V := by
  revert u h; decide

private def lowSub_peel (m : Fin 5) (v : Vertex 4) : MvPolynomial (InitialVertex 4) K :=
  if h : v = top4V then 0 else X ⟨Fin.insertNth m false v, lower4_of_ne_top m h⟩

private theorem weight_ins_true_lt4_peel (k : Fin 5) (v : Vertex 4) (hv : Cube.weight v ≤ 2) :
    Cube.weight (Fin.insertNth k true v : Vertex 5) < 4 := by
  revert k v hv; decide

private theorem weight_ins_true_lagW3_peel (k : Fin 5) (q : Fin 4) :
    Cube.weight (Fin.insertNth k true (lagW3 q) : Vertex 5) = 4 := by
  revert k q; decide

private theorem missCoord_ins_true_lagW3_peel (k : Fin 5) (q : Fin 4) :
    missCoord (Fin.insertNth k true (lagW3 q) : Vertex 5) = k.succAbove q := by
  revert k q; decide

private theorem lower4_update_of_true (b : InitialData 4 K) (S : InitialVertex 4) (t : K)
    {m : Fin 5} (hm : S.1 m = true) :
    lower4 (update b S t) m = lower4 b m := by
  funext v
  unfold lower4 ext0
  split_ifs with hlt
  · refine update_of_ne ?_ t b
    intro heq
    have h1 := congrFun (congrArg Subtype.val heq) m
    simp only [Fin.insertNth_apply_same] at h1
    rw [hm] at h1
    exact Bool.noConfusion h1
  · rfl

private theorem lower4_update_of_false (b : InitialData 4 K) (S : InitialVertex 4) (t : K)
    {m : Fin 5} (hm : S.1 m = false) :
    lower4 (update b S t) m = update (lower4 b m) (Fin.removeNth m S.1) t := by
  funext v
  unfold lower4 ext0
  by_cases hv : v = Fin.removeNth m S.1
  · subst hv
    have hins : Fin.insertNth m false (Fin.removeNth m S.1) = S.1 := by
      funext i
      refine Fin.succAboveCases m ?_ ?_ i
      · simp [hm]
      · intro r; simp [Fin.removeNth]
    have hlt : Cube.weight (Fin.insertNth m false (Fin.removeNth m S.1) : Vertex 5) < 4 := by
      rw [hins]; exact S.2
    rw [dite_eq_left hlt, update_self]
    have hsub : (⟨Fin.insertNth m false (Fin.removeNth m S.1), hlt⟩ : InitialVertex 4) = S :=
      Subtype.ext hins
    rw [hsub, update_self]
  · rw [update_of_ne hv]
    split_ifs with hlt
    · refine update_of_ne ?_ t b
      intro heq
      have hrem := congrArg (Fin.removeNth m) (congrArg Subtype.val heq)
      simp only [Fin.removeNth_insertNth] at hrem
      exact hv hrem
    · rfl

private theorem upLimB_direct_update_of_false (b : InitialData 4 K) (S : InitialVertex 4) (t : K)
    (z : Fin 5 → K) {k : Fin 5} (hk : S.1 k = false) {v : Vertex 4} (hv : Cube.weight v ≤ 2) :
    upLimB (update b S t) z k v = upLimB b z k v := by
  have hlt := weight_ins_true_lt4_peel k v hv
  unfold upLimB
  rw [dite_eq_left hlt, dite_eq_left hlt]
  refine update_of_ne ?_ t b
  intro heq
  have h1 := congrFun (congrArg Subtype.val heq) k
  simp only [Fin.insertNth_apply_same] at h1
  rw [hk] at h1
  exact Bool.noConfusion h1

private theorem upLimB_lagW3_eq (b : InitialData 4 K) (z : Fin 5 → K) (k : Fin 5) (q : Fin 4) :
    upLimB b z k (lagW3 q) = z (k.succAbove q) := by
  have h4 := weight_ins_true_lagW3_peel k q
  unfold upLimB
  rw [dite_eq_right (by omega), ite_eq_left h4, missCoord_ins_true_lagW3_peel]

private theorem eval_aeval_peel {σ τ : Type*} (f : σ → MvPolynomial τ K)
    (Q : MvPolynomial σ K) (x : τ → K) :
    eval x (aeval f Q) = eval (fun v ↦ eval x (f v)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp only [map_add, hp, hr]
  | mul_X p v ih => simp only [map_mul, aeval_X, eval_X, ih]

private theorem eval_eval₂_C_peel {σ τ : Type*} (f : σ → MvPolynomial τ K)
    (Q : MvPolynomial σ K) (x : τ → K) :
    eval x (eval₂ C f Q) = eval (fun v ↦ eval x (f v)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp only [eval₂_add, map_add, hp, hr]
  | mul_X p v ih => simp only [eval₂_mul, eval₂_X, map_mul, eval_X, ih]

private theorem upLimB_direct_eq_of_le2 (b : InitialData 4 K) (z₁ z₂ : Fin 5 → K) (k : Fin 5)
    {v : Vertex 4} (hv : Cube.weight v ≤ 2) :
    upLimB b z₁ k v = upLimB b z₂ k v := by
  have hlt := weight_ins_true_lt4_peel k v hv
  unfold upLimB
  rw [dite_eq_left hlt, dite_eq_left hlt]

private theorem upLimB_top4V_eq (b : InitialData 4 K) (z : Fin 5 → K) (k : Fin 5) :
    upLimB b z k top4V = 0 := by
  have h5 : Cube.weight (Fin.insertNth k true top4V : Vertex 5) = 5 := by revert k; decide
  unfold upLimB
  rw [dite_eq_right (by omega), ite_eq_right (by omega)]

/-- **Universal 4-Step Triangular Sequential Peeling Theorem (`[Infinite K]`):**
Given `P` (`IsMultiAffine`), `F` (`IsMultiAffine`, `F.degreeOf top4V = 0`), an upper face `k_hit`,
a zeroed set `Z` disjoint from `U_{k_hit}`, and a triangular 4-tuple `(m_r, S_r)_{r : Fin 4}`
enumerating `Fin 5 \ {k_hit}` outside `U_{k_hit} ∪ Z`:
if `eval (upLimB b (lowVal P b) k_hit) F = 0` for all regular `b` zero on `Z`, and for each `r`
there exists `b_r` zero on `Z` with regular lower faces and `mobiusDisc P (rem (m r) (S r)) ≠ 0`
at `lower4 b_r (m r)`, then **`F = 0` identically**! -/
theorem peel_four_lower_faces [Infinite K]
    {P F : MvPolynomial (Vertex 4) K} (hMAP : IsMultiAffine P) (hMAF : IsMultiAffine F)
    (hFtop : F.degreeOf top4V = 0)
    (k_hit : Fin 5) (Z : Finset (InitialVertex 4))
    (hZ_miss : ∀ z ∈ Z, z.1 k_hit = false)
    (m : Fin 4 → Fin 5) (hm_ne : ∀ r, m r ≠ k_hit) (hm_inj : Function.Injective m)
    (S : Fin 4 → InitialVertex 4)
    (hS_miss : ∀ r, (S r).1 k_hit = false)
    (hS_notZ : ∀ r, S r ∉ Z)
    (hS_in : ∀ r, (S r).1 (m r) = false)
    (hS_tri : ∀ r s : Fin 4, r < s → (S r).1 (m s) = true)
    (hnondeg : ∀ r : Fin 4, ∃ b₀ : InitialData 4 K,
      (∀ z ∈ Z, b₀ z = 0) ∧
      (∀ l : Fin 5, eval (lower4 b₀ l) (pderiv top4V P) ≠ 0) ∧
      eval (lower4 b₀ (m r)) (mobiusDisc P (Fin.removeNth (m r) (S r).1)) ≠ 0)
    (hvan : ∀ b : InitialData 4 K, (∀ z ∈ Z, b z = 0) →
      (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) →
      eval (upLimB b (lowVal P b) k_hit) F = 0) :
    F = 0 := by
  classical
  -- Map `q : Fin 4 → Fin 4` such that `k_hit.succAbove (q r) = m r`!
  have hq_ex (r : Fin 4) : ∃ q : Fin 4, k_hit.succAbove q = m r :=
    Fin.exists_succAbove_eq (hm_ne r)
  choose q hq using hq_ex
  have hq_inj : Function.Injective q := fun r₁ r₂ h ↦
    hm_inj (by rw [← hq r₁, ← hq r₂, h])
  have hq_surj : Function.Surjective q := Finite.injective_iff_surjective.mp hq_inj
  let qInv : Fin 4 → Fin 4 := fun a ↦ Classical.choose (hq_surj a)
  have hqInv : ∀ a : Fin 4, q (qInv a) = a := fun a ↦ Classical.choose_spec (hq_surj a)
  have hqInv_q : ∀ r : Fin 4, qInv (q r) = r := fun r ↦ hq_inj (hqInv (q r))
  -- Build the polynomial `G_nz` on `InitialVertex 4` (with `Z` killed!) cutting out regularity & all 4 discriminants!
  let killZ (b : InitialData 4 K) : InitialData 4 K := fun M ↦ if M ∈ Z then 0 else b M
  let subZ : InitialVertex 4 → MvPolynomial (InitialVertex 4) K :=
    fun M ↦ if M ∈ Z then 0 else X M
  have eval_subZ (b : InitialData 4 K) (Q : MvPolynomial (InitialVertex 4) K) :
      eval b (aeval subZ Q) = eval (killZ b) Q := by
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p r hp hr => simp only [map_add, hp, hr]
    | mul_X p M ih =>
      simp only [map_mul, aeval_X, eval_X, ih, subZ, killZ]
      split_ifs <;> simp
  have eval_lowSub_peel (b : InitialData 4 K) (l : Fin 5) (Q : MvPolynomial (Vertex 4) K) :
      eval b (aeval (lowSub_peel l) Q) = eval (lower4 b l) Q := by
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p r hp hr => simp only [map_add, hp, hr]
    | mul_X p v ih =>
      simp only [map_mul, aeval_X, eval_X, ih]
      congr 1
      unfold lowSub_peel lower4 ext0
      by_cases hv : v = top4V
      · subst hv
        simp [not_wt_ins_false_top4V_lt4 l]
      · simp [hv, lower4_of_ne_top l hv]
  let regPoly (l : Fin 5) : MvPolynomial (InitialVertex 4) K :=
    aeval subZ (aeval (lowSub_peel (K := K) l) (pderiv top4V P))
  let discPoly (r : Fin 4) : MvPolynomial (InitialVertex 4) K :=
    aeval subZ (aeval (lowSub_peel (K := K) (m r)) (mobiusDisc P (Fin.removeNth (m r) (S r).1)))
  let Gnz : MvPolynomial (InitialVertex 4) K :=
    (∏ l : Fin 5, regPoly l) * (∏ r : Fin 4, discPoly r)
  have hGnz_ne : Gnz ≠ 0 := by
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun l _ ↦ ?_)
      (Finset.prod_ne_zero_iff.mpr fun r _ ↦ ?_)
    · obtain ⟨b₀, hbZ, hreg₀, _⟩ := hnondeg 0
      intro h0
      have hev := congrArg (MvPolynomial.eval b₀) h0
      dsimp only [regPoly] at hev
      rw [map_zero, eval_subZ, eval_lowSub_peel] at hev
      have hk : killZ b₀ = b₀ := funext fun M ↦ by
        dsimp only [killZ]; split_ifs with hM
        · exact (hbZ M hM).symm
        · rfl
      rw [hk] at hev
      exact hreg₀ l hev
    · obtain ⟨b₀, hbZ, _, hdisc₀⟩ := hnondeg r
      intro h0
      have hev := congrArg (MvPolynomial.eval b₀) h0
      dsimp only [discPoly] at hev
      rw [map_zero, eval_subZ, eval_lowSub_peel] at hev
      have hk : killZ b₀ = b₀ := funext fun M ↦ by
        dsimp only [killZ]; split_ifs with hM
        · exact (hbZ M hM).symm
        · rfl
      rw [hk] at hev
      exact hdisc₀ hev
  -- For ANY `b` with `eval b Gnz ≠ 0`, `killZ b` has ALL 5 faces regular AND ALL 4 discriminants nonzero!
  -- Now prove inductively for `k = 0, 1, 2, 3, 4` that replacing the first `k` slots `lagW3 (q r)` (`r < k`)
  -- by arbitrary `y r : K` still gives `eval = 0`!
  have hpeel : ∀ (k : ℕ), k ≤ 4 →
      ∀ (b : InitialData 4 K), (∀ z ∈ Z, b z = 0) →
        (∀ l : Fin 5, eval (lower4 b l) (pderiv top4V P) ≠ 0) →
        (∀ r : Fin 4, eval (lower4 b (m r)) (mobiusDisc P (Fin.removeNth (m r) (S r).1)) ≠ 0) →
        ∀ y : Fin 4 → K,
          eval (fun v : Vertex 4 ↦
            if Cube.weight v = 3 ∧ (qInv (lagW3Idx v)).val < k then
              y (qInv (lagW3Idx v))
            else upLimB b (lowVal P b) k_hit v) F = 0 := by
    intro k
    induction k with
    | zero =>
      intro _ b hbZ hreg _ y
      have heq : (fun v : Vertex 4 ↦
          if Cube.weight v = 3 ∧ (qInv (lagW3Idx v)).val < 0 then
            y (qInv (lagW3Idx v))
          else upLimB b (lowVal P b) k_hit v) = upLimB b (lowVal P b) k_hit := by
        funext v; split_ifs with h
        · omega
        · rfl
      rw [heq]
      exact hvan b hbZ hreg
    | succ k ih =>
      intro hk b hbZ hreg hdisc y
      set r₀ : Fin 4 := ⟨k, by omega⟩
      let badFace (l : Fin 5) : Finset K :=
        if (S r₀).1 l = true then ∅
        else
          let vl := Fin.removeNth l (S r₀).1
          let a₁ := eval (lower4 b l) (pderiv vl (pderiv top4V P))
          let a₀ := eval (update (lower4 b l) vl 0) (pderiv top4V P)
          if a₁ = 0 then ∅ else {-a₀ / a₁}
      let bad : Finset K := Finset.univ.biUnion badFace
      let polyDisc (r : Fin 4) : Polynomial K :=
        eval₂ Polynomial.C (fun v ↦
          if (S r₀).1 (m r) = true then Polynomial.C (lower4 b (m r) v)
          else if v = Fin.removeNth (m r) (S r₀).1 then Polynomial.X
          else Polynomial.C (lower4 b (m r) v))
          (mobiusDisc P (Fin.removeNth (m r) (S r).1))
      have hev_polyDisc (r : Fin 4) (t : K) :
          (polyDisc r).eval t =
            eval (lower4 (update b (S r₀) t) (m r)) (mobiusDisc P (Fin.removeNth (m r) (S r).1)) := by
        have hbase (Q : MvPolynomial (Vertex 4) K) :
            (eval₂ Polynomial.C (fun v ↦
              if (S r₀).1 (m r) = true then Polynomial.C (lower4 b (m r) v)
              else if v = Fin.removeNth (m r) (S r₀).1 then Polynomial.X
              else Polynomial.C (lower4 b (m r) v)) Q).eval t =
              eval (lower4 (update b (S r₀) t) (m r)) Q := by
          induction Q using MvPolynomial.induction_on with
          | C a => simp
          | add p q hp hq => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hq]
          | mul_X p v ihp =>
            simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, map_mul, eval_X, ihp]
            congr 1
            by_cases htr : (S r₀).1 (m r) = true
            · simp only [if_pos htr, Polynomial.eval_C, lower4_update_of_true b (S r₀) t htr]
            · have hfl : (S r₀).1 (m r) = false := Bool.eq_false_iff.mpr htr
              rw [lower4_update_of_false b (S r₀) t hfl]
              simp only [if_neg htr]
              by_cases hv : v = Fin.removeNth (m r) (S r₀).1
              · subst hv; simp
              · simp [hv, update_of_ne hv]
        exact hbase _
      have hpolyDisc_ne (r : Fin 4) : polyDisc r ≠ 0 := by
        intro h0
        have := congrArg (Polynomial.eval (b (S r₀))) h0
        rw [Polynomial.eval_zero, hev_polyDisc, update_eq_self] at this
        exact hdisc r this
      let badAll : Finset K := bad ∪ Finset.univ.biUnion (fun r : Fin 4 ↦ (polyDisc r).roots.toFinset)
      have hdegA : (pderiv top4V P).degreeOf (Fin.removeNth (m r₀) (S r₀).1) ≤ 1 :=
        (pderiv_degreeOf_le_bt top4V _ P).trans (hMAP _)
      have hdegB : (killVarBT top4V P).degreeOf (Fin.removeNth (m r₀) (S r₀).1) ≤ 1 :=
        (degreeOf_killVarBT_le top4V _ P).trans (hMAP _)
      obtain ⟨t₁, t₂, ht₁, ht₂, hA1, hA2, hmob_ne⟩ :=
        exists_two_mobius_vals_avoiding hdegA hdegB (hdisc r₀) badAll
      have hreg_of (t : K) (ht : t ∉ badAll) :
          ∀ l : Fin 5, eval (lower4 (update b (S r₀) t) l) (pderiv top4V P) ≠ 0 := by
        intro l
        by_cases hl : (S r₀).1 l = true
        · rw [lower4_update_of_true b (S r₀) t hl]; exact hreg l
        · have hfl : (S r₀).1 l = false := Bool.eq_false_iff.mpr hl
          rw [lower4_update_of_false b (S r₀) t hfl]
          have hdegL : (pderiv top4V P).degreeOf (Fin.removeNth l (S r₀).1) ≤ 1 :=
            (pderiv_degreeOf_le_bt top4V _ P).trans (hMAP _)
          rw [eval_update_of_degreeOf_le_one hdegL]
          have hnb : t ∉ badFace l := fun hm ↦ ht (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, hm⟩))
          dsimp only [badFace] at hnb
          rw [if_neg hl] at hnb
          by_cases ha1 : eval (lower4 b l) (pderiv (Fin.removeNth l (S r₀).1) (pderiv top4V P)) = 0
          · rw [ha1, mul_zero, zero_add]
            have := eval_update_of_degreeOf_le_one hdegL (lower4 b l) (lower4 b l (Fin.removeNth l (S r₀).1))
            rw [update_eq_self, ha1, mul_zero, zero_add] at this
            rw [← this]; exact hreg l
          · simp only [if_neg ha1, Finset.mem_singleton] at hnb
            intro h0
            apply hnb
            rw [eq_div_iff ha1]
            linear_combination h0
      have hdisc_of (t : K) (ht : t ∉ badAll) (r : Fin 4) :
          eval (lower4 (update b (S r₀) t) (m r)) (mobiusDisc P (Fin.removeNth (m r) (S r).1)) ≠ 0 := by
        rw [← hev_polyDisc]
        intro h0
        apply ht
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r,
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hpolyDisc_ne r)).mpr h0)⟩)
      have hbZ_of (t : K) : ∀ z ∈ Z, update b (S r₀) t z = 0 := fun z hz ↦ by
        rw [update_of_ne (fun h ↦ hS_notZ r₀ (by rwa [← h])), hbZ z hz]
      have hih1 := ih (by omega) (update b (S r₀) t₁) (hbZ_of t₁) (hreg_of t₁ ht₁) (hdisc_of t₁ ht₁) y
      have hih2 := ih (by omega) (update b (S r₀) t₂) (hbZ_of t₂) (hreg_of t₂ ht₂) (hdisc_of t₂ ht₂) y
      let w₀ : Vertex 4 → K := fun v ↦
        if Cube.weight v = 3 ∧ (qInv (lagW3Idx v)).val < k then
          y (qInv (lagW3Idx v))
        else upLimB b (lowVal P b) k_hit v
      have hprof_eq (t : K) :
          (fun v : Vertex 4 ↦
            if Cube.weight v = 3 ∧ (qInv (lagW3Idx v)).val < k then
              y (qInv (lagW3Idx v))
            else upLimB (update b (S r₀) t) (lowVal P (update b (S r₀) t)) k_hit v) =
          update w₀ (lagW3 (q r₀)) (lowVal P (update b (S r₀) t) (m r₀)) := by
        funext v
        by_cases hv : v = lagW3 (q r₀)
        · subst hv
          have hno : ¬ (Cube.weight (lagW3 (q r₀)) = 3 ∧ (qInv (lagW3Idx (lagW3 (q r₀)))).val < k) := by
            rintro ⟨_, hlt⟩
            rw [lagW3_idx_peel, hqInv_q] at hlt
            exact Nat.lt_irrefl k hlt
          rw [update_self, ite_eq_right hno, upLimB_lagW3_eq, hq r₀]
        · rw [update_of_ne hv]
          dsimp only [w₀]
          by_cases hcond : Cube.weight v = 3 ∧ (qInv (lagW3Idx v)).val < k
          · rw [ite_eq_left hcond, ite_eq_left hcond]
          · rw [ite_eq_right hcond, ite_eq_right hcond]
            by_cases h3 : Cube.weight v = 3
            · have hv_lag : v = lagW3 (lagW3Idx v) := eq_lagW3_of_wt3_peel v h3
              set r := qInv (lagW3Idx v)
              have hr_eq : q r = lagW3Idx v := hqInv (lagW3Idx v)
              have hr_gt : r₀ < r := by
                have hnotlt : ¬ r.val < k := fun hlt ↦ hcond ⟨h3, hlt⟩
                have hne_r : r ≠ r₀ := fun heq ↦ hv (by rw [hv_lag, ← hr_eq, heq])
                have : r.val ≠ k := fun h ↦ hne_r (Fin.ext h)
                have hr0_val : r₀.val = k := rfl
                change r₀.val < r.val
                omega
              rw [hv_lag, ← hr_eq, upLimB_lagW3_eq, upLimB_lagW3_eq, hq r]
              unfold lowVal
              rw [lower4_update_of_true b (S r₀) t (hS_tri r₀ r hr_gt)]
            · by_cases htop : v = top4V
              · subst htop; rw [upLimB_top4V_eq, upLimB_top4V_eq]
              · have hle2 : Cube.weight v ≤ 2 := by
                  have hle := Cube.CountingCompletion.weight_le v
                  have h4 : Cube.weight v ≠ 4 := fun h4 ↦ htop (eq_top4V_of_wt4_peel v h4)
                  omega
                exact (upLimB_direct_update_of_false b (S r₀) t _ (hS_miss r₀) hle2).trans
                  (upLimB_direct_eq_of_le2 b _ _ k_hit hle2)
      rw [hprof_eq t₁] at hih1
      rw [hprof_eq t₂] at hih2
      have hval_ne : lowVal P (update b (S r₀) t₁) (m r₀) ≠ lowVal P (update b (S r₀) t₂) (m r₀) := by
        unfold lowVal
        rw [lower4_update_of_false b (S r₀) t₁ (hS_in r₀),
          lower4_update_of_false b (S r₀) t₂ (hS_in r₀)]
        exact hmob_ne
      have hall_y := eval_update_eq_zero_of_two_vals (hMAF (lagW3 (q r₀))) w₀ hval_ne hih1 hih2 (y r₀)
      refine (congrArg (fun f ↦ eval f F) (funext fun v ↦ ?_)).trans hall_y
      by_cases hv : v = lagW3 (q r₀)
      · subst hv
        have hcond : Cube.weight (lagW3 (q r₀)) = 3 ∧ (qInv (lagW3Idx (lagW3 (q r₀)))).val < k + 1 := by
          rw [lagW3_wt_peel, lagW3_idx_peel, hqInv_q]; exact ⟨rfl, Nat.lt_succ_self k⟩
        rw [ite_eq_left hcond, update_self, lagW3_idx_peel, hqInv_q]
      · rw [update_of_ne hv]
        dsimp only [w₀]
        have hiff : (Cube.weight v = 3 ∧ (qInv (lagW3Idx v)).val < k + 1) ↔
            (Cube.weight v = 3 ∧ (qInv (lagW3Idx v)).val < k) := by
          constructor
          · rintro ⟨h3, hlt⟩
            refine ⟨h3, ?_⟩
            have hne_r : qInv (lagW3Idx v) ≠ r₀ := fun heq ↦ hv (by
              have hv_lag := eq_lagW3_of_wt3_peel v h3
              have hr_eq := hqInv (lagW3Idx v)
              rw [hv_lag, ← hr_eq, heq])
            have : (qInv (lagW3Idx v)).val ≠ k := fun h ↦ hne_r (Fin.ext h)
            omega
          · rintro ⟨h3, hlt⟩; exact ⟨h3, Nat.lt_succ_of_lt hlt⟩
        simp only [hiff]
  have hF_y (y : Fin 4 → K) :
      eval₂ C (fun v : Vertex 4 ↦
        if Cube.weight v = 3 then C (y (qInv (lagW3Idx v)))
        else if v = top4V then 0 else X v) F = 0 := by
    let subU : Vertex 4 → MvPolynomial (InitialVertex 4) K := fun v ↦
      if h3 : Cube.weight v = 3 then C (y (qInv (lagW3Idx v)))
      else if htop : v = top4V then 0
      else X ⟨Fin.insertNth k_hit true v, by
        have hle := Cube.CountingCompletion.weight_le v
        have h4 : Cube.weight v ≠ 4 := fun h4 ↦ htop (eq_top4V_of_wt4_peel v h4)
        exact weight_ins_true_lt4_peel k_hit v (by omega)⟩
    have hpull0 : aeval subU F = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGnz_ne fun b hb ↦ ?_
      dsimp only [Gnz] at hb
      simp only [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hb
      have hreg : ∀ l : Fin 5, eval (lower4 (killZ b) l) (pderiv top4V P) ≠ 0 := fun l ↦ by
        have h1 := hb.1 l (Finset.mem_univ l)
        dsimp only [regPoly] at h1
        rwa [eval_subZ, eval_lowSub_peel] at h1
      have hdisc : ∀ r : Fin 4,
          eval (lower4 (killZ b) (m r)) (mobiusDisc P (Fin.removeNth (m r) (S r).1)) ≠ 0 := fun r ↦ by
        have h1 := hb.2 r (Finset.mem_univ r)
        dsimp only [discPoly] at h1
        rwa [eval_subZ, eval_lowSub_peel] at h1
      have hkZ : ∀ z ∈ Z, killZ b z = 0 := fun z hz ↦ ite_eq_left hz
      have h4 := hpeel 4 le_rfl (killZ b) hkZ hreg hdisc y
      rw [eval_aeval_peel]
      refine (congrArg (fun f ↦ eval f F) (funext fun v ↦ ?_)).trans h4
      by_cases h3 : Cube.weight v = 3
      · have hcond : Cube.weight v = 3 ∧ (qInv (lagW3Idx v)).val < 4 := ⟨h3, (qInv (lagW3Idx v)).isLt⟩
        simp only [subU, dite_eq_left h3, ite_eq_left hcond, eval_C]
      · have hcond : ¬ (Cube.weight v = 3 ∧ (qInv (lagW3Idx v)).val < 4) := fun h ↦ h3 h.1
        simp only [subU, dite_eq_right h3, ite_eq_right hcond]
        by_cases htop : v = top4V
        · subst htop; simp [upLimB_top4V_eq]
        · have hle2 : Cube.weight v ≤ 2 := by
            have hle := Cube.CountingCompletion.weight_le v
            have h4' : Cube.weight v ≠ 4 := fun h4' ↦ htop (eq_top4V_of_wt4_peel v h4')
            omega
          simp only [dite_eq_right htop, eval_X]
          have hlt := weight_ins_true_lt4_peel k_hit v hle2
          unfold upLimB
          rw [dite_eq_left hlt]
          dsimp only [killZ]
          rw [ite_eq_right (fun hmem ↦ by
            have hfl := hZ_miss _ hmem
            simp only [Fin.insertNth_apply_same] at hfl
            exact Bool.noConfusion hfl)]
    refine MvPolynomial.funext fun w ↦ ?_
    rw [map_zero]
    let bw : InitialData 4 K := fun M ↦ w (Fin.removeNth k_hit M.1)
    have hbw := congrArg (MvPolynomial.eval bw) hpull0
    rw [eval_aeval_peel, map_zero] at hbw
    rw [eval_eval₂_C_peel]
    refine (congrArg (fun f ↦ eval f F) (funext fun v ↦ ?_)).trans hbw
    by_cases h3 : Cube.weight v = 3
    · simp [subU, h3]
    · by_cases htop : v = top4V
      · subst htop; simp [subU, h3]
      · simp [subU, h3, htop, bw]
  refine MvPolynomial.funext fun w ↦ ?_
  rw [map_zero]
  let yw : Fin 4 → K := fun r ↦ w (lagW3 (q r))
  have h1 := congrArg (MvPolynomial.eval w) (hF_y yw)
  rw [map_zero, eval_eval₂_C_peel] at h1
  have hev : eval (fun v ↦ eval w (if Cube.weight v = 3 then C (yw (qInv (lagW3Idx v)))
      else if v = top4V then 0 else X v)) F = eval (update w top4V 0) F := by
    refine congrArg (fun f ↦ eval f F) (funext fun v ↦ ?_)
    by_cases h3 : Cube.weight v = 3
    · have hnt : v ≠ top4V := fun h ↦ by rw [h] at h3; exact absurd h3 (by decide)
      rw [ite_eq_left h3, eval_C, update_of_ne hnt]
      dsimp only [yw]
      rw [hqInv, ← eq_lagW3_of_wt3_peel v h3]
    · rw [ite_eq_right h3]
      by_cases htop : v = top4V
      · subst htop; simp
      · simp [htop, update_of_ne htop]
  rw [hev] at h1
  rw [show eval w F = eval (update w top4V 0) F from
    eval₂_eq_of_degreeOf_zero_bt (RingHom.id K) hFtop (fun v hv ↦ (update_of_ne hv 0 w).symm)]
  exact h1

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Jc
