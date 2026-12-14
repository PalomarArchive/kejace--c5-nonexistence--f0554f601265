module

public import IntegrableSystems.BHCC.GlobalO1LevelProp.NotSolveIndep

/-!
# Pure-Algebraic Degree, Star, and 3-Variable Vandermonde Obstructions (`d ≤ 16`)

This module proves the three pure-algebraic obstructions used to eliminate all minimal
pinning configurations in `GlobalO1LevelProp`:

1. **Multiaffine No-2-Star (`not_two_star_of_multiaffine`, `not_two_star_of_bad`):**
   A polynomial of degree `≤ 1` in `a` vanishing on both `X a = X b` and `X a = X c`
   (`a, b, c` distinct) is identically zero. Consequently, if `m ∈ bad_M` (with literal
   constant root `c : K`), no two pairs sharing a vertex `a` can both kill `A|_{y_m = c}`
   and `B|_{y_m = c}` (for irreducible, full-support, multiaffine `P`).
2. **Solve-Wronskian No-3-Star (`degreeOf_solveWronskian_le_two`, `not_three_star_of_solveWronskian`):**
   For multiaffine `P`, `(solveWronskian P v₀).degreeOf w ≤ 2` for every vertex `w`.
   Hence `solveWronskian P v₀` (`v₀ ≠ top4V`) cannot vanish on three hyperplanes
   `X a = X b₁`, `X a = X b₂`, `X a = X b₃` sharing a vertex `a`.
3. **3-Variable Vandermonde Transfer (`vandermonde3_pair_indep`, `vandermonde_transfer`):**
   If `solveWronskian P (lagW3 m)` vanishes on all three pairs of a weight-1 triple
   `{a, b, c} ⊂ Fin 4` (with fourth index `d`), and `topA ≢ 0 ∨ topB ≢ 0`, then there
   exists a pair `{u, v} ⊂ {a, b, c}` (with third `w`) such that `solveWronskian P (lagW1 w)`
   vanishes identically on `w1_u = w1_v`, and consequently for EVERY `m' : Fin 4`,
   `(solveWronskian P (lagW3 m')|_{w1_w = w1_d} = 0) → (solveWronskian P (lagW3 m')|_{w1_u = w1_v} = 0)`!
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1LevelProp

open Cube MvPolynomial
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

/-! ## Section 1: Divisibility by `(X u - X v)` and No-2-Star / No-3-Star -/

section StarObstructions

variable {K : Type*} [Field K]

/-- General multivariate evaluation equality over an infinite field. -/
theorem mv_eq_zero_of_eval_eq_zero {σ : Type*} [Infinite K] {F : MvPolynomial σ K}
    (h : ∀ f : σ → K, eval f F = 0) : F = 0 :=
  MvPolynomial.funext fun f ↦ by rw [h f, map_zero]

/-- If `F : MvPolynomial σ K` vanishes on `f u = f v` (`u ≠ v`), then `(X u - X v) ∣ F`. -/
theorem sub_X_dvd_of_eval_eq_zero {σ : Type*} [DecidableEq σ] [Infinite K]
    {F : MvPolynomial σ K} {u v : σ} (huv : u ≠ v)
    (hvan : ∀ f : σ → K, f u = f v → eval f F = 0) :
    (X u - X v : MvPolynomial σ K) ∣ F := by
  classical
  let φ : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
    aeval (Function.update (X : σ → MvPolynomial σ K) u (X u + X v))
  let ψ : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
    aeval (Function.update (X : σ → MvPolynomial σ K) u (X u - X v))
  have hψφ : ∀ G : MvPolynomial σ K, ψ (φ G) = G := by
    intro G
    have hcomp : ψ.comp φ = AlgHom.id K (MvPolynomial σ K) := by
      apply MvPolynomial.algHom_ext
      intro w
      simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, ψ, aeval_X]
      by_cases hw : w = u
      · subst hw
        simp [Function.update_self, Function.update_of_ne huv.symm]
      · simp [Function.update_of_ne hw]
    exact AlgHom.congr_fun hcomp G
  have hφ0 : aeval (Function.update (X : σ → MvPolynomial σ K) u 0) (φ F) = 0 := by
    apply mv_eq_zero_of_eval_eq_zero
    intro f
    rw [eval_aeval_eq, eval_aeval_eq]
    have harg : (fun w ↦ eval (fun s ↦ eval f (Function.update (X : σ → MvPolynomial σ K) u 0 s))
        (Function.update (X : σ → MvPolynomial σ K) u (X u + X v) w)) =
        Function.update f u (f v) := by
      funext w
      by_cases hw : w = u
      · subst hw
        simp [Function.update_self, Function.update_of_ne huv.symm]
      · simp [Function.update_of_ne hw]
    rw [harg]
    exact hvan _ (by simp [Function.update_self, Function.update_of_ne huv.symm])
  have hXdvd : (X u : MvPolynomial σ K) ∣ φ F := by
    let Q : MvPolynomial σ K :=
      ∑ m ∈ (φ F).support, monomial (m - Finsupp.single u 1) ((φ F).coeff m)
    refine ⟨Q, ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [(φ F).as_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmu : m u ≠ 0 := by
      intro hmu0
      have hc : (aeval (Function.update (X : σ → MvPolynomial σ K) u 0) (φ F)).coeff m = 0 := by
        rw [hφ0]; simp
      have hsub : ∀ d ∈ (φ F).support,
          (aeval (Function.update (X : σ → MvPolynomial σ K) u 0)
            (monomial d ((φ F).coeff d))).coeff m =
          if d = m then (φ F).coeff m else 0 := by
        intro d _
        rw [aeval_monomial, algebraMap_eq]
        by_cases hdu : d u = 0
        · have hprod : (d.prod fun k e ↦
              (Function.update (X : σ → MvPolynomial σ K) u 0 k) ^ e) =
              monomial d (1 : K) := by
            rw [monomial_eq, C_1, one_mul]
            exact Finset.prod_congr rfl fun k hk ↦ by
              have hku : k ≠ u := fun h ↦ by subst h; exact Finsupp.mem_support_iff.mp hk hdu
              simp [Function.update_of_ne hku]
          rw [hprod, C_mul_monomial, mul_one, coeff_monomial]
          split_ifs with h <;> simp [h]
        · have hprod0 : (d.prod fun k e ↦
              (Function.update (X : σ → MvPolynomial σ K) u 0 k) ^ e) = 0 := by
            rw [Finsupp.prod]
            refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hdu) ?_
            simp [Function.update_self, zero_pow hdu]
          rw [hprod0, mul_zero]
          have hdm : d ≠ m := fun h ↦ hdu (h ▸ hmu0)
          simp [hdm]
      rw [(φ F).as_sum, map_sum, coeff_sum] at hc
      rw [Finset.sum_congr rfl hsub, Finset.sum_ite_eq' _ _] at hc
      simp only [hm, ↓reduceIte] at hc
      exact (mem_support_iff.mp hm) hc
    rw [X, MvPolynomial.monomial_mul_monomial, one_mul]
    have hadd : Finsupp.single u 1 + (m - Finsupp.single u 1) = m := by
      ext w
      by_cases hw : w = u
      · subst hw; simp; omega
      · simp [hw]
    rw [hadd]
  obtain ⟨Q, hQ⟩ := hXdvd
  refine ⟨ψ Q, ?_⟩
  have h1 := congrArg ψ hQ
  rw [hψφ, map_mul] at h1
  simpa [ψ, Function.update_self] using h1

/-- If `F : MvPolynomial σ K` vanishes on `f u = c`, then `(X u - C c) ∣ F`. -/
theorem X_sub_C_dvd_of_eval_eq_zero {σ : Type*} [DecidableEq σ] [Infinite K]
    {F : MvPolynomial σ K} {u : σ} {c : K}
    (hvan : ∀ f : σ → K, f u = c → eval f F = 0) :
    (X u - C c : MvPolynomial σ K) ∣ F := by
  classical
  let φ : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
    aeval (Function.update (X : σ → MvPolynomial σ K) u (X u + C c))
  let ψ : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
    aeval (Function.update (X : σ → MvPolynomial σ K) u (X u - C c))
  have hψφ : ∀ G : MvPolynomial σ K, ψ (φ G) = G := by
    intro G
    have hcomp : ψ.comp φ = AlgHom.id K (MvPolynomial σ K) := by
      apply MvPolynomial.algHom_ext
      intro w
      simp only [AlgHom.comp_apply, AlgHom.id_apply, φ, ψ, aeval_X]
      by_cases hw : w = u
      · subst hw; simp [Function.update_self]
      · simp [Function.update_of_ne hw]
    exact AlgHom.congr_fun hcomp G
  have hφ0 : aeval (Function.update (X : σ → MvPolynomial σ K) u 0) (φ F) = 0 := by
    apply mv_eq_zero_of_eval_eq_zero
    intro f
    rw [eval_aeval_eq, eval_aeval_eq]
    have harg : (fun w ↦ eval (fun s ↦ eval f (Function.update (X : σ → MvPolynomial σ K) u 0 s))
        (Function.update (X : σ → MvPolynomial σ K) u (X u + C c) w)) =
        Function.update f u c := by
      funext w
      by_cases hw : w = u
      · subst hw; simp [Function.update_self]
      · simp [Function.update_of_ne hw]
    rw [harg]
    exact hvan _ (Function.update_self u c f)
  have hXdvd : (X u : MvPolynomial σ K) ∣ φ F := by
    let Q : MvPolynomial σ K :=
      ∑ m ∈ (φ F).support, monomial (m - Finsupp.single u 1) ((φ F).coeff m)
    refine ⟨Q, ?_⟩
    rw [Finset.mul_sum]
    conv_lhs => rw [(φ F).as_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmu : m u ≠ 0 := by
      intro hmu0
      have hc : (aeval (Function.update (X : σ → MvPolynomial σ K) u 0) (φ F)).coeff m = 0 := by
        rw [hφ0]; simp
      have hsub : ∀ d ∈ (φ F).support,
          (aeval (Function.update (X : σ → MvPolynomial σ K) u 0)
            (monomial d ((φ F).coeff d))).coeff m =
          if d = m then (φ F).coeff m else 0 := by
        intro d _
        rw [aeval_monomial, algebraMap_eq]
        by_cases hdu : d u = 0
        · have hprod : (d.prod fun k e ↦
              (Function.update (X : σ → MvPolynomial σ K) u 0 k) ^ e) =
              monomial d (1 : K) := by
            rw [monomial_eq, C_1, one_mul]
            exact Finset.prod_congr rfl fun k hk ↦ by
              have hku : k ≠ u := fun h ↦ by subst h; exact Finsupp.mem_support_iff.mp hk hdu
              simp [Function.update_of_ne hku]
          rw [hprod, C_mul_monomial, mul_one, coeff_monomial]
          split_ifs with h <;> simp [h]
        · have hprod0 : (d.prod fun k e ↦
              (Function.update (X : σ → MvPolynomial σ K) u 0 k) ^ e) = 0 := by
            rw [Finsupp.prod]
            refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hdu) ?_
            simp [Function.update_self, zero_pow hdu]
          rw [hprod0, mul_zero]
          have hdm : d ≠ m := fun h ↦ hdu (h ▸ hmu0)
          simp [hdm]
      rw [(φ F).as_sum, map_sum, coeff_sum] at hc
      rw [Finset.sum_congr rfl hsub, Finset.sum_ite_eq' _ _] at hc
      simp only [hm, ↓reduceIte] at hc
      exact (mem_support_iff.mp hm) hc
    rw [X, MvPolynomial.monomial_mul_monomial, one_mul]
    have hadd : Finsupp.single u 1 + (m - Finsupp.single u 1) = m := by
      ext w
      by_cases hw : w = u
      · subst hw; simp; omega
      · simp [hw]
    rw [hadd]
  obtain ⟨Q, hQ⟩ := hXdvd
  refine ⟨ψ Q, ?_⟩
  have h1 := congrArg ψ hQ
  rw [hψφ, map_mul] at h1
  simpa [ψ, Function.update_self] using h1

/-- Degree of `X u - X v` in `u` is `1` when `u ≠ v`. -/
theorem degreeOf_X_sub_X_left {σ : Type*} [DecidableEq σ] {u v : σ} (huv : u ≠ v) :
    (X u - X v : MvPolynomial σ K).degreeOf u = 1 := by
  have hle : (X u - X v : MvPolynomial σ K).degreeOf u ≤ 1 := by
    rw [sub_eq_add_neg]
    refine (degreeOf_add_le u _ _).trans ?_
    have h1 : (X u : MvPolynomial σ K).degreeOf u = 1 := by simp [X, degreeOf_monomial_eq]
    have h2 : (X v : MvPolynomial σ K).degreeOf u = 0 := by simp [X, degreeOf_monomial_eq, huv.symm]
    rw [degreeOf_neg, h1, h2]
    simp
  have hge : 1 ≤ (X u - X v : MvPolynomial σ K).degreeOf u := by
    have hmem : Finsupp.single u 1 ∈ (X u - X v : MvPolynomial σ K).support := by
      rw [mem_support_iff, coeff_sub, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
      have hne : Finsupp.single v (1 : ℕ) ≠ Finsupp.single u 1 := fun h ↦
        huv ((Finsupp.single_left_injective one_ne_zero h).symm)
      simp [hne]
    have h1 := monomial_le_degreeOf u hmem
    simpa using h1
  omega

/-- `X u - X v ≠ 0` when `u ≠ v`. -/
theorem X_sub_X_ne_zero {σ : Type*} [DecidableEq σ] {u v : σ} (huv : u ≠ v) :
    (X u - X v : MvPolynomial σ K) ≠ 0 := by
  intro h0
  have hd := degreeOf_X_sub_X_left (K := K) huv
  rw [h0, degreeOf_zero] at hd
  omega

/-- **Multiaffine No-2-Star:** If `F.degreeOf a ≤ 1` and `F` vanishes on both `X a = X b`
and `X a = X c` (`a, b, c` pairwise distinct), then `F = 0`. -/
theorem not_two_star_of_multiaffine {σ : Type*} [DecidableEq σ] [Infinite K]
    {F : MvPolynomial σ K} {a b c : σ} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hdeg : F.degreeOf a ≤ 1)
    (h1 : ∀ f : σ → K, f a = f b → eval f F = 0)
    (h2 : ∀ f : σ → K, f a = f c → eval f F = 0) :
    F = 0 := by
  obtain ⟨Q, hQ⟩ := sub_X_dvd_of_eval_eq_zero hab h1
  by_contra hFne
  have hQne : Q ≠ 0 := fun h0 ↦ hFne (by rw [hQ, h0, mul_zero])
  have hXne : (X a - X b : MvPolynomial σ K) ≠ 0 := X_sub_X_ne_zero hab
  have hdegQ : Q.degreeOf a = 0 := by
    have hm := degreeOf_mul_eq hXne hQne (n := a)
    rw [← hQ, degreeOf_X_sub_X_left hab] at hm
    omega
  have hmul0 : (X c - X b : MvPolynomial σ K) * Q = 0 := by
    apply mv_eq_zero_of_eval_eq_zero
    intro f
    have h0 := h2 (Function.update f a (f c)) (by simp [Function.update_self, Function.update_of_ne hac.symm])
    rw [hQ, map_mul, map_sub, eval_X, eval_X, Function.update_self,
      Function.update_of_ne hab.symm] at h0
    have hQeq : eval (Function.update f a (f c)) Q = eval f Q := by
      have hu1 := eval_update_of_degreeOf_le_one (by omega : Q.degreeOf a ≤ 1) f (f c)
      have hu2 := eval_update_of_degreeOf_le_one (by omega : Q.degreeOf a ≤ 1) f (f a)
      rw [Function.update_eq_self] at hu2
      have hp0 : pderiv a Q = 0 :=
        pderiv_eq_zero_of_notMem_vars (by rw [mem_vars_iff_degreeOf_ne_zero]; omega)
      rw [hp0, map_zero, mul_zero, zero_add] at hu1 hu2
      rw [hu1, ← hu2]
    rw [hQeq] at h0
    simpa [map_mul, map_sub, eval_X] using h0
  rcases mul_eq_zero.mp hmul0 with hcb | hQ0
  · exact X_sub_X_ne_zero hbc.symm hcb
  · exact hQne hQ0

/-- `(X v - C c)` cannot divide an irreducible full-support polynomial `P` on `Vertex 4`. -/
theorem not_X_sub_C_dvd_of_irreducible_fullSupport {P : MvPolynomial (Vertex 4) K}
    (hIrr : Irreducible P) (hFS : FullSupport P) (v : Vertex 4) (c : K) :
    ¬ (X v - C c : MvPolynomial (Vertex 4) K) ∣ P := by
  rintro ⟨Q, hQ⟩
  have hXnu : ¬ IsUnit (X v - C c : MvPolynomial (Vertex 4) K) := by
    intro hu
    have h0 := hu.map (MvPolynomial.eval (fun _ : Vertex 4 ↦ c))
    simp at h0
  have hQu : IsUnit Q := (hIrr.isUnit_or_isUnit hQ).resolve_left hXnu
  have hQdeg : Q.totalDegree = 0 := by
    obtain ⟨u, hu⟩ := hQu
    have hmul : Q * (u⁻¹ : (MvPolynomial (Vertex 4) K)ˣ) = 1 := by
      rw [← hu]; exact Units.mul_inv u
    have hQne : Q ≠ 0 := by rw [← hu]; exact Units.ne_zero u
    have hinvne : ((u⁻¹ : (MvPolynomial (Vertex 4) K)ˣ) : MvPolynomial (Vertex 4) K) ≠ 0 :=
      Units.ne_zero u⁻¹
    by_contra hpos
    have hpos' : 0 < Q.totalDegree := Nat.pos_of_ne_zero hpos
    rw [MvPolynomial.totalDegree] at hpos'
    obtain ⟨m, hm, hmpos⟩ : ∃ m ∈ Q.support, 0 < m.sum (fun _ e ↦ e) := by
      by_contra hall; push Not at hall
      have := Finset.sup_le fun m hm ↦ hall m hm
      omega
    obtain ⟨w, hwm⟩ : ∃ w, w ∈ m.support := by
      by_contra hempty
      have hm0 : m = 0 := Finsupp.support_eq_empty.mp
        (Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦ hempty ⟨w, hw⟩)
      simp [hm0] at hmpos
    have hdeg_pos : 0 < Q.degreeOf w :=
      lt_of_lt_of_le (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hwm))
        (monomial_le_degreeOf w hm)
    have hmul_deg := degreeOf_mul_eq hQne hinvne (n := w)
    rw [hmul, degreeOf_one] at hmul_deg
    omega
  have hQC : Q = C (Q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hQdeg
  let w : Vertex 4 := vertexComplement v
  have hwv : w ≠ v := by
    intro h
    have h0 := congrFun h 0
    simp only [w, vertexComplement] at h0
    cases hvi : v 0 <;> simp [hvi] at h0
  have hnot : w ∉ P.vars := by
    rw [hQ, hQC]
    intro hw
    have h1 := vars_mul (X v - C c) (C (Q.coeff 0)) hw
    rw [vars_C, Finset.union_empty, sub_eq_add_neg] at h1
    have h2 := vars_add_subset (X v : MvPolynomial (Vertex 4) K) (-C c) h1
    rw [vars_neg] at h2
    simp [vars_X, vars_C, hwv] at h2
  exact hnot (hFS w)

/-- **Bad-Slot No-2-Star:** If `m ∈ bad_M` with literal constant `c : K`, then no two distinct
hyperplanes `X a = X b` and `X a = X d` (with `a, b, d` distinct and disjoint from `{top4V, lagW3 m}`)
can both force `A|_{y_m = c} = 0 ∧ B|_{y_m = c} = 0`. -/
theorem not_two_star_of_bad [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hIrr : Irreducible P) (hFS : FullSupport P) (hMA : IsMultiAffine P)
    {m : Fin 4} {c : K} {a b d : Vertex 4}
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (ha_m : a ≠ lagW3 m) (hb_m : b ≠ lagW3 m) (hd_m : d ≠ lagW3 m)
    (h1 : ∀ f : Vertex 4 → K, f (lagW3 m) = c → f a = f b →
      eval f (pderiv top4V P) = 0 ∧ eval f (topFreeB P) = 0)
    (h2 : ∀ f : Vertex 4 → K, f (lagW3 m) = c → f a = f d →
      eval f (pderiv top4V P) = 0 ∧ eval f (topFreeB P) = 0) :
    False := by
  let Pc : MvPolynomial (Vertex 4) K :=
    aeval (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K) (lagW3 m) (C c)) P
  have hPc_eval (f : Vertex 4 → K) : eval f Pc = eval (Function.update f (lagW3 m) c) P := by
    rw [eval_aeval_eq]
    congr 2; funext v
    by_cases hv : v = lagW3 m
    · subst hv; simp [Function.update_self]
    · simp [Function.update_of_ne hv]
  have hPc_deg : Pc.degreeOf a ≤ 1 := by
    classical
    unfold Pc
    rw [eq_sum_sqExp_of_multiaffine hMA, map_sum]
    refine (degreeOf_sum_le a _ _).trans (Finset.sup_le fun S _ ↦ ?_)
    rw [map_mul, aeval_C, algebraMap_eq, map_prod]
    refine (degreeOf_C_mul_le _ a _).trans ?_
    let φ : MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial (Vertex 4) K :=
      aeval (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K) (lagW3 m) (C c))
    change (∏ u ∈ S, φ (X u)).degreeOf a ≤ 1
    by_cases hmS : lagW3 m ∈ S
    · rw [← Finset.mul_prod_erase S _ hmS]
      have hφm : φ (X (lagW3 m)) = C c := by simp [φ]
      rw [hφm]
      refine (degreeOf_C_mul_le _ a _).trans ?_
      have hpeq : (∏ u ∈ S.erase (lagW3 m), φ (X u)) =
          ∏ u ∈ S.erase (lagW3 m), (X u : MvPolynomial (Vertex 4) K) :=
        Finset.prod_congr rfl fun u hu ↦ by
          have hun : u ≠ lagW3 m := (Finset.mem_erase.mp hu).1
          simp [φ, hun]
      rw [hpeq, ← monomial_sqExp, degreeOf_monomial_eq _ _ one_ne_zero, sqExp_apply]
      split_ifs <;> omega
    · have hpeq : (∏ u ∈ S, φ (X u)) = ∏ u ∈ S, (X u : MvPolynomial (Vertex 4) K) :=
        Finset.prod_congr rfl fun u hu ↦ by
          have hun : u ≠ lagW3 m := fun h ↦ hmS (h ▸ hu)
          simp [φ, hun]
      rw [hpeq, ← monomial_sqExp, degreeOf_monomial_eq _ _ one_ne_zero, sqExp_apply]
      split_ifs <;> omega
  have hPc_zero : Pc = 0 := by
    refine not_two_star_of_multiaffine hab had hbd hPc_deg ?_ ?_
    · intro f hfab
      rw [hPc_eval, eval_top_decomp hMA]
      have hf1 := h1 (Function.update f (lagW3 m) c) (Function.update_self _ _ _)
        (by simp [Function.update_of_ne ha_m, Function.update_of_ne hb_m, hfab])
      rw [hf1.1, hf1.2]; ring
    · intro f hfad
      rw [hPc_eval, eval_top_decomp hMA]
      have hf2 := h2 (Function.update f (lagW3 m) c) (Function.update_self _ _ _)
        (by simp [Function.update_of_ne ha_m, Function.update_of_ne hd_m, hfad])
      rw [hf2.1, hf2.2]; ring
  have hdvd : (X (lagW3 m) - C c : MvPolynomial (Vertex 4) K) ∣ P := by
    apply X_sub_C_dvd_of_eval_eq_zero
    intro f hfm
    have h0 := congrArg (eval f) hPc_zero
    rw [map_zero, hPc_eval, ← hfm, Function.update_eq_self] at h0
    exact h0
  exact not_X_sub_C_dvd_of_irreducible_fullSupport hIrr hFS (lagW3 m) c hdvd

/-- For multiaffine `P`, `solveWronskian P v₀` has degree `≤ 2` in every vertex `w`. -/
theorem degreeOf_solveWronskian_le_two {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (v₀ w : Vertex 4) :
    (solveWronskian P v₀).degreeOf w ≤ 2 := by
  have hAMA := isMultiAffine_pderiv_top4V hMA
  have hBMA := isMultiAffine_topFreeB hMA
  have hdAMA : IsMultiAffine (pderiv v₀ (pderiv top4V P)) :=
    fun u ↦ (degreeOf_pderiv_le' v₀ u _).trans (hAMA u)
  have hdBMA : IsMultiAffine (pderiv v₀ (topFreeB P)) :=
    fun u ↦ (degreeOf_pderiv_le' v₀ u _).trans (hBMA u)
  unfold solveWronskian
  rw [sub_eq_add_neg]
  refine (degreeOf_add_le w _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_mul_le w _ _).trans ?_
    have := hBMA w; have := hdAMA w; omega
  · rw [degreeOf_neg]
    refine (degreeOf_mul_le w _ _).trans ?_
    have := hdBMA w; have := hAMA w; omega

/-- **Degree-2 No-3-Star:** If `F.degreeOf a ≤ 2` and `F` vanishes on `X a = X b₁`,
`X a = X b₂`, and `X a = X b₃` (`a, b₁, b₂, b₃` pairwise distinct), then `F = 0`. -/
theorem not_three_star_of_degreeOf_le_two {σ : Type*} [DecidableEq σ] [Infinite K]
    {F : MvPolynomial σ K} {a b₁ b₂ b₃ : σ}
    (hab1 : a ≠ b₁) (hab2 : a ≠ b₂) (hab3 : a ≠ b₃)
    (hb12 : b₁ ≠ b₂) (hb13 : b₁ ≠ b₃) (hb23 : b₂ ≠ b₃)
    (hdeg : F.degreeOf a ≤ 2)
    (h1 : ∀ f : σ → K, f a = f b₁ → eval f F = 0)
    (h2 : ∀ f : σ → K, f a = f b₂ → eval f F = 0)
    (h3 : ∀ f : σ → K, f a = f b₃ → eval f F = 0) :
    F = 0 := by
  obtain ⟨Q₁, hQ₁⟩ := sub_X_dvd_of_eval_eq_zero hab1 h1
  by_contra hFne
  have hQ₁ne : Q₁ ≠ 0 := fun h0 ↦ hFne (by rw [hQ₁, h0, mul_zero])
  have hdegQ₁ : Q₁.degreeOf a ≤ 1 := by
    have hm := degreeOf_mul_eq (X_sub_X_ne_zero hab1) hQ₁ne (n := a)
    rw [← hQ₁, degreeOf_X_sub_X_left hab1] at hm
    omega
  -- Prove `aeval (update X a (X b₂)) Q₁ = 0` and `aeval (update X a (X b₃)) Q₁ = 0`
  -- by multiplying by `(X b₂ - X b₁)` / `(X b₃ - X b₁)` in the integral domain!
  have hvanQ₁ : ∀ b : σ, a ≠ b → b₁ ≠ b →
      (∀ f : σ → K, f a = f b → eval f F = 0) →
      (∀ f : σ → K, f a = f b → eval f Q₁ = 0) := by
    intro b hab hb1b hFb
    let Qsub : MvPolynomial σ K := aeval (Function.update (X : σ → MvPolynomial σ K) a (X b)) Q₁
    have hmul : (X b - X b₁ : MvPolynomial σ K) * Qsub = 0 := by
      apply mv_eq_zero_of_eval_eq_zero
      intro f
      have hfb := hFb (Function.update f a (f b))
        (by simp [Function.update_self, Function.update_of_ne hab.symm])
      rw [hQ₁, map_mul, map_sub, eval_X, eval_X, Function.update_self,
        Function.update_of_ne hab1.symm] at hfb
      have hQsub_ev : eval f Qsub = eval (Function.update f a (f b)) Q₁ := by
        rw [eval_aeval_eq]; congr 2; funext w
        by_cases hw : w = a
        · subst hw; simp [Function.update_self]
        · simp [Function.update_of_ne hw]
      rw [map_mul, map_sub, eval_X, eval_X, hQsub_ev]
      exact hfb
    have hQsub0 : Qsub = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (X_sub_X_ne_zero hb1b.symm)
    intro f hfab
    have h0 := congrArg (eval f) hQsub0
    rw [map_zero, eval_aeval_eq] at h0
    have harg : (fun w ↦ eval f (Function.update (X : σ → MvPolynomial σ K) a (X b) w)) = f := by
      funext w; by_cases hw : w = a
      · subst hw; simp [Function.update_self, hfab]
      · simp [Function.update_of_ne hw]
    rwa [harg] at h0
  exact hQ₁ne (not_two_star_of_multiaffine hab2 hab3 hb23 hdegQ₁
    (hvanQ₁ b₂ hab2 hb12 h2) (hvanQ₁ b₃ hab3 hb13 h3))

/-- **Solve-Wronskian No-3-Star:** For irreducible, full-support, multiaffine `P` and `v₀ ≠ top4V`,
`solveWronskian P v₀` CANNOT vanish on three hyperplanes sharing a vertex `a`. -/
theorem not_three_star_of_solveWronskian [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hIrr : Irreducible P) (hFS : FullSupport P) (hMA : IsMultiAffine P)
    {v₀ : Vertex 4} (hv₀ : v₀ ≠ top4V)
    {a b₁ b₂ b₃ : Vertex 4}
    (hab1 : a ≠ b₁) (hab2 : a ≠ b₂) (hab3 : a ≠ b₃)
    (hb12 : b₁ ≠ b₂) (hb13 : b₁ ≠ b₃) (hb23 : b₂ ≠ b₃)
    (h1 : ∀ f : Vertex 4 → K, f a = f b₁ → eval f (solveWronskian P v₀) = 0)
    (h2 : ∀ f : Vertex 4 → K, f a = f b₂ → eval f (solveWronskian P v₀) = 0)
    (h3 : ∀ f : Vertex 4 → K, f a = f b₃ → eval f (solveWronskian P v₀) = 0) :
    False :=
  solveWronskian_ne_zero hIrr hFS hMA hv₀
    (not_three_star_of_degreeOf_le_two hab1 hab2 hab3 hb12 hb13 hb23
      (degreeOf_solveWronskian_le_two hMA v₀ a) h1 h2 h3)

end StarObstructions

/-! ## Section 2: 3-Variable Multiaffine Vandermonde Theorem (`vandermonde3_pair_indep`) -/

section Vandermonde3

variable {K : Type*} [Field K]

/-- Multiaffine predicate on `MvPolynomial (Fin 3) K`. -/
def IsMA3 (F : MvPolynomial (Fin 3) K) : Prop :=
  ∀ i : Fin 3, F.degreeOf i ≤ 1

/-- Standard 8 squarefree exponents on `Fin 3`. -/
private def e000 : Fin 3 →₀ ℕ := 0
private def e100 : Fin 3 →₀ ℕ := Finsupp.single 0 1
private def e010 : Fin 3 →₀ ℕ := Finsupp.single 1 1
private def e001 : Fin 3 →₀ ℕ := Finsupp.single 2 1
private def e110 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
private def e101 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1
private def e011 : Fin 3 →₀ ℕ := Finsupp.single 1 1 + Finsupp.single 2 1
private def e111 : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 2 1

/-- Explicit 8-term expansion of any multiaffine polynomial `F : MvPolynomial (Fin 3) K`. -/
private theorem ma3_expand {F : MvPolynomial (Fin 3) K} (hF : IsMA3 F) :
    F = C (F.coeff e000) +
        C (F.coeff e100) * X 0 + C (F.coeff e010) * X 1 + C (F.coeff e001) * X 2 +
        C (F.coeff e110) * X 0 * X 1 + C (F.coeff e101) * X 0 * X 2 +
        C (F.coeff e011) * X 1 * X 2 + C (F.coeff e111) * X 0 * X 1 * X 2 := by
  ext m
  have hX (a b c : ℕ) (r : K) :
      (C r * X 0 ^ a * X 1 ^ b * X 2 ^ c : MvPolynomial (Fin 3) K).coeff m =
      if m = Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c then r else 0 := by
    have hmon : (C r * X 0 ^ a * X 1 ^ b * X 2 ^ c : MvPolynomial (Fin 3) K) =
        monomial (Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c) r := by
      simp [X, monomial_pow, C_mul_monomial]
    rw [hmon, coeff_monomial]; by_cases h : m = Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c
    · subst h; simp
    · simp [h, Ne.symm h]
  have hexp (a b c : ℕ) :
      m = Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c ↔
      m 0 = a ∧ m 1 = b ∧ m 2 = c := by
    constructor
    · intro h; subst h; simp
    · rintro ⟨h0, h1, h2⟩; ext i; fin_cases i <;> simp [h0, h1, h2]
  have hC0 : (C (F.coeff e000) : MvPolynomial (Fin 3) K) =
      C (F.coeff e000) * X 0 ^ 0 * X 1 ^ 0 * X 2 ^ 0 := by ring
  have h100 : (C (F.coeff e100) * X 0 : MvPolynomial (Fin 3) K) =
      C (F.coeff e100) * X 0 ^ 1 * X 1 ^ 0 * X 2 ^ 0 := by ring
  have h010 : (C (F.coeff e010) * X 1 : MvPolynomial (Fin 3) K) =
      C (F.coeff e010) * X 0 ^ 0 * X 1 ^ 1 * X 2 ^ 0 := by ring
  have h001 : (C (F.coeff e001) * X 2 : MvPolynomial (Fin 3) K) =
      C (F.coeff e001) * X 0 ^ 0 * X 1 ^ 0 * X 2 ^ 1 := by ring
  have h110 : (C (F.coeff e110) * X 0 * X 1 : MvPolynomial (Fin 3) K) =
      C (F.coeff e110) * X 0 ^ 1 * X 1 ^ 1 * X 2 ^ 0 := by ring
  have h101 : (C (F.coeff e101) * X 0 * X 2 : MvPolynomial (Fin 3) K) =
      C (F.coeff e101) * X 0 ^ 1 * X 1 ^ 0 * X 2 ^ 1 := by ring
  have h011 : (C (F.coeff e011) * X 1 * X 2 : MvPolynomial (Fin 3) K) =
      C (F.coeff e011) * X 0 ^ 0 * X 1 ^ 1 * X 2 ^ 1 := by ring
  have h111 : (C (F.coeff e111) * X 0 * X 1 * X 2 : MvPolynomial (Fin 3) K) =
      C (F.coeff e111) * X 0 ^ 1 * X 1 ^ 1 * X 2 ^ 1 := by ring
  rw [hC0, h100, h010, h001, h110, h101, h011, h111]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hX, hexp]
  by_cases hm : m ∈ F.support
  · have h0 : m 0 ≤ 1 := (monomial_le_degreeOf 0 hm).trans (hF 0)
    have h1 : m 1 ≤ 1 := (monomial_le_degreeOf 1 hm).trans (hF 1)
    have h2 : m 2 ≤ 1 := (monomial_le_degreeOf 2 hm).trans (hF 2)
    have hmeq : m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) + Finsupp.single 2 (m 2) := by
      ext i; fin_cases i <;> simp
    have hm0 : m 0 = 0 ∨ m 0 = 1 := by omega
    have hm1 : m 1 = 0 ∨ m 1 = 1 := by omega
    have hm2 : m 2 = 0 ∨ m 2 = 1 := by omega
    rcases hm0 with h0' | h0' <;> rcases hm1 with h1' | h1' <;> rcases hm2 with h2' | h2' <;>
    · simp only [h0', h1', h2', and_self, and_false, false_and, ↓reduceIte, add_zero, zero_add,
        Nat.zero_ne_one, Nat.one_ne_zero]
      apply congrArg F.coeff
      ext i; fin_cases i <;> simp [h0', h1', h2', e000, e100, e010, e001, e110, e101, e011, e111]
  · have hF0 : F.coeff m = 0 := notMem_support_iff.mp hm
    rw [hF0]
    have hkill (e : Fin 3 →₀ ℕ) (a b c : ℕ) (he : e 0 = a ∧ e 1 = b ∧ e 2 = c) :
        (if m 0 = a ∧ m 1 = b ∧ m 2 = c then F.coeff e else 0) = 0 := by
      split_ifs with h
      · have hme : m = e := by ext i; fin_cases i <;> simp [h.1, h.2.1, h.2.2, he.1, he.2.1, he.2.2]
        rw [← hme, hF0]
      · rfl
    rw [hkill e000 0 0 0 (by simp [e000]), hkill e100 1 0 0 (by simp [e100]),
        hkill e010 0 1 0 (by simp [e010]), hkill e001 0 0 1 (by simp [e001]),
        hkill e110 1 1 0 (by simp [e110]), hkill e101 1 0 1 (by simp [e101]),
        hkill e011 0 1 1 (by simp [e011]), hkill e111 1 1 1 (by simp [e111])]
    simp

/-- Helper: extracting the `(a, b, c)` monomial coefficient of a polynomial identity in `Fin 3`. -/
private def exp3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

/-- Helper: building a multiaffine polynomial from its 8 coefficients. -/
private def mkMA3 (c0 cx cy cz cxy cxz cyz cxyz : K) : MvPolynomial (Fin 3) K :=
  C c0 + C cx * X 0 + C cy * X 1 + C cz * X 2 +
  C cxy * X 0 * X 1 + C cxz * X 0 * X 2 + C cyz * X 1 * X 2 + C cxyz * X 0 * X 1 * X 2

private lemma eval_mkMA3 (c0 cx cy cz cxy cxz cyz cxyz : K) (f : Fin 3 → K) :
    eval f (mkMA3 c0 cx cy cz cxy cxz cyz cxyz) =
    c0 + cx * f 0 + cy * f 1 + cz * f 2 +
    cxy * f 0 * f 1 + cxz * f 0 * f 2 + cyz * f 1 * f 2 + cxyz * f 0 * f 1 * f 2 := by
  simp [mkMA3]

private lemma coeff_mkMA3_mul_mkMA3
    (a0 ax ay az axy axz ayz axyz b0 bx by_ bz bxy bxz byz bxyz : K) (i j k : ℕ) :
    (mkMA3 a0 ax ay az axy axz ayz axyz * mkMA3 b0 bx by_ bz bxy bxz byz bxyz).coeff (exp3 i j k) =
    (if i = 0 ∧ j = 0 ∧ k = 0 then a0 * b0 else 0) +
    (if i = 1 ∧ j = 0 ∧ k = 0 then a0 * bx + ax * b0 else 0) +
    (if i = 0 ∧ j = 1 ∧ k = 0 then a0 * by_ + ay * b0 else 0) +
    (if i = 0 ∧ j = 0 ∧ k = 1 then a0 * bz + az * b0 else 0) +
    (if i = 2 ∧ j = 0 ∧ k = 0 then ax * bx else 0) +
    (if i = 0 ∧ j = 2 ∧ k = 0 then ay * by_ else 0) +
    (if i = 0 ∧ j = 0 ∧ k = 2 then az * bz else 0) +
    (if i = 1 ∧ j = 1 ∧ k = 0 then a0 * bxy + ax * by_ + ay * bx + axy * b0 else 0) +
    (if i = 1 ∧ j = 0 ∧ k = 1 then a0 * bxz + ax * bz + az * bx + axz * b0 else 0) +
    (if i = 0 ∧ j = 1 ∧ k = 1 then a0 * byz + ay * bz + az * by_ + ayz * b0 else 0) +
    (if i = 2 ∧ j = 1 ∧ k = 0 then ax * bxy + axy * bx else 0) +
    (if i = 1 ∧ j = 2 ∧ k = 0 then ay * bxy + axy * by_ else 0) +
    (if i = 2 ∧ j = 0 ∧ k = 1 then ax * bxz + axz * bx else 0) +
    (if i = 1 ∧ j = 0 ∧ k = 2 then az * bxz + axz * bz else 0) +
    (if i = 0 ∧ j = 2 ∧ k = 1 then ay * byz + ayz * by_ else 0) +
    (if i = 0 ∧ j = 1 ∧ k = 2 then az * byz + ayz * bz else 0) +
    (if i = 1 ∧ j = 1 ∧ k = 1 then
      a0 * bxyz + ax * byz + ay * bxz + az * bxy +
      axy * bz + axz * by_ + ayz * bx + axyz * b0 else 0) +
    (if i = 0 ∧ j = 2 ∧ k = 2 then ayz * byz else 0) +
    (if i = 1 ∧ j = 2 ∧ k = 2 then ayz * bxyz + axyz * byz else 0) +
    (if i = 2 ∧ j = 0 ∧ k = 2 then axz * bxz else 0) +
    (if i = 2 ∧ j = 2 ∧ k = 0 then axy * bxy else 0) +
    (if i = 2 ∧ j = 1 ∧ k = 1 then ax * bxyz + axy * bxz + axz * bxy + axyz * bx else 0) +
    (if i = 1 ∧ j = 2 ∧ k = 1 then ay * bxyz + axy * byz + ayz * bxy + axyz * by_ else 0) +
    (if i = 1 ∧ j = 1 ∧ k = 2 then az * bxyz + axz * byz + ayz * bxz + axyz * bz else 0) +
    (if i = 2 ∧ j = 2 ∧ k = 1 then axy * bxyz + axyz * bxy else 0) +
    (if i = 2 ∧ j = 1 ∧ k = 2 then axz * bxyz + axyz * bxz else 0) +
    (if i = 2 ∧ j = 2 ∧ k = 2 then axyz * bxyz else 0) := by
  have hprod :
      mkMA3 a0 ax ay az axy axz ayz axyz * mkMA3 b0 bx by_ bz bxy bxz byz bxyz =
      monomial (exp3 0 0 0) (a0 * b0) +
      monomial (exp3 1 0 0) (a0 * bx + ax * b0) +
      monomial (exp3 0 1 0) (a0 * by_ + ay * b0) +
      monomial (exp3 0 0 1) (a0 * bz + az * b0) +
      monomial (exp3 2 0 0) (ax * bx) +
      monomial (exp3 0 2 0) (ay * by_) +
      monomial (exp3 0 0 2) (az * bz) +
      monomial (exp3 1 1 0) (a0 * bxy + ax * by_ + ay * bx + axy * b0) +
      monomial (exp3 1 0 1) (a0 * bxz + ax * bz + az * bx + axz * b0) +
      monomial (exp3 0 1 1) (a0 * byz + ay * bz + az * by_ + ayz * b0) +
      monomial (exp3 2 1 0) (ax * bxy + axy * bx) +
      monomial (exp3 1 2 0) (ay * bxy + axy * by_) +
      monomial (exp3 2 0 1) (ax * bxz + axz * bx) +
      monomial (exp3 1 0 2) (az * bxz + axz * bz) +
      monomial (exp3 0 2 1) (ay * byz + ayz * by_) +
      monomial (exp3 0 1 2) (az * byz + ayz * bz) +
      monomial (exp3 1 1 1) (a0 * bxyz + ax * byz + ay * bxz + az * bxy +
        axy * bz + axz * by_ + ayz * bx + axyz * b0) +
      monomial (exp3 0 2 2) (ayz * byz) +
      monomial (exp3 1 2 2) (ayz * bxyz + axyz * byz) +
      monomial (exp3 2 0 2) (axz * bxz) +
      monomial (exp3 2 2 0) (axy * bxy) +
      monomial (exp3 2 1 1) (ax * bxyz + axy * bxz + axz * bxy + axyz * bx) +
      monomial (exp3 1 2 1) (ay * bxyz + axy * byz + ayz * bxy + axyz * by_) +
      monomial (exp3 1 1 2) (az * bxyz + axz * byz + ayz * bxz + axyz * bz) +
      monomial (exp3 2 2 1) (axy * bxyz + axyz * bxy) +
      monomial (exp3 2 1 2) (axz * bxyz + axyz * bxz) +
      monomial (exp3 2 2 2) (axyz * bxyz) := by
    have hmon (u v w : ℕ) (r : K) :
        monomial (exp3 u v w) r = C r * X 0 ^ u * X 1 ^ v * X 2 ^ w := by
      simp [exp3, X, monomial_pow, C_mul_monomial]
    simp only [hmon, mkMA3, map_add, map_mul]
    ring
  rw [hprod]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial]
  have hexp (u v w : ℕ) : exp3 u v w = exp3 i j k ↔ i = u ∧ j = v ∧ k = w := by
    constructor
    · intro h
      have h0 := congrArg (fun d : Fin 3 →₀ ℕ ↦ d 0) h
      have h1 := congrArg (fun d : Fin 3 →₀ ℕ ↦ d 1) h
      have h2 := congrArg (fun d : Fin 3 →₀ ℕ ↦ d 2) h
      simp [exp3] at h0 h1 h2
      exact ⟨h0.symm, h1.symm, h2.symm⟩
    · rintro ⟨rfl, rfl, rfl⟩; rfl
  simp only [hexp]

private lemma coeff_vand3 (c0 : K) (i j k : ℕ) :
    (C c0 * (X 0 - X 1) * (X 0 - X 2) * (X 1 - X 2) : MvPolynomial (Fin 3) K).coeff (exp3 i j k) =
    (if i = 2 ∧ j = 1 ∧ k = 0 then c0 else 0) +
    (if i = 1 ∧ j = 2 ∧ k = 0 then -c0 else 0) +
    (if i = 2 ∧ j = 0 ∧ k = 1 then -c0 else 0) +
    (if i = 1 ∧ j = 0 ∧ k = 2 then c0 else 0) +
    (if i = 0 ∧ j = 2 ∧ k = 1 then c0 else 0) +
    (if i = 0 ∧ j = 1 ∧ k = 2 then -c0 else 0) := by
  have h : (C c0 * (X 0 - X 1) * (X 0 - X 2) * (X 1 - X 2) : MvPolynomial (Fin 3) K) =
      monomial (exp3 2 1 0) c0 + monomial (exp3 1 2 0) (-c0) +
      monomial (exp3 2 0 1) (-c0) + monomial (exp3 1 0 2) c0 +
      monomial (exp3 0 2 1) c0 + monomial (exp3 0 1 2) (-c0) := by
    have hmon (u v w : ℕ) (r : K) :
        monomial (exp3 u v w) r = C r * X 0 ^ u * X 1 ^ v * X 2 ^ w := by
      simp [exp3, X, monomial_pow, C_mul_monomial]
    simp only [hmon, map_neg]
    ring
  rw [h]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_monomial]
  have hexp (u v w : ℕ) : exp3 u v w = exp3 i j k ↔ i = u ∧ j = v ∧ k = w := by
    constructor
    · intro h'
      have h0 := congrArg (fun d : Fin 3 →₀ ℕ ↦ d 0) h'
      have h1 := congrArg (fun d : Fin 3 →₀ ℕ ↦ d 1) h'
      have h2 := congrArg (fun d : Fin 3 →₀ ℕ ↦ d 2) h'
      simp [exp3] at h0 h1 h2
      exact ⟨h0.symm, h1.symm, h2.symm⟩
    · rintro ⟨rfl, rfl, rfl⟩; rfl
  simp only [hexp]

/-- Core algebraic step of Case B (`a1y = a1z = b0x = 0`) in normalized Vandermonde:
shows `B₀ = (X 1 - X 2) * (C b0y + C b0xy * X 0)` and `B₁ = (X 1 - X 2) * (C (a1x * b0y) * X 0)`
with `a1x ≠ 0` and `b0y ≠ 0`! -/
private theorem vand3_caseB_factor
    {a0x a0y a0z a0xy a0xz a0yz a0xyz a1x a1xy a1xz a1yz a1xyz
     b0y b0z b0xy b0xz b0yz b0xyz b1x b1y b1z b1xy b1xz b1yz b1xyz c0 : K}
    (hc0 : c0 ≠ 0)
    (heq : mkMA3 0 a1x 0 0 a1xy a1xz a1yz a1xyz * mkMA3 0 0 b0y b0z b0xy b0xz b0yz b0xyz -
           mkMA3 1 a0x a0y a0z a0xy a0xz a0yz a0xyz * mkMA3 0 b1x b1y b1z b1xy b1xz b1yz b1xyz =
           C c0 * (X 0 - X 1) * (X 0 - X 2) * (X 1 - X 2)) :
    a1x ≠ 0 ∧ b0y ≠ 0 ∧
    mkMA3 0 0 b0y b0z b0xy b0xz b0yz b0xyz = (X 1 - X 2) * (C b0y + C b0xy * X 0) ∧
    mkMA3 0 b1x b1y b1z b1xy b1xz b1yz b1xyz = (X 1 - X 2) * (C (a1x * b0y) * X 0) := by
  have hcoeff (i j k : ℕ) := congrArg (fun p ↦ p.coeff (exp3 i j k)) heq
  simp only [coeff_sub, coeff_mkMA3_mul_mkMA3, coeff_vand3] at hcoeff
  have h100 := hcoeff 1 0 0; simp at h100
  have h010 := hcoeff 0 1 0; simp at h010
  have h001 := hcoeff 0 0 1; simp at h001
  have h110 := hcoeff 1 1 0; simp [h100, h010] at h110
  have h101 := hcoeff 1 0 1; simp [h100, h001] at h101
  have h011 := hcoeff 0 1 1; simp [h010, h001] at h011
  have h012 := hcoeff 0 1 2; simp [h001, h011] at h012
  have h021 := hcoeff 0 2 1; simp [h010, h011] at h021
  have h210 := hcoeff 2 1 0; simp [h100] at h210
  have h201 := hcoeff 2 0 1; simp [h100] at h201
  have h120 := hcoeff 1 2 0; simp [h010] at h120
  have h102 := hcoeff 1 0 2; simp [h001] at h102
  have h111 := hcoeff 1 1 1; simp [h100, h010, h001, h011] at h111
  have h022 := hcoeff 0 2 2; simp [h011] at h022
  have h122 := hcoeff 1 2 2; simp [h011] at h122
  -- From h021: `a1yz * b0y = c0`, so `a1yz ≠ 0` and `b0y ≠ 0`
  have ha1yz_ne : a1yz ≠ 0 := fun h ↦ hc0 (by rw [h, zero_mul] at h021; exact h021.symm)
  have hb0y_ne : b0y ≠ 0 := fun h ↦ hc0 (by rw [h, mul_zero] at h021; exact h021.symm)
  -- From h012 + h021: `a1yz * (b0z + b0y) = 0` ⇒ `b0z = -b0y`
  have hb0z : b0z = -b0y := by
    have hsum : a1yz * (b0z + b0y) = 0 := by linear_combination h012 + h021
    have h0 := (mul_eq_zero.mp hsum).resolve_left ha1yz_ne
    linear_combination h0
  -- From h110 & h101: `b1xy = a1x * b0y`, `b1xz = -a1x * b0y`
  have hb1xy : b1xy = a1x * b0y := by linear_combination -h110
  have hb1xz : b1xz = -(a1x * b0y) := by linear_combination -h101 + a1x * hb0z
  -- From h210: `a1x * (b0xy - a0x * b0y) = c0`, so `a1x ≠ 0`
  have ha1x_ne : a1x ≠ 0 := fun h ↦ hc0 (by
    have h' : a1x * b0xy - a0x * b1xy = c0 := by linear_combination h210
    rw [hb1xy, h] at h'; ring_nf at h'; exact h'.symm)
  -- From h210 + h201 + hb0z: `a1x * (b0xy + b0xz) = 0` ⇒ `b0xz = -b0xy`
  have hb0xz : b0xz = -b0xy := by
    have hsum : a1x * (b0xy + b0xz) = 0 := by
      linear_combination h210 + h201 + a0x * (hb1xy + hb1xz)
    have h0 := (mul_eq_zero.mp hsum).resolve_left ha1x_ne
    linear_combination h0
  -- From h022: `a1yz * b0yz = 0` ⇒ `b0yz = 0`
  have hb0yz : b0yz = 0 := h022.resolve_left ha1yz_ne
  -- From h120 and h102: `b0y * (a1xy - a0y * a1x) = -c0` and `b0y * (a1xz - a0z * a1x) = -c0`
  -- Plug into h111: `b1xyz = 0`!
  have ha1xy : b0y * (a1xy - a0y * a1x) = -c0 := by
    linear_combination h120 + a0y * hb1xy
  have ha1xz : b0y * (a1xz - a0z * a1x) = -c0 := by
    linear_combination -h102 - a0z * hb1xz + (a1xz * hb0z)
  have hb1xyz : b1xyz = 0 := by
    have h1 : b0y * b1xyz = 0 := by
      linear_combination b0y * (-h111) - b0y * a0y * hb1xz - b0y * a0z * hb1xy +
        b0y * a1x * hb0yz + b0y * a1xy * hb0z - b0y * ha1xy + b0y * ha1xz
    exact (mul_eq_zero.mp h1).resolve_left hb0y_ne
  -- From h122: `a1yz * b0xyz = 0` ⇒ `b0xyz = 0`!
  have hb0xyz : b0xyz = 0 := by
    have h1 : a1yz * b0xyz = 0 := by
      linear_combination h122 + a0yz * hb1xyz - a1xyz * hb0yz
    exact (mul_eq_zero.mp h1).resolve_left ha1yz_ne
  refine ⟨ha1x_ne, hb0y_ne, ?_, ?_⟩
  · unfold mkMA3
    rw [hb0z, hb0xz, hb0yz, hb0xyz]
    simp only [map_zero, map_neg, zero_mul, add_zero, zero_add]
    ring
  · unfold mkMA3
    rw [h100, h010, h001, h011, hb1xy, hb1xz, hb1xyz]
    simp only [map_zero, map_neg, zero_mul, add_zero, zero_add]
    ring

/-- The 3-variable pair-independence conclusion: for some `(i, j, k)` (a permutation of `0, 1, 2`),
on `f i = f j`, the `k`-Wronskian of `(A₀ + t A₁, B₀ + t B₁)` vanishes identically! -/
def Vand3PairIndep (A₀ A₁ B₀ B₁ : MvPolynomial (Fin 3) K) : Prop :=
  (∀ f : Fin 3 → K, f 1 = f 2 → ∀ t : K,
    eval f (pderiv 0 A₀ + C t * pderiv 0 A₁) * eval f (B₀ + C t * B₁) =
    eval f (pderiv 0 B₀ + C t * pderiv 0 B₁) * eval f (A₀ + C t * A₁)) ∨
  (∀ f : Fin 3 → K, f 0 = f 2 → ∀ t : K,
    eval f (pderiv 1 A₀ + C t * pderiv 1 A₁) * eval f (B₀ + C t * B₁) =
    eval f (pderiv 1 B₀ + C t * pderiv 1 B₁) * eval f (A₀ + C t * A₁)) ∨
  (∀ f : Fin 3 → K, f 0 = f 1 → ∀ t : K,
    eval f (pderiv 2 A₀ + C t * pderiv 2 A₁) * eval f (B₀ + C t * B₁) =
    eval f (pderiv 2 B₀ + C t * pderiv 2 B₁) * eval f (A₀ + C t * A₁))

/-- Permuting the 3 variables preserves `Vand3PairIndep`! -/
private theorem vand3PairIndep_of_rename (e : Equiv.Perm (Fin 3))
    {A₀ A₁ B₀ B₁ : MvPolynomial (Fin 3) K}
    (h : Vand3PairIndep (rename e A₀) (rename e A₁) (rename e B₀) (rename e B₁)) :
    Vand3PairIndep A₀ A₁ B₀ B₁ := by
  have hpd (k : Fin 3) (F : MvPolynomial (Fin 3) K) (f : Fin 3 → K) :
      eval (f ∘ e.symm) (pderiv (e k) (rename e F)) = eval f (pderiv k F) := by
    induction F using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p w ih =>
      simp only [map_mul, rename_X, Derivation.leibniz, smul_eq_mul, map_add, eval_rename, ih]
      have hcomp : (f ∘ e.symm) ∘ e = f := by funext i; simp
      rw [hcomp, pderiv_X, pderiv_X]
      have hiff : e w = e k ↔ w = k := e.injective.eq_iff
      by_cases hwk : w = k
      · subst hwk; simp
      · simp [hwk, hiff]
  have hev (F : MvPolynomial (Fin 3) K) (f : Fin 3 → K) :
      eval (f ∘ e.symm) (rename e F) = eval f F := by
    rw [eval_rename]
    have hcomp : (f ∘ e.symm) ∘ e = f := by funext i; simp
    rw [hcomp]
  have hcase (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (h0 : ∀ g : Fin 3 → K, g (e i) = g (e j) → ∀ t : K,
        eval g (pderiv (e k) (rename e A₀) + C t * pderiv (e k) (rename e A₁)) *
          eval g (rename e B₀ + C t * rename e B₁) =
        eval g (pderiv (e k) (rename e B₀) + C t * pderiv (e k) (rename e B₁)) *
          eval g (rename e A₀ + C t * rename e A₁)) :
      Vand3PairIndep A₀ A₁ B₀ B₁ := by
    have hmain : ∀ f : Fin 3 → K, f i = f j → ∀ t : K,
        eval f (pderiv k A₀ + C t * pderiv k A₁) * eval f (B₀ + C t * B₁) =
        eval f (pderiv k B₀ + C t * pderiv k B₁) * eval f (A₀ + C t * A₁) := by
      intro f hfij t
      have hg := h0 (f ∘ e.symm) (by simpa using hfij) t
      simp only [map_add, map_mul, eval_C, hpd, hev] at hg ⊢
      exact hg
    fin_cases k
    · have : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by fin_cases i <;> fin_cases j <;> simp_all
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl hmain
      · exact Or.inl (fun f h t ↦ hmain f h.symm t)
    · have : (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) := by fin_cases i <;> fin_cases j <;> simp_all
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl hmain)
      · exact Or.inr (Or.inl (fun f h t ↦ hmain f h.symm t))
    · have : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by fin_cases i <;> fin_cases j <;> simp_all
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr hmain)
      · exact Or.inr (Or.inr (fun f h t ↦ hmain f h.symm t))
  rcases h with h0 | h1 | h2
  · exact hcase (e.symm 1) (e.symm 2) (e.symm 0) (by simp) (by simp) (by simp) (by simpa using h0)
  · exact hcase (e.symm 0) (e.symm 2) (e.symm 1) (by simp) (by simp) (by simp) (by simpa using h1)
  · exact hcase (e.symm 0) (e.symm 1) (e.symm 2) (by simp) (by simp) (by simp) (by simpa using h2)

/-- Helper: `Vand3PairIndep` holds in Case B (`a1y = a1z = b0x = 0`) and Case C (`b0y = b0z = a1x = 0`). -/
private theorem vand3_normalized_caseB_or_C [Infinite K]
    {a0x a0y a0z a0xy a0xz a0yz a0xyz a1x a1xy a1xz a1yz a1xyz
     b0y b0z b0xy b0xz b0yz b0xyz b1x b1y b1z b1xy b1xz b1yz b1xyz c0 : K}
    (hc0 : c0 ≠ 0)
    (heq : mkMA3 0 a1x 0 0 a1xy a1xz a1yz a1xyz * mkMA3 0 0 b0y b0z b0xy b0xz b0yz b0xyz -
           mkMA3 1 a0x a0y a0z a0xy a0xz a0yz a0xyz * mkMA3 0 b1x b1y b1z b1xy b1xz b1yz b1xyz =
           C c0 * (X 0 - X 1) * (X 0 - X 2) * (X 1 - X 2)) :
    Vand3PairIndep
      (mkMA3 1 a0x a0y a0z a0xy a0xz a0yz a0xyz) (mkMA3 0 a1x 0 0 a1xy a1xz a1yz a1xyz)
      (mkMA3 0 0 b0y b0z b0xy b0xz b0yz b0xyz) (mkMA3 0 b1x b1y b1z b1xy b1xz b1yz b1xyz) ∧
    Vand3PairIndep
      (mkMA3 1 a0x a0y a0z a0xy a0xz a0yz a0xyz) (mkMA3 0 0 b0y b0z b0xy b0xz b0yz b0xyz)
      (mkMA3 0 a1x 0 0 a1xy a1xz a1yz a1xyz) (mkMA3 0 b1x b1y b1z b1xy b1xz b1yz b1xyz) := by
  obtain ⟨ha1x, hb0y, hB0, hB1⟩ := vand3_caseB_factor hc0 heq
  set A0 := mkMA3 1 a0x a0y a0z a0xy a0xz a0yz a0xyz
  set A1 := mkMA3 0 a1x 0 0 a1xy a1xz a1yz a1xyz
  set B0 := mkMA3 0 0 b0y b0z b0xy b0xz b0yz b0xyz
  set B1 := mkMA3 0 b1x b1y b1z b1xy b1xz b1yz b1xyz
  constructor
  · -- Case B: on `f 1 = f 2`, `B0, B1, ∂_0 B0, ∂_0 B1` all vanish!
    left
    intro f h12 t
    have hpB0 : pderiv 0 B0 = (X 1 - X 2) * C b0xy := by
      rw [hB0, Derivation.leibniz, map_sub, pderiv_X, pderiv_X, map_add, pderiv_C,
        Derivation.leibniz, pderiv_C, pderiv_X]
      simp [smul_eq_mul]
    have hpB1 : pderiv 0 B1 = (X 1 - X 2) * C (a1x * b0y) := by
      rw [hB1, Derivation.leibniz, map_sub, pderiv_X, pderiv_X, Derivation.leibniz, pderiv_C, pderiv_X]
      simp [smul_eq_mul]
    rw [hpB0, hpB1, hB0, hB1]
    simp [h12]
  · -- Case C (swapped `A1 ↔ B0`): on `f 0 = f 1`, `(b0y + b0xy x) * (A1 + t B1) = (a1x b0y x) * (A0 + t B0)`!
    right; right
    -- First show `(C b0y + C b0xy * X 0) * A1(x, x, z) = (C (a1x * b0y) * X 0) * A0(x, x, z)`
    -- as polynomials in `MvPolynomial (Fin 2) K` (`X 0 = x, X 1 = z`)!
    let sub : Fin 3 → MvPolynomial (Fin 2) K := ![X 0, X 0, X 1]
    have hrel0 : (C b0y + C b0xy * X 0) * aeval sub A1 =
        (C (a1x * b0y) * X 0) * aeval sub A0 := by
      have h0 : aeval sub (A1 * B0 - A0 * B1) = 0 := by
        rw [heq]; simp [sub]
      rw [hB0, hB1] at h0
      have hfac : (X 0 - X 1 : MvPolynomial (Fin 2) K) *
          ((C b0y + C b0xy * X 0) * aeval sub A1 - (C (a1x * b0y) * X 0) * aeval sub A0) = 0 := by
        simp only [map_sub, map_mul, map_add, aeval_C, algebraMap_eq, aeval_X, sub,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 ⊢
        linear_combination h0
      have hsub0 := (mul_eq_zero.mp hfac).resolve_left (X_sub_X_ne_zero (by decide : (0 : Fin 2) ≠ 1))
      exact sub_eq_zero.mp hsub0
    have hrel0_d : (C b0y + C b0xy * X 0) * pderiv 1 (aeval sub A1) =
        (C (a1x * b0y) * X 0) * pderiv 1 (aeval sub A0) := by
      have hd := congrArg (pderiv (1 : Fin 2)) hrel0
      simp only [Derivation.leibniz, map_add, pderiv_C, pderiv_X] at hd
      simpa [smul_eq_mul] using hd
    have hpd2_sub (F : MvPolynomial (Fin 3) K) :
        pderiv (1 : Fin 2) (aeval sub F) = aeval sub (pderiv 2 F) := by
      induction F using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p w ih =>
        simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, map_add, ih]
        fin_cases w <;> simp [sub, pderiv_X]
    rw [hpd2_sub A1, hpd2_sub A0] at hrel0_d
    -- Now check the Wronskian polynomial in `Fin 2` (`X 0 = x, X 1 = z`) for every fixed `t`!
    intro f h01 t
    let W2 : MvPolynomial (Fin 2) K :=
      aeval sub (pderiv 2 A0 + C t * pderiv 2 B0) * aeval sub (A1 + C t * B1) -
      aeval sub (pderiv 2 A1 + C t * pderiv 2 B1) * aeval sub (A0 + C t * B0)
    have hmulW : (C b0y + C b0xy * X 0 : MvPolynomial (Fin 2) K) * W2 = 0 := by
      have hB1_rel : (C b0y + C b0xy * X 0) * aeval sub B1 =
          (C (a1x * b0y) * X 0) * aeval sub B0 := by
        rw [hB0, hB1]
        simp only [map_mul, map_sub, map_add, aeval_C, algebraMap_eq, aeval_X, sub,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring
      have hB1_rel_d : (C b0y + C b0xy * X 0) * aeval sub (pderiv 2 B1) =
          (C (a1x * b0y) * X 0) * aeval sub (pderiv 2 B0) := by
        rw [← hpd2_sub B1, ← hpd2_sub B0]
        have hd := congrArg (pderiv (1 : Fin 2)) hB1_rel
        simp only [Derivation.leibniz, map_add, pderiv_C, pderiv_X] at hd
        simpa [smul_eq_mul] using hd
      dsimp only [W2]
      simp only [map_add, map_mul, aeval_C, algebraMap_eq]
      linear_combination
        (aeval sub (pderiv 2 A0) + C t * aeval sub (pderiv 2 B0)) * (hrel0 + C t * hB1_rel) -
        (aeval sub A0 + C t * aeval sub B0) * (hrel0_d + C t * hB1_rel_d)
    have hlin_ne : (C b0y + C b0xy * X 0 : MvPolynomial (Fin 2) K) ≠ 0 := by
      intro h0
      have hc := congrArg (eval (fun _ : Fin 2 ↦ (0 : K))) h0
      simp at hc
      exact hb0y hc
    have hW2_0 : W2 = 0 := (mul_eq_zero.mp hmulW).resolve_left hlin_ne
    have hev := congrArg (eval ![f 0, f 2]) hW2_0
    have hsub_ev (G : MvPolynomial (Fin 3) K) : eval ![f 0, f 2] (aeval sub G) = eval f G := by
      rw [eval_aeval_eq]; congr 2; funext i; fin_cases i <;> simp [sub, h01]
    simp only [W2, map_zero, map_sub, map_mul, hsub_ev] at hev
    exact sub_eq_zero.mp hev

/-- Normalized 3-variable Vandermonde theorem (`A₀(0) = 1, A₁(0) = B₀(0) = B₁(0) = 0`). -/
private theorem vand3_normalized [CharZero K]
    {A₀ A₁ B₀ B₁ : MvPolynomial (Fin 3) K}
    (hA₀ : IsMA3 A₀) (hA₁ : IsMA3 A₁) (hB₀ : IsMA3 B₀) (hB₁ : IsMA3 B₁)
    (hA₀0 : A₀.coeff e000 = 1) (hA₁0 : A₁.coeff e000 = 0)
    (hB₀0 : B₀.coeff e000 = 0) (hB₁0 : B₁.coeff e000 = 0)
    {c0 : K} (hc0 : c0 ≠ 0)
    (heq : A₁ * B₀ - A₀ * B₁ = C c0 * (X 0 - X 1) * (X 0 - X 2) * (X 1 - X 2)) :
    Vand3PairIndep A₀ A₁ B₀ B₁ := by
  have hA0e : A₀ = mkMA3 1 (A₀.coeff e100) (A₀.coeff e010) (A₀.coeff e001)
      (A₀.coeff e110) (A₀.coeff e101) (A₀.coeff e011) (A₀.coeff e111) := by
    unfold mkMA3; rw [← hA₀0]; exact ma3_expand hA₀
  have hA1e : A₁ = mkMA3 0 (A₁.coeff e100) (A₁.coeff e010) (A₁.coeff e001)
      (A₁.coeff e110) (A₁.coeff e101) (A₁.coeff e011) (A₁.coeff e111) := by
    unfold mkMA3; rw [← hA₁0]; exact ma3_expand hA₁
  have hB0e : B₀ = mkMA3 0 (B₀.coeff e100) (B₀.coeff e010) (B₀.coeff e001)
      (B₀.coeff e110) (B₀.coeff e101) (B₀.coeff e011) (B₀.coeff e111) := by
    unfold mkMA3; rw [← hB₀0]; exact ma3_expand hB₀
  have hB1e : B₁ = mkMA3 0 (B₁.coeff e100) (B₁.coeff e010) (B₁.coeff e001)
      (B₁.coeff e110) (B₁.coeff e101) (B₁.coeff e011) (B₁.coeff e111) := by
    unfold mkMA3; rw [← hB₁0]; exact ma3_expand hB₁
  -- Extract degree 1 and degree 2 diagonal equations!
  have hcoeff (i j k : ℕ) := congrArg (fun p ↦ p.coeff (exp3 i j k)) heq
  rw [hA0e, hA1e, hB0e, hB1e] at hcoeff
  simp only [coeff_sub, coeff_mkMA3_mul_mkMA3, coeff_vand3] at hcoeff
  have h100 := hcoeff 1 0 0; simp at h100
  have h010 := hcoeff 0 1 0; simp at h010
  have h001 := hcoeff 0 0 1; simp at h001
  have h200 := hcoeff 2 0 0; simp [h100] at h200
  have h020 := hcoeff 0 2 0; simp [h010] at h020
  have h002 := hcoeff 0 0 2; simp [h001] at h002
  -- Helper: killing Case A (all three `a1_i = 0` OR all three `b0_i = 0`)
  have hkill_all_zero :
      ∀ {u1 u2 u3 v1 v2 v3 : K},
      u1 = A₁.coeff e100 → u2 = A₁.coeff e010 → u3 = A₁.coeff e001 →
      v1 = B₀.coeff e100 → v2 = B₀.coeff e010 → v3 = B₀.coeff e001 →
      ((u1 = 0 ∧ u2 = 0 ∧ u3 = 0) ∨ (v1 = 0 ∧ v2 = 0 ∧ v3 = 0)) → False := by
    intro u1 u2 u3 v1 v2 v3 hu1 hu2 hu3 hv1 hv2 hv3 hall
    have h110 := hcoeff 1 1 0; simp [h100, h010] at h110
    have h101 := hcoeff 1 0 1; simp [h100, h001] at h101
    have h011 := hcoeff 0 1 1; simp [h010, h001] at h011
    have h210 := hcoeff 2 1 0; simp [h100] at h210
    have h120 := hcoeff 1 2 0; simp [h010] at h120
    have h201 := hcoeff 2 0 1; simp [h100] at h201
    have h102 := hcoeff 1 0 2; simp [h001] at h102
    have h021 := hcoeff 0 2 1; simp [h010] at h021
    have h012 := hcoeff 0 1 2; simp [h001] at h012
    rcases hall with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · simp only [← hu1, ← hu2, ← hu3, h1, h2, h3, zero_mul, add_zero, zero_sub, neg_eq_zero] at h110 h101 h011
      simp only [← hu1, ← hu2, ← hu3, h1, h2, h3, h110, h101, h011, zero_mul, mul_zero, zero_add, sub_zero] at h210 h120 h201 h102 h021 h012
      have hcube : (2 : K) * c0 ^ 3 = 0 := by
        have hp1 : A₁.coeff e110 * B₀.coeff e100 * (A₁.coeff e101 * B₀.coeff e001) *
            (A₁.coeff e011 * B₀.coeff e010) = c0 ^ 3 := by
          rw [h210, h102, h021]; ring
        have hp2 : A₁.coeff e110 * B₀.coeff e010 * (A₁.coeff e101 * B₀.coeff e100) *
            (A₁.coeff e011 * B₀.coeff e001) = -c0 ^ 3 := by
          rw [h120, h201, h012]; ring
        linear_combination hp2 - hp1
      exact hc0 (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hcube).resolve_left two_ne_zero))
    · simp only [← hv1, ← hv2, ← hv3, h1, h2, h3, mul_zero, add_zero, zero_sub, neg_eq_zero] at h110 h101 h011
      simp only [← hv1, ← hv2, ← hv3, h1, h2, h3, h110, h101, h011, mul_zero, add_zero, sub_zero] at h210 h120 h201 h102 h021 h012
      have hcube : (2 : K) * c0 ^ 3 = 0 := by
        have hp1 : A₁.coeff e100 * B₀.coeff e110 * (A₁.coeff e001 * B₀.coeff e101) *
            (A₁.coeff e010 * B₀.coeff e011) = c0 ^ 3 := by
          rw [h210, h102, h021]; ring
        have hp2 : A₁.coeff e010 * B₀.coeff e110 * (A₁.coeff e100 * B₀.coeff e101) *
            (A₁.coeff e001 * B₀.coeff e011) = -c0 ^ 3 := by
          rw [h120, h201, h012]; ring
        linear_combination hp2 - hp1
      exact hc0 (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hcube).resolve_left two_ne_zero))
  -- Helper: apply `vand3_normalized_caseB_or_C` after permuting by `e : Equiv.Perm (Fin 3)`
  have hperm_apply (e : Equiv.Perm (Fin 3)) (s : K) (hs : s ≠ 0)
      (hsgn : rename e ((X 0 - X 1) * (X 0 - X 2) * (X 1 - X 2) : MvPolynomial (Fin 3) K) =
        C s * ((X 0 - X 1) * (X 0 - X 2) * (X 1 - X 2)))
      (hcase :
        ((rename e A₁).coeff e010 = 0 ∧ (rename e A₁).coeff e001 = 0 ∧ (rename e B₀).coeff e100 = 0) ∨
        ((rename e B₀).coeff e010 = 0 ∧ (rename e B₀).coeff e001 = 0 ∧ (rename e A₁).coeff e100 = 0)) :
      Vand3PairIndep A₀ A₁ B₀ B₁ := by
    apply vand3PairIndep_of_rename e
    have hMA_ren (F : MvPolynomial (Fin 3) K) (hF : IsMA3 F) : IsMA3 (rename e F) := by
      intro i
      have heq_deg : (rename e F).degreeOf i = F.degreeOf (e.symm i) := by
        simp only [degreeOf_eq_sup, support_rename_of_injective e.injective, Finset.sup_image]
        refine Finset.sup_congr rfl fun d _ ↦ ?_
        simp
      rw [heq_deg]; exact hF _
    have hren0 (F : MvPolynomial (Fin 3) K) : (rename e F).coeff e000 = F.coeff e000 := by
      simpa [e000] using coeff_rename_mapDomain e e.injective F 0
    have hA0r : rename e A₀ = mkMA3 1 ((rename e A₀).coeff e100) ((rename e A₀).coeff e010)
        ((rename e A₀).coeff e001) ((rename e A₀).coeff e110) ((rename e A₀).coeff e101)
        ((rename e A₀).coeff e011) ((rename e A₀).coeff e111) := by
      unfold mkMA3; rw [← hA₀0, ← hren0 A₀]; exact ma3_expand (hMA_ren A₀ hA₀)
    have hA1r : rename e A₁ = mkMA3 0 ((rename e A₁).coeff e100) ((rename e A₁).coeff e010)
        ((rename e A₁).coeff e001) ((rename e A₁).coeff e110) ((rename e A₁).coeff e101)
        ((rename e A₁).coeff e011) ((rename e A₁).coeff e111) := by
      unfold mkMA3; rw [← hA₁0, ← hren0 A₁]; exact ma3_expand (hMA_ren A₁ hA₁)
    have hB0r : rename e B₀ = mkMA3 0 ((rename e B₀).coeff e100) ((rename e B₀).coeff e010)
        ((rename e B₀).coeff e001) ((rename e B₀).coeff e110) ((rename e B₀).coeff e101)
        ((rename e B₀).coeff e011) ((rename e B₀).coeff e111) := by
      unfold mkMA3; rw [← hB₀0, ← hren0 B₀]; exact ma3_expand (hMA_ren B₀ hB₀)
    have hB1r : rename e B₁ = mkMA3 0 ((rename e B₁).coeff e100) ((rename e B₁).coeff e010)
        ((rename e B₁).coeff e001) ((rename e B₁).coeff e110) ((rename e B₁).coeff e101)
        ((rename e B₁).coeff e011) ((rename e B₁).coeff e111) := by
      unfold mkMA3; rw [← hB₁0, ← hren0 B₁]; exact ma3_expand (hMA_ren B₁ hB₁)
    have heqr : rename e A₁ * rename e B₀ - rename e A₀ * rename e B₁ =
        C (c0 * s) * (X 0 - X 1) * (X 0 - X 2) * (X 1 - X 2) := by
      have h1 := congrArg (rename e) heq
      rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_mul, rename_C] at h1
      have h2 : rename e (X 0 - X 1) * rename e (X 0 - X 2) * rename e (X 1 - X 2) =
          C s * ((X 0 - X 1) * (X 0 - X 2) * (X 1 - X 2)) := by
        simpa [map_mul] using hsgn
      calc rename e A₁ * rename e B₀ - rename e A₀ * rename e B₁
          = C c0 * (rename e (X 0 - X 1) * rename e (X 0 - X 2) * rename e (X 1 - X 2)) := by
            rw [h1]; ring
        _ = C c0 * (C s * ((X 0 - X 1) * (X 0 - X 2) * (X 1 - X 2))) := by rw [h2]
        _ = C (c0 * s) * (X 0 - X 1) * (X 0 - X 2) * (X 1 - X 2) := by rw [map_mul]; ring
    rcases hcase with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · rw [h1, h2] at hA1r; rw [h3] at hB0r
      rw [hA0r, hA1r, hB0r, hB1r] at heqr ⊢
      exact (vand3_normalized_caseB_or_C (mul_ne_zero hc0 hs) heqr).1
    · rw [h1, h2] at hB0r; rw [h3] at hA1r
      have heqr' : rename e B₀ * rename e A₁ - rename e A₀ * rename e B₁ =
          C (c0 * s) * (X 0 - X 1) * (X 0 - X 2) * (X 1 - X 2) := by
        rw [mul_comm (rename e B₀)]; exact heqr
      rw [hA0r, hA1r, hB0r, hB1r] at heqr' ⊢
      exact (vand3_normalized_caseB_or_C (mul_ne_zero hc0 hs) heqr').2
  -- Helper: compute `(rename e F).coeff (Finsupp.single i 1) = F.coeff (Finsupp.single (e.symm i) 1)`
  have hrc (e : Equiv.Perm (Fin 3)) (F : MvPolynomial (Fin 3) K) (i : Fin 3) :
      (rename e F).coeff (Finsupp.single i 1) = F.coeff (Finsupp.single (e.symm i) 1) := by
    have h1 := coeff_rename_mapDomain e e.injective F (Finsupp.single (e.symm i) 1)
    simpa [Finsupp.mapDomain_single] using h1
  -- Case split on the 3 products `a1_i * b0_i = 0`!
  rcases h200 with ha0 | hb0 <;>
  rcases h020 with ha1 | hb1 <;>
  rcases h002 with ha2 | hb2
  · exact False.elim (hkill_all_zero rfl rfl rfl rfl rfl rfl (Or.inl ⟨ha0, ha1, ha2⟩))
  · -- `a1x = a1y = 0, b0z = 0`: swap `0 ↔ 2`!
    refine hperm_apply (Equiv.swap 0 2) (-1) (by norm_num) ?_ (Or.inl ?_)
    · simp only [map_mul, map_sub, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2),
        map_neg, map_one]; ring
    · simp only [e010, e001, e100, hrc, Equiv.symm_swap, Equiv.swap_apply_left,
        Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)]
      exact ⟨ha1, ha0, hb2⟩
  · -- `a1x = a1z = 0, b0y = 0`: swap `0 ↔ 1`!
    refine hperm_apply (Equiv.swap 0 1) (-1) (by norm_num) ?_ (Or.inl ?_)
    · simp only [map_mul, map_sub, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1),
        map_neg, map_one]; ring
    · simp only [e010, e001, e100, hrc, Equiv.symm_swap, Equiv.swap_apply_left,
        Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)]
      exact ⟨ha0, ha2, hb1⟩
  · -- `a1x = 0, b0y = b0z = 0`: identity permutation, Case C!
    refine hperm_apply (Equiv.refl _) 1 one_ne_zero (by simp) (Or.inr ?_)
    simpa [e010, e001, e100] using ⟨hb1, hb2, ha0⟩
  · -- `a1y = a1z = 0, b0x = 0`: identity permutation, Case B!
    refine hperm_apply (Equiv.refl _) 1 one_ne_zero (by simp) (Or.inl ?_)
    simpa [e010, e001, e100] using ⟨ha1, ha2, hb0⟩
  · -- `a1y = 0, b0x = b0z = 0`: swap `0 ↔ 1`, Case C!
    refine hperm_apply (Equiv.swap 0 1) (-1) (by norm_num) ?_ (Or.inr ?_)
    · simp only [map_mul, map_sub, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1),
        map_neg, map_one]; ring
    · simp only [e010, e001, e100, hrc, Equiv.symm_swap, Equiv.swap_apply_left,
        Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (2 : Fin 3) ≠ 0) (by decide : (2 : Fin 3) ≠ 1)]
      exact ⟨hb0, hb2, ha1⟩
  · -- `a1z = 0, b0x = b0y = 0`: swap `0 ↔ 2`, Case C!
    refine hperm_apply (Equiv.swap 0 2) (-1) (by norm_num) ?_ (Or.inr ?_)
    · simp only [map_mul, map_sub, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2),
        map_neg, map_one]; ring
    · simp only [e010, e001, e100, hrc, Equiv.symm_swap, Equiv.swap_apply_left,
        Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide : (1 : Fin 3) ≠ 2)]
      exact ⟨hb1, hb0, ha2⟩
  · exact False.elim (hkill_all_zero rfl rfl rfl rfl rfl rfl (Or.inr ⟨hb0, hb1, hb2⟩))

/-- Common shift preserves `IsMA3`. -/
private lemma isMA3_shift (u : K) {F : MvPolynomial (Fin 3) K} (hF : IsMA3 F) :
    IsMA3 (aeval (fun i : Fin 3 ↦ X i + C u) F) := by
  intro i
  have hX (j : Fin 3) : (X j + C u : MvPolynomial (Fin 3) K).degreeOf i ≤ if j = i then 1 else 0 := by
    refine (degreeOf_add_le i _ _).trans (max_le ?_ (by simp))
    by_cases hji : j = i
    · subst hji; simp [X, degreeOf_monomial_eq]
    · simp [X, degreeOf_monomial_eq, hji]
  have hmon (m : Fin 3 →₀ ℕ) (hm : m ∈ F.support) :
      (aeval (fun j : Fin 3 ↦ X j + C u) (monomial m (F.coeff m))).degreeOf i ≤ 1 := by
    rw [aeval_monomial, algebraMap_eq]
    refine (degreeOf_C_mul_le _ i _).trans ?_
    rw [Finsupp.prod]
    have hprod : ∀ s : Finset (Fin 3),
        (∏ j ∈ s, (X j + C u : MvPolynomial (Fin 3) K) ^ m j).degreeOf i ≤
        ∑ j ∈ s, m j * (if j = i then 1 else 0) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s has ih =>
        rw [Finset.prod_insert has, Finset.sum_insert has]
        refine (degreeOf_mul_le i _ _).trans ?_
        have hpow : ((X a + C u : MvPolynomial (Fin 3) K) ^ m a).degreeOf i ≤
            m a * (if a = i then 1 else 0) := by
          clear ih
          induction m a with
          | zero => simp
          | succ n ihn =>
            rw [pow_succ, Nat.succ_mul]
            exact (degreeOf_mul_le i _ _).trans (Nat.add_le_add ihn (hX a))
        exact Nat.add_le_add hpow ih
    refine (hprod m.support).trans ?_
    calc ∑ j ∈ m.support, m j * (if j = i then 1 else 0)
        ≤ ∑ j ∈ (Finset.univ : Finset (Fin 3)), m j * (if j = i then 1 else 0) :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ = m i := by simp
      _ ≤ F.degreeOf i := monomial_le_degreeOf i hm
      _ ≤ 1 := hF i
  rw [F.as_sum, map_sum]
  exact (degreeOf_sum_le i _ _).trans (Finset.sup_le fun m hm ↦ hmon m hm)

/-- **3-Variable Multiaffine Vandermonde Pair-Independence (`vandermonde3_pair_indep`)**:
If multiaffine `A₀, A₁, B₀, B₁ : MvPolynomial (Fin 3) K` over `[Field K] [CharZero K]` satisfy
`A₁ * B₀ - A₀ * B₁ = C c₀ * (X 0 - X 1) * (X 0 - X 2) * (X 1 - X 2)` (`c₀ ≠ 0`) and do not all
vanish at some diagonal point `(u, u, u)`, then on at least one pair `f i = f j`, the `k`-Wronskian
of `(A₀ + t A₁, B₀ + t B₁)` vanishes identically! -/
theorem vandermonde3_pair_indep [CharZero K]
    {A₀ A₁ B₀ B₁ : MvPolynomial (Fin 3) K}
    (hA₀ : IsMA3 A₀) (hA₁ : IsMA3 A₁) (hB₀ : IsMA3 B₀) (hB₁ : IsMA3 B₁)
    {c₀ : K} (hc₀ : c₀ ≠ 0)
    (heq : A₁ * B₀ - A₀ * B₁ = C c₀ * (X 0 - X 1) * (X 0 - X 2) * (X 1 - X 2))
    (hdiag : ∃ u : K, eval (fun _ ↦ u) A₀ ≠ 0 ∨ eval (fun _ ↦ u) A₁ ≠ 0 ∨
      eval (fun _ ↦ u) B₀ ≠ 0 ∨ eval (fun _ ↦ u) B₁ ≠ 0) :
    Vand3PairIndep A₀ A₁ B₀ B₁ := by
  obtain ⟨u, hu⟩ := hdiag
  -- Step 1: Common translation `X i ↦ X i + C u` moves `(u, u, u)` to `(0, 0, 0)`!
  let sh : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K :=
    aeval (fun i : Fin 3 ↦ X i + C u)
  have hsh_ev (F : MvPolynomial (Fin 3) K) (f : Fin 3 → K) :
      eval f (sh F) = eval (fun i ↦ f i + u) F := by
    rw [eval_aeval_eq]; congr 2; funext i; simp
  have hsh_pd (k : Fin 3) (F : MvPolynomial (Fin 3) K) :
      pderiv k (sh F) = sh (pderiv k F) := by
    induction F using MvPolynomial.induction_on with
    | C a => simp [sh]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p w ih =>
      simp only [sh, map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, map_add, ih, pderiv_C,
        pderiv_X, add_zero]
      by_cases hwk : w = k <;> simp [hwk]
  have hsh_MA (F : MvPolynomial (Fin 3) K) (hF : IsMA3 F) : IsMA3 (sh F) := isMA3_shift u hF
  have hback_sh (h : Vand3PairIndep (sh A₀) (sh A₁) (sh B₀) (sh B₁)) :
      Vand3PairIndep A₀ A₁ B₀ B₁ := by
    have hstep (i j k : Fin 3)
        (h0 : ∀ f : Fin 3 → K, f i = f j → ∀ t : K,
          eval f (pderiv k (sh A₀) + C t * pderiv k (sh A₁)) * eval f (sh B₀ + C t * sh B₁) =
          eval f (pderiv k (sh B₀) + C t * pderiv k (sh B₁)) * eval f (sh A₀ + C t * sh A₁)) :
        ∀ f : Fin 3 → K, f i = f j → ∀ t : K,
          eval f (pderiv k A₀ + C t * pderiv k A₁) * eval f (B₀ + C t * B₁) =
          eval f (pderiv k B₀ + C t * pderiv k B₁) * eval f (A₀ + C t * A₁) := by
      intro f hfij t
      have h1 := h0 (fun r ↦ f r - u) (by simp [hfij]) t
      simp only [hsh_pd, map_add, map_mul, eval_C, hsh_ev, sub_add_cancel] at h1 ⊢
      exact h1
    rcases h with h0 | h1 | h2
    · exact Or.inl (hstep 1 2 0 h0)
    · exact Or.inr (Or.inl (hstep 0 2 1 h1))
    · exact Or.inr (Or.inr (hstep 0 1 2 h2))
  apply hback_sh
  have heq_sh : sh A₁ * sh B₀ - sh A₀ * sh B₁ =
      C c₀ * (X 0 - X 1) * (X 0 - X 2) * (X 1 - X 2) := by
    have h1 := congrArg sh heq
    simp only [map_sub, map_mul, sh, aeval_C, algebraMap_eq, aeval_X] at h1
    rw [h1]; ring
  have hdiag0 : (sh A₀).coeff e000 ≠ 0 ∨ (sh A₁).coeff e000 ≠ 0 ∨
      (sh B₀).coeff e000 ≠ 0 ∨ (sh B₁).coeff e000 ≠ 0 := by
    have hc0_ev (F : MvPolynomial (Fin 3) K) : (sh F).coeff e000 = eval (fun _ ↦ u) F := by
      have := hsh_ev F 0
      rw [eval_zero, constantCoeff_eq] at this
      simpa [e000] using this
    simpa [hc0_ev] using hu
  -- Now work with `P₀ = sh A₀, P₁ = sh A₁, Q₀ = sh B₀, Q₁ = sh B₁`!
  -- Helper for steps 3–6 given `P₀.coeff 0 ≠ 0 ∨ P₁.coeff 0 ≠ 0`:
  have hsolve_A : ∀ {P₀ P₁ Q₀ Q₁ : MvPolynomial (Fin 3) K},
      IsMA3 P₀ → IsMA3 P₁ → IsMA3 Q₀ → IsMA3 Q₁ →
      P₁ * Q₀ - P₀ * Q₁ = C c₀ * (X 0 - X 1) * (X 0 - X 2) * (X 1 - X 2) →
      (P₀.coeff e000 ≠ 0 ∨ P₁.coeff e000 ≠ 0) →
      Vand3PairIndep P₀ P₁ Q₀ Q₁ := by
    intro P₀ P₁ Q₀ Q₁ hP0 hP1 hQ0 hQ1 hPQ hPne
    -- Step 3: Shift `t ↦ t + t₀` so `(P₀ + t₀ P₁).coeff 0 ≠ 0`
    obtain ⟨t₀, ht₀⟩ : ∃ t₀ : K, (P₀ + C t₀ * P₁).coeff e000 ≠ 0 := by
      by_cases h0 : P₀.coeff e000 ≠ 0
      · exact ⟨0, by simpa using h0⟩
      · push Not at h0
        exact ⟨1, by simpa [h0] using hPne.resolve_left (by simp [h0])⟩
    let R₀ := P₀ + C t₀ * P₁
    let S₀ := Q₀ + C t₀ * Q₁
    have hR0_MA : IsMA3 R₀ := fun i ↦
      (degreeOf_add_le i _ _).trans (max_le (hP0 i) ((degreeOf_C_mul_le _ i _).trans (hP1 i)))
    have hS0_MA : IsMA3 S₀ := fun i ↦
      (degreeOf_add_le i _ _).trans (max_le (hQ0 i) ((degreeOf_C_mul_le _ i _).trans (hQ1 i)))
    -- Step 4: Scale `R₀, P₁` by `α⁻¹` where `α = R₀.coeff 0 ≠ 0`
    let α : K := R₀.coeff e000
    let U₀ := C α⁻¹ * R₀
    let U₁ := C α⁻¹ * P₁
    have hU0_MA : IsMA3 U₀ := fun i ↦ (degreeOf_C_mul_le _ i _).trans (hR0_MA i)
    have hU1_MA : IsMA3 U₁ := fun i ↦ (degreeOf_C_mul_le _ i _).trans (hP1 i)
    have hU0_0 : U₀.coeff e000 = 1 := by
      dsimp only [U₀, α]; rw [coeff_C_mul]; exact inv_mul_cancel₀ ht₀
    -- Step 5: Shear `V₀ = S₀ - b U₀`, `V₁ = Q₁ - b U₁` where `b = S₀.coeff 0`
    let b : K := S₀.coeff e000
    let V₀ := S₀ - C b * U₀
    let V₁ := Q₁ - C b * U₁
    have hV0_MA : IsMA3 V₀ := fun i ↦ by
      dsimp only [V₀]; rw [sub_eq_add_neg]
      exact (degreeOf_add_le i _ _).trans (max_le (hS0_MA i)
        (by rw [degreeOf_neg]; exact (degreeOf_C_mul_le _ i _).trans (hU0_MA i)))
    have hV1_MA : IsMA3 V₁ := fun i ↦ by
      dsimp only [V₁]; rw [sub_eq_add_neg]
      exact (degreeOf_add_le i _ _).trans (max_le (hQ1 i)
        (by rw [degreeOf_neg]; exact (degreeOf_C_mul_le _ i _).trans (hU1_MA i)))
    have hV0_0 : V₀.coeff e000 = 0 := by simp [V₀, b, hU0_0]
    have hUV_eq : U₁ * V₀ - U₀ * V₁ = C (α⁻¹ * c₀) * (X 0 - X 1) * (X 0 - X 2) * (X 1 - X 2) := by
      have h1 : U₁ * V₀ - U₀ * V₁ = C α⁻¹ * (P₁ * Q₀ - P₀ * Q₁) := by
        simp only [U₀, U₁, V₀, V₁, R₀, S₀]; ring
      rw [h1, hPQ, map_mul]; ring
    have hV1_0 : V₁.coeff e000 = 0 := by
      have h0 := congrArg (eval 0) hUV_eq
      simp only [map_sub, map_mul, eval_C, eval_X, Pi.zero_apply, sub_self, mul_zero] at h0
      simp only [eval_zero, constantCoeff_eq] at h0
      change U₁.coeff e000 * V₀.coeff e000 - U₀.coeff e000 * V₁.coeff e000 = 0 at h0
      rw [hV0_0, hU0_0, mul_zero, one_mul, zero_sub, neg_eq_zero] at h0
      exact h0
    -- Step 6: Replace `W₁ = U₁ - a U₀`, `Z₁ = V₁ - a V₀` where `a = U₁.coeff 0`
    let a : K := U₁.coeff e000
    let W₁ := U₁ - C a * U₀
    let Z₁ := V₁ - C a * V₀
    have hW1_MA : IsMA3 W₁ := fun i ↦ by
      dsimp only [W₁]; rw [sub_eq_add_neg]
      exact (degreeOf_add_le i _ _).trans (max_le (hU1_MA i)
        (by rw [degreeOf_neg]; exact (degreeOf_C_mul_le _ i _).trans (hU0_MA i)))
    have hZ1_MA : IsMA3 Z₁ := fun i ↦ by
      dsimp only [Z₁]; rw [sub_eq_add_neg]
      exact (degreeOf_add_le i _ _).trans (max_le (hV1_MA i)
        (by rw [degreeOf_neg]; exact (degreeOf_C_mul_le _ i _).trans (hV0_MA i)))
    have hW1_0 : W₁.coeff e000 = 0 := by simp [W₁, a, hU0_0]
    have hZ1_0 : Z₁.coeff e000 = 0 := by simp [Z₁, hV1_0, hV0_0]
    have hWZ_eq : W₁ * V₀ - U₀ * Z₁ = C (α⁻¹ * c₀) * (X 0 - X 1) * (X 0 - X 2) * (X 1 - X 2) := by
      have h1 : W₁ * V₀ - U₀ * Z₁ = U₁ * V₀ - U₀ * V₁ := by simp only [W₁, Z₁]; ring
      rw [h1, hUV_eq]
    have hnorm := vand3_normalized hU0_MA hW1_MA hV0_MA hZ1_MA hU0_0 hW1_0 hV0_0 hZ1_0
      (mul_ne_zero (inv_ne_zero ht₀) hc₀) hWZ_eq
    -- Unwind steps 6, 5, 4, 3 in one clean algebraic identity!
    have hunwind (i j k : Fin 3)
        (h0 : ∀ f : Fin 3 → K, f i = f j → ∀ t : K,
          eval f (pderiv k U₀ + C t * pderiv k W₁) * eval f (V₀ + C t * Z₁) =
          eval f (pderiv k V₀ + C t * pderiv k Z₁) * eval f (U₀ + C t * W₁)) :
        ∀ f : Fin 3 → K, f i = f j → ∀ t : K,
          eval f (pderiv k P₀ + C t * pderiv k P₁) * eval f (Q₀ + C t * Q₁) =
          eval f (pderiv k Q₀ + C t * pderiv k Q₁) * eval f (P₀ + C t * P₁) := by
      intro f hfij t
      -- Notice `W₁ = U₁ - a U₀`, `Z₁ = V₁ - a V₀`!
      -- Evaluate `h0` at `t = 0`, `t = 1`, `t = -1` to extract the 3 quadratic coefficients!
      have he0 := h0 f hfij 0
      have he1 := h0 f hfij 1
      have hem := h0 f hfij (-1)
      simp only [map_add, map_mul, eval_C, zero_mul, add_zero, one_mul, neg_one_mul] at he0 he1 hem
      have hc0_w : eval f (pderiv k U₀) * eval f V₀ = eval f (pderiv k V₀) * eval f U₀ := he0
      have hc2_w : eval f (pderiv k W₁) * eval f Z₁ = eval f (pderiv k Z₁) * eval f W₁ := by
        have h2 : (2 : K) * (eval f (pderiv k W₁) * eval f Z₁ - eval f (pderiv k Z₁) * eval f W₁) = 0 := by
          linear_combination he1 + hem - 2 * he0
        exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
      have hc1_w : eval f (pderiv k U₀) * eval f Z₁ + eval f (pderiv k W₁) * eval f V₀ =
          eval f (pderiv k V₀) * eval f W₁ + eval f (pderiv k Z₁) * eval f U₀ := by
        have h2 : (2 : K) * (eval f (pderiv k U₀) * eval f Z₁ + eval f (pderiv k W₁) * eval f V₀ -
            (eval f (pderiv k V₀) * eval f W₁ + eval f (pderiv k Z₁) * eval f U₀)) = 0 := by
          linear_combination he1 - hem
        exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left two_ne_zero)
      -- Express `W₁, Z₁, V₀, V₁, U₀, U₁, R₀, S₀` back in terms of `P₀, P₁, Q₀, Q₁`!
      have hdW1 : eval f (pderiv k W₁) = eval f (pderiv k U₁) - a * eval f (pderiv k U₀) := by
        simp [W₁, map_sub, Derivation.leibniz, smul_eq_mul]
      have hdZ1 : eval f (pderiv k Z₁) = eval f (pderiv k V₁) - a * eval f (pderiv k V₀) := by
        simp [Z₁, map_sub, Derivation.leibniz, smul_eq_mul]
      have hW1e : eval f W₁ = eval f U₁ - a * eval f U₀ := by simp [W₁]
      have hZ1e : eval f Z₁ = eval f V₁ - a * eval f V₀ := by simp [Z₁]
      have hUV1 : eval f (pderiv k U₀) * eval f V₁ + eval f (pderiv k U₁) * eval f V₀ =
          eval f (pderiv k V₀) * eval f U₁ + eval f (pderiv k V₁) * eval f U₀ := by
        rw [hdW1, hdZ1, hW1e, hZ1e] at hc1_w
        linear_combination hc1_w + 2 * a * hc0_w
      have hUV2 : eval f (pderiv k U₁) * eval f V₁ = eval f (pderiv k V₁) * eval f U₁ := by
        rw [hdW1, hdZ1, hW1e, hZ1e] at hc2_w
        linear_combination hc2_w + a * hUV1 - a ^ 2 * hc0_w
      have hUVt : eval f (pderiv k U₀ + C (t - t₀) * pderiv k U₁) * eval f (V₀ + C (t - t₀) * V₁) =
          eval f (pderiv k V₀ + C (t - t₀) * pderiv k V₁) * eval f (U₀ + C (t - t₀) * U₁) := by
        simp only [map_add, map_mul, eval_C]
        linear_combination hc0_w + (t - t₀) * hUV1 + (t - t₀) ^ 2 * hUV2
      have hU0_ev : eval f U₀ = α⁻¹ * (eval f P₀ + t₀ * eval f P₁) := by simp [U₀, R₀]
      have hU1_ev : eval f U₁ = α⁻¹ * eval f P₁ := by simp [U₁]
      have hdU0_ev : eval f (pderiv k U₀) = α⁻¹ * (eval f (pderiv k P₀) + t₀ * eval f (pderiv k P₁)) := by
        simp [U₀, R₀, map_add, Derivation.leibniz, smul_eq_mul]
      have hdU1_ev : eval f (pderiv k U₁) = α⁻¹ * eval f (pderiv k P₁) := by
        simp [U₁, Derivation.leibniz, smul_eq_mul]
      have hV0_ev : eval f V₀ = (eval f Q₀ + t₀ * eval f Q₁) - b * eval f U₀ := by simp [V₀, S₀]
      have hV1_ev : eval f V₁ = eval f Q₁ - b * eval f U₁ := by simp [V₁]
      have hdV0_ev : eval f (pderiv k V₀) =
          (eval f (pderiv k Q₀) + t₀ * eval f (pderiv k Q₁)) - b * eval f (pderiv k U₀) := by
        simp [V₀, S₀, map_sub, map_add, Derivation.leibniz, smul_eq_mul]
      have hdV1_ev : eval f (pderiv k V₁) = eval f (pderiv k Q₁) - b * eval f (pderiv k U₁) := by
        simp [V₁, map_sub, Derivation.leibniz, smul_eq_mul]
      simp only [map_add, map_mul, eval_C] at hUVt ⊢
      rw [hV0_ev, hV1_ev, hdV0_ev, hdV1_ev, hU0_ev, hU1_ev, hdU0_ev, hdU1_ev] at hUVt
      have hmulα : α⁻¹ * (
          (eval f (pderiv k P₀) + t * eval f (pderiv k P₁)) * (eval f Q₀ + t * eval f Q₁) -
          (eval f (pderiv k Q₀) + t * eval f (pderiv k Q₁)) * (eval f P₀ + t * eval f P₁)) = 0 := by
        linear_combination hUVt
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmulα).resolve_left (inv_ne_zero ht₀))
    rcases hnorm with h0 | h1 | h2
    · exact Or.inl (hunwind 1 2 0 h0)
    · exact Or.inr (Or.inl (hunwind 0 2 1 h1))
    · exact Or.inr (Or.inr (hunwind 0 1 2 h2))
  -- Step 2: Either `A₀(0) ≠ 0 ∨ A₁(0) ≠ 0`, or swap `(A, B) ↦ (B, -A)`!
  rcases hdiag0 with hA | hA | hB | hB
  · exact hsolve_A (hsh_MA A₀ hA₀) (hsh_MA A₁ hA₁) (hsh_MA B₀ hB₀) (hsh_MA B₁ hB₁) heq_sh (Or.inl hA)
  · exact hsolve_A (hsh_MA A₀ hA₀) (hsh_MA A₁ hA₁) (hsh_MA B₀ hB₀) (hsh_MA B₁ hB₁) heq_sh (Or.inr hA)
  · have hswap := hsolve_A (hsh_MA B₀ hB₀) (hsh_MA B₁ hB₁)
      (fun i ↦ by rw [degreeOf_neg]; exact hsh_MA A₀ hA₀ i)
      (fun i ↦ by rw [degreeOf_neg]; exact hsh_MA A₁ hA₁ i)
      (by rw [← heq_sh]; ring) (Or.inl hB)
    have hback (i j k : Fin 3)
        (h0 : ∀ f : Fin 3 → K, f i = f j → ∀ t : K,
          eval f (pderiv k (sh B₀) + C t * pderiv k (sh B₁)) * eval f (-sh A₀ + C t * -sh A₁) =
          eval f (pderiv k (-sh A₀) + C t * pderiv k (-sh A₁)) * eval f (sh B₀ + C t * sh B₁)) :
        ∀ f : Fin 3 → K, f i = f j → ∀ t : K,
          eval f (pderiv k (sh A₀) + C t * pderiv k (sh A₁)) * eval f (sh B₀ + C t * sh B₁) =
          eval f (pderiv k (sh B₀) + C t * pderiv k (sh B₁)) * eval f (sh A₀ + C t * sh A₁) := by
      intro f hfij t
      have h1 := h0 f hfij t
      simp only [map_neg, map_add, map_mul, eval_C] at h1 ⊢
      linear_combination h1
    rcases hswap with h0 | h1 | h2
    · exact Or.inl (hback 1 2 0 h0)
    · exact Or.inr (Or.inl (hback 0 2 1 h1))
    · exact Or.inr (Or.inr (hback 0 1 2 h2))
  · have hswap := hsolve_A (hsh_MA B₀ hB₀) (hsh_MA B₁ hB₁)
      (fun i ↦ by rw [degreeOf_neg]; exact hsh_MA A₀ hA₀ i)
      (fun i ↦ by rw [degreeOf_neg]; exact hsh_MA A₁ hA₁ i)
      (by rw [← heq_sh]; ring) (Or.inr hB)
    have hback (i j k : Fin 3)
        (h0 : ∀ f : Fin 3 → K, f i = f j → ∀ t : K,
          eval f (pderiv k (sh B₀) + C t * pderiv k (sh B₁)) * eval f (-sh A₀ + C t * -sh A₁) =
          eval f (pderiv k (-sh A₀) + C t * pderiv k (-sh A₁)) * eval f (sh B₀ + C t * sh B₁)) :
        ∀ f : Fin 3 → K, f i = f j → ∀ t : K,
          eval f (pderiv k (sh A₀) + C t * pderiv k (sh A₁)) * eval f (sh B₀ + C t * sh B₁) =
          eval f (pderiv k (sh B₀) + C t * pderiv k (sh B₁)) * eval f (sh A₀ + C t * sh A₁) := by
      intro f hfij t
      have h1 := h0 f hfij t
      simp only [map_neg, map_add, map_mul, eval_C] at h1 ⊢
      linear_combination h1
    rcases hswap with h0 | h1 | h2
    · exact Or.inl (hback 1 2 0 h0)
    · exact Or.inr (Or.inl (hback 0 2 1 h1))
    · exact Or.inr (Or.inr (hback 0 1 2 h2))

end Vandermonde3

/-! ## Section 3: Lifting to `vandermonde_transfer` on `Vertex 4` -/

section VandermondeTransfer

variable {K : Type*} [Field K]

/-- Weight-1 vertices `lagW1 a` are pairwise distinct. -/
theorem lagW1_injective : Function.Injective lagW1 := by
  intro a b h
  have h0 := congrFun h a
  simp [lagW1] at h0
  exact h0

/-- Weight-1 vertices are distinct from `top4V` and all weight-3 vertices `lagW3 m`. -/
theorem lagW1_ne_top4V (a : Fin 4) : lagW1 a ≠ top4V := by revert a; decide
theorem lagW1_ne_lagW3 (a m : Fin 4) : lagW1 a ≠ lagW3 m := by revert a m; decide

/-- On a hyperplane `f u = f v`, vanishing of `solveWronskian P w` (`w ∉ {u, v, top4V}`)
is equivalent to invariance of `-B / A` when `w` is updated to any value `val : K`! -/
theorem solveWronskian_vanish_iff_cross_indep {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {u v w : Vertex 4} (hwu : w ≠ u) (hwv : w ≠ v) (hwt : w ≠ top4V) :
    (∀ f : Vertex 4 → K, f u = f v → eval f (solveWronskian P w) = 0) ↔
    (∀ f : Vertex 4 → K, f u = f v → ∀ val : K,
      eval f (topFreeB P) * eval (Function.update f w val) (pderiv top4V P) =
      eval (Function.update f w val) (topFreeB P) * eval f (pderiv top4V P)) := by
  have _ := hwt
  have hAMA := isMultiAffine_pderiv_top4V hMA
  have hBMA := isMultiAffine_topFreeB hMA
  constructor
  · intro hW f hfuv val
    have hA_val := eval_update_of_degreeOf_le_one (hAMA w) f val
    have hA_f := eval_update_of_degreeOf_le_one (hAMA w) f (f w)
    rw [Function.update_eq_self] at hA_f
    have hB_val := eval_update_of_degreeOf_le_one (hBMA w) f val
    have hB_f := eval_update_of_degreeOf_le_one (hBMA w) f (f w)
    rw [Function.update_eq_self] at hB_f
    have hW0 := hW (Function.update f w 0) (by simp [Function.update_of_ne hwu.symm, Function.update_of_ne hwv.symm, hfuv])
    simp only [solveWronskian, map_sub, map_mul] at hW0
    have hdA0 : eval (Function.update f w 0) (pderiv w (pderiv top4V P)) =
        eval f (pderiv w (pderiv top4V P)) := by
      rw [eval_pderiv_of_isMultiAffine hAMA, eval_pderiv_of_isMultiAffine hAMA]; simp
    have hdB0 : eval (Function.update f w 0) (pderiv w (topFreeB P)) =
        eval f (pderiv w (topFreeB P)) := by
      rw [eval_pderiv_of_isMultiAffine hBMA, eval_pderiv_of_isMultiAffine hBMA]; simp
    rw [hdA0, hdB0] at hW0
    rw [hA_val, hA_f, hB_val, hB_f]
    linear_combination (val - f w) * hW0
  · intro hindep f hfuv
    have h1 := hindep f hfuv 1
    have h0 := hindep f hfuv 0
    have hA1 := eval_update_of_degreeOf_le_one (hAMA w) f 1
    have hB1 := eval_update_of_degreeOf_le_one (hBMA w) f 1
    simp only [solveWronskian, map_sub, map_mul]
    linear_combination h1 - h0 - eval f (topFreeB P) * hA1 + eval f (pderiv top4V P) * hB1

/-- If `Ω := solveWronskian P (lagW3 m)` vanishes on all three pairs of `{a, b, c} ⊂ Fin 4`,
and `topA ≢ 0 ∨ topB ≢ 0`, then for ONE FIXED pair `{u, v} ⊂ {a, b, c}` (with third `w`),
`solveWronskian P (lagW1 w)` vanishes identically on `w1_u = w1_v`! -/
theorem vandermonde_exists_w1_pair_indep [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hIrr : Irreducible P) (hFS : FullSupport P) (hMA : IsMultiAffine P)
    (htop_ne : (∃ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ ≠ 0) ∨ (∃ x₀ x₁ x₂ : K, topB P x₀ x₁ x₂ ≠ 0))
    {m a b c : Fin 4} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h_ab : ∀ f : Vertex 4 → K, f (lagW1 a) = f (lagW1 b) → eval f (solveWronskian P (lagW3 m)) = 0)
    (h_ac : ∀ f : Vertex 4 → K, f (lagW1 a) = f (lagW1 c) → eval f (solveWronskian P (lagW3 m)) = 0)
    (h_bc : ∀ f : Vertex 4 → K, f (lagW1 b) = f (lagW1 c) → eval f (solveWronskian P (lagW3 m)) = 0) :
    (∀ f : Vertex 4 → K, f (lagW1 b) = f (lagW1 c) → eval f (solveWronskian P (lagW1 a)) = 0) ∨
    (∀ f : Vertex 4 → K, f (lagW1 a) = f (lagW1 c) → eval f (solveWronskian P (lagW1 b)) = 0) ∨
    (∀ f : Vertex 4 → K, f (lagW1 a) = f (lagW1 b) → eval f (solveWronskian P (lagW1 c)) = 0) := by
  classical
  have hWa : lagW1 a ≠ lagW1 b := fun h ↦ hab (lagW1_injective h)
  have hWb : lagW1 a ≠ lagW1 c := fun h ↦ hac (lagW1_injective h)
  have hWc : lagW1 b ≠ lagW1 c := fun h ↦ hbc (lagW1_injective h)
  -- Step 1: Factor `(X (lagW1 a) - X (lagW1 b)) * (X (lagW1 a) - X (lagW1 c)) * (X (lagW1 b) - X (lagW1 c))` out of `Ω`!
  set Ω := solveWronskian P (lagW3 m)
  have hΩne : Ω ≠ 0 := solveWronskian_ne_zero hIrr hFS hMA (lagW3_ne_top4V m)
  obtain ⟨Q₁, hQ₁⟩ := sub_X_dvd_of_eval_eq_zero hWa h_ab
  have hQ₁_ac : ∀ f : Vertex 4 → K, f (lagW1 a) = f (lagW1 c) → eval f Q₁ = 0 := by
    let Qsub := aeval (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K) (lagW1 a) (X (lagW1 c))) Q₁
    have hm : (X (lagW1 c) - X (lagW1 b) : MvPolynomial (Vertex 4) K) * Qsub = 0 := by
      apply mv_eq_zero_of_eval_eq_zero; intro f
      have h0 := h_ac (Function.update f (lagW1 a) (f (lagW1 c)))
        (by simp [Function.update_self, Function.update_of_ne hWb.symm])
      rw [hQ₁, map_mul, map_sub, eval_X, eval_X, Function.update_self,
        Function.update_of_ne hWa.symm] at h0
      have hqs : eval f Qsub = eval (Function.update f (lagW1 a) (f (lagW1 c))) Q₁ := by
        rw [eval_aeval_eq]; congr 2; funext v; by_cases hv : v = lagW1 a
        · subst hv; simp [Function.update_self]
        · simp [Function.update_of_ne hv]
      rw [map_mul, map_sub, eval_X, eval_X, hqs]; exact h0
    have hQsub0 := (mul_eq_zero.mp hm).resolve_left (X_sub_X_ne_zero hWc.symm)
    intro f hfac
    have h0 := congrArg (eval f) hQsub0
    rw [map_zero, eval_aeval_eq] at h0
    have harg : (fun v ↦ eval f (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K)
        (lagW1 a) (X (lagW1 c)) v)) = f := by
      funext v; by_cases hv : v = lagW1 a
      · subst hv; simp [Function.update_self, hfac]
      · simp [Function.update_of_ne hv]
    rwa [harg] at h0
  obtain ⟨Q₂, hQ₂⟩ := sub_X_dvd_of_eval_eq_zero hWb hQ₁_ac
  have hQ₂_bc : ∀ f : Vertex 4 → K, f (lagW1 b) = f (lagW1 c) → eval f Q₂ = 0 := by
    let Qsub := aeval (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K) (lagW1 b) (X (lagW1 c))) Q₂
    have hm : ((X (lagW1 a) - X (lagW1 c)) * (X (lagW1 a) - X (lagW1 c)) : MvPolynomial (Vertex 4) K) * Qsub = 0 := by
      apply mv_eq_zero_of_eval_eq_zero; intro f
      have h0 := h_bc (Function.update f (lagW1 b) (f (lagW1 c)))
        (by simp [Function.update_self, Function.update_of_ne hWc.symm])
      rw [hQ₁, hQ₂, map_mul, map_mul, map_sub, map_sub, eval_X, eval_X, eval_X,
        Function.update_self, Function.update_of_ne hWa, Function.update_of_ne hWc.symm] at h0
      have hqs : eval f Qsub = eval (Function.update f (lagW1 b) (f (lagW1 c))) Q₂ := by
        rw [eval_aeval_eq]; congr 2; funext v; by_cases hv : v = lagW1 b
        · subst hv; simp [Function.update_self]
        · simp [Function.update_of_ne hv]
      rw [map_mul, map_mul, map_sub, eval_X, eval_X, hqs]; linear_combination h0
    have hQsub0 := (mul_eq_zero.mp hm).resolve_left
      (mul_ne_zero (X_sub_X_ne_zero hWb) (X_sub_X_ne_zero hWb))
    intro f hfbc
    have h0 := congrArg (eval f) hQsub0
    rw [map_zero, eval_aeval_eq] at h0
    have harg : (fun v ↦ eval f (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K)
        (lagW1 b) (X (lagW1 c)) v)) = f := by
      funext v; by_cases hv : v = lagW1 b
      · subst hv; simp [Function.update_self, hfbc]
      · simp [Function.update_of_ne hv]
    rwa [harg] at h0
  obtain ⟨C₀, hC₀⟩ := sub_X_dvd_of_eval_eq_zero hWc hQ₂_bc
  have hΩ_fac : Ω = C₀ * (X (lagW1 a) - X (lagW1 b)) * (X (lagW1 a) - X (lagW1 c)) *
      (X (lagW1 b) - X (lagW1 c)) := by
    rw [hQ₁, hQ₂, hC₀]; ring
  have hC₀_ne : C₀ ≠ 0 := fun h0 ↦ hΩne (by rw [hΩ_fac, h0, zero_mul, zero_mul, zero_mul])
  -- `C₀` is independent of `lagW1 a, lagW1 b, lagW1 c` (degreeOf ≤ 2 in each!)
  have hdeg_V (v : Vertex 4) (hv : v = lagW1 a ∨ v = lagW1 b ∨ v = lagW1 c) :
      ((X (lagW1 a) - X (lagW1 b)) * (X (lagW1 a) - X (lagW1 c)) *
        (X (lagW1 b) - X (lagW1 c)) : MvPolynomial (Vertex 4) K).degreeOf v = 2 := by
    have h1 := X_sub_X_ne_zero (K := K) hWa
    have h2 := X_sub_X_ne_zero (K := K) hWb
    have h3 := X_sub_X_ne_zero (K := K) hWc
    rw [degreeOf_mul_eq (mul_ne_zero h1 h2) h3, degreeOf_mul_eq h1 h2]
    have hdeg_r {u w : Vertex 4} (huw : u ≠ w) :
        (X u - X w : MvPolynomial (Vertex 4) K).degreeOf w = 1 := by
      have : (X u - X w : MvPolynomial (Vertex 4) K) = -(X w - X u) := by ring
      rw [this, degreeOf_neg, degreeOf_X_sub_X_left huw.symm]
    have hdeg_0 {u w z : Vertex 4} (huz : u ≠ z) (hwz : w ≠ z) :
        (X u - X w : MvPolynomial (Vertex 4) K).degreeOf z = 0 := by
      rw [sub_eq_add_neg]
      have hle := degreeOf_add_le z (X u : MvPolynomial (Vertex 4) K) (-X w)
      have h1' : (X u : MvPolynomial (Vertex 4) K).degreeOf z = 0 := by
        simp [X, degreeOf_monomial_eq, huz]
      have h2' : (X w : MvPolynomial (Vertex 4) K).degreeOf z = 0 := by
        simp [X, degreeOf_monomial_eq, hwz]
      rw [degreeOf_neg, h1', h2'] at hle
      omega
    rcases hv with rfl | rfl | rfl
    · rw [degreeOf_X_sub_X_left hWa, degreeOf_X_sub_X_left hWb, hdeg_0 hWa.symm hWb.symm]
    · rw [hdeg_r hWa, hdeg_0 hWa hWc.symm, degreeOf_X_sub_X_left hWc]
    · rw [hdeg_0 hWb hWc, hdeg_r hWb, hdeg_r hWc]
  have hC₀_deg0 (v : Vertex 4) (hv : v = lagW1 a ∨ v = lagW1 b ∨ v = lagW1 c) :
      C₀.degreeOf v = 0 := by
    have hVne : ((X (lagW1 a) - X (lagW1 b)) * (X (lagW1 a) - X (lagW1 c)) *
        (X (lagW1 b) - X (lagW1 c)) : MvPolynomial (Vertex 4) K) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (X_sub_X_ne_zero hWa) (X_sub_X_ne_zero hWb)) (X_sub_X_ne_zero hWc)
    have hm := degreeOf_mul_eq hC₀_ne hVne (n := v)
    have hfac' : C₀ * ((X (lagW1 a) - X (lagW1 b)) * (X (lagW1 a) - X (lagW1 c)) *
        (X (lagW1 b) - X (lagW1 c))) = Ω := by rw [hΩ_fac]; ring
    rw [hfac', hdeg_V v hv] at hm
    have hle : Ω.degreeOf v ≤ 2 := degreeOf_solveWronskian_le_two hMA (lagW3 m) v
    omega
  -- Also `C₀` has `degreeOf (lagW3 m) = 0`!
  have hΩ_deg_m : Ω.degreeOf (lagW3 m) = 0 := by
    have hAMA := isMultiAffine_pderiv_top4V hMA
    have hBMA := isMultiAffine_topFreeB hMA
    have h0 : ∀ f : Vertex 4 → K, eval f (pderiv (lagW3 m) Ω) = 0 := by
      intro f
      unfold Ω solveWronskian
      simp only [map_sub, Derivation.leibniz, smul_eq_mul, map_add, map_mul]
      have hd2A : pderiv (lagW3 m) (pderiv (lagW3 m) (pderiv top4V P)) = 0 :=
        pderiv_eq_zero_of_notMem_vars (by
          rw [mem_vars_iff_degreeOf_ne_zero]; push Not
          exact degreeOf_pderiv_self_eq_zero hAMA (lagW3 m))
      have hd2B : pderiv (lagW3 m) (pderiv (lagW3 m) (topFreeB P)) = 0 :=
        pderiv_eq_zero_of_notMem_vars (by
          rw [mem_vars_iff_degreeOf_ne_zero]; push Not
          exact degreeOf_pderiv_self_eq_zero hBMA (lagW3 m))
      rw [hd2A, hd2B]; simp; ring
    have hp0 : pderiv (lagW3 m) Ω = 0 := mv_eq_zero_of_eval_eq_zero h0
    by_contra hne
    have hle : Ω.degreeOf (lagW3 m) ≤ 2 := degreeOf_solveWronskian_le_two hMA (lagW3 m) (lagW3 m)
    rw [degreeOf_eq_sup] at hne
    obtain ⟨d, hd, hdm⟩ : ∃ d ∈ Ω.support, d (lagW3 m) ≠ 0 := by
      by_contra hall; push Not at hall
      exact hne (Nat.eq_zero_of_le_zero (Finset.sup_le fun d hd ↦ by simp [hall d hd]))
    have hc : (pderiv (lagW3 m) Ω).coeff (d - Finsupp.single (lagW3 m) 1) = 0 := by rw [hp0]; rfl
    rw [coeff_pderiv] at hc
    have hadd : d - Finsupp.single (lagW3 m) 1 + Finsupp.single (lagW3 m) 1 = d := by
      ext v; by_cases hv : v = lagW3 m
      · subst hv; simp; omega
      · simp [hv]
    rw [hadd] at hc
    have hsub : (d - Finsupp.single (lagW3 m) 1 : Vertex 4 →₀ ℕ) (lagW3 m) + 1 = d (lagW3 m) := by
      simp; omega
    have hcast : (((d - Finsupp.single (lagW3 m) 1 : Vertex 4 →₀ ℕ) (lagW3 m) : K) + 1) ≠ 0 := by
      have hne0 : (d - Finsupp.single (lagW3 m) 1 : Vertex 4 →₀ ℕ) (lagW3 m) + 1 ≠ 0 := by omega
      exact_mod_cast hne0
    exact (mem_support_iff.mp hd) ((mul_eq_zero.mp hc).resolve_right hcast)
  have hC₀_deg_m : C₀.degreeOf (lagW3 m) = 0 := by
    have hVne : ((X (lagW1 a) - X (lagW1 b)) * (X (lagW1 a) - X (lagW1 c)) *
        (X (lagW1 b) - X (lagW1 c)) : MvPolynomial (Vertex 4) K) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (X_sub_X_ne_zero hWa) (X_sub_X_ne_zero hWb)) (X_sub_X_ne_zero hWc)
    have hm := degreeOf_mul_eq hC₀_ne hVne (n := lagW3 m)
    have hfac' : C₀ * ((X (lagW1 a) - X (lagW1 b)) * (X (lagW1 a) - X (lagW1 c)) *
        (X (lagW1 b) - X (lagW1 c))) = Ω := by rw [hΩ_fac]; ring
    rw [hfac', hΩ_deg_m] at hm
    omega
  -- Step 2: Define the 3 restricted Wronskian polynomials on `w1_b = w1_c`, `w1_a = w1_c`, `w1_a = w1_b`!
  let W_bc : MvPolynomial (Vertex 4) K :=
    aeval (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K) (lagW1 b) (X (lagW1 c)))
      (solveWronskian P (lagW1 a))
  let W_ac : MvPolynomial (Vertex 4) K :=
    aeval (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K) (lagW1 a) (X (lagW1 c)))
      (solveWronskian P (lagW1 b))
  let W_ab : MvPolynomial (Vertex 4) K :=
    aeval (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K) (lagW1 a) (X (lagW1 b)))
      (solveWronskian P (lagW1 c))
  -- Also build a nonzero diagonal witness `D ≠ 0` (either `A|_{w1_a=w1_b=w1_c}` or `B|_{w1_a=w1_b=w1_c}`)!
  let diagSub : Vertex 4 → MvPolynomial (Vertex 4) K := fun v ↦
    if v = lagW1 a ∨ v = lagW1 b then X (lagW1 c) else X v
  have hdiag_ne : aeval diagSub (pderiv top4V P) ≠ 0 ∨ aeval diagSub (topFreeB P) ≠ 0 := by
    rcases htop_ne with ⟨x₀, x₁, x₂, hne⟩ | ⟨x₀, x₁, x₂, hne⟩
    · left
      obtain ⟨y, hy⟩ := CubeType.exists_eval_ne_zero_iff.mpr hne
      intro h0
      have hev := congrArg (eval (topProfile x₀ x₁ x₂ y 0)) h0
      rw [map_zero, eval_aeval_eq] at hev
      have harg : (fun v ↦ eval (topProfile x₀ x₁ x₂ y 0) (diagSub v)) = topProfile x₀ x₁ x₂ y 0 := by
        funext v; dsimp only [diagSub]; split_ifs with h
        · rcases h with rfl | rfl <;>
            simp [topProfile, weight_lagW1]
        · simp
      rw [harg, ← eval_topA] at hev
      exact hy hev
    · right
      obtain ⟨y, hy⟩ := CubeType.exists_eval_ne_zero_iff.mpr hne
      intro h0
      have hev := congrArg (eval (topProfile x₀ x₁ x₂ y 0)) h0
      rw [map_zero, eval_aeval_eq] at hev
      have harg : (fun v ↦ eval (topProfile x₀ x₁ x₂ y 0) (diagSub v)) = topProfile x₀ x₁ x₂ y 0 := by
        funext v; dsimp only [diagSub]; split_ifs with h
        · rcases h with rfl | rfl <;>
            simp [topProfile, weight_lagW1]
        · simp
      rw [harg, eval_topFreeB] at hev
      have hupd : Function.update (topProfile x₀ x₁ x₂ y 0) top4V 0 = topProfile x₀ x₁ x₂ y 0 := by
        rw [Function.update_eq_self_iff]; exact topProfile_top4V x₀ x₁ x₂ y 0
      rw [hupd, ← eval_topB] at hev
      exact hy hev
  -- Suppose for contradiction that ALL THREE of `W_bc, W_ac, W_ab` are nonzero!
  by_contra hnone
  push Not at hnone
  obtain ⟨⟨f_bc, hfbc_eq, hfbc_ne⟩, ⟨f_ac, hfac_eq, hfac_ne⟩, ⟨f_ab, hfab_eq, hfab_ne⟩⟩ := hnone
  have hWbc_ne : W_bc ≠ 0 := fun h0 ↦ hfbc_ne (by
    have := congrArg (eval f_bc) h0
    rw [map_zero, eval_aeval_eq] at this
    have harg : (fun v ↦ eval f_bc (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K)
        (lagW1 b) (X (lagW1 c)) v)) = f_bc := by
      funext v; by_cases hv : v = lagW1 b
      · subst hv; simp [Function.update_self, hfbc_eq]
      · simp [Function.update_of_ne hv]
    rwa [harg] at this)
  have hWac_ne : W_ac ≠ 0 := fun h0 ↦ hfac_ne (by
    have := congrArg (eval f_ac) h0
    rw [map_zero, eval_aeval_eq] at this
    have harg : (fun v ↦ eval f_ac (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K)
        (lagW1 a) (X (lagW1 c)) v)) = f_ac := by
      funext v; by_cases hv : v = lagW1 a
      · subst hv; simp [Function.update_self, hfac_eq]
      · simp [Function.update_of_ne hv]
    rwa [harg] at this)
  have hWab_ne : W_ab ≠ 0 := fun h0 ↦ hfab_ne (by
    have := congrArg (eval f_ab) h0
    rw [map_zero, eval_aeval_eq] at this
    have harg : (fun v ↦ eval f_ab (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K)
        (lagW1 a) (X (lagW1 b)) v)) = f_ab := by
      funext v; by_cases hv : v = lagW1 a
      · subst hv; simp [Function.update_self, hfab_eq]
      · simp [Function.update_of_ne hv]
    rwa [harg] at this)
  -- Pick ONE evaluation `g` where `C₀`, `D`, and independent copies of `W_bc, W_ac, W_ab`
  -- (sharing all vertices outside `{lagW1 a, lagW1 b, lagW1 c, lagW3 m}`!) are ALL nonzero!
  -- Specifically, work over `Vertex 4 ⊕ (Fin 3 × Fin 4)` where the 3 extra copies supply
  -- independent values for `(lagW1 a, lagW1 b, lagW1 c, lagW3 m)` in `W_bc, W_ac, W_ab`!
  let idx (k : Fin 3) (v : Vertex 4) : Vertex 4 ⊕ (Fin 3 × Fin 4) :=
    if v = lagW1 a then Sum.inr (k, 0)
    else if v = lagW1 b then Sum.inr (k, 1)
    else if v = lagW1 c then Sum.inr (k, 2)
    else if v = lagW3 m then Sum.inr (k, 3)
    else Sum.inl v
  have hidx_inj (k : Fin 3) : Function.Injective (idx k) := by
    intro v₁ v₂ h
    dsimp only [idx] at h
    split_ifs at h with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
    all_goals first
      | (subst_vars; rfl)
      | (exact Sum.inl.inj h)
      | (exfalso; simp at h)
  let D : MvPolynomial (Vertex 4) K :=
    if h : aeval diagSub (pderiv top4V P) ≠ 0 then aeval diagSub (pderiv top4V P)
    else aeval diagSub (topFreeB P)
  have hD_ne : D ≠ 0 := by
    dsimp only [D]; split_ifs with h
    · exact h
    · exact hdiag_ne.resolve_left h
  let big : MvPolynomial (Vertex 4 ⊕ (Fin 3 × Fin 4)) K :=
    rename Sum.inl C₀ * rename Sum.inl D *
    rename (idx 0) W_bc * rename (idx 1) W_ac * rename (idx 2) W_ab
  have hbig_ne : big ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_) ?_
    · intro h0; exact hC₀_ne (MvPolynomial.rename_injective Sum.inl Sum.inl_injective (by simpa using h0))
    · intro h0; exact hD_ne (MvPolynomial.rename_injective Sum.inl Sum.inl_injective (by simpa using h0))
    · intro h0; exact hWbc_ne (MvPolynomial.rename_injective (idx 0) (hidx_inj 0) (by simpa using h0))
    · intro h0; exact hWac_ne (MvPolynomial.rename_injective (idx 1) (hidx_inj 1) (by simpa using h0))
    · intro h0; exact hWab_ne (MvPolynomial.rename_injective (idx 2) (hidx_inj 2) (by simpa using h0))
  obtain ⟨G, hG⟩ := CubeType.exists_eval_ne_zero_iff.mpr hbig_ne
  simp only [big, map_mul, eval_rename] at hG
  have hG_C0 : eval (G ∘ Sum.inl) C₀ ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hG)))
  have hG_D : eval (G ∘ Sum.inl) D ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hG)))
  have hG_Wbc : eval (G ∘ idx 0) W_bc ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hG))
  have hG_Wac : eval (G ∘ idx 1) W_ac ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul hG)
  have hG_Wab : eval (G ∘ idx 2) W_ab ≠ 0 :=
    right_ne_zero_of_mul hG
  -- Specialize `A₀, A₁, B₀, B₁` to `MvPolynomial (Fin 3) K` using base assignment `g := G ∘ Sum.inl`!
  let g : Vertex 4 → K := G ∘ Sum.inl
  let emb3 : Vertex 4 → MvPolynomial (Fin 3) K := fun v ↦
    if v = lagW1 a then X 0
    else if v = lagW1 b then X 1
    else if v = lagW1 c then X 2
    else C (g v)
  let A₀_3 : MvPolynomial (Fin 3) K :=
    aeval emb3 (aeval (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K) (lagW3 m) 0) (pderiv top4V P))
  let A₁_3 : MvPolynomial (Fin 3) K := aeval emb3 (pderiv (lagW3 m) (pderiv top4V P))
  let B₀_3 : MvPolynomial (Fin 3) K :=
    aeval emb3 (aeval (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K) (lagW3 m) 0) (topFreeB P))
  let B₁_3 : MvPolynomial (Fin 3) K := aeval emb3 (pderiv (lagW3 m) (topFreeB P))
  have hemb_ev (F : MvPolynomial (Vertex 4) K) (p : Fin 3 → K) :
      eval p (aeval emb3 F) =
      eval (fun v ↦ if v = lagW1 a then p 0 else if v = lagW1 b then p 1
        else if v = lagW1 c then p 2 else g v) F := by
    rw [eval_aeval_eq]; congr 2; funext v; dsimp only [emb3]; split_ifs <;> simp
  have hemb_MA (F : MvPolynomial (Vertex 4) K) (hF : IsMultiAffine F) : IsMA3 (aeval emb3 F) := by
    intro i
    let vi : Vertex 4 := if i = 0 then lagW1 a else if i = 1 then lagW1 b else lagW1 c
    have hXdeg (u : Vertex 4) : (emb3 u).degreeOf i ≤ if u = vi then 1 else 0 := by
      have hX_self (j : Fin 3) : (X j : MvPolynomial (Fin 3) K).degreeOf j = 1 := by
        simp [X, degreeOf_monomial_eq]
      have hX_ne {j k : Fin 3} (hjk : j ≠ k) : (X j : MvPolynomial (Fin 3) K).degreeOf k = 0 := by
        simp [X, degreeOf_monomial_eq, hjk]
      fin_cases i
      · change (emb3 u).degreeOf 0 ≤ if u = lagW1 a then 1 else 0
        dsimp only [emb3]
        by_cases h1 : u = lagW1 a
        · rw [ite_eq_left h1, ite_eq_left h1, hX_self]
        · rw [ite_eq_right h1, ite_eq_right h1]
          by_cases h2 : u = lagW1 b
          · rw [ite_eq_left h2, hX_ne (by decide : (1 : Fin 3) ≠ 0)]
          · rw [ite_eq_right h2]
            by_cases h3 : u = lagW1 c
            · rw [ite_eq_left h3, hX_ne (by decide : (2 : Fin 3) ≠ 0)]
            · rw [ite_eq_right h3, degreeOf_C]
      · change (emb3 u).degreeOf 1 ≤ if u = lagW1 b then 1 else 0
        dsimp only [emb3]
        by_cases h1 : u = lagW1 a
        · rw [ite_eq_left h1, ite_eq_right (h1.symm ▸ hWa), hX_ne (by decide : (0 : Fin 3) ≠ 1)]
        · rw [ite_eq_right h1]
          by_cases h2 : u = lagW1 b
          · rw [ite_eq_left h2, ite_eq_left h2, hX_self]
          · rw [ite_eq_right h2, ite_eq_right h2]
            by_cases h3 : u = lagW1 c
            · rw [ite_eq_left h3, hX_ne (by decide : (2 : Fin 3) ≠ 1)]
            · rw [ite_eq_right h3, degreeOf_C]
      · change (emb3 u).degreeOf 2 ≤ if u = lagW1 c then 1 else 0
        dsimp only [emb3]
        by_cases h1 : u = lagW1 a
        · rw [ite_eq_left h1, ite_eq_right (h1.symm ▸ hWb), hX_ne (by decide : (0 : Fin 3) ≠ 2)]
        · rw [ite_eq_right h1]
          by_cases h2 : u = lagW1 b
          · rw [ite_eq_left h2, ite_eq_right (h2.symm ▸ hWc), hX_ne (by decide : (1 : Fin 3) ≠ 2)]
          · rw [ite_eq_right h2]
            by_cases h3 : u = lagW1 c
            · rw [ite_eq_left h3, ite_eq_left h3, hX_self]
            · rw [ite_eq_right h3, ite_eq_right h3, degreeOf_C]
    rw [eq_sum_sqExp_of_multiaffine hF, map_sum]
    refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun S _ ↦ ?_)
    rw [map_mul, aeval_C, algebraMap_eq, map_prod]
    refine (degreeOf_C_mul_le _ i _).trans ?_
    simp only [aeval_X]
    have hprod_le : ∀ T : Finset (Vertex 4),
        (∏ u ∈ T, emb3 u).degreeOf i ≤ ∑ u ∈ T, if u = vi then 1 else 0 := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | insert u s hus ih =>
        rw [Finset.prod_insert hus, Finset.sum_insert hus]
        exact (degreeOf_mul_le i _ _).trans (Nat.add_le_add (hXdeg u) ih)
    refine (hprod_le S).trans ?_
    simp only [Finset.sum_ite_eq']
    split_ifs <;> omega
  have hA0_MA : IsMA3 A₀_3 := by
    apply hemb_MA
    intro v
    rw [eq_sum_sqExp_of_multiaffine (isMultiAffine_pderiv_top4V hMA), map_sum]
    refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun S _ ↦ ?_)
    rw [map_mul, aeval_C, algebraMap_eq, map_prod]
    refine (degreeOf_C_mul_le _ v _).trans ?_
    let φ : MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial (Vertex 4) K :=
      aeval (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K) (lagW3 m) 0)
    by_cases hmS : lagW3 m ∈ S
    · have hp0 : (∏ u ∈ S, φ (X u)) = 0 := Finset.prod_eq_zero hmS (by simp [φ])
      change (∏ u ∈ S, φ (X u)).degreeOf v ≤ 1
      rw [hp0, degreeOf_zero]; omega
    · have hpeq : (∏ u ∈ S, φ (X u)) = ∏ u ∈ S, (X u : MvPolynomial (Vertex 4) K) :=
        Finset.prod_congr rfl fun u hu ↦ by simp [φ, show u ≠ lagW3 m from fun h ↦ hmS (h ▸ hu)]
      change (∏ u ∈ S, φ (X u)).degreeOf v ≤ 1
      rw [hpeq, ← monomial_sqExp, degreeOf_monomial_eq _ _ one_ne_zero, sqExp_apply]
      split_ifs <;> omega
  have hB0_MA : IsMA3 B₀_3 := by
    apply hemb_MA
    intro v
    rw [eq_sum_sqExp_of_multiaffine (isMultiAffine_topFreeB hMA), map_sum]
    refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun S _ ↦ ?_)
    rw [map_mul, aeval_C, algebraMap_eq, map_prod]
    refine (degreeOf_C_mul_le _ v _).trans ?_
    let φ : MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial (Vertex 4) K :=
      aeval (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K) (lagW3 m) 0)
    by_cases hmS : lagW3 m ∈ S
    · have hp0 : (∏ u ∈ S, φ (X u)) = 0 := Finset.prod_eq_zero hmS (by simp [φ])
      change (∏ u ∈ S, φ (X u)).degreeOf v ≤ 1
      rw [hp0, degreeOf_zero]; omega
    · have hpeq : (∏ u ∈ S, φ (X u)) = ∏ u ∈ S, (X u : MvPolynomial (Vertex 4) K) :=
        Finset.prod_congr rfl fun u hu ↦ by simp [φ, show u ≠ lagW3 m from fun h ↦ hmS (h ▸ hu)]
      change (∏ u ∈ S, φ (X u)).degreeOf v ≤ 1
      rw [hpeq, ← monomial_sqExp, degreeOf_monomial_eq _ _ one_ne_zero, sqExp_apply]
      split_ifs <;> omega
  have hA1_MA : IsMA3 A₁_3 := hemb_MA _ (fun v ↦ (degreeOf_pderiv_le' _ v _).trans (isMultiAffine_pderiv_top4V hMA v))
  have hB1_MA : IsMA3 B₁_3 := hemb_MA _ (fun v ↦ (degreeOf_pderiv_le' _ v _).trans (isMultiAffine_topFreeB hMA v))
  -- Verify `A₁_3 * B₀_3 - A₀_3 * B₁_3 = C (eval g C₀) * (X 0 - X 1) * (X 0 - X 2) * (X 1 - X 2)`!
  have hΩ_3 : A₁_3 * B₀_3 - A₀_3 * B₁_3 =
      C (eval g C₀) * (X 0 - X 1) * (X 0 - X 2) * (X 1 - X 2) := by
    apply MvPolynomial.funext
    intro p
    simp only [map_sub, map_mul, eval_C, eval_X, A₀_3, A₁_3, B₀_3, B₁_3, hemb_ev]
    let f : Vertex 4 → K := fun v ↦
      if v = lagW1 a then p 0 else if v = lagW1 b then p 1
      else if v = lagW1 c then p 2 else g v
    have hf0_ev (F : MvPolynomial (Vertex 4) K) :
        eval f (aeval (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K) (lagW3 m) 0) F) =
        eval (Function.update f (lagW3 m) 0) F := by
      rw [eval_aeval_eq]; congr 2; funext v; by_cases hv : v = lagW3 m
      · subst hv; simp
      · simp [Function.update_of_ne hv]
    have hW_eq := congrArg (eval (Function.update f (lagW3 m) 0)) hΩ_fac
    simp only [Ω, solveWronskian, map_sub, map_mul, eval_X] at hW_eq
    have hdA_eq : eval (Function.update f (lagW3 m) 0) (pderiv (lagW3 m) (pderiv top4V P)) =
        eval f (pderiv (lagW3 m) (pderiv top4V P)) := by
      rw [eval_pderiv_of_isMultiAffine (isMultiAffine_pderiv_top4V hMA),
        eval_pderiv_of_isMultiAffine (isMultiAffine_pderiv_top4V hMA)]; simp
    have hdB_eq : eval (Function.update f (lagW3 m) 0) (pderiv (lagW3 m) (topFreeB P)) =
        eval f (pderiv (lagW3 m) (topFreeB P)) := by
      rw [eval_pderiv_of_isMultiAffine (isMultiAffine_topFreeB hMA),
        eval_pderiv_of_isMultiAffine (isMultiAffine_topFreeB hMA)]; simp
    -- `C₀` does not depend on `lagW1 a, lagW1 b, lagW1 c, lagW3 m`, so `eval (update f (lagW3 m) 0) C₀ = eval g C₀`!
    have hC0_ev : eval (Function.update f (lagW3 m) 0) C₀ = eval g C₀ := by
      rw [eval_eq, eval_eq]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      congr 1
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hv_vars : v ∈ C₀.vars := (mem_vars_iff_mem_support v).mpr ⟨d, hd, hv⟩
      have hne_a : v ≠ lagW1 a := fun h ↦
        (mem_vars_iff_degreeOf_ne_zero.mp hv_vars) (h ▸ hC₀_deg0 _ (Or.inl rfl))
      have hne_b : v ≠ lagW1 b := fun h ↦
        (mem_vars_iff_degreeOf_ne_zero.mp hv_vars) (h ▸ hC₀_deg0 _ (Or.inr (Or.inl rfl)))
      have hne_c : v ≠ lagW1 c := fun h ↦
        (mem_vars_iff_degreeOf_ne_zero.mp hv_vars) (h ▸ hC₀_deg0 _ (Or.inr (Or.inr rfl)))
      have hne_m : v ≠ lagW3 m := fun h ↦
        (mem_vars_iff_degreeOf_ne_zero.mp hv_vars) (h ▸ hC₀_deg_m)
      simp [f, hne_a, hne_b, hne_c, hne_m]
    have hfa : Function.update f (lagW3 m) 0 (lagW1 a) = p 0 := by
      simp [Function.update_of_ne (lagW1_ne_lagW3 a m), f]
    have hfb : Function.update f (lagW3 m) 0 (lagW1 b) = p 1 := by
      simp [Function.update_of_ne (lagW1_ne_lagW3 b m), f, hWa.symm]
    have hfc : Function.update f (lagW3 m) 0 (lagW1 c) = p 2 := by
      simp [Function.update_of_ne (lagW1_ne_lagW3 c m), f, hWb.symm, hWc.symm]
    rw [hdA_eq, hdB_eq, hC0_ev, hfa, hfb, hfc] at hW_eq
    rw [hf0_ev, hf0_ev]
    linear_combination hW_eq
  -- Verify nonvanishing at diagonal `(g (lagW1 c), g (lagW1 c), g (lagW1 c))`!
  have hdiag3 : ∃ u : K, eval (fun _ ↦ u) A₀_3 ≠ 0 ∨ eval (fun _ ↦ u) A₁_3 ≠ 0 ∨
      eval (fun _ ↦ u) B₀_3 ≠ 0 ∨ eval (fun _ ↦ u) B₁_3 ≠ 0 := by
    refine ⟨g (lagW1 c), ?_⟩
    by_contra hall; push Not at hall
    obtain ⟨h1, h2, h3, h4⟩ := hall
    let g_diag : Vertex 4 → K := fun v ↦
      if v = lagW1 a ∨ v = lagW1 b then g (lagW1 c) else g v
    have hg_eq : (fun v ↦ if v = lagW1 a then g (lagW1 c) else if v = lagW1 b then g (lagW1 c)
        else if v = lagW1 c then g (lagW1 c) else g v) = g_diag := by
      funext v; dsimp only [g_diag]; by_cases h1' : v = lagW1 a <;> by_cases h2' : v = lagW1 b <;>
        by_cases h3' : v = lagW1 c <;> simp [h1', h2', h3']
    have hD_ev (F : MvPolynomial (Vertex 4) K) : eval g (aeval diagSub F) = eval g_diag F := by
      rw [eval_aeval_eq]; congr 2; funext v; dsimp only [diagSub, g_diag]; split_ifs <;> simp
    have hA_zero : eval g_diag (pderiv top4V P) = 0 := by
      have ha := eval_update_of_degreeOf_le_one (isMultiAffine_pderiv_top4V hMA (lagW3 m))
        g_diag (g_diag (lagW3 m))
      rw [Function.update_eq_self] at ha
      simp only [A₀_3, A₁_3, hemb_ev, hg_eq] at h1 h2
      have h1' : eval (Function.update g_diag (lagW3 m) 0) (pderiv top4V P) = 0 := by
        rw [eval_aeval_eq] at h1
        have harg : (fun v ↦ eval g_diag (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K)
            (lagW3 m) 0 v)) = Function.update g_diag (lagW3 m) 0 := by
          funext v; by_cases hv : v = lagW3 m <;> simp [hv]
        rwa [harg] at h1
      rw [ha, h1', h2]; ring
    have hB_zero : eval g_diag (topFreeB P) = 0 := by
      have hb := eval_update_of_degreeOf_le_one (isMultiAffine_topFreeB hMA (lagW3 m))
        g_diag (g_diag (lagW3 m))
      rw [Function.update_eq_self] at hb
      simp only [B₀_3, B₁_3, hemb_ev, hg_eq] at h3 h4
      have h3' : eval (Function.update g_diag (lagW3 m) 0) (topFreeB P) = 0 := by
        rw [eval_aeval_eq] at h3
        have harg : (fun v ↦ eval g_diag (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K)
            (lagW3 m) 0 v)) = Function.update g_diag (lagW3 m) 0 := by
          funext v; by_cases hv : v = lagW3 m <;> simp [hv]
        rwa [harg] at h3
      rw [hb, h3', h4]; ring
    apply hG_D
    dsimp only [D]; split_ifs
    · rw [hD_ev]; exact hA_zero
    · rw [hD_ev]; exact hB_zero
  -- Helper: relate `pderiv k (aeval emb3 F)` back to `pderiv (lagW1 _) F`!
  have hpd_emb (F : MvPolynomial (Vertex 4) K) (i : Fin 3) (v_i : Vertex 4)
      (hvi : (i = 0 ∧ v_i = lagW1 a) ∨ (i = 1 ∧ v_i = lagW1 b) ∨ (i = 2 ∧ v_i = lagW1 c)) :
      pderiv i (aeval emb3 F) = aeval emb3 (pderiv v_i F) := by
    induction F using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p w ih =>
      simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, map_add, ih]
      rcases hvi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · dsimp only [emb3]; by_cases h1 : w = lagW1 a
        · subst h1; simp [pderiv_X]
        · by_cases h2 : w = lagW1 b
          · subst h2; simp [h1, pderiv_X]
          · by_cases h3 : w = lagW1 c
            · subst h3; simp [h1, h2, pderiv_X]
            · simp [h1, h2, h3, pderiv_X]
      · dsimp only [emb3]; by_cases h1 : w = lagW1 a
        · subst h1; simp [hWa, pderiv_X]
        · by_cases h2 : w = lagW1 b
          · subst h2; simp [h1, pderiv_X]
          · by_cases h3 : w = lagW1 c
            · subst h3; simp [h1, h2, pderiv_X]
            · simp [h1, h2, h3, pderiv_X]
      · dsimp only [emb3]; by_cases h1 : w = lagW1 a
        · subst h1; simp [hWb, pderiv_X]
        · by_cases h2 : w = lagW1 b
          · subst h2; simp [h1, hWc, pderiv_X]
          · by_cases h3 : w = lagW1 c
            · subst h3; simp [h1, h2, pderiv_X]
            · simp [h1, h2, h3, pderiv_X]
  have hpd_zero (F : MvPolynomial (Vertex 4) K) (v : Vertex 4) (hv : v ≠ lagW3 m) :
      pderiv v (aeval (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K) (lagW3 m) 0) F) =
      aeval (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K) (lagW3 m) 0) (pderiv v F) := by
    induction F using MvPolynomial.induction_on with
    | C r => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p w ih =>
      simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, map_add, ih]
      by_cases hwm : w = lagW3 m
      · subst hwm; simp [Function.update_self, pderiv_X, hv.symm]
      · rw [Function.update_of_ne hwm]
        by_cases hwv : w = v
        · subst hwv; simp [pderiv_X]
        · simp [pderiv_X, hwv]
  -- Helper: show `eval f (solveWronskian P w) = 0` from `Vand3PairIndep` when `f` matches `g` outside `{a,b,c,m}`!
  have hkill_W (f : Vertex 4 → K) (k : Fin 3) (w : Vertex 4)
      (hkw : (k = 0 ∧ w = lagW1 a) ∨ (k = 1 ∧ w = lagW1 b) ∨ (k = 2 ∧ w = lagW1 c))
      (hagree : ∀ v : Vertex 4, v ≠ lagW1 a → v ≠ lagW1 b → v ≠ lagW1 c → v ≠ lagW3 m → f v = g v)
      (hvand : eval ![f (lagW1 a), f (lagW1 b), f (lagW1 c)] (pderiv k A₀_3 + C (f (lagW3 m)) * pderiv k A₁_3) *
        eval ![f (lagW1 a), f (lagW1 b), f (lagW1 c)] (B₀_3 + C (f (lagW3 m)) * B₁_3) =
        eval ![f (lagW1 a), f (lagW1 b), f (lagW1 c)] (pderiv k B₀_3 + C (f (lagW3 m)) * pderiv k B₁_3) *
        eval ![f (lagW1 a), f (lagW1 b), f (lagW1 c)] (A₀_3 + C (f (lagW3 m)) * A₁_3)) :
      eval f (solveWronskian P w) = 0 := by
    have hw_ne_m : w ≠ lagW3 m := by
      rcases hkw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact lagW1_ne_lagW3 _ m
    simp only [A₀_3, A₁_3, B₀_3, B₁_3, hpd_emb _ k w hkw, hpd_zero _ w hw_ne_m,
      map_add, map_mul, eval_C, hemb_ev] at hvand
    have hpt_eq : (fun v ↦ if v = lagW1 a then ![f (lagW1 a), f (lagW1 b), f (lagW1 c)] 0
        else if v = lagW1 b then ![f (lagW1 a), f (lagW1 b), f (lagW1 c)] 1
        else if v = lagW1 c then ![f (lagW1 a), f (lagW1 b), f (lagW1 c)] 2
        else g v) = Function.update f (lagW3 m) (g (lagW3 m)) := by
      funext v
      by_cases h1 : v = lagW1 a
      · subst h1; simp [Function.update_of_ne (lagW1_ne_lagW3 a m)]
      · by_cases h2 : v = lagW1 b
        · subst h2; simp [h1, Function.update_of_ne (lagW1_ne_lagW3 b m)]
        · by_cases h3 : v = lagW1 c
          · subst h3; simp [h1, h2, Function.update_of_ne (lagW1_ne_lagW3 c m)]
          · by_cases h4 : v = lagW3 m
            · subst h4; simp [h1, h2, h3]
            · simp [h1, h2, h3, h4, hagree v h1 h2 h3 h4]
    rw [hpt_eq] at hvand
    -- Express `eval f F` in terms of `eval (update f (lagW3 m) 0) F + f (lagW3 m) * eval (update f (lagW3 m) (g (lagW3 m))) (pderiv (lagW3 m) F)`
    have hsplit (F : MvPolynomial (Vertex 4) K) (hF : IsMultiAffine F) :
        eval (Function.update f (lagW3 m) (g (lagW3 m)))
          (aeval (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K) (lagW3 m) 0) F) +
        f (lagW3 m) * eval (Function.update f (lagW3 m) (g (lagW3 m))) (pderiv (lagW3 m) F) =
        eval f F := by
      have h1 := eval_update_of_degreeOf_le_one (hF (lagW3 m)) f (f (lagW3 m))
      rw [Function.update_eq_self] at h1
      have h0_ev : eval (Function.update f (lagW3 m) (g (lagW3 m)))
          (aeval (Function.update (X : Vertex 4 → MvPolynomial (Vertex 4) K) (lagW3 m) 0) F) =
          eval (Function.update f (lagW3 m) 0) F := by
        rw [eval_aeval_eq]; congr 2; funext v; by_cases hv : v = lagW3 m <;> simp [hv]
      have hpd_ev : eval (Function.update f (lagW3 m) (g (lagW3 m))) (pderiv (lagW3 m) F) =
          eval f (pderiv (lagW3 m) F) := by
        rw [eval_pderiv_of_isMultiAffine hF, eval_pderiv_of_isMultiAffine hF]; simp
      rw [h0_ev, hpd_ev, add_comm, ← h1]
    have hAMA := isMultiAffine_pderiv_top4V hMA
    have hBMA := isMultiAffine_topFreeB hMA
    have hdAMA : IsMultiAffine (pderiv w (pderiv top4V P)) := fun v ↦ (degreeOf_pderiv_le' w v _).trans (hAMA v)
    have hdBMA : IsMultiAffine (pderiv w (topFreeB P)) := fun v ↦ (degreeOf_pderiv_le' w v _).trans (hBMA v)
    have hcommA : pderiv w (pderiv (lagW3 m) (pderiv top4V P)) = pderiv (lagW3 m) (pderiv w (pderiv top4V P)) := by
      ext d; simp only [coeff_pderiv, add_right_comm, Finsupp.add_apply,
        Finsupp.single_eq_of_ne hw_ne_m, Finsupp.single_eq_of_ne hw_ne_m.symm, add_zero]; ring
    have hcommB : pderiv w (pderiv (lagW3 m) (topFreeB P)) = pderiv (lagW3 m) (pderiv w (topFreeB P)) := by
      ext d; simp only [coeff_pderiv, add_right_comm, Finsupp.add_apply,
        Finsupp.single_eq_of_ne hw_ne_m, Finsupp.single_eq_of_ne hw_ne_m.symm, add_zero]; ring
    rw [hcommA, hcommB] at hvand
    rw [hsplit (pderiv w (pderiv top4V P)) hdAMA, hsplit (topFreeB P) hBMA,
      hsplit (pderiv w (topFreeB P)) hdBMA, hsplit (pderiv top4V P) hAMA] at hvand
    simp only [solveWronskian, map_sub, map_mul]
    linear_combination hvand
  -- Apply `vandermonde3_pair_indep` and kill the matching `W_bc / W_ac / W_ab`!
  rcases vandermonde3_pair_indep hA0_MA hA1_MA hB0_MA hB1_MA hG_C0 hΩ_3 hdiag3 with h0 | h1 | h2
  · apply hG_Wbc
    have hfev : eval (G ∘ idx 0) W_bc =
        eval (Function.update (G ∘ idx 0) (lagW1 b) ((G ∘ idx 0) (lagW1 c)))
          (solveWronskian P (lagW1 a)) := by
      rw [eval_aeval_eq]; congr 2; funext v; by_cases hv : v = lagW1 b
      · subst hv; simp [Function.update_self]
      · simp [Function.update_of_ne hv]
    rw [hfev]
    refine hkill_W _ 0 (lagW1 a) (Or.inl ⟨rfl, rfl⟩) ?_ (h0 _ ?_ _)
    · intro v h1' h2' h3' h4'
      simp [idx, h1', h2', h3', h4', g]
    · simp [Function.update_self, Function.update_of_ne hWc.symm]
  · apply hG_Wac
    have hfev : eval (G ∘ idx 1) W_ac =
        eval (Function.update (G ∘ idx 1) (lagW1 a) ((G ∘ idx 1) (lagW1 c)))
          (solveWronskian P (lagW1 b)) := by
      rw [eval_aeval_eq]; congr 2; funext v; by_cases hv : v = lagW1 a
      · subst hv; simp [Function.update_self]
      · simp [Function.update_of_ne hv]
    rw [hfev]
    refine hkill_W _ 1 (lagW1 b) (Or.inr (Or.inl ⟨rfl, rfl⟩)) ?_ (h1 _ ?_ _)
    · intro v h1' h2' h3' h4'
      simp [idx, h1', h2', h3', h4', g]
    · simp [Function.update_self, Function.update_of_ne hWb.symm]
  · apply hG_Wab
    have hfev : eval (G ∘ idx 2) W_ab =
        eval (Function.update (G ∘ idx 2) (lagW1 a) ((G ∘ idx 2) (lagW1 b)))
          (solveWronskian P (lagW1 c)) := by
      rw [eval_aeval_eq]; congr 2; funext v; by_cases hv : v = lagW1 a
      · subst hv; simp [Function.update_self]
      · simp [Function.update_of_ne hv]
    rw [hfev]
    refine hkill_W _ 2 (lagW1 c) (Or.inr (Or.inr ⟨rfl, rfl⟩)) ?_ (h2 _ ?_ _)
    · intro v h1' h2' h3' h4'
      simp [idx, h1', h2', h3', h4', g]
    · simp [Function.update_self, Function.update_of_ne hWa.symm]

/-- **Main Vandermonde Transfer Theorem (`vandermonde_transfer`)**:
If `solveWronskian P (lagW3 m)` vanishes on all three weight-1 pairs of `{a, b, c} ⊂ Fin 4`
(with fourth index `d`) and `topA ≢ 0 ∨ topB ≢ 0`, then there exists a pair `(u, v)` with third `w`
in `{a, b, c}` such that for EVERY `m' : Fin 4`:
`(∀ f, f (lagW1 w) = f (lagW1 d) → eval f (solveWronskian P (lagW3 m')) = 0) →
 (∀ f, f (lagW1 u) = f (lagW1 v) → eval f (solveWronskian P (lagW3 m')) = 0)`! -/
theorem vandermonde_transfer [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hIrr : Irreducible P) (hFS : FullSupport P) (hMA : IsMultiAffine P)
    (htop_ne : (∃ x₀ x₁ x₂ : K, topA P x₀ x₁ x₂ ≠ 0) ∨ (∃ x₀ x₁ x₂ : K, topB P x₀ x₁ x₂ ≠ 0))
    {m a b c d : Fin 4}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d)
    (h_ab : ∀ f : Vertex 4 → K, f (lagW1 a) = f (lagW1 b) → eval f (solveWronskian P (lagW3 m)) = 0)
    (h_ac : ∀ f : Vertex 4 → K, f (lagW1 a) = f (lagW1 c) → eval f (solveWronskian P (lagW3 m)) = 0)
    (h_bc : ∀ f : Vertex 4 → K, f (lagW1 b) = f (lagW1 c) → eval f (solveWronskian P (lagW3 m)) = 0) :
    (∀ m' : Fin 4,
      (∀ f : Vertex 4 → K, f (lagW1 a) = f (lagW1 d) → eval f (solveWronskian P (lagW3 m')) = 0) →
      (∀ f : Vertex 4 → K, f (lagW1 b) = f (lagW1 c) → eval f (solveWronskian P (lagW3 m')) = 0)) ∨
    (∀ m' : Fin 4,
      (∀ f : Vertex 4 → K, f (lagW1 b) = f (lagW1 d) → eval f (solveWronskian P (lagW3 m')) = 0) →
      (∀ f : Vertex 4 → K, f (lagW1 a) = f (lagW1 c) → eval f (solveWronskian P (lagW3 m')) = 0)) ∨
    (∀ m' : Fin 4,
      (∀ f : Vertex 4 → K, f (lagW1 c) = f (lagW1 d) → eval f (solveWronskian P (lagW3 m')) = 0) →
      (∀ f : Vertex 4 → K, f (lagW1 a) = f (lagW1 b) → eval f (solveWronskian P (lagW3 m')) = 0)) := by
  -- Helper: `solveWronskian P (lagW1 w)|_{w1_u = w1_v} = 0` gives the transfer for `(u, v, w)`!
  have htransfer : ∀ {u v w : Fin 4}, u ≠ v → w ≠ u → w ≠ v → w ≠ d → u ≠ d →
      (∀ f : Vertex 4 → K, f (lagW1 u) = f (lagW1 v) → eval f (solveWronskian P (lagW1 w)) = 0) →
      ∀ m' : Fin 4,
      (∀ f : Vertex 4 → K, f (lagW1 w) = f (lagW1 d) → eval f (solveWronskian P (lagW3 m')) = 0) →
      (∀ f : Vertex 4 → K, f (lagW1 u) = f (lagW1 v) → eval f (solveWronskian P (lagW3 m')) = 0) := by
    intro u v w huv hwu hwv hwd hud hWw m' hWm'
    have hWw_indep := (solveWronskian_vanish_iff_cross_indep hMA
      (fun h ↦ hwu (lagW1_injective h)) (fun h ↦ hwv (lagW1_injective h)) (lagW1_ne_top4V w)).mp hWw
    have hWm'_indep := (solveWronskian_vanish_iff_cross_indep hMA
      (lagW1_ne_lagW3 w m').symm (lagW1_ne_lagW3 d m').symm (lagW3_ne_top4V m')).mp hWm'
    rw [solveWronskian_vanish_iff_cross_indep hMA
      (lagW1_ne_lagW3 u m').symm (lagW1_ne_lagW3 v m').symm (lagW3_ne_top4V m')]
    -- Prove polynomial identity on `MvPolynomial (Vertex 4 ⊕ Unit) K` (extra var = `val`)!
    let subUV : Vertex 4 → MvPolynomial (Vertex 4 ⊕ Unit) K := fun z ↦
      if z = lagW1 u then X (Sum.inl (lagW1 v)) else X (Sum.inl z)
    let subUV_val : Vertex 4 → MvPolynomial (Vertex 4 ⊕ Unit) K := fun z ↦
      if z = lagW3 m' then X (Sum.inr ())
      else if z = lagW1 u then X (Sum.inl (lagW1 v)) else X (Sum.inl z)
    let subWD : Vertex 4 → MvPolynomial (Vertex 4 ⊕ Unit) K := fun z ↦
      if z = lagW1 w then X (Sum.inl (lagW1 d))
      else if z = lagW1 u then X (Sum.inl (lagW1 v)) else X (Sum.inl z)
    let subWD_val : Vertex 4 → MvPolynomial (Vertex 4 ⊕ Unit) K := fun z ↦
      if z = lagW3 m' then X (Sum.inr ())
      else if z = lagW1 w then X (Sum.inl (lagW1 d))
      else if z = lagW1 u then X (Sum.inl (lagW1 v)) else X (Sum.inl z)
    let target : MvPolynomial (Vertex 4 ⊕ Unit) K :=
      aeval subUV (topFreeB P) * aeval subUV_val (pderiv top4V P) -
      aeval subUV_val (topFreeB P) * aeval subUV (pderiv top4V P)
    -- Show `A(f') * A(f'_val) * target = 0` AND `B(f') * B(f'_val) * target = 0`!
    have hkill_A : aeval subWD (pderiv top4V P) * aeval subWD_val (pderiv top4V P) * target = 0 := by
      apply mv_eq_zero_of_eval_eq_zero; intro F
      let f : Vertex 4 → K := Function.update (F ∘ Sum.inl) (lagW1 u) (F (Sum.inl (lagW1 v)))
      let val : K := F (Sum.inr ())
      have hfuv : f (lagW1 u) = f (lagW1 v) := by
        simp [f, Function.update_self, Function.update_of_ne (fun h ↦ huv (lagW1_injective h.symm))]
      let f' : Vertex 4 → K := Function.update f (lagW1 w) (f (lagW1 d))
      have h1 := hWw_indep f hfuv (f (lagW1 d))
      have hfval_uv : Function.update f (lagW3 m') val (lagW1 u) =
          Function.update f (lagW3 m') val (lagW1 v) := by
        simp [Function.update_of_ne (lagW1_ne_lagW3 u m'), Function.update_of_ne (lagW1_ne_lagW3 v m'), hfuv]
      have h2 := hWw_indep (Function.update f (lagW3 m') val) hfval_uv (f (lagW1 d))
      have hcomm : Function.update (Function.update f (lagW3 m') val) (lagW1 w) (f (lagW1 d)) =
          Function.update f' (lagW3 m') val :=
        Function.update_comm (lagW1_ne_lagW3 w m').symm _ _ _
      rw [hcomm] at h2
      have hf'wd : f' (lagW1 w) = f' (lagW1 d) := by
        simp [f', Function.update_self, Function.update_of_ne (fun h ↦ hwd (lagW1_injective h.symm))]
      have h3 := hWm'_indep f' hf'wd val
      have hsub1 (G : MvPolynomial (Vertex 4) K) : eval F (aeval subUV G) = eval f G := by
        rw [eval_aeval_eq]; congr 2; funext z; dsimp only [subUV, f]
        by_cases hz : z = lagW1 u
        · subst hz; simp [Function.update_self]
        · simp [hz]
      have hsub2 (G : MvPolynomial (Vertex 4) K) :
          eval F (aeval subUV_val G) = eval (Function.update f (lagW3 m') val) G := by
        rw [eval_aeval_eq]; congr 2; funext z; dsimp only [subUV_val, f, val]
        by_cases hzm : z = lagW3 m'
        · subst hzm; simp [Function.update_self]
        · rw [ite_eq_right hzm, Function.update_of_ne hzm]
          by_cases hzu : z = lagW1 u
          · subst hzu; simp [Function.update_self]
          · simp [hzu]
      have hsub3 (G : MvPolynomial (Vertex 4) K) : eval F (aeval subWD G) = eval f' G := by
        rw [eval_aeval_eq]; congr 2; funext z; dsimp only [subWD, f', f]
        have hdu : lagW1 d ≠ lagW1 u := fun h ↦ hud (lagW1_injective h.symm)
        by_cases hzw : z = lagW1 w
        · subst hzw; rw [ite_eq_left rfl, Function.update_self, Function.update_of_ne hdu]; simp
        · rw [ite_eq_right hzw, Function.update_of_ne hzw]
          by_cases hzu : z = lagW1 u
          · subst hzu; simp [Function.update_self]
          · simp [hzu]
      have hsub4 (G : MvPolynomial (Vertex 4) K) :
          eval F (aeval subWD_val G) = eval (Function.update f' (lagW3 m') val) G := by
        rw [eval_aeval_eq]; congr 2; funext z; dsimp only [subWD_val, f', f, val]
        have hdu : lagW1 d ≠ lagW1 u := fun h ↦ hud (lagW1_injective h.symm)
        by_cases hzm : z = lagW3 m'
        · subst hzm; simp [Function.update_self]
        · rw [ite_eq_right hzm, Function.update_of_ne hzm]
          by_cases hzw : z = lagW1 w
          · subst hzw; rw [ite_eq_left rfl, Function.update_self, Function.update_of_ne hdu]; simp
          · rw [ite_eq_right hzw, Function.update_of_ne hzw]
            by_cases hzu : z = lagW1 u
            · subst hzu; simp [Function.update_self]
            · simp [hzu]
      simp only [target, map_mul, map_sub, hsub1, hsub2, hsub3, hsub4]
      linear_combination
        eval (Function.update f' (lagW3 m') val) (pderiv top4V P) *
          eval (Function.update f (lagW3 m') val) (pderiv top4V P) * h1 -
        eval f' (pderiv top4V P) * eval f (pderiv top4V P) * h2 +
        eval f (pderiv top4V P) * eval (Function.update f (lagW3 m') val) (pderiv top4V P) * h3
    have hkill_B : aeval subWD (topFreeB P) * aeval subWD_val (topFreeB P) * target = 0 := by
      apply mv_eq_zero_of_eval_eq_zero; intro F
      let f : Vertex 4 → K := Function.update (F ∘ Sum.inl) (lagW1 u) (F (Sum.inl (lagW1 v)))
      let val : K := F (Sum.inr ())
      have hfuv : f (lagW1 u) = f (lagW1 v) := by
        simp [f, Function.update_self, Function.update_of_ne (fun h ↦ huv (lagW1_injective h.symm))]
      let f' : Vertex 4 → K := Function.update f (lagW1 w) (f (lagW1 d))
      have h1 := hWw_indep f hfuv (f (lagW1 d))
      have hfval_uv : Function.update f (lagW3 m') val (lagW1 u) =
          Function.update f (lagW3 m') val (lagW1 v) := by
        simp [Function.update_of_ne (lagW1_ne_lagW3 u m'), Function.update_of_ne (lagW1_ne_lagW3 v m'), hfuv]
      have h2 := hWw_indep (Function.update f (lagW3 m') val) hfval_uv (f (lagW1 d))
      have hcomm : Function.update (Function.update f (lagW3 m') val) (lagW1 w) (f (lagW1 d)) =
          Function.update f' (lagW3 m') val :=
        Function.update_comm (lagW1_ne_lagW3 w m').symm _ _ _
      rw [hcomm] at h2
      have hf'wd : f' (lagW1 w) = f' (lagW1 d) := by
        simp [f', Function.update_self, Function.update_of_ne (fun h ↦ hwd (lagW1_injective h.symm))]
      have h3 := hWm'_indep f' hf'wd val
      have hsub1 (G : MvPolynomial (Vertex 4) K) : eval F (aeval subUV G) = eval f G := by
        rw [eval_aeval_eq]; congr 2; funext z; dsimp only [subUV, f]
        by_cases hz : z = lagW1 u
        · subst hz; simp [Function.update_self]
        · simp [hz]
      have hsub2 (G : MvPolynomial (Vertex 4) K) :
          eval F (aeval subUV_val G) = eval (Function.update f (lagW3 m') val) G := by
        rw [eval_aeval_eq]; congr 2; funext z; dsimp only [subUV_val, f, val]
        by_cases hzm : z = lagW3 m'
        · subst hzm; simp [Function.update_self]
        · rw [ite_eq_right hzm, Function.update_of_ne hzm]
          by_cases hzu : z = lagW1 u
          · subst hzu; simp [Function.update_self]
          · simp [hzu]
      have hsub3 (G : MvPolynomial (Vertex 4) K) : eval F (aeval subWD G) = eval f' G := by
        rw [eval_aeval_eq]; congr 2; funext z; dsimp only [subWD, f', f]
        have hdu : lagW1 d ≠ lagW1 u := fun h ↦ hud (lagW1_injective h.symm)
        by_cases hzw : z = lagW1 w
        · subst hzw; rw [ite_eq_left rfl, Function.update_self, Function.update_of_ne hdu]; simp
        · rw [ite_eq_right hzw, Function.update_of_ne hzw]
          by_cases hzu : z = lagW1 u
          · subst hzu; simp [Function.update_self]
          · simp [hzu]
      have hsub4 (G : MvPolynomial (Vertex 4) K) :
          eval F (aeval subWD_val G) = eval (Function.update f' (lagW3 m') val) G := by
        rw [eval_aeval_eq]; congr 2; funext z; dsimp only [subWD_val, f', f, val]
        have hdu : lagW1 d ≠ lagW1 u := fun h ↦ hud (lagW1_injective h.symm)
        by_cases hzm : z = lagW3 m'
        · subst hzm; simp [Function.update_self]
        · rw [ite_eq_right hzm, Function.update_of_ne hzm]
          by_cases hzw : z = lagW1 w
          · subst hzw; rw [ite_eq_left rfl, Function.update_self, Function.update_of_ne hdu]; simp
          · rw [ite_eq_right hzw, Function.update_of_ne hzw]
            by_cases hzu : z = lagW1 u
            · subst hzu; simp [Function.update_self]
            · simp [hzu]
      simp only [target, map_mul, map_sub, hsub1, hsub2, hsub3, hsub4]
      linear_combination
        eval (Function.update f' (lagW3 m') val) (topFreeB P) *
          eval (Function.update f (lagW3 m') val) (topFreeB P) * h1 -
        eval f' (topFreeB P) * eval f (topFreeB P) * h2 +
        eval f (topFreeB P) * eval (Function.update f (lagW3 m') val) (topFreeB P) * h3
    -- Show `target = 0` using `htop_ne`!
    have htarget0 : target = 0 := by
      have hwd_ne (G : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ : K) (y : Fin 4 → K)
          (hne : eval (topProfile x₀ x₁ x₂ y 0) G ≠ 0) :
          aeval subWD G ≠ 0 ∧ aeval subWD_val G ≠ 0 := by
        let F : Vertex 4 ⊕ Unit → K := Sum.elim (topProfile x₀ x₁ x₂ y 0) (fun _ ↦ y m')
        have h1 : eval F (aeval subWD G) = eval (topProfile x₀ x₁ x₂ y 0) G := by
          rw [eval_aeval_eq]; congr 2; funext z; dsimp only [subWD, F]
          split_ifs with h1' h2'
          · subst h1'; simp [topProfile, weight_lagW1]
          · subst h2'; simp [topProfile, weight_lagW1]
          · simp
        have h2 : eval F (aeval subWD_val G) = eval (topProfile x₀ x₁ x₂ y 0) G := by
          rw [eval_aeval_eq]; congr 2; funext z; dsimp only [subWD_val, F]
          split_ifs with h0' h1' h2'
          · subst h0'; have hw3 : Cube.weight (lagW3 m') = 3 := by clear * - m'; revert m'; decide
            simp [topProfile, hw3, lagW3Idx_lagW3]
          · subst h1'; simp [topProfile, weight_lagW1]
          · subst h2'; simp [topProfile, weight_lagW1]
          · simp
        exact ⟨fun h0 ↦ hne (by rw [← h1, h0, map_zero]), fun h0 ↦ hne (by rw [← h2, h0, map_zero])⟩
      rcases htop_ne with ⟨x₀, x₁, x₂, hne⟩ | ⟨x₀, x₁, x₂, hne⟩
      · obtain ⟨y, hy⟩ := CubeType.exists_eval_ne_zero_iff.mpr hne
        rw [eval_topA] at hy
        obtain ⟨h1, h2⟩ := hwd_ne (pderiv top4V P) x₀ x₁ x₂ y hy
        exact (mul_eq_zero.mp hkill_A).resolve_left (mul_ne_zero h1 h2)
      · obtain ⟨y, hy⟩ := CubeType.exists_eval_ne_zero_iff.mpr hne
        rw [eval_topB] at hy
        have hy' : eval (topProfile x₀ x₁ x₂ y 0) (topFreeB P) ≠ 0 := by
          rw [eval_topFreeB]
          have hupd : Function.update (topProfile x₀ x₁ x₂ y 0) top4V 0 = topProfile x₀ x₁ x₂ y 0 := by
            rw [Function.update_eq_self_iff]; exact topProfile_top4V x₀ x₁ x₂ y 0
          rwa [hupd]
        obtain ⟨h1, h2⟩ := hwd_ne (topFreeB P) x₀ x₁ x₂ y hy'
        exact (mul_eq_zero.mp hkill_B).resolve_left (mul_ne_zero h1 h2)
    intro f hfuv val
    let F : Vertex 4 ⊕ Unit → K := Sum.elim f (fun _ ↦ val)
    have hev := congrArg (eval F) htarget0
    have hsub1 (G : MvPolynomial (Vertex 4) K) : eval F (aeval subUV G) = eval f G := by
      rw [eval_aeval_eq]; congr 2; funext z; dsimp only [subUV, F]
      by_cases hz : z = lagW1 u
      · subst hz; simp [hfuv]
      · simp [hz]
    have hsub2 (G : MvPolynomial (Vertex 4) K) :
        eval F (aeval subUV_val G) = eval (Function.update f (lagW3 m') val) G := by
      rw [eval_aeval_eq]; congr 2; funext z; dsimp only [subUV_val, F]
      by_cases hzm : z = lagW3 m'
      · subst hzm; simp
      · by_cases hzu : z = lagW1 u
        · subst hzu; simp [hzm, hfuv]
        · simp [hzm, hzu]
    simp only [target, map_zero, map_sub, map_mul, hsub1, hsub2] at hev
    exact sub_eq_zero.mp hev
  rcases vandermonde_exists_w1_pair_indep hIrr hFS hMA htop_ne hab hac hbc h_ab h_ac h_bc with
    h1 | h2 | h3
  · exact Or.inl (htransfer hbc hab hac had hbd h1)
  · exact Or.inr (Or.inl (htransfer hac hab.symm hbc hbd had h2))
  · exact Or.inr (Or.inr (htransfer hab hac.symm hbc.symm hcd had h3))

end VandermondeTransfer

end IntegrableSystems.BHCC.GlobalO1LevelProp
