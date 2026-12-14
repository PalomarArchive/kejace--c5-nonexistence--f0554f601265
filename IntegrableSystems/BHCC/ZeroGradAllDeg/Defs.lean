module

public import IntegrableSystems.BHCC.PolynomialSeriesCompletion
public import IntegrableSystems.BHCC.QuadricCert.Defs
public import IntegrableSystems.BHCC.QuadricCert.JetEngine
public import IntegrableSystems.BHCC.QuadricCert.Torus.AxisRev
public import IntegrableSystems.BHCC.E1ImpliesE3

/-!
# Shared All-Degree Formal-Solving-Series Infrastructure (`ZeroGradAllDeg.Defs`)

Provides the degree-free (`totalDegree ≤ 16`) formal solving series `phiPart P n` for any
multiaffine polynomial `P = X_{top4V} * A + B` with `A(0) = 1` and `B(0) = 0`:

1. `killVar w P`, `polyA P`, `polyB P`, `eq_X_top_mul_A_add_B`: exact decomposition
   `P = X_{top4V} * A + B` with clean coefficient formulas.
2. `phiPart P n`: recursive homogeneous degree-`n` polynomials in `X' = (X_v)_{v ≠ top4V}` satisfying
   `A * (∑_{m=1}^n phiPart P m) + B ≡ 0` through total degree `n`.
3. `coeff_eq_sum_phiPart`: for ANY formal power series `f : Vertex 4 → PowerSeries K` with zero
   constant term solving `eval₂ PowerSeries.C f P = 0`,
     `coeff n (f top4V) = coeff n (∑ m ∈ Finset.Icc 1 n, eval₂ PowerSeries.C f (phiPart P m))`.
4. `false_of_phiPart_indep_var`: if there is ANY `v₀ ≠ top4V` with
   `∀ n ≥ 1, (phiPart P n).degreeOf v₀ = 0`, then `P` cannot be both `Irreducible` and
   full-support (via `A₀ * P = A * P₀` in the UFD `MvPolynomial (Vertex 4) K`).
5. `exists_normalized_allDeg`: all-degree normalization from ANY regular constant root `t` to
   `eval 0 Q = 0` and `∀ v, eval 0 (pderiv v Q) = segreGrad r (vtxBit v)`.
6. `revPoly`: coordinate reversal `v ↦ revV4 v` transporting `Consistent5`, `Irreducible`,
   full-support, `eval 0 = 0`, and `segreGrad r ↦ segreGrad (r ∘ Fin.rev)`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.ZeroGradAllDeg

open Cube MvPolynomial Function ConstantGradient PolynomialSource
  IntegrableSystems.BHCC IntegrableSystems.BHCC.QuadricCert
  IntegrableSystems.BHCC.QuadricCert.Torus

/-! ## 1. Variable zeroing `killVar`, top-variable decomposition, and `homogeneousComponent` helpers -/

section PolyDecomp

variable {σ K : Type*} [CommRing K]

/-- Substitute `X w ↦ 0` and keep all other variables fixed. -/
noncomputable def killVar [DecidableEq σ] (w : σ) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval (fun v : σ ↦ if v = w then (0 : MvPolynomial σ K) else X v)

theorem coeff_killVar [DecidableEq σ] (w : σ) (P : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (killVar w P).coeff m = if m w = 0 then P.coeff m else 0 := by
  classical
  induction P using MvPolynomial.induction_on' generalizing m with
  | monomial d a =>
    rw [killVar, aeval_monomial, algebraMap_eq]
    by_cases hdw : d w = 0
    · have hprod : (d.prod fun v e ↦ (if v = w then (0 : MvPolynomial σ K) else X v) ^ e) =
          monomial d 1 := by
        rw [Finsupp.prod, monomial_eq, map_one, one_mul, Finsupp.prod]
        refine Finset.prod_congr rfl fun v hv ↦ ?_
        have hvw : v ≠ w := fun h ↦ Finsupp.mem_support_iff.mp hv (h ▸ hdw)
        simp [hvw]
      rw [hprod, C_mul_monomial, mul_one, coeff_monomial]
      by_cases hdm : d = m
      · subst hdm; simp [hdw]
      · simp [hdm]
    · have hw_mem : w ∈ d.support := Finsupp.mem_support_iff.mpr hdw
      have hprod0 : (d.prod fun v e ↦ (if v = w then (0 : MvPolynomial σ K) else X v) ^ e) = 0 := by
        rw [Finsupp.prod]
        exact Finset.prod_eq_zero hw_mem (by simp [zero_pow hdw])
      rw [hprod0, mul_zero, AddMonoidAlgebra.coeff_zero, coeff_monomial]
      split_ifs with hmw hdm
      · subst hdm; exact absurd hmw hdw
      · rfl
      · rfl
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply, hp, hq]
    split_ifs <;> simp

theorem degreeOf_killVar_le [DecidableEq σ] (w u : σ) (P : MvPolynomial σ K) :
    (killVar w P).degreeOf u ≤ P.degreeOf u := by
  classical
  rw [degreeOf_eq_sup, degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hne : (killVar w P).coeff m ≠ 0 := mem_support_iff.mp hm
  rw [coeff_killVar] at hne
  split_ifs at hne with hmw
  · exact Finset.le_sup (f := fun d : σ →₀ ℕ ↦ d u) (mem_support_iff.mpr hne)
  · exact absurd rfl hne

theorem degreeOf_killVar_self [DecidableEq σ] (w : σ) (P : MvPolynomial σ K) :
    (killVar w P).degreeOf w = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hne : (killVar w P).coeff m ≠ 0 := mem_support_iff.mp hm
  rw [coeff_killVar] at hne
  split_ifs at hne with hmw
  · exact le_of_eq hmw
  · exact absurd rfl hne

theorem killVar_eq_self_of_degreeOf_zero [DecidableEq σ] {w : σ} {P : MvPolynomial σ K}
    (h0 : P.degreeOf w = 0) : killVar w P = P := by
  classical
  ext m
  rw [coeff_killVar]
  by_cases hmw : m w = 0
  · simp [hmw]
  · simp only [hmw, ite_false]
    symm
    by_contra hne
    have hle := (monomial_le_degreeOf w (mem_support_iff.mpr hne)).trans_eq h0
    exact hmw (Nat.eq_zero_of_le_zero hle)

theorem eval_killVar [DecidableEq σ] (w : σ) (P : MvPolynomial σ K) (f : σ → K) :
    eval f (killVar w P) = eval (Function.update f w 0) P := by
  unfold killVar
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v hp =>
    simp only [map_mul, aeval_X, eval_X, hp]
    by_cases hv : v = w
    · subst hv; simp
    · simp [hv]

theorem homogeneousComponent_killVar [DecidableEq σ] (w : σ) (n : ℕ) (P : MvPolynomial σ K) :
    homogeneousComponent n (killVar w P) = killVar w (homogeneousComponent n P) := by
  classical
  ext m
  rw [coeff_homogeneousComponent, coeff_killVar, coeff_killVar, coeff_homogeneousComponent]
  split_ifs <;> rfl

theorem degreeOf_homogeneousComponent_le (n : ℕ) (u : σ) (P : MvPolynomial σ K) :
    (homogeneousComponent n P).degreeOf u ≤ P.degreeOf u := by
  classical
  rw [degreeOf_eq_sup, degreeOf_eq_sup]
  refine Finset.sup_le fun m hm ↦ ?_
  have hne : (homogeneousComponent n P).coeff m ≠ 0 := mem_support_iff.mp hm
  rw [coeff_homogeneousComponent] at hne
  split_ifs at hne
  · exact Finset.le_sup (f := fun d : σ →₀ ℕ ↦ d u) (mem_support_iff.mpr hne)
  · exact absurd rfl hne

theorem degreeOf_pderiv_le (v u : σ) (P : MvPolynomial σ K) :
    (pderiv v P).degreeOf u ≤ P.degreeOf u := by
  classical
  rw [degreeOf_eq_sup, degreeOf_eq_sup]
  refine Finset.sup_le fun (m : σ →₀ ℕ) hm ↦ ?_
  have hne : (pderiv v P).coeff m ≠ 0 := mem_support_iff.mp hm
  rw [coeff_pderiv] at hne
  have hne' : P.coeff (m + Finsupp.single v 1) ≠ 0 := fun h ↦ hne (by simp [h])
  have hle : m u ≤ (m + Finsupp.single v 1 : σ →₀ ℕ) u := by simp
  exact hle.trans (Finset.le_sup (f := fun d : σ →₀ ℕ ↦ d u) (mem_support_iff.mpr hne'))

theorem homogeneousComponent_zero_eq_C_eval_zero (P : MvPolynomial σ K) :
    homogeneousComponent 0 P = C (eval 0 P) := by
  classical
  ext m
  rw [coeff_homogeneousComponent, coeff_C]
  have h0 : eval (0 : σ → K) P = P.coeff 0 := by
    induction P using MvPolynomial.induction_on' with
    | monomial d a =>
      rw [eval_monomial, coeff_monomial]
      by_cases hd : d = 0
      · subst hd; simp
      · rw [ite_eq_right hd]
        obtain ⟨v, hv⟩ := Finsupp.support_nonempty_iff.mpr hd
        have hpos : d v ≠ 0 := Finsupp.mem_support_iff.mp hv
        rw [Finsupp.prod, Finset.prod_eq_zero hv (by simp [zero_pow hpos]), mul_zero]
    | add p q hp hq => rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
  rw [h0]
  by_cases hm : m = 0
  · subst hm; simp
  · have hne : ∑ i ∈ m.support, m i ≠ 0 := by
      intro hsum
      apply hm
      ext v
      by_cases hv : v ∈ m.support
      · exact (Finset.sum_eq_zero_iff.mp hsum v hv)
      · exact Finsupp.notMem_support_iff.mp hv
    have hne' : m.degree ≠ 0 := hne
    rw [ite_eq_right hne', ite_eq_right (Ne.symm hm)]

theorem homogeneousComponent_eq_zero_of_ne {Q : MvPolynomial σ K} {m k : ℕ}
    (hQ : Q.IsHomogeneous m) (hk : k ≠ m) : homogeneousComponent k Q = 0 := by
  classical
  ext d
  rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
  split_ifs with hd
  · by_contra hne
    have hdeg : d.degree = m := by
      change ∑ x ∈ d.support, d x = m
      simpa [Finsupp.weight_apply, Finsupp.sum] using hQ hne
    exact hk (hd.symm.trans hdeg)
  · rfl

theorem homogeneousComponent_eq_self {Q : MvPolynomial σ K} {m : ℕ}
    (hQ : Q.IsHomogeneous m) : homogeneousComponent m Q = Q := by
  classical
  ext d
  rw [coeff_homogeneousComponent]
  by_cases hd : d.degree = m
  · simp [hd]
  · simp only [hd, ite_false]
    symm
    by_contra hne
    have hdeg : d.degree = m := by
      change ∑ x ∈ d.support, d x = m
      simpa [Finsupp.weight_apply, Finsupp.sum] using hQ hne
    exact hd hdeg

theorem homogeneousComponent_mul_eq (k : ℕ) (P Q : MvPolynomial σ K) :
    homogeneousComponent k (P * Q) =
      ∑ x ∈ Finset.antidiagonal k, homogeneousComponent x.1 P * homogeneousComponent x.2 Q := by
  classical
  ext m
  rw [coeff_homogeneousComponent, coeff_mul, coeff_sum]
  simp only [coeff_mul, coeff_homogeneousComponent]
  by_cases hmk : m.degree = k
  · rw [ite_eq_left hmk]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hsum : ab.1 + ab.2 = m := Finset.mem_antidiagonal.mp hab
    have hdeg : ab.1.degree + ab.2.degree = k := by
      rw [← map_add Finsupp.degree, hsum, hmk]
    rw [Finset.sum_eq_single (ab.1.degree, ab.2.degree)]
    · simp
    · intro x _ hne
      by_cases h1 : ab.1.degree = x.1
      · have h2 : ab.2.degree ≠ x.2 := fun h2 ↦ hne (Prod.ext h1.symm h2.symm)
        simp [h1, h2]
      · simp [h1]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr hdeg) hnot
  · rw [ite_eq_right hmk]
    symm
    refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun ab hab ↦ ?_
    have hxs := Finset.mem_antidiagonal.mp hx
    have habs := Finset.mem_antidiagonal.mp hab
    by_cases h1 : ab.1.degree = x.1
    · by_cases h2 : ab.2.degree = x.2
      · exfalso
        apply hmk
        rw [← habs, map_add Finsupp.degree, h1, h2, hxs]
      · simp [h2]
    · simp [h1]

theorem coeff_X_mul_add_of_degreeOf_le_one [DecidableEq σ] (w : σ)
    {P : MvPolynomial σ K} (hP : P.degreeOf w ≤ 1) :
    P = X w * pderiv w P + killVar w P := by
  classical
  ext m
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_mul', coeff_killVar]
  by_cases hmw : m w = 0
  · simp [hmw]
  · have hw_mem : w ∈ m.support := Finsupp.mem_support_iff.mpr hmw
    have hle : m w ≤ 1 ∨ P.coeff m = 0 := by
      by_cases hm : m ∈ P.support
      · exact Or.inl ((monomial_le_degreeOf w hm).trans hP)
      · exact Or.inr (notMem_support_iff.mp hm)
    simp only [hmw, ite_false, add_zero]
    rcases hle with hle1 | h0
    · have hm1 : m w = 1 := by omega
      rw [ite_eq_left hw_mem, coeff_pderiv]
      have hsub : m - Finsupp.single w 1 + Finsupp.single w 1 = m := by
        ext u
        by_cases hu : u = w
        · subst hu; simp [hm1]
        · simp [hu]
      have hsubw : (m - Finsupp.single w 1 : σ →₀ ℕ) w = 0 := by simp [hm1]
      rw [hsub, hsubw]; simp
    · rw [h0, ite_eq_left hw_mem, coeff_pderiv]
      have hsub : m - Finsupp.single w 1 + Finsupp.single w 1 = m := by
        ext u
        by_cases hu : u = w
        · subst hu; simp; omega
        · simp [hu]
      rw [hsub, h0, zero_mul]

/-- Coefficient of `X top4V` in a multiaffine polynomial `P`. -/
noncomputable def polyA (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  pderiv top4V P

/-- `top4V`-free part `P|_{X_{top4V} = 0}` of a polynomial `P`. -/
noncomputable def polyB (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  killVar top4V P

theorem eq_X_top_mul_A_add_B {P : MvPolynomial (Vertex 4) K} (hP : P.degreeOf top4V ≤ 1) :
    P = X top4V * polyA P + polyB P :=
  coeff_X_mul_add_of_degreeOf_le_one top4V hP

theorem degreeOf_polyA_le {P : MvPolynomial (Vertex 4) K} (hP : ∀ v, P.degreeOf v ≤ 1)
    (v : Vertex 4) : (polyA P).degreeOf v ≤ 1 :=
  (degreeOf_pderiv_le top4V v P).trans (hP v)

theorem degreeOf_polyB_le {P : MvPolynomial (Vertex 4) K} (hP : ∀ v, P.degreeOf v ≤ 1)
    (v : Vertex 4) : (polyB P).degreeOf v ≤ 1 :=
  (degreeOf_killVar_le top4V v P).trans (hP v)

theorem degreeOf_top4V_polyA {P : MvPolynomial (Vertex 4) K} (hP : P.degreeOf top4V ≤ 1) :
    (polyA P).degreeOf top4V = 0 := by
  classical
  apply Nat.eq_zero_of_le_zero
  rw [degreeOf_eq_sup]
  refine Finset.sup_le fun (m : Vertex 4 →₀ ℕ) hm ↦ ?_
  have hne : (pderiv top4V P).coeff m ≠ 0 := mem_support_iff.mp hm
  rw [coeff_pderiv] at hne
  have hne' : P.coeff (m + Finsupp.single top4V 1) ≠ 0 := fun h ↦ hne (by simp [h])
  have hle := (monomial_le_degreeOf top4V (mem_support_iff.mpr hne')).trans hP
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hle
  omega

theorem degreeOf_top4V_polyB (P : MvPolynomial (Vertex 4) K) :
    (polyB P).degreeOf top4V = 0 :=
  degreeOf_killVar_self top4V P

theorem eval_zero_polyA {P : MvPolynomial (Vertex 4) K} (hg : eval 0 (pderiv top4V P) = 1) :
    eval 0 (polyA P) = 1 := hg

theorem eval_zero_polyB {P : MvPolynomial (Vertex 4) K} (h0 : eval 0 P = 0) :
    eval 0 (polyB P) = 0 := by
  rw [polyB, eval_killVar]
  have hz : Function.update (0 : Vertex 4 → K) top4V 0 = 0 := by
    funext v; by_cases h : v = top4V <;> simp [h]
  rw [hz, h0]

theorem homogeneousComponent_zero_polyA {P : MvPolynomial (Vertex 4) K}
    (hg : eval 0 (pderiv top4V P) = 1) :
    homogeneousComponent 0 (polyA P) = 1 := by
  rw [homogeneousComponent_zero_eq_C_eval_zero, eval_zero_polyA hg, map_one]

theorem homogeneousComponent_zero_polyB {P : MvPolynomial (Vertex 4) K} (h0 : eval 0 P = 0) :
    homogeneousComponent 0 (polyB P) = 0 := by
  rw [homogeneousComponent_zero_eq_C_eval_zero, eval_zero_polyB h0, map_zero]

/-! ## 2. Formal solving series `phiPart P n` -/

/-- Recursive homogeneous degree-`n` part of the formal solving series `Φ = -B / A`
for `P = X_{top4V} * A + B` with `A(0) = 1` and `B(0) = 0`. -/
noncomputable def phiPart (P : MvPolynomial (Vertex 4) K) : ℕ → MvPolynomial (Vertex 4) K
  | 0 => 0
  | n + 1 =>
    -homogeneousComponent (n + 1) (polyB P) -
      ∑ j : Finset.Icc 1 n, homogeneousComponent j.1 (polyA P) * phiPart P (n + 1 - j.1)
termination_by n => n
decreasing_by
  have hj := (Finset.mem_Icc.mp j.2).1
  omega

@[simp] theorem phiPart_zero (P : MvPolynomial (Vertex 4) K) : phiPart P 0 = 0 := by
  rw [phiPart]

theorem phiPart_succ (P : MvPolynomial (Vertex 4) K) (n : ℕ) :
    phiPart P (n + 1) =
      -homogeneousComponent (n + 1) (polyB P) -
        ∑ j ∈ Finset.Icc 1 n, homogeneousComponent j (polyA P) * phiPart P (n + 1 - j) := by
  rw [phiPart]
  congr 1
  exact Finset.sum_coe_sort (Finset.Icc 1 n)
    (fun j ↦ homogeneousComponent j (polyA P) * phiPart P (n + 1 - j))

theorem phiPart_one (P : MvPolynomial (Vertex 4) K) :
    phiPart P 1 = -homogeneousComponent 1 (polyB P) := by
  rw [phiPart_succ]; simp

theorem isHomogeneous_phiPart (P : MvPolynomial (Vertex 4) K) (n : ℕ) :
    (phiPart P n).IsHomogeneous n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · rw [phiPart_zero]; exact isHomogeneous_zero (Vertex 4) K 0
    · rw [phiPart_succ]
      refine IsHomogeneous.sub (IsHomogeneous.neg (homogeneousComponent_isHomogeneous _ _)) ?_
      refine IsHomogeneous.sum _ _ _ fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
      have hmul := (homogeneousComponent_isHomogeneous j (polyA P)).mul (ih (n + 1 - j) (by omega))
      rwa [show j + (n + 1 - j) = n + 1 by omega] at hmul

theorem degreeOf_top4V_phiPart {P : MvPolynomial (Vertex 4) K} (hP : P.degreeOf top4V ≤ 1)
    (n : ℕ) : (phiPart P n).degreeOf top4V = 0 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | n
    · simp
    · rw [phiPart_succ]
      apply Nat.eq_zero_of_le_zero
      refine (degreeOf_sub_le top4V _ _).trans (max_le ?_ ?_)
      · rw [degreeOf_neg]
        exact (degreeOf_homogeneousComponent_le _ _ _).trans_eq (degreeOf_top4V_polyB P)
      · refine (degreeOf_sum_le top4V _ _).trans (Finset.sup_le fun j hj ↦ ?_)
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
        refine (degreeOf_mul_le top4V _ _).trans ?_
        have hA : (homogeneousComponent j (polyA P)).degreeOf top4V = 0 :=
          Nat.eq_zero_of_le_zero ((degreeOf_homogeneousComponent_le j top4V (polyA P)).trans_eq
            (degreeOf_top4V_polyA hP))
        rw [hA, ih (n + 1 - j) (by omega)]

/-- Key multiaffineness inheritance: if `phiPart P m` is independent of `v` for all `m < n`,
then `phiPart P n` has degree at most `1` in `v`! -/
theorem degreeOf_phiPart_le_one_of_lt {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ u, P.degreeOf u ≤ 1) {v : Vertex 4} {n : ℕ}
    (hlt : ∀ m, m < n → (phiPart P m).degreeOf v = 0) :
    (phiPart P n).degreeOf v ≤ 1 := by
  rcases n with _ | n
  · simp
  · rw [phiPart_succ]
    refine (degreeOf_sub_le v _ _).trans (max_le ?_ ?_)
    · rw [degreeOf_neg]
      exact (degreeOf_homogeneousComponent_le _ _ _).trans (degreeOf_polyB_le hP v)
    · refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun j hj ↦ ?_)
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
      refine (degreeOf_mul_le v _ _).trans ?_
      rw [hlt (n + 1 - j) (by omega), add_zero]
      exact (degreeOf_homogeneousComponent_le j v (polyA P)).trans (degreeOf_polyA_le hP v)

/-- Exact cancellation identity: for `A(0) = 1` and `B(0) = 0`, the degree-`k` homogeneous part
of `polyA P * (∑_{m=1}^N phiPart P m) + polyB P` vanishes for all `k ≤ N`! -/
theorem homogeneousComponent_A_mul_sum_phiPart_add_B {P : MvPolynomial (Vertex 4) K}
    (h0 : eval 0 P = 0) (hg : eval 0 (pderiv top4V P) = 1) (N k : ℕ) (hk : k ≤ N) :
    homogeneousComponent k (polyA P * (∑ m ∈ Finset.Icc 1 N, phiPart P m) + polyB P) = 0 := by
  rw [map_add, homogeneousComponent_mul_eq]
  have hsum_hom : ∀ b : ℕ, homogeneousComponent b (∑ m ∈ Finset.Icc 1 N, phiPart P m) =
      if 1 ≤ b ∧ b ≤ N then phiPart P b else 0 := by
    intro b
    rw [map_sum]
    by_cases hb : 1 ≤ b ∧ b ≤ N
    · rw [ite_eq_left hb, Finset.sum_eq_single b]
      · exact homogeneousComponent_eq_self (isHomogeneous_phiPart P b)
      · intro m _ hmb
        exact homogeneousComponent_eq_zero_of_ne (isHomogeneous_phiPart P m) (Ne.symm hmb)
      · intro hnot; exact absurd (Finset.mem_Icc.mpr hb) hnot
    · rw [ite_eq_right hb]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmb : m ≠ b := fun h ↦ hb (h ▸ Finset.mem_Icc.mp hm)
      exact homogeneousComponent_eq_zero_of_ne (isHomogeneous_phiPart P m) (Ne.symm hmb)
  rcases k with _ | k
  · simp [hsum_hom, homogeneousComponent_zero_polyB h0]
  · have hsum_eq : ∑ x ∈ Finset.antidiagonal (k + 1),
        homogeneousComponent x.1 (polyA P) *
          homogeneousComponent x.2 (∑ m ∈ Finset.Icc 1 N, phiPart P m) =
        phiPart P (k + 1) +
          ∑ j ∈ Finset.Icc 1 k, homogeneousComponent j (polyA P) * phiPart P (k + 1 - j) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
        homogeneousComponent a (polyA P) * homogeneousComponent b (∑ m ∈ Finset.Icc 1 N, phiPart P m))]
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, homogeneousComponent_zero_polyA hg, one_mul,
        hsum_hom (k + 1), show 1 ≤ k + 1 ∧ k + 1 ≤ N by omega, and_self, ite_true]
      rw [add_comm]
      congr 1
      rw [Finset.sum_range_succ]
      simp only [Nat.sub_self, hsum_hom 0, show ¬(1 ≤ 0 ∧ 0 ≤ N) by omega, ite_false, mul_zero, add_zero]
      refine Finset.sum_bij (fun i _ ↦ i + 1) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_range] at hi
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro i1 _ i2 _ h; omega
      · intro j hj
        have h1 := (Finset.mem_Icc.mp hj).1
        have h2 := (Finset.mem_Icc.mp hj).2
        exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i hi
        rw [Finset.mem_range] at hi
        rw [hsum_hom (k + 1 - (i + 1)), ite_eq_left (by omega)]
    rw [hsum_eq, phiPart_succ]
    abel

/-- Linear part `phiPart P 1` in terms of `segreGrad r`. -/
theorem phiPart_one_eq_neg_segreGrad {P : MvPolynomial (Vertex 4) K}
    (r : Fin 4 → K) (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v)) :
    phiPart P 1 = -∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
      C (segreGrad r (vtxBit v)) * X v := by
  classical
  rw [phiPart_one]
  congr 1
  ext m
  rw [polyB, coeff_homogeneousComponent, coeff_killVar, coeff_sum]
  by_cases h1 : m.degree = 1
  · rw [ite_eq_left h1]
    have hcard : m.support.card = 1 ∧ ∀ u ∈ m.support, m u = 1 := by
      have hsum : ∑ u ∈ m.support, m u = 1 := h1
      have hne : m.support.Nonempty := by
        by_contra he
        rw [Finset.not_nonempty_iff_eq_empty.mp he] at hsum
        simp at hsum
      obtain ⟨u, hu⟩ := hne
      have hpos : 0 < m u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu)
      have hle : m u ≤ 1 := hsum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hu
      have hu1 : m u = 1 := by omega
      have hrest : ∑ w ∈ m.support.erase u, m w = 0 := by
        have := Finset.add_sum_erase m.support m hu
        omega
      have hsupp : m.support = {u} := by
        ext w
        simp only [Finset.mem_singleton]
        constructor
        · intro hw
          by_contra hwu
          have hmem : w ∈ m.support.erase u := Finset.mem_erase.mpr ⟨hwu, hw⟩
          have hw0 := Finset.sum_eq_zero_iff.mp hrest w hmem
          exact Finsupp.mem_support_iff.mp hw hw0
        · rintro rfl; exact hu
      exact ⟨by rw [hsupp]; simp, fun w hw ↦ by rw [hsupp, Finset.mem_singleton] at hw; subst hw; exact hu1⟩
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard.1
    have hm_eq : m = Finsupp.single u 1 := by
      ext w
      by_cases hwu : w = u
      · subst hwu
        have hmem : w ∈ m.support := by rw [hu_eq]; simp
        simp [hcard.2 w hmem]
      · have hnot : w ∉ m.support := by rw [hu_eq]; simp [hwu]
        simp [hwu, Finsupp.notMem_support_iff.mp hnot]
    subst hm_eq
    have hcoeff_single : P.coeff (Finsupp.single u 1) = segreGrad r (vtxBit u) := by
      have h := hg u
      have h0 : eval (0 : Vertex 4 → K) (pderiv u P) = (pderiv u P).coeff 0 := by
        have := homogeneousComponent_zero_eq_C_eval_zero (pderiv u P)
        have hc := congrArg (fun q ↦ q.coeff 0) this
        simpa [coeff_homogeneousComponent, coeff_C] using hc.symm
      rw [h0, coeff_pderiv, zero_add] at h
      simpa using h
    by_cases hut : u = top4V
    · subst hut
      simp only [Finsupp.single_eq_same, one_ne_zero, ite_false]
      symm
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hvt : v ≠ top4V := Finset.ne_of_mem_erase hv
      rw [coeff_C_mul, coeff_X, ite_eq_right]
      · ring
      · intro heq
        have := congrArg (fun d : Vertex 4 →₀ ℕ ↦ d v) heq
        simp [hvt] at this
    · have hmt : (Finsupp.single u 1) top4V = 0 := by simp [Ne.symm hut]
      rw [ite_eq_left hmt, hcoeff_single]
      rw [Finset.sum_eq_single u]
      · simp [coeff_C_mul, coeff_X]
      · intro v _ hvu
        rw [coeff_C_mul, coeff_X, ite_eq_right]
        · ring
        · intro heq
          have := congrArg (fun d : Vertex 4 →₀ ℕ ↦ d v) heq
          simp [hvu] at this
      · intro hnot
        exact absurd (Finset.mem_erase.mpr ⟨hut, Finset.mem_univ u⟩) hnot
  · rw [ite_eq_right h1]
    symm
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [coeff_C_mul, coeff_X, ite_eq_right]
    · ring
    · intro heq; subst heq
      apply h1
      exact Finsupp.degree_single v 1

end PolyDecomp

/-! ## 3. Exact UFD exclusion from `∀ n ≥ 1, (phiPart P n).degreeOf v₀ = 0` -/

section IndepExclusion

variable {K : Type*} [Field K]

private theorem degreeOf_eq_zero_of_isUnit' {σ : Type*} {p : MvPolynomial σ K}
    (hu : IsUnit p) (v : σ) : p.degreeOf v = 0 := by
  obtain ⟨q, hq⟩ := hu.exists_right_inv
  have hp : p ≠ 0 := hu.ne_zero
  have hq0 : q ≠ 0 := by intro h; rw [h, mul_zero] at hq; exact zero_ne_one hq
  have hd : (p * q).degreeOf v = p.degreeOf v + q.degreeOf v := degreeOf_mul_eq hp hq0
  rw [hq, degreeOf_one] at hd
  omega

/-- **Master Factorization Exclusion:** if `P` is multiaffine with `eval 0 P = 0`,
`eval 0 (pderiv top4V P) = 1`, and there exists ANY vertex `v₀ ≠ top4V` such that
`∀ n ≥ 1, (phiPart P n).degreeOf v₀ = 0`, then `P` cannot be both `Irreducible` and full-support! -/
theorem false_of_phiPart_indep_var
    {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1)
    (h0 : eval 0 P = 0)
    (hg : eval 0 (pderiv top4V P) = 1)
    (hirr : Irreducible P)
    (hsupp : ∀ v : Vertex 4, v ∈ P.vars)
    {v₀ : Vertex 4} (hv₀ : v₀ ≠ top4V)
    (hindep : ∀ n : ℕ, 1 ≤ n → (phiPart P n).degreeOf v₀ = 0) :
    False := by
  classical
  let A := polyA P
  let B := polyB P
  let A₀ := killVar v₀ A
  let B₀ := killVar v₀ B
  let P₀ := killVar v₀ P
  -- Step 1: `A₀ * B = A * B₀` by checking every homogeneous component `k`!
  have hAB : A₀ * B = A * B₀ := by
    have hcomp : ∀ k : ℕ, homogeneousComponent k (A₀ * B - A * B₀) = 0 := by
      intro k
      let S := ∑ m ∈ Finset.Icc 1 k, phiPart P m
      have hS_indep : killVar v₀ S = S := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        exact killVar_eq_self_of_degreeOf_zero (hindep m (Finset.mem_Icc.mp hm).1)
      -- Write `A₀ * B - A * B₀ = A₀ * (A * S + B) - A * killVar v₀ (A * S + B)`!
      have hid : A₀ * B - A * B₀ = A₀ * (A * S + B) - A * killVar v₀ (A * S + B) := by
        simp only [map_add, map_mul, hS_indep, A₀, B₀]
        ring
      rw [hid, map_sub, homogeneousComponent_mul_eq, homogeneousComponent_mul_eq]
      have hzero1 : ∀ j ≤ k, homogeneousComponent j (A * S + B) = 0 :=
        fun j hj ↦ homogeneousComponent_A_mul_sum_phiPart_add_B h0 hg k j hj
      have hzero2 : ∀ j ≤ k, homogeneousComponent j (killVar v₀ (A * S + B)) = 0 := fun j hj ↦ by
        rw [homogeneousComponent_killVar, hzero1 j hj, map_zero]
      have hs1 : ∑ x ∈ Finset.antidiagonal k,
          homogeneousComponent x.1 A₀ * homogeneousComponent x.2 (A * S + B) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have := (Finset.mem_antidiagonal.mp hx)
          rw [hzero1 x.2 (by omega), mul_zero]
      have hs2 : ∑ x ∈ Finset.antidiagonal k,
          homogeneousComponent x.1 A * homogeneousComponent x.2 (killVar v₀ (A * S + B)) = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have := (Finset.mem_antidiagonal.mp hx)
          rw [hzero2 x.2 (by omega), mul_zero]
      rw [hs1, hs2, sub_self]
    have hdiff : A₀ * B - A * B₀ = 0 := by
      rw [← sum_homogeneousComponent (A₀ * B - A * B₀)]
      exact Finset.sum_eq_zero fun k _ ↦ hcomp k
    exact sub_eq_zero.mp hdiff
  -- Step 2: `A₀ * P = A * P₀`!
  have hP_eq : P = X top4V * A + B := eq_X_top_mul_A_add_B (hP top4V)
  have hP₀_eq : P₀ = X top4V * A₀ + B₀ := by
    change killVar v₀ P = _
    rw [hP_eq, map_add, map_mul]
    have hXtop : killVar v₀ (X top4V : MvPolynomial (Vertex 4) K) = X top4V := by
      simp [killVar, Ne.symm hv₀]
    rw [hXtop]
  have hfac : A₀ * P = A * P₀ := by
    rw [hP_eq, hP₀_eq]
    linear_combination hAB
  -- Step 3: `P ∣ A * P₀`, and `¬ P ∣ A` (degree in `top4V`), so `P ∣ P₀`!
  have hdvd : P ∣ A * P₀ := ⟨A₀, by rw [← hfac, mul_comm]⟩
  have hnot_A : ¬ P ∣ A := by
    rintro ⟨Q, hQ⟩
    have hA_ne : A ≠ 0 := by
      intro hA0
      have := eval_zero_polyA hg
      change eval 0 A = 1 at this
      rw [hA0, map_zero] at this
      exact zero_ne_one this
    have hQ_ne : Q ≠ 0 := right_ne_zero_of_mul (hQ ▸ hA_ne)
    have hdeg := degreeOf_mul_eq hirr.ne_zero hQ_ne (n := top4V)
    rw [← hQ, degreeOf_top4V_polyA (hP top4V)] at hdeg
    have htop_mem : top4V ∈ P.vars := hsupp top4V
    have htop_ne : P.degreeOf top4V ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp htop_mem
    omega
  have hdvd_P₀ : P ∣ P₀ := (hirr.prime.dvd_or_dvd hdvd).resolve_left hnot_A
  -- Step 4: `P₀ ≠ 0` (since `eval 0 (pderiv top4V P₀) = 1`), so `P.degreeOf v₀ ≤ P₀.degreeOf v₀ = 0`!
  have hP₀_ne : P₀ ≠ 0 := by
    intro h0'
    have hA₀_ne : A₀ ≠ 0 := by
      intro hA0
      have hev : eval 0 A₀ = 1 := by
        change eval 0 (killVar v₀ A) = 1
        rw [eval_killVar]
        have hz : Function.update (0 : Vertex 4 → K) v₀ 0 = 0 := by
          funext v; by_cases h : v = v₀ <;> simp [h]
        rw [hz]
        exact eval_zero_polyA hg
      rw [hA0, map_zero] at hev
      exact zero_ne_one hev
    rw [h0', mul_zero] at hfac
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact hA₀_ne h1
    · exact hirr.ne_zero h2
  obtain ⟨R, hR⟩ := hdvd_P₀
  have hR_ne : R ≠ 0 := right_ne_zero_of_mul (hR ▸ hP₀_ne)
  have hdegv₀ := degreeOf_mul_eq hirr.ne_zero hR_ne (n := v₀)
  rw [← hR, show P₀.degreeOf v₀ = 0 from degreeOf_killVar_self v₀ P] at hdegv₀
  have hv₀_ne : P.degreeOf v₀ ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp (hsupp v₀)
  omega

end IndepExclusion

/-! ## 4. Power-series completion bridge to `phiPart` -/

section SeriesBridge

variable {K : Type*} [Field K]

/-- Evaluating a polynomial with zero homogeneous components up to degree `N` on power series
with zero constant terms gives zero coefficients up to order `N`! -/
theorem coeff_eval₂_eq_zero_of_homog_zero {σ : Type*} (Q : MvPolynomial σ K)
    (f : σ → PowerSeries K) (hf : ∀ v, PowerSeries.constantCoeff (f v) = 0)
    (N : ℕ) (hQ : ∀ k ≤ N, homogeneousComponent k Q = 0) (k : ℕ) (hk : k ≤ N) :
    PowerSeries.coeff k (eval₂ PowerSeries.C f Q) = 0 := by
  classical
  rw [← sum_homogeneousComponent Q, eval₂_sum, map_sum]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  by_cases hd : d ≤ N
  · rw [hQ d hd, eval₂_zero, map_zero]
  · -- `d > N ≥ k`, and `homogeneousComponent d Q` is homogeneous of degree `d`!
    have hhom := homogeneousComponent_isHomogeneous d Q
    rw [(homogeneousComponent d Q).as_sum, eval₂_sum, map_sum]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [eval₂_monomial, PowerSeries.coeff_C_mul]
    have hdeg_m : m.sum (fun _ e ↦ e) = d := by
      have := hhom (mem_support_iff.mp hm)
      simpa [Finsupp.weight_apply] using this
    have hprod0 : ∀ (s : Finset σ) (e : σ → ℕ) (r : ℕ), r < ∑ v ∈ s, e v →
        PowerSeries.coeff r (∏ v ∈ s, f v ^ e v) = 0 := by
      intro s e
      induction s using Finset.induction_on with
      | empty => intro r hr; simp at hr
      | @insert v s hvs ih =>
        intro r hr
        rw [Finset.sum_insert hvs] at hr
        rw [Finset.prod_insert hvs, PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun pq hpq ↦ ?_
        have hsum := Finset.mem_antidiagonal.mp hpq
        by_cases h1 : pq.1 < e v
        · have hpow0 : ∀ (n m' : ℕ), m' < n → PowerSeries.coeff m' (f v ^ n) = 0 := by
            intro n; induction n with
            | zero => intro m' hm'; omega
            | succ n ihn =>
              intro m' hm'
              rw [pow_succ, PowerSeries.coeff_mul]
              refine Finset.sum_eq_zero fun ab hab ↦ ?_
              have habs := Finset.mem_antidiagonal.mp hab
              rcases Nat.eq_zero_or_pos ab.2 with h0' | hpos
              · rw [h0', PowerSeries.coeff_zero_eq_constantCoeff, hf v, mul_zero]
              · rw [ihn ab.1 (by omega), zero_mul]
          rw [hpow0 (e v) pq.1 h1, zero_mul]
        · rw [ih pq.2 (by omega), mul_zero]
    rw [Finsupp.prod, hprod0 m.support m k (by rw [Finsupp.sum] at hdeg_m; omega), mul_zero]

/-- If `constantCoeff F = 1` and `coeff k (F * G) = 0` for all `k ≤ N`, then `coeff k G = 0` for all `k ≤ N`. -/
private theorem coeff_eq_zero_of_mul_unit_zero {F G : PowerSeries K}
    (hF : PowerSeries.constantCoeff F = 1) (N : ℕ)
    (hFG : ∀ k ≤ N, PowerSeries.coeff k (F * G) = 0) :
    ∀ k ≤ N, PowerSeries.coeff k G = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    have h0 := hFG k hk
    rw [PowerSeries.coeff_mul] at h0
    rw [Finset.sum_eq_single (0, k)] at h0
    · simpa [PowerSeries.coeff_zero_eq_constantCoeff, hF] using h0
    · intro pq hpq hne
      have hsum := Finset.mem_antidiagonal.mp hpq
      have hlt : pq.2 < k := by
        by_contra hge
        have h2 : pq.2 = k := by omega
        exact hne (Prod.ext (by omega) h2)
      rw [ih pq.2 hlt (by omega), mul_zero]
    · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hmem

/-- **Universal Formal-Solving-Series Extraction:**
For ANY `f : Vertex 4 → PowerSeries K` with `∀ v, constantCoeff (f v) = 0` solving `eval₂ C f P = 0`,
for EVERY `n ≥ 1`,
  `coeff n (f top4V) = coeff n (∑ m ∈ Finset.Icc 1 n, eval₂ PowerSeries.C f (phiPart P m))`! -/
theorem coeff_top4V_eq_sum_phiPart {P : MvPolynomial (Vertex 4) K}
    (hP : P.degreeOf top4V ≤ 1)
    (h0 : eval 0 P = 0) (hg : eval 0 (pderiv top4V P) = 1)
    (f : Vertex 4 → PowerSeries K) (hf : ∀ v, PowerSeries.constantCoeff (f v) = 0)
    (hsol : eval₂ PowerSeries.C f P = 0) (n : ℕ) :
    PowerSeries.coeff n (f top4V) =
      PowerSeries.coeff n (∑ m ∈ Finset.Icc 1 n, eval₂ PowerSeries.C f (phiPart P m)) := by
  let S := ∑ m ∈ Finset.Icc 1 n, phiPart P m
  let F := eval₂ PowerSeries.C f (polyA P)
  let G := f top4V - eval₂ PowerSeries.C f S
  have hF1 : PowerSeries.constantCoeff F = 1 := by
    have hsub : PowerSeries.coeff 0 (eval₂ PowerSeries.C f (polyA P - 1)) = 0 := by
      refine coeff_eval₂_eq_zero_of_homog_zero (polyA P - 1) f hf 0 (fun k hk ↦ ?_) 0 le_rfl
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      rw [map_sub, homogeneousComponent_zero_polyA hg, homogeneousComponent_zero_eq_C_eval_zero,
        map_one, map_one, sub_self]
    rw [eval₂_sub, eval₂_one, map_sub, PowerSeries.coeff_zero_eq_constantCoeff, map_one] at hsub
    exact sub_eq_zero.mp hsub
  have hFG : ∀ k ≤ n, PowerSeries.coeff k (F * G) = 0 := by
    intro k hk
    have hPF : f top4V * F + eval₂ PowerSeries.C f (polyB P) = 0 := by
      have hdecomp := eq_X_top_mul_A_add_B hP
      have hev := congrArg (eval₂ PowerSeries.C f) hdecomp
      rw [hsol, eval₂_add, eval₂_mul, eval₂_X] at hev
      exact hev.symm
    have heq : F * G = -eval₂ PowerSeries.C f (polyA P * S + polyB P) := by
      simp only [F, G, eval₂_add, eval₂_mul]
      linear_combination hPF
    rw [heq, map_neg, neg_eq_zero]
    exact coeff_eval₂_eq_zero_of_homog_zero (polyA P * S + polyB P) f hf n
      (fun j hj ↦ homogeneousComponent_A_mul_sum_phiPart_add_B h0 hg n j hj) k hk
  have hG0 := coeff_eq_zero_of_mul_unit_zero hF1 n hFG n le_rfl
  simp only [G, S, eval₂_sum, map_sub] at hG0
  exact sub_eq_zero.mp hG0

/-- Evaluating a homogeneous degree-`m` polynomial on linear series `v ↦ C (c v) * X` gives
`C (eval c Q) * X ^ m`, hence `coeff n = if n = m then eval c Q else 0`! -/
theorem coeff_eval₂_linear_of_isHomogeneous {σ : Type*} {Q : MvPolynomial σ K} {m : ℕ}
    (hQ : Q.IsHomogeneous m) (c : σ → K) (n : ℕ) :
    PowerSeries.coeff n (eval₂ PowerSeries.C (fun v ↦ PowerSeries.C (c v) * PowerSeries.X) Q) =
      if n = m then eval c Q else 0 := by
  classical
  rw [Q.as_sum, eval₂_sum, map_sum, eval_sum]
  have hterm : ∀ d ∈ Q.support,
      PowerSeries.coeff n (eval₂ PowerSeries.C (fun v ↦ PowerSeries.C (c v) * PowerSeries.X)
        (monomial d (Q.coeff d))) =
      if n = m then eval c (monomial d (Q.coeff d)) else 0 := by
    intro d hd
    have hdeg : d.sum (fun _ e ↦ e) = m := by
      have := hQ (mem_support_iff.mp hd)
      simpa [Finsupp.weight_apply] using this
    rw [eval₂_monomial, eval_monomial]
    have hprod : (d.prod fun v e ↦ (PowerSeries.C (c v) * PowerSeries.X) ^ e) =
        PowerSeries.C (d.prod fun v e ↦ c v ^ e) * PowerSeries.X ^ m := by
      simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
        Finset.prod_pow_eq_pow_sum]
      rw [Finsupp.sum] at hdeg
      rw [hdeg]
    rw [hprod, ← mul_assoc, ← map_mul, PowerSeries.coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl hterm]
  split_ifs
  · rfl
  · simp

/-- Evaluating a homogeneous degree-`m` polynomial on any power series `f` with zero constant term
gives `0` at order `n < m`, and `eval (coeff 1 ∘ f) Q` at order `n = m`! -/
theorem coeff_eval₂_lt_of_isHomogeneous {σ : Type*} {Q : MvPolynomial σ K} {m : ℕ}
    (hQ : Q.IsHomogeneous m) (f : σ → PowerSeries K)
    (hf : ∀ v, PowerSeries.constantCoeff (f v) = 0) {n : ℕ} (hnm : n < m) :
    PowerSeries.coeff n (eval₂ PowerSeries.C f Q) = 0 := by
  refine coeff_eval₂_eq_zero_of_homog_zero Q f hf n (fun k hk ↦ ?_) n le_rfl
  exact homogeneousComponent_eq_zero_of_ne hQ (by omega)

theorem coeff_eval₂_eq_of_isHomogeneous {σ : Type*} {Q : MvPolynomial σ K} {m : ℕ}
    (hQ : Q.IsHomogeneous m) (f : σ → PowerSeries K)
    (hf : ∀ v, PowerSeries.constantCoeff (f v) = 0) :
    PowerSeries.coeff m (eval₂ PowerSeries.C f Q) = eval (fun v ↦ PowerSeries.coeff 1 (f v)) Q := by
  classical
  rw [Q.as_sum, eval₂_sum, map_sum, eval_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdeg : d.sum (fun _ e ↦ e) = m := by
    have := hQ (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply] using this
  rw [eval₂_monomial, eval_monomial, PowerSeries.coeff_C_mul]
  congr 1
  have hgen : ∀ (s : Finset σ) (e : σ → ℕ),
      PowerSeries.coeff (∑ v ∈ s, e v) (∏ v ∈ s, f v ^ e v) =
        ∏ v ∈ s, PowerSeries.coeff 1 (f v) ^ e v := by
    intro s e
    have hpow_lt : ∀ (v : σ) (a b : ℕ), b < a → PowerSeries.coeff b (f v ^ a) = 0 := by
      intro v a; induction a with
      | zero => intro b hb; omega
      | succ a iha =>
        intro b hb
        rw [pow_succ, PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun pq hpq ↦ ?_
        have hsum := Finset.mem_antidiagonal.mp hpq
        rcases Nat.eq_zero_or_pos pq.2 with h0' | hpos
        · rw [h0', PowerSeries.coeff_zero_eq_constantCoeff, hf v, mul_zero]
        · rw [iha pq.1 (by omega), zero_mul]
    have hpow_eq : ∀ (v : σ) (a : ℕ), PowerSeries.coeff a (f v ^ a) = PowerSeries.coeff 1 (f v) ^ a := by
      intro v a; induction a with
      | zero => simp
      | succ a iha =>
        rw [pow_succ, pow_succ, PowerSeries.coeff_mul, Finset.sum_eq_single (a, 1)]
        · rw [iha]
        · intro pq hpq hne
          have hsum := Finset.mem_antidiagonal.mp hpq
          rcases Nat.eq_zero_or_pos pq.2 with h0' | hpos
          · rw [h0', PowerSeries.coeff_zero_eq_constantCoeff, hf v, mul_zero]
          · have hlt : pq.1 < a := by
              by_contra hge
              have h1 : pq.1 = a := by omega
              exact hne (Prod.ext h1 (by omega))
            rw [hpow_lt v a pq.1 hlt, zero_mul]
        · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hmem
    have hprod_lt : ∀ (t : Finset σ) (r : ℕ), r < ∑ v ∈ t, e v →
        PowerSeries.coeff r (∏ v ∈ t, f v ^ e v) = 0 := by
      intro t; induction t using Finset.induction_on with
      | empty => intro r hr; simp at hr
      | @insert v t hvt iht =>
        intro r hr
        rw [Finset.sum_insert hvt] at hr
        rw [Finset.prod_insert hvt, PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun pq hpq ↦ ?_
        have hsum := Finset.mem_antidiagonal.mp hpq
        by_cases h1 : pq.1 < e v
        · rw [hpow_lt v (e v) pq.1 h1, zero_mul]
        · rw [iht pq.2 (by omega), mul_zero]
    induction s using Finset.induction_on with
    | empty => simp
    | @insert v s hvs ihs =>
      rw [Finset.sum_insert hvs, Finset.prod_insert hvs, Finset.prod_insert hvs,
        PowerSeries.coeff_mul, Finset.sum_eq_single (e v, ∑ u ∈ s, e u)]
      · rw [hpow_eq v (e v), ihs]
      · intro pq hpq hne
        have hsum := Finset.mem_antidiagonal.mp hpq
        by_cases h1 : pq.1 < e v
        · rw [hpow_lt v (e v) pq.1 h1, zero_mul]
        · have h2 : pq.2 < ∑ u ∈ s, e u := by
            by_contra hge
            have h1' : pq.1 = e v := by omega
            exact hne (Prod.ext h1' (by omega))
          rw [hprod_lt s pq.2 h2, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_antidiagonal.mpr (rfl : e v + ∑ u ∈ s, e u = e v + ∑ u ∈ s, e u)) hmem
  rw [Finsupp.sum] at hdeg
  rw [← hdeg, Finsupp.prod, Finsupp.prod]
  exact hgen d.support d

/-- Canonical linear initial data `a_e(u) = C (e u) * X` for `e : Fin 26 → K`. -/
noncomputable def linInitSeries (e : Fin 26 → K) : InitialData 4 (PowerSeries K) :=
  fun u ↦ PowerSeries.C (match initIdxOpt (vtx5Bit u.val) with | some idx => e idx | none => 0) * PowerSeries.X

theorem constantCoeff_linInitSeries (e : Fin 26 → K) (u : InitialVertex 4) :
    PowerSeries.constantCoeff (linInitSeries e u) = 0 := by
  simp [linInitSeries]

/-- Face restriction of a 5-cube assignment `x : Fin 32 → R` to face `(i, side)`. -/
def faceAssign {R : Type*} (x : Fin 32 → R) (i : Fin 5) (side : Bool) : Vertex 4 → R :=
  fun v ↦ x (insertBit (vtxBit v) i side)

/-- Lower-face initial-vertex evaluation `lowAssign e j v = e (initIdx (insertBit v j false))`
for `v ≠ top4V` (and `0` at `top4V`). -/
def lowAssign (e : Fin 26 → K) (j : Fin 5) : Vertex 4 → K :=
  fun v ↦ match initIdxOpt (insertBit (vtxBit v) j false) with | some idx => e idx | none => 0

/-- Given a formal series completion `x` of `linInitSeries e` for `P`:
for every lower face `j : Fin 5` and every `n ≥ 1`,
  `coeff n (x (vtx5 (w4Bit j))) = eval (lowAssign e j) (phiPart P n)`! -/
theorem coeff_lower_eq_phiPart {P : MvPolynomial (Vertex 4) K}
    (hP : P.degreeOf top4V ≤ 1) (h0 : eval 0 P = 0) (hg : eval 0 (pderiv top4V P) = 1)
    (e : Fin 26 → K) {x : Vertex 5 → PowerSeries K}
    (hx_init : ∀ u : InitialVertex 4, x u.val = linInitSeries e u)
    (hx_const : ∀ w, PowerSeries.constantCoeff (x w) = 0)
    (hx_face : ∀ (i : Fin 5) (b : Bool),
      eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i b v)) P = 0)
    (j : Fin 5) (n : ℕ) (hn : 1 ≤ n) :
    PowerSeries.coeff n (x (vtx5 (w4Bit j))) = eval (lowAssign e j) (phiPart P n) := by
  have htop := coeff_top4V_eq_sum_phiPart hP h0 hg
    (fun v ↦ x (Fin.insertNth j false v)) (fun v ↦ hx_const _) (hx_face j false) n
  rw [vtx5_w4Bit, htop, map_sum]
  have hlin_f : ∀ m : ℕ,
      eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth j false v)) (phiPart P m) =
      eval₂ PowerSeries.C (fun v ↦ PowerSeries.C (lowAssign e j v) * PowerSeries.X) (phiPart P m) := by
    intro m
    have hdeg := degreeOf_top4V_phiPart hP m
    have hkv := (killVar_eq_self_of_degreeOf_zero hdeg).symm
    -- Replace `x (Fin.insertNth j false v)` on all `v ≠ top4V`!
    conv_lhs => rw [hkv]
    conv_rhs => rw [hkv]
    have hev_congr : ∀ (Q : MvPolynomial (Vertex 4) K), Q.degreeOf top4V = 0 →
        eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth j false v)) Q =
        eval₂ PowerSeries.C (fun v ↦ PowerSeries.C (lowAssign e j v) * PowerSeries.X) Q := by
      intro Q hQ
      rw [Q.as_sum, eval₂_sum, eval₂_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [eval₂_monomial, eval₂_monomial]
      congr 1
      rw [Finsupp.prod, Finsupp.prod]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      congr 1
      have hvt : v ≠ top4V := by
        intro h; subst h
        have hpos : 0 < d top4V := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
        have hle := (monomial_le_degreeOf top4V hd).trans_eq hQ
        omega
      have hv15 : vtxBit v ≠ 15 := fun h ↦ hvt (by rw [← vtx_vtxBit v, h, vtx_top])
      have hwt : weight (vtx5 (insertBit (vtxBit v) j false)) < 4 :=
        insertBit_false_lt_top (vtxBit v) hv15 j
      have hins : Fin.insertNth j false v = vtx5 (insertBit (vtxBit v) j false) := by
        rw [vtx5_insertBit, vtx_vtxBit]
      rw [hins, hx_init ⟨vtx5 (insertBit (vtxBit v) j false), hwt⟩]
      simp [linInitSeries, lowAssign, vtx5Bit_vtx5]
    exact hev_congr (killVar top4V (phiPart P m)) (degreeOf_killVar_self top4V _)
  rw [Finset.sum_congr rfl fun m _ ↦ by rw [hlin_f m, coeff_eval₂_linear_of_isHomogeneous (isHomogeneous_phiPart P m)]]
  rw [Finset.sum_eq_single n]
  · simp
  · intro m _ hmn; simp [Ne.symm hmn]
  · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩) hnot

/-- Exact first-order solution of `x`: `coeff 1 (x (vtx5 w)) = z1Val r e 0 w` for all `w ≠ 31`
(and in fact for `w = 31` too!). -/
theorem coeff_one_eq_z1Val {P : MvPolynomial (Vertex 4) K}
    (hP : P.degreeOf top4V ≤ 1) (h0 : eval 0 P = 0)
    (r : Fin 4 → K) (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    (e : Fin 26 → K) {x : Vertex 5 → PowerSeries K}
    (hx_init : ∀ u : InitialVertex 4, x u.val = linInitSeries e u)
    (hx_const : ∀ w, PowerSeries.constantCoeff (x w) = 0)
    (hx_face : ∀ (i : Fin 5) (b : Bool),
      eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i b v)) P = 0)
    (w : Fin 32) (hw : w ≠ 31) :
    PowerSeries.coeff 1 (x (vtx5 w)) = z1Val r e 0 w := by
  have hgtop : eval 0 (pderiv top4V P) = 1 := by
    rw [hg top4V, show vtxBit top4V = 15 by rw [← vtx_top, vtxBit_vtx], segreGrad_top]
  unfold z1Val
  cases ho : initIdxOpt w with
  | some a =>
    have hbit : initBit a = w := (initIdxOpt_some_iff w a).mp ho
    have hu : x (vtx5 (initBit a)) = linInitSeries e (initVtx a) := hx_init (initVtx a)
    rw [← hbit, hu]
    simp [linInitSeries, initVtx, vtx5Bit_vtx5, initIdxOpt_initBit]
  | none =>
    simp only [hw, ite_false]
    rw [← w4Bit_missBit_of_none w hw ho,
      coeff_lower_eq_phiPart hP h0 hgtop e hx_init hx_const hx_face (missBit w) 1 le_rfl,
      phiPart_one_eq_neg_segreGrad r hg]
    simp only [map_neg, map_sum, map_mul, eval_C, eval_X, L1]
    congr 1
    refine Finset.sum_bij (fun u _ ↦ vtxBit u) ?_ ?_ ?_ ?_
    · intro u hu
      refine Finset.mem_erase.mpr ⟨fun h ↦ Finset.ne_of_mem_erase hu ?_, Finset.mem_univ _⟩
      rw [← vtx_vtxBit u, h, vtx_top]
    · intro u1 _ u2 _ h
      rw [← vtx_vtxBit u1, ← vtx_vtxBit u2, h]
    · intro v hv
      refine ⟨vtx v, Finset.mem_erase.mpr ⟨fun h ↦ Finset.ne_of_mem_erase hv ?_, Finset.mem_univ _⟩,
        vtxBit_vtx v⟩
      exact vtx_injective (h.trans vtx_top.symm)
    · intro u _
      have hmiss : missBit (w4Bit (missBit w)) = missBit w := by
        generalize missBit w = j
        revert j; decide
      dsimp only [lowAssign]
      rw [hmiss]
      rfl

/-- Existence of a formal power-series completion of `linInitSeries e` from `Consistent5 (polyFn P)`. -/
theorem exists_lin_completion [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0) (hgtop : eval 0 (pderiv top4V P) = 1) (e : Fin 26 → K) :
    ∃ x : Vertex 5 → PowerSeries K,
      (∀ u : InitialVertex 4, x u.val = linInitSeries e u) ∧
      (∀ w, PowerSeries.constantCoeff (x w) = 0) ∧
      ∀ (i : Fin 5) (b : Bool),
        eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i b v)) P = 0 := by
  have hreg : slope4 (polyFn P) (fun _ ↦ 0) ≠ 0 := by
    rw [slope_eq_gradient (hP top4V) 0]
    change eval 0 (pderiv top4V P) ≠ 0
    rw [hgtop]; exact one_ne_zero
  exact exists_series_completion hP hc h0 hreg (linInitSeries e) (constantCoeff_linInitSeries e)

end SeriesBridge

/-! ## 5. All-degree normalization and coordinate reversal (`revPoly`) -/

section NormalizeAndRev

variable {K : Type*} [Field K]

/-- **All-Degree Normal-Form Reduction** (no `totalDegree ≤ 2` assumption!):
any multiaffine `Consistent5` polynomial `P` with a regular constant root `t` normalizes to `Q`
with `eval 0 Q = 0` and `∀ v, eval 0 (pderiv v Q) = segreGrad r (vtxBit v)`, preserving
multiaffineness, `Consistent5`, `Irreducible`, and full support. -/
theorem exists_normalized_allDeg [Infinite K]
    {P : MvPolynomial (Vertex 4) K}
    (hma : ∀ v, P.degreeOf v ≤ 1)
    (hcons : Consistent5 (polyFn P))
    {t : K} (hroot : polyFn P (fun _ ↦ t) = 0)
    (hreg : eval (fun _ ↦ t) (pderiv top4V P) ≠ 0) :
    ∃ (r : Fin 4 → K) (Q : MvPolynomial (Vertex 4) K),
      (∀ v, Q.degreeOf v ≤ 1) ∧
      Consistent5 (polyFn Q) ∧
      eval 0 Q = 0 ∧
      (∀ v, eval 0 (pderiv v Q) = segreGrad r (vtxBit v)) ∧
      (Irreducible P → Irreducible Q) ∧
      ((∀ v, v ∈ P.vars) → ∀ v, v ∈ Q.vars) ∧
      ((∀ v, eval (fun _ ↦ t) (pderiv v P) ≠ 0) ↔ ∀ i : Fin 4, r i ≠ 0) := by
  set gtop : K := eval (fun _ ↦ t) (pderiv top4V P)
  set Q : MvPolynomial (Vertex 4) K := C gtop⁻¹ * translateAlgEquiv t P
  have hgtop_inv : gtop⁻¹ ≠ 0 := inv_ne_zero hreg
  have hQ_cons : Consistent5 (polyFn Q) := by
    apply AffineCubeConjugacy.consistent5_of_face_affine
      (P := polyFn P) (Q := polyFn Q)
      (scale := fun _ ↦ 1) (shift := fun _ ↦ t) (unit := fun _ _ ↦ gtop)
      (fun _ ↦ one_ne_zero) (fun _ _ ↦ hreg) ?_ hcons
    intro i b f
    simp only [one_mul, Q, polyFn, map_mul, eval_C, eval_translateAlgEquiv]
    rw [← mul_assoc, mul_inv_cancel₀ hreg, one_mul]
  have hQ_ma : ∀ v, Q.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_mul_le v _ _).trans (by rw [degreeOf_C, zero_add, degreeOf_translateAlgEquiv]; exact hma v)
  have hQ_root : eval 0 Q = 0 := by
    change polyFn Q (fun _ ↦ 0) = 0
    simp only [Q, polyFn, map_mul, eval_C, eval_translateAlgEquiv, zero_add]
    rw [show eval (fun _ ↦ t) P = 0 from hroot, mul_zero]
  have hQ_pderiv (v : Vertex 4) :
      eval 0 (pderiv v Q) = gtop⁻¹ * eval (fun _ ↦ t) (pderiv v P) := by
    change eval (fun _ ↦ 0) (pderiv v Q) = _
    rw [show Q = C gtop⁻¹ * translateAlgEquiv t P from rfl, pderiv_C_mul,
      pderiv_translateAlgEquiv, map_mul, eval_C, eval_translateAlgEquiv]
    simp only [zero_add]
  have hQ_slope : slope4 (polyFn Q) (fun _ ↦ 0) ≠ 0 := by
    rw [slope_eq_gradient (hQ_ma top4V) 0, gradient]
    change eval (0 : Vertex 4 → K) (pderiv top4V Q) ≠ 0
    rw [hQ_pderiv top4V, inv_mul_cancel₀ hreg]
    exact one_ne_zero
  let r : Fin 4 → K := fun i ↦ gradient Q 0 (lagW3 i)
  have hQ_top : gradient Q 0 top4V = 1 := by
    change eval (0 : Vertex 4 → K) (pderiv top4V Q) = 1
    rw [hQ_pderiv top4V, inv_mul_cancel₀ hreg]
  have hQ_grad (v : Vertex 4) : eval 0 (pderiv v Q) = segreGrad r (vtxBit v) := by
    have hs := gradient_segre hQ_ma hQ_cons hQ_root hQ_slope v
    change gradient Q 0 v =
      gradient Q 0 top4V * ∏ i : Fin 4, if v i = true then 1 else gradient Q 0 (lagW3 i) / gradient Q 0 top4V at hs
    rw [hQ_top, one_mul] at hs
    change gradient Q 0 v = segreGrad r (vtxBit v)
    rw [hs]
    unfold segreGrad
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [vtx_vtxBit]
    split_ifs <;> simp [r]
  refine ⟨r, Q, hQ_ma, hQ_cons, hQ_root, hQ_grad, ?_, ?_, ?_⟩
  · intro hirr
    have htr : Irreducible (translateAlgEquiv t P) := hirr.map (translateAlgEquiv t).toMulEquiv
    exact (associated_unit_mul_left (translateAlgEquiv t P) (C gtop⁻¹)
      (hgtop_inv.isUnit.map C)).irreducible_iff.mpr htr
  · intro hsupp v
    rw [mem_vars_iff_degreeOf_ne_zero]
    have hneC : (C gtop⁻¹ : MvPolynomial (Vertex 4) K) ≠ 0 := by simp [hgtop_inv]
    have hPne : P ≠ 0 := by
      intro h0
      have hv := hsupp v
      simp [h0] at hv
    have htrne : translateAlgEquiv t P ≠ 0 := by
      intro h0
      apply hPne
      simpa using congrArg (translateAlgEquiv t).symm h0
    rw [show Q.degreeOf v = (C gtop⁻¹ * translateAlgEquiv t P).degreeOf v from rfl,
      degreeOf_mul_eq hneC htrne, degreeOf_C, zero_add, degreeOf_translateAlgEquiv]
    exact mem_vars_iff_degreeOf_ne_zero.mp (hsupp v)
  · constructor
    · intro hall i
      change eval 0 (pderiv (lagW3 i) Q) ≠ 0
      rw [hQ_pderiv]
      exact mul_ne_zero hgtop_inv (hall (lagW3 i))
    · intro hr v
      have hv := hQ_grad v
      rw [hQ_pderiv] at hv
      have hseg : segreGrad r (vtxBit v) ≠ 0 := by
        apply Finset.prod_ne_zero_iff.mpr
        intro i _
        split_ifs
        · exact one_ne_zero
        · exact hr i
      intro hzero
      rw [hzero, mul_zero] at hv
      exact hseg hv.symm

/-- Coordinate-reversal equivalence on `Vertex 4`. -/
def revV4Equiv : Vertex 4 ≃ Vertex 4 where
  toFun := revV4
  invFun := revV4
  left_inv := revV4_revV4
  right_inv := revV4_revV4

/-- Coordinate-reversal algebra automorphism `X_v ↦ X_{revV4 v}` of `MvPolynomial (Vertex 4) K`. -/
noncomputable def revAlgEquiv :
    MvPolynomial (Vertex 4) K ≃ₐ[K] MvPolynomial (Vertex 4) K :=
  renameEquiv K revV4Equiv

@[simp] theorem revAlgEquiv_revAlgEquiv (P : MvPolynomial (Vertex 4) K) :
    revAlgEquiv (revAlgEquiv P) = P := by
  simp only [revAlgEquiv, renameEquiv_apply, rename_rename, revV4Equiv, Equiv.coe_fn_mk]
  have hid : revV4 ∘ revV4 = id := funext revV4_revV4
  rw [hid, rename_id]
  rfl

theorem eval_revAlgEquiv (P : MvPolynomial (Vertex 4) K) (f : Vertex 4 → K) :
    eval f (revAlgEquiv P) = eval (fun v ↦ f (revV4 v)) P := by
  simp [revAlgEquiv, revV4Equiv, eval_rename, Function.comp_def]

private theorem mapDomain_revV4_apply (m : Vertex 4 →₀ ℕ) (u : Vertex 4) :
    Finsupp.mapDomain revV4 m (revV4 u) = m u := by
  classical
  rw [Finsupp.mapDomain_apply, Finsupp.sum]
  by_cases hu : u ∈ m.support
  · rw [Finset.sum_eq_single u]
    · exact Finsupp.single_eq_same
    · intro a _ hau
      rw [Finsupp.single_apply, ite_eq_right]
      exact fun h ↦ hau (revV4Equiv.injective h)
    · intro hnot; exact absurd hu hnot
  · have hmu : m u = 0 := Finsupp.notMem_support_iff.mp hu
    rw [hmu]
    refine Finset.sum_eq_zero fun a ha ↦ ?_
    have hau : a ≠ u := fun h ↦ hu (h ▸ ha)
    rw [Finsupp.single_apply, ite_eq_right]
    exact fun h ↦ hau (revV4Equiv.injective h)

theorem coeff_revAlgEquiv (P : MvPolynomial (Vertex 4) K) (m : Vertex 4 →₀ ℕ) :
    (revAlgEquiv P).coeff m = P.coeff (Finsupp.mapDomain revV4 m) := by
  have hmap : Finsupp.mapDomain revV4 (Finsupp.mapDomain revV4 m) = m := by
    rw [← Finsupp.mapDomain_comp]
    have hid : revV4 ∘ revV4 = id := funext revV4_revV4
    rw [hid, Finsupp.mapDomain_id]
  have hinj : Function.Injective revV4 := revV4Equiv.injective
  change (rename revV4 P).coeff m = _
  conv_lhs => rw [← hmap]
  exact coeff_rename_mapDomain revV4 hinj P (Finsupp.mapDomain revV4 m)

theorem degreeOf_revAlgEquiv (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    (revAlgEquiv P).degreeOf v = P.degreeOf (revV4 v) := by
  classical
  have hle : ∀ (Q : MvPolynomial (Vertex 4) K) (u : Vertex 4),
      (revAlgEquiv Q).degreeOf u ≤ Q.degreeOf (revV4 u) := by
    intro Q u
    rw [degreeOf_eq_sup, degreeOf_eq_sup]
    refine Finset.sup_le fun m hm ↦ ?_
    have hne : Q.coeff (Finsupp.mapDomain revV4 m) ≠ 0 := by
      rw [← coeff_revAlgEquiv]; exact mem_support_iff.mp hm
    have hval : (Finsupp.mapDomain revV4 m) (revV4 u) = m u := mapDomain_revV4_apply m u
    rw [← hval]
    exact Finset.le_sup (f := fun d : Vertex 4 →₀ ℕ ↦ d (revV4 u)) (mem_support_iff.mpr hne)
  exact le_antisymm (hle P v) (by simpa [revV4_revV4] using hle (revAlgEquiv P) (revV4 v))

theorem pderiv_revAlgEquiv (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) :
    pderiv v (revAlgEquiv P) = revAlgEquiv (pderiv (revV4 v) P) := by
  classical
  ext m
  rw [coeff_pderiv, coeff_revAlgEquiv, coeff_revAlgEquiv, coeff_pderiv]
  have hadd : Finsupp.mapDomain revV4 (m + Finsupp.single v 1) =
      Finsupp.mapDomain revV4 m + Finsupp.single (revV4 v) 1 := by
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
  have hval : (Finsupp.mapDomain revV4 m) (revV4 v) = m v := mapDomain_revV4_apply m v
  rw [hadd, hval]

theorem consistent5_revAlgEquiv {P : MvPolynomial (Vertex 4) K}
    (hc : Consistent5 (polyFn P)) : Consistent5 (polyFn (revAlgEquiv P)) := by
  have hfn : polyFn (revAlgEquiv P) = fun g ↦ polyFn P (fun v ↦ g (revV4 v)) := by
    funext g; exact eval_revAlgEquiv P g
  rw [hfn]
  exact consistent5_rev hc

theorem irreducible_revAlgEquiv {P : MvPolynomial (Vertex 4) K}
    (hirr : Irreducible P) : Irreducible (revAlgEquiv P) :=
  hirr.map revAlgEquiv.toMulEquiv

theorem vars_revAlgEquiv {P : MvPolynomial (Vertex 4) K}
    (hsupp : ∀ v, v ∈ P.vars) (v : Vertex 4) : v ∈ (revAlgEquiv P).vars := by
  rw [mem_vars_iff_degreeOf_ne_zero, degreeOf_revAlgEquiv]
  exact mem_vars_iff_degreeOf_ne_zero.mp (hsupp (revV4 v))

theorem eval_zero_revAlgEquiv {P : MvPolynomial (Vertex 4) K}
    (h0 : eval 0 P = 0) : eval 0 (revAlgEquiv P) = 0 := by
  rw [eval_revAlgEquiv]
  exact h0

theorem segreGrad_rev (r : Fin 4 → K) (v : Vertex 4) :
    segreGrad r (vtxBit (revV4 v)) = segreGrad (r ∘ Fin.rev) (vtxBit v) := by
  unfold segreGrad
  rw [vtx_vtxBit, vtx_vtxBit]
  refine Fintype.prod_equiv (Equiv.ofBijective Fin.rev ⟨Fin.rev_injective, Fin.rev_surjective⟩) _ _ fun i ↦ ?_
  change (if v i.rev = true then 1 else r i) =
    if v i.rev = true then 1 else r i.rev.rev
  rw [Fin.rev_rev]

theorem grad_revAlgEquiv {P : MvPolynomial (Vertex 4) K} {r : Fin 4 → K}
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v)) (v : Vertex 4) :
    eval 0 (pderiv v (revAlgEquiv P)) = segreGrad (r ∘ Fin.rev) (vtxBit v) := by
  rw [pderiv_revAlgEquiv, eval_revAlgEquiv]
  have h0 : (fun u : Vertex 4 ↦ (0 : Vertex 4 → K) (revV4 u)) = 0 := rfl
  rw [h0, hg (revV4 v), segreGrad_rev]

end NormalizeAndRev

/-! ## 6. Exact `MvPolynomial (Fin 26) K` upper-face jet polynomials (`upperCoeffPoly`) -/

section UpperCoeffPoly

variable {K : Type*} [Field K]

/-- Lower-face variable substitution `Vertex 4 → MvPolynomial (Fin 26) K` on lower face `j`. -/
noncomputable def lowPolyMap (j : Fin 5) : Vertex 4 → MvPolynomial (Fin 26) K :=
  fun v ↦ match initIdxOpt (insertBit (vtxBit v) j false) with | some idx => X idx | none => 0

theorem eval_lowPolyMap (e : Fin 26 → K) (j : Fin 5) (v : Vertex 4) :
    eval e (lowPolyMap j v) = lowAssign e j v := by
  unfold lowPolyMap lowAssign
  cases initIdxOpt (insertBit (vtxBit v) j false) <;> simp

/-- Lower-face order-`n` polynomial `eval₂ C (lowPolyMap j) (phiPart P n) ∈ MvPolynomial (Fin 26) K`. -/
noncomputable def lowerPoly (P : MvPolynomial (Vertex 4) K) (j : Fin 5) (n : ℕ) :
    MvPolynomial (Fin 26) K :=
  eval₂ C (lowPolyMap j) (phiPart P n)

theorem eval_lowerPoly (P : MvPolynomial (Vertex 4) K) (j : Fin 5) (n : ℕ) (e : Fin 26 → K) :
    eval e (lowerPoly P j n) = eval (lowAssign e j) (phiPart P n) := by
  unfold lowerPoly
  rw [eval_eval₂]
  have hcomp : (MvPolynomial.eval e).comp (C : K →+* MvPolynomial (Fin 26) K) = RingHom.id K := by
    ext a; simp
  rw [hcomp]
  have hf : (fun v ↦ MvPolynomial.eval e (lowPolyMap j v)) = lowAssign e j :=
    funext (eval_lowPolyMap e j)
  change MvPolynomial.eval (fun v ↦ MvPolynomial.eval e (lowPolyMap j v)) (phiPart P n) =
    MvPolynomial.eval (lowAssign e j) (phiPart P n)
  rw [hf]

/-- Upper-face power series `Vertex 4 → PowerSeries (MvPolynomial (Fin 26) K)` on upper face `i`. -/
noncomputable def upFaceSeries (P : MvPolynomial (Vertex 4) K) (i : Fin 5) :
    Vertex 4 → PowerSeries (MvPolynomial (Fin 26) K) :=
  fun v ↦
    let w := insertBit (vtxBit v) i true
    match initIdxOpt w with
    | some idx => PowerSeries.C (X idx) * PowerSeries.X
    | none =>
      if w = 31 then 0
      else PowerSeries.mk (fun n ↦ if n = 0 then 0 else lowerPoly P (missBit w) n)

theorem constantCoeff_upFaceSeries (P : MvPolynomial (Vertex 4) K) (i : Fin 5) (v : Vertex 4) :
    PowerSeries.constantCoeff (upFaceSeries P i v) = 0 := by
  unfold upFaceSeries
  dsimp only
  cases initIdxOpt (insertBit (vtxBit v) i true) with
  | some idx => simp
  | none =>
    split_ifs
    · simp
    · simp

/-- Exact order-`N` polynomial of `x (vtx5 31)` computed via upper face `i`. -/
noncomputable def upperCoeffPoly (P : MvPolynomial (Vertex 4) K) (i : Fin 5) (N : ℕ) :
    MvPolynomial (Fin 26) K :=
  PowerSeries.coeff N
    (∑ m ∈ Finset.Icc 1 N, eval₂ (PowerSeries.C.comp C) (upFaceSeries P i) (phiPart P m))

theorem eval_upperCoeffPoly {P : MvPolynomial (Vertex 4) K}
    (hP : P.degreeOf top4V ≤ 1) (h0 : eval 0 P = 0) (hg : eval 0 (pderiv top4V P) = 1)
    (e : Fin 26 → K) {x : Vertex 5 → PowerSeries K}
    (hx_init : ∀ u : InitialVertex 4, x u.val = linInitSeries e u)
    (hx_const : ∀ w, PowerSeries.constantCoeff (x w) = 0)
    (hx_face : ∀ (i : Fin 5) (b : Bool),
      eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i b v)) P = 0)
    (i : Fin 5) (N : ℕ) :
    eval e (upperCoeffPoly P i N) = PowerSeries.coeff N (x (vtx5 31)) := by
  have htop := coeff_top4V_eq_sum_phiPart hP h0 hg
    (fun v ↦ x (Fin.insertNth i true v)) (fun v ↦ hx_const _) (hx_face i true) N
  have hins31 : Fin.insertNth i true top4V = vtx5 31 := by
    have h15 : vtxBit top4V = 15 := by rw [← vtx_top, vtxBit_vtx]
    have h31 : ∀ j : Fin 5, insertBit 15 j true = 31 := by decide
    rw [← vtx_vtxBit top4V, h15, ← vtx5_insertBit, h31 i]
  rw [hins31] at htop
  rw [htop, upperCoeffPoly]
  rw [← PowerSeries.coeff_map (MvPolynomial.eval e), map_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hQdeg : (phiPart P m).degreeOf top4V = 0 := degreeOf_top4V_phiPart hP m
  rw [(phiPart P m).as_sum, eval₂_sum, eval₂_sum, map_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [eval₂_monomial, eval₂_monomial, map_mul]
  congr 1
  · simp [PowerSeries.map_C]
  · rw [Finsupp.prod, Finsupp.prod, map_prod]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    rw [map_pow]
    congr 1
    have hvt : v ≠ top4V := by
      intro h; subst h
      have hpos : 0 < d top4V := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
      have hle := (monomial_le_degreeOf top4V hd).trans_eq hQdeg
      omega
    have hins : Fin.insertNth i true v = vtx5 (insertBit (vtxBit v) i true) := by
      rw [vtx5_insertBit, vtx_vtxBit]
    rw [hins]
    set w := insertBit (vtxBit v) i true
    have hw31 : w ≠ 31 := by
      have hv15 : vtxBit v ≠ 15 := fun h ↦ hvt (by rw [← vtx_vtxBit v, h, vtx_top])
      have hne : ∀ (b : Fin 16) (j : Fin 5), b ≠ 15 → insertBit b j true ≠ 31 := by decide
      exact hne (vtxBit v) i hv15
    unfold upFaceSeries
    dsimp only
    cases ho : initIdxOpt w with
    | some idx =>
      have hbit : initBit idx = w := (initIdxOpt_some_iff w idx).mp ho
      have hu : x (vtx5 (initBit idx)) = linInitSeries e (initVtx idx) := hx_init (initVtx idx)
      rw [← hbit, hu]
      simp [linInitSeries, initVtx, vtx5Bit_vtx5, initIdxOpt_initBit, map_mul,
        PowerSeries.map_C, PowerSeries.map_X]
    | none =>
      ext n
      rw [PowerSeries.coeff_map]
      change MvPolynomial.eval e (PowerSeries.coeff n
        (if w = 31 then 0 else PowerSeries.mk (fun n ↦ if n = 0 then 0 else lowerPoly P (missBit w) n))) = _
      rw [ite_eq_right hw31, PowerSeries.coeff_mk]
      rcases n with _ | n
      · simp [PowerSeries.coeff_zero_eq_constantCoeff, hx_const]
      · simp only [Nat.succ_ne_zero, ite_false, eval_lowerPoly]
        have hmiss : missBit (w4Bit (missBit w)) = missBit w := by
          generalize missBit w = j; revert j; decide
        rw [← w4Bit_missBit_of_none w hw31 ho, hmiss]
        exact (coeff_lower_eq_phiPart hP h0 hg e hx_init hx_const hx_face (missBit w) (n + 1)
          (Nat.succ_pos n)).symm

/-- **Master Polynomial-Identity Theorem:** For any multiaffine `Consistent5` polynomial `P`
with `eval 0 P = 0` and `eval 0 (pderiv top4V P) = 1` over an infinite field `K`,
the exact upper-face order-`N` polynomials agree identically in `MvPolynomial (Fin 26) K`
for ALL pairs of faces `i₁, i₂ : Fin 5` and ALL orders `N : ℕ`! -/
theorem upperCoeffPoly_eq [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0) (hg : eval 0 (pderiv top4V P) = 1)
    (i₁ i₂ : Fin 5) (N : ℕ) :
    upperCoeffPoly P i₁ N = upperCoeffPoly P i₂ N := by
  apply MvPolynomial.funext
  intro e
  obtain ⟨x, hx_init, hx_const, hx_face⟩ := exists_lin_completion hP hc h0 hg e
  rw [eval_upperCoeffPoly (hP top4V) h0 hg e hx_init hx_const hx_face i₁ N,
      eval_upperCoeffPoly (hP top4V) h0 hg e hx_init hx_const hx_face i₂ N]

end UpperCoeffPoly

end IntegrableSystems.BHCC.ZeroGradAllDeg
