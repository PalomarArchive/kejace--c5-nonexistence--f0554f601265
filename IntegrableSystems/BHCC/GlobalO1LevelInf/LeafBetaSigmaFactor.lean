module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaS1Graph

/-!
# Stratum 5c and the common factor on `S₁` (`LeafBetaSigmaFactor`, O1 lane BETA)

`S₁ = {u₁ = u₂ = u₃, w₁₂ = w₁₃ = w₂₃}` (`s1Collapse4`), `Σ = S₁ ∩ {u₀ = U, w₀ⱼ = W}`
(`sigmaCollapse4` after `s1Collapse4`). Stratum 5c says that `P` vanishes on `Σ`.

* `dvd_topB_of_dead_of_dvd_topA`: on any collapse `c`, an irreducible factor `γ` of `A|_c` that
  contains an uncollapsed slot `v` which is dead on `c` also divides `B|_c`, and has degree one in
  `v`.
* `exists_sigma_factor`: for an `AllDegCandidate` in Stratum 5c with `A ≢ 0` on `S₁`, if the four
  slots `u₀, w₀₁, w₀₂, w₀₃` are dead on `S₁`, then `(A, B)` on `S₁` has an irreducible common factor
  `γ` that vanishes on `Σ` and has degree one in one of these four slots.

The hypothesis on the four slots is what the engine statements (E1), (E2) of
`docs/conjectures/o1-level-inf-beta.md` §2 give in Stratum 5c; they are not kernel-checked. `P`
then vanishes on `S₁ ∩ {γ = 0}`, a locus of codimension `6` that contains `Σ`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

noncomputable section

section LeafBetaSigmaFactor

variable {K : Type*} [Field K]

/-- The degree in a variable with a unique preimage does not grow under `rename`. -/
theorem degreeOf_rename_le_of_unique_preimage {σ τ : Type*} [DecidableEq σ] [DecidableEq τ]
    (g : σ → τ) (Q : MvPolynomial σ K) (a : σ) (ha : ∀ x, g x = g a → x = a) :
    (rename g Q).degreeOf (g a) ≤ Q.degreeOf a := by
  classical
  conv_lhs => rw [Q.as_sum, map_sum]
  refine (degreeOf_sum_le (g a) _ _).trans (Finset.sup_le fun d hd ↦ ?_)
  rw [rename_monomial]
  by_cases hc : Q.coeff d = 0
  · rw [hc, monomial_zero, degreeOf_zero]; exact Nat.zero_le _
  · rw [degreeOf_monomial_eq _ _ hc]
    have hma : Finsupp.mapDomain g d (g a) = d a := by
      rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
      rw [Finset.sum_eq_single a]
      · simp
      · intro x _ hxa; rw [Finsupp.single_apply, if_neg (fun h ↦ hxa (ha x h))]
      · intro ha'; simp [Finsupp.notMem_support_iff.mp ha']
    rw [hma]; exact monomial_le_degreeOf a hd

/-- **A dead slot puts a factor of `A` into `B`.** Let `c` be a collapse of `NonTop4` and `v` an
uncollapsed slot that is dead on `c`. An irreducible factor `γ` of `A|_c ≠ 0` that contains `v` has
degree one in `v` and divides `B|_c`. -/
theorem dvd_topB_of_dead_of_dvd_topA [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {c : NonTop4 → NonTop4} {v : NonTop4}
    (hcv : ∀ y, c y = v ↔ y = v) (hW : rename c (wronskianSub P v) = 0)
    (hA_ne : rename c (topASub P) ≠ 0)
    {γ : MvPolynomial NonTop4 K} (hγ : Irreducible γ) (hv : v ∈ γ.vars)
    (hγA : γ ∣ rename c (topASub P)) :
    γ.degreeOf v = 1 ∧ γ ∣ rename c (topBSub P) := by
  classical
  set Ac : MvPolynomial NonTop4 K := rename c (topASub P) with hAc
  set Bc : MvPolynomial NonTop4 K := rename c (topBSub P) with hBc
  have hAdeg0 : (topASub P).degreeOf v ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v
  have hcvv : c v = v := (hcv v).mpr rfl
  have hAdeg : Ac.degreeOf v ≤ 1 := by
    have h1 := degreeOf_rename_le_of_unique_preimage c (topASub P) v
      (fun x hx ↦ (hcv x).mp (hx.trans hcvv))
    rw [hcvv] at h1
    exact h1.trans hAdeg0
  have hγ1 : γ.degreeOf v ≠ 0 := mem_vars_iff_degreeOf_ne_zero.mp hv
  have hγdeg : γ.degreeOf v = 1 := by
    obtain ⟨R, hR⟩ := hγA
    have hR0 : R ≠ 0 := right_ne_zero_of_mul (hR ▸ hA_ne)
    have hdeg := degreeOf_mul_eq hγ.ne_zero hR0 (n := v)
    rw [← hR] at hdeg
    omega
  refine ⟨hγdeg, ?_⟩
  have hAlin (g : NonTop4 → K) (t : K) :
      eval (update g v t) Ac = t * eval g (pderiv v Ac) + eval (update g v 0) Ac :=
    eval_update_of_degreeOf_le_one hAdeg g t
  have hcross (g : NonTop4 → K) (t : K) :
      eval (update g v t) Bc * eval g Ac = eval g Bc * eval (update g v t) Ac := by
    have h1 := collapse_indep_of_wronskian_zero hMA hcv hW g t
    rw [hAc, hBc, eval_rename, eval_rename, eval_rename, eval_rename]
    exact h1
  have hvan : ∀ g : NonTop4 → K, eval g γ = 0 → eval g (pderiv v Ac * Bc) = 0 := by
    intro g hg
    have hA0 : eval g Ac = 0 := by
      obtain ⟨R, hR⟩ := hγA
      rw [hR, map_mul, hg, zero_mul]
    have h1 := hcross g 1
    have h0 := hcross g 0
    rw [hA0, mul_zero, hAlin] at h1 h0
    rw [map_mul]
    linear_combination h0 - h1
  have hdvd : γ ∣ pderiv v Ac * Bc :=
    dvd_of_irred_degreeOf_eq_one_of_eval_zero hγ hγdeg hvan
  have hprime : Prime γ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hγ
  refine (hprime.dvd_or_dvd hdvd).resolve_left fun hd ↦ hA_ne ?_
  have hp0 : pderiv v Ac = 0 :=
    eq_zero_of_dvd_of_indep hv hd fun a t ↦
      eval_update_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one hAdeg) a t
  refine eq_zero_of_dvd_of_indep hv hγA fun a t ↦ ?_
  rw [hAlin a t, hp0, map_zero, mul_zero, zero_add]
  have h2 := hAlin a (a v)
  rw [update_eq_self, hp0, map_zero, mul_zero, zero_add] at h2
  exact h2.symm

/-- The collapse of `S₁` onto `Σ`: `u₀ ↦ u₁` and `w₀₁, w₀₂, w₀₃ ↦ w₁₂`. -/
def sigmaCollapse4 (u : NonTop4) : NonTop4 :=
  if u = w1Sub 0 then w1Sub 1
  else if u = w2Sub 0 1 (by decide) ∨ u = w2Sub 0 2 (by decide) ∨ u = w2Sub 0 3 (by decide) then
    w2Sub 1 2 (by decide)
  else u

/-- Representatives of the coordinates of `Σ` in `NonTop4`. -/
def s0Rep : Fin 3 ⊕ Fin 4 → NonTop4 :=
  Sum.elim ![bSub, w1Sub 1, w2Sub 1 2 (by decide)] w3Sub

theorem sigma_s1_eq_rep : ∀ v : NonTop4,
    sigmaCollapse4 (s1Collapse4 v) = s0Rep (collapseS0 v) := by decide

theorem sigmaCollapse4_moved : ∀ v : NonTop4, sigmaCollapse4 v ≠ v →
    v = w1Sub 0 ∨ v = w2Sub 0 1 (by decide) ∨ v = w2Sub 0 2 (by decide) ∨
      v = w2Sub 0 3 (by decide) := by decide

theorem s1Collapse4_fixed_of_sigma_moved : ∀ v : NonTop4, sigmaCollapse4 v ≠ v →
    ∀ y : NonTop4, s1Collapse4 y = v ↔ y = v := by decide

/-- In Stratum 5c a polynomial that vanishes on the profile `S₀` vanishes on `Σ`. -/
theorem rename_sigma_s1_eq_zero_of_collapseS0 [Infinite K] {F : MvPolynomial NonTop4 K}
    (h0 : ∀ y : Fin 3 ⊕ Fin 4 → K, eval (fun v : NonTop4 ↦ y (collapseS0 v)) F = 0) :
    rename sigmaCollapse4 (rename s1Collapse4 F) = 0 := by
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun g _ ↦ ?_
  rw [eval_rename, eval_rename]
  have h1 := h0 (g ∘ s0Rep)
  have hfun : (fun v : NonTop4 ↦ (g ∘ s0Rep) (collapseS0 v)) =
      (g ∘ sigmaCollapse4) ∘ s1Collapse4 := by
    funext v
    simp only [Function.comp_apply, sigma_s1_eq_rep]
  rw [hfun] at h1
  exact h1

/-- **The common factor on `S₁` in Stratum 5c.** Let `P` be an `AllDegCandidate` in Stratum 5c
with `A ≢ 0` on `S₁`, and let the slots `u₀, w₀₁, w₀₂, w₀₃` be dead on `S₁`. Then `(A, B)` on `S₁`
has an irreducible common factor `γ` that vanishes on `Σ` and has degree one in one of these four
slots. -/
theorem exists_sigma_factor [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P)
    (hAS : rename s1Collapse4 (topASub P) ≠ 0)
    (hdead : ∀ v : NonTop4, sigmaCollapse4 v ≠ v →
      rename s1Collapse4 (wronskianSub P v) = 0) :
    ∃ (γ : MvPolynomial NonTop4 K) (v : NonTop4), Irreducible γ ∧ sigmaCollapse4 v ≠ v ∧
      γ.degreeOf v = 1 ∧ γ ∣ rename s1Collapse4 (topASub P) ∧
      γ ∣ rename s1Collapse4 (topBSub P) ∧ rename sigmaCollapse4 γ = 0 := by
  classical
  obtain ⟨-, hA, -⟩ := h5c
  have hAsig : rename sigmaCollapse4 (rename s1Collapse4 (topASub P)) = 0 :=
    rename_sigma_s1_eq_zero_of_collapseS0 (eval_topASub_collapseS0_eq_zero hA)
  obtain ⟨γ, hγ, hγA, hγsig⟩ := exists_irred_factor_map_eq_zero
    (rename sigmaCollapse4 : MvPolynomial NonTop4 K →ₐ[K] MvPolynomial NonTop4 K).toRingHom
    hAS hAsig
  have hγsig' : rename sigmaCollapse4 γ = 0 := hγsig
  have hex : ∃ v ∈ γ.vars, sigmaCollapse4 v ≠ v := by
    by_contra hall
    push Not at hall
    refine hγ.ne_zero ?_
    rw [← hγsig']
    refine MvPolynomial.funext fun g ↦ ?_
    rw [eval_rename]
    exact eval_congr_vars fun w hw ↦ (congrArg g (hall w hw)).symm
  obtain ⟨v, hv, hmoved⟩ := hex
  obtain ⟨hdeg, hγB⟩ := dvd_topB_of_dead_of_dvd_topA h.multiAffine
    (s1Collapse4_fixed_of_sigma_moved v hmoved) (hdead v hmoved) hAS hγ hv hγA
  exact ⟨γ, v, hγ, hmoved, hdeg, hγA, hγB, hγsig'⟩

end LeafBetaSigmaFactor

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
