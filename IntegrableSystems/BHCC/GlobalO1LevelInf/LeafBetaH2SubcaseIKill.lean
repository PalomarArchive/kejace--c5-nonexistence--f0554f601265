module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2T0Mobius

/-!
# Complete Pure-Kernel Kill of Subcase I (`H₀ ≠ 0`) and `π(μ)` Dead-Slot Engine (`LeafBetaH2SubcaseIKill`)

Formalizes the complete pure-kernel elimination of **Subcase I (`H₀ ≠ 0`)** of Class `(A-nc)`
(Target 2.2) over **every infinite field `K` of arbitrary characteristic**, for **general Möbius
`μ ∈ PGL₂(K)`** (no `μ = id` normalization, no `revDirPoly` applied to `P`, no standalone
`AllDegCandidate` lemmas `S1..S4`, no dimension count, no 6-case `C₀` classification):

1. **`clearRatProf` / `eval_clearRatProf`**: Uniform cleared-polynomial evaluation engine for
   rational upper profiles `v ↦ num v / den v` on `InitialData 4 K` (covers both `d = 1` for
   `A, B` and `d = 2` for `wronskianSub P σ` on `U₀` and `U₁(c₀)`).
2. **`piMu_false_of_slot_alive`**: Using the `π(μ)` family `a₃ = a₄ = u`, `a₂₃₄ = a₁₃₄ = -β₀(u)/α₀(u)`
   (`L₀ ∈ Λ₂₃(μ)` degenerate, `L₁, L₂ ∈ Λ' = H₂₃ ∩ {y₀ = μ(u₂)}` with dead `y₁ = a₀₃₄`,
   `L₃, L₄` generic), proves `False` whenever `MA ≠ 0` and any of the five slots
   `s ∈ {b, u₁, w₁₂, w₁₃, w₂₃}` is alive in `(MA, MB)` on `Λ'`:
   - **Fact 1 (`U₁` nondegeneracy):** `A(U₁(c₀)) = B(U₁(c₀)) = 0` for all `c₀` forces
     `W_{y₁}(P)(U₁(c₀)) = 0`, contradicting `wronskianSub_ne_zero` via sweeping `Z₄, Z₃, c₀, w₂₃ = μ(u)`.
   - **Branch 1A (`U₀` degenerate):** `W_{y₁}(P)(U₀) = 0`, contradicting `wronskianSub_ne_zero`
     via sweeping `Z₄, Z₃` and `Z₁` (slot `s` of `L₁`).
   - **Branch 1B (`U₀` nondegenerate):**
     - for `s ∈ {b, w₂₃}`: `W_{y₀}(P)(U₁) = 0`, contradicting `wronskianSub_ne_zero` via sweeping
       `Z₄, Z₃, Z₂` (slot `s` of `L₂`) and `w₂₃ = μ(u)`;
     - for `s ∈ {u₁, w₁₂, w₁₃}`: by Fact 1, vary `a₀₃₄` between two values avoiding `μ(u)` to get
       `W_{w₂₃}(P)(U₀) = 0`, contradicting `wronskianSub_ne_zero` via sweeping `Z₄, Z₃, Z₂, Z₁`.
3. **`classAnc_subcaseI_false`**: Complete kill of Subcase I (`H₀ ≠ 0`): `H₀ ≠ 0` automatically
   yields `MA|_{S₁} ≠ 0` (no finite-slope guard gap!) and some `v ∈ {w₁₂, w₁₃, w₂₃}` alive in
   `(MA, MB)`, contradicting `piMu_false_of_slot_alive`.
4. **`GapLeafBetaClassAncSubcaseII`** and **`gapLeafBetaClassAncNarrow_of_subcaseII`**: Strictly
   narrower predicate eliminating Subcase I completely and supplying unconditional `f = μ(W)`
   Möbius, `Q₀ ∣ hS`, `T₀` and `H₂₃` factorizations, and `{b, u₁, w₁₂, w₁₃, w₂₃}` dead on `Λ'`
   whenever `MA ≠ 0`.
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

section LeafBetaH2SubcaseIKill

variable {K : Type*} [Field K]

/-! ## 1. Cleared rational-profile and Wronskian helpers -/

private def clearRatProf (d : ℕ) (num den : NonTop4 → MvPolynomial (InitialVertex 4) K)
    (R : MvPolynomial NonTop4 K) : MvPolynomial (InitialVertex 4) K :=
  ∑ m ∈ R.support,
    C (R.coeff m) * ∏ v : NonTop4, (num v) ^ (m v) * (den v) ^ (d - m v)

private theorem eval_clearRatProf (d : ℕ) (num den : NonTop4 → MvPolynomial (InitialVertex 4) K)
    {R : MvPolynomial NonTop4 K} (hR : ∀ v : NonTop4, R.degreeOf v ≤ d)
    (a : InitialData 4 K) (hden : ∀ v : NonTop4, eval a (den v) ≠ 0) :
    eval a (clearRatProf d num den R) =
      (∏ v : NonTop4, (eval a (den v)) ^ d) *
        eval (fun v ↦ eval a (num v) / eval a (den v)) R := by
  classical
  unfold clearRatProf
  rw [map_sum]
  conv_rhs => rw [R.as_sum, map_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  simp only [map_mul, eval_C, map_prod, map_pow, eval_monomial]
  have hprod_eq : m.prod (fun v e ↦ (eval a (num v) / eval a (den v)) ^ e) =
      ∏ v : NonTop4, (eval a (num v) / eval a (den v)) ^ (m v) :=
    Finsupp.prod_of_support_subset m (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)
  rw [hprod_eq]
  have hterm (v : NonTop4) :
      (eval a (den v)) ^ d * (eval a (num v) / eval a (den v)) ^ (m v) =
        (eval a (num v)) ^ (m v) * (eval a (den v)) ^ (d - m v) := by
    have hmv : m v ≤ d := (monomial_le_degreeOf v hm).trans (hR v)
    rw [div_pow]
    have hpow : (eval a (den v)) ^ d = (eval a (den v)) ^ (m v) * (eval a (den v)) ^ (d - m v) := by
      rw [← pow_add, Nat.add_sub_cancel' hmv]
    rw [hpow]
    field_simp [pow_ne_zero (m v) (hden v)]
  calc R.coeff m * ∏ v : NonTop4, eval a (num v) ^ m v * eval a (den v) ^ (d - m v)
      = R.coeff m * ∏ v : NonTop4, (eval a (den v) ^ d * (eval a (num v) / eval a (den v)) ^ m v) := by
        congr 1; refine Finset.prod_congr rfl fun v _ ↦ (hterm v).symm
    _ = R.coeff m * ((∏ v : NonTop4, eval a (den v) ^ d) *
          ∏ v : NonTop4, (eval a (num v) / eval a (den v)) ^ m v) := by
        rw [Finset.prod_mul_distrib]
    _ = (∏ v : NonTop4, eval a (den v) ^ d) *
          (R.coeff m * ∏ v : NonTop4, (eval a (num v) / eval a (den v)) ^ m v) := by
        ring

private def clearDeg2Slot'' {τ : Type*} (incl : NonTop4 → τ) (σ : NonTop4)
    (αg βg : MvPolynomial τ K) (F : MvPolynomial NonTop4 K) : MvPolynomial τ K :=
  ∑ d ∈ F.support,
    C (F.coeff d) *
      ((d.erase σ).prod fun v e ↦ (X (incl v) : MvPolynomial τ K) ^ e) *
      (-βg) ^ (d σ) * αg ^ (2 - d σ)

private theorem eval_clearDeg2Slot'' {τ : Type*} [DecidableEq τ] (incl : NonTop4 → τ) (σ : NonTop4)
    (αg βg : MvPolynomial τ K) {F : MvPolynomial NonTop4 K} (hF : F.degreeOf σ ≤ 2)
    (a : τ → K) (hαa : eval a αg ≠ 0) :
    eval a (clearDeg2Slot'' incl σ αg βg F) =
      (eval a αg) ^ 2 * eval (update (a ∘ incl) σ (-eval a βg / eval a αg)) F := by
  classical
  unfold clearDeg2Slot''
  rw [map_sum]
  conv_rhs => rw [F.as_sum, map_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd2 : d σ ≤ 2 := (monomial_le_degreeOf σ hd).trans hF
  simp only [map_mul, eval_C, map_pow, map_neg, eval_monomial]
  have hprod : d.prod (fun v e ↦ (update (a ∘ incl) σ (-eval a βg / eval a αg) v) ^ e) =
      ((d.erase σ).prod fun v e ↦ (a (incl v)) ^ e) * (-eval a βg / eval a αg) ^ (d σ) := by
    rw [Finsupp.prod, Finsupp.prod]
    by_cases hσ : σ ∈ d.support
    · rw [← Finset.mul_prod_erase _ _ hσ, update_self, mul_comm]
      congr 1
      have hsupp : (d.erase σ).support = d.support.erase σ := Finsupp.support_erase
      rw [hsupp]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hne : v ≠ σ := (Finset.mem_erase.mp hv).1
      rw [update_of_ne hne, Finsupp.erase_ne hne]; rfl
    · have h0 : d σ = 0 := Finsupp.notMem_support_iff.mp hσ
      rw [h0, pow_zero, mul_one]
      have hsupp : (d.erase σ).support = d.support := by
        rw [Finsupp.support_erase, Finset.erase_eq_of_notMem hσ]
      rw [hsupp]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hne : v ≠ σ := fun heq ↦ hσ (heq ▸ hv)
      rw [update_of_ne hne, Finsupp.erase_ne hne]; rfl
  rw [hprod]
  have hmap_prod : eval a ((d.erase σ).prod fun v e ↦ (X (incl v) : MvPolynomial τ K) ^ e) =
      (d.erase σ).prod fun v e ↦ (a (incl v)) ^ e := by
    rw [Finsupp.prod, Finsupp.prod, map_prod]
    refine Finset.prod_congr rfl fun v _ ↦ by simp
  rw [hmap_prod]
  have hdiv : (eval a αg) ^ 2 * (-eval a βg / eval a αg) ^ (d σ) =
      (-eval a βg) ^ (d σ) * (eval a αg) ^ (2 - d σ) := by
    rw [div_pow]
    have hpow : (eval a αg) ^ 2 = (eval a αg) ^ (d σ) * (eval a αg) ^ (2 - d σ) := by
      rw [← pow_add, Nat.add_sub_cancel' hd2]
    rw [hpow]
    field_simp [pow_ne_zero (d σ) hαa]
  calc F.coeff d * ((d.erase σ).prod fun v e ↦ a (incl v) ^ e) *
        (-eval a βg) ^ (d σ) * eval a αg ^ (2 - d σ)
      = F.coeff d * ((d.erase σ).prod fun v e ↦ a (incl v) ^ e) *
        ((-eval a βg) ^ (d σ) * eval a αg ^ (2 - d σ)) := by ring
    _ = F.coeff d * ((d.erase σ).prod fun v e ↦ a (incl v) ^ e) *
        (eval a αg ^ 2 * (-eval a βg / eval a αg) ^ (d σ)) := by rw [← hdiv]
    _ = eval a αg ^ 2 * (F.coeff d *
        (((d.erase σ).prod fun v e ↦ a (incl v) ^ e) * (-eval a βg / eval a αg) ^ (d σ))) := by
        ring

private theorem add_C_mul_ne_zero_of_nonconst'' {σ : Type*} [DecidableEq σ]
    {α β : MvPolynomial σ K} (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty) (c : K) : β + C c * α ≠ 0 := by
  intro h0
  have hβ : β = -(C c) * α := by linear_combination h0
  have hu : IsUnit α := hcop α dvd_rfl ⟨-(C c), by rw [hβ, mul_comm]⟩
  have ha := eq_C_of_isUnit hu
  have hαv : α.vars = ∅ := by rw [ha, vars_C]
  have hβv : β.vars = ∅ := by rw [hβ, ha, ← map_neg, ← map_mul, vars_C]
  rcases hnc with ⟨v, hv⟩ | ⟨v, hv⟩
  · rw [hαv] at hv; exact Finset.notMem_empty v hv
  · rw [hβv] at hv; exact Finset.notMem_empty v hv

private theorem pderiv_rename_of_unique_preimage {f : NonTop4 → InitialVertex 4} {s : NonTop4}
    (huniq : ∀ u : NonTop4, f u = f s ↔ u = s) (R : MvPolynomial NonTop4 K) :
    pderiv (f s) (rename f R) = rename f (pderiv s R) := by
  classical
  conv_lhs => rw [R.as_sum, map_sum, map_sum]
  conv_rhs => rw [R.as_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [rename_monomial, pderiv_monomial, pderiv_monomial, rename_monomial]
  have hdv : (Finsupp.mapDomain f d) (f s) = d s := by
    rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single s]
    · simp
    · intro x _ hxs
      rw [Finsupp.single_apply, ite_eq_right_iff.mpr (fun h' ↦ absurd ((huniq x).mp h') hxs)]
    · intro hs'; simp [Finsupp.notMem_support_iff.mp hs']
  rw [hdv]
  by_cases h0 : d s = 0
  · simp [h0]
  · congr 1
    refine congrArg monomial ?_
    have hadd : (d - Finsupp.single s 1) + Finsupp.single s 1 = d := by
      ext w; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hw : s = w
      · subst hw; simp only [ite_true]; omega
      · simp [hw]
    have hmd : Finsupp.mapDomain f d =
        Finsupp.mapDomain f (d - Finsupp.single s 1) + Finsupp.single (f s) 1 := by
      conv_lhs => rw [← hadd]
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
    rw [hmd, add_tsub_cancel_right]

private theorem rat_ratio_inj {D N : MvPolynomial (InitialVertex 4) K}
    {e : InitialVertex 4} (hD1 : D.degreeOf e ≤ 1) (hN1 : N.degreeOf e ≤ 1)
    (a : InitialData 4 K) (hW : eval a (pderiv e D * N - D * pderiv e N) ≠ 0)
    {t₁ t₂ : K} (hD₁ : eval (update a e t₁) D ≠ 0) (hD₂ : eval (update a e t₂) D ≠ 0)
    (heq : -eval (update a e t₁) N / eval (update a e t₁) D =
           -eval (update a e t₂) N / eval (update a e t₂) D) :
    t₁ = t₂ := by
  have hcross : eval (update a e t₁) D * eval (update a e t₂) N -
      eval (update a e t₂) D * eval (update a e t₁) N = 0 := by
    have h1 : (-eval (update a e t₁) N / eval (update a e t₁) D) *
        (eval (update a e t₁) D * eval (update a e t₂) D) =
        (-eval (update a e t₂) N / eval (update a e t₂) D) *
        (eval (update a e t₁) D * eval (update a e t₂) D) := congrArg (· * _) heq
    field_simp [hD₁, hD₂] at h1
    linear_combination h1
  have hident : eval (update a e t₁) D * eval (update a e t₂) N -
      eval (update a e t₂) D * eval (update a e t₁) N =
      (t₁ - t₂) * eval a (pderiv e D * N - D * pderiv e N) := by
    have eD := eval_update_of_degreeOf_le_one hD1 a
    have eN := eval_update_of_degreeOf_le_one hN1 a
    have hDa : eval a D = a e * eval a (pderiv e D) + eval (update a e 0) D := by
      rw [← eD (a e), update_eq_self]
    have hNa : eval a N = a e * eval a (pderiv e N) + eval (update a e 0) N := by
      rw [← eN (a e), update_eq_self]
    rw [eD t₁, eD t₂, eN t₁, eN t₂, map_sub, map_mul, map_mul, hDa, hNa]
    ring
  rw [hident] at hcross
  exact sub_eq_zero.mp ((mul_eq_zero.mp hcross).resolve_right hW)

private theorem wronskianSub_degreeOf_le_two'' {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (s v : NonTop4) : (wronskianSub P s).degreeOf v ≤ 2 := by
  have hA : (topASub P).degreeOf v ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v
  have hB : (topBSub P).degreeOf v ≤ 1 := degreeOf_restrictNonTop_le hMA v
  rw [wronskianSub]
  refine (degreeOf_sub_le _ _ _).trans (max_le ?_ ?_)
  · exact (degreeOf_mul_le v _ _).trans (by have := (degreeOf_pderiv_le' s v (topASub P)).trans hA; omega)
  · exact (degreeOf_mul_le v _ _).trans (by have := (degreeOf_pderiv_le' s v (topBSub P)).trans hB; omega)

private theorem not_mem_vars_wronskianSub'' [Infinite K] (P : MvPolynomial (Vertex 4) K)
    (s : NonTop4) (hMA : IsMultiAffine P) : s ∉ (wronskianSub P s).vars := by
  have hA : (topASub P).degreeOf s ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) s
  have hB : (topBSub P).degreeOf s ≤ 1 := degreeOf_restrictNonTop_le hMA s
  rw [wronskianSub]
  have hAeq := eq_add_X_mul_pderiv_of_degreeOf_le_one hA
  have hBeq := eq_add_X_mul_pderiv_of_degreeOf_le_one hB
  set A0 := aeval (fun w ↦ if w = s then (0 : MvPolynomial NonTop4 K) else X w) (topASub P)
  set B0 := aeval (fun w ↦ if w = s then (0 : MvPolynomial NonTop4 K) else X w) (topBSub P)
  have heq : pderiv s (topASub P) * topBSub P - topASub P * pderiv s (topBSub P) =
      pderiv s (topASub P) * B0 - A0 * pderiv s (topBSub P) := by
    calc pderiv s (topASub P) * topBSub P - topASub P * pderiv s (topBSub P)
        = pderiv s (topASub P) * (B0 + X s * pderiv s (topBSub P)) -
            (A0 + X s * pderiv s (topASub P)) * pderiv s (topBSub P) := by rw [← hAeq, ← hBeq]
      _ = _ := by ring
  rw [heq]
  have h0_not (R : MvPolynomial NonTop4 K) :
      s ∉ (aeval (fun w ↦ if w = s then (0 : MvPolynomial NonTop4 K) else X w) R).vars := by
    induction R using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq =>
      intro hmem
      rcases Finset.mem_union.mp (vars_add_subset _ _ (by simpa [map_add] using hmem)) with h | h
      · exact hp h
      · exact hq h
    | mul_X p w ih =>
      intro hmem
      rw [map_mul, aeval_X] at hmem
      by_cases hws : w = s
      · subst hws; simp at hmem
      · rw [if_neg hws] at hmem
        rcases Finset.mem_union.mp (vars_mul _ _ hmem) with hp | hw'
        · exact ih hp
        · rw [vars_X] at hw'; exact hws (Finset.mem_singleton.mp hw').symm
  intro hmem
  rcases Finset.mem_union.mp (vars_sub_subset _ hmem) with h1 | h2
  · rcases Finset.mem_union.mp (vars_mul _ _ h1) with ha | hb
    · exact notMem_vars_pderiv_of_degreeOf_le_one hA ha
    · exact h0_not _ hb
  · rcases Finset.mem_union.mp (vars_mul _ _ h2) with ha | hb
    · exact h0_not _ ha
    · exact notMem_vars_pderiv_of_degreeOf_le_one hB hb

private theorem eval_wronskianSub_two_point_gen {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (σ : NonTop4) (p : NonTop4 → K) (t₀ t₁ : K) :
    eval (update p σ t₀) (topASub P) * eval (update p σ t₁) (topBSub P) -
      eval (update p σ t₁) (topASub P) * eval (update p σ t₀) (topBSub P) =
      (t₀ - t₁) * eval p (wronskianSub P σ) := by
  have hA1 : (topASub P).degreeOf σ ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) σ
  have hB1 : (topBSub P).degreeOf σ ≤ 1 := degreeOf_restrictNonTop_le hMA σ
  have hAp := eval_update_of_degreeOf_le_one hA1 p (p σ)
  have hBp := eval_update_of_degreeOf_le_one hB1 p (p σ)
  rw [update_eq_self] at hAp hBp
  rw [eval_update_of_degreeOf_le_one hA1 p t₀, eval_update_of_degreeOf_le_one hA1 p t₁,
    eval_update_of_degreeOf_le_one hB1 p t₀, eval_update_of_degreeOf_le_one hB1 p t₁,
    wronskianSub, map_sub, map_mul, map_mul, hAp, hBp]
  ring

private theorem rename_clearOneSlot {τ₁ τ₂ : Type*} [DecidableEq τ₁] [DecidableEq τ₂]
    (proj : τ₁ → τ₂) (incl : NonTop4 → τ₁) (σ : NonTop4)
    (αg βg : MvPolynomial τ₁ K) (R : MvPolynomial NonTop4 K) :
    rename proj (clearOneSlot incl σ αg βg R) =
      clearOneSlot (proj ∘ incl) σ (rename proj αg) (rename proj βg) R := by
  unfold clearOneSlot
  simp only [map_sub, map_mul, rename_rename]

/-! ## 2. The `π(μ)` base collapse and upper-face inclusions -/

/-- Pure `Q₅` collapse `a₄ ↦ a₃` (`u := a₃ = a₄`), fixing all other 25 initial vertices. -/
def piBase (w : InitialVertex 4) : InitialVertex 4 :=
  if w = w1Init 4 then w1Init 3 else w

/-- Pointwise `π(μ)` data: `a₃ = a₄ = u` and `a₂₃₄ = a₁₃₄ = z`. -/
def piData (z : K) (a : InitialData 4 K) : InitialData 4 K :=
  update (update (a ∘ piBase) (edgeY5 0 1 (by decide)) z) (edgeY5 0 2 (by decide)) z

/-- Injection realizing upper `0` of `π(μ)` plus 4 fresh vertices for `y₀..y₃`. -/
private def inclPiU0 (u : NonTop4) : InitialVertex 4 :=
  if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 then
    piBase ⟨Fin.insertNth 0 true u.1, hw⟩
  else if u = w3Sub 0 then emptyInit
  else if u = w3Sub 1 then w1Init 1
  else if u = w3Sub 2 then w1Init 2
  else w1Init 3

private theorem inclPiU0_injective : Injective inclPiU0 := by decide

/-- Injection realizing upper `1` of `π(μ)` (with `w2Sub 2 3 ↦ edgeY5 0 2`) plus 4 fresh vertices
for `y₀..y₃`, disjoint from `w1Init 3` (`u`). -/
private def inclPiU1 (u : NonTop4) : InitialVertex 4 :=
  if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 then
    piBase ⟨Fin.insertNth 1 true u.1, hw⟩
  else if u = w3Sub 0 then emptyInit
  else if u = w3Sub 1 then w1Init 0
  else if u = w3Sub 2 then w1Init 2
  else w2Init 0 2 (by decide)

private theorem inclPiU1_injective : Injective inclPiU1 := by decide
private theorem inclPiU1_ne_u : ∀ u : NonTop4, inclPiU1 u ≠ w1Init 3 := by decide

private theorem piBase_lower3_inj : Injective (piBase ∘ lowerInitSub 3) := by decide
private theorem piBase_lower4_inj : Injective (piBase ∘ lowerInitSub 4) := by decide

private theorem weight_insertNth0_lt_of_ne_w3 (u : NonTop4)
    (h0 : u ≠ w3Sub 0) (h1 : u ≠ w3Sub 1) (h2 : u ≠ w3Sub 2) (h3 : u ≠ w3Sub 3) :
    Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 := by
  revert u h0 h1 h2 h3; decide

private theorem weight_insertNth1_lt_of_ne_w3 (u : NonTop4)
    (h0 : u ≠ w3Sub 0) (h1 : u ≠ w3Sub 1) (h2 : u ≠ w3Sub 2) (h3 : u ≠ w3Sub 3) :
    Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 := by
  revert u h0 h1 h2 h3; decide

private theorem inclPiU0_eq_of_lt (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4) :
    inclPiU0 u = piBase ⟨Fin.insertNth 0 true u.1, hw⟩ := by
  dsimp only [inclPiU0]; exact dif_pos hw

private theorem inclPiU1_eq_of_lt (u : NonTop4)
    (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4) :
    inclPiU1 u = piBase ⟨Fin.insertNth 1 true u.1, hw⟩ := by
  dsimp only [inclPiU1]; exact dif_pos hw

/-! ## 3. Core `π(μ)` engine: killing any alive slot `s ∈ {b, u₁, w₁₂, w₁₃, w₂₃}` on `Λ'` -/

set_option maxHeartbeats 2400000 in
/-- **Core `π(μ)` kill theorem (general `μ ∈ PGL₂(K)`, arbitrary characteristic):**
On `Λ' = H₂₃ ∩ {y₀ = μ(u₂)}`, if `MA ≠ 0`, then none of the five slots
`s ∈ {b, u₁, w₁₂, w₁₃, w₂₃}` can be alive in `(MA, MB)`. -/
theorem piMu_false_of_slot_alive [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {α₂₃ β₂₃ MA MB : MvPolynomial NonTop4 K}
    (hα₂₃ : α₂₃ ≠ 0)
    (hcop₂₃ : ∀ q, q ∣ α₂₃ → q ∣ β₂₃ → IsUnit q)
    (hα₂₃_sub : α₂₃.vars ⊆ ({w1Sub 2} : Finset NonTop4))
    (hβ₂₃_sub : β₂₃.vars ⊆ ({w1Sub 2} : Finset NonTop4))
    (hnc₂₃ : α₂₃.vars.Nonempty ∨ β₂₃.vars.Nonempty)
    (hΛ23A : clearTwoSlots pairCollapse23 (w3Sub 0) (w3Sub 1) α₂₃ β₂₃ (topASub P) = 0)
    (hΛ23B : clearTwoSlots pairCollapse23 (w3Sub 0) (w3Sub 1) α₂₃ β₂₃ (topBSub P) = 0)
    (hMA_ne : MA ≠ 0)
    (hy0_MA : w3Sub 0 ∉ MA.vars) (hy0_MB : w3Sub 0 ∉ MB.vars)
    (hy1_MA : w3Sub 1 ∉ MA.vars) (hy1_MB : w3Sub 1 ∉ MB.vars)
    (hu3_MA : w1Sub 3 ∉ MA.vars) (hu3_MB : w1Sub 3 ∉ MB.vars)
    (hM_deg : ∀ v : NonTop4, v ≠ w1Sub 2 → MA.degreeOf v ≤ 1 ∧ MB.degreeOf v ≤ 1)
    (hMA_eq : clearOneSlot pairCollapse23 (w3Sub 0) α₂₃ β₂₃ (topASub P) =
      (α₂₃ * X (w3Sub 1) + β₂₃) * MA)
    (hMB_eq : clearOneSlot pairCollapse23 (w3Sub 0) α₂₃ β₂₃ (topBSub P) =
      (α₂₃ * X (w3Sub 1) + β₂₃) * MB)
    {s : NonTop4}
    (hs : s ∈ ({bSub, w1Sub 1, w2Sub 1 2 (by decide), w2Sub 1 3 (by decide),
      w2Sub 2 3 (by decide)} : Finset NonTop4))
    (hWs : pderiv s MA * MB - MA * pderiv s MB ≠ 0) :
    False := by
  classical
  have hMA_P := h.multiAffine
  have hAdeg (v : NonTop4) : (topASub P).degreeOf v ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA_P w)) v
  have hBdeg (v : NonTop4) : (topBSub P).degreeOf v ≤ 1 := degreeOf_restrictNonTop_le hMA_P v
  -- Renamings of `α₂₃, β₂₃, MA, MB, A₃, B₃, A₄, B₄` to `InitialVertex 4`
  set αu : MvPolynomial (InitialVertex 4) K := rename (piBase ∘ lowerInitSub 1) α₂₃
  set βu : MvPolynomial (InitialVertex 4) K := rename (piBase ∘ lowerInitSub 1) β₂₃
  set M1A := rename (piBase ∘ lowerInitSub 1) MA
  set M1B := rename (piBase ∘ lowerInitSub 1) MB
  set M2A := rename (piBase ∘ lowerInitSub 2) MA
  set M2B := rename (piBase ∘ lowerInitSub 2) MB
  set A3 := rename (piBase ∘ lowerInitSub 3) (topASub P)
  set B3 := rename (piBase ∘ lowerInitSub 3) (topBSub P)
  set A4 := rename (piBase ∘ lowerInitSub 4) (topASub P)
  set B4 := rename (piBase ∘ lowerInitSub 4) (topBSub P)
  have hαu_sub : αu.vars ⊆ ({w1Init 3} : Finset (InitialVertex 4)) := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hw)
    have hv2 : v = w1Sub 2 := Finset.mem_singleton.mp (hα₂₃_sub hv)
    subst hv2; decide
  have hβu_sub : βu.vars ⊆ ({w1Init 3} : Finset (InitialVertex 4)) := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (vars_rename _ _ hw)
    have hv2 : v = w1Sub 2 := Finset.mem_singleton.mp (hβ₂₃_sub hv)
    subst hv2; decide
  have hαu_ne : αu ≠ 0 := by
    intro h0
    have hinj : Set.InjOn (piBase ∘ lowerInitSub 1) (({w1Sub 2} : Finset NonTop4) : Set NonTop4) := by
      intro x hx y hy _; simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy; rw [hx, hy]
    exact hα₂₃ (rename_eq_zero_of_injOn_vars hα₂₃_sub hinj h0)
  -- `piBase ∘ lowerInitSub k` (`k ∈ {1, 2}`) is injective off `{w1Sub 3}`
  have hM_vars_sub (F : MvPolynomial NonTop4 K) (hu3 : w1Sub 3 ∉ F.vars) :
      F.vars ⊆ Finset.univ.erase (w1Sub 3) := fun v hv ↦
    Finset.mem_erase.mpr ⟨fun heq ↦ hu3 (heq ▸ hv), Finset.mem_univ v⟩
  have hpi1_inj_off : Set.InjOn (piBase ∘ lowerInitSub 1)
      ((Finset.univ.erase (w1Sub 3) : Finset NonTop4) : Set NonTop4) := by
    intro x hx y hy hxy
    have hx' : x ≠ w1Sub 3 := (Finset.mem_erase.mp hx).1
    have hy' : y ≠ w1Sub 3 := (Finset.mem_erase.mp hy).1
    exact (by decide : ∀ x y : NonTop4, x ≠ w1Sub 3 → y ≠ w1Sub 3 →
      (piBase ∘ lowerInitSub 1) x = (piBase ∘ lowerInitSub 1) y → x = y) x y hx' hy' hxy
  have hpi2_inj_off : Set.InjOn (piBase ∘ lowerInitSub 2)
      ((Finset.univ.erase (w1Sub 3) : Finset NonTop4) : Set NonTop4) := by
    intro x hx y hy hxy
    have hx' : x ≠ w1Sub 3 := (Finset.mem_erase.mp hx).1
    have hy' : y ≠ w1Sub 3 := (Finset.mem_erase.mp hy).1
    exact (by decide : ∀ x y : NonTop4, x ≠ w1Sub 3 → y ≠ w1Sub 3 →
      (piBase ∘ lowerInitSub 2) x = (piBase ∘ lowerInitSub 2) y → x = y) x y hx' hy' hxy
  have hM1A_ne : M1A ≠ 0 := fun h0 ↦
    hMA_ne (rename_eq_zero_of_injOn_vars (hM_vars_sub MA hu3_MA) hpi1_inj_off h0)
  have hM2A_ne : M2A ≠ 0 := fun h0 ↦
    hMA_ne (rename_eq_zero_of_injOn_vars (hM_vars_sub MA hu3_MA) hpi2_inj_off h0)
  have htopA_ne : topASub P ≠ 0 :=
    (coprime_topABSub h.irreducible h.fullSupport hMA_P).1
  have hA3_ne : A3 ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _ piBase_lower3_inj)).mpr htopA_ne
  have hA4_ne : A4 ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _ piBase_lower4_inj)).mpr htopA_ne
  have hW_L3 (σ : NonTop4) : rename (piBase ∘ lowerInitSub 3) (wronskianSub P σ) ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _ piBase_lower3_inj)).mpr
      (wronskianSub_ne_zero h.irreducible h.fullSupport hMA_P σ)
  have hW_L4 (σ : NonTop4) : rename (piBase ∘ lowerInitSub 4) (wronskianSub P σ) ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _ piBase_lower4_inj)).mpr
      (wronskianSub_ne_zero h.irreducible h.fullSupport hMA_P σ)
  -- `W_s(M1A, M1B) ≠ 0` and `W_s(M2A, M2B) ≠ 0`
  have hWs_no_u3 : w1Sub 3 ∉ (pderiv s MA * MB - MA * pderiv s MB).vars := by
    intro hv
    rcases Finset.mem_union.mp (vars_sub_subset _ hv) with h1 | h2
    · rcases Finset.mem_union.mp (vars_mul _ _ h1) with ha | hb
      · exact hu3_MA (vars_pderiv_subset s MA ha)
      · exact hu3_MB hb
    · rcases Finset.mem_union.mp (vars_mul _ _ h2) with ha | hb
      · exact hu3_MA ha
      · exact hu3_MB (vars_pderiv_subset s MB hb)
  have hWM1_ne : rename (piBase ∘ lowerInitSub 1) (pderiv s MA * MB - MA * pderiv s MB) ≠ 0 :=
    fun h0 ↦ hWs (rename_eq_zero_of_injOn_vars (hM_vars_sub _ hWs_no_u3) hpi1_inj_off h0)
  have hWM2_ne : rename (piBase ∘ lowerInitSub 2) (pderiv s MA * MB - MA * pderiv s MB) ≠ 0 :=
    fun h0 ↦ hWs (rename_eq_zero_of_injOn_vars (hM_vars_sub _ hWs_no_u3) hpi2_inj_off h0)
  -- Rational profiles for `U₀` and `U₁(c₀)`
  let num0 : NonTop4 → MvPolynomial (InitialVertex 4) K := fun u ↦
    if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 then
      X (piBase ⟨Fin.insertNth 0 true u.1, hw⟩)
    else if u = w3Sub 0 then -M1B
    else if u = w3Sub 1 then -M2B
    else if u = w3Sub 2 then -B3
    else -B4
  let den0 : NonTop4 → MvPolynomial (InitialVertex 4) K := fun u ↦
    if Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 then 1
    else if u = w3Sub 0 then M1A
    else if u = w3Sub 1 then M2A
    else if u = w3Sub 2 then A3
    else A4
  let num1 (c₀ : K) : NonTop4 → MvPolynomial (InitialVertex 4) K := fun u ↦
    if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 then
      if u = w2Sub 2 3 (by decide) then -βu else X (piBase ⟨Fin.insertNth 1 true u.1, hw⟩)
    else if u = w3Sub 0 then C c₀
    else if u = w3Sub 1 then -M2B
    else if u = w3Sub 2 then -B3
    else -B4
  let den1 : NonTop4 → MvPolynomial (InitialVertex 4) K := fun u ↦
    if Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 then
      if u = w2Sub 2 3 (by decide) then αu else 1
    else if u = w3Sub 0 then 1
    else if u = w3Sub 1 then M2A
    else if u = w3Sub 2 then A3
    else A4
  let prof0 (a : InitialData 4 K) : NonTop4 → K := fun u ↦ eval a (num0 u) / eval a (den0 u)
  let prof1 (a : InitialData 4 K) (c₀ : K) : NonTop4 → K :=
    fun u ↦ eval a (num1 c₀ u) / eval a (den1 u)
  have hprof0_lt (a : InitialData 4 K) (u : NonTop4)
      (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4) :
      prof0 a u = a (piBase ⟨Fin.insertNth 0 true u.1, hw⟩) := by
    dsimp only [prof0, num0, den0]
    simp only [hw, ↓reduceDIte, ↓reduceIte, eval_X, map_one, div_one]
  have hprof0_y0 (a : InitialData 4 K) :
      prof0 a (w3Sub 0) = -eval a M1B / eval a M1A := by
    have hn : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true (w3Sub 0).1) < 4 := by decide
    dsimp only [prof0, num0, den0]
    simp only [hn, ↓reduceDIte, ↓reduceIte, map_neg]
  have hprof0_y1 (a : InitialData 4 K) :
      prof0 a (w3Sub 1) = -eval a M2B / eval a M2A := by
    have hn : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true (w3Sub 1).1) < 4 := by decide
    dsimp only [prof0, num0, den0]
    simp only [hn, ↓reduceDIte, ↓reduceIte, (by decide : w3Sub 1 ≠ w3Sub 0), map_neg]
  have hprof0_y2 (a : InitialData 4 K) :
      prof0 a (w3Sub 2) = -eval a B3 / eval a A3 := by
    have hn : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true (w3Sub 2).1) < 4 := by decide
    dsimp only [prof0, num0, den0]
    simp only [hn, ↓reduceDIte, ↓reduceIte, (by decide : w3Sub 2 ≠ w3Sub 0),
      (by decide : w3Sub 2 ≠ w3Sub 1), map_neg]
  have hprof0_y3 (a : InitialData 4 K) :
      prof0 a (w3Sub 3) = -eval a B4 / eval a A4 := by
    have hn : ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true (w3Sub 3).1) < 4 := by decide
    dsimp only [prof0, num0, den0]
    simp only [hn, ↓reduceDIte, ↓reduceIte, (by decide : w3Sub 3 ≠ w3Sub 0),
      (by decide : w3Sub 3 ≠ w3Sub 1), (by decide : w3Sub 3 ≠ w3Sub 2), map_neg]
  have hprof1_w23 (a : InitialData 4 K) (c₀ : K) :
      prof1 a c₀ (w2Sub 2 3 (by decide)) = -eval a βu / eval a αu := by
    have hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true (w2Sub 2 3 (by decide)).1) < 4 := by decide
    dsimp only [prof1, num1, den1]
    simp only [hlt, ↓reduceDIte, ↓reduceIte, map_neg]
  have hprof1_lt (a : InitialData 4 K) (c₀ : K) (u : NonTop4)
      (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4)
      (huw : u ≠ w2Sub 2 3 (by decide)) :
      prof1 a c₀ u = a (piBase ⟨Fin.insertNth 1 true u.1, hw⟩) := by
    dsimp only [prof1, num1, den1]
    simp only [hw, huw, ↓reduceDIte, ↓reduceIte, eval_X, map_one, div_one]
  have hprof1_y0 (a : InitialData 4 K) (c₀ : K) :
      prof1 a c₀ (w3Sub 0) = c₀ := by
    have hn : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 0).1) < 4 := by decide
    dsimp only [prof1, num1, den1]
    simp only [hn, ↓reduceDIte, ↓reduceIte, eval_C, map_one, div_one]
  have hprof1_y1 (a : InitialData 4 K) (c₀ : K) :
      prof1 a c₀ (w3Sub 1) = -eval a M2B / eval a M2A := by
    have hn : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 1).1) < 4 := by decide
    dsimp only [prof1, num1, den1]
    simp only [hn, ↓reduceDIte, ↓reduceIte, (by decide : w3Sub 1 ≠ w3Sub 0), map_neg]
  have hprof1_y2 (a : InitialData 4 K) (c₀ : K) :
      prof1 a c₀ (w3Sub 2) = -eval a B3 / eval a A3 := by
    have hn : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 2).1) < 4 := by decide
    dsimp only [prof1, num1, den1]
    simp only [hn, ↓reduceDIte, ↓reduceIte, (by decide : w3Sub 2 ≠ w3Sub 0),
      (by decide : w3Sub 2 ≠ w3Sub 1), map_neg]
  have hprof1_y3 (a : InitialData 4 K) (c₀ : K) :
      prof1 a c₀ (w3Sub 3) = -eval a B4 / eval a A4 := by
    have hn : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 3).1) < 4 := by decide
    dsimp only [prof1, num1, den1]
    simp only [hn, ↓reduceDIte, ↓reduceIte, (by decide : w3Sub 3 ≠ w3Sub 0),
      (by decide : w3Sub 3 ≠ w3Sub 1), (by decide : w3Sub 3 ≠ w3Sub 2), map_neg]
  have hden0_ne (a : InitialData 4 K) (h1 : eval a M1A ≠ 0) (h2 : eval a M2A ≠ 0)
      (h3 : eval a A3 ≠ 0) (h4 : eval a A4 ≠ 0) (u : NonTop4) : eval a (den0 u) ≠ 0 := by
    dsimp only [den0]
    split_ifs <;> simp [h1, h2, h3, h4]
  have hden1_ne (a : InitialData 4 K) (hα : eval a αu ≠ 0) (h2 : eval a M2A ≠ 0)
      (h3 : eval a A3 ≠ 0) (h4 : eval a A4 ≠ 0) (u : NonTop4) : eval a (den1 u) ≠ 0 := by
    dsimp only [den1]
    split_ifs <;> simp [hα, h2, h3, h4]
  -- Core `π(μ)` cross-identity at any point `a` with `αu, Q₁(034), M1A, M2A, A3, A4 ≠ 0`
  have hpi_cross (a : InitialData 4 K) (c₀ : K)
      (hαa : eval a αu ≠ 0)
      (hQ034 : eval a αu * a (edgeY5 1 2 (by decide)) + eval a βu ≠ 0)
      (h1 : eval a M1A ≠ 0) (h2 : eval a M2A ≠ 0)
      (h3 : eval a A3 ≠ 0) (h4 : eval a A4 ≠ 0) :
      eval (prof0 a) (topASub P) * eval (prof1 a c₀) (topBSub P) =
        eval (prof0 a) (topBSub P) * eval (prof1 a c₀) (topASub P) := by
    set z := -eval a βu / eval a αu
    set d := piData z a
    have hlow_eq (k : Fin 5) (R : MvPolynomial NonTop4 K) :
        eval d (rename (lowerInitSub k) R) = eval (d ∘ lowerInitSub k) R := eval_rename _ _ _
    have hα_low (k : Fin 5) (hk : k = 0 ∨ k = 1 ∨ k = 2) :
        eval (d ∘ lowerInitSub k) α₂₃ = eval a αu ∧ eval (d ∘ lowerInitSub k) β₂₃ = eval a βu := by
      have hu2 : ∀ k : Fin 5, k = 0 ∨ k = 1 ∨ k = 2 →
          lowerInitSub k (w1Sub 2) = w1Init 3 := by decide
      have hne1 : w1Init 3 ≠ edgeY5 0 1 (by decide) := by decide
      have hne2 : w1Init 3 ≠ edgeY5 0 2 (by decide) := by decide
      have hpi_u : piBase (w1Init 3) = w1Init 3 := by decide
      have hev (F : MvPolynomial NonTop4 K) (hF : F.vars ⊆ ({w1Sub 2} : Finset NonTop4)) :
          eval (d ∘ lowerInitSub k) F = eval a (rename (piBase ∘ lowerInitSub 1) F) := by
        rw [eval_rename]
        refine eval_eq_of_eq_on_vars fun v hv ↦ ?_
        have hv2 : v = w1Sub 2 := Finset.mem_singleton.mp (hF hv)
        subst hv2
        simp only [comp_apply, hu2 k hk, hu2 1 (by decide), d, piData,
          update_of_ne hne2, update_of_ne hne1, hpi_u]
      exact ⟨hev α₂₃ hα₂₃_sub, hev β₂₃ hβ₂₃_sub⟩
    -- Lower `0` is degenerate (`L₀ ∈ Λ₂₃(μ)`)
    have hL0_deg : eval d (lowerA4 (polyFn P) 0) = 0 ∧ eval d (lowerB4 (polyFn P) 0) = 0 := by
      have hpair0 : (d ∘ lowerInitSub 0) ∘ pairCollapse23 = d ∘ lowerInitSub 0 := by
        funext v
        by_cases hv : v = w1Sub 3
        · subst hv
          have h1' : pairCollapse23 (w1Sub 3) = w1Sub 2 := by decide
          have h2' : lowerInitSub 0 (w1Sub 2) = w1Init 3 := by decide
          have h3' : lowerInitSub 0 (w1Sub 3) = w1Init 4 := by decide
          have hpi4 : piBase (w1Init 4) = w1Init 3 := by decide
          have hpi3 : piBase (w1Init 3) = w1Init 3 := by decide
          simp only [comp_apply, h1', h2', h3', d, piData]
          rw [update_of_ne (by decide), update_of_ne (by decide),
            update_of_ne (by decide), update_of_ne (by decide)]
          simp [hpi4, hpi3]
        · have hfix : ∀ u : NonTop4, u ≠ w1Sub 3 → pairCollapse23 u = u := by decide
          simp [comp_apply, hfix v hv]
      have hy0_0 : (d ∘ lowerInitSub 0) (w3Sub 0) = z := by
        have h1' : lowerInitSub 0 (w3Sub 0) = edgeY5 0 1 (by decide) := by decide
        simp [comp_apply, h1', d, piData, update_of_ne (by decide : edgeY5 0 1 (by decide) ≠ edgeY5 0 2 (by decide))]
      have hy1_0 : (d ∘ lowerInitSub 0) (w3Sub 1) = z := by
        have h1' : lowerInitSub 0 (w3Sub 1) = edgeY5 0 2 (by decide) := by decide
        simp [comp_apply, h1', d, piData]
      have hα0 := (hα_low 0 (Or.inl rfl)).1
      have hβ0 := (hα_low 0 (Or.inl rfl)).2
      have hvan (R : MvPolynomial NonTop4 K) (hR : ∀ v, R.degreeOf v ≤ 1)
          (hΛ : clearTwoSlots pairCollapse23 (w3Sub 0) (w3Sub 1) α₂₃ β₂₃ R = 0) :
          eval (d ∘ lowerInitSub 0) R = 0 := by
        have hev := congrArg (MvPolynomial.eval (d ∘ lowerInitSub 0)) hΛ
        rw [map_zero, eval_clearTwoSlots pairCollapse23 (by decide) α₂₃ β₂₃ (hR _) (hR _) _
          (hα0.symm ▸ hαa), hpair0, hα0, hβ0] at hev
        have hupd : update (update (d ∘ lowerInitSub 0) (w3Sub 0) z) (w3Sub 1) z =
            d ∘ lowerInitSub 0 := by
          have hupd1 : update (d ∘ lowerInitSub 0) (w3Sub 0) z = d ∘ lowerInitSub 0 := by
            rw [← hy0_0, update_eq_self]
          rw [hupd1, ← hy1_0, update_eq_self]
        change (eval a αu) ^ 2 * eval (update (update (d ∘ lowerInitSub 0) (w3Sub 0) z) (w3Sub 1) z) R = 0 at hev
        rw [hupd] at hev
        exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero 2 hαa)
      rw [lowerA4_eq_rename_topASub hMA_P, lowerB4_eq_rename_topBSub hMA_P, eval_rename, eval_rename]
      exact ⟨hvan _ hAdeg hΛ23A, hvan _ hBdeg hΛ23B⟩
    -- Lowers `1, 2` lie on `Λ'` with nonzero slopes and solves `-M_kB / M_kA`
    have hL12 (k : Fin 5) (hk : k = 1 ∨ k = 2)
        (hMk : eval a (rename (piBase ∘ lowerInitSub k) MA) ≠ 0) :
        eval d (lowerA4 (polyFn P) k) ≠ 0 ∧
        -eval d (lowerB4 (polyFn P) k) / eval d (lowerA4 (polyFn P) k) =
          -eval a (rename (piBase ∘ lowerInitSub k) MB) /
            eval a (rename (piBase ∘ lowerInitSub k) MA) := by
      have hpairk : (d ∘ lowerInitSub k) ∘ pairCollapse23 = d ∘ lowerInitSub k := by
        funext v
        by_cases hv : v = w1Sub 3
        · subst hv
          have h1' : pairCollapse23 (w1Sub 3) = w1Sub 2 := by decide
          have h2' : ∀ m : Fin 5, m = 1 ∨ m = 2 → lowerInitSub m (w1Sub 2) = w1Init 3 := by decide
          have h3' : ∀ m : Fin 5, m = 1 ∨ m = 2 → lowerInitSub m (w1Sub 3) = w1Init 4 := by decide
          have hpi4 : piBase (w1Init 4) = w1Init 3 := by decide
          have hpi3 : piBase (w1Init 3) = w1Init 3 := by decide
          simp only [comp_apply, h1', h2' k hk, h3' k hk, d, piData]
          rw [update_of_ne (by decide), update_of_ne (by decide),
            update_of_ne (by decide), update_of_ne (by decide)]
          simp [hpi4, hpi3]
        · have hfix : ∀ u : NonTop4, u ≠ w1Sub 3 → pairCollapse23 u = u := by decide
          simp [comp_apply, hfix v hv]
      have hy0_k : (d ∘ lowerInitSub k) (w3Sub 0) = z := by
        rcases hk with rfl | rfl
        · have h1' : lowerInitSub 1 (w3Sub 0) = edgeY5 0 1 (by decide) := by decide
          simp [comp_apply, h1', d, piData, update_of_ne (by decide : edgeY5 0 1 (by decide) ≠ edgeY5 0 2 (by decide))]
        · have h1' : lowerInitSub 2 (w3Sub 0) = edgeY5 0 2 (by decide) := by decide
          simp [comp_apply, h1', d, piData]
      have hy1_k : (d ∘ lowerInitSub k) (w3Sub 1) = a (edgeY5 1 2 (by decide)) := by
        have h1' : ∀ m : Fin 5, m = 1 ∨ m = 2 →
            lowerInitSub m (w3Sub 1) = edgeY5 1 2 (by decide) := by decide
        have hpi : piBase (edgeY5 1 2 (by decide)) = edgeY5 1 2 (by decide) := by decide
        simp only [comp_apply, h1' k hk, d, piData]
        rw [update_of_ne (by decide), update_of_ne (by decide), comp_apply, hpi]
      have hαk := (hα_low k (Or.inr hk)).1
      have hβk := (hα_low k (Or.inr hk)).2
      have hMk_eq (F : MvPolynomial NonTop4 K) (hy0F : w3Sub 0 ∉ F.vars) :
          eval (d ∘ lowerInitSub k) F = eval a (rename (piBase ∘ lowerInitSub k) F) := by
        rw [eval_rename]
        refine eval_eq_of_eq_on_vars fun v hv ↦ ?_
        have hv0 : v ≠ w3Sub 0 := fun heq ↦ hy0F (heq ▸ hv)
        have hne1 : lowerInitSub k v ≠ edgeY5 0 1 (by decide) :=
          (by decide : ∀ k : Fin 5, k = 1 ∨ k = 2 → ∀ v : NonTop4, v ≠ w3Sub 0 →
            lowerInitSub k v ≠ edgeY5 0 1 (by decide)) k hk v hv0
        have hne2 : lowerInitSub k v ≠ edgeY5 0 2 (by decide) :=
          (by decide : ∀ k : Fin 5, k = 1 ∨ k = 2 → ∀ v : NonTop4, v ≠ w3Sub 0 →
            lowerInitSub k v ≠ edgeY5 0 2 (by decide)) k hk v hv0
        simp only [comp_apply, d, piData, update_of_ne hne2, update_of_ne hne1]
      have hA_rel := eval_h23_lambdaPrime_eq (hAdeg (w3Sub 0)) hMA_eq (d ∘ lowerInitSub k) hpairk
        (hαk.symm ▸ hαa) (by rw [hαk, hβk]; exact hy0_k)
      have hB_rel := eval_h23_lambdaPrime_eq (hBdeg (w3Sub 0)) hMB_eq (d ∘ lowerInitSub k) hpairk
        (hαk.symm ▸ hαa) (by rw [hαk, hβk]; exact hy0_k)
      simp only [map_add, map_mul, eval_X, hαk, hβk, hy1_k] at hA_rel hB_rel
      rw [hMk_eq MA hy0_MA] at hA_rel
      rw [hMk_eq MB hy0_MB] at hB_rel
      rw [lowerA4_eq_rename_topASub hMA_P, lowerB4_eq_rename_topBSub hMA_P, eval_rename, eval_rename]
      have hAk_ne : eval (d ∘ lowerInitSub k) (topASub P) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hA_rel
        exact mul_ne_zero hQ034 hMk hA_rel.symm
      refine ⟨hAk_ne, ?_⟩
      field_simp [hAk_ne, hMk]
      have hmul : eval a αu * (eval (d ∘ lowerInitSub k) (topBSub P) *
            eval a (rename (piBase ∘ lowerInitSub k) MA) -
          eval a (rename (piBase ∘ lowerInitSub k) MB) *
            eval (d ∘ lowerInitSub k) (topASub P)) = 0 := by
        linear_combination eval a (rename (piBase ∘ lowerInitSub k) MA) * hB_rel -
          eval a (rename (piBase ∘ lowerInitSub k) MB) * hA_rel
      linear_combination -(mul_eq_zero.mp hmul).resolve_left hαa
    -- Lowers `3, 4` are unaffected by `a₂₃₄, a₁₃₄`
    have hL34 (k : Fin 5) (hk : k = 3 ∨ k = 4) (R : MvPolynomial NonTop4 K) :
        eval (d ∘ lowerInitSub k) R = eval a (rename (piBase ∘ lowerInitSub k) R) := by
      rw [eval_rename]
      refine eval_eq_of_eq_on_vars fun v _ ↦ ?_
      have hne1 : lowerInitSub k v ≠ edgeY5 0 1 (by decide) :=
        (by decide : ∀ k : Fin 5, k = 3 ∨ k = 4 → ∀ v : NonTop4,
          lowerInitSub k v ≠ edgeY5 0 1 (by decide)) k hk v
      have hne2 : lowerInitSub k v ≠ edgeY5 0 2 (by decide) :=
        (by decide : ∀ k : Fin 5, k = 3 ∨ k = 4 → ∀ v : NonTop4,
          lowerInitSub k v ≠ edgeY5 0 2 (by decide)) k hk v
      simp only [comp_apply, d, piData, update_of_ne hne2, update_of_ne hne1]
    have hL1 := hL12 1 (Or.inl rfl) h1
    have hL2 := hL12 2 (Or.inr rfl) h2
    have hA3d : eval d (lowerA4 (polyFn P) 3) = eval a A3 := by
      rw [lowerA4_eq_rename_topASub hMA_P, eval_rename]; exact hL34 3 (Or.inl rfl) _
    have hB3d : eval d (lowerB4 (polyFn P) 3) = eval a B3 := by
      rw [lowerB4_eq_rename_topBSub hMA_P, eval_rename]; exact hL34 3 (Or.inl rfl) _
    have hA4d : eval d (lowerA4 (polyFn P) 4) = eval a A4 := by
      rw [lowerA4_eq_rename_topASub hMA_P, eval_rename]; exact hL34 4 (Or.inr rfl) _
    have hB4d : eval d (lowerB4 (polyFn P) 4) = eval a B4 := by
      rw [lowerB4_eq_rename_topBSub hMA_P, eval_rename]; exact hL34 4 (Or.inr rfl) _
    have hlowA0 (j : Fin 5) (hj : j ≠ 0) : eval d (lowerA4 (polyFn P) j) ≠ 0 := by
      fin_cases j
      · exact absurd rfl hj
      · exact hL1.1
      · exact hL2.1
      · change eval d (lowerA4 (polyFn P) 3) ≠ 0; rw [hA3d]; exact h3
      · change eval d (lowerA4 (polyFn P) 4) ≠ 0; rw [hA4d]; exact h4
    have hlowA1 (j : Fin 5) (hj0 : j ≠ 0) (_ : j ≠ 1) : eval d (lowerA4 (polyFn P) j) ≠ 0 :=
      hlowA0 j hj0
    -- Apply `indet_elim_pointwise` (`j₀ = 0, i = 1`)
    have hc := indet_elim_pointwise h (by decide : (0 : Fin 5) ≠ 1) c₀ d
      (by rw [hL0_deg.1, hL0_deg.2, mul_zero, add_zero])
    rw [crossSubst4, map_sub, map_mul, map_mul,
      eval_upperB4Subst_of_lowerA4_ne_zero hMA_P d (by decide : (0 : Fin 5) ≠ 1) c₀ hlowA1,
      eval_upperA4Subst_of_lowerA4_ne_zero hMA_P d (by decide : (0 : Fin 5) ≠ 1) c₀ hlowA1,
      eval_upperA4_of_lowerA4_ne_zero hMA_P d 0 hlowA0,
      eval_upperB4_of_lowerA4_ne_zero hMA_P d 0 hlowA0] at hc
    -- Match the upper-0 and upper-1 profiles with `prof0 a` and `prof1 a c₀`
    have hf0 : (fun v : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4 then d ⟨_, hw⟩
        else -eval d (lowerB4 (polyFn P) (missCoord (Fin.insertNth 0 true v.1))) /
              eval d (lowerA4 (polyFn P) (missCoord (Fin.insertNth 0 true v.1)))) = prof0 a := by
      funext v
      dsimp only [prof0, num0, den0]
      by_cases hw : Cube.weight (Fin.insertNth (0 : Fin 5) true v.1) < 4
      · have hne1 : (⟨Fin.insertNth 0 true v.1, hw⟩ : InitialVertex 4) ≠ edgeY5 0 1 (by decide) := by
          revert v hw; decide
        have hne2 : (⟨Fin.insertNth 0 true v.1, hw⟩ : InitialVertex 4) ≠ edgeY5 0 2 (by decide) := by
          revert v hw; decide
        simp only [hw, ↓reduceDIte, ↓reduceIte, eval_X, map_one, div_one, d, piData,
          update_of_ne hne2, update_of_ne hne1, comp_apply]
      · simp only [hw, ↓reduceDIte, ↓reduceIte]
        have hv_cases : v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 := by
          revert v hw; decide
        rcases hv_cases with rfl | rfl | rfl | rfl
        · have hm : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 0).1) = 1 := by decide
          rw [hm, if_pos rfl, if_pos rfl, map_neg]; exact hL1.2
        · have hm : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 1).1) = 2 := by decide
          rw [hm, if_neg (by decide), if_pos rfl, if_neg (by decide), if_pos rfl, map_neg]
          exact hL2.2
        · have hm : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 2).1) = 3 := by decide
          rw [hm, if_neg (by decide), if_neg (by decide), if_pos rfl,
            if_neg (by decide), if_neg (by decide), if_pos rfl, map_neg, hA3d, hB3d]
        · have hm : missCoord (Fin.insertNth (0 : Fin 5) true (w3Sub 3).1) = 4 := by decide
          rw [hm, if_neg (by decide), if_neg (by decide), if_neg (by decide),
            if_neg (by decide), if_neg (by decide), if_neg (by decide), map_neg, hA4d, hB4d]
    have hf1 : (fun v : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4 then d ⟨_, hw⟩
        else if missCoord (Fin.insertNth 1 true v.1) = 0 then c₀
        else -eval d (lowerB4 (polyFn P) (missCoord (Fin.insertNth 1 true v.1))) /
              eval d (lowerA4 (polyFn P) (missCoord (Fin.insertNth 1 true v.1)))) = prof1 a c₀ := by
      funext v
      dsimp only [prof1, num1, den1]
      by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true v.1) < 4
      · simp only [hw, ↓reduceDIte, ↓reduceIte]
        by_cases hvw : v = w2Sub 2 3 (by decide)
        · subst hvw
          have heq : (⟨Fin.insertNth (1 : Fin 5) true (w2Sub 2 3 (by decide)).1, hw⟩ :
              InitialVertex 4) = edgeY5 0 2 (by decide) :=
            Subtype.ext (show Fin.insertNth (1 : Fin 5) true (w2Sub 2 3 (by decide)).1 =
              (edgeY5 0 2 (by decide)).1 by decide)
          simp only [↓reduceIte, heq, map_neg, d, piData, update_self, z]
        · have hne1 : (⟨Fin.insertNth 1 true v.1, hw⟩ : InitialVertex 4) ≠ edgeY5 0 1 (by decide) := by
            revert v hw hvw; decide
          have hne2 : (⟨Fin.insertNth 1 true v.1, hw⟩ : InitialVertex 4) ≠ edgeY5 0 2 (by decide) := by
            revert v hw hvw; decide
          simp only [hvw, ↓reduceIte, eval_X, map_one, div_one, d, piData,
            update_of_ne hne2, update_of_ne hne1, comp_apply]
      · simp only [hw, ↓reduceDIte, ↓reduceIte]
        have hv_cases : v = w3Sub 0 ∨ v = w3Sub 1 ∨ v = w3Sub 2 ∨ v = w3Sub 3 := by
          revert v hw; decide
        rcases hv_cases with rfl | rfl | rfl | rfl
        · have hm : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 0).1) = 0 := by decide
          simp [hm]
        · have hm : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 1).1) = 2 := by decide
          rw [hm, if_neg (by decide), if_neg (by decide), if_pos rfl,
            if_neg (by decide), if_pos rfl, map_neg]
          exact hL2.2
        · have hm : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 2).1) = 3 := by decide
          rw [hm, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl,
            if_neg (by decide), if_neg (by decide), if_pos rfl, map_neg, hA3d, hB3d]
        · have hm : missCoord (Fin.insertNth (1 : Fin 5) true (w3Sub 3).1) = 4 := by decide
          rw [hm, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide),
            if_neg (by decide), if_neg (by decide), if_neg (by decide), map_neg, hA4d, hB4d]
    rw [hf0, hf1] at hc
    have hp0 : (∏ j ∈ Finset.univ.erase (0 : Fin 5), eval d (lowerA4 (polyFn P) j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦ hlowA0 j (Finset.mem_erase.mp hj).1
    have hp1 : (∏ j ∈ (Finset.univ.erase (1 : Fin 5)).erase 0, eval d (lowerA4 (polyFn P) j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj ↦
        hlowA0 j (Finset.mem_erase.mp hj).1
    have hmul : (∏ j ∈ Finset.univ.erase (0 : Fin 5), eval d (lowerA4 (polyFn P) j)) *
        (∏ j ∈ (Finset.univ.erase (1 : Fin 5)).erase 0, eval d (lowerA4 (polyFn P) j)) *
        (eval (prof0 a) (topASub P) * eval (prof1 a c₀) (topBSub P) -
         eval (prof0 a) (topBSub P) * eval (prof1 a c₀) (topASub P)) = 0 := by
      linear_combination hc
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hp0 hp1))
  -- Cleared polynomials for `U₀` and `U₁(c₀)`
  set U0A := clearRatProf 1 num0 den0 (topASub P)
  set U0B := clearRatProf 1 num0 den0 (topBSub P)
  set U1A := fun c₀ : K ↦ clearRatProf 1 (num1 c₀) den1 (topASub P)
  set U1B := fun c₀ : K ↦ clearRatProf 1 (num1 c₀) den1 (topBSub P)
  -- Helper: sweeping `Z₄` (`a₁₂₃ = edgeY5 0 4`) and `Z₃` (`a₁₂₄ = edgeY5 0 3`) on `prof0`
  have hU0_sweep34 (F : MvPolynomial NonTop4 K) (hF2 : ∀ u, F.degreeOf u ≤ 2)
      (hU0F : clearRatProf 2 num0 den0 F = 0)
      (b : InitialData 4 K) (h1 : eval b M1A ≠ 0) (h2 : eval b M2A ≠ 0)
      (h3 : eval b A3 ≠ 0) (h4 : eval b A4 ≠ 0)
      (hW3 : eval b (rename (piBase ∘ lowerInitSub 3) (wronskianSub P (w3Sub 0))) ≠ 0)
      (hW4 : eval b (rename (piBase ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0))) ≠ 0)
      (y₂ y₃ : K) :
      eval (update (update (prof0 b) (w3Sub 2) y₂) (w3Sub 3) y₃) F = 0 := by
    have hF_at (c : InitialData 4 K) (c1 : eval c M1A ≠ 0) (c2 : eval c M2A ≠ 0)
        (c3 : eval c A3 ≠ 0) (c4 : eval c A4 ≠ 0) : eval (prof0 c) F = 0 := by
      have hev := congrArg (MvPolynomial.eval c) hU0F
      rw [map_zero, eval_clearRatProf 2 num0 den0 hF2 c (hden0_ne c c1 c2 c3 c4)] at hev
      exact (mul_eq_zero.mp hev).resolve_left
        (Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero 2 (hden0_ne c c1 c2 c3 c4 v))
    have hsw4 (c : InitialData 4 K) (c1 : eval c M1A ≠ 0) (c2 : eval c M2A ≠ 0)
        (c3 : eval c A3 ≠ 0) (c4 : eval c A4 ≠ 0)
        (cW4 : eval c (rename (piBase ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0))) ≠ 0) (z₃ : K) :
        eval (update (prof0 c) (w3Sub 3) z₃) F = 0 := by
      set e4 : InitialVertex 4 := edgeY5 0 4 (by decide)
      set G4 := M1A * M2A * A3 * A4
      have hG4c : eval c G4 ≠ 0 := by
        dsimp only [G4]; rw [map_mul, map_mul, map_mul]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero c1 c2) c3) c4
      set T : Set K := {t : K | eval (update c e4 t) G4 = 0}ᶜ
      have hTinf : T.Infinite := (finite_bad_line G4 c e4 hG4c).infinite_compl
      have huniq4 : ∀ u : NonTop4, (piBase ∘ lowerInitSub 4) u = e4 ↔ u = w3Sub 0 := by decide
      have he4_eq : (piBase ∘ lowerInitSub 4) (w3Sub 0) = e4 := (huniq4 _).mpr rfl
      have hA4_deg : A4.degreeOf e4 ≤ 1 := by
        rw [← he4_eq]
        exact (degreeOf_rename_le_of_unique_preimage (piBase ∘ lowerInitSub 4) (topASub P) (w3Sub 0)
          (fun x hx ↦ (huniq4 x).mp (hx.trans he4_eq))).trans (hAdeg _)
      have hB4_deg : B4.degreeOf e4 ≤ 1 := by
        rw [← he4_eq]
        exact (degreeOf_rename_le_of_unique_preimage (piBase ∘ lowerInitSub 4) (topBSub P) (w3Sub 0)
          (fun x hx ↦ (huniq4 x).mp (hx.trans he4_eq))).trans (hBdeg _)
      have hW4_eq : pderiv e4 A4 * B4 - A4 * pderiv e4 B4 =
          rename (piBase ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0)) := by
        have hu : ∀ u : NonTop4, (piBase ∘ lowerInitSub 4) u =
            (piBase ∘ lowerInitSub 4) (w3Sub 0) ↔ u = w3Sub 0 :=
          fun u ↦ by rw [he4_eq]; exact huniq4 u
        rw [← he4_eq, pderiv_rename_of_unique_preimage hu,
          pderiv_rename_of_unique_preimage hu, wronskianSub,
          map_sub, map_mul, map_mul]
      have ht_all (t : K) (ht : t ∈ T) :
          eval (update c e4 t) M1A ≠ 0 ∧ eval (update c e4 t) M2A ≠ 0 ∧
          eval (update c e4 t) A3 ≠ 0 ∧ eval (update c e4 t) A4 ≠ 0 := by
        simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, G4] at ht
        rw [map_mul, map_mul, map_mul] at ht
        exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1,
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).2,
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).2,
          (mul_ne_zero_iff.mp ht).2⟩
      have hinj : Set.InjOn (fun t : K ↦ -eval (update c e4 t) B4 / eval (update c e4 t) A4) T :=
        fun t₁ ht₁ t₂ ht₂ heq ↦
          rat_ratio_inj hA4_deg hB4_deg c (hW4_eq.symm ▸ cW4) (ht_all t₁ ht₁).2.2.2
            (ht_all t₂ ht₂).2.2.2 heq
      have hprof (t : K) : prof0 (update c e4 t) =
          update (prof0 c) (w3Sub 3) (-eval (update c e4 t) B4 / eval (update c e4 t) A4) := by
        funext u
        by_cases hu : u = w3Sub 3
        · subst hu; rw [update_self, hprof0_y3]
        · rw [update_of_ne hu]
          by_cases hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4
          · have hne : piBase ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ e4 :=
              (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
                piBase ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ edgeY5 0 4 (by decide)) u hw
            rw [hprof0_lt _ _ hw, hprof0_lt _ _ hw, update_of_ne hne]
          · have hcases : u = w3Sub 0 ∨ u = w3Sub 1 ∨ u = w3Sub 2 :=
              (by decide : ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 →
                u ≠ w3Sub 3 → u = w3Sub 0 ∨ u = w3Sub 1 ∨ u = w3Sub 2) u hw hu
            rcases hcases with rfl | rfl | rfl
            · have hnot (R : MvPolynomial NonTop4 K) : e4 ∉ (rename (piBase ∘ lowerInitSub 1) R).vars := by
                intro hmem; obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
                exact (by decide : ∀ v : NonTop4, piBase (lowerInitSub 1 v) ≠ edgeY5 0 4 (by decide)) v hv
              rw [hprof0_y0, hprof0_y0, eval_update_of_notMem_vars (hnot MB), eval_update_of_notMem_vars (hnot MA)]
            · have hnot (R : MvPolynomial NonTop4 K) : e4 ∉ (rename (piBase ∘ lowerInitSub 2) R).vars := by
                intro hmem; obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
                exact (by decide : ∀ v : NonTop4, piBase (lowerInitSub 2 v) ≠ edgeY5 0 4 (by decide)) v hv
              rw [hprof0_y1, hprof0_y1, eval_update_of_notMem_vars (hnot MB), eval_update_of_notMem_vars (hnot MA)]
            · have hnot (R : MvPolynomial NonTop4 K) : e4 ∉ (rename (piBase ∘ lowerInitSub 3) R).vars := by
                intro hmem; obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
                exact (by decide : ∀ v : NonTop4, piBase (lowerInitSub 3 v) ≠ edgeY5 0 4 (by decide)) v hv
              rw [hprof0_y2, hprof0_y2, eval_update_of_notMem_vars (hnot (topBSub P)), eval_update_of_notMem_vars (hnot (topASub P))]
      have hQ0 : uniSlice (w3Sub 3) (prof0 c) F = 0 := by
        refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
        obtain ⟨t, ht, rfl⟩ := hY
        show (uniSlice (w3Sub 3) _ _).eval _ = 0
        rw [uniSlice_eval, ← hprof]
        have hta := ht_all t ht
        exact hF_at _ hta.1 hta.2.1 hta.2.2.1 hta.2.2.2
      have := congrArg (Polynomial.eval z₃) hQ0
      rwa [Polynomial.eval_zero, uniSlice_eval] at this
    -- Sweep `Z₃` via `e3 := edgeY5 0 3`
    set e3 : InitialVertex 4 := edgeY5 0 3 (by decide)
    set G3 := M1A * M2A * A3 * A4 * rename (piBase ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0))
    have hG3b : eval b G3 ≠ 0 := by
      dsimp only [G3]; rw [map_mul, map_mul, map_mul, map_mul]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4) hW4
    set T : Set K := {t : K | eval (update b e3 t) G3 = 0}ᶜ
    have hTinf : T.Infinite := (finite_bad_line G3 b e3 hG3b).infinite_compl
    have huniq3 : ∀ u : NonTop4, (piBase ∘ lowerInitSub 3) u = e3 ↔ u = w3Sub 0 := by decide
    have he3_eq : (piBase ∘ lowerInitSub 3) (w3Sub 0) = e3 := (huniq3 _).mpr rfl
    have hA3_deg : A3.degreeOf e3 ≤ 1 := by
      rw [← he3_eq]
      exact (degreeOf_rename_le_of_unique_preimage (piBase ∘ lowerInitSub 3) (topASub P) (w3Sub 0)
        (fun x hx ↦ (huniq3 x).mp (hx.trans he3_eq))).trans (hAdeg _)
    have hB3_deg : B3.degreeOf e3 ≤ 1 := by
      rw [← he3_eq]
      exact (degreeOf_rename_le_of_unique_preimage (piBase ∘ lowerInitSub 3) (topBSub P) (w3Sub 0)
        (fun x hx ↦ (huniq3 x).mp (hx.trans he3_eq))).trans (hBdeg _)
    have hW3_eq : pderiv e3 A3 * B3 - A3 * pderiv e3 B3 =
        rename (piBase ∘ lowerInitSub 3) (wronskianSub P (w3Sub 0)) := by
      have hu : ∀ u : NonTop4, (piBase ∘ lowerInitSub 3) u =
          (piBase ∘ lowerInitSub 3) (w3Sub 0) ↔ u = w3Sub 0 :=
        fun u ↦ by rw [he3_eq]; exact huniq3 u
      rw [← he3_eq, pderiv_rename_of_unique_preimage hu,
        pderiv_rename_of_unique_preimage hu, wronskianSub,
        map_sub, map_mul, map_mul]
    have ht_all (t : K) (ht : t ∈ T) :
        eval (update b e3 t) M1A ≠ 0 ∧ eval (update b e3 t) M2A ≠ 0 ∧
        eval (update b e3 t) A3 ≠ 0 ∧ eval (update b e3 t) A4 ≠ 0 ∧
        eval (update b e3 t) (rename (piBase ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0))) ≠ 0 := by
      simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, G3] at ht
      rw [map_mul, map_mul, map_mul, map_mul] at ht
      exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1).1,
        (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1).2,
        (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).2,
        (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).2,
        (mul_ne_zero_iff.mp ht).2⟩
    have hinj : Set.InjOn (fun t : K ↦ -eval (update b e3 t) B3 / eval (update b e3 t) A3) T :=
      fun t₁ ht₁ t₂ ht₂ heq ↦
        rat_ratio_inj hA3_deg hB3_deg b (hW3_eq.symm ▸ hW3) (ht_all t₁ ht₁).2.2.1
          (ht_all t₂ ht₂).2.2.1 heq
    have hprof (t : K) : update (prof0 (update b e3 t)) (w3Sub 3) y₃ =
        update (update (prof0 b) (w3Sub 3) y₃) (w3Sub 2)
          (-eval (update b e3 t) B3 / eval (update b e3 t) A3) := by
      funext u
      by_cases hu3 : u = w3Sub 3
      · subst hu3; rw [update_self, update_of_ne (by decide : w3Sub 3 ≠ w3Sub 2), update_self]
      · by_cases hu2 : u = w3Sub 2
        · subst hu2; rw [update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3), update_self, hprof0_y2]
        · rw [update_of_ne hu3, update_of_ne hu2, update_of_ne hu3]
          by_cases hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4
          · have hne : piBase ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ e3 :=
              (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
                piBase ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ edgeY5 0 3 (by decide)) u hw
            rw [hprof0_lt _ _ hw, hprof0_lt _ _ hw, update_of_ne hne]
          · have hcases : u = w3Sub 0 ∨ u = w3Sub 1 :=
              (by decide : ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 →
                u ≠ w3Sub 2 → u ≠ w3Sub 3 → u = w3Sub 0 ∨ u = w3Sub 1) u hw hu2 hu3
            rcases hcases with rfl | rfl
            · have hnot (R : MvPolynomial NonTop4 K) : e3 ∉ (rename (piBase ∘ lowerInitSub 1) R).vars := by
                intro hmem; obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
                exact (by decide : ∀ v : NonTop4, piBase (lowerInitSub 1 v) ≠ edgeY5 0 3 (by decide)) v hv
              rw [hprof0_y0, hprof0_y0, eval_update_of_notMem_vars (hnot MB), eval_update_of_notMem_vars (hnot MA)]
            · have hnot (R : MvPolynomial NonTop4 K) : e3 ∉ (rename (piBase ∘ lowerInitSub 2) R).vars := by
                intro hmem; obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
                exact (by decide : ∀ v : NonTop4, piBase (lowerInitSub 2 v) ≠ edgeY5 0 3 (by decide)) v hv
              rw [hprof0_y1, hprof0_y1, eval_update_of_notMem_vars (hnot MB), eval_update_of_notMem_vars (hnot MA)]
    have hQ0 : uniSlice (w3Sub 2) (update (prof0 b) (w3Sub 3) y₃) F = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
      obtain ⟨t, ht, rfl⟩ := hY
      show (uniSlice (w3Sub 2) _ _).eval _ = 0
      rw [uniSlice_eval, ← hprof]
      have hta := ht_all t ht
      exact hsw4 _ hta.1 hta.2.1 hta.2.2.1 hta.2.2.2.1 hta.2.2.2.2 y₃
    have := congrArg (Polynomial.eval y₂) hQ0
    rwa [Polynomial.eval_zero, uniSlice_eval, update_comm (by decide : w3Sub 3 ≠ w3Sub 2)] at this
  -- Helper: sweeping `Z₄` (`a₀₂₃ = edgeY5 1 4`) and `Z₃` (`a₀₂₄ = edgeY5 1 3`) on `prof1`
  have hU1_sweep34 (c₀ : K) (F : MvPolynomial NonTop4 K) (hF2 : ∀ u, F.degreeOf u ≤ 2)
      (hU1F : clearRatProf 2 (num1 c₀) den1 F = 0)
      (b : InitialData 4 K) (hαb : eval b αu ≠ 0) (h2 : eval b M2A ≠ 0)
      (h3 : eval b A3 ≠ 0) (h4 : eval b A4 ≠ 0)
      (hW3 : eval b (rename (piBase ∘ lowerInitSub 3) (wronskianSub P (w3Sub 1))) ≠ 0)
      (hW4 : eval b (rename (piBase ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1))) ≠ 0)
      (y₂ y₃ : K) :
      eval (update (update (prof1 b c₀) (w3Sub 2) y₂) (w3Sub 3) y₃) F = 0 := by
    have hF_at (c : InitialData 4 K) (cα : eval c αu ≠ 0) (c2 : eval c M2A ≠ 0)
        (c3 : eval c A3 ≠ 0) (c4 : eval c A4 ≠ 0) : eval (prof1 c c₀) F = 0 := by
      have hev := congrArg (MvPolynomial.eval c) hU1F
      rw [map_zero, eval_clearRatProf 2 (num1 c₀) den1 hF2 c (hden1_ne c cα c2 c3 c4)] at hev
      exact (mul_eq_zero.mp hev).resolve_left
        (Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero 2 (hden1_ne c cα c2 c3 c4 v))
    have hsw4 (c : InitialData 4 K) (cα : eval c αu ≠ 0) (c2 : eval c M2A ≠ 0)
        (c3 : eval c A3 ≠ 0) (c4 : eval c A4 ≠ 0)
        (cW4 : eval c (rename (piBase ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1))) ≠ 0) (z₃ : K) :
        eval (update (prof1 c c₀) (w3Sub 3) z₃) F = 0 := by
      set e4 : InitialVertex 4 := edgeY5 1 4 (by decide)
      set G4 := αu * M2A * A3 * A4
      have hG4c : eval c G4 ≠ 0 := by
        dsimp only [G4]; rw [map_mul, map_mul, map_mul]
        exact mul_ne_zero (mul_ne_zero (mul_ne_zero cα c2) c3) c4
      set T : Set K := {t : K | eval (update c e4 t) G4 = 0}ᶜ
      have hTinf : T.Infinite := (finite_bad_line G4 c e4 hG4c).infinite_compl
      have huniq4 : ∀ u : NonTop4, (piBase ∘ lowerInitSub 4) u = e4 ↔ u = w3Sub 1 := by decide
      have he4_eq : (piBase ∘ lowerInitSub 4) (w3Sub 1) = e4 := (huniq4 _).mpr rfl
      have hA4_deg : A4.degreeOf e4 ≤ 1 := by
        rw [← he4_eq]
        exact (degreeOf_rename_le_of_unique_preimage (piBase ∘ lowerInitSub 4) (topASub P) (w3Sub 1)
          (fun x hx ↦ (huniq4 x).mp (hx.trans he4_eq))).trans (hAdeg _)
      have hB4_deg : B4.degreeOf e4 ≤ 1 := by
        rw [← he4_eq]
        exact (degreeOf_rename_le_of_unique_preimage (piBase ∘ lowerInitSub 4) (topBSub P) (w3Sub 1)
          (fun x hx ↦ (huniq4 x).mp (hx.trans he4_eq))).trans (hBdeg _)
      have hW4_eq : pderiv e4 A4 * B4 - A4 * pderiv e4 B4 =
          rename (piBase ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1)) := by
        have hu : ∀ u : NonTop4, (piBase ∘ lowerInitSub 4) u =
            (piBase ∘ lowerInitSub 4) (w3Sub 1) ↔ u = w3Sub 1 :=
          fun u ↦ by rw [he4_eq]; exact huniq4 u
        rw [← he4_eq, pderiv_rename_of_unique_preimage hu,
          pderiv_rename_of_unique_preimage hu, wronskianSub,
          map_sub, map_mul, map_mul]
      have ht_all (t : K) (ht : t ∈ T) :
          eval (update c e4 t) αu ≠ 0 ∧ eval (update c e4 t) M2A ≠ 0 ∧
          eval (update c e4 t) A3 ≠ 0 ∧ eval (update c e4 t) A4 ≠ 0 := by
        simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, G4] at ht
        rw [map_mul, map_mul, map_mul] at ht
        exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1,
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).2,
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).2,
          (mul_ne_zero_iff.mp ht).2⟩
      have hinj : Set.InjOn (fun t : K ↦ -eval (update c e4 t) B4 / eval (update c e4 t) A4) T :=
        fun t₁ ht₁ t₂ ht₂ heq ↦
          rat_ratio_inj hA4_deg hB4_deg c (hW4_eq.symm ▸ cW4) (ht_all t₁ ht₁).2.2.2
            (ht_all t₂ ht₂).2.2.2 heq
      have hprof (t : K) : prof1 (update c e4 t) c₀ =
          update (prof1 c c₀) (w3Sub 3) (-eval (update c e4 t) B4 / eval (update c e4 t) A4) := by
        funext u
        by_cases hu : u = w3Sub 3
        · subst hu
          simp [prof1, num1, den1,
            (by decide : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 3).1) < 4),
            if_neg (by decide : w3Sub 3 ≠ w3Sub 0), if_neg (by decide : w3Sub 3 ≠ w3Sub 1),
            if_neg (by decide : w3Sub 3 ≠ w3Sub 2)]
        · rw [update_of_ne hu]
          dsimp only [prof1, num1, den1]
          by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4
          · simp only [hw, ↓reduceDIte, ↓reduceIte]
            by_cases hvw : u = w2Sub 2 3 (by decide)
            · subst hvw
              have hne_u : e4 ∉ αu.vars ∧ e4 ∉ βu.vars :=
                ⟨fun h' ↦ absurd (hαu_sub h') (by decide), fun h' ↦ absurd (hβu_sub h') (by decide)⟩
              simp [eval_update_of_notMem_vars hne_u.1, eval_update_of_notMem_vars hne_u.2]
            · have hne : piBase ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ edgeY5 1 4 (by decide) := by
                revert u hw; decide
              simp [hvw, e4, update_of_ne hne]
          · simp only [hw, ↓reduceDIte, ↓reduceIte]
            have hcases : u = w3Sub 0 ∨ u = w3Sub 1 ∨ u = w3Sub 2 := by revert u hw hu; decide
            rcases hcases with rfl | rfl | rfl
            · simp
            · simp only [if_neg (by decide : w3Sub 1 ≠ w3Sub 0), ↓reduceIte, map_neg]
              have hnot (R : MvPolynomial NonTop4 K) : e4 ∉ (rename (piBase ∘ lowerInitSub 2) R).vars := by
                intro hmem; obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
                exact (by decide : ∀ v : NonTop4, piBase (lowerInitSub 2 v) ≠ edgeY5 1 4 (by decide)) v hv
              rw [eval_update_of_notMem_vars (hnot MB), eval_update_of_notMem_vars (hnot MA)]
            · simp only [if_neg (by decide : w3Sub 2 ≠ w3Sub 0), if_neg (by decide : w3Sub 2 ≠ w3Sub 1),
                ↓reduceIte, map_neg]
              have hnot (R : MvPolynomial NonTop4 K) : e4 ∉ (rename (piBase ∘ lowerInitSub 3) R).vars := by
                intro hmem; obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
                exact (by decide : ∀ v : NonTop4, piBase (lowerInitSub 3 v) ≠ edgeY5 1 4 (by decide)) v hv
              rw [eval_update_of_notMem_vars (hnot (topBSub P)), eval_update_of_notMem_vars (hnot (topASub P))]
      have hQ0 : uniSlice (w3Sub 3) (prof1 c c₀) F = 0 := by
        refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
        obtain ⟨t, ht, rfl⟩ := hY
        show (uniSlice (w3Sub 3) _ _).eval _ = 0
        rw [uniSlice_eval, ← hprof]
        have hta := ht_all t ht
        exact hF_at _ hta.1 hta.2.1 hta.2.2.1 hta.2.2.2
      have := congrArg (Polynomial.eval z₃) hQ0
      rwa [Polynomial.eval_zero, uniSlice_eval] at this
    -- Sweep `Z₃` via `e3 := edgeY5 1 3`
    set e3 : InitialVertex 4 := edgeY5 1 3 (by decide)
    set G3 := αu * M2A * A3 * A4 * rename (piBase ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1))
    have hG3b : eval b G3 ≠ 0 := by
      dsimp only [G3]; rw [map_mul, map_mul, map_mul, map_mul]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hαb h2) h3) h4) hW4
    set T : Set K := {t : K | eval (update b e3 t) G3 = 0}ᶜ
    have hTinf : T.Infinite := (finite_bad_line G3 b e3 hG3b).infinite_compl
    have huniq3 : ∀ u : NonTop4, (piBase ∘ lowerInitSub 3) u = e3 ↔ u = w3Sub 1 := by decide
    have he3_eq : (piBase ∘ lowerInitSub 3) (w3Sub 1) = e3 := (huniq3 _).mpr rfl
    have hA3_deg : A3.degreeOf e3 ≤ 1 := by
      rw [← he3_eq]
      exact (degreeOf_rename_le_of_unique_preimage (piBase ∘ lowerInitSub 3) (topASub P) (w3Sub 1)
        (fun x hx ↦ (huniq3 x).mp (hx.trans he3_eq))).trans (hAdeg _)
    have hB3_deg : B3.degreeOf e3 ≤ 1 := by
      rw [← he3_eq]
      exact (degreeOf_rename_le_of_unique_preimage (piBase ∘ lowerInitSub 3) (topBSub P) (w3Sub 1)
        (fun x hx ↦ (huniq3 x).mp (hx.trans he3_eq))).trans (hBdeg _)
    have hW3_eq : pderiv e3 A3 * B3 - A3 * pderiv e3 B3 =
        rename (piBase ∘ lowerInitSub 3) (wronskianSub P (w3Sub 1)) := by
      have hu : ∀ u : NonTop4, (piBase ∘ lowerInitSub 3) u =
          (piBase ∘ lowerInitSub 3) (w3Sub 1) ↔ u = w3Sub 1 :=
        fun u ↦ by rw [he3_eq]; exact huniq3 u
      rw [← he3_eq, pderiv_rename_of_unique_preimage hu,
        pderiv_rename_of_unique_preimage hu, wronskianSub,
        map_sub, map_mul, map_mul]
    have ht_all (t : K) (ht : t ∈ T) :
        eval (update b e3 t) αu ≠ 0 ∧ eval (update b e3 t) M2A ≠ 0 ∧
        eval (update b e3 t) A3 ≠ 0 ∧ eval (update b e3 t) A4 ≠ 0 ∧
        eval (update b e3 t) (rename (piBase ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1))) ≠ 0 := by
      simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, G3] at ht
      rw [map_mul, map_mul, map_mul, map_mul] at ht
      exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1).1,
        (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1).2,
        (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).2,
        (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).2,
        (mul_ne_zero_iff.mp ht).2⟩
    have hinj : Set.InjOn (fun t : K ↦ -eval (update b e3 t) B3 / eval (update b e3 t) A3) T :=
      fun t₁ ht₁ t₂ ht₂ heq ↦
        rat_ratio_inj hA3_deg hB3_deg b (hW3_eq.symm ▸ hW3) (ht_all t₁ ht₁).2.2.1
          (ht_all t₂ ht₂).2.2.1 heq
    have hprof (t : K) : update (prof1 (update b e3 t) c₀) (w3Sub 3) y₃ =
        update (update (prof1 b c₀) (w3Sub 3) y₃) (w3Sub 2)
          (-eval (update b e3 t) B3 / eval (update b e3 t) A3) := by
      funext u
      by_cases hu3 : u = w3Sub 3
      · subst hu3; simp [update_of_ne (by decide : w3Sub 3 ≠ w3Sub 2)]
      · by_cases hu2 : u = w3Sub 2
        · subst hu2
          simp [prof1, num1, den1, update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3),
            (by decide : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 2).1) < 4),
            if_neg (by decide : w3Sub 2 ≠ w3Sub 0), if_neg (by decide : w3Sub 2 ≠ w3Sub 1)]
        · rw [update_of_ne hu3, update_of_ne hu2, update_of_ne hu3]
          dsimp only [prof1, num1, den1]
          by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4
          · simp only [hw, ↓reduceDIte, ↓reduceIte]
            by_cases hvw : u = w2Sub 2 3 (by decide)
            · subst hvw
              have hne_u : e3 ∉ αu.vars ∧ e3 ∉ βu.vars :=
                ⟨fun h' ↦ absurd (hαu_sub h') (by decide), fun h' ↦ absurd (hβu_sub h') (by decide)⟩
              simp [eval_update_of_notMem_vars hne_u.1, eval_update_of_notMem_vars hne_u.2]
            · have hne : piBase ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ edgeY5 1 3 (by decide) := by
                revert u hw; decide
              simp [hvw, e3, update_of_ne hne]
          · simp only [hw, ↓reduceDIte, ↓reduceIte]
            have hcases : u = w3Sub 0 ∨ u = w3Sub 1 := by revert u hw hu2 hu3; decide
            rcases hcases with rfl | rfl
            · simp
            · simp only [if_neg (by decide : w3Sub 1 ≠ w3Sub 0), ↓reduceIte, map_neg]
              have hnot (R : MvPolynomial NonTop4 K) : e3 ∉ (rename (piBase ∘ lowerInitSub 2) R).vars := by
                intro hmem; obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
                exact (by decide : ∀ v : NonTop4, piBase (lowerInitSub 2 v) ≠ edgeY5 1 3 (by decide)) v hv
              rw [eval_update_of_notMem_vars (hnot MB), eval_update_of_notMem_vars (hnot MA)]
    have hQ0 : uniSlice (w3Sub 2) (update (prof1 b c₀) (w3Sub 3) y₃) F = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
      obtain ⟨t, ht, rfl⟩ := hY
      show (uniSlice (w3Sub 2) _ _).eval _ = 0
      rw [uniSlice_eval, ← hprof]
      have hta := ht_all t ht
      exact hsw4 _ hta.1 hta.2.1 hta.2.2.1 hta.2.2.2.1 hta.2.2.2.2 y₃
    have := congrArg (Polynomial.eval y₂) hQ0
    rwa [Polynomial.eval_zero, uniSlice_eval, update_comm (by decide : w3Sub 3 ≠ w3Sub 2)] at this
  -- Contradiction from `clearDeg2Slot'' inclPiU1 (w2Sub 2 3) αu βu W = 0` for any nonzero `W` of deg `≤ 2`
  have hfalse_of_clearDeg2_U1 (W : MvPolynomial NonTop4 K) (hW_ne : W ≠ 0)
      (hW2 : W.degreeOf (w2Sub 2 3 (by decide)) ≤ 2)
      (hcl : clearDeg2Slot'' inclPiU1 (w2Sub 2 3 (by decide)) αu βu W = 0) : False := by
    obtain ⟨g, hg⟩ := CubeType.exists_eval_ne_zero_iff.mpr hW_ne
    set q : Polynomial K := uniSlice (w2Sub 2 3 (by decide)) g W
    have hq_ne : q ≠ 0 := by
      intro h0
      have := congrArg (Polynomial.eval (g (w2Sub 2 3 (by decide)))) h0
      rw [Polynomial.eval_zero, uniSlice_eval, update_eq_self] at this
      exact hg this
    set Qprod : MvPolynomial NonTop4 K := α₂₃ * ∏ r ∈ q.roots.toFinset, (β₂₃ + C r * α₂₃)
    have hQprod_ne : Qprod ≠ 0 :=
      mul_ne_zero hα₂₃ (Finset.prod_ne_zero_iff.mpr fun r _ ↦
        add_C_mul_ne_zero_of_nonconst'' hcop₂₃ hnc₂₃ r)
    obtain ⟨p, hp⟩ := CubeType.exists_eval_ne_zero_iff.mpr hQprod_ne
    dsimp only [Qprod] at hp
    rw [map_mul, map_prod] at hp
    have hαp : eval p α₂₃ ≠ 0 := (mul_ne_zero_iff.mp hp).1
    have hnotroot : ∀ r ∈ q.roots.toFinset, eval p β₂₃ + r * eval p α₂₃ ≠ 0 := by
      intro r hr
      have h1 := Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hp).2 r hr
      simpa [map_add, map_mul, eval_C] using h1
    let a : InitialData 4 K := fun w ↦
      if w = w1Init 3 then p (w1Sub 2)
      else if hmem : ∃ u : NonTop4, inclPiU1 u = w then g (Classical.choose hmem)
      else 0
    have ha_u (F : MvPolynomial NonTop4 K) (hF : F.vars ⊆ ({w1Sub 2} : Finset NonTop4)) :
        eval a (rename (piBase ∘ lowerInitSub 1) F) = eval p F := by
      rw [eval_rename]
      refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      have hu2 : u = w1Sub 2 := Finset.mem_singleton.mp (hF hu)
      subst hu2
      have h1' : piBase (lowerInitSub 1 (w1Sub 2)) = w1Init 3 := by decide
      simp only [comp_apply, a, h1', ↓reduceIte]
    have ha_α : eval a αu = eval p α₂₃ := ha_u α₂₃ hα₂₃_sub
    have ha_β : eval a βu = eval p β₂₃ := ha_u β₂₃ hβ₂₃_sub
    have ha_incl (u : NonTop4) : a (inclPiU1 u) = g u := by
      have hex : ∃ v : NonTop4, inclPiU1 v = inclPiU1 u := ⟨u, rfl⟩
      simp only [a, inclPiU1_ne_u u, ite_false, dite_eq_left hex]
      rw [inclPiU1_injective (Classical.choose_spec hex)]
    have hev0 := congrArg (MvPolynomial.eval a) hcl
    rw [map_zero, eval_clearDeg2Slot'' inclPiU1 (w2Sub 2 3 (by decide)) αu βu hW2 a (ha_α ▸ hαp),
      ha_α, ha_β] at hev0
    have hW0 := (mul_eq_zero.mp hev0).resolve_left (pow_ne_zero 2 hαp)
    have hprof_eq : update (a ∘ inclPiU1) (w2Sub 2 3 (by decide)) (-eval p β₂₃ / eval p α₂₃) =
        update g (w2Sub 2 3 (by decide)) (-eval p β₂₃ / eval p α₂₃) := by
      funext u
      by_cases hu : u = w2Sub 2 3 (by decide)
      · subst hu; simp
      · simp [update_of_ne hu, ha_incl u]
    rw [hprof_eq] at hW0
    have hroot : (-eval p β₂₃ / eval p α₂₃) ∈ q.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot, uniSlice_eval]
      exact hW0
    apply hnotroot _ hroot
    field_simp [hαp]; ring
  -- **Fact 1 (`U₁` nondegeneracy):** `∃ c₀, U1A c₀ ≠ 0 ∨ U1B c₀ ≠ 0`
  have hU1_nondeg : ∃ c₀ : K, U1A c₀ ≠ 0 ∨ U1B c₀ ≠ 0 := by
    by_contra hdeg
    push Not at hdeg
    set W1 := wronskianSub P (w3Sub 1)
    have hW1_no_y1 : w3Sub 1 ∉ W1.vars := not_mem_vars_wronskianSub'' P (w3Sub 1) hMA_P
    have hU1_W1 (c₀ : K) : clearRatProf 2 (num1 c₀) den1 W1 = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hαu_ne hM2A_ne) hA3_ne) hA4_ne) fun a ha ↦ ?_
      rw [map_mul, map_mul, map_mul] at ha
      have hαa := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1
      have h2a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).2
      have h3a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
      have h4a := (mul_ne_zero_iff.mp ha).2
      have hA0 : eval (prof1 a c₀) (topASub P) = 0 := by
        have hev := congrArg (MvPolynomial.eval a) (hdeg c₀).1
        rw [map_zero, eval_clearRatProf 1 (num1 c₀) den1 hAdeg a (hden1_ne a hαa h2a h3a h4a)] at hev
        exact (mul_eq_zero.mp hev).resolve_left
          (Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero 1 (hden1_ne a hαa h2a h3a h4a v))
      have hB0 : eval (prof1 a c₀) (topBSub P) = 0 := by
        have hev := congrArg (MvPolynomial.eval a) (hdeg c₀).2
        rw [map_zero, eval_clearRatProf 1 (num1 c₀) den1 hBdeg a (hden1_ne a hαa h2a h3a h4a)] at hev
        exact (mul_eq_zero.mp hev).resolve_left
          (Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero 1 (hden1_ne a hαa h2a h3a h4a v))
      rw [eval_clearRatProf 2 (num1 c₀) den1 (wronskianSub_degreeOf_le_two'' hMA_P (w3Sub 1)) a
        (hden1_ne a hαa h2a h3a h4a)]
      have hW0 : eval (prof1 a c₀) W1 = 0 := by
        dsimp only [W1]; rw [wronskianSub, map_sub, map_mul, map_mul, hA0, hB0]; ring
      rw [hW0, mul_zero]
    have hcl : clearDeg2Slot'' inclPiU1 (w2Sub 2 3 (by decide)) αu βu W1 = 0 := by
      set G := αu * M2A * A3 * A4 *
        rename (piBase ∘ lowerInitSub 3) (wronskianSub P (w3Sub 1)) *
        rename (piBase ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1))
      have hG_ne : G ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hαu_ne hM2A_ne) hA3_ne)
          hA4_ne) (hW_L3 (w3Sub 1))) (hW_L4 (w3Sub 1))
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_ne fun a ha ↦ ?_
      dsimp only [G] at ha
      rw [map_mul, map_mul, map_mul, map_mul, map_mul] at ha
      have hαa := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
        (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1).1).1
      have h2a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
        (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1).1).2
      have h3a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
        (mul_ne_zero_iff.mp ha).1).1).1).2
      have h4a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).2
      have hW3a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
      have hW4a := (mul_ne_zero_iff.mp ha).2
      rw [eval_clearDeg2Slot'' inclPiU1 (w2Sub 2 3 (by decide)) αu βu
        (wronskianSub_degreeOf_le_two'' hMA_P _ _) a hαa]
      have hsw := hU1_sweep34 (a (inclPiU1 (w3Sub 0))) W1
        (wronskianSub_degreeOf_le_two'' hMA_P (w3Sub 1)) (hU1_W1 _) a hαa h2a h3a h4a hW3a hW4a
        (a (inclPiU1 (w3Sub 2))) (a (inclPiU1 (w3Sub 3)))
      have heq : eval (update (a ∘ inclPiU1) (w2Sub 2 3 (by decide)) (-eval a βu / eval a αu)) W1 =
          eval (update (update (prof1 a (a (inclPiU1 (w3Sub 0)))) (w3Sub 2) (a (inclPiU1 (w3Sub 2))))
            (w3Sub 3) (a (inclPiU1 (w3Sub 3)))) W1 := by
        refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
        have hu1 : u ≠ w3Sub 1 := fun heq ↦ hW1_no_y1 (heq ▸ hu)
        by_cases hu3 : u = w3Sub 3
        · subst hu3; simp [update_of_ne (by decide : w3Sub 3 ≠ w2Sub 2 3 (by decide))]
        · by_cases hu2 : u = w3Sub 2
          · subst hu2
            simp [update_of_ne (by decide : w3Sub 2 ≠ w2Sub 2 3 (by decide)),
              update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3)]
          · by_cases hu0 : u = w3Sub 0
            · subst hu0
              simp [prof1, num1, den1, update_of_ne (by decide : w3Sub 0 ≠ w2Sub 2 3 (by decide)),
                update_of_ne (by decide : w3Sub 0 ≠ w3Sub 3),
                update_of_ne (by decide : w3Sub 0 ≠ w3Sub 2),
                (by decide : ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true (w3Sub 0).1) < 4)]
            · rw [update_of_ne hu3, update_of_ne hu2]
              have hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 :=
                weight_insertNth1_lt_of_ne_w3 u hu0 hu1 hu2 hu3
              by_cases huw : u = w2Sub 2 3 (by decide)
              · subst huw; rw [update_self, hprof1_w23]
              · rw [update_of_ne huw, comp_apply, inclPiU1_eq_of_lt u hlt, hprof1_lt _ _ _ hlt huw]
      rw [heq, hsw, mul_zero]
    exact hfalse_of_clearDeg2_U1 W1 (wronskianSub_ne_zero h.irreducible h.fullSupport hMA_P _)
      (wronskianSub_degreeOf_le_two'' hMA_P _ _) hcl
  -- **Branch 1A vs Branch 1B**
  by_cases hU0_deg : U0A = 0 ∧ U0B = 0
  · -- **Branch 1A (`U₀` identically degenerate):** `U0W_y1 = 0`, sweep `Z₄, Z₃` then `Z₁` via `e₁`
    set W1 := wronskianSub P (w3Sub 1)
    have hW1_no_y1 : w3Sub 1 ∉ W1.vars := not_mem_vars_wronskianSub'' P (w3Sub 1) hMA_P
    have hU0_W1 : clearRatProf 2 num0 den0 W1 = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hM1A_ne hM2A_ne) hA3_ne) hA4_ne) fun a ha ↦ ?_
      rw [map_mul, map_mul, map_mul] at ha
      have h1a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1
      have h2a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).2
      have h3a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
      have h4a := (mul_ne_zero_iff.mp ha).2
      have hA0 : eval (prof0 a) (topASub P) = 0 := by
        have hev := congrArg (MvPolynomial.eval a) hU0_deg.1
        rw [map_zero, eval_clearRatProf 1 num0 den0 hAdeg a (hden0_ne a h1a h2a h3a h4a)] at hev
        exact (mul_eq_zero.mp hev).resolve_left
          (Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero 1 (hden0_ne a h1a h2a h3a h4a v))
      have hB0 : eval (prof0 a) (topBSub P) = 0 := by
        have hev := congrArg (MvPolynomial.eval a) hU0_deg.2
        rw [map_zero, eval_clearRatProf 1 num0 den0 hBdeg a (hden0_ne a h1a h2a h3a h4a)] at hev
        exact (mul_eq_zero.mp hev).resolve_left
          (Finset.prod_ne_zero_iff.mpr fun v _ ↦ pow_ne_zero 1 (hden0_ne a h1a h2a h3a h4a v))
      rw [eval_clearRatProf 2 num0 den0 (wronskianSub_degreeOf_le_two'' hMA_P (w3Sub 1)) a
        (hden0_ne a h1a h2a h3a h4a)]
      have hW0 : eval (prof0 a) W1 = 0 := by
        dsimp only [W1]; rw [wronskianSub, map_sub, map_mul, map_mul, hA0, hB0]; ring
      rw [hW0, mul_zero]
    set e1 : InitialVertex 4 := (piBase ∘ lowerInitSub 1) s
    have huniq1 : ∀ u : NonTop4, (piBase ∘ lowerInitSub 1) u = e1 ↔ u = s :=
      (by decide : ∀ s' ∈ ({bSub, w1Sub 1, w2Sub 1 2 (by decide), w2Sub 1 3 (by decide),
        w2Sub 2 3 (by decide)} : Finset NonTop4),
        ∀ u : NonTop4, (piBase ∘ lowerInitSub 1) u = (piBase ∘ lowerInitSub 1) s' ↔ u = s') s hs
    have he1_not_U0 : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
        piBase ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ e1 :=
      (by decide : ∀ s' ∈ ({bSub, w1Sub 1, w2Sub 1 2 (by decide), w2Sub 1 3 (by decide),
        w2Sub 2 3 (by decide)} : Finset NonTop4),
        ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
          piBase ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ (piBase ∘ lowerInitSub 1) s') s hs
    have hs_ne_u2 : s ≠ w1Sub 2 :=
      (by decide : ∀ s' ∈ ({bSub, w1Sub 1, w2Sub 1 2 (by decide), w2Sub 1 3 (by decide),
        w2Sub 2 3 (by decide)} : Finset NonTop4), s' ≠ w1Sub 2) s hs
    have hM1A_deg : M1A.degreeOf e1 ≤ 1 :=
      (degreeOf_rename_le_of_unique_preimage (piBase ∘ lowerInitSub 1) MA s
        (fun x hx ↦ (huniq1 x).mp hx)).trans (hM_deg s hs_ne_u2).1
    have hM1B_deg : M1B.degreeOf e1 ≤ 1 :=
      (degreeOf_rename_le_of_unique_preimage (piBase ∘ lowerInitSub 1) MB s
        (fun x hx ↦ (huniq1 x).mp hx)).trans (hM_deg s hs_ne_u2).2
    have hWM1_eq : pderiv e1 M1A * M1B - M1A * pderiv e1 M1B =
        rename (piBase ∘ lowerInitSub 1) (pderiv s MA * MB - MA * pderiv s MB) := by
      rw [pderiv_rename_of_unique_preimage huniq1, pderiv_rename_of_unique_preimage huniq1,
        map_sub, map_mul, map_mul]
    have hren0 : rename inclPiU0 W1 = 0 := by
      set G := M1A * M2A * A3 * A4 *
        rename (piBase ∘ lowerInitSub 3) (wronskianSub P (w3Sub 0)) *
        rename (piBase ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0)) *
        rename (piBase ∘ lowerInitSub 1) (pderiv s MA * MB - MA * pderiv s MB)
      have hG_ne : G ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero hM1A_ne hM2A_ne) hA3_ne) hA4_ne) (hW_L3 (w3Sub 0)))
          (hW_L4 (w3Sub 0))) hWM1_ne
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_ne fun a ha ↦ ?_
      dsimp only [G] at ha
      rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at ha
      have hWM1a := (mul_ne_zero_iff.mp ha).2
      have ha1 := (mul_ne_zero_iff.mp ha).1
      set Gsw := M1A * M2A * A3 * A4 *
        rename (piBase ∘ lowerInitSub 3) (wronskianSub P (w3Sub 0)) *
        rename (piBase ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0))
      have hGsw_a : eval a Gsw ≠ 0 := by
        dsimp only [Gsw]; rw [map_mul, map_mul, map_mul, map_mul, map_mul]; exact ha1
      set T : Set K := {t : K | eval (update a e1 t) Gsw = 0}ᶜ
      have hTinf : T.Infinite := (finite_bad_line Gsw a e1 hGsw_a).infinite_compl
      have ht_all (t : K) (ht : t ∈ T) :
          eval (update a e1 t) M1A ≠ 0 ∧ eval (update a e1 t) M2A ≠ 0 ∧
          eval (update a e1 t) A3 ≠ 0 ∧ eval (update a e1 t) A4 ≠ 0 ∧
          eval (update a e1 t) (rename (piBase ∘ lowerInitSub 3) (wronskianSub P (w3Sub 0))) ≠ 0 ∧
          eval (update a e1 t) (rename (piBase ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0))) ≠ 0 := by
        simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, Gsw] at ht
        rw [map_mul, map_mul, map_mul, map_mul, map_mul] at ht
        exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1).1).1,
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1).1).2,
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
          (mul_ne_zero_iff.mp ht).1).1).1).2,
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).2,
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).2,
          (mul_ne_zero_iff.mp ht).2⟩
      have hinj : Set.InjOn (fun t : K ↦ -eval (update a e1 t) M1B / eval (update a e1 t) M1A) T :=
        fun t₁ ht₁ t₂ ht₂ heq ↦
          rat_ratio_inj hM1A_deg hM1B_deg a (hWM1_eq.symm ▸ hWM1a) (ht_all t₁ ht₁).1
            (ht_all t₂ ht₂).1 heq
      set y₂ := a (inclPiU0 (w3Sub 2))
      set y₃ := a (inclPiU0 (w3Sub 3))
      have hQ0 : uniSlice (w3Sub 0) (update (update (prof0 a) (w3Sub 2) y₂) (w3Sub 3) y₃) W1 = 0 := by
        refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
        obtain ⟨t, ht, rfl⟩ := hY
        show (uniSlice (w3Sub 0) _ _).eval _ = 0
        rw [uniSlice_eval]
        have hta := ht_all t ht
        have hsw := hU0_sweep34 W1 (wronskianSub_degreeOf_le_two'' hMA_P (w3Sub 1)) hU0_W1
          (update a e1 t) hta.1 hta.2.1 hta.2.2.1 hta.2.2.2.1 hta.2.2.2.2.1 hta.2.2.2.2.2 y₂ y₃
        rw [← hsw]
        refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
        have hu1 : u ≠ w3Sub 1 := fun heq ↦ hW1_no_y1 (heq ▸ hu)
        by_cases hu3 : u = w3Sub 3
        · subst hu3; simp [update_of_ne (by decide : w3Sub 3 ≠ w3Sub 0)]
        · by_cases hu2 : u = w3Sub 2
          · subst hu2
            simp [update_of_ne (by decide : w3Sub 2 ≠ w3Sub 0),
              update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3)]
          · by_cases hu0 : u = w3Sub 0
            · subst hu0
              rw [update_self, update_of_ne (by decide : w3Sub 0 ≠ w3Sub 3),
                update_of_ne (by decide : w3Sub 0 ≠ w3Sub 2), hprof0_y0]
            · simp only [update_of_ne hu0, update_of_ne hu3, update_of_ne hu2]
              have hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 :=
                weight_insertNth0_lt_of_ne_w3 u hu0 hu1 hu2 hu3
              rw [hprof0_lt _ _ hlt, hprof0_lt _ _ hlt, update_of_ne (he1_not_U0 u hlt)]
      have hev0 := congrArg (Polynomial.eval (a (inclPiU0 (w3Sub 0)))) hQ0
      rw [Polynomial.eval_zero, uniSlice_eval] at hev0
      rw [eval_rename, ← hev0]
      refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
      have hu1 : u ≠ w3Sub 1 := fun heq ↦ hW1_no_y1 (heq ▸ hu)
      by_cases hu0 : u = w3Sub 0
      · subst hu0; simp
      · by_cases hu3 : u = w3Sub 3
        · subst hu3; simp [update_of_ne (by decide : w3Sub 3 ≠ w3Sub 0), y₃]
        · by_cases hu2 : u = w3Sub 2
          · subst hu2
            simp [update_of_ne (by decide : w3Sub 2 ≠ w3Sub 0),
              update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3), y₂]
          · rw [update_of_ne hu0, update_of_ne hu3, update_of_ne hu2]
            have hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 :=
              weight_insertNth0_lt_of_ne_w3 u hu0 hu1 hu2 hu3
            rw [comp_apply, inclPiU0_eq_of_lt u hlt, hprof0_lt _ _ hlt]
    exact wronskianSub_ne_zero h.irreducible h.fullSupport hMA_P (w3Sub 1)
      ((map_eq_zero_iff _ (rename_injective _ inclPiU0_injective)).mp hren0)
  · -- **Branch 1B (`U0A ≠ 0 ∨ U0B ≠ 0`):** split into shared `{b, w₂₃}` vs private `{u₁, w₁₂, w₁₃}`
    have hU0_ne : U0A ≠ 0 ∨ U0B ≠ 0 := not_and_or.mp hU0_deg
    have hs_split : (s = bSub ∨ s = w2Sub 2 3 (by decide)) ∨
        (s = w1Sub 1 ∨ s = w2Sub 1 2 (by decide) ∨ s = w2Sub 1 3 (by decide)) :=
      (by decide : ∀ s' ∈ ({bSub, w1Sub 1, w2Sub 1 2 (by decide), w2Sub 1 3 (by decide),
        w2Sub 2 3 (by decide)} : Finset NonTop4),
        (s' = bSub ∨ s' = w2Sub 2 3 (by decide)) ∨
          (s' = w1Sub 1 ∨ s' = w2Sub 1 2 (by decide) ∨ s' = w2Sub 1 3 (by decide))) s hs
    rcases hs_split with hs_shared | hs_priv
    · -- **Subcase 1B-shared (`s ∈ {b, w₂₃}`):** `W_{y₀}(P)(U₁) = 0`, sweep `Z₄, Z₃, Z₂` (`e₂`) + `w₂₃ = μ(u)`
      set W0 := wronskianSub P (w3Sub 0)
      have hW0_no_y0 : w3Sub 0 ∉ W0.vars := not_mem_vars_wronskianSub'' P (w3Sub 0) hMA_P
      -- Show `clearRatProf 2 (num1 0) den1 W0 = 0`
      have hU1_W0 : clearRatProf 2 (num1 0) den1 W0 = 0 := by
        set G0 := if U0A ≠ 0 then U0A else U0B
        have hG0_ne : G0 ≠ 0 := by
          dsimp only [G0]; rcases hU0_ne with hA | hB
          · simp [hA]
          · split_ifs with hA <;> assumption
        set Q034 : MvPolynomial (InitialVertex 4) K := αu * X (edgeY5 1 2 (by decide)) + βu
        have hQ034_ne : Q034 ≠ 0 := by
          intro h0
          have hpd := congrArg (pderiv (edgeY5 1 2 (by decide))) h0
          rw [map_zero, map_add, Derivation.leibniz, pderiv_X_self,
            pderiv_eq_zero_of_notMem_vars (fun h' ↦ absurd (hαu_sub h') (by decide)),
            pderiv_eq_zero_of_notMem_vars (fun h' ↦ absurd (hβu_sub h') (by decide))] at hpd
          simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hpd
          exact hαu_ne hpd
        set Gopen := G0 * αu * Q034 * M1A * M2A * A3 * A4
        have hGopen_ne : Gopen ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
            (mul_ne_zero hG0_ne hαu_ne) hQ034_ne) hM1A_ne) hM2A_ne) hA3_ne) hA4_ne
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGopen_ne fun a ha ↦ ?_
        dsimp only [Gopen] at ha
        rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul] at ha
        have hG0a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1).1).1).1
        have hαa := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1).1).1).2
        have hQa : eval a αu * a (edgeY5 1 2 (by decide)) + eval a βu ≠ 0 := by
          have := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1).1).2
          simpa [Q034] using this
        have h1a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
          (mul_ne_zero_iff.mp ha).1).1).1).2
        have h2a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).2
        have h3a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
        have h4a := (mul_ne_zero_iff.mp ha).2
        have hU0_pt : eval (prof0 a) (topASub P) ≠ 0 ∨ eval (prof0 a) (topBSub P) ≠ 0 := by
          dsimp only [G0] at hG0a
          split_ifs at hG0a with hA
          · rw [eval_clearRatProf 1 num0 den0 hAdeg a (hden0_ne a h1a h2a h3a h4a)] at hG0a
            exact Or.inl (right_ne_zero_of_mul hG0a)
          · rw [eval_clearRatProf 1 num0 den0 hBdeg a (hden0_ne a h1a h2a h3a h4a)] at hG0a
            exact Or.inr (right_ne_zero_of_mul hG0a)
        have hc0 := hpi_cross a 0 hαa hQa h1a h2a h3a h4a
        have hc1 := hpi_cross a 1 hαa hQa h1a h2a h3a h4a
        have hp1_upd (c : K) : prof1 a c = update (prof1 a 0) (w3Sub 0) c := by
          funext u
          by_cases hu : u = w3Sub 0
          · subst hu; rw [update_self, hprof1_y0]
          · rw [update_of_ne hu]
            by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4
            · by_cases huw : u = w2Sub 2 3 (by decide)
              · subst huw; rw [hprof1_w23, hprof1_w23]
              · rw [hprof1_lt _ _ _ hw huw, hprof1_lt _ _ _ hw huw]
            · have hcases : u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3 :=
                (by decide : ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 →
                  u ≠ w3Sub 0 → u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3) u hw hu
              rcases hcases with rfl | rfl | rfl
              · rw [hprof1_y1, hprof1_y1]
              · rw [hprof1_y2, hprof1_y2]
              · rw [hprof1_y3, hprof1_y3]
        rw [hp1_upd 0] at hc0
        rw [hp1_upd 1] at hc1
        have hW0_pt : eval (prof1 a 0) W0 = 0 := by
          dsimp only [W0]
          rw [eval_wronskianSub_two_point hMA_P (w3Sub 0) (prof1 a 0)]
          rcases hU0_pt with hA0 | hB0
          · refine (mul_eq_zero.mp (?_ : eval (prof0 a) (topASub P) * _ = 0)).resolve_left hA0
            linear_combination eval (update (prof1 a 0) (w3Sub 0) 1) (topASub P) * hc0 -
              eval (update (prof1 a 0) (w3Sub 0) 0) (topASub P) * hc1
          · refine (mul_eq_zero.mp (?_ : eval (prof0 a) (topBSub P) * _ = 0)).resolve_left hB0
            linear_combination eval (update (prof1 a 0) (w3Sub 0) 1) (topBSub P) * hc0 -
              eval (update (prof1 a 0) (w3Sub 0) 0) (topBSub P) * hc1
        rw [eval_clearRatProf 2 (num1 0) den1 (wronskianSub_degreeOf_le_two'' hMA_P (w3Sub 0)) a
          (hden1_ne a hαa h2a h3a h4a), hW0_pt, mul_zero]
      -- Sweep `Z₄, Z₃`, then `Z₂` via `e2 := piBase (lowerInitSub 2 s)`, then contradict via `clearDeg2Slot''`
      set e2 : InitialVertex 4 := (piBase ∘ lowerInitSub 2) s
      have huniq2 : ∀ u : NonTop4, (piBase ∘ lowerInitSub 2) u = e2 ↔ u = s :=
        (by decide : ∀ s' : NonTop4, (s' = bSub ∨ s' = w2Sub 2 3 (by decide)) →
          ∀ u : NonTop4, (piBase ∘ lowerInitSub 2) u = (piBase ∘ lowerInitSub 2) s' ↔ u = s') s hs_shared
      have he2_not_U1 : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4),
          piBase ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ e2 :=
        (by decide : ∀ s' : NonTop4, (s' = bSub ∨ s' = w2Sub 2 3 (by decide)) →
          ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4),
            piBase ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ (piBase ∘ lowerInitSub 2) s') s hs_shared
      have he2_ne_u : e2 ≠ w1Init 3 :=
        (by decide : ∀ s' : NonTop4, (s' = bSub ∨ s' = w2Sub 2 3 (by decide)) →
          (piBase ∘ lowerInitSub 2) s' ≠ w1Init 3) s hs_shared
      have hs_ne_u2 : s ≠ w1Sub 2 :=
        (by decide : ∀ s' : NonTop4, (s' = bSub ∨ s' = w2Sub 2 3 (by decide)) →
          s' ≠ w1Sub 2) s hs_shared
      have hM2A_deg : M2A.degreeOf e2 ≤ 1 :=
        (degreeOf_rename_le_of_unique_preimage (piBase ∘ lowerInitSub 2) MA s
          (fun x hx ↦ (huniq2 x).mp hx)).trans (hM_deg s hs_ne_u2).1
      have hM2B_deg : M2B.degreeOf e2 ≤ 1 :=
        (degreeOf_rename_le_of_unique_preimage (piBase ∘ lowerInitSub 2) MB s
          (fun x hx ↦ (huniq2 x).mp hx)).trans (hM_deg s hs_ne_u2).2
      have hWM2_eq : pderiv e2 M2A * M2B - M2A * pderiv e2 M2B =
          rename (piBase ∘ lowerInitSub 2) (pderiv s MA * MB - MA * pderiv s MB) := by
        rw [pderiv_rename_of_unique_preimage huniq2, pderiv_rename_of_unique_preimage huniq2,
          map_sub, map_mul, map_mul]
      have hcl : clearDeg2Slot'' inclPiU1 (w2Sub 2 3 (by decide)) αu βu W0 = 0 := by
        set Gsw := αu * M2A * A3 * A4 *
          rename (piBase ∘ lowerInitSub 3) (wronskianSub P (w3Sub 1)) *
          rename (piBase ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1))
        set G := Gsw * rename (piBase ∘ lowerInitSub 2) (pderiv s MA * MB - MA * pderiv s MB)
        have hGsw_ne : Gsw ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hαu_ne hM2A_ne) hA3_ne)
            hA4_ne) (hW_L3 (w3Sub 1))) (hW_L4 (w3Sub 1))
        have hG_ne : G ≠ 0 := mul_ne_zero hGsw_ne hWM2_ne
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_ne fun a ha ↦ ?_
        dsimp only [G] at ha; rw [map_mul] at ha
        have hGswa := (mul_ne_zero_iff.mp ha).1
        have hWM2a := (mul_ne_zero_iff.mp ha).2
        have hαa : eval a αu ≠ 0 := by
          dsimp only [Gsw] at hGswa; rw [map_mul, map_mul, map_mul, map_mul, map_mul] at hGswa
          exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hGswa).1).1).1).1).1
        rw [eval_clearDeg2Slot'' inclPiU1 (w2Sub 2 3 (by decide)) αu βu
          (wronskianSub_degreeOf_le_two'' hMA_P _ _) a hαa]
        set T : Set K := {t : K | eval (update a e2 t) Gsw = 0}ᶜ
        have hTinf : T.Infinite := (finite_bad_line Gsw a e2 hGswa).infinite_compl
        have ht_all (t : K) (ht : t ∈ T) :
            eval (update a e2 t) αu ≠ 0 ∧ eval (update a e2 t) M2A ≠ 0 ∧
            eval (update a e2 t) A3 ≠ 0 ∧ eval (update a e2 t) A4 ≠ 0 ∧
            eval (update a e2 t) (rename (piBase ∘ lowerInitSub 3) (wronskianSub P (w3Sub 1))) ≠ 0 ∧
            eval (update a e2 t) (rename (piBase ∘ lowerInitSub 4) (wronskianSub P (w3Sub 1))) ≠ 0 := by
          simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, Gsw] at ht
          rw [map_mul, map_mul, map_mul, map_mul, map_mul] at ht
          exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1).1).1,
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1).1).2,
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
            (mul_ne_zero_iff.mp ht).1).1).1).2,
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).2,
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).2,
            (mul_ne_zero_iff.mp ht).2⟩
        have hinj : Set.InjOn (fun t : K ↦ -eval (update a e2 t) M2B / eval (update a e2 t) M2A) T :=
          fun t₁ ht₁ t₂ ht₂ heq ↦
            rat_ratio_inj hM2A_deg hM2B_deg a (hWM2_eq.symm ▸ hWM2a) (ht_all t₁ ht₁).2.1
              (ht_all t₂ ht₂).2.1 heq
        set y₂ := a (inclPiU1 (w3Sub 2))
        set y₃ := a (inclPiU1 (w3Sub 3))
        have hQ0 : uniSlice (w3Sub 1) (update (update (prof1 a 0) (w3Sub 2) y₂) (w3Sub 3) y₃) W0 = 0 := by
          refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
          obtain ⟨t, ht, rfl⟩ := hY
          show (uniSlice (w3Sub 1) _ _).eval _ = 0
          rw [uniSlice_eval]
          have hta := ht_all t ht
          have hsw := hU1_sweep34 0 W0 (wronskianSub_degreeOf_le_two'' hMA_P (w3Sub 0)) hU1_W0
            (update a e2 t) hta.1 hta.2.1 hta.2.2.1 hta.2.2.2.1 hta.2.2.2.2.1 hta.2.2.2.2.2 y₂ y₃
          rw [← hsw]
          refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
          have hu0 : u ≠ w3Sub 0 := fun heq ↦ hW0_no_y0 (heq ▸ hu)
          by_cases hu3 : u = w3Sub 3
          · subst hu3; simp [update_of_ne (by decide : w3Sub 3 ≠ w3Sub 1)]
          · by_cases hu2 : u = w3Sub 2
            · subst hu2
              simp [update_of_ne (by decide : w3Sub 2 ≠ w3Sub 1),
                update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3)]
            · by_cases hu1 : u = w3Sub 1
              · subst hu1
                rw [update_self, update_of_ne (by decide : w3Sub 1 ≠ w3Sub 3),
                  update_of_ne (by decide : w3Sub 1 ≠ w3Sub 2), hprof1_y1]
              · simp only [update_of_ne hu1, update_of_ne hu3, update_of_ne hu2]
                have hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 :=
                  weight_insertNth1_lt_of_ne_w3 u hu0 hu1 hu2 hu3
                by_cases huw : u = w2Sub 2 3 (by decide)
                · subst huw
                  have hne_u : e2 ∉ αu.vars ∧ e2 ∉ βu.vars :=
                    ⟨fun h' ↦ he2_ne_u (Finset.mem_singleton.mp (hαu_sub h')),
                     fun h' ↦ he2_ne_u (Finset.mem_singleton.mp (hβu_sub h'))⟩
                  rw [hprof1_w23, hprof1_w23, eval_update_of_notMem_vars hne_u.1,
                    eval_update_of_notMem_vars hne_u.2]
                · rw [hprof1_lt _ _ _ hlt huw, hprof1_lt _ _ _ hlt huw,
                    update_of_ne (he2_not_U1 u hlt)]
        have hev0 := congrArg (Polynomial.eval (a (inclPiU1 (w3Sub 1)))) hQ0
        rw [Polynomial.eval_zero, uniSlice_eval] at hev0
        have heq_p : eval (update (a ∘ inclPiU1) (w2Sub 2 3 (by decide)) (-eval a βu / eval a αu)) W0 =
            eval (update (update (update (prof1 a 0) (w3Sub 2) y₂) (w3Sub 3) y₃) (w3Sub 1)
              (a (inclPiU1 (w3Sub 1)))) W0 := by
          refine eval_eq_of_eq_on_vars fun u hu ↦ ?_
          have hu0 : u ≠ w3Sub 0 := fun heq ↦ hW0_no_y0 (heq ▸ hu)
          by_cases hu1 : u = w3Sub 1
          · subst hu1; simp [update_of_ne (by decide : w3Sub 1 ≠ w2Sub 2 3 (by decide))]
          · by_cases hu3 : u = w3Sub 3
            · subst hu3
              simp [update_of_ne (by decide : w3Sub 3 ≠ w2Sub 2 3 (by decide)),
                update_of_ne (by decide : w3Sub 3 ≠ w3Sub 1), y₃]
            · by_cases hu2 : u = w3Sub 2
              · subst hu2
                simp [update_of_ne (by decide : w3Sub 2 ≠ w2Sub 2 3 (by decide)),
                  update_of_ne (by decide : w3Sub 2 ≠ w3Sub 1),
                  update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3), y₂]
              · rw [update_of_ne hu1, update_of_ne hu3, update_of_ne hu2]
                have hlt : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 :=
                  weight_insertNth1_lt_of_ne_w3 u hu0 hu1 hu2 hu3
                by_cases huw : u = w2Sub 2 3 (by decide)
                · subst huw; rw [update_self, hprof1_w23]
                · rw [update_of_ne huw, comp_apply, inclPiU1_eq_of_lt u hlt,
                    hprof1_lt _ _ _ hlt huw]
        rw [heq_p, hev0, mul_zero]
      exact hfalse_of_clearDeg2_U1 W0 (wronskianSub_ne_zero h.irreducible h.fullSupport hMA_P _)
        (wronskianSub_degreeOf_le_two'' hMA_P _ _) hcl
    · -- **Subcase 1B-private (`s ∈ {u₁, w₁₂, w₁₃}`):** vary `a₀₃₄` → `W_{w₂₃}(P)(U₀) = 0` → sweep `Z₄, Z₃, Z₂, Z₁`
      obtain ⟨c₀, hc₀⟩ := hU1_nondeg
      set G1 := if U1A c₀ ≠ 0 then U1A c₀ else U1B c₀
      have hG1_ne : G1 ≠ 0 := by
        dsimp only [G1]; rcases hc₀ with hA | hB
        · simp [hA]
        · split_ifs with hA <;> assumption
      set Ww := wronskianSub P (w2Sub 2 3 (by decide))
      have hWw_no : w2Sub 2 3 (by decide) ∉ Ww.vars :=
        not_mem_vars_wronskianSub'' P (w2Sub 2 3 (by decide)) hMA_P
      -- Step 1: `clearRatProf 2 num0 den0 Ww = 0` via moving `e034 := edgeY5 1 2`
      have hU0_Ww : clearRatProf 2 num0 den0 Ww = 0 := by
        set Gopen := G1 * αu * M1A * M2A * A3 * A4
        have hGopen_ne : Gopen ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hG1_ne hαu_ne) hM1A_ne)
            hM2A_ne) hA3_ne) hA4_ne
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGopen_ne fun a ha ↦ ?_
        dsimp only [Gopen] at ha
        rw [map_mul, map_mul, map_mul, map_mul, map_mul] at ha
        have hG1a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1).1).1
        have hαa := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
          (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1).1).2
        have h1a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
          (mul_ne_zero_iff.mp ha).1).1).1).2
        have h2a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).2
        have h3a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
        have h4a := (mul_ne_zero_iff.mp ha).2
        have hU1_pt : eval (prof1 a c₀) (topASub P) ≠ 0 ∨ eval (prof1 a c₀) (topBSub P) ≠ 0 := by
          dsimp only [G1] at hG1a
          split_ifs at hG1a with hA
          · rw [eval_clearRatProf 1 (num1 c₀) den1 hAdeg a (hden1_ne a hαa h2a h3a h4a)] at hG1a
            exact Or.inl (right_ne_zero_of_mul hG1a)
          · rw [eval_clearRatProf 1 (num1 c₀) den1 hBdeg a (hden1_ne a hαa h2a h3a h4a)] at hG1a
            exact Or.inr (right_ne_zero_of_mul hG1a)
        -- Pick two distinct `t₀, t₁ : K` avoiding `-eval a βu / eval a αu`
        set bad : K := -eval a βu / eval a αu
        have hinf : ({bad} : Set K)ᶜ.Infinite := (Set.finite_singleton bad).infinite_compl
        obtain ⟨t₀, ht₀⟩ := hinf.nonempty
        obtain ⟨t₁, ht₁, ht01⟩ := (hinf.sdiff (Set.finite_singleton t₀)).nonempty
        have htne : t₀ ≠ t₁ := fun heq ↦ ht01 (Set.mem_singleton_iff.mpr heq.symm)
        have hQt (t : K) (ht : t ∈ ({bad} : Set K)ᶜ) : eval a αu * t + eval a βu ≠ 0 := by
          intro h0
          apply ht
          rw [Set.mem_singleton_iff]
          dsimp only [bad]
          field_simp [hαa]; linear_combination h0
        set e034 : InitialVertex 4 := edgeY5 1 2 (by decide)
        have hnot_M1 (F : MvPolynomial NonTop4 K) (hF : w3Sub 1 ∉ F.vars) :
            e034 ∉ (rename (piBase ∘ lowerInitSub 1) F).vars := by
          intro hv; obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename _ _ hv)
          exact hF (((by decide : ∀ u : NonTop4,
            piBase (lowerInitSub 1 u) = edgeY5 1 2 (by decide) ↔ u = w3Sub 1) u).mp heq ▸ hu)
        have hnot_M2 (F : MvPolynomial NonTop4 K) (hF : w3Sub 1 ∉ F.vars) :
            e034 ∉ (rename (piBase ∘ lowerInitSub 2) F).vars := by
          intro hv; obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename _ _ hv)
          exact hF (((by decide : ∀ u : NonTop4,
            piBase (lowerInitSub 2 u) = edgeY5 1 2 (by decide) ↔ u = w3Sub 1) u).mp heq ▸ hu)
        have hnot_L3 (F : MvPolynomial NonTop4 K) : e034 ∉ (rename (piBase ∘ lowerInitSub 3) F).vars := by
          intro hv; obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename _ _ hv)
          exact (by decide : ∀ u : NonTop4, piBase (lowerInitSub 3 u) ≠ edgeY5 1 2 (by decide)) u heq
        have hnot_L4 (F : MvPolynomial NonTop4 K) : e034 ∉ (rename (piBase ∘ lowerInitSub 4) F).vars := by
          intro hv; obtain ⟨u, _, heq⟩ := Finset.mem_image.mp (vars_rename _ _ hv)
          exact (by decide : ∀ u : NonTop4, piBase (lowerInitSub 4 u) ≠ edgeY5 1 2 (by decide)) u heq
        have hnot_αu : e034 ∉ αu.vars := fun h' ↦ absurd (hαu_sub h') (by decide)
        have hnot_βu : e034 ∉ βu.vars := fun h' ↦ absurd (hβu_sub h') (by decide)
        have hprof1_fix (t : K) : prof1 (update a e034 t) c₀ = prof1 a c₀ := by
          funext u
          by_cases hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4
          · by_cases huw : u = w2Sub 2 3 (by decide)
            · subst huw
              rw [hprof1_w23, hprof1_w23, eval_update_of_notMem_vars hnot_αu,
                eval_update_of_notMem_vars hnot_βu]
            · have hne : piBase ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ e034 :=
                (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4),
                  piBase ⟨Fin.insertNth 1 true u.1, hw⟩ ≠ edgeY5 1 2 (by decide)) u hw
              rw [hprof1_lt _ _ _ hw huw, hprof1_lt _ _ _ hw huw, update_of_ne hne]
          · have hcases : u = w3Sub 0 ∨ u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3 :=
              (by decide : ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth (1 : Fin 5) true u.1) < 4 →
                u = w3Sub 0 ∨ u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3) u hw
            rcases hcases with rfl | rfl | rfl | rfl
            · rw [hprof1_y0, hprof1_y0]
            · rw [hprof1_y1, hprof1_y1, eval_update_of_notMem_vars (hnot_M2 MB hy1_MB),
                eval_update_of_notMem_vars (hnot_M2 MA hy1_MA)]
            · rw [hprof1_y2, hprof1_y2, eval_update_of_notMem_vars (hnot_L3 (topBSub P)),
                eval_update_of_notMem_vars (hnot_L3 (topASub P))]
            · rw [hprof1_y3, hprof1_y3, eval_update_of_notMem_vars (hnot_L4 (topBSub P)),
                eval_update_of_notMem_vars (hnot_L4 (topASub P))]
        have hprof0_upd (t : K) : prof0 (update a e034 t) = update (prof0 a) (w2Sub 2 3 (by decide)) t := by
          funext u
          by_cases huw : u = w2Sub 2 3 (by decide)
          · subst huw
            have hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true (w2Sub 2 3 (by decide)).1) < 4 := by decide
            have heq : piBase ⟨Fin.insertNth 0 true (w2Sub 2 3 (by decide)).1, hlt⟩ =
                edgeY5 1 2 (by decide) :=
              (by decide : piBase ⟨Fin.insertNth (0 : Fin 5) true (w2Sub 2 3 (by decide)).1, by decide⟩ =
                edgeY5 1 2 (by decide))
            rw [update_self, hprof0_lt _ _ hlt, heq]
            exact update_self e034 t a
          · rw [update_of_ne huw]
            by_cases hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4
            · have hne : piBase ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ e034 :=
                (by decide : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
                  u ≠ w2Sub 2 3 (by decide) →
                  piBase ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ edgeY5 1 2 (by decide)) u hw huw
              rw [hprof0_lt _ _ hw, hprof0_lt _ _ hw, update_of_ne hne]
            · have hcases : u = w3Sub 0 ∨ u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3 :=
                (by decide : ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 →
                  u = w3Sub 0 ∨ u = w3Sub 1 ∨ u = w3Sub 2 ∨ u = w3Sub 3) u hw
              rcases hcases with rfl | rfl | rfl | rfl
              · rw [hprof0_y0, hprof0_y0, eval_update_of_notMem_vars (hnot_M1 MB hy1_MB),
                  eval_update_of_notMem_vars (hnot_M1 MA hy1_MA)]
              · rw [hprof0_y1, hprof0_y1, eval_update_of_notMem_vars (hnot_M2 MB hy1_MB),
                  eval_update_of_notMem_vars (hnot_M2 MA hy1_MA)]
              · rw [hprof0_y2, hprof0_y2, eval_update_of_notMem_vars (hnot_L3 (topBSub P)),
                  eval_update_of_notMem_vars (hnot_L3 (topASub P))]
              · rw [hprof0_y3, hprof0_y3, eval_update_of_notMem_vars (hnot_L4 (topBSub P)),
                  eval_update_of_notMem_vars (hnot_L4 (topASub P))]
        have hcr_at (t : K) (ht : t ∈ ({bad} : Set K)ᶜ) :
            eval (update (prof0 a) (w2Sub 2 3 (by decide)) t) (topASub P) * eval (prof1 a c₀) (topBSub P) =
              eval (update (prof0 a) (w2Sub 2 3 (by decide)) t) (topBSub P) * eval (prof1 a c₀) (topASub P) := by
          have hc := hpi_cross (update a e034 t) c₀
            (by rwa [eval_update_of_notMem_vars hnot_αu])
            (by
              rw [eval_update_of_notMem_vars hnot_αu, eval_update_of_notMem_vars hnot_βu]
              have hs : update a e034 t (edgeY5 1 2 (by decide)) = t := update_self e034 t a
              rw [hs]; exact hQt t ht)
            (by rwa [eval_update_of_notMem_vars (hnot_M1 MA hy1_MA)])
            (by rwa [eval_update_of_notMem_vars (hnot_M2 MA hy1_MA)])
            (by rwa [eval_update_of_notMem_vars (hnot_L3 (topASub P))])
            (by rwa [eval_update_of_notMem_vars (hnot_L4 (topASub P))])
          rwa [hprof0_upd, hprof1_fix] at hc
        have hc_t0 := hcr_at t₀ ht₀
        have hc_t1 := hcr_at t₁ ht₁
        have hdet0 : eval (update (prof0 a) (w2Sub 2 3 (by decide)) t₀) (topASub P) *
              eval (update (prof0 a) (w2Sub 2 3 (by decide)) t₁) (topBSub P) -
            eval (update (prof0 a) (w2Sub 2 3 (by decide)) t₁) (topASub P) *
              eval (update (prof0 a) (w2Sub 2 3 (by decide)) t₀) (topBSub P) = 0 := by
          rcases hU1_pt with hA1 | hB1
          · refine (mul_eq_zero.mp (?_ : eval (prof1 a c₀) (topASub P) * _ = 0)).resolve_left hA1
            linear_combination eval (update (prof0 a) (w2Sub 2 3 (by decide)) t₁) (topASub P) * hc_t0 -
              eval (update (prof0 a) (w2Sub 2 3 (by decide)) t₀) (topASub P) * hc_t1
          · refine (mul_eq_zero.mp (?_ : eval (prof1 a c₀) (topBSub P) * _ = 0)).resolve_left hB1
            linear_combination eval (update (prof0 a) (w2Sub 2 3 (by decide)) t₁) (topBSub P) * hc_t0 -
              eval (update (prof0 a) (w2Sub 2 3 (by decide)) t₀) (topBSub P) * hc_t1
        rw [eval_wronskianSub_two_point_gen hMA_P (w2Sub 2 3 (by decide)) (prof0 a) t₀ t₁] at hdet0
        have hWw0 : eval (prof0 a) Ww = 0 :=
          (mul_eq_zero.mp hdet0).resolve_left (sub_ne_zero.mpr htne)
        rw [eval_clearRatProf 2 num0 den0 (wronskianSub_degreeOf_le_two'' hMA_P _) a
          (hden0_ne a h1a h2a h3a h4a), hWw0, mul_zero]
      -- Step 2: Sweep `Z₄, Z₃`, then `Z₂` via `e₂` (private to `L₂`), then `Z₁` via `e₁` (private to `L₁`)
      set e1 : InitialVertex 4 := (piBase ∘ lowerInitSub 1) s
      set e2 : InitialVertex 4 := (piBase ∘ lowerInitSub 2) s
      have huniq1 : ∀ u : NonTop4, (piBase ∘ lowerInitSub 1) u = e1 ↔ u = s :=
        (by decide : ∀ s' : NonTop4, (s' = w1Sub 1 ∨ s' = w2Sub 1 2 (by decide) ∨ s' = w2Sub 1 3 (by decide)) →
          ∀ u : NonTop4, (piBase ∘ lowerInitSub 1) u = (piBase ∘ lowerInitSub 1) s' ↔ u = s') s hs_priv
      have huniq2 : ∀ u : NonTop4, (piBase ∘ lowerInitSub 2) u = e2 ↔ u = s :=
        (by decide : ∀ s' : NonTop4, (s' = w1Sub 1 ∨ s' = w2Sub 1 2 (by decide) ∨ s' = w2Sub 1 3 (by decide)) →
          ∀ u : NonTop4, (piBase ∘ lowerInitSub 2) u = (piBase ∘ lowerInitSub 2) s' ↔ u = s') s hs_priv
      have he1_not_U0 : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
          piBase ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ e1 :=
        (by decide : ∀ s' : NonTop4, (s' = w1Sub 1 ∨ s' = w2Sub 1 2 (by decide) ∨ s' = w2Sub 1 3 (by decide)) →
          ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
            piBase ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ (piBase ∘ lowerInitSub 1) s') s hs_priv
      have he2_not_U0 : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
          piBase ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ e2 :=
        (by decide : ∀ s' : NonTop4, (s' = w1Sub 1 ∨ s' = w2Sub 1 2 (by decide) ∨ s' = w2Sub 1 3 (by decide)) →
          ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
            piBase ⟨Fin.insertNth 0 true u.1, hw⟩ ≠ (piBase ∘ lowerInitSub 2) s') s hs_priv
      have he2_not_L1 : ∀ u : NonTop4, piBase (lowerInitSub 1 u) ≠ e2 :=
        (by decide : ∀ s' : NonTop4, (s' = w1Sub 1 ∨ s' = w2Sub 1 2 (by decide) ∨ s' = w2Sub 1 3 (by decide)) →
          ∀ u : NonTop4, piBase (lowerInitSub 1 u) ≠ (piBase ∘ lowerInitSub 2) s') s hs_priv
      have hs_ne_u2 : s ≠ w1Sub 2 :=
        (by decide : ∀ s' : NonTop4, (s' = w1Sub 1 ∨ s' = w2Sub 1 2 (by decide) ∨ s' = w2Sub 1 3 (by decide)) →
          s' ≠ w1Sub 2) s hs_priv
      have hM1A_deg : M1A.degreeOf e1 ≤ 1 :=
        (degreeOf_rename_le_of_unique_preimage (piBase ∘ lowerInitSub 1) MA s
          (fun x hx ↦ (huniq1 x).mp hx)).trans (hM_deg s hs_ne_u2).1
      have hM1B_deg : M1B.degreeOf e1 ≤ 1 :=
        (degreeOf_rename_le_of_unique_preimage (piBase ∘ lowerInitSub 1) MB s
          (fun x hx ↦ (huniq1 x).mp hx)).trans (hM_deg s hs_ne_u2).2
      have hM2A_deg : M2A.degreeOf e2 ≤ 1 :=
        (degreeOf_rename_le_of_unique_preimage (piBase ∘ lowerInitSub 2) MA s
          (fun x hx ↦ (huniq2 x).mp hx)).trans (hM_deg s hs_ne_u2).1
      have hM2B_deg : M2B.degreeOf e2 ≤ 1 :=
        (degreeOf_rename_le_of_unique_preimage (piBase ∘ lowerInitSub 2) MB s
          (fun x hx ↦ (huniq2 x).mp hx)).trans (hM_deg s hs_ne_u2).2
      have hWM1_eq : pderiv e1 M1A * M1B - M1A * pderiv e1 M1B =
          rename (piBase ∘ lowerInitSub 1) (pderiv s MA * MB - MA * pderiv s MB) := by
        rw [pderiv_rename_of_unique_preimage huniq1, pderiv_rename_of_unique_preimage huniq1,
          map_sub, map_mul, map_mul]
      have hWM2_eq : pderiv e2 M2A * M2B - M2A * pderiv e2 M2B =
          rename (piBase ∘ lowerInitSub 2) (pderiv s MA * MB - MA * pderiv s MB) := by
        rw [pderiv_rename_of_unique_preimage huniq2, pderiv_rename_of_unique_preimage huniq2,
          map_sub, map_mul, map_mul]
      set G34 := M1A * M2A * A3 * A4 *
        rename (piBase ∘ lowerInitSub 3) (wronskianSub P (w3Sub 0)) *
        rename (piBase ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0))
      have hG34_ne : G34 ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hM1A_ne hM2A_ne) hA3_ne)
          hA4_ne) (hW_L3 (w3Sub 0))) (hW_L4 (w3Sub 0))
      -- Sweep `Z₂` via `e2` (keeps `U₀` direct and `Z₁` fixed!)
      have hsw234 (b : InitialData 4 K) (hG34b : eval b G34 ≠ 0)
          (hWM2b : eval b (rename (piBase ∘ lowerInitSub 2) (pderiv s MA * MB - MA * pderiv s MB)) ≠ 0)
          (y₁ y₂ y₃ : K) :
          eval (update (update (update (prof0 b) (w3Sub 1) y₁) (w3Sub 2) y₂) (w3Sub 3) y₃) Ww = 0 := by
        set T : Set K := {t : K | eval (update b e2 t) G34 = 0}ᶜ
        have hTinf : T.Infinite := (finite_bad_line G34 b e2 hG34b).infinite_compl
        have ht_all (t : K) (ht : t ∈ T) :
            eval (update b e2 t) M1A ≠ 0 ∧ eval (update b e2 t) M2A ≠ 0 ∧
            eval (update b e2 t) A3 ≠ 0 ∧ eval (update b e2 t) A4 ≠ 0 ∧
            eval (update b e2 t) (rename (piBase ∘ lowerInitSub 3) (wronskianSub P (w3Sub 0))) ≠ 0 ∧
            eval (update b e2 t) (rename (piBase ∘ lowerInitSub 4) (wronskianSub P (w3Sub 0))) ≠ 0 := by
          simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, G34] at ht
          rw [map_mul, map_mul, map_mul, map_mul, map_mul] at ht
          exact ⟨(mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1).1).1,
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).1).1).2,
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
            (mul_ne_zero_iff.mp ht).1).1).1).2,
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).1).2,
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ht).1).2,
            (mul_ne_zero_iff.mp ht).2⟩
        have hinj : Set.InjOn (fun t : K ↦ -eval (update b e2 t) M2B / eval (update b e2 t) M2A) T :=
          fun t₁ ht₁ t₂ ht₂ heq ↦
            rat_ratio_inj hM2A_deg hM2B_deg b (hWM2_eq.symm ▸ hWM2b) (ht_all t₁ ht₁).2.1
              (ht_all t₂ ht₂).2.1 heq
        have hQ0 : uniSlice (w3Sub 1) (update (update (prof0 b) (w3Sub 2) y₂) (w3Sub 3) y₃) Ww = 0 := by
          refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
          obtain ⟨t, ht, rfl⟩ := hY
          show (uniSlice (w3Sub 1) _ _).eval _ = 0
          rw [uniSlice_eval]
          have hta := ht_all t ht
          have hsw := hU0_sweep34 Ww (wronskianSub_degreeOf_le_two'' hMA_P _) hU0_Ww
            (update b e2 t) hta.1 hta.2.1 hta.2.2.1 hta.2.2.2.1 hta.2.2.2.2.1 hta.2.2.2.2.2 y₂ y₃
          rw [← hsw]
          refine eval_eq_of_eq_on_vars fun u _ ↦ ?_
          by_cases hu3 : u = w3Sub 3
          · subst hu3; simp [update_of_ne (by decide : w3Sub 3 ≠ w3Sub 1)]
          · by_cases hu2 : u = w3Sub 2
            · subst hu2
              simp [update_of_ne (by decide : w3Sub 2 ≠ w3Sub 1),
                update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3)]
            · by_cases hu1 : u = w3Sub 1
              · subst hu1
                rw [update_self, update_of_ne (by decide : w3Sub 1 ≠ w3Sub 3),
                  update_of_ne (by decide : w3Sub 1 ≠ w3Sub 2), hprof0_y1]
              · by_cases hu0 : u = w3Sub 0
                · subst hu0
                  have hnot (R : MvPolynomial NonTop4 K) : e2 ∉ (rename (piBase ∘ lowerInitSub 1) R).vars := by
                    intro hv; obtain ⟨v, _, heq⟩ := Finset.mem_image.mp (vars_rename _ _ hv)
                    exact he2_not_L1 v heq
                  simp only [update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1),
                    update_of_ne (by decide : w3Sub 0 ≠ w3Sub 3),
                    update_of_ne (by decide : w3Sub 0 ≠ w3Sub 2)]
                  rw [hprof0_y0, hprof0_y0,
                    eval_update_of_notMem_vars (hnot MB), eval_update_of_notMem_vars (hnot MA)]
                · simp only [update_of_ne hu1, update_of_ne hu3, update_of_ne hu2]
                  have hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 :=
                    weight_insertNth0_lt_of_ne_w3 u hu0 hu1 hu2 hu3
                  rw [hprof0_lt _ _ hlt, hprof0_lt _ _ hlt, update_of_ne (he2_not_U0 u hlt)]
        have hev := congrArg (Polynomial.eval y₁) hQ0
        rw [Polynomial.eval_zero, uniSlice_eval] at hev
        rwa [update_comm (by decide : w3Sub 3 ≠ w3Sub 1),
          update_comm (by decide : w3Sub 2 ≠ w3Sub 1)] at hev
      -- Sweep `Z₁` via `e1` and conclude `rename inclPiU0 Ww = 0`
      have hren0 : rename inclPiU0 Ww = 0 := by
        set G234 := G34 * rename (piBase ∘ lowerInitSub 2) (pderiv s MA * MB - MA * pderiv s MB)
        set G := G234 * rename (piBase ∘ lowerInitSub 1) (pderiv s MA * MB - MA * pderiv s MB)
        have hG234_ne : G234 ≠ 0 := mul_ne_zero hG34_ne hWM2_ne
        have hG_ne : G ≠ 0 := mul_ne_zero hG234_ne hWM1_ne
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_ne fun a ha ↦ ?_
        dsimp only [G] at ha; rw [map_mul] at ha
        have hG234a := (mul_ne_zero_iff.mp ha).1
        have hWM1a := (mul_ne_zero_iff.mp ha).2
        set T : Set K := {t : K | eval (update a e1 t) G234 = 0}ᶜ
        have hTinf : T.Infinite := (finite_bad_line G234 a e1 hG234a).infinite_compl
        have ht_G34 (t : K) (ht : t ∈ T) : eval (update a e1 t) G34 ≠ 0 ∧
            eval (update a e1 t) (rename (piBase ∘ lowerInitSub 2) (pderiv s MA * MB - MA * pderiv s MB)) ≠ 0 := by
          simp only [T, Set.mem_compl_iff, Set.mem_ofPred_eq, G234] at ht
          rw [map_mul] at ht; exact mul_ne_zero_iff.mp ht
        have ht_M1A (t : K) (ht : t ∈ T) : eval (update a e1 t) M1A ≠ 0 := by
          have h1 := (ht_G34 t ht).1
          dsimp only [G34] at h1; rw [map_mul, map_mul, map_mul, map_mul, map_mul] at h1
          exact (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
            (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp h1).1).1).1).1).1
        have hinj : Set.InjOn (fun t : K ↦ -eval (update a e1 t) M1B / eval (update a e1 t) M1A) T :=
          fun t₁ ht₁ t₂ ht₂ heq ↦
            rat_ratio_inj hM1A_deg hM1B_deg a (hWM1_eq.symm ▸ hWM1a) (ht_M1A t₁ ht₁)
              (ht_M1A t₂ ht₂) heq
        set y₁ := a (inclPiU0 (w3Sub 1))
        set y₂ := a (inclPiU0 (w3Sub 2))
        set y₃ := a (inclPiU0 (w3Sub 3))
        have hQ0 : uniSlice (w3Sub 0)
            (update (update (update (prof0 a) (w3Sub 1) y₁) (w3Sub 2) y₂) (w3Sub 3) y₃) Ww = 0 := by
          refine Polynomial.eq_zero_of_infinite_isRoot _ ((hTinf.image hinj).mono fun Y hY ↦ ?_)
          obtain ⟨t, ht, rfl⟩ := hY
          show (uniSlice (w3Sub 0) _ _).eval _ = 0
          rw [uniSlice_eval]
          have hsw := hsw234 (update a e1 t) (ht_G34 t ht).1 (ht_G34 t ht).2 y₁ y₂ y₃
          rw [← hsw]
          refine eval_eq_of_eq_on_vars fun u _ ↦ ?_
          by_cases hu3 : u = w3Sub 3
          · subst hu3; simp [update_of_ne (by decide : w3Sub 3 ≠ w3Sub 0)]
          · by_cases hu2 : u = w3Sub 2
            · subst hu2
              simp [update_of_ne (by decide : w3Sub 2 ≠ w3Sub 0),
                update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3)]
            · by_cases hu1 : u = w3Sub 1
              · subst hu1
                simp [update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
                  update_of_ne (by decide : w3Sub 1 ≠ w3Sub 3),
                  update_of_ne (by decide : w3Sub 1 ≠ w3Sub 2)]
              · by_cases hu0 : u = w3Sub 0
                · subst hu0
                  rw [update_self, update_of_ne (by decide : w3Sub 0 ≠ w3Sub 3),
                    update_of_ne (by decide : w3Sub 0 ≠ w3Sub 2),
                    update_of_ne (by decide : w3Sub 0 ≠ w3Sub 1), hprof0_y0]
                · simp only [update_of_ne hu0, update_of_ne hu3, update_of_ne hu2, update_of_ne hu1]
                  have hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 :=
                    weight_insertNth0_lt_of_ne_w3 u hu0 hu1 hu2 hu3
                  rw [hprof0_lt _ _ hlt, hprof0_lt _ _ hlt, update_of_ne (he1_not_U0 u hlt)]
        have hev0 := congrArg (Polynomial.eval (a (inclPiU0 (w3Sub 0)))) hQ0
        rw [Polynomial.eval_zero, uniSlice_eval] at hev0
        rw [eval_rename, ← hev0]
        refine eval_eq_of_eq_on_vars fun u _ ↦ ?_
        by_cases hu0 : u = w3Sub 0
        · subst hu0; simp
        · by_cases hu3 : u = w3Sub 3
          · subst hu3; simp [update_of_ne (by decide : w3Sub 3 ≠ w3Sub 0), y₃]
          · by_cases hu2 : u = w3Sub 2
            · subst hu2
              simp [update_of_ne (by decide : w3Sub 2 ≠ w3Sub 0),
                update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3), y₂]
            · by_cases hu1 : u = w3Sub 1
              · subst hu1
                simp [update_of_ne (by decide : w3Sub 1 ≠ w3Sub 0),
                  update_of_ne (by decide : w3Sub 1 ≠ w3Sub 3),
                  update_of_ne (by decide : w3Sub 1 ≠ w3Sub 2), y₁]
              · rw [update_of_ne hu0, update_of_ne hu3, update_of_ne hu2, update_of_ne hu1]
                have hlt : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4 :=
                  weight_insertNth0_lt_of_ne_w3 u hu0 hu1 hu2 hu3
                rw [comp_apply, inclPiU0_eq_of_lt u hlt, hprof0_lt _ _ hlt]
      exact wronskianSub_ne_zero h.irreducible h.fullSupport hMA_P (w2Sub 2 3 (by decide))
        ((map_eq_zero_iff _ (rename_injective _ inclPiU0_injective)).mp hren0)

/-! ## 4. Complete pure-kernel kill of Subcase I (`H₀ ≠ 0`) and reduction to Subcase II -/

private theorem clearOneSlot_mul_right_of_notMem [Infinite K]
    (σ : NonTop4) (α₀ β₀ hS α : MvPolynomial NonTop4 K) (hσ : σ ∉ α.vars) :
    clearOneSlot id σ α₀ β₀ (hS * α) = clearOneSlot id σ α₀ β₀ hS * α := by
  have hae : aeval (fun w ↦ if w = σ then (0 : MvPolynomial NonTop4 K) else X w) α = α := by
    have h1 : aeval (X : NonTop4 → MvPolynomial NonTop4 K) α = α := by simp
    conv_rhs => rw [← h1]
    refine aeval_eq_of_eq_on_vars fun w hw ↦ ?_
    have hne : w ≠ σ := fun heq ↦ hσ (heq ▸ hw)
    simp [hne]
  unfold clearOneSlot
  simp only [rename_id, AlgHom.id_apply, map_mul, hae, Derivation.leibniz,
    pderiv_eq_zero_of_notMem_vars hσ, smul_eq_mul, mul_zero, zero_add]
  ring

/-- **Complete pure-kernel kill of Subcase I (`H₀ ≠ 0`) of Class `(A-nc)`:**
Over any infinite field `K` of arbitrary characteristic, no `AllDegCandidate P` in Class `(A-nc)`
can have `H₀ := clearOneSlot id (w3Sub 0) (rename shiftS1GraphEquiv α) (rename shiftS1GraphEquiv β) hS ≠ 0`. -/
theorem classAnc_subcaseI_false [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    {hS α β : MvPolynomial NonTop4 K} (hhS : hS ≠ 0) (hα : α ≠ 0)
    (hAeq : rename s1Collapse4 (topASub P) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub P) = hS * β)
    (hcop : ∀ q, q ∣ α → q ∣ β → IsUnit q)
    (hα_sub : α.vars ⊆ s1ClassAVars) (hβ_sub : β.vars ⊆ s1ClassAVars)
    (hnc : α.vars.Nonempty ∨ β.vars.Nonempty)
    (hH₀ : clearOneSlot id (w3Sub 0) (rename shiftS1GraphEquiv α)
      (rename shiftS1GraphEquiv β) hS ≠ 0) :
    False := by
  obtain ⟨hα_subW, hβ_subW, _, _, _⟩ :=
    classAnc_mobius_and_t0_factor h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
  obtain ⟨hΛ23A, hΛ23B⟩ :=
    s1_lambda23_clearTwoSlots_of_classAnc h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
  obtain ⟨MA, MB, _, hy0_MA, hy0_MB, hy1_MA, hy1_MB, hu3_MA, hu3_MB, hM_deg, hMA_eq, hMB_eq⟩ :=
    classAnc_h23_lambdaPrime_factor h hα hcop hα_subW hβ_subW hΛ23A hΛ23B
  set α₂₃ := rename shiftS1ToH23 α
  set β₂₃ := rename shiftS1ToH23 β
  set α₀ := rename shiftS1GraphEquiv α
  set β₀ := rename shiftS1GraphEquiv β
  have hα₂₃_eq : α₂₃ = rename swapW12U2Equiv α :=
    rename_eq_of_eq_on_vars fun v hv ↦ by
      have hvW : v = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hα_subW hv)
      subst hvW; decide
  have hβ₂₃_eq : β₂₃ = rename swapW12U2Equiv β :=
    rename_eq_of_eq_on_vars fun v hv ↦ by
      have hvW : v = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hβ_subW hv)
      subst hvW; decide
  have hα₂₃_ne : α₂₃ ≠ 0 := by
    rw [hα₂₃_eq]; exact (map_ne_zero_iff _ (rename_injective _ swapW12U2Equiv.injective)).mpr hα
  have hcop₂₃ : ∀ q, q ∣ α₂₃ → q ∣ β₂₃ → IsUnit q := by
    rw [hα₂₃_eq, hβ₂₃_eq]; exact coprime_rename_of_equiv swapW12U2Equiv hcop
  have hα₂₃_sub : α₂₃.vars ⊆ ({w1Sub 2} : Finset NonTop4) := by
    intro v hv; rw [hα₂₃_eq] at hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename swapW12U2Equiv α hv)
    have huW : u = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hα_subW hu)
    subst huW; decide
  have hβ₂₃_sub : β₂₃.vars ⊆ ({w1Sub 2} : Finset NonTop4) := by
    intro v hv; rw [hβ₂₃_eq] at hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename swapW12U2Equiv β hv)
    have huW : u = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hβ_subW hu)
    subst huW; decide
  have hnc₂₃ : α₂₃.vars.Nonempty ∨ β₂₃.vars.Nonempty := by
    rw [hα₂₃_eq, hβ₂₃_eq]
    rcases hnc with ⟨v, hv⟩ | ⟨v, hv⟩
    · exact Or.inl ⟨swapW12U2Equiv v, (mem_vars_rename_of_injective swapW12U2Equiv.injective α v).mpr hv⟩
    · exact Or.inr ⟨swapW12U2Equiv v, (mem_vars_rename_of_injective swapW12U2Equiv.injective β v).mpr hv⟩
  -- Project `hMA_eq, hMB_eq` onto `S₁`: `Q₁_S1 * (MA|_{S₁}, MB|_{S₁}) = H₀ * (α, β)`
  have hs1_α : rename s1Collapse4 α₂₃ = α₀ := by
    rw [rename_rename]
    refine rename_eq_of_eq_on_vars fun v hv ↦ ?_
    have hvW : v = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hα_subW hv)
    subst hvW; decide
  have hs1_β : rename s1Collapse4 β₂₃ = β₀ := by
    rw [rename_rename]
    refine rename_eq_of_eq_on_vars fun v hv ↦ ?_
    have hvW : v = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hβ_subW hv)
    subst hvW; decide
  have hs1_proj (R M_R f : MvPolynomial NonTop4 K) (hf_no0 : w3Sub 0 ∉ f.vars)
      (hReq : rename s1Collapse4 R = hS * f)
      (hMeq : clearOneSlot pairCollapse23 (w3Sub 0) α₂₃ β₂₃ R = (α₂₃ * X (w3Sub 1) + β₂₃) * M_R) :
      (α₀ * X (w3Sub 1) + β₀) * rename s1Collapse4 M_R =
        clearOneSlot id (w3Sub 0) α₀ β₀ hS * f := by
    have h1 := congrArg (rename s1Collapse4) hMeq
    rw [rename_clearOneSlot, (funext (by decide) : s1Collapse4 ∘ pairCollapse23 = s1Collapse4),
      map_mul, map_add, map_mul, rename_X,
      (by decide : s1Collapse4 (w3Sub 1) = w3Sub 1), hs1_α, hs1_β] at h1
    have hcomp := clearOneSlot_comp_coll s1Collapse4 id (w3Sub 0) (by decide) α₀ β₀ R
    rw [Function.id_comp] at hcomp
    rw [hcomp, hReq, clearOneSlot_mul_right_of_notMem (w3Sub 0) α₀ β₀ hS f hf_no0] at h1
    exact h1.symm
  have hMA_s1_eq := hs1_proj (topASub P) MA α
    (fun hv ↦ absurd (hα_subW hv) (by decide)) hAeq hMA_eq
  have hMB_s1_eq := hs1_proj (topBSub P) MB β
    (fun hv ↦ absurd (hβ_subW hv) (by decide)) hBeq hMB_eq
  have hMA_s1_ne : rename s1Collapse4 MA ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hMA_s1_eq
    exact mul_ne_zero hH₀ hα hMA_s1_eq.symm
  have hMA_ne : MA ≠ 0 := fun h0 ↦ hMA_s1_ne (by rw [h0, map_zero])
  have hQ1_s1_ne : α₀ * X (w3Sub 1) + β₀ ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hMA_s1_eq
    exact mul_ne_zero hH₀ hα hMA_s1_eq.symm
  have hcross_s1 : rename s1Collapse4 MB * α = rename s1Collapse4 MA * β := by
    refine mul_left_cancel₀ hQ1_s1_ne ?_
    calc (α₀ * X (w3Sub 1) + β₀) * (rename s1Collapse4 MB * α)
        = ((α₀ * X (w3Sub 1) + β₀) * rename s1Collapse4 MB) * α := by ring
      _ = (clearOneSlot id (w3Sub 0) α₀ β₀ hS * β) * α := by rw [hMB_s1_eq]
      _ = (clearOneSlot id (w3Sub 0) α₀ β₀ hS * α) * β := by ring
      _ = ((α₀ * X (w3Sub 1) + β₀) * rename s1Collapse4 MA) * β := by rw [← hMA_s1_eq]
      _ = (α₀ * X (w3Sub 1) + β₀) * (rename s1Collapse4 MA * β) := by ring
  -- Some `v ∈ {w₁₂, w₁₃, w₂₃}` must be alive in `(MA, MB)`
  have hex_alive : ∃ v ∈ ({w2Sub 1 2 (by decide), w2Sub 1 3 (by decide),
      w2Sub 2 3 (by decide)} : Finset NonTop4),
      pderiv v MA * MB - MA * pderiv v MB ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨g, mA, mB, hg_ne, hmA_ne, hMA_fac, hMB_fac, hm_cop⟩ :=
      exists_coprime_factor MA MB hMA_ne
    have hnot_w (v : NonTop4) (hv : v ∈ ({w2Sub 1 2 (by decide), w2Sub 1 3 (by decide),
        w2Sub 2 3 (by decide)} : Finset NonTop4)) : v ∉ mA.vars ∧ v ∉ mB.vars := by
      have hv_ne : v ≠ w1Sub 2 :=
        (by decide : ∀ v ∈ ({w2Sub 1 2 (by decide), w2Sub 1 3 (by decide),
          w2Sub 2 3 (by decide)} : Finset NonTop4), v ≠ w1Sub 2) v hv
      have hmA_deg : mA.degreeOf v ≤ 1 :=
        (degreeOf_dvd_le hMA_ne ⟨g, by rw [hMA_fac, mul_comm]⟩ v).trans (hM_deg v hv_ne).1
      have hmB_deg : mB.degreeOf v ≤ 1 := by
        by_cases hMB0 : MB = 0
        · have hmB0 : mB = 0 := (mul_eq_zero.mp (hMB_fac.symm.trans hMB0)).resolve_left hg_ne
          rw [hmB0, degreeOf_zero]; exact Nat.zero_le 1
        · exact (degreeOf_dvd_le hMB0 ⟨g, by rw [hMB_fac, mul_comm]⟩ v).trans (hM_deg v hv_ne).2
      have hw0 : mA * pderiv v mB = mB * pderiv v mA := by
        have h1 := hall v hv
        rw [hMA_fac, hMB_fac, Derivation.leibniz, Derivation.leibniz] at h1
        have h2 : g ^ 2 * (pderiv v mA * mB - mA * pderiv v mB) = 0 := by
          simp only [smul_eq_mul] at h1; linear_combination h1
        have h3 : pderiv v mA * mB - mA * pderiv v mB = 0 :=
          (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 2 hg_ne)
        linear_combination -h3
      exact notMem_vars_of_coprime_wron_zero hmA_ne hm_cop hmA_deg hmB_deg hw0
    have hW_not_ren (F : MvPolynomial NonTop4 K)
        (h12 : w2Sub 1 2 (by decide) ∉ F.vars) (h13 : w2Sub 1 3 (by decide) ∉ F.vars)
        (h23 : w2Sub 2 3 (by decide) ∉ F.vars) :
        w2Sub 1 2 (by decide) ∉ (rename s1Collapse4 F).vars := by
      intro hv
      obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp (vars_rename s1Collapse4 F hv)
      have hpre : u = w2Sub 1 2 (by decide) ∨ u = w2Sub 1 3 (by decide) ∨
          u = w2Sub 2 3 (by decide) := by
        have : ∀ u : NonTop4, s1Collapse4 u = w2Sub 1 2 (by decide) →
            u = w2Sub 1 2 (by decide) ∨ u = w2Sub 1 3 (by decide) ∨ u = w2Sub 2 3 (by decide) := by
          decide
        exact this u heq
      rcases hpre with rfl | rfl | rfl
      · exact h12 hu
      · exact h13 hu
      · exact h23 hu
    have hW_not_mA : w2Sub 1 2 (by decide) ∉ (rename s1Collapse4 mA).vars :=
      hW_not_ren mA (hnot_w (w2Sub 1 2 (by decide)) (by decide)).1
        (hnot_w (w2Sub 1 3 (by decide)) (by decide)).1
        (hnot_w (w2Sub 2 3 (by decide)) (by decide)).1
    have hW_not_mB : w2Sub 1 2 (by decide) ∉ (rename s1Collapse4 mB).vars :=
      hW_not_ren mB (hnot_w (w2Sub 1 2 (by decide)) (by decide)).2
        (hnot_w (w2Sub 1 3 (by decide)) (by decide)).2
        (hnot_w (w2Sub 2 3 (by decide)) (by decide)).2
    have hg_s1_ne : rename s1Collapse4 g ≠ 0 := by
      rw [hMA_fac, map_mul] at hMA_s1_ne; exact left_ne_zero_of_mul hMA_s1_ne
    have hmA_s1_ne : rename s1Collapse4 mA ≠ 0 := by
      rw [hMA_fac, map_mul] at hMA_s1_ne; exact right_ne_zero_of_mul hMA_s1_ne
    have hcr_m : rename s1Collapse4 mB * α = rename s1Collapse4 mA * β := by
      rw [hMA_fac, hMB_fac, map_mul, map_mul] at hcross_s1
      exact mul_left_cancel₀ hg_s1_ne (by linear_combination hcross_s1)
    have hrelp : IsRelPrime α β := fun d hdα hdβ ↦ hcop d hdα hdβ
    have hα_dvd : α ∣ rename s1Collapse4 mA :=
      hrelp.dvd_of_dvd_mul_right ⟨rename s1Collapse4 mB, by linear_combination -hcr_m⟩
    have hW_not_α : w2Sub 1 2 (by decide) ∉ α.vars :=
      notMem_vars_of_dvd hmA_s1_ne hα_dvd hW_not_mA
    have hW_not_β : w2Sub 1 2 (by decide) ∉ β.vars := by
      by_cases hmB0 : rename s1Collapse4 mB = 0
      · rw [hmB0, zero_mul] at hcr_m
        have hβ0 : β = 0 := (mul_eq_zero.mp hcr_m.symm).resolve_left hmA_s1_ne
        rw [hβ0, vars_0]; exact Finset.notMem_empty _
      · have hβ_dvd : β ∣ rename s1Collapse4 mB :=
          hrelp.symm.dvd_of_dvd_mul_right ⟨rename s1Collapse4 mA, by linear_combination hcr_m⟩
        exact notMem_vars_of_dvd hmB0 hβ_dvd hW_not_mB
    rcases hnc with ⟨v, hv⟩ | ⟨v, hv⟩
    · exact hW_not_α ((Finset.mem_singleton.mp (hα_subW hv)) ▸ hv)
    · exact hW_not_β ((Finset.mem_singleton.mp (hβ_subW hv)) ▸ hv)
  obtain ⟨v, hv, hWv⟩ := hex_alive
  have hv5 : v ∈ ({bSub, w1Sub 1, w2Sub 1 2 (by decide), w2Sub 1 3 (by decide),
      w2Sub 2 3 (by decide)} : Finset NonTop4) :=
    (by decide : ∀ v ∈ ({w2Sub 1 2 (by decide), w2Sub 1 3 (by decide),
      w2Sub 2 3 (by decide)} : Finset NonTop4),
      v ∈ ({bSub, w1Sub 1, w2Sub 1 2 (by decide), w2Sub 1 3 (by decide),
        w2Sub 2 3 (by decide)} : Finset NonTop4)) v hv
  exact piMu_false_of_slot_alive h hα₂₃_ne hcop₂₃ hα₂₃_sub hβ₂₃_sub hnc₂₃
    hΛ23A hΛ23B hMA_ne hy0_MA hy0_MB hy1_MA hy1_MB hu3_MA hu3_MB hM_deg hMA_eq hMB_eq hv5 hWv

/-- **Strictly narrower Class `(A-nc)` residual (Subcase I completely eliminated):**
Supplies unconditional `f = μ(W)` Möbius in `W` alone, `Λ₂₃, Λ₁₃, Λ₁₂`, `Q₀ ∣ hS` (Subcase II),
the `T₀` factorization `Q₁ Q₂ Q₃ · (C_A, C_B)` with `(C_A, C_B) ≠ (0, 0)`, and the `H₂₃`
factorization `Q₁ · (M_A, M_B)` with `(M_A, M_B) ≠ (0, 0)` where all five slots
`{b, u₁, w₁₂, w₁₃, w₂₃}` are dead in `(M_A, M_B)` whenever `M_A ≠ 0`. -/
def GapLeafBetaClassAncSubcaseII (K : Type*) [Field K] : Prop :=
  ∀ P : MvPolynomial (Vertex 4) K, AllDegCandidate P → LevelInfStratum5c P →
    ¬ InRegimeI1 P → ¬ VanishFourS1Blocks P →
    rename s1Collapse4 (wronskianSub P (w3Sub 0)) = 0 →
    ∀ hS α β : MvPolynomial NonTop4 K,
      hS ≠ 0 → α ≠ 0 →
      (∀ q : MvPolynomial NonTop4 K, q ∣ α → q ∣ β → IsUnit q) →
      α.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4) →
      β.vars ⊆ ({w2Sub 1 2 (by decide)} : Finset NonTop4) →
      α.degreeOf (w2Sub 1 2 (by decide)) ≤ 1 →
      β.degreeOf (w2Sub 1 2 (by decide)) ≤ 1 →
      (α.vars.Nonempty ∨ β.vars.Nonempty) →
      rename s1Collapse4 (topASub P) = hS * α →
      rename s1Collapse4 (topBSub P) = hS * β →
      (rename shiftS1GraphEquiv α * X (w3Sub 0) + rename shiftS1GraphEquiv β) ∣ hS →
      clearTwoSlots pairCollapse23 (w3Sub 0) (w3Sub 1)
        (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topASub P) = 0 →
      clearTwoSlots pairCollapse23 (w3Sub 0) (w3Sub 1)
        (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topBSub P) = 0 →
      clearTwoSlots h13Collapse (w3Sub 0) (w3Sub 2)
        (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topASub P) = 0 →
      clearTwoSlots h13Collapse (w3Sub 0) (w3Sub 2)
        (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topBSub P) = 0 →
      clearTwoSlots h12Collapse (w3Sub 0) (w3Sub 3)
        (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topASub P) = 0 →
      clearTwoSlots h12Collapse (w3Sub 0) (w3Sub 3)
        (rename shiftS1ToH13 α) (rename shiftS1ToH13 β) (topBSub P) = 0 →
      ∀ CA CB MA MB : MvPolynomial NonTop4 K,
        (CA ≠ 0 ∨ CB ≠ 0) →
        clearOneSlot id (w3Sub 0) (rename shiftS1GraphEquiv α) (rename shiftS1GraphEquiv β)
          (rename tripleCollapse (topASub P)) =
            (rename shiftS1GraphEquiv α * X (w3Sub 1) + rename shiftS1GraphEquiv β) *
            (rename shiftS1GraphEquiv α * X (w3Sub 2) + rename shiftS1GraphEquiv β) *
            (rename shiftS1GraphEquiv α * X (w3Sub 3) + rename shiftS1GraphEquiv β) * CA →
        clearOneSlot id (w3Sub 0) (rename shiftS1GraphEquiv α) (rename shiftS1GraphEquiv β)
          (rename tripleCollapse (topBSub P)) =
            (rename shiftS1GraphEquiv α * X (w3Sub 1) + rename shiftS1GraphEquiv β) *
            (rename shiftS1GraphEquiv α * X (w3Sub 2) + rename shiftS1GraphEquiv β) *
            (rename shiftS1GraphEquiv α * X (w3Sub 3) + rename shiftS1GraphEquiv β) * CB →
        (MA ≠ 0 ∨ MB ≠ 0) →
        clearOneSlot pairCollapse23 (w3Sub 0)
          (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topASub P) =
            (rename shiftS1ToH23 α * X (w3Sub 1) + rename shiftS1ToH23 β) * MA →
        clearOneSlot pairCollapse23 (w3Sub 0)
          (rename shiftS1ToH23 α) (rename shiftS1ToH23 β) (topBSub P) =
            (rename shiftS1ToH23 α * X (w3Sub 1) + rename shiftS1ToH23 β) * MB →
        (MA ≠ 0 → ∀ v ∈ ({bSub, w1Sub 1, w2Sub 1 2 (by decide), w2Sub 1 3 (by decide),
            w2Sub 2 3 (by decide)} : Finset NonTop4),
          pderiv v MA * MB - MA * pderiv v MB = 0) →
        False

/-- **Strictly narrower reduction:** `GapLeafBetaClassAncSubcaseII K → GapLeafBetaClassAncNarrow K`. -/
theorem gapLeafBetaClassAncNarrow_of_subcaseII [Infinite K]
    (hII : GapLeafBetaClassAncSubcaseII K) : GapLeafBetaClassAncNarrow K := by
  intro P h h5c hnI1 hn4 hy0 hS α β hhS hα hcop hα_sub hβ_sub hnc hAeq hBeq
    hL23A hL23B hL13A hL13B hL12A hL12B _
  obtain ⟨hα_subW, hβ_subW, hα_W, hβ_W, CA, CB, hCAB_ne, _, _, _, hCA_eq, hCB_eq⟩ :=
    classAnc_mobius_and_t0_factor h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc
  obtain ⟨MA, MB, hMAB_ne, hy0_MA, hy0_MB, hy1_MA, hy1_MB, hu3_MA, hu3_MB, hM_deg, hMA_eq, hMB_eq⟩ :=
    classAnc_h23_lambdaPrime_factor h hα hcop hα_subW hβ_subW hL23A hL23B
  -- Eliminate Subcase I (`H₀ ≠ 0`) unconditionally, yielding `Q₀ ∣ hS`
  have hH₀_zero : clearOneSlot id (w3Sub 0) (rename shiftS1GraphEquiv α)
      (rename shiftS1GraphEquiv β) hS = 0 := by
    by_contra hne
    exact classAnc_subcaseI_false h hhS hα hAeq hBeq hcop hα_sub hβ_sub hnc hne
  have hQ0_dvd : (rename shiftS1GraphEquiv α * X (w3Sub 0) + rename shiftS1GraphEquiv β) ∣ hS := by
    have hα₀_ne : rename shiftS1GraphEquiv α ≠ 0 :=
      (map_ne_zero_iff _ (rename_injective _ shiftS1GraphEquiv.injective)).mpr hα
    have hcop₀ := coprime_rename_of_equiv shiftS1GraphEquiv hcop
    have hAS : rename s1Collapse4 (topASub P) ≠ 0 := hAeq ▸ mul_ne_zero hhS hα
    have hAdeg : (topASub P).degreeOf (w3Sub 0) ≤ 1 :=
      degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (h.multiAffine w)) _
    have hs1_deg : (rename s1Collapse4 (topASub P)).degreeOf (w3Sub 0) ≤ 1 := by
      have h1 := degreeOf_rename_le_of_unique_preimage s1Collapse4 (topASub P) (w3Sub 0)
        (by decide)
      have hfix : s1Collapse4 (w3Sub 0) = w3Sub 0 := by decide
      rw [hfix] at h1; exact h1.trans hAdeg
    have hhS_deg : hS.degreeOf (w3Sub 0) ≤ 1 :=
      (degreeOf_dvd_le hAS ⟨α, hAeq⟩ (w3Sub 0)).trans hs1_deg
    unfold clearOneSlot at hH₀_zero
    simp only [rename_id, AlgHom.id_apply] at hH₀_zero
    exact dvd_of_linear_graph_rel hα₀_ne hcop₀ hhS_deg (sub_eq_zero.mp hH₀_zero)
  -- Deadness of `{b, u₁, w₁₂, w₁₃, w₂₃}` on `Λ'` whenever `MA ≠ 0`
  have hdead5 : MA ≠ 0 → ∀ v ∈ ({bSub, w1Sub 1, w2Sub 1 2 (by decide), w2Sub 1 3 (by decide),
      w2Sub 2 3 (by decide)} : Finset NonTop4), pderiv v MA * MB - MA * pderiv v MB = 0 := by
    intro hMA_ne v hv
    by_contra hWv
    set α₂₃ := rename shiftS1ToH23 α
    set β₂₃ := rename shiftS1ToH23 β
    have hα₂₃_eq : α₂₃ = rename swapW12U2Equiv α :=
      rename_eq_of_eq_on_vars fun u hu ↦ by
        have huW : u = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hα_subW hu)
        subst huW; decide
    have hβ₂₃_eq : β₂₃ = rename swapW12U2Equiv β :=
      rename_eq_of_eq_on_vars fun u hu ↦ by
        have huW : u = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hβ_subW hu)
        subst huW; decide
    have hα₂₃_ne : α₂₃ ≠ 0 := by
      rw [hα₂₃_eq]; exact (map_ne_zero_iff _ (rename_injective _ swapW12U2Equiv.injective)).mpr hα
    have hcop₂₃ : ∀ q, q ∣ α₂₃ → q ∣ β₂₃ → IsUnit q := by
      rw [hα₂₃_eq, hβ₂₃_eq]; exact coprime_rename_of_equiv swapW12U2Equiv hcop
    have hα₂₃_sub : α₂₃.vars ⊆ ({w1Sub 2} : Finset NonTop4) := by
      intro u hu; rw [hα₂₃_eq] at hu
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (vars_rename swapW12U2Equiv α hu)
      have hwW : w = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hα_subW hw)
      subst hwW; decide
    have hβ₂₃_sub : β₂₃.vars ⊆ ({w1Sub 2} : Finset NonTop4) := by
      intro u hu; rw [hβ₂₃_eq] at hu
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (vars_rename swapW12U2Equiv β hu)
      have hwW : w = w2Sub 1 2 (by decide) := Finset.mem_singleton.mp (hβ_subW hw)
      subst hwW; decide
    have hnc₂₃ : α₂₃.vars.Nonempty ∨ β₂₃.vars.Nonempty := by
      rw [hα₂₃_eq, hβ₂₃_eq]
      rcases hnc with ⟨u, hu⟩ | ⟨u, hu⟩
      · exact Or.inl ⟨swapW12U2Equiv u, (mem_vars_rename_of_injective swapW12U2Equiv.injective α u).mpr hu⟩
      · exact Or.inr ⟨swapW12U2Equiv u, (mem_vars_rename_of_injective swapW12U2Equiv.injective β u).mpr hu⟩
    exact piMu_false_of_slot_alive h hα₂₃_ne hcop₂₃ hα₂₃_sub hβ₂₃_sub hnc₂₃
      hL23A hL23B hMA_ne hy0_MA hy0_MB hy1_MA hy1_MB hu3_MA hu3_MB hM_deg hMA_eq hMB_eq hv hWv
  exact hII P h h5c hnI1 hn4 hy0 hS α β hhS hα hcop hα_subW hβ_subW hα_W hβ_W hnc hAeq hBeq
    hQ0_dvd hL23A hL23B hL13A hL13B hL12A hL12B CA CB MA MB hCAB_ne hCA_eq hCB_eq hMAB_ne
    hMA_eq hMB_eq hdead5

end LeafBetaH2SubcaseIKill

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
