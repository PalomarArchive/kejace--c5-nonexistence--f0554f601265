module

public import IntegrableSystems.BHCC.ZeroGradAllDeg.ProperZeroOrbits3

/-!
# All-Degree Proper-Zero Strata Exclusion (`ProperZeroAllDeg.lean`)

Assembles all 8 reversal orbits (`Z = {0}, {1}, {0,1}, {0,2}, {0,3}, {1,2}, {0,1,2}, {0,2,3}`)
together with coordinate reversal (`revAlgEquiv`), strong induction over all homogeneous jet
orders `n ≥ 1`, and the master factorization obstruction (`false_of_phiPart_indep_var`) to prove:

> Over any field `K` of characteristic zero (`[Field K] [CharZero K]`), NO irreducible,
> full-support, multiaffine `Consistent5` polynomial `P` of ANY degree `d ≤ 16` admits a
> normalized regular constant root `eval 0 P = 0`, `eval 0 (pderiv v P) = segreGrad r (vtxBit v)`
> whose Segre gradient vector `r : Fin 4 → K` lies in any of the **14 proper-zero strata**
> (`(∃ i, r i = 0) ∧ (∃ j, r j ≠ 0)`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.ZeroGradAllDeg

open Cube MvPolynomial ConstantGradient PolynomialSource
  IntegrableSystems.BHCC IntegrableSystems.BHCC.QuadricCert

section ProperZeroAllDeg

variable {K : Type*} [Field K]

/-- Strong-induction closure for ANY nonempty zero-gradient stratum `Z`:
if the inductive step holds for every `n ≥ 2`, then `∀ n ≥ 1, ∀ v, ¬inSZ Z v → (phiPart P n).degreeOf v = 0`,
which immediately yields `False` via `false_of_phiPart_indep_var` at `v₀ = fun _ ↦ false`! -/
theorem proper_zero_orbit_false [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1)
    (h0 : eval 0 P = 0) {r : Fin 4 → K}
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    (hirr : Irreducible P) (hsupp : ∀ v : Vertex 4, v ∈ P.vars)
    {Z : Finset (Fin 4)} (hZne : Z.Nonempty) (hZ0 : ∀ k ∈ Z, r k = 0)
    (hstep : ∀ n : ℕ, 2 ≤ n →
      (∀ m, 1 ≤ m → m < n → ∀ v, ¬inSZ Z v → (phiPart P m).degreeOf v = 0) →
      ∀ v, ¬inSZ Z v → (phiPart P n).degreeOf v = 0) :
    False := by
  have hgtop : eval 0 (pderiv top4V P) = 1 := by
    rw [hg top4V, show vtxBit top4V = 15 by rw [← vtx_top, vtxBit_vtx], segreGrad_top]
  have hall : ∀ n : ℕ, 1 ≤ n → ∀ v, ¬inSZ Z v → (phiPart P n).degreeOf v = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn1
      by_cases hn2 : 2 ≤ n
      · exact hstep n hn2 (fun m hm1 hmn ↦ ih m hmn hm1)
      · have hn_eq1 : n = 1 := by omega
        subst hn_eq1
        exact fun v hv ↦ degreeOf_phiPart_one_zero_of_not_inSZ hg hZ0 hv
  have hv0_not : ¬inSZ Z (fun _ : Fin 4 ↦ false) := by
    intro h
    obtain ⟨k, hk⟩ := hZne
    exact Bool.noConfusion (h.2 k hk)
  exact false_of_phiPart_indep_var hP h0 hgtop hirr hsupp
    (v₀ := fun _ : Fin 4 ↦ false) (by decide) (fun n hn ↦ hall n hn _ hv0_not)

/-- Reversal transport: if the reversed polynomial `revAlgEquiv P` with Segre gradient `r ∘ Fin.rev`
is impossible, then `P` with Segre gradient `r` is impossible. -/
private theorem false_of_rev {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0) {r : Fin 4 → K}
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    (hirr : Irreducible P) (hsupp : ∀ v : Vertex 4, v ∈ P.vars)
    (hrev : (∀ v, (revAlgEquiv P).degreeOf v ≤ 1) →
      Consistent5 (polyFn (revAlgEquiv P)) →
      eval 0 (revAlgEquiv P) = 0 →
      (∀ v, eval 0 (pderiv v (revAlgEquiv P)) = segreGrad (r ∘ Fin.rev) (vtxBit v)) →
      Irreducible (revAlgEquiv P) →
      (∀ v : Vertex 4, v ∈ (revAlgEquiv P).vars) → False) :
    False :=
  hrev (fun v ↦ by rw [degreeOf_revAlgEquiv]; exact hP _)
    (consistent5_revAlgEquiv hc)
    (eval_zero_revAlgEquiv h0)
    (grad_revAlgEquiv hg)
    (irreducible_revAlgEquiv hirr)
    (vars_revAlgEquiv hsupp)

/-- **All-Degree Proper-Zero Exclusion (`proper_zero_allDeg_false`):**
Over any field `K` of characteristic zero, NO irreducible, full-support, multiaffine `Consistent5`
polynomial `P` (of ANY degree `d ≤ 16`) admits a normalized regular constant root whose Segre
gradient `r : Fin 4 → K` has at least one zero coordinate and at least one nonzero coordinate
(covering all 14 proper-zero strata). -/
theorem proper_zero_allDeg_false [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0) {r : Fin 4 → K}
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    (hirr : Irreducible P) (hsupp : ∀ v : Vertex 4, v ∈ P.vars)
    (hhasZero : ∃ i : Fin 4, r i = 0)
    (hhasNonZero : ∃ i : Fin 4, r i ≠ 0) :
    False := by
  by_cases hr0 : r 0 = 0 <;> by_cases hr1 : r 1 = 0 <;>
  by_cases hr2 : r 2 = 0 <;> by_cases hr3 : r 3 = 0
  · -- (0, 0, 0, 0): ruled out by `hhasNonZero`
    obtain ⟨i, hi⟩ := hhasNonZero
    fin_cases i <;> contradiction
  · -- Z = {0, 1, 2}
    exact proper_zero_orbit_false hP h0 hg hirr hsupp (Z := {0, 1, 2}) (by decide)
      (fun k hk ↦ by fin_cases k <;> simp_all)
      (fun n hn2 hIH ↦ orbit_Z012_step hP hc h0 hg hr0 hr1 hr2 hr3 hn2 hIH)
  · -- Z = {0, 1, 3} -> reverse -> Z = {0, 2, 3}
    refine false_of_rev hP hc h0 hg hirr hsupp fun hP' hc' h0' hg' hirr' hsupp' ↦ ?_
    exact proper_zero_orbit_false hP' h0' hg' hirr' hsupp' (Z := {0, 2, 3}) (by decide)
      (fun k hk ↦ by fin_cases k <;> simp_all [Function.comp_def, Fin.rev])
      (fun n hn2 hIH ↦ orbit_Z023_step hP' hc' h0' hg' hr3 hr2 hr1 hr0 hn2 hIH)
  · -- Z = {0, 1}
    exact proper_zero_orbit_false hP h0 hg hirr hsupp (Z := {0, 1}) (by decide)
      (fun k hk ↦ by fin_cases k <;> simp_all)
      (fun n hn2 hIH ↦ orbit_Z01_step hP hc h0 hg hr0 hr1 hr2 hr3 hn2 hIH)
  · -- Z = {0, 2, 3}
    exact proper_zero_orbit_false hP h0 hg hirr hsupp (Z := {0, 2, 3}) (by decide)
      (fun k hk ↦ by fin_cases k <;> simp_all)
      (fun n hn2 hIH ↦ orbit_Z023_step hP hc h0 hg hr0 hr1 hr2 hr3 hn2 hIH)
  · -- Z = {0, 2}
    exact proper_zero_orbit_false hP h0 hg hirr hsupp (Z := {0, 2}) (by decide)
      (fun k hk ↦ by fin_cases k <;> simp_all)
      (fun n hn2 hIH ↦ orbit_Z02_step hP hc h0 hg hr0 hr1 hr2 hr3 hn2 hIH)
  · -- Z = {0, 3}
    exact proper_zero_orbit_false hP h0 hg hirr hsupp (Z := {0, 3}) (by decide)
      (fun k hk ↦ by fin_cases k <;> simp_all)
      (fun n hn2 hIH ↦ orbit_Z03_step hP hc h0 hg hr0 hr1 hr2 hr3 hn2 hIH)
  · -- Z = {0}
    exact proper_zero_orbit_false hP h0 hg hirr hsupp (Z := {0}) (by decide)
      (fun k hk ↦ by fin_cases k <;> simp_all)
      (fun n hn2 hIH ↦ orbit_Z0_step hP hc h0 hg hr0 hr1 hr2 hr3 hn2 hIH)
  · -- Z = {1, 2, 3} -> reverse -> Z = {0, 1, 2}
    refine false_of_rev hP hc h0 hg hirr hsupp fun hP' hc' h0' hg' hirr' hsupp' ↦ ?_
    exact proper_zero_orbit_false hP' h0' hg' hirr' hsupp' (Z := {0, 1, 2}) (by decide)
      (fun k hk ↦ by fin_cases k <;> simp_all [Function.comp_def, Fin.rev])
      (fun n hn2 hIH ↦ orbit_Z012_step hP' hc' h0' hg' hr3 hr2 hr1 hr0 hn2 hIH)
  · -- Z = {1, 2}
    exact proper_zero_orbit_false hP h0 hg hirr hsupp (Z := {1, 2}) (by decide)
      (fun k hk ↦ by fin_cases k <;> simp_all)
      (fun n hn2 hIH ↦ orbit_Z12_step hP hc h0 hg hr0 hr1 hr2 hr3 hn2 hIH)
  · -- Z = {1, 3} -> reverse -> Z = {0, 2}
    refine false_of_rev hP hc h0 hg hirr hsupp fun hP' hc' h0' hg' hirr' hsupp' ↦ ?_
    exact proper_zero_orbit_false hP' h0' hg' hirr' hsupp' (Z := {0, 2}) (by decide)
      (fun k hk ↦ by fin_cases k <;> simp_all [Function.comp_def, Fin.rev])
      (fun n hn2 hIH ↦ orbit_Z02_step hP' hc' h0' hg' hr3 hr2 hr1 hr0 hn2 hIH)
  · -- Z = {1}
    exact proper_zero_orbit_false hP h0 hg hirr hsupp (Z := {1}) (by decide)
      (fun k hk ↦ by fin_cases k <;> simp_all)
      (fun n hn2 hIH ↦ orbit_Z1_step hP hc h0 hg hr0 hr1 hr2 hr3 hn2 hIH)
  · -- Z = {2, 3} -> reverse -> Z = {0, 1}
    refine false_of_rev hP hc h0 hg hirr hsupp fun hP' hc' h0' hg' hirr' hsupp' ↦ ?_
    exact proper_zero_orbit_false hP' h0' hg' hirr' hsupp' (Z := {0, 1}) (by decide)
      (fun k hk ↦ by fin_cases k <;> simp_all [Function.comp_def, Fin.rev])
      (fun n hn2 hIH ↦ orbit_Z01_step hP' hc' h0' hg' hr3 hr2 hr1 hr0 hn2 hIH)
  · -- Z = {2} -> reverse -> Z = {1}
    refine false_of_rev hP hc h0 hg hirr hsupp fun hP' hc' h0' hg' hirr' hsupp' ↦ ?_
    exact proper_zero_orbit_false hP' h0' hg' hirr' hsupp' (Z := {1}) (by decide)
      (fun k hk ↦ by fin_cases k <;> simp_all [Function.comp_def, Fin.rev])
      (fun n hn2 hIH ↦ orbit_Z1_step hP' hc' h0' hg' hr3 hr2 hr1 hr0 hn2 hIH)
  · -- Z = {3} -> reverse -> Z = {0}
    refine false_of_rev hP hc h0 hg hirr hsupp fun hP' hc' h0' hg' hirr' hsupp' ↦ ?_
    exact proper_zero_orbit_false hP' h0' hg' hirr' hsupp' (Z := {0}) (by decide)
      (fun k hk ↦ by fin_cases k <;> simp_all [Function.comp_def, Fin.rev])
      (fun n hn2 hIH ↦ orbit_Z0_step hP' hc' h0' hg' hr3 hr2 hr1 hr0 hn2 hIH)
  · -- (≠0, ≠0, ≠0, ≠0): ruled out by `hhasZero`
    obtain ⟨i, hi⟩ := hhasZero
    fin_cases i <;> contradiction

end ProperZeroAllDeg

end IntegrableSystems.BHCC.ZeroGradAllDeg
