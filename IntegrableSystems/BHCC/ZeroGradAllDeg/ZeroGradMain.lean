module

public import IntegrableSystems.BHCC.ZeroGradAllDeg.ProperZeroAllDeg
public import IntegrableSystems.BHCC.E1ImpliesE3

/-!
# Complete All-Degree Zero-Gradient Regular Constant Background Exclusion (`ZeroGradMain.lean`)

Unconditionally excludes **100% of zero-gradient regular constant backgrounds** (`r ∈ K^4 \ (Kˣ)^4`,
equivalently `∃ v : Vertex 4, ∂_v P(t, …, t) = 0`) in **ALL degrees `d ≤ 16`**!

Exports:
1. `false_of_normalized_zeroGrad_allDeg`: over `[Field K] [CharZero K]`, any normalized multiaffine
   `Consistent5` polynomial `P` with `eval 0 P = 0`, `∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v)`,
   and `∃ i : Fin 4, r i = 0` cannot be both `Irreducible` and full-support.
2. `false_of_consistent5_zeroGrad_allDeg`: over `[Field K] [CharZero K]`, any irreducible,
   full-support, multiaffine `Consistent5` polynomial `P` admitting a regular constant root `t`
   (`polyFn P (fun _ ↦ t) = 0`, `eval (fun _ ↦ t) (pderiv top4V P) ≠ 0`) with at least one
   vanishing partial derivative (`∃ v : Vertex 4, eval (fun _ ↦ t) (pderiv v P) = 0`) yields `False`.
3. `all_pderiv_ne_zero_at_regular_constantRoot`: positive contrapositive — at EVERY regular
   constant root `t` of an irreducible, full-support, multiaffine `Consistent5` polynomial `P`,
   ALL 16 partial derivatives `∂_v P(t, …, t)` are nonzero (forcing `r ∈ (Kˣ)^4`!).
4. `not_isBHCCPoly_of_zeroGrad_constantRoot`: over `[Field K] [IsAlgClosed K] [CharZero K]`,
   no `IsBHCCPoly P` admits a regular constant root with a vanishing partial derivative.

Zero `sorry`, zero `admit`, zero `native_decide`; standard axioms `[propext, Classical.choice,
Quot.sound]` only.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.ZeroGradAllDeg

open Cube MvPolynomial ConstantGradient PolynomialSource
  IntegrableSystems.BHCC IntegrableSystems.BHCC.QuadricCert

section ZeroGradMain

variable {K : Type*} [Field K]

/-- **Normalized All-Degree Zero-Gradient Exclusion:**
Combines `all_zero_corner_allDeg_false` (`r = 0`) and `proper_zero_allDeg_false` (all 14
proper-zero strata) to exclude the entire union of coordinate hyperplanes `r ∈ K^4 \ (Kˣ)^4`
in ALL degrees `d ≤ 16` over any field of characteristic zero. -/
theorem false_of_normalized_zeroGrad_allDeg [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0) {r : Fin 4 → K}
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    (hirr : Irreducible P) (hsupp : ∀ v : Vertex 4, v ∈ P.vars)
    (hhasZero : ∃ i : Fin 4, r i = 0) :
    False := by
  by_cases hhasNonZero : ∃ i : Fin 4, r i ≠ 0
  · exact proper_zero_allDeg_false hP hc h0 hg hirr hsupp hhasZero hhasNonZero
  · push Not at hhasNonZero
    have hr0 : r = fun _ ↦ (0 : K) := funext hhasNonZero
    subst hr0
    exact all_zero_corner_allDeg_false hP hc h0 hg hirr hsupp

/-- **Unnormalized All-Degree Zero-Gradient Exclusion:**
Over any field `K` of characteristic zero, NO irreducible, full-support, multiaffine `Consistent5`
polynomial `P` (of ANY degree `d ≤ 16`) admits a regular constant root `t`
(`polyFn P (fun _ ↦ t) = 0`, `eval (fun _ ↦ t) (pderiv top4V P) ≠ 0`) at which some partial
derivative vanishes (`∃ v : Vertex 4, eval (fun _ ↦ t) (pderiv v P) = 0`). -/
theorem false_of_consistent5_zeroGrad_allDeg [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P))
    (hirr : Irreducible P) (hsupp : ∀ v : Vertex 4, v ∈ P.vars)
    {t : K} (hroot : polyFn P (fun _ ↦ t) = 0)
    (hreg : eval (fun _ ↦ t) (pderiv top4V P) ≠ 0)
    (hzeroGrad : ∃ v : Vertex 4, eval (fun _ ↦ t) (pderiv v P) = 0) :
    False := by
  obtain ⟨r, Q, hQ_ma, hQ_cons, hQ_root, hQ_grad, hQ_irr, hQ_supp, hQ_nonzero⟩ :=
    exists_normalized_allDeg hP hc hroot hreg
  have hhasZero : ∃ i : Fin 4, r i = 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨v, hv⟩ := hzeroGrad
    exact hQ_nonzero.mpr hall v hv
  exact false_of_normalized_zeroGrad_allDeg hQ_ma hQ_cons hQ_root hQ_grad
    (hQ_irr hirr) (hQ_supp hsupp) hhasZero

/-- **Positive Contrapositive (Torus Forcing):**
At EVERY regular constant root `t` of an irreducible, full-support, multiaffine `Consistent5`
polynomial `P` over a field of characteristic zero, ALL 16 partial derivatives `∂_v P(t, …, t)`
are nonzero (so the normalized Segre gradient vector lies strictly inside the torus `(Kˣ)^4`). -/
theorem all_pderiv_ne_zero_at_regular_constantRoot [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P))
    (hirr : Irreducible P) (hsupp : ∀ v : Vertex 4, v ∈ P.vars)
    {t : K} (hroot : polyFn P (fun _ ↦ t) = 0)
    (hreg : eval (fun _ ↦ t) (pderiv top4V P) ≠ 0) :
    ∀ v : Vertex 4, eval (fun _ ↦ t) (pderiv v P) ≠ 0 := by
  intro v hv
  exact false_of_consistent5_zeroGrad_allDeg hP hc hirr hsupp hroot hreg ⟨v, hv⟩

/-- **Top-Level BHCC Theorem:**
Over any algebraically closed field `K` of characteristic zero, NO `IsBHCCPoly P` (of ANY degree
`d ≤ 16`) admits a regular constant root `t` with a vanishing partial derivative. -/
theorem not_isBHCCPoly_of_zeroGrad_constantRoot [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K}
    {t : K} (hroot : polyFn P (fun _ ↦ t) = 0)
    (hreg : eval (fun _ ↦ t) (pderiv top4V P) ≠ 0)
    (hzeroGrad : ∃ v : Vertex 4, eval (fun _ ↦ t) (pderiv v P) = 0) :
    ¬ IsBHCCPoly P := by
  intro hbhcc
  rcases isBHCCPoly_iff_without_e3.mp hbhcc with ⟨hma, hall, hirr, hcons, _⟩
  exact false_of_consistent5_zeroGrad_allDeg hma hcons hirr hall hroot hreg hzeroGrad

end ZeroGradMain

end IntegrableSystems.BHCC.ZeroGradAllDeg
