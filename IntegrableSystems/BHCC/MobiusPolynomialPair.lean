module

public import IntegrableSystems.BHCC.Spec
public import IntegrableSystems.Algebra.AffineFractionPair

/-!
# Polynomial pairs for coordinatewise Möbius substitution

The general denominator-clearing API retains exactly the original input pole conditions.
No degree bound on the substituted polynomial is needed.
-/

@[expose] public section

namespace IntegrableSystems.BHCC

open MvPolynomial PolynomialFractionClearing

variable {K ι : Type*} [Field K]

/-- The numerator of the Möbius map assigned to one coordinate. -/
noncomputable def mobiusNumerator (g : ι → GL (Fin 2) K) (i : ι) : MvPolynomial ι K :=
  C (g i 0 0) * X i + C (g i 0 1)

/-- The denominator of the Möbius map assigned to one coordinate. -/
noncomputable def mobiusDenominator (g : ι → GL (Fin 2) K) (i : ι) : MvPolynomial ι K :=
  C (g i 1 0) * X i + C (g i 1 1)

/-- Original non-poles make the polynomial input denominators units. -/
theorem mobiusDenominator_eval_unit (g : ι → GL (Fin 2) K) (x : ι → K)
    (hx : ∀ i, NonPole (g i) (x i)) (i : ι) : IsUnit (eval x (mobiusDenominator g i)) := by
  simpa [mobiusDenominator, NonPole] using (isUnit_iff_ne_zero.mpr (hx i))

/-- The polynomial input pair evaluates to the declared Möbius value. -/
theorem mobiusNumerator_eval (g : ι → GL (Fin 2) K) (x : ι → K)
    (hx : ∀ i, NonPole (g i) (x i)) (i : ι) :
    eval x (mobiusNumerator g i) = eval x (mobiusDenominator g i) * mob (g i) (x i) := by
  simp only [mobiusNumerator, mobiusDenominator, map_add, map_mul, eval_C, eval_X, mob]
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ (hx i)]

variable [Fintype ι]

/-- A polynomial pair representing an arbitrary polynomial after Möbius substitution. -/
noncomputable def mobiusPolynomialPair (g : ι → GL (Fin 2) K) (P : MvPolynomial ι K) :
    MvPolynomial ι K × MvPolynomial ι K :=
  evaluatedPair P C (mobiusNumerator g) (mobiusDenominator g)

/-- The denominator stays nonzero and the numerator is the correctly cleared evaluation. -/
theorem mobiusPolynomialPair_spec (g : ι → GL (Fin 2) K) (P : MvPolynomial ι K)
    (x : ι → K) (hx : ∀ i, NonPole (g i) (x i)) :
    eval x (mobiusPolynomialPair g P).2 ≠ 0 ∧
      eval x (mobiusPolynomialPair g P).1 =
        eval x (mobiusPolynomialPair g P).2 * eval (fun i ↦ mob (g i) (x i)) P := by
  have hs := evaluatedPair_spec P C (eval x) (mobiusNumerator g) (mobiusDenominator g)
    (fun i ↦ mob (g i) (x i)) (mobiusDenominator_eval_unit g x hx) (mobiusNumerator_eval g x hx)
  have hC : (eval x).comp C = RingHom.id K := by ext; simp
  exact ⟨hs.1.ne_zero, by simpa only [mobiusPolynomialPair, hC, eval₂_id] using hs.2⟩

/-- Compose a rational edge potential with two coordinatewise Möbius maps. -/
noncomputable def RatFun2.compMobius (φ : RatFun2 K) (g : Fin 2 → GL (Fin 2) K) : RatFun2 K :=
  let pair := cornerPair φ.den φ.num C (mobiusNumerator g) (mobiusDenominator g)
  ⟨pair.1, pair.2⟩

/-- Composition introduces no potential pole on the original Möbius input chart. -/
theorem RatFun2.compMobius_den_ne_zero_iff (φ : RatFun2 K) (g : Fin 2 → GL (Fin 2) K)
    (p : Fin 2 → K) (hp : ∀ i, NonPole (g i) (p i)) :
    MvPolynomial.eval p (φ.compMobius g).den ≠ 0 ↔
      MvPolynomial.eval (fun i ↦ mob (g i) (p i)) φ.den ≠ 0 := by
  have hs := cornerPair_den_unit_iff φ.den φ.num C (MvPolynomial.eval p)
    (mobiusNumerator g) (mobiusDenominator g) (fun i ↦ mob (g i) (p i))
    (mobiusDenominator_eval_unit g p hp) (mobiusNumerator_eval g p hp)
  have hC : (MvPolynomial.eval p).comp C = RingHom.id K := by ext; simp
  simpa only [RatFun2.compMobius, hC, eval₂_id, isUnit_iff_ne_zero] using hs

/-- The composed polynomial pair evaluates to the original rational potential after substitution. -/
theorem RatFun2.compMobius_eval (φ : RatFun2 K) (g : Fin 2 → GL (Fin 2) K)
    (p : Fin 2 → K) (hp : ∀ i, NonPole (g i) (p i))
    (hd : MvPolynomial.eval (fun i ↦ mob (g i) (p i)) φ.den ≠ 0) :
    MvPolynomial.eval p (φ.compMobius g).num / MvPolynomial.eval p (φ.compMobius g).den =
      MvPolynomial.eval (fun i ↦ mob (g i) (p i)) φ.num /
        MvPolynomial.eval (fun i ↦ mob (g i) (p i)) φ.den := by
  apply (div_eq_iff ((φ.compMobius_den_ne_zero_iff g p hp).mpr hd)).mpr
  have hs := cornerPair_equation_iff φ.den φ.num C (MvPolynomial.eval p)
    (mobiusNumerator g) (mobiusDenominator g) (fun i ↦ mob (g i) (p i))
    (mobiusDenominator_eval_unit g p hp) (mobiusNumerator_eval g p hp)
    (MvPolynomial.eval (fun i ↦ mob (g i) (p i)) φ.num /
        MvPolynomial.eval (fun i ↦ mob (g i) (p i)) φ.den)
  have hC : (MvPolynomial.eval p).comp C = RingHom.id K := by ext; simp
  have hz : MvPolynomial.eval (fun i ↦ mob (g i) (p i)) φ.den *
      (MvPolynomial.eval (fun i ↦ mob (g i) (p i)) φ.num /
        MvPolynomial.eval (fun i ↦ mob (g i) (p i)) φ.den) =
        MvPolynomial.eval (fun i ↦ mob (g i) (p i)) φ.num := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hd]
  have he := hs.mpr (by simpa only [hC, eval₂_id] using hz)
  simpa only [RatFun2.compMobius, mul_comm] using he

end IntegrableSystems.BHCC
