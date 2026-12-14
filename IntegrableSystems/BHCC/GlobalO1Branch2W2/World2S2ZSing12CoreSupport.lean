module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreCoordinates
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03RegAlg

/-! Actual eigen equations imply supportedness on the six-coordinate closures. -/

@[expose] public section

noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
open MvPolynomial Matrix
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
variable {K : Type*} [Field K] [Infinite K]

private theorem translation_of_eigen {rho lam : K} (hr : rho ≠ 0) (hl : lam ≠ 0)
    {P : MvPolynomial (Fin 15) K} {d : Fin 5}
    (hp : ∀ x, eval (J rho d *ᵥ x) P = lam * eval (J rho 2 *ᵥ x) P)
    (u : Fin 25 → K) (hu : J rho d *ᵥ u = 0) (y : Fin 15 → K) :
    eval (y + J rho 2 *ᵥ u) P = eval y P := by
  obtain ⟨x, hx⟩ := onto_2 hr y
  change J rho 2 *ᵥ x = y at hx
  have hleft : J rho d *ᵥ (x + u) = J rho d *ᵥ x := by
    rw [Matrix.mulVec_add, hu, add_zero]
  have hright : J rho 2 *ᵥ (x + u) = y + J rho 2 *ᵥ u := by
    rw [Matrix.mulVec_add, hx]
  have he := hp (x + u)
  rw [hleft, hright, hp x, hx] at he
  exact (mul_left_cancel₀ hl he).symm

private theorem vars_subset_of_translations {W : Finset (Fin 15)}
    {P : MvPolynomial (Fin 15) K}
    (hinv : ∀ y t, t ∈ coordinateKernel W → eval (y + t) P = eval y P) : P.vars ⊆ W := by
  classical
  intro v hv
  by_contra hnot
  have hp : killVarBT v P = P := by
    apply MvPolynomial.funext
    intro y
    rw [eval_killVarBT]
    have ht : Pi.single v (-y v) ∈ coordinateKernel W := by
      intro i hi
      have hne : i ≠ v := fun he ↦ hnot (he ▸ hi)
      simp [Pi.single_apply, hne, Ne.symm hne]
    have he := hinv y (Pi.single v (-y v)) ht
    have hpt : y + Pi.single v (-y v) = Function.update y v 0 := by
      funext i
      by_cases hi : i = v
      · subst i; simp
      · simp [Pi.single_apply, hi, Ne.symm hi]
    rwa [hpt] at he
  have hd : P.degreeOf v = 0 := by
    rw [← hp]
    exact degreeOf_killVarBT_self v P
  exact (mem_vars_iff_degreeOf_ne_zero.mp hv) hd

/-- Supportedness follows from the actual common-character pullback identities,
 using the explicit one-step kernel-image witnesses. -/
theorem eigen_support012 {rho lam : K} (hr : rho ≠ 0) (hl : lam ≠ 0)
    {P : MvPolynomial (Fin 15) K}
    (h0 : ∀ x, eval (J rho 0 *ᵥ x) P = lam * eval (J rho 2 *ᵥ x) P)
    (h1 : ∀ x, eval (J rho 1 *ᵥ x) P = lam * eval (J rho 2 *ᵥ x) P) :
    P.vars ⊆ W012 := by
  apply vars_subset_of_translations
  intro y t ht
  rw [← closurePre012_image hr t ht, ← add_assoc]
  exact (translation_of_eigen hr hl h1 (closurePre012_1 rho t)
    (closurePre012_1_ker hr t) _).trans
    (translation_of_eigen hr hl h0 (closurePre012_0 rho t)
      (closurePre012_0_ker hr t) y)

#print axioms eigen_support012

/-- Supportedness follows from the actual common-character pullback identities,
 using the explicit one-step kernel-image witnesses. -/
theorem eigen_support234 {rho lam : K} (hr : rho ≠ 0) (hl : lam ≠ 0)
    {P : MvPolynomial (Fin 15) K}
    (h3 : ∀ x, eval (J rho 3 *ᵥ x) P = lam * eval (J rho 2 *ᵥ x) P)
    (h4 : ∀ x, eval (J rho 4 *ᵥ x) P = lam * eval (J rho 2 *ᵥ x) P) :
    P.vars ⊆ W234 := by
  apply vars_subset_of_translations
  intro y t ht
  rw [← closurePre234_image hr t ht, ← add_assoc]
  exact (translation_of_eigen hr hl h4 (closurePre234_4 rho t)
    (closurePre234_4_ker hr t) _).trans
    (translation_of_eigen hr hl h3 (closurePre234_3 rho t)
      (closurePre234_3_ker hr t) y)

#print axioms eigen_support234

/-- The first linear graph normal on the symmetric tangent. -/
def sigmaOuter0 (a : K) : MvPolynomial (Fin 15) K := X 11 - C a * X 10

/-- The other linear graph normal on the symmetric tangent. -/
def sigmaOuter3 (a : K) : MvPolynomial (Fin 15) K := X 14 - C a * X 6

private theorem zero_of_missing_divisor {P L : MvPolynomial (Fin 15) K} {v : Fin 15}
    (hP : P.degreeOf v = 0) (hL : 1 ≤ L.degreeOf v) (hdiv : L ∣ P) : P = 0 := by
  by_contra hn
  obtain ⟨G, hG⟩ := hdiv
  have hmul : L * G ≠ 0 := by rw [← hG]; exact hn
  have hd := hP
  rw [hG, degreeOf_mul_eq (left_ne_zero_of_mul hmul) (right_ne_zero_of_mul hmul)] at hd
  omega

/-- The Lemma 6 product restriction vanishes identically on this six-slot closure. -/
theorem sigma_restriction_zero012 {P : MvPolynomial (Fin 15) K} (a : K)
    (hvars : P.vars ⊆ W012)
    (hdiv : sigmaOuter0 a * sigmaOuter3 a ∣ rename sigma12Slot P) :
    rename sigma12Slot P = 0 := by
  have hnot : (11 : Fin 15) ∉ (rename sigma12Slot P).vars := by
    intro hv
    obtain ⟨w, hw, he⟩ := mem_vars_rename sigma12Slot P hv
    have hW := hvars hw
    fin_cases w <;> simp_all [W012, sigma12Slot]
  have hd : (rename sigma12Slot P).degreeOf 11 = 0 := by
    by_contra hn
    exact hnot (mem_vars_iff_degreeOf_ne_zero.mpr hn)
  have hL : 1 ≤ (sigmaOuter0 a).degreeOf 11 := by
    have hm : Finsupp.single (11 : Fin 15) 1 ∈ (sigmaOuter0 a).support :=
      mem_support_iff.mpr (by simp [sigmaOuter0])
    simpa using le_degreeOf_of_mem_support 11 hm
  exact zero_of_missing_divisor hd hL
    (dvd_trans (dvd_mul_right _ _) hdiv)

#print axioms sigma_restriction_zero012

/-- The Lemma 6 product restriction vanishes identically on this six-slot closure. -/
theorem sigma_restriction_zero234 {P : MvPolynomial (Fin 15) K} (a : K)
    (hvars : P.vars ⊆ W234)
    (hdiv : sigmaOuter0 a * sigmaOuter3 a ∣ rename sigma12Slot P) :
    rename sigma12Slot P = 0 := by
  have hnot : (14 : Fin 15) ∉ (rename sigma12Slot P).vars := by
    intro hv
    obtain ⟨w, hw, he⟩ := mem_vars_rename sigma12Slot P hv
    have hW := hvars hw
    fin_cases w <;> simp_all [W234, sigma12Slot]
  have hd : (rename sigma12Slot P).degreeOf 14 = 0 := by
    by_contra hn
    exact hnot (mem_vars_iff_degreeOf_ne_zero.mpr hn)
  have hL : 1 ≤ (sigmaOuter3 a).degreeOf 14 := by
    have hm : Finsupp.single (14 : Fin 15) 1 ∈ (sigmaOuter3 a).support :=
      mem_support_iff.mpr (by simp [sigmaOuter3])
    simpa using le_degreeOf_of_mem_support 14 hm
  exact zero_of_missing_divisor hd hL
    (dvd_trans (dvd_mul_left _ _) hdiv)

#print axioms sigma_restriction_zero234

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
