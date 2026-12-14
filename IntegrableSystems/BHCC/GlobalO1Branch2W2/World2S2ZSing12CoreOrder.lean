module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreHyperplane
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreLowDegree
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreQuadratic

/-! Order bounds from the two zero pullbacks and the actual graph tangent restrictions. -/

@[expose] public section

noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
open MvPolynomial
variable {K : Type*} [Field K]

/-- The first graph tangent supplied by Lemma 6, including the symmetric equations. -/
def Tangent01 (rho : K) (y : Fin 15 → K) : Prop :=
  y 1 = y 2 ∧ y 6 = y 8 ∧ y 7 = y 9 ∧ y 11 = y 12 ∧
    y 14 = (1 + rho) * y 8 ∧ y 13 = (1 + rho) * y 7

/-- The second graph tangent supplied by Lemma 6. -/
def Tangent23 (rho : K) (y : Fin 15 → K) : Prop :=
  y 3 = y 4 ∧ y 6 = y 7 ∧ y 8 = y 9 ∧ y 13 = y 14 ∧
    y 11 = (1 + rho) * y 8 ∧ y 12 = (1 + rho) * y 7

/-- The symmetric tangent used in the constant-phi fourth-order cancellation. -/
def Tangent12 (y : Fin 15 → K) : Prop :=
  y 2 = y 3 ∧ y 5 = y 6 ∧ y 9 = y 10 ∧ y 12 = y 13

private def lift01 (rho : K) (y : Fin 9 → K) : Fin 15 → K :=
  ![y 0, y 2, y 2, y 3, y 4, y 6 - 1 / rho, y 6, y 5, y 6, y 5,
    y 7 - rho * y 5 - 1, y 7, y 7, (1 + rho) * y 5, (1 + rho) * y 6]

private def lift23 (rho : K) (y : Fin 9 → K) : Fin 15 → K :=
  ![y 0, y 1, y 2, y 3, y 3, (y 8 - y 5 - 1) / rho, y 5, y 5, y 6, y 6,
    y 6 - 1, (1 + rho) * y 6, (1 + rho) * y 5, y 8, y 8]

private def lift12 (y : Fin 9 → K) : Fin 15 → K :=
  ![y 0, y 1, y 2, y 2, y 4, 0, 0, y 5, y 6, 0, 0, 1, y 7, y 7, 1]

/-- The factors can be cancelled on the first graph tangent by an explicit lift
 on which both factors equal one. No generic-point cancellation is needed. -/
theorem quotient_tangent01 {rho : K} (hr : rho ≠ 0)
    {P : MvPolynomial (Fin 15) K} {Q : MvPolynomial (Fin 9) K}
    (hP : P = L1 rho * L3 rho * rename remainingSlot Q)
    (h01 : ∀ y, Tangent01 rho y → eval y P = 0) :
    ∀ y, eval (sub01 rho y) Q = 0 := by
  intro y
  have h1 : eval (lift01 rho y) (L1 rho) = 1 := by simp [lift01, L1]
  have h3 : eval (lift01 rho y) (L3 rho) = 1 := by
    simp [lift01, L3]
    field_simp [hr]
    <;> ring
  have hv := h01 (lift01 rho y) (by simp [lift01, Tangent01])
  rw [hP, map_mul, map_mul, h1, h3, one_mul, one_mul, eval_rename] at hv
  have hc : lift01 rho y ∘ remainingSlot = sub01 rho y := by
    funext i
    fin_cases i <;> rfl
  rwa [hc] at hv

/-- Explicit factor cancellation on the second graph tangent, uniformly in nonzero rho. -/
theorem quotient_tangent23 {rho : K} (hr : rho ≠ 0)
    {P : MvPolynomial (Fin 15) K} {Q : MvPolynomial (Fin 9) K}
    (hP : P = L1 rho * L3 rho * rename remainingSlot Q)
    (h23 : ∀ y, Tangent23 rho y → eval y P = 0) :
    ∀ y, eval (sub23 rho y) Q = 0 := by
  intro y
  have h1 : eval (lift23 rho y) (L1 rho) = 1 := by simp [lift23, L1]; ring
  have h3 : eval (lift23 rho y) (L3 rho) = 1 := by
    simp [lift23, L3]
    field_simp [hr]
    <;> ring
  have hv := h23 (lift23 rho y) (by simp [lift23, Tangent23])
  rw [hP, map_mul, map_mul, h1, h3, one_mul, one_mul, eval_rename] at hv
  have hc : lift23 rho y ∘ remainingSlot = sub23 rho y := by
    funext i
    fin_cases i <;> rfl
  rwa [hc] at hv

/-- At rho=-1 the two factors restrict to the two free outer lag coordinates. -/
theorem quotient_tangent12
    {P : MvPolynomial (Fin 15) K} {Q : MvPolynomial (Fin 9) K}
    (hP : P = L1 (-1) * L3 (-1) * rename remainingSlot Q)
    (h12 : ∀ y, Tangent12 y → eval y P = 0) :
    ∀ y, eval (sub12 y) Q = 0 := by
  intro y
  have h1 : eval (lift12 y) (L1 (-1)) = 1 := by simp [lift12, L1]
  have h3 : eval (lift12 y) (L3 (-1)) = 1 := by simp [lift12, L3]
  have hv := h12 (lift12 y) (by simp [lift12, Tangent12])
  rw [hP, map_mul, map_mul, h1, h3, one_mul, one_mul, eval_rename] at hv
  have hc : lift12 y ∘ remainingSlot = sub12 y := by
    funext i
    fin_cases i <;> rfl
  rwa [hc] at hv

/-- Every nonzero multiaffine homogeneous form with the two zero pullbacks and
 Lemma 6 graph tangent restrictions has degree at least four, for every nonzero rho. -/
theorem order_ge_four_of_tangents [Infinite K] {rho : K} (hr : rho ≠ 0)
    {P : MvPolynomial (Fin 15) K} {r : ℕ} (hP : P ≠ 0)
    (hma : ∀ v, P.degreeOf v ≤ 1) (hh : P.IsHomogeneous r)
    (hp1 : RegCascade.pull (J rho 1) P = 0)
    (hp3 : RegCascade.pull (J rho 3) P = 0)
    (h01 : ∀ y, Tangent01 rho y → eval y P = 0)
    (h23 : ∀ y, Tangent23 rho y → eval y P = 0) : 4 ≤ r := by
  obtain ⟨Q, hQ, hmaQ, hhQ⟩ := homogeneous_factor_of_zero_pullbacks hr hP hma hh hp1 hp3
  have hQ01 := quotient_tangent01 hr hQ h01
  have hQ23 := quotient_tangent23 hr hQ h23
  by_contra hn
  have hlow : r - 2 = 0 ∨ r - 2 = 1 := by omega
  have hz : Q = 0 := by
    rcases hlow with he | he
    · exact homogeneous_zero_quotient_kill rho (he ▸ hhQ) hQ01
    · exact homogeneous_one_quotient_kill rho (he ▸ hhQ) hQ01 hQ23
  exact hP (by simp [hQ, hz])

/-- The additional symmetric restriction kills the degree-four form at constant phi. -/
theorem order_ge_five_of_tangents [Infinite K]
    {P : MvPolynomial (Fin 15) K} {r : ℕ} (hP : P ≠ 0)
    (hma : ∀ v, P.degreeOf v ≤ 1) (hh : P.IsHomogeneous r)
    (hp1 : RegCascade.pull (J (-1) 1) P = 0)
    (hp3 : RegCascade.pull (J (-1) 3) P = 0)
    (h01 : ∀ y, Tangent01 (-1) y → eval y P = 0)
    (h23 : ∀ y, Tangent23 (-1) y → eval y P = 0)
    (h12 : ∀ y, Tangent12 y → eval y P = 0) : 5 ≤ r := by
  have hr : (-1 : K) ≠ 0 := neg_ne_zero.mpr one_ne_zero
  have h4 := order_ge_four_of_tangents hr hP hma hh hp1 hp3 h01 h23
  by_contra hn
  have he : r = 4 := by omega
  subst r
  obtain ⟨Q, hQ, hmaQ, hhQ⟩ := homogeneous_factor_of_zero_pullbacks hr hP hma hh hp1 hp3
  have hz : Q = 0 := homogeneous_quadratic_quotient_kill hhQ hmaQ
    (quotient_tangent01 hr hQ h01) (quotient_tangent23 hr hQ h23)
    (quotient_tangent12 hQ h12)
  exact hP (by simp [hQ, hz])

#print axioms quotient_tangent01
#print axioms quotient_tangent23
#print axioms quotient_tangent12
#print axioms order_ge_four_of_tangents
#print axioms order_ge_five_of_tangents
end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
