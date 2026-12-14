module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03RegCascade
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreClassification
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing12CoreSupport

/-! Coprime-pencil cancellation forces the two common transfer characters to vanish. -/

@[expose] public section

noncomputable section
namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
open MvPolynomial Matrix
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
variable {K : Type*} [Field K] [CharZero K]

private theorem leading_ma {A B : MvPolynomial (Fin 15) K}
    (hA : ∀ v, A.degreeOf v ≤ 1) (hB : ∀ v, B.degreeOf v ≤ 1)
    (s t : K) (n : ℕ) : ∀ v, (homogeneousComponent n (C s * A + C t * B)).degreeOf v ≤ 1 := by
  classical
  intro v
  have hdeg : (homogeneousComponent n (C s * A + C t * B)).degreeOf v ≤
      (C s * A + C t * B).degreeOf v := by
    apply degreeOf_le_iff.mpr
    intro e he
    rw [support_homogeneousComponent] at he
    exact monomial_le_degreeOf v (Finset.mem_filter.mp he).1
  exact hdeg.trans ((degreeOf_add_le v _ _).trans (max_le
    ((degreeOf_C_mul_le A v s).trans (hA v))
    ((degreeOf_C_mul_le B v t).trans (hB v))))

private theorem leading_order_pos {P : MvPolynomial (Fin 15) K} {n : ℕ}
    (h0 : eval (0 : Fin 15 → K) P = 0) (hL : homogeneousComponent n P ≠ 0) : 1 ≤ n := by
  have hcoeff : P.coeff 0 = 0 := by simpa only [eval_zero, constantCoeff_eq] using h0
  by_contra hn
  have hn0 : n = 0 := by omega
  subst n
  exact hL (by simp [homogeneousComponent_zero, hcoeff])

/-- A coprime multiaffine pencil cannot have a nonzero common character on faces
 0 and 1 when its leading restrictions have the Lemma 6 product divisor. -/
theorem pencil_character012_zero {rho lam : K} (hr : rho ≠ 0)
    {A B : MvPolynomial (Fin 15) K} (hcop : IsRelPrime A B)
    (hA0 : eval (0 : Fin 15 → K) A = 0) (hB0 : eval (0 : Fin 15 → K) B = 0)
    (hAma : ∀ v, A.degreeOf v ≤ 1) (hBma : ∀ v, B.degreeOf v ≤ 1) (a : K)
    (hp0 : ∀ (s t : K) (n : ℕ), (C s * A + C t * B) ∈ idealOfVars (Fin 15) K ^ n →
      ∀ x, eval (J rho 0 *ᵥ x) (homogeneousComponent n (C s * A + C t * B)) =
        lam * eval (J rho 2 *ᵥ x) (homogeneousComponent n (C s * A + C t * B)))
    (hp1 : ∀ (s t : K) (n : ℕ), (C s * A + C t * B) ∈ idealOfVars (Fin 15) K ^ n →
      ∀ x, eval (J rho 1 *ᵥ x) (homogeneousComponent n (C s * A + C t * B)) =
        lam * eval (J rho 2 *ᵥ x) (homogeneousComponent n (C s * A + C t * B)))
    (hdiv : ∀ (s t : K) (n : ℕ), (C s * A + C t * B) ∈ idealOfVars (Fin 15) K ^ n →
      homogeneousComponent n (C s * A + C t * B) ≠ 0 →
      sigmaOuter0 a * sigmaOuter3 a ∣
        rename sigma12Slot (homogeneousComponent n (C s * A + C t * B))) : lam = 0 := by
  by_contra hl
  have hadm (s t : K) (n : ℕ)
      (hm : (C s * A + C t * B) ∈ idealOfVars (Fin 15) K ^ n) :
      MA W012 n (homogeneousComponent n (C s * A + C t * B)) :=
    ⟨homogeneousComponent_isHomogeneous _ _, leading_ma hAma hBma s t n,
      eigen_support012 hr hl (hp0 s t n hm) (hp1 s t n hm)⟩
  have hzero (s t : K) : eval (0 : Fin 15 → K) (C s * A + C t * B) = 0 := by
    simp only [map_add, map_mul, eval_C, hA0, hB0, mul_zero, add_zero]
  have hsig (s t : K) (n : ℕ)
      (hm : (C s * A + C t * B) ∈ idealOfVars (Fin 15) K ^ n)
      (hn : homogeneousComponent n (C s * A + C t * B) ≠ 0) :=
    sigma_restriction_zero012 a (hadm s t n hm).2.2 (hdiv s t n hm hn)
  have hdegree (s t : K) (n : ℕ)
      (hm : (C s * A + C t * B) ∈ idealOfVars (Fin 15) K ^ n)
      (hn : homogeneousComponent n (C s * A + C t * B) ≠ 0) : n = 2 :=
    ma_eigen0_degree_two hr hl (leading_order_pos (hzero s t) hn)
      (hadm s t n hm) hn (hsig s t n hm hn) (hp0 s t n hm) (hp1 s t n hm)
  have hnA := RegCascade.ne_zero_of_isRelPrime_of_eval_zero hcop hB0
  have hnB := RegCascade.ne_zero_of_isRelPrime_of_eval_zero hcop.symm hA0
  obtain ⟨rA, hmA, hLA, -⟩ := RegCascade.exists_order hnA
  obtain ⟨rB, hmB, hLB, -⟩ := RegCascade.exists_order hnB
  have heA : rA = 2 := hdegree 1 0 rA (by simpa using hmA) (by simpa using hLA)
  have heB : rB = 2 := hdegree 0 1 rB (by simpa using hmB) (by simpa using hLB)
  subst rA
  subst rB
  have hmA' : C 1 * A + C 0 * B ∈ idealOfVars (Fin 15) K ^ 2 := by simpa using hmA
  have hmB' : C 0 * A + C 1 * B ∈ idealOfVars (Fin 15) K ^ 2 := by simpa using hmB
  obtain ⟨c, hc⟩ := ma_eigen0_quadratic_line hr hl
    (by simpa using hadm 0 1 2 hmB') (by simpa using hadm 1 0 2 hmA') hLA
    (by simpa using hsig 0 1 2 hmB' (by simpa using hLB))
    (by simpa using hsig 1 0 2 hmA' (by simpa using hLA))
    (by simpa using hp0 0 1 2 hmB') (by simpa using hp1 0 1 2 hmB')
    (by simpa using hp0 1 0 2 hmA') (by simpa using hp1 1 0 2 hmA')
  have hcop' : IsRelPrime A (B - C c * A) := by simpa using hcop
  have hnP : B - C c * A ≠ 0 :=
    RegCascade.ne_zero_of_isRelPrime_of_eval_zero hcop'.symm hA0
  obtain ⟨n, hm, hn, -⟩ := RegCascade.exists_order hnP
  have hid : C (-c) * A + C 1 * B = B - C c * A := by
    rw [map_neg, map_one]
    ring
  have he : n = 2 := hdegree (-c) 1 n (by rwa [hid]) (by rwa [hid])
  subst n
  apply hn
  rw [map_sub, homogeneousComponent_C_mul, hc]
  ring

#print axioms pencil_character012_zero

/-- A coprime multiaffine pencil cannot have a nonzero common character on faces
 3 and 4 when its leading restrictions have the Lemma 6 product divisor. -/
theorem pencil_character234_zero {rho lam : K} (hr : rho ≠ 0)
    {A B : MvPolynomial (Fin 15) K} (hcop : IsRelPrime A B)
    (hA0 : eval (0 : Fin 15 → K) A = 0) (hB0 : eval (0 : Fin 15 → K) B = 0)
    (hAma : ∀ v, A.degreeOf v ≤ 1) (hBma : ∀ v, B.degreeOf v ≤ 1) (a : K)
    (hp3 : ∀ (s t : K) (n : ℕ), (C s * A + C t * B) ∈ idealOfVars (Fin 15) K ^ n →
      ∀ x, eval (J rho 3 *ᵥ x) (homogeneousComponent n (C s * A + C t * B)) =
        lam * eval (J rho 2 *ᵥ x) (homogeneousComponent n (C s * A + C t * B)))
    (hp4 : ∀ (s t : K) (n : ℕ), (C s * A + C t * B) ∈ idealOfVars (Fin 15) K ^ n →
      ∀ x, eval (J rho 4 *ᵥ x) (homogeneousComponent n (C s * A + C t * B)) =
        lam * eval (J rho 2 *ᵥ x) (homogeneousComponent n (C s * A + C t * B)))
    (hdiv : ∀ (s t : K) (n : ℕ), (C s * A + C t * B) ∈ idealOfVars (Fin 15) K ^ n →
      homogeneousComponent n (C s * A + C t * B) ≠ 0 →
      sigmaOuter0 a * sigmaOuter3 a ∣
        rename sigma12Slot (homogeneousComponent n (C s * A + C t * B))) : lam = 0 := by
  by_contra hl
  have hadm (s t : K) (n : ℕ)
      (hm : (C s * A + C t * B) ∈ idealOfVars (Fin 15) K ^ n) :
      MA W234 n (homogeneousComponent n (C s * A + C t * B)) :=
    ⟨homogeneousComponent_isHomogeneous _ _, leading_ma hAma hBma s t n,
      eigen_support234 hr hl (hp3 s t n hm) (hp4 s t n hm)⟩
  have hzero (s t : K) : eval (0 : Fin 15 → K) (C s * A + C t * B) = 0 := by
    simp only [map_add, map_mul, eval_C, hA0, hB0, mul_zero, add_zero]
  have hsig (s t : K) (n : ℕ)
      (hm : (C s * A + C t * B) ∈ idealOfVars (Fin 15) K ^ n)
      (hn : homogeneousComponent n (C s * A + C t * B) ≠ 0) :=
    sigma_restriction_zero234 a (hadm s t n hm).2.2 (hdiv s t n hm hn)
  have hdegree (s t : K) (n : ℕ)
      (hm : (C s * A + C t * B) ∈ idealOfVars (Fin 15) K ^ n)
      (hn : homogeneousComponent n (C s * A + C t * B) ≠ 0) : n = 2 :=
    ma_eigen3_degree_two hr hl (leading_order_pos (hzero s t) hn)
      (hadm s t n hm) hn (hsig s t n hm hn) (hp3 s t n hm) (hp4 s t n hm)
  have hnA := RegCascade.ne_zero_of_isRelPrime_of_eval_zero hcop hB0
  have hnB := RegCascade.ne_zero_of_isRelPrime_of_eval_zero hcop.symm hA0
  obtain ⟨rA, hmA, hLA, -⟩ := RegCascade.exists_order hnA
  obtain ⟨rB, hmB, hLB, -⟩ := RegCascade.exists_order hnB
  have heA : rA = 2 := hdegree 1 0 rA (by simpa using hmA) (by simpa using hLA)
  have heB : rB = 2 := hdegree 0 1 rB (by simpa using hmB) (by simpa using hLB)
  subst rA
  subst rB
  have hmA' : C 1 * A + C 0 * B ∈ idealOfVars (Fin 15) K ^ 2 := by simpa using hmA
  have hmB' : C 0 * A + C 1 * B ∈ idealOfVars (Fin 15) K ^ 2 := by simpa using hmB
  obtain ⟨c, hc⟩ := ma_eigen3_quadratic_line hr hl
    (by simpa using hadm 0 1 2 hmB') (by simpa using hadm 1 0 2 hmA') hLA
    (by simpa using hsig 0 1 2 hmB' (by simpa using hLB))
    (by simpa using hsig 1 0 2 hmA' (by simpa using hLA))
    (by simpa using hp3 0 1 2 hmB') (by simpa using hp4 0 1 2 hmB')
    (by simpa using hp3 1 0 2 hmA') (by simpa using hp4 1 0 2 hmA')
  have hcop' : IsRelPrime A (B - C c * A) := by simpa using hcop
  have hnP : B - C c * A ≠ 0 :=
    RegCascade.ne_zero_of_isRelPrime_of_eval_zero hcop'.symm hA0
  obtain ⟨n, hm, hn, -⟩ := RegCascade.exists_order hnP
  have hid : C (-c) * A + C 1 * B = B - C c * A := by
    rw [map_neg, map_one]
    ring
  have he : n = 2 := hdegree (-c) 1 n (by rwa [hid]) (by rwa [hid])
  subst n
  apply hn
  rw [map_sub, homogeneousComponent_C_mul, hc]
  ring

#print axioms pencil_character234_zero

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z.Sing12Core
