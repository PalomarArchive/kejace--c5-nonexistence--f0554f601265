module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryR2Slot

/-!
# World II, stratum `(1,1)`: polynomial families of second-order limit values (lane N11H, step 4)

At a layered zero with `G ≡ 0`, `α = DA bot ≠ 0` and order-2 part `D₂ = c (X v₁ − X v₂)²` of
`botTopDisc`, take initial-data directions `σ(u)`, `τ(u)` that are polynomial in parameters `u`
(`Sp`, `Tp`), and a set of faces (`blown`) whose first-order slope vanishes identically along the
family. `famPa`, `famPb` are the polynomials with `z j = −famPb j / famPa j`:

* blown faces: `famPa = α κ_j`, `famPb = c N_j² − φ famPa` (`z j = φ − c N_j² / (α κ_j)`),
* the other faces: `famPa = Slope_j`, `famPb = −φ Slope_j` (`z j = φ`).

`family_cross` (kernel-checked): wherever all `famPa j` are nonzero, the cross identity of any two
upper faces holds at these values (from `secondOrder_pair_cross`). `family_jac_blown`: the Jacobian
entry of a blown face, `c (2 famPa N ∂N − N² ∂famPa)`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal

section R2Family

variable {K : Type*} [Field K] {ι : Type*}

/-- Restriction of a polynomial family of initial data to lower face `j`. -/
def lowerPolyR2 (S : InitialVertex 4 → MvPolynomial ι K) (j : Fin 5) (v : Vertex 4) :
    MvPolynomial ι K :=
  if h : Cube.weight (Fin.insertNth j false v : Vertex 5) < 4 then S ⟨_, h⟩ else 0

theorem eval_lowerPolyR2 (S : InitialVertex 4 → MvPolynomial ι K) (j : Fin 5) (v : Vertex 4)
    (u : ι → K) :
    eval u (lowerPolyR2 S j v) = lower4 (fun x ↦ eval u (S x)) j v := by
  unfold lowerPolyR2 lower4 ext0
  split_ifs <;> simp

private theorem eval_aeval_fam {σ : Type*} (f : ι → K) (φ : σ → MvPolynomial ι K)
    (P : MvPolynomial σ K) : eval f (aeval φ P) = eval (fun v ↦ eval f (φ v)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v ih => simp only [map_mul, ih, aeval_X, eval_X]

variable (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ c : K) (v₁ v₂ : Vertex 4)
  (blown : Fin 5 → Prop) [DecidablePred blown] (Sp Tp : InitialVertex 4 → MvPolynomial ι K)

/-- The first-order slope of lower face `j` along the family. -/
def famSlope (j : Fin 5) : MvPolynomial ι K :=
  ∑ v, lowerPolyR2 Sp j v * C (layeredGradA P x₀ x₁ x₂ x₃ v)

/-- The order-2 slope coefficient `κ_j` of lower face `j` along the family. -/
def famKappa (j : Fin 5) : MvPolynomial ι K :=
  ∑ v, lowerPolyR2 Tp j v * C (layeredGradA P x₀ x₁ x₂ x₃ v) +
    aeval (lowerPolyR2 Sp j)
      (homogPartBT 2 (shiftPolyBT (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V P)))

/-- The weight-2 difference `N_j` of lower face `j` along the family. -/
def famN (j : Fin 5) : MvPolynomial ι K := lowerPolyR2 Sp j v₁ - lowerPolyR2 Sp j v₂

/-- The denominator of the limit value of lower face `j`. -/
def famPa (j : Fin 5) : MvPolynomial ι K :=
  if blown j then C (layeredGradA P x₀ x₁ x₂ x₃ bot4V) * famKappa P x₀ x₁ x₂ x₃ Sp Tp j
  else famSlope P x₀ x₁ x₂ x₃ Sp j

/-- The numerator of the limit value of lower face `j` (`z j = −famPb j / famPa j`). -/
def famPb (j : Fin 5) : MvPolynomial ι K :=
  (if blown j then C c * famN v₁ v₂ Sp j ^ 2 else 0) -
    C (-layeredGradB P x₀ x₁ x₂ x₃ bot4V / layeredGradA P x₀ x₁ x₂ x₃ bot4V) *
      famPa P x₀ x₁ x₂ x₃ blown Sp Tp j

omit [DecidablePred blown] in
theorem eval_famSlope (j : Fin 5) (u : ι → K) :
    eval u (famSlope P x₀ x₁ x₂ x₃ Sp j) =
      layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ eval u (Sp x)) j := by
  simp only [famSlope, map_sum, map_mul, eval_C, eval_lowerPolyR2, layeredSlopeForm]

omit [DecidablePred blown] in
theorem eval_famKappa [DecidableEq ι] (j : Fin 5) (u : ι → K) :
    eval u (famKappa P x₀ x₁ x₂ x₃ Sp Tp j) =
      (path2R2 (pderiv top4V P) (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0)
        (lower4 (fun x ↦ eval u (Sp x)) j) (lower4 (fun x ↦ eval u (Tp x)) j)).coeff 2 := by
  rw [coeff_two_path2R2, coeff_path2R2_eq_eval_homogPartBT]
  simp only [famKappa, map_add, map_sum, map_mul, eval_C, eval_lowerPolyR2, eval_aeval_fam]
  rfl

/-- **Cross identities for a family of second-order limit values.** -/
theorem family_cross [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    {x₀ x₁ x₂ x₃ c : K} {v₁ v₂ : Vertex 4} {blown : Fin 5 → Prop} [DecidablePred blown]
    {Sp Tp : InitialVertex 4 → MvPolynomial ι K}
    (hA0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V P) = 0)
    (hB0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) P = 0)
    (hG : ∀ v, layeredGradG P x₀ x₁ x₂ x₃ v = 0)
    (hα : layeredGradA P x₀ x₁ x₂ x₃ bot4V ≠ 0)
    (hD2 : homogPartBT 2 (shiftPolyBT (midProf ![x₁, x₂, x₃]) (botTopDisc P)) =
      C c * (X v₁ - X v₂) ^ 2)
    (hblown : ∀ j, blown j → famSlope P x₀ x₁ x₂ x₃ Sp j = 0)
    (i i₀ : Fin 5) (hcross : crossPoly4 (polyFn P) i i₀ = 0) (u : ι → K)
    (hu : ∀ j, eval u (famPa P x₀ x₁ x₂ x₃ blown Sp Tp j) ≠ 0) :
    crossΞ (topA P x₁ x₂ x₃) (topB P x₁ x₂ x₃)
      (fun k ↦ -eval u (famPb P x₀ x₁ x₂ x₃ c v₁ v₂ blown Sp Tp (i.succAbove k)) /
        eval u (famPa P x₀ x₁ x₂ x₃ blown Sp Tp (i.succAbove k)))
      (fun k ↦ -eval u (famPb P x₀ x₁ x₂ x₃ c v₁ v₂ blown Sp Tp (i₀.succAbove k)) /
        eval u (famPa P x₀ x₁ x₂ x₃ blown Sp Tp (i₀.succAbove k))) = 0 := by
  classical
  have hslope (j : Fin 5) : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ eval u (Sp x)) j =
      eval u (famSlope P x₀ x₁ x₂ x₃ Sp j) := (eval_famSlope P x₀ x₁ x₂ x₃ Sp j u).symm
  have hκ : ∀ j : Fin 5, layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ eval u (Sp x)) j = 0 →
      (path2R2 (pderiv top4V P) (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0)
        (lower4 (fun x ↦ eval u (Sp x)) j) (lower4 (fun x ↦ eval u (Tp x)) j)).coeff 2 ≠ 0 := by
    intro j hj h0
    have huj := hu j
    unfold famPa at huj
    split_ifs at huj with hb
    · rw [map_mul, eval_C, eval_famKappa, h0, mul_zero] at huj; exact huj rfl
    · rw [← hslope] at huj; exact huj hj
  have h := secondOrder_pair_cross hMA x₀ x₁ x₂ x₃ hA0 hB0 hG hα i i₀ hcross
    (fun x ↦ eval u (Sp x)) (fun x ↦ eval u (Tp x)) hκ
  have hz (j : Fin 5) :
      (if layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ eval u (Sp x)) j = 0 then
        -layeredGradB P x₀ x₁ x₂ x₃ bot4V / layeredGradA P x₀ x₁ x₂ x₃ bot4V -
          eval (lower4 (fun x ↦ eval u (Sp x)) j)
            (homogPartBT 2 (shiftPolyBT (midProf ![x₁, x₂, x₃]) (botTopDisc P))) /
          (layeredGradA P x₀ x₁ x₂ x₃ bot4V *
            (path2R2 (pderiv top4V P) (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0)
              (lower4 (fun x ↦ eval u (Sp x)) j) (lower4 (fun x ↦ eval u (Tp x)) j)).coeff 2)
      else -layeredGradB P x₀ x₁ x₂ x₃ bot4V / layeredGradA P x₀ x₁ x₂ x₃ bot4V) =
        -eval u (famPb P x₀ x₁ x₂ x₃ c v₁ v₂ blown Sp Tp j) /
          eval u (famPa P x₀ x₁ x₂ x₃ blown Sp Tp j) := by
    have huj := hu j
    by_cases hb : blown j
    · have h0 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ eval u (Sp x)) j = 0 := by
        rw [hslope, hblown j hb, map_zero]
      rw [if_pos h0]
      simp only [famPb, famPa, if_pos hb] at huj ⊢
      rw [map_mul, eval_C, eval_famKappa] at huj
      have hκ0 := right_ne_zero_of_mul huj
      simp only [map_sub, map_mul, map_pow, eval_C, eval_famKappa, famN, eval_lowerPolyR2, hD2,
        eval_X]
      field_simp
      ring
    · have h0 : layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ eval u (Sp x)) j ≠ 0 := by
        rw [hslope]; simpa [famPa, hb] using huj
      rw [if_neg h0]
      simp only [famPb, famPa, if_neg hb, zero_sub, map_neg, map_mul, eval_C] at huj ⊢
      field_simp
  have hfun (k : Fin 5) : (fun m ↦
      (if layeredSlopeForm P x₀ x₁ x₂ x₃ (fun x ↦ eval u (Sp x)) (k.succAbove m) = 0 then
        -layeredGradB P x₀ x₁ x₂ x₃ bot4V / layeredGradA P x₀ x₁ x₂ x₃ bot4V -
          eval (lower4 (fun x ↦ eval u (Sp x)) (k.succAbove m))
            (homogPartBT 2 (shiftPolyBT (midProf ![x₁, x₂, x₃]) (botTopDisc P))) /
          (layeredGradA P x₀ x₁ x₂ x₃ bot4V *
            (path2R2 (pderiv top4V P) (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0)
              (lower4 (fun x ↦ eval u (Sp x)) (k.succAbove m))
              (lower4 (fun x ↦ eval u (Tp x)) (k.succAbove m))).coeff 2)
      else -layeredGradB P x₀ x₁ x₂ x₃ bot4V / layeredGradA P x₀ x₁ x₂ x₃ bot4V)) = fun m ↦
        -eval u (famPb P x₀ x₁ x₂ x₃ c v₁ v₂ blown Sp Tp (k.succAbove m)) /
          eval u (famPa P x₀ x₁ x₂ x₃ blown Sp Tp (k.succAbove m)) :=
    funext fun m ↦ hz _
  unfold crossΞ
  rw [← hfun i, ← hfun i₀]
  rw [h, sub_self]

/-- The Jacobian entry of a blown face. -/
theorem family_jac_blown [DecidableEq ι] {P : MvPolynomial (Vertex 4) K} {x₀ x₁ x₂ x₃ c : K}
    {v₁ v₂ : Vertex 4} {blown : Fin 5 → Prop} [DecidablePred blown]
    {Sp Tp : InitialVertex 4 → MvPolynomial ι K} {j : Fin 5} (hb : blown j) (w : ι)
    (u : ι → K) :
    eval u (famPa P x₀ x₁ x₂ x₃ blown Sp Tp j *
        pderiv w (famPb P x₀ x₁ x₂ x₃ c v₁ v₂ blown Sp Tp j) -
      famPb P x₀ x₁ x₂ x₃ c v₁ v₂ blown Sp Tp j * pderiv w (famPa P x₀ x₁ x₂ x₃ blown Sp Tp j)) =
      c * (2 * eval u (famPa P x₀ x₁ x₂ x₃ blown Sp Tp j) * eval u (famN v₁ v₂ Sp j) *
          eval u (pderiv w (famN v₁ v₂ Sp j)) -
        eval u (famN v₁ v₂ Sp j) ^ 2 * eval u (pderiv w (famPa P x₀ x₁ x₂ x₃ blown Sp Tp j))) := by
  have hpb : famPb P x₀ x₁ x₂ x₃ c v₁ v₂ blown Sp Tp j =
      C c * famN v₁ v₂ Sp j ^ 2 -
        C (-layeredGradB P x₀ x₁ x₂ x₃ bot4V / layeredGradA P x₀ x₁ x₂ x₃ bot4V) *
          famPa P x₀ x₁ x₂ x₃ blown Sp Tp j := by
    simp only [famPb, if_pos hb]
  rw [hpb]
  simp only [map_sub, map_mul, Derivation.leibniz, Derivation.leibniz_pow, pderiv_C, smul_eq_mul,
    map_add, eval_C, mul_zero, add_zero, zero_add, map_pow, map_natCast]
  rw [nsmul_eq_mul, map_mul, map_mul, map_natCast, show 2 - 1 = 1 from rfl, pow_one]
  push_cast
  ring

end R2Family

end IntegrableSystems.BHCC.GlobalO1Branch2W2
