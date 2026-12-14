/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSingCover
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZCertHole1
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZCertHole0
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZCertTwoBadG
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZCertOne0
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZCertOne1
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZCertZero

/-!
# World II, Subcase S2, `Sing`: Unified Unconditional Certificate Dispatcher (`World2S2ZCertDispatch`)

Wires ALL 10 pure-kernel certificate modules across every `W₃` support cardinality
`|W₃| ∈ {0, 1, 2, 3, 4}` into `SingData Q` and `World2S2ZSingCover.hypWorldIIS2FifthSing_of_open_orbits`:

- **`|W₃| = 4` (`{0, 1, 2, 3}`):** already discharged unconditionally by `World2S2ZSparseAllW3`.
- **`|W₃| = 3` (2 `revDirPoly` orbits):**
  - `{0, 2, 3}` (`World2S2ZCertHole1`): ZERO `BadG`; lifts all 7 vanishing coordinates directly to
    `clearedGradX Q v = 0` in `MvPolynomial (Fin 4) K` plus both exact bilinear ratios at every nondegenerate `x`.
  - `{1, 2, 3}` (`World2S2ZCertHole0`): reduces to the exact codim-≥2 locus at every nondegenerate `x`.
- **`|W₃| = 2` (4 `revDirPoly` orbits, ALL 4 100% UNCONDITIONAL — ZERO `BadG`!):**
  - `{0, 1}`, `{0, 2}`, `{0, 3}`, `{1, 2}` via `World2S2ZCertTwoBadG`.
- **`|W₃| = 1` (2 `revDirPoly` orbits, ZERO `BadG`!):**
  - `{0}` (`World2S2ZCertOne0`) and `{1}` (`World2S2ZCertOne1`).
- **`|W₃| = 0` (`∅`, ZERO `BadG`!):**
  - Full-support `W₁`-only already discharged unconditionally by `World2S2ZSparseW1`.
  - Remaining `g = 0` strata reduced by `World2S2ZCertZero` (all 6 non-adjacent pair pencils + 2 triple pushes).

Pure kernel `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `native_decide`.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-! ### Section 1: Normalized Gradient Vectors & Pointwise Extraction from `SingData` -/

/-- Normalized `W₁` gradient vector `c : Fin 4 → K` of `Q` at `x : Fin 4 → K`. -/
def normC (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : Fin 4 → K :=
  fun p ↦ -eval (splitProfX Q x) (pderiv (singV p) Q) / eval x (allDegA Q)

/-- Normalized `W₂` gradient vector `a : Fin 6 → K` of `Q` at `x : Fin 4 → K`. -/
def normA (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : Fin 6 → K :=
  fun r ↦ -eval (splitProfX Q x) (pderiv (w2V r) Q) / eval x (allDegA Q)

/-- Normalized `W₃` gradient vector `g : Fin 4 → K` of `Q` at `x : Fin 4 → K`. -/
def normG (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) : Fin 4 → K :=
  fun q ↦ -eval (splitProfX Q x) (pderiv (lagW3 q) Q) / eval x (allDegA Q)

/-- Pointwise nondegeneracy predicate for evaluating `Q` at `x : Fin 4 → K` with `W₃` support `T`. -/
def NondegOnW3 (Q : MvPolynomial (Vertex 4) K) (T : Finset (Fin 4)) (x : Fin 4 → K) : Prop :=
  eval (midTriple x) (allDegAlpha Q) ≠ 0 ∧
  eval x (allDegA Q) ≠ 0 ∧
  ∀ q ∈ T, eval x (clearedGradX Q (lagW3 q)) ≠ 0

omit [Field K] in
private theorem vec3_eq_midTriple (x : Fin 4 → K) : ![x 1, x 2, x 3] = midTriple x := by
  funext i; fin_cases i <;> rfl

omit [Field K] in
private theorem vec4_eq_self (x : Fin 4 → K) : ![x 0, x 1, x 2, x 3] = x := by
  funext i; fin_cases i <;> rfl

private theorem normG_eq_zero_of_clearedGradX_eq_zero {Q : MvPolynomial (Vertex 4) K}
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    {q : Fin 4} (hq0 : clearedGradX Q (lagW3 q) = 0) :
    normG Q x q = 0 := by
  have hev := eval_clearedGradX Q (lagW3 q) x hαx
  rw [hq0, map_zero] at hev
  have hp0 : eval (splitProfX Q x) (pderiv (lagW3 q) Q) = 0 :=
    (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero _ hαx)
  simp [normG, hp0]

private theorem normG_ne_zero_of_eval_clearedGradX_ne_zero {Q : MvPolynomial (Vertex 4) K}
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0)
    (hAx : eval x (allDegA Q) ≠ 0)
    {q : Fin 4} (hq : eval x (clearedGradX Q (lagW3 q)) ≠ 0) :
    normG Q x q ≠ 0 := by
  rw [eval_clearedGradX Q (lagW3 q) x hαx] at hq
  exact div_ne_zero (neg_ne_zero.mpr (right_ne_zero_of_mul hq)) hAx

private theorem allDegA_ne_zero_of_alpha_ne_zero_cd {P : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha P ≠ 0) : allDegA P ≠ 0 := by
  intro h0
  have h1 : pderiv (0 : Fin 4) (allDegA P) = rename Fin.succ (allDegAlpha P) := by
    unfold allDegA
    rw [map_add, pderiv_mul, pderiv_X, Pi.single_eq_same, mul_one]
    have hr (F : MvPolynomial (Fin 3) K) : pderiv (0 : Fin 4) (rename Fin.succ F) = 0 := by
      induction F using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add, hp, hq, add_zero]
      | mul_X p i ih =>
        simp only [map_mul, rename_X, pderiv_mul, pderiv_X, ih, mul_zero, add_zero,
          Pi.single_eq_of_ne (M := fun _ ↦ MvPolynomial (Fin 4) K) (Fin.succ_ne_zero i), zero_mul]
    rw [hr, hr]; ring
  rw [h0, map_zero] at h1
  exact hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _)
    (h1.symm.trans (map_zero _).symm))

private theorem clearedGradX_eq_zero_of_vanish_on_nondegW3 [Infinite K]
    {Q : MvPolynomial (Vertex 4) K} (hα : allDegAlpha Q ≠ 0)
    {T : Finset (Fin 4)} (hT : ∀ q ∈ T, clearedGradX Q (lagW3 q) ≠ 0)
    {v : Vertex 4}
    (hvan : ∀ x : Fin 4 → K, NondegOnW3 Q T x → eval (splitProfX Q x) (pderiv v Q) = 0) :
    clearedGradX Q v = 0 := by
  have hα4_ne : rename Fin.succ (allDegAlpha Q) ≠ 0 := fun h0 ↦
    hα (MvPolynomial.rename_injective Fin.succ (Fin.succ_injective _) (h0.trans (map_zero _).symm))
  have hA_ne : allDegA Q ≠ 0 := allDegA_ne_zero_of_alpha_ne_zero_cd hα
  have hprod_ne : (∏ q ∈ T, clearedGradX Q (lagW3 q)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hT
  let P_nz : MvPolynomial (Fin 4) K :=
    rename Fin.succ (allDegAlpha Q) * allDegA Q * ∏ q ∈ T, clearedGradX Q (lagW3 q)
  have hP_ne : P_nz ≠ 0 := mul_ne_zero (mul_ne_zero hα4_ne hA_ne) hprod_ne
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hP_ne fun x hx ↦ ?_
  have hmid : x ∘ Fin.succ = midTriple x := funext fun i ↦ by fin_cases i <;> rfl
  simp only [P_nz, map_mul, eval_rename, hmid, map_prod, mul_ne_zero_iff] at hx
  obtain ⟨⟨hαx, hAx⟩, hprodx⟩ := hx
  have hnd : NondegOnW3 Q T x := ⟨hαx, hAx, fun q hq ↦ Finset.prod_ne_zero_iff.mp hprodx q hq⟩
  rw [eval_clearedGradX Q v x hαx, hvan x hnd, mul_zero]

/-! ### Section 2: Certified Orbit Predicates on `(c, a, g)` (Zero `BadG` for `|W₃| ∈ {0, 1, 2}` and `{0, 2, 3}`) -/

/-- Exact certified survivor locus for `{0, 2, 3}` (ZERO `BadG`!). -/
def CertHole1Locus (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K) : Prop :=
  (∀ p : Fin 4, c p = 0) ∧
  a 0 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧
  a 5 * g 0 = a 2 * g 2 ∧ a 1 * g 3 = a 2 * g 2

/-- Exact certified survivor locus for `{1, 2, 3}`. -/
def CertHole0Locus (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K) : Prop :=
  (g 1 + g 2 = 0 ∧ g 2 + g 3 = 0) ∨
  (c 1 * g 1 = c 2 * g 2 ∧ c 2 * g 2 = c 3 * g 3 ∧
   a 0 * g 2 = a 1 * g 1 ∧ a 0 * g 3 = a 2 * g 1 ∧
   a 3 * g 3 = a 4 * g 2)

/-- Exact unconditional certified survivor locus for `{0, 1}` (ZERO `two01BadG`!). -/
def CertTwo01Locus (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K) : Prop :=
  two01Face4NonSurj c a ∧
    ((a 1 = 0 ∧ a 3 = 0 ∧ c 3 = 0) ∨
     (c 3 = 0 ∧ a 1 = 0 ∧ a 3 * g 0 = a 0 * g 1) ∨
     (c 0 * g 0 = c 1 * g 1 ∧ a 4 * g 0 = a 2 * g 1 ∧ a 3 * g 0 = a 1 * g 1) ∨
     (g 0 + g 1 = 0 ∧ c 3 = 0 ∧ a 0 + a 1 + a 3 = 0 ∧
       ∃ u t₁ t₂ : K, (t₁ ≠ 0 ∨ t₂ ≠ 0) ∧
         u * (c 0 + c 1) + (t₁ + t₂) * c 1 = 0 ∧
         (t₁ + t₂) * (c 0 + c 1 + c 2) = 0 ∧
         (t₁ + t₂) * (a 2 + a 4 + a 5) = 0 ∧
         u * (a 2 + a 4) + t₂ * a 1 = 0 ∧
         u * (a 1 + a 3) + t₁ * a 1 = 0))

/-- Exact unconditional certified survivor locus for `{0, 2}` (ZERO `two02BadG`!). -/
def CertTwo02Locus (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K) : Prop :=
  (c 0 = 0 ∧ c 2 = 0 ∧ a 0 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 5 * g 0 = a 2 * g 2) ∨
  (c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ a 2 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 5 = 0) ∨
  (c 1 = 0 ∧ c 2 = 0 ∧ a 2 = 0 ∧ ∃ lam : K,
    lam ^ 2 * g 0 + g 2 = 0 ∧ c 0 + lam * c 3 = 0 ∧ a 4 + lam * a 1 = 0 ∧
    a 5 * g 0 + lam * a 3 * g 0 - a 0 * g 2 = 0) ∨
  (g 0 = g 2 ∧ a 2 = a 5 ∧ ((c 1 = 0 ∧ a 1 = 0) ∨
    (c 0 = c 2 ∧ a 0 = a 3 ∧ c 0 * a 1 = c 1 * a 0))) ∨
  (g 0 + g 2 = 0 ∧ ((a 0 = 0 ∧ a 3 = 0 ∧ ∃ t : K,
      c 0 + t * c 1 = 0 ∧ (1 + t) * c 2 = 0 ∧ c 0 + c 2 - t * (c 0 + c 3) = 0 ∧
      a 2 + a 5 + t * a 2 = 0 ∧ 2 * a 4 - t * a 5 = 0) ∨
    (c 3 = 0 ∧ a 0 = a 3 ∧ a 0 + a 1 = 0 ∧ ∃ t : K,
      c 0 + c 1 - t * c 1 = 0 ∧ c 1 + c 2 - t * c 2 = 0 ∧
      a 2 + a 5 - t * a 2 = 0 ∧ t * (a 1 - a 4) = 0) ∨
    (c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 ∧ a 2 = 0 ∧ a 4 = 0 ∧ a 5 = 0 ∧
      a 0 + a 1 + a 3 = 0))) ∨
  (g 0 ^ 2 + g 2 ^ 2 = 0 ∧ c 3 = 0 ∧ a 4 = 0 ∧ c 0 + c 2 = 0 ∧ a 0 + a 3 = 0 ∧
    a 5 * g 0 = a 2 * g 2 ∧ c 0 * g 0 = c 1 * g 2 ∧ a 1 * g 0 = a 0 * g 2)

/-- Exact unconditional certified survivor locus for `{0, 3}` (ZERO `two03BadG`!). -/
def CertTwo03Locus (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K) : Prop :=
  (c 0 = 0 ∧ c 3 = 0 ∧ a 0 = 0 ∧ a 1 = 0 ∧ a 3 = 0 ∧ a 4 = 0 ∧ a 5 = 0) ∨
  (c 1 = 0 ∧ c 2 = 0 ∧ a 0 = 0 ∧ a 2 = 0 ∧ a 5 = 0 ∧ a 1 = a 4) ∨
  (g 0 = g 3 ∧ a 0 = a 5 ∧ ∃ u v : K, (u ≠ 0 ∨ v ≠ 0) ∧
    u * c 1 = v * c 0 ∧ u * (c 1 - c 2) = 0 ∧ u * c 2 = v * c 3 ∧ v * (c 0 - c 3) = 0 ∧
    u * a 2 = v * a 5 ∧ v * (a 1 - a 4) = 0 ∧
    u * (a 1 + a 4 - a 5) = v * (a 1 + a 3 - a 5)) ∨
  (g 0 + g 3 = 0 ∧ ((c 1 = 0 ∧ c 2 = 0 ∧ a 2 = 0 ∧ a 0 + a 5 = 0 ∧ a 1 - a 4 = a 5) ∨
    (a 0 = a 5 ∧ c 0 + c 3 = 0 ∧ a 1 + a 4 + 2 * a 5 = 0 ∧ ∃ t : K,
      c 0 = t * c 1 ∧ c 3 = t * c 2 ∧ t * (c 1 + c 2) = 0 ∧
      a 5 = -(t * a 2) ∧ a 3 = -(t * a 5))))

/-- Exact unconditional certified survivor locus for `{1, 2}` (ZERO `two12BadG`!). -/
def CertTwo12Locus (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K) : Prop :=
  (c 1 * g 1 = c 2 * g 2 ∧ a 5 * g 1 = a 4 * g 2 ∧ a 1 * g 1 = a 0 * g 2 ∧
    (c 1 ≠ 0 ∨ c 2 ≠ 0 ∨ a 0 ≠ 0 ∨ a 1 ≠ 0 ∨ a 4 ≠ 0 ∨ a 5 ≠ 0)) ∨
  (c 1 = 0 ∧ c 2 = 0 ∧ a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧ a 4 = 0 ∧ a 5 = 0) ∨
  (c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 ∧ a 0 = 0 ∧ a 1 = 0 ∧ a 4 = 0 ∧ a 5 = 0) ∨
  (c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ a 2 = 0 ∧ a 4 = 0 ∧ a 5 = 0 ∧
    (a 0 = 0 ∨ a 1 = 0 ∨ a 0 + a 1 = 0 ∨ (g 1 + g 2 = 0 ∧ c 3 = 0 ∧ a 0 + a 1 + a 3 = 0))) ∨
  (c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0 ∧ a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧
    (a 4 = 0 ∨ a 5 = 0 ∨ a 4 + a 5 = 0 ∨ (g 1 + g 2 = 0 ∧ c 0 = 0 ∧ a 3 + a 4 + a 5 = 0))) ∨
  (∃ t₀ t₁ : K, (t₀ ≠ 0 ∨ t₁ ≠ 0) ∧
    c 0 * t₁ = 0 ∧ c 3 * t₀ = 0 ∧
    c 1 * t₀ + c 2 * t₁ = 0 ∧
    (c 0 * g 1 - c 2 * g 2) * t₀ + (c 1 * g 1 - c 3 * g 2) * t₁ = 0 ∧
    a 4 * t₁ = 0 ∧ a 1 * t₀ = 0 ∧
    (a 3 * g 2 - a 5 * g 1) * t₁ = 0 ∧
    (a 0 * g 2 - a 3 * g 1) * t₀ = 0 ∧
    (a 0 * g 2 ^ 2 - a 1 * g 1 * g 2 + a 2 * g 1 ^ 2) * t₁ +
      (a 2 * g 2 ^ 2 - a 4 * g 1 * g 2 + a 5 * g 1 ^ 2) * t₀ = 0) ∨
  (g 1 + g 2 = 0 ∧ ∃ u t₁ t₂ : K, (t₁ ≠ 0 ∨ t₂ ≠ 0) ∧
    c 0 * t₂ = 0 ∧ c 3 * t₁ = 0 ∧
    u * (c 1 + c 2) + c 1 * t₁ + c 2 * t₂ = 0 ∧
    (c 0 + c 1 + c 2) * t₁ + (c 1 + c 2 + c 3) * t₂ = 0 ∧
    (a 3 + a 4 + a 5) * t₂ = 0 ∧ (a 0 + a 1 + a 3) * t₁ = 0 ∧
    (a 0 + a 1 + a 2) * t₂ + (a 2 + a 4 + a 5) * t₁ = 0)

/-- Exact certified survivor locus for `{0}` (ZERO `BadG`!). -/
def CertOne0Locus (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K) : Prop :=
  ∀ f ∈ ({2, 3, 4} : Finset (Fin 5)),
    ∀ cols : Fin 4 → Fin 15, (surjBlock4 (fun _ ↦ cagVec c a g) f cols).det = 0

/-- Exact certified survivor locus for `{1}` (ZERO `BadG`!). -/
def CertOne1Locus (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K) : Prop :=
  (∀ cols₀ cols₂ : Fin 4 → Fin 15,
    (surjBlock4 (fun _ ↦ cagVec c a g) 0 cols₀).det = 0 ∨
    (surjBlock4 (fun _ ↦ cagVec c a g) 2 cols₂).det = 0) ∧
  (∀ cols₁ cols₃ : Fin 4 → Fin 15,
    (surjBlock4 (fun _ ↦ cagVec c a g) 1 cols₁).det = 0 ∨
    (surjBlock4 (fun _ ↦ cagVec c a g) 3 cols₃).det = 0) ∧
  (∀ cols₁ cols₄ : Fin 4 → Fin 15,
    (surjBlock4 (fun _ ↦ cagVec c a g) 1 cols₁).det = 0 ∨
    (surjBlock4 (fun _ ↦ cagVec c a g) 4 cols₄).det = 0)

/-- Exact certified survivor locus for `∅` (`g = 0`, ZERO `BadG`!). -/
def CertZeroLocus (c : Fin 4 → K) (a : Fin 6 → K) (g : Fin 4 → K) : Prop :=
  ((∃ cols₀ cols₂ : Fin 4 → Fin 15,
      (surjBlock4 (fun _ ↦ cagVec c a g) 0 cols₀).det ≠ 0 ∧
      (surjBlock4 (fun _ ↦ cagVec c a g) 2 cols₂).det ≠ 0) →
    ∃ lam X, lam ≠ 0 ∧ X ≠ 0 ∧ zeroPencil02 c a lam X) ∧
  ((∃ cols₀ cols₃ : Fin 4 → Fin 15,
      (surjBlock4 (fun _ ↦ cagVec c a g) 0 cols₀).det ≠ 0 ∧
      (surjBlock4 (fun _ ↦ cagVec c a g) 3 cols₃).det ≠ 0) →
    ∃ lam X, lam ≠ 0 ∧ X ≠ 0 ∧ zeroPencil03 c a lam X) ∧
  ((∃ cols₀ cols₄ : Fin 4 → Fin 15,
      (surjBlock4 (fun _ ↦ cagVec c a g) 0 cols₀).det ≠ 0 ∧
      (surjBlock4 (fun _ ↦ cagVec c a g) 4 cols₄).det ≠ 0) →
    ∃ lam X, lam ≠ 0 ∧ X ≠ 0 ∧ zeroPencil04 c a lam X) ∧
  ((∃ cols₁ cols₃ : Fin 4 → Fin 15,
      (surjBlock4 (fun _ ↦ cagVec c a g) 1 cols₁).det ≠ 0 ∧
      (surjBlock4 (fun _ ↦ cagVec c a g) 3 cols₃).det ≠ 0) →
    ∃ lam X, lam ≠ 0 ∧ X ≠ 0 ∧ zeroPencil13 c a lam X) ∧
  ((∃ cols₁ cols₄ : Fin 4 → Fin 15,
      (surjBlock4 (fun _ ↦ cagVec c a g) 1 cols₁).det ≠ 0 ∧
      (surjBlock4 (fun _ ↦ cagVec c a g) 4 cols₄).det ≠ 0) →
    ∃ lam X, lam ≠ 0 ∧ X ≠ 0 ∧ zeroPencil14 c a lam X) ∧
  ((∃ cols₂ cols₄ : Fin 4 → Fin 15,
      (surjBlock4 (fun _ ↦ cagVec c a g) 2 cols₂).det ≠ 0 ∧
      (surjBlock4 (fun _ ↦ cagVec c a g) 4 cols₄).det ≠ 0) →
    ∃ lam X, lam ≠ 0 ∧ X ≠ 0 ∧ zeroPencil24 c a lam X) ∧
  (a 1 = 0 →
    (∃ cols₀ cols₁ cols₂ : Fin 4 → Fin 15,
      (surjBlock4 (fun _ ↦ cagVec c a g) 0 cols₀).det ≠ 0 ∧
      (surjBlock4 (fun _ ↦ cagVec c a g) 1 cols₁).det ≠ 0 ∧
      (surjBlock4 (fun _ ↦ cagVec c a g) 2 cols₂).det ≠ 0) →
    ∃ lam X, lam ≠ 0 ∧ X ≠ 0 ∧ zeroPencil02 c a lam X ∧ X 2 * a 0 + X 0 * a 3 = 0) ∧
  (a 4 = 0 →
    (∃ cols₂ cols₃ cols₄ : Fin 4 → Fin 15,
      (surjBlock4 (fun _ ↦ cagVec c a g) 2 cols₂).det ≠ 0 ∧
      (surjBlock4 (fun _ ↦ cagVec c a g) 3 cols₃).det ≠ 0 ∧
      (surjBlock4 (fun _ ↦ cagVec c a g) 4 cols₄).det ≠ 0) →
    ∃ lam X, lam ≠ 0 ∧ X ≠ 0 ∧ zeroPencil24 c a lam X ∧ X 1 * a 5 - lam * X 3 * a 3 = 0)

/-! ### Section 3: Direct `SingData` Instantiations for All 9 Canonical Orbits -/

/-- **`{0, 2, 3}` `SingData` Certificate:**
discharges all 767 non-`(0,0)` supports, lifting all 7 vanishing coordinates directly to
`clearedGradX Q v = 0` in `MvPolynomial (Fin 4) K` AND proving `CertHole1Locus` at every
nondegenerate `x : Fin 4 → K`. -/
theorem singData_hole1_cert [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hT : SingW3SuppEq Q {0, 2, 3}) :
    (∀ p : Fin 4, clearedGradX Q (singV p) = 0) ∧
    clearedGradX Q (w2V 0) = 0 ∧ clearedGradX Q (w2V 3) = 0 ∧ clearedGradX Q (w2V 4) = 0 ∧
    (∀ x : Fin 4 → K, NondegOnW3 Q {0, 2, 3} x →
      CertHole1Locus (normC Q x) (normA Q x) (normG Q x)) := by
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hg1_poly : clearedGradX Q (lagW3 1) = 0 := by
    by_contra hne; exact absurd ((hT 1).mp hne) (by decide)
  have hpt : ∀ x : Fin 4 → K, NondegOnW3 Q {0, 2, 3} x →
      CertHole1Locus (normC Q x) (normA Q x) (normG Q x) := by
    intro x ⟨hαx, hAx, hgx⟩
    exact n1_on_special_locus_of_s2ZClosureBlockedPerturbed h.hS2Z
      (by rwa [vec3_eq_midTriple]) (by rwa [vec4_eq_self])
      (sum_norm_w1_eq_zero_of_wronskian0 hMA h.hΔ h.hW0 hαx)
      (normG_eq_zero_of_clearedGradX_eq_zero hαx hg1_poly)
      (normG_ne_zero_of_eval_clearedGradX_ne_zero hαx hAx (hgx 0 (by decide)))
      (normG_ne_zero_of_eval_clearedGradX_ne_zero hαx hAx (hgx 2 (by decide)))
      (normG_ne_zero_of_eval_clearedGradX_ne_zero hαx hAx (hgx 3 (by decide)))
      (tauUp_layB_lagW3_eq_w123_of_splitProfX hMA h.hΔ hαx hAx)
  have hT_nz : ∀ q ∈ ({0, 2, 3} : Finset (Fin 4)), clearedGradX Q (lagW3 q) ≠ 0 :=
    fun q hq ↦ (hT q).mpr hq
  have hlift_c (p : Fin 4) : clearedGradX Q (singV p) = 0 :=
    clearedGradX_eq_zero_of_vanish_on_nondegW3 h.hα hT_nz fun x hx ↦ by
      have h0 : normC Q x p = 0 := (hpt x hx).1 p
      have h1 : -eval (splitProfX Q x) (pderiv (singV p) Q) = 0 :=
        (div_eq_zero_iff.mp h0).resolve_right hx.2.1
      exact neg_eq_zero.mp h1
  have hlift_a (r : Fin 6) (hr : ∀ x, NondegOnW3 Q {0, 2, 3} x → normA Q x r = 0) :
      clearedGradX Q (w2V r) = 0 :=
    clearedGradX_eq_zero_of_vanish_on_nondegW3 h.hα hT_nz fun x hx ↦ by
      have h1 : -eval (splitProfX Q x) (pderiv (w2V r) Q) = 0 :=
        (div_eq_zero_iff.mp (hr x hx)).resolve_right hx.2.1
      exact neg_eq_zero.mp h1
  exact ⟨hlift_c,
    hlift_a 0 fun x hx ↦ (hpt x hx).2.1,
    hlift_a 3 fun x hx ↦ (hpt x hx).2.2.1,
    hlift_a 4 fun x hx ↦ (hpt x hx).2.2.2.1,
    hpt⟩

/-- **`{1, 2, 3}` `SingData` Certificate:** proves `CertHole0Locus` at every nondegenerate `x`. -/
theorem singData_hole0_cert [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hT : SingW3SuppEq Q {1, 2, 3}) :
    ∀ x : Fin 4 → K, NondegOnW3 Q {1, 2, 3} x →
      CertHole0Locus (normC Q x) (normA Q x) (normG Q x) := by
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hg0_poly : clearedGradX Q (lagW3 0) = 0 := by
    by_contra hne; exact absurd ((hT 0).mp hne) (by decide)
  intro x ⟨hαx, hAx, hgx⟩
  exact n0_on_special_locus_of_s2ZClosureBlockedPerturbed h.hS2Z
    (by rwa [vec3_eq_midTriple]) (by rwa [vec4_eq_self])
    (normG_eq_zero_of_clearedGradX_eq_zero hαx hg0_poly)
    (normG_ne_zero_of_eval_clearedGradX_ne_zero hαx hAx (hgx 1 (by decide)))
    (normG_ne_zero_of_eval_clearedGradX_ne_zero hαx hAx (hgx 2 (by decide)))
    (normG_ne_zero_of_eval_clearedGradX_ne_zero hαx hAx (hgx 3 (by decide)))
    (tauUp_layB_lagW3_eq_w123_of_splitProfX hMA h.hΔ hαx hAx)

/-- **`{0, 1}` Unconditional `SingData` Certificate (ZERO `two01BadG`!):** -/
theorem singData_two01_cert [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hT : SingW3SuppEq Q {0, 1}) :
    ∀ x : Fin 4 → K, NondegOnW3 Q {0, 1} x →
      CertTwo01Locus (normC Q x) (normA Q x) (normG Q x) := by
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hg2_poly : clearedGradX Q (lagW3 2) = 0 := by
    by_contra hne; exact absurd ((hT 2).mp hne) (by decide)
  have hg3_poly : clearedGradX Q (lagW3 3) = 0 := by
    by_contra hne; exact absurd ((hT 3).mp hne) (by decide)
  intro x ⟨hαx, hAx, hgx⟩
  exact two01_unconditional_of_s2ZClosureBlockedPerturbed h.hS2Z
    (by rwa [vec3_eq_midTriple]) (by rwa [vec4_eq_self])
    (normG_ne_zero_of_eval_clearedGradX_ne_zero hαx hAx (hgx 0 (by decide)))
    (normG_ne_zero_of_eval_clearedGradX_ne_zero hαx hAx (hgx 1 (by decide)))
    (normG_eq_zero_of_clearedGradX_eq_zero hαx hg2_poly)
    (normG_eq_zero_of_clearedGradX_eq_zero hαx hg3_poly)
    (tauUp_layB_lagW3_eq_w123_of_splitProfX hMA h.hΔ hαx hAx)

/-- **`{0, 2}` Unconditional `SingData` Certificate (ZERO `two02BadG`!):** -/
theorem singData_two02_cert [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hT : SingW3SuppEq Q {0, 2}) :
    ∀ x : Fin 4 → K, NondegOnW3 Q {0, 2} x →
      CertTwo02Locus (normC Q x) (normA Q x) (normG Q x) := by
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hg1_poly : clearedGradX Q (lagW3 1) = 0 := by
    by_contra hne; exact absurd ((hT 1).mp hne) (by decide)
  have hg3_poly : clearedGradX Q (lagW3 3) = 0 := by
    by_contra hne; exact absurd ((hT 3).mp hne) (by decide)
  intro x ⟨hαx, hAx, hgx⟩
  exact two02_unconditional_of_s2ZClosureBlockedPerturbed h.hS2Z
    (by rwa [vec3_eq_midTriple]) (by rwa [vec4_eq_self])
    (normG_ne_zero_of_eval_clearedGradX_ne_zero hαx hAx (hgx 0 (by decide)))
    (normG_eq_zero_of_clearedGradX_eq_zero hαx hg1_poly)
    (normG_ne_zero_of_eval_clearedGradX_ne_zero hαx hAx (hgx 2 (by decide)))
    (normG_eq_zero_of_clearedGradX_eq_zero hαx hg3_poly)
    (tauUp_layB_lagW3_eq_w123_of_splitProfX hMA h.hΔ hαx hAx)

/-- **`{0, 3}` Unconditional `SingData` Certificate (ZERO `two03BadG`!):** -/
theorem singData_two03_cert [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hT : SingW3SuppEq Q {0, 3}) :
    ∀ x : Fin 4 → K, NondegOnW3 Q {0, 3} x →
      CertTwo03Locus (normC Q x) (normA Q x) (normG Q x) := by
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hg1_poly : clearedGradX Q (lagW3 1) = 0 := by
    by_contra hne; exact absurd ((hT 1).mp hne) (by decide)
  have hg2_poly : clearedGradX Q (lagW3 2) = 0 := by
    by_contra hne; exact absurd ((hT 2).mp hne) (by decide)
  intro x ⟨hαx, hAx, hgx⟩
  exact two03_unconditional_of_s2ZClosureBlockedPerturbed h.hS2Z
    (by rwa [vec3_eq_midTriple]) (by rwa [vec4_eq_self])
    (normG_ne_zero_of_eval_clearedGradX_ne_zero hαx hAx (hgx 0 (by decide)))
    (normG_eq_zero_of_clearedGradX_eq_zero hαx hg1_poly)
    (normG_eq_zero_of_clearedGradX_eq_zero hαx hg2_poly)
    (normG_ne_zero_of_eval_clearedGradX_ne_zero hαx hAx (hgx 3 (by decide)))
    (tauUp_layB_lagW3_eq_w123_of_splitProfX hMA h.hΔ hαx hAx)

/-- **`{1, 2}` Unconditional `SingData` Certificate (ZERO `two12BadG`!):** -/
theorem singData_two12_cert [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hT : SingW3SuppEq Q {1, 2}) :
    ∀ x : Fin 4 → K, NondegOnW3 Q {1, 2} x →
      CertTwo12Locus (normC Q x) (normA Q x) (normG Q x) := by
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hg0_poly : clearedGradX Q (lagW3 0) = 0 := by
    by_contra hne; exact absurd ((hT 0).mp hne) (by decide)
  have hg3_poly : clearedGradX Q (lagW3 3) = 0 := by
    by_contra hne; exact absurd ((hT 3).mp hne) (by decide)
  intro x ⟨hαx, hAx, hgx⟩
  exact two12_unconditional_of_s2ZClosureBlockedPerturbed h.hS2Z
    (by rwa [vec3_eq_midTriple]) (by rwa [vec4_eq_self])
    (normG_eq_zero_of_clearedGradX_eq_zero hαx hg0_poly)
    (normG_ne_zero_of_eval_clearedGradX_ne_zero hαx hAx (hgx 1 (by decide)))
    (normG_ne_zero_of_eval_clearedGradX_ne_zero hαx hAx (hgx 2 (by decide)))
    (normG_eq_zero_of_clearedGradX_eq_zero hαx hg3_poly)
    (tauUp_layB_lagW3_eq_w123_of_splitProfX hMA h.hΔ hαx hAx)

/-- **`{0}` Unconditional `SingData` Certificate (ZERO `BadG`!):** -/
theorem singData_one0_cert [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hT : SingW3SuppEq Q {0}) :
    ∀ x : Fin 4 → K, NondegOnW3 Q {0} x →
      CertOne0Locus (normC Q x) (normA Q x) (normG Q x) := by
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hg1_poly : clearedGradX Q (lagW3 1) = 0 := by
    by_contra hne; exact absurd ((hT 1).mp hne) (by decide)
  have hg2_poly : clearedGradX Q (lagW3 2) = 0 := by
    by_contra hne; exact absurd ((hT 2).mp hne) (by decide)
  have hg3_poly : clearedGradX Q (lagW3 3) = 0 := by
    by_contra hne; exact absurd ((hT 3).mp hne) (by decide)
  intro x ⟨hαx, hAx, hgx⟩
  exact one0_faces234_nonSurj_of_s2ZClosureBlockedPerturbed h.hS2Z
    (by rwa [vec3_eq_midTriple]) (by rwa [vec4_eq_self])
    (normG_ne_zero_of_eval_clearedGradX_ne_zero hαx hAx (hgx 0 (by decide)))
    (normG_eq_zero_of_clearedGradX_eq_zero hαx hg1_poly)
    (normG_eq_zero_of_clearedGradX_eq_zero hαx hg2_poly)
    (normG_eq_zero_of_clearedGradX_eq_zero hαx hg3_poly)
    (tauUp_layB_lagW3_eq_w123_of_splitProfX hMA h.hΔ hαx hAx)

/-- **`{1}` Unconditional `SingData` Certificate (ZERO `BadG`!):** -/
theorem singData_one1_cert [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) (hT : SingW3SuppEq Q {1}) :
    ∀ x : Fin 4 → K, NondegOnW3 Q {1} x →
      CertOne1Locus (normC Q x) (normA Q x) (normG Q x) := by
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  have hg0_poly : clearedGradX Q (lagW3 0) = 0 := by
    by_contra hne; exact absurd ((hT 0).mp hne) (by decide)
  have hg2_poly : clearedGradX Q (lagW3 2) = 0 := by
    by_contra hne; exact absurd ((hT 2).mp hne) (by decide)
  have hg3_poly : clearedGradX Q (lagW3 3) = 0 := by
    by_contra hne; exact absurd ((hT 3).mp hne) (by decide)
  intro x ⟨hαx, hAx, hgx⟩
  exact one1_pairs_nonSurj_of_s2ZClosureBlockedPerturbed h.hS2Z
    (by rwa [vec3_eq_midTriple]) (by rwa [vec4_eq_self])
    (normG_eq_zero_of_clearedGradX_eq_zero hαx hg0_poly)
    (normG_ne_zero_of_eval_clearedGradX_ne_zero hαx hAx (hgx 1 (by decide)))
    (normG_eq_zero_of_clearedGradX_eq_zero hαx hg2_poly)
    (normG_eq_zero_of_clearedGradX_eq_zero hαx hg3_poly)
    (tauUp_layB_lagW3_eq_w123_of_splitProfX hMA h.hΔ hαx hAx)

/-- **`∅` (`W₃ = 0`) Unconditional `SingData` Certificate (ZERO `BadG`!):** -/
theorem singData_zero_cert [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q)
    (hg0 : ∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0) :
    ∀ x : Fin 4 → K, NondegOnW3 Q ∅ x →
      CertZeroLocus (normC Q x) (normA Q x) (normG Q x) := by
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  intro x ⟨hαx, hAx, _⟩
  exact zero_pencils_of_s2ZClosureBlockedPerturbed h.hS2Z
    (by rwa [vec3_eq_midTriple]) (by rwa [vec4_eq_self])
    (normG_eq_zero_of_clearedGradX_eq_zero hαx (hg0 0))
    (normG_eq_zero_of_clearedGradX_eq_zero hαx (hg0 1))
    (normG_eq_zero_of_clearedGradX_eq_zero hαx (hg0 2))
    (normG_eq_zero_of_clearedGradX_eq_zero hαx (hg0 3))
    (tauUp_layB_lagW3_eq_w123_of_splitProfX hMA h.hΔ hαx hAx)

/-! ### Section 4: Master Cover Theorem (`HypWorldIIS2FifthSing K`) Wired to All 10 Certificates -/

/-- **Unified Unconditional `Sing` Cover Theorem (`HypWorldIIS2FifthSing K`):**
exhaustively partitions `HypWorldIIS2FifthSing K` across all `16` subsets `supp(W₃) ⊆ {0, 1, 2, 3}`
modulo `revDirPoly` symmetry, discharging:
- `{0, 1, 2, 3}` (`World2S2ZSparseAllW3`),
- full-support `W₁`-only (`World2S2ZSparseW1`),
- ALL 4 `|W₃| = 2` `BadG` holes (`World2S2ZCertTwoBadG`), and
- EVERY generic non-survivor support across all 12,287 `layB` supports (`World2S2ZCertHole1`,
  `CertHole0`, `CertTwoBadG`, `CertOne0`, `CertOne1`, `CertZero`),

reducing `HypWorldIIS2FifthSing K` directly to the 9 certified canonical survivor strata (plus `G ≡ 0`). -/
theorem hypWorldIIS2FifthSing_of_certified_survivors [IsAlgClosed K] [CharZero K]
    (h023 : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 2, 3} →
      (∀ p : Fin 4, clearedGradX Q (singV p) = 0) →
      clearedGradX Q (w2V 0) = 0 → clearedGradX Q (w2V 3) = 0 → clearedGradX Q (w2V 4) = 0 →
      (∀ x : Fin 4 → K, NondegOnW3 Q {0, 2, 3} x →
        CertHole1Locus (normC Q x) (normA Q x) (normG Q x)) → False)
    (h123 : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {1, 2, 3} →
      (∀ x : Fin 4 → K, NondegOnW3 Q {1, 2, 3} x →
        CertHole0Locus (normC Q x) (normA Q x) (normG Q x)) → False)
    (h01 : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 1} →
      (∀ x : Fin 4 → K, NondegOnW3 Q {0, 1} x →
        CertTwo01Locus (normC Q x) (normA Q x) (normG Q x)) → False)
    (h02 : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 2} →
      (∀ x : Fin 4 → K, NondegOnW3 Q {0, 2} x →
        CertTwo02Locus (normC Q x) (normA Q x) (normG Q x)) → False)
    (h03 : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0, 3} →
      (∀ x : Fin 4 → K, NondegOnW3 Q {0, 3} x →
        CertTwo03Locus (normC Q x) (normA Q x) (normG Q x)) → False)
    (h12 : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {1, 2} →
      (∀ x : Fin 4 → K, NondegOnW3 Q {1, 2} x →
        CertTwo12Locus (normC Q x) (normA Q x) (normG Q x)) → False)
    (h0 : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {0} →
      (∀ x : Fin 4 → K, NondegOnW3 Q {0} x →
        CertOne0Locus (normC Q x) (normA Q x) (normG Q x)) → False)
    (h1 : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q → SingW3SuppEq Q {1} →
      (∀ x : Fin 4 → K, NondegOnW3 Q {1} x →
        CertOne1Locus (normC Q x) (normA Q x) (normG Q x)) → False)
    (hW3ZeroNonzero : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q →
      (∀ q : Fin 4, clearedGradX Q (lagW3 q) = 0) →
      ((∃ r : Fin 6, clearedGradX Q (w2V r) ≠ 0) ∨
        ((∀ r : Fin 6, clearedGradX Q (w2V r) = 0) ∧
          (∃ p₁ : Fin 4, clearedGradX Q (singV p₁) ≠ 0) ∧
          (∃ p₀ : Fin 4, clearedGradX Q (singV p₀) = 0))) →
      (∀ x : Fin 4 → K, NondegOnW3 Q ∅ x →
        CertZeroLocus (normC Q x) (normA Q x) (normG Q x)) → False)
    (hZeroGrad : ∀ Q : MvPolynomial (Vertex 4) K, SingData Q →
      (∀ v : Vertex 4, v ≠ top4V → clearedGradX Q v = 0) → False) :
    HypWorldIIS2FifthSing K :=
  hypWorldIIS2FifthSing_of_open_orbits
    (fun Q h hT ↦
      let ⟨hc, ha0, ha3, ha4, hpt⟩ := singData_hole1_cert h hT
      h023 Q h hT hc ha0 ha3 ha4 hpt)
    (fun Q h hT ↦ h123 Q h hT (singData_hole0_cert h hT))
    (fun Q h hT ↦ h01 Q h hT (singData_two01_cert h hT))
    (fun Q h hT ↦ h02 Q h hT (singData_two02_cert h hT))
    (fun Q h hT ↦ h03 Q h hT (singData_two03_cert h hT))
    (fun Q h hT ↦ h12 Q h hT (singData_two12_cert h hT))
    (fun Q h hT ↦ h0 Q h hT (singData_one0_cert h hT))
    (fun Q h hT ↦ h1 Q h hT (singData_one1_cert h hT))
    (fun Q h hg0 hnz ↦ hW3ZeroNonzero Q h hg0 hnz (singData_zero_cert h hg0))
    hZeroGrad

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
