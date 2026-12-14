module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafAlphaFinal
public import IntegrableSystems.BHCC.GlobalO1LevelInf.RatJacobian

/-!
# Leaf `(α)` Global Zariski Dichotomy, `invertPoly` Transport, and `V(Ω₆)` Tanh Dominance

This module builds directly on `LeafAlphaFinal`, `LeafAlphaClose`, and `RatJacobian` to establish:

1. **Exact `invertPoly` transport (`eval_topABSub_invertPoly`, `vanishFourS1Blocks_invertPoly`,
   `inRegimeI1_invertPoly`, `inRegimeI1_complementPoly_invertPoly_iff`, `w1DiagAlpha_invertPoly_ne_zero`):**
   Swaps `topASub ↔ topBSub` (up to `∏ v : NonTop4, f v`), preserves `VanishFourS1Blocks` and
   `InRegimeI1` (and `InRegimeI1 ∘ complementPoly`), and reduces `w1DiagAlpha P = 0 ∧ w1DiagBeta P ≠ 0`
   to `w1DiagAlpha (invertPoly P) ≠ 0`.
2. **Exact `commonTranslate` Wronskian & `pderiv` invariance (`eval_pderiv_topABSub_commonTranslate`,
   `eval_wronskianSub_commonTranslate`):**
   `wronskianSub (commonTranslate c P) w` evaluated at `f` equals `wronskianSub P w` at `f + c`.
3. **Global Zariski Dichotomy on `K²` (`leafAlpha_zariski_dichotomy`):**
   Over ANY infinite field `K`, for any `AllDegCandidate P` in Leaf `(α)` with `w1DiagAlpha P ≠ 0`,
   fixing `y₀ : Fin 4 → K` with `α₀ ≠ 0`:
   - **Either (C1):** at every `(x₀, x₁)` with `α₀(x₀, x₁) ≠ 0`, `(topASub P, topBSub P)` vanishes
     identically at `W₀ = x₁` and `W₃ = (-β₀/α₀)⁴` for all `(u, w)`;
   - **Or (C2):** at every `(x₀, x₁)` with `α₀(x₀, x₁) ≠ 0`, `Ω₆` divides
     `α₀(x₀, x₁) · ∂_{u_0} (topBSub P) - β₀(x₀, x₁) · ∂_{u_0} (topASub P)` specialized at `(x₀, x₁)`.
4. **Immediate Discharge of `(C1)` when `c` depends on `x₀` (`leafAlpha_C1_depX0_imp_complement_inRegimeI1`):**
   When `∃ x₀₁ x₀₂ x₁, α₀(x₀₁, x₁) · β₀(x₀₂, x₁) ≠ β₀(x₀₁, x₁) · α₀(x₀₂, x₁)`, `(C1)` forces
   `InRegimeI1 (complementPoly P)`.
5. **Tanh Dominance on `V(Ω₆)` (`omega6Poly_dvd_of_eval_tanh_eq_zero`):**
   Over `[CharZero K]`, any multiaffine `F : MvPolynomial (Fin 6) K` vanishing on the 5-parameter
   rational locus `w_{ab} = (s_a + s_b)/(1 + c s_a s_b)` is divisible by `omega6Poly`.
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

section InvertAndTranslateTransport

variable {K : Type*} [Field K]

/-- Exact evaluation of `topASub (invertPoly P)` and `topBSub (invertPoly P)` at any all-nonzero
`f : NonTop4 → K`. -/
theorem eval_topABSub_invertPoly [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (f : NonTop4 → K) (hf : ∀ v : NonTop4, f v ≠ 0) :
    eval f (topASub (invertPoly P)) = (∏ v : NonTop4, f v) * eval (fun v ↦ (f v)⁻¹) (topBSub P) ∧
    eval f (topBSub (invertPoly P)) = (∏ v : NonTop4, f v) * eval (fun v ↦ (f v)⁻¹) (topASub P) := by
  classical
  have hQMA : IsMultiAffine (invertPoly P) := isMultiAffine_invertPoly P
  have heval_ext (R : MvPolynomial (Vertex 4) K) (hR : IsMultiAffine R) (g : NonTop4 → K) (t : K) :
      eval (extTop4 g t) R = t * eval g (topASub R) + eval g (topBSub R) := by
    conv_lhs => rw [topASub_eq_rename_inv hR]
    rw [map_add, map_mul, eval_X, eval_rename, eval_rename]
    have h1 : extTop4 g t top4V = t := by simp [extTop4]
    have h2 : extTop4 g t ∘ Subtype.val = g := funext fun v ↦ by simp [extTop4, v.2]
    rw [h1, h2]
  have hprod_split (t : K) :
      (∏ v : Vertex 4, extTop4 f t v) = t * (∏ v : NonTop4, f v) := by
    rw [← Finset.mul_prod_erase Finset.univ (fun v : Vertex 4 ↦ extTop4 f t v) (Finset.mem_univ top4V)]
    have htop : extTop4 f t top4V = t := by simp [extTop4]
    rw [htop]
    refine congrArg (t * ·) (Finset.prod_bij (fun (v : NonTop4) _ ↦ v.1)
      (fun v _ ↦ Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, (Finset.mem_erase.mp hv).1⟩, Finset.mem_univ _, rfl⟩)
      (fun v _ ↦ by simp [extTop4, v.2])).symm
  have hlin (t : K) (ht : t ≠ 0) :
      t * eval f (topASub (invertPoly P)) + eval f (topBSub (invertPoly P)) =
        t * ((∏ v : NonTop4, f v) * eval (fun v ↦ (f v)⁻¹) (topBSub P)) +
        (∏ v : NonTop4, f v) * eval (fun v ↦ (f v)⁻¹) (topASub P) := by
    have hfnz : ∀ v : Vertex 4, extTop4 f t v ≠ 0 := fun v ↦ by
      by_cases hv : v = top4V
      · subst hv; simpa [extTop4] using ht
      · simp [extTop4, hv]; exact hf ⟨v, hv⟩
    have h1 := eval_invertPoly hMA (extTop4 f t) hfnz
    rw [heval_ext (invertPoly P) hQMA f t, hprod_split t] at h1
    have hinv_fn : (fun v : Vertex 4 ↦ (extTop4 f t v)⁻¹) = extTop4 (fun v ↦ (f v)⁻¹) t⁻¹ := by
      funext v; by_cases hv : v = top4V <;> simp [extTop4, hv]
    rw [hinv_fn, heval_ext P hMA (fun v ↦ (f v)⁻¹) t⁻¹] at h1
    rw [h1]
    have htc : t * t⁻¹ = 1 := mul_inv_cancel₀ ht
    calc t * (∏ v : NonTop4, f v) * (t⁻¹ * eval (fun v ↦ (f v)⁻¹) (topASub P) +
            eval (fun v ↦ (f v)⁻¹) (topBSub P))
        = (t * t⁻¹) * ((∏ v : NonTop4, f v) * eval (fun v ↦ (f v)⁻¹) (topASub P)) +
          t * ((∏ v : NonTop4, f v) * eval (fun v ↦ (f v)⁻¹) (topBSub P)) := by ring
      _ = t * ((∏ v : NonTop4, f v) * eval (fun v ↦ (f v)⁻¹) (topBSub P)) +
          (∏ v : NonTop4, f v) * eval (fun v ↦ (f v)⁻¹) (topASub P) := by rw [htc, one_mul]; ring
  have hfin : (({0, 1} : Finset K) : Set K).Finite := Finset.finite_toSet _
  obtain ⟨t, -, ht⟩ := ((Set.infinite_univ : (Set.univ : Set K).Infinite).sdiff hfin).nonempty
  have ht0 : t ≠ 0 := fun h0 ↦ ht (by simp [h0])
  have ht1 : t ≠ 1 := fun h1 ↦ ht (by simp [h1])
  have h1 := hlin 1 one_ne_zero
  have h2 := hlin t ht0
  have hA : eval f (topASub (invertPoly P)) = (∏ v : NonTop4, f v) * eval (fun v ↦ (f v)⁻¹) (topBSub P) := by
    have hsub : (t - 1) * (eval f (topASub (invertPoly P)) -
        (∏ v : NonTop4, f v) * eval (fun v ↦ (f v)⁻¹) (topBSub P)) = 0 := by
      linear_combination h2 - h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr ht1))
  refine ⟨hA, ?_⟩
  linear_combination h1 - hA

/-- `invertPoly` preserves `InRegimeI1`. -/
theorem inRegimeI1_invertPoly [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hI1 : InRegimeI1 P) :
    InRegimeI1 (invertPoly P) := by
  classical
  let w1_0 : Vertex 4 := ![true, false, false, false]
  let coll : Vertex 4 → Vertex 4 := fun v ↦ if Cube.weight v = 1 then w1_0 else v
  let G : MvPolynomial (Vertex 4) K := rename coll (invertPoly P)
  have hG0 : G = 0 := by
    have hprod_ne : (∏ v : Vertex 4, (X v : MvPolynomial (Vertex 4) K)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun v _ ↦ X_ne_zero v
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod_ne fun f hf ↦ ?_
    rw [map_prod, Finset.prod_ne_zero_iff] at hf
    have hfnz : ∀ v : Vertex 4, f v ≠ 0 := fun v ↦ by simpa using hf v (Finset.mem_univ v)
    have hcnz : ∀ v : Vertex 4, (f ∘ coll) v ≠ 0 := fun v ↦ hfnz (coll v)
    dsimp only [G]
    rw [eval_rename, eval_invertPoly hMA (f ∘ coll) hcnz]
    have hinv : eval (fun v ↦ ((f ∘ coll) v)⁻¹) P = 0 := by
      refine hI1 _ fun v hv1 ↦ ?_
      have hw1_0 : Cube.weight w1_0 = 1 := by decide
      change ((f (if Cube.weight v = 1 then w1_0 else v))⁻¹) =
        ((f (if Cube.weight w1_0 = 1 then w1_0 else w1_0))⁻¹)
      simp only [hv1, hw1_0, ↓reduceIte]
    rw [hinv, mul_zero]
  intro x hx
  have hxeq : x = x ∘ coll := by
    funext v; dsimp only [Function.comp_apply, coll]
    split_ifs with h1
    · exact hx v h1
    · rfl
  rw [hxeq, ← eval_rename]
  exact congrArg (MvPolynomial.eval x) hG0

/-- `InRegimeI1 (complementPoly (invertPoly P)) ↔ InRegimeI1 (complementPoly P)`. -/
theorem inRegimeI1_complementPoly_invertPoly_iff [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) :
    InRegimeI1 (complementPoly (invertPoly P)) ↔ InRegimeI1 (complementPoly P) := by
  have hcomm : complementPoly (invertPoly P) = invertPoly (complementPoly P) := by
    have hprod_ne : (∏ v : Vertex 4, (X v : MvPolynomial (Vertex 4) K)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun v _ ↦ X_ne_zero v
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod_ne fun f hf ↦ ?_)
    rw [map_prod, Finset.prod_ne_zero_iff] at hf
    have hfnz : ∀ v : Vertex 4, f v ≠ 0 := fun v ↦ by simpa using hf v (Finset.mem_univ v)
    rw [map_sub, complementPoly, eval_rename, eval_invertPoly hMA (f ∘ vertexComplement) (fun v ↦ hfnz _),
      eval_invertPoly (isMultiAffine_complementPoly hMA) f hfnz, complementPoly, eval_rename]
    have hprod_eq : (∏ v : Vertex 4, (f ∘ vertexComplement) v) = ∏ v : Vertex 4, f v :=
      Equiv.prod_comp (Equiv.ofBijective vertexComplement
        ⟨fun a b h ↦ by simpa [vertexComplement_involutive] using congrArg vertexComplement h,
         fun b ↦ ⟨vertexComplement b, vertexComplement_involutive b⟩⟩) f
    have hfn_eq : (fun v : Vertex 4 ↦ ((f ∘ vertexComplement) v)⁻¹) =
        (fun v : Vertex 4 ↦ (f v)⁻¹) ∘ vertexComplement := rfl
    rw [hprod_eq, hfn_eq, sub_self]
  constructor
  · intro h
    rw [← invertPoly_involutive (isMultiAffine_complementPoly hMA)]
    rw [hcomm] at h
    exact inRegimeI1_invertPoly (isMultiAffine_invertPoly _) h
  · intro h
    rw [hcomm]
    exact inRegimeI1_invertPoly (isMultiAffine_complementPoly hMA) h

/-- `invertPoly` preserves `VanishFourS1Blocks`. -/
theorem vanishFourS1Blocks_invertPoly [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (h4S1 : VanishFourS1Blocks P) :
    VanishFourS1Blocks (invertPoly P) := by
  classical
  have hblk (idx : Fin 6 → Fin 4)
      (hP : ∀ (x₀ x₁ : K) (u : Fin 4 → K) (y : Fin 4 → K),
        eval (w1DiagProfile x₀ x₁ (u ∘ idx) y) (topASub P) = 0 ∧
        eval (w1DiagProfile x₀ x₁ (u ∘ idx) y) (topBSub P) = 0) :
      ∀ (x₀ x₁ : K) (u : Fin 4 → K) (y : Fin 4 → K),
        eval (w1DiagProfile x₀ x₁ (u ∘ idx) y) (topASub (invertPoly P)) = 0 ∧
        eval (w1DiagProfile x₀ x₁ (u ∘ idx) y) (topBSub (invertPoly P)) = 0 := by
    let sub10 : NonTop4 → MvPolynomial (Fin 2 ⊕ Fin 4 ⊕ Fin 4) K := fun v ↦
      if Cube.weight v.1 = 0 then X (Sum.inl 0)
      else if Cube.weight v.1 = 1 then X (Sum.inl 1)
      else if Cube.weight v.1 = 2 then X (Sum.inr (Sum.inl (idx (lagW2Idx v.1))))
      else X (Sum.inr (Sum.inr (lagW3Idx v.1)))
    have hsub_ev (R : MvPolynomial NonTop4 K) (x₀ x₁ : K) (u y : Fin 4 → K) :
        eval (Sum.elim ![x₀, x₁] (Sum.elim u y)) (aeval sub10 R) =
          eval (w1DiagProfile x₀ x₁ (u ∘ idx) y) R := by
      rw [eval_aeval_eq]
      refine eval_congr_vars fun v _ ↦ ?_
      dsimp only [sub10, w1DiagProfile]
      split_ifs <;> simp
    have hprod_ne : (∏ s : Fin 2 ⊕ Fin 4 ⊕ Fin 4, (X s : MvPolynomial (Fin 2 ⊕ Fin 4 ⊕ Fin 4) K)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s _ ↦ X_ne_zero s
    have hzero (R : MvPolynomial NonTop4 K) (hR : R = topASub (invertPoly P) ∨ R = topBSub (invertPoly P)) :
        aeval sub10 R = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod_ne fun z hz ↦ ?_
      rw [map_prod, Finset.prod_ne_zero_iff] at hz
      have hznz : ∀ s, z s ≠ 0 := fun s ↦ by simpa using hz s (Finset.mem_univ s)
      let x₀ := z (Sum.inl 0)
      let x₁ := z (Sum.inl 1)
      let u : Fin 4 → K := fun r ↦ z (Sum.inr (Sum.inl r))
      let y : Fin 4 → K := fun m ↦ z (Sum.inr (Sum.inr m))
      have hzeq : z = Sum.elim ![x₀, x₁] (Sum.elim u y) := by
        funext s; cases s with
        | inl r => fin_cases r <;> rfl
        | inr s' => cases s' <;> rfl
      rw [hzeq, hsub_ev]
      have hfnz : ∀ v : NonTop4, w1DiagProfile x₀ x₁ (u ∘ idx) y v ≠ 0 := fun v ↦ by
        dsimp only [w1DiagProfile]; split_ifs
        · exact hznz (Sum.inl 0)
        · exact hznz (Sum.inl 1)
        · exact hznz (Sum.inr (Sum.inl _))
        · exact hznz (Sum.inr (Sum.inr _))
      have hinv_prof : (fun v : NonTop4 ↦ (w1DiagProfile x₀ x₁ (u ∘ idx) y v)⁻¹) =
          w1DiagProfile x₀⁻¹ x₁⁻¹ ((fun r ↦ (u r)⁻¹) ∘ idx) (fun m ↦ (y m)⁻¹) := by
        funext v; dsimp only [w1DiagProfile, Function.comp_apply]; split_ifs <;> rfl
      rcases hR with rfl | rfl
      · rw [(eval_topABSub_invertPoly hMA _ hfnz).1, hinv_prof, (hP _ _ _ _).2, mul_zero]
      · rw [(eval_topABSub_invertPoly hMA _ hfnz).2, hinv_prof, (hP _ _ _ _).1, mul_zero]
    intro x₀ x₁ u y
    constructor
    · rw [← hsub_ev, hzero _ (Or.inl rfl), map_zero]
    · rw [← hsub_ev, hzero _ (Or.inr rfl), map_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x₀ x₁ t w3 w4 w5 y
    have h0 := hblk ![0, 0, 0, 1, 2, 3] (fun a b u y' ↦ by
      have hcomp : u ∘ ![0, 0, 0, 1, 2, 3] = ![u 0, u 0, u 0, u 1, u 2, u 3] := by
        funext k; fin_cases k <;> rfl
      rw [hcomp]; exact h4S1.1 a b (u 0) (u 1) (u 2) (u 3) y') x₀ x₁ ![t, w3, w4, w5] y
    have hcomp : (![t, w3, w4, w5] : Fin 4 → K) ∘ ![0, 0, 0, 1, 2, 3] = ![t, t, t, w3, w4, w5] := by
      funext k; fin_cases k <;> rfl
    rwa [hcomp] at h0
  · intro x₀ x₁ t w1 w2 w5 y
    have h0 := hblk ![0, 1, 2, 0, 0, 3] (fun a b u y' ↦ by
      have hcomp : u ∘ ![0, 1, 2, 0, 0, 3] = ![u 0, u 1, u 2, u 0, u 0, u 3] := by
        funext k; fin_cases k <;> rfl
      rw [hcomp]; exact h4S1.2.1 a b (u 0) (u 1) (u 2) (u 3) y') x₀ x₁ ![t, w1, w2, w5] y
    have hcomp : (![t, w1, w2, w5] : Fin 4 → K) ∘ ![0, 1, 2, 0, 0, 3] = ![t, w1, w2, t, t, w5] := by
      funext k; fin_cases k <;> rfl
    rwa [hcomp] at h0
  · intro x₀ x₁ t w0 w2 w4 y
    have h0 := hblk ![1, 0, 2, 0, 3, 0] (fun a b u y' ↦ by
      have hcomp : u ∘ ![1, 0, 2, 0, 3, 0] = ![u 1, u 0, u 2, u 0, u 3, u 0] := by
        funext k; fin_cases k <;> rfl
      rw [hcomp]; exact h4S1.2.2.1 a b (u 0) (u 1) (u 2) (u 3) y') x₀ x₁ ![t, w0, w2, w4] y
    have hcomp : (![t, w0, w2, w4] : Fin 4 → K) ∘ ![1, 0, 2, 0, 3, 0] = ![w0, t, w2, t, w4, t] := by
      funext k; fin_cases k <;> rfl
    rwa [hcomp] at h0
  · intro x₀ x₁ t w0 w1 w3 y
    have h0 := hblk ![1, 2, 0, 3, 0, 0] (fun a b u y' ↦ by
      have hcomp : u ∘ ![1, 2, 0, 3, 0, 0] = ![u 1, u 2, u 0, u 3, u 0, u 0] := by
        funext k; fin_cases k <;> rfl
      rw [hcomp]; exact h4S1.2.2.2 a b (u 0) (u 1) (u 2) (u 3) y') x₀ x₁ ![t, w0, w1, w3] y
    have hcomp : (![t, w0, w1, w3] : Fin 4 → K) ∘ ![1, 2, 0, 3, 0, 0] = ![w0, w1, t, w3, t, t] := by
      funext k; fin_cases k <;> rfl
    rwa [hcomp] at h0

/-- If `P` is in Leaf `(α)` with `w1DiagAlpha P = 0` and `¬ InRegimeI1 P`, then
`w1DiagAlpha (invertPoly P) ≠ 0`! -/
theorem w1DiagAlpha_invertPoly_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h4S1 : VanishFourS1Blocks P)
    (hα0 : w1DiagAlpha P = 0) (hnotI1 : ¬ InRegimeI1 P) :
    w1DiagAlpha (invertPoly P) ≠ 0 := by
  classical
  have hA1 : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (h.multiAffine u)) v
  have hB1 : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le h.multiAffine v
  have hβ_ne : w1DiagBeta P ≠ 0 := by
    intro hβ0
    apply hnotI1
    intro x hx
    let x₀ := x (fun _ ↦ false)
    let x₁ := x ![true, false, false, false]
    let w : Fin 6 → K := fun s ↦ x (lagW2 s)
    let y : Fin 4 → K := fun m ↦ x (lagW3 m)
    have hprof : (fun v : NonTop4 ↦ x v.1) = w1DiagProfile x₀ x₁ w y := by
      funext v; dsimp only [w1DiagProfile]
      by_cases hw0 : Cube.weight v.1 = 0
      · have hv0 : v.1 = fun _ ↦ false := by revert v hw0; decide
        rw [ite_eq_left hw0, hv0]
      · by_cases hw1 : Cube.weight v.1 = 1
        · rw [ite_eq_right hw0, ite_eq_left hw1]; exact hx v.1 hw1
        · by_cases hw2 : Cube.weight v.1 = 2
          · have hv2 : lagW2 (lagW2Idx v.1) = v.1 := by
              have : ∀ u : Vertex 4, Cube.weight u = 2 → lagW2 (lagW2Idx u) = u := by decide
              exact this v.1 hw2
            rw [ite_eq_right hw0, ite_eq_right hw1, ite_eq_left hw2]; dsimp only [w]; rw [hv2]
          · have hw3 : Cube.weight v.1 = 3 := by
              have hle := Cube.CountingCompletion.weight_le v.1
              have hne4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
              omega
            have hv3 : lagW3 (lagW3Idx v.1) = v.1 := by
              have : ∀ u : Vertex 4, Cube.weight u = 3 → lagW3 (lagW3Idx u) = u := by decide
              exact this v.1 hw3
            rw [ite_eq_right hw0, ite_eq_right hw1, ite_eq_right hw2]; dsimp only [y]; rw [hv3]
    have hA_ev : eval (fun v : NonTop4 ↦ x v.1) (topASub P) = 0 := by
      rw [hprof, w1Diag_eq_mul_omega6 hA1 x₀ x₁ y
        (fun t w3 w4 w5 ↦ (h4S1.1 x₀ x₁ t w3 w4 w5 y).1)
        (fun t w1 w2 w5 ↦ (h4S1.2.1 x₀ x₁ t w1 w2 w5 y).1)
        (fun t w0 w2 w4 ↦ (h4S1.2.2.1 x₀ x₁ t w0 w2 w4 y).1)
        (fun t w0 w1 w3 ↦ (h4S1.2.2.2 x₀ x₁ t w0 w1 w3 y).1) w,
        ← eval_w1DiagAlpha, hα0, map_zero, zero_mul]
    have hB_ev : eval (fun v : NonTop4 ↦ x v.1) (topBSub P) = 0 := by
      rw [hprof, w1Diag_eq_mul_omega6 hB1 x₀ x₁ y
        (fun t w3 w4 w5 ↦ (h4S1.1 x₀ x₁ t w3 w4 w5 y).2)
        (fun t w1 w2 w5 ↦ (h4S1.2.1 x₀ x₁ t w1 w2 w5 y).2)
        (fun t w0 w2 w4 ↦ (h4S1.2.2.1 x₀ x₁ t w0 w2 w4 y).2)
        (fun t w0 w1 w3 ↦ (h4S1.2.2.2 x₀ x₁ t w0 w1 w3 y).2) w,
        ← eval_w1DiagBeta, hβ0, map_zero, zero_mul]
    conv_lhs => rw [topASub_eq_rename_inv h.multiAffine]
    rw [map_add, map_mul, eval_X, eval_rename, eval_rename]
    change x top4V * eval (fun v : NonTop4 ↦ x v.1) (topASub P) +
      eval (fun v : NonTop4 ↦ x v.1) (topBSub P) = 0
    rw [hA_ev, hB_ev, mul_zero, add_zero]
  have hprod_β : (∏ s : Fin 2 ⊕ Fin 4, (X s : MvPolynomial (Fin 2 ⊕ Fin 4) K)) * w1DiagBeta P ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun s _ ↦ X_ne_zero s) hβ_ne
  obtain ⟨z, hz⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod_β
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hz
  have hznz : ∀ s, z s ≠ 0 := fun s ↦ by simpa using hz.1 s (Finset.mem_univ s)
  have hom_ne : (omega6Poly (K := K)) ≠ 0 := irreducible_omega6Poly.ne_zero
  have hprod_w : (∏ s : Fin 6, (X s : MvPolynomial (Fin 6) K)) * omega6Poly ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun s _ ↦ X_ne_zero s) hom_ne
  obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod_w
  rw [map_mul, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hw
  have hwnz : ∀ s, w s ≠ 0 := fun s ↦ by simpa using hw.1 s (Finset.mem_univ s)
  let x₀ := z (Sum.inl 0)
  let x₁ := z (Sum.inl 1)
  let y : Fin 4 → K := fun m ↦ z (Sum.inr m)
  have hzeq : z = Sum.elim ![x₀, x₁] y := by
    funext s; cases s with
    | inl r => fin_cases r <;> rfl
    | inr m => rfl
  let f : NonTop4 → K := w1DiagProfile x₀⁻¹ x₁⁻¹ (fun s ↦ (w s)⁻¹) (fun m ↦ (y m)⁻¹)
  have hfnz : ∀ v : NonTop4, f v ≠ 0 := fun v ↦ by
    dsimp only [f, w1DiagProfile]; split_ifs
    · exact inv_ne_zero (hznz (Sum.inl 0))
    · exact inv_ne_zero (hznz (Sum.inl 1))
    · exact inv_ne_zero (hwnz _)
    · exact inv_ne_zero (hznz (Sum.inr _))
  have hinv_f : (fun v : NonTop4 ↦ (f v)⁻¹) = w1DiagProfile x₀ x₁ w y := by
    funext v; dsimp only [f, w1DiagProfile]; split_ifs <;> simp
  have hAinv_ne : eval f (topASub (invertPoly P)) ≠ 0 := by
    rw [(eval_topABSub_invertPoly h.multiAffine f hfnz).1, hinv_f]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun v _ ↦ hfnz v) ?_
    rw [w1Diag_eq_mul_omega6 hB1 x₀ x₁ y
      (fun t w3 w4 w5 ↦ (h4S1.1 x₀ x₁ t w3 w4 w5 y).2)
      (fun t w1 w2 w5 ↦ (h4S1.2.1 x₀ x₁ t w1 w2 w5 y).2)
      (fun t w0 w2 w4 ↦ (h4S1.2.2.1 x₀ x₁ t w0 w2 w4 y).2)
      (fun t w0 w1 w3 ↦ (h4S1.2.2.2 x₀ x₁ t w0 w1 w3 y).2) w, ← eval_w1DiagBeta, ← hzeq]
    exact mul_ne_zero hz.2 hw.2
  intro hαinv0
  have h4S1' := vanishFourS1Blocks_invertPoly h.multiAffine h4S1
  have hA1' : ∀ v : NonTop4, (topASub (invertPoly P)).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u _).trans (isMultiAffine_invertPoly P u)) v
  apply hAinv_ne
  dsimp only [f]
  rw [w1Diag_eq_mul_omega6 hA1' x₀⁻¹ x₁⁻¹ (fun m ↦ (y m)⁻¹)
    (fun t w3 w4 w5 ↦ (h4S1'.1 _ _ t w3 w4 w5 _).1)
    (fun t w1 w2 w5 ↦ (h4S1'.2.1 _ _ t w1 w2 w5 _).1)
    (fun t w0 w2 w4 ↦ (h4S1'.2.2.1 _ _ t w0 w2 w4 _).1)
    (fun t w0 w1 w3 ↦ (h4S1'.2.2.2 _ _ t w0 w1 w3 _).1) (fun s ↦ (w s)⁻¹),
    ← eval_w1DiagAlpha, hαinv0, map_zero, zero_mul]

/-- Exact transport of `pderiv u (topASub (commonTranslate c P))` and
`pderiv u (topBSub (commonTranslate c P))`. -/
theorem eval_pderiv_topABSub_commonTranslate [Infinite K] (c : K) {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (u : NonTop4) (f : NonTop4 → K) :
    eval f (pderiv u (topASub (commonTranslate c P))) =
      eval (fun v ↦ f v + c) (pderiv u (topASub P)) ∧
    eval f (pderiv u (topBSub (commonTranslate c P))) =
      eval (fun v ↦ f v + c) (pderiv u (topBSub P)) +
      c * eval (fun v ↦ f v + c) (pderiv u (topASub P)) := by
  have hQMA : IsMultiAffine (commonTranslate c P) := fun v ↦ by
    rw [commonTranslate, degreeOf_substitute_eq_allDeg (fun _ ↦ 1) (fun _ ↦ c) (fun _ ↦ one_ne_zero)]
    exact hMA v
  have hA1 : (topASub P).degreeOf u ≤ 1 :=
    degreeOf_restrictNonTop_le (fun r ↦ (degreeOf_pderiv_le' top4V r P).trans (hMA r)) u
  have hB1 : (topBSub P).degreeOf u ≤ 1 := degreeOf_restrictNonTop_le hMA u
  have hQA1 : (topASub (commonTranslate c P)).degreeOf u ≤ 1 :=
    degreeOf_restrictNonTop_le (fun r ↦ (degreeOf_pderiv_le' top4V r _).trans (hQMA r)) u
  have hQB1 : (topBSub (commonTranslate c P)).degreeOf u ≤ 1 := degreeOf_restrictNonTop_le hQMA u
  have hupd (t : K) : (fun v : NonTop4 ↦ update f u t v + c) = update (fun v ↦ f v + c) u (t + c) := by
    funext v; by_cases hv : v = u <;> simp [hv]
  have hA1' := eval_update_of_degreeOf_le_one hQA1 f 1
  have hPA0 := eval_update_of_degreeOf_le_one hA1 (fun v ↦ f v + c) c
  have hPA1 := eval_update_of_degreeOf_le_one hA1 (fun v ↦ f v + c) (1 + c)
  rw [(eval_topABSub_commonTranslate c hMA (update f u 1)).1,
      (eval_topABSub_commonTranslate c hMA (update f u 0)).1, hupd 1, hupd 0, zero_add] at hA1'
  have hB1' := eval_update_of_degreeOf_le_one hQB1 f 1
  have hPB0 := eval_update_of_degreeOf_le_one hB1 (fun v ↦ f v + c) c
  have hPB1 := eval_update_of_degreeOf_le_one hB1 (fun v ↦ f v + c) (1 + c)
  rw [(eval_topABSub_commonTranslate c hMA (update f u 1)).2,
      (eval_topABSub_commonTranslate c hMA (update f u 0)).2, hupd 1, hupd 0, zero_add] at hB1'
  constructor
  · linear_combination -hA1' + hPA1 - hPA0
  · linear_combination -hB1' + hPB1 - hPB0 + c * (hPA1 - hPA0)

/-- Exact invariance of `wronskianSub` under `commonTranslate c`. -/
theorem eval_wronskianSub_commonTranslate [Infinite K] (c : K) {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (w : NonTop4) (f : NonTop4 → K) :
    eval f (wronskianSub (commonTranslate c P) w) =
      eval (fun v ↦ f v + c) (wronskianSub P w) := by
  rw [wronskianSub, wronskianSub, map_sub, map_mul, map_mul, map_sub, map_mul, map_mul]
  rw [(eval_topABSub_commonTranslate c hMA f).1, (eval_topABSub_commonTranslate c hMA f).2,
      (eval_pderiv_topABSub_commonTranslate c hMA w f).1,
      (eval_pderiv_topABSub_commonTranslate c hMA w f).2]
  ring

end InvertAndTranslateTransport

/-! ## 2. Helpers & Global Zariski Dichotomy on `K²` -/

section ZariskiDichotomyAndC1

variable {K : Type*} [Field K]

private theorem omega6Q1_degreeOf_zero : (omega6Q1 (K := K)).degreeOf 0 = 0 := by
  unfold omega6Q1
  have hd (a b : Fin 6) (ha : a ≠ 0) (hb : b ≠ 0) :
      ((X a : MvPolynomial (Fin 6) K) * X b).degreeOf 0 = 0 := by
    have h1 := degreeOf_mul_le (0 : Fin 6) (X a : MvPolynomial (Fin 6) K) (X b)
    rw [degreeOf_X, degreeOf_X] at h1
    simp only [ha.symm, hb.symm, ↓reduceIte] at h1; omega
  have hadd {f g : MvPolynomial (Fin 6) K} (hf : f.degreeOf 0 = 0) (hg : g.degreeOf 0 = 0) :
      (f + g).degreeOf 0 = 0 := by
    have := (degreeOf_add_le 0 f g).trans (max_le (le_of_eq hf) (le_of_eq hg)); omega
  have hsub {f g : MvPolynomial (Fin 6) K} (hf : f.degreeOf 0 = 0) (hg : g.degreeOf 0 = 0) :
      (f - g).degreeOf 0 = 0 := by
    have := (degreeOf_sub_le 0 f g).trans (max_le (le_of_eq hf) (le_of_eq hg)); omega
  exact hsub (hadd (hsub (hadd (hsub (hd 1 4 (by decide) (by decide))
    (hd 1 5 (by decide) (by decide))) (hd 2 5 (by decide) (by decide)))
    (hd 2 3 (by decide) (by decide))) (hd 3 5 (by decide) (by decide)))
    (hd 4 5 (by decide) (by decide))

private theorem omega6Q0_degreeOf_zero : (omega6Q0 (K := K)).degreeOf 0 = 0 := by
  unfold omega6Q0
  have hd (a b c : Fin 6) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
      ((X a : MvPolynomial (Fin 6) K) * X b * X c).degreeOf 0 = 0 := by
    have h1 := degreeOf_mul_le (0 : Fin 6) ((X a : MvPolynomial (Fin 6) K) * X b) (X c)
    have h2 := degreeOf_mul_le (0 : Fin 6) (X a : MvPolynomial (Fin 6) K) (X b)
    rw [degreeOf_X] at h1; rw [degreeOf_X, degreeOf_X] at h2
    simp only [ha.symm, hb.symm, hc.symm, ↓reduceIte] at h1 h2; omega
  have hadd {f g : MvPolynomial (Fin 6) K} (hf : f.degreeOf 0 = 0) (hg : g.degreeOf 0 = 0) :
      (f + g).degreeOf 0 = 0 := by
    have := (degreeOf_add_le 0 f g).trans (max_le (le_of_eq hf) (le_of_eq hg)); omega
  have hsub {f g : MvPolynomial (Fin 6) K} (hf : f.degreeOf 0 = 0) (hg : g.degreeOf 0 = 0) :
      (f - g).degreeOf 0 = 0 := by
    have := (degreeOf_sub_le 0 f g).trans (max_le (le_of_eq hf) (le_of_eq hg)); omega
  exact hsub (hadd (hadd (hsub (hsub (hd 1 2 3 (by decide) (by decide) (by decide))
    (hd 1 2 4 (by decide) (by decide) (by decide))) (hd 1 3 4 (by decide) (by decide) (by decide)))
    (hd 1 4 5 (by decide) (by decide) (by decide))) (hd 2 3 4 (by decide) (by decide) (by decide)))
    (hd 2 3 5 (by decide) (by decide) (by decide))

private theorem omega6Poly_degreeOf_zero_ne_zero : (omega6Poly (K := K)).degreeOf 0 ≠ 0 := by
  intro h0
  have hev1 := eval_update_of_degreeOf_le_one (by omega : (omega6Poly (K := K)).degreeOf 0 ≤ 1)
    (![0, 1, 0, 0, 1, 0] : Fin 6 → K) 1
  have hpd0 : pderiv (0 : Fin 6) (omega6Poly (K := K)) = 0 := by
    ext d; rw [coeff_pderiv, MvPolynomial.coeff_zero]
    by_cases hm : d + Finsupp.single 0 1 ∈ (omega6Poly (K := K)).support
    · have := MvPolynomial.le_degreeOf_of_mem_support (0 : Fin 6) hm
      simp only [Finsupp.add_apply, Finsupp.single_eq_same, h0] at this; omega
    · simp [MvPolynomial.notMem_support_iff.mp hm]
  rw [hpd0, map_zero, mul_zero, zero_add] at hev1
  rw [show update (![0, 1, 0, 0, 1, 0] : Fin 6 → K) 0 1 = ![1, 1, 0, 0, 1, 0] by ext i; fin_cases i <;> rfl,
      show update (![0, 1, 0, 0, 1, 0] : Fin 6 → K) 0 0 = ![0, 1, 0, 0, 1, 0] by ext i; fin_cases i <;> rfl] at hev1
  simp only [eval_omega6Poly, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val,
    Matrix.head_cons, Matrix.tail_cons] at hev1
  norm_num at hev1

private theorem degreeOf_rename_inl_eq {τ : Type*} [DecidableEq τ] (P : MvPolynomial (Fin 6) K) (i : Fin 6) :
    (rename (Sum.inl : Fin 6 → Fin 6 ⊕ τ) P).degreeOf (Sum.inl i) = P.degreeOf i := by
  classical
  have hle1 : (rename (Sum.inl : Fin 6 → Fin 6 ⊕ τ) P).degreeOf (Sum.inl i) ≤ P.degreeOf i := by
    refine MvPolynomial.degreeOf_le_iff.mpr fun d hd ↦ ?_
    obtain ⟨m, hmeq, hm⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ (mem_support_iff.mp hd)
    have hdm : d (Sum.inl i) = m i := by
      rw [← hmeq, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
    rw [hdm]; exact MvPolynomial.le_degreeOf_of_mem_support i (mem_support_iff.mpr hm)
  have hle2 : P.degreeOf i ≤ (rename (Sum.inl : Fin 6 → Fin 6 ⊕ τ) P).degreeOf (Sum.inl i) := by
    refine MvPolynomial.degreeOf_le_iff.mpr fun m hm ↦ ?_
    have hmem : Finsupp.mapDomain (Sum.inl : Fin 6 → Fin 6 ⊕ τ) m ∈ (rename Sum.inl P).support := by
      rw [mem_support_iff, coeff_rename_mapDomain _ Sum.inl_injective]
      exact mem_support_iff.mp hm
    have hle := MvPolynomial.le_degreeOf_of_mem_support (Sum.inl i) hmem
    rwa [Finsupp.mapDomain_apply_of_injective Sum.inl_injective] at hle
  exact le_antisymm hle1 hle2

private theorem eval_aeval_poly {σ : Type*} (z : K) (g : σ → Polynomial K) (F : MvPolynomial σ K) :
    (aeval g F).eval z = eval (fun s ↦ (g s).eval z) F := by
  induction F using MvPolynomial.induction_on with
  | C c => simp
  | add p q ihp ihq => simp [ihp, ihq]
  | mul_X p s ih => simp [ih]

private theorem aeval_congr_vars {σ R : Type*} [CommSemiring R] [Algebra K R]
    {f g : σ → R} {P : MvPolynomial σ K} (h : ∀ s ∈ P.vars, f s = g s) :
    aeval f P = aeval g P := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  conv_rhs => rw [P.as_sum, map_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [monomial_eq, map_mul, map_mul, aeval_C, aeval_C, Finsupp.prod, map_prod, map_prod]
  congr 1
  refine Finset.prod_congr rfl fun s hs ↦ ?_
  rw [map_pow, map_pow, aeval_X, aeval_X, h s ((mem_vars_iff_mem_support s).mpr ⟨m, hm, hs⟩)]

/-- Specialization map `(x₀, x₁)` into `NonTop4 → MvPolynomial (Fin 6 ⊕ Fin 4) K` for `(w, y)`. -/
def wySubAt (x₀ x₁ : K) (v : NonTop4) : MvPolynomial (Fin 6 ⊕ Fin 4) K :=
  if Cube.weight v.1 = 0 then C x₀
  else if Cube.weight v.1 = 1 then C x₁
  else if Cube.weight v.1 = 2 then X (Sum.inl (lagW2Idx v.1))
  else X (Sum.inr (lagW3Idx v.1))

private theorem degreeOf_wySubAt_le_one [Infinite K] {R : MvPolynomial NonTop4 K}
    (hMA : ∀ v : NonTop4, R.degreeOf v ≤ 1) (x₀ x₁ : K) (s : Fin 6) :
    (aeval (wySubAt x₀ x₁) R).degreeOf (Sum.inl s) ≤ 1 := by
  classical
  have hnot (F : MvPolynomial NonTop4 K) (hf : lagW2Sub s ∉ F.vars) :
      (aeval (wySubAt x₀ x₁) F).degreeOf (Sum.inl s) = 0 := by
    conv_lhs => rw [F.as_sum, map_sum]
    have hsum0 (S : Finset (NonTop4 →₀ ℕ))
        (hS : ∀ d ∈ S, (aeval (wySubAt x₀ x₁) (monomial d (F.coeff d))).degreeOf (Sum.inl s) = 0) :
        (∑ d ∈ S, aeval (wySubAt x₀ x₁) (monomial d (F.coeff d))).degreeOf (Sum.inl s) = 0 := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.sum_insert ha]
        refine Nat.eq_zero_of_le_zero ((degreeOf_add_le (Sum.inl s) _ _).trans ?_)
        rw [hS a (Finset.mem_insert_self a S), ih fun d hd ↦ hS d (Finset.mem_insert_of_mem hd)]; simp
    refine hsum0 F.support fun d hd ↦ ?_
    rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, Finsupp.prod, map_prod]
    simp_rw [map_pow, aeval_X]
    refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le (Sum.inl s) (C (F.coeff d)) _).trans ?_)
    rw [degreeOf_C, zero_add]
    have hprod0 (S : Finset NonTop4) (hS : ∀ v ∈ S, v ≠ lagW2Sub s) :
        (∏ v ∈ S, (wySubAt x₀ x₁ v) ^ d v).degreeOf (Sum.inl s) = 0 := by
      induction S using Finset.induction_on with
      | empty => simp
      | insert a S ha ih =>
        rw [Finset.prod_insert ha]
        refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le (Sum.inl s) _ _).trans ?_)
        have ha0 : (wySubAt x₀ x₁ a).degreeOf (Sum.inl s) = 0 := by
          have hne := hS a (Finset.mem_insert_self a S)
          dsimp only [wySubAt]; split_ifs with h0 h1 h2
          · simp
          · simp
          · rw [degreeOf_X]; refine ite_eq_right fun heq ↦ hne ?_
            have hs : lagW2Idx a.1 = s := (Sum.inl.inj heq).symm
            apply Subtype.ext; rw [← hs]
            have : ∀ u : Vertex 4, Cube.weight u = 2 → u = lagW2 (lagW2Idx u) := by decide
            exact this a.1 h2
          · rw [degreeOf_X]; simp
        have hpow : ∀ n : ℕ, ((wySubAt x₀ x₁ a) ^ n).degreeOf (Sum.inl s) = 0 := fun n ↦ by
          induction n with
          | zero => simp
          | succ n ihn =>
            rw [pow_succ]
            refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le (Sum.inl s) _ _).trans ?_)
            rw [ihn, ha0]
        rw [hpow, ih fun v hv ↦ hS v (Finset.mem_insert_of_mem hv)]
    exact le_of_eq (hprod0 d.support fun v hv heq ↦ hf (by
      subst heq; exact (mem_vars_iff_mem_support (lagW2Sub s)).mpr ⟨d, hd, hv⟩))
  rw [eq_X_mul_pderiv_add_evalZeroVar (hMA (lagW2Sub s)), map_add, map_mul, aeval_X]
  refine (degreeOf_add_le (Sum.inl s) _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_mul_le (Sum.inl s) _ _).trans ?_
    have h1 : (wySubAt x₀ x₁ (lagW2Sub s)).degreeOf (Sum.inl s) ≤ 1 := by
      have hw2 : Cube.weight (lagW2Sub s).1 = 2 :=
        (by decide : ∀ t : Fin 6, Cube.weight (lagW2Sub t).1 = 2) s
      have hi : lagW2Idx (lagW2Sub s).1 = s :=
        (by decide : ∀ t : Fin 6, lagW2Idx (lagW2Sub t).1 = t) s
      dsimp only [wySubAt]
      simp [hw2, hi]
    rw [hnot _ (notMem_vars_pderiv_of_degreeOf_le_one (hMA (lagW2Sub s))), add_zero]
    exact h1
  · rw [hnot _ (notMem_vars_evalZeroVar (lagW2Sub s) R)]; omega

/-- **Global Zariski Dichotomy for Leaf `(α)` on `K²` (`leafAlpha_zariski_dichotomy`):**
Over ANY infinite field `K`, for any `AllDegCandidate P` with `VanishFourS1Blocks P` and
`w1DiagAlpha P ≠ 0`, fixing ANY `y₀ : Fin 4 → K` such that
`α₀ := aeval (Sum.elim X (fun m ↦ C (y₀ m))) (w1DiagAlpha P) ≠ 0`, let
`β₀ := aeval (Sum.elim X (fun m ↦ C (y₀ m))) (w1DiagBeta P)`.
Then **EITHER**:
- **(C1):** at every `(x₀, x₁)` with `eval ![x₀, x₁] α₀ ≠ 0`, letting
  `c = -eval ![x₀, x₁] β₀ / eval ![x₀, x₁] α₀`, BOTH `topASub P` and `topBSub P` vanish identically
  at `w3ConstProf x₁ u w c` for ALL `(u, w)`, **OR**
- **(C2):** at every `(x₀, x₁)` with `eval ![x₀, x₁] α₀ ≠ 0`, `rename Sum.inl omega6Poly` divides
  `aeval (wySubAt x₀ x₁) (C (eval ![x₀, x₁] α₀) * pderiv lagW1_0 (topBSub P) - C (eval ![x₀, x₁] β₀) * pderiv lagW1_0 (topASub P))`! -/
theorem leafAlpha_zariski_dichotomy [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h4S1 : VanishFourS1Blocks P) (hα_ne : w1DiagAlpha P ≠ 0)
    (y₀ : Fin 4 → K)
    (hα₀_ne : aeval (Sum.elim (X : Fin 2 → MvPolynomial (Fin 2) K) (fun m ↦ C (y₀ m))) (w1DiagAlpha P) ≠ 0) :
    let α₀ : MvPolynomial (Fin 2) K :=
      aeval (Sum.elim (X : Fin 2 → MvPolynomial (Fin 2) K) (fun m ↦ C (y₀ m))) (w1DiagAlpha P)
    let β₀ : MvPolynomial (Fin 2) K :=
      aeval (Sum.elim (X : Fin 2 → MvPolynomial (Fin 2) K) (fun m ↦ C (y₀ m))) (w1DiagBeta P)
    (∀ x₀ x₁ : K, eval ![x₀, x₁] α₀ ≠ 0 →
      ∀ (u : Fin 4 → K) (w : Fin 6 → K),
        eval (w3ConstProf x₁ u w (-eval ![x₀, x₁] β₀ / eval ![x₀, x₁] α₀)) (topASub P) = 0 ∧
        eval (w3ConstProf x₁ u w (-eval ![x₀, x₁] β₀ / eval ![x₀, x₁] α₀)) (topBSub P) = 0) ∨
    (∀ x₀ x₁ : K, eval ![x₀, x₁] α₀ ≠ 0 →
      rename (Sum.inl : Fin 6 → Fin 6 ⊕ Fin 4) (omega6Poly (K := K)) ∣
        aeval (wySubAt x₀ x₁)
          (C (eval ![x₀, x₁] α₀) * pderiv lagW1_0 (topBSub P) -
           C (eval ![x₀, x₁] β₀) * pderiv lagW1_0 (topASub P))) := by
  classical
  intro α₀ β₀
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨⟨x₀₁, x₁₁, hα1, u₁, w₁, hlive1⟩, ⟨x₀₂, x₁₂, hα2, hndvd2⟩⟩
  have hA1 : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u P).trans (h.multiAffine u)) v
  have hB1 : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le h.multiAffine v
  -- 1. Polynomial `F_C0` witnessing `wronskianSub P w3_0Sub ≠ 0` at `W₀ = x₁`:
  have hWne : wronskianSub P w3_0Sub ≠ 0 :=
    wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine w3_0Sub
  obtain ⟨f₀, hf₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hWne
  let u₀ : Fin 4 → K := fun m ↦ f₀ (w1Sub m)
  let w₀ : Fin 6 → K := fun s ↦ f₀ (lagW2Sub s)
  let y₀' : Fin 4 → K := fun m ↦ f₀ (w3Sub m)
  let subC0 : NonTop4 → MvPolynomial (Fin 2) K := fun v ↦
    if Cube.weight v.1 = 0 then X 1
    else if Cube.weight v.1 = 1 then C (u₀ (lagW1Idx v.1))
    else if Cube.weight v.1 = 2 then C (w₀ (lagW2Idx v.1))
    else C (y₀' (lagW3Idx v.1))
  let F_C0 : MvPolynomial (Fin 2) K := aeval subC0 (wronskianSub P w3_0Sub)
  have hFC0_ev (x₀ x₁ : K) : eval ![x₀, x₁] F_C0 = eval (fullProf4 x₁ u₀ w₀ y₀') (wronskianSub P w3_0Sub) := by
    dsimp only [F_C0]; rw [eval_aeval_eq]
    refine eval_congr_vars fun v _ ↦ ?_
    dsimp only [subC0, fullProf4]; split_ifs <;> simp
  have hFC0_ne : F_C0 ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.eval ![0, f₀ bot4V]) h0
    rw [map_zero, hFC0_ev] at h1
    have hfeq : fullProf4 (f₀ bot4V) u₀ w₀ y₀' = f₀ := by
      funext v; dsimp only [fullProf4]
      by_cases hw0 : Cube.weight v.1 = 0
      · have hv0 : v = bot4V := by apply Subtype.ext; revert v hw0; decide
        rw [ite_eq_left hw0, hv0]
      · by_cases hw1 : Cube.weight v.1 = 1
        · have hv1 : w1Sub (lagW1Idx v.1) = v := by apply Subtype.ext; revert v hw1; decide
          rw [ite_eq_right hw0, ite_eq_left hw1]; dsimp only [u₀]; rw [hv1]
        · by_cases hw2 : Cube.weight v.1 = 2
          · have hv2 : lagW2Sub (lagW2Idx v.1) = v := by apply Subtype.ext; revert v hw2; decide
            rw [ite_eq_right hw0, ite_eq_right hw1, ite_eq_left hw2]; dsimp only [w₀]; rw [hv2]
          · have hw3 : Cube.weight v.1 = 3 := by
              have hle := Cube.CountingCompletion.weight_le v.1
              have hne4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
              omega
            have hv3 : w3Sub (lagW3Idx v.1) = v := by apply Subtype.ext; revert v hw3; decide
            rw [ite_eq_right hw0, ite_eq_right hw1, ite_eq_right hw2]; dsimp only [y₀']; rw [hv3]
    rw [hfeq] at h1; exact hf₀ h1
  -- 2. Polynomial `F_C1` witnessing `(topASub P, topBSub P)(x₁, u₁, w₁, (-β₀/α₀)⁴) ≠ (0, 0)`:
  let clearW3 (R : MvPolynomial NonTop4 K) : MvPolynomial (Fin 2) K :=
    ∑ m ∈ R.support, C (R.coeff m) *
      (∏ v : NonTop4,
        if Cube.weight v.1 = 0 then (X 1 : MvPolynomial (Fin 2) K) ^ m v
        else if Cube.weight v.1 = 1 then C (u₁ (lagW1Idx v.1)) ^ m v
        else if Cube.weight v.1 = 2 then C (w₁ (lagW2Idx v.1)) ^ m v
        else (-β₀) ^ m v * α₀ ^ (1 - m v))
  have hclear_ev (R : MvPolynomial NonTop4 K) (hR1 : ∀ v, R.degreeOf v ≤ 1) (x₀ x₁ : K)
      (hα : eval ![x₀, x₁] α₀ ≠ 0) :
      eval ![x₀, x₁] (clearW3 R) =
        (eval ![x₀, x₁] α₀) ^ 4 * eval (w3ConstProf x₁ u₁ w₁ (-eval ![x₀, x₁] β₀ / eval ![x₀, x₁] α₀)) R := by
    have hcard4 : (Finset.univ.filter fun v : NonTop4 ↦ Cube.weight v.1 = 3).card = 4 := by decide
    dsimp only [clearW3]
    conv_rhs => rw [R.as_sum, map_sum, Finset.mul_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [map_mul, eval_C, map_prod, eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    have hpow4 : (eval ![x₀, x₁] α₀) ^ 4 =
        ∏ v : NonTop4, if Cube.weight v.1 = 3 then eval ![x₀, x₁] α₀ else 1 := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hcard4]
    rw [hpow4, mul_left_comm, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hmv : m v ≤ 1 := (monomial_le_degreeOf v hm).trans (hR1 v)
    dsimp only [w3ConstProf]
    by_cases hw0 : Cube.weight v.1 = 0
    · have hw3 : Cube.weight v.1 ≠ 3 := by omega
      simp [hw0, hw3]
    · by_cases hw1 : Cube.weight v.1 = 1
      · have hw3 : Cube.weight v.1 ≠ 3 := by omega
        simp [hw0, hw1, hw3]
      · by_cases hw2 : Cube.weight v.1 = 2
        · have hw3 : Cube.weight v.1 ≠ 3 := by omega
          simp [hw0, hw1, hw2, hw3]
        · have hw3 : Cube.weight v.1 = 3 := by
            have hle := Cube.CountingCompletion.weight_le v.1
            have hne4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
            omega
          simp only [hw0, hw1, hw2, hw3, Nat.reduceEqDiff, ↓reduceIte, map_mul, map_pow, map_neg]
          interval_cases hmve : m v
          · simp
          · simp only [pow_one, Nat.sub_self, pow_zero, mul_one]
            rw [mul_div_cancel₀ _ hα]
  have hC1_ex : ∃ F_C1 : MvPolynomial (Fin 2) K, F_C1 ≠ 0 ∧
      ∀ x₀ x₁ : K, eval ![x₀, x₁] α₀ ≠ 0 → eval ![x₀, x₁] F_C1 ≠ 0 →
        eval (w3ConstProf x₁ u₁ w₁ (-eval ![x₀, x₁] β₀ / eval ![x₀, x₁] α₀)) (topASub P) ≠ 0 ∨
        eval (w3ConstProf x₁ u₁ w₁ (-eval ![x₀, x₁] β₀ / eval ![x₀, x₁] α₀)) (topBSub P) ≠ 0 := by
    by_cases hA : eval (w3ConstProf x₁₁ u₁ w₁ (-eval ![x₀₁, x₁₁] β₀ / eval ![x₀₁, x₁₁] α₀)) (topASub P) ≠ 0
    · refine ⟨clearW3 (topASub P), ?_, fun x₀ x₁ hα hF ↦ Or.inl ?_⟩
      · intro h0
        have h1 := congrArg (MvPolynomial.eval ![x₀₁, x₁₁]) h0
        rw [map_zero, hclear_ev (topASub P) hA1 x₀₁ x₁₁ hα1] at h1
        exact mul_ne_zero (pow_ne_zero 4 hα1) hA h1
      · rw [hclear_ev (topASub P) hA1 x₀ x₁ hα] at hF
        exact (mul_ne_zero_iff.mp hF).2
    · push Not at hA
      have hB : eval (w3ConstProf x₁₁ u₁ w₁ (-eval ![x₀₁, x₁₁] β₀ / eval ![x₀₁, x₁₁] α₀)) (topBSub P) ≠ 0 :=
        hlive1 hA
      refine ⟨clearW3 (topBSub P), ?_, fun x₀ x₁ hα hF ↦ Or.inr ?_⟩
      · intro h0
        have h1 := congrArg (MvPolynomial.eval ![x₀₁, x₁₁]) h0
        rw [map_zero, hclear_ev (topBSub P) hB1 x₀₁ x₁₁ hα1] at h1
        exact mul_ne_zero (pow_ne_zero 4 hα1) hB h1
      · rw [hclear_ev (topBSub P) hB1 x₀ x₁ hα] at hF
        exact (mul_ne_zero_iff.mp hF).2
  obtain ⟨F_C1, hFC1_ne, hFC1_spec⟩ := hC1_ex
  -- 3. Polynomial `F_C2` witnessing `¬ omega6Poly ∣ B_comb(x₀, x₁)`:
  let Bcomb (x₀ x₁ : K) : MvPolynomial (Fin 6 ⊕ Fin 4) K :=
    aeval (wySubAt x₀ x₁)
      (C (eval ![x₀, x₁] α₀) * pderiv lagW1_0 (topBSub P) -
       C (eval ![x₀, x₁] β₀) * pderiv lagW1_0 (topASub P))
  let RemAt (x₀ x₁ : K) : MvPolynomial (Fin 6 ⊕ Fin 4) K :=
    rename Sum.inl (omega6Q1 (K := K)) * evalZeroVar (Sum.inl 0) (Bcomb x₀ x₁) -
    rename Sum.inl (omega6Q0 (K := K)) * pderiv (Sum.inl 0) (Bcomb x₀ x₁)
  have hBcomb_deg0 (x₀ x₁ : K) : (Bcomb x₀ x₁).degreeOf (Sum.inl 0) ≤ 1 := by
    dsimp only [Bcomb]
    simp only [map_sub, map_mul, aeval_C, MvPolynomial.algebraMap_eq]
    refine (degreeOf_sub_le (Sum.inl 0) _ _).trans (max_le ?_ ?_)
    · refine (degreeOf_mul_le (Sum.inl 0) _ _).trans ?_
      rw [degreeOf_C, zero_add]
      exact degreeOf_wySubAt_le_one (fun v ↦ (degreeOf_pderiv_le' lagW1_0 v _).trans (hB1 v)) x₀ x₁ 0
    · refine (degreeOf_mul_le (Sum.inl 0) _ _).trans ?_
      rw [degreeOf_C, zero_add]
      exact degreeOf_wySubAt_le_one (fun v ↦ (degreeOf_pderiv_le' lagW1_0 v _).trans (hA1 v)) x₀ x₁ 0
  have hRemAt_ne_imp (x₀ x₁ : K) (hR : RemAt x₀ x₁ ≠ 0) :
      ¬ rename (Sum.inl : Fin 6 → Fin 6 ⊕ Fin 4) (omega6Poly (K := K)) ∣ Bcomb x₀ x₁ := by
    rintro ⟨q, hq⟩
    apply hR
    have hId : rename (Sum.inl : Fin 6 → Fin 6 ⊕ Fin 4) (omega6Q1 (K := K)) * Bcomb x₀ x₁ =
        rename (Sum.inl : Fin 6 → Fin 6 ⊕ Fin 4) (omega6Poly (K := K)) * pderiv (Sum.inl 0) (Bcomb x₀ x₁) +
          RemAt x₀ x₁ := by
      have hB := eq_X_mul_pderiv_add_evalZeroVar (hBcomb_deg0 x₀ x₁)
      conv_lhs => rw [hB]
      rw [omega6Poly_eq_X0_mul_Q1_add_Q0, map_add, map_mul, rename_X]
      dsimp only [RemAt]; ring
    have hdvd : rename (Sum.inl : Fin 6 → Fin 6 ⊕ Fin 4) (omega6Poly (K := K)) ∣ RemAt x₀ x₁ :=
      ⟨rename Sum.inl omega6Q1 * q - pderiv (Sum.inl 0) (Bcomb x₀ x₁), by
        linear_combination -hId + congrArg (rename (Sum.inl : Fin 6 → Fin 6 ⊕ Fin 4) (omega6Q1 (K := K)) * ·) hq⟩
    obtain ⟨r, hr⟩ := hdvd
    by_contra hRne
    have hrne : r ≠ 0 := fun h0 ↦ hRne (by rw [hr, h0, mul_zero])
    have hom_ne : rename (Sum.inl : Fin 6 → Fin 6 ⊕ Fin 4) (omega6Poly (K := K)) ≠ 0 :=
      (irreducible_rename_of_injective Sum.inl_injective irreducible_omega6Poly).ne_zero
    have hdeg := degreeOf_mul_eq hom_ne hrne (n := Sum.inl (0 : Fin 6))
    rw [← hr, degreeOf_rename_inl_eq] at hdeg
    have hpos : (omega6Poly (K := K)).degreeOf 0 ≠ 0 := omega6Poly_degreeOf_zero_ne_zero
    have hdeg_R0 : (RemAt x₀ x₁).degreeOf (Sum.inl 0) = 0 := by
      have hnot_vars : Sum.inl (0 : Fin 6) ∉ (RemAt x₀ x₁).vars := by
        intro hmem
        rcases Finset.mem_union.mp (vars_sub_subset _ hmem) with h1 | h2
        · rcases Finset.mem_union.mp (vars_mul _ _ h1) with ha | hb
          · obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp (vars_rename Sum.inl _ ha)
            have hk0 : k = 0 := Sum.inl.inj heq; subst hk0
            exact mem_vars_iff_degreeOf_ne_zero.mp hk omega6Q1_degreeOf_zero
          · exact notMem_vars_evalZeroVar (Sum.inl 0) _ hb
        · rcases Finset.mem_union.mp (vars_mul _ _ h2) with ha | hb
          · obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp (vars_rename Sum.inl _ ha)
            have hk0 : k = 0 := Sum.inl.inj heq; subst hk0
            exact mem_vars_iff_degreeOf_ne_zero.mp hk omega6Q0_degreeOf_zero
          · exact notMem_vars_pderiv_of_degreeOf_le_one (hBcomb_deg0 x₀ x₁) hb
      exact Classical.byContradiction fun hne ↦ hnot_vars (mem_vars_iff_degreeOf_ne_zero.mpr hne)
    omega
  have hRem2_ne : RemAt x₀₂ x₁₂ ≠ 0 := by
    intro h0
    apply hndvd2
    have hId : rename (Sum.inl : Fin 6 → Fin 6 ⊕ Fin 4) (omega6Q1 (K := K)) * Bcomb x₀₂ x₁₂ =
        rename (Sum.inl : Fin 6 → Fin 6 ⊕ Fin 4) (omega6Poly (K := K)) * pderiv (Sum.inl 0) (Bcomb x₀₂ x₁₂) := by
      have hB := eq_X_mul_pderiv_add_evalZeroVar (hBcomb_deg0 x₀₂ x₁₂)
      conv_lhs => rw [hB]
      rw [omega6Poly_eq_X0_mul_Q1_add_Q0, map_add, map_mul, rename_X]
      have h0' : rename (Sum.inl : Fin 6 → Fin 6 ⊕ Fin 4) (omega6Q1 (K := K)) * evalZeroVar (Sum.inl 0) (Bcomb x₀₂ x₁₂) -
          rename (Sum.inl : Fin 6 → Fin 6 ⊕ Fin 4) (omega6Q0 (K := K)) * pderiv (Sum.inl 0) (Bcomb x₀₂ x₁₂) = 0 := h0
      linear_combination h0'
    have hp : Prime (rename (Sum.inl : Fin 6 → Fin 6 ⊕ Fin 4) (omega6Poly (K := K))) :=
      UniqueFactorizationMonoid.irreducible_iff_prime.mp
        (irreducible_rename_of_injective Sum.inl_injective irreducible_omega6Poly)
    rcases hp.dvd_or_dvd ⟨pderiv (Sum.inl 0) (Bcomb x₀₂ x₁₂), hId⟩ with hq1_dvd | hB_dvd
    · exfalso
      obtain ⟨r, hr⟩ := hq1_dvd
      have hq1_ne : rename (Sum.inl : Fin 6 → Fin 6 ⊕ Fin 4) (omega6Q1 (K := K)) ≠ 0 := by
        intro hz
        have h1 := congrArg (MvPolynomial.eval (Sum.elim (![0, 1, 0, 0, 1, 0] : Fin 6 → K) (fun _ : Fin 4 ↦ (0 : K)))) hz
        rw [map_zero, eval_rename] at h1
        have hcomp : (Sum.elim (![0, 1, 0, 0, 1, 0] : Fin 6 → K) (fun _ : Fin 4 ↦ (0 : K)) ∘ Sum.inl) =
            ![0, 1, 0, 0, 1, 0] := funext fun _ ↦ rfl
        rw [hcomp] at h1; unfold omega6Q1 at h1; simp at h1
      have hrne : r ≠ 0 := fun h0' ↦ hq1_ne (by rw [hr, h0', mul_zero])
      have hdeg := degreeOf_mul_eq hp.ne_zero hrne (n := Sum.inl (0 : Fin 6))
      rw [← hr, degreeOf_rename_inl_eq, degreeOf_rename_inl_eq, omega6Q1_degreeOf_zero] at hdeg
      have hpos := omega6Poly_degreeOf_zero_ne_zero (K := K)
      omega
    · exact hB_dvd
  obtain ⟨z₂, hz₂⟩ := CubeType.exists_eval_ne_zero_iff.mpr hRem2_ne
  let w₂ : Fin 6 → K := fun s ↦ z₂ (Sum.inl s)
  let y₂ : Fin 4 → K := fun m ↦ z₂ (Sum.inr m)
  have hz₂_eq : z₂ = Sum.elim w₂ y₂ := by funext s; cases s <;> rfl
  let subW2 (t0 : K) : NonTop4 → MvPolynomial (Fin 2) K := fun v ↦
    if Cube.weight v.1 = 0 then X 0
    else if Cube.weight v.1 = 1 then X 1
    else if Cube.weight v.1 = 2 then C (update w₂ 0 t0 (lagW2Idx v.1))
    else C (y₂ (lagW3Idx v.1))
  let Bval (t0 : K) : MvPolynomial (Fin 2) K :=
    α₀ * aeval (subW2 t0) (pderiv lagW1_0 (topBSub P)) -
    β₀ * aeval (subW2 t0) (pderiv lagW1_0 (topASub P))
  let F_C2 : MvPolynomial (Fin 2) K :=
    C (eval w₂ omega6Q1) * Bval 0 - C (eval w₂ omega6Q0) * (Bval 1 - Bval 0)
  have hBval_ev (t0 x₀ x₁ : K) :
      eval ![x₀, x₁] (Bval t0) = eval (update z₂ (Sum.inl 0) t0) (Bcomb x₀ x₁) := by
    dsimp only [Bval, Bcomb]
    simp only [map_sub, map_mul, aeval_C, MvPolynomial.algebraMap_eq, eval_C, eval_aeval_eq]
    have hfun : (fun v : NonTop4 ↦ eval ![x₀, x₁] (subW2 t0 v)) =
        (fun v : NonTop4 ↦ eval (update z₂ (Sum.inl 0) t0) (wySubAt x₀ x₁ v)) := by
      funext v; dsimp only [subW2, wySubAt]
      by_cases hw0 : Cube.weight v.1 = 0
      · simp [hw0]
      · by_cases hw1 : Cube.weight v.1 = 1
        · simp [hw0, hw1]
        · by_cases hw2 : Cube.weight v.1 = 2
          · simp only [hw0, hw1, hw2, ↓reduceIte, eval_C, eval_X]
            by_cases h0 : lagW2Idx v.1 = 0
            · simp [h0]
            · simp [h0, w₂]
          · simp only [hw0, hw1, hw2, ↓reduceIte, eval_C, eval_X]
            simp [y₂]
    rw [hfun]
  have hFC2_ev (x₀ x₁ : K) : eval ![x₀, x₁] F_C2 = eval z₂ (RemAt x₀ x₁) := by
    dsimp only [F_C2, RemAt]
    simp only [map_sub, map_mul, eval_C, eval_rename, hBval_ev]
    have hcomp : z₂ ∘ Sum.inl = w₂ := funext fun _ ↦ rfl
    rw [hcomp]
    have hev0 : eval z₂ (evalZeroVar (Sum.inl 0) (Bcomb x₀ x₁)) = eval (update z₂ (Sum.inl 0) 0) (Bcomb x₀ x₁) :=
      eval_evalZeroVar (Sum.inl 0) (Bcomb x₀ x₁) z₂
    have hlin1 := eval_update_of_degreeOf_le_one (hBcomb_deg0 x₀ x₁) z₂ 1
    have hlin0 := eval_update_of_degreeOf_le_one (hBcomb_deg0 x₀ x₁) z₂ 0
    have hpd : eval z₂ (pderiv (Sum.inl 0) (Bcomb x₀ x₁)) =
        eval (update z₂ (Sum.inl 0) 1) (Bcomb x₀ x₁) - eval (update z₂ (Sum.inl 0) 0) (Bcomb x₀ x₁) := by
      linear_combination -(hlin1 - hlin0)
    rw [hev0, hpd]
  have hFC2_ne : F_C2 ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.eval ![x₀₂, x₁₂]) h0
    rw [map_zero, hFC2_ev] at h1
    exact hz₂ h1
  -- 4. Pick `(x₀, x₁)` where `α₀ * F_C0 * F_C1 * F_C2 ≠ 0`!
  have hBig_ne : α₀ * F_C0 * F_C1 * F_C2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hα₀_ne hFC0_ne) hFC1_ne) hFC2_ne
  obtain ⟨pt, hpt⟩ := CubeType.exists_eval_ne_zero_iff.mpr hBig_ne
  let x₀ := pt 0
  let x₁ := pt 1
  have hpt_eq : pt = ![x₀, x₁] := by ext r; fin_cases r <;> rfl
  rw [hpt_eq, map_mul, map_mul, map_mul] at hpt
  have hpt3 := mul_ne_zero_iff.mp hpt
  have hpt2 := mul_ne_zero_iff.mp hpt3.1
  have hpt1 := mul_ne_zero_iff.mp hpt2.1
  have hα_pt : eval ![x₀, x₁] α₀ ≠ 0 := hpt1.1
  have hC0_pt : eval ![x₀, x₁] F_C0 ≠ 0 := hpt1.2
  have hC1_pt : eval ![x₀, x₁] F_C1 ≠ 0 := hpt2.2
  have hC2_pt : eval ![x₀, x₁] F_C2 ≠ 0 := hpt3.2
  -- 5. Translate by `c = -β₀(x₀, x₁) / α₀(x₀, x₁)` and invoke `leafAlpha_wronskian_zero_at_x1_of_not_omega6_dvd`!
  have hα_eq : eval (Sum.elim ![x₀, x₁] y₀) (w1DiagAlpha P) = eval ![x₀, x₁] α₀ := by
    dsimp only [α₀]; rw [eval_aeval_eq]
    exact congrArg (fun g ↦ eval g (w1DiagAlpha P)) (funext fun s ↦ by cases s <;> simp)
  have hβ_eq : eval (Sum.elim ![x₀, x₁] y₀) (w1DiagBeta P) = eval ![x₀, x₁] β₀ := by
    dsimp only [β₀]; rw [eval_aeval_eq]
    exact congrArg (fun g ↦ eval g (w1DiagBeta P)) (funext fun s ↦ by cases s <;> simp)
  have hα_ev0 : eval (Sum.elim ![x₀, x₁] y₀) (w1DiagAlpha P) ≠ 0 := by rwa [hα_eq]
  obtain ⟨c', hc'⟩ := exists_const_ratio_alpha_beta h h4S1 hα_ne x₀ x₁ ⟨y₀, hα_ev0⟩
  let c := -eval ![x₀, x₁] β₀ / eval ![x₀, x₁] α₀
  have hcc' : c' = c := by
    have h1 := hc' y₀
    rw [hβ_eq, hα_eq] at h1
    have hdiv : eval ![x₀, x₁] α₀ * c = -eval ![x₀, x₁] β₀ := mul_div_cancel₀ _ hα_pt
    have hmul : eval ![x₀, x₁] α₀ * (c' - c) = 0 := by linear_combination h1 - hdiv
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hα_pt)
  rw [hcc'] at hc'
  let Q := commonTranslate c P
  let x₀' := x₀ - c
  let x₁' := x₁ - c
  have htr := commonTranslate_leafAlpha c h h4S1.1 h4S1.2.1 h4S1.2.2.1 h4S1.2.2.2
  have hQ_all : AllDegCandidate Q := htr.1
  have hQ_4S1 : VanishFourS1Blocks Q := ⟨htr.2.1, htr.2.2.1, htr.2.2.2.1, htr.2.2.2.2.1⟩
  have hQ_α_pt : ∃ y : Fin 4 → K, eval (Sum.elim ![x₀', x₁'] y) (w1DiagAlpha Q) ≠ 0 := by
    refine ⟨fun m ↦ y₀ m - c, ?_⟩
    rw [(htr.2.2.2.2.2 x₀' x₁' _).1]
    have hx0 : x₀' + c = x₀ := sub_add_cancel x₀ c
    have hx1 : x₁' + c = x₁ := sub_add_cancel x₁ c
    have hy : (fun m : Fin 4 ↦ y₀ m - c + c) = y₀ := funext fun m ↦ sub_add_cancel (y₀ m) c
    rw [hx0, hx1, hy]; exact hα_ev0
  have hQ_α_ne : w1DiagAlpha Q ≠ 0 := by
    intro h0; obtain ⟨y, hy⟩ := hQ_α_pt; rw [h0, map_zero] at hy; exact hy rfl
  have hQ_β0 : ∀ y : Fin 4 → K, eval (Sum.elim ![x₀', x₁'] y) (w1DiagBeta Q) = 0 := by
    intro y
    rw [(htr.2.2.2.2.2 x₀' x₁' y).2, sub_add_cancel, sub_add_cancel, hc']
    ring
  have hQ_up0_live : ∃ (u : Fin 4 → K) (w : Fin 6 → K),
      eval (w3ConstProf x₁' u w 0) (topASub Q) ≠ 0 ∨ eval (w3ConstProf x₁' u w 0) (topBSub Q) ≠ 0 := by
    refine ⟨fun m ↦ u₁ m - c, fun s ↦ w₁ s - c, ?_⟩
    have hshift : (fun v : NonTop4 ↦ w3ConstProf x₁' (fun m ↦ u₁ m - c) (fun s ↦ w₁ s - c) 0 v + c) =
        w3ConstProf x₁ u₁ w₁ c := by
      funext v; dsimp only [w3ConstProf]; split_ifs <;> simp [x₁']
    rw [(eval_topABSub_commonTranslate c h.multiAffine _).1,
        (eval_topABSub_commonTranslate c h.multiAffine _).2, hshift]
    rcases hFC1_spec x₀ x₁ hα_pt hC1_pt with hA | hB
    · exact Or.inl hA
    · by_cases hA : eval (w3ConstProf x₁ u₁ w₁ c) (topASub P) = 0
      · exact Or.inr (by rw [hA, mul_zero, add_zero]; exact hB)
      · exact Or.inl hA
  have hQ_ndvd : ¬ rename (Sum.inl : Fin 6 → Fin 6 ⊕ Fin 4) (omega6Poly (K := K)) ∣
      aeval (wySubAt x₀' x₁') (pderiv lagW1_0 (topBSub Q)) := by
    intro hdvd
    apply hRemAt_ne_imp x₀ x₁ (fun h0 ↦ hC2_pt (by rw [hFC2_ev, h0, map_zero]))
    obtain ⟨q, hq⟩ := hdvd
    let shSub : Fin 6 ⊕ Fin 4 → MvPolynomial (Fin 6 ⊕ Fin 4) K := fun s ↦
      match s with | Sum.inl k => X (Sum.inl k) - C c | Sum.inr m => X (Sum.inr m) - C c
    have hBcomb_eq : Bcomb x₀ x₁ =
        C (eval ![x₀, x₁] α₀) * aeval shSub (aeval (wySubAt x₀' x₁') (pderiv lagW1_0 (topBSub Q))) := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (one_ne_zero : (1 : MvPolynomial (Fin 6 ⊕ Fin 4) K) ≠ 0) fun z _ ↦ ?_)
      dsimp only [Bcomb]
      simp only [map_sub, map_mul, aeval_C, MvPolynomial.algebraMap_eq, eval_C, eval_aeval_eq]
      have h1 : (fun v : NonTop4 ↦ eval (fun s ↦ eval z (shSub s)) (wySubAt x₀' x₁' v)) =
          fun v : NonTop4 ↦ eval z (wySubAt x₀ x₁ v) - c := by
        funext v; dsimp only [wySubAt, shSub]; split_ifs <;> simp [x₀', x₁']
      rw [h1, (eval_pderiv_topABSub_commonTranslate c h.multiAffine lagW1_0 _).2]
      have h2 : (fun v : NonTop4 ↦ eval z (wySubAt x₀ x₁ v) - c + c) =
          fun v : NonTop4 ↦ eval z (wySubAt x₀ x₁ v) := funext fun v ↦ sub_add_cancel _ c
      rw [h2]
      have hc_eq : eval ![x₀, x₁] α₀ * c = -eval ![x₀, x₁] β₀ := mul_div_cancel₀ _ hα_pt
      linear_combination -eval (fun v ↦ eval z (wySubAt x₀ x₁ v)) (pderiv lagW1_0 (topASub P)) * hc_eq
    have hom_sh : aeval shSub (rename (Sum.inl : Fin 6 → Fin 6 ⊕ Fin 4) (omega6Poly (K := K))) =
        rename (Sum.inl : Fin 6 → Fin 6 ⊕ Fin 4) (omega6Poly (K := K)) := by
      refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
        (one_ne_zero : (1 : MvPolynomial (Fin 6 ⊕ Fin 4) K) ≠ 0) fun z _ ↦ ?_)
      rw [map_sub, eval_aeval_eq, eval_rename, eval_rename]
      have hcomp : (fun s : Fin 6 ⊕ Fin 4 ↦ eval z (shSub s)) ∘ Sum.inl =
          fun k : Fin 6 ↦ z (Sum.inl k) + (-c) := funext fun k ↦ by simp [shSub, sub_eq_add_neg]
      rw [hcomp, eval_omega6Poly_translate]
      exact sub_self _
    refine ⟨C (eval ![x₀, x₁] α₀) * aeval shSub q, ?_⟩
    rw [hBcomb_eq, hq, map_mul, hom_sh]; ring
  have hkill := leafAlpha_wronskian_zero_at_x1_of_not_omega6_dvd hQ_all hQ_4S1 hQ_α_ne x₀' x₁'
    hQ_α_pt hQ_β0 hQ_up0_live hQ_ndvd (fun m ↦ u₀ m - c) (fun s ↦ w₀ s - c) (fun m ↦ y₀' m - c)
  rw [eval_wronskianSub_commonTranslate c h.multiAffine w3_0Sub] at hkill
  have hsh_f : (fun v : NonTop4 ↦ fullProf4 x₁' (fun m ↦ u₀ m - c) (fun s ↦ w₀ s - c) (fun m ↦ y₀' m - c) v + c) =
      fullProf4 x₁ u₀ w₀ y₀' := by
    funext v; dsimp only [fullProf4]; split_ifs <;> simp [x₁']
  rw [hsh_f, ← hFC0_ev x₀ x₁] at hkill
  exact hC0_pt hkill

/-- **Discharge of `(C1)` when `c = -β₀/α₀` depends on `x₀` (`leafAlpha_C1_depX0_imp_complement_inRegimeI1`):**
Over ANY infinite field `K`, if `(C1)` holds and `x₀ ↦ -β₀(x₀, x₁) / α₀(x₀, x₁)` is nonconstant
in `x₀`, then **`InRegimeI1 (complementPoly P)`**! -/
theorem leafAlpha_C1_depX0_imp_complement_inRegimeI1 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P)
    (α₀ β₀ : MvPolynomial (Fin 2) K)
    (hC1 : ∀ x₀ x₁ : K, eval ![x₀, x₁] α₀ ≠ 0 →
      ∀ (u : Fin 4 → K) (w : Fin 6 → K),
        eval (w3ConstProf x₁ u w (-eval ![x₀, x₁] β₀ / eval ![x₀, x₁] α₀)) (topASub P) = 0 ∧
        eval (w3ConstProf x₁ u w (-eval ![x₀, x₁] β₀ / eval ![x₀, x₁] α₀)) (topBSub P) = 0)
    (hdepX0 : ∃ x₀₁ x₀₂ x₁ : K,
      eval ![x₀₁, x₁] α₀ * eval ![x₀₂, x₁] β₀ ≠ eval ![x₀₁, x₁] β₀ * eval ![x₀₂, x₁] α₀) :
    InRegimeI1 (complementPoly P) := by
  classical
  obtain ⟨x₀₁, x₀₂, x₁w, hne_w⟩ := hdepX0
  let spec0 (a : K) (F : MvPolynomial (Fin 2) K) : Polynomial K :=
    aeval ![Polynomial.C a, Polynomial.X] F
  have hspec0_ev (a b : K) (F : MvPolynomial (Fin 2) K) :
      (spec0 a F).eval b = eval ![a, b] F := by
    dsimp only [spec0]; rw [eval_aeval_poly]
    exact congrArg (fun g ↦ eval g F) (funext fun r ↦ by fin_cases r <;> simp)
  let D1 : Polynomial K := spec0 x₀₁ α₀ * spec0 x₀₂ β₀ - spec0 x₀₁ β₀ * spec0 x₀₂ α₀
  have hD1_ne : D1 ≠ 0 := by
    intro h0
    have h1 := congrArg (Polynomial.eval x₁w) h0
    simp only [D1, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_zero, hspec0_ev] at h1
    exact hne_w (sub_eq_zero.mp h1)
  have hvan_at (x₁ : K) (hx₁ : D1.eval x₁ ≠ 0) (u : Fin 4 → K) (w : Fin 6 → K)
      (R : MvPolynomial NonTop4 K) (hR : R = topASub P ∨ R = topBSub P) :
      ∀ z : K, eval (w3ConstProf x₁ u w z) R = 0 := by
    let p : Polynomial K := aeval (fun v : NonTop4 ↦
      if Cube.weight v.1 = 0 then Polynomial.C x₁
      else if Cube.weight v.1 = 1 then Polynomial.C (u (lagW1Idx v.1))
      else if Cube.weight v.1 = 2 then Polynomial.C (w (lagW2Idx v.1))
      else Polynomial.X) R
    have hp_ev (z : K) : p.eval z = eval (w3ConstProf x₁ u w z) R := by
      dsimp only [p]; rw [eval_aeval_poly]
      refine eval_congr_vars fun v _ ↦ ?_
      dsimp only [w3ConstProf]; split_ifs <;> simp
    have hp0 : p = 0 := by
      by_contra hpne
      let αx : Polynomial K := aeval ![Polynomial.X, Polynomial.C x₁] α₀
      let βx : Polynomial K := aeval ![Polynomial.X, Polynomial.C x₁] β₀
      have hαx_ev (t : K) : αx.eval t = eval ![t, x₁] α₀ := by
        dsimp only [αx]; rw [eval_aeval_poly]
        exact congrArg (fun g ↦ eval g α₀) (funext fun r ↦ by fin_cases r <;> simp)
      have hβx_ev (t : K) : βx.eval t = eval ![t, x₁] β₀ := by
        dsimp only [βx]; rw [eval_aeval_poly]
        exact congrArg (fun g ↦ eval g β₀) (funext fun r ↦ by fin_cases r <;> simp)
      have hαx_ne : αx ≠ 0 := by
        intro h0
        apply hx₁
        have h1 := congrArg (Polynomial.eval x₀₁) h0
        have h2 := congrArg (Polynomial.eval x₀₂) h0
        rw [Polynomial.eval_zero, hαx_ev] at h1 h2
        simp only [D1, Polynomial.eval_sub, Polynomial.eval_mul, hspec0_ev, h1, h2, zero_mul, mul_zero, sub_self]
      have hcomb_ne (z₀ : K) : βx + Polynomial.C z₀ * αx ≠ 0 := by
        intro h0
        apply hx₁
        have h1 := congrArg (Polynomial.eval x₀₁) h0
        have h2 := congrArg (Polynomial.eval x₀₂) h0
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero,
          hαx_ev, hβx_ev] at h1 h2
        simp only [D1, Polynomial.eval_sub, Polynomial.eval_mul, hspec0_ev]
        linear_combination eval ![x₀₁, x₁] α₀ * h2 - eval ![x₀₂, x₁] α₀ * h1
      let prodP : Polynomial K := αx * ∏ z₀ ∈ p.roots.toFinset, (βx + Polynomial.C z₀ * αx)
      have hprod_ne : prodP ≠ 0 :=
        mul_ne_zero hαx_ne (Finset.prod_ne_zero_iff.mpr fun z₀ _ ↦ hcomb_ne z₀)
      have hfin : (prodP.roots.toFinset : Set K).Finite := Finset.finite_toSet _
      obtain ⟨t, -, ht⟩ := ((Set.infinite_univ : (Set.univ : Set K).Infinite).sdiff hfin).nonempty
      have ht_eval : prodP.eval t ≠ 0 := fun h0 ↦
        ht (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hprod_ne).mpr h0)))
      simp only [prodP, Polynomial.eval_mul, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_C,
        mul_ne_zero_iff, Finset.prod_ne_zero_iff, hαx_ev, hβx_ev] at ht_eval
      let z := -eval ![t, x₁] β₀ / eval ![t, x₁] α₀
      have hpz : p.eval z = 0 := by
        rw [hp_ev]
        rcases hR with rfl | rfl
        · exact (hC1 t x₁ ht_eval.1 u w).1
        · exact (hC1 t x₁ ht_eval.1 u w).2
      have hmem : z ∈ p.roots.toFinset :=
        Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpne).mpr hpz)
      have hne := ht_eval.2 z hmem
      apply hne
      dsimp only [z]; field_simp [ht_eval.1]; ring
    intro z; rw [← hp_ev, hp0, Polynomial.eval_zero]
  have hvan_all (R : MvPolynomial NonTop4 K) (hR : R = topASub P ∨ R = topBSub P)
      (x₁ : K) (u : Fin 4 → K) (w : Fin 6 → K) (z : K) :
      eval (w3ConstProf x₁ u w z) R = 0 := by
    let p : Polynomial K := aeval (fun v : NonTop4 ↦
      if Cube.weight v.1 = 0 then Polynomial.X
      else if Cube.weight v.1 = 1 then Polynomial.C (u (lagW1Idx v.1))
      else if Cube.weight v.1 = 2 then Polynomial.C (w (lagW2Idx v.1))
      else Polynomial.C z) R
    have hp_ev (t : K) : p.eval t = eval (w3ConstProf t u w z) R := by
      dsimp only [p]; rw [eval_aeval_poly]
      refine eval_congr_vars fun v _ ↦ ?_
      dsimp only [w3ConstProf]; split_ifs <;> simp
    have hp0 : p = 0 := by
      by_contra hpne
      have hmul_ne : p * D1 ≠ 0 := mul_ne_zero hpne hD1_ne
      have hfin : ((p * D1).roots.toFinset : Set K).Finite := Finset.finite_toSet _
      obtain ⟨t, -, ht⟩ := ((Set.infinite_univ : (Set.univ : Set K).Infinite).sdiff hfin).nonempty
      have ht_eval : (p * D1).eval t ≠ 0 := fun h0 ↦
        ht (Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hmul_ne).mpr h0)))
      rw [Polynomial.eval_mul, mul_ne_zero_iff, hp_ev] at ht_eval
      exact ht_eval.1 (hvan_at t ht_eval.2 u w R hR z)
    rw [← hp_ev, hp0, Polynomial.eval_zero]
  intro x hx
  rw [complementPoly, eval_rename]
  let f : Vertex 4 → K := x ∘ vertexComplement
  have hf3 : ∀ v : Vertex 4, Cube.weight v = 3 → f v = x ![true, false, false, false] := fun v hv3 ↦ by
    dsimp only [f, Function.comp_apply]
    refine hx (vertexComplement v) ?_
    have hwc : Cube.weight (vertexComplement v) = 4 - Cube.weight v := by revert v; decide
    omega
  let x₀ := f (fun _ ↦ false)
  let u : Fin 4 → K := fun m ↦ f (w1Sub m).1
  let w : Fin 6 → K := fun s ↦ f (lagW2 s)
  let z := x ![true, false, false, false]
  have hf_eq : (fun v : NonTop4 ↦ f v.1) = w3ConstProf x₀ u w z := by
    funext v; dsimp only [w3ConstProf]
    by_cases hw0 : Cube.weight v.1 = 0
    · have hv0 : v.1 = fun _ ↦ false := by revert v hw0; decide
      rw [ite_eq_left hw0, hv0]
    · by_cases hw1 : Cube.weight v.1 = 1
      · have hv1 : (w1Sub (lagW1Idx v.1)).1 = v.1 := by revert v hw1; decide
        rw [ite_eq_right hw0, ite_eq_left hw1]; dsimp only [u]; rw [hv1]
      · by_cases hw2 : Cube.weight v.1 = 2
        · have hv2 : lagW2 (lagW2Idx v.1) = v.1 := by
            have : ∀ r : Vertex 4, Cube.weight r = 2 → lagW2 (lagW2Idx r) = r := by decide
            exact this v.1 hw2
          rw [ite_eq_right hw0, ite_eq_right hw1, ite_eq_left hw2]; dsimp only [w]; rw [hv2]
        · have hw3 : Cube.weight v.1 = 3 := by
            have hle := Cube.CountingCompletion.weight_le v.1
            have hne4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
            omega
          rw [ite_eq_right hw0, ite_eq_right hw1, ite_eq_right hw2]; exact hf3 v.1 hw3
  conv_lhs => rw [topASub_eq_rename_inv hMA]
  rw [map_add, map_mul, eval_X, eval_rename, eval_rename]
  change f top4V * eval (fun v : NonTop4 ↦ f v.1) (topASub P) +
    eval (fun v : NonTop4 ↦ f v.1) (topBSub P) = 0
  rw [hf_eq, hvan_all (topASub P) (Or.inl rfl), hvan_all (topBSub P) (Or.inr rfl), mul_zero, add_zero]

end ZariskiDichotomyAndC1

/-! ## 3. Tanh Dominance on `V(Ω₆)` (`omega6Poly_dvd_of_eval_tanh_eq_zero`) -/

section TanhDominance

variable {K : Type*} [Field K]

/-- The 5-parameter tanh rational map `(s₀, s₁, s₂, s₃, c) ↦ (w_{23}, w_{13}, w_{12}, w_{03}, w_{02}, w_{01})`
matching `lagW2` ordering `[(2,3), (1,3), (1,2), (0,3), (0,2), (0,1)]` on `V(Ω₆)`! -/
def tanhW6 (K : Type*) [Field K] : Fin 6 → RatField (Empty ⊕ Fin 5) K :=
  let s (i : Fin 4) : RatField (Empty ⊕ Fin 5) K := toRat (X (Sum.inr i.castSucc))
  let c : RatField (Empty ⊕ Fin 5) K := toRat (X (Sum.inr 4))
  let pair (a b : Fin 4) : RatField (Empty ⊕ Fin 5) K := (s a + s b) / (1 + c * s a * s b)
  ![pair 2 3, pair 1 3, pair 1 2, pair 0 3, pair 0 2, pair 0 1]

/-- `omega6Poly` vanishes identically on `tanhW6 K`. -/
theorem aeval_tanhW6_omega6Poly :
    aeval (tanhW6 K) (omega6Poly (K := K)) = 0 := by
  let s (i : Fin 4) : RatField (Empty ⊕ Fin 5) K := toRat (X (Sum.inr i.castSucc))
  let c : RatField (Empty ⊕ Fin 5) K := toRat (X (Sum.inr 4))
  have hden (a b : Fin 4) : (1 : RatField (Empty ⊕ Fin 5) K) + c * s a * s b ≠ 0 := by
    have hpoly : (1 + X (Sum.inr 4) * X (Sum.inr a.castSucc) * X (Sum.inr b.castSucc) :
        MvPolynomial (Empty ⊕ Fin 5) K) ≠ 0 := by
      intro h0
      have h1 := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) h0
      simp at h1
    simpa [s, c, toRat] using toRat_ne_zero hpoly
  have hd23 := hden 2 3; have hd13 := hden 1 3; have hd12 := hden 1 2
  have hd03 := hden 0 3; have hd02 := hden 0 2; have hd01 := hden 0 1
  have hW : tanhW6 K =
      ![(s 2 + s 3) / (1 + c * s 2 * s 3), (s 1 + s 3) / (1 + c * s 1 * s 3),
        (s 1 + s 2) / (1 + c * s 1 * s 2), (s 0 + s 3) / (1 + c * s 0 * s 3),
        (s 0 + s 2) / (1 + c * s 0 * s 2), (s 0 + s 1) / (1 + c * s 0 * s 1)] := rfl
  rw [hW]
  generalize s 0 = a0 at hd03 hd02 hd01 ⊢
  generalize s 1 = a1 at hd13 hd12 hd01 ⊢
  generalize s 2 = a2 at hd23 hd12 hd02 ⊢
  generalize s 3 = a3 at hd23 hd13 hd03 ⊢
  generalize c = cc at hd23 hd13 hd12 hd03 hd02 hd01 ⊢
  unfold omega6Poly
  simp only [map_add, map_sub, map_mul, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  have h12 (n0 n1 n2 n3 n4 n5 d0 d1 d2 d3 d4 d5 : RatField (Empty ⊕ Fin 5) K)
      (h0 : d0 ≠ 0) (h1 : d1 ≠ 0) (h2 : d2 ≠ 0) (h3 : d3 ≠ 0) (h4 : d4 ≠ 0) (h5 : d5 ≠ 0)
      (hnum :
        n0 * n1 * n4 * d2 * d3 * d5 - n0 * n1 * n5 * d2 * d3 * d4 +
        n0 * n2 * n5 * d1 * d3 * d4 - n0 * n2 * n3 * d1 * d4 * d5 +
        n0 * n3 * n5 * d1 * d2 * d4 - n0 * n4 * n5 * d1 * d2 * d3 +
        n1 * n2 * n3 * d0 * d4 * d5 - n1 * n2 * n4 * d0 * d3 * d5 -
        n1 * n3 * n4 * d0 * d2 * d5 + n1 * n4 * n5 * d0 * d2 * d3 +
        n2 * n3 * n4 * d0 * d1 * d5 - n2 * n3 * n5 * d0 * d1 * d4 = 0) :
      (n0 / d0) * (n1 / d1) * (n4 / d4) - (n0 / d0) * (n1 / d1) * (n5 / d5) +
      (n0 / d0) * (n2 / d2) * (n5 / d5) - (n0 / d0) * (n2 / d2) * (n3 / d3) +
      (n0 / d0) * (n3 / d3) * (n5 / d5) - (n0 / d0) * (n4 / d4) * (n5 / d5) +
      (n1 / d1) * (n2 / d2) * (n3 / d3) - (n1 / d1) * (n2 / d2) * (n4 / d4) -
      (n1 / d1) * (n3 / d3) * (n4 / d4) + (n1 / d1) * (n4 / d4) * (n5 / d5) +
      (n2 / d2) * (n3 / d3) * (n4 / d4) - (n2 / d2) * (n3 / d3) * (n5 / d5) = 0 := by
    have hD : d0 * d1 * d2 * d3 * d4 * d5 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h0 h1) h2) h3) h4) h5
    refine (mul_eq_zero.mp ?_).resolve_left hD
    have hterm (a b c da db dc u v w : RatField (Empty ⊕ Fin 5) K)
        (hda : da ≠ 0) (hdb : db ≠ 0) (hdc : dc ≠ 0) :
        (da * db * dc * u * v * w) * ((a / da) * (b / db) * (c / dc)) = a * b * c * u * v * w := by
      field_simp [hda, hdb, hdc]
    have ht1 : (d0 * d1 * d2 * d3 * d4 * d5) * ((n0 / d0) * (n1 / d1) * (n4 / d4)) = n0 * n1 * n4 * d2 * d3 * d5 := by
      have := hterm n0 n1 n4 d0 d1 d4 d2 d3 d5 h0 h1 h4; linear_combination this
    have ht2 : (d0 * d1 * d2 * d3 * d4 * d5) * ((n0 / d0) * (n1 / d1) * (n5 / d5)) = n0 * n1 * n5 * d2 * d3 * d4 := by
      have := hterm n0 n1 n5 d0 d1 d5 d2 d3 d4 h0 h1 h5; linear_combination this
    have ht3 : (d0 * d1 * d2 * d3 * d4 * d5) * ((n0 / d0) * (n2 / d2) * (n5 / d5)) = n0 * n2 * n5 * d1 * d3 * d4 := by
      have := hterm n0 n2 n5 d0 d2 d5 d1 d3 d4 h0 h2 h5; linear_combination this
    have ht4 : (d0 * d1 * d2 * d3 * d4 * d5) * ((n0 / d0) * (n2 / d2) * (n3 / d3)) = n0 * n2 * n3 * d1 * d4 * d5 := by
      have := hterm n0 n2 n3 d0 d2 d3 d1 d4 d5 h0 h2 h3; linear_combination this
    have ht5 : (d0 * d1 * d2 * d3 * d4 * d5) * ((n0 / d0) * (n3 / d3) * (n5 / d5)) = n0 * n3 * n5 * d1 * d2 * d4 := by
      have := hterm n0 n3 n5 d0 d3 d5 d1 d2 d4 h0 h3 h5; linear_combination this
    have ht6 : (d0 * d1 * d2 * d3 * d4 * d5) * ((n0 / d0) * (n4 / d4) * (n5 / d5)) = n0 * n4 * n5 * d1 * d2 * d3 := by
      have := hterm n0 n4 n5 d0 d4 d5 d1 d2 d3 h0 h4 h5; linear_combination this
    have ht7 : (d0 * d1 * d2 * d3 * d4 * d5) * ((n1 / d1) * (n2 / d2) * (n3 / d3)) = n1 * n2 * n3 * d0 * d4 * d5 := by
      have := hterm n1 n2 n3 d1 d2 d3 d0 d4 d5 h1 h2 h3; linear_combination this
    have ht8 : (d0 * d1 * d2 * d3 * d4 * d5) * ((n1 / d1) * (n2 / d2) * (n4 / d4)) = n1 * n2 * n4 * d0 * d3 * d5 := by
      have := hterm n1 n2 n4 d1 d2 d4 d0 d3 d5 h1 h2 h4; linear_combination this
    have ht9 : (d0 * d1 * d2 * d3 * d4 * d5) * ((n1 / d1) * (n3 / d3) * (n4 / d4)) = n1 * n3 * n4 * d0 * d2 * d5 := by
      have := hterm n1 n3 n4 d1 d3 d4 d0 d2 d5 h1 h3 h4; linear_combination this
    have ht10 : (d0 * d1 * d2 * d3 * d4 * d5) * ((n1 / d1) * (n4 / d4) * (n5 / d5)) = n1 * n4 * n5 * d0 * d2 * d3 := by
      have := hterm n1 n4 n5 d1 d4 d5 d0 d2 d3 h1 h4 h5; linear_combination this
    have ht11 : (d0 * d1 * d2 * d3 * d4 * d5) * ((n2 / d2) * (n3 / d3) * (n4 / d4)) = n2 * n3 * n4 * d0 * d1 * d5 := by
      have := hterm n2 n3 n4 d2 d3 d4 d0 d1 d5 h2 h3 h4; linear_combination this
    have ht12 : (d0 * d1 * d2 * d3 * d4 * d5) * ((n2 / d2) * (n3 / d3) * (n5 / d5)) = n2 * n3 * n5 * d0 * d1 * d4 := by
      have := hterm n2 n3 n5 d2 d3 d5 d0 d1 d4 h2 h3 h5; linear_combination this
    linear_combination ht1 - ht2 + ht3 - ht4 + ht5 - ht6 + ht7 - ht8 - ht9 + ht10 + ht11 - ht12 + hnum
  refine h12 _ _ _ _ _ _ _ _ _ _ _ _ hd23 hd13 hd12 hd03 hd02 hd01 ?_
  ring

private theorem ratDeriv_tanh_pair {a b : Fin 4} (hab_ne : a ≠ b) (v : Fin 5) :
    let s (i : Fin 4) : RatField (Empty ⊕ Fin 5) K := toRat (X (Sum.inr i.castSucc))
    let c : RatField (Empty ⊕ Fin 5) K := toRat (X (Sum.inr 4))
    ratDeriv (Sum.inr v) ((s a + s b) / (1 + c * s a * s b)) =
      if v = a.castSucc then (1 - c * s b ^ 2) / (1 + c * s a * s b) ^ 2
      else if v = b.castSucc then (1 - c * s a ^ 2) / (1 + c * s a * s b) ^ 2
      else if v = 4 then -(s a + s b) * s a * s b / (1 + c * s a * s b) ^ 2
      else 0 := by
  intro s c
  have hden : (1 : RatField (Empty ⊕ Fin 5) K) + c * s a * s b ≠ 0 := by
    have hpoly : (1 + X (Sum.inr 4) * X (Sum.inr a.castSucc) * X (Sum.inr b.castSucc) :
        MvPolynomial (Empty ⊕ Fin 5) K) ≠ 0 := by
      intro h0; have h1 := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) h0; simp at h1
    simpa [s, c, toRat] using toRat_ne_zero hpoly
  have hds (i : Fin 4) : ratDeriv (Sum.inr v) (s i) = if v = i.castSucc then 1 else 0 := by
    dsimp only [s]; rw [ratDeriv_toRat, pderiv_X]; by_cases h : v = i.castSucc <;> simp [h, toRat]
  have hdc : ratDeriv (Sum.inr v) c = if v = 4 then 1 else 0 := by
    dsimp only [c]; rw [ratDeriv_toRat, pderiv_X]; by_cases h : v = 4 <;> simp [h, toRat]
  have hab : a.castSucc ≠ (4 : Fin 5) := Fin.castSucc_ne_last a
  have hbb : b.castSucc ≠ (4 : Fin 5) := Fin.castSucc_ne_last b
  have hne : a.castSucc ≠ b.castSucc := fun h ↦ hab_ne (Fin.castSucc_inj.mp h)
  rw [ratDeriv_div _ _ _ hden, ratDeriv_add, ratDeriv_add, ratDeriv_one, zero_add,
    ratDeriv_mul, ratDeriv_mul, hds a, hds b, hdc]
  by_cases hva : v = a.castSucc
  · subst hva
    simp only [↓reduceIte, hne, hab, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
    field_simp [hden]; ring
  · by_cases hvb : v = b.castSucc
    · subst hvb
      simp only [hva, ↓reduceIte, hbb, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
      field_simp [hden]; ring
    · by_cases hv4 : v = 4
      · subst hv4
        simp only [hva, hvb, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul]
        field_simp [hden]; ring
      · simp only [hva, hvb, hv4, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add, sub_self, zero_div]

private def tanhMnumZ : Matrix (Fin 5) (Fin 5) ℤ := !![
  0, -174, 0, -27, -70;
  0, -62, -27, 0, -30;
  -174, 0, 0, -6, -30;
  -62, 0, -6, 0, -12;
  -27, -6, 0, 0, -6
]

private theorem tanhMnumZ_det : tanhMnumZ.det = -283824 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp only [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Matrix.det_fin_three,
    Matrix.submatrix_apply, tanhMnumZ, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.succAbove]
  norm_num

/-- **Tanh Dominance on `V(Ω₆)` (`omega6Poly_dvd_of_eval_tanh_eq_zero`):**
Over ANY characteristic-zero field `K`, if a multiaffine polynomial `F : MvPolynomial (Fin 6) K`
vanishes on the 5-parameter tanh locus `tanhW6 K`, then **`omega6Poly ∣ F`**! -/
theorem omega6Poly_dvd_of_eval_tanh_eq_zero [CharZero K] {F : MvPolynomial (Fin 6) K}
    (hMA : ∀ i : Fin 6, F.degreeOf i ≤ 1)
    (hF : aeval (tanhW6 K) F = 0) :
    omega6Poly ∣ F := by
  classical
  let Rem : MvPolynomial (Fin 6) K := omega6Q1 * evalZeroVar 0 F - omega6Q0 * pderiv 0 F
  have hRem_id : omega6Q1 * F = omega6Poly * pderiv 0 F + Rem := by
    have hF0 := eq_X_mul_pderiv_add_evalZeroVar (hMA 0)
    conv_lhs => rw [hF0]
    rw [omega6Poly_eq_X0_mul_Q1_add_Q0]
    dsimp only [Rem]; ring
  have hRem_ev : aeval (tanhW6 K) Rem = 0 := by
    have h1 := congrArg (aeval (tanhW6 K)) hRem_id
    rw [map_mul, map_add, map_mul, hF, mul_zero, aeval_tanhW6_omega6Poly, zero_mul, zero_add] at h1
    exact h1.symm
  have h0_notMem : (0 : Fin 6) ∉ Rem.vars := by
    intro hmem
    rcases Finset.mem_union.mp (vars_sub_subset _ hmem) with h1 | h2
    · rcases Finset.mem_union.mp (vars_mul _ _ h1) with ha | hb
      · exact mem_vars_iff_degreeOf_ne_zero.mp ha omega6Q1_degreeOf_zero
      · exact notMem_vars_evalZeroVar 0 F hb
    · rcases Finset.mem_union.mp (vars_mul _ _ h2) with ha | hb
      · exact mem_vars_iff_degreeOf_ne_zero.mp ha omega6Q0_degreeOf_zero
      · exact notMem_vars_pderiv_of_degreeOf_le_one (hMA 0) hb
  let drop0 : Fin 6 → MvPolynomial (Empty ⊕ Fin 5) K := fun i ↦
    if h : i = 0 then 0 else X (Sum.inr ⟨i.1 - 1, by omega⟩)
  let Rem5 : MvPolynomial (Empty ⊕ Fin 5) K := aeval drop0 Rem
  let g5 : Fin 5 → RatField (Empty ⊕ Fin 5) K := fun i ↦ tanhW6 K i.succ
  have hRem5_ev : aeval (Sum.elim (fun e : Empty ↦ toRat (X (Sum.inl e))) g5) Rem5 = 0 := by
    dsimp only [Rem5]
    rw [← AlgHom.comp_apply]
    have heq : ((aeval (Sum.elim (fun e : Empty ↦ toRat (X (Sum.inl e))) g5)).comp (aeval drop0)) Rem =
        aeval (tanhW6 K) Rem := by
      have hcomp_eq : ((aeval (Sum.elim (fun e : Empty ↦ toRat (X (Sum.inl e))) g5)).comp (aeval drop0)) =
          aeval (fun i : Fin 6 ↦ aeval (Sum.elim (fun e : Empty ↦ toRat (X (Sum.inl e))) g5) (drop0 i)) :=
        MvPolynomial.algHom_ext fun i ↦ by simp
      rw [hcomp_eq]
      refine aeval_congr_vars fun i hi ↦ ?_
      have hi0 : i ≠ 0 := fun h ↦ h0_notMem (h ▸ hi)
      simp only [drop0, hi0, ↓reduceDIte, aeval_X, Sum.elim_inr, g5]
      congr 1; ext; dsimp; omega
    rw [heq, hRem_ev]
  have hdet : Matrix.det (fun i j : Fin 5 ↦ ratDeriv (Sum.inr j) (g5 i)) ≠ 0 := by
    let D (a b : Fin 4) : MvPolynomial (Empty ⊕ Fin 5) K :=
      1 + X (Sum.inr 4) * X (Sum.inr a.castSucc) * X (Sum.inr b.castSucc)
    have hD_ne (a b : Fin 4) : toRat (D a b) ≠ 0 := by
      refine toRat_ne_zero fun h0 ↦ ?_
      have h1 := congrArg (MvPolynomial.eval (fun _ ↦ (0 : K))) h0
      simp [D] at h1
    let rA : Fin 5 → Fin 4 := ![1, 1, 0, 0, 0]
    let rB : Fin 5 → Fin 4 := ![3, 2, 3, 2, 1]
    let Mpoly : Matrix (Fin 5) (Fin 5) (MvPolynomial (Empty ⊕ Fin 5) K) := Matrix.of fun i j ↦
      if j = (rA i).castSucc then 1 - X (Sum.inr 4) * X (Sum.inr (rB i).castSucc) ^ 2
      else if j = (rB i).castSucc then 1 - X (Sum.inr 4) * X (Sum.inr (rA i).castSucc) ^ 2
      else if j = 4 then -(X (Sum.inr (rA i).castSucc) + X (Sum.inr (rB i).castSucc)) *
          X (Sum.inr (rA i).castSucc) * X (Sum.inr (rB i).castSucc)
      else 0
    have hJ_eq (i j : Fin 5) :
        ratDeriv (Sum.inr j) (g5 i) = toRat (Mpoly i j) / (toRat (D (rA i) (rB i))) ^ 2 := by
      fin_cases i
      · change ratDeriv (Sum.inr j) ((toRat (X (Sum.inr (1 : Fin 4).castSucc)) + toRat (X (Sum.inr (3 : Fin 4).castSucc))) /
          (1 + toRat (X (Sum.inr 4)) * toRat (X (Sum.inr (1 : Fin 4).castSucc)) * toRat (X (Sum.inr (3 : Fin 4).castSucc)))) = _
        rw [ratDeriv_tanh_pair (by decide : (1 : Fin 4) ≠ 3) j]
        fin_cases j <;> simp [Mpoly, rA, rB, D, toRat]
      · change ratDeriv (Sum.inr j) ((toRat (X (Sum.inr (1 : Fin 4).castSucc)) + toRat (X (Sum.inr (2 : Fin 4).castSucc))) /
          (1 + toRat (X (Sum.inr 4)) * toRat (X (Sum.inr (1 : Fin 4).castSucc)) * toRat (X (Sum.inr (2 : Fin 4).castSucc)))) = _
        rw [ratDeriv_tanh_pair (by decide : (1 : Fin 4) ≠ 2) j]
        fin_cases j <;> simp [Mpoly, rA, rB, D, toRat]
      · change ratDeriv (Sum.inr j) ((toRat (X (Sum.inr (0 : Fin 4).castSucc)) + toRat (X (Sum.inr (3 : Fin 4).castSucc))) /
          (1 + toRat (X (Sum.inr 4)) * toRat (X (Sum.inr (0 : Fin 4).castSucc)) * toRat (X (Sum.inr (3 : Fin 4).castSucc)))) = _
        rw [ratDeriv_tanh_pair (by decide : (0 : Fin 4) ≠ 3) j]
        fin_cases j <;> simp [Mpoly, rA, rB, D, toRat]
      · change ratDeriv (Sum.inr j) ((toRat (X (Sum.inr (0 : Fin 4).castSucc)) + toRat (X (Sum.inr (2 : Fin 4).castSucc))) /
          (1 + toRat (X (Sum.inr 4)) * toRat (X (Sum.inr (0 : Fin 4).castSucc)) * toRat (X (Sum.inr (2 : Fin 4).castSucc)))) = _
        rw [ratDeriv_tanh_pair (by decide : (0 : Fin 4) ≠ 2) j]
        fin_cases j <;> simp [Mpoly, rA, rB, D, toRat]
      · change ratDeriv (Sum.inr j) ((toRat (X (Sum.inr (0 : Fin 4).castSucc)) + toRat (X (Sum.inr (1 : Fin 4).castSucc))) /
          (1 + toRat (X (Sum.inr 4)) * toRat (X (Sum.inr (0 : Fin 4).castSucc)) * toRat (X (Sum.inr (1 : Fin 4).castSucc)))) = _
        rw [ratDeriv_tanh_pair (by decide : (0 : Fin 4) ≠ 1) j]
        fin_cases j <;> simp [Mpoly, rA, rB, D, toRat]
    have hMpoly_det_ne : Mpoly.det ≠ 0 := by
      intro h0
      let pt : Empty ⊕ Fin 5 → K := Sum.elim Empty.elim ![1, 2, 3, 5, 7]
      have hev := congrArg (MvPolynomial.eval pt) h0
      rw [map_zero, RingHom.map_det] at hev
      have hMeq : (MvPolynomial.eval pt).mapMatrix Mpoly =
          (Int.castRingHom K).mapMatrix tanhMnumZ := by
        ext i j; fin_cases i <;> fin_cases j <;> (
          simp [Mpoly, tanhMnumZ, rA, rB, pt]
          try norm_num)
      rw [hMeq, ← RingHom.map_det, tanhMnumZ_det] at hev
      norm_num at hev
    let Jmat : Matrix (Fin 5) (Fin 5) (RatField (Empty ⊕ Fin 5) K) :=
      Matrix.of fun i j ↦ ratDeriv (Sum.inr j) (g5 i)
    have hJ_mul : (Matrix.of fun i j : Fin 5 ↦ (toRat (D (rA i) (rB i))) ^ 2 * Jmat i j).det =
        toRat Mpoly.det := by
      have hmat : (Matrix.of fun i j : Fin 5 ↦ (toRat (D (rA i) (rB i))) ^ 2 * Jmat i j) =
          (algebraMap (MvPolynomial (Empty ⊕ Fin 5) K) (RatField (Empty ⊕ Fin 5) K)).mapMatrix Mpoly := by
        ext i j
        change (toRat (D (rA i) (rB i))) ^ 2 * ratDeriv (Sum.inr j) (g5 i) = toRat (Mpoly i j)
        rw [hJ_eq i j, mul_div_cancel₀ _ (pow_ne_zero 2 (hD_ne (rA i) (rB i)))]
      rw [hmat, ← RingHom.map_det]
    rw [Matrix.det_mul_column (fun i : Fin 5 ↦ (toRat (D (rA i) (rB i))) ^ 2) Jmat] at hJ_mul
    intro hd0
    change Jmat.det = 0 at hd0
    rw [hd0, mul_zero] at hJ_mul
    exact toRat_ne_zero hMpoly_det_ne hJ_mul.symm
  have hRem5_zero : Rem5 = 0 :=
    eq_zero_of_aeval_rat_eq_zero_of_jac_det_ne_zero g5 id hdet Rem5 hRem5_ev
  have hRem_zero : Rem = 0 := by
    have hback := congrArg (aeval (Sum.elim Empty.elim (fun i : Fin 5 ↦ (X i.succ : MvPolynomial (Fin 6) K)))) hRem5_zero
    rw [map_zero] at hback
    dsimp only [Rem5] at hback
    rw [← AlgHom.comp_apply] at hback
    have hcomp_eq : ((aeval (Sum.elim Empty.elim (fun i : Fin 5 ↦ (X i.succ : MvPolynomial (Fin 6) K)))).comp (aeval drop0)) =
        aeval (fun i : Fin 6 ↦ aeval (Sum.elim Empty.elim (fun i : Fin 5 ↦ (X i.succ : MvPolynomial (Fin 6) K))) (drop0 i)) :=
      MvPolynomial.algHom_ext fun i ↦ by simp
    rw [hcomp_eq] at hback
    have heq : aeval (fun i : Fin 6 ↦ aeval (Sum.elim Empty.elim (fun i : Fin 5 ↦ (X i.succ : MvPolynomial (Fin 6) K))) (drop0 i)) Rem = Rem := by
      conv_rhs => rw [← aeval_X_left_apply Rem]
      refine aeval_congr_vars fun i hi ↦ ?_
      have hi0 : i ≠ 0 := fun h ↦ h0_notMem (h ▸ hi)
      simp only [drop0, hi0, ↓reduceDIte, aeval_X, Sum.elim_inr]
      congr 1; ext; dsimp; omega
    rwa [heq] at hback
  rw [hRem_zero, add_zero] at hRem_id
  have hp : Prime (omega6Poly (K := K)) := prime_omega6Poly
  rcases hp.dvd_or_dvd ⟨pderiv 0 F, hRem_id⟩ with hq1_dvd | hF_dvd
  · exfalso
    obtain ⟨r, hr⟩ := hq1_dvd
    have hq1_ne : (omega6Q1 (K := K)) ≠ 0 := by
      intro hz; have h1 := congrArg (MvPolynomial.eval (![0, 1, 0, 0, 1, 0] : Fin 6 → K)) hz
      unfold omega6Q1 at h1; simp at h1
    have hrne : r ≠ 0 := fun h0 ↦ hq1_ne (by rw [hr, h0, mul_zero])
    have hdeg := degreeOf_mul_eq hp.ne_zero hrne (n := (0 : Fin 6))
    rw [← hr, omega6Q1_degreeOf_zero] at hdeg
    have hpos := omega6Poly_degreeOf_zero_ne_zero (K := K)
    omega
  · exact hF_dvd

end TanhDominance

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
