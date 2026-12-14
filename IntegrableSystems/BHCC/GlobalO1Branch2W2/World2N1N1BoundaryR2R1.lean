module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryR2V0

/-!
# World II, stratum `(1,1)`: (R1) on the generic pole family (lane N11H, step 3 assembled)

Lemma 15.1 of `docs/conjectures/o1-branch2-world2.md` for `r = 2`, kernel-checked on a dense part
of the generic pole family, under the extra hypothesis of `HypN11PiFacetDegAt`:

* **`layeredGradA_R1_of_degHyp`**: there is a polynomial `M` in `(x₀, x₁, x₂, x₃)`, not identically
  zero on the generic pole family, such that at every generic pole point with `M ≠ 0`:
  `DA bot ≠ 0`, `G = layeredGradG Q` vanishes at every vertex, the order-2 part of `botTopDisc Q`
  at `midProf (x₁, x₂, x₃)` is `c (X v − X b)²` with `c ≠ 0`, the slot Wronskian of slot `n₀` is
  nonzero at the diagonal point (G2), and `DA w = 0` for every `w ≠ bot` with `w n₀ = true` or
  `w n₀' = false`: `DA` is supported, off the bottom vertex, on
  `V₀ ∩ V₁' = {v : v n₀ = false, v n₀' = true}` (the vertices `s = singV n₀'`, `v`, `b`,
  `q = lagW3 n₀`).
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

section R2R1

variable {K : Type*} [Field K]

/-- The reversed split-regularity conditions at the shifted point, as a polynomial in
`(x₀, x₁, x₂, x₃)`: `A_R(x₃, x₂, x₁, x₀) · α_R(x₂, x₁, x₀)` with `R = REV P`. -/
def revPolyR2 (P : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 4) K :=
  rename Fin.rev (allDegA (complementPoly P)) *
    rename (Fin.rev ∘ Fin.succ) (allDegAlpha (complementPoly P))

private theorem vec4_rev_r (a b c d : K) :
    ((![a, b, c, d] : Fin 4 → K) ∘ Fin.rev) = ![d, c, b, a] := by
  funext i; fin_cases i <;> rfl

private theorem vec3_rev_r (a b c : K) :
    ((![a, b, c] : Fin 3 → K) ∘ Fin.rev) = ![c, b, a] := by
  funext i; fin_cases i <;> rfl

theorem eval_revPolyR2 (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K) :
    eval ![x₀, x₁, x₂, x₃] (revPolyR2 P) =
      eval ![x₃, x₂, x₁, x₀] (allDegA (complementPoly P)) *
        eval ![x₂, x₁, x₀] (allDegAlpha (complementPoly P)) := by
  simp only [revPolyR2, map_mul, eval_rename]
  rw [vec4_rev_r, show ((![x₀, x₁, x₂, x₃] : Fin 4 → K) ∘ (Fin.rev ∘ Fin.succ)) = ![x₂, x₁, x₀] by
    funext i; fin_cases i <;> rfl]

private theorem eval_alpha_rev_r (P : MvPolynomial (Vertex 4) K) (a b c : K) :
    eval ![a, b, c] (allDegAlpha (complementPoly P)) = eval ![c, b, a] (allDegAlpha P) := by
  rw [allDegAlpha_complementPoly, eval_rename, vec3_rev_r]

private theorem eval_beta_rev_r (P : MvPolynomial (Vertex 4) K) (a b c : K) :
    eval ![a, b, c] (allDegBeta (complementPoly P)) = eval ![c, b, a] (allDegGamma P) := by
  rw [allDegBeta_complementPoly, eval_rename, vec3_rev_r]

private theorem eval_gamma_rev_r (P : MvPolynomial (Vertex 4) K) (a b c : K) :
    eval ![a, b, c] (allDegGamma (complementPoly P)) = eval ![c, b, a] (allDegBeta P) := by
  rw [allDegGamma_complementPoly, eval_rename, vec3_rev_r]

private theorem eval_allDegA_r (P : MvPolynomial (Vertex 4) K) (c x₁ x₂ t : K) :
    eval ![c, x₁, x₂, t] (allDegA P) =
      eval ![x₁, x₂, t] (allDegAlpha P) * c + eval ![x₁, x₂, t] (allDegGamma P) := by
  have hs : ((![c, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]
  rfl

private theorem midTriple_vec_r (a b c d : K) : midTriple (![a, b, c, d] : Fin 4 → K) = ![b, c, d] :=
  rfl

/-- The `REV` bottom solve over `(x₁, x₂, x₃)` is the pole bottom value `x₀`. -/
private theorem x4Val_rev_r {P : MvPolynomial (Vertex 4) K} {x₀ x₁ x₂ x₃ : K}
    (hα : eval ![x₁, x₂, x₃] (allDegAlpha P) ≠ 0)
    (hA : eval ![x₀, x₁, x₂, x₃] (allDegA P) = 0) (t : K) :
    x4Val (complementPoly P) ![t, x₃, x₂, x₁] = x₀ := by
  rw [eval_allDegA_r] at hA
  unfold x4Val
  rw [midTriple_vec_r, eval_beta_rev_r, eval_alpha_rev_r]
  field_simp
  linear_combination -hA

/-- **(R1) on the generic pole family.** See the module docstring. -/
theorem layeredGradA_R1_of_degHyp [IsAlgClosed K] [CharZero K]
    {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q) (hα : allDegAlpha Q ≠ 0)
    (hΔ : allDegDisc Q = 0) (hWR : wronskian0 (complementPoly Q) = 0)
    (hreg : splitRegPoly Q ≠ 0) (hregR : splitRegPoly (complementPoly Q) ≠ 0) {n₀ n₀' : Fin 4}
    (hn₀ : clearedGradY Q (lagW3 n₀) ≠ 0)
    (hother : ∀ n : Fin 4, n ≠ n₀ → clearedGradY Q (lagW3 n) = 0)
    (hn₀' : clearedGradY (complementPoly Q) (lagW3 n₀') ≠ 0)
    (hother' : ∀ n : Fin 4, n ≠ n₀' → clearedGradY (complementPoly Q) (lagW3 n) = 0)
    {v : Vertex 4} (hv : Cube.weight v = 2) (hv0 : v n₀ = false) (hv1 : v n₀' = true)
    (hGv : ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → layeredGradG Q x₀ x₁ x₂ x₃ v = 0) :
    ∃ (b : Vertex 4) (c : MvPolynomial (Fin 3) K) (M : MvPolynomial (Fin 4) K),
      b ≠ v ∧ Cube.weight b = 2 ∧ b n₀ = false ∧ b n₀' = true ∧
      (∀ u : Vertex 4, Cube.weight u = 2 → u n₀ = false → u n₀' = true → u = v ∨ u = b) ∧
      (∀ m : Fin 3 → K, homogPartBT 2 (shiftPolyBT (midProf m) (botTopDisc Q)) =
        C (MvPolynomial.eval m c) * (X v - X b) ^ 2) ∧
      (¬ ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → eval ![x₀, x₁, x₂, x₃] M = 0) ∧
      ∀ x₀ x₁ x₂ x₃ : K, GenericPoleTriple Q x₀ x₁ x₂ → eval ![x₀, x₁, x₂, x₃] M ≠ 0 →
        eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V Q) = 0 ∧
        eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) Q = 0 ∧
        layeredGradA Q x₀ x₁ x₂ x₃ bot4V ≠ 0 ∧
        (∀ u, layeredGradG Q x₀ x₁ x₂ x₃ u = 0) ∧
        MvPolynomial.eval ![x₁, x₂, x₃] c ≠ 0 ∧
        (let φ := -layeredGradB Q x₀ x₁ x₂ x₃ bot4V / layeredGradA Q x₀ x₁ x₂ x₃ bot4V;
          eval (update (fun _ ↦ φ) n₀ 1) (topB Q x₁ x₂ x₃) *
              eval (update (fun _ ↦ φ) n₀ 0) (topA Q x₁ x₂ x₃) -
            eval (update (fun _ ↦ φ) n₀ 0) (topB Q x₁ x₂ x₃) *
              eval (update (fun _ ↦ φ) n₀ 1) (topA Q x₁ x₂ x₃) ≠ 0) ∧
        ∀ w : Vertex 4, w ≠ bot4V → (w n₀ = true ∨ w n₀' = false) →
          layeredGradA Q x₀ x₁ x₂ x₃ w = 0 := by
  classical
  obtain ⟨b, hbv, hb2, hb0, hb1, hpair, ⟨c, hc0, hc⟩, hG⟩ :=
    homogPart_two_eq_sq_of_degHyp hQ hα hΔ hWR hreg hregR hn₀ hother hn₀' hother' hv hv0 hv1 hGv
  have hcand := (allDegCandidate_of_isBHCCPoly hQ).1
  have hcandR := (allDegCandidate_of_isBHCCPoly (isBHCCPoly_complementPoly_iff.mpr hQ)).1
  have hMA := hcand.multiAffine
  have hcross : ∀ i j : Fin 5, crossPoly4 (polyFn Q) i j = 0 :=
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hMA) hcand.consistent
  have hΔR : allDegDisc (complementPoly Q) = 0 := by
    rw [allDegDisc_complementPoly, hΔ, map_zero]
  set M : MvPolynomial (Fin 4) K := g2PolyR1 Q n₀ * rename Fin.succ c * revPolyR2 Q with hMdef
  refine ⟨b, c, M, hbv, hb2, hb0, hb1, hpair, hc, ?_, ?_⟩
  · -- `M` is not identically zero on the generic pole family
    refine genericPole_mul_not_forall_eq_zero _ _ (genericPole_mul_not_forall_eq_zero _ _
      (g2PolyR1_not_forall hreg hn₀) ?_) ?_
    · intro hall
      obtain ⟨m, hm⟩ := CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hc0 hα)
      rw [map_mul] at hm
      have hm' : m = ![m 0, m 1, m 2] := by funext i; fin_cases i <;> rfl
      set x₀ := -eval m (allDegGamma Q) / eval m (allDegAlpha Q)
      have hαm : eval m (allDegAlpha Q) ≠ 0 := right_ne_zero_of_mul hm
      have hg : GenericPoleTriple Q x₀ (m 0) (m 1) := by
        refine ⟨m 2, ?_, ?_⟩
        · rw [← hm']; exact hαm
        · rw [← hm']; simp only [x₀]; field_simp; ring
      have h0 := hall x₀ (m 0) (m 1) (m 2) hg
      rw [eval_rename] at h0
      apply left_ne_zero_of_mul hm
      rw [hm']; convert h0 using 2
      congr 1
    · intro hall
      obtain ⟨y, hy⟩ := CubeType.exists_eval_ne_zero_iff.mpr hregR
      have hsr := (eval_splitRegPoly_ne_zero_iff _ y).mp hy
      obtain ⟨h1, h2, h3, h4⟩ := hsr
      have hy' : y = ![y 0, y 1, y 2, y 3] := by funext i; fin_cases i <;> rfl
      set x₀ := x4Val (complementPoly Q) y
      have hαQ : eval ![y 3, y 2, y 1] (allDegAlpha Q) ≠ 0 := by
        rw [← eval_alpha_rev_r]; exact h1
      have hg : GenericPoleTriple Q x₀ (y 3) (y 2) := by
        refine ⟨y 1, hαQ, ?_⟩
        simp only [x₀, x4Val]
        rw [show midTriple y = ![y 1, y 2, y 3] from rfl, eval_beta_rev_r, eval_alpha_rev_r]
        field_simp
        ring
      have h0 := hall x₀ (y 3) (y 2) (y 1) hg
      rw [eval_revPolyR2] at h0
      have hsh : shift4Val (complementPoly Q) y = ![y 1, y 2, y 3, x₀] := rfl
      rw [hsh] at h4 h2
      exact mul_ne_zero h4 h2 h0
  · intro x₀ x₁ x₂ x₃ hg hMx
    simp only [hMdef, map_mul] at hMx
    have hg2 := left_ne_zero_of_mul (left_ne_zero_of_mul hMx)
    have hcx : eval ![x₁, x₂, x₃] c ≠ 0 := by
      have := right_ne_zero_of_mul (left_ne_zero_of_mul hMx)
      rw [eval_rename] at this; exact this
    have hrev := right_ne_zero_of_mul hMx
    rw [eval_revPolyR2] at hrev
    obtain ⟨hα0, hα1, hA1, hq⟩ := g2PolyR1_facts hg2
    obtain ⟨hDA, hW⟩ := slotW_ne_zero_of_genericPole hMA hΔ hWR hg n₀ hα0 hα1 hA1 hq
    have hpole := poleTriple_of_genericPoleTriple hMA hΔ hWR hg
    have hA0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V Q) = 0 := by
      rw [← eval_topA]; exact hpole.1 x₃
    have hB0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) Q = 0 := by
      rw [← eval_topB]; exact hpole.2 x₃
    have hGall := fun u ↦ hG x₀ x₁ x₂ x₃ hg u
    refine ⟨hA0, hB0, hDA, hGall, hcx, hW, fun w hwb hw ↦ ?_⟩
    by_cases hwt : w = top4V
    · subst hwt
      show eval _ (pderiv top4V (pderiv top4V Q)) = 0
      rw [pderiv_eq_zero_of_notMem_vars (fun hm ↦ mem_vars_iff_degreeOf_ne_zero.mp hm
        (degreeOf_pderiv_self_eq_zero_bt (hMA top4V))), map_zero]
    rcases hw with hw | hw
    · -- support on `V₀`: the one-face blow-up
      have hb : b ≠ bot4V := fun h ↦ by rw [h] at hb2; exact absurd hb2 (by decide)
      have hvb : v ≠ bot4V := fun h ↦ by rw [h] at hv; exact absurd hv (by decide)
      exact layeredGradA_eq_zero_of_blowup hMA hcross x₀ x₁ x₂ x₃ hA0 hB0 hGall hDA n₀ hW
        (Ne.symm hbv) hv0 hb0 hvb hb hcx (hc _) w hw hwt
    · -- support on `V₁'`: the reversed polynomial
      have hmid : midTriple ![x₀, x₁, x₂, x₃] = ![x₁, x₂, x₃] := rfl
      rw [hmid] at hα0
      have hAQ : eval ![x₀, x₁, x₂, x₃] (allDegA Q) = 0 :=
        (allDegA_allDegB_eq_zero_of_genericPoleTriple hΔ hWR hg x₃).1
      have hx0 := x4Val_rev_r hα0 hAQ
      set αv := eval ![x₁, x₂, x₃] (allDegAlpha Q)
      set βv := eval ![x₁, x₂, x₃] (allDegBeta Q)
      have hAR (t : K) : eval ![t, x₃, x₂, x₁] (allDegA (complementPoly Q)) = αv * t + βv := by
        rw [eval_allDegA_r, eval_alpha_rev_r, eval_gamma_rev_r]
      have hsr (t : K) (ht : αv * t + βv ≠ 0) :
          IsSplitRegular (complementPoly Q) ![t, x₃, x₂, x₁] := by
        have hsh : shift4Val (complementPoly Q) ![t, x₃, x₂, x₁] = ![x₃, x₂, x₁, x₀] := by
          unfold shift4Val; rw [hx0]; rfl
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [midTriple_vec_r, eval_alpha_rev_r]; exact hα0
        · rw [hsh, midTriple_vec_r]; exact right_ne_zero_of_mul hrev
        · rw [hAR]; exact ht
        · rw [hsh]; exact left_ne_zero_of_mul hrev
      have h1 : αv * ((1 - βv) / αv) + βv ≠ 0 := by
        rw [mul_div_cancel₀ _ hα0]; simp
      have h2 : αv * ((2 - βv) / αv) + βv ≠ 0 := by
        rw [mul_div_cancel₀ _ hα0]; simp
      have h12 : (1 - βv) / αv ≠ (2 - βv) / αv := by
        intro h; rw [div_left_inj' hα0] at h
        have : (1 : K) = 2 := by linear_combination h
        norm_num at this
      exact layeredGradA_eq_zero_of_rev hMA hcandR.consistent hcandR.multiAffine hΔR hregR hn₀'
        hother' x₀ x₁ x₂ x₃ (hx0 0) h12 (hsr _ h1) (hsr _ h2) w hw hwb

end R2R1

end IntegrableSystems.BHCC.GlobalO1Branch2W2
