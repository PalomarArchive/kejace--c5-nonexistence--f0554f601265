module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaE2

/-!
# `P` does not vanish identically on `S₁` (`LeafBetaZ`)

Class (Z) of `docs/conjectures/o1-level-inf-beta.md` is empty: for every `AllDegCandidate` over an
infinite field, `P ≢ 0` on `S₁ = {u₁ = u₂ = u₃, w₁₂ = w₁₃ = w₂₃}` (`not_s1Zero`). Informal proof:
Theorem 5 of draft 1 of the round `o1-leaf-beta-y0-dead-20261201`; the second step is done here
without its Lemma 2 (a kernel vector of a `2 × 2` system kills the Wronskian).

* `rename_lower0_topA_eq_zero_of_lowerDeg` (engine): let lower `r` be degenerate everywhere on a
  placement `φ`, and let the lowers `J = [5] ∖ {0, r}` be swept for upper `0` and for upper `r`.
  (1) The `c₀` identity with `j₀ = r`, `i = 0`, at two values of the slot of `Z_r`, shows that the
  cleared pair of upper `r` vanishes wherever the Wronskian of upper `0` at that slot does not;
  the sweep of upper `0` makes that Wronskian generically nonzero, so `rename φ (upperA4 r) = 0`
  and `rename φ (upperB4 r) = 0`. (2) Where `A₀ ≠ 0`, these give `A = B = 0` at the profile of upper
  `r`, so its Wronskian at the slot of `Z₀` vanishes there; the sweep of upper `r` (lower `0` not
  swept) makes this impossible unless `A₀ ≡ 0` on `φ`.
* Placements `zc2Collapse5`, `zc3Collapse5`, `zc4Collapse5` (`S₁` on lower `r = 2, 3, 4`, lower `0`
  on `S₁^{(r-1)}`, lowers `j ∈ J` on `H₂₃`, `H₁₃`, `H₁₂`; alive facts `y₀` and `y₁` on `H₂₃`, `y₀`,
  `y₂` on `H₁₃`, `y₀`, `y₃` on `H₁₂`).
* `s1iZero_of_s1Zero`: `P ≡ 0` on `S₁` gives `P ≡ 0` on `S₁^{(1)}, S₁^{(2)}, S₁^{(3)}` (for `B`
  through `invertPoly`).
* `not_s1Zero`: otherwise `P` vanishes on the four blocks `D ∩ S₁^{(i)}`, against `leafAlpha_false`.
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

section LeafBetaZ

variable {K : Type*} [Field K]

/-! ## 1. A three-lower sweep against a genericity polynomial -/

/-- If three lowers of upper `r'` are swept and the fourth lower `m` is not, the Wronskian of upper
`r'` at the slot of `Z_m` cannot vanish at the profile on the open set of a nonzero `G`. -/
theorem false_of_sweep3_wronskian [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (φ : InitialVertex 4 → InitialVertex 4) (r' m : Fin 5)
    (k : Fin 3 → Fin 5) (hk_inj : Injective k) (hk_ne : ∀ j, k j ≠ r')
    (hcover : ∀ m' : Fin 5, m' ≠ r' → m' ≠ m → ∃ j, k j = m')
    (v : Fin 3 → InitialVertex 4)
    (hφ_inj : Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth r' true u.1) < 4} ↦
      φ ⟨Fin.insertNth r' true u.1.1, u.2⟩))
    (hv_not_up : ∀ (j : Fin 3) (u : NonTop4) (hw : Cube.weight (Fin.insertNth r' true u.1) < 4),
      φ ⟨Fin.insertNth r' true u.1, hw⟩ ≠ v j)
    (hv_tri : ∀ i j : Fin 3, i < j → ∀ u : NonTop4, φ (lowerInitSub (k i) u) ≠ v j)
    (s : Fin 3 → NonTop4)
    (hv_slot : ∀ (j : Fin 3) (u : NonTop4), φ (lowerInitSub (k j) u) = v j ↔ u = s j)
    (hA : ∀ j, rename φ (lowerA4 (polyFn P) (k j)) ≠ 0)
    (hW : ∀ j, rename (φ ∘ lowerInitSub (k j)) (wronskianSub P (s j)) ≠ 0)
    (G : MvPolynomial (InitialVertex 4) K) (hG : G ≠ 0)
    (hvan : ∀ a : InitialData 4 K, eval a G ≠ 0 →
      (∀ j, eval (a ∘ φ) (lowerA4 (polyFn P) (k j)) ≠ 0) →
      eval (collapseUpperProf P φ a r') (wronskianSub P (upSlot r' m)) = 0) : False := by
  have hP : G * ((∏ j : Fin 3, rename φ (lowerA4 (polyFn P) (k j))) *
      ∏ j : Fin 3, rename (φ ∘ lowerInitSub (k j)) (wronskianSub P (s j))) ≠ 0 :=
    mul_ne_zero hG (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hA j)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hW j))
  obtain ⟨b, hb⟩ := CubeType.exists_eval_ne_zero_iff.mpr hP
  rw [map_mul, map_mul, map_prod, map_prod] at hb
  have hbG : eval b G ≠ 0 := (mul_ne_zero_iff.mp hb).1
  have hb' := (mul_ne_zero_iff.mp hb).2
  have hb1 (j : Fin 3) : eval (b ∘ φ) (lowerA4 (polyFn P) (k j)) ≠ 0 := by
    have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hb').1) j (Finset.mem_univ j)
    rwa [eval_rename] at h1
  have hb2 (j : Fin 3) : eval (b ∘ φ ∘ lowerInitSub (k j)) (wronskianSub P (s j)) ≠ 0 := by
    have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hb').2) j (Finset.mem_univ j)
    rwa [eval_rename] at h1
  apply wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine (upSlot r' m)
  refine eval_zero_of_sweepN h.multiAffine φ r' k hk_inj hk_ne v hφ_inj hv_not_up hv_tri G b hbG
    hb1 (fun j ↦ exists_nc_of_wronskian_at_slot h.multiAffine φ (k j) (v j) (s j) (hv_slot j) b
      (hb2 j)) _ ?_ hvan
  intro m' hm'r hm'k g c
  by_cases hm' : m' = m
  · subst hm'; exact eval_update_wronskianSub_self h.multiAffine _ g c
  · obtain ⟨j, hj⟩ := hcover m' hm'r hm'
    exact absurd hj (hm'k j)

/-- `W_σ(P)` at `g` from the values of `(A, B)` at the slot values `0` and `1`. -/
theorem eval_wronskianSub_two_point {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (σ : NonTop4) (g : NonTop4 → K) :
    eval g (wronskianSub P σ) =
      eval (update g σ 1) (topASub P) * eval (update g σ 0) (topBSub P) -
        eval (update g σ 0) (topASub P) * eval (update g σ 1) (topBSub P) := by
  have hAdeg : (topASub P).degreeOf σ ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) σ
  have hBdeg : (topBSub P).degreeOf σ ≤ 1 := degreeOf_restrictNonTop_le hMA σ
  have eA := eval_update_of_degreeOf_le_one hAdeg g
  have eB := eval_update_of_degreeOf_le_one hBdeg g
  have hAg : eval g (topASub P) =
      g σ * eval g (pderiv σ (topASub P)) + eval (update g σ 0) (topASub P) := by
    rw [← eA, update_eq_self]
  have hBg : eval g (topBSub P) =
      g σ * eval g (pderiv σ (topBSub P)) + eval (update g σ 0) (topBSub P) := by
    rw [← eB, update_eq_self]
  rw [wronskianSub, map_sub, map_mul, map_mul, eA 1, eB 1, hAg, hBg]
  ring

/-! ## 2. The engine -/

/-- **Degenerate lower `r` forces `A ≡ 0` on lower `0`.** -/
theorem rename_lower0_topA_eq_zero_of_lowerDeg [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (φ : InitialVertex 4 → InitialVertex 4) (r : Fin 5) (hr : r ≠ 0)
    (hdeg : ∀ a : InitialData 4 K, eval (a ∘ φ) (lowerA4 (polyFn P) r) = 0 ∧
      eval (a ∘ φ) (lowerB4 (polyFn P) r) = 0)
    (k : Fin 3 → Fin 5) (hk_inj : Injective k) (hk_r : ∀ j, k j ≠ r) (hk_0 : ∀ j, k j ≠ 0)
    (hcov : ∀ m : Fin 5, m ≠ 0 → m ≠ r → ∃ j, k j = m)
    (hA : ∀ j, rename φ (lowerA4 (polyFn P) (k j)) ≠ 0)
    (v : Fin 3 → InitialVertex 4)
    (hφ0 : Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4} ↦
      φ ⟨Fin.insertNth (0 : Fin 5) true u.1.1, u.2⟩))
    (hv_not_up : ∀ (j : Fin 3) (u : NonTop4)
      (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true u.1) < 4),
      φ ⟨Fin.insertNth (0 : Fin 5) true u.1, hw⟩ ≠ v j)
    (hv_tri : ∀ i j : Fin 3, i < j → ∀ u : NonTop4, φ (lowerInitSub (k i) u) ≠ v j)
    (s : Fin 3 → NonTop4)
    (hv_slot : ∀ (j : Fin 3) (u : NonTop4), φ (lowerInitSub (k j) u) = v j ↔ u = s j)
    (hW : ∀ j, rename (φ ∘ lowerInitSub (k j)) (wronskianSub P (s j)) ≠ 0)
    (v' : Fin 3 → InitialVertex 4)
    (hφr : Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth r true u.1) < 4} ↦
      φ ⟨Fin.insertNth r true u.1.1, u.2⟩))
    (hv'_not_up : ∀ (j : Fin 3) (u : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4),
      φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ v' j)
    (hv'_tri : ∀ i j : Fin 3, i < j → ∀ u : NonTop4, φ (lowerInitSub (k i) u) ≠ v' j)
    (s' : Fin 3 → NonTop4)
    (hv'_slot : ∀ (j : Fin 3) (u : NonTop4), φ (lowerInitSub (k j) u) = v' j ↔ u = s' j)
    (hW' : ∀ j, rename (φ ∘ lowerInitSub (k j)) (wronskianSub P (s' j)) ≠ 0) :
    rename φ (lowerA4 (polyFn P) 0) = 0 := by
  classical
  have hMA := h.multiAffine
  have hcov0 : ∀ m' : Fin 5, m' ≠ 0 → m' ≠ r → ∃ j, k j = m' := hcov
  have hcovr : ∀ m' : Fin 5, m' ≠ r → m' ≠ 0 → ∃ j, k j = m' := fun m' h1 h2 ↦ hcov m' h2 h1
  -- Step 1: upper `r` is degenerate on `φ`.
  have hstep1 (U : MvPolynomial (InitialVertex 4) K)
      (hU : U = upperA4 (polyFn P) r ∨ U = upperB4 (polyFn P) r) : rename φ U = 0 := by
    by_contra hU0
    refine false_of_sweep3_wronskian h φ 0 r k hk_inj hk_0 hcov0 v hφ0 hv_not_up hv_tri s hv_slot
      hA hW (rename φ U) hU0 ?_
    intro a haU hlow
    rw [eval_rename] at haU
    have hlowA : ∀ j : Fin 5, j ≠ r → j ≠ 0 → eval (a ∘ φ) (lowerA4 (polyFn P) j) ≠ 0 := by
      intro j hjr hj0
      obtain ⟨i, rfl⟩ := hcov j hj0 hjr
      exact hlow i
    set σ := upSlot 0 r
    set g := collapseUpperProf P φ a 0
    have e0 := c0_identity_collapse h φ (j₀ := r) (i := 0) hr a (hdeg a).1 (hdeg a).2 hlowA 0
    have e1 := c0_identity_collapse h φ (j₀ := r) (i := 0) hr a (hdeg a).1 (hdeg a).2 hlowA 1
    rw [eval_wronskianSub_two_point hMA σ g]
    set UA := eval (a ∘ φ) (upperA4 (polyFn P) r)
    set UB := eval (a ∘ φ) (upperB4 (polyFn P) r)
    rcases hU with rfl | rfl
    · refine (mul_eq_zero.mp (?_ : UA * _ = 0)).resolve_left haU
      linear_combination (eval (update g σ 1) (topASub P)) * e0 -
        (eval (update g σ 0) (topASub P)) * e1
    · refine (mul_eq_zero.mp (?_ : UB * _ = 0)).resolve_left haU
      linear_combination (eval (update g σ 1) (topBSub P)) * e0 -
        (eval (update g σ 0) (topBSub P)) * e1
  have hUA := hstep1 _ (Or.inl rfl)
  have hUB := hstep1 _ (Or.inr rfl)
  -- Step 2: the sweep of upper `r`.
  by_contra hA0
  refine false_of_sweep3_wronskian h φ r 0 k hk_inj hk_r hcovr v' hφr hv'_not_up hv'_tri s'
    hv'_slot hA hW' (rename φ (lowerA4 (polyFn P) 0)) hA0 ?_
  intro a ha0 hlow
  rw [eval_rename] at ha0
  have hall : ∀ j : Fin 5, j ≠ r → eval (a ∘ φ) (lowerA4 (polyFn P) j) ≠ 0 := by
    intro j hjr
    by_cases hj0 : j = 0
    · subst hj0; exact ha0
    · obtain ⟨i, rfl⟩ := hcov j hj0 hjr
      exact hlow i
  have hprod : (∏ j ∈ Finset.univ.erase r, eval (a ∘ φ) (lowerA4 (polyFn P) j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ hall j (Finset.mem_erase.mp hj).1
  have hEA := eval_upperA4_of_lowerA4_ne_zero hMA (a ∘ φ) r hall
  have hEB := eval_upperB4_of_lowerA4_ne_zero hMA (a ∘ φ) r hall
  dsimp only at hEA hEB
  have hzA : eval (a ∘ φ) (upperA4 (polyFn P) r) = 0 := by
    have := congrArg (MvPolynomial.eval a) hUA; rwa [eval_rename, map_zero] at this
  have hzB : eval (a ∘ φ) (upperB4 (polyFn P) r) = 0 := by
    have := congrArg (MvPolynomial.eval a) hUB; rwa [eval_rename, map_zero] at this
  rw [hzA] at hEA
  rw [hzB] at hEB
  have hfA : eval (collapseUpperProf P φ a r) (topASub P) = 0 :=
    (mul_eq_zero.mp hEA.symm).resolve_left hprod
  have hfB : eval (collapseUpperProf P φ a r) (topBSub P) = 0 :=
    (mul_eq_zero.mp hEB.symm).resolve_left hprod
  rw [wronskianSub, map_sub, map_mul, map_mul, hfA, hfB, mul_zero, zero_mul, sub_zero]

/-! ## 3. Placements and collapses -/

/-- `S₁` on lower `2`: `a₃, a₄ ↦ a₁`, `a₁₄, a₃₄ ↦ a₁₃`. -/
def zc2Collapse5 (w : InitialVertex 4) : InitialVertex 4 :=
  if w = w1Init 3 ∨ w = w1Init 4 then w1Init 1
  else if w = w2Init 1 4 (by decide) ∨ w = w2Init 3 4 (by decide) then w2Init 1 3 (by decide)
  else w

/-- `S₁` on lower `3`: `a₂, a₄ ↦ a₁`, `a₁₄, a₂₄ ↦ a₁₂`. -/
def zc3Collapse5 (w : InitialVertex 4) : InitialVertex 4 :=
  if w = w1Init 2 ∨ w = w1Init 4 then w1Init 1
  else if w = w2Init 1 4 (by decide) ∨ w = w2Init 2 4 (by decide) then w2Init 1 2 (by decide)
  else w

/-- `S₁` on lower `4`: `a₂, a₃ ↦ a₁`, `a₁₃, a₂₃ ↦ a₁₂`. -/
def zc4Collapse5 (w : InitialVertex 4) : InitialVertex 4 :=
  if w = w1Init 2 ∨ w = w1Init 3 then w1Init 1
  else if w = w2Init 1 3 (by decide) ∨ w = w2Init 2 3 (by decide) then w2Init 1 2 (by decide)
  else w

/-- `S₁^{(1)} = {u₀ = u₂ = u₃, w₀₂ = w₀₃ = w₂₃}`. -/
def s1c1 (u : NonTop4) : NonTop4 :=
  if u = w1Sub 2 ∨ u = w1Sub 3 then w1Sub 0
  else if u = w2Sub 0 3 (by decide) ∨ u = w2Sub 2 3 (by decide) then w2Sub 0 2 (by decide)
  else u

/-- `S₁^{(2)} = {u₀ = u₁ = u₃, w₀₁ = w₀₃ = w₁₃}`. -/
def s1c2 (u : NonTop4) : NonTop4 :=
  if u = w1Sub 1 ∨ u = w1Sub 3 then w1Sub 0
  else if u = w2Sub 0 3 (by decide) ∨ u = w2Sub 1 3 (by decide) then w2Sub 0 1 (by decide)
  else u

/-- `S₁^{(3)} = {u₀ = u₁ = u₂, w₀₁ = w₀₂ = w₁₂}`. -/
def s1c3 (u : NonTop4) : NonTop4 :=
  if u = w1Sub 1 ∨ u = w1Sub 2 then w1Sub 0
  else if u = w2Sub 0 2 (by decide) ∨ u = w2Sub 1 2 (by decide) then w2Sub 0 1 (by decide)
  else u

theorem eval_rename_eq_zero_of_fac {φ : InitialVertex 4 → InitialVertex 4} {k : Fin 5}
    {F : MvPolynomial NonTop4 K} {c : NonTop4 → NonTop4} {ι : NonTop4 → InitialVertex 4}
    (hfac : ∀ u, φ (lowerInitSub k u) = ι (c u)) (hF : rename c F = 0) :
    rename (φ ∘ lowerInitSub k) F = 0 := by
  have hf : φ ∘ lowerInitSub k = ι ∘ c := funext hfac
  rw [hf, ← rename_rename, hF, map_zero]

theorem lowerDeg_of_fac [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    {φ : InitialVertex 4 → InitialVertex 4} {k : Fin 5} {c : NonTop4 → NonTop4}
    {ι : NonTop4 → InitialVertex 4} (hfac : ∀ u, φ (lowerInitSub k u) = ι (c u))
    (hA : rename c (topASub P) = 0) (hB : rename c (topBSub P) = 0) (a : InitialData 4 K) :
    eval (a ∘ φ) (lowerA4 (polyFn P) k) = 0 ∧ eval (a ∘ φ) (lowerB4 (polyFn P) k) = 0 := by
  constructor
  · rw [← eval_rename, rename_lowerA4_eq hMA, eval_rename_eq_zero_of_fac hfac hA, map_zero]
  · rw [← eval_rename, lowerB4_eq_rename_topBSub hMA, rename_rename,
      eval_rename_eq_zero_of_fac hfac hB, map_zero]

theorem topA_eq_zero_of_lower_fac [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {φ : InitialVertex 4 → InitialVertex 4} {k : Fin 5}
    {c : NonTop4 → NonTop4} {ι : NonTop4 → InitialVertex 4}
    (hfac : ∀ u, φ (lowerInitSub k u) = ι (c u)) (hι : Injective ι)
    (h0 : rename φ (lowerA4 (polyFn P) k) = 0) : rename c (topASub P) = 0 := by
  by_contra hne
  exact lower_rename_ne_zero_of_fac hfac hι hne (by rw [← rename_lowerA4_eq hMA]; exact h0)

/-- `invertPoly` keeps `P ≡ 0` on a collapse. -/
theorem rename_topAB_invertPoly_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) {c : NonTop4 → NonTop4} (hA : rename c (topASub P) = 0)
    (hB : rename c (topBSub P) = 0) :
    rename c (topASub (invertPoly P)) = 0 ∧ rename c (topBSub (invertPoly P)) = 0 := by
  have hprod_ne : (∏ w : NonTop4, (X w : MvPolynomial NonTop4 K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun w _ ↦ X_ne_zero w
  have key (R : MvPolynomial NonTop4 K) (hR : rename c R = 0) (f : NonTop4 → K) :
      eval (fun w ↦ ((f ∘ c) w)⁻¹) R = 0 := by
    have := congrArg (MvPolynomial.eval (fun w ↦ (f w)⁻¹)) hR
    rwa [eval_rename, map_zero] at this
  constructor
  · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod_ne fun f hf ↦ ?_
    rw [map_prod, Finset.prod_ne_zero_iff] at hf
    have hfnz : ∀ w : NonTop4, (f ∘ c) w ≠ 0 := fun w ↦ by simpa using hf (c w) (Finset.mem_univ _)
    rw [eval_rename, (eval_topABSub_invertPoly hMA (f ∘ c) hfnz).1, key _ hB f, mul_zero]
  · refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod_ne fun f hf ↦ ?_
    rw [map_prod, Finset.prod_ne_zero_iff] at hf
    have hfnz : ∀ w : NonTop4, (f ∘ c) w ≠ 0 := fun w ↦ by simpa using hf (c w) (Finset.mem_univ _)
    rw [eval_rename, (eval_topABSub_invertPoly hMA (f ∘ c) hfnz).2, key _ hA f, mul_zero]

/-! ## 4. `P ≡ 0` on `S₁` propagates to `S₁^{(1)}, S₁^{(2)}, S₁^{(3)}` -/

theorem h12_topASub_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) : rename h12Collapse (topASub P) ≠ 0 := fun h0 ↦
  h12Alive_y0 h (rename_wronskianSub_eq_zero_of_topA h.multiAffine (by decide) h0)

theorem h13_topASub_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) : rename h13Collapse (topASub P) ≠ 0 := fun h0 ↦
  h13Alive_y0 h (rename_wronskianSub_eq_zero_of_topA h.multiAffine (by decide) h0)

theorem h23_topASub_ne_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) : rename pairCollapse23 (topASub P) ≠ 0 :=
  pair_topASub_ne_zero_of_pairAlive h.multiAffine (by decide) (pairAlive_y0 h)

/-- Lower `k` of a placement on a pair locus `c` (`c` one of `H₂₃`, `H₁₃`, `H₁₂`). -/
theorem lower_pair_ne [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    {φ : InitialVertex 4 → InitialVertex 4} {k : Fin 5} {c : NonTop4 → NonTop4}
    (hfac : ∀ u, φ (lowerInitSub k u) = collEmb φ c k (c u)) (hι : Injective (collEmb φ c k))
    (hAc : rename c (topASub P) ≠ 0) : rename φ (lowerA4 (polyFn P) k) ≠ 0 := by
  rw [rename_lowerA4_eq hMA]
  exact lower_rename_ne_zero_of_fac hfac hι hAc

/-! ### Placement `zc2` -/

theorem zc2_fac2 : ∀ u : NonTop4,
    zc2Collapse5 (lowerInitSub 2 u) = collEmb zc2Collapse5 s1Collapse4 2 (s1Collapse4 u) := by
  decide
theorem zc2_fac0 : ∀ u : NonTop4,
    zc2Collapse5 (lowerInitSub 0 u) = collEmb zc2Collapse5 s1c1 0 (s1c1 u) := by decide
theorem zc2_inj0 : Injective (collEmb zc2Collapse5 s1c1 0) := by decide
theorem zc2_fac1 : ∀ u : NonTop4, zc2Collapse5 (lowerInitSub 1 u) =
    collEmb zc2Collapse5 pairCollapse23 1 (pairCollapse23 u) := by decide
theorem zc2_inj1 : Injective (collEmb zc2Collapse5 pairCollapse23 1) := by decide
theorem zc2_fac3 : ∀ u : NonTop4, zc2Collapse5 (lowerInitSub 3 u) =
    collEmb zc2Collapse5 h13Collapse 3 (h13Collapse u) := by decide
theorem zc2_inj3 : Injective (collEmb zc2Collapse5 h13Collapse 3) := by decide
theorem zc2_fac4 : ∀ u : NonTop4, zc2Collapse5 (lowerInitSub 4 u) =
    collEmb zc2Collapse5 h13Collapse 4 (h13Collapse u) := by decide
theorem zc2_inj4 : Injective (collEmb zc2Collapse5 h13Collapse 4) := by decide

theorem s1c1_zero_of_s1Zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hA : rename s1Collapse4 (topASub P) = 0) (hB : rename s1Collapse4 (topBSub P) = 0) :
    rename s1c1 (topASub P) = 0 := by
  have hMA := h.multiAffine
  have hAk : ∀ j : Fin 3, rename zc2Collapse5 (lowerA4 (polyFn P) ((![1, 3, 4] : Fin 3 → Fin 5) j))
      ≠ 0 := by
    intro j; fin_cases j
    · exact lower_pair_ne hMA zc2_fac1 zc2_inj1 (h23_topASub_ne_zero h)
    · exact lower_pair_ne hMA zc2_fac3 zc2_inj3 (h13_topASub_ne_zero h)
    · exact lower_pair_ne hMA zc2_fac4 zc2_inj4 (h13_topASub_ne_zero h)
  refine topA_eq_zero_of_lower_fac hMA zc2_fac0 zc2_inj0
    (rename_lower0_topA_eq_zero_of_lowerDeg h zc2Collapse5 2 (by decide)
      (lowerDeg_of_fac hMA zc2_fac2 hA hB) ![1, 3, 4] (by decide) (by decide) (by decide)
      (by decide) hAk
      ![edgeY5 0 1 (by decide), edgeY5 0 3 (by decide), edgeY5 0 4 (by decide)]
      (by decide) (by decide) (by decide) ![w3Sub 0, w3Sub 0, w3Sub 0] (by decide) ?_
      ![edgeY5 2 1 (by decide), edgeY5 2 3 (by decide), edgeY5 2 4 (by decide)]
      (by decide) (by decide) (by decide) ![w3Sub 1, w3Sub 2, w3Sub 2] (by decide) ?_)
  · intro j; fin_cases j
    · exact lower_rename_ne_zero_of_fac zc2_fac1 zc2_inj1 (pairAlive_y0 h)
    · exact lower_rename_ne_zero_of_fac zc2_fac3 zc2_inj3 (h13Alive_y0 h)
    · exact lower_rename_ne_zero_of_fac zc2_fac4 zc2_inj4 (h13Alive_y0 h)
  · intro j; fin_cases j
    · exact lower_rename_ne_zero_of_fac zc2_fac1 zc2_inj1 (pairAlive_y1 h)
    · exact lower_rename_ne_zero_of_fac zc2_fac3 zc2_inj3 (h13Alive_y2 h)
    · exact lower_rename_ne_zero_of_fac zc2_fac4 zc2_inj4 (h13Alive_y2 h)

/-! ### Placement `zc3` -/

theorem zc3_fac3 : ∀ u : NonTop4,
    zc3Collapse5 (lowerInitSub 3 u) = collEmb zc3Collapse5 s1Collapse4 3 (s1Collapse4 u) := by
  decide
theorem zc3_fac0 : ∀ u : NonTop4,
    zc3Collapse5 (lowerInitSub 0 u) = collEmb zc3Collapse5 s1c2 0 (s1c2 u) := by decide
theorem zc3_inj0 : Injective (collEmb zc3Collapse5 s1c2 0) := by decide
theorem zc3_fac1 : ∀ u : NonTop4, zc3Collapse5 (lowerInitSub 1 u) =
    collEmb zc3Collapse5 h13Collapse 1 (h13Collapse u) := by decide
theorem zc3_inj1 : Injective (collEmb zc3Collapse5 h13Collapse 1) := by decide
theorem zc3_fac2 : ∀ u : NonTop4, zc3Collapse5 (lowerInitSub 2 u) =
    collEmb zc3Collapse5 h13Collapse 2 (h13Collapse u) := by decide
theorem zc3_inj2 : Injective (collEmb zc3Collapse5 h13Collapse 2) := by decide
theorem zc3_fac4 : ∀ u : NonTop4, zc3Collapse5 (lowerInitSub 4 u) =
    collEmb zc3Collapse5 h12Collapse 4 (h12Collapse u) := by decide
theorem zc3_inj4 : Injective (collEmb zc3Collapse5 h12Collapse 4) := by decide

theorem s1c2_zero_of_s1Zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hA : rename s1Collapse4 (topASub P) = 0) (hB : rename s1Collapse4 (topBSub P) = 0) :
    rename s1c2 (topASub P) = 0 := by
  have hMA := h.multiAffine
  have hAk : ∀ j : Fin 3, rename zc3Collapse5 (lowerA4 (polyFn P) ((![1, 2, 4] : Fin 3 → Fin 5) j))
      ≠ 0 := by
    intro j; fin_cases j
    · exact lower_pair_ne hMA zc3_fac1 zc3_inj1 (h13_topASub_ne_zero h)
    · exact lower_pair_ne hMA zc3_fac2 zc3_inj2 (h13_topASub_ne_zero h)
    · exact lower_pair_ne hMA zc3_fac4 zc3_inj4 (h12_topASub_ne_zero h)
  refine topA_eq_zero_of_lower_fac hMA zc3_fac0 zc3_inj0
    (rename_lower0_topA_eq_zero_of_lowerDeg h zc3Collapse5 3 (by decide)
      (lowerDeg_of_fac hMA zc3_fac3 hA hB) ![1, 2, 4] (by decide) (by decide) (by decide)
      (by decide) hAk
      ![edgeY5 0 1 (by decide), edgeY5 0 2 (by decide), edgeY5 0 4 (by decide)]
      (by decide) (by decide) (by decide) ![w3Sub 0, w3Sub 0, w3Sub 0] (by decide) ?_
      ![edgeY5 3 1 (by decide), edgeY5 3 2 (by decide), edgeY5 3 4 (by decide)]
      (by decide) (by decide) (by decide) ![w3Sub 2, w3Sub 2, w3Sub 3] (by decide) ?_)
  · intro j; fin_cases j
    · exact lower_rename_ne_zero_of_fac zc3_fac1 zc3_inj1 (h13Alive_y0 h)
    · exact lower_rename_ne_zero_of_fac zc3_fac2 zc3_inj2 (h13Alive_y0 h)
    · exact lower_rename_ne_zero_of_fac zc3_fac4 zc3_inj4 (h12Alive_y0 h)
  · intro j; fin_cases j
    · exact lower_rename_ne_zero_of_fac zc3_fac1 zc3_inj1 (h13Alive_y2 h)
    · exact lower_rename_ne_zero_of_fac zc3_fac2 zc3_inj2 (h13Alive_y2 h)
    · exact lower_rename_ne_zero_of_fac zc3_fac4 zc3_inj4 (h12Alive_y3 h)

/-! ### Placement `zc4` -/

theorem zc4_fac4 : ∀ u : NonTop4,
    zc4Collapse5 (lowerInitSub 4 u) = collEmb zc4Collapse5 s1Collapse4 4 (s1Collapse4 u) := by
  decide
theorem zc4_fac0 : ∀ u : NonTop4,
    zc4Collapse5 (lowerInitSub 0 u) = collEmb zc4Collapse5 s1c3 0 (s1c3 u) := by decide
theorem zc4_inj0 : Injective (collEmb zc4Collapse5 s1c3 0) := by decide
theorem zc4_fac : ∀ k : Fin 5, (k = 1 ∨ k = 2 ∨ k = 3) → ∀ u : NonTop4,
    zc4Collapse5 (lowerInitSub k u) = collEmb zc4Collapse5 h12Collapse k (h12Collapse u) := by
  decide
theorem zc4_inj : ∀ k : Fin 5, (k = 1 ∨ k = 2 ∨ k = 3) →
    Injective (collEmb zc4Collapse5 h12Collapse k) := by decide

theorem s1c3_zero_of_s1Zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hA : rename s1Collapse4 (topASub P) = 0) (hB : rename s1Collapse4 (topBSub P) = 0) :
    rename s1c3 (topASub P) = 0 := by
  have hMA := h.multiAffine
  have hk : ∀ j : Fin 3, ((![1, 2, 3] : Fin 3 → Fin 5) j = 1 ∨ (![1, 2, 3] : Fin 3 → Fin 5) j = 2 ∨
      (![1, 2, 3] : Fin 3 → Fin 5) j = 3) := by decide
  refine topA_eq_zero_of_lower_fac hMA zc4_fac0 zc4_inj0
    (rename_lower0_topA_eq_zero_of_lowerDeg h zc4Collapse5 4 (by decide)
      (lowerDeg_of_fac hMA zc4_fac4 hA hB) ![1, 2, 3] (by decide) (by decide) (by decide)
      (by decide) (fun j ↦ lower_pair_ne hMA (zc4_fac _ (hk j)) (zc4_inj _ (hk j))
        (h12_topASub_ne_zero h))
      ![edgeY5 0 1 (by decide), edgeY5 0 2 (by decide), edgeY5 0 3 (by decide)]
      (by decide) (by decide) (by decide) ![w3Sub 0, w3Sub 0, w3Sub 0] (by decide)
      (fun j ↦ lower_rename_ne_zero_of_fac (zc4_fac _ (hk j)) (zc4_inj _ (hk j)) (by
        fin_cases j <;> exact h12Alive_y0 h))
      ![edgeY5 4 1 (by decide), edgeY5 4 2 (by decide), edgeY5 4 3 (by decide)]
      (by decide) (by decide) (by decide) ![w3Sub 3, w3Sub 3, w3Sub 3] (by decide)
      (fun j ↦ lower_rename_ne_zero_of_fac (zc4_fac _ (hk j)) (zc4_inj _ (hk j)) (by
        fin_cases j <;> exact h12Alive_y3 h)))

/-! ## 5. Class (Z) is empty -/

/-- `P ≡ 0` on `S₁` gives `P ≡ 0` on `S₁^{(1)}`, `S₁^{(2)}`, `S₁^{(3)}`. -/
theorem s1iZero_of_s1Zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hA : rename s1Collapse4 (topASub P) = 0) (hB : rename s1Collapse4 (topBSub P) = 0) :
    (rename s1c1 (topASub P) = 0 ∧ rename s1c1 (topBSub P) = 0) ∧
      (rename s1c2 (topASub P) = 0 ∧ rename s1c2 (topBSub P) = 0) ∧
      (rename s1c3 (topASub P) = 0 ∧ rename s1c3 (topBSub P) = 0) := by
  have hMA := h.multiAffine
  have hQ := allDegCandidate_invertPoly h
  obtain ⟨hQA, hQB⟩ := rename_topAB_invertPoly_eq_zero hMA hA hB
  have hBof {c : NonTop4 → NonTop4} (hc : rename c (topASub (invertPoly P)) = 0) :
      rename c (topBSub P) = 0 := by
    by_contra hne; exact rename_topASub_invertPoly_ne hMA hne hc
  exact ⟨⟨s1c1_zero_of_s1Zero h hA hB, hBof (s1c1_zero_of_s1Zero hQ hQA hQB)⟩,
    ⟨s1c2_zero_of_s1Zero h hA hB, hBof (s1c2_zero_of_s1Zero hQ hQA hQB)⟩,
    ⟨s1c3_zero_of_s1Zero h hA hB, hBof (s1c3_zero_of_s1Zero hQ hQA hQB)⟩⟩

/-- A profile of `D` with a block pattern of weight-2 entries factors through the collapse of the
block. -/
theorem w1DiagProfile_comp {c : NonTop4 → NonTop4} (T : Fin 6 → Bool)
    (hc : (∀ v : NonTop4, Cube.weight (c v).1 = Cube.weight v.1) ∧
      (∀ v : NonTop4, Cube.weight v.1 ≠ 0 → Cube.weight v.1 ≠ 1 → Cube.weight v.1 ≠ 2 → c v = v) ∧
      (∀ v : NonTop4, Cube.weight v.1 = 2 →
        c v = v ∨ (T (lagW2Idx v.1) = true ∧ T (lagW2Idx (c v).1) = true)))
    (x₀ x₁ t : K) (w : Fin 6 → K) (hw : ∀ i, T i = true → w i = t) (y : Fin 4 → K) :
    w1DiagProfile x₀ x₁ w y ∘ c = w1DiagProfile x₀ x₁ w y := by
  funext v
  have h1 := hc.1 v
  have h3 := hc.2.1 v
  have h2 := hc.2.2 v
  simp only [comp_apply]
  unfold w1DiagProfile
  rw [h1]
  by_cases e0 : Cube.weight v.1 = 0
  · simp [e0]
  by_cases e1 : Cube.weight v.1 = 1
  · simp [e1]
  by_cases e2 : Cube.weight v.1 = 2
  · rcases h2 e2 with he | ⟨hv, hcv⟩
    · rw [he]
    · simp only [e0, e1, e2, ↓reduceIte]
      rw [hw _ hv, hw _ hcv]
  · rw [h3 e0 e1 e2]

theorem block_zero {P : MvPolynomial (Vertex 4) K} {c : NonTop4 → NonTop4} (T : Fin 6 → Bool)
    (hc : (∀ v : NonTop4, Cube.weight (c v).1 = Cube.weight v.1) ∧
      (∀ v : NonTop4, Cube.weight v.1 ≠ 0 → Cube.weight v.1 ≠ 1 → Cube.weight v.1 ≠ 2 → c v = v) ∧
      (∀ v : NonTop4, Cube.weight v.1 = 2 →
        c v = v ∨ (T (lagW2Idx v.1) = true ∧ T (lagW2Idx (c v).1) = true)))
    (hA : rename c (topASub P) = 0) (hB : rename c (topBSub P) = 0)
    (x₀ x₁ t : K) (w : Fin 6 → K) (hw : ∀ i, T i = true → w i = t) (y : Fin 4 → K) :
    eval (w1DiagProfile x₀ x₁ w y) (topASub P) = 0 ∧
      eval (w1DiagProfile x₀ x₁ w y) (topBSub P) = 0 := by
  rw [← w1DiagProfile_comp T hc x₀ x₁ t w hw y, ← eval_rename, ← eval_rename, hA, hB]
  simp

theorem spec_s1c0 : (∀ v : NonTop4, Cube.weight (s1Collapse4 v).1 = Cube.weight v.1) ∧
    (∀ v : NonTop4, Cube.weight v.1 ≠ 0 → Cube.weight v.1 ≠ 1 → Cube.weight v.1 ≠ 2 → s1Collapse4 v = v) ∧
    (∀ v : NonTop4, Cube.weight v.1 = 2 → s1Collapse4 v = v ∨
      ((fun i : Fin 6 ↦ decide (i = 0 ∨ i = 1 ∨ i = 2)) (lagW2Idx v.1) = true ∧
        (fun i : Fin 6 ↦ decide (i = 0 ∨ i = 1 ∨ i = 2)) (lagW2Idx (s1Collapse4 v).1) = true)) :=
  ⟨by decide, by decide, by decide⟩

theorem spec_s1c1 : (∀ v : NonTop4, Cube.weight (s1c1 v).1 = Cube.weight v.1) ∧
    (∀ v : NonTop4, Cube.weight v.1 ≠ 0 → Cube.weight v.1 ≠ 1 → Cube.weight v.1 ≠ 2 → s1c1 v = v) ∧
    (∀ v : NonTop4, Cube.weight v.1 = 2 → s1c1 v = v ∨
      ((fun i : Fin 6 ↦ decide (i = 0 ∨ i = 3 ∨ i = 4)) (lagW2Idx v.1) = true ∧
        (fun i : Fin 6 ↦ decide (i = 0 ∨ i = 3 ∨ i = 4)) (lagW2Idx (s1c1 v).1) = true)) :=
  ⟨by decide, by decide, by decide⟩

theorem spec_s1c2 : (∀ v : NonTop4, Cube.weight (s1c2 v).1 = Cube.weight v.1) ∧
    (∀ v : NonTop4, Cube.weight v.1 ≠ 0 → Cube.weight v.1 ≠ 1 → Cube.weight v.1 ≠ 2 → s1c2 v = v) ∧
    (∀ v : NonTop4, Cube.weight v.1 = 2 → s1c2 v = v ∨
      ((fun i : Fin 6 ↦ decide (i = 1 ∨ i = 3 ∨ i = 5)) (lagW2Idx v.1) = true ∧
        (fun i : Fin 6 ↦ decide (i = 1 ∨ i = 3 ∨ i = 5)) (lagW2Idx (s1c2 v).1) = true)) :=
  ⟨by decide, by decide, by decide⟩

theorem spec_s1c3 : (∀ v : NonTop4, Cube.weight (s1c3 v).1 = Cube.weight v.1) ∧
    (∀ v : NonTop4, Cube.weight v.1 ≠ 0 → Cube.weight v.1 ≠ 1 → Cube.weight v.1 ≠ 2 → s1c3 v = v) ∧
    (∀ v : NonTop4, Cube.weight v.1 = 2 → s1c3 v = v ∨
      ((fun i : Fin 6 ↦ decide (i = 2 ∨ i = 4 ∨ i = 5)) (lagW2Idx v.1) = true ∧
        (fun i : Fin 6 ↦ decide (i = 2 ∨ i = 4 ∨ i = 5)) (lagW2Idx (s1c3 v).1) = true)) :=
  ⟨by decide, by decide, by decide⟩

/-- **Class (Z) is empty (kernel-checked).** No `AllDegCandidate` vanishes identically on `S₁`. -/
theorem not_s1Zero [Infinite K] {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (hA : rename s1Collapse4 (topASub P) = 0) (hB : rename s1Collapse4 (topBSub P) = 0) : False := by
  obtain ⟨⟨h1A, h1B⟩, ⟨h2A, h2B⟩, ⟨h3A, h3B⟩⟩ := s1iZero_of_s1Zero h hA hB
  refine leafAlpha_false h ⟨?_, ?_, ?_, ?_⟩ (gapRegimeI1 P h)
  · intro x₀ x₁ t w3 w4 w5 y
    exact block_zero (fun i : Fin 6 ↦ decide (i = 0 ∨ i = 1 ∨ i = 2)) spec_s1c0 hA hB x₀ x₁ t _ (by intro i hi; fin_cases i <;> first | rfl | exact absurd hi (by decide)) y
  · intro x₀ x₁ t w1 w2 w5 y
    exact block_zero (fun i : Fin 6 ↦ decide (i = 0 ∨ i = 3 ∨ i = 4)) spec_s1c1 h1A h1B x₀ x₁ t _ (by intro i hi; fin_cases i <;> first | rfl | exact absurd hi (by decide)) y
  · intro x₀ x₁ t w0 w2 w4 y
    exact block_zero (fun i : Fin 6 ↦ decide (i = 1 ∨ i = 3 ∨ i = 5)) spec_s1c2 h2A h2B x₀ x₁ t _ (by intro i hi; fin_cases i <;> first | rfl | exact absurd hi (by decide)) y
  · intro x₀ x₁ t w0 w1 w3 y
    exact block_zero (fun i : Fin 6 ↦ decide (i = 2 ∨ i = 4 ∨ i = 5)) spec_s1c3 h3A h3B x₀ x₁ t _ (by intro i hi; fin_cases i <;> first | rfl | exact absurd hi (by decide)) y

end LeafBetaZ

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
