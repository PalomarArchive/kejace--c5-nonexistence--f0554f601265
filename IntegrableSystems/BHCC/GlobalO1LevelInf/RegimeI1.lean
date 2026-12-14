module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafGammaAndI1
public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafAlphaClosure

/-!
# Pure-Kernel Analysis of Regime `I₁` (`P|_{W₁ = x₁⁴} = 0`, All Degrees `d ≤ 16`)

This module proves the **Unconditional `I₁` Weight-2 Block Wronskian Collapse** over ANY infinite
field `K`:

1. **`complementPoly_vanish_SW3All_of_vanish_W1All`:**
   If a multiaffine polynomial `P` vanishes identically on `{W₁ = x₁⁴}` (i.e., `P ∈ I₁`), then its
   corner reversal `Q = complementPoly P` vanishes identically on `S_{W₃_all}` (`collapseSW3All`).
2. **`wronskian_SW2Block_of_vanish_SW3All`:**
   For EVERY `AllDegCandidate Q` vanishing on `S_{W₃_all}`, EVERY `j₀ ≠ i` in `Fin 5`:
   whenever `(upperA4 Q j₀, upperB4 Q j₀)` does not vanish identically on `Σ_{j₀}(S_{W₃_all})`,
   `wronskianSub Q ⟨lagW3 (dIdx i j₀), _⟩` vanishes identically on the 3-of-6 weight-2 block
   `collapseSW2Block (dIdx i j₀)`!
3. **`I1_complement_w2Diag_proportional`:**
   Consequently, for EVERY `AllDegCandidate P` in `I₁` whose `Q = complementPoly P` satisfies
   nonvanishing of `upper 0` and `upper 1` on `Σ_0(S_{W₃_all})` and `Σ_1(S_{W₃_all})`, ALL FOUR
   weight-3 Wronskians of `Q` vanish identically on `{W₂ = x₂⁶}`, hence `(topASub Q, topBSub Q)`
   are identically proportional in `y = (y₀, y₁, y₂, y₃)` on `{W₂ = x₂⁶}`!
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

section RegimeI1

variable {K : Type*} [Field K]

/-- Weight-2 constant profile `(x₀, u, x₂⁶, y) : NonTop4 → K`. -/
def w2DiagProfile (x₀ : K) (u : Fin 4 → K) (x₂ : K) (y : Fin 4 → K) (v : NonTop4) : K :=
  if Cube.weight v.1 = 0 then x₀
  else if Cube.weight v.1 = 1 then u (lagW3Idx (vertexComplement v.1))
  else if Cube.weight v.1 = 2 then x₂
  else y (lagW3Idx v.1)

private theorem weight_vertexComplement (v : Vertex 4) :
    Cube.weight (vertexComplement v) = 4 - Cube.weight v := by
  revert v; decide

private theorem eval_complementPoly_eq (P : MvPolynomial (Vertex 4) K) (x : Vertex 4 → K) :
    eval x (complementPoly P) = eval (x ∘ vertexComplement) P := by
  simp [complementPoly, eval_rename]

/-- **Duality `I₁ ↔ S_{W₃_all}` (`complementPoly_vanish_SW3All_of_vanish_W1All`):**
If `P` is multiaffine and vanishes identically on `{W₁ = x₁⁴}`, then BOTH `topASub (complementPoly P)`
and `topBSub (complementPoly P)` vanish identically on `S_{W₃_all}` (`collapseSW3All`)! -/
theorem complementPoly_vanish_SW3All_of_vanish_W1All {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P)
    (hI1 : ∀ x : Vertex 4 → K,
      (∀ v : Vertex 4, Cube.weight v = 1 → x v = x ![true, false, false, false]) →
      eval x P = 0) :
    (∀ y : Vertex 4 → K, eval (fun v : NonTop4 ↦ y (collapseSW3All v)) (topASub (complementPoly P)) = 0) ∧
    (∀ y : Vertex 4 → K, eval (fun v : NonTop4 ↦ y (collapseSW3All v)) (topBSub (complementPoly P)) = 0) := by
  have hQ_van (y : Vertex 4 → K) (z : K) :
      eval (extTop4 (fun v : NonTop4 ↦ y (collapseSW3All v)) z) (complementPoly P) = 0 := by
    rw [eval_complementPoly_eq]
    refine hI1 _ fun v hv1 ↦ ?_
    have hwc3 : Cube.weight (vertexComplement v) = 3 := by
      rw [weight_vertexComplement, hv1]
    have hwc_ne : vertexComplement v ≠ top4V := fun h4 ↦ by
      have : Cube.weight (vertexComplement v) = 4 := by rw [h4]; decide
      omega
    have hv0_c3 : Cube.weight (vertexComplement ![true, false, false, false]) = 3 := by decide
    have hv0_ne : vertexComplement ![true, false, false, false] ≠ top4V := by decide
    simp only [Function.comp_apply, extTop4, hwc_ne, hv0_ne, ↓reduceDIte, collapseSW3All, hwc3, hv0_c3,
      ↓reduceIte]
  have hQMA : IsMultiAffine (complementPoly P) := isMultiAffine_complementPoly hMA
  constructor
  · intro y
    have h1 := hQ_van y 1
    have h0 := hQ_van y 0
    have hlin := eval_update_of_degreeOf_le_one (hQMA top4V)
      (extTop4 (fun v : NonTop4 ↦ y (collapseSW3All v)) 0) 1
    have he1 : update (extTop4 (fun v : NonTop4 ↦ y (collapseSW3All v)) 0) top4V 1 =
        extTop4 (fun v : NonTop4 ↦ y (collapseSW3All v)) 1 := by
      funext v; by_cases hv : v = top4V <;> simp [hv, extTop4]
    have he0 : update (extTop4 (fun v : NonTop4 ↦ y (collapseSW3All v)) 0) top4V 0 =
        extTop4 (fun v : NonTop4 ↦ y (collapseSW3All v)) 0 := by
      funext v; by_cases hv : v = top4V <;> simp [hv, extTop4]
    rw [he1, he0, h1, h0] at hlin
    rw [topASub, eval_restrictNonTop]
    linear_combination -hlin
  · intro y
    rw [topBSub, eval_restrictNonTop]
    exact hQ_van y 0

/-- The 5-cube coordinate collapse `φSW3 j₀ : InitialVertex 4 → InitialVertex 4` enforcing
`lower j₀ ∈ S_{W₃_all}`. -/
def φSW3 (j₀ : Fin 5) (w : InitialVertex 4) : InitialVertex 4 :=
  if Cube.weight w.1 = 3 ∧ w.1 j₀ = false then lowerInitSub j₀ ⟨lagW3 0, lagW3_ne_top4V 0⟩
  else w

private theorem φSW3_low (j₀ : Fin 5) (a : InitialData 4 K) :
    ∃ y : Vertex 4 → K, ∀ v : NonTop4, lower4 (a ∘ φSW3 j₀) j₀ v.1 = y (collapseSW3All v) := by
  refine ⟨fun u ↦ if hu : Cube.weight u < 4 then a (lowerInitSub j₀ ⟨u, fun h4 ↦ by
      have : Cube.weight u = 4 := by rw [h4]; decide
      omega⟩) else 0, fun v ↦ ?_⟩
  have hlt := lower4_of_ne_top j₀ v.2
  simp only [lower4, ext0, hlt, dite_true, Function.comp_apply, φSW3, collapseSW3All]
  have hw_eq : Cube.weight (Fin.insertNth j₀ false v.1) = Cube.weight v.1 := by
    simp [Cube.CountingCompletion.weight_insertNth]
  have hbit : Fin.insertNth (α := fun _ ↦ Bool) j₀ false v.1 j₀ = false := by simp
  by_cases hw3 : Cube.weight v.1 = 3
  · have hlt3 : Cube.weight (lagW3 0) < 4 := by rw [weight_lagW3]; omega
    simp only [hw_eq, hw3, hbit, and_self, ↓reduceIte, hlt3, dite_true]
  · have hv_lt : Cube.weight v.1 < 4 := by
      have := Cube.CountingCompletion.weight_le v.1
      have h4 : Cube.weight v.1 ≠ 4 := fun h ↦ v.2 ((weight_eq_four_iff v.1).mp h)
      omega
    simp only [hw_eq, hw3, false_and, ↓reduceIte, hv_lt, dite_true, lowerInitSub, lowerInit]

private theorem φSW3_lower_injective {j₀ j : Fin 5} (hjj₀ : j ≠ j₀) :
    Function.Injective (φSW3 j₀ ∘ lowerInitSub j) := by
  revert j₀ j hjj₀; decide

private theorem φSW3_eq_edgeY5_other_iff {j₀ i j : Fin 5} (hij₀ : i ≠ j₀) (hjj₀ : j ≠ j₀) (hji : j ≠ i)
    (w : InitialVertex 4) :
    φSW3 j₀ w = edgeY5 j i hji ↔ w = edgeY5 j i hji := by
  revert j₀ i j hij₀ hjj₀ hji w; decide

private theorem φSW3_upper_eq_iff_collapseSW2Block {j₀ i : Fin 5} (hij₀ : i ≠ j₀)
    (u v : NonTop4)
    (hu : Cube.weight (Fin.insertNth i true u.1) < 4)
    (hv : Cube.weight (Fin.insertNth i true v.1) < 4) :
    φSW3 j₀ ⟨Fin.insertNth i true u.1, hu⟩ = φSW3 j₀ ⟨Fin.insertNth i true v.1, hv⟩ ↔
      collapseSW2Block (dIdx i j₀) u = collapseSW2Block (dIdx i j₀) v := by
  revert j₀ i hij₀ u v hu hv; decide

private theorem collapseSW2Block_lagW3 (m k : Fin 4) :
    collapseSW2Block m ⟨lagW3 k, lagW3_ne_top4V k⟩ = lagW3 k := by
  revert m k; decide

private theorem dIdx_succAbove_I1 (i : Fin 5) (k : Fin 4) : dIdx i (i.succAbove k) = k := by
  revert i k; decide

private theorem missCoord_insertNth_true_lagW3_I1 (i : Fin 5) (k : Fin 4) :
    missCoord (Fin.insertNth i true (lagW3 k)) = i.succAbove k := by
  revert i k; decide

private theorem lagW3Idx_lagW3_I1 (k : Fin 4) : lagW3Idx (lagW3 k) = k := by
  revert k; decide

private theorem edgeY5_succAbove_ne_I1 (i : Fin 5) (k₁ k₂ : Fin 4) (h : k₁ ≠ k₂) :
    edgeY5 (i.succAbove k₁) i (Fin.succAbove_ne i k₁) ≠
    edgeY5 (i.succAbove k₂) i (Fin.succAbove_ne i k₂) := by
  revert i k₁ k₂ h; decide

private theorem notMem_vars_wronskianSub_I1 [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (w0 : NonTop4) :
    w0 ∉ (wronskianSub Q w0).vars := by
  have hA1 : (topASub Q).degreeOf w0 ≤ 1 :=
    degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u Q).trans (hMA u)) w0
  have hB1 : (topBSub Q).degreeOf w0 ≤ 1 := degreeOf_restrictNonTop_le hMA w0
  have hW_eq : wronskianSub Q w0 =
      pderiv w0 (topASub Q) * evalZeroVar w0 (topBSub Q) -
      evalZeroVar w0 (topASub Q) * pderiv w0 (topBSub Q) := by
    rw [wronskianSub]
    have hA_eq := eq_X_mul_pderiv_add_evalZeroVar hA1
    have hB_eq := eq_X_mul_pderiv_add_evalZeroVar hB1
    conv_lhs => arg 1; arg 2; rw [hB_eq]
    conv_lhs => arg 2; arg 1; rw [hA_eq]
    ring
  rw [hW_eq]
  intro hmem
  rcases Finset.mem_union.mp (vars_sub_subset _ hmem) with h1 | h2
  · rcases Finset.mem_union.mp (vars_mul _ _ h1) with ha | hb
    · exact notMem_vars_pderiv_of_degreeOf_le_one hA1 ha
    · exact notMem_vars_evalZeroVar w0 _ hb
  · rcases Finset.mem_union.mp (vars_mul _ _ h2) with ha | hb
    · exact notMem_vars_evalZeroVar w0 _ ha
    · exact notMem_vars_pderiv_of_degreeOf_le_one hB1 hb

/-- Enumerating the 3 indices of `Fin 4` distinct from `m0 : Fin 4` via `m0.succAbove`! -/
private def other3 (m0 : Fin 4) (r : Fin 3) : Fin 4 := m0.succAbove r

private theorem other3_ne (m0 : Fin 4) (r : Fin 3) : other3 m0 r ≠ m0 := Fin.succAbove_ne m0 r

private theorem other3_inj (m0 : Fin 4) : Function.Injective (other3 m0) := Fin.succAbove_right_injective

private theorem other3_surj (m0 k : Fin 4) (hk : k ≠ m0) : ∃ r : Fin 3, other3 m0 r = k := by
  revert m0 k hk; decide

private theorem lower4_if3_eq_update
    (f : InitialData 4 K) (j : Fin 5)
    (e1 e2 e3 : InitialVertex 4) (t1 t2 t3 : K) (r : Fin 3)
    (he12 : e1 ≠ e2) (he13 : e1 ≠ e3) (he23 : e2 ≠ e3)
    (hne : ∀ r' : Fin 3, r' ≠ r → ∀ v : NonTop4,
      lowerInitSub j v ≠ (![e1, e2, e3] : Fin 3 → InitialVertex 4) r') :
    (fun v : NonTop4 ↦ lower4 (fun w ↦
        if w = e1 then t1 else if w = e2 then t2 else if w = e3 then t3 else f w) j v.1) =
      fun v : NonTop4 ↦ lower4 (update f ((![e1, e2, e3] : Fin 3 → InitialVertex 4) r)
        ((![t1, t2, t3] : Fin 3 → K) r)) j v.1 := by
  funext v
  have hlt := lower4_of_ne_top j v.2
  simp only [lower4, ext0, hlt, dite_true]
  change (if lowerInitSub j v = e1 then t1
      else if lowerInitSub j v = e2 then t2
      else if lowerInitSub j v = e3 then t3
      else f (lowerInitSub j v)) =
    update f ((![e1, e2, e3] : Fin 3 → InitialVertex 4) r)
      ((![t1, t2, t3] : Fin 3 → K) r) (lowerInitSub j v)
  fin_cases r
  · change (if lowerInitSub j v = e1 then t1
        else if lowerInitSub j v = e2 then t2
        else if lowerInitSub j v = e3 then t3
        else f (lowerInitSub j v)) = update f e1 t1 (lowerInitSub j v)
    by_cases hv : lowerInitSub j v = e1
    · rw [hv, update_self]; simp only [↓reduceIte]
    · rw [update_of_ne hv]
      have h2 : lowerInitSub j v ≠ e2 := hne 1 (by decide) v
      have h3 : lowerInitSub j v ≠ e3 := hne 2 (by decide) v
      simp only [hv, h2, h3, ↓reduceIte]
  · change (if lowerInitSub j v = e1 then t1
        else if lowerInitSub j v = e2 then t2
        else if lowerInitSub j v = e3 then t3
        else f (lowerInitSub j v)) = update f e2 t2 (lowerInitSub j v)
    by_cases hv : lowerInitSub j v = e2
    · rw [hv, update_self]; simp only [he12.symm, ↓reduceIte]
    · rw [update_of_ne hv]
      have h1 : lowerInitSub j v ≠ e1 := hne 0 (by decide) v
      have h3 : lowerInitSub j v ≠ e3 := hne 2 (by decide) v
      simp only [hv, h1, h3, ↓reduceIte]
  · change (if lowerInitSub j v = e1 then t1
        else if lowerInitSub j v = e2 then t2
        else if lowerInitSub j v = e3 then t3
        else f (lowerInitSub j v)) = update f e3 t3 (lowerInitSub j v)
    by_cases hv : lowerInitSub j v = e3
    · rw [hv, update_self]; simp only [he13.symm, he23.symm, ↓reduceIte]
    · rw [update_of_ne hv]
      have h1 : lowerInitSub j v ≠ e1 := hne 0 (by decide) v
      have h2 : lowerInitSub j v ≠ e2 := hne 1 (by decide) v
      simp only [hv, h1, h2, ↓reduceIte]

set_option maxHeartbeats 400000 in
/-- **Unconditional Weight-2 Block Wronskian Collapse for `S_{W₃_all}` (`wronskian_SW2Block_of_vanish_SW3All`):**
For EVERY `AllDegCandidate Q` vanishing identically on `S_{W₃_all}` (`collapseSW3All`) and EVERY
`j₀ ≠ i` in `Fin 5`: whenever `(upperA4 Q j₀, upperB4 Q j₀)` does not vanish identically on
`Σ_{j₀}(S_{W₃_all})`, the Wronskian `wronskianSub Q ⟨lagW3 (dIdx i j₀), _⟩` VANISHES IDENTICALLY
on the 3-of-6 weight-2 block `collapseSW2Block (dIdx i j₀)`! -/
theorem wronskian_SW2Block_of_vanish_SW3All [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate Q)
    (hA : ∀ y : Vertex 4 → K, eval (fun v : NonTop4 ↦ y (collapseSW3All v)) (topASub Q) = 0)
    (hB : ∀ y : Vertex 4 → K, eval (fun v : NonTop4 ↦ y (collapseSW3All v)) (topBSub Q) = 0)
    {j₀ i : Fin 5} (hij₀ : i ≠ j₀)
    (hup : rename (φSW3 j₀) (upperA4 (polyFn Q) j₀) ≠ 0 ∨
           rename (φSW3 j₀) (upperB4 (polyFn Q) j₀) ≠ 0) :
    ∀ y : Vertex 4 → K,
      eval (fun v : NonTop4 ↦ y (collapseSW2Block (dIdx i j₀) v))
        (wronskianSub Q ⟨lagW3 (dIdx i j₀), lagW3_ne_top4V _⟩) = 0 := by
  classical
  let m0 : Fin 4 := dIdx i j₀
  let up0Poly : MvPolynomial (InitialVertex 4) K :=
    if rename (φSW3 j₀) (upperA4 (polyFn Q) j₀) ≠ 0 then rename (φSW3 j₀) (upperA4 (polyFn Q) j₀)
    else rename (φSW3 j₀) (upperB4 (polyFn Q) j₀)
  have hup0_poly_ne : up0Poly ≠ 0 := by
    dsimp only [up0Poly]; split_ifs with h1
    · exact h1
    · exact hup.resolve_left h1
  let S3 : Finset (Fin 5) := (Finset.univ.erase i).erase j₀
  let G' : MvPolynomial (InitialVertex 4) K :=
    up0Poly *
    (∏ j ∈ S3, rename (φSW3 j₀) (rename (lowerInitSub j)
      (wronskianSub Q ⟨lagW3 (dIdx j i), lagW3_ne_top4V _⟩))) *
    (∏ j ∈ S3, rename (φSW3 j₀) (lowerA4 (polyFn Q) j))
  have hG'_ne : G' ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero hup0_poly_ne ?_) ?_
    · refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
      have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
      intro h0; rw [rename_rename] at h0
      exact wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine _
        (rename_injective _ (φSW3_lower_injective hne) (by rw [h0, map_zero]))
    · refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
      have hne : j ≠ j₀ := Finset.ne_of_mem_erase hj
      rw [lowerA4_eq_rename_topASub h.multiAffine j]
      intro h0; rw [rename_rename] at h0
      exact (coprime_topABSub h.irreducible h.fullSupport h.multiAffine).1
        (rename_injective _ (φSW3_lower_injective hne) (by rw [h0, map_zero]))
  have hj_mem (k : Fin 4) (hk : k ≠ m0) : i.succAbove k ∈ S3 := by
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨Fin.succAbove_ne i k, Finset.mem_univ _⟩⟩
    intro heq
    have := congrArg (dIdx i) heq
    rw [dIdx_succAbove_I1] at this
    exact hk this
  have hvan_a (a : InitialData 4 K) (haG' : eval a G' ≠ 0) :
      ∀ z : Fin 4 → K, z m0 = 0 →
        eval (fun v : NonTop4 ↦
          if Cube.weight v.1 = 3 then z (lagW3Idx v.1)
          else if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then (a ∘ φSW3 j₀) ⟨_, hw⟩ else 0)
          (wronskianSub Q ⟨lagW3 m0, lagW3_ne_top4V m0⟩) = 0 := by
    have haG : eval a (up0Poly * ∏ j ∈ S3, rename (φSW3 j₀) (rename (lowerInitSub j)
        (wronskianSub Q ⟨lagW3 (dIdx j i), lagW3_ne_top4V _⟩))) ≠ 0 :=
      left_ne_zero_of_mul (by rwa [map_mul] at haG')
    have haL : eval a (∏ j ∈ S3, rename (φSW3 j₀) (lowerA4 (polyFn Q) j)) ≠ 0 :=
      right_ne_zero_of_mul (by rwa [map_mul] at haG')
    have haUp0 : eval a up0Poly ≠ 0 := left_ne_zero_of_mul (by rwa [map_mul] at haG)
    have haW : eval a (∏ j ∈ S3, rename (φSW3 j₀) (rename (lowerInitSub j)
        (wronskianSub Q ⟨lagW3 (dIdx j i), lagW3_ne_top4V _⟩))) ≠ 0 :=
      right_ne_zero_of_mul (by rwa [map_mul] at haG)
    rw [map_prod, Finset.prod_ne_zero_iff] at haL haW
    let f_j (k : Fin 4) : NonTop4 → K := fun v ↦ lower4 (a ∘ φSW3 j₀) (i.succAbove k) v.1
    let wk (k : Fin 4) : NonTop4 := ⟨lagW3 (dIdx (i.succAbove k) i), lagW3_ne_top4V _⟩
    let a₁ (k : Fin 4) : K := eval (f_j k) (pderiv (wk k) (topASub Q))
    let a₀ (k : Fin 4) : K := eval (update (f_j k) (wk k) 0) (topASub Q)
    let b₁ (k : Fin 4) : K := eval (f_j k) (pderiv (wk k) (topBSub Q))
    let b₀ (k : Fin 4) : K := eval (update (f_j k) (wk k) 0) (topBSub Q)
    have hA1 (k : Fin 4) : (topASub Q).degreeOf (wk k) ≤ 1 :=
      degreeOf_restrictNonTop_le (fun u ↦ (degreeOf_pderiv_le' top4V u Q).trans (h.multiAffine u)) (wk k)
    have hB1 (k : Fin 4) : (topBSub Q).degreeOf (wk k) ≤ 1 := degreeOf_restrictNonTop_le h.multiAffine (wk k)
    have hdet (k : Fin 4) (hk : k ≠ m0) : a₁ k * b₀ k - a₀ k * b₁ k ≠ 0 := by
      have hAf := eval_update_of_degreeOf_le_one (hA1 k) (f_j k) (f_j k (wk k))
      have hBf := eval_update_of_degreeOf_le_one (hB1 k) (f_j k) (f_j k (wk k))
      rw [update_eq_self] at hAf hBf
      have hWeq : eval (f_j k) (wronskianSub Q (wk k)) = a₁ k * b₀ k - a₀ k * b₁ k := by
        rw [wronskianSub, map_sub, map_mul, map_mul, hAf, hBf]; ring
      rw [← hWeq]
      have h0 := haW (i.succAbove k) (hj_mem k hk)
      rw [eval_rename, eval_rename] at h0
      have heq : eval (f_j k) (wronskianSub Q (wk k)) =
          eval ((a ∘ φSW3 j₀) ∘ lowerInitSub (i.succAbove k)) (wronskianSub Q (wk k)) := by
        refine congrArg (fun g ↦ MvPolynomial.eval g _) (funext fun v ↦ ?_)
        have hlt := lower4_of_ne_top (i.succAbove k) v.2
        simp [f_j, lower4, ext0, hlt, lowerInitSub, lowerInit]
      rw [heq]; exact h0
    let W_poly : MvPolynomial (Fin 4) K :=
      aeval (fun v : NonTop4 ↦
        if Cube.weight v.1 = 3 then
          if lagW3Idx v.1 = m0 then 0 else X (lagW3Idx v.1)
        else if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then C ((a ∘ φSW3 j₀) ⟨_, hw⟩) else 0)
        (wronskianSub Q ⟨lagW3 m0, lagW3_ne_top4V m0⟩)
    let denP (k : Fin 4) : MvPolynomial (Fin 4) K := C (a₁ k) * X k + C (b₁ k)
    let numP (k : Fin 4) : MvPolynomial (Fin 4) K := -(C (a₀ k) * X k + C (b₀ k))
    let k1 : Fin 4 := other3 m0 0
    let k2 : Fin 4 := other3 m0 1
    let k3 : Fin 4 := other3 m0 2
    have hk1 : k1 ≠ m0 := other3_ne m0 0
    have hk2 : k2 ≠ m0 := other3_ne m0 1
    have hk3 : k3 ≠ m0 := other3_ne m0 2
    let e1 : InitialVertex 4 := edgeY5 (i.succAbove k1) i (Fin.succAbove_ne i k1)
    let e2 : InitialVertex 4 := edgeY5 (i.succAbove k2) i (Fin.succAbove_ne i k2)
    let e3 : InitialVertex 4 := edgeY5 (i.succAbove k3) i (Fin.succAbove_ne i k3)
    have he12 : e1 ≠ e2 := edgeY5_succAbove_ne_I1 i k1 k2 (fun h ↦ absurd (other3_inj m0 h) (by decide))
    have he13 : e1 ≠ e3 := edgeY5_succAbove_ne_I1 i k1 k3 (fun h ↦ absurd (other3_inj m0 h) (by decide))
    have he23 : e2 ≠ e3 := edgeY5_succAbove_ne_I1 i k2 k3 (fun h ↦ absurd (other3_inj m0 h) (by decide))
    let Q_up0 : MvPolynomial (Fin 4) K :=
      homog3Poly up0Poly e1 e2 e3 a (numP k1) (denP k1) (numP k2) (denP k2) (numP k3) (denP k3)
    let z_a : Fin 4 → K := fun k ↦
      if k = m0 then 0
      else -eval (a ∘ φSW3 j₀) (lowerB4 (polyFn Q) (i.succAbove k)) /
            eval (a ∘ φSW3 j₀) (lowerA4 (polyFn Q) (i.succAbove k))
    have hz_a_den (k : Fin 4) (hk : k ≠ m0) :
        eval z_a (denP k) ≠ 0 ∧
        eval z_a (numP k) / eval z_a (denP k) = a (edgeY5 (i.succAbove k) i (Fin.succAbove_ne i k)) := by
      have hAk : a₁ k * f_j k (wk k) + a₀ k ≠ 0 := by
        have hAf := eval_update_of_degreeOf_le_one (hA1 k) (f_j k) (f_j k (wk k))
        rw [update_eq_self] at hAf
        have h0 := haL (i.succAbove k) (hj_mem k hk)
        rw [eval_rename, lowerA4_eq_rename_topASub h.multiAffine, eval_rename_lowerInitSub] at h0
        have heq : eval (f_j k) (topASub Q) = a₁ k * f_j k (wk k) + a₀ k := by linear_combination hAf
        rwa [← heq]
      have hAf := eval_update_of_degreeOf_le_one (hA1 k) (f_j k) (f_j k (wk k))
      have hBf := eval_update_of_degreeOf_le_one (hB1 k) (f_j k) (f_j k (wk k))
      rw [update_eq_self] at hAf hBf
      have hA_eq : eval (a ∘ φSW3 j₀) (lowerA4 (polyFn Q) (i.succAbove k)) = a₁ k * f_j k (wk k) + a₀ k := by
        rw [lowerA4_eq_rename_topASub h.multiAffine, eval_rename_lowerInitSub]; linear_combination hAf
      have hB_eq : eval (a ∘ φSW3 j₀) (lowerB4 (polyFn Q) (i.succAbove k)) = b₁ k * f_j k (wk k) + b₀ k := by
        rw [lowerB4_eq_rename_topBSub h.multiAffine, eval_rename_lowerInitSub]; linear_combination hBf
      have hfwm : f_j k (wk k) = a (edgeY5 (i.succAbove k) i (Fin.succAbove_ne i k)) := by
        have hlt := lower4_of_ne_top (i.succAbove k) (wk k).2
        simp only [f_j, lower4, ext0, hlt, dite_true, Function.comp_apply]
        have heq : (⟨Fin.insertNth (i.succAbove k) false (wk k).1, hlt⟩ : InitialVertex 4) =
            edgeY5 (i.succAbove k) i (Fin.succAbove_ne i k) :=
          (edgeY5_eq_lowerInit (i.succAbove k) i (Fin.succAbove_ne i k)).symm
        rw [heq]
        have hne_j0 : i.succAbove k ≠ j₀ := Finset.ne_of_mem_erase (hj_mem k hk)
        rw [(φSW3_eq_edgeY5_other_iff hij₀ hne_j0 (Fin.succAbove_ne i k) _).mpr rfl]
      have hden_val : eval z_a (denP k) = -(a₁ k * b₀ k - a₀ k * b₁ k) / (a₁ k * f_j k (wk k) + a₀ k) := by
        simp only [denP, map_add, map_mul, eval_C, eval_X, z_a, hk, ↓reduceIte, hA_eq, hB_eq]
        field_simp [hAk]; ring
      have hnum_val : eval z_a (numP k) = -(a₁ k * b₀ k - a₀ k * b₁ k) * f_j k (wk k) / (a₁ k * f_j k (wk k) + a₀ k) := by
        simp only [numP, map_neg, map_add, map_mul, eval_C, eval_X, z_a, hk, ↓reduceIte, hA_eq, hB_eq]
        rw [eq_div_iff hAk]
        have h1 : a₀ k * (-(b₁ k * f_j k (wk k) + b₀ k) / (a₁ k * f_j k (wk k) + a₀ k)) *
            (a₁ k * f_j k (wk k) + a₀ k) = a₀ k * -(b₁ k * f_j k (wk k) + b₀ k) := by
          rw [mul_assoc, div_mul_cancel₀ _ hAk]
        linear_combination -h1
      have hdne : eval z_a (denP k) ≠ 0 := by
        rw [hden_val]; exact div_ne_zero (neg_ne_zero.mpr (hdet k hk)) hAk
      refine ⟨hdne, ?_⟩
      rw [hnum_val, hden_val, ← hfwm]
      have hd := hdet k hk
      field_simp [hd, hAk]
    have hQden_ne : Q_up0 * denP k1 * denP k2 * denP k3 ≠ 0 := by
      intro h0
      have hev := congrArg (MvPolynomial.eval z_a) h0
      rw [map_zero, map_mul, map_mul, map_mul,
        eval_homog3Poly up0Poly e1 e2 e3 he12 he13 he23 a _ _ _ _ _ _ z_a
          (hz_a_den k1 hk1).1 (hz_a_den k2 hk2).1 (hz_a_den k3 hk3).1] at hev
      have ha_eq : (fun w : InitialVertex 4 ↦
          if w = e1 then eval z_a (numP k1) / eval z_a (denP k1)
          else if w = e2 then eval z_a (numP k2) / eval z_a (denP k2)
          else if w = e3 then eval z_a (numP k3) / eval z_a (denP k3)
          else a w) = a := by
        funext w
        by_cases h1 : w = e1
        · subst h1; simp [e1, (hz_a_den k1 hk1).2]
        · by_cases h2 : w = e2
          · subst h2; simp [h1, e2, (hz_a_den k2 hk2).2]
          · by_cases h3 : w = e3
            · subst h3; simp [h1, h2, e3, (hz_a_den k3 hk3).2]
            · simp [h1, h2, h3]
      rw [ha_eq] at hev
      have hne_prod : ((eval z_a (denP k1) * eval z_a (denP k2) * eval z_a (denP k3)) ^ up0Poly.totalDegree *
          eval a up0Poly) * eval z_a (denP k1) * eval z_a (denP k2) * eval z_a (denP k3) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero
          (mul_ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (hz_a_den k1 hk1).1 (hz_a_den k2 hk2).1)
            (hz_a_den k3 hk3).1)) haUp0)
          (hz_a_den k1 hk1).1) (hz_a_den k2 hk2).1) (hz_a_den k3 hk3).1
      exact hne_prod hev
    have hWpoly0 : W_poly = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hQden_ne fun z hz ↦ ?_
      rw [map_mul, map_mul, map_mul] at hz
      have hd3 : eval z (denP k3) ≠ 0 := right_ne_zero_of_mul hz
      have hd2 : eval z (denP k2) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hz)
      have hd1 : eval z (denP k1) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hz))
      have hQz : eval z Q_up0 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hz))
      let t1 := eval z (numP k1) / eval z (denP k1)
      let t2 := eval z (numP k2) / eval z (denP k2)
      let t3 := eval z (numP k3) / eval z (denP k3)
      let a_t : InitialData 4 K := fun w ↦
        if w = e1 then t1 else if w = e2 then t2 else if w = e3 then t3 else a w
      have hup0_t : eval a_t up0Poly ≠ 0 := by
        have hq := eval_homog3Poly up0Poly e1 e2 e3 he12 he13 he23 a
          (numP k1) (denP k1) (numP k2) (denP k2) (numP k3) (denP k3) z hd1 hd2 hd3
        intro h0; rw [h0, mul_zero] at hq; exact hQz hq
      have hne_j1 : i.succAbove k1 ≠ j₀ := Finset.ne_of_mem_erase (hj_mem k1 hk1)
      have hne_j2 : i.succAbove k2 ≠ j₀ := Finset.ne_of_mem_erase (hj_mem k2 hk2)
      have hne_j3 : i.succAbove k3 ≠ j₀ := Finset.ne_of_mem_erase (hj_mem k3 hk3)
      have ha_t_φ : a_t ∘ φSW3 j₀ = fun w ↦
          if w = e1 then t1 else if w = e2 then t2 else if w = e3 then t3 else (a ∘ φSW3 j₀) w := by
        funext w
        simp only [Function.comp_apply, a_t, e1, e2, e3,
          φSW3_eq_edgeY5_other_iff hij₀ hne_j1 (Fin.succAbove_ne i k1),
          φSW3_eq_edgeY5_other_iff hij₀ hne_j2 (Fin.succAbove_ne i k2),
          φSW3_eq_edgeY5_other_iff hij₀ hne_j3 (Fin.succAbove_ne i k3)]
      have hden_all (r : Fin 3) : eval z (denP (other3 m0 r)) ≠ 0 := by
        fin_cases r
        · exact hd1
        · exact hd2
        · exact hd3
      have hlow_t (k : Fin 4) (hk : k ≠ m0) :
          eval (a_t ∘ φSW3 j₀) (lowerA4 (polyFn Q) (i.succAbove k)) ≠ 0 ∧
          -eval (a_t ∘ φSW3 j₀) (lowerB4 (polyFn Q) (i.succAbove k)) /
            eval (a_t ∘ φSW3 j₀) (lowerA4 (polyFn Q) (i.succAbove k)) = z k := by
        obtain ⟨r, rfl⟩ := other3_surj m0 k hk
        let tk := eval z (numP (other3 m0 r)) / eval z (denP (other3 m0 r))
        have hdk : eval z (denP (other3 m0 r)) ≠ 0 := hden_all r
        have hdk' : a₁ (other3 m0 r) * z (other3 m0 r) + b₁ (other3 m0 r) ≠ 0 := by simpa [denP] using hdk
        have hmob : a₁ (other3 m0 r) * tk + a₀ (other3 m0 r) ≠ 0 ∧
            -(b₁ (other3 m0 r) * tk + b₀ (other3 m0 r)) / (a₁ (other3 m0 r) * tk + a₀ (other3 m0 r)) = z (other3 m0 r) := by
          have htk_eq : tk = -(a₀ (other3 m0 r) * z (other3 m0 r) + b₀ (other3 m0 r)) /
              (a₁ (other3 m0 r) * z (other3 m0 r) + b₁ (other3 m0 r)) := by
            simp [tk, numP, denP]
          have hden_ne : a₁ (other3 m0 r) * tk + a₀ (other3 m0 r) ≠ 0 := by
            rw [htk_eq]
            have h1 : a₁ (other3 m0 r) * (-(a₀ (other3 m0 r) * z (other3 m0 r) + b₀ (other3 m0 r)) /
                (a₁ (other3 m0 r) * z (other3 m0 r) + b₁ (other3 m0 r))) + a₀ (other3 m0 r) =
                -(a₁ (other3 m0 r) * b₀ (other3 m0 r) - a₀ (other3 m0 r) * b₁ (other3 m0 r)) /
                (a₁ (other3 m0 r) * z (other3 m0 r) + b₁ (other3 m0 r)) := by
              field_simp [hdk']; ring
            rw [h1]; exact div_ne_zero (neg_ne_zero.mpr (hdet _ hk)) hdk'
          refine ⟨hden_ne, ?_⟩
          rw [htk_eq]
          have h1 : a₁ (other3 m0 r) * (-(a₀ (other3 m0 r) * z (other3 m0 r) + b₀ (other3 m0 r)) /
              (a₁ (other3 m0 r) * z (other3 m0 r) + b₁ (other3 m0 r))) + a₀ (other3 m0 r) =
              -(a₁ (other3 m0 r) * b₀ (other3 m0 r) - a₀ (other3 m0 r) * b₁ (other3 m0 r)) /
              (a₁ (other3 m0 r) * z (other3 m0 r) + b₁ (other3 m0 r)) := by
            field_simp [hdk']; ring
          have h2 : -(b₁ (other3 m0 r) * (-(a₀ (other3 m0 r) * z (other3 m0 r) + b₀ (other3 m0 r)) /
              (a₁ (other3 m0 r) * z (other3 m0 r) + b₁ (other3 m0 r))) + b₀ (other3 m0 r)) =
              -(a₁ (other3 m0 r) * b₀ (other3 m0 r) - a₀ (other3 m0 r) * b₁ (other3 m0 r)) * z (other3 m0 r) /
              (a₁ (other3 m0 r) * z (other3 m0 r) + b₁ (other3 m0 r)) := by
            rw [eq_div_iff hdk']
            have hm : b₁ (other3 m0 r) * (-(a₀ (other3 m0 r) * z (other3 m0 r) + b₀ (other3 m0 r)) /
                (a₁ (other3 m0 r) * z (other3 m0 r) + b₁ (other3 m0 r))) *
                (a₁ (other3 m0 r) * z (other3 m0 r) + b₁ (other3 m0 r)) =
                b₁ (other3 m0 r) * -(a₀ (other3 m0 r) * z (other3 m0 r) + b₀ (other3 m0 r)) := by
              rw [mul_assoc, div_mul_cancel₀ _ hdk']
            linear_combination -hm
          rw [h1, h2]
          have hd := hdet _ hk
          field_simp [hd, hdk']
        have hstep : eval (a_t ∘ φSW3 j₀) (lowerA4 (polyFn Q) (i.succAbove (other3 m0 r))) =
              a₁ (other3 m0 r) * tk + a₀ (other3 m0 r) ∧
            eval (a_t ∘ φSW3 j₀) (lowerB4 (polyFn Q) (i.succAbove (other3 m0 r))) =
              b₁ (other3 m0 r) * tk + b₀ (other3 m0 r) := by
          have hupd : eval (a_t ∘ φSW3 j₀) (lowerA4 (polyFn Q) (i.succAbove (other3 m0 r))) =
                eval (update (a ∘ φSW3 j₀) (edgeY5 (i.succAbove (other3 m0 r)) i (Fin.succAbove_ne i _)) tk)
                  (lowerA4 (polyFn Q) (i.succAbove (other3 m0 r))) ∧
              eval (a_t ∘ φSW3 j₀) (lowerB4 (polyFn Q) (i.succAbove (other3 m0 r))) =
                eval (update (a ∘ φSW3 j₀) (edgeY5 (i.succAbove (other3 m0 r)) i (Fin.succAbove_ne i _)) tk)
                  (lowerB4 (polyFn Q) (i.succAbove (other3 m0 r))) := by
            rw [lowerA4_eq_rename_topASub h.multiAffine, lowerB4_eq_rename_topBSub h.multiAffine,
              eval_rename_lowerInitSub, eval_rename_lowerInitSub,
              eval_rename_lowerInitSub, eval_rename_lowerInitSub]
            have hfn : (fun v : NonTop4 ↦ lower4 (a_t ∘ φSW3 j₀) (i.succAbove (other3 m0 r)) v.1) =
                fun v : NonTop4 ↦ lower4 (update (a ∘ φSW3 j₀)
                  (edgeY5 (i.succAbove (other3 m0 r)) i (Fin.succAbove_ne i _)) tk)
                  (i.succAbove (other3 m0 r)) v.1 := by
              rw [ha_t_φ]
              have hme : (![e1, e2, e3] : Fin 3 → InitialVertex 4) r =
                  edgeY5 (i.succAbove (other3 m0 r)) i (Fin.succAbove_ne i _) := by
                fin_cases r <;> rfl
              have hmt : (![t1, t2, t3] : Fin 3 → K) r = tk := by
                fin_cases r <;> rfl
              rw [← hme, ← hmt]
              refine lower4_if3_eq_update (a ∘ φSW3 j₀) (i.succAbove (other3 m0 r)) e1 e2 e3 t1 t2 t3 r
                he12 he13 he23 fun r' hr' v ↦ ?_
              have hne_oth : lowerInitSub (i.succAbove (other3 m0 r)) v ≠
                  edgeY5 (i.succAbove (other3 m0 r')) i (Fin.succAbove_ne i _) :=
                edgeY5_not_in_lower (Fin.succAbove_ne i (other3 m0 r'))
                  (fun h ↦ hr' (other3_inj m0 (Fin.succAbove_right_injective h.symm)))
                  (Fin.succAbove_ne i (other3 m0 r)) v
              have hme' : (![e1, e2, e3] : Fin 3 → InitialVertex 4) r' =
                  edgeY5 (i.succAbove (other3 m0 r')) i (Fin.succAbove_ne i _) := by
                fin_cases r' <;> rfl
              rw [hme']; exact hne_oth
            rw [hfn]; exact ⟨rfl, rfl⟩
          rw [hupd.1, hupd.2, (eval_lower_update_edgeY5 h.multiAffine _ _ _).1,
            (eval_lower_update_edgeY5 h.multiAffine _ _ _).2]
          have hAf := eval_update_of_degreeOf_le_one (hA1 (other3 m0 r)) (f_j (other3 m0 r)) tk
          have hBf := eval_update_of_degreeOf_le_one (hB1 (other3 m0 r)) (f_j (other3 m0 r)) tk
          exact ⟨by linear_combination hAf, by linear_combination hBf⟩
        rw [hstep.1, hstep.2]; exact hmob
      have hlowA_all : ∀ j : Fin 5, j ≠ j₀ → j ≠ i → eval (a_t ∘ φSW3 j₀) (lowerA4 (polyFn Q) j) ≠ 0 := by
        intro j hjj₀ hji
        have hj_eq : j = i.succAbove (dIdx i j) := (succAbove_dIdx hji).symm
        have hkne : dIdx i j ≠ m0 := by
          intro h0
          have := congrArg i.succAbove h0
          rw [succAbove_dIdx hji] at this
          exact hjj₀ (this.trans (succAbove_dIdx hij₀.symm))
        rw [hj_eq]; exact (hlow_t (dIdx i j) hkne).1
      have hup0_at : eval (a_t ∘ φSW3 j₀) (upperA4 (polyFn Q) j₀) ≠ 0 ∨
          eval (a_t ∘ φSW3 j₀) (upperB4 (polyFn Q) j₀) ≠ 0 := by
        dsimp only [up0Poly] at hup0_t
        split_ifs at hup0_t with h1
        · left; simpa [eval_rename] using hup0_t
        · right; simpa [eval_rename] using hup0_t
      have hW0_at := wronskian_upperSubst_eq_zero_of_collapse h collapseSW3All hA hB
        hij₀.symm (a_t ∘ φSW3 j₀) (φSW3_low j₀ a_t) hlowA_all hup0_at
      dsimp only [W_poly]; rw [eval_aeval_eq]
      trans (eval (fun v : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then (a_t ∘ φSW3 j₀) ⟨_, hw⟩
        else if missCoord (Fin.insertNth i true v.1) = j₀ then 0
        else -eval (a_t ∘ φSW3 j₀) (lowerB4 (polyFn Q) (missCoord (Fin.insertNth i true v.1))) /
              eval (a_t ∘ φSW3 j₀) (lowerA4 (polyFn Q) (missCoord (Fin.insertNth i true v.1))))
        (wronskianSub Q ⟨lagW3 m0, lagW3_ne_top4V m0⟩))
      · refine congrArg (fun g ↦ MvPolynomial.eval g _) (funext fun v ↦ ?_)
        by_cases hw3 : Cube.weight v.1 = 3
        · obtain ⟨k, hk⟩ := (weight_eq_three_iff v.1).mp hw3
          have hnotlt : ¬ Cube.weight (Fin.insertNth i true v.1) < 4 := by
            rw [hk, Cube.CountingCompletion.weight_insertNth, weight_lagW3]; decide
          have hmc : missCoord (Fin.insertNth i true v.1) = i.succAbove k := by
            rw [hk]; exact missCoord_insertNth_true_lagW3_I1 i k
          have hidx : lagW3Idx v.1 = k := by rw [hk]; exact lagW3Idx_lagW3_I1 k
          simp only [hw3, ↓reduceIte, hidx, hnotlt, ↓reduceDIte, hmc]
          by_cases hkm0 : k = m0
          · subst hkm0; simp [m0, succAbove_dIdx hij₀.symm]
          · have hne0 : i.succAbove k ≠ j₀ := Finset.ne_of_mem_erase (hj_mem k hkm0)
            simp only [hkm0, ↓reduceIte, hne0, eval_X]
            exact (hlow_t k hkm0).2.symm
        · have hv2 : Cube.weight v.1 ≤ 2 := by
            have := Cube.CountingCompletion.weight_le v.1
            have hne4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
            omega
          have hlt : Cube.weight (Fin.insertNth i true v.1) < 4 := by
            have hwi := Cube.CountingCompletion.weight_insertNth i true v.1
            simp only [↓reduceIte] at hwi; omega
          have hne1 : (⟨Fin.insertNth i true v.1, hlt⟩ : InitialVertex 4) ≠ e1 :=
            edgeY5_not_in_upper_right (Fin.succAbove_ne i k1) hv2
          have hne2 : (⟨Fin.insertNth i true v.1, hlt⟩ : InitialVertex 4) ≠ e2 :=
            edgeY5_not_in_upper_right (Fin.succAbove_ne i k2) hv2
          have hne3 : (⟨Fin.insertNth i true v.1, hlt⟩ : InitialVertex 4) ≠ e3 :=
            edgeY5_not_in_upper_right (Fin.succAbove_ne i k3) hv2
          simp only [hw3, ↓reduceIte, hlt, ↓reduceDIte, eval_C]
          change (a ∘ φSW3 j₀) ⟨Fin.insertNth i true v.1, hlt⟩ = (a_t ∘ φSW3 j₀) ⟨Fin.insertNth i true v.1, hlt⟩
          rw [ha_t_φ]; simp only [hne1, hne2, hne3, ↓reduceIte]
      · exact hW0_at
    intro z hz0
    have hev := congrArg (MvPolynomial.eval z) hWpoly0
    rw [map_zero] at hev
    dsimp only [W_poly] at hev
    rw [eval_aeval_eq] at hev
    trans (eval (fun v : NonTop4 ↦
      eval z (if Cube.weight v.1 = 3 then
        if lagW3Idx v.1 = m0 then 0 else X (lagW3Idx v.1)
      else if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then C ((a ∘ φSW3 j₀) ⟨_, hw⟩) else 0))
      (wronskianSub Q ⟨lagW3 m0, lagW3_ne_top4V m0⟩))
    · refine congrArg (fun g ↦ MvPolynomial.eval g _) (funext fun v ↦ ?_)
      by_cases hw3 : Cube.weight v.1 = 3
      · by_cases hm : lagW3Idx v.1 = m0
        · simp [hw3, hm, hz0]
        · simp [hw3, hm]
      · simp only [hw3, ↓reduceIte]; split_ifs <;> simp
    · exact hev
  have hnot_Ym0 := notMem_vars_wronskianSub_I1 h.multiAffine ⟨lagW3 m0, lagW3_ne_top4V m0⟩
  intro y
  let z : Fin 4 → K := fun k ↦ if k = m0 then 0 else y (lagW3 k)
  let F_z : MvPolynomial (InitialVertex 4) K :=
    aeval (fun v : NonTop4 ↦
      if Cube.weight v.1 = 3 then C (z (lagW3Idx v.1))
      else if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then X (φSW3 j₀ ⟨_, hw⟩) else 0)
      (wronskianSub Q ⟨lagW3 m0, lagW3_ne_top4V m0⟩)
  have hFz0 : F_z = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG'_ne fun a haG' ↦ ?_
    dsimp only [F_z]; rw [eval_aeval_eq]
    trans (eval (fun v : NonTop4 ↦
      if Cube.weight v.1 = 3 then z (lagW3Idx v.1)
      else if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then (a ∘ φSW3 j₀) ⟨_, hw⟩ else 0)
      (wronskianSub Q ⟨lagW3 m0, lagW3_ne_top4V m0⟩))
    · refine congrArg (fun g ↦ MvPolynomial.eval g _) (funext fun v ↦ ?_)
      split_ifs <;> simp
    · exact hvan_a a haG' z (by simp [z])
  let a_y : InitialData 4 K := fun w ↦
    if hmem : ∃ v : NonTop4, ∃ hv : Cube.weight (Fin.insertNth i true v.1) < 4,
      φSW3 j₀ ⟨Fin.insertNth i true v.1, hv⟩ = w
    then y (collapseSW2Block m0 hmem.choose) else 0
  have hev := congrArg (MvPolynomial.eval a_y) hFz0
  rw [map_zero] at hev
  dsimp only [F_z] at hev
  rw [eval_aeval_eq] at hev
  trans (eval (fun v : NonTop4 ↦
    eval a_y (if Cube.weight v.1 = 3 then C (z (lagW3Idx v.1))
      else if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then X (φSW3 j₀ ⟨_, hw⟩) else 0))
    (wronskianSub Q ⟨lagW3 m0, lagW3_ne_top4V m0⟩))
  · refine eval_congr_vars fun v hv ↦ ?_
    by_cases hw3 : Cube.weight v.1 = 3
    · obtain ⟨k, hk⟩ := (weight_eq_three_iff v.1).mp hw3
      have hidx : lagW3Idx v.1 = k := by rw [hk]; exact lagW3Idx_lagW3_I1 k
      have hk0 : k ≠ m0 := by
        intro h0; subst h0
        have hv_eq : v = ⟨lagW3 m0, lagW3_ne_top4V m0⟩ := Subtype.ext hk
        exact hnot_Ym0 (hv_eq ▸ hv)
      have hv_eq : v = ⟨lagW3 k, lagW3_ne_top4V k⟩ := Subtype.ext hk
      have hcol : collapseSW2Block m0 v = lagW3 k := by rw [hv_eq]; exact collapseSW2Block_lagW3 m0 k
      simp only [hw3, ↓reduceIte, hidx, eval_C, z, hk0]
      change y (collapseSW2Block m0 v) = y (lagW3 k)
      rw [hcol]
    · have hlt : Cube.weight (Fin.insertNth i true v.1) < 4 := by
        have hle : Cube.weight v.1 ≤ 2 := by
          have := Cube.CountingCompletion.weight_le v.1
          have hne4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
          omega
        have hwi := Cube.CountingCompletion.weight_insertNth i true v.1
        simp only [↓reduceIte] at hwi; omega
      simp only [hw3, ↓reduceIte, hlt, ↓reduceDIte, eval_X, a_y]
      have hex : ∃ u : NonTop4, ∃ hu : Cube.weight (Fin.insertNth i true u.1) < 4,
          φSW3 j₀ ⟨Fin.insertNth i true u.1, hu⟩ = φSW3 j₀ ⟨Fin.insertNth i true v.1, hlt⟩ := ⟨v, hlt, rfl⟩
      simp only [hex, ↓reduceDIte]
      obtain ⟨hu, hspec⟩ := hex.choose_spec
      have hcol : collapseSW2Block m0 hex.choose = collapseSW2Block m0 v :=
        (φSW3_upper_eq_iff_collapseSW2Block hij₀ hex.choose v hu hlt).mp hspec
      rw [hcol]
  · exact hev

private theorem dIdx_zero_succ (m : Fin 4) : dIdx (0 : Fin 5) m.succ = m := by
  revert m; decide

private theorem weight_collapseSW2Block (m : Fin 4) (v : NonTop4) :
    Cube.weight (collapseSW2Block m v) = Cube.weight v.1 := by
  revert m v; decide

private theorem collapseSW2Block_of_weight_ne_two (m : Fin 4) (v : NonTop4) (h : Cube.weight v.1 ≠ 2) :
    collapseSW2Block m v = v.1 := by
  revert m v h; decide

omit [Field K] in
private theorem w2DiagProfile_factors_collapseSW2Block (m : Fin 4)
    (x₀ : K) (u : Fin 4 → K) (x₂ : K) (y : Fin 4 → K) :
    ∃ g : Vertex 4 → K, ∀ v : NonTop4, w2DiagProfile x₀ u x₂ y v = g (collapseSW2Block m v) := by
  refine ⟨fun w ↦
      if Cube.weight w = 0 then x₀
      else if Cube.weight w = 1 then u (lagW3Idx (vertexComplement w))
      else if Cube.weight w = 2 then x₂
      else y (lagW3Idx w), fun v ↦ ?_⟩
  dsimp only [w2DiagProfile]
  rw [weight_collapseSW2Block m v]
  by_cases h2 : Cube.weight v.1 = 2
  · simp [h2]
  · rw [collapseSW2Block_of_weight_ne_two m v h2]

/-- **Unconditional `I₁` → `REV` Weight-2 Diagonal Proportionality (`I1_complement_w2Diag_proportional`):**
For EVERY `AllDegCandidate P` in Regime `I₁` (`P|_{W₁ = x₁⁴} = 0`), let `Q = complementPoly P`.
If for every `m : Fin 4`, `(upperA4 Q m.succ, upperB4 Q m.succ)` does not vanish identically on
`Σ_{m.succ}(S_{W₃_all})`, then ALL FOUR weight-3 Wronskians of `Q` vanish identically on
`{W₂ = x₂⁶}`, hence `(topASub Q, topBSub Q)` are identically proportional in `y = (y₀, y₁, y₂, y₃)`
at EVERY `(x₀, u, x₂)`! -/
theorem I1_complement_w2Diag_proportional [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hI1 : ∀ x : Vertex 4 → K,
      (∀ v : Vertex 4, Cube.weight v = 1 → x v = x ![true, false, false, false]) →
      eval x P = 0)
    (hup : ∀ m : Fin 4,
      rename (φSW3 m.succ) (upperA4 (polyFn (complementPoly P)) m.succ) ≠ 0 ∨
      rename (φSW3 m.succ) (upperB4 (polyFn (complementPoly P)) m.succ) ≠ 0) :
    ∀ (x₀ : K) (u : Fin 4 → K) (x₂ : K) (y y' : Fin 4 → K),
      eval (w2DiagProfile x₀ u x₂ y) (topASub (complementPoly P)) *
        eval (w2DiagProfile x₀ u x₂ y') (topBSub (complementPoly P)) =
      eval (w2DiagProfile x₀ u x₂ y) (topBSub (complementPoly P)) *
        eval (w2DiagProfile x₀ u x₂ y') (topASub (complementPoly P)) := by
  set Q := complementPoly P
  have hQ : AllDegCandidate Q := allDegCandidate_complementPoly h
  obtain ⟨hQA, hQB⟩ := complementPoly_vanish_SW3All_of_vanish_W1All h.multiAffine hI1
  intro x₀ u x₂
  let spec : MvPolynomial NonTop4 K →ₐ[K] MvPolynomial (Fin 4) K :=
    aeval (fun v : NonTop4 ↦
      if Cube.weight v.1 = 0 then C x₀
      else if Cube.weight v.1 = 1 then C (u (lagW3Idx (vertexComplement v.1)))
      else if Cube.weight v.1 = 2 then C x₂
      else X (lagW3Idx v.1))
  let A : MvPolynomial (Fin 4) K := spec (topASub Q)
  let B : MvPolynomial (Fin 4) K := spec (topBSub Q)
  have hspec_eval (q : MvPolynomial NonTop4 K) (y : Fin 4 → K) :
      eval y (spec q) = eval (w2DiagProfile x₀ u x₂ y) q := by
    dsimp only [spec]; rw [eval_aeval_eq]
    refine congrArg (fun g ↦ MvPolynomial.eval g q) (funext fun v ↦ ?_)
    dsimp only [w2DiagProfile]
    split_ifs <;> simp
  have hspec_pderiv (q : MvPolynomial NonTop4 K) (m : Fin 4) :
      pderiv m (spec q) = spec (pderiv ⟨lagW3 m, lagW3_ne_top4V m⟩ q) := by
    induction q using MvPolynomial.induction_on with
    | C c => simp [spec]
    | add f g hf hg => simp [map_add, hf, hg]
    | mul_X f v ih =>
      simp only [map_mul, Derivation.leibniz, ih, smul_eq_mul]
      by_cases hw3 : Cube.weight v.1 = 3
      · obtain ⟨k, hk⟩ := (weight_eq_three_iff v.1).mp hw3
        have hv_eq : v = ⟨lagW3 k, lagW3_ne_top4V k⟩ := Subtype.ext hk
        have hidx : lagW3Idx v.1 = k := by rw [hk]; exact lagW3Idx_lagW3_I1 k
        have hspec_v : spec (X v) = X k := by
          simp only [spec, aeval_X, hw3, hidx, Nat.reduceEqDiff, ↓reduceIte]
        rw [hspec_v, pderiv_X, pderiv_X]
        by_cases hkm : k = m
        · subst hkm; rw [map_add, map_mul, map_mul, hspec_v, ← hv_eq]; simp
        · have hvne : v ≠ ⟨lagW3 m, lagW3_ne_top4V m⟩ := fun heq ↦
            hkm (by
              have h1 : lagW3 k = lagW3 m := by simpa [hv_eq] using congrArg Subtype.val heq
              have h2 := congrArg lagW3Idx h1
              rwa [lagW3Idx_lagW3_I1, lagW3Idx_lagW3_I1] at h2)
          simp [hkm, hvne, hspec_v]
      · have hvne : v ≠ ⟨lagW3 m, lagW3_ne_top4V m⟩ := fun heq ↦
          hw3 (by rw [congrArg Subtype.val heq, weight_lagW3])
        have h1 : pderiv ⟨lagW3 m, lagW3_ne_top4V m⟩ (X v : MvPolynomial NonTop4 K) = 0 := by
          rw [pderiv_X]; simp [hvne]
        have hv_le : Cube.weight v.1 = 0 ∨ Cube.weight v.1 = 1 ∨ Cube.weight v.1 = 2 := by
          have := Cube.CountingCompletion.weight_le v.1
          have h4 : Cube.weight v.1 ≠ 4 := fun h4 ↦ v.2 ((weight_eq_four_iff v.1).mp h4)
          omega
        have hspec_c : ∃ c : K, spec (X v) = C c := by
          rcases hv_le with h0 | h1' | h2'
          · exact ⟨x₀, by simp [spec, h0]⟩
          · exact ⟨u (lagW3Idx (vertexComplement v.1)), by simp [spec, h1']⟩
          · exact ⟨x₂, by simp [spec, h2']⟩
        obtain ⟨c, hc⟩ := hspec_c
        rw [h1, hc, pderiv_C, mul_zero, zero_add, mul_zero, zero_add, map_mul, hc]
  have hdeg (q : MvPolynomial NonTop4 K) (hq : ∀ v : NonTop4, q.degreeOf v ≤ 1) (m : Fin 4) :
      (spec q).degreeOf m ≤ 1 := by
    let w0 : NonTop4 := ⟨lagW3 m, lagW3_ne_top4V m⟩
    have hq1 := eq_X_mul_pderiv_add_evalZeroVar (hq w0)
    have hnot (r : MvPolynomial NonTop4 K) (hr : w0 ∉ r.vars) : (spec r).degreeOf m = 0 := by
      have hmon (d : NonTop4 →₀ ℕ) (hd : d ∈ r.support) :
          (spec (monomial d (r.coeff d))).degreeOf m = 0 := by
        rw [monomial_eq, map_mul, aeval_C, algebraMap_eq, Finsupp.prod, map_prod]
        simp_rw [map_pow]
        refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le m (C (r.coeff d)) _).trans ?_)
        rw [degreeOf_C, zero_add]
        have hprod0 (s : Finset NonTop4) (hs : ∀ v ∈ s, v ≠ w0) :
            (∏ v ∈ s, (spec (X v)) ^ d v).degreeOf m = 0 := by
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [Finset.prod_insert ha]
            refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le m ((spec (X a)) ^ d a) _).trans ?_)
            have ha0 : (spec (X a)).degreeOf m = 0 := by
              have hne := hs a (Finset.mem_insert_self a s)
              by_cases hw3 : Cube.weight a.1 = 3
              · obtain ⟨k, hk⟩ := (weight_eq_three_iff a.1).mp hw3
                have hidx : lagW3Idx a.1 = k := by rw [hk]; exact lagW3Idx_lagW3_I1 k
                have hspec_a : spec (X a) = X k := by
                  simp only [spec, aeval_X, hw3, hidx, Nat.reduceEqDiff, ↓reduceIte]
                rw [hspec_a]
                exact MvPolynomial.degreeOf_X_of_ne (fun hkm ↦ hne (Subtype.ext (by rw [hk, ← hkm])))
              · have ha_le : Cube.weight a.1 = 0 ∨ Cube.weight a.1 = 1 ∨ Cube.weight a.1 = 2 := by
                  have := Cube.CountingCompletion.weight_le a.1
                  have h4 : Cube.weight a.1 ≠ 4 := fun h4 ↦ a.2 ((weight_eq_four_iff a.1).mp h4)
                  omega
                rcases ha_le with h0 | h1' | h2'
                · simp [spec, h0]
                · simp [spec, h1']
                · simp [spec, h2']
            have hpow0 (k : ℕ) : ((spec (X a)) ^ k).degreeOf m = 0 := by
              induction k with
              | zero => simp
              | succ k ihk =>
                rw [pow_succ]
                refine Nat.eq_zero_of_le_zero ((degreeOf_mul_le m ((spec (X a)) ^ k) (spec (X a))).trans ?_)
                rw [ihk, ha0]
            rw [hpow0 (d a), ih fun v hv ↦ hs v (Finset.mem_insert_of_mem hv)]
        exact (hprod0 d.support fun v hv heq ↦ hr ((mem_vars_iff_mem_support _).mpr ⟨d, hd, heq ▸ hv⟩)).le
      conv_lhs => rw [r.as_sum, map_sum]
      have hsum0 (s : Finset (NonTop4 →₀ ℕ))
          (hs : ∀ d ∈ s, (spec (monomial d (r.coeff d))).degreeOf m = 0) :
          (∑ d ∈ s, spec (monomial d (r.coeff d))).degreeOf m = 0 := by
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          refine Nat.eq_zero_of_le_zero ((degreeOf_add_le m _ _).trans ?_)
          rw [hs a (Finset.mem_insert_self a s), ih fun d hd ↦ hs d (Finset.mem_insert_of_mem hd)]
          simp
      exact hsum0 r.support hmon
    conv_lhs => rw [hq1]
    rw [map_add, map_mul]
    have hX : spec (X w0) = X m := by
      simp only [spec, aeval_X, w0, weight_lagW3, lagW3Idx_lagW3_I1, Nat.reduceEqDiff, ↓reduceIte]
    rw [hX]
    have hd1 := hnot (pderiv w0 q) (notMem_vars_pderiv_of_degreeOf_le_one (hq w0))
    have hd0 := hnot (evalZeroVar w0 q) (notMem_vars_evalZeroVar w0 q)
    refine (degreeOf_add_le m _ _).trans (max_le ?_ ?_)
    · refine (degreeOf_mul_le m (X m : MvPolynomial (Fin 4) K) _).trans ?_
      rw [degreeOf_X_self, hd1]
    · rw [hd0]; exact Nat.zero_le 1
  have hW_AB (m : Fin 4) : pderiv m A * B = A * pderiv m B := by
    refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
      (one_ne_zero : (1 : MvPolynomial (Fin 4) K) ≠ 0) fun y _ ↦ ?_)
    have hWblk := wronskian_SW2Block_of_vanish_SW3All hQ hQA hQB (Fin.succ_ne_zero m).symm (hup m)
    rw [dIdx_zero_succ] at hWblk
    obtain ⟨g, hg⟩ := w2DiagProfile_factors_collapseSW2Block m x₀ u x₂ y
    have hvan := hWblk g
    have heq_fn : (fun v : NonTop4 ↦ g (collapseSW2Block m v)) = w2DiagProfile x₀ u x₂ y :=
      funext fun v ↦ (hg v).symm
    rw [heq_fn] at hvan
    have hWspec : pderiv m A * B - A * pderiv m B = spec (wronskianSub Q ⟨lagW3 m, lagW3_ne_top4V m⟩) := by
      rw [wronskianSub, map_sub, map_mul, map_mul, hspec_pderiv, hspec_pderiv]
    rw [hWspec, hspec_eval]
    exact hvan
  have hprop := multiaffine_proportional_of_wronskians_zero
    (hdeg _ (fun v ↦ degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w Q).trans (hQ.multiAffine w)) v))
    (hdeg _ (fun v ↦ degreeOf_restrictNonTop_le hQ.multiAffine v)) hW_AB
  intro y y'
  have hp := hprop y y'
  rwa [hspec_eval, hspec_eval, hspec_eval, hspec_eval] at hp

end RegimeI1

end IntegrableSystems.BHCC.GlobalO1LevelInf
