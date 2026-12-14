module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.AllDeadI1

/-!
# The compensation rule (`CompensationEngine`, lane L8y, Theorem D of `o1-level-inf-l8y.md`)

`false_of_compensation`: let `eV`, `eW` be two vertices of `Q₅` such that no lower top other than
that of a lower `m₀` depends on either of them. Suppose `eW` is a slot `s_W` of lower `m₀` with
`W_{s_W} ≢ 0` there, `eW` occurs in neither upper `r₁` nor upper `r₂`, `eV` is the single direct slot
`u₀` of upper `r₁` and does not occur in upper `r₂`. If upper `r₁` has a nonzero cleared Wronskian at
`u₀` and upper `r₂` is nondegenerate, we get a contradiction.

On paper: move `eV` and adjust `eW` so that `Z_{m₀}` keeps its value. The proof below avoids the
adjustment. For a fixed value `t` of `eV`, moving `eW` makes `Z_{m₀}` take infinitely many values `x`
(the slot `s_W` is alive), while upper `r₂` sees only `x` and upper `r₁` sees only `t` and `x`. So the
cross identity of uppers `r₁, r₂` holds as a polynomial identity in `x`, in particular at the value
`x = Z_{m₀}(a)`. That leaves a polynomial identity in `t` alone: `(A, B)` at the profile of upper `r₁`
with `u₀ := t` is proportional to the fixed nonzero `(A, B)` of upper `r₂`, so `W_{u₀}` vanishes there.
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

section CompensationEngine

variable {K : Type*} [Field K]

/-- Equal tops from the cross-multiplied independence and nonzero slopes. -/
theorem lowerZ_eq_of_cross {P : MvPolynomial (Vertex 4) K} (φ : InitialVertex 4 → InitialVertex 4)
    (a a' : InitialData 4 K) (m : Fin 5)
    (hA : eval (a ∘ φ) (lowerA4 (polyFn P) m) ≠ 0) (hA' : eval (a' ∘ φ) (lowerA4 (polyFn P) m) ≠ 0)
    (hc : eval (a' ∘ φ) (lowerB4 (polyFn P) m) * eval (a ∘ φ) (lowerA4 (polyFn P) m) =
      eval (a ∘ φ) (lowerB4 (polyFn P) m) * eval (a' ∘ φ) (lowerA4 (polyFn P) m)) :
    lowerZ P φ a' m = lowerZ P φ a m := by
  unfold lowerZ
  rw [div_eq_div_iff hA' hA]
  linear_combination -hc

/-- A nonzero polynomial stays nonzero along a line for all but finitely many values. -/
theorem finite_bad_line [Infinite K] (G : MvPolynomial (InitialVertex 4) K) (a : InitialData 4 K)
    (e : InitialVertex 4) (ha : eval a G ≠ 0) : {t : K | eval (update a e t) G = 0}.Finite := by
  classical
  have hne : uniSlice e a G ≠ 0 := fun h0 ↦ ha (by
    have := congrArg (Polynomial.eval (a e)) h0
    rwa [Polynomial.eval_zero, uniSlice_eval, update_eq_self] at this)
  refine (uniSlice e a G).roots.toFinset.finite_toSet.subset fun t ht ↦ ?_
  refine Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr ?_))
  show (uniSlice e a G).eval t = 0
  rw [uniSlice_eval]; exact ht

/-- The top of lower `r` does not enter the profile of upper `r`. -/
theorem sweepProf_update_self (φ : InitialVertex 4 → InitialVertex 4) (a : InitialData 4 K)
    (r : Fin 5) (z : Fin 5 → K) (x : K) : sweepProf φ a r (update z r x) = sweepProf φ a r z := by
  funext u; unfold sweepProf; split_ifs with hw
  · rfl
  · exact update_of_ne (eq_upSlot_of_not_lt r u hw).2 _ _

/-- **The compensation rule.** -/
theorem false_of_compensation [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (φ : InitialVertex 4 → InitialVertex 4)
    {m₀ r₁ r₂ : Fin 5} (hr₁ : r₁ ≠ m₀) (hr₂ : r₂ ≠ m₀) (eV eW : InitialVertex 4)
    (u₀ : NonTop4) (hu₀_lt : Cube.weight (Fin.insertNth r₁ true u₀.1) < 4)
    (hV1 : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth r₁ true u.1) < 4),
      φ ⟨Fin.insertNth r₁ true u.1, hw⟩ = eV ↔ u = u₀)
    (hV2 : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth r₂ true u.1) < 4),
      φ ⟨Fin.insertNth r₂ true u.1, hw⟩ ≠ eV)
    (hW1 : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth r₁ true u.1) < 4),
      φ ⟨Fin.insertNth r₁ true u.1, hw⟩ ≠ eW)
    (hW2 : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth r₂ true u.1) < 4),
      φ ⟨Fin.insertNth r₂ true u.1, hw⟩ ≠ eW)
    (sW : NonTop4) (hWiff : ∀ u : NonTop4, φ (lowerInitSub m₀ u) = eW ↔ u = sW)
    (hZV : ∀ (k : Fin 5), k ≠ m₀ → ∀ (a : InitialData 4 K) (t : K),
      eval (update a eV t ∘ φ) (lowerB4 (polyFn P) k) * eval (a ∘ φ) (lowerA4 (polyFn P) k) =
      eval (a ∘ φ) (lowerB4 (polyFn P) k) * eval (update a eV t ∘ φ) (lowerA4 (polyFn P) k))
    (hZW : ∀ (k : Fin 5), k ≠ m₀ → ∀ (a : InitialData 4 K) (t : K),
      eval (update a eW t ∘ φ) (lowerB4 (polyFn P) k) * eval (a ∘ φ) (lowerA4 (polyFn P) k) =
      eval (a ∘ φ) (lowerB4 (polyFn P) k) * eval (update a eW t ∘ φ) (lowerA4 (polyFn P) k))
    (hA : ∀ k : Fin 5, rename φ (lowerA4 (polyFn P) k) ≠ 0)
    (hWm : rename (φ ∘ lowerInitSub m₀) (wronskianSub P sW) ≠ 0)
    (hWr₁ : clearedUpperW P φ r₁ u₀ ≠ 0)
    (hAB2 : clearedCollapseUpper P φ r₂ (topASub P) ≠ 0 ∨
      clearedCollapseUpper P φ r₂ (topBSub P) ≠ 0) : False := by
  classical
  have hMA := h.multiAffine
  have hAdeg : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v
  have hBdeg : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le hMA v
  let G : MvPolynomial (InitialVertex 4) K :=
    (∏ k : Fin 5, rename φ (lowerA4 (polyFn P) k)) *
      rename (φ ∘ lowerInitSub m₀) (wronskianSub P sW)
  have hG : G ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hA k) hWm
  obtain ⟨a, hGa, hlow, hW1a, hAB2a⟩ := exists_good_point hMA φ r₁ r₂ u₀ G hG hA hWr₁ hAB2
  -- good values of `eV`
  set T1 : Set K := {t : K | eval (update a eV t) G = 0}ᶜ with hT1
  have hT1inf : T1.Infinite := (finite_bad_line G a eV hGa).infinite_compl
  have hGt (t : K) (ht : t ∈ T1) :
      (∀ k : Fin 5, eval (update a eV t ∘ φ) (lowerA4 (polyFn P) k) ≠ 0) ∧
        eval (update a eV t ∘ φ ∘ lowerInitSub m₀) (wronskianSub P sW) ≠ 0 := by
    have h1 : eval (update a eV t) G ≠ 0 := ht
    dsimp only [G] at h1
    rw [map_mul, map_prod] at h1
    refine ⟨fun k ↦ ?_, ?_⟩
    · have h2 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp h1).1) k (Finset.mem_univ k)
      rwa [eval_rename] at h2
    · have h2 := (mul_ne_zero_iff.mp h1).2
      rwa [eval_rename] at h2
  set p1 := collapseUpperProf P φ a r₁ with hp1
  set p2 := collapseUpperProf P φ a r₂ with hp2
  set σ1 := upSlot r₁ m₀ with hσ1
  set σ2 := upSlot r₂ m₀ with hσ2
  set z0 := lowerZ P φ a m₀ with hz0
  have hu₀σ : u₀ ≠ σ1 := by
    intro he; rw [he] at hu₀_lt; exact not_lt_upSlot hr₁.symm hu₀_lt
  have hp1s : p1 σ1 = z0 := by
    rw [hp1, collapseUpperProf_eq_sweepProf]; exact sweepProf_upSlot φ a hr₁.symm _
  have hp2s : p2 σ2 = z0 := by
    rw [hp2, collapseUpperProf_eq_sweepProf]; exact sweepProf_upSlot φ a hr₂.symm _
  -- for a good `t`, the identity at `x = z0`
  have hstep (t : K) (ht : t ∈ T1) :
      eval (update p1 u₀ t) (topASub P) * eval p2 (topBSub P) =
        eval (update p1 u₀ t) (topBSub P) * eval p2 (topASub P) := by
    obtain ⟨hlowt, hWt⟩ := hGt t ht
    set b := update a eV t with hb
    have hZb (k : Fin 5) (hk : k ≠ m₀) : lowerZ P φ b k = lowerZ P φ a k :=
      lowerZ_eq_of_cross φ a b k (hlow k) (hlowt k) (hZV k hk a t)
    set S : Set K := {s : K | ∃ k : Fin 5,
      eval (update b eW s ∘ φ) (lowerA4 (polyFn P) k) = 0}ᶜ with hS
    have hSinf : S.Infinite := (finite_bad_update (P := P) φ b eW hlowt).infinite_compl
    have hgood (s : K) (hs : s ∈ S) (k : Fin 5) :
        eval (update b eW s ∘ φ) (lowerA4 (polyFn P) k) ≠ 0 := fun h0 ↦ hs ⟨k, h0⟩
    have hZd (s : K) (hs : s ∈ S) :
        lowerZ P φ (update b eW s) = update (lowerZ P φ a) m₀ (lowerZ P φ (update b eW s) m₀) := by
      funext k
      by_cases hk : k = m₀
      · subst hk; rw [update_self]
      · rw [update_of_ne hk, ← hZb k hk]
        exact lowerZ_eq_of_cross φ b _ k (hlowt k) (hgood s hs k) (hZW k hk b s)
    have hprof1 (s : K) (hs : s ∈ S) : collapseUpperProf P φ (update b eW s) r₁ =
        update (update p1 u₀ t) σ1 (lowerZ P φ (update b eW s) m₀) := by
      rw [collapseUpperProf_eq_sweepProf, hZd s hs,
        sweepProf_update_data_of_not_up φ b r₁ _ eW s hW1, hb,
        sweepProf_update_data_of_up φ a r₁ _ eV t u₀ hu₀_lt hV1,
        sweepProf_update φ a r₁ _ hr₁.symm, hp1, collapseUpperProf_eq_sweepProf,
        update_comm hu₀σ, update_self]
    have hprof2 (s : K) (hs : s ∈ S) : collapseUpperProf P φ (update b eW s) r₂ =
        update p2 σ2 (lowerZ P φ (update b eW s) m₀) := by
      rw [collapseUpperProf_eq_sweepProf, hZd s hs,
        sweepProf_update_data_of_not_up φ b r₂ _ eW s hW2, hb,
        sweepProf_update_data_of_not_up φ a r₂ _ eV t hV2,
        sweepProf_update φ a r₂ _ hr₂.symm, hp2, collapseUpperProf_eq_sweepProf, update_self]
    set q1 := update p1 u₀ t with hq1
    have eA0 := eval_update_of_degreeOf_le_one (hAdeg σ1) q1
    have eB0 := eval_update_of_degreeOf_le_one (hBdeg σ1) q1
    have eA1 := eval_update_of_degreeOf_le_one (hAdeg σ2) p2
    have eB1 := eval_update_of_degreeOf_le_one (hBdeg σ2) p2
    let Q : Polynomial K :=
      (Polynomial.C (MvPolynomial.eval (update q1 σ1 0) (topASub P)) +
          Polynomial.C (MvPolynomial.eval q1 (pderiv σ1 (topASub P))) * Polynomial.X) *
        (Polynomial.C (MvPolynomial.eval (update p2 σ2 0) (topBSub P)) +
          Polynomial.C (MvPolynomial.eval p2 (pderiv σ2 (topBSub P))) * Polynomial.X) -
      (Polynomial.C (MvPolynomial.eval (update q1 σ1 0) (topBSub P)) +
          Polynomial.C (MvPolynomial.eval q1 (pderiv σ1 (topBSub P))) * Polynomial.X) *
        (Polynomial.C (MvPolynomial.eval (update p2 σ2 0) (topASub P)) +
          Polynomial.C (MvPolynomial.eval p2 (pderiv σ2 (topASub P))) * Polynomial.X)
    have hQ (Y : K) : Q.eval Y =
        eval (update q1 σ1 Y) (topASub P) * eval (update p2 σ2 Y) (topBSub P) -
          eval (update q1 σ1 Y) (topBSub P) * eval (update p2 σ2 Y) (topASub P) := by
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X]
      rw [eA0 Y, eB0 Y, eA1 Y, eB1 Y]; ring
    have hinj : Set.InjOn (fun s : K ↦ lowerZ P φ (update b eW s) m₀) S := by
      intro s hs s' hs' heq
      exact lowerZ_update_inj hMA φ b m₀ eW sW hWiff hWt (hgood s hs m₀) (hgood s' hs' m₀) heq
    have hQ0 : Q = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot Q ((hSinf.image hinj).mono fun Y hY ↦ ?_)
      obtain ⟨s, hs, rfl⟩ := hY
      show Q.eval _ = 0
      rw [hQ, ← hprof1 s hs, ← hprof2 s hs]
      exact sub_eq_zero.mpr (cross_at h φ r₁ r₂ (update b eW s) (hgood s hs))
    have hY := hQ z0
    rw [hQ0, Polynomial.eval_zero] at hY
    have h1e : update q1 σ1 z0 = q1 := by
      rw [hq1, ← hp1s, update_comm hu₀σ, update_eq_self]
    have h2e : update p2 σ2 z0 = p2 := by rw [← hp2s, update_eq_self]
    rw [h1e, h2e] at hY
    linear_combination -hY
  -- the identity in `t`
  have fA := eval_update_of_degreeOf_le_one (hAdeg u₀) p1
  have fB := eval_update_of_degreeOf_le_one (hBdeg u₀) p1
  let R : Polynomial K :=
    (Polynomial.C (MvPolynomial.eval (update p1 u₀ 0) (topASub P)) +
        Polynomial.C (MvPolynomial.eval p1 (pderiv u₀ (topASub P))) * Polynomial.X) *
      Polynomial.C (MvPolynomial.eval p2 (topBSub P)) -
    (Polynomial.C (MvPolynomial.eval (update p1 u₀ 0) (topBSub P)) +
        Polynomial.C (MvPolynomial.eval p1 (pderiv u₀ (topBSub P))) * Polynomial.X) *
      Polynomial.C (MvPolynomial.eval p2 (topASub P))
  have hR (Y : K) : R.eval Y =
      eval (update p1 u₀ Y) (topASub P) * eval p2 (topBSub P) -
        eval (update p1 u₀ Y) (topBSub P) * eval p2 (topASub P) := by
    simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [fA Y, fB Y]; ring
  have hR0 : R = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot R (hT1inf.mono fun t ht ↦ ?_)
    show R.eval t = 0
    rw [hR]; exact sub_eq_zero.mpr (hstep t ht)
  have hR1 := hR 1
  have hRz := hR 0
  rw [hR0, Polynomial.eval_zero] at hR1 hRz
  have gA := fA (p1 u₀)
  have gB := fB (p1 u₀)
  have gA1 := fA 1
  have gB1 := fB 1
  rw [update_eq_self] at gA gB
  set A0 := eval (update p1 u₀ 0) (topASub P)
  set B0 := eval (update p1 u₀ 0) (topBSub P)
  set A' := eval p1 (pderiv u₀ (topASub P))
  set B' := eval p1 (pderiv u₀ (topBSub P))
  set α := eval p2 (topASub P)
  set β := eval p2 (topBSub P)
  have h0' : A0 * β - B0 * α = 0 := by linear_combination -hRz
  have h1' : A' * β - B' * α = 0 := by
    linear_combination -hR1 + hRz - β * gA1 + α * gB1
  apply hW1a
  rw [wronskianSub, map_sub, map_mul, map_mul]
  rcases hAB2a with hA2 | hB2
  · refine mul_left_cancel₀ hA2 ?_
    linear_combination (α * A') * gB - (α * B') * gA - A' * h0' + A0 * h1'
  · refine mul_left_cancel₀ hB2 ?_
    linear_combination (β * A') * gB - (β * B') * gA + B0 * h1' - B' * h0'

/-- **The compensation rule, comparison upper `m₀`.** As `false_of_compensation`, with the
comparison upper equal to `m₀`: upper `m₀` does not see `Z_{m₀}`, so its profile does not move. -/
theorem false_of_compensation_self [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (φ : InitialVertex 4 → InitialVertex 4)
    {m₀ r₁ : Fin 5} (hr₁ : r₁ ≠ m₀) (eV eW : InitialVertex 4)
    (u₀ : NonTop4) (hu₀_lt : Cube.weight (Fin.insertNth r₁ true u₀.1) < 4)
    (hV1 : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth r₁ true u.1) < 4),
      φ ⟨Fin.insertNth r₁ true u.1, hw⟩ = eV ↔ u = u₀)
    (hV2 : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth m₀ true u.1) < 4),
      φ ⟨Fin.insertNth m₀ true u.1, hw⟩ ≠ eV)
    (hW1 : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth r₁ true u.1) < 4),
      φ ⟨Fin.insertNth r₁ true u.1, hw⟩ ≠ eW)
    (hW2 : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth m₀ true u.1) < 4),
      φ ⟨Fin.insertNth m₀ true u.1, hw⟩ ≠ eW)
    (sW : NonTop4) (hWiff : ∀ u : NonTop4, φ (lowerInitSub m₀ u) = eW ↔ u = sW)
    (hZV : ∀ (k : Fin 5), k ≠ m₀ → ∀ (a : InitialData 4 K) (t : K),
      eval (update a eV t ∘ φ) (lowerB4 (polyFn P) k) * eval (a ∘ φ) (lowerA4 (polyFn P) k) =
      eval (a ∘ φ) (lowerB4 (polyFn P) k) * eval (update a eV t ∘ φ) (lowerA4 (polyFn P) k))
    (hZW : ∀ (k : Fin 5), k ≠ m₀ → ∀ (a : InitialData 4 K) (t : K),
      eval (update a eW t ∘ φ) (lowerB4 (polyFn P) k) * eval (a ∘ φ) (lowerA4 (polyFn P) k) =
      eval (a ∘ φ) (lowerB4 (polyFn P) k) * eval (update a eW t ∘ φ) (lowerA4 (polyFn P) k))
    (hA : ∀ k : Fin 5, rename φ (lowerA4 (polyFn P) k) ≠ 0)
    (hWm : rename (φ ∘ lowerInitSub m₀) (wronskianSub P sW) ≠ 0)
    (hWr₁ : clearedUpperW P φ r₁ u₀ ≠ 0)
    (hAB2 : clearedCollapseUpper P φ m₀ (topASub P) ≠ 0 ∨
      clearedCollapseUpper P φ m₀ (topBSub P) ≠ 0) : False := by
  classical
  have hMA := h.multiAffine
  have hAdeg : ∀ v : NonTop4, (topASub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v
  have hBdeg : ∀ v : NonTop4, (topBSub P).degreeOf v ≤ 1 := fun v ↦
    degreeOf_restrictNonTop_le hMA v
  let G : MvPolynomial (InitialVertex 4) K :=
    (∏ k : Fin 5, rename φ (lowerA4 (polyFn P) k)) *
      rename (φ ∘ lowerInitSub m₀) (wronskianSub P sW)
  have hG : G ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ hA k) hWm
  obtain ⟨a, hGa, hlow, hW1a, hAB2a⟩ := exists_good_point hMA φ r₁ m₀ u₀ G hG hA hWr₁ hAB2
  -- good values of `eV`
  set T1 : Set K := {t : K | eval (update a eV t) G = 0}ᶜ with hT1
  have hT1inf : T1.Infinite := (finite_bad_line G a eV hGa).infinite_compl
  have hGt (t : K) (ht : t ∈ T1) :
      (∀ k : Fin 5, eval (update a eV t ∘ φ) (lowerA4 (polyFn P) k) ≠ 0) ∧
        eval (update a eV t ∘ φ ∘ lowerInitSub m₀) (wronskianSub P sW) ≠ 0 := by
    have h1 : eval (update a eV t) G ≠ 0 := ht
    dsimp only [G] at h1
    rw [map_mul, map_prod] at h1
    refine ⟨fun k ↦ ?_, ?_⟩
    · have h2 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp h1).1) k (Finset.mem_univ k)
      rwa [eval_rename] at h2
    · have h2 := (mul_ne_zero_iff.mp h1).2
      rwa [eval_rename] at h2
  set p1 := collapseUpperProf P φ a r₁ with hp1
  set p2 := collapseUpperProf P φ a m₀ with hp2
  set σ1 := upSlot r₁ m₀ with hσ1
  set z0 := lowerZ P φ a m₀ with hz0
  have hu₀σ : u₀ ≠ σ1 := by
    intro he; rw [he] at hu₀_lt; exact not_lt_upSlot hr₁.symm hu₀_lt
  have hp1s : p1 σ1 = z0 := by
    rw [hp1, collapseUpperProf_eq_sweepProf]; exact sweepProf_upSlot φ a hr₁.symm _
  -- for a good `t`, the identity at `x = z0`
  have hstep (t : K) (ht : t ∈ T1) :
      eval (update p1 u₀ t) (topASub P) * eval p2 (topBSub P) =
        eval (update p1 u₀ t) (topBSub P) * eval p2 (topASub P) := by
    obtain ⟨hlowt, hWt⟩ := hGt t ht
    set b := update a eV t with hb
    have hZb (k : Fin 5) (hk : k ≠ m₀) : lowerZ P φ b k = lowerZ P φ a k :=
      lowerZ_eq_of_cross φ a b k (hlow k) (hlowt k) (hZV k hk a t)
    set S : Set K := {s : K | ∃ k : Fin 5,
      eval (update b eW s ∘ φ) (lowerA4 (polyFn P) k) = 0}ᶜ with hS
    have hSinf : S.Infinite := (finite_bad_update (P := P) φ b eW hlowt).infinite_compl
    have hgood (s : K) (hs : s ∈ S) (k : Fin 5) :
        eval (update b eW s ∘ φ) (lowerA4 (polyFn P) k) ≠ 0 := fun h0 ↦ hs ⟨k, h0⟩
    have hZd (s : K) (hs : s ∈ S) :
        lowerZ P φ (update b eW s) = update (lowerZ P φ a) m₀ (lowerZ P φ (update b eW s) m₀) := by
      funext k
      by_cases hk : k = m₀
      · subst hk; rw [update_self]
      · rw [update_of_ne hk, ← hZb k hk]
        exact lowerZ_eq_of_cross φ b _ k (hlowt k) (hgood s hs k) (hZW k hk b s)
    have hprof1 (s : K) (hs : s ∈ S) : collapseUpperProf P φ (update b eW s) r₁ =
        update (update p1 u₀ t) σ1 (lowerZ P φ (update b eW s) m₀) := by
      rw [collapseUpperProf_eq_sweepProf, hZd s hs,
        sweepProf_update_data_of_not_up φ b r₁ _ eW s hW1, hb,
        sweepProf_update_data_of_up φ a r₁ _ eV t u₀ hu₀_lt hV1,
        sweepProf_update φ a r₁ _ hr₁.symm, hp1, collapseUpperProf_eq_sweepProf,
        update_comm hu₀σ, update_self]
    have hprof2 (s : K) (hs : s ∈ S) : collapseUpperProf P φ (update b eW s) m₀ = p2 := by
      rw [collapseUpperProf_eq_sweepProf, hZd s hs, sweepProf_update_self,
        sweepProf_update_data_of_not_up φ b m₀ _ eW s hW2, hb,
        sweepProf_update_data_of_not_up φ a m₀ _ eV t hV2, hp2, collapseUpperProf_eq_sweepProf]
    set q1 := update p1 u₀ t with hq1
    have eA0 := eval_update_of_degreeOf_le_one (hAdeg σ1) q1
    have eB0 := eval_update_of_degreeOf_le_one (hBdeg σ1) q1
    let Q : Polynomial K :=
      (Polynomial.C (MvPolynomial.eval (update q1 σ1 0) (topASub P)) +
          Polynomial.C (MvPolynomial.eval q1 (pderiv σ1 (topASub P))) * Polynomial.X) *
        Polynomial.C (MvPolynomial.eval p2 (topBSub P)) -
      (Polynomial.C (MvPolynomial.eval (update q1 σ1 0) (topBSub P)) +
          Polynomial.C (MvPolynomial.eval q1 (pderiv σ1 (topBSub P))) * Polynomial.X) *
        Polynomial.C (MvPolynomial.eval p2 (topASub P))
    have hQ (Y : K) : Q.eval Y =
        eval (update q1 σ1 Y) (topASub P) * eval p2 (topBSub P) -
          eval (update q1 σ1 Y) (topBSub P) * eval p2 (topASub P) := by
      simp only [Q, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_C, Polynomial.eval_X]
      rw [eA0 Y, eB0 Y]; ring
    have hinj : Set.InjOn (fun s : K ↦ lowerZ P φ (update b eW s) m₀) S := by
      intro s hs s' hs' heq
      exact lowerZ_update_inj hMA φ b m₀ eW sW hWiff hWt (hgood s hs m₀) (hgood s' hs' m₀) heq
    have hQ0 : Q = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot Q ((hSinf.image hinj).mono fun Y hY ↦ ?_)
      obtain ⟨s, hs, rfl⟩ := hY
      show Q.eval _ = 0
      rw [hQ, ← hprof1 s hs, ← hprof2 s hs]
      exact sub_eq_zero.mpr (cross_at h φ r₁ m₀ (update b eW s) (hgood s hs))
    have hY := hQ z0
    rw [hQ0, Polynomial.eval_zero] at hY
    have h1e : update q1 σ1 z0 = q1 := by
      rw [hq1, ← hp1s, update_comm hu₀σ, update_eq_self]
    rw [h1e] at hY
    linear_combination -hY
  -- the identity in `t`
  have fA := eval_update_of_degreeOf_le_one (hAdeg u₀) p1
  have fB := eval_update_of_degreeOf_le_one (hBdeg u₀) p1
  let R : Polynomial K :=
    (Polynomial.C (MvPolynomial.eval (update p1 u₀ 0) (topASub P)) +
        Polynomial.C (MvPolynomial.eval p1 (pderiv u₀ (topASub P))) * Polynomial.X) *
      Polynomial.C (MvPolynomial.eval p2 (topBSub P)) -
    (Polynomial.C (MvPolynomial.eval (update p1 u₀ 0) (topBSub P)) +
        Polynomial.C (MvPolynomial.eval p1 (pderiv u₀ (topBSub P))) * Polynomial.X) *
      Polynomial.C (MvPolynomial.eval p2 (topASub P))
  have hR (Y : K) : R.eval Y =
      eval (update p1 u₀ Y) (topASub P) * eval p2 (topBSub P) -
        eval (update p1 u₀ Y) (topBSub P) * eval p2 (topASub P) := by
    simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_X]
    rw [fA Y, fB Y]; ring
  have hR0 : R = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot R (hT1inf.mono fun t ht ↦ ?_)
    show R.eval t = 0
    rw [hR]; exact sub_eq_zero.mpr (hstep t ht)
  have hR1 := hR 1
  have hRz := hR 0
  rw [hR0, Polynomial.eval_zero] at hR1 hRz
  have gA := fA (p1 u₀)
  have gB := fB (p1 u₀)
  have gA1 := fA 1
  have gB1 := fB 1
  rw [update_eq_self] at gA gB
  set A0 := eval (update p1 u₀ 0) (topASub P)
  set B0 := eval (update p1 u₀ 0) (topBSub P)
  set A' := eval p1 (pderiv u₀ (topASub P))
  set B' := eval p1 (pderiv u₀ (topBSub P))
  set α := eval p2 (topASub P)
  set β := eval p2 (topBSub P)
  have h0' : A0 * β - B0 * α = 0 := by linear_combination -hRz
  have h1' : A' * β - B' * α = 0 := by
    linear_combination -hR1 + hRz - β * gA1 + α * gB1
  apply hW1a
  rw [wronskianSub, map_sub, map_mul, map_mul]
  rcases hAB2a with hA2 | hB2
  · refine mul_left_cancel₀ hA2 ?_
    linear_combination (α * A') * gB - (α * B') * gA - A' * h0' + A0 * h1'
  · refine mul_left_cancel₀ hB2 ?_
    linear_combination (β * A') * gB - (β * B') * gA + B0 * h1' - B' * h0'

end CompensationEngine

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
