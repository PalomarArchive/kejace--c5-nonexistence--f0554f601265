module

public import IntegrableSystems.BHCC.ConjectureA.ForwardMobius

/-!
# Single-Equality Two-Path Killer Theorem for Conjecture A

This file proves the core exclusion engine for Conjecture A over ANY infinite field `K`:

* `not_consistent5_of_twoPath_witness`: given a single-equality witness `(l₁, l₂, A, B)` where
  `A, B, pairVertex l₁ l₂` lie in the same non-top coset of `H` on `lower4 · l₂`, all other lower
  faces avoid `{A, B}` or separate them into different cosets, `upper4 · l₂` has a triangular
  Möbius schedule ending at `pairVertex l₁ l₂`, and `upperA4 Q l₁` does not vanish on `H_{A=B}`,
  we obtain `¬ Consistent5 (polyFn P)`;
* `exists_upper_l1_of_facet_witness`: proves the `upperA4 Q l₁ ≠ 0` hypothesis on `H_{A=B}` for
  all **33 standard subspaces** via `exists_slope4_ne_zero_of_fixed_facet` and
  `exists_on_eq_three_upper`;
* `not_consistent5_facetSplit_0356`: resolves the facet-split subspace `H = {0, 3, 5, 6}` via
  `not_all_three_matchings_collapse` and `exists_solveDet4_ne_zero_of_not_dvd_cosetMatch`;
* `not_consistent5_facetSplit_061012`: resolves the reversed facet-split subspace
  `H = {0, 6, 10, 12}` by coordinate-reversal symmetry.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.ConjectureA

open Function MvPolynomial

variable {K : Type*} [Field K]

/-! ## Helper: `upperDet4Poly` and off-top agreement -/

/-- Updating `top4V` of two functions that agree off `top4V` yields identical functions. -/
theorem update_top4V_eq_of_eq_off_top {f g : Cube.Vertex 4 → K}
    (h : ∀ v, v ≠ top4V → f v = g v) (c : K) :
    update f top4V c = update g top4V c := by
  funext v
  by_cases hv : v = top4V
  · subst hv; simp
  · simp [hv, h v hv]

theorem slope4_eq_of_eq_off_top {Q : (Cube.Vertex 4 → K) → K} {f g : Cube.Vertex 4 → K}
    (h : ∀ v, v ≠ top4V → f v = g v) : slope4 Q f = slope4 Q g := by
  unfold slope4
  rw [update_top4V_eq_of_eq_off_top h 1, update_top4V_eq_of_eq_off_top h 0]

theorem solveDet4_eq_of_eq_off_top {Q : (Cube.Vertex 4 → K) → K} {u : Cube.Vertex 4}
    {f g : Cube.Vertex 4 → K} (h : ∀ v, v ≠ top4V → f v = g v) :
    solveDet4 Q u f = solveDet4 Q u g := by
  unfold solveDet4
  rw [update_top4V_eq_of_eq_off_top h 0, update_top4V_eq_of_eq_off_top h 1]

/-- Cleared 26-variable polynomial for `solveDet4 Q u (upper4 Q a i)`. -/
noncomputable def upperDet4Poly (Q : (Cube.Vertex 4 → K) → K) (i : Fin 5) (u : Cube.Vertex 4) :
    MvPolynomial (Cube.InitialVertex 4) K :=
  let mv (a b : MvPolynomial (Cube.InitialVertex 4) K) :=
    homog4 Q (update (update (upperN4 Q 0 i) top4V a) u b)
             (update (update (upperD4 Q 1 i) top4V 1) u 1)
  mv 0 0 * mv 1 1 - mv 1 0 * mv 0 1

/-- Scale factor for `upperDet4Poly Q i u`. -/
noncomputable def upperDet4Scale (Q : (Cube.Vertex 4 → K) → K) (a : Cube.InitialData 4 K)
    (i : Fin 5) (u : Cube.Vertex 4) : K :=
  ∏ v, MvPolynomial.eval a (update (update (upperD4 Q 1 i) top4V 1) u 1 v)

theorem upperDet4Scale_ne_zero_of_ne {Q : (Cube.Vertex 4 → K) → K} (hQ : MultiAffine4 Q)
    (a : Cube.InitialData 4 K) {i : Fin 5} (hlow : ∀ j, j ≠ i → slope4 Q (lower4 a j) ≠ 0)
    (u : Cube.Vertex 4) : upperDet4Scale Q a i u ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun v _ ↦ ?_
  by_cases hvu : v = u
  · subst hvu; simp
  · by_cases hvt : v = top4V
    · subst hvt; simp [hvu]
    · simp only [update_of_ne hvu, update_of_ne hvt]
      rcases weight_cases (Fin.insertNth i true v) with h3 | h4 | h5
      · simp [upperD4, h3]
      · simp only [upperD4, h4, lt_irrefl, ite_false, ite_true, eval_lowerA4 hQ]
        exact hlow _ ((missCoord_insertNth_true_ne i v).resolve_right (not_not.mpr h4))
      · exact absurd ((insertNth_eq_top5_iff i true v).mp h5).2 hvt

theorem eval_upperDet4Poly_of_ne {Q : (Cube.Vertex 4 → K) → K} (hQ : MultiAffine4 Q)
    (a : Cube.InitialData 4 K) {i : Fin 5} (hlow : ∀ j, j ≠ i → slope4 Q (lower4 a j) ≠ 0)
    {u : Cube.Vertex 4} (hu : u ≠ top4V) :
    MvPolynomial.eval a (upperDet4Poly Q i u) =
      upperDet4Scale Q a i u ^ 2 * solveDet4 Q u (upper4 Q a i) := by
  have hmv (x y : K) :
      MvPolynomial.eval a (homog4 Q (update (update (upperN4 Q 0 i) top4V (C x)) u (C y))
        (update (update (upperD4 Q 1 i) top4V 1) u 1)) =
      upperDet4Scale Q a i u * Q (update (update (upper4 Q a i) top4V x) u y) := by
    rw [eval_homog4, homog4_scaled hQ (f := update (update (upper4 Q a i) top4V x) u y),
      upperDet4Scale]
    intro v
    by_cases hvu : v = u
    · subst hvu; simp
    · by_cases hvt : v = top4V
      · subst hvt; simp [hvu]
      · simp only [update_of_ne hvu, update_of_ne hvt]
        rcases weight_cases (Fin.insertNth i true v) with h3 | h4 | h5
        · simp [upperN4, upperD4, upper4, ext1, h3]
        · have hs := hlow (missCoord (Fin.insertNth i true v))
            ((missCoord_insertNth_true_ne i v).resolve_right (not_not.mpr h4))
          simp only [upperN4, upperD4, upper4, ext1, h4, lt_irrefl, dite_false,
            ↓reduceIte, map_neg, eval_lowerB4 hQ, eval_lowerA4 hQ, lowerVal4, solve4,
            lower4_update_top]
          field_simp [hs]
        · exact absurd ((insertNth_eq_top5_iff i true v).mp h5).2 hvt
  unfold upperDet4Poly solveDet4
  simp only [map_sub, map_mul]
  have h00 := hmv 0 0; have h11 := hmv 1 1; have h10 := hmv 1 0; have h01 := hmv 0 1
  simp only [map_zero, map_one] at h00 h11 h10 h01
  rw [h00, h11, h10, h01]
  ring

/-! ## Lower-face nonvanishing on `H_{A=B}` -/

/-- Extending a 4-cube configuration `f` to `Cube.InitialData 4 K` on `lower4 · k` while enforcing
`p A = p B`, whenever `A, B` are either not both in `lower4 · k` or lie in different cosets. -/
theorem exists_lower_ext_on_eq {H : Finset (Cube.Vertex 4)} (hH : IsSubspace2D H)
    {P : MvPolynomial (Cube.Vertex 4) K} (hP : MemBracketSpan H P)
    {A B : Cube.InitialVertex 4} {k : Fin 5}
    (hok : ¬(A.1 k = false ∧ B.1 k = false) ∨
      vxor (Fin.removeNth k A.1) (Fin.removeNth k B.1) ∉ H)
    (f : Cube.Vertex 4 → K) :
    ∃ p : Cube.InitialData 4 K, p A = p B ∧
      slope4 (polyFn P) (lower4 p k) = slope4 (polyFn P) f ∧
      ∀ u, solveDet4 (polyFn P) u (lower4 p k) = solveDet4 (polyFn P) u f := by
  have hext (g : Cube.Vertex 4 → K) (c : K) :
      let p : Cube.InitialData 4 K := fun w ↦ if w.1 k = false then g (Fin.removeNth k w.1) else c
      ∀ v, v ≠ top4V → lower4 p k v = g v := fun v hv ↦ by
    have hlt := lower4_of_ne_top k hv
    simp only [lower4, ext0, hlt, dite_true, Fin.insertNth_apply_same, ↓reduceIte,
      Fin.removeNth_insertNth]
  by_cases hboth : A.1 k = false ∧ B.1 k = false
  · have hdiff : vxor (Fin.removeNth k A.1) (Fin.removeNth k B.1) ∉ H :=
      hok.resolve_left (not_not.mpr hboth)
    obtain ⟨f', hf'eq, -, hf'sl, hf'det⟩ := exists_eq_of_not_sameCoset hH hP hdiff f
    refine ⟨fun w ↦ if w.1 k = false then f' (Fin.removeNth k w.1) else 0, ?_, ?_, ?_⟩
    · simp [hboth.1, hboth.2, hf'eq]
    · rw [slope4_eq_of_eq_off_top (hext f' 0), hf'sl]
    · intro u; rw [solveDet4_eq_of_eq_off_top (hext f' 0), hf'det]
  · by_cases hA : A.1 k = false
    · have hB : B.1 k = true := by
        cases h : B.1 k
        · exact absurd ⟨hA, h⟩ hboth
        · rfl
      refine ⟨fun w ↦ if w.1 k = false then f (Fin.removeNth k w.1) else f (Fin.removeNth k A.1),
        ?_, ?_, ?_⟩
      · simp [hA, hB]
      · exact slope4_eq_of_eq_off_top (hext f _)
      · intro u; exact solveDet4_eq_of_eq_off_top (hext f _)
    · have hAt : A.1 k = true := Bool.eq_true_of_not_eq_false hA
      by_cases hB : B.1 k = false
      · refine ⟨fun w ↦ if w.1 k = false then f (Fin.removeNth k w.1) else f (Fin.removeNth k B.1),
          ?_, ?_, ?_⟩
        · simp [hAt, hB]
        · exact slope4_eq_of_eq_off_top (hext f _)
        · intro u; exact solveDet4_eq_of_eq_off_top (hext f _)
      · have hBt : B.1 k = true := Bool.eq_true_of_not_eq_false hB
        refine ⟨fun w ↦ if w.1 k = false then f (Fin.removeNth k w.1) else 0, ?_, ?_, ?_⟩
        · simp [hAt, hBt]
        · exact slope4_eq_of_eq_off_top (hext f 0)
        · intro u; exact solveDet4_eq_of_eq_off_top (hext f 0)

/-- Nonvanishing of `solveDet4` on `lower4 · k` on `H_{A=B}` when `A, B` are separated or absent. -/
theorem exists_lower_det_on_eq [Infinite K] {H : Finset (Cube.Vertex 4)} (hH : IsSubspace2D H)
    {P : MvPolynomial (Cube.Vertex 4) K} (hP : MemBracketSpan H P) (hirr : Irreducible P)
    {A B : Cube.InitialVertex 4} {k : Fin 5}
    (hok : ¬(A.1 k = false ∧ B.1 k = false) ∨
      vxor (Fin.removeNth k A.1) (Fin.removeNth k B.1) ∉ H)
    {u : Cube.Vertex 4} (hu : u ≠ top4V) :
    ∃ p : Cube.InitialData 4 K, p A = p B ∧ solveDet4 (polyFn P) u (lower4 p k) ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_solveDet4_ne_zero_of_irreducible (degreeOf_le_one_of_memBracketSpan hP)
    hirr (mem_vars_of_memBracketSpan_ne_zero hP hirr.ne_zero top4V) hu
    (mem_vars_of_memBracketSpan_ne_zero hP hirr.ne_zero u)
  obtain ⟨p, hpAB, -, hpdet⟩ := exists_lower_ext_on_eq hH hP hok f
  exact ⟨p, hpAB, by rw [hpdet]; exact hf⟩

/-- Nonvanishing of `slope4` on `lower4 · k` on `H_{A=B}` for ANY `k` with `A.1 k = false, B.1 k = false`. -/
theorem exists_lower_slope_on_eq_same [Infinite K] {H : Finset (Cube.Vertex 4)} (hH : IsSubspace2D H)
    {P : MvPolynomial (Cube.Vertex 4) K} (hP : MemBracketSpan H P) (hirr : Irreducible P)
    {A B : Cube.InitialVertex 4} (hAB : A ≠ B) {k : Fin 5}
    (hAk : A.1 k = false) (hBk : B.1 k = false) :
    ∃ p : Cube.InitialData 4 K, p A = p B ∧ slope4 (polyFn P) (lower4 p k) ≠ 0 := by
  have hab_loc : Fin.removeNth k A.1 ≠ Fin.removeNth k B.1 := fun h ↦ hAB (Subtype.ext (by
    have h1 : (Fin.insertNth k false (Fin.removeNth k A.1) : Cube.Vertex 5) = A.1 := by
      rw [← hAk, Fin.insertNth_self_removeNth]
    have h2 : (Fin.insertNth k false (Fin.removeNth k B.1) : Cube.Vertex 5) = B.1 := by
      rw [← hBk, Fin.insertNth_self_removeNth]
    rw [← h1, ← h2, h]))
  obtain ⟨f, hfab, hfsl⟩ := exists_slope4_ne_zero_on_eq hH hP hirr hab_loc
    (removeNth_ne_top4V A k hAk) (removeNth_ne_top4V B k hBk)
  refine ⟨fun w ↦ if w.1 k = false then f (Fin.removeNth k w.1) else 0,
    by simp [hAk, hBk, hfab], ?_⟩
  rw [slope4_eq_of_eq_off_top (g := f) fun v hv ↦ by
    have hlt := lower4_of_ne_top k hv
    simp only [lower4, ext0, hlt, dite_true, Fin.insertNth_apply_same, ↓reduceIte,
      Fin.removeNth_insertNth]]
  exact hfsl

/-! ## The Main Two-Path Contradiction Engine -/

/-- The initial vertex `pairVertex i j` (`i ≠ j`). -/
def pairInitVertex {i j : Fin 5} (hij : i ≠ j) : Cube.InitialVertex 4 :=
  ⟨pairVertex i j, by rw [weight_pairVertex hij]; omega⟩

/-- **Main Single-Equality Two-Path Killer Theorem** (over ANY infinite field `K`!):
If `P ∈ MemBracketSpan H` is irreducible and admits a single-equality witness `(l₁, l₂, A, B)`
with a triangular schedule `(j, u)` for `upper4 · l₂` ending at `pairInitVertex hl`, and
`upperA4 (polyFn P) l₁` does not vanish identically on `H_{A=B}`, then `¬ Consistent5 (polyFn P)`. -/
theorem not_consistent5_of_twoPath_witness [Infinite K] {H : Finset (Cube.Vertex 4)}
    (hH : IsSubspace2D H) {P : MvPolynomial (Cube.Vertex 4) K}
    (hP : MemBracketSpan H P) (hirr : Irreducible P)
    {l₁ l₂ : Fin 5} (hl : l₁ ≠ l₂)
    {A B : Cube.InitialVertex 4} (hAB : A ≠ B)
    (hAl2 : A.1 l₂ = false) (hBl2 : B.1 l₂ = false)
    (hvA : pairInitVertex hl ≠ A) (hvB : pairInitVertex hl ≠ B)
    (hAB_cos : vxor (Fin.removeNth l₂ A.1) (Fin.removeNth l₂ B.1) ∈ H)
    (hAv_cos : vxor (Fin.removeNth l₂ A.1) (Fin.removeNth l₂ (pairVertex l₁ l₂)) ∈ H)
    (hA_nontop : vxor (Fin.removeNth l₂ A.1) top4V ∉ H)
    (hother : ∀ k : Fin 5, k ≠ l₂ →
      ¬(A.1 k = false ∧ B.1 k = false) ∨ vxor (Fin.removeNth k A.1) (Fin.removeNth k B.1) ∉ H)
    (j : Fin 4 → Fin 5) (hj_ne : ∀ m, j m ≠ l₂) (hj_inj : Function.Injective j) (hj3 : j 3 = l₁)
    (u : Fin 4 → Cube.InitialVertex 4)
    (huA : ∀ m, u m ≠ A) (huB : ∀ m, u m ≠ B)
    (hul2 : ∀ m, (u m).1 l₂ = false) (huj : ∀ m, (u m).1 (j m) = false)
    (htri : ∀ m₁ m₂ : Fin 4, m₁ < m₂ → (u m₂).1 (j m₁) = true)
    (hu3 : u 3 = pairInitVertex hl)
    (hup1 : ∃ a : Cube.InitialData 4 K, a A = a B ∧
      (∀ k : Fin 5, k ≠ l₁ → slope4 (polyFn P) (lower4 a k) ≠ 0) ∧
      slope4 (polyFn P) (upper4 (polyFn P) a l₁) ≠ 0) :
    ¬ Consistent5 (polyFn P) := by
  classical
  set Q := polyFn P
  have hQ : MultiAffine4 Q := multiAffine4_of_memBracketSpan hP
  set v := pairInitVertex hl
  -- Step 1: Build `p_up2` on `H_{A=B}` via 4-step triangular Möbius induction on `upper4 · l₂`
  -- with test `G := slope4Poly Q * solveDet4Poly Q (upperW4Pos l₂ l₁)`.
  set pos₂₁ := upperW4Pos l₂ l₁
  have hpos₂₁_ne : pos₂₁ ≠ top4V := upperW4Pos_ne_top4V hl.symm
  have hG_exists : ∃ g : Cube.Vertex 4 → K,
      MvPolynomial.eval g (slope4Poly Q * solveDet4Poly Q pos₂₁) ≠ 0 := by
    have hdet_ex : ∃ f : Cube.Vertex 4 → K, solveDet4 Q pos₂₁ f ≠ 0 :=
      exists_solveDet4_ne_zero_of_irreducible (degreeOf_le_one_of_memBracketSpan hP) hirr
        (mem_vars_of_memBracketSpan_ne_zero hP hirr.ne_zero top4V) hpos₂₁_ne
        (mem_vars_of_memBracketSpan_ne_zero hP hirr.ne_zero pos₂₁)
    obtain ⟨f₁, hf₁⟩ := hdet_ex
    obtain ⟨f₂, hf₂⟩ := exists_slope4_ne_zero_of_solveDet4 hf₁
    have hp1 : slope4Poly Q ≠ 0 := CubeType.exists_eval_ne_zero_iff.mp
      ⟨f₂, by rw [eval_slope4Poly hQ]; exact hf₂⟩
    have hp2 : solveDet4Poly Q pos₂₁ ≠ 0 := CubeType.exists_eval_ne_zero_iff.mp
      ⟨f₁, by rw [eval_solveDet4Poly hQ]; exact hf₁⟩
    exact CubeType.exists_eval_ne_zero_iff.mpr (mul_ne_zero hp1 hp2)
  obtain ⟨g_init, hg_init⟩ := hG_exists
  have hG_init_eq : ∃ p : Cube.InitialData 4 K, p A = p B ∧
      ∃ r : Fin 4 → K,
        MvPolynomial.eval (update (update (update (update (upper4 Q p l₂)
          (upperW4Pos l₂ (j 0)) (r 0))
          (upperW4Pos l₂ (j 1)) (r 1))
          (upperW4Pos l₂ (j 2)) (r 2))
          (upperW4Pos l₂ (j 3)) (r 3)) (slope4Poly Q * solveDet4Poly Q pos₂₁) ≠ 0 := by
    let p_g : Cube.InitialData 4 K := fun w ↦ if w.1 l₂ = true then g_init (Fin.removeNth l₂ w.1) else 0
    refine ⟨p_g, by simp [p_g, hAl2, hBl2], fun m ↦ g_init (upperW4Pos l₂ (j m)), ?_⟩
    set g' := update (update (update (update (upper4 Q p_g l₂)
      (upperW4Pos l₂ (j 0)) (g_init (upperW4Pos l₂ (j 0))))
      (upperW4Pos l₂ (j 1)) (g_init (upperW4Pos l₂ (j 1))))
      (upperW4Pos l₂ (j 2)) (g_init (upperW4Pos l₂ (j 2))))
      (upperW4Pos l₂ (j 3)) (g_init (upperW4Pos l₂ (j 3)))
    have hg'_off : ∀ w : Cube.Vertex 4, w ≠ top4V → g' w = g_init w := by
      intro w hw
      by_cases h3 : w = upperW4Pos l₂ (j 3)
      · subst h3; simp [g']
      · by_cases h2 : w = upperW4Pos l₂ (j 2)
        · subst h2; simp [g', h3]
        · by_cases h1 : w = upperW4Pos l₂ (j 1)
          · subst h1; simp [g', h2, h3]
          · by_cases h0 : w = upperW4Pos l₂ (j 0)
            · subst h0; simp [g', h1, h2, h3]
            · simp only [g', update_of_ne h3, update_of_ne h2, update_of_ne h1, update_of_ne h0]
              rcases weight_cases (Fin.insertNth l₂ true w) with hw3 | hw4 | hw5
              · simp [upper4, ext1, hw3, p_g]
              · exfalso
                have hm_ne : missCoord (Fin.insertNth l₂ true w) ≠ l₂ :=
                  (missCoord_insertNth_true_ne l₂ w).resolve_right (not_not.mpr hw4)
                have hcard : Fintype.card {x : Fin 5 // x ≠ l₂} = 4 := by fin_cases l₂ <;> decide
                have hsurj : Function.Surjective (fun m : Fin 4 ↦ (⟨j m, hj_ne m⟩ : {x : Fin 5 // x ≠ l₂})) :=
                  ((Fintype.bijective_iff_injective_and_card _).mpr
                    ⟨fun m₁ m₂ h ↦ hj_inj (Subtype.ext_iff.mp h), by rw [hcard, Fintype.card_fin]⟩).2
                obtain ⟨m, hm⟩ := hsurj ⟨_, hm_ne⟩
                have hm' : j m = missCoord (Fin.insertNth l₂ true w) := congrArg Subtype.val hm
                have hw_pos : w = upperW4Pos l₂ (j m) := by
                  have h1' : (Fin.insertNth l₂ true w : Cube.Vertex 5) =
                      Fin.insertNth (α := fun _ ↦ Bool) (j m) false top4V := by
                    rw [hm']; exact eq_insertNth_missCoord _ hw4
                  rw [← insertNth_true_upperW4Pos (hj_ne m).symm] at h1'
                  exact insertNth_bool_inj l₂ true h1'
                fin_cases m
                · exact h0 hw_pos
                · exact h1 hw_pos
                · exact h2 hw_pos
                · exact h3 hw_pos
              · exact absurd ((insertNth_eq_top5_iff l₂ true w).mp hw5).2 hw
    rw [map_mul, eval_slope4Poly hQ, eval_solveDet4Poly hQ,
      slope4_eq_of_eq_off_top hg'_off, solveDet4_eq_of_eq_off_top hg'_off]
    simpa only [map_mul, eval_slope4Poly hQ, eval_solveDet4Poly hQ] using hg_init
  obtain ⟨p_up2, hp2AB, hp2_low_m, hp2_det1, hp2_G⟩ :=
    exists_on_eq_triangular_upper4 hQ hAB j hj_ne hj_inj u huA huB hul2 huj htri
      (fun m ↦ exists_lower_det_on_eq hH hP hirr (hother (j m) (hj_ne m))
        (removeNth_ne_top4V (u m) (j m) (huj m))) hG_init_eq
  rw [map_mul, eval_slope4Poly hQ, eval_solveDet4Poly hQ] at hp2_G
  have hp2_low_ne : ∀ k : Fin 5, k ≠ l₂ → slope4 Q (lower4 p_up2 k) ≠ 0 := by
    intro k hk
    have hcard : Fintype.card {x : Fin 5 // x ≠ l₂} = 4 := by fin_cases l₂ <;> decide
    have hsurj : Function.Surjective (fun m : Fin 4 ↦ (⟨j m, hj_ne m⟩ : {x : Fin 5 // x ≠ l₂})) :=
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun m₁ m₂ h ↦ hj_inj (Subtype.ext_iff.mp h), by rw [hcard, Fintype.card_fin]⟩).2
    obtain ⟨m, hm⟩ := hsurj ⟨k, hk⟩
    have hm' : j m = k := congrArg Subtype.val hm
    rw [← hm']
    exact hp2_low_m m
  -- Step 2: Combine all required polynomials into ONE point `a₀` on `H_{A=B}`!
  have hlow_all : ∀ k ∈ (Finset.univ : Finset (Fin 5)),
      ∃ p : Cube.InitialData 4 K, p A = p B ∧ MvPolynomial.eval p (lowerA4 Q k) ≠ 0 := by
    intro k _
    by_cases hk : k = l₂
    · subst hk
      obtain ⟨p, hpAB, hpsl⟩ := exists_lower_slope_on_eq_same hH hP hirr hAB hAl2 hBl2
      exact ⟨p, hpAB, by rw [eval_lowerA4 hQ]; exact hpsl⟩
    · exact ⟨p_up2, hp2AB, by rw [eval_lowerA4 hQ]; exact hp2_low_ne k hk⟩
  obtain ⟨p_low, hp_lowAB, hp_low⟩ := exists_on_eq_finset hAB Finset.univ (lowerA4 Q) hlow_all
  have hup1_poly : ∃ p : Cube.InitialData 4 K, p A = p B ∧ MvPolynomial.eval p (upperA4 Q l₁) ≠ 0 := by
    obtain ⟨a, haAB, halow, hasl⟩ := hup1
    refine ⟨a, haAB, ?_⟩
    rw [eval_upperA4_of_ne hQ a halow]
    exact mul_ne_zero (upperScale4_ne_zero_of_ne hQ a halow) hasl
  have hup2_poly : ∃ p : Cube.InitialData 4 K, p A = p B ∧
      MvPolynomial.eval p (upperA4 Q l₂ * lowerDetPoly Q l₁ (Fin.removeNth l₁ v.1) *
        upperDet4Poly Q l₂ pos₂₁) ≠ 0 := by
    refine ⟨p_up2, hp2AB, ?_⟩
    rw [map_mul, map_mul, eval_upperA4_of_ne hQ p_up2 hp2_low_ne,
      eval_lowerDetPoly hQ, eval_upperDet4Poly_of_ne hQ p_up2 hp2_low_ne hpos₂₁_ne]
    refine mul_ne_zero (mul_ne_zero
      (mul_ne_zero (upperScale4_ne_zero_of_ne hQ p_up2 hp2_low_ne) (left_ne_zero_of_mul hp2_G)) ?_)
      (mul_ne_zero (pow_ne_zero 2 (upperDet4Scale_ne_zero_of_ne hQ p_up2 hp2_low_ne pos₂₁))
        (right_ne_zero_of_mul hp2_G))
    rw [← hj3, ← hu3]; exact hp2_det1
  obtain ⟨p_u, hp_uAB, hp_u1, hp_u2⟩ := exists_on_eq_mul hAB hup1_poly hup2_poly
  obtain ⟨a₀, ha₀AB, ha₀_low_prod, ha₀_u⟩ :=
    exists_on_eq_mul hAB ⟨p_low, hp_lowAB, by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr hp_low⟩
      ⟨p_u, hp_uAB, by rw [map_mul]; exact mul_ne_zero hp_u1 hp_u2⟩
  rw [map_prod] at ha₀_low_prod
  rw [map_mul, map_mul, map_mul] at ha₀_u
  have ha₀_low (k : Fin 5) : slope4 Q (lower4 a₀ k) ≠ 0 := by
    rw [← eval_lowerA4 hQ]
    exact (Finset.prod_ne_zero_iff.mp ha₀_low_prod) k (Finset.mem_univ k)
  have ha₀_up1 : slope4 Q (upper4 Q a₀ l₁) ≠ 0 := by
    have h := left_ne_zero_of_mul ha₀_u
    rw [eval_upperA4 hQ a₀ ha₀_low] at h
    exact right_ne_zero_of_mul h
  have ha₀_up2_poly : MvPolynomial.eval a₀ (upperA4 Q l₂) ≠ 0 :=
    left_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul ha₀_u))
  have ha₀_up2 : slope4 Q (upper4 Q a₀ l₂) ≠ 0 := by
    rw [eval_upperA4 hQ a₀ ha₀_low] at ha₀_up2_poly
    exact right_ne_zero_of_mul ha₀_up2_poly
  have ha₀_det1 : solveDet4 Q (Fin.removeNth l₁ v.1) (lower4 a₀ l₁) ≠ 0 := by
    rw [← eval_lowerDetPoly hQ]
    exact right_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul ha₀_u))
  have ha₀_det2 : solveDet4 Q pos₂₁ (upper4 Q a₀ l₂) ≠ 0 := by
    have h := right_ne_zero_of_mul (right_ne_zero_of_mul ha₀_u)
    rw [eval_upperDet4Poly_of_ne hQ a₀ (fun k _ ↦ ha₀_low k) hpos₂₁_ne] at h
    exact right_ne_zero_of_mul h
  -- Step 3: Vary ONLY `z := a(v)` starting from `a₀`!
  let a_of (z : K) : Cube.InitialData 4 K := update a₀ v z
  have hv_l1 : v.1 l₁ = false := by simp [v, pairInitVertex, pairVertex]
  have hv_l2 : v.1 l₂ = false := by simp [v, pairInitVertex, pairVertex]
  have hv_other (k : Fin 5) (hk1 : k ≠ l₁) (hk2 : k ≠ l₂) : v.1 k = true :=
    pairVertex_apply_of_ne hk1 hk2
  let bad : Set K := {a₀ v} ∪
    {z : K | MvPolynomial.eval (a_of z) (lowerA4 Q l₁) = 0} ∪
    {z : K | MvPolynomial.eval (a_of z) (lowerA4 Q l₂) = 0} ∪
    {z : K | MvPolynomial.eval (a_of z) (upperA4 Q l₂) = 0}
  have hbad_fin : bad.Finite :=
    (((Set.finite_singleton _).union
      (finite_eval_update_eq_zero (by rw [eval_lowerA4 hQ]; exact ha₀_low l₁) v)).union
      (finite_eval_update_eq_zero (by rw [eval_lowerA4 hQ]; exact ha₀_low l₂) v)).union
      (finite_eval_update_eq_zero ha₀_up2_poly v)
  obtain ⟨z₂, hz₂⟩ := (Set.infinite_univ.sdiff hbad_fin).nonempty
  simp only [Set.mem_sdiff, Set.mem_univ, true_and, bad, Set.mem_union, Set.mem_singleton_iff,
    Set.mem_ofPred_eq, not_or] at hz₂
  obtain ⟨⟨⟨hz₂_ne, hz₂_l1⟩, hz₂_l2⟩, hz₂_up2⟩ := hz₂
  set a₂ := a_of z₂
  have ha₂_low (k : Fin 5) : slope4 Q (lower4 a₂ k) ≠ 0 := by
    by_cases hk1 : k = l₁
    · subst hk1; rw [← eval_lowerA4 hQ]; exact hz₂_l1
    · by_cases hk2 : k = l₂
      · subst hk2; rw [← eval_lowerA4 hQ]; exact hz₂_l2
      · rw [lower4_update_of_true a₀ v z₂ k (hv_other k hk1 hk2)]; exact ha₀_low k
  have ha₂_up2 : slope4 Q (upper4 Q a₂ l₂) ≠ 0 := by
    rw [eval_upperA4 hQ a₂ ha₂_low] at hz₂_up2
    exact right_ne_zero_of_mul hz₂_up2
  -- Key Fact A: `upper4 Q a₂ l₁ = upper4 Q a₀ l₁` (by non-top coset collapse on `lower4 · l₂`!)
  have hup1_same : upper4 Q a₂ l₁ = upper4 Q a₀ l₁ := by
    refine upper4_eq_of_eq_on_true_and_lowerVal ?_ ?_
    · intro w hwl1
      have hne : w ≠ v := fun h ↦ by rw [h, hv_l1] at hwl1; exact Bool.false_ne_true hwl1
      exact update_of_ne hne z₂ a₀
    · intro k hkl1
      by_cases hk2 : k = l₂
      · rw [hk2]
        unfold lowerVal4
        rw [lower4_update_initial a₀ v z₂ l₂ hv_l2]
        have hab_loc : Fin.removeNth l₂ A.1 ≠ Fin.removeNth l₂ B.1 := fun h ↦ hAB (Subtype.ext (by
          have h1 : (Fin.insertNth l₂ false (Fin.removeNth l₂ A.1) : Cube.Vertex 5) = A.1 := by
            rw [← hAl2, Fin.insertNth_self_removeNth]
          have h2 : (Fin.insertNth l₂ false (Fin.removeNth l₂ B.1) : Cube.Vertex 5) = B.1 := by
            rw [← hBl2, Fin.insertNth_self_removeNth]
          rw [← h1, ← h2, h]))
        have hav_loc : Fin.removeNth l₂ A.1 ≠ Fin.removeNth l₂ v.1 := fun h ↦ hvA.symm (Subtype.ext (by
          have h1 : (Fin.insertNth l₂ false (Fin.removeNth l₂ A.1) : Cube.Vertex 5) = A.1 := by
            rw [← hAl2, Fin.insertNth_self_removeNth]
          have h2 : (Fin.insertNth l₂ false (Fin.removeNth l₂ v.1) : Cube.Vertex 5) = v.1 := by
            rw [← hv_l2, Fin.insertNth_self_removeNth]
          rw [← h1, ← h2, h]))
        have hbv_loc : Fin.removeNth l₂ B.1 ≠ Fin.removeNth l₂ v.1 := fun h ↦ hvB.symm (Subtype.ext (by
          have h1 : (Fin.insertNth l₂ false (Fin.removeNth l₂ B.1) : Cube.Vertex 5) = B.1 := by
            rw [← hBl2, Fin.insertNth_self_removeNth]
          have h2 : (Fin.insertNth l₂ false (Fin.removeNth l₂ v.1) : Cube.Vertex 5) = v.1 := by
            rw [← hv_l2, Fin.insertNth_self_removeNth]
          rw [← h1, ← h2, h]))
        have hlow_ab : lower4 a₀ l₂ (Fin.removeNth l₂ A.1) = lower4 a₀ l₂ (Fin.removeNth l₂ B.1) := by
          have h1 : (Fin.insertNth l₂ false (Fin.removeNth l₂ A.1) : Cube.Vertex 5) = A.1 := by
            rw [← hAl2, Fin.insertNth_self_removeNth]
          have h2 : (Fin.insertNth l₂ false (Fin.removeNth l₂ B.1) : Cube.Vertex 5) = B.1 := by
            rw [← hBl2, Fin.insertNth_self_removeNth]
          simp only [lower4, ext0, h1, h2, A.2, B.2, dite_true, ha₀AB]
        exact solve4_update_eq_of_sameCoset_eq hH hP hab_loc hav_loc hbv_loc hAB_cos hAv_cos
          hA_nontop hlow_ab z₂ (ha₀_low l₂) (by rw [← lower4_update_initial a₀ v z₂ l₂ hv_l2]; exact ha₂_low l₂)
      · unfold lowerVal4
        rw [lower4_update_of_true a₀ v z₂ k (hv_other k hkl1 hk2)]
  -- Key Fact B: `top4 Q a₂ l₂ ≠ top4 Q a₀ l₂` (by Möbius injectivity on `lower4 · l₁` and `upper4 · l₂`!)
  have hl1_ne : lowerVal4 Q a₂ l₁ ≠ lowerVal4 Q a₀ l₁ := by
    intro heq
    apply hz₂_ne
    have h1 : lower4 a₀ l₁ = update (lower4 a₀ l₁) (Fin.removeNth l₁ v.1) (a₀ v) := by
      rw [← lower4_update_initial a₀ v (a₀ v) l₁ hv_l1, update_eq_self]
    have h2 : lower4 a₂ l₁ = update (lower4 a₀ l₁) (Fin.removeNth l₁ v.1) z₂ :=
      lower4_update_initial a₀ v z₂ l₁ hv_l1
    unfold lowerVal4 at heq
    rw [h2] at heq
    conv_rhs at heq => rw [h1]
    exact mobius_inj_of_solveDet4 hQ (removeNth_ne_top4V v l₁ hv_l1) ha₀_det1
      (by rw [← h2]; exact ha₂_low l₁) (by rw [← h1]; exact ha₀_low l₁) heq
  have hup2_upd : upper4 Q a₂ l₂ = update (upper4 Q a₀ l₂) pos₂₁ (lowerVal4 Q a₂ l₁) := by
    funext w
    by_cases hwp : w = pos₂₁
    · subst hwp
      rw [update_self, upper4_apply_upperW4Pos Q a₂ hl.symm]
    · rw [update_of_ne hwp]
      rcases weight_cases (Fin.insertNth l₂ true w) with hw3 | hw4 | hw5
      · have hne : (⟨Fin.insertNth l₂ true w, hw3⟩ : Cube.InitialVertex 4) ≠ v := fun h ↦ by
          have := congrFun (congrArg Subtype.val h) l₂
          simp [hv_l2] at this
        simp only [upper4, ext1, hw3, dite_true, a₂, a_of, update_of_ne hne]
      · have hmk2 : missCoord (Fin.insertNth l₂ true w) ≠ l₂ :=
          (missCoord_insertNth_true_ne l₂ w).resolve_right (not_not.mpr hw4)
        have hmk1 : missCoord (Fin.insertNth l₂ true w) ≠ l₁ := fun h ↦ hwp (by
          have h1' : (Fin.insertNth l₂ true w : Cube.Vertex 5) =
              Fin.insertNth (α := fun _ ↦ Bool) l₁ false top4V := by
            rw [← h]; exact eq_insertNth_missCoord _ hw4
          rw [← insertNth_true_upperW4Pos hl.symm] at h1'
          exact insertNth_bool_inj l₂ true h1')
        simp only [upper4, ext1, hw4, lt_irrefl, dite_false, ↓reduceIte, lowerVal4]
        rw [lower4_update_of_true a₀ v z₂ _ (hv_other _ hmk1 hmk2)]
      · simp [upper4, hw5, ext1_top5]
  have htop_ne : top4 Q a₂ l₂ ≠ top4 Q a₀ l₂ := by
    intro heq
    apply hl1_ne
    have h1 : upper4 Q a₀ l₂ = update (upper4 Q a₀ l₂) pos₂₁ (lowerVal4 Q a₀ l₁) := by
      rw [← upper4_apply_upperW4Pos Q a₀ hl.symm, update_eq_self]
    unfold top4 at heq
    rw [hup2_upd] at heq
    conv_rhs at heq => rw [h1]
    exact mobius_inj_of_solveDet4 hQ hpos₂₁_ne ha₀_det2
      (by rw [← hup2_upd]; exact ha₂_up2) (by rw [← h1]; exact ha₀_up2) heq
  -- Step 4: Consistency forces `upper4 Q a₀ l₁` to vanish at BOTH `top4 Q a₀ l₂` and `top4 Q a₂ l₂`!
  intro hc
  have hC : crossPoly4 Q l₁ l₂ = 0 := crossPoly4_eq_zero_of_consistent5 hQ hc l₁ l₂
  have hroot0 : Q (update (upper4 Q a₀ l₁) top4V (top4 Q a₀ l₂)) = 0 :=
    ConstantLayer.upper_eq_zero_of_cross hQ ha₀_low ha₀_up2 l₁ hC
  have hroot2 : Q (update (upper4 Q a₀ l₁) top4V (top4 Q a₂ l₂)) = 0 := by
    rw [← hup1_same]
    exact ConstantLayer.upper_eq_zero_of_cross hQ ha₂_low ha₂_up2 l₁ hC
  have hlin (t : K) : Q (update (upper4 Q a₀ l₁) top4V t) =
      Q (update (upper4 Q a₀ l₁) top4V 0) + t * slope4 Q (upper4 Q a₀ l₁) := by
    rw [hQ, slope4]
  apply ha₀_up1
  apply mul_left_cancel₀ (sub_ne_zero.mpr htop_ne)
  linear_combination (hlin (top4 Q a₂ l₂)).symm.trans hroot2 -
    ((hlin (top4 Q a₀ l₂)).symm.trans hroot0)

/-! ## Case 1: The 33 standard subspaces (lower-facet extension + 3-step Möbius induction) -/

/-- **Proving `(P2)` (`upperA4 Q l₁ ≠ 0` on `H_{A=B}`) for all 33 standard subspaces**. -/
theorem exists_upper_l1_of_facet_witness [Infinite K] {H : Finset (Cube.Vertex 4)}
    (hH : IsSubspace2D H) {P : MvPolynomial (Cube.Vertex 4) K}
    (hP : MemBracketSpan H P) (hirr : Irreducible P)
    {l₁ l₂ : Fin 5} (hl : l₁ ≠ l₂)
    {A B : Cube.InitialVertex 4} (hAB : A ≠ B)
    (hAl2 : A.1 l₂ = false) (hBl2 : B.1 l₂ = false)
    (hother : ∀ k : Fin 5, k ≠ l₂ →
      ¬(A.1 k = false ∧ B.1 k = false) ∨ vxor (Fin.removeNth k A.1) (Fin.removeNth k B.1) ∉ H)
    {k₂ : Fin 4} (hk2 : l₁.succAbove k₂ = l₂) (hflip : ∃ h ∈ H, h k₂ = true)
    (hup1_no_same : ¬(A.1 l₁ = true ∧ B.1 l₁ = true ∧
      vxor (Fin.removeNth l₁ A.1) (Fin.removeNth l₁ B.1) ∈ H))
    (j3 : Fin 3 → Fin 5) (hj3_ne1 : ∀ m, j3 m ≠ l₁) (hj3_ne2 : ∀ m, j3 m ≠ l₂)
    (hj3_inj : Function.Injective j3)
    (u3 : Fin 3 → Cube.InitialVertex 4)
    (hu3A : ∀ m, u3 m ≠ A) (hu3B : ∀ m, u3 m ≠ B)
    (hu3l1 : ∀ m, (u3 m).1 l₁ = false) (hu3l2 : ∀ m, (u3 m).1 l₂ = true)
    (hu3j : ∀ m, (u3 m).1 (j3 m) = false)
    (hu3_indep : ∀ m₁ m₂ : Fin 3, m₁ ≠ m₂ → (u3 m₂).1 (j3 m₁) = true) :
    ∃ a : Cube.InitialData 4 K, a A = a B ∧
      (∀ k : Fin 5, k ≠ l₁ → slope4 (polyFn P) (lower4 a k) ≠ 0) ∧
      slope4 (polyFn P) (upper4 (polyFn P) a l₁) ≠ 0 := by
  classical
  set Q := polyFn P
  have hQ : MultiAffine4 Q := multiAffine4_of_memBracketSpan hP
  -- Step A: Collect all pairs `(w₁, w₂)` of distinct initial vertices in `{x_{l₁}=1, x_{l₂}=0}`
  -- in the same coset of `H` in `upper4 · l₁`, and pick `p_base` on `H_{A=B}` separating all of them
  -- while also having `slope4 Q (lower4 p_base l₂) ≠ 0`!
  let badPairs : Finset (Cube.InitialVertex 4 × Cube.InitialVertex 4) :=
    Finset.univ.filter fun pr ↦
      pr.1 ≠ pr.2 ∧ pr.1.1 l₁ = true ∧ pr.1.1 l₂ = false ∧
      pr.2.1 l₁ = true ∧ pr.2.1 l₂ = false ∧
      vxor (Fin.removeNth l₁ pr.1.1) (Fin.removeNth l₁ pr.2.1) ∈ H
  have hpair_nz : ∀ pr ∈ badPairs, ∃ p : Cube.InitialData 4 K, p A = p B ∧
      MvPolynomial.eval p (X pr.1 - X pr.2 : MvPolynomial (Cube.InitialVertex 4) K) ≠ 0 := by
    intro pr hpr
    simp only [badPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hpr
    obtain ⟨hne, h1l1, -, h2l1, -, hcos⟩ := hpr
    have hnotAB : ¬((pr.1 = A ∧ pr.2 = B) ∨ (pr.1 = B ∧ pr.2 = A)) := by
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hup1_no_same ⟨h1l1, h2l1, hcos⟩
      · exact hup1_no_same ⟨h2l1, h1l1, by rw [vxor_comm]; exact hcos⟩
    push Not at hnotAB
    -- Set `p w = 1` on `{pr.1}` (and `B` if `pr.1 = A`, or `A` if `pr.1 = B`), `0` elsewhere!
    by_cases h1A : pr.1 = A
    · have h2A : pr.2 ≠ A := fun h ↦ hne (h1A.trans h.symm)
      have h2B : pr.2 ≠ B := fun h ↦ hnotAB.1 h1A h
      refine ⟨fun w ↦ if w = A ∨ w = B then 1 else 0, by simp, ?_⟩
      simp [h1A, h2A, h2B]
    · by_cases h1B : pr.1 = B
      · have h2A : pr.2 ≠ A := fun h ↦ hnotAB.2 h1B h
        have h2B : pr.2 ≠ B := fun h ↦ hne (h1B.trans h.symm)
        refine ⟨fun w ↦ if w = A ∨ w = B then 1 else 0, by simp, ?_⟩
        simp [h1B, h2A, h2B]
      · refine ⟨fun w ↦ if w = pr.1 then 1 else 0, by simp [Ne.symm h1A, Ne.symm h1B], ?_⟩
        simp [hne.symm]
  obtain ⟨p_sep, hp_sepAB, hp_sep⟩ :=
    exists_on_eq_finset hAB badPairs (fun pr ↦ X pr.1 - X pr.2) hpair_nz
  obtain ⟨p_sl, hp_slAB, hp_sl⟩ := exists_lower_slope_on_eq_same hH hP hirr hAB hAl2 hBl2
  obtain ⟨p_base, hp_baseAB, hp_base_sl, hp_base_sep⟩ :=
    exists_on_eq_mul hAB ⟨p_sl, hp_slAB, by rw [eval_lowerA4 hQ]; exact hp_sl⟩
      ⟨p_sep, hp_sepAB, by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr hp_sep⟩
  rw [eval_lowerA4 hQ] at hp_base_sl
  rw [map_prod] at hp_base_sep
  -- Step B: Define `c` on `{v : Cube.Vertex 4 // v k₂ = false}` as `upper4 Q p_base l₁` and apply
  -- `exists_slope4_ne_zero_of_fixed_facet` with `r_bad := upperW4Pos l₁ l₂`!
  let c : {v : Cube.Vertex 4 // v k₂ = false} → K := fun v ↦ upper4 Q p_base l₁ v.1
  have huniq : ∃ r_bad : Cube.Vertex 4, ∀ u v : {v : Cube.Vertex 4 // v k₂ = false},
      u ≠ v → vxor u.1 v.1 ∈ H → c u = c v → vxor u.1 r_bad ∈ H := by
    refine ⟨upperW4Pos l₁ l₂, fun u v huv hcos hceq ↦ ?_⟩
    by_cases hu : u.1 = upperW4Pos l₁ l₂
    · rw [hu, vxor_self]; exact hH.1
    · by_cases hv : v.1 = upperW4Pos l₁ l₂
      · rwa [hv] at hcos
      · exfalso
        have hlt_of (w : {v : Cube.Vertex 4 // v k₂ = false}) (hw : w.1 ≠ upperW4Pos l₁ l₂) :
            Cube.weight (Fin.insertNth l₁ true w.1) < 4 := by
          rcases weight_cases (Fin.insertNth l₁ true w.1) with h3 | h4 | h5
          · exact h3
          · exfalso; apply hw
            have hwk2 : (Fin.insertNth l₁ true w.1 : Cube.Vertex 5) l₂ = false := by
              rw [← hk2, Fin.insertNth_apply_succAbove]; exact w.2
            have hm : missCoord (Fin.insertNth l₁ true w.1) = l₂ := by
              have heq := eq_insertNth_missCoord _ h4
              by_contra hne
              have := congrFun heq l₂
              rw [hwk2] at this
              obtain ⟨k', hk'⟩ := Fin.exists_succAbove_eq (Ne.symm hne)
              rw [← hk', Fin.insertNth_apply_succAbove] at this
              exact Bool.false_ne_true this
            have h1' : (Fin.insertNth l₁ true w.1 : Cube.Vertex 5) =
                Fin.insertNth (α := fun _ ↦ Bool) l₂ false top4V := by
              rw [← hm]; exact eq_insertNth_missCoord _ h4
            rw [← insertNth_true_upperW4Pos hl] at h1'
            exact insertNth_bool_inj l₁ true h1'
          · exfalso
            have := congrFun h5 l₂
            rw [← hk2, Fin.insertNth_apply_succAbove, w.2] at this
            exact Bool.false_ne_true this
        let w₁ : Cube.InitialVertex 4 := ⟨Fin.insertNth l₁ true u.1, hlt_of u hu⟩
        let w₂ : Cube.InitialVertex 4 := ⟨Fin.insertNth l₁ true v.1, hlt_of v hv⟩
        have hwne : w₁ ≠ w₂ := fun h ↦ huv (Subtype.ext (insertNth_bool_inj l₁ true (congrArg Subtype.val h)))
        have hmem : (w₁, w₂) ∈ badPairs := by
          simp only [badPairs, Finset.mem_filter, Finset.mem_univ, true_and, w₁, w₂]
          refine ⟨hwne, Fin.insertNth_apply_same _ _ _, ?_, Fin.insertNth_apply_same _ _ _, ?_, ?_⟩
          · rw [← hk2, Fin.insertNth_apply_succAbove]; exact u.2
          · rw [← hk2, Fin.insertNth_apply_succAbove]; exact v.2
          · simpa only [Fin.removeNth_insertNth] using hcos
        have hnz := (Finset.prod_ne_zero_iff.mp hp_base_sep) (w₁, w₂) hmem
        simp only [map_sub, eval_X, sub_ne_zero] at hnz
        apply hnz
        simpa only [c, upper4, ext1, w₁, w₂, hlt_of u hu, hlt_of v hv, dite_true] using hceq
  obtain ⟨f, hf_ext, hf_sl⟩ := exists_slope4_ne_zero_of_fixed_facet hH hP hirr hflip c huniq
  -- Step C: Build `p_init` by updating `{x_{l₁}=1, x_{l₂}=1}` in `p_base` to `f`, and apply
  -- `exists_on_eq_three_upper` with `G = slope4Poly Q`!
  let p_init : Cube.InitialData 4 K := fun w ↦
    if w.1 l₁ = true ∧ w.1 l₂ = true then f (Fin.removeNth l₁ w.1) else p_base w
  have hp_init_AB : p_init A = p_init B := by
    simp [p_init, hAl2, hBl2, hp_baseAB]
  have hp_init_l2 : lower4 p_init l₂ = lower4 p_base l₂ := by
    funext v
    simp only [lower4, ext0]
    split_ifs with h
    · simp [p_init]
    · rfl
  have hG_init : ∃ p : Cube.InitialData 4 K, p A = p B ∧
      slope4 Q (lower4 p l₂) ≠ 0 ∧
      ∃ r : Fin 3 → K,
        MvPolynomial.eval (update (update (update (upper4 Q p l₁)
          (upperW4Pos l₁ (j3 0)) (r 0))
          (upperW4Pos l₁ (j3 1)) (r 1))
          (upperW4Pos l₁ (j3 2)) (r 2)) (slope4Poly Q) ≠ 0 := by
    refine ⟨p_init, hp_init_AB, by rw [hp_init_l2]; exact hp_base_sl,
      fun m ↦ f (upperW4Pos l₁ (j3 m)), ?_⟩
    rw [eval_slope4Poly hQ]
    set g' := update (update (update (upper4 Q p_init l₁)
      (upperW4Pos l₁ (j3 0)) (f (upperW4Pos l₁ (j3 0))))
      (upperW4Pos l₁ (j3 1)) (f (upperW4Pos l₁ (j3 1))))
      (upperW4Pos l₁ (j3 2)) (f (upperW4Pos l₁ (j3 2)))
    have hg'_off : ∀ v : Cube.Vertex 4, v ≠ top4V → g' v = f v := by
      intro v hv
      by_cases h2 : v = upperW4Pos l₁ (j3 2)
      · subst h2; simp [g']
      · by_cases h1 : v = upperW4Pos l₁ (j3 1)
        · subst h1; simp [g', h2]
        · by_cases h0 : v = upperW4Pos l₁ (j3 0)
          · subst h0; simp [g', h1, h2]
          · simp only [g', update_of_ne h2, update_of_ne h1, update_of_ne h0]
            rcases weight_cases (Fin.insertNth l₁ true v) with hw3 | hw4 | hw5
            · by_cases hvk2 : v k₂ = false
              · have h1 := hf_ext v hvk2
                have hvk2' : (Fin.insertNth l₁ true v : Cube.Vertex 5) l₂ = false := by
                  rw [← hk2, Fin.insertNth_apply_succAbove]; exact hvk2
                simp only [upper4, ext1, hw3, dite_true, p_init, hvk2', Bool.false_eq_true,
                  and_false, ↓reduceIte]
                simpa only [c, upper4, ext1, hw3, dite_true] using h1.symm
              · have hvk2t : v k₂ = true := Bool.eq_true_of_not_eq_false hvk2
                have hvk2' : (Fin.insertNth l₁ true v : Cube.Vertex 5) l₂ = true := by
                  rw [← hk2, Fin.insertNth_apply_succAbove]; exact hvk2t
                simp [upper4, ext1, hw3, p_init, hvk2']
            · have hm1 : missCoord (Fin.insertNth l₁ true v) ≠ l₁ :=
                (missCoord_insertNth_true_ne l₁ v).resolve_right (not_not.mpr hw4)
              by_cases hm2 : missCoord (Fin.insertNth l₁ true v) = l₂
              · have hv_pos2 : v = upperW4Pos l₁ l₂ := by
                  have h1' : (Fin.insertNth l₁ true v : Cube.Vertex 5) =
                      Fin.insertNth (α := fun _ ↦ Bool) l₂ false top4V := by
                    rw [← hm2]; exact eq_insertNth_missCoord _ hw4
                  rw [← insertNth_true_upperW4Pos hl] at h1'
                  exact insertNth_bool_inj l₁ true h1'
                have hvk2 : v k₂ = false := by
                  have h := congrFun (insertNth_true_upperW4Pos hl) l₂
                  rw [Fin.insertNth_apply_same] at h
                  conv_lhs at h => rw [← hk2]
                  rw [Fin.insertNth_apply_succAbove] at h
                  rw [hv_pos2, ← hk2]; exact h
                have h1 := hf_ext v hvk2
                rw [hv_pos2, upper4_apply_upperW4Pos Q p_init hl, lowerVal4, hp_init_l2]
                simpa only [c, hv_pos2, upper4_apply_upperW4Pos Q p_base hl, lowerVal4] using h1.symm
              · exfalso
                have hcard : Fintype.card {x : Fin 5 // x ≠ l₁ ∧ x ≠ l₂} = 3 := by
                  revert hl; fin_cases l₁ <;> fin_cases l₂ <;> decide
                have hsurj : Function.Surjective
                    (fun m : Fin 3 ↦ (⟨j3 m, ⟨hj3_ne1 m, hj3_ne2 m⟩⟩ : {x : Fin 5 // x ≠ l₁ ∧ x ≠ l₂})) :=
                  ((Fintype.bijective_iff_injective_and_card _).mpr
                    ⟨fun m₁ m₂ h ↦ hj3_inj (Subtype.ext_iff.mp h), by rw [hcard, Fintype.card_fin]⟩).2
                obtain ⟨m, hm⟩ := hsurj ⟨_, hm1, hm2⟩
                have hm' : j3 m = missCoord (Fin.insertNth l₁ true v) := congrArg Subtype.val hm
                have hv_pos : v = upperW4Pos l₁ (j3 m) := by
                  have h1' : (Fin.insertNth l₁ true v : Cube.Vertex 5) =
                      Fin.insertNth (α := fun _ ↦ Bool) (j3 m) false top4V := by
                    rw [hm']; exact eq_insertNth_missCoord _ hw4
                  rw [← insertNth_true_upperW4Pos (hj3_ne1 m).symm] at h1'
                  exact insertNth_bool_inj l₁ true h1'
                fin_cases m
                · exact h0 hv_pos
                · exact h1 hv_pos
                · exact h2 hv_pos
            · exact absurd ((insertNth_eq_top5_iff l₁ true v).mp hw5).2 hv
    rw [slope4_eq_of_eq_off_top hg'_off]
    exact hf_sl
  obtain ⟨a, haAB, hal2, ha3, hasl⟩ :=
    exists_on_eq_three_upper hQ hAB hl j3 hj3_ne1 hj3_ne2 hj3_inj u3 hu3A hu3B hu3l1 hu3l2 hu3j
      hu3_indep
      (fun m ↦ exists_lower_det_on_eq hH hP hirr (hother (j3 m) (hj3_ne2 m))
        (removeNth_ne_top4V (u3 m) (j3 m) (hu3j m)))
      (slope4Poly_affine hQ _) hG_init
  rw [eval_slope4Poly hQ] at hasl
  refine ⟨a, haAB, ?_, hasl⟩
  intro k hk1
  by_cases hk2' : k = l₂
  · subst hk2'; exact hal2
  · have hcard : Fintype.card {x : Fin 5 // x ≠ l₁ ∧ x ≠ l₂} = 3 := by
      revert hl; fin_cases l₁ <;> fin_cases l₂ <;> decide
    have hsurj : Function.Surjective
        (fun m : Fin 3 ↦ (⟨j3 m, ⟨hj3_ne1 m, hj3_ne2 m⟩⟩ : {x : Fin 5 // x ≠ l₁ ∧ x ≠ l₂})) :=
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun m₁ m₂ h ↦ hj3_inj (Subtype.ext_iff.mp h), by rw [hcard, Fintype.card_fin]⟩).2
    obtain ⟨m, hm⟩ := hsurj ⟨k, hk1, hk2'⟩
    have hm' : j3 m = k := congrArg Subtype.val hm
    rw [← hm']
    exact ha3 m

/-! ## Case 2: The facet-split subspace `H₀₃₅₆ = {0, 3, 5, 6}` -/

/-- Helper: bitmask `n : ℕ` (`0..15`) to `Cube.Vertex 4` (LSB = coord 0). -/
def vtx4 (n : ℕ) : Cube.Vertex 4 := fun i ↦ (n >>> i.val) &&& 1 == 1

/-- Helper: bitmask `n : ℕ` (`0..31`) to `Cube.Vertex 5` (LSB = coord 0). -/
def vtx5 (n : ℕ) : Cube.Vertex 5 := fun i ↦ (n >>> i.val) &&& 1 == 1

/-- The facet-split subspace `H₀₃₅₆ = {0, 3, 5, 6}` (contained in `{x₃ = false}`). -/
def H0356 : Finset (Cube.Vertex 4) := {vtx4 0, vtx4 3, vtx4 5, vtx4 6}

/-- Explicit `CosetDecomp H0356` with `C₂ = {8, 11, 13, 14}` and `C₃ = {9, 10, 12, 15}`. -/
def decomp0356 : CosetDecomp H0356 where
  vtx r s := match r, s with
    | 0, 0 => vtx4 0  | 0, 1 => vtx4 3  | 0, 2 => vtx4 5  | 0, 3 => vtx4 6
    | 1, 0 => vtx4 1  | 1, 1 => vtx4 2  | 1, 2 => vtx4 4  | 1, 3 => vtx4 7
    | 2, 0 => vtx4 8  | 2, 1 => vtx4 11 | 2, 2 => vtx4 13 | 2, 3 => vtx4 14
    | 3, 0 => vtx4 9  | 3, 1 => vtx4 10 | 3, 2 => vtx4 12 | 3, 3 => vtx4 15
  inj := by decide
  same_coset := by decide
  top_eq := by decide

theorem isSubspace2D_H0356 : IsSubspace2D H0356 := by decide

/-- Helper for `H0356`: given one of the 3 witnesses `(l₁, A, B)` on `l₂ = 4` where the surviving
slice `Q_s` is not divisible by any top-coset matching, prove `(P2)` (`upperA4 Q l₁ ≠ 0` on `H_{A=B}`). -/
private theorem exists_upper_l1_of_0356_branch [Infinite K]
    {P Qs : MvPolynomial (Cube.Vertex 4) K}
    (hP : MemBracketSpan H0356 P) (hirr : Irreducible P)
    (hQs_ma : ∀ v, Qs.degreeOf v ≤ 1)
    {l₁ : Fin 5} (hl₁4 : l₁ ≠ 4)
    {A B : Cube.InitialVertex 4} (hAB : A ≠ B)
    (hAl1 : A.1 l₁ = true) (hBl1 : B.1 l₁ = true)
    (hAl4 : A.1 4 = false) (hBl4 : B.1 4 = false)
    (hother : ∀ k : Fin 5, k ≠ 4 → ¬(A.1 k = false ∧ B.1 k = false))
    {w_a w_b : Cube.Vertex 4} {sgn : K} (hsgn : sgn ≠ 0)
    {q_free : Cube.InitialVertex 4} (hq_l1 : q_free.1 l₁ = false) (hq_l4 : q_free.1 4 = false)
    (hqA : q_free ≠ A) (hqB : q_free ≠ B)
    (hfac : ∀ f : Cube.Vertex 4 → K, f (Fin.removeNth 4 A.1) = f (Fin.removeNth 4 B.1) →
      ∀ t : K, polyFn P (update f top4V t) =
        sgn * (f w_a - f (Fin.removeNth 4 A.1)) * (f (Fin.removeNth 4 A.1) - f w_b) *
          polyFn Qs (update f top4V t))
    (hfac_indep : ∀ w : Cube.Vertex 4, (w = w_a ∨ w = w_b ∨ w = Fin.removeNth 4 A.1) →
      w ≠ Fin.removeNth 4 q_free.1)
    (hQs_det : ∃ f : Cube.Vertex 4 → K, solveDet4 (polyFn Qs) (Fin.removeNth 4 q_free.1) f ≠ 0)
    (hQs_free : ∀ w : Cube.Vertex 4, (w = w_a ∨ w = w_b ∨ w = Fin.removeNth 4 A.1 ∨
      w = Fin.removeNth 4 B.1) → w ∉ Qs.vars)
    (j3 : Fin 3 → Fin 5) (hj3_ne1 : ∀ m, j3 m ≠ l₁) (hj3_ne2 : ∀ m, j3 m ≠ 4)
    (hj3_inj : Function.Injective j3)
    (u3 : Fin 3 → Cube.InitialVertex 4)
    (hu3A : ∀ m, u3 m ≠ A) (hu3B : ∀ m, u3 m ≠ B)
    (hu3l1 : ∀ m, (u3 m).1 l₁ = false) (hu3l2 : ∀ m, (u3 m).1 4 = true)
    (hu3j : ∀ m, (u3 m).1 (j3 m) = false)
    (hu3_indep : ∀ m₁ m₂ : Fin 3, m₁ ≠ m₂ → (u3 m₂).1 (j3 m₁) = true) :
    ∃ a : Cube.InitialData 4 K, a A = a B ∧
      (∀ k : Fin 5, k ≠ l₁ → slope4 (polyFn P) (lower4 a k) ≠ 0) ∧
      slope4 (polyFn P) (upper4 (polyFn P) a l₁) ≠ 0 := by
  classical
  set Q := polyFn P
  have hQ : MultiAffine4 Q := multiAffine4_of_memBracketSpan hP
  have hQs : MultiAffine4 (polyFn Qs) := multiAffine4_polyFn hQs_ma
  set q_loc := Fin.removeNth 4 q_free.1
  have hq_loc_ne : q_loc ≠ top4V := removeNth_ne_top4V q_free 4 hq_l4
  -- 1. Build a polynomial `F_det` for `solveDet4 (polyFn Qs) q_loc (lower4 p 4)` and show it's nonzero on `H_{A=B}`:
  have hdet_nz : ∃ p : Cube.InitialData 4 K, p A = p B ∧
      MvPolynomial.eval p (lowerDetPoly (polyFn Qs) 4 q_loc) ≠ 0 := by
    obtain ⟨f, hf⟩ := hQs_det
    -- Shift `f` at `removeNth 4 B.1` to match `removeNth 4 A.1` (free of `Qs.vars`!)
    let f' := update f (Fin.removeNth 4 B.1) (f (Fin.removeNth 4 A.1))
    have hf'_det : solveDet4 (polyFn Qs) q_loc f' = solveDet4 (polyFn Qs) q_loc f := by
      have hev (a b : K) : polyFn Qs (update (update f' top4V a) q_loc b) =
          polyFn Qs (update (update f top4V a) q_loc b) := by
        refine eval_eq_of_eq_on_vars fun w hw ↦ ?_
        have hne : w ≠ Fin.removeNth 4 B.1 := fun h ↦ hQs_free w (Or.inr (Or.inr (Or.inr h))) hw
        by_cases h1 : w = q_loc
        · subst h1; simp
        · by_cases h2 : w = top4V
          · subst h2; simp [h1]
          · simp [f', h1, h2, hne]
      unfold solveDet4; simp only [hev]
    refine ⟨fun w ↦ if w.1 4 = false then f' (Fin.removeNth 4 w.1) else 0, ?_, ?_⟩
    · simp only [hAl4, hBl4, ↓reduceIte, f', update_self]
      have hne : Fin.removeNth 4 A.1 ≠ Fin.removeNth 4 B.1 := fun h ↦ hAB (Subtype.ext (by
        have h1 : (Fin.insertNth 4 false (Fin.removeNth 4 A.1) : Cube.Vertex 5) = A.1 := by
          rw [← hAl4, Fin.insertNth_self_removeNth]
        have h2 : (Fin.insertNth 4 false (Fin.removeNth 4 B.1) : Cube.Vertex 5) = B.1 := by
          rw [← hBl4, Fin.insertNth_self_removeNth]
        rw [← h1, ← h2, h]))
      simp [hne]
    · rw [eval_lowerDetPoly hQs, solveDet4_eq_of_eq_off_top (g := f') fun v hv ↦ by
        have hlt := lower4_of_ne_top 4 hv
        simp only [lower4, ext0, hlt, dite_true, Fin.insertNth_apply_same, ↓reduceIte,
          Fin.removeNth_insertNth], hf'_det]
      exact hf
  -- 2. Also show the `C₂` bracket `(lower4 p 4 w_a - p A) * (p A - lower4 p 4 w_b)` is nonzero on `H_{A=B}`:
  have hwa_ne_top : w_a ≠ top4V := by
    intro heq
    have : ∀ g : Cube.Vertex 4 → K, g (Fin.removeNth 4 A.1) = g (Fin.removeNth 4 B.1) →
        Q (update g top4V 1) - Q (update g top4V 0) = 0 := fun g hgab ↦ by
      rw [hfac g hgab 1, hfac g hgab 0]
      have htop : top4V ∉ Qs.vars := hQs_free top4V (Or.inl heq.symm)
      unfold polyFn
      rw [CubeType.eval_update_of_notMem_vars htop, CubeType.eval_update_of_notMem_vars htop]
      ring
    obtain ⟨g, hgab, hsl⟩ := exists_slope4_ne_zero_on_eq isSubspace2D_H0356 hP hirr
      (fun h ↦ hAB (Subtype.ext (by
        have h1 : (Fin.insertNth 4 false (Fin.removeNth 4 A.1) : Cube.Vertex 5) = A.1 := by
          rw [← hAl4, Fin.insertNth_self_removeNth]
        have h2 : (Fin.insertNth 4 false (Fin.removeNth 4 B.1) : Cube.Vertex 5) = B.1 := by
          rw [← hBl4, Fin.insertNth_self_removeNth]
        rw [← h1, ← h2, h]))) (removeNth_ne_top4V A 4 hAl4) (removeNth_ne_top4V B 4 hBl4)
    exact hsl (this g hgab)
  have hwb_ne_top : w_b ≠ top4V := by
    intro heq
    have : ∀ g : Cube.Vertex 4 → K, g (Fin.removeNth 4 A.1) = g (Fin.removeNth 4 B.1) →
        Q (update g top4V 1) - Q (update g top4V 0) = 0 := fun g hgab ↦ by
      rw [hfac g hgab 1, hfac g hgab 0]
      have htop : top4V ∉ Qs.vars := hQs_free top4V (Or.inr (Or.inl heq.symm))
      unfold polyFn
      rw [CubeType.eval_update_of_notMem_vars htop, CubeType.eval_update_of_notMem_vars htop]
      ring
    obtain ⟨g, hgab, hsl⟩ := exists_slope4_ne_zero_on_eq isSubspace2D_H0356 hP hirr
      (fun h ↦ hAB (Subtype.ext (by
        have h1 : (Fin.insertNth 4 false (Fin.removeNth 4 A.1) : Cube.Vertex 5) = A.1 := by
          rw [← hAl4, Fin.insertNth_self_removeNth]
        have h2 : (Fin.insertNth 4 false (Fin.removeNth 4 B.1) : Cube.Vertex 5) = B.1 := by
          rw [← hBl4, Fin.insertNth_self_removeNth]
        rw [← h1, ← h2, h]))) (removeNth_ne_top4V A 4 hAl4) (removeNth_ne_top4V B 4 hBl4)
    exact hsl (this g hgab)
  let waV : Cube.InitialVertex 4 := ⟨Fin.insertNth 4 false w_a, lower4_of_ne_top 4 hwa_ne_top⟩
  let wbV : Cube.InitialVertex 4 := ⟨Fin.insertNth 4 false w_b, lower4_of_ne_top 4 hwb_ne_top⟩
  have hbr_nz : ∃ p : Cube.InitialData 4 K, p A = p B ∧
      MvPolynomial.eval p ((X waV - X A) * (X A - X wbV) : MvPolynomial (Cube.InitialVertex 4) K) ≠ 0 := by
    obtain ⟨g, hgab, hsl⟩ := exists_slope4_ne_zero_on_eq isSubspace2D_H0356 hP hirr
      (fun h ↦ hAB (Subtype.ext (by
        have h1 : (Fin.insertNth 4 false (Fin.removeNth 4 A.1) : Cube.Vertex 5) = A.1 := by
          rw [← hAl4, Fin.insertNth_self_removeNth]
        have h2 : (Fin.insertNth 4 false (Fin.removeNth 4 B.1) : Cube.Vertex 5) = B.1 := by
          rw [← hBl4, Fin.insertNth_self_removeNth]
        rw [← h1, ← h2, h]))) (removeNth_ne_top4V A 4 hAl4) (removeNth_ne_top4V B 4 hBl4)
    have hgbr : (g w_a - g (Fin.removeNth 4 A.1)) * (g (Fin.removeNth 4 A.1) - g w_b) ≠ 0 := by
      intro h0
      apply hsl
      change Q (update g top4V 1) - Q (update g top4V 0) = 0
      rw [hfac g hgab 1, hfac g hgab 0]
      linear_combination sgn * (polyFn Qs (update g top4V 1) - polyFn Qs (update g top4V 0)) * h0
    refine ⟨fun w ↦ if w.1 4 = false then g (Fin.removeNth 4 w.1) else 0,
      by simp [hAl4, hBl4, hgab], ?_⟩
    simpa [waV, wbV, hAl4] using hgbr
  -- 3. By `exists_slope4_ne_zero_on_eq`, pick `g_up` with `g_up (removeNth l₁ A) = g_up (removeNth l₁ B)`
  -- and `slope4 Q g_up ≠ 0`! Package its 11 initial entries + 4 fixed weight-4 targets as a polynomial `F_up`!
  have hab_l1 : Fin.removeNth l₁ A.1 ≠ Fin.removeNth l₁ B.1 := fun h ↦ hAB (Subtype.ext (by
    have h1 : (Fin.insertNth l₁ true (Fin.removeNth l₁ A.1) : Cube.Vertex 5) = A.1 := by
      rw [← hAl1, Fin.insertNth_self_removeNth]
    have h2 : (Fin.insertNth l₁ true (Fin.removeNth l₁ B.1) : Cube.Vertex 5) = B.1 := by
      rw [← hBl1, Fin.insertNth_self_removeNth]
    rw [← h1, ← h2, h]))
  have hA_l1_top : Fin.removeNth l₁ A.1 ≠ top4V := fun h ↦ by
    have h1 : (Fin.insertNth l₁ true (Fin.removeNth l₁ A.1) : Cube.Vertex 5) = A.1 := by
      rw [← hAl1, Fin.insertNth_self_removeNth]
    rw [h, insertNth_true_top4] at h1
    have := A.2; rw [← h1, weight_top5] at this; omega
  have hB_l1_top : Fin.removeNth l₁ B.1 ≠ top4V := fun h ↦ by
    have h1 : (Fin.insertNth l₁ true (Fin.removeNth l₁ B.1) : Cube.Vertex 5) = B.1 := by
      rw [← hBl1, Fin.insertNth_self_removeNth]
    rw [h, insertNth_true_top4] at h1
    have := B.2; rw [← h1, weight_top5] at this; omega
  obtain ⟨g_up, hg_up_ab, hg_up_sl⟩ :=
    exists_slope4_ne_zero_on_eq isSubspace2D_H0356 hP hirr hab_l1 hA_l1_top hB_l1_top
  let r₀ : Fin 3 → K := fun m ↦ g_up (upperW4Pos l₁ (j3 m))
  let r₄ : K := g_up (upperW4Pos l₁ 4)
  let upVec : Cube.Vertex 4 → MvPolynomial (Cube.InitialVertex 4) K :=
    update (update (update (update
      (fun v ↦ if h : Cube.weight (Fin.insertNth l₁ true v) < 4 then X ⟨_, h⟩ else 0)
      (upperW4Pos l₁ 4) (C r₄))
      (upperW4Pos l₁ (j3 0)) (C (r₀ 0)))
      (upperW4Pos l₁ (j3 1)) (C (r₀ 1)))
      (upperW4Pos l₁ (j3 2)) (C (r₀ 2))
  let F_up : MvPolynomial (Cube.InitialVertex 4) K := aeval upVec (slope4Poly Q)
  have hup_eval (p : Cube.InitialData 4 K) :
      MvPolynomial.eval p F_up =
        slope4 Q (update (update (update (update (upper4 Q p l₁)
          (upperW4Pos l₁ (j3 0)) (r₀ 0))
          (upperW4Pos l₁ (j3 1)) (r₀ 1))
          (upperW4Pos l₁ (j3 2)) (r₀ 2))
          (upperW4Pos l₁ 4) r₄) := by
    change MvPolynomial.eval p (aeval upVec (slope4Poly Q)) = _
    rw [eval_aeval_eq, eval_slope4Poly hQ]
    refine slope4_eq_of_eq_off_top fun v hv ↦ ?_
    have hpos_ne2 (m : Fin 3) : upperW4Pos l₁ (j3 m) ≠ upperW4Pos l₁ 4 := fun h ↦
      hj3_ne2 m (upperW4Pos_inj (hj3_ne1 m).symm hl₁4 h)
    by_cases h4 : v = upperW4Pos l₁ 4
    · subst h4; simp [upVec, (hpos_ne2 0).symm, (hpos_ne2 1).symm, (hpos_ne2 2).symm]
    · by_cases hm2 : v = upperW4Pos l₁ (j3 2)
      · subst hm2; simp [upVec, h4]
      · by_cases hm1 : v = upperW4Pos l₁ (j3 1)
        · subst hm1; simp [upVec, h4, hm2]
        · by_cases hm0 : v = upperW4Pos l₁ (j3 0)
          · subst hm0; simp [upVec, h4, hm1, hm2]
          · simp only [upVec, update_of_ne h4, update_of_ne hm2, update_of_ne hm1, update_of_ne hm0]
            rcases weight_cases (Fin.insertNth l₁ true v) with hw3 | hw4 | hw5
            · simp [upper4, ext1, hw3]
            · exfalso
              have hm1' : missCoord (Fin.insertNth l₁ true v) ≠ l₁ :=
                (missCoord_insertNth_true_ne l₁ v).resolve_right (not_not.mpr hw4)
              by_cases hm2' : missCoord (Fin.insertNth l₁ true v) = 4
              · apply h4
                have h1' : (Fin.insertNth l₁ true v : Cube.Vertex 5) =
                    Fin.insertNth (α := fun _ ↦ Bool) 4 false top4V := by
                  rw [← hm2']; exact eq_insertNth_missCoord _ hw4
                rw [← insertNth_true_upperW4Pos hl₁4] at h1'
                exact insertNth_bool_inj l₁ true h1'
              · have hcard : Fintype.card {x : Fin 5 // x ≠ l₁ ∧ x ≠ 4} = 3 := by
                  revert hl₁4; fin_cases l₁ <;> decide
                have hsurj : Function.Surjective
                    (fun m : Fin 3 ↦ (⟨j3 m, ⟨hj3_ne1 m, hj3_ne2 m⟩⟩ : {x : Fin 5 // x ≠ l₁ ∧ x ≠ 4})) :=
                  ((Fintype.bijective_iff_injective_and_card _).mpr
                    ⟨fun m₁ m₂ h ↦ hj3_inj (Subtype.ext_iff.mp h), by rw [hcard, Fintype.card_fin]⟩).2
                obtain ⟨m, hm⟩ := hsurj ⟨_, hm1', hm2'⟩
                have hm' : j3 m = missCoord (Fin.insertNth l₁ true v) := congrArg Subtype.val hm
                have hv_pos : v = upperW4Pos l₁ (j3 m) := by
                  have h1' : (Fin.insertNth l₁ true v : Cube.Vertex 5) =
                      Fin.insertNth (α := fun _ ↦ Bool) (j3 m) false top4V := by
                    rw [hm']; exact eq_insertNth_missCoord _ hw4
                  rw [← insertNth_true_upperW4Pos (hj3_ne1 m).symm] at h1'
                  exact insertNth_bool_inj l₁ true h1'
                fin_cases m
                · exact hm0 hv_pos
                · exact hm1 hv_pos
                · exact hm2 hv_pos
            · exact absurd ((insertNth_eq_top5_iff l₁ true v).mp hw5).2 hv
  have hF_up_nz : ∃ p : Cube.InitialData 4 K, p A = p B ∧ MvPolynomial.eval p F_up ≠ 0 := by
    let p_u : Cube.InitialData 4 K := fun w ↦ if w.1 l₁ = true then g_up (Fin.removeNth l₁ w.1) else 0
    refine ⟨p_u, by simp [p_u, hAl1, hBl1, hg_up_ab], ?_⟩
    rw [hup_eval]
    rw [slope4_eq_of_eq_off_top (g := g_up) fun v hv ↦ ?_]
    · exact hg_up_sl
    · by_cases h4 : v = upperW4Pos l₁ 4
      · subst h4; simp [r₄]
      · by_cases hm2 : v = upperW4Pos l₁ (j3 2)
        · subst hm2; simp [h4, r₀]
        · by_cases hm1 : v = upperW4Pos l₁ (j3 1)
          · subst hm1; simp [h4, hm2, r₀]
          · by_cases hm0 : v = upperW4Pos l₁ (j3 0)
            · subst hm0; simp [h4, hm1, hm2, r₀]
            · simp only [update_of_ne h4, update_of_ne hm2, update_of_ne hm1, update_of_ne hm0]
              rcases weight_cases (Fin.insertNth l₁ true v) with hw3 | hw4 | hw5
              · simp [upper4, ext1, hw3, p_u]
              · exfalso
                have hm1' : missCoord (Fin.insertNth l₁ true v) ≠ l₁ :=
                  (missCoord_insertNth_true_ne l₁ v).resolve_right (not_not.mpr hw4)
                by_cases hm2' : missCoord (Fin.insertNth l₁ true v) = 4
                · apply h4
                  have h1' : (Fin.insertNth l₁ true v : Cube.Vertex 5) =
                    Fin.insertNth (α := fun _ ↦ Bool) 4 false top4V := by
                    rw [← hm2']; exact eq_insertNth_missCoord _ hw4
                  rw [← insertNth_true_upperW4Pos hl₁4] at h1'
                  exact insertNth_bool_inj l₁ true h1'
                · have hcard : Fintype.card {x : Fin 5 // x ≠ l₁ ∧ x ≠ 4} = 3 := by
                    revert hl₁4; fin_cases l₁ <;> decide
                  have hsurj : Function.Surjective
                      (fun m : Fin 3 ↦ (⟨j3 m, ⟨hj3_ne1 m, hj3_ne2 m⟩⟩ : {x : Fin 5 // x ≠ l₁ ∧ x ≠ 4})) :=
                    ((Fintype.bijective_iff_injective_and_card _).mpr
                      ⟨fun m₁ m₂ h ↦ hj3_inj (Subtype.ext_iff.mp h), by rw [hcard, Fintype.card_fin]⟩).2
                  obtain ⟨m, hm⟩ := hsurj ⟨_, hm1', hm2'⟩
                  have hm' : j3 m = missCoord (Fin.insertNth l₁ true v) := congrArg Subtype.val hm
                  have hv_pos : v = upperW4Pos l₁ (j3 m) := by
                    have h1' : (Fin.insertNth l₁ true v : Cube.Vertex 5) =
                      Fin.insertNth (α := fun _ ↦ Bool) (j3 m) false top4V := by
                      rw [hm']; exact eq_insertNth_missCoord _ hw4
                    rw [← insertNth_true_upperW4Pos (hj3_ne1 m).symm] at h1'
                    exact insertNth_bool_inj l₁ true h1'
                  fin_cases m
                  · exact hm0 hv_pos
                  · exact hm1 hv_pos
                  · exact hm2 hv_pos
              · exact absurd ((insertNth_eq_top5_iff l₁ true v).mp hw5).2 hv
  -- 4. Combine `lowerDetPoly (polyFn Qs) 4 q_loc`, `(X waV - X A) * (X A - X wbV)`, and `F_up` at ONE `p₀`!
  obtain ⟨p_12, hp12AB, hp12_det, hp12_br⟩ := exists_on_eq_mul hAB hdet_nz hbr_nz
  obtain ⟨p₀, hp₀AB, hp₀_12, hp₀_up⟩ :=
    exists_on_eq_mul hAB ⟨p_12, hp12AB, by rw [map_mul]; exact mul_ne_zero hp12_det hp12_br⟩ hF_up_nz
  rw [map_mul] at hp₀_12
  have hp₀_det : solveDet4 (polyFn Qs) q_loc (lower4 p₀ 4) ≠ 0 := by
    rw [← eval_lowerDetPoly hQs]; exact left_ne_zero_of_mul hp₀_12
  have hp₀_br : (p₀ waV - p₀ A) * (p₀ A - p₀ wbV) ≠ 0 := by
    simpa only [map_mul, map_sub, eval_X] using right_ne_zero_of_mul hp₀_12
  -- 5. Vary `t := p(q_free)`! Since `q_free.1 l₁ = false`, updating `p₀` at `q_free` leaves all 11
  -- initial entries of `upper4 · l₁` unchanged and moves `lowerVal4 Q · 4` injectively on a cofinite set!
  let B₁ : Set K := {t : K | slope4 (polyFn Qs) (update (lower4 p₀ 4) q_loc t) = 0}
  have hB₁ : B₁.Finite := finite_slope4_update_eq_zero hQs hq_loc_ne hp₀_det
  let φ : K → K := fun t ↦ solve4 (polyFn Qs) (update (lower4 p₀ 4) q_loc t)
  have hφ_inj : Set.InjOn φ B₁ᶜ := fun t₁ ht₁ t₂ ht₂ heq ↦
    mobius_inj_of_solveDet4 hQs hq_loc_ne hp₀_det ht₁ ht₂ heq
  set g_base := update (update (update (update (upper4 Q p₀ l₁)
    (upperW4Pos l₁ (j3 0)) (r₀ 0))
    (upperW4Pos l₁ (j3 1)) (r₀ 1))
    (upperW4Pos l₁ (j3 2)) (r₀ 2))
    (upperW4Pos l₁ 4) r₄
  have hg_base_nz : MvPolynomial.eval g_base (slope4Poly Q) ≠ 0 := by
    rw [eval_slope4Poly hQ, ← hup_eval p₀]; exact hp₀_up
  let B₂ : Set K := {t : K | t ∉ B₁ ∧ MvPolynomial.eval (update g_base (upperW4Pos l₁ 4) (φ t)) (slope4Poly Q) = 0}
  have hB₂ : B₂.Finite := finite_preimage_eval_update_eq_zero hg_base_nz (upperW4Pos l₁ 4) hφ_inj
  obtain ⟨t, ht⟩ := (Set.infinite_univ.sdiff (hB₁.union hB₂)).nonempty
  simp only [Set.mem_sdiff, Set.mem_univ, true_and, Set.mem_union, not_or] at ht
  obtain ⟨ht1, ht2⟩ := ht
  set p_t := update p₀ q_free t
  have hp_t_AB : p_t A = p_t B := by
    simp [p_t, hqA.symm, hqB.symm, hp₀AB]
  have hp_t_low4 : lower4 p_t 4 = update (lower4 p₀ 4) q_loc t :=
    lower4_update_initial p₀ q_free t 4 hq_l4
  have hp_t_ab4 : lower4 p_t 4 (Fin.removeNth 4 A.1) = lower4 p_t 4 (Fin.removeNth 4 B.1) := by
    have h1 : (Fin.insertNth 4 false (Fin.removeNth 4 A.1) : Cube.Vertex 5) = A.1 := by
      rw [← hAl4, Fin.insertNth_self_removeNth]
    have h2 : (Fin.insertNth 4 false (Fin.removeNth 4 B.1) : Cube.Vertex 5) = B.1 := by
      rw [← hBl4, Fin.insertNth_self_removeNth]
    simp only [lower4, ext0, h1, h2, A.2, B.2, dite_true, hp_t_AB]
  have hp_t_br : (lower4 p_t 4 w_a - lower4 p_t 4 (Fin.removeNth 4 A.1)) *
      (lower4 p_t 4 (Fin.removeNth 4 A.1) - lower4 p_t 4 w_b) ≠ 0 := by
    have hwa_eq : lower4 p_t 4 w_a = p₀ waV := by
      rw [hp_t_low4, update_of_ne (hfac_indep w_a (Or.inl rfl))]
      simp [lower4, ext0, waV, lower4_of_ne_top 4 hwa_ne_top]
    have hwb_eq : lower4 p_t 4 w_b = p₀ wbV := by
      rw [hp_t_low4, update_of_ne (hfac_indep w_b (Or.inr (Or.inl rfl)))]
      simp [lower4, ext0, wbV, lower4_of_ne_top 4 hwb_ne_top]
    have hA_eq : lower4 p_t 4 (Fin.removeNth 4 A.1) = p₀ A := by
      rw [hp_t_low4, update_of_ne (hfac_indep _ (Or.inr (Or.inr rfl)))]
      have h1 : (Fin.insertNth 4 false (Fin.removeNth 4 A.1) : Cube.Vertex 5) = A.1 := by
        rw [← hAl4, Fin.insertNth_self_removeNth]
      simp [lower4, ext0, h1, A.2]
    rw [hwa_eq, hwb_eq, hA_eq]; exact hp₀_br
  have hp_t_sl4 : slope4 Q (lower4 p_t 4) ≠ 0 := by
    unfold slope4
    rw [hfac (lower4 p_t 4) hp_t_ab4 1, hfac (lower4 p_t 4) hp_t_ab4 0, ← mul_sub]
    have hfac_nz : sgn * (lower4 p_t 4 w_a - lower4 p_t 4 (Fin.removeNth 4 A.1)) *
        (lower4 p_t 4 (Fin.removeNth 4 A.1) - lower4 p_t 4 w_b) ≠ 0 := by
      rw [mul_assoc]; exact mul_ne_zero hsgn hp_t_br
    refine mul_ne_zero hfac_nz ?_
    rw [hp_t_low4]; exact ht1
  have hp_t_val4 : lowerVal4 Q p_t 4 = φ t := by
    unfold lowerVal4 φ
    rw [← hp_t_low4]
    refine ((solve4_spec hQ (lower4 p_t 4) hp_t_sl4 _).1 ?_).symm
    rw [hfac (lower4 p_t 4) hp_t_ab4]
    have hroot : polyFn Qs (update (lower4 p_t 4) top4V (solve4 (polyFn Qs) (lower4 p_t 4))) = 0 :=
      (solve4_spec hQs (lower4 p_t 4) (by rw [hp_t_low4]; exact ht1) _).2 rfl
    rw [hroot, mul_zero]
  -- 6. Feed `(p_t, r₀)` into `exists_on_eq_three_upper`!
  have hG_init3 : ∃ p : Cube.InitialData 4 K, p A = p B ∧
      slope4 Q (lower4 p 4) ≠ 0 ∧
      ∃ r : Fin 3 → K,
        MvPolynomial.eval (update (update (update (upper4 Q p l₁)
          (upperW4Pos l₁ (j3 0)) (r 0))
          (upperW4Pos l₁ (j3 1)) (r 1))
          (upperW4Pos l₁ (j3 2)) (r 2)) (slope4Poly Q) ≠ 0 := by
    refine ⟨p_t, hp_t_AB, hp_t_sl4, r₀, ?_⟩
    have heq : update (update (update (upper4 Q p_t l₁)
        (upperW4Pos l₁ (j3 0)) (r₀ 0))
        (upperW4Pos l₁ (j3 1)) (r₀ 1))
        (upperW4Pos l₁ (j3 2)) (r₀ 2) =
        update g_base (upperW4Pos l₁ 4) (φ t) := by
      have hpos_ne2 (m : Fin 3) : upperW4Pos l₁ (j3 m) ≠ upperW4Pos l₁ 4 := fun h ↦
        hj3_ne2 m (upperW4Pos_inj (hj3_ne1 m).symm hl₁4 h)
      funext v
      by_cases h4 : v = upperW4Pos l₁ 4
      · subst h4
        simp [update_of_ne (hpos_ne2 _).symm, upper4_apply_upperW4Pos Q p_t hl₁4, hp_t_val4]
      · by_cases hm2 : v = upperW4Pos l₁ (j3 2)
        · subst hm2; simp [g_base, h4]
        · by_cases hm1 : v = upperW4Pos l₁ (j3 1)
          · subst hm1; simp [g_base, h4, hm2]
          · by_cases hm0 : v = upperW4Pos l₁ (j3 0)
            · subst hm0; simp [g_base, h4, hm1, hm2]
            · simp only [g_base, update_of_ne h4, update_of_ne hm2, update_of_ne hm1, update_of_ne hm0]
              rcases weight_cases (Fin.insertNth l₁ true v) with hw3 | hw4 | hw5
              · have hne : (⟨Fin.insertNth l₁ true v, hw3⟩ : Cube.InitialVertex 4) ≠ q_free := fun h ↦ by
                  have := congrFun (congrArg Subtype.val h) l₁
                  simp [hq_l1] at this
                simp [upper4, ext1, hw3, p_t, hne]
              · exfalso
                have hm1' : missCoord (Fin.insertNth l₁ true v) ≠ l₁ :=
                  (missCoord_insertNth_true_ne l₁ v).resolve_right (not_not.mpr hw4)
                by_cases hm2' : missCoord (Fin.insertNth l₁ true v) = 4
                · apply h4
                  have h1' : (Fin.insertNth l₁ true v : Cube.Vertex 5) =
                    Fin.insertNth (α := fun _ ↦ Bool) 4 false top4V := by
                    rw [← hm2']; exact eq_insertNth_missCoord _ hw4
                  rw [← insertNth_true_upperW4Pos hl₁4] at h1'
                  exact insertNth_bool_inj l₁ true h1'
                · have hcard : Fintype.card {x : Fin 5 // x ≠ l₁ ∧ x ≠ 4} = 3 := by
                    revert hl₁4; fin_cases l₁ <;> decide
                  have hsurj : Function.Surjective
                      (fun m : Fin 3 ↦ (⟨j3 m, ⟨hj3_ne1 m, hj3_ne2 m⟩⟩ : {x : Fin 5 // x ≠ l₁ ∧ x ≠ 4})) :=
                    ((Fintype.bijective_iff_injective_and_card _).mpr
                      ⟨fun m₁ m₂ h ↦ hj3_inj (Subtype.ext_iff.mp h), by rw [hcard, Fintype.card_fin]⟩).2
                  obtain ⟨m, hm⟩ := hsurj ⟨_, hm1', hm2'⟩
                  have hm' : j3 m = missCoord (Fin.insertNth l₁ true v) := congrArg Subtype.val hm
                  have hv_pos : v = upperW4Pos l₁ (j3 m) := by
                    have h1' : (Fin.insertNth l₁ true v : Cube.Vertex 5) =
                      Fin.insertNth (α := fun _ ↦ Bool) (j3 m) false top4V := by
                      rw [hm']; exact eq_insertNth_missCoord _ hw4
                    rw [← insertNth_true_upperW4Pos (hj3_ne1 m).symm] at h1'
                    exact insertNth_bool_inj l₁ true h1'
                  fin_cases m
                  · exact hm0 hv_pos
                  · exact hm1 hv_pos
                  · exact hm2 hv_pos
              · simp [upper4, hw5, ext1_top5]
    rw [heq]
    intro h0; exact ht2 ⟨ht1, h0⟩
  obtain ⟨a, haAB, hal4, ha3, hasl⟩ :=
    exists_on_eq_three_upper hQ hAB hl₁4 j3 hj3_ne1 hj3_ne2 hj3_inj u3 hu3A hu3B hu3l1 hu3l2 hu3j
      hu3_indep
      (fun m ↦ exists_lower_det_on_eq isSubspace2D_H0356 hP hirr (Or.inl (hother (j3 m) (hj3_ne2 m)))
        (removeNth_ne_top4V (u3 m) (j3 m) (hu3j m)))
      (slope4Poly_affine hQ _) hG_init3
  rw [eval_slope4Poly hQ] at hasl
  refine ⟨a, haAB, ?_, hasl⟩
  intro k hk1
  by_cases hk4 : k = 4
  · subst hk4; exact hal4
  · have hcard : Fintype.card {x : Fin 5 // x ≠ l₁ ∧ x ≠ 4} = 3 := by
      revert hl₁4; fin_cases l₁ <;> decide
    have hsurj : Function.Surjective
        (fun m : Fin 3 ↦ (⟨j3 m, ⟨hj3_ne1 m, hj3_ne2 m⟩⟩ : {x : Fin 5 // x ≠ l₁ ∧ x ≠ 4})) :=
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun m₁ m₂ h ↦ hj3_inj (Subtype.ext_iff.mp h), by rw [hcard, Fintype.card_fin]⟩).2
    obtain ⟨m, hm⟩ := hsurj ⟨k, hk1, hk4⟩
    have hm' : j3 m = k := congrArg Subtype.val hm
    rw [← hm']
    exact ha3 m

/-- Helper: decomposing `sliceCoeff D c 2 b` along the top coset `3`. -/
private theorem sliceCoeff_eq_top_slice {H : Finset (Cube.Vertex 4)} (D : CosetDecomp H)
    (c : (Fin 4 → Fin 2) → K) {r₀ : Fin 4} (hr₀ : r₀ ≠ 3) (b₀ : Fin 2) :
    ∃ R₀ R₁ : MvPolynomial (Cube.Vertex 4) K,
      sliceCoeff D c r₀ b₀ = cosetBasis (D.vtx 3) 0 * R₀ + cosetBasis (D.vtx 3) 1 * R₁ ∧
      (∀ s, D.vtx 3 s ∉ R₀.vars) ∧ (∀ s, D.vtx 3 s ∉ R₁.vars) := by
  classical
  let R (b₃ : Fin 2) : MvPolynomial (Cube.Vertex 4) K :=
    ∑ e : {e : Fin 4 → Fin 2 // e r₀ = b₀ ∧ e 3 = b₃},
      C (c e.1) * ∏ r ∈ (Finset.univ.erase r₀).erase 3, cosetBasis (D.vtx r) (e.1 r)
  have hR_free (b₃ : Fin 2) (s : Fin 4) : D.vtx 3 s ∉ (R b₃).vars := by
    intro hv
    obtain ⟨e, -, he⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ hv)
    rcases Finset.mem_union.mp (vars_mul _ _ he) with hC | hp
    · simp at hC
    · obtain ⟨r, hr, hrv⟩ := Finset.mem_biUnion.mp (vars_prod _ hp)
      obtain ⟨s', -, hs'⟩ := Finset.mem_image.mp (vars_cosetBasis_subset (D.vtx r) (e.1 r) hrv)
      exact Finset.ne_of_mem_erase hr (D.vtx_inj hs').1
  refine ⟨R 0, R 1, ?_, hR_free 0, hR_free 1⟩
  unfold sliceCoeff R
  rw [Finset.mul_sum, Finset.mul_sum]
  have h1 : ∀ f : (Fin 4 → Fin 2) → MvPolynomial (Cube.Vertex 4) K,
      (∑ e : {e : Fin 4 → Fin 2 // e r₀ = b₀}, f e.1) =
      (∑ e : {e : Fin 4 → Fin 2 // e r₀ = b₀ ∧ e 3 = 0}, f e.1) +
      (∑ e : {e : Fin 4 → Fin 2 // e r₀ = b₀ ∧ e 3 = 1}, f e.1) := by
    intro f
    rw [← Finset.sum_subtype (Finset.univ.filter fun e : Fin 4 → Fin 2 ↦ e r₀ = b₀)
          (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) f,
        ← Finset.sum_subtype (Finset.univ.filter fun e : Fin 4 → Fin 2 ↦ e r₀ = b₀ ∧ e 3 = 0)
          (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) f,
        ← Finset.sum_subtype (Finset.univ.filter fun e : Fin 4 → Fin 2 ↦ e r₀ = b₀ ∧ e 3 = 1)
          (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and]) f,
        ← Finset.sum_filter_add_sum_filter_not
          (Finset.univ.filter fun e : Fin 4 → Fin 2 ↦ e r₀ = b₀) (fun e ↦ e 3 = 0)]
    congr 1
    · congr 1; ext e; simp [Finset.mem_filter]
    · congr 1; ext e; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩; refine ⟨h1, ?_⟩
        revert h2; generalize e 3 = z; fin_cases z <;> decide
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]; decide⟩
  rw [h1 (fun e ↦ C (c e) * ∏ r ∈ Finset.univ.erase r₀, cosetBasis (D.vtx r) (e r))]
  congr 1 <;> refine Finset.sum_congr rfl fun e _ ↦ ?_ <;>
  · have hmem : (3 : Fin 4) ∈ Finset.univ.erase r₀ :=
      Finset.mem_erase.mpr ⟨hr₀.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ hmem, e.2.2]
    ring

/-- **Complete exclusion for `H₀₃₅₆ = {0, 3, 5, 6}`** (over ANY infinite field `K`). -/
theorem not_consistent5_facetSplit_0356 [Infinite K] {P : MvPolynomial (Cube.Vertex 4) K}
    (hP : MemBracketSpan H0356 P) (hirr : Irreducible P) :
    ¬ Consistent5 (polyFn P) := by
  classical
  obtain ⟨c, hPeq⟩ := (memBracketSpan_iff_of_decomp isSubspace2D_H0356 decomp0356 P).mp hP
  have hirr_c : Irreducible (bracketPoly decomp0356 c) := hPeq ▸ hirr
  set Q₀ := sliceCoeff decomp0356 c 2 0
  set Q₁ := sliceCoeff decomp0356 c 2 1
  have hslice : P = cosetBasis (decomp0356.vtx 2) 0 * Q₀ + cosetBasis (decomp0356.vtx 2) 1 * Q₁ := by
    rw [hPeq]; exact bracketPoly_eq_slice decomp0356 c 2
  obtain ⟨R₀₀, R₀₁, hQ₀_top, hR00, hR01⟩ := sliceCoeff_eq_top_slice decomp0356 c (r₀ := 2) (by decide) 0
  obtain ⟨R₁₀, R₁₁, hQ₁_top, hR10, hR11⟩ := sliceCoeff_eq_top_slice decomp0356 c (r₀ := 2) (by decide) 1
  have hQ0_free : ∀ s, decomp0356.vtx 2 s ∉ Q₀.vars := vars_sliceCoeff_disjoint decomp0356 c 2 0
  have hQ1_free : ∀ s, decomp0356.vtx 2 s ∉ Q₁.vars := vars_sliceCoeff_disjoint decomp0356 c 2 1
  have hQ0_ma : ∀ v, Q₀.degreeOf v ≤ 1 := degreeOf_sliceCoeff_le_one decomp0356 c 2 0
  have hQ1_ma : ∀ v, Q₁.degreeOf v ≤ 1 := degreeOf_sliceCoeff_le_one decomp0356 c 2 1
  let iv (n : ℕ) (hn : Cube.weight (vtx5 n) < 4) : Cube.InitialVertex 4 := ⟨vtx5 n, hn⟩
  rcases not_all_three_matchings_collapse decomp0356 c hirr_c (r₀ := 2) (by decide) with
    hnot0 | hnot1 | hnot01
  · -- Branch 1: `Q₀` does not collapse! Witness `(l₁=1, l₂=4, A=11, B=14, v=13, q_free=9)`.
    let A := iv 11 (by decide)
    let B := iv 14 (by decide)
    let qf := iv 9 (by decide)
    have hdet : ∃ f : Cube.Vertex 4 → K, solveDet4 (polyFn Q₀) (Fin.removeNth 4 qf.1) f ≠ 0 := by
      have hqeq : Fin.removeNth 4 qf.1 = decomp0356.vtx 3 0 := by decide
      rw [hqeq]
      exact exists_solveDet4_ne_zero_of_not_dvd_cosetMatch decomp0356 hQ₀_top hR00 hR01 hnot0 (by decide)
    have hup1 := exists_upper_l1_of_0356_branch hP hirr hQ0_ma (l₁ := 1) (by decide)
      (A := A) (B := B) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by intro k hk; revert hk; fin_cases k <;> decide)
      (w_a := vtx4 8) (w_b := vtx4 13) (sgn := -1) (by norm_num) (q_free := qf)
      (by decide) (by decide) (by decide) (by decide)
      (fun f hfab t ↦ by
        have hA : Fin.removeNth 4 A.1 = vtx4 11 := by decide
        have hB : Fin.removeNth 4 B.1 = vtx4 14 := by decide
        rw [hA, hB] at hfab
        unfold polyFn
        rw [hslice, map_add, map_mul, map_mul, eval_cosetBasis, eval_cosetBasis]
        change ((update f top4V t (vtx4 8) - update f top4V t (vtx4 11)) *
            (update f top4V t (vtx4 13) - update f top4V t (vtx4 14))) * MvPolynomial.eval _ Q₀ +
          ((update f top4V t (vtx4 8) - update f top4V t (vtx4 13)) *
            (update f top4V t (vtx4 11) - update f top4V t (vtx4 14))) * MvPolynomial.eval _ Q₁ = _
        have h8 : vtx4 8 ≠ top4V := by decide
        have h11 : vtx4 11 ≠ top4V := by decide
        have h13 : vtx4 13 ≠ top4V := by decide
        have h14 : vtx4 14 ≠ top4V := by decide
        simp only [update_of_ne h8, update_of_ne h11, update_of_ne h13, update_of_ne h14, hfab, hA]
        ring)
      (by intro w hw; rcases hw with rfl | rfl | rfl <;> decide)
      hdet
      (by intro w hw; rcases hw with rfl | rfl | rfl | rfl
          · exact hQ0_free 0
          · exact hQ0_free 2
          · rw [show Fin.removeNth 4 A.1 = decomp0356.vtx 2 1 by decide]; exact hQ0_free 1
          · rw [show Fin.removeNth 4 B.1 = decomp0356.vtx 2 3 by decide]; exact hQ0_free 3)
      ![0, 2, 3] (by intro m; fin_cases m <;> decide) (by intro m; fin_cases m <;> decide)
      (by intro m₁ m₂ h; fin_cases m₁ <;> fin_cases m₂ <;> simp_all)
      ![iv 28 (by decide), iv 25 (by decide), iv 21 (by decide)]
      (by intro m; fin_cases m <;> decide) (by intro m; fin_cases m <;> decide)
      (by intro m; fin_cases m <;> decide) (by intro m; fin_cases m <;> decide)
      (by intro m; fin_cases m <;> decide) (by intro m₁ m₂ h; fin_cases m₁ <;> fin_cases m₂ <;> first | exact absurd rfl h | decide)
    exact not_consistent5_of_twoPath_witness isSubspace2D_H0356 hP hirr (l₁ := 1) (l₂ := 4)
      (by decide) (A := A) (B := B) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (fun k hk ↦ Or.inl (by revert hk; fin_cases k <;> decide))
      ![0, 2, 3, 1] (by intro m; fin_cases m <;> decide)
      (by intro m₁ m₂ h; fin_cases m₁ <;> fin_cases m₂ <;> simp_all) (by decide)
      ![iv 0 (by decide), iv 1 (by decide), iv 7 (by decide), pairInitVertex (i := 1) (j := 4) (by decide)]
      (by intro m; fin_cases m <;> decide) (by intro m; fin_cases m <;> decide)
      (by intro m; fin_cases m <;> decide) (by intro m; fin_cases m <;> decide)
      (by intro m₁ m₂ h; fin_cases m₁ <;> fin_cases m₂ <;> first | exact absurd h (by decide) | decide) rfl hup1
  · -- Branch 2: `Q₁` does not collapse! Witness `(l₁=2, l₂=4, A=13, B=14, v=11, q_free=9)`.
    let A := iv 13 (by decide)
    let B := iv 14 (by decide)
    let qf := iv 9 (by decide)
    have hdet : ∃ f : Cube.Vertex 4 → K, solveDet4 (polyFn Q₁) (Fin.removeNth 4 qf.1) f ≠ 0 := by
      have hqeq : Fin.removeNth 4 qf.1 = decomp0356.vtx 3 0 := by decide
      rw [hqeq]
      exact exists_solveDet4_ne_zero_of_not_dvd_cosetMatch decomp0356 hQ₁_top hR10 hR11 hnot1 (by decide)
    have hup1 := exists_upper_l1_of_0356_branch hP hirr hQ1_ma (l₁ := 2) (by decide)
      (A := A) (B := B) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by intro k hk; revert hk; fin_cases k <;> decide)
      (w_a := vtx4 8) (w_b := vtx4 11) (sgn := -1) (by norm_num) (q_free := qf)
      (by decide) (by decide) (by decide) (by decide)
      (fun f hfab t ↦ by
        have hA : Fin.removeNth 4 A.1 = vtx4 13 := by decide
        have hB : Fin.removeNth 4 B.1 = vtx4 14 := by decide
        rw [hA, hB] at hfab
        unfold polyFn
        rw [hslice, map_add, map_mul, map_mul, eval_cosetBasis, eval_cosetBasis]
        change ((update f top4V t (vtx4 8) - update f top4V t (vtx4 11)) *
            (update f top4V t (vtx4 13) - update f top4V t (vtx4 14))) * MvPolynomial.eval _ Q₀ +
          ((update f top4V t (vtx4 8) - update f top4V t (vtx4 13)) *
            (update f top4V t (vtx4 11) - update f top4V t (vtx4 14))) * MvPolynomial.eval _ Q₁ = _
        have h8 : vtx4 8 ≠ top4V := by decide
        have h11 : vtx4 11 ≠ top4V := by decide
        have h13 : vtx4 13 ≠ top4V := by decide
        have h14 : vtx4 14 ≠ top4V := by decide
        simp only [update_of_ne h8, update_of_ne h11, update_of_ne h13, update_of_ne h14, hfab, hA]
        ring)
      (by intro w hw; rcases hw with rfl | rfl | rfl <;> decide)
      hdet
      (by intro w hw; rcases hw with rfl | rfl | rfl | rfl
          · exact hQ1_free 0
          · exact hQ1_free 1
          · rw [show Fin.removeNth 4 A.1 = decomp0356.vtx 2 2 by decide]; exact hQ1_free 2
          · rw [show Fin.removeNth 4 B.1 = decomp0356.vtx 2 3 by decide]; exact hQ1_free 3)
      ![0, 1, 3] (by intro m; fin_cases m <;> decide) (by intro m; fin_cases m <;> decide)
      (by intro m₁ m₂ h; fin_cases m₁ <;> fin_cases m₂ <;> simp_all)
      ![iv 26 (by decide), iv 25 (by decide), iv 19 (by decide)]
      (by intro m; fin_cases m <;> decide) (by intro m; fin_cases m <;> decide)
      (by intro m; fin_cases m <;> decide) (by intro m; fin_cases m <;> decide)
      (by intro m; fin_cases m <;> decide) (by intro m₁ m₂ h; fin_cases m₁ <;> fin_cases m₂ <;> first | exact absurd rfl h | decide)
    exact not_consistent5_of_twoPath_witness isSubspace2D_H0356 hP hirr (l₁ := 2) (l₂ := 4)
      (by decide) (A := A) (B := B) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (fun k hk ↦ Or.inl (by revert hk; fin_cases k <;> decide))
      ![0, 1, 3, 2] (by intro m; fin_cases m <;> decide)
      (by intro m₁ m₂ h; fin_cases m₁ <;> fin_cases m₂ <;> simp_all) (by decide)
      ![iv 0 (by decide), iv 1 (by decide), iv 7 (by decide), pairInitVertex (i := 2) (j := 4) (by decide)]
      (by intro m; fin_cases m <;> decide) (by intro m; fin_cases m <;> decide)
      (by intro m; fin_cases m <;> decide) (by intro m; fin_cases m <;> decide)
      (by intro m₁ m₂ h; fin_cases m₁ <;> fin_cases m₂ <;> first | exact absurd h (by decide) | decide) rfl hup1
  · -- Branch 3: `Q₀ + Q₁` does not collapse! Witness `(l₁=0, l₂=4, A=11, B=13, v=14, q_free=10)`.
    let A := iv 11 (by decide)
    let B := iv 13 (by decide)
    let qf := iv 10 (by decide)
    have hQ01_top : Q₀ + Q₁ = cosetBasis (decomp0356.vtx 3) 0 * (R₀₀ + R₁₀) +
        cosetBasis (decomp0356.vtx 3) 1 * (R₀₁ + R₁₁) := by
      have e0 : Q₀ = cosetBasis (decomp0356.vtx 3) 0 * R₀₀ + cosetBasis (decomp0356.vtx 3) 1 * R₀₁ := hQ₀_top
      have e1 : Q₁ = cosetBasis (decomp0356.vtx 3) 0 * R₁₀ + cosetBasis (decomp0356.vtx 3) 1 * R₁₁ := hQ₁_top
      rw [e0, e1]; ring
    have hR01_f0 (s : Fin 4) : decomp0356.vtx 3 s ∉ (R₀₀ + R₁₀).vars := fun h ↦
      (Finset.mem_union.mp (vars_add_subset _ _ h)).elim (hR00 s) (hR10 s)
    have hR01_f1 (s : Fin 4) : decomp0356.vtx 3 s ∉ (R₀₁ + R₁₁).vars := fun h ↦
      (Finset.mem_union.mp (vars_add_subset _ _ h)).elim (hR01 s) (hR11 s)
    have hdet : ∃ f : Cube.Vertex 4 → K, solveDet4 (polyFn (Q₀ + Q₁)) (Fin.removeNth 4 qf.1) f ≠ 0 := by
      have hqeq : Fin.removeNth 4 qf.1 = decomp0356.vtx 3 1 := by decide
      rw [hqeq]
      exact exists_solveDet4_ne_zero_of_not_dvd_cosetMatch decomp0356 hQ01_top hR01_f0 hR01_f1 hnot01 (by decide)
    have hQ01_ma : ∀ v, (Q₀ + Q₁).degreeOf v ≤ 1 := fun v ↦
      le_trans (degreeOf_add_le v Q₀ Q₁) (max_le (hQ0_ma v) (hQ1_ma v))
    have hup1 := exists_upper_l1_of_0356_branch hP hirr hQ01_ma (l₁ := 0) (by decide)
      (A := A) (B := B) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by intro k hk; revert hk; fin_cases k <;> decide)
      (w_a := vtx4 8) (w_b := vtx4 14) (sgn := 1) one_ne_zero (q_free := qf)
      (by decide) (by decide) (by decide) (by decide)
      (fun f hfab t ↦ by
        have hA : Fin.removeNth 4 A.1 = vtx4 11 := by decide
        have hB : Fin.removeNth 4 B.1 = vtx4 13 := by decide
        rw [hA, hB] at hfab
        unfold polyFn
        rw [hslice, map_add, map_add, map_mul, map_mul, eval_cosetBasis, eval_cosetBasis]
        change ((update f top4V t (vtx4 8) - update f top4V t (vtx4 11)) *
            (update f top4V t (vtx4 13) - update f top4V t (vtx4 14))) * MvPolynomial.eval _ Q₀ +
          ((update f top4V t (vtx4 8) - update f top4V t (vtx4 13)) *
            (update f top4V t (vtx4 11) - update f top4V t (vtx4 14))) * MvPolynomial.eval _ Q₁ = _
        have h8 : vtx4 8 ≠ top4V := by decide
        have h11 : vtx4 11 ≠ top4V := by decide
        have h13 : vtx4 13 ≠ top4V := by decide
        have h14 : vtx4 14 ≠ top4V := by decide
        simp only [update_of_ne h8, update_of_ne h11, update_of_ne h13, update_of_ne h14, hfab, hA]
        ring)
      (by intro w hw; rcases hw with rfl | rfl | rfl <;> decide)
      hdet
      (by intro w hw hmem
          rcases Finset.mem_union.mp (vars_add_subset _ _ hmem) with h0 | h1
          · rcases hw with rfl | rfl | rfl | rfl
            · exact hQ0_free 0 h0
            · exact hQ0_free 3 h0
            · exact hQ0_free 1 (by rw [show decomp0356.vtx 2 1 = Fin.removeNth 4 A.1 by decide]; exact h0)
            · exact hQ0_free 2 (by rw [show decomp0356.vtx 2 2 = Fin.removeNth 4 B.1 by decide]; exact h0)
          · rcases hw with rfl | rfl | rfl | rfl
            · exact hQ1_free 0 h1
            · exact hQ1_free 3 h1
            · exact hQ1_free 1 (by rw [show decomp0356.vtx 2 1 = Fin.removeNth 4 A.1 by decide]; exact h1)
            · exact hQ1_free 2 (by rw [show decomp0356.vtx 2 2 = Fin.removeNth 4 B.1 by decide]; exact h1))
      ![1, 2, 3] (by intro m; fin_cases m <;> decide) (by intro m; fin_cases m <;> decide)
      (by intro m₁ m₂ h; fin_cases m₁ <;> fin_cases m₂ <;> simp_all)
      ![iv 28 (by decide), iv 26 (by decide), iv 22 (by decide)]
      (by intro m; fin_cases m <;> decide) (by intro m; fin_cases m <;> decide)
      (by intro m; fin_cases m <;> decide) (by intro m; fin_cases m <;> decide)
      (by intro m; fin_cases m <;> decide) (by intro m₁ m₂ h; fin_cases m₁ <;> fin_cases m₂ <;> first | exact absurd rfl h | decide)
    exact not_consistent5_of_twoPath_witness isSubspace2D_H0356 hP hirr (l₁ := 0) (l₂ := 4)
      (by decide) (A := A) (B := B) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
      (fun k hk ↦ Or.inl (by revert hk; fin_cases k <;> decide))
      ![1, 2, 3, 0] (by intro m; fin_cases m <;> decide)
      (by intro m₁ m₂ h; fin_cases m₁ <;> fin_cases m₂ <;> simp_all) (by decide)
      ![iv 0 (by decide), iv 2 (by decide), iv 7 (by decide), pairInitVertex (i := 0) (j := 4) (by decide)]
      (by intro m; fin_cases m <;> decide) (by intro m; fin_cases m <;> decide)
      (by intro m; fin_cases m <;> decide) (by intro m; fin_cases m <;> decide)
      (by intro m₁ m₂ h; fin_cases m₁ <;> fin_cases m₂ <;> first | exact absurd h (by decide) | decide) rfl hup1

/-! ## Case 3: The reversed facet-split subspace `H₀₆₁₀₁₂ = {0, 6, 10, 12}` via coordinate reversal -/

/-- Coordinate reversal on `Cube.Vertex 4`. -/
def rev4 (v : Cube.Vertex 4) : Cube.Vertex 4 := fun i ↦ v i.rev

/-- Coordinate reversal on `Cube.Vertex 5`. -/
def rev5 (v : Cube.Vertex 5) : Cube.Vertex 5 := fun i ↦ v i.rev

theorem rev4_involutive : Function.Involutive rev4 := fun v ↦ by
  funext i; simp [rev4]

theorem rev5_involutive : Function.Involutive rev5 := fun v ↦ by
  funext i; simp [rev5]

theorem weight_rev5 (v : Cube.Vertex 5) : Cube.weight (rev5 v) = Cube.weight v := by
  revert v; decide

theorem insertNth_rev5 (i : Fin 5) (b : Bool) (v : Cube.Vertex 4) :
    (Fin.insertNth i.rev b (rev4 v) : Cube.Vertex 5) = rev5 (Fin.insertNth i b v) := by
  revert i b v; decide

def rev4Equiv : Equiv.Perm (Cube.Vertex 4) :=
  ⟨rev4, rev4, rev4_involutive, rev4_involutive⟩

def rev5InitEquiv : Equiv.Perm (Cube.InitialVertex 4) where
  toFun v := ⟨rev5 v.1, by rw [weight_rev5]; exact v.2⟩
  invFun v := ⟨rev5 v.1, by rw [weight_rev5]; exact v.2⟩
  left_inv v := Subtype.ext (rev5_involutive v.1)
  right_inv v := Subtype.ext (rev5_involutive v.1)

/-- The reversed facet-split subspace `H₀₆₁₀₁₂ = {0, 6, 10, 12}`. -/
def H061012 : Finset (Cube.Vertex 4) := {vtx4 0, vtx4 6, vtx4 10, vtx4 12}

/-- **Complete exclusion for `H₀₆₁₀₁₂ = {0, 6, 10, 12}`** via coordinate-reversal symmetry. -/
theorem not_consistent5_facetSplit_061012 [Infinite K] {P : MvPolynomial (Cube.Vertex 4) K}
    (hP : MemBracketSpan H061012 P) (hirr : Irreducible P) :
    ¬ Consistent5 (polyFn P) := by
  let P' : MvPolynomial (Cube.Vertex 4) K := rename rev4 P
  have hirr' : Irreducible P' := by
    have hinv_ren (F : MvPolynomial (Cube.Vertex 4) K) : rename rev4 (rename rev4 F) = F := by
      rw [rename_rename]
      have hid : rev4 ∘ rev4 = id := funext rev4_involutive
      rw [hid, rename_id]
      rfl
    refine ⟨fun hu ↦ hirr.not_isUnit ?_, fun F G hFG ↦ ?_⟩
    · rw [← hinv_ren P]; exact hu.map (rename rev4)
    · have hP_eq : P = rename rev4 F * rename rev4 G := by
        rw [← map_mul, ← hFG]; exact (hinv_ren P).symm
      exact (hirr.isUnit_or_isUnit hP_eq).imp
        (fun hu ↦ by rw [← hinv_ren F]; exact hu.map (rename rev4))
        (fun hu ↦ by rw [← hinv_ren G]; exact hu.map (rename rev4))
  have hP' : MemBracketSpan H0356 P' := by
    obtain ⟨D, c, rfl⟩ := hP
    let D' : CosetDecomp H0356 := {
      vtx := fun r s ↦ rev4 (D.vtx r s)
      inj := fun p₁ p₂ h ↦ D.inj (rev4_involutive.injective h)
      same_coset := fun r s₁ s₂ ↦ by
        have hm := D.same_coset r s₁ s₂
        have hrv : vxor (rev4 (D.vtx r s₁)) (rev4 (D.vtx r s₂)) = rev4 (vxor (D.vtx r s₁) (D.vtx r s₂)) := by
          funext i; rfl
        rw [hrv]
        have himg : ∀ v : Cube.Vertex 4, v ∈ H061012 → rev4 v ∈ H0356 := by decide
        exact himg _ hm
      top_eq := by rw [D.top_eq]; decide
    }
    refine ⟨D', c, ?_⟩
    simp only [P', bracketPoly, bracketProd, map_sum, map_mul, rename_C, map_prod]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    congr 1
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    generalize e r = b
    fin_cases b <;> simp [cosetBasis, D']
  intro hc
  apply not_consistent5_facetSplit_0356 hP' hirr'
  obtain ⟨h, ⟨a₀, ha₀⟩, hcons⟩ := hc
  have hrev_inv (v : Cube.InitialVertex 4) : rev5InitEquiv (rev5InitEquiv v) = v :=
    Subtype.ext (rev5_involutive v.1)
  refine ⟨rename rev5InitEquiv h, ⟨a₀ ∘ rev5InitEquiv, ?_⟩, ?_⟩
  · rw [eval_rename]
    have hcomp : (a₀ ∘ rev5InitEquiv) ∘ rev5InitEquiv = a₀ := by
      funext v; exact congrArg a₀ (hrev_inv v)
    rw [hcomp]; exact ha₀
  · intro p a ha
    rw [eval_rename] at ha
    obtain ⟨F, ⟨hFext, hFfaces⟩, hFuniq⟩ := hcons (fun _ ↦ ()) (a ∘ rev5InitEquiv) ha
    refine ⟨F ∘ rev5, ⟨fun v ↦ ?_, fun i b ↦ ?_⟩, ?_⟩
    · change F (rev5 v.1) = a v
      have := hFext (rev5InitEquiv v)
      change F (rev5 v.1) = a (rev5InitEquiv (rev5InitEquiv v)) at this
      rwa [hrev_inv] at this
    · change polyFn P' (fun v ↦ F (rev5 (Fin.insertNth i b v))) = 0
      have hev : polyFn P' (fun v ↦ F (rev5 (Fin.insertNth i b v))) =
          polyFn P (fun v ↦ F (Fin.insertNth i.rev b v)) := by
        unfold polyFn P'
        rw [eval_rename]
        congr 2; funext v
        change F (rev5 (Fin.insertNth i b (rev4 v))) = F (Fin.insertNth i.rev b v)
        have h1 : Fin.insertNth i.rev b v = rev5 (Fin.insertNth i b (rev4 v)) := by
          rw [← insertNth_rev5, rev4_involutive]
        rw [h1]
      rw [hev]
      exact hFfaces i.rev b
    · rintro G ⟨hGext, hGfaces⟩
      have hG' : G ∘ rev5 = F := hFuniq (G ∘ rev5) ⟨fun v ↦ by
        change G (rev5 v.1) = a (rev5InitEquiv v)
        exact hGext (rev5InitEquiv v), fun i b ↦ by
        have h := hGfaces i.rev b
        change polyFn P' (fun v ↦ G (Fin.insertNth i.rev b v)) = 0 at h
        unfold polyFn P' at h
        rw [eval_rename] at h
        change polyFn P (fun v ↦ (G ∘ rev5) (Fin.insertNth i b v)) = 0
        unfold polyFn
        rw [← h]
        congr 2; funext v
        change G (rev5 (Fin.insertNth i b v)) = G (Fin.insertNth i.rev b (rev4 v))
        rw [insertNth_rev5]⟩
      funext x
      have := congrFun hG' (rev5 x)
      change G (rev5 (rev5 x)) = F (rev5 x) at this
      rwa [rev5_involutive] at this

end IntegrableSystems.BHCC.ConjectureA
