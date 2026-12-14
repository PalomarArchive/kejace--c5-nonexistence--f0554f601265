module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2Collapse

/-!
# World II — the REV pole-escape residue

**Unconditional result:** `hypWorldIIRevPole` (§5). In World II, pole collapse of `REV Q` already
forces `clearedA1 (REV Q) = clearedB1 (REV Q) = 0` (`World2S2Collapse`), so the hypothesis of
`HypWorldIIRevPole` is never met. Sections 1–4 give an earlier, independent reduction to
`HypWorldIIN11` by simultaneous Möbius escape; it is kept because the generic escape is reusable.

`HypWorldIIRevPole` (see `World2Main`) concerns an `IsBHCCPoly Q` in World II
(`W₀(Q) = W₀(REV Q) = 0`) with `splitRegPoly Q ≠ 0`, whose reverse `R = REV Q` is in pole
collapse (`clearedAlpha1 R = 0`) but not in Subcase S2 (`¬ (clearedA1 R = 0 ∧ clearedB1 R = 0)`).

**Argument.** Möbius escape is applied to `Q` and `R` *simultaneously*, with one generic
parameter `c`:

1. `Q_c := invertPoly (commonTranslate c Q)` and `REV` commute with each other:
   `REV (Q_c) = (REV Q)_c` (`complementPoly_invertPoly_commonTranslate`).
2. For an `AllDegCandidate P` with `α ≠ 0`, `Δ = 0` and not all four shifted coefficients
   `(α₁, β₁, γ₁, δ₁)` zero, `clearedAlpha1 (P_c) ≠ 0` for every `c` outside a finite set
   (`exists_finset_clearedAlpha1_escape`). The proof is the one of
   `hPole_mobius_escape_or_vanishAll1`, with the single bad value of the linear factor replaced by
   the root set of the quadratic `α₁ c² + (β₁ + γ₁) c + δ₁`, which is nonzero because
   `α₁ δ₁ = β₁ γ₁`.
3. `Q` satisfies the hypothesis of (2) because `clearedAlpha1 Q ≠ 0` (a factor of
   `splitRegPoly Q`). `R` satisfies it because `(α₁, β₁, γ₁, δ₁)(R) = 0` would give
   `clearedA1 R = clearedB1 R = 0` (`clearedA1_clearedB1_eq_zero_of_vanishAll1`).
4. Hence for some `c`, `Q' := Q_c` is an `IsBHCCPoly` with `α ≠ 0`, `Δ = 0`,
   `clearedAlpha1 Q' ≠ 0` and `clearedAlpha1 (REV Q') ≠ 0`. Such a `Q'` is excluded by the
   closed strata (World I, the active shift, `|N| = 0`, the three pairwise `REV` exclusions)
   together with `HypWorldIIN11` (`not_of_clearedAlpha1_ne_zero_of_rev_of_N11`).

So `HypWorldIIRevPole` is **not** an independent open problem: it follows from `HypWorldIIN11`
(`hypWorldIIRevPole_of_hypWorldIIN11`). The same simultaneous escape also reduces Subcase S2
(`HypWorldIIS2`) to `HypWorldIIN11` plus the full-shifted-vanishing case `HypWorldIIVanishAll1`
(`hypWorldIIS2_of_N11_vanishAll1`), so World II reduces to `HypWorldIIN11` and
`HypWorldIIVanishAll1` (`allDegDisc_ne_zero_of_isBHCCPoly_of_level_N11_vanishAll1`).
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2

section RevPole

variable {K : Type*} [Field K]

/-! ## 1. `REV` commutes with the Möbius move -/

private theorem complementPoly_commonTranslate_w2rp [Infinite K] (c : K)
    (P : MvPolynomial (Vertex 4) K) :
    complementPoly (commonTranslate c P) = commonTranslate c (complementPoly P) := by
  apply MvPolynomial.funext
  intro f
  simp only [complementPoly, commonTranslate, eval_rename, AffineCubeConjugacy.eval_substitute]
  rfl

private theorem complementPoly_invertPoly_w2rp [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) :
    complementPoly (invertPoly P) = invertPoly (complementPoly P) := by
  have hprod_ne : (∏ v : Vertex 4, (X v : MvPolynomial (Vertex 4) K)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun v _ ↦ X_ne_zero v
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hprod_ne fun f hf ↦ ?_)
  rw [map_prod, Finset.prod_ne_zero_iff] at hf
  have hfnz : ∀ v : Vertex 4, f v ≠ 0 := fun v ↦ by simpa using hf v (Finset.mem_univ v)
  rw [map_sub, complementPoly, eval_rename,
    eval_invertPoly hMA (f ∘ vertexComplement) (fun v ↦ hfnz _),
    eval_invertPoly (isMultiAffine_complementPoly hMA) f hfnz, complementPoly, eval_rename]
  have hprod_eq : (∏ v : Vertex 4, (f ∘ vertexComplement) v) = ∏ v : Vertex 4, f v :=
    Equiv.prod_comp (Equiv.ofBijective vertexComplement
      ⟨fun a b h ↦ by simpa [vertexComplement_involutive] using congrArg vertexComplement h,
       fun b ↦ ⟨vertexComplement b, vertexComplement_involutive b⟩⟩) f
  have hfn_eq : (fun v : Vertex 4 ↦ ((f ∘ vertexComplement) v)⁻¹) =
      (fun v : Vertex 4 ↦ (f v)⁻¹) ∘ vertexComplement := rfl
  rw [hprod_eq, hfn_eq, sub_self]

/-- `REV (invertPoly (commonTranslate c P)) = invertPoly (commonTranslate c (REV P))`. -/
theorem complementPoly_invertPoly_commonTranslate [Infinite K] (c : K)
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) :
    complementPoly (invertPoly (commonTranslate c P)) =
      invertPoly (commonTranslate c (complementPoly P)) := by
  have hMAc : IsMultiAffine (commonTranslate c P) := fun v ↦ by
    rw [commonTranslate, degreeOf_substitute_eq_allDeg (fun _ ↦ 1) (fun _ ↦ c) (fun _ ↦ one_ne_zero)]
    exact hMA v
  rw [complementPoly_invertPoly_w2rp hMAc, complementPoly_commonTranslate_w2rp]

/-! ## 2. Generic Möbius escape -/

private theorem rename_succ_allDegAlpha_ne_zero_w2rp {P : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha P ≠ 0) :
    rename (Fin.succ : Fin 3 → Fin 4) (allDegAlpha P) ≠ 0 := fun h0 ↦
  hα ((MvPolynomial.rename_injective Fin.succ (Fin.succ_injective 3)) (by simpa using h0))

/-- A point where `α(x₁,x₂,x₃) ≠ 0` and a given cleared shifted coefficient is nonzero. -/
private theorem exists_point_of_cleared_ne_zero_w2rp [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha P ≠ 0) {F : MvPolynomial (Fin 4) K} (hF : F ≠ 0) :
    ∃ x : Fin 4 → K, eval (midTriple x) (allDegAlpha P) ≠ 0 ∧ eval x F ≠ 0 := by
  obtain ⟨x, hx⟩ := CubeType.exists_eval_ne_zero_iff.mpr
    (mul_ne_zero (rename_succ_allDegAlpha_ne_zero_w2rp hα) hF)
  have hmid : (x ∘ (Fin.succ : Fin 3 → Fin 4)) = midTriple x := by funext i; fin_cases i <;> rfl
  rw [map_mul, eval_rename, hmid] at hx
  exact ⟨x, left_ne_zero_of_mul hx, right_ne_zero_of_mul hx⟩

/-- **Generic Möbius escape.** If not all four cleared shifted coefficients vanish, then
`invertPoly (commonTranslate c P)` has `α ≠ 0` and `clearedAlpha1 ≠ 0` for all `c` outside a
finite set. -/
theorem exists_finset_clearedAlpha1_escape [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (hα : allDegAlpha P ≠ 0) (hΔ : allDegDisc P = 0)
    (hnv : ¬ (clearedAlpha1 P = 0 ∧ clearedBeta1 P = 0 ∧ clearedGamma1 P = 0 ∧
      clearedDelta1 P = 0)) :
    ∃ B : Finset K, ∀ c : K, c ∉ B →
      allDegAlpha (invertPoly (commonTranslate c P)) ≠ 0 ∧
      clearedAlpha1 (invertPoly (commonTranslate c P)) ≠ 0 := by
  classical
  -- A point `x` with `α(x₁,x₂,x₃) ≠ 0` where `(α₁, β₁, γ₁, δ₁) ≠ 0`.
  have hex : ∃ x : Fin 4 → K, eval (midTriple x) (allDegAlpha P) ≠ 0 ∧
      ¬ (eval (midTriple (shift4Val P x)) (allDegAlpha P) = 0 ∧
        eval (midTriple (shift4Val P x)) (allDegBeta P) = 0 ∧
        eval (midTriple (shift4Val P x)) (allDegGamma P) = 0 ∧
        eval (midTriple (shift4Val P x)) (allDegDelta P) = 0) := by
    by_cases ha : clearedAlpha1 P = 0
    · by_cases hb : clearedBeta1 P = 0
      · by_cases hg : clearedGamma1 P = 0
        · have hd : clearedDelta1 P ≠ 0 := fun hd ↦ hnv ⟨ha, hb, hg, hd⟩
          obtain ⟨x, hx0, hxF⟩ := exists_point_of_cleared_ne_zero_w2rp hα hd
          rw [eval_clearedDelta1 P x hx0] at hxF
          exact ⟨x, hx0, fun hall ↦ right_ne_zero_of_mul hxF hall.2.2.2⟩
        · obtain ⟨x, hx0, hxF⟩ := exists_point_of_cleared_ne_zero_w2rp hα hg
          rw [eval_clearedGamma1 P x hx0] at hxF
          exact ⟨x, hx0, fun hall ↦ right_ne_zero_of_mul hxF hall.2.2.1⟩
      · obtain ⟨x, hx0, hxF⟩ := exists_point_of_cleared_ne_zero_w2rp hα hb
        rw [eval_clearedBeta1 P x hx0] at hxF
        exact ⟨x, hx0, fun hall ↦ right_ne_zero_of_mul hxF hall.2.1⟩
    · obtain ⟨x, hx0, hxF⟩ := exists_point_of_cleared_ne_zero_w2rp hα ha
      rw [eval_clearedAlpha1 P x hx0] at hxF
      exact ⟨x, hx0, fun hall ↦ right_ne_zero_of_mul hxF hall.1⟩
  obtain ⟨x, hα0, hnz⟩ := hex
  set α0 := eval (midTriple x) (allDegAlpha P) with hα0_def
  set β0 := eval (midTriple x) (allDegBeta P)
  set γ0 := eval (midTriple x) (allDegGamma P)
  set a1 := eval (midTriple (shift4Val P x)) (allDegAlpha P) with ha1_def
  set b1 := eval (midTriple (shift4Val P x)) (allDegBeta P) with hb1_def
  set g1 := eval (midTriple (shift4Val P x)) (allDegGamma P) with hg1_def
  set d1 := eval (midTriple (shift4Val P x)) (allDegDelta P) with hd1_def
  have hdisc1 : a1 * d1 - b1 * g1 = 0 := by
    have h0 := congrArg (MvPolynomial.eval (midTriple (shift4Val P x))) hΔ
    simpa [allDegDisc] using h0
  -- The quadratic `q(c) = a1 c² + (b1 + g1) c + d1` is a nonzero polynomial.
  let q : Polynomial K := Polynomial.C a1 * Polynomial.X ^ 2 +
    Polynomial.C (b1 + g1) * Polynomial.X + Polynomial.C d1
  have hq_eval (c : K) : q.eval c = a1 * c ^ 2 + (b1 + g1) * c + d1 := by
    simp [q]
  have hq_ne : q ≠ 0 := by
    intro hq0
    have c2 : q.coeff 2 = a1 := by simp [q]
    have c1 : q.coeff 1 = b1 + g1 := by simp [q, Polynomial.coeff_C]
    have c0 : q.coeff 0 = d1 := by simp [q, Polynomial.coeff_X, Polynomial.coeff_C]
    rw [hq0, Polynomial.coeff_zero] at c2 c1 c0
    have hg : g1 = 0 := by
      have : g1 * g1 = 0 := by linear_combination hdisc1 + d1 * c2 - g1 * c1
      exact mul_self_eq_zero.mp this
    have hb : b1 = 0 := by linear_combination -c1 - hg
    exact hnz ⟨c2.symm, hb, hg, c0.symm⟩
  refine ⟨{x 1, x 2, x 3, x4Val P x, -β0 / α0, -γ0 / α0} ∪ q.roots.toFinset, ?_⟩
  intro c hc
  rw [Finset.mem_union, not_or] at hc
  obtain ⟨hc1, hc2⟩ := hc
  have hne_mem : ∀ y ∈ ({x 1, x 2, x 3, x4Val P x, -β0 / α0, -γ0 / α0} : Finset K), c ≠ y :=
    fun y hy hcy ↦ hc1 (hcy ▸ hy)
  have hx1c : x 1 ≠ c := (hne_mem (x 1) (by simp)).symm
  have hx2c : x 2 ≠ c := (hne_mem (x 2) (by simp)).symm
  have hx3c : x 3 ≠ c := (hne_mem (x 3) (by simp)).symm
  have hx4c : x4Val P x ≠ c := (hne_mem (x4Val P x) (by simp)).symm
  have hxc : ∀ i : Fin 3, midTriple x i ≠ c := fun i ↦ by fin_cases i <;> assumption
  have hxc_sh : ∀ i : Fin 3, midTriple (shift4Val P x) i ≠ c := fun i ↦ by
    fin_cases i
    · exact hx2c
    · exact hx3c
    · exact hx4c
  have hβc : α0 * c + β0 ≠ 0 := by
    intro h0
    apply hne_mem (-β0 / α0) (by simp)
    field_simp [hα0]
    linear_combination h0
  have hγc : α0 * c + γ0 ≠ 0 := by
    intro h0
    apply hne_mem (-γ0 / α0) (by simp)
    field_simp [hα0]
    linear_combination h0
  have hquad : a1 * c ^ 2 + (b1 + g1) * c + d1 ≠ 0 := by
    intro h0
    apply hc2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def, hq_eval]
    exact h0
  let Q := invertPoly (commonTranslate c P)
  let z : Fin 4 → K := ![0, (x 1 - c)⁻¹, (x 2 - c)⁻¹, (x 3 - c)⁻¹]
  obtain ⟨hαQz, hx4Qz⟩ := x4Val_invertPoly_commonTranslate c h.multiAffine hΔ x hα0 hxc hβc hγc
  have hαQ_ne : allDegAlpha Q ≠ 0 := fun h0 ↦ hαQz (by rw [h0, map_zero])
  have hmid_sh_z : midTriple (shift4Val Q z) =
      fun i : Fin 3 ↦ (midTriple (shift4Val P x) i - c)⁻¹ := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact hx4Qz
  obtain ⟨hαQ1, _, _, _⟩ :=
    eval_allDegCoeffs_invertPoly_commonTranslate c h.multiAffine (midTriple (shift4Val P x)) hxc_sh
  rw [← hmid_sh_z] at hαQ1
  have hznz_sh : ∀ i : Fin 3, (midTriple (shift4Val P x) i - c)⁻¹ ≠ 0 :=
    fun i ↦ inv_ne_zero (sub_ne_zero.mpr (hxc_sh i))
  have hw1_ne : ((midTriple (shift4Val P x) 0 - c)⁻¹) ^ 4 *
      ((midTriple (shift4Val P x) 1 - c)⁻¹) ^ 6 *
      ((midTriple (shift4Val P x) 2 - c)⁻¹) ^ 4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 4 (hznz_sh 0)) (pow_ne_zero 6 (hznz_sh 1)))
      (pow_ne_zero 4 (hznz_sh 2))
  have hαQ1_ne : eval (midTriple (shift4Val Q z)) (allDegAlpha Q) ≠ 0 := by
    rw [hαQ1, hmid_sh_z]
    exact mul_ne_zero hw1_ne hquad
  refine ⟨hαQ_ne, fun h0 ↦ ?_⟩
  have hev := congrArg (MvPolynomial.eval z) h0
  rw [eval_clearedAlpha1 Q z hαQz, map_zero] at hev
  exact mul_ne_zero (pow_ne_zero _ hαQz) hαQ1_ne hev

/-! ## 3. Both `Q` and `REV Q` out of pole collapse -/

private theorem allDegAlpha_complementPoly_ne_zero_w2rp {P : MvPolynomial (Vertex 4) K}
    (hα : allDegAlpha P ≠ 0) : allDegAlpha (complementPoly P) ≠ 0 := by
  intro h0
  rw [allDegAlpha_complementPoly] at h0
  exact hα (MvPolynomial.rename_injective Fin.rev Fin.rev_injective (h0.trans (map_zero _).symm))

private theorem allDegDisc_complementPoly_eq_zero_w2rp {P : MvPolynomial (Vertex 4) K}
    (hΔ : allDegDisc P = 0) : allDegDisc (complementPoly P) = 0 := by
  unfold allDegDisc at hΔ ⊢
  rw [allDegAlpha_complementPoly, allDegBeta_complementPoly, allDegGamma_complementPoly,
    allDegDelta_complementPoly, ← map_mul, ← map_mul, ← map_sub]
  have hcomm : allDegAlpha P * allDegDelta P - allDegGamma P * allDegBeta P = 0 := by
    linear_combination hΔ
  rw [hcomm, map_zero]

/-- **No `IsBHCCPoly Q` with `α ≠ 0`, `Δ = 0` has both `Q` and `REV Q` outside pole collapse,
given `HypWorldIIN11`.** All other strata are closed unconditionally. -/
theorem not_of_clearedAlpha1_ne_zero_of_rev_of_N11 [IsAlgClosed K] [CharZero K]
    (hN11 : HypWorldIIN11 K) {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0) (hα1 : clearedAlpha1 Q ≠ 0)
    (hα1R : clearedAlpha1 (complementPoly Q) ≠ 0) : False := by
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  rcases allDeg_splitLayer_trichotomy hCQ hα hΔ with hp | ⟨_, hA1⟩ | ⟨hreg, _⟩
  · exact hα1 hp
  · -- Active shift: World I if `W₀ ≠ 0`, otherwise `W₀ ≠ 0` is forced.
    by_cases hW0 : wronskian0 Q = 0
    · exact wronskian0_ne_zero_of_clearedAlpha1_ne_zero_clearedA1_eq_zero hα hα1 hA1 hW0
    · have hW0R : wronskian0 (complementPoly Q) ≠ 0 := fun h0 ↦
        hW0 ((wronskian0_complementPoly_eq_zero_iff hCQ hα hΔ).mp h0)
      exact not_worldI_of_isBHCCPoly hQ hα hΔ hW0 hW0R hα1 hA1
        (clearedB1_eq_zero_of_clearedA1_eq_zero hα hΔ hα1 hA1)
  · obtain ⟨m₀, m₁, hne, hfac0, hfac1⟩ := exists_two_facet_collapse_of_splitReg hCQ hΔ hreg
    have hW0 : wronskian0 Q = 0 :=
      wronskian0_eq_zero_of_two_facet_collapse hCQ.multiAffine hΔ hreg hne hfac0 hfac1
    have hW0R : wronskian0 (complementPoly Q) = 0 :=
      wronskian0_complementPoly_eq_zero_of_wronskian0_eq_zero hCQ hα hΔ hW0
    let R := complementPoly Q
    have hR : IsBHCCPoly R := isBHCCPoly_complementPoly_iff.mpr hQ
    have hCR : AllDegCandidate R := (allDegCandidate_of_isBHCCPoly hR).1
    have hαR : allDegAlpha R ≠ 0 := allDegAlpha_complementPoly_ne_zero_w2rp hα
    have hΔR : allDegDisc R = 0 := allDegDisc_complementPoly_eq_zero_w2rp hΔ
    obtain ⟨hregR, hRpos⟩ : splitRegPoly R ≠ 0 ∧
        ((∃ n₀' : Fin 4, clearedGradY R (lagW3 n₀') ≠ 0 ∧
            ∀ n : Fin 4, n ≠ n₀' → clearedGradY R (lagW3 n) = 0) ∨
          (∃ n₀' n₁' : Fin 4, n₀' < n₁' ∧
            clearedGradY R (lagW3 n₀') ≠ 0 ∧ clearedGradY R (lagW3 n₁') ≠ 0 ∧
            ∀ n : Fin 4, n ≠ n₀' → n ≠ n₁' → clearedGradY R (lagW3 n) = 0)) := by
      rcases allDeg_splitLayer_trichotomy hCR hαR hΔR with hpR | ⟨_, hA1R⟩ | ⟨hregR, _⟩
      · exact absurd hpR hα1R
      · exact absurd hW0R (wronskian0_ne_zero_of_clearedAlpha1_ne_zero_clearedA1_eq_zero hαR hα1R hA1R)
      · obtain ⟨m₀', m₁', hne', hfac0', hfac1'⟩ :=
          exists_two_facet_collapse_of_splitReg hCR hΔR hregR
        rcases card_N_trichotomy_of_two_facet_collapse hne' hfac0' hfac1' with hN0R | hN1R | hN2R
        · exact (not_worldII_N0_of_isBHCCPoly hR hΔR hregR hN0R).elim
        · exact ⟨hregR, Or.inl hN1R⟩
        · exact ⟨hregR, Or.inr hN2R⟩
    rcases card_N_trichotomy_of_two_facet_collapse hne hfac0 hfac1 with
      hN0 | ⟨n₀, hn₀, hother⟩ | ⟨n₀, n₁, hlt, hn₀, hn₁, hother⟩
    · exact not_worldII_N0_of_isBHCCPoly hQ hΔ hreg hN0
    · rcases hRpos with ⟨n₀', hn₀', hother'⟩ | ⟨n₀', n₁', hlt', hn₀', hn₁', hother'⟩
      · exact hN11 Q hQ hα hΔ hW0 hW0R hreg hregR n₀ n₀' hn₀ hother hn₀' hother'
      · exact not_N1_and_rev_N2 hCQ hCR hα hΔ hreg hregR hn₀ hother hlt' hn₀' hn₁' hother'
    · rcases hRpos with ⟨n₀', hn₀', hother'⟩ | ⟨n₀', n₁', hlt', hn₀', hn₁', hother'⟩
      · exact not_N2_and_rev_N1 hCQ hCR hα hΔ hreg hregR hlt hn₀ hn₁ hother hn₀' hother'
      · exact not_N2_and_rev_N2 hCQ hCR hα hΔ hreg hregR hlt hn₀ hn₁ hother hlt' hn₀' hn₁' hother'

/-! ## 4. Simultaneous escape, the REV pole-escape residue, and Subcase S2 -/

/-- **Simultaneous generic Möbius escape.** If neither `Q` nor `REV Q` has all four cleared
shifted coefficients `(α₁, β₁, γ₁, δ₁)` zero, then (given `HypWorldIIN11`) `Q` is not `IsBHCCPoly`
with `α ≠ 0`, `Δ = 0`. -/
theorem not_of_not_vanishAll1_of_rev_of_N11 [IsAlgClosed K] [CharZero K]
    (hN11 : HypWorldIIN11 K) {Q : MvPolynomial (Vertex 4) K} (hQ : IsBHCCPoly Q)
    (hα : allDegAlpha Q ≠ 0) (hΔ : allDegDisc Q = 0)
    (hnvQ : ¬ (clearedAlpha1 Q = 0 ∧ clearedBeta1 Q = 0 ∧ clearedGamma1 Q = 0 ∧
      clearedDelta1 Q = 0))
    (hnvR : ¬ (clearedAlpha1 (complementPoly Q) = 0 ∧ clearedBeta1 (complementPoly Q) = 0 ∧
      clearedGamma1 (complementPoly Q) = 0 ∧ clearedDelta1 (complementPoly Q) = 0)) : False := by
  classical
  have hCQ : AllDegCandidate Q := (allDegCandidate_of_isBHCCPoly hQ).1
  have hR : IsBHCCPoly (complementPoly Q) := isBHCCPoly_complementPoly_iff.mpr hQ
  have hCR : AllDegCandidate (complementPoly Q) := (allDegCandidate_of_isBHCCPoly hR).1
  have hαR : allDegAlpha (complementPoly Q) ≠ 0 := allDegAlpha_complementPoly_ne_zero_w2rp hα
  have hΔR : allDegDisc (complementPoly Q) = 0 := allDegDisc_complementPoly_eq_zero_w2rp hΔ
  obtain ⟨BQ, hBQ⟩ := exists_finset_clearedAlpha1_escape hCQ hα hΔ hnvQ
  obtain ⟨BR, hBR⟩ := exists_finset_clearedAlpha1_escape hCR hαR hΔR hnvR
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset (BQ ∪ BR)
  rw [Finset.mem_union, not_or] at hc
  obtain ⟨hαQ', hα1Q'⟩ := hBQ c hc.1
  have hα1R' := (hBR c hc.2).2
  rw [← complementPoly_invertPoly_commonTranslate c hCQ.multiAffine] at hα1R'
  have hQ' : IsBHCCPoly (invertPoly (commonTranslate c Q)) :=
    isBHCCPoly_invertPoly (isBHCCPoly_commonTranslate c hQ)
  have hΔQ' : allDegDisc (invertPoly (commonTranslate c Q)) = 0 :=
    allDegDisc_invertPoly_eq_zero (allDegCandidate_commonTranslate c hCQ).multiAffine
      (allDegDisc_commonTranslate_eq_zero c hCQ.multiAffine hΔ)
  exact not_of_clearedAlpha1_ne_zero_of_rev_of_N11 hN11 hQ' hαQ' hΔQ' hα1Q' hα1R'

/-- **`HypWorldIIRevPole` follows from `HypWorldIIN11`.** -/
theorem hypWorldIIRevPole_of_hypWorldIIN11 [IsAlgClosed K] [CharZero K]
    (hN11 : HypWorldIIN11 K) : HypWorldIIRevPole K := by
  intro Q hQ hα hΔ _ _ hreg _ hα1R hAB
  have hα1Q : clearedAlpha1 Q ≠ 0 := fun h0 ↦ hreg (by simp [splitRegPoly, h0])
  exact not_of_not_vanishAll1_of_rev_of_N11 hN11 hQ hα hΔ (fun h ↦ hα1Q h.1)
    (fun ⟨ha, hb, hg, hd⟩ ↦ hAB (clearedA1_clearedB1_eq_zero_of_vanishAll1
      (allDegAlpha_complementPoly_ne_zero_w2rp hα) ha hb hg hd))

/-- **OPEN hypothesis (World II, full shifted vanishing).** The part of Subcase S2 in which all
four cleared shifted coefficients `(α₁, β₁, γ₁, δ₁)` vanish. -/
def HypWorldIIVanishAll1 (K : Type*) [Field K] : Prop :=
  ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → allDegAlpha Q ≠ 0 →
    allDegDisc Q = 0 → wronskian0 Q = 0 → wronskian0 (complementPoly Q) = 0 →
    clearedAlpha1 Q = 0 → clearedBeta1 Q = 0 → clearedGamma1 Q = 0 → clearedDelta1 Q = 0 → False

/-- **Subcase S2 reduces to `HypWorldIIN11` and `HypWorldIIVanishAll1`** (applied to `Q` or to
`REV Q`): outside full shifted vanishing, the simultaneous escape applies. -/
theorem hypWorldIIS2_of_N11_vanishAll1 [IsAlgClosed K] [CharZero K]
    (hN11 : HypWorldIIN11 K) (hV : HypWorldIIVanishAll1 K) : HypWorldIIS2 K := by
  intro Q hQ hα hΔ hW0 hW0R _ _ _
  have hR : IsBHCCPoly (complementPoly Q) := isBHCCPoly_complementPoly_iff.mpr hQ
  have hαR := allDegAlpha_complementPoly_ne_zero_w2rp hα
  have hΔR := allDegDisc_complementPoly_eq_zero_w2rp hΔ
  have hW0RR : wronskian0 (complementPoly (complementPoly Q)) = 0 := by
    rw [complementPoly_involutive]; exact hW0
  refine not_of_not_vanishAll1_of_rev_of_N11 hN11 hQ hα hΔ ?_ ?_
  · exact fun ⟨ha, hb, hg, hd⟩ ↦ hV Q hQ hα hΔ hW0 hW0R ha hb hg hd
  · exact fun ⟨ha, hb, hg, hd⟩ ↦ hV _ hR hαR hΔR hW0R hW0RR ha hb hg hd

/-- **Branch II closure from `hLevel`, `HypWorldIIN11` and `HypWorldIIS2` only**
(`HypWorldIIRevPole` discharged by `hypWorldIIRevPole_of_hypWorldIIN11`). -/
theorem allDegDisc_ne_zero_of_isBHCCPoly_of_level_N11_S2 [IsAlgClosed K] [CharZero K]
    (hLevel : ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → layerPoly Q = 0 → False)
    (hN11 : HypWorldIIN11 K) (hS2 : HypWorldIIS2 K)
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) :
    allDegDisc P ≠ 0 :=
  allDegDisc_ne_zero_of_isBHCCPoly_of_level_and_worldII_open hLevel hN11 hS2
    (hypWorldIIRevPole_of_hypWorldIIN11 hN11) h

/-- **Branch II closure from `hLevel`, `HypWorldIIN11` and `HypWorldIIVanishAll1` only.** -/
theorem allDegDisc_ne_zero_of_isBHCCPoly_of_level_N11_vanishAll1 [IsAlgClosed K] [CharZero K]
    (hLevel : ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → layerPoly Q = 0 → False)
    (hN11 : HypWorldIIN11 K) (hV : HypWorldIIVanishAll1 K)
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) :
    allDegDisc P ≠ 0 :=
  allDegDisc_ne_zero_of_isBHCCPoly_of_level_N11_S2 hLevel hN11
    (hypWorldIIS2_of_N11_vanishAll1 hN11 hV) h

/-! ## 5. Unconditional: `HypWorldIIRevPole` is vacuous -/

/-- **`HypWorldIIRevPole` holds unconditionally.** In World II, pole collapse of `REV Q` forces
`clearedA1 (REV Q) = clearedB1 (REV Q) = 0` (`clearedA1_clearedB1_eq_zero_of_clearedAlpha1_eq_zero`),
which the hypothesis excludes. -/
theorem hypWorldIIRevPole [IsAlgClosed K] [CharZero K] : HypWorldIIRevPole K := by
  intro Q _ hα hΔ hW0 _ _ _ hα1R hAB
  have hW0RR : wronskian0 (complementPoly (complementPoly Q)) = 0 := by
    rw [complementPoly_involutive]; exact hW0
  exact hAB (clearedA1_clearedB1_eq_zero_of_clearedAlpha1_eq_zero
    (allDegAlpha_complementPoly_ne_zero_w2rp hα) (allDegDisc_complementPoly_eq_zero_w2rp hΔ)
    hW0RR hα1R)

/-- **Subcase S2 is exactly the full-shifted-vanishing case:** `HypWorldIIVanishAll1 → HypWorldIIS2`
(the converse is immediate, since full shifted vanishing implies `clearedA1 = clearedB1 = 0`). -/
theorem hypWorldIIS2_of_vanishAll1 [CharZero K] (hV : HypWorldIIVanishAll1 K) :
    HypWorldIIS2 K := by
  intro Q hQ hα hΔ hW0 hW0R hα1 _ _
  obtain ⟨hb, hg, hd⟩ := vanishAll1_of_clearedAlpha1_eq_zero hα hΔ hW0R hα1
  exact hV Q hQ hα hΔ hW0 hW0R hα1 hb hg hd

/-- **Branch II closure from `hLevel`, `HypWorldIIN11` and `HypWorldIIS2`**, with the unconditional
`hypWorldIIRevPole`. -/
theorem allDegDisc_ne_zero_of_isBHCCPoly_of_level_N11_S2' [IsAlgClosed K] [CharZero K]
    (hLevel : ∀ Q : MvPolynomial (Vertex 4) K, IsBHCCPoly Q → layerPoly Q = 0 → False)
    (hN11 : HypWorldIIN11 K) (hS2 : HypWorldIIS2 K)
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) :
    allDegDisc P ≠ 0 :=
  allDegDisc_ne_zero_of_isBHCCPoly_of_level_and_worldII_open hLevel hN11 hS2 hypWorldIIRevPole h

end RevPole

end IntegrableSystems.BHCC.GlobalO1Branch2W2
