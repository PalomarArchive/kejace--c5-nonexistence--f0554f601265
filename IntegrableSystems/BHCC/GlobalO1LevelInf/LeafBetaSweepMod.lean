module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaGraph
public import IntegrableSystems.BHCC.GlobalO1LevelInf.C0Engines

/-!
# Triangular sweeps on a hypersurface of a collapse (`LeafBetaSweepMod`, O1 lane BETA)

`eval_zero_of_sweepN` (module `C0Engines`) sweeps `n` lowers of an upper face `r` on a collapse `φ`
and needs the test polynomial to vanish at the profile for all data. On the graph of a common
factor `q` of a lower face (module `LeafBetaGraph`) the test polynomial only vanishes on the
hypersurface `q = 0`. This module gives the sweep on that hypersurface. The sweeping vertices must
not occur in `q`, so the sweep stays on `q = 0`. The conclusion is a divisibility by `q`.

* `sweepSpec φ r z F`: `F` at the profile of upper `r`, with the constants `z m` at the solved slots,
  as a polynomial in the data.
* `lowerNC P φ m e t₁ t₂`: the two-point minor of the cleared pair of lower `m` along the vertex `e`;
  `lowerNC_eq`: it is `(t₂ - t₁)` times the Wronskian of `P` at the slot of `e` in lower `m`.
* `dvd_or_dvd_sweepSpec_of_sweepN_mod`: **the sweep modulo `q`.** If `F` vanishes at the profile of
  upper `r` at the points of `q = 0` where `Gopen` and the swept slopes are nonzero, then `q` divides
  `Gopen · ∏ A_{k j} · ∏ lowerNC`, or `q` divides `sweepSpec φ r z F` for every `z`.
* `dvd_or_dvd_sweepSpec_wronskian_of_dvd_twoPoint`: the case that the graph device produces. If `q`
  divides the two-point Wronskian of upper `i` in the slot of `Z_{j₀}` and the three other lowers
  are swept by vertices that do not occur in `q`, then `q` divides the product of the three slopes
  and the three slot Wronskians, or `q` divides the Wronskian of `P` at the slot of `Z_{j₀}`, taken at
  the direct coordinates of upper `i` with arbitrary constants at the solved slots.

No statement assumes Stratum 5c.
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

section LeafBetaSweepMod

variable {K : Type*} [Field K]

/-- `F` at the profile of upper `r`: direct vertices through `φ`, the constant `z m` at the slot of
lower `m`. -/
def sweepSpec (φ : InitialVertex 4 → InitialVertex 4) (r : Fin 5) (z : Fin 5 → K)
    (F : MvPolynomial NonTop4 K) : MvPolynomial (InitialVertex 4) K :=
  aeval (fun u : NonTop4 ↦
    if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then
      (X (φ ⟨Fin.insertNth r true u.1, hw⟩) : MvPolynomial (InitialVertex 4) K)
    else C (z (missCoord (Fin.insertNth r true u.1)))) F

theorem eval_sweepSpec (φ : InitialVertex 4 → InitialVertex 4) (r : Fin 5) (z : Fin 5 → K)
    (F : MvPolynomial NonTop4 K) (a : InitialData 4 K) :
    eval a (sweepSpec φ r z F) = eval (sweepProf φ a r z) F := by
  rw [sweepSpec, eval_aeval_eq]
  refine congrArg (fun g ↦ MvPolynomial.eval g F) (funext fun u ↦ ?_)
  unfold sweepProf; split_ifs <;> simp

/-- Substitution of the constant `c` for the variable `w₀`. -/
def _p_GlobalO1LevelInf_LeafBetaSweepMod_subC (w₀ : InitialVertex 4) (c : K) :
    InitialVertex 4 → MvPolynomial (InitialVertex 4) K :=
  fun w ↦ if w = w₀ then C c else X w

private theorem eval_subC (w₀ : InitialVertex 4) (c : K) (a : InitialData 4 K)
    (R : MvPolynomial (InitialVertex 4) K) :
    eval a (aeval (_p_GlobalO1LevelInf_LeafBetaSweepMod_subC w₀ c) R) = eval (update a w₀ c) R := by
  rw [eval_aeval_eq]; refine congrArg (fun g ↦ MvPolynomial.eval g R) (funext fun w ↦ ?_)
  dsimp only [_p_GlobalO1LevelInf_LeafBetaSweepMod_subC]; by_cases hw : w = w₀
  · subst hw; simp
  · simp [hw]

/-- The two-point minor of the cleared pair `(B_m, A_m)` of lower `m` along the vertex `e`. -/
def lowerNC (P : MvPolynomial (Vertex 4) K) (φ : InitialVertex 4 → InitialVertex 4) (m : Fin 5)
    (e : InitialVertex 4) (t₁ t₂ : K) : MvPolynomial (InitialVertex 4) K :=
  aeval (_p_GlobalO1LevelInf_LeafBetaSweepMod_subC e t₁) (rename φ (lowerB4 (polyFn P) m)) *
      aeval (_p_GlobalO1LevelInf_LeafBetaSweepMod_subC e t₂) (rename φ (lowerA4 (polyFn P) m)) -
    aeval (_p_GlobalO1LevelInf_LeafBetaSweepMod_subC e t₂) (rename φ (lowerB4 (polyFn P) m)) *
      aeval (_p_GlobalO1LevelInf_LeafBetaSweepMod_subC e t₁) (rename φ (lowerA4 (polyFn P) m))

theorem eval_lowerNC (P : MvPolynomial (Vertex 4) K) (φ : InitialVertex 4 → InitialVertex 4)
    (m : Fin 5) (e : InitialVertex 4) (t₁ t₂ : K) (a : InitialData 4 K) :
    eval a (lowerNC P φ m e t₁ t₂) =
      eval (update a e t₁ ∘ φ) (lowerB4 (polyFn P) m) *
        eval (update a e t₂ ∘ φ) (lowerA4 (polyFn P) m) -
      eval (update a e t₂ ∘ φ) (lowerB4 (polyFn P) m) *
        eval (update a e t₁ ∘ φ) (lowerA4 (polyFn P) m) := by
  simp only [lowerNC, map_sub, map_mul, eval_subC, eval_rename]

/-- The two-point minor along `e` is `(t₂ - t₁)` times the Wronskian of `P` at the slot `v₀` of `e`
in lower `m`. -/
theorem lowerNC_eq [Infinite K] {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (φ : InitialVertex 4 → InitialVertex 4) (m : Fin 5) (e : InitialVertex 4) (v₀ : NonTop4)
    (hiff : ∀ u : NonTop4, φ (lowerInitSub m u) = e ↔ u = v₀) (t₁ t₂ : K) :
    lowerNC P φ m e t₁ t₂ =
      C (t₂ - t₁) * rename (φ ∘ lowerInitSub m) (wronskianSub P v₀) := by
  refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (g := (1 : MvPolynomial (InitialVertex 4) K)) one_ne_zero fun a _ ↦ ?_)
  rw [map_sub, eval_lowerNC, map_mul, eval_C, eval_rename]
  have hcomp (t : K) : ((update a e t ∘ φ) ∘ lowerInitSub m) =
      update (a ∘ φ ∘ lowerInitSub m) v₀ t := by
    funext u; dsimp only [Function.comp_apply]
    by_cases hu : u = v₀
    · rw [hu, update_self, (hiff v₀).mpr rfl, update_self]
    · rw [update_of_ne hu, update_of_ne (fun heq ↦ hu ((hiff u).mp heq))]; rfl
  rw [lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA,
    eval_rename, eval_rename, eval_rename, eval_rename, hcomp, hcomp]
  set g : NonTop4 → K := a ∘ φ ∘ lowerInitSub m with hg
  have hAdeg : (topASub P).degreeOf v₀ ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v₀
  have hBdeg : (topBSub P).degreeOf v₀ ≤ 1 := degreeOf_restrictNonTop_le hMA v₀
  have hA1 := eval_update_of_degreeOf_le_one hAdeg g t₁
  have hA2 := eval_update_of_degreeOf_le_one hAdeg g t₂
  have hA0 := eval_update_of_degreeOf_le_one hAdeg g (g v₀)
  rw [update_eq_self] at hA0
  have hB1 := eval_update_of_degreeOf_le_one hBdeg g t₁
  have hB2 := eval_update_of_degreeOf_le_one hBdeg g t₂
  have hB0 := eval_update_of_degreeOf_le_one hBdeg g (g v₀)
  rw [update_eq_self] at hB0
  rw [hA1, hA2, hB1, hB2, wronskianSub, map_sub, map_mul, map_mul, hA0, hB0]
  ring

/-- **Triangular sweep on the hypersurface `q = 0`.** Let `k : Fin n → Fin 5` be distinct lowers
`≠ r`, swept by the vertices `v j` (hidden from upper `r`, triangular, and not occurring in `q`).
If `F` is independent of the slots of the lowers that are not swept and vanishes at the profile of
upper `r` at every point of `q = 0` where `Gopen` and the swept slopes are nonzero, then `q` divides
`Gopen · ∏ A_{k j} · ∏ lowerNC`, or `q` divides `F` at the direct coordinates of upper `r` with
arbitrary constants `z` at the solved slots. -/
theorem dvd_or_dvd_sweepSpec_of_sweepN_mod [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (φ : InitialVertex 4 → InitialVertex 4) (r : Fin 5) {n : ℕ}
    (k : Fin n → Fin 5) (hk_inj : Injective k) (hk_ne : ∀ j, k j ≠ r)
    (v : Fin n → InitialVertex 4)
    (hv_not_up : ∀ (j : Fin n) (u : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4),
      φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ v j)
    (hv_tri : ∀ i j : Fin n, i < j → ∀ u : NonTop4, φ (lowerInitSub (k i) u) ≠ v j)
    {q : MvPolynomial (InitialVertex 4) K} {w₀ : InitialVertex 4}
    (hq : Irreducible q) (hqdeg : q.degreeOf w₀ = 1) (hvq : ∀ j, v j ∉ q.vars)
    (Gopen : MvPolynomial (InitialVertex 4) K) (t₁ t₂ : Fin n → K)
    (F : MvPolynomial NonTop4 K)
    (hF_indep : ∀ m : Fin 5, m ≠ r → (∀ j, k j ≠ m) → ∀ (g : NonTop4 → K) (c : K),
      eval (update g (upSlot r m) c) F = eval g F)
    (hvan : ∀ a : InitialData 4 K, eval a q = 0 → eval a Gopen ≠ 0 →
      (∀ j, eval (a ∘ φ) (lowerA4 (polyFn P) (k j)) ≠ 0) →
      eval (collapseUpperProf P φ a r) F = 0)
    (z : Fin 5 → K) :
    q ∣ Gopen * (∏ j, rename φ (lowerA4 (polyFn P) (k j))) *
        (∏ j, lowerNC P φ (k j) (v j) (t₁ j) (t₂ j)) ∨
      q ∣ sweepSpec φ r z F := by
  classical
  let M : MvPolynomial (InitialVertex 4) K :=
    Gopen * (∏ j, rename φ (lowerA4 (polyFn P) (k j))) *
      ∏ j, lowerNC P φ (k j) (v j) (t₁ j) (t₂ j)
  have hM_eval (a : InitialData 4 K) : eval a M ≠ 0 ↔ eval a Gopen ≠ 0 ∧
      (∀ j, eval (a ∘ φ) (lowerA4 (polyFn P) (k j)) ≠ 0) ∧
      ∀ j, eval a (lowerNC P φ (k j) (v j) (t₁ j) (t₂ j)) ≠ 0 := by
    simp only [M, map_mul, map_prod, eval_rename, ne_eq, mul_eq_zero, Finset.prod_eq_zero_iff,
      Finset.mem_univ, true_and, not_or, not_exists]
    tauto
  let T : ℕ → Prop := fun m ↦ ∀ a : InitialData 4 K, eval a q = 0 → eval a M ≠ 0 →
    ∀ z : Fin 5 → K, (∀ j : Fin n, j.val < m → z (k j) = lowerZ P φ a (k j)) →
      eval (sweepProf φ a r z) F = 0
  have hTn : T n := by
    intro a haq ha z hz
    obtain ⟨hG, hlow, -⟩ := (hM_eval a).mp ha
    rw [eval_eq_of_indep_finset F
      ((Finset.univ.filter fun m : Fin 5 ↦ m ≠ r ∧ ∀ j, k j ≠ m).image (upSlot r)) ?_ _
      (collapseUpperProf P φ a r) ?_]
    · exact hvan a haq hG hlow
    · intro u hu g c
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨hmr, hmk⟩ := (Finset.mem_filter.mp hm).2
      exact hF_indep m hmr hmk g c
    · intro u hu
      rw [collapseUpperProf_eq_sweepProf]; unfold sweepProf
      split_ifs with hw
      · rfl
      · obtain ⟨hu_eq, hmr⟩ := eq_upSlot_of_not_lt r u hw
        by_cases hmk : ∃ j, k j = missCoord (Fin.insertNth r true u.1)
        · obtain ⟨j, hj⟩ := hmk; rw [← hj]; exact hz j j.2
        · push_neg at hmk
          exact absurd (Finset.mem_image.mpr ⟨_, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hmr, hmk⟩, hu_eq.symm⟩) hu
  have hstep : ∀ m, (hm : m < n) → T (m + 1) → T m := by
    intro m hm hT a haq ha z hz
    let jm : Fin n := ⟨m, hm⟩
    obtain ⟨-, hlow, hP⟩ := (hM_eval a).mp ha
    let Aq := uniSlice (v jm) a (rename φ (lowerA4 (polyFn P) (k jm)))
    let Bq := uniSlice (v jm) a (rename φ (lowerB4 (polyFn P) (k jm)))
    let Mq := uniSlice (v jm) a M
    have hAq : Aq ≠ 0 := fun h0 ↦ hlow jm (by
      have h1 := congrArg (Polynomial.eval (a (v jm))) h0
      rwa [uniSlice_eval, update_eq_self, eval_rename, Polynomial.eval_zero] at h1)
    have hMq : Mq ≠ 0 := fun h0 ↦ ha (by
      have h1 := congrArg (Polynomial.eval (a (v jm))) h0
      rwa [uniSlice_eval, update_eq_self, Polynomial.eval_zero] at h1)
    have hncq : ∃ x₁ x₂ : K, Bq.eval x₁ * Aq.eval x₂ ≠ Bq.eval x₂ * Aq.eval x₁ := by
      refine ⟨t₁ jm, t₂ jm, ?_⟩
      simp only [Aq, Bq, uniSlice_eval, eval_rename]
      have h1 := hP jm; rw [eval_lowerNC] at h1; exact sub_ne_zero.mp h1
    have hinf := rat_image_infinite hAq hMq hncq
    let s := upSlot r (k jm)
    let g := sweepProf φ a r z
    have hpq : uniSlice s g F = 0 := by
      refine poly_eq_zero_of_eval_zero_on_infinite hinf ?_
      rintro y ⟨t, -, hMt, rfl⟩
      rw [uniSlice_eval]
      have hMa' : eval (update a (v jm) t) M ≠ 0 := by
        have h1 := hMt; dsimp only [Mq] at h1; rwa [uniSlice_eval] at h1
      have haq' : eval (update a (v jm) t) q = 0 := by
        rw [eval_update_of_notMem_vars (hvq jm)]; exact haq
      have hT' := hT (update a (v jm) t) haq' hMa'
        (update z (k jm) (-Bq.eval t / Aq.eval t)) ?_
      · rwa [sweepProf_update φ _ r z (hk_ne jm),
          sweepProf_update_data_of_not_up φ a r z _ t (hv_not_up jm)] at hT'
      · intro j hj
        by_cases hjm : j = jm
        · subst hjm
          rw [update_self]
          simp only [Aq, Bq, uniSlice_eval, eval_rename, lowerZ]
        · have hkj : k j ≠ k jm := fun h ↦ hjm (hk_inj h)
          have hjlt : j.val < m := by
            have : j.val ≠ m := fun h ↦ hjm (Fin.ext h)
            omega
          rw [update_of_ne hkj, hz j hjlt,
            lowerZ_update_of_not_mem hMA φ a (k j) (v jm) t (hv_tri j jm hjlt)]
    have h1 := congrArg (Polynomial.eval (g s)) hpq
    rwa [uniSlice_eval, update_eq_self, Polynomial.eval_zero] at h1
  have hT0 : T 0 := by
    have key : ∀ d, T (n - d) := by
      intro d
      induction d with
      | zero => simpa using hTn
      | succ d ih =>
        by_cases hd : d < n
        · have he : n - d = (n - (d + 1)) + 1 := by omega
          rw [he] at ih; exact hstep _ (by omega) ih
        · have he : n - (d + 1) = n - d := by omega
          rw [he]; exact ih
    simpa using key n
  have hdvd : q ∣ M * sweepSpec φ r z F := by
    refine dvd_of_irred_degreeOf_eq_one_of_eval_zero hq hqdeg fun a haq ↦ ?_
    rw [map_mul]
    by_cases hMa : eval a M = 0
    · rw [hMa, zero_mul]
    · rw [eval_sweepSpec, hT0 a haq hMa z (fun j hj ↦ absurd hj (Nat.not_lt_zero _)), mul_zero]
  exact (UniqueFactorizationMonoid.irreducible_iff_prime.mp hq).dvd_or_dvd hdvd

/-- **Graph device followed by the sweep of the three other lowers.** Let `q` be irreducible, of
degree one in some variable, and divide the two-point Wronskian of upper `i` in the slot of
`Z_{j₀}` on the collapse `φ` (first alternative of `dvd_rename_upperTwoPoint4_or_dvd_upper`). Let
the three lowers `k j ≠ i, j₀` be swept triangularly by vertices `v j` that are hidden from upper
`i` and do not occur in `q`, with `v j` at the slot `s j` of lower `k j`. Then `q` divides the
product of the three slopes and the three slot Wronskians, or `q` divides `W_{slot}(P)` at the
direct coordinates of upper `i`, for every choice `z` of constants at the solved slots. -/
theorem dvd_or_dvd_sweepSpec_wronskian_of_dvd_twoPoint [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (h : AllDegCandidate P)
    (φ : InitialVertex 4 → InitialVertex 4) {j₀ i : Fin 5} (hij : j₀ ≠ i)
    (k : Fin 3 → Fin 5) (hk_inj : Injective k) (hk_ne : ∀ j, k j ≠ i)
    (hcover : ∀ m : Fin 5, m ≠ i → m ≠ j₀ → ∃ j, k j = m)
    (v : Fin 3 → InitialVertex 4)
    (hv_not_up : ∀ (j : Fin 3) (u : NonTop4) (hw : Cube.weight (Fin.insertNth i true u.1) < 4),
      φ ⟨Fin.insertNth i true u.1, hw⟩ ≠ v j)
    (hv_tri : ∀ j j' : Fin 3, j < j' → ∀ u : NonTop4, φ (lowerInitSub (k j) u) ≠ v j')
    (s : Fin 3 → NonTop4)
    (hv_slot : ∀ (j : Fin 3) (u : NonTop4), φ (lowerInitSub (k j) u) = v j ↔ u = s j)
    {q : MvPolynomial (InitialVertex 4) K} {w₀ : InitialVertex 4}
    (hq : Irreducible q) (hqdeg : q.degreeOf w₀ = 1) (hvq : ∀ j, v j ∉ q.vars)
    (hD : q ∣ rename φ (upperTwoPoint4 (polyFn P) j₀ 0 1 i))
    (z : Fin 5 → K) :
    q ∣ (∏ j, rename φ (lowerA4 (polyFn P) (k j))) *
        (∏ j, rename (φ ∘ lowerInitSub (k j)) (wronskianSub P (s j))) ∨
      q ∣ sweepSpec φ i z (wronskianSub P (upSlot i j₀)) := by
  classical
  have hMA := h.multiAffine
  set σ : NonTop4 := upSlot i j₀ with hσ
  have hF_indep : ∀ m : Fin 5, m ≠ i → (∀ j, k j ≠ m) → ∀ (g : NonTop4 → K) (c : K),
      eval (update g (upSlot i m) c) (wronskianSub P σ) = eval g (wronskianSub P σ) := by
    intro m hmi hmk g c
    have hm : m = j₀ := by
      by_contra hne
      obtain ⟨j, hj⟩ := hcover m hmi hne
      exact hmk j hj
    subst hm
    exact eval_update_wronskianSub_self hMA σ g c
  have hvan : ∀ a : InitialData 4 K, eval a q = 0 → eval a (1 : MvPolynomial (InitialVertex 4) K) ≠ 0 →
      (∀ j, eval (a ∘ φ) (lowerA4 (polyFn P) (k j)) ≠ 0) →
      eval (collapseUpperProf P φ a i) (wronskianSub P σ) = 0 := by
    intro a haq _ hlow
    have hlowA : ∀ m : Fin 5, m ≠ j₀ → m ≠ i → eval (a ∘ φ) (lowerA4 (polyFn P) m) ≠ 0 := by
      intro m hmj hmi
      obtain ⟨j, hj⟩ := hcover m hmi hmj
      rw [← hj]; exact hlow j
    have hD0 : eval (a ∘ φ) (upperTwoPoint4 (polyFn P) j₀ 0 1 i) = 0 := by
      obtain ⟨R, hR⟩ := hD
      rw [← eval_rename, hR, map_mul, haq, zero_mul]
    have hev := eval_upperTwoPoint4_of_lowerA4_ne_zero hMA (a ∘ φ) hij 0 1 hlowA
    dsimp only at hev
    rw [hD0] at hev
    have hprod : (∏ m ∈ (Finset.univ.erase i).erase j₀, eval (a ∘ φ) (lowerA4 (polyFn P) m)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m hm ↦ by
        have h1 := Finset.mem_erase.mp hm
        have h2 := Finset.mem_erase.mp h1.2
        exact hlowA m h1.1 h2.1
    have hminor := (mul_eq_zero.mp hev.symm).resolve_left (pow_ne_zero 2 hprod)
    -- the two profiles are updates of the collapsed profile at the slot `σ`
    have hprof (c : K) :
        (fun v : NonTop4 ↦
          if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then (a ∘ φ) ⟨_, hw⟩
          else if missCoord (Fin.insertNth i true v.1) = j₀ then c
          else -eval (a ∘ φ) (lowerB4 (polyFn P) (missCoord (Fin.insertNth i true v.1))) /
                eval (a ∘ φ) (lowerA4 (polyFn P) (missCoord (Fin.insertNth i true v.1)))) =
        update (collapseUpperProf P φ a i) σ c := by
      funext u
      by_cases hu : u = σ
      · subst hu
        rw [update_self, dif_neg (not_lt_upSlot hij), if_pos (missCoord_upSlot hij)]
      · rw [update_of_ne hu]
        unfold collapseUpperProf
        by_cases hw : Cube.weight (Fin.insertNth i true u.1) < 4
        · rw [dif_pos hw, dif_pos hw]; rfl
        · rw [dif_neg hw, dif_neg hw]
          have hne : missCoord (Fin.insertNth i true u.1) ≠ j₀ := fun hm ↦ hu (by
            have := (eq_upSlot_of_not_lt i u hw).1
            rw [hm] at this; exact this)
          rw [if_neg hne]
    rw [hprof 0, hprof 1] at hminor
    set g : NonTop4 → K := collapseUpperProf P φ a i with hg
    have hAdeg : (topASub P).degreeOf σ ≤ 1 :=
      degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) σ
    have hBdeg : (topBSub P).degreeOf σ ≤ 1 := degreeOf_restrictNonTop_le hMA σ
    have hA1 := eval_update_of_degreeOf_le_one hAdeg g 1
    have hB1 := eval_update_of_degreeOf_le_one hBdeg g 1
    have hW0 : eval (update g σ 0) (wronskianSub P σ) = 0 := by
      have hpA : eval (update g σ 0) (pderiv σ (topASub P)) = eval g (pderiv σ (topASub P)) :=
        eval_update_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one hAdeg) g 0
      have hpB : eval (update g σ 0) (pderiv σ (topBSub P)) = eval g (pderiv σ (topBSub P)) :=
        eval_update_of_notMem_vars (notMem_vars_pderiv_of_degreeOf_le_one hBdeg) g 0
      rw [wronskianSub, map_sub, map_mul, map_mul, hpA, hpB]
      rw [hA1, hB1] at hminor
      linear_combination hminor
    rwa [eval_update_wronskianSub_self hMA σ g 0] at hW0
  have hsweep := dvd_or_dvd_sweepSpec_of_sweepN_mod hMA φ i k hk_inj hk_ne v hv_not_up hv_tri
    hq hqdeg hvq 1 (fun _ ↦ 0) (fun _ ↦ 1) (wronskianSub P σ) hF_indep hvan z
  rcases hsweep with hM | hS
  · left
    have hNC (j : Fin 3) : lowerNC P φ (k j) (v j) 0 1 =
        rename (φ ∘ lowerInitSub (k j)) (wronskianSub P (s j)) := by
      rw [lowerNC_eq hMA φ (k j) (v j) (s j) (hv_slot j) 0 1, sub_zero, map_one, one_mul]
    simp only [hNC, one_mul] at hM
    exact hM
  · exact Or.inr hS

end LeafBetaSweepMod

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
