module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.RegimeI1Sweeps
public import IntegrableSystems.BHCC.GlobalO1LevelInf.S1NVIndet

/-!
# Engines for the `c₀` step with free parameters (`C0Engines`, O1 lane L8u)

General tools for the Level-`∞` arguments of lanes L8s and L8t
(`docs/conjectures/o1-level-inf-l8t.md` §3.1, `o1-level-inf-l8s.md` §6).

* `eval_zero_of_sweepN`: the triangular sweep engine for an upper face `r` with any number `n` of
  swept lowers. The test polynomial must be independent of the slots of the lowers that are not
  swept. Only the slopes of the swept lowers are required to be nonzero; nothing is asked of the
  other lowers (in particular of lower `r`). It contains `eval_zero_of_triangular_sweep` (`n = 4`)
  and `eval_zero_of_triangular_sweep_skip1` (`n = 3`), without their hypotheses on the other lowers.
* `clearedUpperW`, `eval_clearedUpperW`, `clearedUpperW_ne_zero_of_sweep4`: the cleared Wronskian
  of an upper face at any slot, and its nonvanishing from a four-lower sweep. This is the four-lower
  sweep of upper `0` without a hypothesis on lower `0`.
* `c0_identity_collapse`: the `c₀` identity at a single point of `V(A, B)` of lower `j₀`, for
  every value `c₀` of the slot of `Z_{j₀}` in upper `i` (`hrel` of `S1NVIndet`, stated).
* `upperAB_eq_zero_of_c0_two_point`: the two-point form. If two data points have the same profile
  for upper `i` and non-proportional pairs `(Â_{j₀}, B̂_{j₀})`, then `A` and `B` vanish at that
  profile for every value `c₀`.
* `lowerZ_update_of_wronskian_eq_zero`: a dead slot does not move the top of a lower face.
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

section C0Engines

variable {K : Type*} [Field K]

/-! ## 1. Profiles with free values -/

/-- The slot of upper `r` that carries the top of lower `m`. -/
def upSlot (r m : Fin 5) : NonTop4 := ⟨lagW3 (dIdx r m), lagW3_ne_top4V _⟩

/-- The profile of upper `r` at the data `a` (direct vertices through `φ`) with the value `z m` at
the slot of lower `m`. -/
def sweepProf (φ : InitialVertex 4 → InitialVertex 4) (a : InitialData 4 K) (r : Fin 5)
    (z : Fin 5 → K) (v : NonTop4) : K :=
  if hw : Cube.weight (Fin.insertNth r true v.1) < 4 then a (φ ⟨Fin.insertNth r true v.1, hw⟩)
  else z (missCoord (Fin.insertNth r true v.1))

/-- The top `-B/A` of lower `m` at the collapsed data `a ∘ φ` (`0` where `A = 0`). -/
def lowerZ (P : MvPolynomial (Vertex 4) K) (φ : InitialVertex 4 → InitialVertex 4)
    (a : InitialData 4 K) (m : Fin 5) : K :=
  -eval (a ∘ φ) (lowerB4 (polyFn P) m) / eval (a ∘ φ) (lowerA4 (polyFn P) m)

theorem collapseUpperProf_eq_sweepProf (P : MvPolynomial (Vertex 4) K)
    (φ : InitialVertex 4 → InitialVertex 4) (a : InitialData 4 K) (r : Fin 5) :
    collapseUpperProf P φ a r = sweepProf φ a r (lowerZ P φ a) := rfl

theorem not_lt_upSlot {r m : Fin 5} (h : m ≠ r) :
    ¬ Cube.weight (Fin.insertNth r true (upSlot r m).1) < 4 := by
  revert r m; decide

theorem missCoord_upSlot {r m : Fin 5} (h : m ≠ r) :
    missCoord (Fin.insertNth r true (upSlot r m).1) = m :=
  missCoord_insertNth_true_lagW3_dIdx h.symm

theorem eq_upSlot_of_not_lt (r : Fin 5) (u : NonTop4)
    (hw : ¬ Cube.weight (Fin.insertNth r true u.1) < 4) :
    u = upSlot r (missCoord (Fin.insertNth r true u.1)) ∧
      missCoord (Fin.insertNth r true u.1) ≠ r := by
  revert r u; decide

theorem upSlot_injective (r : Fin 5) {m m' : Fin 5} (hm : m ≠ r) (hm' : m' ≠ r)
    (h : upSlot r m = upSlot r m') : m = m' := by
  rw [← missCoord_upSlot hm, ← missCoord_upSlot hm', h]

theorem sweepProf_update (φ : InitialVertex 4 → InitialVertex 4) (a : InitialData 4 K) (r : Fin 5)
    (z : Fin 5 → K) {m : Fin 5} (hm : m ≠ r) (x : K) :
    sweepProf φ a r (update z m x) = update (sweepProf φ a r z) (upSlot r m) x := by
  funext u
  by_cases hu : u = upSlot r m
  · subst hu
    simp only [sweepProf, not_lt_upSlot hm, missCoord_upSlot hm, dite_false, update_self]
  · rw [update_of_ne hu]
    unfold sweepProf
    split_ifs with hw
    · rfl
    · refine update_of_ne (fun heq ↦ hu ?_) _ _
      rw [(eq_upSlot_of_not_lt r u hw).1, heq]

/-- Changing the data at a vertex that no direct vertex of upper `r` hits does not change the
profile. -/
theorem sweepProf_update_data_of_not_up (φ : InitialVertex 4 → InitialVertex 4)
    (a : InitialData 4 K) (r : Fin 5) (z : Fin 5 → K) (e : InitialVertex 4) (t : K)
    (he : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4),
      φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ e) :
    sweepProf φ (update a e t) r z = sweepProf φ a r z := by
  funext u; unfold sweepProf; split_ifs with hw
  · exact update_of_ne (he u hw) _ _
  · rfl

/-- Changing the data at the vertex that is the direct slot `u₀` of upper `r`. -/
theorem sweepProf_update_data_of_up (φ : InitialVertex 4 → InitialVertex 4)
    (a : InitialData 4 K) (r : Fin 5) (z : Fin 5 → K) (e : InitialVertex 4) (t : K) (u₀ : NonTop4)
    (hu₀ : Cube.weight (Fin.insertNth r true u₀.1) < 4)
    (he : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4),
      φ ⟨Fin.insertNth r true u.1, hw⟩ = e ↔ u = u₀) :
    sweepProf φ (update a e t) r z = update (sweepProf φ a r z) u₀ t := by
  funext u
  by_cases hu : u = u₀
  · subst hu
    simp only [sweepProf, hu₀, dite_true, update_self, (he u hu₀).mpr rfl]
  · rw [update_of_ne hu]; unfold sweepProf; split_ifs with hw
    · exact update_of_ne (fun h ↦ hu ((he u hw).mp h)) _ _
    · rfl

/-- `eval` only sees the variables a polynomial depends on: a finite form. -/
theorem eval_eq_of_indep_finset {σ : Type*} [DecidableEq σ] (F : MvPolynomial σ K)
    (T : Finset σ) (hT : ∀ u ∈ T, ∀ (g : σ → K) (c : K), eval (update g u c) F = eval g F) :
    ∀ g g' : σ → K, (∀ u, u ∉ T → g u = g' u) → eval g F = eval g' F := by
  induction T using Finset.induction_on with
  | empty =>
    intro g g' h
    exact congrArg (fun f ↦ eval f F) (funext fun u ↦ h u (Finset.notMem_empty u))
  | insert s T hs ih =>
    intro g g' hgg
    rw [← hT s (Finset.mem_insert_self s T) g (g' s)]
    refine ih (fun u hu g c ↦ hT u (Finset.mem_insert_of_mem hu) g c) _ _ fun u hu ↦ ?_
    by_cases hus : u = s
    · subst hus; rw [update_self]
    · rw [update_of_ne hus]
      exact hgg u (by simp [hus, hu])

/-- A univariate slice of a multivariate polynomial. -/
def uniSlice {σ : Type*} [DecidableEq σ] (s : σ) (g : σ → K) (R : MvPolynomial σ K) :
    Polynomial K :=
  aeval (fun u ↦ if u = s then Polynomial.X else Polynomial.C (g u)) R

theorem uniSlice_eval {σ : Type*} [DecidableEq σ] (s : σ) (g : σ → K) (R : MvPolynomial σ K)
    (x : K) : (uniSlice s g R).eval x = eval (update g s x) R := by
  unfold uniSlice
  have h1 : (aeval (fun u ↦ if u = s then Polynomial.X else Polynomial.C (g u)) R).eval x =
      eval (fun u ↦ (if u = s then Polynomial.X else Polynomial.C (g u)).eval x) R := by
    induction R using MvPolynomial.induction_on with
    | C c => simp
    | add p q ihp ihq => simp [ihp, ihq]
    | mul_X p w ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, ih]
  rw [h1]; refine congrArg (fun f ↦ MvPolynomial.eval f R) (funext fun u ↦ ?_)
  by_cases hu : u = s
  · subst hu; simp
  · simp [hu, update_of_ne hu]

theorem lowerZ_update_of_not_mem [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (φ : InitialVertex 4 → InitialVertex 4) (a : InitialData 4 K)
    (m : Fin 5) (e : InitialVertex 4) (t : K) (he : ∀ u : NonTop4, φ (lowerInitSub m u) ≠ e) :
    lowerZ P φ (update a e t) m = lowerZ P φ a m := by
  have hc : ((update a e t ∘ φ) ∘ lowerInitSub m) = ((a ∘ φ) ∘ lowerInitSub m) :=
    funext fun u ↦ update_of_ne (he u) _ _
  unfold lowerZ
  rw [lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA, eval_rename, eval_rename,
    eval_rename, eval_rename, hc]

/-! ## 2. The `n`-lower sweep engine -/

/-- **The `n`-lower triangular sweep engine.** Let `k : Fin n → Fin 5` be distinct lowers
`≠ r`, swept by the vertices `v j` (hidden from upper `r`, triangular: `v j` is not in lower `k i`
for `i < j`, and the top of lower `k j` moves with `v j` at `a₀`). If `F` is independent of the
slots of the lowers that are not swept and vanishes at the profile of upper `r` wherever `Gopen`
and the swept slopes are nonzero, then `F = 0`. Nothing is asked of the slopes of the other
lowers. -/
theorem eval_zero_of_sweepN [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (φ : InitialVertex 4 → InitialVertex 4) (r : Fin 5) {n : ℕ}
    (k : Fin n → Fin 5) (hk_inj : Injective k) (hk_ne : ∀ j, k j ≠ r)
    (v : Fin n → InitialVertex 4)
    (hφ_inj : Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth r true u.1) < 4} ↦
      φ ⟨Fin.insertNth r true u.1.1, u.2⟩))
    (hv_not_up : ∀ (j : Fin n) (u : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4),
      φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ v j)
    (hv_tri : ∀ i j : Fin n, i < j → ∀ u : NonTop4, φ (lowerInitSub (k i) u) ≠ v j)
    (Gopen : MvPolynomial (InitialVertex 4) K) (a₀ : InitialData 4 K)
    (ha₀_G : eval a₀ Gopen ≠ 0)
    (ha₀_low : ∀ j, eval (a₀ ∘ φ) (lowerA4 (polyFn P) (k j)) ≠ 0)
    (hnc : ∀ j, ∃ t₁ t₂ : K,
      eval (update a₀ (v j) t₁ ∘ φ) (lowerB4 (polyFn P) (k j)) *
        eval (update a₀ (v j) t₂ ∘ φ) (lowerA4 (polyFn P) (k j)) ≠
      eval (update a₀ (v j) t₂ ∘ φ) (lowerB4 (polyFn P) (k j)) *
        eval (update a₀ (v j) t₁ ∘ φ) (lowerA4 (polyFn P) (k j)))
    (F : MvPolynomial NonTop4 K)
    (hF_indep : ∀ m : Fin 5, m ≠ r → (∀ j, k j ≠ m) → ∀ (g : NonTop4 → K) (c : K),
      eval (update g (upSlot r m) c) F = eval g F)
    (hvan : ∀ a : InitialData 4 K, eval a Gopen ≠ 0 →
      (∀ j, eval (a ∘ φ) (lowerA4 (polyFn P) (k j)) ≠ 0) →
      eval (collapseUpperProf P φ a r) F = 0) :
    F = 0 := by
  classical
  choose t₁ t₂ ht using hnc
  let subC (w₀ : InitialVertex 4) (c : K) : InitialVertex 4 → MvPolynomial (InitialVertex 4) K :=
    fun w ↦ if w = w₀ then C c else X w
  have hev_subC (w₀ : InitialVertex 4) (c : K) (a : InitialData 4 K)
      (R : MvPolynomial (InitialVertex 4) K) :
      eval a (aeval (subC w₀ c) R) = eval (update a w₀ c) R := by
    rw [eval_aeval_eq]; refine congrArg (fun g ↦ MvPolynomial.eval g R) (funext fun w ↦ ?_)
    dsimp only [subC]; by_cases hw : w = w₀
    · subst hw; simp
    · simp [hw]
  let Pnc (j : Fin n) : MvPolynomial (InitialVertex 4) K :=
    aeval (subC (v j) (t₁ j)) (rename φ (lowerB4 (polyFn P) (k j))) *
      aeval (subC (v j) (t₂ j)) (rename φ (lowerA4 (polyFn P) (k j))) -
    aeval (subC (v j) (t₂ j)) (rename φ (lowerB4 (polyFn P) (k j))) *
      aeval (subC (v j) (t₁ j)) (rename φ (lowerA4 (polyFn P) (k j)))
  have hPnc_eval (j : Fin n) (a : InitialData 4 K) : eval a (Pnc j) =
      eval (update a (v j) (t₁ j) ∘ φ) (lowerB4 (polyFn P) (k j)) *
        eval (update a (v j) (t₂ j) ∘ φ) (lowerA4 (polyFn P) (k j)) -
      eval (update a (v j) (t₂ j) ∘ φ) (lowerB4 (polyFn P) (k j)) *
        eval (update a (v j) (t₁ j) ∘ φ) (lowerA4 (polyFn P) (k j)) := by
    simp only [Pnc, map_sub, map_mul, hev_subC, eval_rename]
  let M : MvPolynomial (InitialVertex 4) K :=
    Gopen * (∏ j, rename φ (lowerA4 (polyFn P) (k j))) * ∏ j, Pnc j
  have hM_eval (a : InitialData 4 K) : eval a M ≠ 0 ↔ eval a Gopen ≠ 0 ∧
      (∀ j, eval (a ∘ φ) (lowerA4 (polyFn P) (k j)) ≠ 0) ∧ ∀ j, eval a (Pnc j) ≠ 0 := by
    simp only [M, map_mul, map_prod, eval_rename, ne_eq, mul_eq_zero, Finset.prod_eq_zero_iff,
      Finset.mem_univ, true_and, not_or, not_exists]
    tauto
  have hM_ne : M ≠ 0 := by
    intro h0
    have h1 := (hM_eval a₀).mpr ⟨ha₀_G, ha₀_low, fun j ↦ by
      rw [hPnc_eval]; exact sub_ne_zero.mpr (ht j)⟩
    rw [h0, map_zero] at h1; exact h1 rfl
  let T : ℕ → Prop := fun m ↦ ∀ a : InitialData 4 K, eval a M ≠ 0 → ∀ z : Fin 5 → K,
    (∀ j : Fin n, j.val < m → z (k j) = lowerZ P φ a (k j)) → eval (sweepProf φ a r z) F = 0
  have hTn : T n := by
    intro a ha z hz
    obtain ⟨hG, hlow, -⟩ := (hM_eval a).mp ha
    rw [eval_eq_of_indep_finset F
      ((Finset.univ.filter fun m : Fin 5 ↦ m ≠ r ∧ ∀ j, k j ≠ m).image (upSlot r)) ?_ _
      (collapseUpperProf P φ a r) ?_]
    · exact hvan a hG hlow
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
    intro m hm hT a ha z hz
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
      have h1 := hP jm; rw [hPnc_eval] at h1; exact sub_ne_zero.mp h1
    have hinf := rat_image_infinite hAq hMq hncq
    let s := upSlot r (k jm)
    let g := sweepProf φ a r z
    have hpq : uniSlice s g F = 0 := by
      refine poly_eq_zero_of_eval_zero_on_infinite hinf ?_
      rintro y ⟨t, -, hMt, rfl⟩
      rw [uniSlice_eval]
      have hMa' : eval (update a (v jm) t) M ≠ 0 := by
        have h1 := hMt; dsimp only [Mq] at h1; rwa [uniSlice_eval] at h1
      have hT' := hT (update a (v jm) t) hMa' (update z (k jm) (-Bq.eval t / Aq.eval t)) ?_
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
  have hz_all (z : Fin 5 → K) (a : InitialData 4 K) : eval (sweepProf φ a r z) F = 0 := by
    let Fz : MvPolynomial (InitialVertex 4) K := aeval (fun u : NonTop4 ↦
      if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then X (φ ⟨Fin.insertNth r true u.1, hw⟩)
      else C (z (missCoord (Fin.insertNth r true u.1)))) F
    have hFz (a : InitialData 4 K) : eval a Fz = eval (sweepProf φ a r z) F := by
      dsimp only [Fz]; rw [eval_aeval_eq]
      refine congrArg (fun g ↦ MvPolynomial.eval g F) (funext fun u ↦ ?_)
      unfold sweepProf; split_ifs <;> simp
    have hFz0 : Fz = 0 := CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hM_ne fun a ha ↦ by
      rw [hFz]; exact hT0 a ha z (fun j hj ↦ absurd hj (Nat.not_lt_zero _))
    rw [← hFz, hFz0, map_zero]
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun g _ ↦ ?_
  let S := {u : NonTop4 // Cube.weight (Fin.insertNth r true u.1) < 4}
  let emb : S → InitialVertex 4 := fun u ↦ φ ⟨Fin.insertNth r true u.1.1, u.2⟩
  let a : InitialData 4 K := fun w ↦ if hex : ∃ u : S, emb u = w then g hex.choose.1 else 0
  have hga : sweepProf φ a r (fun m ↦ g (upSlot r m)) = g := by
    funext u; unfold sweepProf; split_ifs with hw
    · have hex : ∃ u' : S, emb u' = emb ⟨u, hw⟩ := ⟨⟨u, hw⟩, rfl⟩
      change a (emb ⟨u, hw⟩) = g u
      simp only [a, hex, dite_true]
      exact congrArg (fun u' : S ↦ g u'.1) (hφ_inj hex.choose_spec)
    · exact congrArg g (eq_upSlot_of_not_lt r u hw).1.symm
  rw [← hga]; exact hz_all _ a

/-! ## 3. The cleared Wronskian of an upper face -/

private theorem degA_le' {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (v : NonTop4) :
    (topASub P).degreeOf v ≤ 1 :=
  degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v

private theorem degB_le' {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (v : NonTop4) :
    (topBSub P).degreeOf v ≤ 1 :=
  degreeOf_restrictNonTop_le hMA v

/-- The cleared Wronskian of upper `r` at the slot `u`: `(∏ A_m)² · W_u(P)` at the profile. -/
def clearedUpperW (P : MvPolynomial (Vertex 4) K) (φ : InitialVertex 4 → InitialVertex 4)
    (r : Fin 5) (u : NonTop4) : MvPolynomial (InitialVertex 4) K :=
  clearedCollapseUpper P φ r (pderiv u (topASub P)) * clearedCollapseUpper P φ r (topBSub P) -
    clearedCollapseUpper P φ r (topASub P) * clearedCollapseUpper P φ r (pderiv u (topBSub P))

theorem eval_clearedUpperW {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (φ : InitialVertex 4 → InitialVertex 4) (r : Fin 5) (u : NonTop4) (a : InitialData 4 K)
    (hlow : ∀ m : Fin 5, m ≠ r → eval (a ∘ φ) (lowerA4 (polyFn P) m) ≠ 0) :
    eval a (clearedUpperW P φ r u) =
      (∏ m ∈ Finset.univ.erase r, eval (a ∘ φ) (lowerA4 (polyFn P) m)) ^ 2 *
        eval (collapseUpperProf P φ a r) (wronskianSub P u) := by
  unfold clearedUpperW
  rw [map_sub, map_mul, map_mul,
    eval_clearedCollapseUpper_erase φ r _ (fun v ↦ (degreeOf_pderiv_le' u v _).trans (degA_le' hMA v)) a hlow,
    eval_clearedCollapseUpper_erase φ r _ (degB_le' hMA) a hlow,
    eval_clearedCollapseUpper_erase φ r _ (degA_le' hMA) a hlow,
    eval_clearedCollapseUpper_erase φ r _ (fun v ↦ (degreeOf_pderiv_le' u v _).trans (degB_le' hMA v)) a hlow,
    wronskianSub, map_sub, map_mul, map_mul]
  ring

/-- **Four-lower sweep of an upper face.** If the four lowers `≠ r` are swept triangularly, the
cleared Wronskian of upper `r` at any slot is a nonzero polynomial. No hypothesis on lower `r`. -/
theorem clearedUpperW_ne_zero_of_sweep4 [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (φ : InitialVertex 4 → InitialVertex 4) (r : Fin 5) (u : NonTop4)
    (k : Fin 4 → Fin 5) (hk_inj : Injective k) (hk_ne : ∀ j, k j ≠ r)
    (hcover : ∀ m : Fin 5, m ≠ r → ∃ j, k j = m)
    (v : Fin 4 → InitialVertex 4)
    (hφ_inj : Injective (fun u : {u : NonTop4 // Cube.weight (Fin.insertNth r true u.1) < 4} ↦
      φ ⟨Fin.insertNth r true u.1.1, u.2⟩))
    (hv_not_up : ∀ (j : Fin 4) (u : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4),
      φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ v j)
    (hv_tri : ∀ i j : Fin 4, i < j → ∀ u : NonTop4, φ (lowerInitSub (k i) u) ≠ v j)
    (a₀ : InitialData 4 K) (ha₀_low : ∀ j, eval (a₀ ∘ φ) (lowerA4 (polyFn P) (k j)) ≠ 0)
    (hnc : ∀ j, ∃ t₁ t₂ : K,
      eval (update a₀ (v j) t₁ ∘ φ) (lowerB4 (polyFn P) (k j)) *
        eval (update a₀ (v j) t₂ ∘ φ) (lowerA4 (polyFn P) (k j)) ≠
      eval (update a₀ (v j) t₂ ∘ φ) (lowerB4 (polyFn P) (k j)) *
        eval (update a₀ (v j) t₁ ∘ φ) (lowerA4 (polyFn P) (k j))) :
    clearedUpperW P φ r u ≠ 0 := by
  intro h0
  apply wronskianSub_ne_zero h.irreducible h.fullSupport h.multiAffine u
  refine eval_zero_of_sweepN h.multiAffine φ r k hk_inj hk_ne v hφ_inj hv_not_up hv_tri 1 a₀
    (by simp) ha₀_low hnc _ (fun m hmr hmk ↦ absurd (hcover m hmr) (by push Not; exact hmk))
    fun a _ hlow ↦ ?_
  have hlow' (m : Fin 5) (hm : m ≠ r) : eval (a ∘ φ) (lowerA4 (polyFn P) m) ≠ 0 := by
    obtain ⟨j, rfl⟩ := hcover m hm; exact hlow j
  have h1 := congrArg (MvPolynomial.eval a) h0
  rw [map_zero, eval_clearedUpperW h.multiAffine φ r u a hlow'] at h1
  refine (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ ?_)
  exact Finset.prod_ne_zero_iff.mpr fun m hm ↦ hlow' m (Finset.mem_erase.mp hm).1

/-! ## 4. The `c₀` identity at a point of `V(A, B)`, and its two-point form -/

/-- **The `c₀` identity (one point).** If lower `j₀` is degenerate at the collapsed data `a ∘ φ`
and the lower slopes `j ≠ j₀, i` are nonzero, then for every `c₀` the pair `(A, B)` at the profile
of upper `i` with the slot of `Z_{j₀}` set to `c₀` is proportional to `(Â_{j₀}, B̂_{j₀})`. -/
theorem c0_identity_collapse [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (φ : InitialVertex 4 → InitialVertex 4) {j₀ i : Fin 5}
    (hij : j₀ ≠ i) (a : InitialData 4 K)
    (hA0 : eval (a ∘ φ) (lowerA4 (polyFn P) j₀) = 0)
    (hB0 : eval (a ∘ φ) (lowerB4 (polyFn P) j₀) = 0)
    (hlowA : ∀ j : Fin 5, j ≠ j₀ → j ≠ i → eval (a ∘ φ) (lowerA4 (polyFn P) j) ≠ 0) (c₀ : K) :
    eval (update (collapseUpperProf P φ a i) (upSlot i j₀) c₀) (topBSub P) *
        eval (a ∘ φ) (upperA4 (polyFn P) j₀) =
      eval (a ∘ φ) (upperB4 (polyFn P) j₀) *
        eval (update (collapseUpperProf P φ a i) (upSlot i j₀) c₀) (topASub P) := by
  have hc := indet_elim_pointwise h hij c₀ (a ∘ φ) (by rw [hA0, hB0, mul_zero, add_zero])
  have hf : (fun v : NonTop4 ↦
      if hw : Cube.weight (Fin.insertNth i true v.1) < 4 then (a ∘ φ) ⟨_, hw⟩
      else if missCoord (Fin.insertNth i true v.1) = j₀ then c₀
      else -eval (a ∘ φ) (lowerB4 (polyFn P) (missCoord (Fin.insertNth i true v.1))) /
            eval (a ∘ φ) (lowerA4 (polyFn P) (missCoord (Fin.insertNth i true v.1)))) =
      update (collapseUpperProf P φ a i) (upSlot i j₀) c₀ := by
    funext v
    by_cases hv : v = upSlot i j₀
    · subst hv
      simp only [not_lt_upSlot hij, missCoord_upSlot hij, dite_false, ite_true, update_self]
    · rw [update_of_ne hv]; unfold collapseUpperProf
      split_ifs with hw hm
      · rfl
      · exact absurd ((eq_upSlot_of_not_lt i v hw).1.trans (by rw [hm])) hv
      · rfl
  rw [crossSubst4, map_sub, map_mul, map_mul,
    eval_upperB4Subst_of_lowerA4_ne_zero h.multiAffine (a ∘ φ) hij c₀ hlowA,
    eval_upperA4Subst_of_lowerA4_ne_zero h.multiAffine (a ∘ φ) hij c₀ hlowA, hf] at hc
  have hprod_ne : (∏ j ∈ (Finset.univ.erase i).erase j₀,
      eval (a ∘ φ) (lowerA4 (polyFn P) j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ by
      have h1 := Finset.mem_erase.mp hj
      exact hlowA j h1.1 (Finset.mem_erase.mp h1.2).1
  have hfac : (∏ j ∈ (Finset.univ.erase i).erase j₀, eval (a ∘ φ) (lowerA4 (polyFn P) j)) *
      (eval (update (collapseUpperProf P φ a i) (upSlot i j₀) c₀) (topBSub P) *
          eval (a ∘ φ) (upperA4 (polyFn P) j₀) -
        eval (a ∘ φ) (upperB4 (polyFn P) j₀) *
          eval (update (collapseUpperProf P φ a i) (upSlot i j₀) c₀) (topASub P)) = 0 := by
    linear_combination hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hprod_ne)

/-- Linear algebra of the two-point form: a vector `(Y, X)` proportional to two non-proportional
vectors is zero. -/
theorem eq_zero_of_two_point {X Y A₁ B₁ A₂ B₂ : K} (h1 : X * A₁ = B₁ * Y) (h2 : X * A₂ = B₂ * Y)
    (hdet : A₁ * B₂ - A₂ * B₁ ≠ 0) : Y = 0 ∧ X = 0 := by
  constructor
  · have : Y * (A₁ * B₂ - A₂ * B₁) = 0 := by linear_combination A₂ * h1 - A₁ * h2
    exact (mul_eq_zero.mp this).resolve_right hdet
  · have : X * (A₁ * B₂ - A₂ * B₁) = 0 := by linear_combination B₂ * h1 - B₁ * h2
    exact (mul_eq_zero.mp this).resolve_right hdet

/-- **The `c₀` identity (two points).** Let lower `j₀` be degenerate at `a ∘ φ` and `a' ∘ φ`, let the
lower slopes `j ≠ j₀, i` be nonzero at both, let the two data points give the same profile of
upper `i`, and let `(Â_{j₀}, B̂_{j₀})(a)` and `(Â_{j₀}, B̂_{j₀})(a')` be non-proportional. Then
`A` and `B` vanish at the profile of upper `i` for every value `c₀` of the slot of `Z_{j₀}`. -/
theorem topAB_eq_zero_of_c0_two_point [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (φ : InitialVertex 4 → InitialVertex 4) {j₀ i : Fin 5}
    (hij : j₀ ≠ i) (a a' : InitialData 4 K)
    (hA0 : eval (a ∘ φ) (lowerA4 (polyFn P) j₀) = 0)
    (hB0 : eval (a ∘ φ) (lowerB4 (polyFn P) j₀) = 0)
    (hA0' : eval (a' ∘ φ) (lowerA4 (polyFn P) j₀) = 0)
    (hB0' : eval (a' ∘ φ) (lowerB4 (polyFn P) j₀) = 0)
    (hlowA : ∀ j : Fin 5, j ≠ j₀ → j ≠ i → eval (a ∘ φ) (lowerA4 (polyFn P) j) ≠ 0)
    (hlowA' : ∀ j : Fin 5, j ≠ j₀ → j ≠ i → eval (a' ∘ φ) (lowerA4 (polyFn P) j) ≠ 0)
    (hprof : collapseUpperProf P φ a' i = collapseUpperProf P φ a i)
    (hdet : eval (a ∘ φ) (upperA4 (polyFn P) j₀) * eval (a' ∘ φ) (upperB4 (polyFn P) j₀) -
      eval (a' ∘ φ) (upperA4 (polyFn P) j₀) * eval (a ∘ φ) (upperB4 (polyFn P) j₀) ≠ 0)
    (c₀ : K) :
    eval (update (collapseUpperProf P φ a i) (upSlot i j₀) c₀) (topASub P) = 0 ∧
      eval (update (collapseUpperProf P φ a i) (upSlot i j₀) c₀) (topBSub P) = 0 := by
  have h1 := c0_identity_collapse h φ hij a hA0 hB0 hlowA c₀
  have h2 := c0_identity_collapse h φ hij a' hA0' hB0' hlowA' c₀
  rw [hprof] at h2
  exact eq_zero_of_two_point h1 h2 hdet

/-! ## 5. Dead slots -/

/-- **A dead slot does not move the top.** If `W_{u₀}` vanishes at the data of lower `m` and the
vertex `e` is the slot `u₀` of lower `m`, then changing `e` does not change `Z_m`. -/
theorem lowerZ_update_of_wronskian_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (φ : InitialVertex 4 → InitialVertex 4) (a : InitialData 4 K)
    (m : Fin 5) (e : InitialVertex 4) (t : K) (u₀ : NonTop4)
    (hiff : ∀ u : NonTop4, φ (lowerInitSub m u) = e ↔ u = u₀)
    (hW : eval (a ∘ φ ∘ lowerInitSub m) (wronskianSub P u₀) = 0)
    (hA : eval (a ∘ φ) (lowerA4 (polyFn P) m) ≠ 0)
    (hA' : eval (update a e t ∘ φ) (lowerA4 (polyFn P) m) ≠ 0) :
    lowerZ P φ (update a e t) m = lowerZ P φ a m := by
  set x : NonTop4 → K := a ∘ φ ∘ lowerInitSub m with hx
  have hcomp : (update a e t ∘ φ) ∘ lowerInitSub m = update x u₀ t :=
    update_comp_of_iff (c := φ ∘ lowerInitSub m) hiff a t
  unfold lowerZ
  simp only [lowerA4_eq_rename_topASub hMA, eval_rename] at hA hA'
  simp only [lowerA4_eq_rename_topASub hMA, lowerB4_eq_rename_topBSub hMA, eval_rename]
  change eval ((update a e t ∘ φ) ∘ lowerInitSub m) (topASub P) ≠ 0 at hA'
  change eval x (topASub P) ≠ 0 at hA
  change -eval ((update a e t ∘ φ) ∘ lowerInitSub m) (topBSub P) /
      eval ((update a e t ∘ φ) ∘ lowerInitSub m) (topASub P) =
    -eval x (topBSub P) / eval x (topASub P)
  rw [hcomp] at hA' ⊢
  rw [div_eq_div_iff hA' hA]
  have eA' := eval_update_of_degreeOf_le_one (degA_le' hMA u₀) x t
  have eB' := eval_update_of_degreeOf_le_one (degB_le' hMA u₀) x t
  have eA := eval_update_of_degreeOf_le_one (degA_le' hMA u₀) x (x u₀)
  have eB := eval_update_of_degreeOf_le_one (degB_le' hMA u₀) x (x u₀)
  rw [update_eq_self] at eA eB
  rw [wronskianSub, map_sub, map_mul, map_mul] at hW
  change eval x (pderiv u₀ (topASub P)) * eval x (topBSub P) -
    eval x (topASub P) * eval x (pderiv u₀ (topBSub P)) = 0 at hW
  linear_combination eval x (topBSub P) * eA' - eval x (topASub P) * eB' + (t - x u₀) * hW +
    (eval (update x u₀ 0) (topASub P) + x u₀ * eval x (pderiv u₀ (topASub P))) * eB -
    (eval (update x u₀ 0) (topBSub P) + x u₀ * eval x (pderiv u₀ (topBSub P))) * eA

end C0Engines

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
