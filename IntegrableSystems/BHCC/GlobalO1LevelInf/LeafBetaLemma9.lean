module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaUFD

/-!
# Lemma 9: First two degree reductions and `b, U`-free `Λ₁₃` (`LeafBetaLemma9`)

Formalizes Lemma 9 of `docs/research/rounds/o1-leaf-beta-caseb-empty-20261201/draft-1.md`:
* `clearTwoSlots_eq_zero_of_s1_pointwise`: generic engine turning any pointwise `A = B = 0` sweep
  with two equal `S₁` solves into polynomial `clearTwoSlots = 0` identities in `InitialVertex 4`;
* `rename_clearTwoSlots`: projection of `clearTwoSlots` along any coordinate map;
* `exists_s1_lemma9_factor`: proves `b` and `U` are dead in the reduced `S₁` pair `(α, β)` (so
  `α.vars, β.vars ⊆ {w2Sub 1 2, w3Sub 0}`), extracts `hS = h₂ * Q₁ * Q₂` with `Q_j = αs * X y_j + βs`,
  and exports the `b, U`-free `H₁₃` graph identity `clearTwoSlots h13Collapse (w3Sub 0) (w3Sub 2) α₁₃ β₁₃ R = 0`
  for `R ∈ {topASub P, topBSub P}` ready for `LeafBetaPhi3`.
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

section LeafBetaLemma9

variable {K : Type*} [Field K]

/-! ## 1. Commuting `rename` with `clearTwoSlots` and the generic pointwise engine -/

theorem vars_pderiv_subset {σ : Type*} [DecidableEq σ] (u : σ) (f : MvPolynomial σ K) :
    (pderiv u f).vars ⊆ f.vars := by
  intro v hv
  have h1 : 0 < (pderiv u f).degreeOf v := Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp hv)
  have h2 := degreeOf_pderiv_le' u v f
  exact mem_vars_iff_degreeOf_ne_zero.mpr (by omega)

private theorem upSlot_weight_ge : ∀ (r m : Fin 5), m ≠ r →
    ¬ Cube.weight (Fin.insertNth r true (upSlot r m).1) < 4 := by decide

private theorem missCoord_ne_insert : ∀ (r : Fin 5) (u : NonTop4),
    ¬ Cube.weight (Fin.insertNth r true u.1) < 4 →
    missCoord (Fin.insertNth r true u.1) ≠ r := by decide

private theorem upper_slot_inj_bit : ∀ (r : Fin 5) (u v : NonTop4),
    ¬ Cube.weight (Fin.insertNth r true u.1) < 4 →
    ¬ Cube.weight (Fin.insertNth r true v.1) < 4 →
    missCoord (Fin.insertNth r true v.1) = missCoord (Fin.insertNth r true u.1) →
    ∀ k : Fin 4, v.1 k = u.1 k := by decide

private theorem upper_slot_inj (r : Fin 5) (u v : NonTop4)
    (hu : ¬ Cube.weight (Fin.insertNth r true u.1) < 4)
    (hv : ¬ Cube.weight (Fin.insertNth r true v.1) < 4)
    (hm : missCoord (Fin.insertNth r true v.1) = missCoord (Fin.insertNth r true u.1)) :
    v = u :=
  Subtype.ext (funext (upper_slot_inj_bit r u v hu hv hm))

theorem clearTwoSlots_comm [Infinite K] {τ : Type*} [DecidableEq τ]
    (incl : NonTop4 → τ) (σ₁ σ₂ : NonTop4) (hne : σ₁ ≠ σ₂)
    (αg βg : MvPolynomial τ K) (R : MvPolynomial NonTop4 K) :
    clearTwoSlots incl σ₁ σ₂ αg βg R = clearTwoSlots incl σ₂ σ₁ αg βg R := by
  classical
  have hae : aeval (fun w ↦ if w = σ₁ then (0 : MvPolynomial NonTop4 K) else X w)
      (aeval (fun w ↦ if w = σ₂ then (0 : MvPolynomial NonTop4 K) else X w) R) =
    aeval (fun w ↦ if w = σ₂ then (0 : MvPolynomial NonTop4 K) else X w)
      (aeval (fun w ↦ if w = σ₁ then (0 : MvPolynomial NonTop4 K) else X w) R) := by
    refine MvPolynomial.funext fun g ↦ ?_
    simp only [eval_aeval_eq]
    refine congrArg (fun f ↦ eval f R) (funext fun w ↦ ?_)
    by_cases h1 : w = σ₁
    · subst h1; simp [hne]
    · by_cases h2 : w = σ₂
      · subst h2; simp [hne.symm]
      · simp [h1, h2]
  have hpd_comm : pderiv σ₁ (pderiv σ₂ R) = pderiv σ₂ (pderiv σ₁ R) := by
    ext d
    rw [coeff_pderiv, coeff_pderiv, coeff_pderiv, coeff_pderiv]
    have hadd : d + Finsupp.single σ₁ 1 + Finsupp.single σ₂ 1 =
        d + Finsupp.single σ₂ 1 + Finsupp.single σ₁ 1 := by
      rw [add_assoc, add_comm (Finsupp.single σ₁ 1), ← add_assoc]
    have h1 : (d + Finsupp.single σ₁ 1 : NonTop4 →₀ ℕ) σ₂ = d σ₂ := by simp [hne]
    have h2 : (d + Finsupp.single σ₂ 1 : NonTop4 →₀ ℕ) σ₁ = d σ₁ := by simp [hne.symm]
    rw [hadd, h1, h2]; ring
  unfold clearTwoSlots
  dsimp only
  rw [hae, hpd_comm]
  ring

theorem clearTwoSlots_comp_s1 [Infinite K] {τ : Type*} [DecidableEq τ]
    (f : NonTop4 → τ) (σ₂ : NonTop4) (hcv : ∀ y, s1Collapse4 y = σ₂ ↔ y = σ₂)
    (αg βg : MvPolynomial τ K) (R : MvPolynomial NonTop4 K) :
    clearTwoSlots (f ∘ s1Collapse4) (w3Sub 0) σ₂ αg βg R =
      clearTwoSlots f (w3Sub 0) σ₂ αg βg (rename s1Collapse4 R) := by
  classical
  have hcomm_sub (v : NonTop4) (hv : ∀ y, s1Collapse4 y = v ↔ y = v) (p : MvPolynomial NonTop4 K) :
      rename s1Collapse4 (aeval (fun w ↦ if w = v then (0 : MvPolynomial NonTop4 K) else X w) p) =
      aeval (fun w ↦ if w = v then (0 : MvPolynomial NonTop4 K) else X w) (rename s1Collapse4 p) := by
    refine MvPolynomial.funext fun g ↦ ?_
    rw [eval_rename, eval_aeval_eq, eval_aeval_eq, eval_rename]
    refine eval_eq_of_eq_on_vars fun w _ ↦ ?_
    by_cases hwv : w = v
    · subst hwv; simp [(hv w).mpr rfl]
    · have hne' : s1Collapse4 w ≠ v := fun he ↦ hwv ((hv w).mp he)
      simp [hwv, hne']
  have hcomm_pd (v : NonTop4) (hv : ∀ y, s1Collapse4 y = v ↔ y = v) (p : MvPolynomial NonTop4 K) :
      rename s1Collapse4 (pderiv v p) = pderiv v (rename s1Collapse4 p) := by
    have hcvv : s1Collapse4 v = v := (hv v).mpr rfl
    conv_lhs => rw [p.as_sum, map_sum, map_sum]
    conv_rhs => rw [p.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [pderiv_monomial, rename_monomial, rename_monomial, pderiv_monomial]
    have hdv : (Finsupp.mapDomain s1Collapse4 d) v = d v := by
      rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single v]
      · simp [hcvv]
      · intro x _ hxv; rw [Finsupp.single_apply, ite_eq_right_iff.mpr (fun h' ↦ absurd ((hv x).mp h') hxv)]
      · intro hv'; simp [Finsupp.notMem_support_iff.mp hv']
    rw [hdv]
    by_cases h0 : d v = 0
    · simp [h0]
    · congr 1
      refine congrArg monomial ?_
      have hadd : (d - Finsupp.single v 1) + Finsupp.single v 1 = d := by
        ext w; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
        by_cases hw : v = w
        · subst hw; simp only [ite_true]; omega
        · simp [hw]
      have hmd : Finsupp.mapDomain s1Collapse4 d =
          Finsupp.mapDomain s1Collapse4 (d - Finsupp.single v 1) + Finsupp.single v 1 := by
        conv_lhs => rw [← hadd]
        rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, hcvv]
      rw [hmd, add_tsub_cancel_right]
  unfold clearTwoSlots
  dsimp only
  simp only [← rename_rename, hcomm_sub (w3Sub 0) (by decide), hcomm_sub σ₂ hcv,
    hcomm_pd (w3Sub 0) (by decide), hcomm_pd σ₂ hcv]

theorem rename_clearTwoSlots {τ₁ τ₂ : Type*} [DecidableEq τ₁] [DecidableEq τ₂]
    (proj : τ₁ → τ₂) (incl : NonTop4 → τ₁) (σ₁ σ₂ : NonTop4)
    (αg βg : MvPolynomial τ₁ K) (R : MvPolynomial NonTop4 K) :
    rename proj (clearTwoSlots incl σ₁ σ₂ αg βg R) =
      clearTwoSlots (proj ∘ incl) σ₁ σ₂ (rename proj αg) (rename proj βg) R := by
  unfold clearTwoSlots
  simp only [map_add, map_sub, map_mul, map_pow, rename_rename]

/-- Generic engine: given a `Q₅` collapse `φ`, an upper face `r`, a lower face `m₁` on `S₁`,
another lower face `m₂` whose solve agrees generically with `m₁`, an inclusion `incl` realizing
the direct coordinates of upper `r` and free fresh vertices for the swept slots, and pointwise
`A = B = 0` at `sweepProf φ a r z` when `z m₁ = Z_{m₁}` and `z m₂ = Z_{m₂}`, concludes the exact
polynomial identities `clearTwoSlots incl (upSlot r m₁) (upSlot r m₂) αg βg R = 0` in
`MvPolynomial (InitialVertex 4) K` for `R ∈ {topASub P, topBSub P}`. -/
theorem clearTwoSlots_eq_zero_of_s1_pointwise [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P)
    {hS α β : MvPolynomial NonTop4 K} (hhS : hS ≠ 0) (hα : α ≠ 0)
    (hAeq : rename s1Collapse4 (topASub P) = hS * α)
    (hBeq : rename s1Collapse4 (topBSub P) = hS * β)
    (φ : InitialVertex 4 → InitialVertex 4)
    (r m₁ m₂ : Fin 5) (hm₁r : m₁ ≠ r) (hm₂r : m₂ ≠ r) (hm₁₂ : m₁ ≠ m₂)
    (hfacS : ∀ u : NonTop4, φ (lowerInitSub m₁ u) = φ (lowerInitSub m₁ (s1Collapse4 u)))
    (hA₁_ne : rename φ (lowerA4 (polyFn P) m₁) ≠ 0)
    (hαg_ne : rename (φ ∘ lowerInitSub m₁) α ≠ 0)
    (incl : NonTop4 → InitialVertex 4)
    (hincl_dir : ∀ (u : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4),
      incl u = φ ⟨Fin.insertNth r true u.1, hw⟩)
    (G : MvPolynomial (InitialVertex 4) K) (hG : G ≠ 0)
    (hpt : ∀ a : InitialData 4 K, eval a G ≠ 0 →
      lowerZ P φ a m₂ = lowerZ P φ a m₁ ∧
      ∀ z : Fin 5 → K, z m₁ = lowerZ P φ a m₁ → z m₂ = lowerZ P φ a m₂ →
        eval (sweepProf φ a r z) (topASub P) = 0 ∧
        eval (sweepProf φ a r z) (topBSub P) = 0) :
    clearTwoSlots incl (upSlot r m₁) (upSlot r m₂)
        (rename (φ ∘ lowerInitSub m₁) α) (rename (φ ∘ lowerInitSub m₁) β) (topASub P) = 0 ∧
    clearTwoSlots incl (upSlot r m₁) (upSlot r m₂)
        (rename (φ ∘ lowerInitSub m₁) α) (rename (φ ∘ lowerInitSub m₁) β) (topBSub P) = 0 := by
  classical
  have hAdeg (u : NonTop4) : (topASub P).degreeOf u ≤ 1 :=
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) u
  have hBdeg (u : NonTop4) : (topBSub P).degreeOf u ≤ 1 := degreeOf_restrictNonTop_le hMA u
  have hne_slots : upSlot r m₁ ≠ upSlot r m₂ := fun heq ↦
    hm₁₂ (by
      have h1 := missCoord_upSlot hm₁r
      have h2 := missCoord_upSlot hm₂r
      rw [← h1, ← h2, heq])
  set αg := rename (φ ∘ lowerInitSub m₁) α
  set βg := rename (φ ∘ lowerInitSub m₁) β
  set Gopen := G * αg * rename φ (lowerA4 (polyFn P) m₁)
  have hGopen_ne : Gopen ≠ 0 := mul_ne_zero (mul_ne_zero hG hαg_ne) hA₁_ne
  have hlow_fac (R : MvPolynomial NonTop4 K) :
      rename (φ ∘ lowerInitSub m₁) R = rename (φ ∘ lowerInitSub m₁) (rename s1Collapse4 R) := by
    rw [rename_rename]
    exact rename_eq_of_eq_on_vars fun u _ ↦ hfacS u
  have hZ_eq (a : InitialData 4 K) (hαa : eval a αg ≠ 0)
      (hA₁a : eval (a ∘ φ) (lowerA4 (polyFn P) m₁) ≠ 0) :
      lowerZ P φ a m₁ = -eval a βg / eval a αg := by
    have hA_val : eval (a ∘ φ) (lowerA4 (polyFn P) m₁) =
        eval a (rename (φ ∘ lowerInitSub m₁) hS) * eval a αg := by
      have h1 : eval (a ∘ φ) (lowerA4 (polyFn P) m₁) =
          eval a (rename (φ ∘ lowerInitSub m₁) (topASub P)) := by
        rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename]; rfl
      rw [h1, hlow_fac (topASub P), hAeq, map_mul, map_mul]
    have hB_val : eval (a ∘ φ) (lowerB4 (polyFn P) m₁) =
        eval a (rename (φ ∘ lowerInitSub m₁) hS) * eval a βg := by
      have h1 : eval (a ∘ φ) (lowerB4 (polyFn P) m₁) =
          eval a (rename (φ ∘ lowerInitSub m₁) (topBSub P)) := by
        rw [lowerB4_eq_rename_topBSub hMA, eval_rename, eval_rename]; rfl
      rw [h1, hlow_fac (topBSub P), hBeq, map_mul, map_mul]
    have hhSa : eval a (rename (φ ∘ lowerInitSub m₁) hS) ≠ 0 :=
      left_ne_zero_of_mul (hA_val ▸ hA₁a)
    unfold lowerZ
    rw [hA_val, hB_val]
    field_simp [hhSa, hαa]
  have hvan (R : MvPolynomial NonTop4 K) (hR : ∀ u, R.degreeOf u ≤ 1)
      (hR0 : ∀ a, eval a G ≠ 0 → ∀ z, z m₁ = lowerZ P φ a m₁ → z m₂ = lowerZ P φ a m₂ →
        eval (sweepProf φ a r z) R = 0) :
      clearTwoSlots incl (upSlot r m₁) (upSlot r m₂) αg βg R = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hGopen_ne fun a ha ↦ ?_
    dsimp only [Gopen] at ha
    rw [map_mul, map_mul] at ha
    have hGa : eval a G ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1
    have hαa : eval a αg ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
    have hA₁a : eval (a ∘ φ) (lowerA4 (polyFn P) m₁) ≠ 0 := by
      have := (mul_ne_zero_iff.mp ha).2; rwa [eval_rename] at this
    have hZ1 := hZ_eq a hαa hA₁a
    have hZ2 := (hpt a hGa).1
    set z0 := -eval a βg / eval a αg
    let z : Fin 5 → K := fun k ↦
      if k = m₁ ∨ k = m₂ then z0
      else if hk : k ≠ r then a (incl (upSlot r k)) else 0
    have hz1 : z m₁ = lowerZ P φ a m₁ := by simp [z, hZ1, z0]
    have hz2 : z m₂ = lowerZ P φ a m₂ := by simp [z, hZ2, hZ1, z0]
    have hprof : update (update (a ∘ incl) (upSlot r m₁) z0) (upSlot r m₂) z0 =
        sweepProf φ a r z := by
      funext u
      unfold sweepProf
      by_cases hw : Cube.weight (Fin.insertNth r true u.1) < 4
      · have h1 : u ≠ upSlot r m₁ := fun hu ↦ (upSlot_weight_ge r m₁ hm₁r) (hu ▸ hw)
        have h2 : u ≠ upSlot r m₂ := fun hu ↦ (upSlot_weight_ge r m₂ hm₂r) (hu ▸ hw)
        rw [update_of_ne h2, update_of_ne h1]
        simp only [hw, ↓reduceDIte, comp_apply, hincl_dir u hw]
      · simp only [hw, ↓reduceDIte]
        by_cases hu2 : u = upSlot r m₂
        · subst hu2; rw [update_self, missCoord_upSlot hm₂r]; simp [z]
        · rw [update_of_ne hu2]
          by_cases hu1 : u = upSlot r m₁
          · subst hu1; rw [update_self, missCoord_upSlot hm₁r]; simp [z]
          · rw [update_of_ne hu1, comp_apply]
            set k := missCoord (Fin.insertNth r true u.1)
            have hkr : k ≠ r := missCoord_ne_insert r u hw
            have hkm₁ : k ≠ m₁ := fun h ↦ hu1 (by
              have := upper_slot_inj r u (upSlot r m₁) hw (upSlot_weight_ge r m₁ hm₁r)
                (by rw [missCoord_upSlot hm₁r]; exact h.symm)
              exact this.symm)
            have hkm₂ : k ≠ m₂ := fun h ↦ hu2 (by
              have := upper_slot_inj r u (upSlot r m₂) hw (upSlot_weight_ge r m₂ hm₂r)
                (by rw [missCoord_upSlot hm₂r]; exact h.symm)
              exact this.symm)
            have huk : upSlot r k = u :=
              upper_slot_inj r u (upSlot r k) hw (upSlot_weight_ge r k hkr)
                (missCoord_upSlot hkr)
            simp only [z, hkm₁, hkm₂, or_self, ite_false]
            rw [dite_eq_left_iff.mpr (fun h' ↦ absurd hkr h'), huk]
    rw [eval_clearTwoSlots incl hne_slots αg βg (hR _) (hR _) a hαa, hprof,
      hR0 a hGa z hz1 hz2, mul_zero]
  exact ⟨hvan (topASub P) hAdeg (fun a hGa z hz1 hz2 ↦ ((hpt a hGa).2 z hz1 hz2).1),
    hvan (topBSub P) hBdeg (fun a hGa z hz1 hz2 ↦ ((hpt a hGa).2 z hz1 hz2).2)⟩

/-! ## 2. Concrete projections for `φ₁` (`Λ`) and `φ₂` (`Λ₁₃`) -/

private def inclPhi1 (u : NonTop4) : InitialVertex 4 :=
  if hw : Cube.weight (Fin.insertNth (2 : Fin 5) true u.1) < 4 then
    phi1Collapse5 ⟨Fin.insertNth (2 : Fin 5) true u.1, hw⟩
  else if u = w3Sub 0 then w1Init 0
  else if u = w3Sub 1 then w1Init 1
  else if u = w3Sub 2 then w2Init 0 1 (by decide)
  else w2Init 0 3 (by decide)

private def projPhi1 (w : InitialVertex 4) : Option NonTop4 :=
  if w = lowerInitSub 0 bSub then none
  else if w = w1Init 2 then some bSub
  else if w = w2Init 0 2 (by decide) then some (w1Sub 0)
  else if w = w2Init 1 2 (by decide) ∨ w = w2Init 2 3 (by decide) then some (w1Sub 1)
  else if w = edgeY5 3 4 (by decide) then some (w2Sub 0 1 (by decide))
  else if w = edgeY5 1 4 (by decide) then some (w2Sub 0 2 (by decide))
  else if w = edgeY5 1 3 (by decide) then some (w2Sub 0 3 (by decide))
  else if w = edgeY5 0 4 (by decide) ∨ w = edgeY5 0 3 (by decide) ∨
      w = edgeY5 0 1 (by decide) then some (w2Sub 1 2 (by decide))
  else if w = w1Init 0 then some (w3Sub 0)
  else if w = w1Init 1 then some (w3Sub 1)
  else if w = w2Init 0 1 (by decide) then some (w3Sub 2)
  else if w = w2Init 0 3 (by decide) then some (w3Sub 3)
  else none

private def shiftS1Opt (v : NonTop4) : Option NonTop4 :=
  if v = bSub then none
  else if v = w1Sub 1 then some bSub
  else if v = w2Sub 1 2 (by decide) then some (w1Sub 1)
  else if v = w3Sub 0 then some (w2Sub 1 2 (by decide))
  else some v

private theorem projPhi1_incl : ∀ u : NonTop4, projPhi1 (inclPhi1 u) = some (s1Collapse4 u) := by
  decide

private theorem projPhi1_lower0 : ∀ v ∈ s1Alive4,
    projPhi1 (phi1Collapse5 (lowerInitSub 0 v)) = shiftS1Opt v := by decide

private theorem phi1_lower0_facS_id : ∀ u : NonTop4,
    phi1Collapse5 (lowerInitSub 0 u) = phi1Collapse5 (lowerInitSub 0 (s1Collapse4 u)) := by decide

private theorem phi1_lower1_eq_lower0_alive : ∀ v ∈ s1Alive4,
    phi1Collapse5 (lowerInitSub 1 v) = phi1Collapse5 (lowerInitSub 0 v) := by decide

private theorem phi1_lower1_facS_id : ∀ u : NonTop4,
    phi1Collapse5 (lowerInitSub 1 u) = phi1Collapse5 (lowerInitSub 1 (s1Collapse4 u)) := by decide

private theorem upSlot_two_zero_eq : upSlot 2 0 = w3Sub 0 := by decide
private theorem upSlot_two_one_eq : upSlot 2 1 = w3Sub 1 := by decide

private def inclPhi2 (u : NonTop4) : InitialVertex 4 :=
  if hw : Cube.weight (Fin.insertNth (3 : Fin 5) true u.1) < 4 then
    phi2Collapse5 ⟨Fin.insertNth (3 : Fin 5) true u.1, hw⟩
  else if u = w3Sub 0 then w1Init 0
  else if u = w3Sub 1 then w1Init 2
  else if u = w3Sub 2 then w2Init 0 1 (by decide)
  else w2Init 0 2 (by decide)

private def projPhi2 (w : InitialVertex 4) : Option NonTop4 :=
  if w = lowerInitSub 0 bSub then none
  else if w = w1Init 1 then some bSub
  else if w = w2Init 0 3 (by decide) then some (w1Sub 0)
  else if w = w2Init 1 3 (by decide) then some (w1Sub 1)
  else if w = w2Init 2 3 (by decide) then some (w1Sub 2)
  else if w = edgeY5 2 4 (by decide) then some (w2Sub 0 1 (by decide))
  else if w = edgeY5 1 4 (by decide) then some (w2Sub 0 2 (by decide))
  else if w = edgeY5 1 2 (by decide) then some (w2Sub 0 3 (by decide))
  else if w = edgeY5 0 4 (by decide) then some (w2Sub 1 2 (by decide))
  else if w = edgeY5 0 2 (by decide) then some (w2Sub 1 3 (by decide))
  else if w = edgeY5 0 1 (by decide) then some (w2Sub 2 3 (by decide))
  else if w = w1Init 0 then some (w3Sub 0)
  else if w = w1Init 2 then some (w3Sub 1)
  else if w = w2Init 0 1 (by decide) then some (w3Sub 2)
  else if w = w2Init 0 2 (by decide) then some (w3Sub 3)
  else none

private def shiftH13Opt (v : NonTop4) : Option NonTop4 :=
  if v = bSub then none
  else if v = w1Sub 1 then some bSub
  else if v = w2Sub 1 2 (by decide) then some (w1Sub 1)
  else if v = w3Sub 0 then some (w2Sub 1 3 (by decide))
  else some v

private theorem projPhi2_incl : ∀ u : NonTop4, projPhi2 (inclPhi2 u) = some (h13Collapse u) := by
  decide

private theorem projPhi2_lower2 : ∀ v ∈ s1Alive4,
    projPhi2 (phi2Collapse5 (lowerInitSub 2 v)) = shiftH13Opt v := by decide

private theorem phi2_lower2_facS_id : ∀ u : NonTop4,
    phi2Collapse5 (lowerInitSub 2 u) = phi2Collapse5 (lowerInitSub 2 (s1Collapse4 u)) := by decide

private theorem upSlot_three_zero_eq : upSlot 3 0 = w3Sub 0 := by decide
private theorem upSlot_three_two_eq : upSlot 3 2 = w3Sub 2 := by decide

private theorem optMap_s1_h13 : ∀ u : NonTop4,
    Option.map s1Collapse4 (some (h13Collapse u)) = some (s1Collapse4 u) := by decide

private theorem optMap_s1_shiftH13 : ∀ v ∈ s1Alive4,
    Option.map s1Collapse4 (shiftH13Opt v) = shiftS1Opt v := by decide

/-- Bijective 4-cycle on `NonTop4` agreeing with `shiftS1Opt` on `{w1Sub 1, w2Sub 1 2, w3Sub 0}`. -/
def shiftS1GraphFun (v : NonTop4) : NonTop4 :=
  if v = w1Sub 1 then bSub
  else if v = w2Sub 1 2 (by decide) then w1Sub 1
  else if v = w3Sub 0 then w2Sub 1 2 (by decide)
  else if v = bSub then w3Sub 0
  else v

def _p_GlobalO1LevelInf_LeafBetaLemma9_shiftS1GraphInv (v : NonTop4) : NonTop4 :=
  if v = bSub then w1Sub 1
  else if v = w1Sub 1 then w2Sub 1 2 (by decide)
  else if v = w2Sub 1 2 (by decide) then w3Sub 0
  else if v = w3Sub 0 then bSub
  else v

def shiftS1GraphEquiv : NonTop4 ≃ NonTop4 where
  toFun := shiftS1GraphFun
  invFun := _p_GlobalO1LevelInf_LeafBetaLemma9_shiftS1GraphInv
  left_inv := by decide
  right_inv := by decide

private theorem shiftS1Opt_none_iff : ∀ u ∈ s1Alive4, shiftS1Opt u = none ↔ u = bSub := by decide

private theorem shiftS1Graph_eq_opt : ∀ v ∈ s1Alive4, v ≠ bSub →
    some (shiftS1GraphEquiv v) = shiftS1Opt v := by decide

private theorem shiftS1Graph_mem3 : ∀ u ∈ s1Alive4, u ≠ bSub →
    shiftS1GraphEquiv u ∈ ({bSub, w1Sub 1, w2Sub 1 2 (by decide)} : Finset NonTop4) := by decide

private theorem s1Alive4_drop_b_u1 : ∀ v ∈ s1Alive4, v ≠ bSub → v ≠ w1Sub 1 →
    v ∈ ({w2Sub 1 2 (by decide), w3Sub 0} : Finset NonTop4) := by decide

private theorem dropOpt_shiftH13 : ∀ v ∈ ({w2Sub 1 2 (by decide), w3Sub 0} : Finset NonTop4),
    (shiftH13Opt v).getD bSub =
      if v = w2Sub 1 2 (by decide) then w1Sub 1 else w2Sub 1 3 (by decide) := by decide

/-! ## 3. Lemma 9: `b` and `U` dead on `S₁`, factorization `hS = h₂ * Q₁ * Q₂`, and `Λ₁₃` -/

set_option maxHeartbeats 800000 in
/-- **Lemma 9 (`draft-1.md` §9)** + `b, U`-free **`Λ₁₃`** polynomial identity on `H₁₃`.
Under Stratum 5c with `y₀` alive on `S₁`, the reduced coprime pair `(α, β)` of `P|_{S₁}` depends
only on `{W, y₀} = {w2Sub 1 2, w3Sub 0}`, `hS` is divisible by `Q₁ * Q₂`, and `clearTwoSlots` on
`H₁₃` vanishes identically for both `topASub P` and `topBSub P`. -/
theorem exists_s1_lemma9_factor [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (h5c : LevelInfStratum5c P)
    (hy0S : rename s1Collapse4 (wronskianSub P (w3Sub 0)) ≠ 0) :
    ∃ h₂ α β : MvPolynomial NonTop4 K,
      h₂ ≠ 0 ∧ α ≠ 0 ∧
      (∀ q, q ∣ α → q ∣ β → IsUnit q) ∧
      α.vars ⊆ ({w2Sub 1 2 (by decide), w3Sub 0} : Finset NonTop4) ∧
      β.vars ⊆ ({w2Sub 1 2 (by decide), w3Sub 0} : Finset NonTop4) ∧
      α * pderiv (w3Sub 0) β - β * pderiv (w3Sub 0) α ≠ 0 ∧
      w3Sub 0 ∉ h₂.vars ∧
      rename s1Collapse4 (topASub P) =
        h₂ * (rename shiftS1GraphEquiv α * X (w3Sub 1) + rename shiftS1GraphEquiv β) *
          (rename shiftS1GraphEquiv α * X (w3Sub 2) + rename shiftS1GraphEquiv β) * α ∧
      rename s1Collapse4 (topBSub P) =
        h₂ * (rename shiftS1GraphEquiv α * X (w3Sub 1) + rename shiftS1GraphEquiv β) *
          (rename shiftS1GraphEquiv α * X (w3Sub 2) + rename shiftS1GraphEquiv β) * β ∧
      clearTwoSlots h13Collapse (w3Sub 0) (w3Sub 2)
        (rename (fun v ↦ if v = w2Sub 1 2 (by decide) then w1Sub 1 else w2Sub 1 3 (by decide)) α)
        (rename (fun v ↦ if v = w2Sub 1 2 (by decide) then w1Sub 1 else w2Sub 1 3 (by decide)) β)
        (topASub P) = 0 ∧
      clearTwoSlots h13Collapse (w3Sub 0) (w3Sub 2)
        (rename (fun v ↦ if v = w2Sub 1 2 (by decide) then w1Sub 1 else w2Sub 1 3 (by decide)) α)
        (rename (fun v ↦ if v = w2Sub 1 2 (by decide) then w1Sub 1 else w2Sub 1 3 (by decide)) β)
        (topBSub P) = 0 := by
  classical
  have hMA := h.multiAffine
  have hAS : rename s1Collapse4 (topASub P) ≠ 0 := fun h0 ↦
    hy0S (rename_wronskianSub_eq_zero_of_topA hMA (by decide) h0)
  obtain ⟨hS, α, β, hhS, hα, hAeq, hBeq, hcop, hαsub, hβsub, hy0_hS, hw0_ne⟩ :=
    exists_s1_coprime_pair h h5c hy0S
  -- Step 1: `Λ` polynomial identity on `S₁` (slot `y₁`)
  have hα_ne_phi1 : rename (phi1Collapse5 ∘ lowerInitSub 0) α ≠ 0 := by
    intro h0
    have hinj : Set.InjOn (phi1Collapse5 ∘ lowerInitSub 0) (s1Alive4 : Set NonTop4) := by
      intro x hx y hy hxy
      have hx' : x ∈ s1Alive4 := hx
      have hy' : y ∈ s1Alive4 := hy
      revert x y hx' hy' hxy; decide
    exact hα (rename_eq_zero_of_injOn_vars hαsub hinj h0)
  -- Shared helper: on `φ₁`, `lower 0` and `lower 1` have the same solve
  have hZ01_phi1 (a : InitialData 4 K) (hA0a : eval (a ∘ phi1Collapse5) (lowerA4 (polyFn P) 0) ≠ 0)
      (hA1a : eval (a ∘ phi1Collapse5) (lowerA4 (polyFn P) 1) ≠ 0) :
      lowerZ P phi1Collapse5 a 1 = lowerZ P phi1Collapse5 a 0 := by
    have hfac (m : Fin 5) (hfm : ∀ u, phi1Collapse5 (lowerInitSub m u) =
        phi1Collapse5 (lowerInitSub m (s1Collapse4 u))) (R : MvPolynomial NonTop4 K) :
        rename (phi1Collapse5 ∘ lowerInitSub m) R =
          rename (phi1Collapse5 ∘ lowerInitSub m) (rename s1Collapse4 R) := by
      rw [rename_rename]; exact rename_eq_of_eq_on_vars fun u _ ↦ hfm u
    have hα_eq : rename (phi1Collapse5 ∘ lowerInitSub 1) α =
        rename (phi1Collapse5 ∘ lowerInitSub 0) α :=
      rename_eq_of_eq_on_vars fun v hv ↦ phi1_lower1_eq_lower0_alive v (hαsub hv)
    have hβ_eq : rename (phi1Collapse5 ∘ lowerInitSub 1) β =
        rename (phi1Collapse5 ∘ lowerInitSub 0) β :=
      rename_eq_of_eq_on_vars fun v hv ↦ phi1_lower1_eq_lower0_alive v (hβsub hv)
    have hA0v : eval (a ∘ phi1Collapse5) (lowerA4 (polyFn P) 0) =
        eval a (rename (phi1Collapse5 ∘ lowerInitSub 0) hS) *
          eval a (rename (phi1Collapse5 ∘ lowerInitSub 0) α) := by
      have h1 : eval (a ∘ phi1Collapse5) (lowerA4 (polyFn P) 0) =
          eval a (rename (phi1Collapse5 ∘ lowerInitSub 0) (topASub P)) := by
        rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename]; rfl
      rw [h1, hfac 0 phi1_lower0_facS_id, hAeq, map_mul, map_mul]
    have hB0v : eval (a ∘ phi1Collapse5) (lowerB4 (polyFn P) 0) =
        eval a (rename (phi1Collapse5 ∘ lowerInitSub 0) hS) *
          eval a (rename (phi1Collapse5 ∘ lowerInitSub 0) β) := by
      have h1 : eval (a ∘ phi1Collapse5) (lowerB4 (polyFn P) 0) =
          eval a (rename (phi1Collapse5 ∘ lowerInitSub 0) (topBSub P)) := by
        rw [lowerB4_eq_rename_topBSub hMA, eval_rename, eval_rename]; rfl
      rw [h1, hfac 0 phi1_lower0_facS_id, hBeq, map_mul, map_mul]
    have hA1v : eval (a ∘ phi1Collapse5) (lowerA4 (polyFn P) 1) =
        eval a (rename (phi1Collapse5 ∘ lowerInitSub 1) hS) *
          eval a (rename (phi1Collapse5 ∘ lowerInitSub 0) α) := by
      have h1 : eval (a ∘ phi1Collapse5) (lowerA4 (polyFn P) 1) =
          eval a (rename (phi1Collapse5 ∘ lowerInitSub 1) (topASub P)) := by
        rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename]; rfl
      rw [h1, hfac 1 phi1_lower1_facS_id, hAeq, map_mul, map_mul, hα_eq]
    have hB1v : eval (a ∘ phi1Collapse5) (lowerB4 (polyFn P) 1) =
        eval a (rename (phi1Collapse5 ∘ lowerInitSub 1) hS) *
          eval a (rename (phi1Collapse5 ∘ lowerInitSub 0) β) := by
      have h1 : eval (a ∘ phi1Collapse5) (lowerB4 (polyFn P) 1) =
          eval a (rename (phi1Collapse5 ∘ lowerInitSub 1) (topBSub P)) := by
        rw [lowerB4_eq_rename_topBSub hMA, eval_rename, eval_rename]; rfl
      rw [h1, hfac 1 phi1_lower1_facS_id, hBeq, map_mul, map_mul, hβ_eq]
    have hh0 : eval a (rename (phi1Collapse5 ∘ lowerInitSub 0) hS) ≠ 0 :=
      left_ne_zero_of_mul (hA0v ▸ hA0a)
    have hh1 : eval a (rename (phi1Collapse5 ∘ lowerInitSub 1) hS) ≠ 0 :=
      left_ne_zero_of_mul (hA1v ▸ hA1a)
    have hαa : eval a (rename (phi1Collapse5 ∘ lowerInitSub 0) α) ≠ 0 :=
      right_ne_zero_of_mul (hA0v ▸ hA0a)
    unfold lowerZ; rw [hA0v, hB0v, hA1v, hB1v]; field_simp [hh0, hh1, hαa]
  have hΛ_init : clearTwoSlots inclPhi1 (w3Sub 0) (w3Sub 1)
      (rename (phi1Collapse5 ∘ lowerInitSub 0) α) (rename (phi1Collapse5 ∘ lowerInitSub 0) β)
      (topASub P) = 0 ∧
    clearTwoSlots inclPhi1 (w3Sub 0) (w3Sub 1)
      (rename (phi1Collapse5 ∘ lowerInitSub 0) α) (rename (phi1Collapse5 ∘ lowerInitSub 0) β)
      (topBSub P) = 0 := by
    obtain ⟨G₁, hG₁, hpt₁⟩ := stratum5c_phi1_upper2_zero_at h h5c hy0S
    have hA0_ne : rename phi1Collapse5 (lowerA4 (polyFn P) 0) ≠ 0 :=
      phi1_lowerA_ne_zero_S hMA hAS 0 (by decide)
    have hA1_ne : rename phi1Collapse5 (lowerA4 (polyFn P) 1) ≠ 0 :=
      phi1_lowerA_ne_zero_S hMA hAS 1 (by decide)
    rw [← upSlot_two_zero_eq, ← upSlot_two_one_eq]
    refine clearTwoSlots_eq_zero_of_s1_pointwise hMA hhS hα hAeq hBeq phi1Collapse5 2 0 1
      (by decide) (by decide) (by decide) phi1_lower0_facS_id hA0_ne hα_ne_phi1 inclPhi1
      (fun u hw ↦ by simp [inclPhi1, hw])
      (G₁ * rename phi1Collapse5 (lowerA4 (polyFn P) 0) * rename phi1Collapse5 (lowerA4 (polyFn P) 1))
      (mul_ne_zero (mul_ne_zero hG₁ hA0_ne) hA1_ne) fun a ha ↦ ?_
    rw [map_mul, map_mul, eval_rename, eval_rename] at ha
    have hG1a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1
    have hA0a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
    have hA1a := (mul_ne_zero_iff.mp ha).2
    exact ⟨hZ01_phi1 a hA0a hA1a, fun z hz0 hz1 ↦ hpt₁ a hG1a z hz0 hz1⟩
  -- Project `Λ` to `Option NonTop4`
  set αOpt := rename shiftS1Opt α
  set βOpt := rename shiftS1Opt β
  have hαOpt_ne : αOpt ≠ 0 := by
    intro h0
    have hinj : Set.InjOn shiftS1Opt (s1Alive4 : Set NonTop4) := by
      intro x hx y hy hxy
      have hx' : x ∈ s1Alive4 := hx
      have hy' : y ∈ s1Alive4 := hy
      revert x y hx' hy' hxy; decide
    exact hα (rename_eq_zero_of_injOn_vars hαsub hinj h0)
  have hΛ_opt : clearTwoSlots (some ∘ s1Collapse4) (w3Sub 0) (w3Sub 1) αOpt βOpt (topASub P) = 0 ∧
      clearTwoSlots (some ∘ s1Collapse4) (w3Sub 0) (w3Sub 1) αOpt βOpt (topBSub P) = 0 := by
    have hcomp : projPhi1 ∘ inclPhi1 = some ∘ s1Collapse4 := funext projPhi1_incl
    have hα_proj : rename projPhi1 (rename (phi1Collapse5 ∘ lowerInitSub 0) α) = αOpt := by
      rw [rename_rename]; exact rename_eq_of_eq_on_vars fun v hv ↦ projPhi1_lower0 v (hαsub hv)
    have hβ_proj : rename projPhi1 (rename (phi1Collapse5 ∘ lowerInitSub 0) β) = βOpt := by
      rw [rename_rename]; exact rename_eq_of_eq_on_vars fun v hv ↦ projPhi1_lower0 v (hβsub hv)
    constructor
    · have h1 := congrArg (rename projPhi1) hΛ_init.1
      rwa [rename_clearTwoSlots, hcomp, hα_proj, hβ_proj, map_zero] at h1
    · have h1 := congrArg (rename projPhi1) hΛ_init.2
      rwa [rename_clearTwoSlots, hcomp, hα_proj, hβ_proj, map_zero] at h1
  -- Step 2: `Λ₁₃` polynomial identity on `H₁₃` (and restriction to `S₁`, slot `y₂`)
  have hα_ne_phi2 : rename (phi2Collapse5 ∘ lowerInitSub 2) α ≠ 0 := by
    intro h0
    have hinj : Set.InjOn (phi2Collapse5 ∘ lowerInitSub 2) (s1Alive4 : Set NonTop4) := by
      intro x hx y hy hxy
      have hx' : x ∈ s1Alive4 := hx
      have hy' : y ∈ s1Alive4 := hy
      revert x y hx' hy' hxy; decide
    exact hα (rename_eq_zero_of_injOn_vars hαsub hinj h0)
  have hΛ13_init : clearTwoSlots inclPhi2 (w3Sub 0) (w3Sub 2)
      (rename (phi2Collapse5 ∘ lowerInitSub 2) α) (rename (phi2Collapse5 ∘ lowerInitSub 2) β)
      (topASub P) = 0 ∧
    clearTwoSlots inclPhi2 (w3Sub 0) (w3Sub 2)
      (rename (phi2Collapse5 ∘ lowerInitSub 2) α) (rename (phi2Collapse5 ∘ lowerInitSub 2) β)
      (topBSub P) = 0 := by
    have hZ0_id := stratum5c_phi2_lower0_solve_uncond h h5c hy0S
    obtain ⟨G₃, hG₃, hpt₃⟩ := stratum5c_phi2_upper3_zero_at h h5c hy0S
    have hA0_ne : rename phi2Collapse5 (lowerA4 (polyFn P) 0) ≠ 0 :=
      stratum5c_phi2_lowerA0_ne_zero h h5c hy0S
    have hA2_ne : rename phi2Collapse5 (lowerA4 (polyFn P) 2) ≠ 0 :=
      phi2_lowerA_ne_zero h hy0S hA0_ne 2
    have hA0sw_ne : rename swap12 (rename phi1Collapse5 (lowerA4 (polyFn P) 0)) ≠ 0 :=
      (map_ne_zero_iff _ (rename_injective _ swap12_injective)).mpr
        (phi1_lowerA_ne_zero_S hMA hAS 0 (by decide))
    have hA1sw_ne : rename swap12 (rename phi1Collapse5 (lowerA4 (polyFn P) 1)) ≠ 0 :=
      (map_ne_zero_iff _ (rename_injective _ swap12_injective)).mpr
        (phi1_lowerA_ne_zero_S hMA hAS 1 (by decide))
    rw [← upSlot_three_zero_eq, ← upSlot_three_two_eq]
    have hsw : clearTwoSlots inclPhi2 (upSlot 3 2) (upSlot 3 0)
        (rename (phi2Collapse5 ∘ lowerInitSub 2) α) (rename (phi2Collapse5 ∘ lowerInitSub 2) β)
        (topASub P) = 0 ∧
      clearTwoSlots inclPhi2 (upSlot 3 2) (upSlot 3 0)
        (rename (phi2Collapse5 ∘ lowerInitSub 2) α) (rename (phi2Collapse5 ∘ lowerInitSub 2) β)
        (topBSub P) = 0 := by
      refine clearTwoSlots_eq_zero_of_s1_pointwise hMA hhS hα hAeq hBeq phi2Collapse5 3 2 0
        (by decide) (by decide) (by decide) phi2_lower2_facS_id hA2_ne hα_ne_phi2 inclPhi2
        (fun u hw ↦ by simp [inclPhi2, hw])
        (G₃ * rename phi2Collapse5 (lowerA4 (polyFn P) 0) *
          rename swap12 (rename phi1Collapse5 (lowerA4 (polyFn P) 0)) *
          rename swap12 (rename phi1Collapse5 (lowerA4 (polyFn P) 1)))
        (mul_ne_zero (mul_ne_zero (mul_ne_zero hG₃ hA0_ne) hA0sw_ne) hA1sw_ne) fun a ha ↦ ?_
      rw [map_mul, map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename,
        eval_rename] at ha
      have hG3a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).1
      have hA0a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1).2
      have hA0swa := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2
      have hA1swa := (mul_ne_zero_iff.mp ha).2
      have hZ02 : lowerZ P phi2Collapse5 a 0 = lowerZ P phi2Collapse5 a 2 := by
        have hev := congrArg (MvPolynomial.eval a) hZ0_id
        rw [map_mul, map_mul, eval_rename, eval_rename, eval_rename, eval_rename,
          eval_rename, eval_rename] at hev
        have h0_eq : lowerZ P phi2Collapse5 a 0 = lowerZ P phi1Collapse5 (a ∘ swap12) 0 := by
          unfold lowerZ; field_simp [hA0a, hA0swa]; linear_combination -hev
        rw [h0_eq, lowerZ_phi2_two hMA a, hZ01_phi1 (a ∘ swap12) hA0swa hA1swa]
      exact ⟨hZ02, fun z hz2 hz0 ↦ hpt₃ a hG3a z hz0 hz2⟩
    exact ⟨(clearTwoSlots_comm inclPhi2 (upSlot 3 0) (upSlot 3 2) (by decide) _ _ _).trans hsw.1,
      (clearTwoSlots_comm inclPhi2 (upSlot 3 0) (upSlot 3 2) (by decide) _ _ _).trans hsw.2⟩
  -- Project `Λ₁₃` to `Option NonTop4` on `H₁₃`, then restrict to `S₁`
  set α13Opt := rename shiftH13Opt α
  set β13Opt := rename shiftH13Opt β
  have hΛ13_opt : clearTwoSlots (some ∘ h13Collapse) (w3Sub 0) (w3Sub 2) α13Opt β13Opt (topASub P) = 0 ∧
      clearTwoSlots (some ∘ h13Collapse) (w3Sub 0) (w3Sub 2) α13Opt β13Opt (topBSub P) = 0 := by
    have hcomp : projPhi2 ∘ inclPhi2 = some ∘ h13Collapse := funext projPhi2_incl
    have hα_proj : rename projPhi2 (rename (phi2Collapse5 ∘ lowerInitSub 2) α) = α13Opt := by
      rw [rename_rename]; exact rename_eq_of_eq_on_vars fun v hv ↦ projPhi2_lower2 v (hαsub hv)
    have hβ_proj : rename projPhi2 (rename (phi2Collapse5 ∘ lowerInitSub 2) β) = β13Opt := by
      rw [rename_rename]; exact rename_eq_of_eq_on_vars fun v hv ↦ projPhi2_lower2 v (hβsub hv)
    constructor
    · have h1 := congrArg (rename projPhi2) hΛ13_init.1
      rwa [rename_clearTwoSlots, hcomp, hα_proj, hβ_proj, map_zero] at h1
    · have h1 := congrArg (rename projPhi2) hΛ13_init.2
      rwa [rename_clearTwoSlots, hcomp, hα_proj, hβ_proj, map_zero] at h1
  have hΛ2_opt : clearTwoSlots (some ∘ s1Collapse4) (w3Sub 0) (w3Sub 2) αOpt βOpt (topASub P) = 0 ∧
      clearTwoSlots (some ∘ s1Collapse4) (w3Sub 0) (w3Sub 2) αOpt βOpt (topBSub P) = 0 := by
    have hcomp : Option.map s1Collapse4 ∘ (some ∘ h13Collapse) = some ∘ s1Collapse4 :=
      funext optMap_s1_h13
    have hα_m : rename (Option.map s1Collapse4) α13Opt = αOpt := by
      rw [rename_rename]; exact rename_eq_of_eq_on_vars fun v hv ↦ optMap_s1_shiftH13 v (hαsub hv)
    have hβ_m : rename (Option.map s1Collapse4) β13Opt = βOpt := by
      rw [rename_rename]; exact rename_eq_of_eq_on_vars fun v hv ↦ optMap_s1_shiftH13 v (hβsub hv)
    constructor
    · have h1 := congrArg (rename (Option.map s1Collapse4)) hΛ13_opt.1
      rwa [rename_clearTwoSlots, hcomp, hα_m, hβ_m, map_zero] at h1
    · have h1 := congrArg (rename (Option.map s1Collapse4)) hΛ13_opt.2
      rwa [rename_clearTwoSlots, hcomp, hα_m, hβ_m, map_zero] at h1
  -- Step 3: Extract `clearOneSlot some (w3Sub j) αOpt βOpt hS = 0` for `j = 1, 2`
  have hdeg_s1 (v : NonTop4) (hcv : ∀ y, s1Collapse4 y = v ↔ y = v) :
      (rename s1Collapse4 (topASub P)).degreeOf v ≤ 1 ∧
      (rename s1Collapse4 (topBSub P)).degreeOf v ≤ 1 := by
    have hcvv : s1Collapse4 v = v := (hcv v).mpr rfl
    constructor
    · have h1 := degreeOf_rename_le_of_unique_preimage s1Collapse4 (topASub P) v
        (fun x hx ↦ (hcv x).mp (hx.trans hcvv))
      rw [hcvv] at h1
      exact h1.trans (degreeOf_restrictNonTop_le
        (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (hMA w)) v)
    · have h1 := degreeOf_rename_le_of_unique_preimage s1Collapse4 (topBSub P) v
        (fun x hx ↦ (hcv x).mp (hx.trans hcvv))
      rw [hcvv] at h1
      exact h1.trans (degreeOf_restrictNonTop_le hMA v)
  have hαdeg0 : α.degreeOf (w3Sub 0) ≤ 1 :=
    (degreeOf_dvd_le hAS ⟨hS, by rw [hAeq, mul_comm]⟩ _).trans (hdeg_s1 (w3Sub 0) (by decide)).1
  have hβdeg0 : β.degreeOf (w3Sub 0) ≤ 1 := by
    by_cases hB0 : rename s1Collapse4 (topBSub P) = 0
    · have hβ0 : β = 0 := (mul_eq_zero.mp (hBeq ▸ hB0)).resolve_left hhS
      rw [hβ0, degreeOf_zero]; exact Nat.zero_le 1
    · exact (degreeOf_dvd_le hB0 ⟨hS, by rw [hBeq, mul_comm]⟩ _).trans
        (hdeg_s1 (w3Sub 0) (by decide)).2
  have hpair_ne : clearOneSlot (some : NonTop4 → Option NonTop4) (w3Sub 0) αOpt βOpt α ≠ 0 ∨
      clearOneSlot (some : NonTop4 → Option NonTop4) (w3Sub 0) αOpt βOpt β ≠ 0 := by
    refine clearOneSlot_pair_ne_zero some (w3Sub 0) hαOpt_ne hαdeg0 hβdeg0 ?_
    exact (map_ne_zero_iff _ (rename_injective _ (Option.some_injective NonTop4))).mpr hw0_ne
  have hclear_hS (σ₂ : NonTop4) (hne : w3Sub 0 ≠ σ₂) (hcv : ∀ y, s1Collapse4 y = σ₂ ↔ y = σ₂)
      (hnot_s : σ₂ ∉ s1Alive4)
      (h0A : clearTwoSlots (some ∘ s1Collapse4) (w3Sub 0) σ₂ αOpt βOpt (topASub P) = 0)
      (h0B : clearTwoSlots (some ∘ s1Collapse4) (w3Sub 0) σ₂ αOpt βOpt (topBSub P) = 0) :
      clearOneSlot (some : NonTop4 → Option NonTop4) σ₂ αOpt βOpt hS = 0 := by
    have hhdeg : hS.degreeOf σ₂ ≤ 1 :=
      (degreeOf_dvd_le hAS ⟨α, hAeq⟩ _).trans (hdeg_s1 σ₂ hcv).1
    rw [clearTwoSlots_comp_s1 some σ₂ hcv, hAeq, clearTwoSlots_mul_of_disjoint some hne hαOpt_ne
      hy0_hS hhdeg hαdeg0 (fun hv ↦ hnot_s (hαsub hv))] at h0A
    rw [clearTwoSlots_comp_s1 some σ₂ hcv, hBeq, clearTwoSlots_mul_of_disjoint some hne hαOpt_ne
      hy0_hS hhdeg hβdeg0 (fun hv ↦ hnot_s (hβsub hv))] at h0B
    rcases hpair_ne with h1 | h2
    · exact (mul_eq_zero.mp h0A).resolve_right h1
    · exact (mul_eq_zero.mp h0B).resolve_right h2
  have hcl1 : clearOneSlot (some : NonTop4 → Option NonTop4) (w3Sub 1) αOpt βOpt hS = 0 :=
    hclear_hS (w3Sub 1) (by decide) (by decide) (by decide) hΛ_opt.1 hΛ_opt.2
  have hcl2 : clearOneSlot (some : NonTop4 → Option NonTop4) (w3Sub 2) αOpt βOpt hS = 0 :=
    hclear_hS (w3Sub 2) (by decide) (by decide) (by decide) hΛ2_opt.1 hΛ2_opt.2
  -- Step 4: Eliminate `bSub` from `(α, β)` by differentiating `hcl1` w.r.t. `none`
  have hb_not_αβ : bSub ∉ α.vars ∧ bSub ∉ β.vars := by
    have hnone_not_some (f : MvPolynomial NonTop4 K) : none ∉ (rename some f).vars := by
      intro hv
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (vars_rename some f hv)
      exact Option.some_ne_none u hu
    set h₀ := rename (some : NonTop4 → Option NonTop4)
      (aeval (fun w ↦ if w = w3Sub 1 then (0 : MvPolynomial NonTop4 K) else X w) hS)
    set h₁ := rename (some : NonTop4 → Option NonTop4) (pderiv (w3Sub 1) hS)
    have hrel : αOpt * h₀ = βOpt * h₁ := sub_eq_zero.mp hcl1
    have h1_ne : h₁ ≠ 0 := by
      intro h10
      rw [h10, mul_zero] at hrel
      have h00 : h₀ = 0 := (mul_eq_zero.mp hrel).resolve_left hαOpt_ne
      have hpd0 : pderiv (w3Sub 1) hS = 0 :=
        (map_eq_zero_iff _ (rename_injective _ (Option.some_injective NonTop4))).mp h10
      have hae0 : aeval (fun w ↦ if w = w3Sub 1 then (0 : MvPolynomial NonTop4 K) else X w) hS = 0 :=
        (map_eq_zero_iff _ (rename_injective _ (Option.some_injective NonTop4))).mp h00
      have hhdeg : hS.degreeOf (w3Sub 1) ≤ 1 :=
        (degreeOf_dvd_le hAS ⟨α, hAeq⟩ _).trans (hdeg_s1 (w3Sub 1) (by decide)).1
      apply hhS
      rw [eq_add_X_mul_pderiv_of_degreeOf_le_one hhdeg, hae0, hpd0]; ring
    have hd := congrArg (pderiv (none : Option NonTop4)) hrel
    rw [Derivation.leibniz, Derivation.leibniz, pderiv_eq_zero_of_notMem_vars (hnone_not_some _),
      pderiv_eq_zero_of_notMem_vars (hnone_not_some _)] at hd
    simp only [smul_eq_mul, mul_zero, zero_add] at hd
    have hw_none : αOpt * pderiv (none : Option NonTop4) βOpt =
        βOpt * pderiv (none : Option NonTop4) αOpt := by
      refine sub_eq_zero.mp ((mul_eq_zero.mp (?_ : h₁ * (αOpt * pderiv none βOpt -
        βOpt * pderiv none αOpt) = 0)).resolve_left h1_ne)
      linear_combination (pderiv none αOpt) * hrel - αOpt * hd
    -- Pull `none`-Wronskian back to `bSub`-Wronskian of `(α, β)` via `shiftS1Opt`
    have hpd_opt (f : MvPolynomial NonTop4 K) (hf : f.vars ⊆ s1Alive4) :
        pderiv (none : Option NonTop4) (rename shiftS1Opt f) =
          rename shiftS1Opt (pderiv bSub f) := by
      have hpre : ∀ u ∈ f.vars, shiftS1Opt u = none ↔ u = bSub :=
        fun u hu ↦ shiftS1Opt_none_iff u (hf hu)
      conv_lhs => rw [f.as_sum, map_sum, map_sum]
      conv_rhs => rw [f.as_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      rw [pderiv_monomial, rename_monomial, rename_monomial, pderiv_monomial]
      have hdv : (Finsupp.mapDomain shiftS1Opt d) none = d bSub := by
        rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single bSub]
        · simp [shiftS1Opt]
        · intro x hx hxb
          have hxm : x ∈ f.vars := (mem_vars_iff_mem_support x).mpr ⟨d, hd, hx⟩
          rw [Finsupp.single_apply, ite_eq_right_iff.mpr fun h' ↦ absurd ((hpre x hxm).mp h') hxb]
        · intro hb'; simp [Finsupp.notMem_support_iff.mp hb']
      rw [hdv]
      by_cases h0 : d bSub = 0
      · simp [h0]
      · congr 1
        refine congrArg monomial ?_
        have hadd : (d - Finsupp.single bSub 1) + Finsupp.single bSub 1 = d := by
          ext w; simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
          by_cases hw : bSub = w
          · subst hw; simp only [ite_true]; omega
          · simp [hw]
        have hmd : Finsupp.mapDomain shiftS1Opt d =
            Finsupp.mapDomain shiftS1Opt (d - Finsupp.single bSub 1) + Finsupp.single none 1 := by
          conv_lhs => rw [← hadd]
          rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
          simp [shiftS1Opt]
        rw [hmd, add_tsub_cancel_right]
    rw [hpd_opt β hβsub, hpd_opt α hαsub, ← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub] at hw_none
    have hvars_sub : (α * pderiv bSub β - β * pderiv bSub α).vars ⊆ s1Alive4 := by
      intro v hv
      have h1 := vars_sub_subset _ hv
      rcases Finset.mem_union.mp h1 with h2 | h2
      · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h3 | h3
        · exact hαsub h3
        · exact hβsub (vars_pderiv_subset bSub β h3)
      · rcases Finset.mem_union.mp (vars_mul _ _ h2) with h3 | h3
        · exact hβsub h3
        · exact hαsub (vars_pderiv_subset bSub α h3)
    have hinj : Set.InjOn shiftS1Opt (s1Alive4 : Set NonTop4) := by
      intro x hx y hy hxy
      have hx' : x ∈ s1Alive4 := hx
      have hy' : y ∈ s1Alive4 := hy
      revert x y hx' hy' hxy; decide
    have hw_b : α * pderiv bSub β = β * pderiv bSub α :=
      sub_eq_zero.mp (rename_eq_zero_of_injOn_vars hvars_sub hinj hw_none)
    have hαdegb : α.degreeOf bSub ≤ 1 :=
      (degreeOf_dvd_le hAS ⟨hS, by rw [hAeq, mul_comm]⟩ _).trans (hdeg_s1 bSub (by decide)).1
    have hβdegb : β.degreeOf bSub ≤ 1 := by
      by_cases hB0 : rename s1Collapse4 (topBSub P) = 0
      · have hβ0 : β = 0 := (mul_eq_zero.mp (hBeq ▸ hB0)).resolve_left hhS
        rw [hβ0, degreeOf_zero]; exact Nat.zero_le 1
      · exact (degreeOf_dvd_le hB0 ⟨hS, by rw [hBeq, mul_comm]⟩ _).trans (hdeg_s1 bSub (by decide)).2
    exact notMem_vars_of_coprime_wron_zero hα hcop hαdegb hβdegb hw_b
  -- Step 5: Drop `Option`, factor `hS = h₂ * Q₁ * Q₂`, and kill `w1Sub 1` via `degreeOf bSub ≤ 1`
  set αs := rename shiftS1GraphEquiv α
  set βs := rename shiftS1GraphEquiv β
  have hαs_eq : rename (some : NonTop4 → Option NonTop4) αs = αOpt := by
    rw [rename_rename]
    exact rename_eq_of_eq_on_vars fun v hv ↦
      shiftS1Graph_eq_opt v (hαsub hv) (fun he ↦ hb_not_αβ.1 (he ▸ hv))
  have hβs_eq : rename (some : NonTop4 → Option NonTop4) βs = βOpt := by
    rw [rename_rename]
    exact rename_eq_of_eq_on_vars fun v hv ↦
      shiftS1Graph_eq_opt v (hβsub hv) (fun he ↦ hb_not_αβ.2 (he ▸ hv))
  have hαs_ne : αs ≠ 0 :=
    (map_ne_zero_iff _ (rename_injective _ shiftS1GraphEquiv.injective)).mpr hα
  have hcop_s : ∀ q, q ∣ αs → q ∣ βs → IsUnit q := coprime_rename_of_equiv shiftS1GraphEquiv hcop
  have hαs_sub : αs.vars ⊆ ({bSub, w1Sub 1, w2Sub 1 2 (by decide)} : Finset NonTop4) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename shiftS1GraphEquiv α hv)
    exact shiftS1Graph_mem3 u (hαsub hu) (fun he ↦ hb_not_αβ.1 (he ▸ hu))
  have hβs_sub : βs.vars ⊆ ({bSub, w1Sub 1, w2Sub 1 2 (by decide)} : Finset NonTop4) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename shiftS1GraphEquiv β hv)
    exact shiftS1Graph_mem3 u (hβsub hu) (fun he ↦ hb_not_αβ.2 (he ▸ hu))
  set Q₁ := αs * X (w3Sub 1) + βs
  set Q₂ := αs * X (w3Sub 2) + βs
  have hdvd_Q (σ₂ : NonTop4) (hcv : ∀ y, s1Collapse4 y = σ₂ ↔ y = σ₂)
      (hcl : clearOneSlot (some : NonTop4 → Option NonTop4) σ₂ αOpt βOpt hS = 0) :
      (αs * X σ₂ + βs) ∣ hS := by
    unfold clearOneSlot at hcl
    rw [← hαs_eq, ← hβs_eq, ← map_mul, ← map_mul, ← map_sub] at hcl
    have hrel0 := (map_eq_zero_iff _ (rename_injective _ (Option.some_injective NonTop4))).mp hcl
    have hhdeg : hS.degreeOf σ₂ ≤ 1 :=
      (degreeOf_dvd_le hAS ⟨α, hAeq⟩ _).trans (hdeg_s1 σ₂ hcv).1
    exact dvd_of_linear_graph_rel hαs_ne hcop_s hhdeg (sub_eq_zero.mp hrel0)
  have hQ1_dvd : Q₁ ∣ hS := hdvd_Q (w3Sub 1) (by decide) hcl1
  have hQ2_dvd : Q₂ ∣ hS := hdvd_Q (w3Sub 2) (by decide) hcl2
  have hQ1_irr : Irreducible Q₁ := irreducible_linear_graph hαs_ne
    (fun hv ↦ absurd (hαs_sub hv) (by decide)) (fun hv ↦ absurd (hβs_sub hv) (by decide)) hcop_s
  have hQ2_irr : Irreducible Q₂ := irreducible_linear_graph hαs_ne
    (fun hv ↦ absurd (hαs_sub hv) (by decide)) (fun hv ↦ absurd (hβs_sub hv) (by decide)) hcop_s
  have hQ2_prime : Prime Q₂ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hQ2_irr
  have hQ1_not_y2 : w3Sub 2 ∉ Q₁.vars := by
    intro hv
    rcases Finset.mem_union.mp (vars_add_subset _ _ hv) with h1 | h1
    · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h2 | h2
      · exact absurd (hαs_sub h2) (by decide)
      · rw [vars_X] at h2; exact absurd (Finset.mem_singleton.mp h2) (by decide)
    · exact absurd (hβs_sub h1) (by decide)
  have hQ2_has_y2 : w3Sub 2 ∈ Q₂.vars := by
    by_contra hnot
    have hpd := pderiv_eq_zero_of_notMem_vars hnot
    rw [show Q₂ = αs * X (w3Sub 2) + βs from rfl, map_add, Derivation.leibniz, pderiv_X_self,
      pderiv_eq_zero_of_notMem_vars (fun hv ↦ absurd (hαs_sub hv) (by decide)),
      pderiv_eq_zero_of_notMem_vars (fun hv ↦ absurd (hβs_sub hv) (by decide))] at hpd
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at hpd
    exact hαs_ne hpd
  obtain ⟨q₁, hq₁⟩ := hQ1_dvd
  have hQ2_not_Q1 : ¬ Q₂ ∣ Q₁ := fun hd ↦ notMem_vars_of_dvd hQ1_irr.ne_zero hd hQ1_not_y2 hQ2_has_y2
  have hQ2_dvd_q1 : Q₂ ∣ q₁ :=
    (hQ2_prime.dvd_or_dvd (hq₁ ▸ hQ2_dvd)).resolve_left hQ2_not_Q1
  obtain ⟨h₂, hh₂⟩ := hQ2_dvd_q1
  have hhS_fac : hS = h₂ * Q₁ * Q₂ := by rw [hq₁, hh₂]; ring
  have hh₂_ne : h₂ ≠ 0 := by
    intro h0; apply hhS; rw [hhS_fac, h0, zero_mul, zero_mul]
  -- Count `degreeOf bSub` in `rename s1Collapse4 (topASub P) = h₂ * Q₁ * Q₂ * α`
  have hQ12_degb : Q₂.degreeOf bSub = Q₁.degreeOf bSub := by
    let sw : NonTop4 ≃ NonTop4 := Equiv.swap (w3Sub 1) (w3Sub 2)
    have hren : rename sw Q₁ = Q₂ := by
      have hfix (f : MvPolynomial NonTop4 K)
          (hf : f.vars ⊆ ({bSub, w1Sub 1, w2Sub 1 2 (by decide)} : Finset NonTop4)) :
          rename sw f = f := by
        have h1 : rename id f = f := by simp
        conv_rhs => rw [← h1]
        refine rename_eq_of_eq_on_vars fun v hv ↦ ?_
        have hvm := hf hv
        have hne1 : v ≠ w3Sub 1 := fun h' ↦ absurd (h' ▸ hvm) (by decide)
        have hne2 : v ≠ w3Sub 2 := fun h' ↦ absurd (h' ▸ hvm) (by decide)
        exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
      simp only [Q₁, Q₂, map_add, map_mul, rename_X, hfix αs hαs_sub, hfix βs hβs_sub]
      simp [sw]
    have hswb : sw bSub = bSub := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
    calc Q₂.degreeOf bSub = (rename sw Q₁).degreeOf (sw bSub) := by rw [hren, hswb]
      _ = Q₁.degreeOf bSub := degreeOf_rename_of_injective sw.injective bSub
  have hQ1_degb0 : Q₁.degreeOf bSub = 0 := by
    have hA_degb : (rename s1Collapse4 (topASub P)).degreeOf bSub ≤ 1 := (hdeg_s1 bSub (by decide)).1
    have hmul_deg : (h₂ * Q₁ * Q₂ * α).degreeOf bSub =
        h₂.degreeOf bSub + Q₁.degreeOf bSub + Q₂.degreeOf bSub + α.degreeOf bSub := by
      have h1 := mul_ne_zero hh₂_ne hQ1_irr.ne_zero
      have h2 := mul_ne_zero h1 hQ2_irr.ne_zero
      rw [degreeOf_mul_eq h2 hα, degreeOf_mul_eq h1 hQ2_irr.ne_zero,
        degreeOf_mul_eq hh₂_ne hQ1_irr.ne_zero]
    rw [hAeq, hhS_fac, hmul_deg, hQ12_degb] at hA_degb
    omega
  have hb_not_Q1 : bSub ∉ Q₁.vars := fun hv ↦ (mem_vars_iff_degreeOf_ne_zero.mp hv) hQ1_degb0
  have hb_not_αs : bSub ∉ αs.vars := by
    have hpd : pderiv (w3Sub 1) Q₁ = αs := by
      rw [show Q₁ = αs * X (w3Sub 1) + βs from rfl, map_add, Derivation.leibniz, pderiv_X_self,
        pderiv_eq_zero_of_notMem_vars (fun hv ↦ absurd (hαs_sub hv) (by decide)),
        pderiv_eq_zero_of_notMem_vars (fun hv ↦ absurd (hβs_sub hv) (by decide))]
      simp
    intro hv; exact hb_not_Q1 (vars_pderiv_subset (w3Sub 1) Q₁ (hpd ▸ hv))
  have hb_not_βs : bSub ∉ βs.vars := by
    intro hv
    have hβeq : βs = Q₁ - αs * X (w3Sub 1) := by dsimp only [Q₁]; ring
    rw [hβeq] at hv
    rcases Finset.mem_union.mp (vars_sub_subset _ hv) with h1 | h1
    · exact hb_not_Q1 h1
    · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h2 | h2
      · exact hb_not_αs h2
      · rw [vars_X] at h2; exact absurd (Finset.mem_singleton.mp h2) (by decide)
  have hu1_not_α : w1Sub 1 ∉ α.vars := fun hv ↦ hb_not_αs
    ((mem_vars_rename_of_injective shiftS1GraphEquiv.injective α (w1Sub 1)).mpr hv)
  have hu1_not_β : w1Sub 1 ∉ β.vars := fun hv ↦ hb_not_βs
    ((mem_vars_rename_of_injective shiftS1GraphEquiv.injective β (w1Sub 1)).mpr hv)
  have hα_sub2 : α.vars ⊆ ({w2Sub 1 2 (by decide), w3Sub 0} : Finset NonTop4) := fun v hv ↦
    s1Alive4_drop_b_u1 v (hαsub hv) (fun he ↦ hb_not_αβ.1 (he ▸ hv)) (fun he ↦ hu1_not_α (he ▸ hv))
  have hβ_sub2 : β.vars ⊆ ({w2Sub 1 2 (by decide), w3Sub 0} : Finset NonTop4) := fun v hv ↦
    s1Alive4_drop_b_u1 v (hβsub hv) (fun he ↦ hb_not_αβ.2 (he ▸ hv)) (fun he ↦ hu1_not_β (he ▸ hv))
  have hy0_h₂ : w3Sub 0 ∉ h₂.vars :=
    notMem_vars_of_dvd hhS ⟨Q₁ * Q₂, by rw [hhS_fac]; ring⟩ hy0_hS
  -- Step 6: Drop `Option` from `hΛ13_opt`
  let dropOpt : Option NonTop4 → NonTop4 := fun o ↦ o.getD bSub
  have hcomp_drop : dropOpt ∘ (some ∘ h13Collapse) = h13Collapse := rfl
  let map13 : NonTop4 → NonTop4 := fun v ↦
    if v = w2Sub 1 2 (by decide) then w1Sub 1 else w2Sub 1 3 (by decide)
  have hdrop_α : rename dropOpt α13Opt = rename map13 α := by
    rw [rename_rename]
    exact rename_eq_of_eq_on_vars fun v hv ↦ dropOpt_shiftH13 v (hα_sub2 hv)
  have hdrop_β : rename dropOpt β13Opt = rename map13 β := by
    rw [rename_rename]
    exact rename_eq_of_eq_on_vars fun v hv ↦ dropOpt_shiftH13 v (hβ_sub2 hv)
  have hΛ13_A : clearTwoSlots h13Collapse (w3Sub 0) (w3Sub 2)
      (rename map13 α) (rename map13 β) (topASub P) = 0 := by
    have h1 := congrArg (rename dropOpt) hΛ13_opt.1
    rwa [rename_clearTwoSlots, hcomp_drop, hdrop_α, hdrop_β, map_zero] at h1
  have hΛ13_B : clearTwoSlots h13Collapse (w3Sub 0) (w3Sub 2)
      (rename map13 α) (rename map13 β) (topBSub P) = 0 := by
    have h1 := congrArg (rename dropOpt) hΛ13_opt.2
    rwa [rename_clearTwoSlots, hcomp_drop, hdrop_α, hdrop_β, map_zero] at h1
  exact ⟨h₂, α, β, hh₂_ne, hα, hcop, hα_sub2, hβ_sub2, hw0_ne, hy0_h₂,
    by rw [hAeq, hhS_fac], by rw [hBeq, hhS_fac], hΛ13_A, hΛ13_B⟩

end LeafBetaLemma9

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
