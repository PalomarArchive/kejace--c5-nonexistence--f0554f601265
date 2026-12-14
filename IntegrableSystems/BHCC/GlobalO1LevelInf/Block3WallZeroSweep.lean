module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.Block3Wall

/-!
# Skip sweep with a non-injective upper initial part (`Block3WallZeroSweep`)

`eval_zero_of_triangular_sweep_skip1` (module `Block3NonvanishCore`) assumes that the collapse `φ`
is injective on the eleven initial vertices of `upper r`. Here that hypothesis is replaced by a
collapse `c : NonTop4 → NonTop4` of the local coordinates of `upper r` through which `φ` factors
(`hc_fac`) and which fixes the four weight-3 local vertices (`hc_fix`). The conclusion is then
`rename c F = 0` (vanishing on the collapse locus) instead of `F = 0`.

`exists_upper_AB_ne_zero_of_sweep3_collapse` is the corresponding nondegeneracy statement: if the
cleared `A` and `B` of `upper r` both vanish, then `W` at the skipped slot vanishes on the locus `c`.
The proofs are those of `Block3NonvanishCore`, with only the final lifting step changed.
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

section Block3WallZeroSweep

variable {K : Type*} [Field K]

/-- Skip sweep on a collapse: as `eval_zero_of_triangular_sweep_skip1`, with `φ` factoring through
a collapse `c` of `upper r` instead of being injective there. -/
theorem rename_eq_zero_of_triangular_sweep_skip1_collapse [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (φ : InitialVertex 4 → InitialVertex 4)
    (r k_skip : Fin 5) (hkr : k_skip ≠ r)
    (k : Fin 3 → Fin 5) (hk_inj : Function.Injective k)
    (hk_ne_r : ∀ i : Fin 3, k i ≠ r) (hk_ne_skip : ∀ i : Fin 3, k i ≠ k_skip)
    (v : Fin 3 → InitialVertex 4) (hv_inj : Function.Injective v)
    (c : NonTop4 → NonTop4)
    (hc_fac : ∀ (u u' : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4)
      (hw' : Cube.weight (Fin.insertNth r true u'.1) < 4),
      φ ⟨Fin.insertNth r true u.1, hw⟩ = φ ⟨Fin.insertNth r true u'.1, hw'⟩ → c u = c u')
    (hc_fix : ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth r true u.1) < 4 → c u = u)
    (hv_not_up : ∀ (i : Fin 3) (u : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4),
      φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ v i)
    (hv_tri : ∀ (i j : Fin 3), i < j → ∀ u : NonTop4, φ (lowerInitSub (k i) u) ≠ v j)
    (Gopen : MvPolynomial (InitialVertex 4) K)
    (a₀ : InitialData 4 K) (ha₀_G : eval a₀ Gopen ≠ 0)
    (ha₀_low : ∀ m : Fin 5, m ≠ r → m ≠ k_skip → eval (a₀ ∘ φ) (lowerA4 (polyFn P) m) ≠ 0)
    (hnc : ∀ i : Fin 3, ∃ t₁ t₂ : K,
      eval (update a₀ (v i) t₁ ∘ φ) (lowerB4 (polyFn P) (k i)) *
        eval (update a₀ (v i) t₂ ∘ φ) (lowerA4 (polyFn P) (k i)) ≠
      eval (update a₀ (v i) t₂ ∘ φ) (lowerB4 (polyFn P) (k i)) *
        eval (update a₀ (v i) t₁ ∘ φ) (lowerA4 (polyFn P) (k i)))
    (F : MvPolynomial NonTop4 K)
    (hF_indep : ∀ (g : NonTop4 → K) (c : K),
      eval (update g ⟨lagW3 (dIdx r k_skip), lagW3_ne_top4V _⟩ c) F = eval g F)
    (hvan : ∀ a : InitialData 4 K, eval a Gopen ≠ 0 →
      (∀ m : Fin 5, m ≠ r → m ≠ k_skip → eval (a ∘ φ) (lowerA4 (polyFn P) m) ≠ 0) →
      eval (collapseUpperProf P φ a r) F = 0) :
    rename c F = 0 := by
  classical
  set S_act : Finset (Fin 5) := (Finset.univ.erase r).erase k_skip
  -- Map `s : Fin 4` (weight-3 slots of `upper r`) to `Fin 3` for the 3 active slots:
  have hslot_bij (m : Fin 5) (hmr : m ≠ r) (hms : m ≠ k_skip) : ∃ i : Fin 3, k i = m := by
    have hcard : (Finset.image k Finset.univ).card = 3 := by
      rw [Finset.card_image_of_injective _ hk_inj, Finset.card_fin]
    have hsub : Finset.image k Finset.univ ⊆ S_act := by
      intro x hx; rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
      exact Finset.mem_erase.mpr ⟨hk_ne_skip i, Finset.mem_erase.mpr ⟨hk_ne_r i, Finset.mem_univ _⟩⟩
    have hcard_tgt : S_act.card = 3 := by
      dsimp only [S_act]
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hkr, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hmem : m ∈ Finset.image k Finset.univ := by
      rw [heq]; exact Finset.mem_erase.mpr ⟨hms, Finset.mem_erase.mpr ⟨hmr, Finset.mem_univ _⟩⟩
    rcases Finset.mem_image.mp hmem with ⟨i, -, rfl⟩; exact ⟨i, rfl⟩
  let slotOf (i : Fin 3) : Fin 4 := dIdx r (k i)
  have hslot_succ (i : Fin 3) : r.succAbove (slotOf i) = k i := succAbove_dIdx_eq (hk_ne_r i).symm
  have hslot_inj : Function.Injective slotOf := fun i j h ↦ hk_inj (by rw [← hslot_succ i, ← hslot_succ j, h])
  have hslot_ne_skip (i : Fin 3) : slotOf i ≠ dIdx r k_skip := by
    intro heq; apply hk_ne_skip i
    rw [← hslot_succ i, heq, succAbove_dIdx_eq hkr.symm]
  choose t₁ t₂ ht_nc using hnc
  let subConst (w₀ : InitialVertex 4) (c : K) : InitialVertex 4 → MvPolynomial (InitialVertex 4) K :=
    fun w ↦ if w = w₀ then C c else X w
  let P_nc (i : Fin 3) : MvPolynomial (InitialVertex 4) K :=
    aeval (subConst (v i) (t₁ i)) (rename φ (lowerB4 (polyFn P) (k i))) *
      aeval (subConst (v i) (t₂ i)) (rename φ (lowerA4 (polyFn P) (k i))) -
    aeval (subConst (v i) (t₂ i)) (rename φ (lowerB4 (polyFn P) (k i))) *
      aeval (subConst (v i) (t₁ i)) (rename φ (lowerA4 (polyFn P) (k i)))
  have hev_subConst (w₀ : InitialVertex 4) (c : K) (a : InitialData 4 K) (R : MvPolynomial (InitialVertex 4) K) :
      eval a (aeval (subConst w₀ c) R) = eval (update a w₀ c) R := by
    rw [eval_aeval_eq]; refine congrArg (fun g ↦ MvPolynomial.eval g R) (funext fun w ↦ ?_)
    dsimp only [subConst]; by_cases hw : w = w₀
    · subst hw; simp
    · simp [hw, update_of_ne hw]
  have hPnc_a₀ (i : Fin 3) : eval a₀ (P_nc i) ≠ 0 := by
    dsimp only [P_nc]
    rw [map_sub, map_mul, map_mul, hev_subConst, hev_subConst, hev_subConst, hev_subConst,
      eval_rename, eval_rename, eval_rename, eval_rename]
    exact sub_ne_zero.mpr (ht_nc i)
  let ProdOpen : MvPolynomial (InitialVertex 4) K :=
    Gopen * (∏ m ∈ S_act, rename φ (lowerA4 (polyFn P) m)) * (∏ i : Fin 3, P_nc i)
  have hProdOpen_ne : ProdOpen ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval a₀) h0
    dsimp only [ProdOpen] at hev
    rw [map_zero, map_mul, map_mul, map_prod, map_prod] at hev
    have h1 : (∏ m ∈ S_act, eval a₀ (rename φ (lowerA4 (polyFn P) m))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m hm ↦ by
        rw [eval_rename]; exact ha₀_low m (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1 (Finset.mem_erase.mp hm).1
    have h2 : (∏ i : Fin 3, eval a₀ (P_nc i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hPnc_a₀ i
    exact mul_ne_zero (mul_ne_zero ha₀_G h1) h2 hev
  have hall_z (z : Fin 3 → K) :
      aeval (fun u : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then
          X (φ ⟨Fin.insertNth r true u.1, hw⟩)
        else if hex : ∃ i : Fin 3, slotOf i = lagW3Idx u.1 then
          C (z hex.choose)
        else C 0) F = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hProdOpen_ne fun a ha ↦ ?_
    dsimp only [ProdOpen] at ha
    rw [map_mul, map_mul, map_prod, map_prod] at ha
    have ha_G : eval a Gopen ≠ 0 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).1
    have ha_low (m : Fin 5) (hmr : m ≠ r) (hms : m ≠ k_skip) : eval (a ∘ φ) (lowerA4 (polyFn P) m) ≠ 0 := by
      have hm := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).1).2) m
        (Finset.mem_erase.mpr ⟨hms, Finset.mem_erase.mpr ⟨hmr, Finset.mem_univ _⟩⟩)
      rwa [eval_rename] at hm
    have ha_nc (i : Fin 3) : eval a (P_nc i) ≠ 0 :=
      (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp ha).2) i (Finset.mem_univ i)
    let mkA (t : Fin 3 → K) : InitialData 4 K := fun w ↦
      if w = v 0 then t 0 else if w = v 1 then t 1 else if w = v 2 then t 2 else a w
    let subT : InitialVertex 4 → MvPolynomial (Fin 3) K := fun w ↦
      if w = v 0 then X 0 else if w = v 1 then X 1 else if w = v 2 then X 2 else C (a w)
    have hsubT_ev (t : Fin 3 → K) (R : MvPolynomial (InitialVertex 4) K) :
        eval t (aeval subT R) = eval (mkA t) R := by
      rw [eval_aeval_eq]; refine congrArg (fun g ↦ MvPolynomial.eval g R) (funext fun w ↦ ?_)
      dsimp only [subT, mkA]; split_ifs <;> simp
    have hmkA_self : mkA (fun i ↦ a (v i)) = a := by
      funext w; dsimp only [mkA]; split_ifs with h0 h1 h2
      · rw [h0]
      · rw [h1]
      · rw [h2]
      · rfl
    let A_m (i : Fin 3) : MvPolynomial (Fin 3) K := aeval subT (rename φ (lowerA4 (polyFn P) (k i)))
    let B_m (i : Fin 3) : MvPolynomial (Fin 3) K := aeval subT (rename φ (lowerB4 (polyFn P) (k i)))
    let M : MvPolynomial (Fin 3) K :=
      aeval subT Gopen * (∏ m ∈ S_act, aeval subT (rename φ (lowerA4 (polyFn P) m))) *
      (∏ i : Fin 3, aeval subT (P_nc i))
    have hM_ne : M ≠ 0 := by
      intro h0
      have hev := congrArg (MvPolynomial.eval (fun i ↦ a (v i))) h0
      dsimp only [M] at hev
      rw [map_zero, map_mul, map_mul, map_prod, map_prod] at hev
      simp_rw [hsubT_ev, hmkA_self, eval_rename] at hev
      have h1 : (∏ m ∈ S_act, eval (a ∘ φ) (lowerA4 (polyFn P) m)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun m hm ↦
          ha_low m (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1 (Finset.mem_erase.mp hm).1
      have h2 : (∏ i : Fin 3, eval a (P_nc i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ ha_nc i
      exact mul_ne_zero (mul_ne_zero ha_G h1) h2 hev
    have hAB_tri (i : Fin 3) (t t' : Fin 3 → K) (heq : ∀ j : Fin 3, j ≤ i → t j = t' j) :
        eval t (A_m i) = eval t' (A_m i) ∧ eval t (B_m i) = eval t' (B_m i) := by
      have hcomp : (mkA t ∘ φ ∘ lowerInitSub (k i)) = (mkA t' ∘ φ ∘ lowerInitSub (k i)) := by
        funext u; dsimp only [Function.comp_apply, mkA]
        set w := φ (lowerInitSub (k i) u)
        have hlt_ne (j : Fin 3) (hij : i < j) : w ≠ v j := hv_tri i j hij u
        by_cases h0 : w = v 0
        · rw [ite_eq_left h0, ite_eq_left h0]; exact heq 0 (Fin.zero_le i)
        · rw [ite_eq_right h0, ite_eq_right h0]
          by_cases h1 : w = v 1
          · rw [ite_eq_left h1, ite_eq_left h1]
            exact heq 1 (not_lt.mp fun hlt ↦ hlt_ne 1 hlt h1)
          · rw [ite_eq_right h1, ite_eq_right h1]
            by_cases h2 : w = v 2
            · rw [ite_eq_left h2, ite_eq_left h2]
              exact heq 2 (not_lt.mp fun hlt ↦ hlt_ne 2 hlt h2)
            · rw [ite_eq_right h2, ite_eq_right h2]
      constructor
      · dsimp only [A_m]; rw [hsubT_ev, hsubT_ev, eval_rename, eval_rename,
          lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename]
        exact congrArg (fun g ↦ MvPolynomial.eval g (topASub P)) hcomp
      · dsimp only [B_m]; rw [hsubT_ev, hsubT_ev, eval_rename, eval_rename,
          lowerB4_eq_rename_topBSub hMA, eval_rename, eval_rename]
        exact congrArg (fun g ↦ MvPolynomial.eval g (topBSub P)) hcomp
    let Fz : MvPolynomial (Fin 3) K :=
      aeval (fun u : NonTop4 ↦
        if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then
          C (a (φ ⟨Fin.insertNth r true u.1, hw⟩))
        else if hex : ∃ i : Fin 3, slotOf i = lagW3Idx u.1 then
          X hex.choose
        else C 0) F
    have hFz_ev (w : Fin 3 → K) :
        eval w Fz = eval (fun u : NonTop4 ↦
          if hw : Cube.weight (Fin.insertNth r true u.1) < 4 then
            a (φ ⟨Fin.insertNth r true u.1, hw⟩)
          else if hex : ∃ i : Fin 3, slotOf i = lagW3Idx u.1 then
            w hex.choose
          else 0) F := by
      dsimp only [Fz]; rw [eval_aeval_eq]
      refine congrArg (fun g ↦ MvPolynomial.eval g F) (funext fun u ↦ ?_)
      split_ifs <;> simp
    have hFz_van_t (t : Fin 3 → K) (htM : eval t M ≠ 0) :
        eval (fun i : Fin 3 ↦ -eval t (B_m i) / eval t (A_m i)) Fz = 0 := by
      dsimp only [M] at htM
      rw [map_mul, map_mul, map_prod, map_prod] at htM
      have hG_mk : eval (mkA t) Gopen ≠ 0 := by
        have h1 := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp htM).1).1
        rwa [hsubT_ev] at h1
      have hlow_mk (m : Fin 5) (hmr : m ≠ r) (hms : m ≠ k_skip) : eval (mkA t ∘ φ) (lowerA4 (polyFn P) m) ≠ 0 := by
        have h1 := (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp htM).1).2) m
          (Finset.mem_erase.mpr ⟨hms, Finset.mem_erase.mpr ⟨hmr, Finset.mem_univ _⟩⟩)
        rwa [hsubT_ev, eval_rename] at h1
      have hvan_mk := hvan (mkA t) hG_mk hlow_mk
      rw [hFz_ev, ← hF_indep _ (collapseUpperProf P φ (mkA t) r ⟨lagW3 (dIdx r k_skip), lagW3_ne_top4V _⟩)]
      refine (congrArg (fun g ↦ MvPolynomial.eval g F) ?_).trans hvan_mk
      funext u
      by_cases hu : u = ⟨lagW3 (dIdx r k_skip), lagW3_ne_top4V _⟩
      · subst hu; rw [update_self]
      · rw [update_of_ne hu]; dsimp only [collapseUpperProf]
        split_ifs with hw hex
        · dsimp only [mkA]
          rw [ite_eq_right (hv_not_up 0 u hw), ite_eq_right (hv_not_up 1 u hw), ite_eq_right (hv_not_up 2 u hw)]
        · have hw3 : Cube.weight u.1 = 3 := by
            have h1 := weight_insertNth_true' r u.1
            have hle := Cube.CountingCompletion.weight_le u.1
            have hne4 : Cube.weight u.1 ≠ 4 := fun h4 ↦ u.2 ((weight_eq_four_iff u.1).mp h4)
            omega
          have hmiss := missCoord_insertNth_true_wt3' r u.1 hw3
          have hkm : missCoord (Fin.insertNth r true u.1) = k hex.choose :=
            hmiss.trans ((congrArg r.succAbove hex.choose_spec.symm).trans (hslot_succ hex.choose))
          dsimp only [A_m, B_m]; rw [hsubT_ev, hsubT_ev, eval_rename, eval_rename, hkm]
        · exfalso
          have hw3 : Cube.weight u.1 = 3 := by
            have h1 := weight_insertNth_true' r u.1
            have hle := Cube.CountingCompletion.weight_le u.1
            have hne4 : Cube.weight u.1 ≠ 4 := fun h4 ↦ u.2 ((weight_eq_four_iff u.1).mp h4)
            omega
          have hmiss := missCoord_insertNth_true_wt3' r u.1 hw3
          have hmr : r.succAbove (lagW3Idx u.1) ≠ r := Fin.succAbove_ne r _
          have hms : r.succAbove (lagW3Idx u.1) ≠ k_skip := by
            intro heq
            have hsr : r.succAbove (dIdx r k_skip) = k_skip := succAbove_dIdx_eq hkr.symm
            have hidx := Fin.succAbove_right_injective (heq.trans hsr.symm)
            exact hu (Subtype.ext (by rw [← lagW3_lagW3Idx' u.1 hw3, hidx]))
          obtain ⟨i, hi⟩ := hslot_bij _ hmr hms
          exact hex ⟨i, Fin.succAbove_right_injective ((hslot_succ i).trans hi)⟩
    let mkPoly (i : Fin 3) (t : Fin 3 → K) (R : MvPolynomial (Fin 3) K) : Polynomial K :=
      aeval (fun j : Fin 3 ↦ if j = i then Polynomial.X else Polynomial.C (t j)) R
    have hmkPoly_ev (i : Fin 3) (t : Fin 3 → K) (R : MvPolynomial (Fin 3) K) (x : K) :
        (mkPoly i t R).eval x = eval (update t i x) R := by
      dsimp only [mkPoly]
      have h1 : (aeval (fun j : Fin 3 ↦ if j = i then Polynomial.X else Polynomial.C (t j)) R).eval x =
          eval (fun j ↦ (if j = i then Polynomial.X else Polynomial.C (t j)).eval x) R := by
        induction R using MvPolynomial.induction_on with
        | C c => simp
        | add p q ihp ihq => simp [ihp, ihq]
        | mul_X p s ih => simp only [map_mul, aeval_X, Polynomial.eval_mul, eval_X, ih]
      rw [h1]; refine congrArg (fun g ↦ MvPolynomial.eval g R) (funext fun j ↦ ?_)
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj, update_of_ne hj]
    have hnc_at (i : Fin 3) (t : Fin 3 → K) (hP : eval t (aeval subT (P_nc i)) ≠ 0) :
        ∃ x₁ x₂ : K, (mkPoly i t (B_m i)).eval x₁ * (mkPoly i t (A_m i)).eval x₂ ≠
          (mkPoly i t (B_m i)).eval x₂ * (mkPoly i t (A_m i)).eval x₁ := by
      refine ⟨t₁ i, t₂ i, ?_⟩
      rw [hmkPoly_ev, hmkPoly_ev, hmkPoly_ev, hmkPoly_ev]
      rw [hsubT_ev] at hP
      dsimp only [P_nc] at hP
      rw [map_sub, map_mul, map_mul, hev_subConst, hev_subConst, hev_subConst, hev_subConst,
        eval_rename, eval_rename, eval_rename, eval_rename] at hP
      have hupd (x : K) : mkA (update t i x) = update (mkA t) (v i) x := by
        funext w; dsimp only [mkA]
        by_cases hw : w = v i
        · subst hw; rw [update_self]
          match i with
          | 0 => simp
          | 1 => simp [show v 1 ≠ v 0 from fun h ↦ absurd (hv_inj h) (by decide)]
          | 2 => simp [show v 2 ≠ v 0 from fun h ↦ absurd (hv_inj h) (by decide),
                       show v 2 ≠ v 1 from fun h ↦ absurd (hv_inj h) (by decide)]
        · rw [update_of_ne hw]; split_ifs with h0 h1 h2
          · rw [update_of_ne (fun heq ↦ hw (h0.trans (congrArg v heq)))]
          · rw [update_of_ne (fun heq ↦ hw (h1.trans (congrArg v heq)))]
          · rw [update_of_ne (fun heq ↦ hw (h2.trans (congrArg v heq)))]
          · rfl
      dsimp only [A_m, B_m]; simp_rw [hsubT_ev, eval_rename, hupd]; exact sub_ne_zero.mp hP
    have hstep_inf (i : Fin 3) (t : Fin 3 → K) (htM : eval t M ≠ 0) :
        ({z : K | ∃ x : K, eval (update t i x) M ≠ 0 ∧
          -eval (update t i x) (B_m i) / eval (update t i x) (A_m i) = z}).Infinite := by
      have hMt : mkPoly i t M ≠ 0 := fun h0 ↦ htM (by
        have := congrArg (Polynomial.eval (t i)) h0
        rwa [Polynomial.eval_zero, hmkPoly_ev, update_eq_self] at this)
      have hAi_ne : eval t (A_m i) ≠ 0 := by
        dsimp only [M] at htM; rw [map_mul, map_mul, map_prod, map_prod] at htM
        exact (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp htM).1).2) (k i)
          (Finset.mem_erase.mpr ⟨hk_ne_skip i, Finset.mem_erase.mpr ⟨hk_ne_r i, Finset.mem_univ _⟩⟩)
      have hAit : mkPoly i t (A_m i) ≠ 0 := fun h0 ↦ hAi_ne (by
        have := congrArg (Polynomial.eval (t i)) h0
        rwa [Polynomial.eval_zero, hmkPoly_ev, update_eq_self] at this)
      have hPnc_t : eval t (aeval subT (P_nc i)) ≠ 0 := by
        dsimp only [M] at htM; rw [map_mul, map_mul, map_prod, map_prod] at htM
        exact (Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp htM).2) i (Finset.mem_univ i)
      refine (rat_image_infinite hAit hMt (hnc_at i t hPnc_t)).mono fun z hz ↦ ?_
      rcases hz with ⟨x, _, hMx, hzx⟩
      rw [hmkPoly_ev] at hMx; rw [hmkPoly_ev, hmkPoly_ev] at hzx
      exact ⟨x, hMx, hzx⟩
    have hFz0 : Fz = 0 := by
      have h2 (t : Fin 3 → K) (htM : eval t M ≠ 0) (y2 : K) :
          eval ![ -eval t (B_m 0) / eval t (A_m 0), -eval t (B_m 1) / eval t (A_m 1), y2 ] Fz = 0 := by
        let w : Fin 3 → K := ![ -eval t (B_m 0) / eval t (A_m 0), -eval t (B_m 1) / eval t (A_m 1), 0 ]
        have hp0 : mkPoly 2 w Fz = 0 := by
          refine poly_eq_zero_of_eval_zero_on_infinite (hstep_inf 2 t htM) fun z2 hz2 ↦ ?_
          rcases hz2 with ⟨x, hMx, rfl⟩
          rw [hmkPoly_ev]
          have hv := hFz_van_t (update t 2 x) hMx
          refine (congrArg (fun g ↦ MvPolynomial.eval g Fz) ?_).trans hv
          funext j; match j with
          | 0 => have ht := hAB_tri 0 (update t 2 x) t (fun m hm ↦ update_of_ne (by omega) _ _); simp [w, ht.1, ht.2]
          | 1 => have ht := hAB_tri 1 (update t 2 x) t (fun m hm ↦ update_of_ne (by omega) _ _); simp [w, ht.1, ht.2]
          | 2 => simp [w]
        have hev := congrArg (Polynomial.eval y2) hp0
        rw [Polynomial.eval_zero, hmkPoly_ev] at hev
        refine (congrArg (fun g ↦ MvPolynomial.eval g Fz) ?_).trans hev
        funext j; match j with | 0 => simp [w] | 1 => simp [w] | 2 => simp [w]
      have h1 (t : Fin 3 → K) (htM : eval t M ≠ 0) (y1 y2 : K) :
          eval ![ -eval t (B_m 0) / eval t (A_m 0), y1, y2 ] Fz = 0 := by
        let w : Fin 3 → K := ![ -eval t (B_m 0) / eval t (A_m 0), 0, y2 ]
        have hp0 : mkPoly 1 w Fz = 0 := by
          refine poly_eq_zero_of_eval_zero_on_infinite (hstep_inf 1 t htM) fun z1 hz1 ↦ ?_
          rcases hz1 with ⟨x, hMx, rfl⟩
          rw [hmkPoly_ev]
          have hv := h2 (update t 1 x) hMx y2
          refine (congrArg (fun g ↦ MvPolynomial.eval g Fz) ?_).trans hv
          funext j; match j with
          | 0 => have ht := hAB_tri 0 (update t 1 x) t (fun m hm ↦ update_of_ne (by omega) _ _); simp [w, ht.1, ht.2]
          | 1 => simp [w]
          | 2 => simp [w]
        have hev := congrArg (Polynomial.eval y1) hp0
        rw [Polynomial.eval_zero, hmkPoly_ev] at hev
        refine (congrArg (fun g ↦ MvPolynomial.eval g Fz) ?_).trans hev
        funext j; match j with | 0 => simp [w] | 1 => simp [w] | 2 => simp [w]
      obtain ⟨t₀, ht₀M⟩ := CubeType.exists_eval_ne_zero_iff.mpr hM_ne
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (one_ne_zero : (1 : MvPolynomial (Fin 3) K) ≠ 0) fun y _ ↦ ?_
      let w : Fin 3 → K := ![ 0, y 1, y 2 ]
      have hp0 : mkPoly 0 w Fz = 0 := by
        refine poly_eq_zero_of_eval_zero_on_infinite (hstep_inf 0 t₀ ht₀M) fun z0 hz0 ↦ ?_
        rcases hz0 with ⟨x, hMx, rfl⟩
        rw [hmkPoly_ev]
        have hv := h1 (update t₀ 0 x) hMx (y 1) (y 2)
        refine (congrArg (fun g ↦ MvPolynomial.eval g Fz) ?_).trans hv
        funext j; match j with | 0 => simp [w] | 1 => simp [w] | 2 => simp [w]
      have hev := congrArg (Polynomial.eval (y 0)) hp0
      rw [Polynomial.eval_zero, hmkPoly_ev] at hev
      refine (congrArg (fun g ↦ MvPolynomial.eval g Fz) ?_).trans hev
      funext j; match j with | 0 => simp [w] | 1 => simp [w] | 2 => simp [w]
    have hev := congrArg (MvPolynomial.eval z) hFz0
    rw [map_zero, hFz_ev] at hev
    rw [eval_aeval_eq]
    refine (congrArg (fun g ↦ MvPolynomial.eval g F) ?_).trans hev
    funext u; split_ifs with hw hex <;> simp
  -- Step 3: lift any `g ∘ c`.
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (one_ne_zero : (1 : MvPolynomial NonTop4 K) ≠ 0) fun g _ ↦ ?_
  rw [eval_rename]
  let S := {u : NonTop4 // Cube.weight (Fin.insertNth r true u.1) < 4}
  let emb : S → InitialVertex 4 := fun u ↦ φ ⟨Fin.insertNth r true u.1.1, u.2⟩
  let a : InitialData 4 K := fun w ↦ if hex : ∃ u : S, emb u = w then g (c hex.choose.1) else 0
  let z : Fin 3 → K := fun i ↦ g ⟨lagW3 (slotOf i), lagW3_ne_top4V _⟩
  have hev := congrArg (MvPolynomial.eval a) (hall_z z)
  rw [map_zero, eval_aeval_eq] at hev
  rw [← hF_indep (g ∘ c) 0]
  refine (congrArg (fun f' ↦ MvPolynomial.eval f' F) ?_).trans hev
  funext u
  by_cases hu : u = ⟨lagW3 (dIdx r k_skip), lagW3_ne_top4V _⟩
  · subst hu; rw [update_self]
    have hnotlt : ¬ Cube.weight (Fin.insertNth r true (lagW3 (dIdx r k_skip))) < 4 := by
      have := weight_insertNth_true' r (lagW3 (dIdx r k_skip)); have := weight_lagW3 (dIdx r k_skip); omega
    have hno : ¬ ∃ i : Fin 3, slotOf i = lagW3Idx (lagW3 (dIdx r k_skip)) := by
      rintro ⟨i, hi⟩
      rw [lagW3Idx_lagW3_eq] at hi
      exact hslot_ne_skip i hi
    simp [hnotlt, hno]
  · rw [update_of_ne hu]; split_ifs with hw hex
    · rw [eval_X]
      have hex' : ∃ u' : S, emb u' = emb ⟨u, hw⟩ := ⟨⟨u, hw⟩, rfl⟩
      change g (c u) = a (emb ⟨u, hw⟩)
      simp only [a, hex', ↓reduceDIte]
      exact congrArg g (hc_fac _ _ _ _ hex'.choose_spec).symm
    · rw [eval_C]; dsimp only [z, Function.comp_apply]
      rw [hc_fix u hw]
      have hw3 : Cube.weight u.1 = 3 := by
        have h1 := weight_insertNth_true' r u.1
        have hle := Cube.CountingCompletion.weight_le u.1
        have hne4 : Cube.weight u.1 ≠ 4 := fun h4 ↦ u.2 ((weight_eq_four_iff u.1).mp h4)
        omega
      have hu_eq : u = ⟨lagW3 (slotOf hex.choose), lagW3_ne_top4V _⟩ :=
        Subtype.ext (by dsimp only; rw [hex.choose_spec, lagW3_lagW3Idx' u.1 hw3])
      exact congrArg g hu_eq
    · exfalso
      have hw3 : Cube.weight u.1 = 3 := by
        have h1 := weight_insertNth_true' r u.1
        have hle := Cube.CountingCompletion.weight_le u.1
        have hne4 : Cube.weight u.1 ≠ 4 := fun h4 ↦ u.2 ((weight_eq_four_iff u.1).mp h4)
        omega
      have hmr : r.succAbove (lagW3Idx u.1) ≠ r := Fin.succAbove_ne r _
      have hms : r.succAbove (lagW3Idx u.1) ≠ k_skip := by
        intro heq
        have hsr : r.succAbove (dIdx r k_skip) = k_skip := succAbove_dIdx_eq hkr.symm
        have hidx := Fin.succAbove_right_injective (heq.trans hsr.symm)
        exact hu (Subtype.ext (by rw [← lagW3_lagW3Idx' u.1 hw3, hidx]))
      obtain ⟨i, hi⟩ := hslot_bij _ hmr hms
      exact hex ⟨i, Fin.succAbove_right_injective ((hslot_succ i).trans hi)⟩

/-- Nondegeneracy of `upper r` on a collapse: if `W` at the skipped slot does not vanish on the
locus `c`, then the cleared `A` or `B` of `upper r` is nonzero. -/
theorem exists_upper_AB_ne_zero_of_sweep3_collapse [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P) (φ : InitialVertex 4 → InitialVertex 4)
    (r k_skip : Fin 5) (hkr : k_skip ≠ r)
    (k : Fin 3 → Fin 5) (hk_inj : Function.Injective k)
    (hk_ne_r : ∀ i : Fin 3, k i ≠ r) (hk_ne_skip : ∀ i : Fin 3, k i ≠ k_skip)
    (v : Fin 3 → InitialVertex 4) (hv_inj : Function.Injective v)
    (c : NonTop4 → NonTop4)
    (hc_fac : ∀ (u u' : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4)
      (hw' : Cube.weight (Fin.insertNth r true u'.1) < 4),
      φ ⟨Fin.insertNth r true u.1, hw⟩ = φ ⟨Fin.insertNth r true u'.1, hw'⟩ → c u = c u')
    (hc_fix : ∀ u : NonTop4, ¬ Cube.weight (Fin.insertNth r true u.1) < 4 → c u = u)
    (hv_not_up : ∀ (i : Fin 3) (u : NonTop4) (hw : Cube.weight (Fin.insertNth r true u.1) < 4),
      φ ⟨Fin.insertNth r true u.1, hw⟩ ≠ v i)
    (hv_tri : ∀ (i j : Fin 3), i < j → ∀ u : NonTop4, φ (lowerInitSub (k i) u) ≠ v j)
    (a₀ : InitialData 4 K) (ha₀_low : ∀ m : Fin 5, eval (a₀ ∘ φ) (lowerA4 (polyFn P) m) ≠ 0)
    (hnc : ∀ i : Fin 3, ∃ t₁ t₂ : K,
      eval (update a₀ (v i) t₁ ∘ φ) (lowerB4 (polyFn P) (k i)) *
        eval (update a₀ (v i) t₂ ∘ φ) (lowerA4 (polyFn P) (k i)) ≠
      eval (update a₀ (v i) t₂ ∘ φ) (lowerB4 (polyFn P) (k i)) *
        eval (update a₀ (v i) t₁ ∘ φ) (lowerA4 (polyFn P) (k i)))
    (hNV : rename c (wronskianSub P ⟨lagW3 (dIdx r k_skip), lagW3_ne_top4V _⟩) ≠ 0) :
    clearedCollapseUpper P φ r (topASub P) ≠ 0 ∨ clearedCollapseUpper P φ r (topBSub P) ≠ 0 := by
  by_contra hboth; push_neg at hboth
  have hAdeg : ∀ u : NonTop4, (topASub P).degreeOf u ≤ 1 := fun u ↦
    degreeOf_restrictNonTop_le (fun w ↦ (degreeOf_pderiv_le' top4V w P).trans (h.multiAffine w)) u
  have hBdeg : ∀ u : NonTop4, (topBSub P).degreeOf u ≤ 1 := fun u ↦
    degreeOf_restrictNonTop_le h.multiAffine u
  refine hNV (rename_eq_zero_of_triangular_sweep_skip1_collapse h.multiAffine φ r k_skip hkr k hk_inj
      hk_ne_r hk_ne_skip v hv_inj c hc_fac hc_fix hv_not_up hv_tri (rename φ (lowerA4 (polyFn P) k_skip)) a₀
      (by rw [eval_rename]; exact ha₀_low k_skip) (fun m _ _ ↦ ha₀_low m) hnc
      (wronskianSub P ⟨lagW3 (dIdx r k_skip), lagW3_ne_top4V _⟩)
      (eval_update_wronskianSub_self h.multiAffine _) fun a ha_skip hlow_a ↦ ?_)
  have hlow_all (m : Fin 5) (hmr : m ≠ r) : eval (a ∘ φ) (lowerA4 (polyFn P) m) ≠ 0 := by
    by_cases hms : m = k_skip
    · subst hms; rwa [eval_rename] at ha_skip
    · exact hlow_a m hmr hms
  have hprod_ne : (∏ m ∈ Finset.univ.erase r, eval (a ∘ φ) (lowerA4 (polyFn P) m)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun m hm ↦ hlow_all m (Finset.mem_erase.mp hm).1
  have hA0 : eval (collapseUpperProf P φ a r) (topASub P) = 0 := by
    have h1 := congrArg (MvPolynomial.eval a) hboth.1
    rw [map_zero, eval_clearedCollapseUpper_erase φ r _ hAdeg a hlow_all] at h1
    exact (mul_eq_zero.mp h1).resolve_left hprod_ne
  have hB0 : eval (collapseUpperProf P φ a r) (topBSub P) = 0 := by
    have h1 := congrArg (MvPolynomial.eval a) hboth.2
    rw [map_zero, eval_clearedCollapseUpper_erase φ r _ hBdeg a hlow_all] at h1
    exact (mul_eq_zero.mp h1).resolve_left hprod_ne
  exact eval_wronskianSub_eq_zero_of_common_root h.multiAffine
    ⟨lagW3 (dIdx r k_skip), lagW3_ne_top4V _⟩ (collapseUpperProf P φ a r)
    (collapseUpperProf P φ a r ⟨lagW3 (dIdx r k_skip), lagW3_ne_top4V _⟩)
    (by rwa [update_eq_self]) (by rwa [update_eq_self])

end Block3WallZeroSweep

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
