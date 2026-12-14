module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.LeafBetaH2ClassAconstBranchIDeadPart3

/-!
# Branch `(I-dead)`, Part 4: Coprime bit-zero-false branch elimination

Sequential dependency part of `LeafBetaH2ClassAconstBranchIDead`.
Shared implementation helpers live in `LeafBetaH2ClassAconstBranchIDeadInternal`.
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

section BranchIDead

variable {K : Type*} [Field K]

namespace LeafBetaH2ClassAconstBranchIDeadInternal

local instance : Nonempty NonTop4 := ⟨bSub⟩

set_option maxHeartbeats 1600000 in
/-- **Sub-branch 4a-2c (`B = X y₁ * g * (b₀₁ * X y₀ + b₁)` with `b₁, b₀₁` coprime on `bit 0 = false, ≠ y₀`):**
forces `IsBranchII' P`! -/
theorem branchII'_of_y1_dvd_B_and_bit0_false_coprime [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : AllDegCandidate P)
    (hBy1 : evalZeroVar (w3Sub 1) (topBSub P) = 0)
    (hA0_ne : evalZeroVar (w3Sub 0) (topASub P) ≠ 0)
    (hB0_ne : evalZeroVar (w3Sub 0) (topBSub P) ≠ 0)
    (hA01 : evalZeroVar (w3Sub 0) (evalZeroVar (w3Sub 1) (topASub P)) = 0)
    {g b₁ b₀₁ : MvPolynomial NonTop4 K}
    (hB_fac : topBSub P = X (w3Sub 1) * g * (b₀₁ * X (w3Sub 0) + b₁))
    (hg_ne : g ≠ 0) (hb₁_ne : b₁ ≠ 0) (hb₀₁_ne : b₀₁ ≠ 0)
    (hg_no0 : w3Sub 0 ∉ g.vars) (hg_no1 : w3Sub 1 ∉ g.vars)
    (hb_bit0 : ∀ w ∈ b₁.vars ∪ b₀₁.vars, w.1 0 = false ∧ w ≠ w3Sub 0)
    (hb_cop : ∀ q, q ∣ b₁ → q ∣ b₀₁ → IsUnit q) :
    IsBranchII' P := by
  classical
  have hMA := h.multiAffine
  have hAdeg := degreeOf_topASub_le_one hMA
  have hBdeg := degreeOf_topBSub_le_one hMA
  have hBne := topBSub_ne_zero' h
  set A₁ := pderiv (w3Sub 1) (evalZeroVar (w3Sub 0) (topASub P))
  have hA0_eq : evalZeroVar (w3Sub 0) (topASub P) = X (w3Sub 1) * A₁ := by
    have h1 := eq_X_mul_pderiv_add_evalZeroVar ((degreeOf_evalZeroVar_le' (w3Sub 0) (w3Sub 1) _).trans (hAdeg (w3Sub 1)))
    rwa [evalZeroVar_comm' (w3Sub 1) (w3Sub 0), hA01, add_zero] at h1
  have hA₁_ne : A₁ ≠ 0 := right_ne_zero_of_mul (hA0_eq ▸ hA0_ne)
  have hA₁_deg : ∀ v, A₁.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_dvd_le hA0_ne ⟨X (w3Sub 1), by rw [hA0_eq, mul_comm]⟩ v).trans
      ((degreeOf_evalZeroVar_le' (w3Sub 0) v _).trans (hAdeg v))
  have hA₁_no1 : w3Sub 1 ∉ A₁.vars :=
    notMem_vars_pderiv_of_degreeOf_le_one ((degreeOf_evalZeroVar_le' (w3Sub 0) (w3Sub 1) _).trans (hAdeg (w3Sub 1)))
  have hA₁_no0 : w3Sub 0 ∉ A₁.vars := fun hm ↦
    notMem_vars_evalZeroVar (w3Sub 0) (topASub P) (vars_pderiv_subset (w3Sub 1) _ hm)
  set B₁ := g * b₁
  have hb₁_no0 : w3Sub 0 ∉ b₁.vars := fun hm ↦ (hb_bit0 _ (Finset.mem_union_left _ hm)).2 rfl
  have hb₀₁_no0 : w3Sub 0 ∉ b₀₁.vars := fun hm ↦ (hb_bit0 _ (Finset.mem_union_right _ hm)).2 rfl
  have hb₁_no1 : w3Sub 1 ∉ b₁.vars := fun hm ↦ by
    have h1 := (hb_bit0 _ (Finset.mem_union_left _ hm)).1
    rw [show (w3Sub 1).1 0 = true by decide] at h1; exact (fun h ↦ Bool.noConfusion h) h1
  have hB0_eq : evalZeroVar (w3Sub 0) (topBSub P) = X (w3Sub 1) * B₁ := by
    rw [hB_fac, map_mul, map_mul, map_add, map_mul,
      evalZeroVar_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 0), evalZeroVar_X_self,
      mul_zero, zero_add,
      evalZeroVar_eq_self_of_notMem_vars hg_no0, evalZeroVar_eq_self_of_notMem_vars hb₁_no0]
    ring
  have hB₁_ne : B₁ ≠ 0 := mul_ne_zero hg_ne hb₁_ne
  have hB₁_deg : ∀ v, B₁.degreeOf v ≤ 1 := fun v ↦
    (degreeOf_dvd_le hB0_ne ⟨X (w3Sub 1), by rw [hB0_eq, mul_comm]⟩ v).trans
      ((degreeOf_evalZeroVar_le' (w3Sub 0) v _).trans (hBdeg v))
  have hB₁_no1 : w3Sub 1 ∉ B₁.vars := fun hm ↦
    (Finset.mem_union.mp (vars_mul g b₁ hm)).elim hg_no1 hb₁_no1
  have hB₁_no0 : w3Sub 0 ∉ B₁.vars := fun hm ↦
    (Finset.mem_union.mp (vars_mul g b₁ hm)).elim hg_no0 hb₁_no0
  set H := b₀₁ * X (w3Sub 0) + b₁
  have hH_dvd : H ∣ topBSub P := ⟨X (w3Sub 1) * g, by rw [hB_fac, mul_comm]⟩
  have hH_deg : ∀ v, H.degreeOf v ≤ 1 := fun v ↦ (degreeOf_dvd_le hBne hH_dvd v).trans (hBdeg v)
  have hH_irr : Irreducible H :=
    irreducible_linear_graph hb₀₁_ne hb₀₁_no0 hb₁_no0 (fun q h0 h1 ↦ hb_cop q h1 h0)
  have hH_bit0 : ∀ v ∈ H.vars, v.1 0 = false := fun v hv ↦ by
    rcases Finset.mem_union.mp (vars_add_subset _ _ hv) with h1 | h2
    · rcases Finset.mem_union.mp (vars_mul _ _ h1) with h1a | h1b
      · exact (hb_bit0 v (Finset.mem_union_right _ h1a)).1
      · rw [vars_X, Finset.mem_singleton] at h1b; rw [h1b]; decide
    · exact (hb_bit0 v (Finset.mem_union_left _ h2)).1
  have hy0_H : w3Sub 0 ∈ H.vars := by
    have hpd : pderiv (w3Sub 0) H = b₀₁ := by
      rw [show H = b₀₁ * X (w3Sub 0) + b₁ from rfl, map_add, Derivation.leibniz,
        pderiv_X_self, pderiv_eq_zero_of_notMem_vars hb₀₁_no0, pderiv_eq_zero_of_notMem_vars hb₁_no0]
      simp
    by_contra hnot; exact hb₀₁_ne (by rw [← hpd, pderiv_eq_zero_of_notMem_vars hnot])
  let g0 := Function.invFun (lowerInitSub 0)
  have hg0 : g0 ∘ lowerInitSub 0 = id := funext (Function.leftInverse_invFun (lowerInitSub_injective 0))
  -- Reusable helper: properties of `ψ_m := g0 ∘ lowerInitSub m` and `φ_m := g0 ∘ uEmbSub m` for `m ∈ {2, 3, 4}`.
  have hpsi_bit (m : Fin 5) (hm : m = 2 ∨ m = 3 ∨ m = 4) (w : NonTop4) (hw0 : w.1 0 = false) :
      lowerInitSub 0 (g0 (lowerInitSub m w)) = lowerInitSub m w ∧
      (g0 (lowerInitSub m w)).1 (dIdx5 0 m (by rcases hm with rfl | rfl | rfl <;> decide)) = false := by
    have hex : ∃ u : NonTop4, lowerInitSub 0 u = lowerInitSub m w := by
      rcases hm with rfl | rfl | rfl <;> revert w hw0 <;> decide
    obtain ⟨u, hu⟩ := hex
    have hgu : g0 (lowerInitSub m w) = u := by
      rw [← hu]; exact Function.leftInverse_invFun (lowerInitSub_injective 0) u
    rw [hgu]
    refine ⟨hu, ?_⟩
    have hm0 : m ≠ 0 := by rcases hm with rfl | rfl | rfl <;> decide
    have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 m) hu
    rw [lowerInitSub_bit 0 m hm0 u, lowerInitSub_bit_self m w] at hb; exact hb
  have hphi_bit (m : Fin 5) (hm : m = 2 ∨ m = 3 ∨ m = 4) (w : NonTop4) (hw0 : w.1 0 = false) (hwy : w ≠ w3Sub 0) :
      lowerInitSub 0 (g0 (uEmbSub m w)) = uEmbSub m w ∧
      (g0 (uEmbSub m w)).1 (dIdx5 0 m (by rcases hm with rfl | rfl | rfl <;> decide)) = true := by
    have hm0 : m ≠ 0 := by rcases hm with rfl | rfl | rfl <;> decide
    have hex : ∃ u : NonTop4, lowerInitSub 0 u = uEmbSub m w := by
      rcases hm with rfl | rfl | rfl <;> revert w hw0 hwy <;> decide
    obtain ⟨u, hu⟩ := hex
    have hgu : g0 (uEmbSub m w) = u := by
      rw [← hu]; exact Function.leftInverse_invFun (lowerInitSub_injective 0) u
    rw [hgu]
    refine ⟨hu, ?_⟩
    have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 m) hu
    rw [lowerInitSub_bit 0 m hm0 u, uEmbSub_bitm hw0 hwy] at hb; exact hb
  have hpsi_y0 (m : Fin 5) (hm : m = 2 ∨ m = 3 ∨ m = 4) :
      g0 (lowerInitSub m (w3Sub 0)) = w3Sub (dIdx5 0 m (by rcases hm with rfl | rfl | rfl <;> decide)) := by
    have h1 : lowerInitSub m (w3Sub 0) =
        lowerInitSub 0 (w3Sub (dIdx5 0 m (by rcases hm with rfl | rfl | rfl <;> decide))) := by
      rcases hm with rfl | rfl | rfl <;> decide
    rw [h1]; exact Function.leftInverse_invFun (lowerInitSub_injective 0) _
  have hpsi_inj (m : Fin 5) (hm : m = 2 ∨ m = 3 ∨ m = 4) {w₁ w₂ : NonTop4}
      (h1 : w₁.1 0 = false) (h2 : w₂.1 0 = false)
      (heq : g0 (lowerInitSub m w₁) = g0 (lowerInitSub m w₂)) : w₁ = w₂ := by
    have h := congrArg (lowerInitSub 0) heq
    rw [(hpsi_bit m hm w₁ h1).1, (hpsi_bit m hm w₂ h2).1] at h
    exact lowerInitSub_injective m h
  have hphi_inj (m : Fin 5) (hm : m = 2 ∨ m = 3 ∨ m = 4) {w₁ w₂ : NonTop4}
      (h1 : w₁.1 0 = false ∧ w₁ ≠ w3Sub 0) (h2 : w₂.1 0 = false ∧ w₂ ≠ w3Sub 0)
      (heq : g0 (uEmbSub m w₁) = g0 (uEmbSub m w₂)) : w₁ = w₂ := by
    have h := congrArg (lowerInitSub 0) heq
    rw [(hphi_bit m hm w₁ h1.1 h1.2).1, (hphi_bit m hm w₂ h2.1 h2.2).1] at h
    have hlt1 := uEmbSub_lt (m := m) h1.1 h1.2
    have hlt2 := uEmbSub_lt (m := m) h2.1 h2.2
    unfold uEmbSub at h; rw [dite_eq_left hlt1, dite_eq_left hlt2] at h
    have hr := congrArg (fun x : InitialVertex 4 ↦ Fin.removeNth m x.1) h
    exact Subtype.ext (by simpa [v5_removeNth_insertNth] using hr)
  have hpsi_H_irr (m : Fin 5) (hm : m = 2 ∨ m = 3 ∨ m = 4) :
      Irreducible (rename (g0 ∘ lowerInitSub m) H) := by
    let ψ := g0 ∘ lowerInitSub m
    have hcop_psi : ∀ q, q ∣ rename ψ b₀₁ → q ∣ rename ψ b₁ → IsUnit q := by
      intro q hq0 hq1
      -- Pull `q` back via `rename (Function.invFun ψ)` since `ψ` is injective on `H.vars`!
      have hsub0 : ∀ u ∈ (rename ψ b₀₁).vars, ∃ w : NonTop4, w.1 0 = false ∧ ψ w = u := fun u hu ↦ by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (vars_rename ψ b₀₁ hu)
        exact ⟨w, (hb_bit0 w (Finset.mem_union_right _ hw)).1, rfl⟩
      have hb0_ne : rename ψ b₀₁ ≠ 0 := fun h0 ↦ hb₀₁_ne (by
        have h1 := congrArg (rename (lowerInitSub 0)) h0
        rw [map_zero, rename_rename] at h1
        have h2 : rename (lowerInitSub 0 ∘ ψ) b₀₁ = rename (lowerInitSub m) b₀₁ :=
          rename_eq_of_eq_on_vars fun w hw ↦ (hpsi_bit m hm w (hb_bit0 w (Finset.mem_union_right _ hw)).1).1
        rw [h2] at h1
        exact rename_injective (lowerInitSub m) (lowerInitSub_injective m) (by rw [h1, map_zero]))
      have hq_pull : rename (lowerInitSub m) (rename (Function.invFun (lowerInitSub m) ∘ lowerInitSub 0) q) =
          rename (lowerInitSub 0) q := by
        rw [rename_rename]
        refine rename_eq_of_eq_on_vars fun u hu ↦ ?_
        have hu' : u ∈ (rename ψ b₀₁).vars := by
          by_contra hn; exact notMem_vars_of_dvd hb0_ne hq0 hn hu
        obtain ⟨w, hw0, rfl⟩ := hsub0 u hu'
        simp only [comp_apply, ψ, (hpsi_bit m hm w hw0).1]
        exact congrArg (lowerInitSub m) (Function.leftInverse_invFun (lowerInitSub_injective m) w)
      have hm_inv : Function.invFun (lowerInitSub m) ∘ lowerInitSub m = id :=
        funext (Function.leftInverse_invFun (lowerInitSub_injective m))
      have hd0 : rename (Function.invFun (lowerInitSub m) ∘ lowerInitSub 0) q ∣ b₀₁ := by
        obtain ⟨c, hc⟩ := hq0
        have h1 := congrArg (rename (Function.invFun (lowerInitSub m) ∘ lowerInitSub 0)) hc
        rw [map_mul, rename_rename] at h1
        have h2 : rename ((Function.invFun (lowerInitSub m) ∘ lowerInitSub 0) ∘ ψ) b₀₁ = b₀₁ := by
          have h3 := rename_eq_of_eq_on_vars (f := b₀₁) (g₁ := (Function.invFun (lowerInitSub m) ∘ lowerInitSub 0) ∘ ψ)
            (g₂ := id) fun w hw ↦ by
              simp only [comp_apply, id_eq, ψ, (hpsi_bit m hm w (hb_bit0 w (Finset.mem_union_right _ hw)).1).1]
              exact Function.leftInverse_invFun (lowerInitSub_injective m) w
          rwa [rename_id] at h3
        rw [h2] at h1; exact ⟨_, h1⟩
      have hd1 : rename (Function.invFun (lowerInitSub m) ∘ lowerInitSub 0) q ∣ b₁ := by
        obtain ⟨c, hc⟩ := hq1
        have h1 := congrArg (rename (Function.invFun (lowerInitSub m) ∘ lowerInitSub 0)) hc
        rw [map_mul, rename_rename] at h1
        have h2 : rename ((Function.invFun (lowerInitSub m) ∘ lowerInitSub 0) ∘ ψ) b₁ = b₁ := by
          have h3 := rename_eq_of_eq_on_vars (f := b₁) (g₁ := (Function.invFun (lowerInitSub m) ∘ lowerInitSub 0) ∘ ψ)
            (g₂ := id) fun w hw ↦ by
              simp only [comp_apply, id_eq, ψ, (hpsi_bit m hm w (hb_bit0 w (Finset.mem_union_left _ hw)).1).1]
              exact Function.leftInverse_invFun (lowerInitSub_injective m) w
          rwa [rename_id] at h3
        rw [h2] at h1; exact ⟨_, h1⟩
      have hu := hb_cop _ hd1 hd0
      have hu' : IsUnit (rename (lowerInitSub 0) q) := by
        rw [← hq_pull]; exact hu.map (rename (lowerInitSub m))
      have hu'' : IsUnit (rename g0 (rename (lowerInitSub 0) q)) := hu'.map (rename g0)
      rwa [rename_rename, hg0, rename_id] at hu''
    have hform : rename ψ H = rename ψ b₀₁ * X (w3Sub (dIdx5 0 m (by rcases hm with rfl | rfl | rfl <;> decide))) +
        rename ψ b₁ := by
      rw [show H = b₀₁ * X (w3Sub 0) + b₁ from rfl, map_add, map_mul, rename_X]
      change rename ψ b₀₁ * X (g0 (lowerInitSub m (w3Sub 0))) + rename ψ b₁ = _
      rw [hpsi_y0 m hm]
    rw [hform]
    have hb0_ne : rename ψ b₀₁ ≠ 0 := fun h0 ↦ hb₀₁_ne (by
      have h1 := congrArg (rename (lowerInitSub 0)) h0; rw [map_zero, rename_rename] at h1
      have h2 : rename (lowerInitSub 0 ∘ ψ) b₀₁ = rename (lowerInitSub m) b₀₁ :=
        rename_eq_of_eq_on_vars fun w hw ↦ (hpsi_bit m hm w (hb_bit0 w (Finset.mem_union_right _ hw)).1).1
      rw [h2] at h1
      exact rename_injective (lowerInitSub m) (lowerInitSub_injective m) (by rw [h1, map_zero]))
    have hno (S : MvPolynomial NonTop4 K) (hS : ∀ w ∈ S.vars, w.1 0 = false ∧ w ≠ w3Sub 0) :
        w3Sub (dIdx5 0 m (by rcases hm with rfl | rfl | rfl <;> decide)) ∉ (rename ψ S).vars := fun hmem ↦ by
      obtain ⟨w, hwS, hw⟩ := Finset.mem_image.mp (vars_rename ψ S hmem)
      exact (hS w hwS).2 (hpsi_inj m hm (hS w hwS).1 (by decide) (hw.trans (hpsi_y0 m hm).symm))
    exact irreducible_linear_graph hb0_ne
      (hno b₀₁ (fun w hw ↦ hb_bit0 w (Finset.mem_union_right _ hw)))
      (hno b₁ (fun w hw ↦ hb_bit0 w (Finset.mem_union_left _ hw))) hcop_psi
  have hpsi_H_ne_X (m : Fin 5) (hm : m = 2 ∨ m = 3 ∨ m = 4) (v : NonTop4) :
      ¬ rename (g0 ∘ lowerInitSub m) H ∣ X v := by
    intro hdvd
    have hirr := hpsi_H_irr m hm
    have hv_irr : Irreducible (X v : MvPolynomial NonTop4 K) := by
      have h1 := irreducible_linear_graph (K := K) (α := (1 : MvPolynomial NonTop4 K)) (β := 0) (v := v)
        one_ne_zero (by simp) (by simp) (fun q hq _ ↦ isUnit_of_dvd_one hq)
      simpa using h1
    obtain ⟨q, hq⟩ := hdvd
    have hq_u : IsUnit q := (hv_irr.isUnit_or_isUnit hq).resolve_left hirr.not_isUnit
    have hc := eq_C_of_isUnit hq_u; set c := q.coeff 0
    have hc_ne : c ≠ 0 := fun h0 ↦ X_ne_zero v (by rw [hq, hc, h0, map_zero, mul_zero])
    -- `rename ψ H = C c⁻¹ * X v`, so `evalZeroVar (w3Sub (dIdx5 0 m)) (rename ψ H) = rename ψ b₁ ≠ 0`,
    -- while `evalZeroVar (w3Sub (dIdx5 0 m)) (X v) = 0` if `v = w3Sub ...`, OR `y_{m-1} ∈ vars` so `v = w3Sub ...`!
    set ym := w3Sub (dIdx5 0 m (by rcases hm with rfl | rfl | rfl <;> decide))
    have hym_in : ym ∈ (rename (g0 ∘ lowerInitSub m) H).vars := by
      have hform : rename (g0 ∘ lowerInitSub m) H = rename (g0 ∘ lowerInitSub m) b₀₁ * X ym + rename (g0 ∘ lowerInitSub m) b₁ := by
        rw [show H = b₀₁ * X (w3Sub 0) + b₁ from rfl, map_add, map_mul, rename_X]; dsimp only [comp_apply]; rw [hpsi_y0 m hm]
      have hno0 : ym ∉ (rename (g0 ∘ lowerInitSub m) b₀₁).vars := fun hmem ↦ by
        obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename _ b₀₁ hmem)
        exact (hb_bit0 w (Finset.mem_union_right _ hw)).2
          (hpsi_inj m hm (hb_bit0 w (Finset.mem_union_right _ hw)).1 (by decide) (heq.trans (hpsi_y0 m hm).symm))
      have hno1 : ym ∉ (rename (g0 ∘ lowerInitSub m) b₁).vars := fun hmem ↦ by
        obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename _ b₁ hmem)
        exact (hb_bit0 w (Finset.mem_union_left _ hw)).2
          (hpsi_inj m hm (hb_bit0 w (Finset.mem_union_left _ hw)).1 (by decide) (heq.trans (hpsi_y0 m hm).symm))
      have hpd : pderiv ym (rename (g0 ∘ lowerInitSub m) H) = rename (g0 ∘ lowerInitSub m) b₀₁ := by
        rw [hform, map_add, Derivation.leibniz, pderiv_X_self,
          pderiv_eq_zero_of_notMem_vars hno0, pderiv_eq_zero_of_notMem_vars hno1]; simp
      by_contra hnot
      have h0 : rename (g0 ∘ lowerInitSub m) b₀₁ = 0 := by rw [← hpd, pderiv_eq_zero_of_notMem_vars hnot]
      have h1 := congrArg (rename (lowerInitSub 0)) h0; rw [map_zero, rename_rename] at h1
      have h2 : rename (lowerInitSub 0 ∘ (g0 ∘ lowerInitSub m)) b₀₁ = rename (lowerInitSub m) b₀₁ :=
        rename_eq_of_eq_on_vars fun w hw ↦ (hpsi_bit m hm w (hb_bit0 w (Finset.mem_union_right _ hw)).1).1
      rw [h2] at h1
      exact hb₀₁_ne (rename_injective (lowerInitSub m) (lowerInitSub_injective m) (by rw [h1, map_zero]))
    have hveq : v = ym := by
      have hmem : ym ∈ (X v : MvPolynomial NonTop4 K).vars := by
        rw [hq, hc]
        have h1 : rename (g0 ∘ lowerInitSub m) H * C c = C c * rename (g0 ∘ lowerInitSub m) H := mul_comm _ _
        rw [h1]; exact (vars_C_mul c hc_ne _).symm ▸ hym_in
      rw [vars_X, Finset.mem_singleton] at hmem; exact hmem.symm
    rw [hveq] at hq
    have hez := congrArg (evalZeroVar ym) hq
    rw [evalZeroVar_X_self, map_mul] at hez
    have hez_H : evalZeroVar ym (rename (g0 ∘ lowerInitSub m) H) = rename (g0 ∘ lowerInitSub m) b₁ := by
      have hform : rename (g0 ∘ lowerInitSub m) H = rename (g0 ∘ lowerInitSub m) b₀₁ * X ym + rename (g0 ∘ lowerInitSub m) b₁ := by
        rw [show H = b₀₁ * X (w3Sub 0) + b₁ from rfl, map_add, map_mul, rename_X]; dsimp only [comp_apply]; rw [hpsi_y0 m hm]
      have hno1 : ym ∉ (rename (g0 ∘ lowerInitSub m) b₁).vars := fun hmem ↦ by
        obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename _ b₁ hmem)
        exact (hb_bit0 w (Finset.mem_union_left _ hw)).2
          (hpsi_inj m hm (hb_bit0 w (Finset.mem_union_left _ hw)).1 (by decide) (heq.trans (hpsi_y0 m hm).symm))
      rw [hform, map_add, map_mul, evalZeroVar, aeval_X, ite_eq_left rfl, mul_zero, zero_add]
      exact evalZeroVar_eq_self_of_notMem_vars hno1
    rw [hez_H, hc, evalZeroVar, aeval_C] at hez
    have hb1_0 : rename (g0 ∘ lowerInitSub m) b₁ = 0 :=
      (mul_eq_zero.mp hez.symm).resolve_right (by simpa [C_eq_zero] using hc_ne)
    have h1 := congrArg (rename (lowerInitSub 0)) hb1_0; rw [map_zero, rename_rename] at h1
    have h2 : rename (lowerInitSub 0 ∘ (g0 ∘ lowerInitSub m)) b₁ = rename (lowerInitSub m) b₁ :=
      rename_eq_of_eq_on_vars fun w hw ↦ (hpsi_bit m hm w (hb_bit0 w (Finset.mem_union_left _ hw)).1).1
    rw [h2] at h1
    exact hb₁_ne (rename_injective (lowerInitSub m) (lowerInitSub_injective m) (by rw [h1, map_zero]))
  -- Step 1: `m = 2`: `¬ H(L₂) ∣ lowerA4 0`, pullback gives `A₁ * R₁ = B₁ * R₀`!
  have hH2_nd_A0 : ¬ rename (lowerInitSub 2) H ∣ lowerA4 (polyFn P) 0 := by
    intro hdvd
    obtain ⟨q, hq⟩ := hdvd
    rw [lowerA4_eq_rename_topASub hMA] at hq
    have h1 := congrArg (rename g0) hq
    rw [map_mul, rename_rename, rename_rename, hg0, rename_id, AlgHom.id_apply] at h1
    have h2 := congrArg (evalZeroVar (w3Sub 0)) h1
    have hy0_not : w3Sub 0 ∉ (rename (g0 ∘ lowerInitSub 2) H).vars := fun hmem ↦ by
      obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename _ H hmem)
      change g0 (lowerInitSub 2 w) = w3Sub 0 at heq
      have hb := (hpsi_bit 2 (Or.inl rfl) w (hH_bit0 w hw)).2
      rw [show dIdx5 0 2 (by decide) = 1 by decide, heq, show (w3Sub 0).1 1 = true by decide] at hb
      exact (fun h ↦ Bool.noConfusion h) hb
    rw [hA0_eq, map_mul, evalZeroVar_eq_self_of_notMem_vars hy0_not] at h2
    have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp (hpsi_H_irr 2 (Or.inl rfl))
    have hdA1 : rename (g0 ∘ lowerInitSub 2) H ∣ A₁ :=
      (hprime.dvd_or_dvd ⟨evalZeroVar (w3Sub 0) (rename g0 q), h2⟩).resolve_left (hpsi_H_ne_X 2 (Or.inl rfl) (w3Sub 1))
    have hy1_in : w3Sub 1 ∈ (rename (g0 ∘ lowerInitSub 2) H).vars := by
      have hform : rename (g0 ∘ lowerInitSub 2) H = rename (g0 ∘ lowerInitSub 2) b₀₁ * X (w3Sub 1) + rename (g0 ∘ lowerInitSub 2) b₁ := by
        rw [show H = b₀₁ * X (w3Sub 0) + b₁ from rfl, map_add, map_mul, rename_X]
        dsimp only [comp_apply]; rw [hpsi_y0 2 (Or.inl rfl)]; rfl
      have hno0 : w3Sub 1 ∉ (rename (g0 ∘ lowerInitSub 2) b₀₁).vars := fun hmem ↦ by
        obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename _ b₀₁ hmem)
        exact (hb_bit0 w (Finset.mem_union_right _ hw)).2
          (hpsi_inj 2 (Or.inl rfl) (hb_bit0 w (Finset.mem_union_right _ hw)).1 (by decide)
            (heq.trans (hpsi_y0 2 (Or.inl rfl)).symm))
      have hno1 : w3Sub 1 ∉ (rename (g0 ∘ lowerInitSub 2) b₁).vars := fun hmem ↦ by
        obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename _ b₁ hmem)
        exact (hb_bit0 w (Finset.mem_union_left _ hw)).2
          (hpsi_inj 2 (Or.inl rfl) (hb_bit0 w (Finset.mem_union_left _ hw)).1 (by decide)
            (heq.trans (hpsi_y0 2 (Or.inl rfl)).symm))
      have hpd : pderiv (w3Sub 1) (rename (g0 ∘ lowerInitSub 2) H) = rename (g0 ∘ lowerInitSub 2) b₀₁ := by
        rw [hform, map_add, Derivation.leibniz, pderiv_X_self,
          pderiv_eq_zero_of_notMem_vars hno0, pderiv_eq_zero_of_notMem_vars hno1]; simp
      by_contra hnot
      have h0 : rename (g0 ∘ lowerInitSub 2) b₀₁ = 0 := by rw [← hpd, pderiv_eq_zero_of_notMem_vars hnot]
      have h1' := congrArg (rename (lowerInitSub 0)) h0; rw [map_zero, rename_rename] at h1'
      have h2' : rename (lowerInitSub 0 ∘ (g0 ∘ lowerInitSub 2)) b₀₁ = rename (lowerInitSub 2) b₀₁ :=
        rename_eq_of_eq_on_vars fun w hw ↦ (hpsi_bit 2 (Or.inl rfl) w (hb_bit0 w (Finset.mem_union_right _ hw)).1).1
      rw [h2'] at h1'
      exact hb₀₁_ne (rename_injective (lowerInitSub 2) (lowerInitSub_injective 2) (by rw [h1', map_zero]))
    exact notMem_vars_of_dvd hA₁_ne hdA1 hA₁_no1 hy1_in
  have hpull2 := pullback_H_relation h hBy1 hB_fac hg_ne hb₁_ne hb₀₁_ne hg_no0 hb_bit0 hb_cop
    (m := 2) (Or.inl rfl) (by simpa [show upSlot 0 2 = w3Sub 1 by decide] using hBy1) hH2_nd_A0
  set R₁ := evalZeroVar (w3Sub 0) (rename (g0 ∘ uEmbSub 2) b₁)
  set R₀ := evalZeroVar (w3Sub 0) (rename (g0 ∘ uEmbSub 2) b₀₁)
  have hA1R1_eq_B1R0 : A₁ * R₁ = B₁ * R₀ := by
    obtain ⟨q, hq⟩ := hpull2
    have h1 := congrArg (evalZeroVar (w3Sub 0)) hq
    have hy0_not : w3Sub 0 ∉ (rename (g0 ∘ lowerInitSub 2) H).vars := fun hmem ↦ by
      obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename _ H hmem)
      change g0 (lowerInitSub 2 w) = w3Sub 0 at heq
      have hb := (hpsi_bit 2 (Or.inl rfl) w (hH_bit0 w hw)).2
      rw [show dIdx5 0 2 (by decide) = 1 by decide, heq, show (w3Sub 0).1 1 = true by decide] at hb
      exact (fun h ↦ Bool.noConfusion h) hb
    rw [map_sub, map_mul, map_mul, map_mul, hA0_eq, hB0_eq,
      evalZeroVar_eq_self_of_notMem_vars hy0_not] at h1
    have h2 : X (w3Sub 1) * (A₁ * R₁ - B₁ * R₀) = rename (g0 ∘ lowerInitSub 2) H * evalZeroVar (w3Sub 0) q := by
      linear_combination h1
    have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp (hpsi_H_irr 2 (Or.inl rfl))
    have hd : rename (g0 ∘ lowerInitSub 2) H ∣ A₁ * R₁ - B₁ * R₀ :=
      (hprime.dvd_or_dvd ⟨evalZeroVar (w3Sub 0) q, h2⟩).resolve_left (hpsi_H_ne_X 2 (Or.inl rfl) (w3Sub 1))
    by_contra hne
    have hsub_ne : A₁ * R₁ - B₁ * R₀ ≠ 0 := sub_ne_zero.mpr hne
    have hy1_not : w3Sub 1 ∉ (A₁ * R₁ - B₁ * R₀).vars := by
      have hR_not (S : MvPolynomial NonTop4 K) (hS : ∀ w ∈ S.vars, w.1 0 = false ∧ w ≠ w3Sub 0) :
          w3Sub 1 ∉ (evalZeroVar (w3Sub 0) (rename (g0 ∘ uEmbSub 2) S)).vars := fun hm ↦ by
        obtain ⟨w, hwS, heq⟩ := Finset.mem_image.mp (vars_rename _ S (vars_evalZeroVar_subset (w3Sub 0) _ hm))
        change g0 (uEmbSub 2 w) = w3Sub 1 at heq
        have hb := (hphi_bit 2 (Or.inl rfl) w (hS w hwS).1 (hS w hwS).2).2
        rw [show dIdx5 0 2 (by decide) = 1 by decide, heq, show (w3Sub 1).1 1 = false by decide] at hb
        exact (fun h ↦ Bool.noConfusion h) hb
      intro hm
      rcases Finset.mem_union.mp (vars_sub_subset _ hm) with hL | hR
      · rcases Finset.mem_union.mp (vars_mul _ _ hL) with h1' | h2'
        · exact hA₁_no1 h1'
        · exact hR_not b₁ (fun w hw ↦ hb_bit0 w (Finset.mem_union_left _ hw)) h2'
      · rcases Finset.mem_union.mp (vars_mul _ _ hR) with h1' | h2'
        · exact hB₁_no1 h1'
        · exact hR_not b₀₁ (fun w hw ↦ hb_bit0 w (Finset.mem_union_right _ hw)) h2'
    have hy1_in : w3Sub 1 ∈ (rename (g0 ∘ lowerInitSub 2) H).vars := by
      have hform : rename (g0 ∘ lowerInitSub 2) H = rename (g0 ∘ lowerInitSub 2) b₀₁ * X (w3Sub 1) + rename (g0 ∘ lowerInitSub 2) b₁ := by
        rw [show H = b₀₁ * X (w3Sub 0) + b₁ from rfl, map_add, map_mul, rename_X]
        dsimp only [comp_apply]; rw [hpsi_y0 2 (Or.inl rfl)]; rfl
      have hno0 : w3Sub 1 ∉ (rename (g0 ∘ lowerInitSub 2) b₀₁).vars := fun hmem ↦ by
        obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename _ b₀₁ hmem)
        exact (hb_bit0 w (Finset.mem_union_right _ hw)).2
          (hpsi_inj 2 (Or.inl rfl) (hb_bit0 w (Finset.mem_union_right _ hw)).1 (by decide)
            (heq.trans (hpsi_y0 2 (Or.inl rfl)).symm))
      have hno1 : w3Sub 1 ∉ (rename (g0 ∘ lowerInitSub 2) b₁).vars := fun hmem ↦ by
        obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename _ b₁ hmem)
        exact (hb_bit0 w (Finset.mem_union_left _ hw)).2
          (hpsi_inj 2 (Or.inl rfl) (hb_bit0 w (Finset.mem_union_left _ hw)).1 (by decide)
            (heq.trans (hpsi_y0 2 (Or.inl rfl)).symm))
      have hpd : pderiv (w3Sub 1) (rename (g0 ∘ lowerInitSub 2) H) = rename (g0 ∘ lowerInitSub 2) b₀₁ := by
        rw [hform, map_add, Derivation.leibniz, pderiv_X_self,
          pderiv_eq_zero_of_notMem_vars hno0, pderiv_eq_zero_of_notMem_vars hno1]; simp
      by_contra hnot
      have h0 : rename (g0 ∘ lowerInitSub 2) b₀₁ = 0 := by rw [← hpd, pderiv_eq_zero_of_notMem_vars hnot]
      have h1' := congrArg (rename (lowerInitSub 0)) h0; rw [map_zero, rename_rename] at h1'
      have h2' : rename (lowerInitSub 0 ∘ (g0 ∘ lowerInitSub 2)) b₀₁ = rename (lowerInitSub 2) b₀₁ :=
        rename_eq_of_eq_on_vars fun w hw ↦ (hpsi_bit 2 (Or.inl rfl) w (hb_bit0 w (Finset.mem_union_right _ hw)).1).1
      rw [h2'] at h1'
      exact hb₀₁_ne (rename_injective (lowerInitSub 2) (lowerInitSub_injective 2) (by rw [h1', map_zero]))
    exact notMem_vars_of_dvd hsub_ne hd hy1_not hy1_in
  -- Both `R₀ ≠ 0` and `R₁ ≠ 0` (otherwise `w₂₃ ∣ b₁` and `w₂₃ ∣ b₀₁`, contradicting `hb_cop`!).
  have hR_both_ne : R₀ ≠ 0 ∧ R₁ ≠ 0 := by
    have hphi2_w23 : g0 (uEmbSub 2 (w2Sub 2 3 (by decide))) = w3Sub 0 := by
      have h1 : uEmbSub 2 (w2Sub 2 3 (by decide)) = lowerInitSub 0 (w3Sub 0) := by decide
      rw [h1]; exact Function.leftInverse_invFun (lowerInitSub_injective 0) _
    have hnot_both : ¬ (R₀ = 0 ∧ R₁ = 0) := by
      rintro ⟨hR0, hR1⟩
      have hdvd_w23 (S : MvPolynomial NonTop4 K) (hS_deg : ∀ v, S.degreeOf v ≤ 1)
          (hS_bit : ∀ w ∈ S.vars, w.1 0 = false ∧ w ≠ w3Sub 0)
          (hS0 : evalZeroVar (w3Sub 0) (rename (g0 ∘ uEmbSub 2) S) = 0) :
          X (w2Sub 2 3 (by decide)) ∣ S := by
        have hez : evalZeroVar (w2Sub 2 3 (by decide)) S = 0 := by
          have h1 : rename (g0 ∘ uEmbSub 2) (evalZeroVar (w2Sub 2 3 (by decide)) S) =
              evalZeroVar (w3Sub 0) (rename (g0 ∘ uEmbSub 2) S) := by
            refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
              (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun f _ ↦ ?_)
            rw [map_sub, eval_rename, eval_evalZeroVar, eval_evalZeroVar, eval_rename]
            have hcongr : eval (update (f ∘ (g0 ∘ uEmbSub 2)) (w2Sub 2 3 (by decide)) 0) S =
                eval (update f (w3Sub 0) 0 ∘ (g0 ∘ uEmbSub 2)) S := eval_congr_vars fun w hw ↦ by
              by_cases hww : w = w2Sub 2 3 (by decide)
              · subst hww; simp [comp_apply, hphi2_w23]
              · have hne : g0 (uEmbSub 2 w) ≠ w3Sub 0 := fun heq ↦ hww
                  (hphi_inj 2 (Or.inl rfl) (hS_bit w hw) (by decide) (heq.trans hphi2_w23.symm))
                simp [comp_apply, update_of_ne hww, update_of_ne hne]
            rw [hcongr, sub_self]
          rw [hS0] at h1
          have h2 := congrArg (rename (lowerInitSub 0)) h1; rw [map_zero, rename_rename] at h2
          have h3 : rename (lowerInitSub 0 ∘ (g0 ∘ uEmbSub 2)) (evalZeroVar (w2Sub 2 3 (by decide)) S) =
              rename (uEmbSub 2) (evalZeroVar (w2Sub 2 3 (by decide)) S) :=
            rename_eq_of_eq_on_vars fun w hw ↦
              (hphi_bit 2 (Or.inl rfl) w (hS_bit w (vars_evalZeroVar_subset _ S hw)).1
                (hS_bit w (vars_evalZeroVar_subset _ S hw)).2).1
          rw [h3] at h2
          refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun f _ ↦ ?_
          let a : InitialData 4 K := fun x ↦
            if hx : x.1 2 = true then f ⟨Fin.removeNth 2 x.1, removeNth_ne_top4V (2 : Fin 5) x⟩ else 0
          have hev := congrArg (MvPolynomial.eval a) h2; rw [map_zero, eval_rename] at hev
          have hc : eval (a ∘ uEmbSub 2) (evalZeroVar (w2Sub 2 3 (by decide)) S) =
              eval f (evalZeroVar (w2Sub 2 3 (by decide)) S) := eval_congr_vars fun w hw ↦ by
            have hlt := uEmbSub_lt (m := 2) (hS_bit w (vars_evalZeroVar_subset _ S hw)).1
              (hS_bit w (vars_evalZeroVar_subset _ S hw)).2
            simp only [comp_apply, uEmbSub, dite_eq_left hlt, a, dite_eq_left (v5_insertNth_same 2 true w.1)]
            exact congrArg f (Subtype.ext (v5_removeNth_insertNth 2 true w.1))
          rwa [hc] at hev
        exact ⟨pderiv (w2Sub 2 3 (by decide)) S, by
          have h1 := eq_X_mul_pderiv_add_evalZeroVar (hS_deg (w2Sub 2 3 (by decide))); rwa [hez, add_zero] at h1⟩
      have hb₁_deg : ∀ v, b₁.degreeOf v ≤ 1 := fun v ↦
        (degreeOf_dvd_le hB₁_ne ⟨g, by rw [mul_comm]⟩ v).trans (hB₁_deg v)
      have hb₀₁_deg : ∀ v, b₀₁.degreeOf v ≤ 1 := fun v ↦ by
        have hpd : pderiv (w3Sub 0) (topBSub P) = X (w3Sub 1) * g * b₀₁ := by
          rw [hB_fac, Derivation.leibniz, Derivation.leibniz,
            pderiv_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 0), pderiv_eq_zero_of_notMem_vars hg_no0,
            map_add, Derivation.leibniz, pderiv_X_self, pderiv_eq_zero_of_notMem_vars hb₀₁_no0,
            pderiv_eq_zero_of_notMem_vars hb₁_no0]; simp
        exact (degreeOf_dvd_le (by rw [hpd]; exact mul_ne_zero (mul_ne_zero (X_ne_zero _) hg_ne) hb₀₁_ne)
          ⟨X (w3Sub 1) * g, by rw [hpd, mul_comm]⟩ v).trans ((degreeOf_pderiv_le' (w3Sub 0) v _).trans (hBdeg v))
      have hu := hb_cop (X (w2Sub 2 3 (by decide)))
        (hdvd_w23 b₁ hb₁_deg (fun w hw ↦ hb_bit0 w (Finset.mem_union_left _ hw)) hR1)
        (hdvd_w23 b₀₁ hb₀₁_deg (fun w hw ↦ hb_bit0 w (Finset.mem_union_right _ hw)) hR0)
      obtain ⟨uinv, huinv⟩ := hu.exists_right_inv
      have h01 := congrArg (MvPolynomial.eval (0 : NonTop4 → K)) huinv
      simp only [map_mul, eval_X, map_one, Pi.zero_apply, zero_mul] at h01
      exact zero_ne_one h01
    refine ⟨fun hR0 ↦ hnot_both ⟨hR0, (mul_eq_zero.mp (by rw [hA1R1_eq_B1R0, hR0, mul_zero])).resolve_left hA₁_ne⟩,
      fun hR1 ↦ hnot_both ⟨(mul_eq_zero.mp (by rw [← hA1R1_eq_B1R0, hR1, mul_zero])).resolve_left hB₁_ne, hR1⟩⟩
  -- Factor coprime `(d_r, r₀, r₁) := exists_coprime_factor R₀ R₁`!
  obtain ⟨dr, r₀, r₁, hdr_ne, hr0_ne, hR0_fac, hR1_fac, hr_cop⟩ := exists_coprime_factor R₀ R₁ hR_both_ne.1
  have hr1_ne : r₁ ≠ 0 := right_ne_zero_of_mul (hR1_fac ▸ hR_both_ne.2)
  have hA1r1_eq_B1r0 : A₁ * r₁ = B₁ * r₀ := by
    have hmul : dr * (A₁ * r₁ - B₁ * r₀) = 0 := by
      linear_combination hA1R1_eq_B1R0 - A₁ * hR1_fac + B₁ * hR0_fac
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hdr_ne)
  have hr_deg : (∀ v, r₀.degreeOf v ≤ 1) ∧ (∀ v, r₁.degreeOf v ≤ 1) := by
    have hR_deg (S : MvPolynomial NonTop4 K) (hS_deg : ∀ v, S.degreeOf v ≤ 1)
        (hS_bit : ∀ w ∈ S.vars, w.1 0 = false ∧ w ≠ w3Sub 0) (v : NonTop4) :
        (evalZeroVar (w3Sub 0) (rename (g0 ∘ uEmbSub 2) S)).degreeOf v ≤ 1 := by
      refine (degreeOf_evalZeroVar_le' (w3Sub 0) v _).trans ?_
      -- `g0 ∘ uEmbSub 2` is injective on `S.vars`, so `rename` preserves `degreeOf ≤ 1`!
      have hex : ∃ (f : NonTop4 → NonTop4), Injective f ∧ ∀ w ∈ S.vars, g0 (uEmbSub 2 w) = f w := by
        let f : NonTop4 → NonTop4 := fun w ↦
          if h1 : w.1 0 = false ∧ w ≠ w3Sub 0 then g0 (uEmbSub 2 w)
          else if w = w3Sub 0 then w0Sub
          else if w = w1Sub 0 then w1Sub 0
          else if w = w2Sub 0 1 (by decide) then w2Sub 0 2 (by decide)
          else if w = w2Sub 0 2 (by decide) then w2Sub 0 3 (by decide)
          else if w = w2Sub 0 3 (by decide) then w1Sub 2
          else if w = w3Sub 1 then w1Sub 3
          else if w = w3Sub 2 then w2Sub 2 3 (by decide)
          else w3Sub 1
        refine ⟨f, ?_, fun w hw ↦ by dsimp only [f]; rw [dite_eq_left (hS_bit w hw)]⟩
        -- Prove `f` is injective by checking `g0 (uEmbSub 2 w)` has `bit 1 = true` while the `else` branch has `bit 1 = false`!
        intro w₁ w₂ heq
        by_cases h1 : w₁.1 0 = false ∧ w₁ ≠ w3Sub 0
        · by_cases h2 : w₂.1 0 = false ∧ w₂ ≠ w3Sub 0
          · dsimp only [f] at heq; rw [dite_eq_left h1, dite_eq_left h2] at heq
            exact hphi_inj 2 (Or.inl rfl) h1 h2 heq
          · exfalso
            have hb1 := (hphi_bit 2 (Or.inl rfl) w₁ h1.1 h1.2).2
            rw [show dIdx5 0 2 (by decide) = 1 by decide] at hb1
            dsimp only [f] at heq; rw [dite_eq_left h1, dite_eq_right h2] at heq
            have hb2 : (if w₂ = w3Sub 0 then w0Sub else if w₂ = w1Sub 0 then w1Sub 0
              else if w₂ = w2Sub 0 1 (by decide) then w2Sub 0 2 (by decide)
              else if w₂ = w2Sub 0 2 (by decide) then w2Sub 0 3 (by decide)
              else if w₂ = w2Sub 0 3 (by decide) then w1Sub 2
              else if w₂ = w3Sub 1 then w1Sub 3
              else if w₂ = w3Sub 2 then w2Sub 2 3 (by decide)
              else w3Sub 1).1 1 = false :=
              (show ∀ w' : NonTop4, (if w' = w3Sub 0 then w0Sub else if w' = w1Sub 0 then w1Sub 0
                else if w' = w2Sub 0 1 (by decide) then w2Sub 0 2 (by decide)
                else if w' = w2Sub 0 2 (by decide) then w2Sub 0 3 (by decide)
                else if w' = w2Sub 0 3 (by decide) then w1Sub 2
                else if w' = w3Sub 1 then w1Sub 3
                else if w' = w3Sub 2 then w2Sub 2 3 (by decide)
                else w3Sub 1).1 1 = false by decide) w₂
            rw [heq, hb2] at hb1; exact (fun h ↦ Bool.noConfusion h) hb1
        · by_cases h2 : w₂.1 0 = false ∧ w₂ ≠ w3Sub 0
          · exfalso
            have hb2 := (hphi_bit 2 (Or.inl rfl) w₂ h2.1 h2.2).2
            rw [show dIdx5 0 2 (by decide) = 1 by decide] at hb2
            dsimp only [f] at heq; rw [dite_eq_right h1, dite_eq_left h2] at heq
            have hb1 : (if w₁ = w3Sub 0 then w0Sub else if w₁ = w1Sub 0 then w1Sub 0
              else if w₁ = w2Sub 0 1 (by decide) then w2Sub 0 2 (by decide)
              else if w₁ = w2Sub 0 2 (by decide) then w2Sub 0 3 (by decide)
              else if w₁ = w2Sub 0 3 (by decide) then w1Sub 2
              else if w₁ = w3Sub 1 then w1Sub 3
              else if w₁ = w3Sub 2 then w2Sub 2 3 (by decide)
              else w3Sub 1).1 1 = false :=
              (show ∀ w' : NonTop4, (if w' = w3Sub 0 then w0Sub else if w' = w1Sub 0 then w1Sub 0
                else if w' = w2Sub 0 1 (by decide) then w2Sub 0 2 (by decide)
                else if w' = w2Sub 0 2 (by decide) then w2Sub 0 3 (by decide)
                else if w' = w2Sub 0 3 (by decide) then w1Sub 2
                else if w' = w3Sub 1 then w1Sub 3
                else if w' = w3Sub 2 then w2Sub 2 3 (by decide)
                else w3Sub 1).1 1 = false by decide) w₁
            rw [← heq, hb1] at hb2; exact (fun h ↦ Bool.noConfusion h) hb2
          · dsimp only [f] at heq; rw [dite_eq_right h1, dite_eq_right h2] at heq
            exact (show ∀ u₁ u₂ : NonTop4, ¬(u₁.1 0 = false ∧ u₁ ≠ w3Sub 0) → ¬(u₂.1 0 = false ∧ u₂ ≠ w3Sub 0) →
              (if u₁ = w3Sub 0 then w0Sub else if u₁ = w1Sub 0 then w1Sub 0
                else if u₁ = w2Sub 0 1 (by decide) then w2Sub 0 2 (by decide)
                else if u₁ = w2Sub 0 2 (by decide) then w2Sub 0 3 (by decide)
                else if u₁ = w2Sub 0 3 (by decide) then w1Sub 2
                else if u₁ = w3Sub 1 then w1Sub 3
                else if u₁ = w3Sub 2 then w2Sub 2 3 (by decide)
                else w3Sub 1) =
              (if u₂ = w3Sub 0 then w0Sub else if u₂ = w1Sub 0 then w1Sub 0
                else if u₂ = w2Sub 0 1 (by decide) then w2Sub 0 2 (by decide)
                else if u₂ = w2Sub 0 2 (by decide) then w2Sub 0 3 (by decide)
                else if u₂ = w2Sub 0 3 (by decide) then w1Sub 2
                else if u₂ = w3Sub 1 then w1Sub 3
                else if u₂ = w3Sub 2 then w2Sub 2 3 (by decide)
                else w3Sub 1) → u₁ = u₂ by decide) w₁ w₂ h1 h2 heq
      obtain ⟨f, hf_inj, hfeq⟩ := hex
      rw [rename_eq_of_eq_on_vars (g₁ := g0 ∘ uEmbSub 2) (g₂ := f) hfeq]
      by_cases hex_v : ∃ u, f u = v
      · obtain ⟨u, rfl⟩ := hex_v
        exact (degreeOf_rename_of_injective (p := S) hf_inj u).le.trans (hS_deg u)
      · have hnot : v ∉ (rename f S).vars := fun hm ↦ by
          obtain ⟨u, _, hu⟩ := Finset.mem_image.mp (vars_rename f S hm); exact hex_v ⟨u, hu⟩
        have h0 : (rename f S).degreeOf v = 0 := by
          by_contra hne; exact hnot (mem_vars_iff_degreeOf_ne_zero.mpr hne)
        omega
    have hb₁_deg : ∀ v, b₁.degreeOf v ≤ 1 := fun v ↦
      (degreeOf_dvd_le hB₁_ne ⟨g, by rw [mul_comm]⟩ v).trans (hB₁_deg v)
    have hb₀₁_deg : ∀ v, b₀₁.degreeOf v ≤ 1 := fun v ↦ by
      have hpd : pderiv (w3Sub 0) (topBSub P) = X (w3Sub 1) * g * b₀₁ := by
        rw [hB_fac, Derivation.leibniz, Derivation.leibniz,
          pderiv_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 0), pderiv_eq_zero_of_notMem_vars hg_no0,
          map_add, Derivation.leibniz, pderiv_X_self, pderiv_eq_zero_of_notMem_vars hb₀₁_no0,
          pderiv_eq_zero_of_notMem_vars hb₁_no0]; simp
      exact (degreeOf_dvd_le (by rw [hpd]; exact mul_ne_zero (mul_ne_zero (X_ne_zero _) hg_ne) hb₀₁_ne)
        ⟨X (w3Sub 1) * g, by rw [hpd, mul_comm]⟩ v).trans ((degreeOf_pderiv_le' (w3Sub 0) v _).trans (hBdeg v))
    refine ⟨fun v ↦ (degreeOf_dvd_le hR_both_ne.1 ⟨dr, by rw [hR0_fac, mul_comm]⟩ v).trans
      (hR_deg b₀₁ hb₀₁_deg (fun w hw ↦ hb_bit0 w (Finset.mem_union_right _ hw)) v),
      fun v ↦ (degreeOf_dvd_le hR_both_ne.2 ⟨dr, by rw [hR1_fac, mul_comm]⟩ v).trans
      (hR_deg b₁ hb₁_deg (fun w hw ↦ hb_bit0 w (Finset.mem_union_left _ hw)) v)⟩
  -- Every variable in `r₀.vars ∪ r₁.vars` has `v.1 1 = true ∧ v ≠ w3Sub 0` (`⊆ {u₁, w₀₁, w₁₂, w₁₃, y₂, y₃}`).
  have hr_bit1 : ∀ v ∈ r₀.vars ∪ r₁.vars, v.1 1 = true ∧ v ≠ w3Sub 0 := fun v hv ↦ by
    have hvR : v ∈ R₀.vars ∨ v ∈ R₁.vars := by
      rcases Finset.mem_union.mp hv with h0 | h1
      · left; by_contra hn; exact notMem_vars_of_dvd hR_both_ne.1 ⟨dr, by rw [hR0_fac, mul_comm]⟩ hn h0
      · right; by_contra hn; exact notMem_vars_of_dvd hR_both_ne.2 ⟨dr, by rw [hR1_fac, mul_comm]⟩ hn h1
    rcases hvR with h0 | h1
    · have hne : v ≠ w3Sub 0 := fun heq ↦ notMem_vars_evalZeroVar (w3Sub 0) _ (heq ▸ h0)
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (vars_rename _ b₀₁ (vars_evalZeroVar_subset (w3Sub 0) _ h0))
      have hb := (hphi_bit 2 (Or.inl rfl) w (hb_bit0 w (Finset.mem_union_right _ hw)).1
        (hb_bit0 w (Finset.mem_union_right _ hw)).2).2
      rw [show dIdx5 0 2 (by decide) = 1 by decide] at hb; exact ⟨hb, hne⟩
    · have hne : v ≠ w3Sub 0 := fun heq ↦ notMem_vars_evalZeroVar (w3Sub 0) _ (heq ▸ h1)
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (vars_rename _ b₁ (vars_evalZeroVar_subset (w3Sub 0) _ h1))
      have hb := (hphi_bit 2 (Or.inl rfl) w (hb_bit0 w (Finset.mem_union_left _ hw)).1
        (hb_bit0 w (Finset.mem_union_left _ hw)).2).2
      rw [show dIdx5 0 2 (by decide) = 1 by decide] at hb; exact ⟨hb, hne⟩
  -- Step 2: On `H0 = rename (lowerInitSub 0) H = rename (lowerInitSub 1) H`, compare `U₀` vs `U₁` (`y₀ = 0`)
  -- with 2-slot sweep of `(Z₃, Z₄)` via `(10011, 01011)` to kill `{u₁, w₁₂, w₁₃}` from `r₀, r₁`!
  have hr_sub3 : ∀ v ∈ r₀.vars ∪ r₁.vars,
      v = w2Sub 0 1 (by decide) ∨ v = w3Sub 2 ∨ v = w3Sub 3 := by
    have hH0_eq_H1 : rename (lowerInitSub 0) H = rename (lowerInitSub 1) H :=
      rename_eq_of_eq_on_vars fun w hw ↦
        (by decide : ∀ u : NonTop4, u.1 0 = false → lowerInitSub 0 u = lowerInitSub 1 u) w (hH_bit0 w hw)
    set H0 := rename (lowerInitSub 0) H
    set x0 := lowerInitSub 0 (w3Sub 0)
    have hH0_irr : Irreducible H0 := irreducible_rename_of_injective (lowerInitSub_injective 0) hH_irr
    have hH0_prime : Prime H0 := UniqueFactorizationMonoid.irreducible_iff_prime.mp hH0_irr
    have hH0_deg : H0.degreeOf x0 ≤ 1 :=
      (degreeOf_rename_of_injective (p := H) (lowerInitSub_injective 0) (w3Sub 0)).le.trans (hH_deg (w3Sub 0))
    have hx0_H0 : x0 ∈ H0.vars := (mem_vars_rename_of_injective (lowerInitSub_injective 0) H (w3Sub 0)).mpr hy0_H
    have hH0_bit01 : ∀ w ∈ H0.vars, w.1 0 = false ∧ w.1 1 = false := fun w hw ↦ by
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) H hw)
      exact ⟨lowerInitSub_bit_self 0 u, by
        rw [lowerInitSub_bit 0 1 (by decide) u, show dIdx5 0 1 (by decide) = 0 by decide]; exact hH_bit0 u hu⟩
    have hH0_nd_Lr (r : Fin 5) (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
        ¬ H0 ∣ lowerA4 (polyFn P) r ∧ ¬ H0 ∣ lowerB4 (polyFn P) r ∧
        ∀ s : NonTop4, ¬ H0 ∣ rename (lowerInitSub r) (wronskianSub P s) := by
      have hbit : (w3Sub 0).1 (dIdx5 0 r hr0) = true := by
        have hd_ne : dIdx5 0 r hr0 ≠ 0 := by revert r hr0 hr1; decide
        revert hd_ne; generalize dIdx5 0 r hr0 = d; intro hd; revert d hd; decide
      have hex : ∃ v ∈ H.vars, v.1 (dIdx5 0 r hr0) = true := ⟨w3Sub 0, hy0_H, hbit⟩
      refine ⟨?_, ?_, fun s ↦ not_dvd_lower_of_exists_bit_true hr0 hex
        (wronskianSub_ne_zero h.irreducible h.fullSupport hMA s)⟩
      · rw [lowerA4_eq_rename_topASub hMA]
        exact not_dvd_lower_of_exists_bit_true hr0 hex (topASub_ne_zero' h)
      · rw [lowerB4_eq_rename_topBSub hMA]
        exact not_dvd_lower_of_exists_bit_true hr0 hex hBne
    have hH0_nd_A0 : ¬ H0 ∣ lowerA4 (polyFn P) 0 := not_dvd_lowerA4_self h hH_irr hH_dvd 0
    have hH0_nd_A1 : ¬ H0 ∣ lowerA4 (polyFn P) 1 := by
      rw [hH0_eq_H1]; exact not_dvd_lowerA4_self h hH_irr hH_dvd 1
    have hH0_nd_Au1 : ¬ H0 ∣ clearedUpperZero P 1 0 (topASub P) :=
      not_dvd_clearedUpperZero_on_F h hH_irr hH_dvd (by decide : (1 : Fin 5) ≠ 0) hy0_H
        (by rw [show dIdx5 0 1 (by decide) = 0 by decide]; decide)
        (fun r hr0 hr1 ↦ ⟨(hH0_nd_Lr r hr0 hr1).1, fun _ ↦ (hH0_nd_Lr r hr0 hr1).2.2 _⟩)
        hAdeg (by simpa [show upSlot 1 0 = w3Sub 0 by decide] using hA0_ne)
    have hH0_nd_Au0 : ¬ H0 ∣ clearedUpperZero P 0 1 (topASub P) := by
      rw [hH0_eq_H1]
      exact not_dvd_clearedUpperZero_on_F h hH_irr hH_dvd (by decide : (0 : Fin 5) ≠ 1) hy0_H
        (by rw [show dIdx5 1 0 (by decide) = 0 by decide]; decide)
        (fun r hr1 hr0 ↦ ⟨by rw [← hH0_eq_H1]; exact (hH0_nd_Lr r hr0 hr1).1,
          fun _ ↦ by rw [← hH0_eq_H1]; exact (hH0_nd_Lr r hr0 hr1).2.2 _⟩)
        hAdeg (by simpa [show upSlot 0 1 = w3Sub 0 by decide] using hA0_ne)
    -- On `{H0 = 0}` where `A(L_k) ≠ 0`, `B(L_2) ≠ 0`, `A(U₀) ≠ 0`, `A(U₁) ≠ 0`:
    -- `r₀(U₀) * r₁(U₁) = r₁(U₀) * r₀(U₁)`!
    -- Sweep `(Z₃, Z₄)` via `(edgeY5 2 3 = 10011, edgeY5 2 4 = 01011)` (`bit 0 = 1, bit 1 = 1`, neither in `H0` nor in `r₀, r₁`!).
    set H0₀ := evalZeroVar x0 H0
    set H0₁ := pderiv x0 H0
    have hH0₁_ne : H0₁ ≠ 0 := fun h0 ↦ notMem_vars_of_pderiv_eq_zero_of_deg_le_one hH0_deg h0 hx0_H0
    let rs : Fin 2 → Fin 5 := ![3, 4]
    let es : Fin 2 → InitialVertex 4 := ![edgeY5 2 3 (by decide), edgeY5 2 4 (by decide)]
    let ss : Fin 2 → NonTop4 := ![w3Sub 2, w3Sub 2]
    have hes_not_H0 (j : Fin 2) : es j ∉ H0.vars := fun hm ↦ by
      have hb := (hH0_bit01 (es j) hm).1
      have ht : (es j).1 0 = true := by fin_cases j <;> decide
      rw [ht] at hb; exact (fun h ↦ Bool.noConfusion h) hb
    have hes_ne_x0 (j : Fin 2) : es j ≠ x0 := fun heq ↦ hes_not_H0 j (heq ▸ hx0_H0)
    let D0 : MvPolynomial (InitialVertex 4) K :=
      (∏ r : Fin 5, lowerA4 (polyFn P) r) * lowerB4 (polyFn P) 2 *
      clearedUpperZero P 0 1 (topASub P) * clearedUpperZero P 1 0 (topASub P)
    have hH0_nd_D0 : ¬ H0 ∣ D0 := by
      intro hd
      rcases hH0_prime.dvd_or_dvd hd with hd1 | hdu1
      · rcases hH0_prime.dvd_or_dvd hd1 with hd2 | hdu0
        · rcases hH0_prime.dvd_or_dvd hd2 with hdA | hdB2
          · obtain ⟨r, _, hdr⟩ := (hH0_prime.dvd_finsetProd_iff _).mp hdA
            by_cases hr0 : r = 0
            · subst hr0; exact hH0_nd_A0 hdr
            · by_cases hr1 : r = 1
              · subst hr1; exact hH0_nd_A1 hdr
              · exact (hH0_nd_Lr r hr0 hr1).1 hdr
          · exact (hH0_nd_Lr 2 (by decide) (by decide)).2.1 hdB2
        · exact hH0_nd_Au0 hdu0
      · exact hH0_nd_Au1 hdu1
    let Qp : MvPolynomial (InitialVertex 4) K :=
      H0₁ * ratSubClear H0₀ H0₁ x0 (D0.degreeOf x0) D0 *
      (∏ j : Fin 2, ratSubClear H0₀ H0₁ x0
        ((rename (lowerInitSub (rs j)) (wronskianSub P (ss j))).degreeOf x0)
        (rename (lowerInitSub (rs j)) (wronskianSub P (ss j))))
    have hQp_ne : Qp ≠ 0 :=
      mul_ne_zero (mul_ne_zero hH0₁_ne (ratSubClear_ne_zero_of_not_dvd hH0_irr hH0_deg hx0_H0 hH0_nd_D0))
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦
          ratSubClear_ne_zero_of_not_dvd hH0_irr hH0_deg hx0_H0
            ((hH0_nd_Lr (rs j) (by fin_cases j <;> decide) (by fin_cases j <;> decide)).2.2 (ss j)))
    have hrel_at (a : InitialData 4 K) (haQ : eval a Qp ≠ 0) :
        let a' := update a x0 (-eval a H0₀ / eval a H0₁)
        eval (uProf P a' 0) r₀ * eval (uProf P a' 1) r₁ =
          eval (uProf P a' 0) r₁ * eval (uProf P a' 1) r₀ := by
      have haQ' : (eval a H0₁ * eval a (ratSubClear H0₀ H0₁ x0 (D0.degreeOf x0) D0)) *
          (∏ j : Fin 2, eval a (ratSubClear H0₀ H0₁ x0
            ((rename (lowerInitSub (rs j)) (wronskianSub P (ss j))).degreeOf x0)
            (rename (lowerInitSub (rs j)) (wronskianSub P (ss j))))) ≠ 0 := by
        simpa only [Qp, map_mul, map_prod] using haQ
      have h1 := left_ne_zero_of_mul haQ'
      have hH0₁ : eval a H0₁ ≠ 0 := left_ne_zero_of_mul h1
      have hD0cl := right_ne_zero_of_mul h1
      rw [eval_ratSubClear H0₀ H0₁ x0 le_rfl a hH0₁] at hD0cl
      have hD0' := right_ne_zero_of_mul hD0cl
      set a' := update a x0 (-eval a H0₀ / eval a H0₁)
      have hH0_0 : eval a' H0 = 0 := eval_ratSub_self hH0_deg a hH0₁
      have hD1 := left_ne_zero_of_mul (by simpa only [D0, map_mul] using hD0')
      have hu1_ne := right_ne_zero_of_mul (by simpa only [D0, map_mul] using hD0')
      have hD2 := left_ne_zero_of_mul hD1
      have hu0_ne := right_ne_zero_of_mul hD1
      have hAall : ∀ k : Fin 5, eval a' (lowerA4 (polyFn P) k) ≠ 0 := fun k ↦
        Finset.prod_ne_zero_iff.mp (by simpa only [map_prod] using left_ne_zero_of_mul hD2) k (Finset.mem_univ k)
      have hB2_ne : eval a' (lowerB4 (polyFn P) 2) ≠ 0 := right_ne_zero_of_mul hD2
      obtain ⟨qH, hqH⟩ := hH_dvd
      have hZ0_0 : lowerZ P id a' 0 = 0 := by
        unfold lowerZ; simp only [Function.comp_id]
        have hB0 : eval a' (lowerB4 (polyFn P) 0) = 0 := by
          rw [lowerB4_eq_rename_topBSub hMA, hqH, map_mul, map_mul, hH0_0, zero_mul]
        rw [hB0, neg_zero, zero_div]
      have hZ1_0 : lowerZ P id a' 1 = 0 := by
        unfold lowerZ; simp only [Function.comp_id]
        have hB1 : eval a' (lowerB4 (polyFn P) 1) = 0 := by
          rw [lowerB4_eq_rename_topBSub hMA, hqH, map_mul, map_mul, ← hH0_eq_H1, hH0_0, zero_mul]
        rw [hB1, neg_zero, zero_div]
      have hu0_y0 : uProf P a' 0 (w3Sub 0) = 0 := by
        rw [show w3Sub 0 = upSlot 0 1 by decide, uProf_upSlot P a' (by decide : (1 : Fin 5) ≠ 0), hZ1_0]
      have hu1_y0 : uProf P a' 1 (w3Sub 0) = 0 := by
        rw [show w3Sub 0 = upSlot 1 0 by decide, uProf_upSlot P a' (by decide : (0 : Fin 5) ≠ 1), hZ0_0]
      have hAu0 : eval (uProf P a' 0) (topASub P) ≠ 0 := by
        rw [eval_clearedUpperZero (by decide : (1 : Fin 5) ≠ 0) hAdeg a' (fun k _ _ ↦ hAall k)] at hu0_ne
        have hne := right_ne_zero_of_mul hu0_ne
        have hz : uProf P a' 0 (upSlot 0 1) = 0 := by rw [uProf_upSlot P a' (by decide : (1 : Fin 5) ≠ 0), hZ1_0]
        exact eval_ne_zero_of_update_zero hz hne
      have hAu1 : eval (uProf P a' 1) (topASub P) ≠ 0 := by
        rw [eval_clearedUpperZero (by decide : (0 : Fin 5) ≠ 1) hAdeg a' (fun k _ _ ↦ hAall k)] at hu1_ne
        have hne := right_ne_zero_of_mul hu1_ne
        have hz : uProf P a' 1 (upSlot 1 0) = 0 := by rw [uProf_upSlot P a' (by decide : (0 : Fin 5) ≠ 1), hZ0_0]
        exact eval_ne_zero_of_update_zero hz hne
      have hev_y0 (u : Fin 5) (huy0 : uProf P a' u (w3Sub 0) = 0) :
          eval (uProf P a' u) (topASub P) = uProf P a' u (w3Sub 1) * eval (uProf P a' u) A₁ ∧
          eval (uProf P a' u) (topBSub P) = uProf P a' u (w3Sub 1) * eval (uProf P a' u) B₁ := by
        have hA := congrArg (MvPolynomial.eval (uProf P a' u)) hA0_eq
        have hB := congrArg (MvPolynomial.eval (uProf P a' u)) hB0_eq
        rw [eval_evalZeroVar, ← huy0, update_eq_self, map_mul, eval_X] at hA hB
        exact ⟨hA, hB⟩
      have h0eq := hev_y0 0 hu0_y0
      have h1eq := hev_y0 1 hu1_y0
      have hA1_u0 : eval (uProf P a' 0) A₁ ≠ 0 := right_ne_zero_of_mul (h0eq.1 ▸ hAu0)
      have hA1_u1 : eval (uProf P a' 1) A₁ ≠ 0 := right_ne_zero_of_mul (h1eq.1 ▸ hAu1)
      have hy1_u0 : uProf P a' 0 (w3Sub 1) ≠ 0 := left_ne_zero_of_mul (h0eq.1 ▸ hAu0)
      have hy1_u1 : uProf P a' 1 (w3Sub 1) ≠ 0 := left_ne_zero_of_mul (h1eq.1 ▸ hAu1)
      have hcr := cross_uProf h a' hAall 0 1
      rw [h0eq.1, h0eq.2, h1eq.1, h1eq.2] at hcr
      have hcr1 : eval (uProf P a' 0) A₁ * eval (uProf P a' 1) B₁ =
          eval (uProf P a' 0) B₁ * eval (uProf P a' 1) A₁ := by
        have hmul : (uProf P a' 0 (w3Sub 1) * uProf P a' 1 (w3Sub 1)) *
            (eval (uProf P a' 0) A₁ * eval (uProf P a' 1) B₁ -
              eval (uProf P a' 0) B₁ * eval (uProf P a' 1) A₁) = 0 := by linear_combination hcr
        exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hy1_u0 hy1_u1))
      have hrel0 := congrArg (MvPolynomial.eval (uProf P a' 0)) hA1r1_eq_B1r0
      have hrel1 := congrArg (MvPolynomial.eval (uProf P a' 1)) hA1r1_eq_B1r0
      simp only [map_mul] at hrel0 hrel1
      have hmul : (eval (uProf P a' 0) A₁ * eval (uProf P a' 1) A₁) *
          (eval (uProf P a' 0) r₀ * eval (uProf P a' 1) r₁ -
            eval (uProf P a' 0) r₁ * eval (uProf P a' 1) r₀) = 0 := by
        linear_combination
          eval (uProf P a' 0) A₁ * eval (uProf P a' 0) r₀ * hrel1
          - eval (uProf P a' 1) A₁ * eval (uProf P a' 1) r₀ * hrel0
          + eval (uProf P a' 0) r₀ * eval (uProf P a' 1) r₀ * hcr1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hA1_u0 hA1_u1))
    -- 2-slot sweep of `(Z₃, Z₄)` via `(10011, 01011)` (`es 0, es 1`)!
    have hmob (p : Polynomial K) (α β γ δ : K) (hdet : α * δ - β * γ ≠ 0) (q : Polynomial K)
        (hq : q ≠ 0)
        (hp : ∀ t : K, q.eval t ≠ 0 → α * t + β ≠ 0 → p.eval (-(γ * t + δ) / (α * t + β)) = 0) :
        p = 0 := by
      by_contra hp_ne
      let bad : Finset K := q.roots.toFinset ∪ (Polynomial.C α * Polynomial.X + Polynomial.C β).roots.toFinset
      let f : K → K := fun t ↦ -(γ * t + δ) / (α * t + β)
      have hlin_ne : Polynomial.C α * Polynomial.X + Polynomial.C β ≠ 0 := by
        intro h0
        have hc0 := congrArg (fun r : Polynomial K ↦ r.coeff 0) h0
        have hc1 := congrArg (fun r : Polynomial K ↦ r.coeff 1) h0
        simp at hc0 hc1; exact hdet (by rw [hc0, hc1]; ring)
      have hgood (t : K) (ht : t ∉ bad) : q.eval t ≠ 0 ∧ α * t + β ≠ 0 := by
        have h1 : t ∉ q.roots.toFinset := fun h ↦ ht (Finset.mem_union_left _ h)
        have h2 : t ∉ (Polynomial.C α * Polynomial.X + Polynomial.C β).roots.toFinset :=
          fun h ↦ ht (Finset.mem_union_right _ h)
        refine ⟨fun h0 ↦ h1 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq).mpr h0)),
          fun h0 ↦ h2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hlin_ne).mpr ?_))⟩
        simpa using h0
      have hinj : Set.InjOn f {t : K | t ∉ bad} := by
        intro t₁ ht₁ t₂ ht₂ heq
        have hd₁ := (hgood t₁ ht₁).2; have hd₂ := (hgood t₂ ht₂).2
        dsimp only [f] at heq
        have hcross : -(γ * t₁ + δ) * (α * t₂ + β) = -(γ * t₂ + δ) * (α * t₁ + β) := by
          rw [div_eq_div_iff hd₁ hd₂] at heq; exact heq
        have hfac : (α * δ - β * γ) * (t₁ - t₂) = 0 := by linear_combination hcross
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hdet)
      have hsub : f '' {t : K | t ∉ bad} ⊆ (p.roots.toFinset : Set K) := by
        rintro z ⟨t, ht, rfl⟩
        have hg := hgood t ht
        exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne).mpr (hp t hg.1 hg.2)))
      exact (((Set.infinite_univ.sdiff (Finset.finite_toSet bad)).mono (fun _ ht ↦ And.right ht)).image hinj)
        ((Finset.finite_toSet p.roots.toFinset).subset hsub)
    let toUni (a : InitialData 4 K) (v : InitialVertex 4) (S : MvPolynomial (InitialVertex 4) K) :
        Polynomial K :=
      aeval (fun w ↦ if w = v then Polynomial.X else Polynomial.C (a w)) S
    have hev_toUni (a : InitialData 4 K) (v : InitialVertex 4) (S : MvPolynomial (InitialVertex 4) K)
        (t : K) : (toUni a v S).eval t = eval (update a v t) S := by
      dsimp only [toUni]
      induction S using MvPolynomial.induction_on with
      | C c => simp
      | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
      | mul_X p₁ w hp₁ =>
        simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]
        by_cases hw : w = v
        · subst hw; simp
        · simp [hw]
    have hH0₀_upd (a : InitialData 4 K) (j : Fin 2) (t : K) : eval (update a (es j) t) H0₀ = eval a H0₀ :=
      eval_congr_vars fun w hw ↦
        (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact hes_not_H0 j (vars_evalZeroVar_subset x0 H0 hw))
    have hH0₁_upd (a : InitialData 4 K) (j : Fin 2) (t : K) : eval (update a (es j) t) H0₁ = eval a H0₁ :=
      eval_congr_vars fun w hw ↦
        (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact hes_not_H0 j (vars_pderiv_subset x0 H0 hw))
    -- In `uProf P a' 0` and `uProf P a' 1`, `r₀, r₁` ONLY depend on `{u₁, w₁₂, w₁₃, w₀₁, y₂, y₃}`!
    have hev_r_upd (u : Fin 5) (hu : u = 0 ∨ u = 1) (b' : InitialData 4 K) (j : Fin 2) (t : K)
        (S : MvPolynomial NonTop4 K) (hS : S.vars ⊆ r₀.vars ∪ r₁.vars) :
        eval (uProf P (update b' (es j) t) u) S =
          eval (update (uProf P b' u) (if j = 0 then w3Sub 2 else w3Sub 3)
            (lowerZ P id (update b' (es j) t) (rs j))) S := by
      refine eval_congr_vars fun w hw ↦ ?_
      have hwb := hr_bit1 w (hS hw)
      have hw6 : w = w1Sub 1 ∨ w = w2Sub 1 2 (by decide) ∨ w = w2Sub 1 3 (by decide) ∨
          w = w2Sub 0 1 (by decide) ∨ w = w3Sub 2 ∨ w = w3Sub 3 :=
        (by decide : ∀ w' : NonTop4, (w'.1 1 = true ∧ w' ≠ w3Sub 0) →
          w' = w1Sub 1 ∨ w' = w2Sub 1 2 (by decide) ∨ w' = w2Sub 1 3 (by decide) ∨
          w' = w2Sub 0 1 (by decide) ∨ w' = w3Sub 2 ∨ w' = w3Sub 3) w hwb
      have he_eq : es j = lowerInitSub (rs j) (ss j) := by fin_cases j <;> decide
      rcases hw6 with rfl | rfl | rfl | rfl | rfl | rfl
      · -- `u₁` (direct coord, `≠ es j`)
        have hlt : Cube.weight (Fin.insertNth u true (w1Sub 1).1) < 4 := by rcases hu with rfl | rfl <;> decide
        have hne_s : w1Sub 1 ≠ (if j = 0 then w3Sub 2 else w3Sub 3) := by fin_cases j <;> decide
        have hne_e : (⟨Fin.insertNth u true (w1Sub 1).1, hlt⟩ : InitialVertex 4) ≠ es j := fun h1 ↦
          (by decide : ∀ u' : Fin 5, (u' = 0 ∨ u' = 1) → ∀ j' : Fin 2,
            Fin.insertNth (α := fun _ ↦ Bool) u' true (w1Sub 1).1 ≠ (es j').1) u hu j (congrArg Subtype.val h1)
        rw [uProf_of_lt P _ u _ hlt, update_of_ne hne_e, update_of_ne hne_s, uProf_of_lt P _ u _ hlt]
      · -- `w₁₂`
        have hlt : Cube.weight (Fin.insertNth u true (w2Sub 1 2 (by decide)).1) < 4 := by rcases hu with rfl | rfl <;> decide
        have hne_s : w2Sub 1 2 (by decide) ≠ (if j = 0 then w3Sub 2 else w3Sub 3) := by fin_cases j <;> decide
        have hne_e : (⟨Fin.insertNth u true (w2Sub 1 2 (by decide)).1, hlt⟩ : InitialVertex 4) ≠ es j := fun h1 ↦
          (by decide : ∀ u' : Fin 5, (u' = 0 ∨ u' = 1) → ∀ j' : Fin 2,
            Fin.insertNth (α := fun _ ↦ Bool) u' true (w2Sub 1 2 (by decide)).1 ≠ (es j').1) u hu j (congrArg Subtype.val h1)
        rw [uProf_of_lt P _ u _ hlt, update_of_ne hne_e, update_of_ne hne_s, uProf_of_lt P _ u _ hlt]
      · -- `w₁₃`
        have hlt : Cube.weight (Fin.insertNth u true (w2Sub 1 3 (by decide)).1) < 4 := by rcases hu with rfl | rfl <;> decide
        have hne_s : w2Sub 1 3 (by decide) ≠ (if j = 0 then w3Sub 2 else w3Sub 3) := by fin_cases j <;> decide
        have hne_e : (⟨Fin.insertNth u true (w2Sub 1 3 (by decide)).1, hlt⟩ : InitialVertex 4) ≠ es j := fun h1 ↦
          (by decide : ∀ u' : Fin 5, (u' = 0 ∨ u' = 1) → ∀ j' : Fin 2,
            Fin.insertNth (α := fun _ ↦ Bool) u' true (w2Sub 1 3 (by decide)).1 ≠ (es j').1) u hu j (congrArg Subtype.val h1)
        rw [uProf_of_lt P _ u _ hlt, update_of_ne hne_e, update_of_ne hne_s, uProf_of_lt P _ u _ hlt]
      · -- `w₀₁`
        have hlt : Cube.weight (Fin.insertNth u true (w2Sub 0 1 (by decide)).1) < 4 := by rcases hu with rfl | rfl <;> decide
        have hne_s : w2Sub 0 1 (by decide) ≠ (if j = 0 then w3Sub 2 else w3Sub 3) := by fin_cases j <;> decide
        have hne_e : (⟨Fin.insertNth u true (w2Sub 0 1 (by decide)).1, hlt⟩ : InitialVertex 4) ≠ es j := fun h1 ↦
          (by decide : ∀ u' : Fin 5, (u' = 0 ∨ u' = 1) → ∀ j' : Fin 2,
            Fin.insertNth (α := fun _ ↦ Bool) u' true (w2Sub 0 1 (by decide)).1 ≠ (es j').1) u hu j (congrArg Subtype.val h1)
        rw [uProf_of_lt P _ u _ hlt, update_of_ne hne_e, update_of_ne hne_s, uProf_of_lt P _ u _ hlt]
      · -- `y₂` (`= upSlot u 3`)
        have hup3 : w3Sub 2 = upSlot u 3 := by rcases hu with rfl | rfl <;> decide
        have h3u : (3 : Fin 5) ≠ u := by rcases hu with rfl | rfl <;> decide
        fin_cases j
        · dsimp only; simp only [Fin.mk_zero, ite_true]; rw [update_self, hup3, uProf_upSlot P _ h3u]; rfl
        · dsimp only; rw [ite_eq_right (by decide), update_of_ne (by decide : w3Sub 2 ≠ w3Sub 3), hup3,
            uProf_upSlot P _ h3u, uProf_upSlot P _ h3u]
          change lowerZ P id (update b' (es 1) t) 3 = lowerZ P id b' 3
          unfold lowerZ; simp only [Function.comp_id]
          have he3 : (es 1).1 3 = true := by decide
          have hA : eval (update b' (es 1) t) (lowerA4 (polyFn P) 3) = eval b' (lowerA4 (polyFn P) 3) := by
            rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename]
            refine eval_congr_vars fun s _ ↦ ?_
            dsimp only [Function.comp_apply]
            refine update_of_ne (fun h1 ↦ ?_) t b'
            have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 3) h1
            rw [lowerInitSub_bit_self 3 s, he3] at hb; exact (fun h ↦ Bool.noConfusion h) hb
          have hB : eval (update b' (es 1) t) (lowerB4 (polyFn P) 3) = eval b' (lowerB4 (polyFn P) 3) := by
            rw [lowerB4_eq_rename_topBSub hMA, eval_rename, eval_rename]
            refine eval_congr_vars fun s _ ↦ ?_
            dsimp only [Function.comp_apply]
            refine update_of_ne (fun h1 ↦ ?_) t b'
            have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 3) h1
            rw [lowerInitSub_bit_self 3 s, he3] at hb; exact (fun h ↦ Bool.noConfusion h) hb
          rw [hA, hB]
      · -- `y₃` (`= upSlot u 4`)
        have hup4 : w3Sub 3 = upSlot u 4 := by rcases hu with rfl | rfl <;> decide
        have h4u : (4 : Fin 5) ≠ u := by rcases hu with rfl | rfl <;> decide
        fin_cases j
        · dsimp only; simp only [Fin.mk_zero, ite_true]; rw [update_of_ne (by decide : w3Sub 3 ≠ w3Sub 2), hup4,
            uProf_upSlot P _ h4u, uProf_upSlot P _ h4u]
          change lowerZ P id (update b' (es 0) t) 4 = lowerZ P id b' 4
          unfold lowerZ; simp only [Function.comp_id]
          have he4 : (es 0).1 4 = true := by decide
          have hA : eval (update b' (es 0) t) (lowerA4 (polyFn P) 4) = eval b' (lowerA4 (polyFn P) 4) := by
            rw [lowerA4_eq_rename_topASub hMA, eval_rename, eval_rename]
            refine eval_congr_vars fun s _ ↦ ?_
            dsimp only [Function.comp_apply]
            refine update_of_ne (fun h1 ↦ ?_) t b'
            have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 4) h1
            rw [lowerInitSub_bit_self 4 s, he4] at hb; exact (fun h ↦ Bool.noConfusion h) hb
          have hB : eval (update b' (es 0) t) (lowerB4 (polyFn P) 4) = eval b' (lowerB4 (polyFn P) 4) := by
            rw [lowerB4_eq_rename_topBSub hMA, eval_rename, eval_rename]
            refine eval_congr_vars fun s _ ↦ ?_
            dsimp only [Function.comp_apply]
            refine update_of_ne (fun h1 ↦ ?_) t b'
            have hb := congrArg (fun x : InitialVertex 4 ↦ x.1 4) h1
            rw [lowerInitSub_bit_self 4 s, he4] at hb; exact (fun h ↦ Bool.noConfusion h) hb
          rw [hA, hB]
        · dsimp only; rw [ite_eq_right (by decide), update_self, hup4, uProf_upSlot P _ h4u]; rfl
    -- Sweep `j = 1` (`y₃ = z₄`), then `j = 0` (`y₂ = z₃`)!
    have hsweep_pair (a : InitialData 4 K) (haQ : eval a Qp ≠ 0) (z₃ z₄ : K) :
        let a' := update a x0 (-eval a H0₀ / eval a H0₁)
        let f₀ := update (update (uProf P a' 0) (w3Sub 2) z₃) (w3Sub 3) z₄
        let f₁ := update (update (uProf P a' 1) (w3Sub 2) z₃) (w3Sub 3) z₄
        eval f₀ r₀ * eval f₁ r₁ = eval f₀ r₁ * eval f₁ r₀ := by
      have h1step (j : Fin 2) (b : InitialData 4 K) (hbQ : eval b Qp ≠ 0)
          (s₀ s₁ t₀ t₁ : MvPolynomial NonTop4 K)
          (hs : s₀.vars ⊆ r₀.vars ∪ r₁.vars ∧ s₁.vars ⊆ r₀.vars ∪ r₁.vars ∧
                t₀.vars ⊆ r₀.vars ∪ r₁.vars ∧ t₁.vars ⊆ r₀.vars ∪ r₁.vars)
          (hrel : ∀ t : K, eval (update b (es j) t) Qp ≠ 0 →
            let b't := update (update b (es j) t) x0 (-eval (update b (es j) t) H0₀ / eval (update b (es j) t) H0₁)
            eval (uProf P b't 0) s₀ * eval (uProf P b't 1) s₁ =
              eval (uProf P b't 0) t₀ * eval (uProf P b't 1) t₁) (z : K) :
          let b' := update b x0 (-eval b H0₀ / eval b H0₁)
          let wj := if j = 0 then w3Sub 2 else w3Sub 3
          eval (update (uProf P b' 0) wj z) s₀ * eval (update (uProf P b' 1) wj z) s₁ =
            eval (update (uProf P b' 0) wj z) t₀ * eval (update (uProf P b' 1) wj z) t₁ := by
        set b' := update b x0 (-eval b H0₀ / eval b H0₁)
        set wj := if j = 0 then w3Sub 2 else w3Sub 3
        have hbQ' : (eval b H0₁ * eval b (ratSubClear H0₀ H0₁ x0 (D0.degreeOf x0) D0)) *
            (∏ j : Fin 2, eval b (ratSubClear H0₀ H0₁ x0
              ((rename (lowerInitSub (rs j)) (wronskianSub P (ss j))).degreeOf x0)
              (rename (lowerInitSub (rs j)) (wronskianSub P (ss j))))) ≠ 0 := by
          simpa only [Qp, map_mul, map_prod] using hbQ
        have hbH0₁ : eval b H0₁ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hbQ')
        have hbWcl := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hbQ') j (Finset.mem_univ j)
        rw [eval_ratSubClear H0₀ H0₁ x0 le_rfl b hbH0₁] at hbWcl
        have hbW_ne : eval b' (rename (lowerInitSub (rs j)) (wronskianSub P (ss j))) ≠ 0 :=
          right_ne_zero_of_mul hbWcl
        have he_eq : es j = lowerInitSub (rs j) (ss j) := by fin_cases j <;> decide
        set α := eval (b' ∘ lowerInitSub (rs j)) (pderiv (ss j) (topASub P))
        set β := eval (b' ∘ lowerInitSub (rs j)) (evalZeroVar (ss j) (topASub P))
        set γ := eval (b' ∘ lowerInitSub (rs j)) (pderiv (ss j) (topBSub P))
        set δ := eval (b' ∘ lowerInitSub (rs j)) (evalZeroVar (ss j) (topBSub P))
        have hdet : α * δ - β * γ ≠ 0 := by
          have hW_eq : eval b' (rename (lowerInitSub (rs j)) (wronskianSub P (ss j))) = α * δ - β * γ := by
            rw [eval_rename, wronskianSub, map_sub, map_mul, map_mul]
            have hAev := congrArg (MvPolynomial.eval (b' ∘ lowerInitSub (rs j)))
              (eq_X_mul_pderiv_add_evalZeroVar (hAdeg (ss j)))
            have hBev := congrArg (MvPolynomial.eval (b' ∘ lowerInitSub (rs j)))
              (eq_X_mul_pderiv_add_evalZeroVar (hBdeg (ss j)))
            simp only [map_add, map_mul, eval_X] at hAev hBev; rw [hAev, hBev]; ring
          rwa [← hW_eq]
        let q : Polynomial K := toUni b (es j) Qp
        have hq_ne : q ≠ 0 := fun h0 ↦ hbQ (by
          have hev := congrArg (Polynomial.eval (b (es j))) h0
          rw [Polynomial.eval_zero, hev_toUni, update_eq_self] at hev; exact hev)
        let toP (u : Fin 5) (S : MvPolynomial NonTop4 K) : Polynomial K :=
          aeval (fun w ↦ if w = wj then Polynomial.X else Polynomial.C (uProf P b' u w)) S
        have hev_toP (u : Fin 5) (S : MvPolynomial NonTop4 K) (zv : K) :
            (toP u S).eval zv = eval (update (uProf P b' u) wj zv) S := by
          dsimp only [toP]
          induction S using MvPolynomial.induction_on with
          | C c => simp
          | add p₁ p₂ hp₁ hp₂ => simp only [map_add, Polynomial.eval_add, hp₁, hp₂]
          | mul_X p₁ w hp₁ =>
            simp only [map_mul, aeval_X, Polynomial.eval_mul, hp₁, eval_X]
            by_cases hw : w = wj
            · subst hw; simp
            · simp [hw]
        let p : Polynomial K := toP 0 s₀ * toP 1 s₁ - toP 0 t₀ * toP 1 t₁
        have hp0 : p = 0 := hmob p α β γ δ hdet q hq_ne fun t hqt _ ↦ by
          rw [hev_toUni] at hqt
          have hb't : update (update b (es j) t) x0
              (-eval (update b (es j) t) H0₀ / eval (update b (es j) t) H0₁) = update b' (es j) t := by
            rw [hH0₀_upd b j t, hH0₁_upd b j t, update_comm (hes_ne_x0 j)]
          have hcomp : update b' (es j) t ∘ lowerInitSub (rs j) = update (b' ∘ lowerInitSub (rs j)) (ss j) t := by
            funext w
            by_cases hw : w = ss j
            · subst hw; rw [comp_apply, ← he_eq, update_self, update_self]
            · rw [comp_apply, update_of_ne (fun he ↦ hw (lowerInitSub_injective (rs j) (he.trans he_eq))),
                update_of_ne hw, comp_apply]
          have hAt : eval (update b' (es j) t) (lowerA4 (polyFn P) (rs j)) = α * t + β := by
            rw [lowerA4_eq_rename_topASub hMA, eval_rename, hcomp]
            have h1 := congrArg (MvPolynomial.eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t))
              (eq_X_mul_pderiv_add_evalZeroVar (hAdeg (ss j)))
            simp only [map_add, map_mul, eval_X, update_self] at h1
            have hpd : eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t) (pderiv (ss j) (topASub P)) = α :=
              eval_congr_vars fun w hw ↦
                (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hAdeg (ss j)) hw)
            have hez : eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t) (evalZeroVar (ss j) (topASub P)) = β :=
              eval_congr_vars fun w hw ↦
                (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar (ss j) (topASub P) hw)
            rw [h1, hpd, hez]; ring
          have hBt : eval (update b' (es j) t) (lowerB4 (polyFn P) (rs j)) = γ * t + δ := by
            rw [lowerB4_eq_rename_topBSub hMA, eval_rename, hcomp]
            have h1 := congrArg (MvPolynomial.eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t))
              (eq_X_mul_pderiv_add_evalZeroVar (hBdeg (ss j)))
            simp only [map_add, map_mul, eval_X, update_self] at h1
            have hpd : eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t) (pderiv (ss j) (topBSub P)) = γ :=
              eval_congr_vars fun w hw ↦
                (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_pderiv_of_degreeOf_le_one (hBdeg (ss j)) hw)
            have hez : eval (update (b' ∘ lowerInitSub (rs j)) (ss j) t) (evalZeroVar (ss j) (topBSub P)) = δ :=
              eval_congr_vars fun w hw ↦
                (by apply update_of_ne; intro h_u; rw [h_u] at hw; exact notMem_vars_evalZeroVar (ss j) (topBSub P) hw)
            rw [h1, hpd, hez]; ring
          have hZ_eq : lowerZ P id (update b' (es j) t) (rs j) = -(γ * t + δ) / (α * t + β) := by
            unfold lowerZ; simp only [Function.comp_id]; rw [hAt, hBt]
          have hrt := hrel t hqt; dsimp only at hrt; rw [hb't] at hrt
          rw [hev_r_upd 0 (Or.inl rfl) b' j t s₀ hs.1, hev_r_upd 1 (Or.inr rfl) b' j t s₁ hs.2.1,
            hev_r_upd 0 (Or.inl rfl) b' j t t₀ hs.2.2.1, hev_r_upd 1 (Or.inr rfl) b' j t t₁ hs.2.2.2,
            hZ_eq] at hrt
          dsimp only [p]; simp only [Polynomial.eval_sub, Polynomial.eval_mul, hev_toP]
          exact sub_eq_zero.mpr hrt
        have hev := congrArg (Polynomial.eval z) hp0
        dsimp only [p] at hev; simp only [Polynomial.eval_zero, Polynomial.eval_sub, Polynomial.eval_mul, hev_toP] at hev
        exact sub_eq_zero.mp hev
      have hstep1 (b : InitialData 4 K) (hbQ : eval b Qp ≠ 0) :
          let b' := update b x0 (-eval b H0₀ / eval b H0₁)
          eval (update (uProf P b' 0) (w3Sub 3) z₄) r₀ * eval (update (uProf P b' 1) (w3Sub 3) z₄) r₁ =
            eval (update (uProf P b' 0) (w3Sub 3) z₄) r₁ * eval (update (uProf P b' 1) (w3Sub 3) z₄) r₀ := by
        simpa using h1step 1 b hbQ r₀ r₁ r₁ r₀
          ⟨Finset.subset_union_left, Finset.subset_union_right, Finset.subset_union_right, Finset.subset_union_left⟩
          (fun t ht ↦ hrel_at (update b (es 1) t) ht) z₄
      let sub4 (S : MvPolynomial NonTop4 K) : MvPolynomial NonTop4 K := aeval (update X (w3Sub 3) (C z₄)) S
      have hev_sub4 (S : MvPolynomial NonTop4 K) (f : NonTop4 → K) :
          eval f (sub4 S) = eval (update f (w3Sub 3) z₄) S := by
        dsimp only [sub4]
        induction S using MvPolynomial.induction_on with
        | C c => simp
        | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
        | mul_X p₁ w hp₁ =>
          simp only [map_mul, aeval_X, eval_X, hp₁]
          by_cases hw : w = w3Sub 3
          · subst hw; simp
          · simp [hw]
      have hvars_sub4 (S : MvPolynomial NonTop4 K) : (sub4 S).vars ⊆ S.vars := by
        intro w hw
        have h1 := vars_aeval (update X (w3Sub 3) (C z₄)) S hw
        rw [Finset.mem_biUnion] at h1
        obtain ⟨u, huS, hwu⟩ := h1
        by_cases hu3 : u = w3Sub 3
        · subst hu3; simp at hwu
        · rw [update_of_ne hu3, vars_X, Finset.mem_singleton] at hwu; rwa [hwu]
      have hstep0 := h1step 0 a haQ (sub4 r₀) (sub4 r₁) (sub4 r₁) (sub4 r₀)
        ⟨(hvars_sub4 r₀).trans Finset.subset_union_left, (hvars_sub4 r₁).trans Finset.subset_union_right,
          (hvars_sub4 r₁).trans Finset.subset_union_right, (hvars_sub4 r₀).trans Finset.subset_union_left⟩
        (fun t ht ↦ by simp only [hev_sub4]; exact hstep1 (update a (es 0) t) ht) z₃
      dsimp only at hstep0; rw [ite_eq_left rfl, hev_sub4, hev_sub4, hev_sub4, hev_sub4] at hstep0; exact hstep0
    -- For any `v ∈ {u₁, w₁₂, w₁₃}`, kill `v` from `r₀, r₁` using `hsweep_pair`!
    -- Pick a witness `a₀` with `eval a₀ Qp ≠ 0`, then vary the 7 independent coordinates
    -- `00101, 01101, 10101` (`u₁, w₁₂, w₁₃` of `U₀`), `00110, 01110, 10110` (`u₁, w₁₂, w₁₃` of `U₁`),
    -- `00111` (`w₀₁` of `U₀, U₁`)! NONE of these 7 coordinates appear in `H0` (`bit 0 = bit 1 = 0`)!
    have hkill_u (v : NonTop4) (hv3 : v = w1Sub 1 ∨ v = w2Sub 1 2 (by decide) ∨ v = w2Sub 1 3 (by decide)) :
        v ∉ r₀.vars ∧ v ∉ r₁.vars := by
      refine notMem_vars_of_coprime_wron_zero hr0_ne hr_cop (hr_deg.1 v) (hr_deg.2 v) ?_
      obtain ⟨a₀, ha₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hQp_ne
      -- Map `(f : NonTop4 → K, t : K)` into `InitialData 4 K` setting:
      -- `00101, 01101, 10101` to `f(u₁), f(w₁₂), f(w₁₃)`,
      -- `00110, 01110, 10110` to `(update f v t)(u₁), (update f v t)(w₁₂), (update f v t)(w₁₃)`,
      -- `00111` to `f(w₀₁)`, and all other coordinates to `a₀`!
      let pv0 (w : NonTop4) (hw : Cube.weight (Fin.insertNth (0 : Fin 5) true w.1) < 4) : InitialVertex 4 :=
        ⟨Fin.insertNth 0 true w.1, hw⟩
      let pv1 (w : NonTop4) (hw : Cube.weight (Fin.insertNth (1 : Fin 5) true w.1) < 4) : InitialVertex 4 :=
        ⟨Fin.insertNth 1 true w.1, hw⟩
      let c0_u1 : InitialVertex 4 := ⟨Fin.insertNth 0 true (w1Sub 1).1, by decide⟩
      let c0_12 : InitialVertex 4 := ⟨Fin.insertNth 0 true (w2Sub 1 2 (by decide)).1, by decide⟩
      let c0_13 : InitialVertex 4 := ⟨Fin.insertNth 0 true (w2Sub 1 3 (by decide)).1, by decide⟩
      let c1_u1 : InitialVertex 4 := ⟨Fin.insertNth 1 true (w1Sub 1).1, by decide⟩
      let c1_12 : InitialVertex 4 := ⟨Fin.insertNth 1 true (w2Sub 1 2 (by decide)).1, by decide⟩
      let c1_13 : InitialVertex 4 := ⟨Fin.insertNth 1 true (w2Sub 1 3 (by decide)).1, by decide⟩
      let c_01 : InitialVertex 4 := ⟨Fin.insertNth 0 true (w2Sub 0 1 (by decide)).1, by decide⟩
      let emb7 (f : NonTop4 → K) (t : K) : InitialData 4 K := fun x ↦
        if x = c0_u1 then f (w1Sub 1)
        else if x = c0_12 then f (w2Sub 1 2 (by decide))
        else if x = c0_13 then f (w2Sub 1 3 (by decide))
        else if x = c1_u1 then update f v t (w1Sub 1)
        else if x = c1_12 then update f v t (w2Sub 1 2 (by decide))
        else if x = c1_13 then update f v t (w2Sub 1 3 (by decide))
        else if x = c_01 then f (w2Sub 0 1 (by decide))
        else a₀ x
      -- Fix a value `t₀` and build a polynomial `Qp_f : MvPolynomial NonTop4 K` for `emb7 f (f v)`!
      -- Wait: even simpler! Just vary `t` along a single variable `X v`? No, set `t := a₀ (c1_v)` or use a fresh `f`!
      -- Actually `emb7` with `t = f v + 1`! Check if `Qp` is nonzero at `(f₀, t₀)` where `f₀` reads `a₀` on `c0_*` and `c_01`,
      -- AND `t₀ = a₀ c1_v`! Then vary `t` in a 1-variable polynomial!
      let Q_poly (t : K) : MvPolynomial NonTop4 K :=
        aeval (fun x : InitialVertex 4 ↦
          if x = c0_u1 then X (w1Sub 1)
          else if x = c0_12 then X (w2Sub 1 2 (by decide))
          else if x = c0_13 then X (w2Sub 1 3 (by decide))
          else if x = c1_u1 then if v = w1Sub 1 then C t else X (w1Sub 1)
          else if x = c1_12 then if v = w2Sub 1 2 (by decide) then C t else X (w2Sub 1 2 (by decide))
          else if x = c1_13 then if v = w2Sub 1 3 (by decide) then C t else X (w2Sub 1 3 (by decide))
          else if x = c_01 then X (w2Sub 0 1 (by decide))
          else C (a₀ x)) Qp
      -- Wait: if `c1_u1 = a₀ c1_u1` and `c0_u1 = a₀ c0_u1` are DIFFERENT in `a₀`, then `f` can't set both `c0_u1` and `c1_u1` to `f u₁`!
      -- SO instead set `c1_u1, c1_12, c1_13` to `f (w1Sub 1), ...` only for `w ≠ v`? No: just set `c1_w` to `f w` when `w ≠ v`?
      -- Even better: for `w ≠ v`, set `c1_w := a₀ c1_w`? No, we want `U₁` to EQUAL `update f v t` on ALL 6 vars!
      -- Just make `Qp_2 : MvPolynomial (NonTop4 ⊕ Unit) K`? NO, even simpler:
      -- `f` ALREADY has unused variables (like `w0Sub`!) that do NOT appear in `r₀, r₁`!
      -- Set `c0_u1, c0_12, c0_13, c_01` to `X u₁, X w₁₂, X w₁₃, X w₀₁`, AND set `c1_u1, c1_12, c1_13` to `X u₀, X w₀₂, X w₀₃`!
      -- WAIT A SECOND! Setting `c1_u1, c1_12, c1_13` to `X u₀, X w₀₂, X w₀₃` makes `Qp_on_f ≠ 0` TRIVIALLY (`a₀` is in the image!),
      -- AND gives `r₀(f) * r₁(f') = r₁(f) * r₀(f')` on a Zariski open of `NonTop4 → K`, which is a POLYNOMIAL identity on ALL `NonTop4 → K`!
      -- THEN specialize `f u₀ := f u₁`, `f w₀₂ := f w₁₂`, `f w₀₃ := f w₁₃` except at `v`! GENIUS!!
      let Q_on_f : MvPolynomial NonTop4 K :=
        aeval (fun x : InitialVertex 4 ↦
          if x = c0_u1 then X (w1Sub 1)
          else if x = c0_12 then X (w2Sub 1 2 (by decide))
          else if x = c0_13 then X (w2Sub 1 3 (by decide))
          else if x = c1_u1 then X (w1Sub 0)
          else if x = c1_12 then X (w2Sub 0 2 (by decide))
          else if x = c1_13 then X (w2Sub 0 3 (by decide))
          else if x = c_01 then X (w2Sub 0 1 (by decide))
          else C (a₀ x)) Qp
      let embF (f : NonTop4 → K) : InitialData 4 K := fun x ↦
        if x = c0_u1 then f (w1Sub 1)
        else if x = c0_12 then f (w2Sub 1 2 (by decide))
        else if x = c0_13 then f (w2Sub 1 3 (by decide))
        else if x = c1_u1 then f (w1Sub 0)
        else if x = c1_12 then f (w2Sub 0 2 (by decide))
        else if x = c1_13 then f (w2Sub 0 3 (by decide))
        else if x = c_01 then f (w2Sub 0 1 (by decide))
        else a₀ x
      have hev_QF (f : NonTop4 → K) : eval f Q_on_f = eval (embF f) Qp := by
        dsimp only [Q_on_f, embF]
        induction Qp using MvPolynomial.induction_on with
        | C c => simp
        | add p₁ p₂ hp₁ hp₂ => simp only [map_add, hp₁, hp₂]
        | mul_X p₁ x hp₁ =>
          simp only [map_mul, aeval_X, eval_X, hp₁]
          congr 1
          split_ifs <;> simp only [eval_X, eval_C]
      have hQF_ne : Q_on_f ≠ 0 := by
        intro h0
        let f₀ : NonTop4 → K := fun w ↦
          if w = w1Sub 1 then a₀ c0_u1
          else if w = w2Sub 1 2 (by decide) then a₀ c0_12
          else if w = w2Sub 1 3 (by decide) then a₀ c0_13
          else if w = w1Sub 0 then a₀ c1_u1
          else if w = w2Sub 0 2 (by decide) then a₀ c1_12
          else if w = w2Sub 0 3 (by decide) then a₀ c1_13
          else if w = w2Sub 0 1 (by decide) then a₀ c_01
          else 0
        have hev := congrArg (MvPolynomial.eval f₀) h0
        rw [map_zero, hev_QF] at hev
        have hemb : embF f₀ = a₀ := by
          funext x; dsimp only [embF, f₀]
          by_cases h1 : x = c0_u1
          · subst h1; simp only [ite_true]
          · rw [ite_eq_right h1]
            by_cases h2 : x = c0_12
            · subst h2; rw [ite_eq_left rfl, ite_eq_right (by decide), ite_eq_left rfl]
            · rw [ite_eq_right h2]
              by_cases h3 : x = c0_13
              · subst h3; rw [ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
              · rw [ite_eq_right h3]
                by_cases h4 : x = c1_u1
                · subst h4; rw [ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
                · rw [ite_eq_right h4]
                  by_cases h5 : x = c1_12
                  · subst h5; rw [ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
                  · rw [ite_eq_right h5]
                    by_cases h6 : x = c1_13
                    · subst h6; rw [ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
                    · rw [ite_eq_right h6]
                      by_cases h7 : x = c_01
                      · subst h7; rw [ite_eq_left rfl, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
                      · rw [ite_eq_right h7]
        rw [hemb] at hev; exact ha₀ hev
      -- Let `swap3 : NonTop4 → NonTop4` swap `{u₁, w₁₂, w₁₃} ↦ {u₀, w₀₂, w₀₃}` and fix `{w₀₁, y₂, y₃}`!
      let swap3 (w : NonTop4) : NonTop4 :=
        if w = w1Sub 1 then w1Sub 0
        else if w = w2Sub 1 2 (by decide) then w2Sub 0 2 (by decide)
        else if w = w2Sub 1 3 (by decide) then w2Sub 0 3 (by decide)
        else w
      have hpoly_id : r₀ * rename swap3 r₁ - r₁ * rename swap3 r₀ = 0 := by
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := Q_on_f) hQF_ne fun f hf ↦ ?_
        rw [hev_QF] at hf
        have hsw := hsweep_pair (embF f) hf (f (w3Sub 2)) (f (w3Sub 3))
        set a' := update (embF f) x0 (-eval (embF f) H0₀ / eval (embF f) H0₁)
        have hx0_b := hH0_bit01 x0 hx0_H0
        have hx0_ne : x0 ≠ c0_u1 ∧ x0 ≠ c0_12 ∧ x0 ≠ c0_13 ∧ x0 ≠ c1_u1 ∧ x0 ≠ c1_12 ∧ x0 ≠ c1_13 ∧ x0 ≠ c_01 := by
          refine ⟨fun h ↦ by have := congrArg (fun z : InitialVertex 4 ↦ z.1 0) h; rw [hx0_b.1] at this; exact absurd this (by decide),
            fun h ↦ by have := congrArg (fun z : InitialVertex 4 ↦ z.1 0) h; rw [hx0_b.1] at this; exact absurd this (by decide),
            fun h ↦ by have := congrArg (fun z : InitialVertex 4 ↦ z.1 0) h; rw [hx0_b.1] at this; exact absurd this (by decide),
            fun h ↦ by have := congrArg (fun z : InitialVertex 4 ↦ z.1 1) h; rw [hx0_b.2] at this; exact absurd this (by decide),
            fun h ↦ by have := congrArg (fun z : InitialVertex 4 ↦ z.1 1) h; rw [hx0_b.2] at this; exact absurd this (by decide),
            fun h ↦ by have := congrArg (fun z : InitialVertex 4 ↦ z.1 1) h; rw [hx0_b.2] at this; exact absurd this (by decide),
            fun h ↦ by have := congrArg (fun z : InitialVertex 4 ↦ z.1 0) h; rw [hx0_b.1] at this; exact absurd this (by decide)⟩
        have hc0 (S : MvPolynomial NonTop4 K) (hS : S.vars ⊆ r₀.vars ∪ r₁.vars) :
            eval (update (update (uProf P a' 0) (w3Sub 2) (f (w3Sub 2))) (w3Sub 3) (f (w3Sub 3))) S = eval f S := by
          refine eval_congr_vars fun w hw ↦ ?_
          have hwb := hr_bit1 w (hS hw)
          have hw6 : w = w1Sub 1 ∨ w = w2Sub 1 2 (by decide) ∨ w = w2Sub 1 3 (by decide) ∨
              w = w2Sub 0 1 (by decide) ∨ w = w3Sub 2 ∨ w = w3Sub 3 :=
            (by decide : ∀ w' : NonTop4, (w'.1 1 = true ∧ w' ≠ w3Sub 0) →
              w' = w1Sub 1 ∨ w' = w2Sub 1 2 (by decide) ∨ w' = w2Sub 1 3 (by decide) ∨
              w' = w2Sub 0 1 (by decide) ∨ w' = w3Sub 2 ∨ w' = w3Sub 3) w hwb
          rcases hw6 with rfl | rfl | rfl | rfl | rfl | rfl
          · rw [update_of_ne (by decide), update_of_ne (by decide), uProf_of_lt P a' 0 _ (by decide)]
            dsimp only [a']; rw [update_of_ne hx0_ne.1.symm]; dsimp only [embF]; rw [ite_eq_left rfl]
          · rw [update_of_ne (by decide), update_of_ne (by decide), uProf_of_lt P a' 0 _ (by decide)]
            dsimp only [a']; rw [update_of_ne hx0_ne.2.1.symm]; dsimp only [embF]
            rw [ite_eq_right (by decide), ite_eq_left rfl]
          · rw [update_of_ne (by decide), update_of_ne (by decide), uProf_of_lt P a' 0 _ (by decide)]
            dsimp only [a']; rw [update_of_ne hx0_ne.2.2.1.symm]; dsimp only [embF]
            rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
          · rw [update_of_ne (by decide), update_of_ne (by decide), uProf_of_lt P a' 0 _ (by decide)]
            dsimp only [a']; rw [update_of_ne hx0_ne.2.2.2.2.2.2.symm]; dsimp only [embF]
            rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
              ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
          · rw [update_of_ne (by decide), update_self]
          · rw [update_self]
        have hc1 (S : MvPolynomial NonTop4 K) (hS : S.vars ⊆ r₀.vars ∪ r₁.vars) :
            eval (update (update (uProf P a' 1) (w3Sub 2) (f (w3Sub 2))) (w3Sub 3) (f (w3Sub 3))) S =
              eval f (rename swap3 S) := by
          rw [eval_rename]
          refine eval_congr_vars fun w hw ↦ ?_
          have hwb := hr_bit1 w (hS hw)
          have hw6 : w = w1Sub 1 ∨ w = w2Sub 1 2 (by decide) ∨ w = w2Sub 1 3 (by decide) ∨
              w = w2Sub 0 1 (by decide) ∨ w = w3Sub 2 ∨ w = w3Sub 3 :=
            (by decide : ∀ w' : NonTop4, (w'.1 1 = true ∧ w' ≠ w3Sub 0) →
              w' = w1Sub 1 ∨ w' = w2Sub 1 2 (by decide) ∨ w' = w2Sub 1 3 (by decide) ∨
              w' = w2Sub 0 1 (by decide) ∨ w' = w3Sub 2 ∨ w' = w3Sub 3) w hwb
          rcases hw6 with rfl | rfl | rfl | rfl | rfl | rfl
          · rw [update_of_ne (by decide), update_of_ne (by decide), uProf_of_lt P a' 1 _ (by decide)]
            dsimp only [a']; rw [update_of_ne hx0_ne.2.2.2.1.symm]; dsimp only [embF, swap3]
            rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]; simp
          · rw [update_of_ne (by decide), update_of_ne (by decide), uProf_of_lt P a' 1 _ (by decide)]
            dsimp only [a']; rw [update_of_ne hx0_ne.2.2.2.2.1.symm]; dsimp only [embF, swap3]
            rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
            simp [show w2Sub 1 2 (by decide) ≠ w1Sub 1 by decide]
          · rw [update_of_ne (by decide), update_of_ne (by decide), uProf_of_lt P a' 1 _ (by decide)]
            dsimp only [a']; rw [update_of_ne hx0_ne.2.2.2.2.2.1.symm]; dsimp only [embF, swap3]
            rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
              ite_eq_right (by decide), ite_eq_left rfl]
            simp [show w2Sub 1 3 (by decide) ≠ w1Sub 1 by decide,
              show w2Sub 1 3 (by decide) ≠ w2Sub 1 2 (by decide) by decide]
          · rw [update_of_ne (by decide), update_of_ne (by decide), uProf_of_lt P a' 1 _ (by decide)]
            have hc_eq : (⟨Fin.insertNth 1 true (w2Sub 0 1 (by decide)).1, by decide⟩ : InitialVertex 4) = c_01 := by decide
            rw [hc_eq]; dsimp only [a']; rw [update_of_ne hx0_ne.2.2.2.2.2.2.symm]; dsimp only [embF, swap3]
            rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide),
              ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
            simp [show w2Sub 0 1 (by decide) ≠ w1Sub 1 by decide,
              show w2Sub 0 1 (by decide) ≠ w2Sub 1 2 (by decide) by decide,
              show w2Sub 0 1 (by decide) ≠ w2Sub 1 3 (by decide) by decide]
          · rw [update_of_ne (by decide), update_self]; dsimp only [swap3]
            simp [show w3Sub 2 ≠ w1Sub 1 by decide, show w3Sub 2 ≠ w2Sub 1 2 (by decide) by decide,
              show w3Sub 2 ≠ w2Sub 1 3 (by decide) by decide]
          · rw [update_self]; dsimp only [swap3]
            simp [show w3Sub 3 ≠ w1Sub 1 by decide, show w3Sub 3 ≠ w2Sub 1 2 (by decide) by decide,
              show w3Sub 3 ≠ w2Sub 1 3 (by decide) by decide]
        dsimp only at hsw
        rw [hc0 r₀ Finset.subset_union_left, hc0 r₁ Finset.subset_union_right,
          hc1 r₀ Finset.subset_union_left, hc1 r₁ Finset.subset_union_right] at hsw
        rw [map_sub, map_mul, map_mul]; exact sub_eq_zero.mpr hsw
      -- Differentiate `hpoly_id` wrt `v` (`v ∉ (rename swap3 _).vars`!) and specialize `u₀ → u₁, w₀₂ → w₁₂, w₀₃ → w₁₃`!
      have hv_not_swap (S : MvPolynomial NonTop4 K) (hS : S.vars ⊆ r₀.vars ∪ r₁.vars) :
          v ∉ (rename swap3 S).vars := fun hm ↦ by
        obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename swap3 S hm)
        have hwb := hr_bit1 w (hS hw)
        rcases hv3 with rfl | rfl | rfl
        · exact (by decide : ∀ w' : NonTop4, (w'.1 1 = true ∧ w' ≠ w3Sub 0) →
            (if w' = w1Sub 1 then w1Sub 0 else if w' = w2Sub 1 2 (by decide) then w2Sub 0 2 (by decide)
              else if w' = w2Sub 1 3 (by decide) then w2Sub 0 3 (by decide) else w') ≠ w1Sub 1) w hwb heq
        · exact (by decide : ∀ w' : NonTop4, (w'.1 1 = true ∧ w' ≠ w3Sub 0) →
            (if w' = w1Sub 1 then w1Sub 0 else if w' = w2Sub 1 2 (by decide) then w2Sub 0 2 (by decide)
              else if w' = w2Sub 1 3 (by decide) then w2Sub 0 3 (by decide) else w') ≠ w2Sub 1 2 (by decide)) w hwb heq
        · exact (by decide : ∀ w' : NonTop4, (w'.1 1 = true ∧ w' ≠ w3Sub 0) →
            (if w' = w1Sub 1 then w1Sub 0 else if w' = w2Sub 1 2 (by decide) then w2Sub 0 2 (by decide)
              else if w' = w2Sub 1 3 (by decide) then w2Sub 0 3 (by decide) else w') ≠ w2Sub 1 3 (by decide)) w hwb heq
      have hpd := congrArg (pderiv v) hpoly_id
      rw [map_zero, map_sub, Derivation.leibniz, Derivation.leibniz,
        pderiv_eq_zero_of_notMem_vars (hv_not_swap r₁ Finset.subset_union_right),
        pderiv_eq_zero_of_notMem_vars (hv_not_swap r₀ Finset.subset_union_left)] at hpd
      simp only [smul_eq_mul, mul_zero, zero_add] at hpd
      let unswap (w : NonTop4) : NonTop4 :=
        if w = w1Sub 0 then w1Sub 1
        else if w = w2Sub 0 2 (by decide) then w2Sub 1 2 (by decide)
        else if w = w2Sub 0 3 (by decide) then w2Sub 1 3 (by decide)
        else w
      have hun_fix (S : MvPolynomial NonTop4 K) (hS : S.vars ⊆ r₀.vars ∪ r₁.vars) :
          rename unswap S = S := by
        have h1 := rename_eq_of_eq_on_vars (f := S) (g₁ := unswap) (g₂ := id) fun w hw ↦
          (by decide : ∀ w' : NonTop4, (w'.1 1 = true ∧ w' ≠ w3Sub 0) →
            (if w' = w1Sub 0 then w1Sub 1 else if w' = w2Sub 0 2 (by decide) then w2Sub 1 2 (by decide)
              else if w' = w2Sub 0 3 (by decide) then w2Sub 1 3 (by decide) else w') = w') w (hr_bit1 w (hS hw))
        rwa [rename_id] at h1
      have hun_swap (S : MvPolynomial NonTop4 K) (hS : S.vars ⊆ r₀.vars ∪ r₁.vars) :
          rename unswap (rename swap3 S) = S := by
        rw [rename_rename]
        have h1 := rename_eq_of_eq_on_vars (f := S) (g₁ := unswap ∘ swap3) (g₂ := id) fun w hw ↦
          (by decide : ∀ w' : NonTop4, (w'.1 1 = true ∧ w' ≠ w3Sub 0) →
            (let s := if w' = w1Sub 1 then w1Sub 0 else if w' = w2Sub 1 2 (by decide) then w2Sub 0 2 (by decide)
              else if w' = w2Sub 1 3 (by decide) then w2Sub 0 3 (by decide) else w'
             if s = w1Sub 0 then w1Sub 1 else if s = w2Sub 0 2 (by decide) then w2Sub 1 2 (by decide)
              else if s = w2Sub 0 3 (by decide) then w2Sub 1 3 (by decide) else s) = w') w (hr_bit1 w (hS hw))
        rwa [rename_id] at h1
      have hres := congrArg (rename unswap) hpd
      rw [map_zero, map_sub, map_mul, map_mul,
        hun_fix (pderiv v r₀) ((vars_pderiv_subset v r₀).trans Finset.subset_union_left),
        hun_fix (pderiv v r₁) ((vars_pderiv_subset v r₁).trans Finset.subset_union_right),
        hun_swap r₁ Finset.subset_union_right, hun_swap r₀ Finset.subset_union_left] at hres
      linear_combination -hres
    intro v hv
    have hwb := hr_bit1 v hv
    have hw6 : v = w1Sub 1 ∨ v = w2Sub 1 2 (by decide) ∨ v = w2Sub 1 3 (by decide) ∨
        v = w2Sub 0 1 (by decide) ∨ v = w3Sub 2 ∨ v = w3Sub 3 :=
      (by decide : ∀ w' : NonTop4, (w'.1 1 = true ∧ w' ≠ w3Sub 0) →
        w' = w1Sub 1 ∨ w' = w2Sub 1 2 (by decide) ∨ w' = w2Sub 1 3 (by decide) ∨
        w' = w2Sub 0 1 (by decide) ∨ w' = w3Sub 2 ∨ w' = w3Sub 3) v hwb
    rcases hw6 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hv (by
        have hnot := hkill_u (w1Sub 1) (Or.inl rfl)
        intro hm; rcases Finset.mem_union.mp hm with h1 | h2
        · exact hnot.1 h1
        · exact hnot.2 h2)
    · exact absurd hv (by
        have hnot := hkill_u (w2Sub 1 2 (by decide)) (Or.inr (Or.inl rfl))
        intro hm; rcases Finset.mem_union.mp hm with h1 | h2
        · exact hnot.1 h1
        · exact hnot.2 h2)
    · exact absurd hv (by
        have hnot := hkill_u (w2Sub 1 3 (by decide)) (Or.inr (Or.inr rfl))
        intro hm; rcases Finset.mem_union.mp hm with h1 | h2
        · exact hnot.1 h1
        · exact hnot.2 h2)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  -- Helper: if `r₀.vars ∪ r₁.vars = ∅`, then `IsBranchII' P`!
  have hconst_of_empty (hempty : r₀.vars ∪ r₁.vars = ∅) : IsBranchII' P := by
    obtain ⟨c₀, hc₀⟩ := exists_C_of_vars_empty (Finset.union_eq_empty.mp hempty).1
    obtain ⟨c₁, hc₁⟩ := exists_C_of_vars_empty (Finset.union_eq_empty.mp hempty).2
    have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ hr0_ne (by rw [hc₀, h0, map_zero])
    refine isBranchII'_of_const_solve_y0 hMA (Or.inl ⟨hA0_ne, -(c₁ / c₀), ?_⟩)
    rw [hA0_eq, hB0_eq]
    have hmul : C c₀ * (X (w3Sub 1) * B₁ - -(C (-(c₁ / c₀)) * (X (w3Sub 1) * A₁))) = 0 := by
      have h1 : A₁ * C c₁ = B₁ * C c₀ := by rwa [hc₀, hc₁] at hA1r1_eq_B1r0
      have h2 : (C c₀ : MvPolynomial NonTop4 K) * C (-(c₁ / c₀)) = -C c₁ := by
        rw [← map_mul, ← map_neg]; congr 1; field_simp [hc₀_ne]
      linear_combination -X (w3Sub 1) * h1 + X (w3Sub 1) * A₁ * h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (by simpa [C_eq_zero] using hc₀_ne))
  by_cases hempty : r₀.vars ∪ r₁.vars = ∅
  · exact hconst_of_empty hempty
  -- Otherwise some `v ∈ {w₀₁, y₂, y₃}` lies in `r₀.vars ∪ r₁.vars`!
  exfalso
  -- Helper linking `v ∈ {w₀₁, y₂, y₃}` in `r₀.vars ∪ r₁.vars` to `{u₁, w₁₃, w₁₂}` in `b₁.vars ∪ b₀₁.vars`!
  have hmem_b_of_r (v w_pre : NonTop4) (hw_pre : w_pre.1 0 = false ∧ w_pre ≠ w3Sub 0)
      (hmap : g0 (uEmbSub 2 w_pre) = v) (hv_in : v ∈ r₀.vars ∪ r₁.vars) :
      w_pre ∈ b₁.vars ∪ b₀₁.vars := by
    have hvR : v ∈ R₀.vars ∨ v ∈ R₁.vars := by
      rcases Finset.mem_union.mp hv_in with h0 | h1
      · left; by_contra hn; exact notMem_vars_of_dvd hR_both_ne.1 ⟨dr, by rw [hR0_fac, mul_comm]⟩ hn h0
      · right; by_contra hn; exact notMem_vars_of_dvd hR_both_ne.2 ⟨dr, by rw [hR1_fac, mul_comm]⟩ hn h1
    rcases hvR with h0 | h1
    · obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename _ b₀₁ (vars_evalZeroVar_subset (w3Sub 0) _ h0))
      have hweq : w = w_pre :=
        hphi_inj 2 (Or.inl rfl) (hb_bit0 w (Finset.mem_union_right _ hw)) hw_pre (heq.trans hmap.symm)
      exact Finset.mem_union_right _ (hweq ▸ hw)
    · obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename _ b₁ (vars_evalZeroVar_subset (w3Sub 0) _ h1))
      have hweq : w = w_pre :=
        hphi_inj 2 (Or.inl rfl) (hb_bit0 w (Finset.mem_union_left _ hw)) hw_pre (heq.trans hmap.symm)
      exact Finset.mem_union_left _ (hweq ▸ hw)
  have hmap_u1 : g0 (uEmbSub 2 (w1Sub 1)) = w2Sub 0 1 (by decide) := by
    rw [show uEmbSub 2 (w1Sub 1) = lowerInitSub 0 (w2Sub 0 1 (by decide)) by decide]
    exact Function.leftInverse_invFun (lowerInitSub_injective 0) _
  have hmap_13 : g0 (uEmbSub 2 (w2Sub 1 3 (by decide))) = w3Sub 2 := by
    rw [show uEmbSub 2 (w2Sub 1 3 (by decide)) = lowerInitSub 0 (w3Sub 2) by decide]
    exact Function.leftInverse_invFun (lowerInitSub_injective 0) _
  have hmap_12 : g0 (uEmbSub 2 (w2Sub 1 2 (by decide))) = w3Sub 3 := by
    rw [show uEmbSub 2 (w2Sub 1 2 (by decide)) = lowerInitSub 0 (w3Sub 3) by decide]
    exact Function.leftInverse_invFun (lowerInitSub_injective 0) _
  -- Case I: `¬ (y₂ ∣ g)` (`evalZeroVar (w3Sub 2) g ≠ 0`) → `kill_var_on_H_cross` on `(2, 4)` or `(2, 3)`!
  by_cases hg_y2 : evalZeroVar (w3Sub 2) g ≠ 0
  · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    rcases hr_sub3 v hv with rfl | rfl | rfl
    · exact kill_var_on_H_cross h hB_fac hg_ne hb₁_ne hb₀₁_ne hg_no0 hg_no1 hb_bit0 hb_cop
        (m := 2) (u := 4) (Or.inl ⟨rfl, rfl⟩)
        (by simpa [show upSlot 0 2 = w3Sub 1 by decide] using hBy1)
        (by simpa [show upSlot 4 2 = w3Sub 2 by decide] using hg_y2) hH2_nd_A0
        (hmem_b_of_r _ (w1Sub 1) (by decide) hmap_u1 hv) (by decide)
    · exact kill_var_on_H_cross h hB_fac hg_ne hb₁_ne hb₀₁_ne hg_no0 hg_no1 hb_bit0 hb_cop
        (m := 2) (u := 3) (Or.inr (Or.inl ⟨rfl, rfl⟩))
        (by simpa [show upSlot 0 2 = w3Sub 1 by decide] using hBy1)
        (by simpa [show upSlot 3 2 = w3Sub 2 by decide] using hg_y2) hH2_nd_A0
        (hmem_b_of_r _ (w2Sub 1 3 (by decide)) (by decide) hmap_13 hv) (by decide)
    · exact kill_var_on_H_cross h hB_fac hg_ne hb₁_ne hb₀₁_ne hg_no0 hg_no1 hb_bit0 hb_cop
        (m := 2) (u := 4) (Or.inl ⟨rfl, rfl⟩)
        (by simpa [show upSlot 0 2 = w3Sub 1 by decide] using hBy1)
        (by simpa [show upSlot 4 2 = w3Sub 2 by decide] using hg_y2) hH2_nd_A0
        (hmem_b_of_r _ (w2Sub 1 2 (by decide)) (by decide) hmap_12 hv) (by decide)
  -- Case II: `y₂ ∣ g` (`evalZeroVar (w3Sub 2) g = 0`, hence `y₂ ∣ B` and `y₂ ∣ B₁`)!
  push Not at hg_y2
  have hBy2 : evalZeroVar (w3Sub 2) (topBSub P) = 0 := by
    rw [hB_fac, map_mul, map_mul, hg_y2, mul_zero, zero_mul]
  have hB1_y2 : evalZeroVar (w3Sub 2) B₁ = 0 := by rw [show B₁ = g * b₁ from rfl, map_mul, hg_y2, zero_mul]
  -- Write `A₁ = q_r * r₀`, `B₁ = q_r * r₁` (`r₀, r₁` coprime!).
  obtain ⟨qr, hA1_qr, hB1_qr⟩ : ∃ qr, A₁ = qr * r₀ ∧ B₁ = qr * r₁ := by
    have hd : r₀ ∣ A₁ :=
      coprime_dvd_of_dvd_mul_right hr_cop ⟨B₁, by rw [hA1r1_eq_B1r0, mul_comm]⟩
    obtain ⟨qr, hqr⟩ := hd
    have hB1 : B₁ = qr * r₁ := by
      have hmul : r₀ * (B₁ - qr * r₁) = 0 := by linear_combination -hA1r1_eq_B1r0 + r₁ * hqr
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hr0_ne)
    exact ⟨qr, by rw [hqr, mul_comm], hB1⟩
  have hqr_ne : qr ≠ 0 := left_ne_zero_of_mul (hA1_qr ▸ hA₁_ne)
  -- Helper: `¬ H(L₃) ∣ lowerA4 0`!
  have hH3_nd_A0 : ¬ rename (lowerInitSub 3) H ∣ lowerA4 (polyFn P) 0 := by
    intro hdvd
    obtain ⟨q, hq⟩ := hdvd; rw [lowerA4_eq_rename_topASub hMA] at hq
    have h1 := congrArg (rename g0) hq
    rw [map_mul, rename_rename, rename_rename, hg0, rename_id, AlgHom.id_apply] at h1
    have h2 := congrArg (evalZeroVar (w3Sub 0)) h1
    have hy0_not : w3Sub 0 ∉ (rename (g0 ∘ lowerInitSub 3) H).vars := fun hmem ↦ by
      obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename _ H hmem)
      have hb := (hpsi_bit 3 (Or.inr (Or.inl rfl)) w (hH_bit0 w hw)).2
      dsimp only [Function.comp_apply] at heq
      rw [show dIdx5 0 3 (by decide) = 2 by decide, heq, show (w3Sub 0).1 2 = true by decide] at hb
      exact (fun h ↦ Bool.noConfusion h) hb
    rw [hA0_eq, map_mul, evalZeroVar_eq_self_of_notMem_vars hy0_not] at h2
    have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp (hpsi_H_irr 3 (Or.inr (Or.inl rfl)))
    have hdA1 : rename (g0 ∘ lowerInitSub 3) H ∣ A₁ :=
      (hprime.dvd_or_dvd ⟨evalZeroVar (w3Sub 0) (rename g0 q), h2⟩).resolve_left
        (hpsi_H_ne_X 3 (Or.inr (Or.inl rfl)) (w3Sub 1))
    have hy2_in : w3Sub 2 ∈ (rename (g0 ∘ lowerInitSub 3) H).vars := by
      have hform : rename (g0 ∘ lowerInitSub 3) H = rename (g0 ∘ lowerInitSub 3) b₀₁ * X (w3Sub 2) + rename (g0 ∘ lowerInitSub 3) b₁ := by
        rw [show H = b₀₁ * X (w3Sub 0) + b₁ from rfl, map_add, map_mul, rename_X]
        dsimp only [comp_apply]; rw [hpsi_y0 3 (Or.inr (Or.inl rfl))]; rfl
      have hno0 : w3Sub 2 ∉ (rename (g0 ∘ lowerInitSub 3) b₀₁).vars := fun hmem ↦ by
        obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename _ b₀₁ hmem)
        exact (hb_bit0 w (Finset.mem_union_right _ hw)).2
          (hpsi_inj 3 (Or.inr (Or.inl rfl)) (hb_bit0 w (Finset.mem_union_right _ hw)).1 (by decide)
            (heq.trans (hpsi_y0 3 (Or.inr (Or.inl rfl))).symm))
      have hno1 : w3Sub 2 ∉ (rename (g0 ∘ lowerInitSub 3) b₁).vars := fun hmem ↦ by
        obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename _ b₁ hmem)
        exact (hb_bit0 w (Finset.mem_union_left _ hw)).2
          (hpsi_inj 3 (Or.inr (Or.inl rfl)) (hb_bit0 w (Finset.mem_union_left _ hw)).1 (by decide)
            (heq.trans (hpsi_y0 3 (Or.inr (Or.inl rfl))).symm))
      have hpd : pderiv (w3Sub 2) (rename (g0 ∘ lowerInitSub 3) H) = rename (g0 ∘ lowerInitSub 3) b₀₁ := by
        rw [hform, map_add, Derivation.leibniz, pderiv_X_self,
          pderiv_eq_zero_of_notMem_vars hno0, pderiv_eq_zero_of_notMem_vars hno1]; simp
      by_contra hnot
      have h0 : rename (g0 ∘ lowerInitSub 3) b₀₁ = 0 := by rw [← hpd, pderiv_eq_zero_of_notMem_vars hnot]
      have h1' := congrArg (rename (lowerInitSub 0)) h0; rw [map_zero, rename_rename] at h1'
      have h2' : rename (lowerInitSub 0 ∘ (g0 ∘ lowerInitSub 3)) b₀₁ = rename (lowerInitSub 3) b₀₁ :=
        rename_eq_of_eq_on_vars fun w hw ↦ (hpsi_bit 3 (Or.inr (Or.inl rfl)) w (hb_bit0 w (Finset.mem_union_right _ hw)).1).1
      rw [h2'] at h1'
      exact hb₀₁_ne (rename_injective (lowerInitSub 3) (lowerInitSub_injective 3) (by rw [h1', map_zero]))
    by_cases hA1_y2 : evalZeroVar (w3Sub 2) A₁ = 0
    · have hfac : A₁ = X (w3Sub 2) * pderiv (w3Sub 2) A₁ := by
        have h1' := eq_X_mul_pderiv_add_evalZeroVar (hA₁_deg (w3Sub 2)); rwa [hA1_y2, add_zero] at h1'
      have hd' : rename (g0 ∘ lowerInitSub 3) H ∣ pderiv (w3Sub 2) A₁ :=
        (hprime.dvd_or_dvd (hfac ▸ hdA1)).resolve_left (hpsi_H_ne_X 3 (Or.inr (Or.inl rfl)) (w3Sub 2))
      exact notMem_vars_of_dvd (right_ne_zero_of_mul (hfac ▸ hA₁_ne)) hd'
        (notMem_vars_pderiv_of_degreeOf_le_one (hA₁_deg (w3Sub 2))) hy2_in
    · -- `¬ y₂ ∣ A₁` while `y₂ ∣ B₁ = qr * r₁` ⇒ `y₂ ∣ r₁`, hence `y₂ ∉ qr.vars ∪ r₀.vars` ⇒ `y₂ ∉ A₁.vars`!
      have hqr_y2 : evalZeroVar (w3Sub 2) qr ≠ 0 := fun h0 ↦ hA1_y2 (by rw [hA1_qr, map_mul, h0, zero_mul])
      have hr1_y2 : evalZeroVar (w3Sub 2) r₁ = 0 :=
        (mul_eq_zero.mp (by rw [← map_mul, ← hB1_qr]; exact hB1_y2)).resolve_left hqr_y2
      have hX_r1 : X (w3Sub 2) ∣ r₁ := ⟨pderiv (w3Sub 2) r₁, by
        have h1' := eq_X_mul_pderiv_add_evalZeroVar (hr_deg.2 (w3Sub 2)); rwa [hr1_y2, add_zero] at h1'⟩
      have hno_qr : w3Sub 2 ∉ qr.vars := by
        have hy2_r1 : w3Sub 2 ∈ r₁.vars := by
          by_contra hnot; exact hr1_ne (by rw [← evalZeroVar_eq_self_of_notMem_vars hnot]; exact hr1_y2)
        exact (multiaffine_factor_disjoint_vars hB₁_ne hB₁_deg (by rw [hB1_qr, mul_comm])).2.2 (w3Sub 2) hy2_r1
      -- Since `y₂ ∉ qr.vars` and `y₂ ∈ H3'.vars`, `H3' ∤ qr`, so `H3' ∣ r₀`!
      have hd_r0 : rename (g0 ∘ lowerInitSub 3) H ∣ r₀ :=
        (hprime.dvd_or_dvd (hA1_qr ▸ hdA1)).resolve_left fun hdqr ↦
          notMem_vars_of_dvd hqr_ne hdqr hno_qr hy2_in
      -- Yet `y₂ ∣ r₁ ∣ R₁` ⇒ `w₁₃ ∈ b₁.vars ⊆ H.vars` ⇒ `w₀₃ = ψ₃(w₁₃) ∈ H3'.vars ⊆ r₀.vars`, contradicting `hr_sub3`!
      have hw13_in : w2Sub 1 3 (by decide) ∈ b₁.vars := by
        have hy2_R1 : w3Sub 2 ∈ R₁.vars := by
          by_contra hnot
          have hy2_r1 : w3Sub 2 ∈ r₁.vars := by
            by_contra h0; exact hr1_ne (by
            rw [← evalZeroVar_eq_self_of_notMem_vars h0]; exact hr1_y2)
          exact notMem_vars_of_dvd hR_both_ne.2 ⟨dr, by rw [hR1_fac, mul_comm]⟩ hnot hy2_r1
        obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename _ b₁ (vars_evalZeroVar_subset (w3Sub 0) _ hy2_R1))
        have hweq : w = w2Sub 1 3 (by decide) :=
          hphi_inj 2 (Or.inl rfl) (hb_bit0 w (Finset.mem_union_left _ hw)) (by decide) (heq.trans hmap_13.symm)
        exact hweq ▸ hw
      have hw13_H : w2Sub 1 3 (by decide) ∈ H.vars := by
        have hez : evalZeroVar (w3Sub 0) H = b₁ := by
          rw [show H = b₀₁ * X (w3Sub 0) + b₁ from rfl, map_add, map_mul, evalZeroVar, aeval_X,
            ite_eq_left rfl, mul_zero, zero_add]; exact evalZeroVar_eq_self_of_notMem_vars hb₁_no0
        exact vars_evalZeroVar_subset (w3Sub 0) H (hez ▸ hw13_in)
      have hw03_H3 : w2Sub 0 3 (by decide) ∈ (rename (g0 ∘ lowerInitSub 3) H).vars := by
        have hmap3 : g0 (lowerInitSub 3 (w2Sub 1 3 (by decide))) = w2Sub 0 3 (by decide) := by
          rw [show lowerInitSub 3 (w2Sub 1 3 (by decide)) = lowerInitSub 0 (w2Sub 0 3 (by decide)) by decide]
          exact Function.leftInverse_invFun (lowerInitSub_injective 0) _
        have hmem := (mem_vars_rename_of_injective (lowerInitSub_injective 3) H (w2Sub 1 3 (by decide))).mpr hw13_H
        -- `g0 ∘ lowerInitSub 3` is injective on `H.vars`, so `w₀₃ ∈ (rename ψ₃ H).vars`!
        by_contra hnot
        have h1 : rename (lowerInitSub 0) (rename (g0 ∘ lowerInitSub 3) H) = rename (lowerInitSub 3) H := by
          rw [rename_rename]
          exact rename_eq_of_eq_on_vars fun w hw ↦ (hpsi_bit 3 (Or.inr (Or.inl rfl)) w (hH_bit0 w hw)).1
        rw [← h1] at hmem
        obtain ⟨u, hu, hueq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) _ hmem)
        have hu_eq : u = w2Sub 0 3 (by decide) := by
          have h2 := congrArg g0 hueq
          dsimp only [g0] at h2
          rw [Function.leftInverse_invFun (lowerInitSub_injective 0) u] at h2
          exact h2.trans hmap3
        exact hnot (hu_eq ▸ hu)
      have hw03_r0 : w2Sub 0 3 (by decide) ∈ r₀.vars := by
        by_contra hnot; exact notMem_vars_of_dvd hr0_ne hd_r0 hnot hw03_H3
      rcases hr_sub3 _ (Finset.mem_union_left _ hw03_r0) with h_eq | h_eq | h_eq <;>
        exact absurd h_eq (by decide)
  -- Pull back `H` on `L₃`!
  have hpull3 := pullback_H_relation h hBy1 hB_fac hg_ne hb₁_ne hb₀₁_ne hg_no0 hb_bit0 hb_cop
    (m := 3) (Or.inr (Or.inl rfl)) (by simpa [show upSlot 0 3 = w3Sub 2 by decide] using hBy2) hH3_nd_A0
  set R₁' := evalZeroVar (w3Sub 0) (rename (g0 ∘ uEmbSub 3) b₁)
  set R₀' := evalZeroVar (w3Sub 0) (rename (g0 ∘ uEmbSub 3) b₀₁)
  have hH3_dvd_sub : rename (g0 ∘ lowerInitSub 3) H ∣ A₁ * R₁' - B₁ * R₀' := by
    obtain ⟨q, hq⟩ := hpull3
    have h1 := congrArg (evalZeroVar (w3Sub 0)) hq
    have hy0_not : w3Sub 0 ∉ (rename (g0 ∘ lowerInitSub 3) H).vars := fun hmem ↦ by
      obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename _ H hmem)
      have hb := (hpsi_bit 3 (Or.inr (Or.inl rfl)) w (hH_bit0 w hw)).2
      dsimp only [Function.comp_apply] at heq
      rw [show dIdx5 0 3 (by decide) = 2 by decide, heq, show (w3Sub 0).1 2 = true by decide] at hb
      exact (fun h ↦ Bool.noConfusion h) hb
    rw [map_sub, map_mul, map_mul, map_mul, hA0_eq, hB0_eq,
      evalZeroVar_eq_self_of_notMem_vars hy0_not] at h1
    have h2 : X (w3Sub 1) * (A₁ * R₁' - B₁ * R₀') = rename (g0 ∘ lowerInitSub 3) H * evalZeroVar (w3Sub 0) q := by
      linear_combination h1
    have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp (hpsi_H_irr 3 (Or.inr (Or.inl rfl)))
    exact (hprime.dvd_or_dvd ⟨evalZeroVar (w3Sub 0) q, h2⟩).resolve_left
      (hpsi_H_ne_X 3 (Or.inr (Or.inl rfl)) (w3Sub 1))
  -- Check `¬ (R₁' = 0 ∧ R₀' = 0)` (since `φ₃(w₂₃) = y₀` and `hb_cop`)!
  have hR'_not_both_zero : ¬ (R₁' = 0 ∧ R₀' = 0) := by
    rintro ⟨h1, h0⟩
    have hphi3_w23 : g0 (uEmbSub 3 (w2Sub 2 3 (by decide))) = w3Sub 0 := by
      rw [show uEmbSub 3 (w2Sub 2 3 (by decide)) = lowerInitSub 0 (w3Sub 0) by decide]
      exact Function.leftInverse_invFun (lowerInitSub_injective 0) _
    have hdvd_w23 (S : MvPolynomial NonTop4 K) (hS_deg : ∀ v, S.degreeOf v ≤ 1)
        (hS_bit : ∀ w ∈ S.vars, w.1 0 = false ∧ w ≠ w3Sub 0)
        (hS0 : evalZeroVar (w3Sub 0) (rename (g0 ∘ uEmbSub 3) S) = 0) :
        X (w2Sub 2 3 (by decide)) ∣ S := by
      have hez : evalZeroVar (w2Sub 2 3 (by decide)) S = 0 := by
        have hrel : rename (g0 ∘ uEmbSub 3) (evalZeroVar (w2Sub 2 3 (by decide)) S) =
            evalZeroVar (w3Sub 0) (rename (g0 ∘ uEmbSub 3) S) := by
          refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
            (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun f _ ↦ ?_)
          rw [map_sub, eval_rename, eval_evalZeroVar, eval_evalZeroVar, eval_rename]
          have hc : eval (update (f ∘ (g0 ∘ uEmbSub 3)) (w2Sub 2 3 (by decide)) 0) S =
              eval (update f (w3Sub 0) 0 ∘ (g0 ∘ uEmbSub 3)) S := eval_congr_vars fun w hw ↦ by
            by_cases hww : w = w2Sub 2 3 (by decide)
            · subst hww; simp [comp_apply, hphi3_w23]
            · have hne : g0 (uEmbSub 3 w) ≠ w3Sub 0 := fun heq ↦ hww
                (hphi_inj 3 (Or.inr (Or.inl rfl)) (hS_bit w hw) (by decide) (heq.trans hphi3_w23.symm))
              simp [comp_apply, update_of_ne hww, update_of_ne hne]
          rw [hc, sub_self]
        rw [hS0] at hrel
        have h2 := congrArg (rename (lowerInitSub 0)) hrel; rw [map_zero, rename_rename] at h2
        have h3 : rename (lowerInitSub 0 ∘ (g0 ∘ uEmbSub 3)) (evalZeroVar (w2Sub 2 3 (by decide)) S) =
            rename (uEmbSub 3) (evalZeroVar (w2Sub 2 3 (by decide)) S) :=
          rename_eq_of_eq_on_vars fun w hw ↦
            (hphi_bit 3 (Or.inr (Or.inl rfl)) w (hS_bit w (vars_evalZeroVar_subset _ S hw)).1
              (hS_bit w (vars_evalZeroVar_subset _ S hw)).2).1
        rw [h3] at h2
        refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun f _ ↦ ?_
        let a : InitialData 4 K := fun x ↦
          if hx : x.1 3 = true then f ⟨Fin.removeNth 3 x.1, removeNth_ne_top4V (3 : Fin 5) x⟩ else 0
        have hev := congrArg (MvPolynomial.eval a) h2; rw [map_zero, eval_rename] at hev
        have hc : eval (a ∘ uEmbSub 3) (evalZeroVar (w2Sub 2 3 (by decide)) S) =
            eval f (evalZeroVar (w2Sub 2 3 (by decide)) S) := eval_congr_vars fun w hw ↦ by
          have hlt := uEmbSub_lt (m := 3) (hS_bit w (vars_evalZeroVar_subset _ S hw)).1
            (hS_bit w (vars_evalZeroVar_subset _ S hw)).2
          simp only [comp_apply, uEmbSub, dite_eq_left hlt, a, dite_eq_left (v5_insertNth_same 3 true w.1)]
          exact congrArg f (Subtype.ext (v5_removeNth_insertNth 3 true w.1))
        rwa [hc] at hev
      exact ⟨pderiv (w2Sub 2 3 (by decide)) S, by
        have h' := eq_X_mul_pderiv_add_evalZeroVar (hS_deg (w2Sub 2 3 (by decide))); rwa [hez, add_zero] at h'⟩
    have hb₁_deg : ∀ v, b₁.degreeOf v ≤ 1 := fun v ↦
      (degreeOf_dvd_le hB₁_ne ⟨g, by rw [mul_comm]⟩ v).trans (hB₁_deg v)
    have hb₀₁_deg : ∀ v, b₀₁.degreeOf v ≤ 1 := fun v ↦ by
      have hpd : pderiv (w3Sub 0) (topBSub P) = X (w3Sub 1) * g * b₀₁ := by
        rw [hB_fac, Derivation.leibniz, Derivation.leibniz,
          pderiv_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 0), pderiv_eq_zero_of_notMem_vars hg_no0,
          map_add, Derivation.leibniz, pderiv_X_self, pderiv_eq_zero_of_notMem_vars hb₀₁_no0,
          pderiv_eq_zero_of_notMem_vars hb₁_no0]; simp
      exact (degreeOf_dvd_le (by rw [hpd]; exact mul_ne_zero (mul_ne_zero (X_ne_zero _) hg_ne) hb₀₁_ne)
        ⟨X (w3Sub 1) * g, by rw [hpd, mul_comm]⟩ v).trans ((degreeOf_pderiv_le' (w3Sub 0) v _).trans (hBdeg v))
    have hu := hb_cop (X (w2Sub 2 3 (by decide)))
      (hdvd_w23 b₁ hb₁_deg (fun w hw ↦ hb_bit0 w (Finset.mem_union_left _ hw)) h1)
      (hdvd_w23 b₀₁ hb₀₁_deg (fun w hw ↦ hb_bit0 w (Finset.mem_union_right _ hw)) h0)
    obtain ⟨uinv, huinv⟩ := hu.exists_right_inv
    have h01 := congrArg (MvPolynomial.eval (0 : NonTop4 → K)) huinv
    simp only [map_mul, eval_X, map_one, Pi.zero_apply, zero_mul] at h01
    exact zero_ne_one h01
  have hy2_H3 : w3Sub 2 ∈ (rename (g0 ∘ lowerInitSub 3) H).vars := by
    have hform : rename (g0 ∘ lowerInitSub 3) H = rename (g0 ∘ lowerInitSub 3) b₀₁ * X (w3Sub 2) + rename (g0 ∘ lowerInitSub 3) b₁ := by
      rw [show H = b₀₁ * X (w3Sub 0) + b₁ from rfl, map_add, map_mul, rename_X]
      dsimp only [comp_apply]; rw [hpsi_y0 3 (Or.inr (Or.inl rfl))]; rfl
    have hno0 : w3Sub 2 ∉ (rename (g0 ∘ lowerInitSub 3) b₀₁).vars := fun hmem ↦ by
      obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename _ b₀₁ hmem)
      exact (hb_bit0 w (Finset.mem_union_right _ hw)).2
        (hpsi_inj 3 (Or.inr (Or.inl rfl)) (hb_bit0 w (Finset.mem_union_right _ hw)).1 (by decide)
          (heq.trans (hpsi_y0 3 (Or.inr (Or.inl rfl))).symm))
    have hno1 : w3Sub 2 ∉ (rename (g0 ∘ lowerInitSub 3) b₁).vars := fun hmem ↦ by
      obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename _ b₁ hmem)
      exact (hb_bit0 w (Finset.mem_union_left _ hw)).2
        (hpsi_inj 3 (Or.inr (Or.inl rfl)) (hb_bit0 w (Finset.mem_union_left _ hw)).1 (by decide)
          (heq.trans (hpsi_y0 3 (Or.inr (Or.inl rfl))).symm))
    have hpd : pderiv (w3Sub 2) (rename (g0 ∘ lowerInitSub 3) H) = rename (g0 ∘ lowerInitSub 3) b₀₁ := by
      rw [hform, map_add, Derivation.leibniz, pderiv_X_self,
        pderiv_eq_zero_of_notMem_vars hno0, pderiv_eq_zero_of_notMem_vars hno1]; simp
    by_contra hnot
    have h0 : rename (g0 ∘ lowerInitSub 3) b₀₁ = 0 := by rw [← hpd, pderiv_eq_zero_of_notMem_vars hnot]
    have h1' := congrArg (rename (lowerInitSub 0)) h0; rw [map_zero, rename_rename] at h1'
    have h2' : rename (lowerInitSub 0 ∘ (g0 ∘ lowerInitSub 3)) b₀₁ = rename (lowerInitSub 3) b₀₁ :=
      rename_eq_of_eq_on_vars fun w hw ↦ (hpsi_bit 3 (Or.inr (Or.inl rfl)) w (hb_bit0 w (Finset.mem_union_right _ hw)).1).1
    rw [h2'] at h1'
    exact hb₀₁_ne (rename_injective (lowerInitSub 3) (lowerInitSub_injective 3) (by rw [h1', map_zero]))
  have hR'_bit2 (S : MvPolynomial NonTop4 K) (hS : ∀ w ∈ S.vars, w.1 0 = false ∧ w ≠ w3Sub 0)
      (v : NonTop4) (hv : v ∈ (evalZeroVar (w3Sub 0) (rename (g0 ∘ uEmbSub 3) S)).vars) : v.1 2 = true := by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (vars_rename _ S (vars_evalZeroVar_subset (w3Sub 0) _ hv))
    have hb := (hphi_bit 3 (Or.inr (Or.inl rfl)) w (hS w hw).1 (hS w hw).2).2
    rwa [show dIdx5 0 3 (by decide) = 2 by decide] at hb
  have hprime3 := UniqueFactorizationMonoid.irreducible_iff_prime.mp (hpsi_H_irr 3 (Or.inr (Or.inl rfl)))
  -- Split on `y₂ ∣ A₁` vs `¬ y₂ ∣ A₁`!
  by_cases hA1_y2 : evalZeroVar (w3Sub 2) A₁ = 0
  · -- Subcase II-1 (`y₂ ∣ A₁` and `y₂ ∣ B₁`): cancel `X y₂` to get `A₁ * R₁' = B₁ * R₀'`, killing `w₀₁` and `y₂`!
    have hA1_fac : A₁ = X (w3Sub 2) * pderiv (w3Sub 2) A₁ := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hA₁_deg (w3Sub 2)); rwa [hA1_y2, add_zero] at h1
    have hB1_fac : B₁ = X (w3Sub 2) * pderiv (w3Sub 2) B₁ := by
      have h1 := eq_X_mul_pderiv_add_evalZeroVar (hB₁_deg (w3Sub 2)); rwa [hB1_y2, add_zero] at h1
    have hsub_fac : A₁ * R₁' - B₁ * R₀' = X (w3Sub 2) * (pderiv (w3Sub 2) A₁ * R₁' - pderiv (w3Sub 2) B₁ * R₀') := by
      (conv_lhs => rw [hA1_fac, hB1_fac]); ring
    have hd' : rename (g0 ∘ lowerInitSub 3) H ∣ pderiv (w3Sub 2) A₁ * R₁' - pderiv (w3Sub 2) B₁ * R₀' :=
      (hprime3.dvd_or_dvd (hsub_fac ▸ hH3_dvd_sub)).resolve_left (hpsi_H_ne_X 3 (Or.inr (Or.inl rfl)) (w3Sub 2))
    have hy2_not_sub : w3Sub 2 ∉ (pderiv (w3Sub 2) A₁ * R₁' - pderiv (w3Sub 2) B₁ * R₀').vars := fun hm ↦ by
      rcases Finset.mem_union.mp (vars_sub_subset _ hm) with hL | hR
      · rcases Finset.mem_union.mp (vars_mul _ _ hL) with h1 | h2
        · exact notMem_vars_pderiv_of_degreeOf_le_one (hA₁_deg (w3Sub 2)) h1
        · have hb := hR'_bit2 b₁ (fun w hw ↦ hb_bit0 w (Finset.mem_union_left _ hw)) _ h2
          rw [show (w3Sub 2).1 2 = false by decide] at hb; exact (fun h ↦ Bool.noConfusion h) hb
      · rcases Finset.mem_union.mp (vars_mul _ _ hR) with h1 | h2
        · exact notMem_vars_pderiv_of_degreeOf_le_one (hB₁_deg (w3Sub 2)) h1
        · have hb := hR'_bit2 b₀₁ (fun w hw ↦ hb_bit0 w (Finset.mem_union_right _ hw)) _ h2
          rw [show (w3Sub 2).1 2 = false by decide] at hb; exact (fun h ↦ Bool.noConfusion h) hb
    have hA1R1'_eq : A₁ * R₁' = B₁ * R₀' := by
      have h0 : pderiv (w3Sub 2) A₁ * R₁' - pderiv (w3Sub 2) B₁ * R₀' = 0 := by
        by_contra hne; exact notMem_vars_of_dvd hne hd' hy2_not_sub hy2_H3
      exact sub_eq_zero.mp (by rw [hsub_fac, h0, mul_zero])
    -- Both `R₀' ≠ 0` and `R₁' ≠ 0`!
    have hR'_both_ne : R₀' ≠ 0 ∧ R₁' ≠ 0 :=
      ⟨fun h0 ↦ hR'_not_both_zero ⟨(mul_eq_zero.mp (by rw [hA1R1'_eq, h0, mul_zero])).resolve_left hA₁_ne, h0⟩,
       fun h1 ↦ hR'_not_both_zero ⟨h1, (mul_eq_zero.mp (by rw [← hA1R1'_eq, h1, mul_zero])).resolve_left hB₁_ne⟩⟩
    -- From `r₀ * R₁' = r₁ * R₀'` (`r₀, r₁` coprime!), `r₀ ∣ R₀'` and `r₁ ∣ R₁'`!
    have hr_R' : r₀ * R₁' = r₁ * R₀' := by
      have hmul : qr * (r₀ * R₁' - r₁ * R₀') = 0 := by
        linear_combination hA1R1'_eq - R₁' * hA1_qr + R₀' * hB1_qr
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hqr_ne)
    have hr0_dvd_R0' : r₀ ∣ R₀' :=
      coprime_dvd_of_dvd_mul_left hr_cop ⟨R₁', hr_R'.symm⟩
    have hr1_dvd_R1' : r₁ ∣ R₁' :=
      coprime_dvd_of_dvd_mul_left (fun q h1 h0 ↦ hr_cop q h0 h1) ⟨R₀', hr_R'⟩
    -- Therefore EVERY variable in `r₀.vars ∪ r₁.vars` has `bit 2 = true` → ONLY `y₃` can remain!
    have hr_only_y3 : ∀ v ∈ r₀.vars ∪ r₁.vars, v = w3Sub 3 := fun v hv ↦ by
      have hbit2 : v.1 2 = true := by
        rcases Finset.mem_union.mp hv with h0 | h1
        · have hv' : v ∈ R₀'.vars := by by_contra hn; exact notMem_vars_of_dvd hR'_both_ne.1 hr0_dvd_R0' hn h0
          exact hR'_bit2 b₀₁ (fun w hw ↦ hb_bit0 w (Finset.mem_union_right _ hw)) v hv'
        · have hv' : v ∈ R₁'.vars := by by_contra hn; exact notMem_vars_of_dvd hR'_both_ne.2 hr1_dvd_R1' hn h1
          exact hR'_bit2 b₁ (fun w hw ↦ hb_bit0 w (Finset.mem_union_left _ hw)) v hv'
      rcases hr_sub3 v hv with rfl | rfl | rfl
      · exfalso; rw [show (w2Sub 0 1 (by decide)).1 2 = false by decide] at hbit2; exact (fun h ↦ Bool.noConfusion h) hbit2
      · exfalso; rw [show (w3Sub 2).1 2 = false by decide] at hbit2; exact (fun h ↦ Bool.noConfusion h) hbit2
      · rfl
    have hy3_in_r : w3Sub 3 ∈ r₀.vars ∪ r₁.vars := by
      obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      rw [← hr_only_y3 v hv]; exact hv
    -- Check `¬ y₃ ∣ g` vs `y₃ ∣ g`!
    by_cases hg_y3 : evalZeroVar (w3Sub 3) g ≠ 0
    · exact kill_var_on_H_cross h hB_fac hg_ne hb₁_ne hb₀₁_ne hg_no0 hg_no1 hb_bit0 hb_cop
        (m := 3) (u := 4) (Or.inr (Or.inr ⟨rfl, rfl⟩))
        (by simpa [show upSlot 0 3 = w3Sub 2 by decide] using hBy2)
        (by simpa [show upSlot 4 3 = w3Sub 3 by decide] using hg_y3) hH3_nd_A0
        (hmem_b_of_r _ (w2Sub 1 2 (by decide)) (by decide) hmap_12 hy3_in_r) (by decide)
    · -- Subcase II-1b (`y₃ ∣ g`, hence `y₃ ∣ B` and `y₃ ∣ B₁`): pull back `H` on `L₄`!
      push Not at hg_y3
      have hBy3 : evalZeroVar (w3Sub 3) (topBSub P) = 0 := by
        rw [hB_fac, map_mul, map_mul, hg_y3, mul_zero, zero_mul]
      have hB1_y3 : evalZeroVar (w3Sub 3) B₁ = 0 := by rw [show B₁ = g * b₁ from rfl, map_mul, hg_y3, zero_mul]
      have hy3_H4 : w3Sub 3 ∈ (rename (g0 ∘ lowerInitSub 4) H).vars := by
        have hform : rename (g0 ∘ lowerInitSub 4) H = rename (g0 ∘ lowerInitSub 4) b₀₁ * X (w3Sub 3) + rename (g0 ∘ lowerInitSub 4) b₁ := by
          rw [show H = b₀₁ * X (w3Sub 0) + b₁ from rfl, map_add, map_mul, rename_X]
          dsimp only [comp_apply]; rw [hpsi_y0 4 (Or.inr (Or.inr rfl))]; rfl
        have hno0 : w3Sub 3 ∉ (rename (g0 ∘ lowerInitSub 4) b₀₁).vars := fun hmem ↦ by
          obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename _ b₀₁ hmem)
          exact (hb_bit0 w (Finset.mem_union_right _ hw)).2
            (hpsi_inj 4 (Or.inr (Or.inr rfl)) (hb_bit0 w (Finset.mem_union_right _ hw)).1 (by decide)
              (heq.trans (hpsi_y0 4 (Or.inr (Or.inr rfl))).symm))
        have hno1 : w3Sub 3 ∉ (rename (g0 ∘ lowerInitSub 4) b₁).vars := fun hmem ↦ by
          obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename _ b₁ hmem)
          exact (hb_bit0 w (Finset.mem_union_left _ hw)).2
            (hpsi_inj 4 (Or.inr (Or.inr rfl)) (hb_bit0 w (Finset.mem_union_left _ hw)).1 (by decide)
              (heq.trans (hpsi_y0 4 (Or.inr (Or.inr rfl))).symm))
        have hpd : pderiv (w3Sub 3) (rename (g0 ∘ lowerInitSub 4) H) = rename (g0 ∘ lowerInitSub 4) b₀₁ := by
          rw [hform, map_add, Derivation.leibniz, pderiv_X_self,
            pderiv_eq_zero_of_notMem_vars hno0, pderiv_eq_zero_of_notMem_vars hno1]; simp
        by_contra hnot
        have h0 : rename (g0 ∘ lowerInitSub 4) b₀₁ = 0 := by rw [← hpd, pderiv_eq_zero_of_notMem_vars hnot]
        have h1' := congrArg (rename (lowerInitSub 0)) h0; rw [map_zero, rename_rename] at h1'
        have h2' : rename (lowerInitSub 0 ∘ (g0 ∘ lowerInitSub 4)) b₀₁ = rename (lowerInitSub 4) b₀₁ :=
          rename_eq_of_eq_on_vars fun w hw ↦ (hpsi_bit 4 (Or.inr (Or.inr rfl)) w (hb_bit0 w (Finset.mem_union_right _ hw)).1).1
        rw [h2'] at h1'
        exact hb₀₁_ne (rename_injective (lowerInitSub 4) (lowerInitSub_injective 4) (by rw [h1', map_zero]))
      have hprime4 := UniqueFactorizationMonoid.irreducible_iff_prime.mp (hpsi_H_irr 4 (Or.inr (Or.inr rfl)))
      have hH4_nd_A0 : ¬ rename (lowerInitSub 4) H ∣ lowerA4 (polyFn P) 0 := by
        intro hdvd
        obtain ⟨q, hq⟩ := hdvd; rw [lowerA4_eq_rename_topASub hMA] at hq
        have h1 := congrArg (rename g0) hq
        rw [map_mul, rename_rename, rename_rename, hg0, rename_id, AlgHom.id_apply] at h1
        have h2 := congrArg (evalZeroVar (w3Sub 0)) h1
        have hy0_not : w3Sub 0 ∉ (rename (g0 ∘ lowerInitSub 4) H).vars := fun hmem ↦ by
          obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename _ H hmem)
          have hb := (hpsi_bit 4 (Or.inr (Or.inr rfl)) w (hH_bit0 w hw)).2
          dsimp only [Function.comp_apply] at heq
          rw [show dIdx5 0 4 (by decide) = 3 by decide, heq, show (w3Sub 0).1 3 = true by decide] at hb
          exact (fun h ↦ Bool.noConfusion h) hb
        rw [hA0_eq, map_mul, evalZeroVar_eq_self_of_notMem_vars hy0_not] at h2
        have hdA1 : rename (g0 ∘ lowerInitSub 4) H ∣ A₁ :=
          (hprime4.dvd_or_dvd ⟨evalZeroVar (w3Sub 0) (rename g0 q), h2⟩).resolve_left
            (hpsi_H_ne_X 4 (Or.inr (Or.inr rfl)) (w3Sub 1))
        by_cases hA1_y3 : evalZeroVar (w3Sub 3) A₁ = 0
        · have hfac : A₁ = X (w3Sub 3) * pderiv (w3Sub 3) A₁ := by
            have h' := eq_X_mul_pderiv_add_evalZeroVar (hA₁_deg (w3Sub 3)); rwa [hA1_y3, add_zero] at h'
          have hd' : rename (g0 ∘ lowerInitSub 4) H ∣ pderiv (w3Sub 3) A₁ :=
            (hprime4.dvd_or_dvd (hfac ▸ hdA1)).resolve_left (hpsi_H_ne_X 4 (Or.inr (Or.inr rfl)) (w3Sub 3))
          exact notMem_vars_of_dvd (right_ne_zero_of_mul (hfac ▸ hA₁_ne)) hd'
            (notMem_vars_pderiv_of_degreeOf_le_one (hA₁_deg (w3Sub 3))) hy3_H4
        · have hqr_y3 : evalZeroVar (w3Sub 3) qr ≠ 0 := fun h0 ↦ hA1_y3 (by rw [hA1_qr, map_mul, h0, zero_mul])
          have hr1_y3 : evalZeroVar (w3Sub 3) r₁ = 0 :=
            (mul_eq_zero.mp (by rw [← map_mul, ← hB1_qr]; exact hB1_y3)).resolve_left hqr_y3
          have hy3_r1 : w3Sub 3 ∈ r₁.vars := by
            by_contra hnot; exact hr1_ne (by rw [← evalZeroVar_eq_self_of_notMem_vars hnot]; exact hr1_y3)
          have hno_qr : w3Sub 3 ∉ qr.vars :=
            (multiaffine_factor_disjoint_vars hB₁_ne hB₁_deg (by rw [hB1_qr, mul_comm])).2.2 (w3Sub 3) hy3_r1
          have hd_r0 : rename (g0 ∘ lowerInitSub 4) H ∣ r₀ :=
            (hprime4.dvd_or_dvd (hA1_qr ▸ hdA1)).resolve_left fun hdqr ↦ notMem_vars_of_dvd hqr_ne hdqr hno_qr hy3_H4
          have hw12_b1 : w2Sub 1 2 (by decide) ∈ b₁.vars := by
            have hy3_R1 : w3Sub 3 ∈ R₁.vars := by
              by_contra hnot; exact notMem_vars_of_dvd hR_both_ne.2 ⟨dr, by rw [hR1_fac, mul_comm]⟩ hnot hy3_r1
            obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename _ b₁ (vars_evalZeroVar_subset (w3Sub 0) _ hy3_R1))
            have hweq : w = w2Sub 1 2 (by decide) :=
              hphi_inj 2 (Or.inl rfl) (hb_bit0 w (Finset.mem_union_left _ hw)) (by decide) (heq.trans hmap_12.symm)
            exact hweq ▸ hw
          have hw12_H : w2Sub 1 2 (by decide) ∈ H.vars := by
            have hez : evalZeroVar (w3Sub 0) H = b₁ := by
              rw [show H = b₀₁ * X (w3Sub 0) + b₁ from rfl, map_add, map_mul, evalZeroVar, aeval_X,
                ite_eq_left rfl, mul_zero, zero_add]; exact evalZeroVar_eq_self_of_notMem_vars hb₁_no0
            exact vars_evalZeroVar_subset (w3Sub 0) H (hez ▸ hw12_b1)
          have hw01_H4 : w2Sub 0 1 (by decide) ∈ (rename (g0 ∘ lowerInitSub 4) H).vars := by
            have hmap4 : g0 (lowerInitSub 4 (w2Sub 1 2 (by decide))) = w2Sub 0 1 (by decide) := by
              rw [show lowerInitSub 4 (w2Sub 1 2 (by decide)) = lowerInitSub 0 (w2Sub 0 1 (by decide)) by decide]
              exact Function.leftInverse_invFun (lowerInitSub_injective 0) _
            have hmem := (mem_vars_rename_of_injective (lowerInitSub_injective 4) H (w2Sub 1 2 (by decide))).mpr hw12_H
            by_contra hnot
            have h1' : rename (lowerInitSub 0) (rename (g0 ∘ lowerInitSub 4) H) = rename (lowerInitSub 4) H := by
              rw [rename_rename]
              exact rename_eq_of_eq_on_vars fun w hw ↦ (hpsi_bit 4 (Or.inr (Or.inr rfl)) w (hH_bit0 w hw)).1
            rw [← h1'] at hmem
            obtain ⟨u, hu, hueq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) _ hmem)
            have hu_eq : u = w2Sub 0 1 (by decide) := by
              have h2' := congrArg g0 hueq
              dsimp only [g0] at h2'
              rw [Function.leftInverse_invFun (lowerInitSub_injective 0) u] at h2'
              exact h2'.trans hmap4
            exact hnot (hu_eq ▸ hu)
          have hw01_r0 : w2Sub 0 1 (by decide) ∈ r₀.vars := by
            by_contra hnot; exact notMem_vars_of_dvd hr0_ne hd_r0 hnot hw01_H4
          exact absurd (hr_only_y3 _ (Finset.mem_union_left _ hw01_r0)) (by decide)
      have hpull4 := pullback_H_relation h hBy1 hB_fac hg_ne hb₁_ne hb₀₁_ne hg_no0 hb_bit0 hb_cop
        (m := 4) (Or.inr (Or.inr rfl)) (by simpa [show upSlot 0 4 = w3Sub 3 by decide] using hBy3) hH4_nd_A0
      set R₁'' := evalZeroVar (w3Sub 0) (rename (g0 ∘ uEmbSub 4) b₁)
      set R₀'' := evalZeroVar (w3Sub 0) (rename (g0 ∘ uEmbSub 4) b₀₁)
      have hH4_dvd_sub : rename (g0 ∘ lowerInitSub 4) H ∣ A₁ * R₁'' - B₁ * R₀'' := by
        obtain ⟨q, hq⟩ := hpull4
        have h1 := congrArg (evalZeroVar (w3Sub 0)) hq
        have hy0_not : w3Sub 0 ∉ (rename (g0 ∘ lowerInitSub 4) H).vars := fun hmem ↦ by
          obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename _ H hmem)
          have hb := (hpsi_bit 4 (Or.inr (Or.inr rfl)) w (hH_bit0 w hw)).2
          dsimp only [Function.comp_apply] at heq
          rw [show dIdx5 0 4 (by decide) = 3 by decide, heq, show (w3Sub 0).1 3 = true by decide] at hb
          exact (fun h ↦ Bool.noConfusion h) hb
        rw [map_sub, map_mul, map_mul, map_mul, hA0_eq, hB0_eq,
          evalZeroVar_eq_self_of_notMem_vars hy0_not] at h1
        have h2 : X (w3Sub 1) * (A₁ * R₁'' - B₁ * R₀'') = rename (g0 ∘ lowerInitSub 4) H * evalZeroVar (w3Sub 0) q := by
          linear_combination h1
        exact (hprime4.dvd_or_dvd ⟨evalZeroVar (w3Sub 0) q, h2⟩).resolve_left
          (hpsi_H_ne_X 4 (Or.inr (Or.inr rfl)) (w3Sub 1))
      have hR''_not_both : ¬ (R₁'' = 0 ∧ R₀'' = 0) := by
        rintro ⟨h1, h0⟩
        have hphi4_w23 : g0 (uEmbSub 4 (w2Sub 2 3 (by decide))) = w3Sub 0 := by
          rw [show uEmbSub 4 (w2Sub 2 3 (by decide)) = lowerInitSub 0 (w3Sub 0) by decide]
          exact Function.leftInverse_invFun (lowerInitSub_injective 0) _
        have hdvd_w23 (S : MvPolynomial NonTop4 K) (hS_deg : ∀ v, S.degreeOf v ≤ 1)
            (hS_bit : ∀ w ∈ S.vars, w.1 0 = false ∧ w ≠ w3Sub 0)
            (hS0 : evalZeroVar (w3Sub 0) (rename (g0 ∘ uEmbSub 4) S) = 0) :
            X (w2Sub 2 3 (by decide)) ∣ S := by
          have hez : evalZeroVar (w2Sub 2 3 (by decide)) S = 0 := by
            have hrel : rename (g0 ∘ uEmbSub 4) (evalZeroVar (w2Sub 2 3 (by decide)) S) =
                evalZeroVar (w3Sub 0) (rename (g0 ∘ uEmbSub 4) S) := by
              refine sub_eq_zero.mp (CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
                (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun f _ ↦ ?_)
              rw [map_sub, eval_rename, eval_evalZeroVar, eval_evalZeroVar, eval_rename]
              have hc : eval (update (f ∘ (g0 ∘ uEmbSub 4)) (w2Sub 2 3 (by decide)) 0) S =
                  eval (update f (w3Sub 0) 0 ∘ (g0 ∘ uEmbSub 4)) S := eval_congr_vars fun w hw ↦ by
                by_cases hww : w = w2Sub 2 3 (by decide)
                · subst hww; simp [comp_apply, hphi4_w23]
                · have hne : g0 (uEmbSub 4 w) ≠ w3Sub 0 := fun heq ↦ hww
                    (hphi_inj 4 (Or.inr (Or.inr rfl)) (hS_bit w hw) (by decide) (heq.trans hphi4_w23.symm))
                  simp [comp_apply, update_of_ne hww, update_of_ne hne]
              rw [hc, sub_self]
            rw [hS0] at hrel
            have h2 := congrArg (rename (lowerInitSub 0)) hrel; rw [map_zero, rename_rename] at h2
            have h3 : rename (lowerInitSub 0 ∘ (g0 ∘ uEmbSub 4)) (evalZeroVar (w2Sub 2 3 (by decide)) S) =
                rename (uEmbSub 4) (evalZeroVar (w2Sub 2 3 (by decide)) S) :=
              rename_eq_of_eq_on_vars fun w hw ↦
                (hphi_bit 4 (Or.inr (Or.inr rfl)) w (hS_bit w (vars_evalZeroVar_subset _ S hw)).1
                  (hS_bit w (vars_evalZeroVar_subset _ S hw)).2).1
            rw [h3] at h2
            refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus (g := (1 : MvPolynomial NonTop4 K)) one_ne_zero fun f _ ↦ ?_
            let a : InitialData 4 K := fun x ↦
              if hx : x.1 4 = true then f ⟨Fin.removeNth 4 x.1, removeNth_ne_top4V (4 : Fin 5) x⟩ else 0
            have hev := congrArg (MvPolynomial.eval a) h2; rw [map_zero, eval_rename] at hev
            have hc : eval (a ∘ uEmbSub 4) (evalZeroVar (w2Sub 2 3 (by decide)) S) =
                eval f (evalZeroVar (w2Sub 2 3 (by decide)) S) := eval_congr_vars fun w hw ↦ by
              have hlt := uEmbSub_lt (m := 4) (hS_bit w (vars_evalZeroVar_subset _ S hw)).1
                (hS_bit w (vars_evalZeroVar_subset _ S hw)).2
              simp only [comp_apply, uEmbSub, dite_eq_left hlt, a, dite_eq_left (v5_insertNth_same 4 true w.1)]
              exact congrArg f (Subtype.ext (v5_removeNth_insertNth 4 true w.1))
            rwa [hc] at hev
          exact ⟨pderiv (w2Sub 2 3 (by decide)) S, by
            have h' := eq_X_mul_pderiv_add_evalZeroVar (hS_deg (w2Sub 2 3 (by decide))); rwa [hez, add_zero] at h'⟩
        have hb₁_deg : ∀ v, b₁.degreeOf v ≤ 1 := fun v ↦
          (degreeOf_dvd_le hB₁_ne ⟨g, by rw [mul_comm]⟩ v).trans (hB₁_deg v)
        have hb₀₁_deg : ∀ v, b₀₁.degreeOf v ≤ 1 := fun v ↦ by
          have hpd : pderiv (w3Sub 0) (topBSub P) = X (w3Sub 1) * g * b₀₁ := by
            rw [hB_fac, Derivation.leibniz, Derivation.leibniz,
              pderiv_X_of_ne (by decide : w3Sub 1 ≠ w3Sub 0), pderiv_eq_zero_of_notMem_vars hg_no0,
              map_add, Derivation.leibniz, pderiv_X_self, pderiv_eq_zero_of_notMem_vars hb₀₁_no0,
              pderiv_eq_zero_of_notMem_vars hb₁_no0]; simp
          exact (degreeOf_dvd_le (by rw [hpd]; exact mul_ne_zero (mul_ne_zero (X_ne_zero _) hg_ne) hb₀₁_ne)
            ⟨X (w3Sub 1) * g, by rw [hpd, mul_comm]⟩ v).trans ((degreeOf_pderiv_le' (w3Sub 0) v _).trans (hBdeg v))
        have hu := hb_cop (X (w2Sub 2 3 (by decide)))
          (hdvd_w23 b₁ hb₁_deg (fun w hw ↦ hb_bit0 w (Finset.mem_union_left _ hw)) h1)
          (hdvd_w23 b₀₁ hb₀₁_deg (fun w hw ↦ hb_bit0 w (Finset.mem_union_right _ hw)) h0)
        obtain ⟨uinv, huinv⟩ := hu.exists_right_inv
        have h01 := congrArg (MvPolynomial.eval (0 : NonTop4 → K)) huinv
        simp only [map_mul, eval_X, map_one, Pi.zero_apply, zero_mul] at h01
        exact zero_ne_one h01
      have hR''_bit3 (S : MvPolynomial NonTop4 K) (hS : ∀ w ∈ S.vars, w.1 0 = false ∧ w ≠ w3Sub 0)
          (v : NonTop4) (hv : v ∈ (evalZeroVar (w3Sub 0) (rename (g0 ∘ uEmbSub 4) S)).vars) : v.1 3 = true := by
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (vars_rename _ S (vars_evalZeroVar_subset (w3Sub 0) _ hv))
        have hb := (hphi_bit 4 (Or.inr (Or.inr rfl)) w (hS w hw).1 (hS w hw).2).2
        rwa [show dIdx5 0 4 (by decide) = 3 by decide] at hb
      by_cases hA1_y3 : evalZeroVar (w3Sub 3) A₁ = 0
      · have hA1_fac : A₁ = X (w3Sub 3) * pderiv (w3Sub 3) A₁ := by
          have h1 := eq_X_mul_pderiv_add_evalZeroVar (hA₁_deg (w3Sub 3)); rwa [hA1_y3, add_zero] at h1
        have hB1_fac : B₁ = X (w3Sub 3) * pderiv (w3Sub 3) B₁ := by
          have h1 := eq_X_mul_pderiv_add_evalZeroVar (hB₁_deg (w3Sub 3)); rwa [hB1_y3, add_zero] at h1
        have hsub_fac : A₁ * R₁'' - B₁ * R₀'' = X (w3Sub 3) * (pderiv (w3Sub 3) A₁ * R₁'' - pderiv (w3Sub 3) B₁ * R₀'') := by
          (conv_lhs => rw [hA1_fac, hB1_fac]); ring
        have hd' : rename (g0 ∘ lowerInitSub 4) H ∣ pderiv (w3Sub 3) A₁ * R₁'' - pderiv (w3Sub 3) B₁ * R₀'' :=
          (hprime4.dvd_or_dvd (hsub_fac ▸ hH4_dvd_sub)).resolve_left (hpsi_H_ne_X 4 (Or.inr (Or.inr rfl)) (w3Sub 3))
        have hy3_not_sub : w3Sub 3 ∉ (pderiv (w3Sub 3) A₁ * R₁'' - pderiv (w3Sub 3) B₁ * R₀'').vars := fun hm ↦ by
          rcases Finset.mem_union.mp (vars_sub_subset _ hm) with hL | hR
          · rcases Finset.mem_union.mp (vars_mul _ _ hL) with h1 | h2
            · exact notMem_vars_pderiv_of_degreeOf_le_one (hA₁_deg (w3Sub 3)) h1
            · have hb := hR''_bit3 b₁ (fun w hw ↦ hb_bit0 w (Finset.mem_union_left _ hw)) _ h2
              rw [show (w3Sub 3).1 3 = false by decide] at hb; exact (fun h ↦ Bool.noConfusion h) hb
          · rcases Finset.mem_union.mp (vars_mul _ _ hR) with h1 | h2
            · exact notMem_vars_pderiv_of_degreeOf_le_one (hB₁_deg (w3Sub 3)) h1
            · have hb := hR''_bit3 b₀₁ (fun w hw ↦ hb_bit0 w (Finset.mem_union_right _ hw)) _ h2
              rw [show (w3Sub 3).1 3 = false by decide] at hb; exact (fun h ↦ Bool.noConfusion h) hb
        have hA1R1''_eq : A₁ * R₁'' = B₁ * R₀'' := by
          have h0 : pderiv (w3Sub 3) A₁ * R₁'' - pderiv (w3Sub 3) B₁ * R₀'' = 0 := by
            by_contra hne; exact notMem_vars_of_dvd hne hd' hy3_not_sub hy3_H4
          exact sub_eq_zero.mp (by rw [hsub_fac, h0, mul_zero])
        have hR''_both_ne : R₀'' ≠ 0 ∧ R₁'' ≠ 0 :=
          ⟨fun h0 ↦ hR''_not_both ⟨(mul_eq_zero.mp (by rw [hA1R1''_eq, h0, mul_zero])).resolve_left hA₁_ne, h0⟩,
           fun h1 ↦ hR''_not_both ⟨h1, (mul_eq_zero.mp (by rw [← hA1R1''_eq, h1, mul_zero])).resolve_left hB₁_ne⟩⟩
        have hr_R'' : r₀ * R₁'' = r₁ * R₀'' := by
          have hmul : qr * (r₀ * R₁'' - r₁ * R₀'') = 0 := by
            linear_combination hA1R1''_eq - R₁'' * hA1_qr + R₀'' * hB1_qr
          exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hqr_ne)
        have hr0_dvd_R0'' : r₀ ∣ R₀'' :=
          coprime_dvd_of_dvd_mul_left hr_cop ⟨R₁'', hr_R''.symm⟩
        have hr1_dvd_R1'' : r₁ ∣ R₁'' :=
          coprime_dvd_of_dvd_mul_left (fun q h1 h0 ↦ hr_cop q h0 h1) ⟨R₀'', hr_R''⟩
        have hbit3 : (w3Sub 3).1 3 = true := by
          rcases Finset.mem_union.mp hy3_in_r with h0 | h1
          · have hv' : w3Sub 3 ∈ R₀''.vars := by by_contra hn; exact notMem_vars_of_dvd hR''_both_ne.1 hr0_dvd_R0'' hn h0
            exact hR''_bit3 b₀₁ (fun w hw ↦ hb_bit0 w (Finset.mem_union_right _ hw)) _ hv'
          · have hv' : w3Sub 3 ∈ R₁''.vars := by by_contra hn; exact notMem_vars_of_dvd hR''_both_ne.2 hr1_dvd_R1'' hn h1
            exact hR''_bit3 b₁ (fun w hw ↦ hb_bit0 w (Finset.mem_union_left _ hw)) _ hv'
        rw [show (w3Sub 3).1 3 = false by decide] at hbit3; exact (fun h ↦ Bool.noConfusion h) hbit3
      · -- `¬ y₃ ∣ A₁` and `y₃ ∣ B₁`: `ψ₄(b₁) ∣ evalZeroVar y₃ r₀ * R₁''`, contradicting `w₀₁ = ψ₄(w₁₂) ∈ ψ₄(b₁).vars`!
        have hqr_y3 : evalZeroVar (w3Sub 3) qr ≠ 0 := fun h0 ↦ hA1_y3 (by rw [hA1_qr, map_mul, h0, zero_mul])
        have hr1_y3 : evalZeroVar (w3Sub 3) r₁ = 0 :=
          (mul_eq_zero.mp (by rw [← map_mul, ← hB1_qr]; exact hB1_y3)).resolve_left hqr_y3
        have hy3_r1 : w3Sub 3 ∈ r₁.vars := by
          by_contra hnot; exact hr1_ne (by rw [← evalZeroVar_eq_self_of_notMem_vars hnot]; exact hr1_y3)
        have hno_qr : w3Sub 3 ∉ qr.vars :=
          (multiaffine_factor_disjoint_vars hB₁_ne hB₁_deg (by rw [hB1_qr, mul_comm])).2.2 (w3Sub 3) hy3_r1
        have hsub_qr : A₁ * R₁'' - B₁ * R₀'' = qr * (r₀ * R₁'' - r₁ * R₀'') := by
          rw [hA1_qr, hB1_qr]; ring
        have hd_r : rename (g0 ∘ lowerInitSub 4) H ∣ r₀ * R₁'' - r₁ * R₀'' :=
          (hprime4.dvd_or_dvd (hsub_qr ▸ hH4_dvd_sub)).resolve_left fun hdqr ↦
            notMem_vars_of_dvd hqr_ne hdqr hno_qr hy3_H4
        obtain ⟨C, hC⟩ := hd_r
        have hCz := congrArg (evalZeroVar (w3Sub 3)) hC
        have hR1''_no3 : w3Sub 3 ∉ R₁''.vars := fun hm ↦ by
          have hb := hR''_bit3 b₁ (fun w hw ↦ hb_bit0 w (Finset.mem_union_left _ hw)) _ hm
          rw [show (w3Sub 3).1 3 = false by decide] at hb; exact (fun h ↦ Bool.noConfusion h) hb
        have hH4_z : evalZeroVar (w3Sub 3) (rename (g0 ∘ lowerInitSub 4) H) = rename (g0 ∘ lowerInitSub 4) b₁ := by
          have hform : rename (g0 ∘ lowerInitSub 4) H = rename (g0 ∘ lowerInitSub 4) b₀₁ * X (w3Sub 3) + rename (g0 ∘ lowerInitSub 4) b₁ := by
            rw [show H = b₀₁ * X (w3Sub 0) + b₁ from rfl, map_add, map_mul, rename_X]
            dsimp only [comp_apply]; rw [hpsi_y0 4 (Or.inr (Or.inr rfl))]; rfl
          have hno1 : w3Sub 3 ∉ (rename (g0 ∘ lowerInitSub 4) b₁).vars := fun hmem ↦ by
            obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename _ b₁ hmem)
            exact (hb_bit0 w (Finset.mem_union_left _ hw)).2
              (hpsi_inj 4 (Or.inr (Or.inr rfl)) (hb_bit0 w (Finset.mem_union_left _ hw)).1 (by decide)
                (heq.trans (hpsi_y0 4 (Or.inr (Or.inr rfl))).symm))
          rw [hform, map_add, map_mul, evalZeroVar, aeval_X, ite_eq_left rfl, mul_zero, zero_add]
          exact evalZeroVar_eq_self_of_notMem_vars hno1
        rw [map_sub, map_mul, map_mul, map_mul, hr1_y3, zero_mul, sub_zero,
          evalZeroVar_eq_self_of_notMem_vars hR1''_no3, hH4_z] at hCz
        have hr0_z_ne : evalZeroVar (w3Sub 3) r₀ ≠ 0 := fun h0 ↦ hA1_y3 (by rw [hA1_qr, map_mul, h0, mul_zero])
        have hR1''_ne : R₁'' ≠ 0 := fun h0 ↦ by
          rw [h0, mul_zero, zero_sub] at hC
          have hr1_fac : r₁ = X (w3Sub 3) * pderiv (w3Sub 3) r₁ := by
            have h1 := eq_X_mul_pderiv_add_evalZeroVar (hr_deg.2 (w3Sub 3)); rwa [hr1_y3, add_zero] at h1
          have hC' : rename (g0 ∘ lowerInitSub 4) H ∣ X (w3Sub 3) * (pderiv (w3Sub 3) r₁ * R₀'') :=
            ⟨-C, by linear_combination -hC - R₀'' * hr1_fac⟩
          have hd' : rename (g0 ∘ lowerInitSub 4) H ∣ pderiv (w3Sub 3) r₁ * R₀'' :=
            (hprime4.dvd_or_dvd hC').resolve_left (hpsi_H_ne_X 4 (Or.inr (Or.inr rfl)) (w3Sub 3))
          have hno3 : w3Sub 3 ∉ (pderiv (w3Sub 3) r₁ * R₀'').vars := fun hm ↦ by
            rcases Finset.mem_union.mp (vars_mul _ _ hm) with h1 | h2
            · exact notMem_vars_pderiv_of_degreeOf_le_one (hr_deg.2 (w3Sub 3)) h1
            · have hb := hR''_bit3 b₀₁ (fun w hw ↦ hb_bit0 w (Finset.mem_union_right _ hw)) _ h2
              rw [show (w3Sub 3).1 3 = false by decide] at hb; exact (fun h ↦ Bool.noConfusion h) hb
          have hprod0 : pderiv (w3Sub 3) r₁ * R₀'' = 0 := by
            by_contra hne; exact notMem_vars_of_dvd hne hd' hno3 hy3_H4
          have hR0''_0 := (mul_eq_zero.mp hprod0).resolve_left (right_ne_zero_of_mul (hr1_fac ▸ hr1_ne))
          exact hR''_not_both ⟨h0, hR0''_0⟩
        have hw12_b1 : w2Sub 1 2 (by decide) ∈ b₁.vars := by
          have hy3_R1 : w3Sub 3 ∈ R₁.vars := by
            by_contra hnot; exact notMem_vars_of_dvd hR_both_ne.2 ⟨dr, by rw [hR1_fac, mul_comm]⟩ hnot hy3_r1
          obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename _ b₁ (vars_evalZeroVar_subset (w3Sub 0) _ hy3_R1))
          have hweq : w = w2Sub 1 2 (by decide) :=
            hphi_inj 2 (Or.inl rfl) (hb_bit0 w (Finset.mem_union_left _ hw)) (by decide) (heq.trans hmap_12.symm)
          exact hweq ▸ hw
        have hw01_psi : w2Sub 0 1 (by decide) ∈ (rename (g0 ∘ lowerInitSub 4) b₁).vars := by
          have hmap4 : g0 (lowerInitSub 4 (w2Sub 1 2 (by decide))) = w2Sub 0 1 (by decide) := by
            rw [show lowerInitSub 4 (w2Sub 1 2 (by decide)) = lowerInitSub 0 (w2Sub 0 1 (by decide)) by decide]
            exact Function.leftInverse_invFun (lowerInitSub_injective 0) _
          have hmem := (mem_vars_rename_of_injective (lowerInitSub_injective 4) b₁ (w2Sub 1 2 (by decide))).mpr hw12_b1
          by_contra hnot
          have h1' : rename (lowerInitSub 0) (rename (g0 ∘ lowerInitSub 4) b₁) = rename (lowerInitSub 4) b₁ := by
            rw [rename_rename]
            exact rename_eq_of_eq_on_vars fun w hw ↦ (hpsi_bit 4 (Or.inr (Or.inr rfl)) w (hb_bit0 w (Finset.mem_union_left _ hw)).1).1
          rw [← h1'] at hmem
          obtain ⟨u, hu, hueq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) _ hmem)
          have hu_eq : u = w2Sub 0 1 (by decide) := by
            have h2' := congrArg g0 hueq
            dsimp only [g0] at h2'
            rw [Function.leftInverse_invFun (lowerInitSub_injective 0) u] at h2'
            exact h2'.trans hmap4
          exact hnot (hu_eq ▸ hu)
        apply notMem_vars_of_dvd (mul_ne_zero hr0_z_ne hR1''_ne) ⟨evalZeroVar (w3Sub 3) C, hCz⟩ _ hw01_psi
        intro hm
        rcases Finset.mem_union.mp (vars_mul _ _ hm) with h1 | h2
        · have hv' := vars_evalZeroVar_subset (w3Sub 3) r₀ h1
          have heq := hr_only_y3 _ (Finset.mem_union_left _ hv')
          exact absurd heq (by decide)
        · have hb := hR''_bit3 b₁ (fun w hw ↦ hb_bit0 w (Finset.mem_union_left _ hw)) _ h2
          rw [show (w2Sub 0 1 (by decide)).1 3 = false by decide] at hb; exact (fun h ↦ Bool.noConfusion h) hb
  · -- Subcase II-2 (`¬ y₂ ∣ A₁` and `y₂ ∣ B₁`): `ψ₃(b₁) ∣ evalZeroVar y₂ r₀ * R₁'`,
    -- contradicting `w₀₃ = ψ₃(w₁₃) ∈ ψ₃(b₁).vars`!
    have hqr_y2 : evalZeroVar (w3Sub 2) qr ≠ 0 := fun h0 ↦ hA1_y2 (by rw [hA1_qr, map_mul, h0, zero_mul])
    have hr1_y2 : evalZeroVar (w3Sub 2) r₁ = 0 :=
      (mul_eq_zero.mp (by rw [← map_mul, ← hB1_qr]; exact hB1_y2)).resolve_left hqr_y2
    have hy2_r1 : w3Sub 2 ∈ r₁.vars := by
      by_contra hnot; exact hr1_ne (by rw [← evalZeroVar_eq_self_of_notMem_vars hnot]; exact hr1_y2)
    have hno_qr : w3Sub 2 ∉ qr.vars :=
      (multiaffine_factor_disjoint_vars hB₁_ne hB₁_deg (by rw [hB1_qr, mul_comm])).2.2 (w3Sub 2) hy2_r1
    have hsub_qr : A₁ * R₁' - B₁ * R₀' = qr * (r₀ * R₁' - r₁ * R₀') := by rw [hA1_qr, hB1_qr]; ring
    have hd_r : rename (g0 ∘ lowerInitSub 3) H ∣ r₀ * R₁' - r₁ * R₀' :=
      (hprime3.dvd_or_dvd (hsub_qr ▸ hH3_dvd_sub)).resolve_left fun hdqr ↦
        notMem_vars_of_dvd hqr_ne hdqr hno_qr hy2_H3
    obtain ⟨C, hC⟩ := hd_r
    have hCz := congrArg (evalZeroVar (w3Sub 2)) hC
    have hR1'_no2 : w3Sub 2 ∉ R₁'.vars := fun hm ↦ by
      have hb := hR'_bit2 b₁ (fun w hw ↦ hb_bit0 w (Finset.mem_union_left _ hw)) _ hm
      rw [show (w3Sub 2).1 2 = false by decide] at hb; exact (fun h ↦ Bool.noConfusion h) hb
    have hH3_z : evalZeroVar (w3Sub 2) (rename (g0 ∘ lowerInitSub 3) H) = rename (g0 ∘ lowerInitSub 3) b₁ := by
      have hform : rename (g0 ∘ lowerInitSub 3) H = rename (g0 ∘ lowerInitSub 3) b₀₁ * X (w3Sub 2) + rename (g0 ∘ lowerInitSub 3) b₁ := by
        rw [show H = b₀₁ * X (w3Sub 0) + b₁ from rfl, map_add, map_mul, rename_X]
        dsimp only [comp_apply]; rw [hpsi_y0 3 (Or.inr (Or.inl rfl))]; rfl
      have hno1 : w3Sub 2 ∉ (rename (g0 ∘ lowerInitSub 3) b₁).vars := fun hmem ↦ by
        obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename _ b₁ hmem)
        exact (hb_bit0 w (Finset.mem_union_left _ hw)).2
          (hpsi_inj 3 (Or.inr (Or.inl rfl)) (hb_bit0 w (Finset.mem_union_left _ hw)).1 (by decide)
            (heq.trans (hpsi_y0 3 (Or.inr (Or.inl rfl))).symm))
      rw [hform, map_add, map_mul, evalZeroVar, aeval_X, ite_eq_left rfl, mul_zero, zero_add]
      exact evalZeroVar_eq_self_of_notMem_vars hno1
    rw [map_sub, map_mul, map_mul, map_mul, hr1_y2, zero_mul, sub_zero,
      evalZeroVar_eq_self_of_notMem_vars hR1'_no2, hH3_z] at hCz
    have hr0_z_ne : evalZeroVar (w3Sub 2) r₀ ≠ 0 := fun h0 ↦ hA1_y2 (by rw [hA1_qr, map_mul, h0, mul_zero])
    have hR1'_ne : R₁' ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero, zero_sub] at hC
      have hr1_fac : r₁ = X (w3Sub 2) * pderiv (w3Sub 2) r₁ := by
        have h1 := eq_X_mul_pderiv_add_evalZeroVar (hr_deg.2 (w3Sub 2)); rwa [hr1_y2, add_zero] at h1
      have hC' : rename (g0 ∘ lowerInitSub 3) H ∣ X (w3Sub 2) * (pderiv (w3Sub 2) r₁ * R₀') :=
        ⟨-C, by linear_combination -hC - R₀' * hr1_fac⟩
      have hd' : rename (g0 ∘ lowerInitSub 3) H ∣ pderiv (w3Sub 2) r₁ * R₀' :=
        (hprime3.dvd_or_dvd hC').resolve_left (hpsi_H_ne_X 3 (Or.inr (Or.inl rfl)) (w3Sub 2))
      have hno2 : w3Sub 2 ∉ (pderiv (w3Sub 2) r₁ * R₀').vars := fun hm ↦ by
        rcases Finset.mem_union.mp (vars_mul _ _ hm) with h1 | h2
        · exact notMem_vars_pderiv_of_degreeOf_le_one (hr_deg.2 (w3Sub 2)) h1
        · have hb := hR'_bit2 b₀₁ (fun w hw ↦ hb_bit0 w (Finset.mem_union_right _ hw)) _ h2
          rw [show (w3Sub 2).1 2 = false by decide] at hb; exact (fun h ↦ Bool.noConfusion h) hb
      have hprod0 : pderiv (w3Sub 2) r₁ * R₀' = 0 := by
        by_contra hne; exact notMem_vars_of_dvd hne hd' hno2 hy2_H3
      have hR0'_0 := (mul_eq_zero.mp hprod0).resolve_left (right_ne_zero_of_mul (hr1_fac ▸ hr1_ne))
      exact hR'_not_both_zero ⟨h0, hR0'_0⟩
    have hw13_b1 : w2Sub 1 3 (by decide) ∈ b₁.vars := by
      have hy2_R1 : w3Sub 2 ∈ R₁.vars := by
        by_contra hnot; exact notMem_vars_of_dvd hR_both_ne.2 ⟨dr, by rw [hR1_fac, mul_comm]⟩ hnot hy2_r1
      obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp (vars_rename _ b₁ (vars_evalZeroVar_subset (w3Sub 0) _ hy2_R1))
      have hweq : w = w2Sub 1 3 (by decide) :=
        hphi_inj 2 (Or.inl rfl) (hb_bit0 w (Finset.mem_union_left _ hw)) (by decide) (heq.trans hmap_13.symm)
      exact hweq ▸ hw
    have hw03_psi : w2Sub 0 3 (by decide) ∈ (rename (g0 ∘ lowerInitSub 3) b₁).vars := by
      have hmap3 : g0 (lowerInitSub 3 (w2Sub 1 3 (by decide))) = w2Sub 0 3 (by decide) := by
        rw [show lowerInitSub 3 (w2Sub 1 3 (by decide)) = lowerInitSub 0 (w2Sub 0 3 (by decide)) by decide]
        exact Function.leftInverse_invFun (lowerInitSub_injective 0) _
      have hmem := (mem_vars_rename_of_injective (lowerInitSub_injective 3) b₁ (w2Sub 1 3 (by decide))).mpr hw13_b1
      by_contra hnot
      have h1' : rename (lowerInitSub 0) (rename (g0 ∘ lowerInitSub 3) b₁) = rename (lowerInitSub 3) b₁ := by
        rw [rename_rename]
        exact rename_eq_of_eq_on_vars fun w hw ↦ (hpsi_bit 3 (Or.inr (Or.inl rfl)) w (hb_bit0 w (Finset.mem_union_left _ hw)).1).1
      rw [← h1'] at hmem
      obtain ⟨u, hu, hueq⟩ := Finset.mem_image.mp (vars_rename (lowerInitSub 0) _ hmem)
      have hu_eq : u = w2Sub 0 3 (by decide) := by
        have h2' := congrArg g0 hueq
        dsimp only [g0] at h2'
        rw [Function.leftInverse_invFun (lowerInitSub_injective 0) u] at h2'
        exact h2'.trans hmap3
      exact hnot (hu_eq ▸ hu)
    apply notMem_vars_of_dvd (mul_ne_zero hr0_z_ne hR1'_ne) ⟨evalZeroVar (w3Sub 2) C, hCz⟩ _ hw03_psi
    intro hm
    rcases Finset.mem_union.mp (vars_mul _ _ hm) with h1 | h2
    · have hv' := vars_evalZeroVar_subset (w3Sub 2) r₀ h1
      rcases hr_sub3 _ (Finset.mem_union_left _ hv') with heq | heq | heq <;>
        exact absurd heq (by decide)
    · have hb := hR'_bit2 b₁ (fun w hw ↦ hb_bit0 w (Finset.mem_union_left _ hw)) _ h2
      rw [show (w2Sub 0 3 (by decide)).1 2 = false by decide] at hb; exact (fun h ↦ Bool.noConfusion h) hb



end LeafBetaH2ClassAconstBranchIDeadInternal

end BranchIDead

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
