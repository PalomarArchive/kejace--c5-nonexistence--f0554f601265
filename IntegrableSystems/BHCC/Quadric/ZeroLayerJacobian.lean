module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import IntegrableSystems.Classification.CubeTypeCertificates

/-!
# Rado transversal theorem and Jacobian algebraic-independence criterion

This self-contained module proves the `ℙ¹`-target case of Binglin Li's linear-projection
dimension theorem in characteristic zero without projective geometry or algebraic closure:

1. `rado_transversal`: Rado's linear transversal theorem for finite families of subspaces
   satisfying Hall's rank condition `|J| ≤ finrank (⨆ i ∈ J, W i)`.
2. `exists_jacobian_indep_of_li_rank`: over an infinite field `E`, if `n ≥ 2` pairs of linear
   forms `(a_i, b_i)` satisfy `|J| + 1 ≤ finrank (span {a_i, b_i : i ∈ J})` for every nonempty
   `J ⊆ Fin n`, then there exists `v` such that the Jacobian row vectors
   `w_i(v) = a_i(v) b_i - b_i(v) a_i` are linearly independent.
3. `algIndep_neg_div_of_jacobian`: in characteristic zero, if the Jacobian rows `w_i(v)` are
   linearly independent at some point `v`, then the ratios `-b_i(X) / a_i(X)` are algebraically
   independent over `E` in `FractionRing (MvPolynomial σ E)`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.Quadric

open MvPolynomial

section RadoTransversal

variable {E : Type*} [Field E] {V : Type u} [AddCommGroup V] [Module E V] [Module.Finite E V]

private theorem finrank_map_mkQ_eq (M N : Submodule E V) :
    Module.finrank E (N.map M.mkQ) + Module.finrank E M = Module.finrank E (M ⊔ N : Submodule E V) := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (M.mkQ.domRestrict N)
  have hrange : LinearMap.range (M.mkQ.domRestrict N) = N.map M.mkQ := by
    ext x; simp [Submodule.mem_map]
  have hker : LinearMap.ker (M.mkQ.domRestrict N) = (M ⊓ N).comap N.subtype := by
    ext ⟨x, hx⟩; simp [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hker_fin : Module.finrank E (LinearMap.ker (M.mkQ.domRestrict N)) =
      Module.finrank E (M ⊓ N : Submodule E V) := by
    rw [hker]
    let e : ((M ⊓ N).comap N.subtype : Submodule E N) ≃ₗ[E] (M ⊓ N : Submodule E V) :=
      { toFun := fun x ↦ ⟨x.1.1, x.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        invFun := fun x ↦ ⟨⟨x.1, x.2.2⟩, x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact e.finrank_eq
  rw [hrange, hker_fin] at h1
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq M N
  omega

/-- **Rado's linear transversal theorem**: a finite family of subspaces satisfying Hall's rank
condition `|J| ≤ finrank (⨆ i ∈ J, W i)` admits a linearly independent transversal. -/
theorem rado_transversal {ι : Type*} [DecidableEq ι] (s : Finset ι) (W : ι → Submodule E V)
    (hHall : ∀ J ⊆ s, J.card ≤ Module.finrank E (⨆ i ∈ J, W i : Submodule E V)) :
    ∃ w : s → V, (∀ i : s, w i ∈ W i.val) ∧ LinearIndependent E w := by
  classical
  suffices hmain : ∀ m : ℕ, ∀ {U : Type u} [AddCommGroup U] [Module E U] [Module.Finite E U]
      (s : Finset ι) (W : ι → Submodule E U), s.card = m →
      (∀ J ⊆ s, J.card ≤ Module.finrank E (⨆ i ∈ J, W i : Submodule E U)) →
      ∃ w : s → U, (∀ i : s, w i ∈ W i.val) ∧ LinearIndependent E w from
    hmain s.card (U := V) s W rfl hHall
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro U _ _ _ s W hcard hHall
  by_cases hempty : s = ∅
  · subst hempty
    refine ⟨fun i ↦ absurd i.property (Finset.notMem_empty _),
      fun i ↦ absurd i.property (Finset.notMem_empty _), ?_⟩
    exact linearIndependent_empty_type
  have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
  by_cases htight : ∃ J : Finset ι, J ⊂ s ∧ J.Nonempty ∧
      Module.finrank E (⨆ i ∈ J, W i : Submodule E U) = J.card
  · obtain ⟨J, hJss, hJne, hJeq⟩ := htight
    have hJsub : J ⊆ s := hJss.subset
    have hJlt : J.card < m := by rw [← hcard]; exact Finset.card_lt_card hJss
    obtain ⟨w₁, hw₁W, hw₁ind⟩ := ih J.card hJlt J W rfl (fun I hI ↦ hHall I (hI.trans hJsub))
    let M : Submodule E U := ⨆ i ∈ J, W i
    let Wbar : ι → Submodule E (U ⧸ M) := fun i ↦ (W i).map M.mkQ
    have hKlt : (s \ J).card < m := by
      rw [← hcard, Finset.card_sdiff_of_subset hJsub]
      have hpos : 0 < J.card := Finset.card_pos.mpr hJne
      have hle : J.card ≤ s.card := Finset.card_le_card hJsub
      omega
    have hHallQ : ∀ I ⊆ s \ J, I.card ≤ Module.finrank E (⨆ i ∈ I, Wbar i : Submodule E (U ⧸ M)) := by
      intro I hI
      have hdisj : Disjoint J I := Finset.disjoint_left.mpr fun x hxJ hxI ↦
        (Finset.mem_sdiff.mp (hI hxI)).2 hxJ
      have hsup : (⨆ i ∈ I, Wbar i : Submodule E (U ⧸ M)) = (⨆ i ∈ I, W i : Submodule E U).map M.mkQ := by
        simp [Wbar, Submodule.map_iSup]
      rw [hsup]
      have hfin := finrank_map_mkQ_eq M (⨆ i ∈ I, W i : Submodule E U)
      have hunion : M ⊔ (⨆ i ∈ I, W i : Submodule E U) = (⨆ i ∈ J ∪ I, W i : Submodule E U) := by
        simp [M, Finset.mem_union, iSup_or, iSup_sup_eq]
      rw [hunion] at hfin
      have hJI := hHall (J ∪ I) (Finset.union_subset hJsub (hI.trans Finset.sdiff_subset))
      rw [Finset.card_union_of_disjoint hdisj] at hJI
      have hMfin : Module.finrank E M = J.card := hJeq
      omega
    obtain ⟨w₂bar, hw₂Wbar, hw₂ind⟩ := ih (s \ J).card hKlt (s \ J) Wbar rfl hHallQ
    have hlift : ∀ i : ↥(s \ J), ∃ u : U, u ∈ W i.val ∧ M.mkQ u = w₂bar i := fun i ↦
      Submodule.mem_map.mp (hw₂Wbar i)
    choose w₂ hw₂W hw₂mkQ using hlift
    let w : s → U := fun i ↦
      if hi : i.val ∈ J then w₁ ⟨i.val, hi⟩
      else w₂ ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hi⟩⟩
    refine ⟨w, fun i ↦ ?_, ?_⟩
    · dsimp only [w]
      split_ifs with hi
      · exact hw₁W ⟨i.val, hi⟩
      · exact hw₂W ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hi⟩⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      have hgQ := congrArg M.mkQ hg
      rw [map_zero, map_sum] at hgQ
      have hkill : ∀ i : s, M.mkQ (g i • w i) =
          if hi : i.val ∈ J then 0
          else g i • w₂bar ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hi⟩⟩ := by
        intro i
        rw [map_smul]
        dsimp only [w]
        split_ifs with hi
        · have hmem : w₁ ⟨i.val, hi⟩ ∈ M :=
            Submodule.mem_iSup_of_mem i.val (Submodule.mem_iSup_of_mem hi (hw₁W ⟨i.val, hi⟩))
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero M).mpr hmem, smul_zero]
        · rw [hw₂mkQ]
      simp only [hkill] at hgQ
      have hsum2 : (∑ j : ↥(s \ J), g ⟨j.val, (Finset.mem_sdiff.mp j.property).1⟩ • w₂bar j) = 0 := by
        rw [← hgQ]
        refine Finset.sum_bij_ne_zero (fun j _ _ ↦ ⟨j.val, (Finset.mem_sdiff.mp j.property).1⟩)
          ?_ ?_ ?_ ?_
        · intro j _ _; exact Finset.mem_univ _
        · intro a _ _ b _ _ heq; exact Subtype.ext (congrArg (fun z : ↥s ↦ z.val) heq)
        · intro i _ hi0
          by_cases hiJ : i.val ∈ J
          · simp [hiJ] at hi0
          · refine ⟨⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hiJ⟩⟩, Finset.mem_univ _, ?_, rfl⟩
            simpa [hiJ] using hi0
        · intro j _ _
          have hnot : j.val ∉ J := (Finset.mem_sdiff.mp j.property).2
          simp [hnot]
      have hg2 : ∀ j : ↥(s \ J), g ⟨j.val, (Finset.mem_sdiff.mp j.property).1⟩ = 0 :=
        Fintype.linearIndependent_iff.mp hw₂ind _ hsum2
      have hsum1 : (∑ j : ↥J, g ⟨j.val, hJsub j.property⟩ • w₁ j) = 0 := by
        rw [← hg]
        refine Finset.sum_bij_ne_zero (fun j _ _ ↦ ⟨j.val, hJsub j.property⟩) ?_ ?_ ?_ ?_
        · intro j _ _; exact Finset.mem_univ _
        · intro a _ _ b _ _ heq; exact Subtype.ext (congrArg (fun z : ↥s ↦ z.val) heq)
        · intro i _ hi0
          by_cases hiJ : i.val ∈ J
          · refine ⟨⟨i.val, hiJ⟩, Finset.mem_univ _, ?_, rfl⟩
            simpa [w, hiJ] using hi0
          · have hgi := hg2 ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hiJ⟩⟩
            simp [hgi] at hi0
        · intro j _ _
          simp [w, j.property]
      have hg1 : ∀ j : ↥J, g ⟨j.val, hJsub j.property⟩ = 0 :=
        Fintype.linearIndependent_iff.mp hw₁ind _ hsum1
      intro i
      by_cases hiJ : i.val ∈ J
      · exact hg1 ⟨i.val, hiJ⟩
      · exact hg2 ⟨i.val, Finset.mem_sdiff.mpr ⟨i.property, hiJ⟩⟩
  · -- No nonempty proper tight subset: pick k ∈ s and any nonzero v_k ∈ W k
    push Not at htight
    obtain ⟨k, hk⟩ := hsne
    have hWk_pos : 0 < Module.finrank E (W k) := by
      have h1 := hHall {k} (Finset.singleton_subset_iff.mpr hk)
      rw [Finset.card_singleton] at h1
      have hsup : (⨆ i ∈ ({k} : Finset ι), W i : Submodule E U) = W k := by
        simp [iSup_iSup_eq_left]
      rw [hsup] at h1
      omega
    obtain ⟨vk, hvkW, hvk0⟩ : ∃ v : U, v ∈ W k ∧ v ≠ 0 := by
      by_contra h
      push Not at h
      have hbot : W k = ⊥ := (Submodule.eq_bot_iff _).mpr h
      rw [hbot, finrank_bot] at hWk_pos
      omega
    let M : Submodule E U := Submodule.span E {vk}
    have hMfin : Module.finrank E M = 1 := finrank_span_singleton hvk0
    let Wbar : ι → Submodule E (U ⧸ M) := fun i ↦ (W i).map M.mkQ
    have hKlt : (s.erase k).card < m := by
      rw [← hcard]; exact Finset.card_erase_lt_of_mem hk
    have hHallQ : ∀ I ⊆ s.erase k,
        I.card ≤ Module.finrank E (⨆ i ∈ I, Wbar i : Submodule E (U ⧸ M)) := by
      intro I hI
      by_cases hIe : I = ∅
      · subst hIe; simp
      have hIne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr hIe
      have hIss : I ⊂ s := Finset.ssubset_iff_subset_ne.mpr
        ⟨hI.trans (Finset.erase_subset k s), fun heq ↦ by
          have := hI (heq ▸ hk); exact (Finset.mem_erase.mp this).1 rfl⟩
      have hstrict : I.card + 1 ≤ Module.finrank E (⨆ i ∈ I, W i : Submodule E U) := by
        have hle := hHall I hIss.subset
        have hne := htight I hIss hIne
        omega
      have hsup : (⨆ i ∈ I, Wbar i : Submodule E (U ⧸ M)) = (⨆ i ∈ I, W i : Submodule E U).map M.mkQ := by
        simp [Wbar, Submodule.map_iSup]
      rw [hsup]
      have hfin := finrank_map_mkQ_eq M (⨆ i ∈ I, W i : Submodule E U)
      have hmono : Module.finrank E (⨆ i ∈ I, W i : Submodule E U) ≤
          Module.finrank E (M ⊔ ⨆ i ∈ I, W i : Submodule E U) :=
        Submodule.finrank_mono le_sup_right
      omega
    obtain ⟨wbar, hwbarW, hwbarind⟩ := ih (s.erase k).card hKlt (s.erase k) Wbar rfl hHallQ
    have hlift : ∀ i : (s.erase k), ∃ u : U, u ∈ W i.val ∧ M.mkQ u = wbar i := fun i ↦
      Submodule.mem_map.mp (hwbarW i)
    choose w' hw'W hw'mkQ using hlift
    let w : s → U := fun i ↦
      if hi : i.val = k then vk
      else w' ⟨i.val, Finset.mem_erase.mpr ⟨hi, i.property⟩⟩
    refine ⟨w, fun i ↦ ?_, ?_⟩
    · dsimp only [w]
      split_ifs with hi
      · rw [hi]; exact hvkW
      · exact hw'W ⟨i.val, Finset.mem_erase.mpr ⟨hi, i.property⟩⟩
    · rw [Fintype.linearIndependent_iff]
      intro g hg
      have hgQ := congrArg M.mkQ hg
      rw [map_zero, map_sum] at hgQ
      have hkill : ∀ i : s, M.mkQ (g i • w i) =
          if hi : i.val = k then 0
          else g i • wbar ⟨i.val, Finset.mem_erase.mpr ⟨hi, i.property⟩⟩ := by
        intro i
        rw [map_smul]
        dsimp only [w]
        split_ifs with hi
        · have hmem : vk ∈ M := Submodule.subset_span (Set.mem_singleton vk)
          rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero M).mpr hmem, smul_zero]
        · rw [hw'mkQ]
      simp only [hkill] at hgQ
      have hsum' : (∑ j : (s.erase k), g ⟨j.val, Finset.mem_of_mem_erase j.property⟩ • wbar j) = 0 := by
        rw [← hgQ]
        refine Finset.sum_bij_ne_zero (fun j _ _ ↦ ⟨j.val, Finset.mem_of_mem_erase j.property⟩)
          ?_ ?_ ?_ ?_
        · intro j _ _; exact Finset.mem_univ _
        · intro a _ _ b _ _ heq; exact Subtype.ext (congrArg (fun z : ↥s ↦ z.val) heq)
        · intro i _ hi0
          by_cases hik : i.val = k
          · simp [hik] at hi0
          · refine ⟨⟨i.val, Finset.mem_erase.mpr ⟨hik, i.property⟩⟩, Finset.mem_univ _, ?_, rfl⟩
            simpa [hik] using hi0
        · intro j _ _
          have hne : j.val ≠ k := (Finset.mem_erase.mp j.property).1
          simp [hne]
      have hg' : ∀ j : (s.erase k), g ⟨j.val, Finset.mem_of_mem_erase j.property⟩ = 0 :=
        Fintype.linearIndependent_iff.mp hwbarind _ hsum'
      have hgk : g ⟨k, hk⟩ = 0 := by
        have honly : g ⟨k, hk⟩ • vk = 0 := by
          rw [← hg]
          symm
          rw [Finset.sum_eq_single ⟨k, hk⟩]
          · simp [w]
          · intro i _ hik
            have hne : i.val ≠ k := fun h ↦ hik (Subtype.ext h)
            have hgi := hg' ⟨i.val, Finset.mem_erase.mpr ⟨hne, i.property⟩⟩
            simp [hgi]
          · intro h; exact absurd (Finset.mem_univ _) h
        exact (smul_eq_zero.mp honly).resolve_right hvk0
      intro i
      by_cases hik : i.val = k
      · have : i = ⟨k, hk⟩ := Subtype.ext hik
        rw [this]; exact hgk
      · exact hg' ⟨i.val, Finset.mem_erase.mpr ⟨hik, i.property⟩⟩

end RadoTransversal

/-! ### Li's `ℙ¹` linear-projection Jacobian rank theorem -/

section LiJacobian

variable {E : Type*} [Field E] {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Dot product on `σ → E`. -/
def vecDot (u v : σ → E) : E := ∑ x : σ, u x * v x

private theorem exists_linearMap_ne_zero {V : Type*} [AddCommGroup V] [Module E V]
    {q : V} (hq : q ≠ 0) : ∃ ψ : V →ₗ[E] E, ψ q ≠ 0 := by
  let b := Module.Basis.ofVectorSpace E V
  have hrepr : b.repr q ≠ 0 := fun h0 ↦ hq (b.repr.injective (by rw [h0, map_zero]))
  obtain ⟨i, hi⟩ : ∃ i, b.repr q i ≠ 0 := by
    by_contra hall; push Not at hall; exact hrepr (Finsupp.ext hall)
  exact ⟨b.coord i, hi⟩

omit [DecidableEq σ] in
/-- Linear independence of `m` vectors in `σ → E` yields an `m × m` invertible submatrix
(an injection `ι : Fin m → σ` with nonzero determinant). -/
theorem exists_submatrix_det_ne_zero_of_linearIndependent [DecidableEq σ] {m : ℕ} {u : Fin m → (σ → E)}
    (hu : LinearIndependent E u) :
    ∃ ι : Fin m → σ, (Matrix.of fun r c : Fin m ↦ u r (ι c)).det ≠ 0 := by
  classical
  let col : σ → (Fin m → E) := fun x r ↦ u r x
  have hspan : Submodule.span E (Set.range col) = ⊤ := by
    by_contra hne
    obtain ⟨y, hy⟩ : ∃ y : Fin m → E, y ∉ Submodule.span E (Set.range col) := by
      by_contra hall
      push Not at hall
      exact hne (Submodule.eq_top_iff'.mpr hall)
    have hq_ne : (Submodule.span E (Set.range col)).mkQ y ≠ 0 := fun h0 ↦
      hy ((Submodule.Quotient.mk_eq_zero _).mp h0)
    obtain ⟨ψ, hψ⟩ := exists_linearMap_ne_zero (E := E) hq_ne
    let f : (Fin m → E) →ₗ[E] E := ψ.comp (Submodule.span E (Set.range col)).mkQ
    have hf0 : f ≠ 0 := fun h0 ↦ hψ (by change f y = 0; rw [h0]; rfl)
    have hfker : ∀ w ∈ Submodule.span E (Set.range col), f w = 0 := fun w hw ↦ by
      change ψ ((Submodule.span E (Set.range col)).mkQ w) = 0
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hw, map_zero]
    have hf_ne : (fun r : Fin m ↦ f (Pi.single r 1)) ≠ 0 := by
      intro h0
      apply hf0
      apply LinearMap.ext
      intro v
      have hv : v = ∑ r : Fin m, v r • Pi.single r (1 : E) := by
        ext r; simp [Pi.single_apply]
      rw [hv, map_sum]
      exact Finset.sum_eq_zero fun r _ ↦ by
        rw [map_smul]; have hr0 : f (Pi.single r 1) = 0 := congrFun h0 r; rw [hr0, smul_zero]
    have hlin : ∑ r : Fin m, f (Pi.single r 1) • u r = 0 := by
      ext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hcol : col x = ∑ r : Fin m, u r x • Pi.single r (1 : E) := by
        ext r; simp [col, Pi.single_apply]
      have hfx : f (col x) = 0 := hfker _ (Submodule.subset_span ⟨x, rfl⟩)
      rw [hcol, map_sum] at hfx
      simp only [map_smul, smul_eq_mul] at hfx
      simpa only [mul_comm] using hfx
    have hzero := Fintype.linearIndependent_iff.mp hu (fun r ↦ f (Pi.single r 1)) hlin
    exact hf_ne (funext hzero)
  -- Extract a basis of Fin m → E from Set.range col
  obtain ⟨I, hI_sub, hI_span, hI_ind⟩ := exists_linearIndependent E (Set.range col)
  have hI_top : Submodule.span E (Set.range (Subtype.val : I → (Fin m → E))) = ⊤ := by
    rw [Subtype.range_coe, hI_span, hspan]
  have hI_fin : I.Finite := (Set.finite_range col).subset hI_sub
  let : Fintype I := hI_fin.fintype
  let b : Module.Basis I E (Fin m → E) := Module.Basis.mk hI_ind (le_of_eq hI_top.symm)
  have hcard : Fintype.card I = m := by
    have h1 := Module.finrank_eq_card_basis b
    rw [Module.finrank_fin_fun] at h1
    exact h1.symm
  let e : Fin m ≃ I := (Fintype.equivOfCardEq (by simp [hcard])).symm
  have hex : ∀ c : Fin m, ∃ x : σ, col x = (e c).val := fun c ↦ hI_sub (e c).property
  choose ι hι using hex
  refine ⟨ι, ?_⟩
  let M : Matrix (Fin m) (Fin m) E := Matrix.of fun r c ↦ u r (ι c)
  let N : Matrix (Fin m) (Fin m) E := Matrix.of fun c j ↦ b.repr (Pi.single j (1 : E)) (e c)
  have hMN : M * N = 1 := by
    ext r j
    simp only [Matrix.mul_apply, M, N, Matrix.of_apply, Matrix.one_apply]
    have hsum := congrFun (b.sum_repr (Pi.single j (1 : E))) r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at hsum
    rw [← hsum]
    refine Finset.sum_bij (fun c _ ↦ e c) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro c₁ _ c₂ _ heq; exact e.injective heq
    · intro y _; exact ⟨e.symm y, Finset.mem_univ _, e.apply_symm_apply y⟩
    · intro c _
      have hb : b (e c) r = u r (ι c) := by
        rw [Module.Basis.mk_apply]
        exact congrFun (hι c).symm r
      rw [hb, mul_comm]
  intro hdet
  have h1 := congrArg Matrix.det hMN
  rw [Matrix.det_mul, Matrix.det_one, hdet, zero_mul] at h1
  exact zero_ne_one h1

/-- **Li's `ℙ¹` linear-projection Jacobian rank theorem**: over an infinite field `E`, if
`n ≥ 2` pairs of linear forms `(a_i, b_i)` on `σ → E` satisfy
`|J| + 1 ≤ finrank (span {a_i, b_i : i ∈ J})` for every nonempty `J ⊆ Fin n`, then there exists
a point `v : σ → E` where the `n` Jacobian row vectors
`w_i(v) = (a_i · v) b_i - (b_i · v) a_i` are linearly independent. -/
theorem exists_jacobian_indep_of_li_rank [Infinite E] {n : ℕ} (hn : 2 ≤ n)
    (a b : Fin n → (σ → E))
    (hRank : ∀ J : Finset (Fin n), J.Nonempty →
      J.card + 1 ≤ Module.finrank E
        (⨆ i ∈ J, Submodule.span E ({a i, b i} : Set (σ → E)) : Submodule E (σ → E))) :
    ∃ v : σ → E, LinearIndependent E
      (fun i : Fin n ↦ vecDot (a i) v • b i - vecDot (b i) v • a i) := by
  classical
  let L : Fin n → Submodule E (σ → E) := fun i ↦ Submodule.span E ({a i, b i} : Set (σ → E))
  -- Step 1: For each k : Fin n, Rado on V / L_k yields c_k, d_k such that
  -- {a_k, b_k} ∪ {c_k i • a_i + d_k i • b_i : i ≠ k} are linearly independent.
  have hstep1 : ∀ k : Fin n, ∃ (s t : Fin n → E),
      LinearIndependent E (fun r : Fin (n + 1) ↦
        if hr : r.val < n then
          if hEq : (⟨r.val, hr⟩ : Fin n) = k then a k
          else s ⟨r.val, hr⟩ • a ⟨r.val, hr⟩ + t ⟨r.val, hr⟩ • b ⟨r.val, hr⟩
        else b k) := by
    intro k
    have hLk_fin : Module.finrank E (L k) = 2 := by
      have hge := hRank {k} (Finset.singleton_nonempty k)
      have hsup : (⨆ i ∈ ({k} : Finset (Fin n)), Submodule.span E ({a i, b i} : Set (σ → E)) : Submodule E (σ → E)) = L k := by
        simp [L, iSup_iSup_eq_left]
      rw [Finset.card_singleton, hsup] at hge
      have hle : Module.finrank E (L k) ≤ 2 := by
        have h := finrank_span_le_card (R := E) ({a k, b k} : Set (σ → E))
        exact h.trans (by
          have hc : ({a k, b k} : Set (σ → E)).toFinset.card ≤ 2 := by
            simpa using Finset.card_le_two (a := a k) (b := b k)
          simpa using hc)
      omega
    have hab_ind : LinearIndependent E ![a k, b k] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      have h0 : g 0 = 0 := by
        by_contra hne
        have ha_mem : a k ∈ Submodule.span E ({b k} : Set (σ → E)) := by
          rw [Submodule.mem_span_singleton]
          refine ⟨-(g 0)⁻¹ * g 1, ?_⟩
          have hmul : g 0 • a k = (-g 1) • b k := by
            rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hg
          calc (-(g 0)⁻¹ * g 1) • b k = (g 0)⁻¹ • ((-g 1) • b k) := by
                rw [smul_smul]; ring_nf
            _ = (g 0)⁻¹ • (g 0 • a k) := by rw [← hmul]
            _ = a k := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        have hsub : L k ≤ Submodule.span E ({b k} : Set (σ → E)) := by
          rw [Submodule.span_le]
          intro x hx
          rcases hx with rfl | rfl
          · exact ha_mem
          · exact Submodule.subset_span (Set.mem_singleton _)
        have h1 : Module.finrank E (Submodule.span E ({b k} : Set (σ → E))) ≤ 1 := by
          have := finrank_span_le_card (R := E) ({b k} : Set (σ → E))
          simpa using this
        have hle := (Submodule.finrank_mono hsub).trans h1
        omega
      have h1 : g 1 = 0 := by
        rw [h0, zero_smul, zero_add] at hg
        by_contra hne
        have hb0 : b k = 0 := (smul_eq_zero.mp hg).resolve_left hne
        have hsub : L k ≤ Submodule.span E ({a k} : Set (σ → E)) := by
          rw [Submodule.span_le]
          intro x hx
          rcases hx with rfl | rfl
          · exact Submodule.subset_span (Set.mem_singleton _)
          · rw [hb0]; exact Submodule.zero_mem _
        have h1' : Module.finrank E (Submodule.span E ({a k} : Set (σ → E))) ≤ 1 := by
          have := finrank_span_le_card (R := E) ({a k} : Set (σ → E))
          simpa using this
        have hle := (Submodule.finrank_mono hsub).trans h1'
        omega
      intro i; fin_cases i <;> assumption
    -- Quotient by L k
    let Wbar : Fin n → Submodule E ((σ → E) ⧸ L k) := fun i ↦ (L i).map (L k).mkQ
    have hHall : ∀ J ⊆ Finset.univ.erase k,
        J.card ≤ Module.finrank E (⨆ i ∈ J, Wbar i : Submodule E ((σ → E) ⧸ L k)) := by
      intro J hJ
      have hkJ : k ∉ J := fun hm ↦ (Finset.mem_erase.mp (hJ hm)).1 rfl
      have hsup : (⨆ i ∈ J, Wbar i : Submodule E ((σ → E) ⧸ L k)) =
          (⨆ i ∈ J, L i : Submodule E (σ → E)).map (L k).mkQ := by
        simp [Wbar, Submodule.map_iSup]
      rw [hsup]
      have hfin := finrank_map_mkQ_eq (L k) (⨆ i ∈ J, L i : Submodule E (σ → E))
      have hins : L k ⊔ (⨆ i ∈ J, L i : Submodule E (σ → E)) =
          (⨆ i ∈ insert k J, L i : Submodule E (σ → E)) := by
        simp [Finset.mem_insert, iSup_or, iSup_sup_eq]
      rw [hins] at hfin
      have hR : (insert k J).card + 1 ≤ Module.finrank E (⨆ i ∈ insert k J, L i : Submodule E (σ → E)) :=
        hRank (insert k J) (Finset.insert_nonempty k J)
      rw [Finset.card_insert_of_notMem hkJ] at hR
      omega
    obtain ⟨wbar, hwbarW, hwbar_ind⟩ := rado_transversal (Finset.univ.erase k) Wbar hHall
    have hlift : ∀ i : (Finset.univ.erase k),
        ∃ c d : E, (L k).mkQ (c • a i.val + d • b i.val) = wbar i := by
      intro i
      obtain ⟨u, huL, humk⟩ := Submodule.mem_map.mp (hwbarW i)
      rw [show L i.val = Submodule.span E {a i.val, b i.val} from rfl,
        Submodule.mem_span_pair] at huL
      obtain ⟨c, d, rfl⟩ := huL
      exact ⟨c, d, humk⟩
    choose c' d' hcd' using hlift
    let s : Fin n → E := fun i ↦ if hi : i = k then 0 else c' ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
    let t : Fin n → E := fun i ↦ if hi : i = k then 0 else d' ⟨i, Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩⟩
    refine ⟨s, t, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hgQ := congrArg (L k).mkQ hg
    rw [map_zero, map_sum] at hgQ
    have hakQ : (L k).mkQ (a k) = 0 :=
      (Submodule.Quotient.mk_eq_zero (L k)).mpr (Submodule.subset_span (by simp))
    have hbkQ : (L k).mkQ (b k) = 0 :=
      (Submodule.Quotient.mk_eq_zero (L k)).mpr (Submodule.subset_span (by simp))
    have hsumQ : (∑ i : (Finset.univ.erase k),
        g ⟨i.val.val, Nat.lt_succ_of_lt i.val.isLt⟩ • wbar i) = 0 := by
      rw [← hgQ]
      refine Finset.sum_bij_ne_zero (fun i _ _ ↦ ⟨i.val.val, Nat.lt_succ_of_lt i.val.isLt⟩)
        ?_ ?_ ?_ ?_
      · intro _ _ _; exact Finset.mem_univ _
      · intro x _ _ y _ _ heq
        exact Subtype.ext (Fin.ext (congrArg (fun z : Fin (n + 1) ↦ z.val) heq))
      · intro r _ hr0
        by_cases hr : r.val < n
        · by_cases heq : (⟨r.val, hr⟩ : Fin n) = k
          · simp [hr, heq, hakQ] at hr0
          · refine ⟨⟨⟨r.val, hr⟩, Finset.mem_erase.mpr ⟨heq, Finset.mem_univ _⟩⟩, Finset.mem_univ _, ?_, ?_⟩
            · simp only [hr, heq, ↓reduceDIte, map_smul, s, t] at hr0
              rw [hcd'] at hr0
              exact hr0
            · exact Fin.ext rfl
        · simp [hr, hbkQ] at hr0
      · intro i _ _
        have hne : i.val ≠ k := (Finset.mem_erase.mp i.property).1
        simp only [i.val.isLt, ↓reduceDIte, hne, map_smul, s, t]
        rw [hcd']
    have hg_ne : ∀ i : (Finset.univ.erase k), g ⟨i.val.val, Nat.lt_succ_of_lt i.val.isLt⟩ = 0 :=
      Fintype.linearIndependent_iff.mp hwbar_ind _ hsumQ
    -- Remaining terms in hg are just r = k.castSucc (a k) and r = Fin.last n (b k)
    have hpair : g ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ • a k + g ⟨n, Nat.lt_succ_self n⟩ • b k = 0 := by
      rw [← hg]
      symm
      rw [Finset.sum_eq_add ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ ⟨n, Nat.lt_succ_self n⟩]
      · simp [k.isLt]
      · intro h; have := congrArg (fun z : Fin (n + 1) ↦ z.val) h; exact absurd this (ne_of_lt k.isLt)
      · rintro r _ ⟨hrk, hrn⟩
        by_cases hr : r.val < n
        · have hne : (⟨r.val, hr⟩ : Fin n) ≠ k := fun h ↦ hrk (Fin.ext (congrArg (fun z : Fin n ↦ z.val) h))
          have hgr := hg_ne ⟨⟨r.val, hr⟩, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩⟩
          change g r = 0 at hgr
          simp [hgr]
        · have hlt := r.isLt
          exact absurd (Fin.ext (show r.val = n by omega)) hrn
      · intro h; exact absurd (Finset.mem_univ _) h
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Use hab_ind to get g k = 0 and g n = 0
    have hgk : g ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ = 0 := by
      have := Fintype.linearIndependent_iff.mp hab_ind
        ![g ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩, g ⟨n, Nat.lt_succ_self n⟩]
        (by simpa [Fin.sum_univ_two] using hpair) 0
      exact this
    have hgn : g ⟨n, Nat.lt_succ_self n⟩ = 0 := by
      have := Fintype.linearIndependent_iff.mp hab_ind
        ![g ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩, g ⟨n, Nat.lt_succ_self n⟩]
        (by simpa [Fin.sum_univ_two] using hpair) 1
      exact this
    intro r
    by_cases hr : r.val < n
    · by_cases heq : (⟨r.val, hr⟩ : Fin n) = k
      · have : r = ⟨k.val, Nat.lt_succ_of_lt k.isLt⟩ := Fin.ext (congrArg (fun z : Fin n ↦ z.val) heq)
        rw [this]; exact hgk
      · exact hg_ne ⟨⟨r.val, hr⟩, Finset.mem_erase.mpr ⟨heq, Finset.mem_univ _⟩⟩
    · have hlt := r.isLt
      have : r = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (show r.val = n by omega)
      rw [this]; exact hgn
  -- Step 2: Zariski-open intersection over k : Fin n to pick a single (s*, t*) : Fin n × Bool → E
  have hpoly : ∀ k : Fin n, ∃ P_k : MvPolynomial (Fin n × Bool) E, P_k ≠ 0 ∧
      ∀ st : Fin n × Bool → E, eval st P_k ≠ 0 →
        LinearIndependent E (fun r : Fin (n + 1) ↦
          if hr : r.val < n then
            if (⟨r.val, hr⟩ : Fin n) = k then a k
            else st (⟨r.val, hr⟩, false) • a ⟨r.val, hr⟩ + st (⟨r.val, hr⟩, true) • b ⟨r.val, hr⟩
          else b k) := by
    intro k
    obtain ⟨s₀, t₀, hind₀⟩ := hstep1 k
    obtain ⟨ι, hdet₀⟩ := exists_submatrix_det_ne_zero_of_linearIndependent hind₀
    let Mpoly : Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin n × Bool) E) :=
      Matrix.of fun r c ↦
        if hr : r.val < n then
          if (⟨r.val, hr⟩ : Fin n) = k then C (a k (ι c))
          else X (⟨r.val, hr⟩, false) * C (a ⟨r.val, hr⟩ (ι c)) +
               X (⟨r.val, hr⟩, true) * C (b ⟨r.val, hr⟩ (ι c))
        else C (b k (ι c))
    refine ⟨Mpoly.det, ?_, ?_⟩
    · intro h0
      let st₀ : Fin n × Bool → E := fun p ↦ if p.2 then t₀ p.1 else s₀ p.1
      have hev := congrArg (MvPolynomial.eval st₀) h0
      rw [map_zero, RingHom.map_det] at hev
      apply hdet₀
      convert hev using 1
      congr 1; ext r c
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Mpoly, Matrix.of_apply]
      split_ifs <;> simp [st₀]
    · intro st hne
      rw [RingHom.map_det] at hne
      let Mst : Matrix (Fin (n + 1)) (Fin (n + 1)) E :=
        (MvPolynomial.eval st).mapMatrix Mpoly
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hvec : Matrix.vecMul g Mst = 0 := by
        ext c
        have hc := congrFun hg (ι c)
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc
        simp only [Matrix.vecMul, dotProduct, Mst, RingHom.mapMatrix_apply, Matrix.map_apply,
          Mpoly, Matrix.of_apply, Pi.zero_apply]
        rw [← hc]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        split_ifs <;> simp
      have hadj := congrArg (fun v ↦ Matrix.vecMul v Mst.adjugate) hvec
      rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one,
        Matrix.zero_vecMul] at hadj
      intro r
      have hr := congrFun hadj r
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hr
      exact (mul_eq_zero.mp hr).resolve_left hne
  choose Pk hPk0 hPk_ind using hpoly
  have hprod0 : (∏ k : Fin n, Pk k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hPk0 k
  obtain ⟨st, hst⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod0
  rw [map_prod, Finset.prod_ne_zero_iff] at hst
  let u : Fin n → (σ → E) := fun i ↦ st (i, false) • a i + st (i, true) • b i
  have hkind : ∀ k : Fin n, LinearIndependent E (fun r : Fin (n + 1) ↦
      if hr : r.val < n then
        if (⟨r.val, hr⟩ : Fin n) = k then a k else u ⟨r.val, hr⟩
      else b k) := fun k ↦ hPk_ind k st (hst k (Finset.mem_univ k))
  -- Notice each u i ≠ 0 (since n ≥ 2, pick k ≠ i, u i appears in hkind k)
  have hu_ne : ∀ i : Fin n, u i ≠ 0 := by
    intro i
    obtain ⟨k, hki⟩ : ∃ k : Fin n, k ≠ i := by
      by_cases hi0 : i = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, fun h ↦ by
          have := congrArg (fun z : Fin n ↦ z.val) (h.trans hi0)
          simp at this⟩
      · exact ⟨⟨0, by omega⟩, Ne.symm hi0⟩
    have hli := hkind k
    have hnz := hli.ne_zero ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    simpa [i.isLt, Ne.symm hki] using hnz
  -- And u is linearly independent, and for every k, L k ⊄ span(u)
  have hu_ind : LinearIndependent E u := by
    let k0 : Fin n := ⟨0, by omega⟩
    have hli := hkind k0
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : ∑ r : Fin (n + 1),
        (if hr : r.val < n then
          if (⟨r.val, hr⟩ : Fin n) = k0 then g k0 * st (k0, false) else g ⟨r.val, hr⟩
        else g k0 * st (k0, true)) •
        (if hr : r.val < n then
          if (⟨r.val, hr⟩ : Fin n) = k0 then a k0 else u ⟨r.val, hr⟩
        else b k0) = 0 := by
      rw [← hg]
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_last, lt_irrefl]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0),
          ← Finset.add_sum_erase (s := Finset.univ) (f := fun i : Fin n ↦ g i • u i) (Finset.mem_univ k0)]
      simp only [↓reduceIte]
      have hrest : (∑ x ∈ Finset.univ.erase k0,
          (if x = k0 then g k0 * st (k0, false) else g x) • (if x = k0 then a k0 else u x)) =
          ∑ x ∈ Finset.univ.erase k0, g x • u x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hne : x ≠ k0 := (Finset.mem_erase.mp hx).1
        simp [hne]
      rw [hrest]
      have huk0 : g k0 • u k0 = (g k0 * st (k0, false)) • a k0 + (g k0 * st (k0, true)) • b k0 := by
        simp [u, smul_add, mul_smul]
      rw [huk0]; abel
    have hzero := Fintype.linearIndependent_iff.mp hli _ hg'
    intro i
    by_cases hik : i = k0
    · subst hik
      have h1 := hzero ⟨k0.val, Nat.lt_succ_of_lt k0.isLt⟩
      have h2 := hzero ⟨n, Nat.lt_succ_self n⟩
      simp only [k0.isLt, ↓reduceDIte, lt_irrefl] at h1 h2
      by_contra hgk0
      have hs0 : st (k0, false) = 0 := (mul_eq_zero.mp h1).resolve_left hgk0
      have ht0 : st (k0, true) = 0 := (mul_eq_zero.mp h2).resolve_left hgk0
      apply hu_ne k0
      simp [u, hs0, ht0]
    · have h1 := hzero ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      simpa [i.isLt, hik] using h1
  -- Step 3: For each k, either a k ∉ span u or b k ∉ span u; find v_k ∈ U^⊥ with f_k · v_k ≠ 0
  let U : Submodule E (σ → E) := Submodule.span E (Set.range u)
  have hnot_both : ∀ k : Fin n, a k ∉ U ∨ b k ∉ U := by
    intro k
    by_contra hboth
    push Not at hboth
    have hsub : Submodule.span E (Set.range (fun r : Fin (n + 1) ↦
        if hr : r.val < n then
          if (⟨r.val, hr⟩ : Fin n) = k then a k else u ⟨r.val, hr⟩
        else b k)) ≤ U := by
      rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      dsimp only
      split_ifs
      · exact hboth.1
      · exact Submodule.subset_span ⟨_, rfl⟩
      · exact hboth.2
    have hle := Submodule.finrank_mono hsub
    rw [finrank_span_eq_card (hkind k), Fintype.card_fin] at hle
    have hUfin : Module.finrank E U = n := by
      rw [finrank_span_eq_card hu_ind, Fintype.card_fin]
    omega
  -- Choose f k ∈ {a k, b k} with f k ∉ U
  let fk : Fin n → (σ → E) := fun k ↦ if a k ∈ U then b k else a k
  have hfk_notMem : ∀ k : Fin n, fk k ∉ U := fun k ↦ by
    dsimp only [fk]
    by_cases ha : a k ∈ U
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ha h]
      exact (hnot_both k).resolve_left (not_not.mpr ha)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ha]
      exact ha
  -- Duality: for each k, ∃ v_k : σ → E with ∀ i, vecDot (u i) v_k = 0 and vecDot (fk k) v_k ≠ 0
  have hex_v : ∀ k : Fin n, ∃ vk : σ → E, (∀ i : Fin n, vecDot (u i) vk = 0) ∧ vecDot (fk k) vk ≠ 0 := by
    intro k
    have hq_ne : U.mkQ (fk k) ≠ 0 := by
      intro h0
      exact hfk_notMem k ((Submodule.Quotient.mk_eq_zero U).mp h0)
    obtain ⟨ψ, hψ⟩ := exists_linearMap_ne_zero (E := E) hq_ne
    let φ : (σ → E) →ₗ[E] E := ψ.comp U.mkQ
    let vk : σ → E := fun x ↦ φ (Pi.single x 1)
    have hφ_eq (w : σ → E) : φ w = vecDot w vk := by
      have hw : w = ∑ x : σ, w x • Pi.single x (1 : E) := by
        ext y; simp [Pi.single_apply]
      conv_lhs => rw [hw]
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    refine ⟨vk, fun i ↦ ?_, ?_⟩
    · rw [← hφ_eq (u i)]
      change ψ (U.mkQ (u i)) = 0
      have hmem : u i ∈ U := Submodule.subset_span ⟨i, rfl⟩
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hmem, map_zero]
    · rw [← hφ_eq (fk k)]
      exact hψ
  choose vk hvkU hvk_ne using hex_v
  -- Combine vk with scalars c : Fin n → E so that vecDot (fk k) (∑ j, c j • vk j) ≠ 0 for all k
  let Qpoly : Fin n → MvPolynomial (Fin n) E :=
    fun k ↦ ∑ j : Fin n, C (vecDot (fk k) (vk j)) * X j
  have hQne : ∀ k : Fin n, Qpoly k ≠ 0 := by
    intro k h0
    have hc := congrArg (fun p : MvPolynomial (Fin n) E ↦ p.coeff (Finsupp.single k 1)) h0
    simp only [Qpoly, coeff_sum, coeff_C_mul, coeff_X] at hc
    rw [Finset.sum_eq_single k] at hc
    · simp only [ite_true, mul_one] at hc
      exact hvk_ne k hc
    · intro j _ hjk
      have hne' : Finsupp.single j (1 : ℕ) ≠ Finsupp.single k 1 := fun heq ↦ by
        have := congrArg (fun f : Fin n →₀ ℕ ↦ f j) heq
        simp [hjk] at this
      simp [hne']
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hQprod : (∏ k : Fin n, Qpoly k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ hQne k
  obtain ⟨cstar, hcstar⟩ := CubeType.exists_eval_ne_zero_iff.mpr hQprod
  rw [map_prod, Finset.prod_ne_zero_iff] at hcstar
  let v : σ → E := ∑ j : Fin n, cstar j • vk j
  have hvU (i : Fin n) : vecDot (u i) v = 0 := by
    simp only [v, vecDot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hmul : (∑ x : σ, u i x * (cstar j * vk j x)) = cstar j * vecDot (u i) (vk j) := by
      rw [vecDot, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hmul, hvkU j i, mul_zero]
  have hvfk (k : Fin n) : vecDot (fk k) v ≠ 0 := by
    have hk := hcstar k (Finset.mem_univ k)
    have hev : eval cstar (Qpoly k) = vecDot (fk k) v := by
      simp only [Qpoly, map_sum, map_mul, eval_C, eval_X, v, vecDot, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rwa [← hev]
  -- Now for each k, vecDot (a k) v • b k - vecDot (b k) v • a k = λ_k • u k with λ_k ≠ 0!
  have hw_eq : ∀ k : Fin n, ∃ lam : E, lam ≠ 0 ∧
      vecDot (a k) v • b k - vecDot (b k) v • a k = lam • u k := by
    intro k
    have hu0 : st (k, false) * vecDot (a k) v + st (k, true) * vecDot (b k) v = 0 := by
      have h1 := hvU k
      simp only [u, vecDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
      have h2 : (∑ x : σ, (st (k, false) * a k x + st (k, true) * b k x) * v x) =
          st (k, false) * vecDot (a k) v + st (k, true) * vecDot (b k) v := by
        simp only [vecDot, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      exact h2.symm.trans h1
    have hnot0 : vecDot (a k) v ≠ 0 ∨ vecDot (b k) v ≠ 0 := by
      have h := hvfk k
      dsimp only [fk] at h
      by_cases ha : a k ∈ U
      · rw [ite_eq_left_iff.mpr fun h' ↦ absurd ha h'] at h; exact Or.inr h
      · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' ha] at h; exact Or.inl h
    by_cases hs : st (k, false) = 0
    · have ht : st (k, true) ≠ 0 := fun ht0 ↦ hu_ne k (by simp [u, hs, ht0])
      have hbv0 : vecDot (b k) v = 0 := by
        rw [hs, zero_mul, zero_add] at hu0
        exact (mul_eq_zero.mp hu0).resolve_left ht
      have hav0 : vecDot (a k) v ≠ 0 := hnot0.resolve_right (not_not.mpr hbv0)
      refine ⟨vecDot (a k) v * (st (k, true))⁻¹, mul_ne_zero hav0 (inv_ne_zero ht), ?_⟩
      simp only [u, hs, zero_smul, zero_add, hbv0, sub_zero, smul_smul]
      rw [mul_assoc, inv_mul_cancel₀ ht, mul_one]
    · have hav : vecDot (a k) v = -(st (k, false))⁻¹ * st (k, true) * vecDot (b k) v := by
        apply mul_left_cancel₀ hs
        have hinv : st (k, false) * (st (k, false))⁻¹ = 1 := mul_inv_cancel₀ hs
        linear_combination hu0 + st (k, true) * vecDot (b k) v * hinv
      have hbv0 : vecDot (b k) v ≠ 0 := by
        intro hb0
        have ha0 : vecDot (a k) v = 0 := by rw [hav, hb0, mul_zero]
        exact hnot0.elim (fun h ↦ h ha0) (fun h ↦ h hb0)
      refine ⟨-(st (k, false))⁻¹ * vecDot (b k) v, mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hs)) hbv0, ?_⟩
      ext x
      simp only [u, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hav]
      have hinv : (st (k, false))⁻¹ * st (k, false) = 1 := inv_mul_cancel₀ hs
      linear_combination (vecDot (b k) v * a k x) * hinv
  choose lam hlam_ne hlam_eq using hw_eq
  refine ⟨v, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' : ∑ i : Fin n, (g i * lam i) • u i = 0 := by
    rw [← hg]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hlam_eq i, mul_smul]
  have hz := Fintype.linearIndependent_iff.mp hu_ind _ hg'
  intro i
  exact (mul_eq_zero.mp (hz i)).resolve_right (hlam_ne i)

end LiJacobian

/-! ### Characteristic-zero Jacobian criterion for algebraic independence of ratios -/

section FracDeriv

variable {E : Type*} [Field E] {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- Partial derivative on `FractionRing (MvPolynomial σ E)` extending `MvPolynomial.pderiv x`. -/
noncomputable def fracDeriv (x : σ) (z : FractionRing (MvPolynomial σ E)) :
    FractionRing (MvPolynomial σ E) :=
  Localization.liftOn z
    (fun p (q : nonZeroDivisors (MvPolynomial σ E)) ↦
      algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E))
          (pderiv x p * q.val - p * pderiv x q.val) /
        (algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) q.val) ^ 2)
    (by
      intro p₁ p₂ q₁ q₂ h
      obtain ⟨c, hc⟩ := Localization.r_iff_exists.mp h
      have hq₁ : algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) q₁.val ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors q₁.property
      have hq₂ : algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) q₂.val ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors q₂.property
      have hc0 : c.val ≠ 0 := nonZeroDivisors.ne_zero c.property
      have hrel : p₁ * q₂.val = p₂ * q₁.val := mul_left_cancel₀ hc0 (by
        have h' : c.val * (p₁ * q₂.val) = c.val * (p₂ * q₁.val) := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using hc
        exact h')
      have hd := congrArg (pderiv x) hrel
      simp only [Derivation.leibniz, smul_eq_mul] at hd
      rw [div_eq_div_iff (pow_ne_zero 2 hq₁) (pow_ne_zero 2 hq₂)]
      simp only [← map_pow, ← map_mul]
      congr 1
      linear_combination q₁.val * q₂.val * hd - (q₂.val * pderiv x q₁.val + q₁.val * pderiv x q₂.val) * hrel)

omit [Fintype σ] [DecidableEq σ] in
theorem fracDeriv_mk [Fintype σ] [DecidableEq σ] (x : σ) (p : MvPolynomial σ E) (q : nonZeroDivisors (MvPolynomial σ E)) :
    fracDeriv x (Localization.mk p q) =
      algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E))
          (pderiv x p * q.val - p * pderiv x q.val) /
        (algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) q.val) ^ 2 :=
  Localization.liftOn_mk _ _ p q

omit [Fintype σ] [DecidableEq σ] in
private theorem mk_eq_div [Fintype σ] [DecidableEq σ] (p : MvPolynomial σ E) (q : nonZeroDivisors (MvPolynomial σ E)) :
    (Localization.mk p q : FractionRing (MvPolynomial σ E)) =
      algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) p /
        algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) q.val := by
  have hq : algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) q.val ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors q.property
  rw [eq_div_iff hq]
  have h1 : algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) q.val =
      Localization.mk q.val 1 := (Localization.mk_one_eq_algebraMap q.val).symm
  have h2 : algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) p =
      Localization.mk p 1 := (Localization.mk_one_eq_algebraMap p).symm
  rw [h1, h2, Localization.mk_mul, mul_one]
  exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by simp [mul_comm]))

theorem fracDeriv_algebraMap (x : σ) (p : MvPolynomial σ E) :
    fracDeriv x (algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) p) =
      algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) (pderiv x p) := by
  have hmk : algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) p =
      Localization.mk p 1 := (Localization.mk_one_eq_algebraMap p).symm
  rw [hmk, fracDeriv_mk]
  simp

theorem fracDeriv_add (x : σ) (u v : FractionRing (MvPolynomial σ E)) :
    fracDeriv x (u + v) = fracDeriv x u + fracDeriv x v := by
  induction u using Localization.induction_on with
  | H u =>
    induction v using Localization.induction_on with
    | H v =>
      rcases u with ⟨p₁, q₁⟩
      rcases v with ⟨p₂, q₂⟩
      rw [Localization.add_mk, fracDeriv_mk, fracDeriv_mk, fracDeriv_mk]
      have hq₁ : algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) q₁.val ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors q₁.property
      have hq₂ : algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) q₂.val ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors q₂.property
      rw [div_add_div _ _ (pow_ne_zero 2 hq₁) (pow_ne_zero 2 hq₂),
        div_eq_div_iff (pow_ne_zero 2 (by simp [hq₁, hq₂])) (mul_ne_zero (pow_ne_zero 2 hq₁) (pow_ne_zero 2 hq₂))]
      simp only [Submonoid.coe_mul, map_mul, map_add, map_sub, Derivation.leibniz, smul_eq_mul]
      ring

theorem fracDeriv_mul (x : σ) (u v : FractionRing (MvPolynomial σ E)) :
    fracDeriv x (u * v) = u * fracDeriv x v + fracDeriv x u * v := by
  induction u using Localization.induction_on with
  | H u =>
    induction v using Localization.induction_on with
    | H v =>
      rcases u with ⟨p₁, q₁⟩
      rcases v with ⟨p₂, q₂⟩
      rw [Localization.mk_mul, fracDeriv_mk, fracDeriv_mk, fracDeriv_mk]
      have hq₁ : algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) q₁.val ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors q₁.property
      have hq₂ : algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) q₂.val ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors q₂.property
      have hu : Localization.mk p₁ q₁ =
          algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) p₁ /
          algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) q₁.val :=
        mk_eq_div p₁ q₁
      have hv : Localization.mk p₂ q₂ =
          algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) p₂ /
          algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) q₂.val :=
        mk_eq_div p₂ q₂
      rw [hu, hv]
      simp only [Submonoid.coe_mul, map_mul, map_add, map_sub, Derivation.leibniz, smul_eq_mul]
      field_simp [hq₁, hq₂]
      ring

theorem fracDeriv_div (x : σ) (p q : MvPolynomial σ E) (hq : q ≠ 0) :
    fracDeriv x (algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) p /
        algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) q) =
      algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E))
          (pderiv x p * q - p * pderiv x q) /
        (algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) q) ^ 2 := by
  have hmem : q ∈ nonZeroDivisors (MvPolynomial σ E) := mem_nonZeroDivisors_of_ne_zero hq
  have hmk : algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) p /
      algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) q =
      Localization.mk p ⟨q, hmem⟩ := (mk_eq_div p ⟨q, hmem⟩).symm
  rw [hmk, fracDeriv_mk]

theorem fracDeriv_C (x : σ) (c : E) :
    fracDeriv x (algebraMap E (FractionRing (MvPolynomial σ E)) c) = 0 := by
  have h : algebraMap E (FractionRing (MvPolynomial σ E)) c =
      algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) (C c) := rfl
  rw [h, fracDeriv_algebraMap, pderiv_C, map_zero]

/-- Chain rule for `fracDeriv` on `aeval z F`. -/
theorem fracDeriv_aeval {n : ℕ} (x : σ) (z : Fin n → FractionRing (MvPolynomial σ E))
    (F : MvPolynomial (Fin n) E) :
    fracDeriv x (aeval z F) = ∑ i : Fin n, aeval z (pderiv i F) * fracDeriv x (z i) := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    simp [fracDeriv_C]
  | add p q hp hq =>
    simp only [map_add, fracDeriv_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p k ih =>
    rw [map_mul, aeval_X, fracDeriv_mul, ih]
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, aeval_X,
      add_mul, Finset.sum_add_distrib]
    have hsingle : (∑ i : Fin n, aeval z p * aeval z (pderiv i (X k : MvPolynomial (Fin n) E)) *
        fracDeriv x (z i)) = aeval z p * fracDeriv x (z k) := by
      rw [Finset.sum_eq_single k]
      · simp [pderiv_X]
      · intro i _ hik; simp [pderiv_X, Pi.single_eq_of_ne (Ne.symm hik)]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hsingle]
    have hmul : (∑ i : Fin n, aeval z (pderiv i p) * fracDeriv x (z i)) * z k =
        ∑ i : Fin n, z k * aeval z (pderiv i p) * fracDeriv x (z i) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hmul, add_comm]

/-- A polynomial of positive total degree has a partial derivative of strictly smaller total degree. -/
private theorem totalDegree_pderiv_lt {n : ℕ} {F : MvPolynomial (Fin n) E}
    (i : Fin n) (hpi : pderiv i F ≠ 0) :
    (pderiv i F).totalDegree < F.totalDegree := by
  classical
  have hsup : (pderiv i F).support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr fun he ↦ hpi (MvPolynomial.support_eq_empty.mp he)
  rw [MvPolynomial.totalDegree, Finset.sup_lt_iff (by
    obtain ⟨m, hm⟩ := hsup
    have hm' : m + Finsupp.single i 1 ∈ F.support := by
      have hc := mem_support_iff.mp hm
      rw [coeff_pderiv] at hc
      exact mem_support_iff.mpr (left_ne_zero_of_mul hc)
    have hlt : 0 < (m + Finsupp.single i 1).sum fun _ e ↦ e := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
      omega
    exact lt_of_lt_of_le hlt (le_totalDegree hm'))]
  intro m hm
  have hc := mem_support_iff.mp hm
  rw [coeff_pderiv] at hc
  have hm' : m + Finsupp.single i 1 ∈ F.support := mem_support_iff.mpr (left_ne_zero_of_mul hc)
  have hle : (m + Finsupp.single i 1).sum (fun _ e ↦ e) ≤ F.totalDegree := le_totalDegree hm'
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl] at hle
  omega

/-- In characteristic zero, a polynomial with all partial derivatives zero is constant. -/
private theorem eq_C_of_pderiv_eq_zero [CharZero E] {n : ℕ} {F : MvPolynomial (Fin n) E}
    (h : ∀ i : Fin n, pderiv i F = 0) : F = C (F.coeff 0) := by
  ext d
  by_cases hd0 : d = 0
  · subst hd0; simp
  · rw [coeff_C, ite_eq_right_iff.mpr fun h0 ↦ absurd h0.symm hd0]
    obtain ⟨i, hi⟩ : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hd0
    have hdi : 0 < d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
    let d' : Fin n →₀ ℕ := d - Finsupp.single i 1
    have hd_eq : d' + Finsupp.single i 1 = d := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [d']; omega
      · simp [d', hji]
    have hpi := congrArg (fun p : MvPolynomial (Fin n) E ↦ p.coeff d') (h i)
    rw [coeff_pderiv, hd_eq, AddMonoidAlgebra.coeff_zero] at hpi
    have hne : ((d' i : E) + 1) ≠ 0 := by
      rw [← Nat.cast_one, ← Nat.cast_add]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    exact (mul_eq_zero.mp hpi).resolve_right hne

/-- **Characteristic-zero Jacobian criterion**: if linear polynomials `pa_i, pb_i ∈ E[X_σ]` have
`pa_i ≠ 0` and their Jacobian rows `w_i(v) = pa_i(v) b_i - pb_i(v) a_i` are linearly independent
at some point `v : σ → E`, then the ratios `-pb_i / pa_i` are algebraically independent over `E`. -/
theorem algIndep_neg_div_of_jacobian [CharZero E] {n : ℕ}
    (a b : Fin n → (σ → E))
    (ha_ne : ∀ i : Fin n, (∑ x : σ, C (a i x) * X x : MvPolynomial σ E) ≠ 0)
    (hv : ∃ v : σ → E, LinearIndependent E
      (fun i : Fin n ↦ vecDot (a i) v • b i - vecDot (b i) v • a i)) :
    Function.Injective
      (aeval (fun i : Fin n ↦
        -(algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E))
            (∑ x : σ, C (b i x) * X x)) /
          algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E))
            (∑ x : σ, C (a i x) * X x)) :
        MvPolynomial (Fin n) E →ₐ[E] FractionRing (MvPolynomial σ E)) := by
  classical
  let pa : Fin n → MvPolynomial σ E := fun i ↦ ∑ x : σ, C (a i x) * X x
  let pb : Fin n → MvPolynomial σ E := fun i ↦ ∑ x : σ, C (b i x) * X x
  let z : Fin n → FractionRing (MvPolynomial σ E) :=
    fun i ↦ -(algebraMap _ _ (pb i)) / algebraMap _ _ (pa i)
  have hpa_deriv (i : Fin n) (x : σ) : pderiv x (pa i) = C (a i x) := by
    simp only [pa, map_sum, Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul, mul_zero, add_zero]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx; simp [Pi.single_eq_of_ne hyx]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  have hpb_deriv (i : Fin n) (x : σ) : pderiv x (pb i) = C (b i x) := by
    simp only [pb, map_sum, Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul, mul_zero, add_zero]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx; simp [Pi.single_eq_of_ne hyx]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  have hpa_eval (i : Fin n) (v : σ → E) : eval v (pa i) = vecDot (a i) v := by
    simp [pa, vecDot]
  have hpb_eval (i : Fin n) (v : σ → E) : eval v (pb i) = vecDot (b i) v := by
    simp [pb, vecDot]
  obtain ⟨v, hv_ind⟩ := hv
  obtain ⟨ι, hdet_v⟩ := exists_submatrix_det_ne_zero_of_linearIndependent hv_ind
  let J : Matrix (Fin n) (Fin n) (MvPolynomial σ E) :=
    Matrix.of fun i j ↦ pa i * C (b i (ι j)) - pb i * C (a i (ι j))
  have hdet_J : J.det ≠ 0 := by
    intro h0
    have hev := congrArg (MvPolynomial.eval v) h0
    rw [map_zero, RingHom.map_det] at hev
    apply hdet_v
    convert hev using 1
    congr 1; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, J, Matrix.of_apply,
      map_sub, map_mul, eval_C, hpa_eval, hpb_eval, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  let JF : Matrix (Fin n) (Fin n) (FractionRing (MvPolynomial σ E)) :=
    (algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E))).mapMatrix J
  have hdet_JF : JF.det ≠ 0 := by
    rw [show JF.det = algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) J.det from
      (RingHom.map_det _ J).symm]
    intro h0
    exact hdet_J (IsFractionRing.injective (MvPolynomial σ E) (FractionRing (MvPolynomial σ E))
      (by rw [h0, map_zero]))
  -- Prove injectivity by showing kernel is 0 via strong induction on totalDegree
  rw [injective_iff_map_eq_zero]
  suffices hmain : ∀ d : ℕ, ∀ F : MvPolynomial (Fin n) E, F.totalDegree ≤ d →
      aeval z F = 0 → F = 0 by
    intro F hF; exact hmain F.totalDegree F le_rfl hF
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro F hFd hFz
  by_cases hF0 : F = 0
  · exact hF0
  have hpderiv_zero : ∀ i : Fin n, pderiv i F = 0 := by
    have hvec : Matrix.vecMul
        (fun i : Fin n ↦ aeval z (pderiv i F) *
          (-(algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) (pa i)) ^ 2)⁻¹) JF = 0 := by
      ext j
      have hch := congrArg (fracDeriv (ι j)) hFz
      have h0 : fracDeriv (ι j) (0 : FractionRing (MvPolynomial σ E)) = 0 := by
        simpa [map_zero] using fracDeriv_C (E := E) (σ := σ) (ι j) 0
      rw [h0, fracDeriv_aeval] at hch
      simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, JF, RingHom.mapMatrix_apply,
        Matrix.map_apply, J, Matrix.of_apply]
      rw [← hch]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hzi : fracDeriv (ι j) (z i) =
          algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E))
            (-(C (b i (ι j)) * pa i - pb i * C (a i (ι j)))) /
          (algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) (pa i)) ^ 2 := by
        have hz' : z i = algebraMap _ _ (-pb i) / algebraMap _ _ (pa i) := by
          simp [z, neg_div]
        rw [hz', fracDeriv_div (ι j) (-pb i) (pa i) (ha_ne i), map_neg, hpb_deriv, hpa_deriv]
        congr 1; congr 1; ring
      rw [hzi]
      have hpa0 : algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) (pa i) ≠ 0 := by
        intro h
        exact ha_ne i (IsFractionRing.injective (MvPolynomial σ E) (FractionRing (MvPolynomial σ E))
          (by rw [h, map_zero]))
      simp only [map_neg, map_sub, map_mul]
      field_simp [hpa0]
    have hadj := congrArg (fun w ↦ Matrix.vecMul w JF.adjugate) hvec
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one,
      Matrix.zero_vecMul] at hadj
    intro i
    have hi := congrFun hadj i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    have hprod0 := (mul_eq_zero.mp hi).resolve_left hdet_JF
    have hpa0 : algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) (pa i) ≠ 0 := by
      intro h
      exact ha_ne i (IsFractionRing.injective (MvPolynomial σ E) (FractionRing (MvPolynomial σ E))
        (by rw [h, map_zero]))
    have hinv0 : (-(algebraMap (MvPolynomial σ E) (FractionRing (MvPolynomial σ E)) (pa i)) ^ 2)⁻¹ ≠ 0 :=
      inv_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hpa0))
    have hpi_z : aeval z (pderiv i F) = 0 := (mul_eq_zero.mp hprod0).resolve_right hinv0
    by_contra hpi_ne
    have hlt : (pderiv i F).totalDegree < d := lt_of_lt_of_le (totalDegree_pderiv_lt i hpi_ne) hFd
    exact hpi_ne (ih (pderiv i F).totalDegree hlt (pderiv i F) le_rfl hpi_z)
  have hFC := eq_C_of_pderiv_eq_zero hpderiv_zero
  rw [hFC, aeval_C] at hFz
  have hc0 : F.coeff 0 = 0 := by
    have hinj := (algebraMap E (FractionRing (MvPolynomial σ E))).injective
    exact hinj (by rw [hFz, map_zero])
  rw [hFC, hc0, map_zero]

end FracDeriv

end IntegrableSystems.BHCC.Quadric


