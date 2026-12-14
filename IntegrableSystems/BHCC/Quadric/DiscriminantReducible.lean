module

public import IntegrableSystems.BHCC.Quadric.DiscriminantFirstJet
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# O1 Dominant Reducible Layer Reduction

Formalizes `docs/conjectures/o1-reducible-layer-reduction.md`:
when `layerAlpha P = 0`, `layerBeta P = C b * H`, `layerGamma P = C g * H` with
`b ≠ 0`, `g ≠ 0`, `H.totalDegree = 1`, and `H ∣ layerDelta P`, there exists a
regular consecutive layered pair with proportional gradients (`HasRegularPropGradPair P`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.Quadric

open MvPolynomial
open IntegrableSystems.Cube

section ReducibleLayer

variable {K : Type*} [Field K]

private theorem assoc_of_dvd_irr {R : Type*} [CommRing R] {a b : R}
    (hb : Irreducible b) (hna : ¬ IsUnit a) (hdvd : a ∣ b) : Associated a b := by
  obtain ⟨u, hu⟩ := hdvd
  rcases hb.isUnit_or_isUnit hu with ha | hu_unit
  · exact False.elim (hna ha)
  · exact ⟨hu_unit.unit, hu.symm⟩

/-- Elementary invariant-affine-subspace eigenvector lemma for the 4×4 cyclic matrix
`C(z₀, z₁, z₂, z₃) = (z₁, z₂, z₃, κ z₀)` over an algebraically closed field of
characteristic zero (`o1-reducible-layer-reduction.md` §4). -/
theorem exists_cyclic4_eigenvector_in_affine_image [IsAlgClosed K] [CharZero K]
    (κ : K) (hκ : κ ≠ 0)
    (A : (Fin 4 → K) →ₗ[K] (Fin 4 → K)) (b : Fin 4 → K)
    (hne0 : ∃ y : Fin 4 → K, A y + b ≠ 0)
    (hinv : ∀ y : Fin 4 → K, ∃ y' : Fin 4 → K,
      A y' + b = ![ (A y + b) 1, (A y + b) 2, (A y + b) 3, κ * (A y + b) 0 ]) :
    ∃ (y : Fin 4 → K) (ω : K), ω ≠ 0 ∧ A y + b ≠ 0 ∧
      ![ (A y + b) 1, (A y + b) 2, (A y + b) 3, κ * (A y + b) 0 ] = ω • (A y + b) := by
  let Cmat : Module.End K (Fin 4 → K) :=
    { toFun := fun z ↦ ![z 1, z 2, z 3, κ * z 0]
      map_add' := fun x y ↦ by funext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun r x ↦ by funext i; fin_cases i <;> simp [mul_left_comm] }
  have hC4 (z : Fin 4 → K) : Cmat (Cmat (Cmat (Cmat z))) = κ • z := by
    funext i; fin_cases i <;> simp [Cmat]
  have hC_inj : Function.Injective Cmat := by
    intro x y hxy
    funext i
    fin_cases i
    · have h3 := congrFun hxy 3
      simp only [Cmat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons] at h3
      exact mul_left_cancel₀ hκ h3
    · simpa [Cmat] using congrFun hxy 0
    · simpa [Cmat] using congrFun hxy 1
    · simpa [Cmat] using congrFun hxy 2
  have hinvC (y : Fin 4 → K) : ∃ y' : Fin 4 → K, A y' + b = Cmat (A y + b) := hinv y
  have hzero_case (h0 : ∃ y0 : Fin 4 → K, A y0 + b = 0) :
      ∃ (y : Fin 4 → K) (ω : K), ω ≠ 0 ∧ A y + b ≠ 0 ∧ Cmat (A y + b) = ω • (A y + b) := by
    obtain ⟨y0, hy0⟩ := h0
    have hb_mem : b ∈ LinearMap.range A := ⟨-y0, by rw [map_neg]; linear_combination -hy0⟩
    have hmem_iff (z : Fin 4 → K) : (∃ y, A y + b = z) ↔ z ∈ LinearMap.range A := by
      constructor
      · rintro ⟨y, rfl⟩
        exact Submodule.add_mem _ ⟨y, rfl⟩ hb_mem
      · rintro ⟨y, rfl⟩
        exact ⟨y + y0, by rw [map_add]; linear_combination hy0⟩
    let V : Submodule K (Fin 4 → K) := LinearMap.range A
    have hV_inv : ∀ v : V, Cmat v.1 ∈ V := by
      intro ⟨v, hv⟩
      obtain ⟨y, hy⟩ := (hmem_iff v).mpr hv
      obtain ⟨y', hy'⟩ := hinvC y
      exact (hmem_iff _).mp ⟨y', by rw [hy', hy]⟩
    let f : Module.End K V :=
      { toFun := fun v ↦ ⟨Cmat v.1, hV_inv v⟩
        map_add' := fun u v ↦ Subtype.ext (Cmat.map_add u.1 v.1)
        map_smul' := fun r v ↦ Subtype.ext (Cmat.map_smul r v.1) }
    have : Nontrivial V := by
      obtain ⟨y, hy⟩ := hne0
      exact ⟨⟨⟨A y + b, (hmem_iff _).mp ⟨y, rfl⟩⟩, 0, fun h ↦ hy (congrArg Subtype.val h)⟩⟩
    obtain ⟨ω, hω_ev⟩ := Module.End.exists_eigenvalue f
    obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hω_ev
    have hfv : f v = ω • v := (Module.End.mem_eigenspace_iff.mp hv_mem)
    have hv1_ne : v.1 ≠ 0 := fun h ↦ hv_ne (Subtype.ext h)
    have hCv : Cmat v.1 = ω • v.1 := congrArg Subtype.val hfv
    have hω_ne : ω ≠ 0 := by
      intro h0
      rw [h0, zero_smul] at hCv
      exact hv1_ne (hC_inj (hCv.trans Cmat.map_zero.symm))
    obtain ⟨y, hy⟩ := (hmem_iff v.1).mpr v.2
    exact ⟨y, ω, hω_ne, hy ▸ hv1_ne, by rw [hy]; exact hCv⟩
  obtain ⟨y1, _⟩ := hne0
  obtain ⟨y2, hy2⟩ := hinvC y1
  obtain ⟨y3, hy3⟩ := hinvC y2
  obtain ⟨y4, hy4⟩ := hinvC y3
  obtain ⟨y5, hy5⟩ := hinvC y4
  have h5_eq : A y5 + b = κ • (A y1 + b) := by
    rw [hy5, hy4, hy3, hy2, hC4]
  by_cases hκ1 : κ = 1
  · have h4ne : (4 : K) ≠ 0 := by norm_num
    let ya : Fin 4 → K := (4 : K)⁻¹ • (y1 + y2 + y3 + y4)
    have hya : A ya + b =
        (4 : K)⁻¹ • ((A y1 + b) + (A y2 + b) + (A y3 + b) + (A y4 + b)) := by
      simp only [ya, map_smul, map_add]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [h4ne]; ring
    have hfix : Cmat (A ya + b) = A ya + b := by
      rw [hya, map_smul, map_add, map_add, map_add, ← hy2, ← hy3, ← hy4, ← hy5, h5_eq, hκ1,
        one_smul]
      ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    by_cases hya0 : A ya + b = 0
    · exact hzero_case ⟨ya, hya0⟩
    · exact ⟨ya, 1, one_ne_zero, hya0, by rw [one_smul]; exact hfix⟩
  · have h1κ : (1 - κ : K) ≠ 0 := sub_ne_zero.mpr (Ne.symm hκ1)
    let y0 : Fin 4 → K := (1 - κ)⁻¹ • (y5 - κ • y1)
    have hy0 : A y0 + b = 0 := by
      simp only [y0, map_smul, map_sub]
      ext i
      have h5i := congrFun h5_eq i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h5i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, smul_eq_mul]
      have hAy5 : A y5 i = κ * A y1 i + (κ - 1) * b i := by linear_combination h5i
      rw [hAy5]
      field_simp [h1κ]; ring
    exact hzero_case ⟨y0, hy0⟩

private theorem eval_poly_vec {n : ℕ} (p : MvPolynomial (Fin n) K) (hdeg : p.totalDegree ≤ 1) :
    ∃ (L : (Fin n → K) →ₗ[K] K) (c : K), ∀ y : Fin n → K, eval y p = L y + c := by
  have haff := eq_affine_of_totalDegree_le_one hdeg
  refine ⟨
    { toFun := fun y ↦ ∑ i : Fin n, p.coeff (Finsupp.single i 1) * y i
      map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by simp [Finset.mul_sum, mul_left_comm] },
    p.coeff 0,
    fun y ↦ ?_⟩
  conv_lhs => rw [haff]
  simp [add_comm]

/-- Core reducible-layer reduction when `β = C lam * H`, `γ = H`, `δ = H * ell`, `α = 0`,
`lam ≠ 0`, and `H.totalDegree = 1`. -/
theorem exists_regularPropGradPair_of_reducible_layer [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P))
    (hα : layerAlpha P = 0)
    (H ell : MvPolynomial (Fin 3) K) (lam : K)
    (hHdeg : H.totalDegree = 1) (hlam : lam ≠ 0)
    (hβ : layerBeta P = C lam * H)
    (hγ : layerGamma P = H)
    (hδ : layerDelta P = H * ell) :
    HasRegularPropGradPair P := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hH_ne : H ≠ 0 := by intro h0; rw [h0, totalDegree_zero] at hHdeg; exact zero_ne_one hHdeg
  have hdisc_eq : layerDisc P = C (-lam) * H ^ 2 := by
    simp only [layerDisc, hα, hβ, hγ, map_zero, zero_mul, zero_sub, map_neg]; ring
  have hΔ : layerDisc P ≠ 0 := by
    rw [hdisc_eq]
    exact mul_ne_zero (by rw [ne_eq, C_eq_zero]; exact neg_ne_zero.mpr hlam) (pow_ne_zero 2 hH_ne)
  have hEll_deg : ell.totalDegree ≤ 1 := by
    by_cases hell0 : ell = 0
    · simp [hell0]
    · have h2 := totalDegree_layerDelta_le hQ
      rw [hδ, totalDegree_mul_eq hH_ne hell0, hHdeg] at h2
      omega
  let H0 : R4 K := rename Fin.castSucc H
  let H1 : R4 K := rename Fin.succ H
  have hH0_deg : H0.totalDegree = 1 := by
    rw [totalDegree_rename_of_injective (Fin.castSucc_injective 3), hHdeg]
  have hH1_deg : H1.totalDegree = 1 := by
    rw [totalDegree_rename_of_injective (Fin.succ_injective 3), hHdeg]
  have hH0_ne : H0 ≠ 0 := by intro h0; rw [h0, totalDegree_zero] at hH0_deg; exact zero_ne_one hH0_deg
  have hH1_ne : H1 ≠ 0 := by intro h0; rw [h0, totalDegree_zero] at hH1_deg; exact zero_ne_one hH1_deg
  have hH0_irr : Irreducible H0 := irreducible_of_totalDegree_eq_one hH0_deg
  have hH1_irr : Irreducible H1 := irreducible_of_totalDegree_eq_one hH1_deg
  have hH0_prime : Prime H0 := UniqueFactorizationMonoid.irreducible_iff_prime.mp hH0_irr
  have hH01_not_assoc : ¬ Associated H0 H1 := not_associated_shift_fin3 hHdeg
  have hD_eq : centreD P = C lam * H0 := by simp [centreD, hα, hβ, H0]
  have hE_eq : centreE P = H1 := by simp [centreE, hα, hγ, H1]
  have hΔ0_eq : centreDelta0 P = C (-lam) * H0 ^ 2 := by simp [centreDelta0, hdisc_eq, H0]
  have hΔ1_eq : centreDelta1 P = C (-lam) * H1 ^ 2 := by simp [centreDelta1, hdisc_eq, H1]
  let psiPoly : R4 K := -C lam⁻¹ * (X 3 + rename Fin.castSucc ell)
  let phiPoly : R4 K := -(C lam * X 0 + rename Fin.succ ell)
  have hpsi_deg : psiPoly.totalDegree ≤ 1 := by
    refine (totalDegree_mul _ _).trans ?_
    have h1 : (-C lam⁻¹ : R4 K).totalDegree = 0 := by rw [← map_neg, totalDegree_C]
    have h2 : (X 3 + rename Fin.castSucc ell : R4 K).totalDegree ≤ 1 :=
      (totalDegree_add _ _).trans (max_le (by simp) ((totalDegree_rename_le _ _).trans hEll_deg))
    omega
  have hphi_deg : phiPoly.totalDegree ≤ 1 := by
    rw [totalDegree_neg]
    exact (totalDegree_add _ _).trans
      (max_le ((totalDegree_C_mul_le _ _).trans (by simp)) ((totalDegree_rename_le _ _).trans hEll_deg))
  have hPsiNum_eq : centrePsiNum P = centreD P * psiPoly := by
    simp only [centrePsiNum, hD_eq, psiPoly, hγ, hδ, map_mul, H0]
    have hli : C lam * C lam⁻¹ = (1 : R4 K) := by rw [← map_mul, mul_inv_cancel₀ hlam, map_one]
    linear_combination (rename Fin.castSucc H * (X 3 + rename Fin.castSucc ell)) * hli
  have hPhiNum_eq : centrePhiNum P = centreE P * phiPoly := by
    simp only [centrePhiNum, hE_eq, phiPoly, hβ, hδ, map_mul, rename_C, H1]; ring
  let sHom : R4 K →+* R4 K := eval₂Hom C ![X 1, X 2, X 3, phiPoly]
  let tHom : R4 K →+* R4 K := eval₂Hom C ![psiPoly, X 0, X 1, X 2]
  have hs_cast (q : MvPolynomial (Fin 3) K) : sHom (rename Fin.castSucc q) = rename Fin.succ q := by
    rw [coe_eval₂Hom, eval₂_rename, rename_eq_eval₂]
    congr 1; funext i; fin_cases i <;> rfl
  have ht_succ (q : MvPolynomial (Fin 3) K) : tHom (rename Fin.succ q) = rename Fin.castSucc q := by
    rw [coe_eval₂Hom, eval₂_rename, rename_eq_eval₂]
    congr 1; funext i; fin_cases i <;> rfl
  have hst : sHom.comp tHom = RingHom.id (R4 K) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [sHom, tHom]
    · intro i; fin_cases i
      · change sHom (tHom (X 0)) = X 0
        have ht0 : tHom (X 0) = psiPoly := by simp [tHom]
        rw [ht0]
        dsimp only [psiPoly]
        rw [map_mul, map_neg, map_add, hs_cast]
        have hsC : sHom (C lam⁻¹) = C lam⁻¹ := by simp [sHom]
        have hs3 : sHom (X 3) = phiPoly := by simp [sHom]
        rw [hsC, hs3]
        dsimp only [phiPoly]
        have hli : C lam * C lam⁻¹ = (1 : R4 K) := by rw [← map_mul, mul_inv_cancel₀ hlam, map_one]
        linear_combination X 0 * hli
      · change sHom (tHom (X 1)) = X 1; simp [sHom, tHom]
      · change sHom (tHom (X 2)) = X 2; simp [sHom, tHom]
      · change sHom (tHom (X 3)) = X 3; simp [sHom, tHom]
  have hts : tHom.comp sHom = RingHom.id (R4 K) := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp [sHom, tHom]
    · intro i; fin_cases i
      · change tHom (sHom (X 0)) = X 0; simp [sHom, tHom]
      · change tHom (sHom (X 1)) = X 1; simp [sHom, tHom]
      · change tHom (sHom (X 2)) = X 2; simp [sHom, tHom]
      · change tHom (sHom (X 3)) = X 3
        have hs3 : sHom (X 3) = phiPoly := by simp [sHom]
        rw [hs3]
        dsimp only [phiPoly]
        rw [map_neg, map_add, map_mul, ht_succ]
        have htC : tHom (C lam) = C lam := by simp [tHom]
        have ht0 : tHom (X 0) = psiPoly := by simp [tHom]
        rw [htC, ht0]
        dsimp only [psiPoly]
        have hli : C lam * C lam⁻¹ = (1 : R4 K) := by rw [← map_mul, mul_inv_cancel₀ hlam, map_one]
        linear_combination (X 3 + rename Fin.castSucc ell) * hli
  let sPoly : R4 K ≃+* R4 K :=
    { toFun := sHom
      invFun := tHom
      left_inv := fun p ↦ congrArg (fun f : R4 K →+* R4 K ↦ f p) hts
      right_inv := fun p ↦ congrArg (fun f : R4 K →+* R4 K ↦ f p) hst
      map_mul' := sHom.map_mul
      map_add' := sHom.map_add }
  have hsPoly_H0 : sPoly H0 = H1 := hs_cast H
  have hsPoly_deg_le (p : R4 K) (hp : p.totalDegree ≤ 1) : (sPoly p).totalDegree ≤ 1 := by
    have haff := eq_affine_of_totalDegree_le_one hp
    change (sHom p).totalDegree ≤ 1
    rw [haff, map_add, map_sum]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · simp [sHom]
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
      simp only [map_mul, sHom, coe_eval₂Hom, eval₂_C, eval₂_X]
      refine (totalDegree_C_mul_le _ _).trans ?_
      fin_cases i <;> simp [hphi_deg]
  have hsPoly_deg_eq (p : R4 K) (hp : p.totalDegree = 1) : (sPoly p).totalDegree = 1 := by
    have hle := hsPoly_deg_le p (le_of_eq hp)
    by_contra hne
    have h0 : (sPoly p).totalDegree = 0 := by omega
    obtain ⟨c, hc⟩ := totalDegree_eq_zero_iff_exists_C.mp h0
    have hp_c : p = C c := by
      have h1 := congrArg sPoly.symm hc
      rw [sPoly.symm_apply_apply] at h1
      have h2 : sPoly.symm (C c) = C c := by simp [sPoly, tHom]
      exact h1.trans h2
    rw [hp_c, totalDegree_C] at hp
    exact zero_ne_one hp
  let g0 : MvPolynomial (Fin 5) K →+* R4 K := eval₂Hom C ![psiPoly, X 0, X 1, X 2, X 3]
  have hg0_deg (G : MvPolynomial (Fin 5) K) (hG : G.totalDegree ≤ 1) : (g0 G).totalDegree ≤ 1 := by
    have haff := eq_affine_of_totalDegree_le_one hG
    rw [haff, map_add, map_sum]
    refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · simp [g0]
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦ ?_)
      simp only [map_mul, g0, coe_eval₂Hom, eval₂_C, eval₂_X]
      refine (totalDegree_C_mul_le _ _).trans ?_
      fin_cases i <;> simp [hpsi_deg]
  have hnumN_eq_g0 (G : MvPolynomial (Fin 5) K) (hG : G.totalDegree ≤ 1) :
      numN P G = C lam * H0 * g0 G := by
    have hsplit := totalDegree_le_one_eq_add_C_mul_X hG
    have htail :
        g0 (rename Fin.succ (eval₂ C (Fin.cons 0 X) G)) =
          eval₂ C (![0, X 0, X 1, X 2, X 3] : Fin 5 → R4 K) G := by
      change eval₂ C ![psiPoly, X 0, X 1, X 2, X 3] (rename Fin.succ (eval₂ C (Fin.cons 0 X) G)) = _
      rw [eval₂_rename]
      have hL : eval₂ C (![psiPoly, X 0, X 1, X 2, X 3] ∘ Fin.succ) (eval₂ C (Fin.cons 0 X) G) =
          eval₂ ((eval₂Hom C (![psiPoly, X 0, X 1, X 2, X 3] ∘ Fin.succ)).comp C)
            (eval₂Hom C (![psiPoly, X 0, X 1, X 2, X 3] ∘ Fin.succ) ∘ Fin.cons 0 X) G :=
        hom_eval₂ G C (eval₂Hom C (![psiPoly, X 0, X 1, X 2, X 3] ∘ Fin.succ)) (Fin.cons 0 X)
      rw [hL]
      congr 1
      · ext c; simp
      · funext i
        fin_cases i
        · change eval₂ C (![psiPoly, X 0, X 1, X 2, X 3] ∘ Fin.succ) 0 = 0; simp
        · change eval₂ C (![psiPoly, X 0, X 1, X 2, X 3] ∘ Fin.succ) (X 0) = X 0; simp
        · change eval₂ C (![psiPoly, X 0, X 1, X 2, X 3] ∘ Fin.succ) (X 1) = X 1; simp
        · change eval₂ C (![psiPoly, X 0, X 1, X 2, X 3] ∘ Fin.succ) (X 2) = X 2; simp
        · change eval₂ C (![psiPoly, X 0, X 1, X 2, X 3] ∘ Fin.succ) (X 3) = X 3; simp
    conv_rhs => rw [hsplit]
    rw [map_add, map_mul, htail]
    simp only [g0, coe_eval₂Hom, eval₂_C, eval₂_X, Matrix.cons_val_zero, numN, hPsiNum_eq, hD_eq]
    ring
  have hnumN'_eq_g0 (G : MvPolynomial (Fin 5) K) (hG : G.totalDegree ≤ 1) :
      numN' P G = H1 * sPoly (g0 G) := by
    have hls := layerShift_numN_div_D hΔ hG
    have hshift_eq (p : R4 K) : layerShift hΔ (toFF4 p) = toFF4 (sPoly p) := by
      rw [layerShift_toFF4]
      have hphiF : centrePhi P = toFF4 phiPoly := by
        have hEne : toFF4 (centreE P) ≠ (0 : FF4 K) := (toFF4_ne_zero_iff _).mpr (centreE_ne_zero hΔ)
        rw [centrePhi, hPhiNum_eq, map_mul, mul_div_cancel_left₀ _ hEne]
      change eval₂Hom constFF4 ![toFF4 (X 1), toFF4 (X 2), toFF4 (X 3), centrePhi P] p =
        toFF4 (eval₂Hom C ![X 1, X 2, X 3, phiPoly] p)
      rw [hphiF, coe_eval₂Hom, coe_eval₂Hom, hom_eval₂]
      congr 1; funext i; fin_cases i <;> rfl
    have hDne : toFF4 (centreD P) ≠ (0 : FF4 K) := (toFF4_ne_zero_iff _).mpr (centreD_ne_zero hΔ)
    have hEne : toFF4 (centreE P) ≠ (0 : FF4 K) := (toFF4_ne_zero_iff _).mpr (centreE_ne_zero hΔ)
    rw [hnumN_eq_g0 G hG, ← hD_eq, map_mul, mul_div_cancel_left₀ _ hDne, hshift_eq] at hls
    have h1 : toFF4 (numN' P G) = toFF4 (H1 * sPoly (g0 G)) := by
      rw [map_mul, ← hE_eq]
      exact ((eq_div_iff hEne).mp hls).symm.trans (mul_comm _ _)
    exact toFF4_injective h1
  let gv : Vertex 4 → R4 K := fun v ↦ g0 (layerGrad P v)
  have hgv_deg (v : Vertex 4) : (gv v).totalDegree ≤ 1 := hg0_deg _ (totalDegree_layerGrad_le hQ v)
  have hgv_ne (v : Vertex 4) : gv v ≠ 0 := by
    intro h0
    have := hnumN_eq_g0 (layerGrad P v) (totalDegree_layerGrad_le hQ v)
    rw [show g0 (layerGrad P v) = 0 from h0, mul_zero] at this
    exact numN_ne_zero hQ hc hΔ v this
  have hClam_ne : (C lam : R4 K) ≠ 0 := by rw [ne_eq, C_eq_zero]; exact hlam
  have hgv_bot : gv bot4V = C lam * H0 := by
    have h1 := hnumN_eq_g0 (layerGrad P bot4V) (totalDegree_layerGrad_le hQ bot4V)
    rw [numN_bot4V hQ, hD_eq, sq] at h1
    exact mul_left_cancel₀ (mul_ne_zero hClam_ne hH0_ne) h1.symm
  have hgv_top : gv top4V = H0 := by
    have h1 := hnumN_eq_g0 (layerGrad P top4V) (totalDegree_layerGrad_le hQ top4V)
    rw [numN_top4V hQ, hΔ0_eq] at h1
    apply mul_left_cancel₀ (mul_ne_zero hClam_ne hH0_ne)
    rw [← h1]; simp only [map_neg]; ring
  have hgv_fj (v : Vertex 4) (n : Fin 4) (hvn : v n = false) :
      sPoly (gv v) * gv (single4V n) = C lam * H1 * gv (insert4V n v) := by
    have hfj := numN_first_jet hQ hc hΔ v n hvn
    rw [hnumN'_eq_g0 _ (totalDegree_layerGrad_le hQ v),
      hnumN_eq_g0 _ (totalDegree_layerGrad_le hQ (single4V n)),
      hnumN_eq_g0 _ (totalDegree_layerGrad_le hQ (insert4V n v)), hΔ1_eq, map_neg] at hfj
    have hfac : (C lam * H0 * H1 : R4 K) ≠ 0 := mul_ne_zero (mul_ne_zero hClam_ne hH0_ne) hH1_ne
    apply mul_left_cancel₀ hfac
    have hfj' : H1 * sPoly (gv v) * (C lam * H0 * gv (single4V n)) =
        -(-C lam * H1 ^ 2) * (C lam * H0 * gv (insert4V n v)) := hfj
    linear_combination hfj'
  have hgv_comp (n : Fin 4) :
      gv (single4V n) * sPoly (gv (lagW3 n)) = C lam * H0 * H1 := by
    have h := hgv_fj (lagW3 n) n (lagW3_apply_self n)
    rw [insert4V_lagW3, hgv_top] at h
    linear_combination h
  have hgv_sing_inv (i j : Fin 4) :
      sPoly (gv (single4V i)) * gv (single4V j) = sPoly (gv (single4V j)) * gv (single4V i) := by
    by_cases hij : i = j
    · subst hij; rfl
    · have h1 := hgv_fj (single4V i) j (by simp [single4V, bot4V, Ne.symm hij])
      have h2 := hgv_fj (single4V j) i (by simp [single4V, bot4V, hij])
      rw [h1, h2, insert4V_single4V_comm i j]
  have hsing_dich (n : Fin 4) :
      (∃ c : K, c ≠ 0 ∧ gv (single4V n) = C c * H0) ∨
      (∃ c : K, c ≠ 0 ∧ gv (single4V n) = C c * H1) := by
    have hcomp := hgv_comp n
    have hdeg2 : (gv (single4V n)).totalDegree + (sPoly (gv (lagW3 n))).totalDegree = 2 := by
      rw [← totalDegree_mul_eq (hgv_ne _) (by intro h0; exact hgv_ne _ (sPoly.injective (h0.trans sPoly.map_zero.symm))),
        hcomp, mul_assoc, totalDegree_mul_eq hClam_ne (mul_ne_zero hH0_ne hH1_ne),
        totalDegree_C, zero_add, totalDegree_mul_eq hH0_ne hH1_ne, hH0_deg, hH1_deg]
    have hd1 : (gv (single4V n)).totalDegree ≤ 1 := hgv_deg _
    have hd2 : (sPoly (gv (lagW3 n))).totalDegree ≤ 1 := hsPoly_deg_le _ (hgv_deg _)
    have hdeg_s : (gv (single4V n)).totalDegree = 1 := by omega
    have hirr : Irreducible (gv (single4V n)) := irreducible_of_totalDegree_eq_one hdeg_s
    have hdvd : gv (single4V n) ∣ C lam * H0 * H1 := ⟨sPoly (gv (lagW3 n)), hcomp.symm⟩
    have hprime : Prime (gv (single4V n)) := UniqueFactorizationMonoid.irreducible_iff_prime.mp hirr
    rcases hprime.dvd_or_dvd hdvd with h1 | h2
    · rcases hprime.dvd_or_dvd h1 with hlam_dvd | hH0_dvd
      · exfalso
        have hu : IsUnit (C lam : R4 K) := isUnit_mvPolynomial_iff.mpr ⟨lam, hlam, rfl⟩
        exact hirr.not_isUnit (isUnit_of_dvd_unit hlam_dvd hu)
      · left
        have hassoc : Associated H0 (gv (single4V n)) :=
          (assoc_of_dvd_irr hH0_irr hirr.not_isUnit hH0_dvd).symm
        exact associated_iff_exists_C_mul.mp hassoc
    · right
      have hassoc : Associated H1 (gv (single4V n)) :=
        (assoc_of_dvd_irr hH1_irr hirr.not_isUnit h2).symm
      exact associated_iff_exists_C_mul.mp hassoc
  have hno_mix (i j : Fin 4) {ci cj : K} (hci : ci ≠ 0) (hcj : cj ≠ 0)
      (hi : gv (single4V i) = C ci * H0) (hj : gv (single4V j) = C cj * H1) : False := by
    have hinv := hgv_sing_inv i j
    rw [hi, hj, map_mul, map_mul, hsPoly_H0] at hinv
    have hC1 : sPoly (C ci) = C ci := by simp [sPoly, sHom]
    have hC2 : sPoly (C cj) = C cj := by simp [sPoly, sHom]
    rw [hC1, hC2] at hinv
    have hmul : C (ci * cj) * H1 ^ 2 = C (ci * cj) * (H0 * sPoly H1) := by
      simp only [map_mul]; linear_combination hinv
    have hH1sq : H1 ^ 2 = H0 * sPoly H1 :=
      mul_left_cancel₀ (by rw [ne_eq, C_eq_zero]; exact mul_ne_zero hci hcj) hmul
    have hdvd : H0 ∣ H1 ^ 2 := ⟨sPoly H1, hH1sq⟩
    have hdvd1 : H0 ∣ H1 := hH0_prime.dvd_of_dvd_pow hdvd
    exact hH01_not_assoc (assoc_of_dvd_irr hH1_irr hH0_irr.not_isUnit hdvd1)
  have hpair_of_point (y : Fin 4 → K) (ω : K)
      (hH0y : eval y H0 ≠ 0) (hH1y : eval y H1 ≠ 0)
      (hprop : ∀ v : Vertex 4, eval y (sPoly (gv v)) = ω * eval y (gv v)) :
      HasRegularPropGradPair P := by
    let x : Fin 6 → K := ![eval y psiPoly, y 0, y 1, y 2, y 3, eval y phiPoly]
    have hlow_eq (G : MvPolynomial (Fin 5) K) :
        eval ![x 0, x 1, x 2, x 3, x 4] G = eval y (g0 G) := by
      have hR : eval y (g0 G) =
          eval₂ ((eval y).comp C) (eval y ∘ ![psiPoly, X 0, X 1, X 2, X 3]) G :=
        hom_eval₂ G C (eval y) ![psiPoly, X 0, X 1, X 2, X 3]
      rw [hR]
      change eval₂ (RingHom.id K) ![x 0, x 1, x 2, x 3, x 4] G = _
      congr 1
      · ext c; simp
      · funext i; fin_cases i
        · simp [x]
        · simp [x]
        · simp [x]
        · simp [x]
        · simp [x]
    have hup_eq (G : MvPolynomial (Fin 5) K) :
        eval ![x 1, x 2, x 3, x 4, x 5] G = eval y (sPoly (g0 G)) := by
      change eval ![y 0, y 1, y 2, y 3, eval y phiPoly] G = eval y (sHom (g0 G))
      have h1 : eval y (sHom (g0 G)) =
          eval₂ (((eval y).comp sHom).comp C)
            (((eval y).comp sHom) ∘ ![psiPoly, X 0, X 1, X 2, X 3]) G :=
        hom_eval₂ G C ((eval y).comp sHom) ![psiPoly, X 0, X 1, X 2, X 3]
      rw [h1]
      change eval₂ (RingHom.id K) ![y 0, y 1, y 2, y 3, eval y phiPoly] G = _
      congr 1
      · ext c; simp [sHom]
      · funext i; fin_cases i
        · change y 0 = eval y (sHom psiPoly)
          have hst0 : sHom psiPoly = X 0 := by
            have := congrArg (fun f : R4 K →+* R4 K ↦ f (X 0)) hst
            simpa [tHom] using this
          rw [hst0, eval_X]
        · simp [sHom]
        · simp [sHom]
        · simp [sHom]
        · simp [sHom]
    have hF0 : eval ![x 0, x 1, x 2, x 3, x 4] (layerPoly P) = 0 := by
      rw [layerPoly_eq_decomp hQ]
      have hmid (q : MvPolynomial (Fin 3) K) :
          eval ![x 0, x 1, x 2, x 3, x 4] (rename midToFin5 q) = eval y (rename Fin.castSucc q) := by
        rw [eval_rename, eval_rename]
        have hfn : (![x 0, x 1, x 2, x 3, x 4] : Fin 5 → K) ∘ midToFin5 = y ∘ Fin.castSucc := by
          funext i; fin_cases i <;> rfl
        rw [hfn]
      simp only [map_add, map_mul, eval_C, eval_X, hmid, hα, hβ, hγ, hδ, rename_C]
      have h0 : (![x 0, x 1, x 2, x 3, x 4] : Fin 5 → K) 0 = eval y psiPoly := rfl
      have h4 : (![x 0, x 1, x 2, x 3, x 4] : Fin 5 → K) 4 = y 3 := rfl
      rw [h0, h4]
      simp only [psiPoly, map_mul, map_neg, map_add, eval_C, eval_X]
      field_simp [hlam]; ring
    have hF1 : eval ![x 1, x 2, x 3, x 4, x 5] (layerPoly P) = 0 := by
      rw [layerPoly_eq_decomp hQ]
      have hmid (q : MvPolynomial (Fin 3) K) :
          eval ![x 1, x 2, x 3, x 4, x 5] (rename midToFin5 q) = eval y (rename Fin.succ q) := by
        rw [eval_rename, eval_rename]
        have hfn : (![x 1, x 2, x 3, x 4, x 5] : Fin 5 → K) ∘ midToFin5 = y ∘ Fin.succ := by
          funext i; fin_cases i <;> rfl
        rw [hfn]
      simp only [map_add, map_mul, eval_C, eval_X, hmid, hα, hβ, hγ, hδ, rename_C]
      have h0 : (![x 1, x 2, x 3, x 4, x 5] : Fin 5 → K) 0 = y 0 := rfl
      have h4 : (![x 1, x 2, x 3, x 4, x 5] : Fin 5 → K) 4 = eval y phiPoly := rfl
      rw [h0, h4]
      simp only [phiPoly, map_neg, map_add, map_mul, eval_C, eval_X]; ring
    exact hasRegularPropGradPair_of_layer x hF0 hF1
      (by rw [hlow_eq, show g0 (layerGrad P top4V) = H0 from hgv_top]; exact hH0y)
      (by rw [hup_eq, show g0 (layerGrad P top4V) = H0 from hgv_top, hsPoly_H0]; exact hH1y)
      ⟨ω, fun v ↦ by rw [hup_eq, hlow_eq]; exact hprop v⟩
  have hweight_ins (u : Vertex 4) (n : Fin 4) (hun : u n = false) :
      weight (insert4V n u) = weight u + 1 := by
    have hset : Finset.univ.filter (fun i : Fin 4 ↦ insert4V n u i = true) =
        insert n (Finset.univ.filter (fun i : Fin 4 ↦ u i = true)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hi : i = n
      · subst hi; simp [insert4V]
      · simp [insert4V, hi]
    change (Finset.univ.filter (fun i : Fin 4 ↦ insert4V n u i = true)).card =
      (Finset.univ.filter (fun i : Fin 4 ↦ u i = true)).card + 1
    rw [hset, Finset.card_insert_of_notMem (by simp [hun])]
  -- Split into Type 1 vs Type 2.
  rcases hsing_dich 0 with ⟨c0, hc0_ne, h0_eq⟩ | ⟨c0, hc0_ne, h0_eq⟩
  · have hall_sing (n : Fin 4) : ∃ c : K, c ≠ 0 ∧ gv (single4V n) = C c * H0 := by
      rcases hsing_dich n with h1 | ⟨cn, hcn_ne, hn_eq⟩
      · exact h1
      · exact False.elim (hno_mix 0 n hc0_ne hcn_ne h0_eq hn_eq)
    choose cf hcf_ne hcf_eq using hall_sing
    have hall_gv : ∀ k : ℕ, ∀ v : Vertex 4, weight v = k →
        ∃ d : K, d ≠ 0 ∧ gv v = C d * H0 := by
      intro k
      induction k with
      | zero =>
        intro v hv
        have hv0 : v = bot4V := (weightFin5_eq_zero_iff v).mp (Fin.ext hv)
        subst hv0; exact ⟨lam, hlam, hgv_bot⟩
      | succ k ih =>
        intro v hv
        obtain ⟨n, hvn⟩ : ∃ n : Fin 4, v n = true := by
          by_contra hnone
          have h0 : v = bot4V := by
            funext i; exact Bool.eq_false_iff.mpr fun ht ↦ hnone ⟨i, ht⟩
          rw [h0] at hv
          have h0w : weight bot4V = 0 := by decide
          omega
        let u : Vertex 4 := Function.update v n false
        have hun : u n = false := by simp [u]
        have hins : insert4V n u = v := by
          funext i; by_cases hi : i = n <;> simp [insert4V, u, hi, hvn]
        have huw : weight u = k := by
          have h1 := hweight_ins u n hun; rw [hins, hv] at h1; omega
        obtain ⟨du, hdu_ne, hdu_eq⟩ := ih u huw
        have hfj := hgv_fj u n hun
        rw [hins, hdu_eq, hcf_eq n, map_mul, hsPoly_H0] at hfj
        have hCdu : sPoly (C du) = C du := by simp [sPoly, sHom]
        rw [hCdu] at hfj
        have hdv : gv v = C (du * cf n / lam) * H0 := by
          apply mul_left_cancel₀ (mul_ne_zero hClam_ne hH1_ne)
          rw [← hfj]
          have hll : C lam * C (du * cf n / lam) = (C (du * cf n) : R4 K) := by
            rw [← map_mul, mul_div_cancel₀ _ hlam]
          simp only [map_mul] at hll ⊢
          linear_combination -H1 * H0 * hll
        exact ⟨du * cf n / lam, div_ne_zero (mul_ne_zero hdu_ne (hcf_ne n)) hlam, hdv⟩
    obtain ⟨y, hy⟩ := exists_eval_ne_zero (mul_ne_zero hH0_ne hH1_ne)
    rw [map_mul] at hy
    have hH0y : eval y H0 ≠ 0 := left_ne_zero_of_mul hy
    have hH1y : eval y H1 ≠ 0 := right_ne_zero_of_mul hy
    refine hpair_of_point y (eval y H1 / eval y H0) hH0y hH1y (fun v ↦ ?_)
    obtain ⟨dv, _, hdv⟩ := hall_gv (weight v) v rfl
    rw [hdv, map_mul, hsPoly_H0]
    have hCdv : sPoly (C dv) = C dv := by simp [sPoly, sHom]
    rw [hCdv, map_mul, map_mul, eval_C]
    field_simp [hH0y]
  · have hall_sing (n : Fin 4) : ∃ c : K, c ≠ 0 ∧ gv (single4V n) = C c * H1 := by
      rcases hsing_dich n with ⟨cn, hcn_ne, hn_eq⟩ | h2
      · exact False.elim (hno_mix n 0 hcn_ne hc0_ne hn_eq h0_eq)
      · exact h2
    choose cf hcf_ne hcf_eq using hall_sing
    have hsPoly_C (c : K) : sPoly (C c) = C c := by simp [sPoly, sHom]
    have hall_gv : ∀ k : ℕ, ∀ v : Vertex 4, weight v = k →
        ∃ d : K, d ≠ 0 ∧ gv v = C d * (sPoly^[k] H0) := by
      intro k
      induction k with
      | zero =>
        intro v hv
        have hv0 : v = bot4V := (weightFin5_eq_zero_iff v).mp (Fin.ext hv)
        subst hv0; exact ⟨lam, hlam, hgv_bot⟩
      | succ k ih =>
        intro v hv
        obtain ⟨n, hvn⟩ : ∃ n : Fin 4, v n = true := by
          by_contra hnone
          have h0 : v = bot4V := by
            funext i; exact Bool.eq_false_iff.mpr fun ht ↦ hnone ⟨i, ht⟩
          rw [h0] at hv
          have h0w : weight bot4V = 0 := by decide
          omega
        let u : Vertex 4 := Function.update v n false
        have hun : u n = false := by simp [u]
        have hins : insert4V n u = v := by
          funext i; by_cases hi : i = n <;> simp [insert4V, u, hi, hvn]
        have huw : weight u = k := by
          have h1 := hweight_ins u n hun; rw [hins, hv] at h1; omega
        obtain ⟨du, hdu_ne, hdu_eq⟩ := ih u huw
        have hfj := hgv_fj u n hun
        rw [hins, hdu_eq, hcf_eq n, map_mul, hsPoly_C] at hfj
        have hstep : sPoly (sPoly^[k] H0) = sPoly^[k + 1] H0 :=
          (Function.iterate_succ_apply' sPoly k H0).symm
        rw [hstep] at hfj
        have hdv : gv v = C (du * cf n / lam) * (sPoly^[k + 1] H0) := by
          apply mul_left_cancel₀ (mul_ne_zero hClam_ne hH1_ne)
          rw [← hfj]
          have hll : C lam * C (du * cf n / lam) = (C (du * cf n) : R4 K) := by
            rw [← map_mul, mul_div_cancel₀ _ hlam]
          simp only [map_mul] at hll ⊢
          linear_combination -H1 * (sPoly^[k + 1] H0) * hll
        exact ⟨du * cf n / lam, div_ne_zero (mul_ne_zero hdu_ne (hcf_ne n)) hlam, hdv⟩
    obtain ⟨dtop, hdtop_ne, htop_eq⟩ := hall_gv 4 top4V (by decide)
    rw [hgv_top] at htop_eq
    set κ : K := dtop⁻¹
    have hκ_ne : κ ≠ 0 := inv_ne_zero hdtop_ne
    have hs4 : sPoly^[4] H0 = C κ * H0 := by
      have := congrArg (C κ * ·) htop_eq.symm
      simpa [κ, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hdtop_ne] using this
    have hdeg_iter : ∀ j : ℕ, (sPoly^[j] H0).totalDegree = 1 := by
      intro j
      induction j with
      | zero => exact hH0_deg
      | succ j ih => rw [Function.iterate_succ_apply']; exact hsPoly_deg_eq _ ih
    obtain ⟨L0, c0_aff, hL0⟩ := eval_poly_vec H0 (le_of_eq (hdeg_iter 0))
    obtain ⟨L1, c1_aff, hL1⟩ := eval_poly_vec (sPoly^[1] H0) (le_of_eq (hdeg_iter 1))
    obtain ⟨L2, c2_aff, hL2⟩ := eval_poly_vec (sPoly^[2] H0) (le_of_eq (hdeg_iter 2))
    obtain ⟨L3, c3_aff, hL3⟩ := eval_poly_vec (sPoly^[3] H0) (le_of_eq (hdeg_iter 3))
    let A : (Fin 4 → K) →ₗ[K] (Fin 4 → K) :=
      { toFun := fun y ↦ ![L0 y, L1 y, L2 y, L3 y]
        map_add' := fun x y ↦ by funext i; fin_cases i <;> simp
        map_smul' := fun r x ↦ by funext i; fin_cases i <;> simp }
    let b : Fin 4 → K := ![c0_aff, c1_aff, c2_aff, c3_aff]
    have hΨ (y : Fin 4 → K) :
        A y + b = ![eval y H0, eval y (sPoly^[1] H0), eval y (sPoly^[2] H0), eval y (sPoly^[3] H0)] := by
      funext i; fin_cases i
      · exact (hL0 y).symm
      · exact (hL1 y).symm
      · exact (hL2 y).symm
      · exact (hL3 y).symm
    have hne0 : ∃ y : Fin 4 → K, A y + b ≠ 0 := by
      obtain ⟨y, hy⟩ := exists_eval_ne_zero hH0_ne
      refine ⟨y, fun h0 ↦ hy ?_⟩
      have := congrFun h0 0; rw [hΨ y] at this; exact this
    have heval_sPoly (p : R4 K) (y : Fin 4 → K) :
        eval ![y 1, y 2, y 3, eval y phiPoly] p = eval y (sPoly p) := by
      change eval ![y 1, y 2, y 3, eval y phiPoly] p = eval y (sHom p)
      have hR : eval y (sHom p) =
          eval₂ ((eval y).comp C) (eval y ∘ ![X 1, X 2, X 3, phiPoly]) p :=
        hom_eval₂ p C (eval y) ![X 1, X 2, X 3, phiPoly]
      rw [hR]
      change eval₂ (RingHom.id K) ![y 1, y 2, y 3, eval y phiPoly] p = _
      congr 1
      · ext c; simp
      · funext i; fin_cases i <;> simp
    have hinv : ∀ y : Fin 4 → K, ∃ y' : Fin 4 → K,
        A y' + b = ![(A y + b) 1, (A y + b) 2, (A y + b) 3, κ * (A y + b) 0] := by
      intro y
      refine ⟨![y 1, y 2, y 3, eval y phiPoly], ?_⟩
      rw [hΨ, hΨ]
      funext i; fin_cases i
      · simp [heval_sPoly]
      · simp [heval_sPoly, Function.iterate_succ_apply']
      · simp [heval_sPoly, Function.iterate_succ_apply']
      · simp only [Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_zero,
          heval_sPoly]
        change eval y (sPoly^[4] H0) = κ * eval y H0
        rw [hs4, map_mul, eval_C]
    obtain ⟨y, ω, hω_ne, hΨ_ne, heig⟩ :=
      exists_cyclic4_eigenvector_in_affine_image κ hκ_ne A b hne0 hinv
    rw [hΨ y] at hΨ_ne heig
    have he1 : eval y (sPoly^[1] H0) = ω * eval y H0 := by simpa using congrFun heig 0
    have he2 : eval y (sPoly^[2] H0) = ω * eval y (sPoly^[1] H0) := by simpa using congrFun heig 1
    have he3 : eval y (sPoly^[3] H0) = ω * eval y (sPoly^[2] H0) := by simpa using congrFun heig 2
    have he4 : κ * eval y H0 = ω * eval y (sPoly^[3] H0) := by simpa using congrFun heig 3
    have hH0y : eval y H0 ≠ 0 := by
      intro h0
      apply hΨ_ne
      funext i; fin_cases i
      · exact h0
      · change eval y (sPoly^[1] H0) = 0; rw [he1, h0, mul_zero]
      · change eval y (sPoly^[2] H0) = 0; rw [he2, he1, h0, mul_zero, mul_zero]
      · change eval y (sPoly^[3] H0) = 0; rw [he3, he2, he1, h0, mul_zero, mul_zero, mul_zero]
    have hH1y : eval y H1 ≠ 0 := by
      rw [← hsPoly_H0]; exact show eval y (sPoly^[1] H0) ≠ 0 by rw [he1]; exact mul_ne_zero hω_ne hH0y
    have hstep4 : ∀ m, sPoly^[m + 4] H0 = C κ * sPoly^[m] H0 := by
      intro m
      induction m with
      | zero => exact hs4
      | succ m ihm =>
        rw [show m + 1 + 4 = (m + 4) + 1 by omega, Function.iterate_succ_apply' sPoly (m + 4) H0,
          ihm, map_mul, hsPoly_C, ← Function.iterate_succ_apply' sPoly m H0]
    have he_iter : ∀ n : ℕ, eval y (sPoly^[n + 1] H0) = ω * eval y (sPoly^[n] H0) := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ihn =>
        rcases n with _ | _ | _ | _ | n'
        · exact he1
        · exact he2
        · exact he3
        · change eval y (sPoly^[4] H0) = ω * eval y (sPoly^[3] H0)
          rw [hs4, map_mul, eval_C]; exact he4
        · rw [show n' + 4 + 1 = (n' + 1) + 4 by omega, hstep4 (n' + 1), hstep4 n',
            map_mul, map_mul, eval_C, ihn n' (by omega)]
          ring
    refine hpair_of_point y ω hH0y hH1y (fun v ↦ ?_)
    obtain ⟨dv, _, hdv⟩ := hall_gv (weight v) v rfl
    rw [hdv, map_mul, hsPoly_C, map_mul, map_mul, eval_C]
    have hst' : sPoly (sPoly^[weight v] H0) =
        sPoly^[weight v + 1] H0 :=
      (Function.iterate_succ_apply' sPoly _ H0).symm
    rw [hst', he_iter]
    ring

/-- Wrapper for general nonzero constants `b, g` with `layerBeta P = C b * H`,
`layerGamma P = C g * H`, `H ∣ layerDelta P`, `layerAlpha P = 0`, `H.totalDegree = 1`. -/
theorem exists_regularPropGradPair_of_alpha_zero_dvd [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hc : Consistent5 (polyFn P))
    (hα : layerAlpha P = 0)
    {H : MvPolynomial (Fin 3) K} (hHdeg : H.totalDegree = 1)
    {b g : K} (hb : b ≠ 0) (hg : g ≠ 0)
    (hβ : layerBeta P = C b * H)
    (hγ : layerGamma P = C g * H)
    (hdvd : H ∣ layerDelta P) :
    HasRegularPropGradPair P := by
  obtain ⟨q, hq⟩ := hdvd
  let H' : MvPolynomial (Fin 3) K := C g * H
  have hH'deg : H'.totalDegree = 1 := by
    have hH_ne : H ≠ 0 := by intro h0; rw [h0, totalDegree_zero] at hHdeg; exact zero_ne_one hHdeg
    rw [totalDegree_mul_eq (by rw [ne_eq, C_eq_zero]; exact hg) hH_ne, totalDegree_C, zero_add, hHdeg]
  refine exists_regularPropGradPair_of_reducible_layer hQ hc hα H' (C g⁻¹ * q) (b / g)
    hH'deg (div_ne_zero hb hg) ?_ hγ ?_
  · rw [hβ]; simp only [H', ← mul_assoc, ← map_mul, div_mul_cancel₀ _ hg]
  · rw [hq]; simp only [H']
    have hgi : C g * C g⁻¹ = (1 : MvPolynomial (Fin 3) K) := by
      rw [← map_mul, mul_inv_cancel₀ hg, map_one]
    linear_combination -H * q * hgi

end ReducibleLayer

end IntegrableSystems.BHCC.Quadric
