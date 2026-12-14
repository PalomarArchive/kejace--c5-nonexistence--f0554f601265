/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03RTotBase
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSing03ResClass
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge2Rigidity
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2JcClose

/-!
# Sing cell `{0,3}`: the class step for a linear invariant (`World2S2ZSing03ResPole`)

Lemma C of `docs/conjectures/o1-sing03-close.md`, section 12.2, in Lean. Let the leading forms of
the order induction have the ratio `c`, `c λ` or `1 / (c λ)` for a linear form `λ = linFormV lv`
with `λ ∘ J₄ = λ ∘ J₀`, faces `0` and `4` onto, and `W₃` part of `λ` equal to `(g0', 0, 0, g3')`
with `g0', g3' ≠ 0`. Then the pole path (`polePath_p1_sum_eq_of_sing`) gives, by partial fractions
(`partialFrac_sum_res_eq_zero`), the class sums of `(-g0', g0', 0, -g3', g3') · Dr(z_m)` over the
faces with equal pole forms; with some pole form nonzero (`s03_exists_poleTheta_ne`), the classes
are runs and only `β₀ = β₁`, `β₃ = β₄` survive (`sing_pole04_classes`, `World2S2ZSing03ResClass`).
So `Dr(z₀) = Dr(z₁)`, `Dr(z₃) = Dr(z₄)`, and `Dr = κ (X_{s1} - X_{s2})^r` (`rt03_shape`).

* `sing_pole_classes`: the pole classes and the two `Dr` relations (or `Dr = 0`).
* `s03_dr_shape_of_classes`: `Dr = κ (X_{s1} - X_{s2})^r`, and `r = 2` when `Dr ≠ 0`.
* `s03_dr_eq_zero_of_classes`: `Dr = 0` when moreover `∂_{s1} Q = 0` at `splitProfX Q x`.
* `s03_exists_poleTheta_ne`: some pole form `poleThetaPoly Q v` is a nonzero polynomial.
* `s03_tau_pencil`: `λ ∘ J₄ = λ ∘ J₀` on the 4-cube from the column identities.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube Matrix
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect

variable {K : Type*} [Field K]

/-- The pole coefficients `π_v = ∂_v ∂_top Q` at the pole point. -/
def s03Pi (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (v : Vertex 4) : K :=
  eval (poleZ (xShift0 Q x 0)) (pderiv v (pderiv top4V Q))

theorem poleLin_s03Pi (Q : MvPolynomial (Vertex 4) K) (x : Fin 4 → K) (m : Fin 5)
    (η : Vertex 5 → K) : poleLin (s03Pi Q x) m η = poleCSing Q x m η := by
  classical
  unfold poleLin poleCSing
  have hmem : top4V ∈ (Finset.univ : Finset (Vertex 4)).erase bot4V :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_univ _⟩
  rw [← Finset.sum_erase_add _ _ hmem]
  have htop : lowEta η m top4V = 0 := by simp [lowEta]
  rw [htop, mul_zero, add_zero]
  have hset : ((Finset.univ : Finset (Vertex 4)).erase bot4V).erase top4V =
      Finset.univ.filter (fun v : Vertex 4 ↦ v ≠ bot4V ∧ v ≠ top4V) := by
    ext v; simp [Finset.mem_erase, and_comm]
  rw [hset]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hvt : v ≠ top4V := (Finset.mem_filter.mp hv).2.2
  simp [s03Pi, lowEta, hvt]

/-- Surjectivity of an onto face in the form used by `polePath_p1_sum_eq_of_sing`. -/
theorem s03_surj_eq {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K} {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    {i : Fin 5} (h : S03Onto ν i) :
    ∀ w : Vertex 4 → K, w top4V = 0 → ∃ η : Vertex 5 → K, tauUp Q b η i = w := by
  intro w hw
  obtain ⟨η, hη⟩ := s03_surj_of_onto hG h w
  refine ⟨η, funext fun v ↦ ?_⟩
  by_cases hv : v = top4V
  · subst hv; rw [tauUp_top, hw]
  · exact hη v hv

/-- `λ ∘ J₄ = λ ∘ J₀` on the 4-cube from the 26 column identities. -/
theorem s03_tau_pencil {Q : MvPolynomial (Vertex 4) K} {b : InitialData 4 K} {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q b η i) = tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    {lam : Fin 15 → K} (hpencil : ∀ col : Fin 26, s03Col lam ν 4 col = s03Col lam ν 0 col)
    (η : Vertex 5 → K) :
    ∑ v : Vertex 4, embedV4 lam v * tauUp Q b η 4 v =
      ∑ v : Vertex 4, embedV4 lam v * tauUp Q b η 0 v := by
  classical
  have hsum_v4 (m : Fin 5) :
      ∑ v : Vertex 4, embedV4 lam v * tauUp Q b η m v =
        ∑ col : Fin 26, (∑ s : Fin 15, lam s *
          tauMat (fun _ ↦ ν) m s col) * restrictV5 η col := by
    have hsub : Finset.univ.image v4Low ⊆ (Finset.univ : Finset (Vertex 4)) :=
      Finset.subset_univ _
    rw [← Finset.sum_subset hsub (fun v _ hv ↦ by
      by_cases hvt : v = top4V
      · rw [hvt, show embedV4 lam top4V = 0 from embedV4_top _, zero_mul]
      · exfalso; apply hv; obtain ⟨s, rfl⟩ := v4Low_of_ne_top v hvt
        exact Finset.mem_image_of_mem v4Low (Finset.mem_univ s))]
    rw [Finset.sum_image (fun r₁ _ r₂ _ h ↦ v4Low_injective h)]
    have hr (s : Fin 15) :
        embedV4 lam (v4Low s) * tauUp Q b η m (v4Low s) =
          ∑ col : Fin 26, lam s * tauMat (fun _ ↦ ν) m s col * restrictV5 η col := by
      have := congrFun (hG η m) s; dsimp only [restrictV4] at this ⊢
      rw [embedV4_v4Low, this, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun col _ ↦ by ring
    simp_rw [hr]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun col _ ↦ by rw [Finset.sum_mul]
  rw [hsum_v4 4, hsum_v4 0]
  refine Finset.sum_congr rfl fun col _ ↦ ?_
  have hpc := hpencil col
  simp only [s03Col] at hpc
  rw [hpc]

/-- **Some pole form is a nonzero polynomial** (otherwise `S2GZeroNorm` of the complement, which
`false_of_s2GZeroNorm` excludes). -/
theorem s03_exists_poleTheta_ne [CharZero K] [IsAlgClosed K] {Q : MvPolynomial (Vertex 4) K}
    (h : SingData Q) : ∃ v : Vertex 4, v ≠ bot4V ∧ v ≠ top4V ∧ poleThetaPoly Q v ≠ 0 := by
  by_contra hno
  push Not at hno
  exact false_of_poleThetaPoly_zero_of_jc (fun Q' hN ↦ S2Jc.false_of_s2GZeroNorm hN) h.hQ h.hα h.hΔ
    h.hW0 h.hW0R h.hSing hno

/-- At a point where a pole form does not vanish, some `π_v` is nonzero. -/
theorem s03Pi_ne_of_poleTheta {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    {x : Fin 4 → K} (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0) {v : Vertex 4}
    (hv : eval (midTriple x) (poleThetaPoly Q v) ≠ 0) : s03Pi Q x v ≠ 0 := by
  intro h0
  apply hv
  rw [eval_poleThetaPoly hMA hαx v]
  change _ * s03Pi Q x v = 0
  rw [h0, mul_zero]

set_option maxHeartbeats 800000 in
/-- **The class step** (Lemma C of the note, section 12.2, with the run structure of the classes):
at a nondegenerate point with first-order maps `tauMat ν`, faces `0`, `4` onto, a classification
`hcls` with the linear form `λ = linFormV lv` (`λ ∘ J₄ = λ ∘ J₀`, `W₃` part `(g0', 0, 0, g3')`,
`g0', g3' ≠ 0`) and some nonzero pole coefficient, either `Dr = 0` or the pole forms satisfy
`β₀ = β₁`, `β₃ = β₄` and `Dr(z₀) = Dr(z₁)`, `Dr(z₃) = Dr(z₄)`. -/
theorem sing_pole_classes [CharZero K] [IsAlgClosed K]
    {Q : MvPolynomial (Vertex 4) K} (h : SingData Q) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hAx : eval x (allDegA Q) ≠ 0)
    {ν : Fin 15 → K}
    (hG : ∀ η i, restrictV4 (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) =
      tauMat (fun _ ↦ ν) i *ᵥ restrictV5 η)
    (h0 : S03Onto ν 0) (h4 : S03Onto ν 4)
    (lv : Vertex 4 → K) (hlv_top : lv top4V = 0)
    (hvinv : ∀ η : Vertex 5 → K,
      ∑ w : Vertex 4, lv w * tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η 4 w =
        ∑ w : Vertex 4, lv w * tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η 0 w)
    (hl0 : lv (lagW3 0) ≠ 0) (hl1 : lv (lagW3 1) = 0) (hl2 : lv (lagW3 2) = 0)
    (hl3 : lv (lagW3 3) ≠ 0)
    (hcls : ∀ (H L : MvPolynomial (Vertex 4) K) (n a : ℕ), H.IsHomogeneous n → L.IsHomogeneous a →
      H ≠ 0 → L ≠ 0 → (∀ v, H.degreeOf v ≤ 1) → (∀ v, L.degreeOf v ≤ 1) →
      H.degreeOf top4V = 0 → L.degreeOf top4V = 0 →
      (∀ (i j : Fin 5) (η : Vertex 5 → K),
        eval (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) H *
            eval (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η j) L =
          eval (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η j) H *
            eval (tauUp Q (layB (x 0) (x 1) (x 2) (x 3)) η i) L) →
      (∃ c : K, H = C c * L) ∨ (∃ c : K, c ≠ 0 ∧ H = C c * linFormV lv * L) ∨
        (∃ c : K, c ≠ 0 ∧ C c * L = linFormV lv * H))
    (hπ : ∃ v : Vertex 4, v ≠ bot4V ∧ v ≠ top4V ∧ s03Pi Q x v ≠ 0) :
    let Dr := homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
      (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))
    Dr = 0 ∨ ((∀ η, poleCSing Q x 0 η = poleCSing Q x 1 η) ∧
      (∀ η, poleCSing Q x 3 η = poleCSing Q x 4 η) ∧
      (∀ η, eval (lowEta η 0) Dr = eval (lowEta η 1) Dr) ∧
      (∀ η, eval (lowEta η 3) Dr = eval (lowEta η 4) Dr)) := by
  classical
  intro Dr
  have : Infinite K := Infinite.of_injective _ Nat.cast_injective
  obtain ⟨c₀, k, a, ρ, ha1, hk1, hρ, ha_lt, hk_lt, hHL⟩ := sing_ratio_of_cls h hαx hAx lv hcls
  have hres : ∀ η : Vertex 5 → K, eval η (1 : MvPolynomial (Vertex 5) K) ≠ 0 → ∀ c : K,
      ∑ m ∈ Finset.univ.filter (fun m ↦ poleLin (s03Pi Q x) m η = c),
        pole04Coef ![lv (lagW3 0), 0, 0, lv (lagW3 3)] m * eval (lowEta η m) Dr = 0 := by
    intro η _ c
    simp only [poleLin_s03Pi]
    refine partialFrac_sum_res_eq_zero hαx (S := Finset.univ) (K_c := 0) (B := ∅)
      (res := fun m ↦ pole04Coef ![lv (lagW3 0), 0, 0, lv (lagW3 3)] m * eval (lowEta η m) Dr)
      (c_val := fun m ↦ poleCSing Q x m η) (fun t _ hgood ↦ ?_) c
    have hp1 := polePath_p1_sum_eq_of_sing h.hQ h.hα h.hΔ h.hW0 h.hW0R h.hSing hαx hAx ha1 hk1
      ha_lt c₀ hk_lt (s03_surj_eq hG h4) (s03_surj_eq hG h0) hρ hlv_top hvinv hHL η t
      (fun m ↦ hgood m (Finset.mem_univ m))
    dsimp only at hp1
    rw [Fin.sum_univ_four, Fin.sum_univ_four] at hp1
    simp only [hl1, hl2, zero_mul, zero_div, add_zero, zero_add,
      show (4 : Fin 5).succAbove 0 = 0 by decide, show (4 : Fin 5).succAbove 3 = 3 by decide,
      show (0 : Fin 5).succAbove 0 = 1 by decide, show (0 : Fin 5).succAbove 3 = 4 by decide] at hp1
    have c0 : pole04Coef ![lv (lagW3 0), 0, 0, lv (lagW3 3)] 0 = -lv (lagW3 0) := rfl
    have c1 : pole04Coef ![lv (lagW3 0), 0, 0, lv (lagW3 3)] 1 = lv (lagW3 0) := rfl
    have c2 : pole04Coef ![lv (lagW3 0), 0, 0, lv (lagW3 3)] 2 = 0 := rfl
    have c3 : pole04Coef ![lv (lagW3 0), 0, 0, lv (lagW3 3)] 3 = -lv (lagW3 3) := rfl
    have c4 : pole04Coef ![lv (lagW3 0), 0, 0, lv (lagW3 3)] 4 = lv (lagW3 3) := rfl
    rw [Fin.sum_univ_five, c0, c1, c2, c3, c4, zero_mul, zero_div, add_zero]
    linear_combination -hp1
  rcases sing_pole04_classes (s03Pi Q x) (dr_deg_bot_top_RT h x).2 hl0 hl3 hπ one_ne_zero hres with
    hD | ⟨hb01, hb34, hd01, hd34⟩
  · exact Or.inl hD
  · refine Or.inr ⟨fun η ↦ ?_, fun η ↦ ?_, hd01, hd34⟩
    · rw [← poleLin_s03Pi, ← poleLin_s03Pi]; exact hb01 η
    · rw [← poleLin_s03Pi, ← poleLin_s03Pi]; exact hb34 η

/-- `deg_{s1} Dr ≤ 2`. -/
theorem s03_dr_degreeOf_singV_le [CharZero K] [IsAlgClosed K] {Q : MvPolynomial (Vertex 4) K}
    (h : SingData Q) (x : Fin 4 → K) (p : Fin 4) :
    (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
      (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))).degreeOf (singV p) ≤ 2 := by
  classical
  have hMA : IsMultiAffine Q := (allDegCandidate_of_isBHCCPoly h.hQ).1.multiAffine
  refine (degreeOf_homogPartBT_le _ (singV p) _).trans
    ((degreeOf_shiftPolyBT_le _ (singV p) _).trans ?_)
  unfold botTopDisc
  refine (degreeOf_sub_le (singV p) _ _).trans (max_le ?_ ?_)
  · refine (degreeOf_mul_le (singV p) _ _).trans ?_
    have h1 : (botTopC11 Q).degreeOf (singV p) ≤ 1 :=
      (pderiv_degreeOf_le_bt _ _ _).trans ((pderiv_degreeOf_le_bt _ _ _).trans (hMA _))
    have h2 : (botTopC00 Q).degreeOf (singV p) ≤ 1 :=
      (GlobalO1Branch2.degreeOf_killVarBT_le _ _ _).trans ((GlobalO1Branch2.degreeOf_killVarBT_le _ _ _).trans (hMA _))
    omega
  · refine (degreeOf_mul_le (singV p) _ _).trans ?_
    have h1 : (botTopC10 Q).degreeOf (singV p) ≤ 1 :=
      (pderiv_degreeOf_le_bt _ _ _).trans ((GlobalO1Branch2.degreeOf_killVarBT_le _ _ _).trans (hMA _))
    have h2 : (botTopC01 Q).degreeOf (singV p) ≤ 1 :=
      (GlobalO1Branch2.degreeOf_killVarBT_le _ _ _).trans ((pderiv_degreeOf_le_bt _ _ _).trans (hMA _))
    omega

/-- **The shape from the classes**: `Dr = κ (X_{s1} - X_{s2})^r` with `κ` the coefficient of
`X_{s1}^r`, and `r = 2` if `κ ≠ 0`. -/
theorem s03_dr_shape_of_classes [CharZero K] [IsAlgClosed K] {Q : MvPolynomial (Vertex 4) K}
    (h : SingData Q) (x : Fin 4 → K)
    (h01 : ∀ η : Vertex 5 → K,
      eval (lowEta η 0) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))) =
      eval (lowEta η 1) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))))
    (h34 : ∀ η : Vertex 5 → K,
      eval (lowEta η 3) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))) =
      eval (lowEta η 4) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)))) :
    let r := globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1
    let Dr := homogPartBT r (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))
    Dr = C (Dr.coeff (Finsupp.single (singV 1) r)) * (X (singV 1) - X (singV 2)) ^ r ∧
      (Dr.coeff (Finsupp.single (singV 1) r) ≠ 0 → r = 2) := by
  intro r Dr
  have hr2 : 2 ≤ r := two_le_globalMinOrderBT_of_sing h.hQ h.hα h.hΔ h.hW0 h.hW0R h.hSing
  have hDhom : Dr.IsHomogeneous r := homogPartBT_isHomogeneous r _
  refine ⟨rt03_shape hDhom (by omega) (dr_deg_bot_top_RT h x).1 (dr_deg_bot_top_RT h x).2
    (fun δ w ↦ dr_trans_RT h x δ w) h01 h34, fun hκ ↦ ?_⟩
  have hmem : Finsupp.single (singV 1) r ∈ Dr.support := mem_support_iff.mpr hκ
  have hle := (monomial_le_degreeOf (singV 1) hmem).trans (s03_dr_degreeOf_singV_le h x 1)
  simp at hle
  omega

/-- **The kill from the classes**: if moreover `∂_{s1} Q` vanishes at `splitProfX Q x`
(`ν_{s1} = 0`), then `Dr = 0`. -/
theorem s03_dr_eq_zero_of_classes [CharZero K] [IsAlgClosed K] {Q : MvPolynomial (Vertex 4) K}
    (h : SingData Q) {x : Fin 4 → K}
    (hαx : eval (midTriple x) (allDegAlpha Q) ≠ 0) (hAx : eval x (allDegA Q) ≠ 0)
    (hc1 : eval (splitProfX Q x) (pderiv (singV 1) Q) = 0)
    (h01 : ∀ η : Vertex 5 → K,
      eval (lowEta η 0) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))) =
      eval (lowEta η 1) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))))
    (h34 : ∀ η : Vertex 5 → K,
      eval (lowEta η 3) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q))) =
      eval (lowEta η 4) (homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
        (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)))) :
    homogPartBT (globalMinOrderBT (allDegCandidate_of_isBHCCPoly h.hQ).1)
      (shiftPolyBT (midProf (midTriple x)) (botTopDisc Q)) = 0 := by
  have hsh := (s03_dr_shape_of_classes h x h01 h34).1
  have h0 := coeff_single_singV_eq_zero_of_singT_RT h hαx hAx 1 hc1
  dsimp only at hsh h0
  rw [hsh, h0, C_0, zero_mul]

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
