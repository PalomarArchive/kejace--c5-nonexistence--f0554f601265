module

public import IntegrableSystems.BHCC.GlobalO1Branch1.PairMobiusGauge

/-!
# Pair Jet Bridge, Antipodal Duality, and Cross-Face Condition 1 & 2 (`PairJetBridge`)

Provides the core jet-tower and lowering engine for Branch I (`allDegDisc P ≠ 0`):
1. `pairConsecDefect r Flo Fup e face`: the consecutive-difference pair defect
     `Fup(U_face) - Fup(U_{face+1}) + r_face * (Flo(L_face) - Flo(L_{face+1}))`.
2. `first_diff_pairConsecDefect_zero`: for ANY `d ≥ 2`, if two multiaffine pairs `(Plo, Pup)` and
   `(Qlo, Qup)` with zero value and common Segre gradient `segreGrad r` at `0` both satisfy
   `PairHasFormalCompletion` and agree in all degrees `k < d`, then
   `pairConsecDefect r (homogSqPart d (Plo - Qlo)) (homogSqPart d (Pup - Qup)) e face = 0`.
3. `pairConsecDefect_anti`: exact antipodal duality swapping `(Flo, Fup)` and inverting `r ↦ r⁻¹`.
4. `pairConsecDefect_dirDeriv_of_zero`, `pair_dirDeriv_LL_faceEq`, `pair_dirDeriv_LU_faceEq`:
   differentiating `pairConsecDefect = 0` along `adjSol r j b` separates `Flo` and `Fup` into
   clean `LL` (`G(L_k) = G(L_{k+1})`) and cross-face `LU` (`r_k * Glo(L_k) = Gup(U_{k+1})`)
   identities!
5. `fiberSol`: explicit 7D linear fiber in `ker(L_r) ∩ {U_{k+1} = 0}` with arbitrary zero-sum
   data on `{v : v k = false} ⊆ L_k`, proving BOTH Condition 1 (`cond1_cross_LU_of_pairEq`) and
   Condition 2 (`cond2_cross_LU_of_pairEq`) with `bad = false` on `Glo` directly!

Zero `sorry`, zero `admit`, zero `native_decide`; standard axioms only.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1Branch1

open Cube MvPolynomial Function PolynomialJetTower
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.QuadricCert
open IntegrableSystems.BHCC.QuadricCert.Torus
open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3
open CubeType.TropicalCross CubeType.JetCert

section AdjSolAndDirDerivDefs

/-- The 3 coordinates of `Fin 5` outside `{j.castSucc, j.succ}`. -/
def otherCoords (j : Fin 4) : Fin 3 → Fin 5 :=
  match j with
  | 0 => ![2, 3, 4]
  | 1 => ![0, 3, 4]
  | 2 => ![0, 1, 4]
  | 3 => ![0, 1, 2]

/-- Adjacent-pair linear 5-cube solution `y^{(j, b)}(w) = (-r_j)^{w_j + w_{j+1}}` when the other 3
coordinates equal `b : Fin 3 → Bool`, else `0`. -/
def adjSol {K : Type*} [CommRing K] (r : Fin 4 → K) (j : Fin 4) (b : Fin 3 → Bool)
    (w : Fin 32) : K :=
  let v := vtx5 w
  if v (otherCoords j 0) = b 0 ∧ v (otherCoords j 1) = b 1 ∧ v (otherCoords j 2) = b 2 then
    (-r j) ^ ((if v j.castSucc then 1 else 0) + (if v j.succ then 1 else 0))
  else 0

theorem adjSol_face {K : Type*} [CommRing K] (r : Fin 4 → K) (j : Fin 4) (b : Fin 3 → Bool)
    (i : Fin 5) (side : Bool) :
    ∑ v : Fin 16, segreGrad r v * adjSol r j b (insertBit v i side) = 0 := by
  let flipJ : Fin 16 → Fin 16 := fun v ↦ vtxBit (Function.update (vtx v) j (!(vtx v j)))
  have hflip_invol : ∀ v : Fin 16, flipJ (flipJ v) = v := fun v ↦ by
    simp only [flipJ, vtx_vtxBit, Function.update_self, Function.update_idem,
      Bool.not_not, Function.update_eq_self, vtxBit_vtx]
  have hcoord : ∀ (v : Fin 16),
      vtx5 (insertBit v i side) (otherCoords j 0) = vtx5 (insertBit (flipJ v) i side) (otherCoords j 0) ∧
      vtx5 (insertBit v i side) (otherCoords j 1) = vtx5 (insertBit (flipJ v) i side) (otherCoords j 1) ∧
      vtx5 (insertBit v i side) (otherCoords j 2) = vtx5 (insertBit (flipJ v) i side) (otherCoords j 2) ∧
      (vtx v j = false →
        ((if vtx5 (insertBit (flipJ v) i side) j.castSucc then 1 else 0) +
         (if vtx5 (insertBit (flipJ v) i side) j.succ then 1 else 0)) =
        ((if vtx5 (insertBit v i side) j.castSucc then 1 else 0) +
         (if vtx5 (insertBit v i side) j.succ then 1 else 0)) + 1) := by
    intro v
    have hpt : ∀ (m : Fin 5),
        vtx5 (insertBit (flipJ v) i side) m =
          if m = i.succAbove j then !(vtx v j) else vtx5 (insertBit v i side) m := by
      intro m
      rw [vtx_insertBit_eq', vtx_insertBit_eq']
      simp only [flipJ, vtx_vtxBit]
      refine Fin.succAboveCases i ?_ ?_ m
      · have hne : i ≠ i.succAbove j := (Fin.succAbove_ne i j).symm
        simp [hne]
      · intro a
        simp only [Fin.insertNth_apply_succAbove, Function.update_apply,
          (Fin.succAbove_right_injective (p := i)).eq_iff]
    have hother_ne : ∀ m : Fin 3, otherCoords j m ≠ i.succAbove j := by
      have : ∀ (j' : Fin 4) (i' : Fin 5) (m' : Fin 3),
          otherCoords j' m' ≠ i'.succAbove j' := by decide
      exact this j i
    have hsucc_cases : i.succAbove j = j.castSucc ∨ i.succAbove j = j.succ := by
      have : ∀ (j' : Fin 4) (i' : Fin 5),
          i'.succAbove j' = j'.castSucc ∨ i'.succAbove j' = j'.succ := by decide
      exact this j i
    refine ⟨(by rw [hpt, ite_eq_right (hother_ne 0)]),
            (by rw [hpt, ite_eq_right (hother_ne 1)]),
            (by rw [hpt, ite_eq_right (hother_ne 2)]), fun hv0 ↦ ?_⟩
    rcases hsucc_cases with hcs | hs
    · have hne : j.succ ≠ i.succAbove j := by rw [hcs]; exact (Fin.castSucc_lt_succ (i := j)).ne'
      have h1 : vtx5 (insertBit v i side) j.castSucc = false := by
        rw [← hcs, vtx_insertBit_eq', Fin.insertNth_apply_succAbove, hv0]
      rw [hpt j.castSucc, ite_eq_left hcs.symm, hv0, hpt j.succ, ite_eq_right hne, h1]
      cases vtx5 (insertBit v i side) j.succ <;> simp
    · have hne : j.castSucc ≠ i.succAbove j := by rw [hs]; exact (Fin.castSucc_lt_succ (i := j)).ne
      have h1 : vtx5 (insertBit v i side) j.succ = false := by
        rw [← hs, vtx_insertBit_eq', Fin.insertNth_apply_succAbove, hv0]
      rw [hpt j.succ, ite_eq_left hs.symm, hv0, hpt j.castSucc, ite_eq_right hne, h1]
      cases vtx5 (insertBit v i side) j.castSucc <;> simp
  have hseg : ∀ v : Fin 16, vtx v j = false → segreGrad r v = r j * segreGrad r (flipJ v) := by
    intro v hv; unfold segreGrad
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [hv, Bool.false_eq_true, ite_false, flipJ, vtx_vtxBit, Function.update_self,
      Bool.not_false, ite_true, one_mul]
    congr 1; refine Finset.prod_congr rfl fun m hm ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
  have hsplit : (Finset.univ : Finset (Fin 16)) =
      Finset.univ.filter (fun v ↦ vtx v j = false) ∪ Finset.univ.filter (fun v ↦ vtx v j = true) := by
    ext v; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    cases vtx v j <;> simp
  have hdisj : Disjoint (Finset.univ.filter (fun v : Fin 16 ↦ vtx v j = false))
      (Finset.univ.filter (fun v : Fin 16 ↦ vtx v j = true)) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    simp only [Finset.mem_filter] at h1 h2; rw [h1.2] at h2; exact Bool.noConfusion h2.2
  rw [hsplit, Finset.sum_union hdisj]
  have htrue : ∑ v ∈ Finset.univ.filter (fun v : Fin 16 ↦ vtx v j = true),
      segreGrad r v * adjSol r j b (insertBit v i side) =
      ∑ v ∈ Finset.univ.filter (fun v : Fin 16 ↦ vtx v j = false),
        segreGrad r (flipJ v) * adjSol r j b (insertBit (flipJ v) i side) := by
    refine (Finset.sum_bij (fun v _ ↦ flipJ v) ?_ ?_ ?_ ?_).symm
    · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      simp [flipJ, vtx_vtxBit, hv]
    · intro v1 _ v2 _ h; have := congrArg flipJ h; rwa [hflip_invol, hflip_invol] at this
    · intro v hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact ⟨flipJ v, by simp [flipJ, vtx_vtxBit, hv], hflip_invol v⟩
    · intro _ _; rfl
  rw [htrue, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun v hv ↦ ?_
  have hv0 : vtx v j = false := (Finset.mem_filter.mp hv).2
  have ⟨hc0, hc1, hc2, hexp⟩ := hcoord v
  have hadj_flip : adjSol r j b (insertBit (flipJ v) i side) =
      (-r j) * adjSol r j b (insertBit v i side) := by
    unfold adjSol; dsimp only; rw [← hc0, ← hc1, ← hc2]
    by_cases hcond :
        vtx5 (insertBit v i side) (otherCoords j 0) = b 0 ∧
        vtx5 (insertBit v i side) (otherCoords j 1) = b 1 ∧
        vtx5 (insertBit v i side) (otherCoords j 2) = b 2
    · rw [ite_eq_left hcond, ite_eq_left hcond, hexp hv0, pow_succ]; ring
    · rw [ite_eq_right hcond, ite_eq_right hcond, mul_zero]
  rw [hseg v hv0, hadj_flip]; ring

theorem adjSol_eq_linSolTorus {K : Type*} [CommRing K] (r : Fin 4 → K) (j : Fin 4)
    (b : Fin 3 → Bool) :
    adjSol r j b = linSolTorus r (fun a ↦ adjSol r j b (initBit a)) :=
  linSolTorus_unique (fun k ↦ adjSol_face r j b k false) (adjSol_face r j b 0 true)

/-- Directional derivative `Δ_w F = ∑_v w_v ∂_{X_v} F`. -/
noncomputable def dirDeriv {K : Type*} [CommRing K] (w : Vertex 4 → K)
    (F : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  ∑ v : Vertex 4, C (w v) * pderiv v F

end AdjSolAndDirDerivDefs

section PairDefectAndBridge

variable {K : Type*} [CommRing K]

/-- Consecutive-difference pair defect operator `D^pair_r(Flo, Fup; e, face)`. -/
noncomputable def pairConsecDefect (r : Fin 4 → K)
    (Flo Fup : MvPolynomial (Vertex 4) K) (e : Fin 26 → K) (face : Fin 4) : K :=
  let x := linSolTorus r e
  eval (faceEval x face.castSucc true) Fup - eval (faceEval x face.succ true) Fup +
    r face * (eval (faceEval x face.castSucc false) Flo - eval (faceEval x face.succ false) Flo)

theorem linSolTorus_zero_vec (r : Fin 4 → K) (w : Fin 32) :
    linSolTorus r (0 : Fin 26 → K) w = 0 := by
  have hu := linSolTorus_unique (r := r) (x := (0 : Fin 32 → K))
    (fun j ↦ by simp) (by simp)
  exact (congrFun hu w).symm

/-- Extract linear-part recurrence for a pair `(Plo, Pup)` with `PairHasFormalCompletion`. -/
private theorem pair_coeff_one_eq_linSolTorus {F : Type*} [Field F] (r : Fin 4 → F)
    {Plo Pup : MvPolynomial (Vertex 4) F}
    (hLoMA : ∀ v, Plo.degreeOf v ≤ 1) (hUpMA : ∀ v, Pup.degreeOf v ≤ 1)
    (hLo0 : eval 0 Plo = 0) (hUp0 : eval 0 Pup = 0)
    (hLoGrad : ∀ v, eval 0 (pderiv v Plo) = segreGrad r (vtxBit v))
    (hUpGrad : ∀ v, eval 0 (pderiv v Pup) = segreGrad r (vtxBit v))
    {e : Fin 26 → F} {x : Vertex 5 → PowerSeries F}
    (hinit : ∀ v : InitialVertex 4, x v.val =
      PowerSeries.C (match initIdxOpt (vtx5Bit v.val) with | some idx => e idx | none => 0) * PowerSeries.X)
    (hconst : ∀ w, PowerSeries.constantCoeff (x w) = 0)
    (hlo : ∀ i : Fin 5, eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i false v)) Plo = 0)
    (hup : ∀ i : Fin 5, eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i true v)) Pup = 0) :
    (fun w : Fin 32 ↦ PowerSeries.coeff 1 (x (vtx5 w))) = linSolTorus r e := by
  have hface_lin (P : MvPolynomial (Vertex 4) F) (hPMA : ∀ v, P.degreeOf v ≤ 1)
      (hP0 : eval 0 P = 0) (hPg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
      (i : Fin 5) (b : Bool)
      (hf : eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i b v)) P = 0) :
      ∑ v : Fin 16, segreGrad r v * PowerSeries.coeff 1 (x (vtx5 (insertBit v i b))) = 0 := by
    have hrec := face_jet_recurrence hconst i b hf 1 (by omega)
    have hgrad : ConstantGradient.gradient P 0 = fun v ↦ segreGrad r (vtxBit v) := funext hPg
    have hforc : faceJetForcing P 1 x i b = 0 := by
      unfold faceJetForcing
      rw [← sum_homogSqPart_of_multiaffine hPMA]
      simp only [eval₂_sum, map_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases k with _ | _ | k
      · rw [homogSqPart_zero_deg, hP0, map_zero, eval₂_zero, map_zero]
      · exact coeff_eval₂_homogSqPart_one_prefix _ le_rfl
      · refine coeff_eval₂_homogSqPart_of_lt (fun v ↦ ?_) (by omega)
        have := congrFun (constant_prefix (N := 1) (by omega) (fun w ↦ x (Fin.insertNth i b w))) v
        simpa [Function.comp_apply, hconst] using this
    rw [hforc, zero_add, hgrad] at hrec
    have heqv := Fintype.sum_equiv vtxEquiv
      (fun v : Fin 16 ↦ segreGrad r v * PowerSeries.coeff 1 (x (vtx5 (insertBit v i b))))
      (fun v : Vertex 4 ↦ segreGrad r (vtxBit v) * PowerSeries.coeff 1 (x (Fin.insertNth i b v)))
      (fun v ↦ by simp only [vtxEquiv, Equiv.coe_fn_mk, vtxBit_vtx, vtx_insertBit_eq'])
    rw [heqv]; exact hrec
  have hu := linSolTorus_unique (r := r) (x := fun w : Fin 32 ↦ PowerSeries.coeff 1 (x (vtx5 w)))
    (fun j ↦ hface_lin Plo hLoMA hLo0 hLoGrad j false (hlo j))
    (hface_lin Pup hUpMA hUp0 hUpGrad 0 true (hup 0))
  have hinit_eq : (fun idx : Fin 26 ↦ PowerSeries.coeff 1 (x (vtx5 (initBit idx)))) = e := by
    funext idx
    have hi := hinit ⟨vtx5 (initBit idx), initBit_vtx5' idx⟩
    rw [hi, vtx5Bit_vtx5, (initIdxOpt_some_iff _ _).mpr rfl]
    simp
  rwa [hinit_eq] at hu

/-- **All-Degree Pair Jet Comparison Theorem (`d ≥ 2`):**
If two multiaffine pairs `(Plo, Pup)` and `(Qlo, Qup)` vanish at `0`, have common Segre gradient
`segreGrad r`, both admit `PairHasFormalCompletion`, and agree in all homogeneous degrees `k < d`,
then their degree-`d` difference `(homogSqPart d (Plo - Qlo), homogSqPart d (Pup - Qup))` lies in
`ker (pairConsecDefect r)`! -/
theorem first_diff_pairConsecDefect_zero {F : Type*} [Field F] (r : Fin 4 → F)
    {Plo Pup Qlo Qup : MvPolynomial (Vertex 4) F}
    (hPloMA : ∀ v, Plo.degreeOf v ≤ 1) (hPupMA : ∀ v, Pup.degreeOf v ≤ 1)
    (hQloMA : ∀ v, Qlo.degreeOf v ≤ 1) (hQupMA : ∀ v, Qup.degreeOf v ≤ 1)
    (hPlo0 : eval 0 Plo = 0) (hPup0 : eval 0 Pup = 0)
    (_hQlo0 : eval 0 Qlo = 0) (_hQup0 : eval 0 Qup = 0)
    (hPloG : ∀ v, eval 0 (pderiv v Plo) = segreGrad r (vtxBit v))
    (hPupG : ∀ v, eval 0 (pderiv v Pup) = segreGrad r (vtxBit v))
    (hQloG : ∀ v, eval 0 (pderiv v Qlo) = segreGrad r (vtxBit v))
    (hQupG : ∀ v, eval 0 (pderiv v Qup) = segreGrad r (vtxBit v))
    (hcP : PairHasFormalCompletion Plo Pup)
    (hcQ : PairHasFormalCompletion Qlo Qup)
    {d : ℕ} (hd : 2 ≤ d)
    (hagree : ∀ k < d, homogSqPart k Plo = homogSqPart k Qlo ∧ homogSqPart k Pup = homogSqPart k Qup)
    (e : Fin 26 → F) (face : Fin 4) :
    pairConsecDefect r (homogSqPart d (Plo - Qlo)) (homogSqPart d (Pup - Qup)) e face = 0 := by
  let a : InitialData 4 (PowerSeries F) := fun v ↦
    PowerSeries.C (match initIdxOpt (vtx5Bit v.val) with | some idx => e idx | none => 0) * PowerSeries.X
  have ha0 : ∀ v, PowerSeries.constantCoeff (a v) = 0 := fun v ↦ by simp [a]
  obtain ⟨xP, hxPi, hxPc, hxPlo, hxPup⟩ := hcP a ha0
  obtain ⟨xQ, hxQi, hxQc, hxQlo, hxQup⟩ := hcQ a ha0
  have hx1P : (fun w : Fin 32 ↦ PowerSeries.coeff 1 (xP (vtx5 w))) = linSolTorus r e :=
    pair_coeff_one_eq_linSolTorus r hPloMA hPupMA hPlo0 hPup0 hPloG hPupG hxPi hxPc hxPlo hxPup
  have hPloGrad : ConstantGradient.gradient Plo 0 = fun v ↦ segreGrad r (vtxBit v) := funext hPloG
  have hPupGrad : ConstantGradient.gradient Pup 0 = fun v ↦ segreGrad r (vtxBit v) := funext hPupG
  have hQloGrad : ConstantGradient.gradient Qlo 0 = fun v ↦ segreGrad r (vtxBit v) := funext hQloG
  have hQupGrad : ConstantGradient.gradient Qup 0 = fun v ↦ segreGrad r (vtxBit v) := funext hQupG
  -- Step 1: `xP` and `xQ` agree in all coefficients `N < d`!
  have hcoeff_eq : ∀ N < d, ∀ w : Vertex 5,
      PowerSeries.coeff N (xP w) = PowerSeries.coeff N (xQ w) := by
    intro N
    induction N using Nat.strong_induction_on with
    | ind N ih =>
      intro hNd
      rcases Nat.eq_zero_or_pos N with rfl | hNpos
      · intro w; rw [PowerSeries.coeff_zero_eq_constantCoeff, hxPc w, hxQc w]
      · have hpref (j : Fin 5) (b : Bool) :
            jetPrefix N (fun v ↦ xP (Fin.insertNth j b v)) =
              jetPrefix N (fun v ↦ xQ (Fin.insertNth j b v)) := by
          funext v; ext k; rw [coeff_prefix, coeff_prefix]
          split_ifs with hk
          · exact ih k hk (hk.trans hNd) _
          · rfl
        have hforc (P Q : MvPolynomial (Vertex 4) F)
            (hPMA : ∀ v, P.degreeOf v ≤ 1) (hQMA : ∀ v, Q.degreeOf v ≤ 1)
            (hag : ∀ k < d, homogSqPart k P = homogSqPart k Q) (j : Fin 5) (b : Bool) :
            faceJetForcing P N xP j b = faceJetForcing Q N xQ j b := by
          unfold faceJetForcing
          rw [hpref j b, ← sum_homogSqPart_of_multiaffine hPMA, ← sum_homogSqPart_of_multiaffine hQMA]
          simp only [eval₂_sum, map_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hkN : k ≤ N
          · rw [hag k (Nat.lt_of_le_of_lt hkN hNd)]
          · have hconstPref : ∀ v,
                PowerSeries.constantCoeff (jetPrefix N (fun w ↦ xQ (Fin.insertNth j b w)) v) = 0 := by
              intro v
              have := congrFun (constant_prefix hNpos (fun w ↦ xQ (Fin.insertNth j b w))) v
              simpa [Function.comp_apply, hxQc] using this
            rw [coeff_eval₂_homogSqPart_of_lt hconstPref (by omega),
              coeff_eval₂_homogSqPart_of_lt hconstPref (by omega)]
        let δ : Fin 32 → F := fun w ↦ PowerSeries.coeff N (xP (vtx5 w)) - PowerSeries.coeff N (xQ (vtx5 w))
        have hδ_face (P Q : MvPolynomial (Vertex 4) F)
            (hPMA : ∀ v, P.degreeOf v ≤ 1) (hQMA : ∀ v, Q.degreeOf v ≤ 1)
            (hPG : ConstantGradient.gradient P 0 = fun v ↦ segreGrad r (vtxBit v))
            (hQG : ConstantGradient.gradient Q 0 = fun v ↦ segreGrad r (vtxBit v))
            (hag : ∀ k < d, homogSqPart k P = homogSqPart k Q)
            (j : Fin 5) (b : Bool)
            (hfP : eval₂ PowerSeries.C (fun v ↦ xP (Fin.insertNth j b v)) P = 0)
            (hfQ : eval₂ PowerSeries.C (fun v ↦ xQ (Fin.insertNth j b v)) Q = 0) :
            ∑ v : Fin 16, segreGrad r v * δ (insertBit v j b) = 0 := by
          have h1 := face_jet_recurrence hxPc j b hfP N hNpos
          have h2 := face_jet_recurrence hxQc j b hfQ N hNpos
          rw [hPG] at h1; rw [hQG, ← hforc P Q hPMA hQMA hag j b] at h2
          have heqv := Fintype.sum_equiv vtxEquiv
            (fun v : Fin 16 ↦ segreGrad r v * δ (insertBit v j b))
            (fun v : Vertex 4 ↦ segreGrad r (vtxBit v) *
              (PowerSeries.coeff N (xP (Fin.insertNth j b v)) - PowerSeries.coeff N (xQ (Fin.insertNth j b v))))
            (fun v ↦ by simp only [vtxEquiv, Equiv.coe_fn_mk, vtxBit_vtx, δ, vtx_insertBit_eq'])
          rw [heqv]
          have hsub : ∑ v : Vertex 4, segreGrad r (vtxBit v) *
                (PowerSeries.coeff N (xP (Fin.insertNth j b v)) - PowerSeries.coeff N (xQ (Fin.insertNth j b v))) =
              (faceJetForcing P N xP j b +
                ∑ v : Vertex 4, segreGrad r (vtxBit v) * PowerSeries.coeff N (xP (Fin.insertNth j b v))) -
              (faceJetForcing P N xP j b +
                ∑ v : Vertex 4, segreGrad r (vtxBit v) * PowerSeries.coeff N (xQ (Fin.insertNth j b v))) := by
            simp only [mul_sub, Finset.sum_sub_distrib]; ring
          rw [hsub, h1, h2, sub_self]
        have hu := linSolTorus_unique (r := r) (x := δ)
          (fun j ↦ hδ_face Plo Qlo hPloMA hQloMA hPloGrad hQloGrad (fun k hk ↦ (hagree k hk).1) j false (hxPlo j) (hxQlo j))
          (hδ_face Pup Qup hPupMA hQupMA hPupGrad hQupGrad (fun k hk ↦ (hagree k hk).2) 0 true (hxPup 0) (hxQup 0))
        have hδinit : (fun idx : Fin 26 ↦ δ (initBit idx)) = 0 := by
          funext idx
          have h1 := hxPi ⟨vtx5 (initBit idx), initBit_vtx5' idx⟩
          have h2 := hxQi ⟨vtx5 (initBit idx), initBit_vtx5' idx⟩
          simp [δ, h1, h2]
        rw [hδinit] at hu
        intro w
        have h0 : δ (vtx5Bit w) = 0 := (congrFun hu (vtx5Bit w)).trans (linSolTorus_zero_vec r _)
        simp only [δ, vtx5_vtx5Bit] at h0
        exact sub_eq_zero.mp h0
  -- Step 2: At degree `d`, extract `δ_d` equations on lower and upper faces!
  have hpref_d (j : Fin 5) (b : Bool) :
      jetPrefix d (fun v ↦ xP (Fin.insertNth j b v)) =
        jetPrefix d (fun v ↦ xQ (Fin.insertNth j b v)) := by
    funext v; ext k; rw [coeff_prefix, coeff_prefix]
    split_ifs with hk
    · exact hcoeff_eq k hk _
    · rfl
  have hd_pos : 0 < d := by omega
  have hforc_diff (P Q : MvPolynomial (Vertex 4) F)
      (hPMA : ∀ v, P.degreeOf v ≤ 1) (hQMA : ∀ v, Q.degreeOf v ≤ 1)
      (hag : ∀ k < d, homogSqPart k P = homogSqPart k Q) (j : Fin 5) (b : Bool) :
      faceJetForcing P d xP j b - faceJetForcing Q d xQ j b =
        eval (faceEval (linSolTorus r e) j b) (homogSqPart d (P - Q)) := by
    unfold faceJetForcing
    rw [← hpref_d j b]
    conv_lhs => rw [← sum_homogSqPart_of_multiaffine hPMA, ← sum_homogSqPart_of_multiaffine hQMA]
    simp only [eval₂_sum, map_sum, ← Finset.sum_sub_distrib]
    have hconstPref : ∀ v,
        PowerSeries.constantCoeff (jetPrefix d (fun w ↦ xP (Fin.insertNth j b w)) v) = 0 := by
      intro v
      have := congrFun (constant_prefix hd_pos (fun w ↦ xP (Fin.insertNth j b w))) v
      simpa [Function.comp_apply, hxPc] using this
    have hcoeff1Pref : (fun v : Vertex 4 ↦
        PowerSeries.coeff 1 (jetPrefix d (fun w ↦ xP (Fin.insertNth j b w)) v)) =
        faceEval (linSolTorus r e) j b := by
      funext v; rw [coeff_prefix, ite_eq_left (by omega)]
      unfold faceEval
      have hv : Fin.insertNth j b v = vtx5 (insertBit (vtxBit v) j b) := by
        rw [vtx_insertBit_eq', vtx_vtxBit]
      rw [hv]; exact congrFun hx1P _
    by_cases hd_mem : d ∈ Finset.range (Fintype.card (Vertex 4) + 1)
    · rw [Finset.sum_eq_single d]
      · rw [coeff_eval₂_homogSqPart_self hconstPref d, coeff_eval₂_homogSqPart_self hconstPref d,
          hcoeff1Pref, homogSqPart_sub, map_sub]
      · intro k _ hkd
        rcases Nat.lt_or_gt_of_ne hkd with hlt | hgt
        · rw [hag k hlt, sub_self]
        · rw [coeff_eval₂_homogSqPart_of_lt hconstPref hgt,
            coeff_eval₂_homogSqPart_of_lt hconstPref hgt, sub_self]
      · intro h; exact absurd hd_mem h
    · have hd16 : 16 < d := by
        have h16 : Fintype.card (Vertex 4) = 16 := by decide
        rw [Finset.mem_range, h16] at hd_mem; omega
      have hzero_sum : ∑ k ∈ Finset.range (Fintype.card (Vertex 4) + 1),
          (PowerSeries.coeff d (eval₂ PowerSeries.C (jetPrefix d (fun w ↦ xP (Fin.insertNth j b w))) (homogSqPart k P)) -
           PowerSeries.coeff d (eval₂ PowerSeries.C (jetPrefix d (fun w ↦ xP (Fin.insertNth j b w))) (homogSqPart k Q))) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have h16 : Fintype.card (Vertex 4) = 16 := by decide
        rw [Finset.mem_range, h16] at hk
        rw [hag k (by omega), sub_self]
      have hhd0 : homogSqPart d (P - Q) = 0 := by
        unfold homogSqPart
        refine Finset.sum_eq_zero fun S hS ↦ ?_
        have hcard := (Finset.mem_powersetCard.mp hS).2
        have hle : S.card ≤ 16 := (Finset.card_le_univ S).trans (by decide)
        omega
      rw [hzero_sum, hhd0, map_zero]
  let xd : Fin 32 → F := fun w ↦ PowerSeries.coeff d (xP (vtx5 w)) - PowerSeries.coeff d (xQ (vtx5 w))
  have hxd_init : ∀ idx : Fin 26, xd (initBit idx) = 0 := by
    intro idx
    have h1 := hxPi ⟨vtx5 (initBit idx), initBit_vtx5' idx⟩
    have h2 := hxQi ⟨vtx5 (initBit idx), initBit_vtx5' idx⟩
    simp [xd, h1, h2]
  let FloVal (j : Fin 5) : F :=
    eval (faceEval (linSolTorus r e) j false) (homogSqPart d (Plo - Qlo))
  let FupVal (i : Fin 5) : F :=
    eval (faceEval (linSolTorus r e) i true) (homogSqPart d (Pup - Qup))
  have hxd_lo_face : ∀ j : Fin 5,
      (∑ v : Fin 16, segreGrad r v * xd (insertBit v j false)) + FloVal j = 0 := by
    intro j
    have h1 := face_jet_recurrence hxPc j false (hxPlo j) d hd_pos
    have h2 := face_jet_recurrence hxQc j false (hxQlo j) d hd_pos
    rw [hPloGrad] at h1; rw [hQloGrad] at h2
    have heqv := Fintype.sum_equiv vtxEquiv
      (fun v : Fin 16 ↦ segreGrad r v * xd (insertBit v j false))
      (fun v : Vertex 4 ↦ segreGrad r (vtxBit v) *
        (PowerSeries.coeff d (xP (Fin.insertNth j false v)) - PowerSeries.coeff d (xQ (Fin.insertNth j false v))))
      (fun v ↦ by simp only [vtxEquiv, Equiv.coe_fn_mk, vtxBit_vtx, xd, vtx_insertBit_eq'])
    rw [heqv]
    have hfd := hforc_diff Plo Qlo hPloMA hQloMA (fun k hk ↦ (hagree k hk).1) j false
    change faceJetForcing Plo d xP j false - faceJetForcing Qlo d xQ j false = FloVal j at hfd
    have hsum_sub : ∑ v : Vertex 4, segreGrad r (vtxBit v) *
          (PowerSeries.coeff d (xP (Fin.insertNth j false v)) - PowerSeries.coeff d (xQ (Fin.insertNth j false v))) =
        (∑ v : Vertex 4, segreGrad r (vtxBit v) * PowerSeries.coeff d (xP (Fin.insertNth j false v))) -
        (∑ v : Vertex 4, segreGrad r (vtxBit v) * PowerSeries.coeff d (xQ (Fin.insertNth j false v))) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hsum_sub, ← hfd]; linear_combination h1 - h2
  have hxd_up_face : ∀ i : Fin 5,
      (∑ v : Fin 16, segreGrad r v * xd (insertBit v i true)) + FupVal i = 0 := by
    intro i
    have h1 := face_jet_recurrence hxPc i true (hxPup i) d hd_pos
    have h2 := face_jet_recurrence hxQc i true (hxQup i) d hd_pos
    rw [hPupGrad] at h1; rw [hQupGrad] at h2
    have heqv := Fintype.sum_equiv vtxEquiv
      (fun v : Fin 16 ↦ segreGrad r v * xd (insertBit v i true))
      (fun v : Vertex 4 ↦ segreGrad r (vtxBit v) *
        (PowerSeries.coeff d (xP (Fin.insertNth i true v)) - PowerSeries.coeff d (xQ (Fin.insertNth i true v))))
      (fun v ↦ by simp only [vtxEquiv, Equiv.coe_fn_mk, vtxBit_vtx, xd, vtx_insertBit_eq'])
    rw [heqv]
    have hfd := hforc_diff Pup Qup hPupMA hQupMA (fun k hk ↦ (hagree k hk).2) i true
    change faceJetForcing Pup d xP i true - faceJetForcing Qup d xQ i true = FupVal i at hfd
    have hsum_sub : ∑ v : Vertex 4, segreGrad r (vtxBit v) *
          (PowerSeries.coeff d (xP (Fin.insertNth i true v)) - PowerSeries.coeff d (xQ (Fin.insertNth i true v))) =
        (∑ v : Vertex 4, segreGrad r (vtxBit v) * PowerSeries.coeff d (xP (Fin.insertNth i true v))) -
        (∑ v : Vertex 4, segreGrad r (vtxBit v) * PowerSeries.coeff d (xQ (Fin.insertNth i true v))) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hsum_sub, ← hfd]; linear_combination h1 - h2
  -- Eliminate `xd` from lower and upper faces to obtain `pairConsecDefect = 0`!
  have hxd_low : ∀ j : Fin 5, xd (insertBit 15 j false) = -FloVal j := by
    intro j
    have hf := hxd_lo_face j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (15 : Fin 16)), segreGrad_top, one_mul] at hf
    have hrest : ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15, segreGrad r v * xd (insertBit v j false) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp (lower_of_ne_top' j v (Finset.ne_of_mem_erase hv))
      rw [← (initIdxOpt_some_iff _ _).mp hidx, hxd_init idx, mul_zero]
    rw [hrest, add_zero] at hf
    linear_combination hf
  have hxd_up : ∀ i : Fin 5,
      xd 31 = -FupVal i + ∑ m : Fin 4, r m * FloVal (i.succAbove m) := by
    intro i
    have hf := hxd_up_face i
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (15 : Fin 16)), segreGrad_top, one_mul,
      insertBit_top_true'] at hf
    have hsub : Finset.univ.image lagIdx ⊆ (Finset.univ : Finset (Fin 16)).erase 15 := by
      intro v hv
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_erase.mpr ⟨by revert m; decide, Finset.mem_univ _⟩
    have hrest : ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15, segreGrad r v * xd (insertBit v i true) =
        -∑ m : Fin 4, r m * FloVal (i.succAbove m) := by
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun a _ b _ h ↦ lagIdx_injective' h), ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have ⟨hnone, hne31, hmiss⟩ := lagIdx_not_init' i m
        rw [w4_eq_insertBit_top' _ hnone hne31, hmiss, hxd_low, segreGrad_lagIdx]; ring
      · intro v hv hnot
        have hnl : ∀ m : Fin 4, v ≠ lagIdx m := fun m h ↦
          hnot (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, h.symm⟩)
        obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp (init_of_ne_lagIdx' i v (Finset.ne_of_mem_erase hv) hnl)
        rw [← (initIdxOpt_some_iff _ _).mp hidx, hxd_init idx, mul_zero]
    rw [hrest] at hf; linear_combination hf
  have hdiff := (hxd_up face.castSucc).symm.trans (hxd_up face.succ)
  have hsum_diff : (∑ m : Fin 4, r m * FloVal (face.castSucc.succAbove m)) -
      (∑ m : Fin 4, r m * FloVal (face.succ.succAbove m)) =
      r face * (FloVal face.succ - FloVal face.castSucc) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single face]
    · have h1 : face.castSucc.succAbove face = face.succ := by simp [Fin.succAbove]
      have h2 : face.succ.succAbove face = face.castSucc := by simp [Fin.succAbove]
      rw [h1, h2]; ring
    · intro m _ hne
      have hsame_all : ∀ (f m' : Fin 4), m' ≠ f → f.succ.succAbove m' = f.castSucc.succAbove m' := by decide
      rw [hsame_all face m hne, sub_self]
    · intro h; exact absurd (Finset.mem_univ face) h
  unfold pairConsecDefect
  change FupVal face.castSucc - FupVal face.succ +
    r face * (FloVal face.castSucc - FloVal face.succ) = 0
  linear_combination -hdiff + hsum_diff

/-- Specialization to `(Qlo, Qup) = (linPolySegre r, linPolySegre r)`: if `(Plo, Pup)` vanishes
in degrees `2 ≤ k < d`, then `(homogSqPart d Plo, homogSqPart d Pup)` lies in `ker (pairConsecDefect r)`! -/
theorem pairConsecDefect_eq_zero_of_low_zero {F : Type*} [Field F] (r : Fin 4 → F)
    {Plo Pup : MvPolynomial (Vertex 4) F}
    (hPloMA : ∀ v, Plo.degreeOf v ≤ 1) (hPupMA : ∀ v, Pup.degreeOf v ≤ 1)
    (hPlo0 : eval 0 Plo = 0) (hPup0 : eval 0 Pup = 0)
    (hPloG : ∀ v, eval 0 (pderiv v Plo) = segreGrad r (vtxBit v))
    (hPupG : ∀ v, eval 0 (pderiv v Pup) = segreGrad r (vtxBit v))
    (hcP : PairHasFormalCompletion Plo Pup)
    {d : ℕ} (hd : 2 ≤ d)
    (hlow : ∀ k, 2 ≤ k → k < d → homogSqPart k Plo = 0 ∧ homogSqPart k Pup = 0)
    (e : Fin 26 → F) (face : Fin 4) :
    pairConsecDefect r (homogSqPart d Plo) (homogSqPart d Pup) e face = 0 := by
  have hagree : ∀ k < d,
      homogSqPart k Plo = homogSqPart k (linPolySegre r) ∧
      homogSqPart k Pup = homogSqPart k (linPolySegre r) := by
    intro k hk
    rcases k with _ | _ | k
    · rw [homogSqPart_zero_deg, homogSqPart_zero_deg, homogSqPart_zero_deg,
        hPlo0, hPup0, eval_zero_linPolySegre]; exact ⟨rfl, rfl⟩
    · rw [homogSqPart_one_deg, homogSqPart_one_deg, homogSqPart_one_deg]
      constructor <;> refine Finset.sum_congr rfl fun v _ ↦ ?_
      · rw [hPloG v, eval_zero_pderiv_linPolySegre]
      · rw [hPupG v, eval_zero_pderiv_linPolySegre]
    · rw [homogSqPart_linPolySegre_eq_zero r (by omega)]
      exact hlow (k + 2) (by omega) hk
  have h := first_diff_pairConsecDefect_zero r hPloMA hPupMA
    (degreeOf_linPolySegre_le_one r) (degreeOf_linPolySegre_le_one r)
    hPlo0 hPup0 (eval_zero_linPolySegre r) (eval_zero_linPolySegre r)
    hPloG hPupG (eval_zero_pderiv_linPolySegre r) (eval_zero_pderiv_linPolySegre r)
    hcP (pairHasFormalCompletion_linPolySegre r) hd hagree e face
  rw [homogSqPart_sub, homogSqPart_sub, homogSqPart_linPolySegre_eq_zero r (by omega),
    sub_zero, sub_zero] at h
  exact h

end PairDefectAndBridge

/-! ## Antipodal duality (`r ↦ r⁻¹`, swapping `Flo ↔ Fup`) -/

section AntipodalDuality

private def pAnti16 (v : Fin 16) : Fin 16 := vtxBit (anti4V (vtx v))
private def pAnti32 (w : Fin 32) : Fin 32 := vtx5Bit (anti5V (vtx5 w))

private theorem pAnti16_invol (v : Fin 16) : pAnti16 (pAnti16 v) = v := by
  have : anti4V (anti4V (vtx v)) = vtx v := funext fun i ↦ Bool.not_not _
  simp only [pAnti16, vtx_vtxBit, this, vtxBit_vtx]

private theorem pAnti32_invol (w : Fin 32) : pAnti32 (pAnti32 w) = w := by
  have : anti5V (anti5V (vtx5 w)) = vtx5 w := funext fun i ↦ Bool.not_not _
  simp only [pAnti32, vtx5_vtx5Bit, this, vtx5Bit_vtx5]

private theorem pAnti32_insertBit (v : Fin 16) (i : Fin 5) (b : Bool) :
    pAnti32 (insertBit v i b) = insertBit (pAnti16 v) i (!b) := by
  suffices h : vtx5 (pAnti32 (insertBit v i b)) = vtx5 (insertBit (pAnti16 v) i (!b)) by
    simpa only [vtx5Bit_vtx5] using congrArg vtx5Bit h
  funext j
  simp only [pAnti32, vtx5_vtx5Bit, anti5V, vtx_insertBit_eq', pAnti16, vtx_vtxBit]
  refine Fin.succAboveCases i ?_ ?_ j
  · simp [Fin.insertNth_apply_same]
  · intro a; simp [Fin.insertNth_apply_succAbove, anti4V]

private theorem pSegreGrad_anti16 {K : Type*} [Field K] {r : Fin 4 → K}
    (hr : ∀ i : Fin 4, r i ≠ 0) (v : Fin 16) :
    segreGrad r (pAnti16 v) = (∏ i : Fin 4, r i) * segreGrad (fun i ↦ (r i)⁻¹) v := by
  unfold segreGrad
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hbit : vtx (pAnti16 v) i = !(vtx v i) := by simp [pAnti16, vtx_vtxBit, anti4V]
  rw [hbit]
  cases vtx v i
  · simp [mul_inv_cancel₀ (hr i)]
  · simp

/-- `linSolTorus` satisfies all 10 linear faces (all 5 lower and all 5 upper). -/
theorem linSolTorus_all_faces {K : Type*} [CommRing K] (r : Fin 4 → K) (e : Fin 26 → K)
    (i : Fin 5) (b : Bool) :
    ∑ v : Fin 16, segreGrad r v * linSolTorus r e (insertBit v i b) = 0 := by
  cases b
  · exact linSolTorus_lower_face r e i
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (15 : Fin 16)), segreGrad_top, one_mul,
      insertBit_top_true']
    have hdiff : ∀ f : Fin 4,
        (∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
          segreGrad r v * linSolTorus r e (insertBit v f.castSucc true)) =
        (∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
          segreGrad r v * linSolTorus r e (insertBit v f.succ true)) := by
      intro f
      have hEq_true : ∀ v : Fin 16, vtx v f = true →
          insertBit v f.castSucc true = insertBit v f.succ true := by
        intro v hv; rw [← insertBitFast_eq, ← insertBitFast_eq]
        have hall : ∀ (f' : Fin 4) (v' : Fin 16), vtx v' f' = true →
            insertBitFast v' f'.castSucc true = insertBitFast v' f'.succ true := by decide +kernel
        exact hall f v hv
      have hSwap : ∀ v : Fin 16, vtx v f = false →
          insertBit v f.castSucc true = insertBit (vtxBit (Function.update (vtx v) f true)) f.succ false ∧
          insertBit v f.succ true = insertBit (vtxBit (Function.update (vtx v) f true)) f.castSucc false := by
        intro v hv
        constructor
        · suffices h : vtx5 (insertBit v f.castSucc true) =
              vtx5 (insertBit (vtxBit (Function.update (vtx v) f true)) f.succ false) by
            simpa only [vtx5Bit_vtx5] using congrArg vtx5Bit h
          funext j; rw [vtx_insertBit_eq', vtx_insertBit_eq', vtx_vtxBit]
          fin_cases f <;> fin_cases j <;>
            (dsimp at hv; simp [Fin.insertNth, Fin.succAboveCases, Function.update, hv] <;>
             first | rfl | exact hv | exact Or.inl rfl | exact fun h ↦ absurd h (by decide))
        · suffices h : vtx5 (insertBit v f.succ true) =
              vtx5 (insertBit (vtxBit (Function.update (vtx v) f true)) f.castSucc false) by
            simpa only [vtx5Bit_vtx5] using congrArg vtx5Bit h
          funext j; rw [vtx_insertBit_eq', vtx_insertBit_eq', vtx_vtxBit]
          fin_cases f <;> fin_cases j <;>
            (dsimp at hv; simp [Fin.insertNth, Fin.succAboveCases, Function.update, hv] <;>
             first | rfl | exact hv | exact Or.inl rfl | exact fun h ↦ absurd h (by decide))
      have hsub : (∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
            segreGrad r v * linSolTorus r e (insertBit v f.castSucc true)) -
          (∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
            segreGrad r v * linSolTorus r e (insertBit v f.succ true)) =
          ∑ v ∈ Finset.univ.filter (fun v : Fin 16 ↦ vtx v f = false),
            segreGrad r v * (linSolTorus r e (insertBit v f.castSucc true) -
              linSolTorus r e (insertBit v f.succ true)) := by
        rw [← Finset.sum_sub_distrib]
        have hsub_set : Finset.univ.filter (fun v : Fin 16 ↦ vtx v f = false) ⊆
            (Finset.univ : Finset (Fin 16)).erase 15 := by
          intro v hv
          refine Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩
          have hf0 := (Finset.mem_filter.mp hv).2
          rw [h, vtx_top] at hf0; exact Bool.noConfusion hf0
        rw [← Finset.sum_subset hsub_set]
        · refine Finset.sum_congr rfl fun v _ ↦ by ring
        · intro v _ hnot
          have hvt : vtx v f = true := by
            cases h : vtx v f
            · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h⟩) hnot
            · rfl
          rw [hEq_true v hvt, sub_self]
      have hLdiff : ∑ v ∈ Finset.univ.filter (fun v : Fin 16 ↦ vtx v f = false),
            segreGrad r v * (linSolTorus r e (insertBit v f.castSucc true) -
              linSolTorus r e (insertBit v f.succ true)) =
          r f * ((∑ u : Fin 16, segreGrad r u * linSolTorus r e (insertBit u f.succ false)) -
                  (∑ u : Fin 16, segreGrad r u * linSolTorus r e (insertBit u f.castSucc false))) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        have hEq_false : ∀ u : Fin 16, vtx u f = false →
            insertBit u f.succ false = insertBit u f.castSucc false := by
          intro u hu; rw [← insertBitFast_eq, ← insertBitFast_eq]
          have hall : ∀ (f' : Fin 4) (u' : Fin 16), vtx u' f' = false →
              insertBitFast u' f'.succ false = insertBitFast u' f'.castSucc false := by decide +kernel
          exact hall f u hu
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (fun u : Fin 16 ↦ vtx u f = true)))]
        · refine Finset.sum_bij (fun v _ ↦ vtxBit (Function.update (vtx v) f true)) ?_ ?_ ?_ ?_
          · intro v _; simp [vtx_vtxBit]
          · intro v1 hv1 v2 hv2 heq
            have h1 := (Finset.mem_filter.mp hv1).2
            have h2 := (Finset.mem_filter.mp hv2).2
            have hup := congrArg vtx heq; rw [vtx_vtxBit, vtx_vtxBit] at hup
            apply vtxEquiv.injective; change vtx v1 = vtx v2; funext m
            by_cases hmf : m = f
            · subst hmf; rw [h1, h2]
            · have := congrFun hup m; simpa [Function.update_of_ne hmf] using this
          · intro u hu
            have hut := (Finset.mem_filter.mp hu).2
            refine ⟨vtxBit (Function.update (vtx u) f false), by simp [vtx_vtxBit], ?_⟩
            simp only [vtx_vtxBit, Function.update_idem]
            have : Function.update (vtx u) f true = vtx u := by
              funext m; by_cases h : m = f
              · subst h; simp [hut]
              · simp [Function.update_of_ne h]
            rw [this, vtxBit_vtx]
          · intro v hv
            have hv0 := (Finset.mem_filter.mp hv).2
            have ⟨hs1, hs2⟩ := hSwap v hv0
            have hsg : segreGrad r v = r f * segreGrad r (vtxBit (Function.update (vtx v) f true)) := by
              unfold segreGrad
              rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f),
                  ← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
              simp only [hv0, Bool.false_eq_true, ite_false, vtx_vtxBit, Function.update_self,
                ite_true, one_mul]
              congr 1; refine Finset.prod_congr rfl fun m hm ↦ ?_
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hm)]
            rw [hs1, hs2, hsg]; ring
        · intro u _ hnot
          have huf : vtx u f = false := by
            cases h : vtx u f
            · rfl
            · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩) hnot
          rw [hEq_false u huf, sub_self, mul_zero]
      rw [hLdiff, linSolTorus_lower_face, linSolTorus_lower_face, sub_self, mul_zero] at hsub
      exact sub_eq_zero.mp hsub
    have heq0 : (∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
          segreGrad r v * linSolTorus r e (insertBit v i true)) =
        (∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
          segreGrad r v * linSolTorus r e (insertBit v 0 true)) := by
      fin_cases i
      · rfl
      · exact (hdiff 0).symm
      · exact (hdiff 1).symm.trans (hdiff 0).symm
      · exact (hdiff 2).symm.trans ((hdiff 1).symm.trans (hdiff 0).symm)
      · exact (hdiff 3).symm.trans ((hdiff 2).symm.trans ((hdiff 1).symm.trans (hdiff 0).symm))
    rw [heq0]
    have h0 := linSolTorus_upper0_face r e
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (15 : Fin 16)), segreGrad_top, one_mul,
      insertBit_top_true'] at h0
    exact h0

/-- **Antipodal duality for `pairConsecDefect`**:
if `(Flo, Fup)` lies in `ker (pairConsecDefect r)` (`∀ i, r i ≠ 0`), then
`(rename anti4V Fup, rename anti4V Flo)` lies in `ker (pairConsecDefect (fun i ↦ (r i)⁻¹))`! -/
theorem pairConsecDefect_anti {K : Type*} [Field K] {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {Flo Fup : MvPolynomial (Vertex 4) K}
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0)
    (e' : Fin 26 → K) (face : Fin 4) :
    pairConsecDefect (fun i ↦ (r i)⁻¹) (rename anti4V Fup) (rename anti4V Flo) e' face = 0 := by
  let r' : Fin 4 → K := fun i ↦ (r i)⁻¹
  let w : Fin 32 → K := fun x ↦ linSolTorus r' e' (pAnti32 x)
  have hw_face : ∀ (i : Fin 5) (b : Bool),
      ∑ v : Fin 16, segreGrad r v * w (insertBit v i b) = 0 := by
    intro i b
    have hbij : ∑ v : Fin 16, segreGrad r v * w (insertBit v i b) =
        ∑ u : Fin 16, segreGrad r (pAnti16 u) * w (insertBit (pAnti16 u) i b) :=
      (Fintype.sum_bijective pAnti16 (Function.Involutive.bijective pAnti16_invol) _ _ (fun _ ↦ rfl)).symm
    rw [hbij]
    have hterm : ∀ u : Fin 16,
        segreGrad r (pAnti16 u) * w (insertBit (pAnti16 u) i b) =
          (∏ m : Fin 4, r m) * (segreGrad r' u * linSolTorus r' e' (insertBit u i (!b))) := by
      intro u; dsimp only [w]
      rw [pSegreGrad_anti16 hr u, pAnti32_insertBit, pAnti16_invol, mul_assoc]
    rw [Finset.sum_congr rfl fun u _ ↦ hterm u, ← Finset.mul_sum,
      linSolTorus_all_faces r' e' i (!b), mul_zero]
  have hw_eq : w = linSolTorus r (fun a ↦ w (initBit a)) :=
    linSolTorus_unique (fun j ↦ hw_face j false) (hw_face 0 true)
  have hface_swap (j : Fin 5) (b : Bool) (P : MvPolynomial (Vertex 4) K) :
      eval (faceEval (linSolTorus r' e') j b) (rename anti4V P) =
        eval (faceEval (linSolTorus r (fun a ↦ w (initBit a))) j (!b)) P := by
    rw [eval_rename]
    refine congrArg (fun f ↦ eval f P) (funext fun v ↦ ?_)
    simp only [Function.comp_apply, faceEval]
    rw [← hw_eq]; dsimp only [w]
    have h1 : pAnti32 (insertBit (vtxBit v) j (!b)) = insertBit (vtxBit (anti4V v)) j b := by
      rw [pAnti32_insertBit, Bool.not_not]; simp [pAnti16, vtx_vtxBit]
    rw [h1]
  have h0 := hdef (fun a ↦ w (initBit a)) face
  unfold pairConsecDefect at h0 ⊢
  change eval (faceEval (linSolTorus r' e') face.castSucc true) (rename anti4V Flo) -
      eval (faceEval (linSolTorus r' e') face.succ true) (rename anti4V Flo) +
      (r face)⁻¹ * (eval (faceEval (linSolTorus r' e') face.castSucc false) (rename anti4V Fup) -
        eval (faceEval (linSolTorus r' e') face.succ false) (rename anti4V Fup)) = 0
  rw [hface_swap face.castSucc true Flo, hface_swap face.succ true Flo,
      hface_swap face.castSucc false Fup, hface_swap face.succ false Fup]
  simp only [Bool.not_true, Bool.not_false]
  have hrk : r face ≠ 0 := hr face
  calc eval (faceEval (linSolTorus r (fun a ↦ w (initBit a))) face.castSucc false) Flo -
        eval (faceEval (linSolTorus r (fun a ↦ w (initBit a))) face.succ false) Flo +
        (r face)⁻¹ * (eval (faceEval (linSolTorus r (fun a ↦ w (initBit a))) face.castSucc true) Fup -
          eval (faceEval (linSolTorus r (fun a ↦ w (initBit a))) face.succ true) Fup)
      = (r face)⁻¹ * (eval (faceEval (linSolTorus r (fun a ↦ w (initBit a))) face.castSucc true) Fup -
          eval (faceEval (linSolTorus r (fun a ↦ w (initBit a))) face.succ true) Fup +
          r face * (eval (faceEval (linSolTorus r (fun a ↦ w (initBit a))) face.castSucc false) Flo -
            eval (faceEval (linSolTorus r (fun a ↦ w (initBit a))) face.succ false) Flo)) := by
        field_simp [hrk]; ring
    _ = (r face)⁻¹ * 0 := by rw [h0]
    _ = 0 := mul_zero _

end AntipodalDuality

/-! ## Directional derivative lowering on pairs (`LL` and cross-face `LU`) -/

section PairDirDeriv

private theorem eval_poly_dirShift' {σ K : Type*} [CommRing K] (x w : σ → K) (s : K)
    (F : MvPolynomial σ K) :
    Polynomial.eval s (eval₂ Polynomial.C (fun v ↦ Polynomial.C (x v) + Polynomial.C (w v) * Polynomial.X) F) =
      eval (fun v ↦ x v + s * w v) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [eval₂_add, map_add, ihp, ihq]
  | mul_X p v ihp => simp [eval₂_mul, map_mul, ihp]; ring

private theorem coeff_zero_poly_dirShift' {σ K : Type*} [CommRing K] (x w : σ → K)
    (F : MvPolynomial σ K) :
    (eval₂ Polynomial.C (fun v ↦ Polynomial.C (x v) + Polynomial.C (w v) * Polynomial.X) F).coeff 0 =
      eval x F := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_poly_dirShift']; simp

private theorem coeff_one_poly_dirShift' {K : Type*} [CommRing K] (x w : Vertex 4 → K)
    (F : MvPolynomial (Vertex 4) K) :
    (eval₂ Polynomial.C (fun v ↦ Polynomial.C (x v) + Polynomial.C (w v) * Polynomial.X) F).coeff 1 =
      eval x (dirDeriv w F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp [dirDeriv]
  | add p q ihp ihq =>
    rw [eval₂_add, Polynomial.coeff_add, ihp, ihq]
    simp only [dirDeriv, map_add, mul_add, Finset.sum_add_distrib]
  | mul_X p v ihp =>
    rw [eval₂_mul, eval₂_X, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
      ← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, coeff_zero_poly_dirShift', ihp]
    have hpd : dirDeriv w (p * X v) = dirDeriv w p * X v + C (w v) * p := by
      unfold dirDeriv
      simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, mul_add, Finset.sum_add_distrib]
      rw [add_comm]; congr 1
      · rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun u _ ↦ by ring
      · rw [Finset.sum_eq_single v]
        · simp [Pi.single_eq_same]
        · intro u _ huv; simp [Pi.single_eq_of_ne (Ne.symm huv)]
        · intro h; exact absurd (Finset.mem_univ v) h
    rw [hpd, map_add, map_mul, map_mul, eval_C, eval_X]; ring

/-- Directional lowering of `pairConsecDefect r Flo Fup = 0` along any `ey : Fin 26 → K`. -/
theorem pairConsecDefect_dirDeriv_of_zero {K : Type*} [Field K] [Infinite K]
    {r : Fin 4 → K} {Flo Fup : MvPolynomial (Vertex 4) K}
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0)
    (ey : Fin 26 → K) (e : Fin 26 → K) (face : Fin 4) :
    let x := linSolTorus r e
    let y := linSolTorus r ey
    eval (faceEval x face.castSucc true) (dirDeriv (faceEval y face.castSucc true) Fup) -
    eval (faceEval x face.succ true) (dirDeriv (faceEval y face.succ true) Fup) +
    r face * (eval (faceEval x face.castSucc false) (dirDeriv (faceEval y face.castSucc false) Flo) -
              eval (faceEval x face.succ false) (dirDeriv (faceEval y face.succ false) Flo)) = 0 := by
  classical
  intro x y
  let sh (i : Fin 5) (side : Bool) (F : MvPolynomial (Vertex 4) K) : Polynomial K :=
    eval₂ Polynomial.C (fun v ↦ Polynomial.C (faceEval x i side v) +
      Polynomial.C (faceEval y i side v) * Polynomial.X) F
  let poly : Polynomial K :=
    sh face.castSucc true Fup - sh face.succ true Fup +
      Polynomial.C (r face) * (sh face.castSucc false Flo - sh face.succ false Flo)
  have hvanish : ∀ s : K, Polynomial.eval s poly = 0 := by
    intro s
    simp only [poly, sh, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, eval_poly_dirShift']
    have hf (i : Fin 5) (side : Bool) :
        (fun v ↦ faceEval x i side v + s * faceEval y i side v) =
          faceEval (linSolTorus r (fun a ↦ e a + s * ey a)) i side := by
      funext v; exact (linSolTorus_add_smul r e ey s (insertBit (vtxBit v) i side)).symm
    rw [hf face.castSucc true, hf face.succ true, hf face.castSucc false, hf face.succ false]
    exact hdef (fun a ↦ e a + s * ey a) face
  have hpoly0 : poly = 0 := by
    by_contra hne
    obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset poly.roots.toFinset
    exact hs (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hvanish s)))
  have hc1 : poly.coeff 1 = 0 := by rw [hpoly0, Polynomial.coeff_zero]
  simpa only [poly, sh, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    coeff_one_poly_dirShift'] using hc1

/-- Clean `LL`-face equality on `Flo` from `adjSol r j b`:
if `adjSol` vanishes on `U_k, U_{k+1}` and agrees on `L_k, L_{k+1}` with weight `w`, and `r k ≠ 0`,
then `dirDeriv w Flo` agrees on `L_k` and `L_{k+1}`! -/
theorem pair_dirDeriv_LL_faceEq {K : Type*} [Field K] [Infinite K]
    {r : Fin 4 → K} {Flo Fup : MvPolynomial (Vertex 4) K}
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0)
    (j : Fin 4) (b : Fin 3 → Bool) (k : Fin 4) (hrk : r k ≠ 0)
    (hu0 : ∀ v : Vertex 4, faceEval (adjSol r j b) k.castSucc true v = 0)
    (hu1 : ∀ v : Vertex 4, faceEval (adjSol r j b) k.succ true v = 0)
    (hl : faceEval (adjSol r j b) k.castSucc false = faceEval (adjSol r j b) k.succ false)
    (e : Fin 26 → K) :
    let w := faceEval (adjSol r j b) k.castSucc false
    eval (faceEval (linSolTorus r e) k.castSucc false) (dirDeriv w Flo) =
      eval (faceEval (linSolTorus r e) k.succ false) (dirDeriv w Flo) := by
  intro w
  have h0 := pairConsecDefect_dirDeriv_of_zero hdef (fun a ↦ adjSol r j b (initBit a)) e k
  dsimp only at h0
  rw [← adjSol_eq_linSolTorus r j b] at h0
  have hdu0 : dirDeriv (faceEval (adjSol r j b) k.castSucc true) Fup = 0 := by
    unfold dirDeriv; exact Finset.sum_eq_zero fun v _ ↦ by rw [hu0 v, map_zero, zero_mul]
  have hdu1 : dirDeriv (faceEval (adjSol r j b) k.succ true) Fup = 0 := by
    unfold dirDeriv; exact Finset.sum_eq_zero fun v _ ↦ by rw [hu1 v, map_zero, zero_mul]
  rw [hdu0, hdu1, map_zero, map_zero, sub_self, zero_add, ← hl] at h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hrk)

/-- Clean cross-face `LU` identity on `(Flo, Fup)` from `adjSol r j b`:
if `adjSol` vanishes on `U_k` and `L_{k+1}`, then
`r k * (dirDeriv wL Flo)(L_k) = (dirDeriv wU Fup)(U_{k+1})`! -/
theorem pair_dirDeriv_LU_faceEq {K : Type*} [Field K] [Infinite K]
    {r : Fin 4 → K} {Flo Fup : MvPolynomial (Vertex 4) K}
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), pairConsecDefect r Flo Fup e face = 0)
    (j : Fin 4) (b : Fin 3 → Bool) (k : Fin 4)
    (hu0 : ∀ v : Vertex 4, faceEval (adjSol r j b) k.castSucc true v = 0)
    (hl1 : ∀ v : Vertex 4, faceEval (adjSol r j b) k.succ false v = 0)
    (e : Fin 26 → K) :
    let wL := faceEval (adjSol r j b) k.castSucc false
    let wU := faceEval (adjSol r j b) k.succ true
    r k * eval (faceEval (linSolTorus r e) k.castSucc false) (dirDeriv wL Flo) =
      eval (faceEval (linSolTorus r e) k.succ true) (dirDeriv wU Fup) := by
  intro wL wU
  have h0 := pairConsecDefect_dirDeriv_of_zero hdef (fun a ↦ adjSol r j b (initBit a)) e k
  dsimp only at h0
  rw [← adjSol_eq_linSolTorus r j b] at h0
  have hdu0 : dirDeriv (faceEval (adjSol r j b) k.castSucc true) Fup = 0 := by
    unfold dirDeriv; exact Finset.sum_eq_zero fun v _ ↦ by rw [hu0 v, map_zero, zero_mul]
  have hdl1 : dirDeriv (faceEval (adjSol r j b) k.succ false) Flo = 0 := by
    unfold dirDeriv; exact Finset.sum_eq_zero fun v _ ↦ by rw [hl1 v, map_zero, zero_mul]
  rw [hdu0, hdl1, map_zero, map_zero, zero_sub, sub_zero] at h0
  linear_combination h0

end PairDirDeriv

/-! ## Explicit 7D fiber in `ker(L_r) ∩ {U_{k+1} = 0}` and Cross-Face Condition 1 & 2! -/

section CrossFaceCond12

/-- Insert bit `b` at coordinate `k : Fin 4` into a 3-cube bitmask `u : Fin 8` (O(1) bitwise!). -/
def ins3to4 (u : Fin 8) (k : Fin 4) (b : Bool) : Fin 16 :=
  let low := u.val &&& ((1 <<< k.val) - 1)
  let high := (u.val >>> k.val) <<< (k.val + 1)
  let bit := if b then 1 <<< k.val else 0
  ⟨(low ||| bit ||| high) % 16, Nat.mod_lt _ (by decide)⟩

/-- Convert a 3-cube vertex `u : Fin 8` and `(wk, wk1)` into a 5-cube bitmask `Fin 32`
at coordinates `(k.castSucc, k.succ)` (O(1) bitwise!). -/
def wIdx5 (k : Fin 4) (u : Fin 8) (wk wk1 : Bool) : Fin 32 :=
  insertBitFast (ins3to4 u k wk) k.succ wk1

/-- The 3 coordinates of `Fin 5` outside `{k.castSucc, k.succ}` (matching `otherCoords k`). -/
def _p_GlobalO1Branch1_PairJetBridge_fiberOther (k : Fin 4) (m : Fin 3) : Fin 5 := otherCoords k m

/-- Find the unique 4-cube vertex `v` whose insertion into `(i, _)` equals `w` (O(1) bitwise!). -/
def _p_GlobalO1Branch1_PairJetBridge_unins5 (w : Fin 32) (i : Fin 5) : Fin 16 :=
  let low := w.val &&& ((1 <<< i.val) - 1)
  let high := (w.val >>> (i.val + 1)) <<< i.val
  ⟨(low ||| high) % 16, Nat.mod_lt _ (by decide)⟩

/-- Explicit `C`-values (on `{w_k = 1, w_{k+1} = 0}`) of the 7D fiber `fiberSol k r a`:
only `u ∈ {0, 1, 2, 4}` are nonzero! -/
noncomputable def fiberC {K : Type*} [Field K] (k : Fin 4) (r : Fin 4 → K) (a : Fin 8 → K)
    (u : Fin 8) : K :=
  let c1 : K :=
    -(segreGrad r (_p_GlobalO1Branch1_PairJetBridge_unins5 (wIdx5 k 1 true false) (_p_GlobalO1Branch1_PairJetBridge_fiberOther k 0)))⁻¹ *
      (segreGrad r (_p_GlobalO1Branch1_PairJetBridge_unins5 (wIdx5 k 1 false false) (_p_GlobalO1Branch1_PairJetBridge_fiberOther k 0)) * a 1 +
       segreGrad r (_p_GlobalO1Branch1_PairJetBridge_unins5 (wIdx5 k 3 false false) (_p_GlobalO1Branch1_PairJetBridge_fiberOther k 0)) * a 3 +
       segreGrad r (_p_GlobalO1Branch1_PairJetBridge_unins5 (wIdx5 k 5 false false) (_p_GlobalO1Branch1_PairJetBridge_fiberOther k 0)) * a 5 +
       segreGrad r (_p_GlobalO1Branch1_PairJetBridge_unins5 (wIdx5 k 7 false false) (_p_GlobalO1Branch1_PairJetBridge_fiberOther k 0)) * a 7)
  let c2 : K :=
    -(segreGrad r (_p_GlobalO1Branch1_PairJetBridge_unins5 (wIdx5 k 2 true false) (_p_GlobalO1Branch1_PairJetBridge_fiberOther k 1)))⁻¹ *
      (segreGrad r (_p_GlobalO1Branch1_PairJetBridge_unins5 (wIdx5 k 2 false false) (_p_GlobalO1Branch1_PairJetBridge_fiberOther k 1)) * a 2 +
       segreGrad r (_p_GlobalO1Branch1_PairJetBridge_unins5 (wIdx5 k 3 false false) (_p_GlobalO1Branch1_PairJetBridge_fiberOther k 1)) * a 3 +
       segreGrad r (_p_GlobalO1Branch1_PairJetBridge_unins5 (wIdx5 k 6 false false) (_p_GlobalO1Branch1_PairJetBridge_fiberOther k 1)) * a 6 +
       segreGrad r (_p_GlobalO1Branch1_PairJetBridge_unins5 (wIdx5 k 7 false false) (_p_GlobalO1Branch1_PairJetBridge_fiberOther k 1)) * a 7)
  let c4 : K :=
    -(segreGrad r (_p_GlobalO1Branch1_PairJetBridge_unins5 (wIdx5 k 4 true false) (_p_GlobalO1Branch1_PairJetBridge_fiberOther k 2)))⁻¹ *
      (segreGrad r (_p_GlobalO1Branch1_PairJetBridge_unins5 (wIdx5 k 4 false false) (_p_GlobalO1Branch1_PairJetBridge_fiberOther k 2)) * a 4 +
       segreGrad r (_p_GlobalO1Branch1_PairJetBridge_unins5 (wIdx5 k 5 false false) (_p_GlobalO1Branch1_PairJetBridge_fiberOther k 2)) * a 5 +
       segreGrad r (_p_GlobalO1Branch1_PairJetBridge_unins5 (wIdx5 k 6 false false) (_p_GlobalO1Branch1_PairJetBridge_fiberOther k 2)) * a 6 +
       segreGrad r (_p_GlobalO1Branch1_PairJetBridge_unins5 (wIdx5 k 7 false false) (_p_GlobalO1Branch1_PairJetBridge_fiberOther k 2)) * a 7)
  if u = 1 then c1
  else if u = 2 then c2
  else if u = 4 then c4
  else if u = 0 then
    -(segreGrad r (ins3to4 0 k false))⁻¹ *
      (segreGrad r (ins3to4 1 k false) * c1 +
       segreGrad r (ins3to4 2 k false) * c2 +
       segreGrad r (ins3to4 4 k false) * c4)
  else 0

/-- Extract the 3-cube index `u : Fin 8` from a 5-cube vertex `w` by dropping coordinates
`k.castSucc` and `k.succ` (O(1) bitwise!). -/
def proj3 (k : Fin 4) (w : Fin 32) : Fin 8 :=
  ⟨(if (w.val >>> (otherCoords k 0).val) % 2 == 1 then 1 else 0) +
   (if (w.val >>> (otherCoords k 1).val) % 2 == 1 then 2 else 0) +
   (if (w.val >>> (otherCoords k 2).val) % 2 == 1 then 4 else 0), by
     split_ifs <;> omega⟩

/-- Explicit 5-cube linear solution `fiberSol k r a` supported ONLY on `L_{k+1}` (`U_{k+1} = 0`)
and equal to `a` on `A = {w_k = 0, w_{k+1} = 0}`! -/
noncomputable def fiberSol {K : Type*} [Field K] (k : Fin 4) (r : Fin 4 → K) (a : Fin 8 → K)
    (w : Fin 32) : K :=
  if (w.val >>> k.succ.val) % 2 == 1 then 0
  else if (w.val >>> k.castSucc.val) % 2 == 0 then a (proj3 k w)
  else fiberC k r a (proj3 k w)

private theorem vtx5_eq_bit (w : Fin 32) (i : Fin 5) :
    vtx5 w i = ((w.val >>> i.val) % 2 == 1) := by
  revert w i; decide +kernel

/-- `fiberSol k r a` vanishes identically on `U_{k+1}`! -/
theorem fiberSol_U_succ {K : Type*} [Field K] (k : Fin 4) (r : Fin 4 → K) (a : Fin 8 → K)
    (v : Vertex 4) :
    faceEval (fiberSol k r a) k.succ true v = 0 := by
  unfold faceEval fiberSol
  have h1 : (((insertBit (vtxBit v) k.succ true).val >>> k.succ.val) % 2 == 1) = true := by
    rw [← vtx5_eq_bit, vtx_insertBit_eq']; simp
  rw [h1]; rfl

/-- Restriction of `fiberSol k r a` to `L_k`: equals `a u` on `v = ins3to4 u k false`, and `0`
on all `v` with `v k = true`! -/
theorem fiberSol_L_k {K : Type*} [Field K] (k : Fin 4) (r : Fin 4 → K) (a : Fin 8 → K)
    (v : Vertex 4) :
    faceEval (fiberSol k r a) k.castSucc false v =
      if v k = true then 0 else a (proj3 k (insertBit (vtxBit v) k.castSucc false)) := by
  unfold faceEval fiberSol
  have hsucc : (((insertBit (vtxBit v) k.castSucc false).val >>> k.succ.val) % 2 == 1) = v k := by
    rw [← vtx5_eq_bit, vtx_insertBit_eq', vtx_vtxBit]
    have : k.succ = k.castSucc.succAbove k := by simp [Fin.succAbove]
    rw [this, Fin.insertNth_apply_succAbove]
  have hcast : (((insertBit (vtxBit v) k.castSucc false).val >>> k.castSucc.val) % 2 == 0) = true := by
    have h1 : (((insertBit (vtxBit v) k.castSucc false).val >>> k.castSucc.val) % 2 == 1) = false := by
      rw [← vtx5_eq_bit, vtx_insertBit_eq']; simp
    revert h1
    generalize ((insertBit (vtxBit v) k.castSucc false).val >>> k.castSucc.val) = n
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1'
    · intro _; simp [h0]
    · intro h1; simp [h1'] at h1
  rw [hsucc, hcast]
  by_cases hv : v k = true <;> simp [hv]

/-- On `L_k`, `proj3 k (insertBit (ins3to4 u k false) k.castSucc false) = u`! -/
theorem proj3_L_k_ins3to4 (k : Fin 4) (u : Fin 8) :
    proj3 k (insertBit (ins3to4 u k false) k.castSucc false) = u := by
  rw [← insertBitFast_eq]; revert k u; decide +kernel

/-- Every `v : Vertex 4` with `v k = false` equals `vtx (ins3to4 u k false)` for `u = proj3 k (...)`! -/
theorem vtx_ins3to4_proj3 (k : Fin 4) (v : Vertex 4) (hvk : v k = false) :
    vtx (ins3to4 (proj3 k (insertBit (vtxBit v) k.castSucc false)) k false) = v := by
  have hall : ∀ (k' : Fin 4) (x : Fin 16), vtx x k' = false →
      ins3to4 (proj3 k' (insertBitFast x k'.castSucc false)) k' false = x := by decide +kernel
  have hx := hall k (vtxBit v) (by rwa [vtx_vtxBit])
  rw [insertBitFast_eq] at hx
  rw [hx, vtx_vtxBit]

private theorem pSegreGrad_ne_zero {K : Type*} [Field K] {r : Fin 4 → K}
    (hr : ∀ i : Fin 4, r i ≠ 0) (v : Fin 16) : segreGrad r v ≠ 0 := by
  unfold segreGrad
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ by split_ifs; exact one_ne_zero; exact hr i

private theorem sum_fin16 {K : Type*} [AddCommMonoid K] (f : Fin 16 → K) :
    ∑ v : Fin 16, f v =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 +
      f 8 + f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 := by
  have h : (Finset.univ : Finset (Fin 16)) =
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15} := by decide +kernel
  rw [h]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    Fin.reduceEq, or_self, not_false_eq_true, add_assoc]

private def segreGradExpr {K : Type*} [CommRing K] (r : Fin 4 → K) (v : Fin 16) : K :=
  match v.val with
  | 0 => r 0 * r 1 * r 2 * r 3
  | 1 => r 1 * r 2 * r 3
  | 2 => r 0 * r 2 * r 3
  | 3 => r 2 * r 3
  | 4 => r 0 * r 1 * r 3
  | 5 => r 1 * r 3
  | 6 => r 0 * r 3
  | 7 => r 3
  | 8 => r 0 * r 1 * r 2
  | 9 => r 1 * r 2
  | 10 => r 0 * r 2
  | 11 => r 2
  | 12 => r 0 * r 1
  | 13 => r 1
  | 14 => r 0
  | _ => 1

private theorem segreGrad_eq_expr {K : Type*} [CommRing K] (r : Fin 4 → K) (v : Fin 16) :
    segreGrad r v = segreGradExpr r v := by
  fin_cases v <;>
    (simp only [segreGrad, segreGradExpr, Fin.prod_univ_four, vtx, OppositeVertex4.vertex];
     simp [Nat.testBit])

private theorem fiberC_other_zero {K : Type*} [Field K] (k : Fin 4) (r : Fin 4 → K)
    (a : Fin 8 → K) :
    fiberC k r a 3 = 0 ∧ fiberC k r a 5 = 0 ∧ fiberC k r a 6 = 0 ∧ fiberC k r a 7 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [fiberC]

private theorem fiberC_lin_eqs {K : Type*} [Field K] {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    (k : Fin 4) (a : Fin 8 → K) :
    (segreGradExpr r (ins3to4 0 k false) * fiberC k r a 0 +
      segreGradExpr r (ins3to4 1 k false) * fiberC k r a 1 +
      segreGradExpr r (ins3to4 2 k false) * fiberC k r a 2 +
      segreGradExpr r (ins3to4 4 k false) * fiberC k r a 4 = 0) ∧
    (segreGradExpr r (_p_GlobalO1Branch1_PairJetBridge_unins5 (wIdx5 k 1 true false) (_p_GlobalO1Branch1_PairJetBridge_fiberOther k 0)) * fiberC k r a 1 +
      segreGradExpr r (_p_GlobalO1Branch1_PairJetBridge_unins5 (wIdx5 k 1 false false) (_p_GlobalO1Branch1_PairJetBridge_fiberOther k 0)) * a 1 +
      segreGradExpr r (_p_GlobalO1Branch1_PairJetBridge_unins5 (wIdx5 k 3 false false) (_p_GlobalO1Branch1_PairJetBridge_fiberOther k 0)) * a 3 +
      segreGradExpr r (_p_GlobalO1Branch1_PairJetBridge_unins5 (wIdx5 k 5 false false) (_p_GlobalO1Branch1_PairJetBridge_fiberOther k 0)) * a 5 +
      segreGradExpr r (_p_GlobalO1Branch1_PairJetBridge_unins5 (wIdx5 k 7 false false) (_p_GlobalO1Branch1_PairJetBridge_fiberOther k 0)) * a 7 = 0) ∧
    (segreGradExpr r (_p_GlobalO1Branch1_PairJetBridge_unins5 (wIdx5 k 2 true false) (_p_GlobalO1Branch1_PairJetBridge_fiberOther k 1)) * fiberC k r a 2 +
      segreGradExpr r (_p_GlobalO1Branch1_PairJetBridge_unins5 (wIdx5 k 2 false false) (_p_GlobalO1Branch1_PairJetBridge_fiberOther k 1)) * a 2 +
      segreGradExpr r (_p_GlobalO1Branch1_PairJetBridge_unins5 (wIdx5 k 3 false false) (_p_GlobalO1Branch1_PairJetBridge_fiberOther k 1)) * a 3 +
      segreGradExpr r (_p_GlobalO1Branch1_PairJetBridge_unins5 (wIdx5 k 6 false false) (_p_GlobalO1Branch1_PairJetBridge_fiberOther k 1)) * a 6 +
      segreGradExpr r (_p_GlobalO1Branch1_PairJetBridge_unins5 (wIdx5 k 7 false false) (_p_GlobalO1Branch1_PairJetBridge_fiberOther k 1)) * a 7 = 0) ∧
    (segreGradExpr r (_p_GlobalO1Branch1_PairJetBridge_unins5 (wIdx5 k 4 true false) (_p_GlobalO1Branch1_PairJetBridge_fiberOther k 2)) * fiberC k r a 4 +
      segreGradExpr r (_p_GlobalO1Branch1_PairJetBridge_unins5 (wIdx5 k 4 false false) (_p_GlobalO1Branch1_PairJetBridge_fiberOther k 2)) * a 4 +
      segreGradExpr r (_p_GlobalO1Branch1_PairJetBridge_unins5 (wIdx5 k 5 false false) (_p_GlobalO1Branch1_PairJetBridge_fiberOther k 2)) * a 5 +
      segreGradExpr r (_p_GlobalO1Branch1_PairJetBridge_unins5 (wIdx5 k 6 false false) (_p_GlobalO1Branch1_PairJetBridge_fiberOther k 2)) * a 6 +
      segreGradExpr r (_p_GlobalO1Branch1_PairJetBridge_unins5 (wIdx5 k 7 false false) (_p_GlobalO1Branch1_PairJetBridge_fiberOther k 2)) * a 7 = 0) := by
  have hne : ∀ v : Fin 16, segreGrad r v ≠ 0 := pSegreGrad_ne_zero hr
  simp only [← segreGrad_eq_expr]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [fiberC, show (0 : Fin 8) ≠ 1 by decide, show (0 : Fin 8) ≠ 2 by decide,
      show (0 : Fin 8) ≠ 4 by decide, show (1 : Fin 8) ≠ 2 by decide,
      show (1 : Fin 8) ≠ 4 by decide, show (2 : Fin 8) ≠ 1 by decide,
      show (2 : Fin 8) ≠ 4 by decide, show (4 : Fin 8) ≠ 1 by decide,
      show (4 : Fin 8) ≠ 2 by decide, ↓reduceIte]
    rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ (hne _)]; ring
  · simp only [fiberC, ↓reduceIte]
    rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ (hne _)]; ring
  · simp only [fiberC, show (2 : Fin 8) ≠ 1 by decide, ↓reduceIte]
    rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ (hne _)]; ring
  · simp only [fiberC, show (4 : Fin 8) ≠ 1 by decide, show (4 : Fin 8) ≠ 2 by decide, ↓reduceIte]
    rw [neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ (hne _)]; ring

private theorem fiberSol_face_k0 {K : Type*} [Field K] {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    (a : Fin 8 → K)
    (hsum : ∑ u : Fin 8, segreGrad r (ins3to4 u 0 false) * a u = 0)
    (i : Fin 5) (b : Bool) :
    ∑ v : Fin 16, segreGrad r v * fiberSol 0 r a (insertBit v i b) = 0 := by
  have hr0 := hr 0; have hr1 := hr 1; have hr2 := hr 2; have hr3 := hr 3
  have hsum' :
      segreGradExpr r (ins3to4 0 0 false) * a 0 + segreGradExpr r (ins3to4 1 0 false) * a 1 +
      segreGradExpr r (ins3to4 2 0 false) * a 2 + segreGradExpr r (ins3to4 3 0 false) * a 3 +
      segreGradExpr r (ins3to4 4 0 false) * a 4 + segreGradExpr r (ins3to4 5 0 false) * a 5 +
      segreGradExpr r (ins3to4 6 0 false) * a 6 + segreGradExpr r (ins3to4 7 0 false) * a 7 = 0 := by
    simpa [Fin.sum_univ_eight, add_assoc, segreGrad_eq_expr] using hsum
  obtain ⟨hc0, hc1, hc2, hc4⟩ := fiberC_lin_eqs hr 0 a
  obtain ⟨hz3, hz5, hz6, hz7⟩ := fiberC_other_zero 0 r a
  dsimp only [segreGradExpr, ins3to4, wIdx5, _p_GlobalO1Branch1_PairJetBridge_unins5,
    _p_GlobalO1Branch1_PairJetBridge_fiberOther, otherCoords, insertBitFast] at hsum' hc0 hc1 hc2 hc4
  norm_num at hsum' hc0 hc1 hc2 hc4
  have hgoal :
      ∑ v : Fin 16, segreGradExpr r v * fiberSol 0 r a (insertBitFast v i b) = 0 := by
    rw [sum_fin16]
    fin_cases i <;> cases b <;>
      (dsimp only [segreGradExpr, fiberSol, insertBitFast, proj3, otherCoords]; norm_num;
       try simp only [
         show ∀ h, (⟨0, h⟩ : Fin 8) = 0 from fun _ ↦ rfl,
         show ∀ h, (⟨1, h⟩ : Fin 8) = 1 from fun _ ↦ rfl,
         show ∀ h, (⟨2, h⟩ : Fin 8) = 2 from fun _ ↦ rfl,
         show ∀ h, (⟨3, h⟩ : Fin 8) = 3 from fun _ ↦ rfl,
         show ∀ h, (⟨4, h⟩ : Fin 8) = 4 from fun _ ↦ rfl,
         show ∀ h, (⟨5, h⟩ : Fin 8) = 5 from fun _ ↦ rfl,
         show ∀ h, (⟨6, h⟩ : Fin 8) = 6 from fun _ ↦ rfl,
         show ∀ h, (⟨7, h⟩ : Fin 8) = 7 from fun _ ↦ rfl,
         hz3, hz5, hz6, hz7, mul_zero, add_zero, zero_add])
    · linear_combination hsum'
    · linear_combination hc0
    · exact mul_left_cancel₀ hr0 (by linear_combination r 0 * hsum' + hc0)
    · exact mul_left_cancel₀ (mul_ne_zero hr0 hr1)
        (by linear_combination (r 0 * r 1) * hsum' + r 1 * hc0 - r 0 * hc1)
    · linear_combination hc1
    · exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hr0 hr1) hr2)
        (by linear_combination (r 0 * r 1 * r 2) * hsum' + (r 1 * r 2) * hc0 +
          (r 0 * (r 1 - r 2)) * hc1 - (r 0 * r 1) * hc2)
    · linear_combination hc2
    · exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hr0 hr1) hr2) hr3)
        (by linear_combination (r 0 * r 1 * r 2 * r 3) * hsum' + (r 1 * r 2 * r 3) * hc0 +
          (r 0 * r 3 * (r 1 - r 2)) * hc1 + (r 0 * r 1 * (r 2 - r 3)) * hc2 -
          (r 0 * r 1 * r 2) * hc4)
    · linear_combination hc4
  simpa only [segreGrad_eq_expr, insertBitFast_eq] using hgoal

private theorem fiberSol_face_k1 {K : Type*} [Field K] {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    (a : Fin 8 → K)
    (hsum : ∑ u : Fin 8, segreGrad r (ins3to4 u 1 false) * a u = 0)
    (i : Fin 5) (b : Bool) :
    ∑ v : Fin 16, segreGrad r v * fiberSol 1 r a (insertBit v i b) = 0 := by
  have hr0 := hr 0; have hr1 := hr 1; have hr2 := hr 2; have hr3 := hr 3
  have hsum' :
      segreGradExpr r (ins3to4 0 1 false) * a 0 + segreGradExpr r (ins3to4 1 1 false) * a 1 +
      segreGradExpr r (ins3to4 2 1 false) * a 2 + segreGradExpr r (ins3to4 3 1 false) * a 3 +
      segreGradExpr r (ins3to4 4 1 false) * a 4 + segreGradExpr r (ins3to4 5 1 false) * a 5 +
      segreGradExpr r (ins3to4 6 1 false) * a 6 + segreGradExpr r (ins3to4 7 1 false) * a 7 = 0 := by
    simpa [Fin.sum_univ_eight, add_assoc, segreGrad_eq_expr] using hsum
  obtain ⟨hc0, hc1, hc2, hc4⟩ := fiberC_lin_eqs hr 1 a
  obtain ⟨hz3, hz5, hz6, hz7⟩ := fiberC_other_zero 1 r a
  dsimp only [segreGradExpr, ins3to4, wIdx5, _p_GlobalO1Branch1_PairJetBridge_unins5,
    _p_GlobalO1Branch1_PairJetBridge_fiberOther, otherCoords, insertBitFast] at hsum' hc0 hc1 hc2 hc4
  norm_num at hsum' hc0 hc1 hc2 hc4
  have hgoal :
      ∑ v : Fin 16, segreGradExpr r v * fiberSol 1 r a (insertBitFast v i b) = 0 := by
    rw [sum_fin16]
    fin_cases i <;> cases b <;>
      (dsimp only [segreGradExpr, fiberSol, insertBitFast, proj3, otherCoords]; norm_num;
       try simp only [
         show ∀ h, (⟨0, h⟩ : Fin 8) = 0 from fun _ ↦ rfl,
         show ∀ h, (⟨1, h⟩ : Fin 8) = 1 from fun _ ↦ rfl,
         show ∀ h, (⟨2, h⟩ : Fin 8) = 2 from fun _ ↦ rfl,
         show ∀ h, (⟨3, h⟩ : Fin 8) = 3 from fun _ ↦ rfl,
         show ∀ h, (⟨4, h⟩ : Fin 8) = 4 from fun _ ↦ rfl,
         show ∀ h, (⟨5, h⟩ : Fin 8) = 5 from fun _ ↦ rfl,
         show ∀ h, (⟨6, h⟩ : Fin 8) = 6 from fun _ ↦ rfl,
         show ∀ h, (⟨7, h⟩ : Fin 8) = 7 from fun _ ↦ rfl,
         hz3, hz5, hz6, hz7, mul_zero, add_zero, zero_add])
    · exact mul_left_cancel₀ hr0 (by linear_combination r 0 * hsum' + hc0 - hc1)
    · linear_combination hc1
    · linear_combination hsum'
    · linear_combination hc0
    · exact mul_left_cancel₀ hr1 (by linear_combination r 1 * hsum' + hc0)
    · exact mul_left_cancel₀ (mul_ne_zero hr1 hr2)
        (by linear_combination (r 1 * r 2) * hsum' + r 2 * hc0 - r 1 * hc2)
    · linear_combination hc2
    · exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hr1 hr2) hr3)
        (by linear_combination (r 1 * r 2 * r 3) * hsum' + (r 2 * r 3) * hc0 +
          (r 1 * (r 2 - r 3)) * hc2 - (r 1 * r 2) * hc4)
    · linear_combination hc4
  simpa only [segreGrad_eq_expr, insertBitFast_eq] using hgoal

private theorem fiberSol_face_k2 {K : Type*} [Field K] {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    (a : Fin 8 → K)
    (hsum : ∑ u : Fin 8, segreGrad r (ins3to4 u 2 false) * a u = 0)
    (i : Fin 5) (b : Bool) :
    ∑ v : Fin 16, segreGrad r v * fiberSol 2 r a (insertBit v i b) = 0 := by
  have hr0 := hr 0; have hr1 := hr 1; have hr2 := hr 2; have hr3 := hr 3
  have hsum' :
      segreGradExpr r (ins3to4 0 2 false) * a 0 + segreGradExpr r (ins3to4 1 2 false) * a 1 +
      segreGradExpr r (ins3to4 2 2 false) * a 2 + segreGradExpr r (ins3to4 3 2 false) * a 3 +
      segreGradExpr r (ins3to4 4 2 false) * a 4 + segreGradExpr r (ins3to4 5 2 false) * a 5 +
      segreGradExpr r (ins3to4 6 2 false) * a 6 + segreGradExpr r (ins3to4 7 2 false) * a 7 = 0 := by
    simpa [Fin.sum_univ_eight, add_assoc, segreGrad_eq_expr] using hsum
  obtain ⟨hc0, hc1, hc2, hc4⟩ := fiberC_lin_eqs hr 2 a
  obtain ⟨hz3, hz5, hz6, hz7⟩ := fiberC_other_zero 2 r a
  dsimp only [segreGradExpr, ins3to4, wIdx5, _p_GlobalO1Branch1_PairJetBridge_unins5,
    _p_GlobalO1Branch1_PairJetBridge_fiberOther, otherCoords, insertBitFast] at hsum' hc0 hc1 hc2 hc4
  norm_num at hsum' hc0 hc1 hc2 hc4
  have hgoal :
      ∑ v : Fin 16, segreGradExpr r v * fiberSol 2 r a (insertBitFast v i b) = 0 := by
    rw [sum_fin16]
    fin_cases i <;> cases b <;>
      (dsimp only [segreGradExpr, fiberSol, insertBitFast, proj3, otherCoords]; norm_num;
       try simp only [
         show ∀ h, (⟨0, h⟩ : Fin 8) = 0 from fun _ ↦ rfl,
         show ∀ h, (⟨1, h⟩ : Fin 8) = 1 from fun _ ↦ rfl,
         show ∀ h, (⟨2, h⟩ : Fin 8) = 2 from fun _ ↦ rfl,
         show ∀ h, (⟨3, h⟩ : Fin 8) = 3 from fun _ ↦ rfl,
         show ∀ h, (⟨4, h⟩ : Fin 8) = 4 from fun _ ↦ rfl,
         show ∀ h, (⟨5, h⟩ : Fin 8) = 5 from fun _ ↦ rfl,
         show ∀ h, (⟨6, h⟩ : Fin 8) = 6 from fun _ ↦ rfl,
         show ∀ h, (⟨7, h⟩ : Fin 8) = 7 from fun _ ↦ rfl,
         hz3, hz5, hz6, hz7, mul_zero, add_zero, zero_add])
    · exact mul_left_cancel₀ (mul_ne_zero hr0 hr1)
        (by linear_combination (r 0 * r 1) * hsum' + r 0 * hc0 - r 1 * hc1 + (r 1 - r 0) * hc2)
    · linear_combination hc1
    · exact mul_left_cancel₀ hr1 (by linear_combination r 1 * hsum' + hc0 - hc2)
    · linear_combination hc2
    · linear_combination hsum'
    · linear_combination hc0
    · exact mul_left_cancel₀ hr2 (by linear_combination r 2 * hsum' + hc0)
    · exact mul_left_cancel₀ (mul_ne_zero hr2 hr3)
        (by linear_combination (r 2 * r 3) * hsum' + r 3 * hc0 - r 2 * hc4)
    · linear_combination hc4
  simpa only [segreGrad_eq_expr, insertBitFast_eq] using hgoal

private theorem fiberSol_face_k3 {K : Type*} [Field K] {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    (a : Fin 8 → K)
    (hsum : ∑ u : Fin 8, segreGrad r (ins3to4 u 3 false) * a u = 0)
    (i : Fin 5) (b : Bool) :
    ∑ v : Fin 16, segreGrad r v * fiberSol 3 r a (insertBit v i b) = 0 := by
  have hr0 := hr 0; have hr1 := hr 1; have hr2 := hr 2; have hr3 := hr 3
  have hsum' :
      segreGradExpr r (ins3to4 0 3 false) * a 0 + segreGradExpr r (ins3to4 1 3 false) * a 1 +
      segreGradExpr r (ins3to4 2 3 false) * a 2 + segreGradExpr r (ins3to4 3 3 false) * a 3 +
      segreGradExpr r (ins3to4 4 3 false) * a 4 + segreGradExpr r (ins3to4 5 3 false) * a 5 +
      segreGradExpr r (ins3to4 6 3 false) * a 6 + segreGradExpr r (ins3to4 7 3 false) * a 7 = 0 := by
    simpa [Fin.sum_univ_eight, add_assoc, segreGrad_eq_expr] using hsum
  obtain ⟨hc0, hc1, hc2, hc4⟩ := fiberC_lin_eqs hr 3 a
  obtain ⟨hz3, hz5, hz6, hz7⟩ := fiberC_other_zero 3 r a
  dsimp only [segreGradExpr, ins3to4, wIdx5, _p_GlobalO1Branch1_PairJetBridge_unins5,
    _p_GlobalO1Branch1_PairJetBridge_fiberOther, otherCoords, insertBitFast] at hsum' hc0 hc1 hc2 hc4
  norm_num at hsum' hc0 hc1 hc2 hc4
  have hgoal :
      ∑ v : Fin 16, segreGradExpr r v * fiberSol 3 r a (insertBitFast v i b) = 0 := by
    rw [sum_fin16]
    fin_cases i <;> cases b <;>
      (dsimp only [segreGradExpr, fiberSol, insertBitFast, proj3, otherCoords]; norm_num;
       try simp only [
         show ∀ h, (⟨0, h⟩ : Fin 8) = 0 from fun _ ↦ rfl,
         show ∀ h, (⟨1, h⟩ : Fin 8) = 1 from fun _ ↦ rfl,
         show ∀ h, (⟨2, h⟩ : Fin 8) = 2 from fun _ ↦ rfl,
         show ∀ h, (⟨3, h⟩ : Fin 8) = 3 from fun _ ↦ rfl,
         show ∀ h, (⟨4, h⟩ : Fin 8) = 4 from fun _ ↦ rfl,
         show ∀ h, (⟨5, h⟩ : Fin 8) = 5 from fun _ ↦ rfl,
         show ∀ h, (⟨6, h⟩ : Fin 8) = 6 from fun _ ↦ rfl,
         show ∀ h, (⟨7, h⟩ : Fin 8) = 7 from fun _ ↦ rfl,
         hz3, hz5, hz6, hz7, mul_zero, add_zero, zero_add])
    · exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hr0 hr1) hr2)
        (by linear_combination (r 0 * r 1 * r 2) * hsum' + (r 0 * r 1) * hc0 - (r 1 * r 2) * hc1 +
          (r 2 * (r 1 - r 0)) * hc2 + (r 0 * (r 2 - r 1)) * hc4)
    · linear_combination hc1
    · exact mul_left_cancel₀ (mul_ne_zero hr1 hr2)
        (by linear_combination (r 1 * r 2) * hsum' + r 1 * hc0 - r 2 * hc2 + (r 2 - r 1) * hc4)
    · linear_combination hc2
    · exact mul_left_cancel₀ hr2 (by linear_combination r 2 * hsum' + hc0 - hc4)
    · linear_combination hc4
    · linear_combination hsum'
    · linear_combination hc0
    · exact mul_left_cancel₀ hr3 (by linear_combination r 3 * hsum' + hc0)
  simpa only [segreGrad_eq_expr, insertBitFast_eq] using hgoal

private theorem fiberSol_face_case {K : Type*} [Field K] {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    (k : Fin 4) (a : Fin 8 → K)
    (hsum : ∑ u : Fin 8, segreGrad r (ins3to4 u k false) * a u = 0)
    (i : Fin 5) (b : Bool) :
    ∑ v : Fin 16, segreGrad r v * fiberSol k r a (insertBit v i b) = 0 := by
  fin_cases k
  · exact fiberSol_face_k0 hr a hsum i b
  · exact fiberSol_face_k1 hr a hsum i b
  · exact fiberSol_face_k2 hr a hsum i b
  · exact fiberSol_face_k3 hr a hsum i b

/-- Helper: for every `k : Fin 4` and every `a : Fin 8 → K` with `∑ u, segreGrad r (ins3to4 u k false) * a u = 0`,
`fiberSol k r a` satisfies ALL 10 linear face equations of `ker(L_r)`! -/
theorem fiberSol_face {K : Type*} [Field K] {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    (k : Fin 4) (a : Fin 8 → K)
    (hsum : ∑ u : Fin 8, segreGrad r (ins3to4 u k false) * a u = 0)
    (i : Fin 5) (b : Bool) :
    ∑ v : Fin 16, segreGrad r v * fiberSol k r a (insertBit v i b) = 0 :=
  fiberSol_face_case hr k a hsum i b

theorem fiberSol_eq_linSolTorus {K : Type*} [Field K] {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    (k : Fin 4) (a : Fin 8 → K)
    (hsum : ∑ u : Fin 8, segreGrad r (ins3to4 u k false) * a u = 0) :
    fiberSol k r a = linSolTorus r (fun idx ↦ fiberSol k r a (initBit idx)) :=
  linSolTorus_unique (fun j ↦ fiberSol_face hr k a hsum j false) (fiberSol_face hr k a hsum 0 true)

/-- **Master Cross-Face Invariance Lemma:**
If `∀ e, r k * Glo(L_k(e)) = Gup(U_{k+1}(e))` and `∀ i, r i ≠ 0`, then for ANY `y : Vertex 4 → K`
with `∑ v, g_v y_v = 0` and ANY `a : Fin 8 → K` with `∑ u, g_{ins(u,k,0)} a_u = 0`,
shifting `y` on `{v k = false}` by `a` leaves `eval y Glo` UNCHANGED! -/
theorem eval_cross_LU_fiber_invariant {K : Type*} [Field K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {Glo Gup : MvPolynomial (Vertex 4) K} {k : Fin 4}
    (hpair : ∀ e : Fin 26 → K,
      r k * eval (faceEval (linSolTorus r e) k.castSucc false) Glo =
        eval (faceEval (linSolTorus r e) k.succ true) Gup)
    (y : Vertex 4 → K) (hy : ∑ v : Vertex 4, segreGrad r (vtxBit v) * y v = 0)
    (a : Fin 8 → K) (ha : ∑ u : Fin 8, segreGrad r (ins3to4 u k false) * a u = 0) :
    eval (fun v : Vertex 4 ↦ y v + if v k = true then 0 else a (proj3 k (insertBit (vtxBit v) k.castSucc false))) Glo =
      eval y Glo := by
  -- Step 1: realize `y` as `faceEval (linSolTorus r e0) k.castSucc false`!
  let e0 : Fin 26 → K := fun idx ↦
    if vtx5 (initBit idx) k.castSucc = false then
      y (fun j : Fin 4 ↦ vtx5 (initBit idx) (k.castSucc.succAbove j))
    else 0
  have he0_face : faceEval (linSolTorus r e0) k.castSucc false = y := by
    have hne15 : ∀ v : Vertex 4, v ≠ top4V → faceEval (linSolTorus r e0) k.castSucc false v = y v := by
      intro v hv
      have hv15 : vtxBit v ≠ 15 := fun h ↦ hv (by rw [← vtx_vtxBit v, h, vtx_top])
      obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp (lower_of_ne_top' k.castSucc (vtxBit v) hv15)
      have hbit := (initIdxOpt_some_iff _ _).mp hidx
      unfold faceEval
      rw [← hbit, linSolTorus_init]
      dsimp only [e0]
      rw [hbit, vtx_insertBit_eq', Fin.insertNth_apply_same]
      simp only [ite_true]
      congr 1; funext j; simp [vtx_vtxBit]
    funext v
    by_cases hv : v = top4V
    · subst hv
      have hlin := linSolTorus_lower_face r e0 k.castSucc
      have heqv := Fintype.sum_equiv vtxEquiv
        (fun u : Fin 16 ↦ segreGrad r u * linSolTorus r e0 (insertBit u k.castSucc false))
        (fun u : Vertex 4 ↦ segreGrad r (vtxBit u) * faceEval (linSolTorus r e0) k.castSucc false u)
        (fun u ↦ by simp only [vtxEquiv, Equiv.coe_fn_mk, vtxBit_vtx, faceEval])
      rw [heqv] at hlin
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V)] at hlin hy
      have hrest : ∑ u ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
            segreGrad r (vtxBit u) * faceEval (linSolTorus r e0) k.castSucc false u =
          ∑ u ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
            segreGrad r (vtxBit u) * y u :=
        Finset.sum_congr rfl fun u hu ↦ by rw [hne15 u (Finset.ne_of_mem_erase hu)]
      rw [hrest] at hlin
      have htop : segreGrad r (vtxBit top4V) = 1 := by
        rw [show vtxBit top4V = 15 by rw [← vtx_top, vtxBit_vtx], segreGrad_top]
      rw [htop, one_mul] at hlin hy
      linear_combination hlin - hy
    · exact hne15 v hv
  -- Step 2: compare `e0` and `e1 := e0 + init(fiberSol k r a)`!
  let ef : Fin 26 → K := fun idx ↦ fiberSol k r a (initBit idx)
  let e1 : Fin 26 → K := fun idx ↦ e0 idx + 1 * ef idx
  have h1 := hpair e0
  have h2 := hpair e1
  have hU_eq : faceEval (linSolTorus r e1) k.succ true = faceEval (linSolTorus r e0) k.succ true := by
    funext v; unfold faceEval
    rw [linSolTorus_add_smul, one_mul, ← fiberSol_eq_linSolTorus hr k a ha]
    have hz := fiberSol_U_succ k r a v
    unfold faceEval at hz; rw [hz, add_zero]
  have hL_eq : faceEval (linSolTorus r e1) k.castSucc false =
      fun v : Vertex 4 ↦ y v + if v k = true then 0 else a (proj3 k (insertBit (vtxBit v) k.castSucc false)) := by
    funext v; unfold faceEval
    rw [linSolTorus_add_smul, one_mul, ← fiberSol_eq_linSolTorus hr k a ha]
    have hL0 := congrFun he0_face v
    have hLf := fiberSol_L_k k r a v
    unfold faceEval at hL0 hLf
    rw [hL0, hLf]
  rw [hU_eq, ← h1, hL_eq] at h2
  rw [he0_face] at h2
  exact mul_left_cancel₀ (hr k) h2

private theorem eval_aeval_eq {σ K : Type*} [CommRing K]
    (f : σ → K) (φ : σ → MvPolynomial σ K) (P : MvPolynomial σ K) :
    eval f (aeval φ P) = eval (fun v ↦ eval f (φ v)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p u hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, eval_X]

private theorem degreeOf_aeval_kill_zero {σ K : Type*} [CommRing K] [DecidableEq σ]
    (u : σ) (P : MvPolynomial σ K) :
    (aeval (fun v ↦ if v = u then (0 : MvPolynomial σ K) else X v) P).degreeOf u = 0 := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add]; exact Nat.eq_zero_of_le_zero ((degreeOf_add_le u _ _).trans (max_le hp.le hq.le))
  | mul_X p v hp =>
    rw [map_mul, aeval_X]
    have hv0 : (if v = u then (0 : MvPolynomial σ K) else X v).degreeOf u = 0 := by
      split_ifs with h
      · simp
      · exact degreeOf_X_of_ne h
    exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le u _ _).trans (by rw [hp, hv0]))

set_option maxRecDepth 20000 in
/-- Unified extraction of Condition 1 and Condition 2 from `P15.degreeOf u = 0` for all `u ≠ v0`
with `u k = bad`. -/
private theorem cond12_of_P15_degreeOf_zero {K : Type*} [Field K]
    (g : Vertex 4 → K) (hg_ne : ∀ v, g v ≠ 0)
    {G : MvPolynomial (Vertex 4) K} (hGma : ∀ v, G.degreeOf v ≤ 1)
    (k : Fin 4) (bad : Bool) (v0 : Vertex 4) (hv0k : v0 k = bad)
    (hdeg0 : ∀ u : Vertex 4, u ≠ v0 → u k = bad →
      (aeval (fun v : Vertex 4 ↦
        if v = v0 then -(C (g v0)⁻¹) * ∑ w ∈ (Finset.univ : Finset (Vertex 4)).erase v0, C (g w) * X w
        else X v) G).degreeOf u = 0) :
    (∀ S : Finset (Vertex 4), 2 ≤ (S.filter fun v ↦ v k = bad).card → G.coeff (sqExp S) = 0) ∧
    (∀ (T : Finset (Vertex 4)), (∀ w ∈ T, w k = !bad) →
      ∀ u v : Vertex 4, u k = bad → v k = bad →
        g v * G.coeff (sqExp (insert u T)) = g u * G.coeff (sqExp (insert v T))) := by
  classical
  let Llin : MvPolynomial (Vertex 4) K :=
    -(C (g v0)⁻¹) * ∑ w ∈ (Finset.univ : Finset (Vertex 4)).erase v0, C (g w) * X w
  let P15 : MvPolynomial (Vertex 4) K :=
    aeval (fun v : Vertex 4 ↦ if v = v0 then Llin else X v) G
  have hexp : P15 = ∑ T : Finset (Vertex 4), C (G.coeff (sqExp T)) *
      (if v0 ∈ T then Llin * ∏ v ∈ T.erase v0, X v else ∏ v ∈ T, X v) := by
    dsimp only [P15]
    conv_lhs => rw [eq_sum_sqExp_of_multiaffine hGma]
    rw [map_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [map_mul, aeval_C, algebraMap_eq, map_prod]
    congr 1
    by_cases hv0 : v0 ∈ T
    · rw [ite_eq_left hv0, ← Finset.mul_prod_erase T _ hv0]
      congr 1
      · simp
      · refine Finset.prod_congr rfl fun v hv ↦ by simp [Finset.ne_of_mem_erase hv]
    · rw [ite_eq_right hv0]
      refine Finset.prod_congr rfl fun v hv ↦ by simp [show v ≠ v0 from fun h ↦ hv0 (h ▸ hv)]
  have hP15_zero : ∀ (u : Vertex 4), u ≠ v0 → u k = bad →
      ∀ (m : Vertex 4 →₀ ℕ), 1 ≤ m u → P15.coeff m = 0 := by
    intro u huv0 huk m hm
    by_contra hne
    have hle := monomial_le_degreeOf u (mem_support_iff.mpr hne)
    rw [hdeg0 u huv0 huk] at hle; omega
  have hL_coeff (m : Vertex 4 →₀ ℕ) (U : Finset (Vertex 4)) :
      (Llin * monomial (sqExp U) (1 : K)).coeff m =
        -(g v0)⁻¹ * ∑ w ∈ (Finset.univ : Finset (Vertex 4)).erase v0,
          g w * (X w * monomial (sqExp U) (1 : K)).coeff m := by
    dsimp only [Llin]
    rw [mul_assoc, neg_mul, coeff_neg, coeff_C_mul, Finset.sum_mul, coeff_sum, ← neg_mul]
    congr 1
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [mul_assoc, coeff_C_mul]
  have hcase1 : ∀ (T : Finset (Vertex 4)) (u : Vertex 4),
      v0 ∈ T → u ∈ T.erase v0 → u k = bad → G.coeff (sqExp T) = 0 := by
    intro T u hv0T huT huk
    have huv0 : u ≠ v0 := Finset.ne_of_mem_erase huT
    let m : Vertex 4 →₀ ℕ := Finsupp.single u 1 + sqExp (T.erase v0)
    have hmu2 : m u = 2 := by simp [m, sqExp_apply, huT]
    have h0 := hP15_zero u huv0 huk m (by omega)
    rw [hexp, coeff_sum] at h0
    have hterm : ∀ T' : Finset (Vertex 4),
        (C (G.coeff (sqExp T')) *
          (if v0 ∈ T' then Llin * ∏ v ∈ T'.erase v0, X v else ∏ v ∈ T', X v)).coeff m =
        if T' = T then -((g v0)⁻¹ * g u) * G.coeff (sqExp T) else 0 := by
      intro T'
      rw [coeff_C_mul]
      by_cases hT' : v0 ∈ T'
      · rw [ite_eq_left hT', ← monomial_sqExp, hL_coeff]
        have hinner : ∀ w ∈ (Finset.univ : Finset (Vertex 4)).erase v0,
            g w * (X w * monomial (sqExp (T'.erase v0)) (1 : K)).coeff m =
              if w = u ∧ T' = T then g u else 0 := by
          intro w _
          rw [X, monomial_mul_monomial, mul_one, coeff_monomial]
          by_cases hmeq : Finsupp.single w 1 + sqExp (T'.erase v0) = m
          · have hwu : w = u := by
              have hval := congrArg (fun φ : Vertex 4 →₀ ℕ ↦ φ u) hmeq
              rw [hmu2, Finsupp.add_apply, sqExp_apply] at hval
              by_contra hne
              rw [Finsupp.single_apply, ite_eq_right hne, zero_add] at hval
              by_cases hu' : u ∈ T'.erase v0
              · rw [ite_eq_left hu'] at hval; omega
              · rw [ite_eq_right hu'] at hval; omega
            subst w
            have hTeq : T' = T := by
              have hsq : sqExp (T'.erase v0) = sqExp (T.erase v0) := add_left_cancel hmeq
              have her : T'.erase v0 = T.erase v0 := sqExp_injective hsq
              rw [← Finset.insert_erase hT', ← Finset.insert_erase hv0T, her]
            rw [ite_eq_left hmeq, mul_one, ite_eq_left ⟨rfl, hTeq⟩]
          · rw [ite_eq_right hmeq, mul_zero]; symm; rw [ite_eq_right]
            rintro ⟨rfl, rfl⟩; exact hmeq rfl
        rw [Finset.sum_congr rfl hinner]
        by_cases hEq : T' = T
        · subst hEq
          rw [ite_eq_left rfl, Finset.sum_eq_single u]
          · simp; ring
          · intro w _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_erase.mpr ⟨huv0, Finset.mem_univ u⟩) h
        · simp [hEq]
      · rw [ite_eq_right hT', ← monomial_sqExp, coeff_monomial]
        have hne : sqExp T' ≠ m := by
          intro heq; have hval := congrArg (fun φ : Vertex 4 →₀ ℕ ↦ φ u) heq
          rw [hmu2, sqExp_apply] at hval
          by_cases hu' : u ∈ T'
          · rw [ite_eq_left hu'] at hval; omega
          · rw [ite_eq_right hu'] at hval; omega
        have hTne : T' ≠ T := fun h ↦ hT' (h ▸ hv0T)
        simp [hne, hTne]
    rw [Finset.sum_congr rfl fun T' _ ↦ hterm T'] at h0
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
    have hcoeff_ne : -((g v0)⁻¹ * g u) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero (hg_ne v0)) (hg_ne u))
    exact (mul_eq_zero.mp h0).resolve_left hcoeff_ne
  constructor
  · intro S hbad
    by_cases hv0S : v0 ∈ S
    · have hex : ∃ u ∈ S.erase v0, u k = bad := by
        have hsub : (S.filter fun v ↦ v k = bad) ⊆ insert v0 ((S.erase v0).filter fun v ↦ v k = bad) := by
          intro v hv; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase] at hv ⊢
          by_cases h : v = v0
          · left; exact h
          · right; exact ⟨⟨h, hv.1⟩, hv.2⟩
        have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase v0).filter fun v ↦ v k = bad).card)
        exact ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
      obtain ⟨u, hu, huk⟩ := hex
      exact hcase1 S u hv0S hu huk
    · obtain ⟨u1, hu1f, u2, hu2f, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < (S.filter fun v ↦ v k = bad).card)
      have hu1S := (Finset.mem_filter.mp hu1f).1; have hu1k := (Finset.mem_filter.mp hu1f).2
      have hu2S := (Finset.mem_filter.mp hu2f).1; have hu2k := (Finset.mem_filter.mp hu2f).2
      have hu1v0 : u1 ≠ v0 := fun h ↦ hv0S (h ▸ hu1S)
      have h0 := hP15_zero u1 hu1v0 hu1k (sqExp S) (by simp [sqExp_apply, hu1S])
      rw [hexp, coeff_sum] at h0
      have hterm : ∀ T' : Finset (Vertex 4),
          (C (G.coeff (sqExp T')) *
            (if v0 ∈ T' then Llin * ∏ v ∈ T'.erase v0, X v else ∏ v ∈ T', X v)).coeff (sqExp S) =
          if T' = S then G.coeff (sqExp S) else 0 := by
        intro T'
        rw [coeff_C_mul]
        by_cases hT' : v0 ∈ T'
        · have hneS : T' ≠ S := fun h ↦ hv0S (h ▸ hT')
          rw [ite_eq_left hT', ite_eq_right hneS]
          by_cases hhit : u1 ∈ T'.erase v0 ∨ u2 ∈ T'.erase v0
          · rcases hhit with h1 | h2
            · rw [hcase1 T' u1 hT' h1 hu1k, zero_mul]
            · rw [hcase1 T' u2 hT' h2 hu2k, zero_mul]
          · push Not at hhit
            rw [← monomial_sqExp, hL_coeff]
            have hz : ∑ w ∈ (Finset.univ : Finset (Vertex 4)).erase v0,
                g w * (X w * monomial (sqExp (T'.erase v0)) (1 : K)).coeff (sqExp S) = 0 := by
              refine Finset.sum_eq_zero fun w _ ↦ ?_
              rw [X, monomial_mul_monomial, mul_one, coeff_monomial, ite_eq_right, mul_zero]
              intro hmeq
              have hv1 := congrArg (fun φ : Vertex 4 →₀ ℕ ↦ φ u1) hmeq
              have hv2 := congrArg (fun φ : Vertex 4 →₀ ℕ ↦ φ u2) hmeq
              simp only [Finsupp.add_apply, sqExp_apply, hhit.1, hhit.2, hu1S, hu2S,
                ite_true, ite_false, add_zero] at hv1 hv2
              have he1 : w = u1 := by by_contra hne; rw [Finsupp.single_apply, ite_eq_right hne] at hv1; exact zero_ne_one hv1
              have he2 : w = u2 := by by_contra hne; rw [Finsupp.single_apply, ite_eq_right hne] at hv2; exact zero_ne_one hv2
              exact hu12 (he1.symm.trans he2)
            rw [hz, mul_zero, mul_zero]
        · rw [ite_eq_right hT', ← monomial_sqExp, coeff_monomial]
          by_cases hEq : T' = S
          · subst hEq; simp
          · have hne : sqExp T' ≠ sqExp S := fun h ↦ hEq (sqExp_injective h)
            simp [hne, hEq]
      rw [Finset.sum_congr rfl fun T' _ ↦ hterm T'] at h0
      simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h0
  · have hrel0 : ∀ (T : Finset (Vertex 4)), (∀ w ∈ T, w k = !bad) →
        ∀ u : Vertex 4, u k = bad →
          g v0 * G.coeff (sqExp (insert u T)) = g u * G.coeff (sqExp (insert v0 T)) := by
      intro T hT u huk
      by_cases huv0 : u = v0
      · subst huv0; rfl
      · have huT : u ∉ T := fun h ↦ by have := hT u h; rw [huk] at this; cases bad <;> exact Bool.noConfusion this
        have hv0T : v0 ∉ T := fun h ↦ by have := hT v0 h; rw [hv0k] at this; cases bad <;> exact Bool.noConfusion this
        let S : Finset (Vertex 4) := insert u T
        have h0 := hP15_zero u huv0 huk (sqExp S) (by simp [S, sqExp_apply])
        rw [hexp, coeff_sum] at h0
        have hterm : ∀ T' : Finset (Vertex 4),
            (C (G.coeff (sqExp T')) *
              (if v0 ∈ T' then Llin * ∏ v ∈ T'.erase v0, X v else ∏ v ∈ T', X v)).coeff (sqExp S) =
            if T' = insert u T then G.coeff (sqExp (insert u T))
            else if T' = insert v0 T then -((g v0)⁻¹ * g u) * G.coeff (sqExp (insert v0 T))
            else 0 := by
          intro T'
          rw [coeff_C_mul]
          by_cases hT' : v0 ∈ T'
          · have hne_uT : T' ≠ insert u T := fun h ↦ by
              rw [h, Finset.mem_insert] at hT'
              exact hT'.elim (fun eq ↦ huv0 eq.symm) hv0T
            rw [ite_eq_left hT', ite_eq_right hne_uT]
            by_cases hu_mem : u ∈ T'.erase v0
            · have hTne : T' ≠ insert v0 T := fun h ↦ by
                rw [h, Finset.erase_insert hv0T] at hu_mem; exact huT hu_mem
              rw [ite_eq_right hTne, hcase1 T' u hT' hu_mem huk, zero_mul]
            · rw [← monomial_sqExp, hL_coeff]
              have hinner : ∀ w ∈ (Finset.univ : Finset (Vertex 4)).erase v0,
                  g w * (X w * monomial (sqExp (T'.erase v0)) (1 : K)).coeff (sqExp S) =
                  if w = u ∧ T' = insert v0 T then g u else 0 := by
                intro w _
                rw [X, monomial_mul_monomial, mul_one, coeff_monomial]
                by_cases hmeq : Finsupp.single w 1 + sqExp (T'.erase v0) = sqExp S
                · have hwu : w = u := by
                    have hval := congrArg (fun φ : Vertex 4 →₀ ℕ ↦ φ u) hmeq
                    simp only [S, Finsupp.add_apply, sqExp_apply, hu_mem, ite_false, add_zero,
                      Finset.mem_insert, true_or, ite_true] at hval
                    by_contra hne; rw [Finsupp.single_apply, ite_eq_right hne] at hval; exact zero_ne_one hval
                  subst w
                  have hins : Finsupp.single u 1 + sqExp (T'.erase v0) = sqExp (insert u (T'.erase v0)) := by
                    ext x; simp only [Finsupp.add_apply, Finsupp.single_apply, sqExp_apply, Finset.mem_insert]
                    by_cases hxu : u = x
                    · subst hxu; simp [hu_mem]
                    · simp [hxu, Ne.symm hxu]
                  rw [hins] at hmeq
                  have hset : insert u (T'.erase v0) = insert u T := sqExp_injective hmeq
                  have hTer : T'.erase v0 = T := by
                    have h1 := congrArg (·.erase u) hset
                    rwa [Finset.erase_insert hu_mem, Finset.erase_insert huT] at h1
                  have hT'eq : T' = insert v0 T := by rw [← hTer, Finset.insert_erase hT']
                  rw [← hins] at hmeq
                  rw [ite_eq_left hmeq, mul_one, ite_eq_left ⟨rfl, hT'eq⟩]
                · rw [ite_eq_right hmeq, mul_zero]; symm; rw [ite_eq_right]
                  rintro ⟨rfl, rfl⟩
                  apply hmeq
                  rw [Finset.erase_insert hv0T]
                  ext x; simp only [S, Finsupp.add_apply, Finsupp.single_apply, sqExp_apply, Finset.mem_insert]
                  by_cases hxw : w = x
                  · subst hxw; simp [huT]
                  · simp [hxw, Ne.symm hxw]
              rw [Finset.sum_congr rfl hinner]
              by_cases hT'eq : T' = insert v0 T
              · subst hT'eq
                rw [ite_eq_left rfl, Finset.sum_eq_single u]
                · simp; ring
                · intro w _ hne; simp [hne]
                · intro h; exact absurd (Finset.mem_erase.mpr ⟨huv0, Finset.mem_univ u⟩) h
              · simp [hT'eq]
          · rw [ite_eq_right hT', ← monomial_sqExp, coeff_monomial]
            by_cases hT'eq : T' = insert u T
            · subst hT'eq; simp [S]
            · have hne1 : sqExp T' ≠ sqExp S := fun h ↦ hT'eq (sqExp_injective h)
              have hne2 : T' ≠ insert v0 T := fun h ↦ hT' (h ▸ Finset.mem_insert_self v0 T)
              simp [hne1, hT'eq, hne2]
        rw [Finset.sum_congr rfl fun T' _ ↦ hterm T'] at h0
        have hpair_ne : insert u T ≠ insert v0 T := fun h ↦ by
          have : v0 ∈ insert u T := h ▸ Finset.mem_insert_self v0 T
          rw [Finset.mem_insert] at this
          exact this.elim (fun eq ↦ huv0 eq.symm) hv0T
        have hsum2 : ∑ T' : Finset (Vertex 4),
            (if T' = insert u T then G.coeff (sqExp (insert u T))
             else if T' = insert v0 T then -((g v0)⁻¹ * g u) * G.coeff (sqExp (insert v0 T))
             else 0) =
            G.coeff (sqExp (insert u T)) - ((g v0)⁻¹ * g u) * G.coeff (sqExp (insert v0 T)) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (insert u T)),
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpair_ne.symm, Finset.mem_univ (insert v0 T)⟩)]
          have hrest : ∑ T' ∈ (Finset.univ.erase (insert u T)).erase (insert v0 T),
              (if T' = insert u T then G.coeff (sqExp (insert u T))
               else if T' = insert v0 T then -((g v0)⁻¹ * g u) * G.coeff (sqExp (insert v0 T))
               else 0) = 0 := by
            refine Finset.sum_eq_zero fun T' hT' ↦ ?_
            have h2 : T' ≠ insert v0 T := (Finset.mem_erase.mp hT').1
            have h1 : T' ≠ insert u T := (Finset.mem_erase.mp (Finset.mem_erase.mp hT').2).1
            simp [h1, h2]
          rw [hrest, add_zero, ite_eq_left rfl, ite_eq_right hpair_ne.symm, ite_eq_left rfl]
          ring
        rw [hsum2] at h0
        have hg0 : g v0 ≠ 0 := hg_ne v0
        have hmul := congrArg (g v0 * ·) h0
        rw [mul_zero] at hmul
        field_simp [hg0] at hmul
        linear_combination hmul
    intro T hT u v huk hvk
    have h1 := hrel0 T hT u huk
    have h2 := hrel0 T hT v hvk
    have hg0 : g v0 ≠ 0 := hg_ne v0
    apply mul_left_cancel₀ hg0
    linear_combination g v * h1 - g u * h2

/-- **Cross-Face Condition 1 & Condition 2 (unified!) for `r k * Glo(L_k) = Gup(U_{k+1})`:** -/
theorem cond12_cross_LU_of_pairEq {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {Glo Gup : MvPolynomial (Vertex 4) K} (hGloMA : ∀ v, Glo.degreeOf v ≤ 1)
    {k : Fin 4}
    (hpair : ∀ e : Fin 26 → K,
      r k * eval (faceEval (linSolTorus r e) k.castSucc false) Glo =
        eval (faceEval (linSolTorus r e) k.succ true) Gup) :
    (∀ S : Finset (Vertex 4), 2 ≤ (S.filter fun v ↦ v k = false).card → Glo.coeff (sqExp S) = 0) ∧
    (∀ (T : Finset (Vertex 4)), (∀ w ∈ T, w k = true) →
      ∀ u v : Vertex 4, u k = false → v k = false →
        segreGrad r (vtxBit v) * Glo.coeff (sqExp (insert u T)) =
          segreGrad r (vtxBit u) * Glo.coeff (sqExp (insert v T))) := by
  classical
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let v0 : Vertex 4 := vtx (ins3to4 0 k false)
  have hv0k : v0 k = false := by
    have hall : ∀ k' : Fin 4, vtx (ins3to4 0 k' false) k' = false := by decide +kernel
    exact hall k
  let g (v : Vertex 4) : K := segreGrad r (vtxBit v)
  have hg_ne : ∀ v : Vertex 4, g v ≠ 0 := fun v ↦ pSegreGrad_ne_zero hr _
  refine cond12_of_P15_degreeOf_zero g hg_ne hGloMA k false v0 hv0k fun u huv0 huk ↦ ?_
  let Llin : MvPolynomial (Vertex 4) K :=
    -(C (g v0)⁻¹) * ∑ w ∈ (Finset.univ : Finset (Vertex 4)).erase v0, C (g w) * X w
  let P15 : MvPolynomial (Vertex 4) K := aeval (fun v : Vertex 4 ↦ if v = v0 then Llin else X v) Glo
  have hP_eq : P15 = aeval (fun v ↦ if v = u then 0 else X v) P15 := by
    apply MvPolynomial.funext
    intro f
    have hev : ∀ (h : Vertex 4 → K),
        eval h P15 = eval (fun v ↦ if v = v0 then -(g v0)⁻¹ * ∑ w ∈ Finset.univ.erase v0, g w * h w else h v) Glo := by
      intro h; dsimp only [P15]; rw [eval_aeval_eq]
      refine congrArg (fun φ ↦ eval φ Glo) (funext fun v ↦ ?_)
      split_ifs with hv
      · simp [Llin, map_neg, map_mul, map_sum]
      · simp
    have hright : eval f (aeval (fun v ↦ if v = u then 0 else X v) P15) =
        eval (Function.update f u 0) P15 := by
      rw [eval_aeval_eq]
      refine congrArg (fun φ ↦ eval φ P15) (funext fun v ↦ ?_)
      by_cases hvu : v = u
      · subst hvu; simp
      · simp [hvu]
    rw [hright, hev f, hev (Function.update f u 0)]
    let y : Vertex 4 → K := fun v ↦
      if v = v0 then -(g v0)⁻¹ * ∑ w ∈ Finset.univ.erase v0, g w * Function.update f u 0 w
      else Function.update f u 0 v
    have hy : ∑ v : Vertex 4, g v * y v = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v0)]
      have h1 : y v0 = -(g v0)⁻¹ * ∑ w ∈ Finset.univ.erase v0, g w * Function.update f u 0 w := by simp [y]
      have h2 : ∑ w ∈ Finset.univ.erase v0, g w * y w =
          ∑ w ∈ Finset.univ.erase v0, g w * Function.update f u 0 w :=
        Finset.sum_congr rfl fun w hw ↦ by simp [y, Finset.ne_of_mem_erase hw]
      rw [h1, h2]
      have hg0 : g v0 ≠ 0 := hg_ne v0
      field_simp [hg0]; ring
    let u3 : Fin 8 := proj3 k (insertBit (vtxBit u) k.castSucc false)
    have hu3_ne0 : u3 ≠ 0 := by
      intro h0; apply huv0
      have := vtx_ins3to4_proj3 k u huk
      rw [show proj3 k (insertBit (vtxBit u) k.castSucc false) = u3 from rfl, h0] at this
      exact this.symm
    let a : Fin 8 → K := fun z ↦
      if z = u3 then f u else if z = 0 then -(g v0)⁻¹ * (g u * f u) else 0
    have ha : ∑ z : Fin 8, segreGrad r (ins3to4 z k false) * a z = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u3),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hu3_ne0.symm, Finset.mem_univ 0⟩)]
      have hrest : ∑ z ∈ (Finset.univ.erase u3).erase 0, segreGrad r (ins3to4 z k false) * a z = 0 := by
        refine Finset.sum_eq_zero fun z hz ↦ ?_
        have hz0 : z ≠ 0 := (Finset.mem_erase.mp hz).1
        have hzu : z ≠ u3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
        simp [a, hzu, hz0]
      rw [hrest, add_zero]
      have hgu : segreGrad r (ins3to4 u3 k false) = g u := by
        dsimp only [g]; congr 1
        have h1 := vtx_ins3to4_proj3 k u huk
        rw [show proj3 k (insertBit (vtxBit u) k.castSucc false) = u3 from rfl] at h1
        rw [← h1, vtxBit_vtx]
      have hgv0 : segreGrad r (ins3to4 0 k false) = g v0 := by dsimp only [g, v0]; rw [vtxBit_vtx]
      simp only [a, ite_true, hu3_ne0.symm, ite_false, hgu, hgv0]
      have hg0 : g v0 ≠ 0 := hg_ne v0
      field_simp [hg0]; ring
    have hinv := eval_cross_LU_fiber_invariant hr hpair y hy a ha
    rw [← hinv]
    refine congrArg (fun φ ↦ eval φ Glo) (funext fun v ↦ ?_)
    by_cases hv : v = v0
    · subst hv
      have hp0 : proj3 k (insertBit (vtxBit v0) k.castSucc false) = 0 := by
        dsimp only [v0]; rw [vtxBit_vtx]; exact proj3_L_k_ins3to4 k 0
      simp only [hv0k, Bool.false_eq_true, ite_false, hp0, a, hu3_ne0.symm, ite_true, y]
      have hsum_diff : ∑ w ∈ Finset.univ.erase v0, g w * f w =
          g u * f u + ∑ w ∈ Finset.univ.erase v0, g w * Function.update f u 0 w := by
        have hu_mem : u ∈ (Finset.univ : Finset (Vertex 4)).erase v0 :=
          Finset.mem_erase.mpr ⟨huv0, Finset.mem_univ u⟩
        rw [← Finset.add_sum_erase _ _ hu_mem, ← Finset.add_sum_erase _ _ hu_mem]
        simp only [Function.update_self, mul_zero, zero_add]
        have hcon : ∑ w ∈ (Finset.univ.erase v0).erase u, g w * f w =
            ∑ w ∈ (Finset.univ.erase v0).erase u, g w * Function.update f u 0 w :=
          Finset.sum_congr rfl fun w hw ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]
        rw [hcon]
      rw [hsum_diff]; ring
    · by_cases hvu : v = u
      · subst hvu
        simp only [y, huv0, ite_false, Function.update_self, zero_add, huk, Bool.false_eq_true, a, u3,
          ite_true]
      · by_cases hvk : v k = true
        · simp [y, hv, hvu, hvk]
        · have hvkf : v k = false := Bool.eq_false_iff.mpr hvk
          have hp_ne_u : proj3 k (insertBit (vtxBit v) k.castSucc false) ≠ u3 := by
            intro h; apply hvu
            have h1 := vtx_ins3to4_proj3 k v hvkf
            have h2 := vtx_ins3to4_proj3 k u huk
            rw [h] at h1; exact h1.symm.trans h2
          have hp_ne_0 : proj3 k (insertBit (vtxBit v) k.castSucc false) ≠ 0 := by
            intro h; apply hv
            have h1 := vtx_ins3to4_proj3 k v hvkf
            rw [h] at h1; exact h1.symm
          simp [y, hv, hvu, hvkf, a, hp_ne_u, hp_ne_0]
  change P15.degreeOf u = 0
  rw [hP_eq]
  exact degreeOf_aeval_kill_zero u P15

/-! ## Symmetric `LL`-face Condition 1 & 2 (`G(L_k) = G(L_{k+1})`) -/

/-- **Same-side `LL` Condition 1 & Condition 2 (`G(L_k) = G(L_{k+1})`):** -/
theorem cond12_LL_of_faceEq {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {G : MvPolynomial (Vertex 4) K} (hGma : ∀ v, G.degreeOf v ≤ 1)
    {k : Fin 4}
    (hfeq : ∀ e : Fin 26 → K,
      eval (faceEval (linSolTorus r e) k.castSucc false) G =
      eval (faceEval (linSolTorus r e) k.succ false) G) :
    (∀ S : Finset (Vertex 4), 2 ≤ (S.filter fun v ↦ v k = true).card → G.coeff (sqExp S) = 0) ∧
    (∀ (T : Finset (Vertex 4)), (∀ w ∈ T, w k = false) →
      ∀ u v : Vertex 4, u k = true → v k = true →
        segreGrad r (vtxBit v) * G.coeff (sqExp (insert u T)) =
          segreGrad r (vtxBit u) * G.coeff (sqExp (insert v T))) := by
  classical
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  let v0 : Vertex 4 := top4V
  have hv0k : v0 k = true := rfl
  let g (v : Vertex 4) : K := segreGrad r (vtxBit v)
  have hg_ne : ∀ v : Vertex 4, g v ≠ 0 := fun v ↦ pSegreGrad_ne_zero hr _
  refine cond12_of_P15_degreeOf_zero g hg_ne hGma k true v0 hv0k fun u huv0 huk ↦ ?_
  let Llin : MvPolynomial (Vertex 4) K :=
    -(C (g v0)⁻¹) * ∑ w ∈ (Finset.univ : Finset (Vertex 4)).erase v0, C (g w) * X w
  let P15 : MvPolynomial (Vertex 4) K := aeval (fun v : Vertex 4 ↦ if v = v0 then Llin else X v) G
  have hP_eq : P15 = aeval (fun v ↦ if v = u then 0 else X v) P15 := by
    apply MvPolynomial.funext
    intro f
    have hev : ∀ (h : Vertex 4 → K),
        eval h P15 = eval (fun v ↦ if v = v0 then -(g v0)⁻¹ * ∑ w ∈ Finset.univ.erase v0, g w * h w else h v) G := by
      intro h; dsimp only [P15]; rw [eval_aeval_eq]
      refine congrArg (fun φ ↦ eval φ G) (funext fun v ↦ ?_)
      split_ifs with hv
      · simp [Llin, map_neg, map_mul, map_sum]
      · simp
    have hright : eval f (aeval (fun v ↦ if v = u then 0 else X v) P15) =
        eval (Function.update f u 0) P15 := by
      rw [eval_aeval_eq]
      refine congrArg (fun φ ↦ eval φ P15) (funext fun v ↦ ?_)
      by_cases hvu : v = u
      · subst hvu; simp
      · simp [hvu]
    rw [hright, hev f, hev (Function.update f u 0)]
    let mkE (h : Vertex 4 → K) : Fin 26 → K := fun idx ↦
      if vtx5 (initBit idx) k.castSucc = false then
        h (fun j : Fin 4 ↦ vtx5 (initBit idx) (k.castSucc.succAbove j))
      else 0
    have hLk (h : Vertex 4 → K) :
        faceEval (linSolTorus r (mkE h)) k.castSucc false =
          fun v ↦ if v = v0 then -(g v0)⁻¹ * ∑ w ∈ Finset.univ.erase v0, g w * h w else h v := by
      have hne : ∀ v : Vertex 4, v ≠ v0 → faceEval (linSolTorus r (mkE h)) k.castSucc false v = h v := by
        intro v hv
        have hv15 : vtxBit v ≠ 15 := fun h15 ↦ hv (by rw [← vtx_vtxBit v, h15, vtx_top])
        obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp (lower_of_ne_top' k.castSucc (vtxBit v) hv15)
        have hbit := (initIdxOpt_some_iff _ _).mp hidx
        unfold faceEval; rw [← hbit, linSolTorus_init]; dsimp only [mkE]
        rw [hbit, vtx_insertBit_eq', Fin.insertNth_apply_same]; simp only [ite_true]
        congr 1; funext j; simp [vtx_vtxBit]
      funext v
      by_cases hv : v = v0
      · subst hv; rw [ite_eq_left rfl]
        have hlin := linSolTorus_lower_face r (mkE h) k.castSucc
        have heqv := Fintype.sum_equiv vtxEquiv
          (fun w : Fin 16 ↦ segreGrad r w * linSolTorus r (mkE h) (insertBit w k.castSucc false))
          (fun w : Vertex 4 ↦ g w * faceEval (linSolTorus r (mkE h)) k.castSucc false w)
          (fun w ↦ by simp only [vtxEquiv, Equiv.coe_fn_mk, vtxBit_vtx, faceEval, g])
        rw [heqv, ← Finset.add_sum_erase _ _ (Finset.mem_univ v0)] at hlin
        have hrest : ∑ w ∈ Finset.univ.erase v0, g w * faceEval (linSolTorus r (mkE h)) k.castSucc false w =
            ∑ w ∈ Finset.univ.erase v0, g w * h w :=
          Finset.sum_congr rfl fun w hw ↦ by rw [hne w (Finset.ne_of_mem_erase hw)]
        rw [hrest] at hlin
        have hgv0 : g v0 = 1 := by
          dsimp only [g, v0]; rw [show vtxBit top4V = 15 by rw [← vtx_top, vtxBit_vtx], segreGrad_top]
        rw [hgv0] at hlin ⊢
        simp only [inv_one, one_mul] at hlin ⊢
        linear_combination hlin
      · rw [ite_eq_right hv]; exact hne v hv
    have hLsucc_eq : faceEval (linSolTorus r (mkE f)) k.succ false =
        faceEval (linSolTorus r (mkE (Function.update f u 0))) k.succ false := by
      have hne : ∀ v : Vertex 4, v ≠ top4V →
          faceEval (linSolTorus r (mkE f)) k.succ false v =
          faceEval (linSolTorus r (mkE (Function.update f u 0))) k.succ false v := by
        intro v hv
        have hv15 : vtxBit v ≠ 15 := fun h15 ↦ hv (by rw [← vtx_vtxBit v, h15, vtx_top])
        obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp (lower_of_ne_top' k.succ (vtxBit v) hv15)
        have hbit := (initIdxOpt_some_iff _ _).mp hidx
        unfold faceEval; rw [← hbit, linSolTorus_init, linSolTorus_init]; dsimp only [mkE]
        split_ifs with h0
        · have hne_u : (fun j : Fin 4 ↦ vtx5 (initBit idx) (k.castSucc.succAbove j)) ≠ u := by
            intro heq
            have h1 := congrFun heq k
            have hsuc : k.castSucc.succAbove k = k.succ := by simp [Fin.succAbove]
            rw [hsuc, hbit, vtx_insertBit_eq', Fin.insertNth_apply_same, huk] at h1
            exact Bool.noConfusion h1
          rw [Function.update_of_ne hne_u]
        · rfl
      funext v
      by_cases hv : v = top4V
      · subst hv
        have h1 := linSolTorus_lower_face r (mkE f) k.succ
        have h2 := linSolTorus_lower_face r (mkE (Function.update f u 0)) k.succ
        have heqv (h : Vertex 4 → K) :
            (∑ w : Fin 16, segreGrad r w * linSolTorus r (mkE h) (insertBit w k.succ false)) =
            ∑ w : Vertex 4, g w * faceEval (linSolTorus r (mkE h)) k.succ false w :=
          Fintype.sum_equiv vtxEquiv _ _ fun w ↦ by simp only [vtxEquiv, Equiv.coe_fn_mk, vtxBit_vtx, faceEval, g]
        rw [heqv, ← Finset.add_sum_erase _ _ (Finset.mem_univ top4V)] at h1 h2
        have hrest : ∑ w ∈ Finset.univ.erase top4V, g w * faceEval (linSolTorus r (mkE f)) k.succ false w =
            ∑ w ∈ Finset.univ.erase top4V, g w * faceEval (linSolTorus r (mkE (Function.update f u 0))) k.succ false w :=
          Finset.sum_congr rfl fun w hw ↦ by rw [hne w (Finset.ne_of_mem_erase hw)]
        have hgt : g top4V = 1 := by
          dsimp only [g]; rw [show vtxBit top4V = 15 by rw [← vtx_top, vtxBit_vtx], segreGrad_top]
        rw [hrest, hgt, one_mul] at h1
        rw [hgt, one_mul] at h2
        linear_combination h1 - h2
      · exact hne v hv
    rw [← hLk f, ← hLk (Function.update f u 0), hfeq (mkE f), hfeq (mkE (Function.update f u 0)), hLsucc_eq]
  change P15.degreeOf u = 0
  rw [hP_eq]
  exact degreeOf_aeval_kill_zero u P15

end CrossFaceCond12

end IntegrableSystems.BHCC.GlobalO1Branch1
