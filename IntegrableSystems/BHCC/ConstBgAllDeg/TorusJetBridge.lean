module

public import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3Engine
public import IntegrableSystems.BHCC.AllMinusAllDeg.HarmonicSpace

/-!
# General All-Degree Torus Jet Bridge & Adjacent-Pair Lowering (`TorusJetBridge`)

Provides the foundation for our purely algebraic, certificate-free all-degree torus closure:
1. `consecDefect r F e face`: the consecutive-difference defect
     `F(U_face) - F(U_{face+1}) + r_face * (F(L_face) - F(L_{face+1}))`
   for ANY Segre gradient `r : Fin 4 → K` and ANY polynomial `F : MvPolynomial (Vertex 4) K`.
2. `consecDefect_eq_zero_of_consistent5`: for EVERY `d ≥ 2`, if `P` is multiaffine,
   `Consistent5 (polyFn P)`, `P(0) = 0`, `∇P(0) = segreGrad r`, and `homogSqPart k P = 0`
   for all `2 ≤ k < d`, then `consecDefect r (homogSqPart d P) e face = 0` for all `e, face`.
3. `adjSol r j b`: the 32 adjacent-pair linear 5-cube solutions `y^{(j, b)}(w) = (-r_j)^{w_j + w_{j+1}}`
   supported on the 4 vertices with the other 3 coordinates equal to `b`, solving all 10 linear faces.
4. `lowerFaceEq_L_of_consecDefect` and `lowerFaceEq_U_of_consecDefect`: differentiating
   `consecDefect r F = 0` along `adjSol r j b` produces clean 4-vertex directional derivatives
   `G = Δ_w F ∈ V_{d-1}` satisfying `G(L_k) = G(L_{k+1})` or `G(U_k) = G(U_{k+1})`.
5. `cond1_L_of_faceEq` and `cond1_U_of_faceEq` (plus `cond2_L_of_faceEq` / `cond2_U_of_faceEq`):
   purely algebraic coefficient-vanishing theorems on `G ∈ V_m` whenever `∀ i, r i ≠ 0`!

Zero `sorry`, zero `admit`, zero `native_decide`; standard axioms only.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.ConstBgAllDeg

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.QuadricCert
open IntegrableSystems.BHCC.QuadricCert.Torus
open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3
open CubeType.TropicalCross CubeType.JetCert

/-! ## 1. Bit-index combinatorics and general linear 5-cube solution -/

theorem vtx_insertBit_eq' (v : Fin 16) (i : Fin 5) (b : Bool) :
    vtx5 (insertBit v i b) = Fin.insertNth (α := fun _ ↦ Bool) i b (vtx v) :=
  vtx5_insertBit v i b

theorem vtx5_top' : vtx5 31 = (fun _ ↦ true : Vertex 5) := by
  funext j; revert j; decide

theorem initBit_vtx5' (a : Fin 26) : weight (vtx5 (initBit a)) < 4 := by
  revert a; decide +kernel

theorem lower_of_ne_top' (j : Fin 5) (v : Fin 16) (hv : v ≠ 15) :
    (initIdxOpt (insertBit v j false)).isSome = true := by
  rw [← insertBitFast_eq, ← initIdxOptFast_eq]
  revert j v hv; decide +kernel

theorem insertBit_top_true' (i : Fin 5) : insertBit 15 i true = 31 := by
  rw [← insertBitFast_eq]; revert i; decide +kernel

theorem w4_eq_insertBit_top' (w : Fin 32) (hw : initIdxOpt w = none) (hne : w ≠ 31) :
    w = insertBit 15 (missBit w) false := by
  rw [← insertBitFast_eq, ← missBitFast_eq w hne hw]
  rw [← initIdxOptFast_eq] at hw
  revert w hw hne; decide +kernel

theorem lagIdx_not_init' (i : Fin 5) (m : Fin 4) :
    initIdxOpt (insertBit (lagIdx m) i true) = none ∧
    insertBit (lagIdx m) i true ≠ 31 ∧
    missBit (insertBit (lagIdx m) i true) = i.succAbove m := by
  have h1 : initIdxOpt (insertBit (lagIdx m) i true) = none := by
    rw [← insertBitFast_eq, ← initIdxOptFast_eq]; revert i m; decide +kernel
  have h2 : insertBit (lagIdx m) i true ≠ 31 := by
    rw [← insertBitFast_eq]; revert i m; decide +kernel
  refine ⟨h1, h2, ?_⟩
  rw [← missBitFast_eq _ h2 h1, ← insertBitFast_eq]
  revert i m; decide +kernel

theorem lagIdx_injective' : Function.Injective lagIdx := by
  intro a b h; revert a b h; decide

theorem init_of_ne_lagIdx' (i : Fin 5) (v : Fin 16) (hv : v ≠ 15)
    (hnl : ∀ m : Fin 4, v ≠ lagIdx m) : (initIdxOpt (insertBit v i true)).isSome = true := by
  rw [← insertBitFast_eq, ← initIdxOptFast_eq]
  revert i v hv hnl; decide +kernel

/-- Face restriction of a 5-cube assignment `x : Fin 32 → K` to face `(i, side)`. -/
def faceEval {K : Type*} (x : Fin 32 → K) (i : Fin 5) (side : Bool) : Vertex 4 → K :=
  fun v ↦ x (insertBit (vtxBit v) i side)

/-- General consecutive-difference defect `D_r(F; e, face)` for any polynomial `F`. -/
noncomputable def consecDefect {K : Type*} [CommRing K] (r : Fin 4 → K)
    (F : MvPolynomial (Vertex 4) K) (e : Fin 26 → K) (face : Fin 4) : K :=
  let x := linSolTorus r e
  eval (faceEval x face.castSucc true) F - eval (faceEval x face.succ true) F +
    r face * (eval (faceEval x face.castSucc false) F - eval (faceEval x face.succ false) F)

/-! ## 2. Uniqueness and linearity of `linSolTorus` -/

/-- Any `x : Fin 32 → K` satisfying the 5 lower faces and upper face `0` equals `linSolTorus`
of its initial-vertex restriction. -/
theorem linSolTorus_unique {K : Type*} [CommRing K] {r : Fin 4 → K} {x : Fin 32 → K}
    (hlow : ∀ j : Fin 5, ∑ v : Fin 16, segreGrad r v * x (insertBit v j false) = 0)
    (hup0 : ∑ v : Fin 16, segreGrad r v * x (insertBit v 0 true) = 0) :
    x = linSolTorus r (fun a ↦ x (initBit a)) := by
  let e : Fin 26 → K := fun a ↦ x (initBit a)
  have hlow_eq : ∀ j : Fin 5, x (insertBit 15 j false) = L1 r e j := by
    intro j
    have hf := hlow j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (15 : Fin 16)), segreGrad_top, one_mul] at hf
    have hrest : ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15, segreGrad r v * x (insertBit v j false) =
        -L1 r e j := by
      rw [L1, neg_neg]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp (lower_of_ne_top' j v (Finset.ne_of_mem_erase hv))
      have hbit := (initIdxOpt_some_iff _ _).mp hidx
      rw [hidx, ← hbit]
    rw [hrest] at hf
    linear_combination hf
  have hnot31 : ∀ w : Fin 32, w ≠ 31 → x w = z1Val r e 0 w := by
    intro w hne
    unfold z1Val
    cases ho : initIdxOpt w with
    | some idx =>
      have hbit := (initIdxOpt_some_iff _ _).mp ho
      rw [← hbit]
    | none =>
      simp only [hne, ite_false]
      conv_lhs => rw [w4_eq_insertBit_top' w ho hne]
      exact hlow_eq (missBit w)
  have htop : x 31 = T1 r e 0 := by
    have hf := hup0
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (15 : Fin 16)), segreGrad_top, one_mul,
      insertBit_top_true'] at hf
    unfold T1
    have hrest : ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15, segreGrad r v * x (insertBit v 0 true) =
        ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15, segreGrad r v * z1Val r e 0 (insertBit v 0 true) := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hne : insertBit v 0 true ≠ 31 := fun h ↦ by
        have := congrArg vtx5 h; rw [vtx_insertBit_eq', vtx5_top'] at this
        apply Finset.ne_of_mem_erase hv
        apply vtxEquiv.injective; change vtx v = vtx 15; rw [vtx_top]
        funext m; have := congrFun this ((0 : Fin 5).succAbove m)
        simpa [top4V] using this
      rw [hnot31 _ hne]
    rw [hrest] at hf
    linear_combination hf
  funext w
  by_cases hw : w = 31
  · subst hw
    unfold linSolTorus z1Val
    rw [show initIdxOpt 31 = none by decide]
    simp [htop]; rfl
  · unfold linSolTorus z1Val
    have h := hnot31 w hw
    unfold z1Val at h
    simpa [hw] using h

theorem linSolTorus_init {K : Type*} [CommRing K] (r : Fin 4 → K) (e : Fin 26 → K) (a : Fin 26) :
    linSolTorus r e (initBit a) = e a := by
  unfold linSolTorus z1Val
  rw [(initIdxOpt_some_iff _ _).mpr rfl]

theorem linSolTorus_lower_face {K : Type*} [CommRing K] (r : Fin 4 → K) (e : Fin 26 → K) (j : Fin 5) :
    ∑ v : Fin 16, segreGrad r v * linSolTorus r e (insertBit v j false) = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (15 : Fin 16)), segreGrad_top, one_mul]
  have h15 : linSolTorus r e (insertBit 15 j false) = L1 r e j := by
    have hnone : initIdxOpt (insertBit 15 j false) = none := by
      rw [← insertBitFast_eq, ← initIdxOptFast_eq]; revert j; decide +kernel
    have hne : insertBit 15 j false ≠ 31 := by
      rw [← insertBitFast_eq]; revert j; decide +kernel
    have hmiss : missBit (insertBit 15 j false) = j := by
      rw [← missBitFast_eq _ hne hnone, ← insertBitFast_eq]; revert j; decide +kernel
    unfold linSolTorus z1Val
    rw [hnone, ite_eq_right hne, hmiss]
  rw [h15]
  have hrest : ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
      segreGrad r v * linSolTorus r e (insertBit v j false) = -L1 r e j := by
    rw [L1, neg_neg]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp (lower_of_ne_top' j v (Finset.ne_of_mem_erase hv))
    rw [hidx, ← (initIdxOpt_some_iff _ _).mp hidx, linSolTorus_init]
  rw [hrest]; exact add_neg_cancel _

theorem linSolTorus_upper0_face {K : Type*} [CommRing K] (r : Fin 4 → K) (e : Fin 26 → K) :
    ∑ v : Fin 16, segreGrad r v * linSolTorus r e (insertBit v 0 true) = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (15 : Fin 16)), segreGrad_top, one_mul,
    insertBit_top_true']
  have h31 : linSolTorus r e 31 = T1 r e 0 := by
    simp [linSolTorus, z1Val, show initIdxOpt 31 = none by decide]
  rw [h31]
  unfold T1
  have hrest : ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
      segreGrad r v * linSolTorus r e (insertBit v 0 true) =
      ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
        segreGrad r v * z1Val r e 0 (insertBit v 0 true) := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hne : insertBit v 0 true ≠ 31 := fun h ↦ by
      have := congrArg vtx5 h; rw [vtx_insertBit_eq', vtx5_top'] at this
      apply Finset.ne_of_mem_erase hv
      apply vtxEquiv.injective; change vtx v = vtx 15; rw [vtx_top]
      funext m; have := congrFun this ((0 : Fin 5).succAbove m)
      simpa [top4V] using this
    unfold linSolTorus z1Val
    simp [hne]
  rw [hrest, neg_add_eq_zero]

theorem linSolTorus_add_smul {K : Type*} [CommRing K] (r : Fin 4 → K)
    (e1 e2 : Fin 26 → K) (s : K) (w : Fin 32) :
    linSolTorus r (fun a ↦ e1 a + s * e2 a) w = linSolTorus r e1 w + s * linSolTorus r e2 w := by
  have huniq : (fun u ↦ linSolTorus r e1 u + s * linSolTorus r e2 u) =
      linSolTorus r (fun a ↦ e1 a + s * e2 a) := by
    have heq := linSolTorus_unique (r := r)
      (x := fun u ↦ linSolTorus r e1 u + s * linSolTorus r e2 u)
      (fun j ↦ by
        simp_rw [mul_add, Finset.sum_add_distrib, show ∀ v : Fin 16,
          segreGrad r v * (s * linSolTorus r e2 (insertBit v j false)) =
          s * (segreGrad r v * linSolTorus r e2 (insertBit v j false)) from fun _ ↦ by ring,
          ← Finset.mul_sum, linSolTorus_lower_face, mul_zero, add_zero])
      (by
        simp_rw [mul_add, Finset.sum_add_distrib, show ∀ v : Fin 16,
          segreGrad r v * (s * linSolTorus r e2 (insertBit v 0 true)) =
          s * (segreGrad r v * linSolTorus r e2 (insertBit v 0 true)) from fun _ ↦ by ring,
          ← Finset.mul_sum, linSolTorus_upper0_face, mul_zero, add_zero])
    simpa only [linSolTorus_init] using heq
  exact (congrFun huniq w).symm

/-! ## 3. General all-degree (`d ≥ 2`) formal-jet bridge from `Consistent5` to `consecDefect = 0` -/

private theorem coeff_homogSqPart_gt {K : Type*} [CommRing K]
    (P : MvPolynomial (Vertex 4) K) (d n : ℕ) (f : Vertex 4 → PowerSeries K)
    (hf : ∀ v, PowerSeries.constantCoeff (f v) = 0) (hnd : n < d) :
    PowerSeries.coeff n (eval₂ PowerSeries.C f (homogSqPart d P)) = 0 := by
  unfold homogSqPart
  rw [eval₂_sum, map_sum]
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  rw [eval₂_mul, eval₂_C, PowerSeries.coeff_C_mul]
  have hcard : S.card = d := (Finset.mem_powersetCard.mp hS).2
  have hprod0 : PowerSeries.coeff n (eval₂ PowerSeries.C f (∏ v ∈ S, X v)) = 0 := by
    rw [eval₂_prod]
    have hgen : ∀ (T : Finset (Vertex 4)) (m : ℕ), m < T.card →
        PowerSeries.coeff m (∏ v ∈ T, eval₂ PowerSeries.C f (X v)) = 0 := by
      intro T; classical
      induction T using Finset.induction_on with
      | empty => intro m hm; simp at hm
      | @insert v T hv ih =>
        intro m hm
        rw [Finset.prod_insert hv, eval₂_X, PowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun pq hpq ↦ ?_
        have hpq_sum := Finset.mem_antidiagonal.mp hpq
        rcases Nat.eq_zero_or_pos pq.1 with h1 | h1
        · rw [h1, PowerSeries.coeff_zero_eq_constantCoeff, hf v, zero_mul]
        · have h2 : pq.2 < T.card := by rw [Finset.card_insert_of_notMem hv] at hm; omega
          rw [ih pq.2 h2, mul_zero]
    exact hgen S n (by omega)
  rw [hprod0, mul_zero]

private theorem coeff_homogSqPart_eq {K : Type*} [CommRing K]
    (P : MvPolynomial (Vertex 4) K) (d : ℕ) (f : Vertex 4 → PowerSeries K)
    (hf : ∀ v, PowerSeries.constantCoeff (f v) = 0) :
    PowerSeries.coeff d (eval₂ PowerSeries.C f (homogSqPart d P)) =
      eval (fun v ↦ PowerSeries.coeff 1 (f v)) (homogSqPart d P) := by
  unfold homogSqPart
  rw [eval₂_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [eval₂_mul, eval₂_C, PowerSeries.coeff_C_mul, map_mul, eval_C]
  congr 1
  have hcard : S.card = d := (Finset.mem_powersetCard.mp hS).2
  rw [eval₂_prod]
  conv_rhs => rw [map_prod]
  have hgen : ∀ (T : Finset (Vertex 4)),
      PowerSeries.coeff T.card (∏ v ∈ T, eval₂ PowerSeries.C f (X v)) =
        ∏ v ∈ T, eval (fun u ↦ PowerSeries.coeff 1 (f u)) (X v) := by
    intro T; classical
    induction T using Finset.induction_on with
    | empty => simp
    | @insert v T hv ih =>
      rw [Finset.card_insert_of_notMem hv, Finset.prod_insert hv, Finset.prod_insert hv,
        eval₂_X, eval_X, PowerSeries.coeff_mul]
      rw [Finset.sum_eq_single (1, T.card)]
      · rw [ih]
      · intro pq hpq hne
        have hsum := Finset.mem_antidiagonal.mp hpq
        rcases Nat.eq_zero_or_pos pq.1 with h0' | hpos
        · rw [h0', PowerSeries.coeff_zero_eq_constantCoeff, hf v, zero_mul]
        · have hgt : pq.1 ≥ 2 := by
            by_contra hlt; have : pq.1 = 1 := by omega
            exact hne (Prod.ext this (by omega))
          have hltT : pq.2 < T.card := by omega
          have hprod0 : PowerSeries.coeff pq.2 (∏ u ∈ T, eval₂ PowerSeries.C f (X u)) = 0 := by
            have hgen2 : ∀ (U : Finset (Vertex 4)) (m : ℕ), m < U.card →
                PowerSeries.coeff m (∏ u ∈ U, eval₂ PowerSeries.C f (X u)) = 0 := by
              intro U; induction U using Finset.induction_on with
              | empty => intro m hm; simp at hm
              | @insert u U hu ihu =>
                intro m hm
                rw [Finset.prod_insert hu, eval₂_X, PowerSeries.coeff_mul]
                refine Finset.sum_eq_zero fun ab hab ↦ ?_
                have hsum2 := Finset.mem_antidiagonal.mp hab
                rcases Nat.eq_zero_or_pos ab.1 with h1 | h1
                · rw [h1, PowerSeries.coeff_zero_eq_constantCoeff, hf u, zero_mul]
                · rw [Finset.card_insert_of_notMem hu] at hm
                  rw [ihu ab.2 (by omega), mul_zero]
            exact hgen2 T pq.2 hltT
          rw [hprod0, mul_zero]
      · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hmem
  rw [← hcard]; exact hgen S

/-- **General All-Degree Formal-Jet Bridge (`d ≥ 2`):**
For ANY Segre gradient `r : Fin 4 → K` (even with zero coordinates!) and ANY `d ≥ 2`, if `P` is
multiaffine, `Consistent5 (polyFn P)`, `P(0) = 0`, `∇P(0) = segreGrad r`, and
`∀ k, 2 ≤ k → k < d → homogSqPart k P = 0`, then `consecDefect r (homogSqPart d P) e face = 0`
for all `e : Fin 26 → K` and `face : Fin 4`. -/
theorem consecDefect_eq_zero_of_consistent5 {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {d : ℕ} (hd : 2 ≤ d)
    {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1)
    (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0)
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    (hlow_zero : ∀ k : ℕ, 2 ≤ k → k < d → homogSqPart k P = 0)
    (e : Fin 26 → K) (face : Fin 4) :
    consecDefect r (homogSqPart d P) e face = 0 := by
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hreg : slope4 (polyFn P) (fun _ ↦ 0) ≠ 0 := by
    rw [ConstantGradient.slope_eq_gradient (hP top4V) 0]
    change eval 0 (pderiv top4V P) ≠ 0
    rw [hg top4V]
    have htb : vtxBit top4V = 15 := by rw [← vtx_top, vtxBit_vtx]
    rw [htb, segreGrad_top]; exact one_ne_zero
  let a : InitialData 4 (PowerSeries K) := fun u ↦
    PowerSeries.C (match initIdxOpt (vtx5Bit u.val) with | some idx => e idx | none => 0) * PowerSeries.X
  have ha : ∀ u, PowerSeries.constantCoeff (a u) = 0 := fun u ↦ by simp [a]
  obtain ⟨x, hx_init, hx_const, hx_face⟩ := PolynomialSource.exists_series_completion hP hc h0 hreg a ha
  have hhom1 : homogSqPart 1 P = ∑ v : Vertex 4, C (segreGrad r (vtxBit v)) * X v := by
    rw [homogSqPart_one_deg]
    exact Finset.sum_congr rfl fun v _ ↦ by rw [hg v]
  have hhom0 : homogSqPart 0 P = 0 := by rw [homogSqPart_zero_deg, h0, map_zero]
  have hcard16 : Fintype.card (Vertex 4) = 16 := by decide
  have hface_coeff : ∀ (n : ℕ) (i : Fin 5) (b : Bool),
      PowerSeries.coeff n (eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i b v)) P) = 0 :=
    fun n i b ↦ by rw [hx_face i b, map_zero]
  -- Helper: extract linear-part coefficient `n`
  have hlin_part : ∀ (n : ℕ) (i : Fin 5) (b : Bool),
      PowerSeries.coeff n (eval₂ PowerSeries.C (fun v ↦ x (Fin.insertNth i b v)) (homogSqPart 1 P)) =
        ∑ v : Fin 16, segreGrad r v * PowerSeries.coeff n (x (vtx5 (insertBit v i b))) := by
    intro n i b
    rw [hhom1, eval₂_sum, map_sum]
    simp only [eval₂_mul, eval₂_C, eval₂_X, PowerSeries.coeff_C_mul]
    symm
    exact Fintype.sum_equiv vtxEquiv
      (fun v : Fin 16 ↦ segreGrad r v * PowerSeries.coeff n (x (vtx5 (insertBit v i b))))
      (fun v : Vertex 4 ↦ segreGrad r (vtxBit v) * PowerSeries.coeff n (x (Fin.insertNth i b v)))
      (fun v ↦ by simp only [vtxEquiv, Equiv.coe_fn_mk, vtxBit_vtx, vtx_insertBit_eq'])
  -- Step 1: `x_1 = linSolTorus r e`
  let x1 : Fin 32 → K := fun w ↦ PowerSeries.coeff 1 (x (vtx5 w))
  have hx1_init : ∀ u : Fin 26, x1 (initBit u) = e u := by
    intro u
    have hi := hx_init ⟨vtx5 (initBit u), initBit_vtx5' u⟩
    dsimp only [x1]; rw [hi]
    have hbit : vtx5Bit (vtx5 (initBit u)) = initBit u := vtx5Bit_vtx5 _
    have hopt : initIdxOpt (initBit u) = some u := (initIdxOpt_some_iff _ _).mpr rfl
    simp [a, hbit, hopt]
  have hx1_face : ∀ (i : Fin 5) (b : Bool),
      ∑ v : Fin 16, segreGrad r v * x1 (insertBit v i b) = 0 := by
    intro i b
    have h1 := hface_coeff 1 i b
    rw [← sum_homogSqPart_of_multiaffine hP, hcard16, eval₂_sum, map_sum] at h1
    rw [Finset.sum_eq_single 1] at h1
    · rwa [hlin_part 1 i b] at h1
    · intro k _ hne
      rcases Nat.eq_zero_or_pos k with rfl | hpos
      · rw [hhom0, eval₂_zero, map_zero]
      · exact coeff_homogSqPart_gt P k 1 _ (fun v ↦ hx_const _) (by omega)
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hx1_eq : ∀ w : Fin 32, x1 w = linSolTorus r e w := by
    have hu := linSolTorus_unique (fun j ↦ hx1_face j false) (hx1_face 0 true)
    have he : (fun u ↦ x1 (initBit u)) = e := funext hx1_init
    rw [he] at hu
    exact congrFun hu
  -- Step 2: `x_d` satisfies `(∑ v, g_v * x_d(face v)) + F(linSol|_face) = 0`
  -- Wait: for `homogSqPart k P = 0` (`2 ≤ k < d`), we do NOT even need `x_2 = ... = x_{d-1} = 0`!
  -- Wait — `coeff d (homogSqPart d P)` ONLY depends on `coeff 1 (x)`!
  -- And `homogSqPart k P = 0` for `2 ≤ k < d`, while `homogSqPart k P` for `k > d` has `coeff d = 0`!
  -- SO WE SKIP `x_2..x_{d-1}` COMPLETELY!!
  let xd : Fin 32 → K := fun w ↦ PowerSeries.coeff d (x (vtx5 w))
  have hxd_init : ∀ u : Fin 26, xd (initBit u) = 0 := by
    intro u
    have hi := hx_init ⟨vtx5 (initBit u), initBit_vtx5' u⟩
    dsimp only [xd]; rw [hi]
    have hne1 : d ≠ 1 := by omega
    simp only [a, PowerSeries.coeff_C_mul, PowerSeries.coeff_X, ite_eq_right hne1, mul_zero]
  let Fval (i : Fin 5) (side : Bool) : K :=
    eval (faceEval (linSolTorus r e) i side) (homogSqPart d P)
  have hxd_face : ∀ (i : Fin 5) (b : Bool),
      (∑ v : Fin 16, segreGrad r v * xd (insertBit v i b)) + Fval i b = 0 := by
    intro i b
    have hdf := hface_coeff d i b
    rw [← sum_homogSqPart_of_multiaffine hP, hcard16, eval₂_sum, map_sum] at hdf
    by_cases hd16 : d ≤ 16
    · have h1d : ({1, d} : Finset ℕ) ⊆ Finset.range 17 := by
        intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rw [Finset.mem_range]; omega
      rw [← Finset.sum_subset h1d] at hdf
      · rw [Finset.sum_pair (by omega), hlin_part d i b,
          coeff_homogSqPart_eq P d _ (fun v ↦ hx_const _)] at hdf
        have heval : eval (fun v ↦ PowerSeries.coeff 1 (x (Fin.insertNth i b v))) (homogSqPart d P) =
            Fval i b := by
          refine congrArg (fun f ↦ eval f (homogSqPart d P)) (funext fun v ↦ ?_)
          unfold faceEval
          have hv : Fin.insertNth i b v = vtx5 (insertBit (vtxBit v) i b) := by
            rw [vtx_insertBit_eq', vtx_vtxBit]
          rw [hv]; exact hx1_eq _
        rwa [heval] at hdf
      · intro k _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · rw [hhom0, eval₂_zero, map_zero]
        · by_cases hkd : k < d
          · rw [hlow_zero k (by omega) hkd, eval₂_zero, map_zero]
          · exact coeff_homogSqPart_gt P k d _ (fun v ↦ hx_const _) (by omega)
    · -- `d > 16`: `homogSqPart d P = 0`!
      have hFd0 : homogSqPart d P = 0 := by
        unfold homogSqPart
        refine Finset.sum_eq_zero fun S hS ↦ ?_
        have hcard := (Finset.mem_powersetCard.mp hS).2
        have hle : S.card ≤ 16 := (Finset.card_le_univ S).trans (by rw [hcard16])
        omega
      rw [Finset.sum_eq_single 1] at hdf
      · rw [hlin_part d i b] at hdf
        simpa [Fval, hFd0] using hdf
      · intro k hk hne1
        rw [Finset.mem_range] at hk
        rcases Nat.eq_zero_or_pos k with rfl | hpos
        · rw [hhom0, eval₂_zero, map_zero]
        · rw [hlow_zero k (by omega) (by omega), eval₂_zero, map_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  -- Lower faces: `xd (insertBit 15 j false) = -Fval j false`
  have hxd_low : ∀ j : Fin 5, xd (insertBit 15 j false) = -Fval j false := by
    intro j
    have hf := hxd_face j false
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (15 : Fin 16)), segreGrad_top, one_mul] at hf
    have hrest : ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15, segreGrad r v * xd (insertBit v j false) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp (lower_of_ne_top' j v (Finset.ne_of_mem_erase hv))
      rw [← (initIdxOpt_some_iff _ _).mp hidx, hxd_init idx, mul_zero]
    rw [hrest, add_zero] at hf
    linear_combination hf
  -- Upper faces: `xd 31 = -Fval i true + ∑ m : Fin 4, r m * Fval (i.succAbove m) false`
  have hxd_up : ∀ i : Fin 5,
      xd 31 = -Fval i true + ∑ m : Fin 4, r m * Fval (i.succAbove m) false := by
    intro i
    have hf := hxd_face i true
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (15 : Fin 16)), segreGrad_top, one_mul,
      insertBit_top_true'] at hf
    have hsub : Finset.univ.image lagIdx ⊆ (Finset.univ : Finset (Fin 16)).erase 15 := by
      intro v hv
      obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hv
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      revert m; decide
    have hrest : ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15, segreGrad r v * xd (insertBit v i true) =
        -∑ m : Fin 4, r m * Fval (i.succAbove m) false := by
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_image (fun a _ b _ h ↦ lagIdx_injective' h), ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have ⟨hnone, hne31, hmiss⟩ := lagIdx_not_init' i m
        rw [w4_eq_insertBit_top' _ hnone hne31, hmiss, hxd_low, segreGrad_lagIdx]
        ring
      · intro v hv hnot
        have hnl : ∀ m : Fin 4, v ≠ lagIdx m := fun m h ↦
          hnot (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, h.symm⟩)
        obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp (init_of_ne_lagIdx' i v (Finset.ne_of_mem_erase hv) hnl)
        rw [← (initIdxOpt_some_iff _ _).mp hidx, hxd_init idx, mul_zero]
    rw [hrest] at hf
    linear_combination hf
  have hdiff := (hxd_up face.castSucc).symm.trans (hxd_up face.succ)
  have hsum_diff : (∑ m : Fin 4, r m * Fval (face.castSucc.succAbove m) false) -
      (∑ m : Fin 4, r m * Fval (face.succ.succAbove m) false) =
      r face * (Fval face.succ false - Fval face.castSucc false) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single face]
    · have h1 : face.castSucc.succAbove face = face.succ := by simp [Fin.succAbove]
      have h2 : face.succ.succAbove face = face.castSucc := by simp [Fin.succAbove]
      rw [h1, h2]; ring
    · intro m _ hne
      have hsame_all : ∀ (f m' : Fin 4), m' ≠ f → f.succ.succAbove m' = f.castSucc.succAbove m' := by decide
      rw [hsame_all face m hne, sub_self]
    · intro h; exact absurd (Finset.mem_univ face) h
  unfold consecDefect
  change Fval face.castSucc true - Fval face.succ true +
    r face * (Fval face.castSucc false - Fval face.succ false) = 0
  linear_combination -hdiff + hsum_diff

/-! ## 4. Adjacent-pair linear 5-cube solutions `adjSol r j b` and directional lowering -/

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

/-- For every `i : Fin 5` and `side : Bool`, `adjSol r j b` satisfies the linear face equation
`∑ v, segreGrad r v * adjSol r j b (insertBit v i side) = 0`. -/
theorem adjSol_face {K : Type*} [CommRing K] (r : Fin 4 → K) (j : Fin 4) (b : Fin 3 → Bool)
    (i : Fin 5) (side : Bool) :
    ∑ v : Fin 16, segreGrad r v * adjSol r j b (insertBit v i side) = 0 := by
  let flipJ : Fin 16 → Fin 16 := fun v ↦ vtxBit (Function.update (vtx v) j (!(vtx v j)))
  have hflip_invol : ∀ v : Fin 16, flipJ (flipJ v) = v := by
    intro v; simp only [flipJ, vtx_vtxBit, Function.update_self, Function.update_idem,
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
    intro v hv
    unfold segreGrad
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
        ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    simp only [hv, Bool.false_eq_true, ite_false, flipJ, vtx_vtxBit, Function.update_self,
      Bool.not_false, ite_true, one_mul]
    congr 1
    refine Finset.prod_congr rfl fun m hm ↦ ?_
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
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      simp [flipJ, vtx_vtxBit, hv]
    · intro v1 _ v2 _ h
      have := congrArg flipJ h; rwa [hflip_invol, hflip_invol] at this
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨flipJ v, ?_, hflip_invol v⟩
      simp [flipJ, vtx_vtxBit, hv]
    · intro _ _; rfl
  rw [htrue, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun v hv ↦ ?_
  have hv0 : vtx v j = false := (Finset.mem_filter.mp hv).2
  have ⟨hc0, hc1, hc2, hexp⟩ := hcoord v
  have hadj_flip : adjSol r j b (insertBit (flipJ v) i side) =
      (-r j) * adjSol r j b (insertBit v i side) := by
    unfold adjSol
    dsimp only
    rw [← hc0, ← hc1, ← hc2]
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

/-! ## 5. Directional derivative lowering (`Δ_w F`) -/

/-- Directional derivative `Δ_w F = ∑_v w_v ∂_{X_v} F`. -/
noncomputable def dirDeriv {K : Type*} [CommRing K] (w : Vertex 4 → K)
    (F : MvPolynomial (Vertex 4) K) : MvPolynomial (Vertex 4) K :=
  ∑ v : Vertex 4, C (w v) * pderiv v F

private theorem eval_poly_dirShift {σ K : Type*} [CommRing K] (x w : σ → K) (s : K)
    (F : MvPolynomial σ K) :
    Polynomial.eval s (eval₂ Polynomial.C (fun v ↦ Polynomial.C (x v) + Polynomial.C (w v) * Polynomial.X) F) =
      eval (fun v ↦ x v + s * w v) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [eval₂_add, map_add, ihp, ihq]
  | mul_X p v ihp => simp [eval₂_mul, map_mul, ihp]; ring

private theorem coeff_zero_poly_dirShift {σ K : Type*} [CommRing K] (x w : σ → K)
    (F : MvPolynomial σ K) :
    (eval₂ Polynomial.C (fun v ↦ Polynomial.C (x v) + Polynomial.C (w v) * Polynomial.X) F).coeff 0 =
      eval x F := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_poly_dirShift]; simp

private theorem coeff_one_poly_dirShift {K : Type*} [CommRing K] (x w : Vertex 4 → K)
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
      ← mul_assoc, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, coeff_zero_poly_dirShift, ihp]
    have hpd : dirDeriv w (p * X v) = dirDeriv w p * X v + C (w v) * p := by
      unfold dirDeriv
      simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, mul_add, Finset.sum_add_distrib]
      rw [add_comm]
      congr 1
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ ↦ by ring
      · rw [Finset.sum_eq_single v]
        · simp [Pi.single_eq_same]
        · intro u _ huv; simp [Pi.single_eq_of_ne (Ne.symm huv)]
        · intro h; exact absurd (Finset.mem_univ v) h
    rw [hpd, map_add, map_mul, map_mul, eval_C, eval_X]; ring

/-- Directional lowering of `consecDefect r F = 0` along ANY linear 5-cube solution `y = linSolTorus r e_y`! -/
theorem consecDefect_dirDeriv_of_zero {K : Type*} [Field K] [Infinite K]
    {r : Fin 4 → K} {F : MvPolynomial (Vertex 4) K}
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r F e face = 0)
    (ey : Fin 26 → K) (e : Fin 26 → K) (face : Fin 4) :
    let x := linSolTorus r e
    let y := linSolTorus r ey
    eval (faceEval x face.castSucc true) (dirDeriv (faceEval y face.castSucc true) F) -
    eval (faceEval x face.succ true) (dirDeriv (faceEval y face.succ true) F) +
    r face * (eval (faceEval x face.castSucc false) (dirDeriv (faceEval y face.castSucc false) F) -
              eval (faceEval x face.succ false) (dirDeriv (faceEval y face.succ false) F)) = 0 := by
  classical
  intro x y
  let sh (i : Fin 5) (side : Bool) : Polynomial K :=
    eval₂ Polynomial.C (fun v ↦ Polynomial.C (faceEval x i side v) +
      Polynomial.C (faceEval y i side v) * Polynomial.X) F
  let poly : Polynomial K :=
    sh face.castSucc true - sh face.succ true +
      Polynomial.C (r face) * (sh face.castSucc false - sh face.succ false)
  have hvanish : ∀ s : K, Polynomial.eval s poly = 0 := by
    intro s
    simp only [poly, sh, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, eval_poly_dirShift]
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
    coeff_one_poly_dirShift] using hc1

/-- Clean `L`-face equality from `adjSol r j b`: if `adjSol` vanishes on `U_k, U_{k+1}` and agrees on
`L_k, L_{k+1}` with weight `w`, and `r k ≠ 0`, then `dirDeriv w F` agrees on `L_k` and `L_{k+1}`! -/
theorem dirDeriv_L_faceEq {K : Type*} [Field K] [Infinite K]
    {r : Fin 4 → K} {F : MvPolynomial (Vertex 4) K}
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r F e face = 0)
    (j : Fin 4) (b : Fin 3 → Bool) (k : Fin 4) (hrk : r k ≠ 0)
    (hu0 : ∀ v : Vertex 4, faceEval (adjSol r j b) k.castSucc true v = 0)
    (hu1 : ∀ v : Vertex 4, faceEval (adjSol r j b) k.succ true v = 0)
    (hl : faceEval (adjSol r j b) k.castSucc false = faceEval (adjSol r j b) k.succ false)
    (e : Fin 26 → K) :
    let w := faceEval (adjSol r j b) k.castSucc false
    eval (faceEval (linSolTorus r e) k.castSucc false) (dirDeriv w F) =
      eval (faceEval (linSolTorus r e) k.succ false) (dirDeriv w F) := by
  intro w
  have h0 := consecDefect_dirDeriv_of_zero hdef (fun a ↦ adjSol r j b (initBit a)) e k
  dsimp only at h0
  rw [← adjSol_eq_linSolTorus r j b] at h0
  have hdu0 : dirDeriv (faceEval (adjSol r j b) k.castSucc true) F = 0 := by
    unfold dirDeriv; exact Finset.sum_eq_zero fun v _ ↦ by rw [hu0 v, map_zero, zero_mul]
  have hdu1 : dirDeriv (faceEval (adjSol r j b) k.succ true) F = 0 := by
    unfold dirDeriv; exact Finset.sum_eq_zero fun v _ ↦ by rw [hu1 v, map_zero, zero_mul]
  rw [hdu0, hdu1, map_zero, map_zero, sub_self, zero_add, ← hl] at h0
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hrk)

/-- Clean `U`-face equality from `adjSol r j b`: if `adjSol` vanishes on `L_k, L_{k+1}` and agrees on
`U_k, U_{k+1}` with weight `w`, then `dirDeriv w F` agrees on `U_k` and `U_{k+1}`! -/
theorem dirDeriv_U_faceEq {K : Type*} [Field K] [Infinite K]
    {r : Fin 4 → K} {F : MvPolynomial (Vertex 4) K}
    (hdef : ∀ (e : Fin 26 → K) (face : Fin 4), consecDefect r F e face = 0)
    (j : Fin 4) (b : Fin 3 → Bool) (k : Fin 4)
    (hl0 : ∀ v : Vertex 4, faceEval (adjSol r j b) k.castSucc false v = 0)
    (hl1 : ∀ v : Vertex 4, faceEval (adjSol r j b) k.succ false v = 0)
    (hu : faceEval (adjSol r j b) k.castSucc true = faceEval (adjSol r j b) k.succ true)
    (e : Fin 26 → K) :
    let w := faceEval (adjSol r j b) k.castSucc true
    eval (faceEval (linSolTorus r e) k.castSucc true) (dirDeriv w F) =
      eval (faceEval (linSolTorus r e) k.succ true) (dirDeriv w F) := by
  intro w
  have h0 := consecDefect_dirDeriv_of_zero hdef (fun a ↦ adjSol r j b (initBit a)) e k
  dsimp only at h0
  rw [← adjSol_eq_linSolTorus r j b] at h0
  have hdl0 : dirDeriv (faceEval (adjSol r j b) k.castSucc false) F = 0 := by
    unfold dirDeriv; exact Finset.sum_eq_zero fun v _ ↦ by rw [hl0 v, map_zero, zero_mul]
  have hdl1 : dirDeriv (faceEval (adjSol r j b) k.succ false) F = 0 := by
    unfold dirDeriv; exact Finset.sum_eq_zero fun v _ ↦ by rw [hl1 v, map_zero, zero_mul]
  rw [hdl0, hdl1, map_zero, map_zero, sub_self, mul_zero, add_zero, ← hu] at h0
  exact sub_eq_zero.mp h0

/-! ## 6. Condition 1 (and Condition 2) for `L`-face and `U`-face equalities -/

private theorem segreGrad_ne_zero {K : Type*} [Field K] {r : Fin 4 → K}
    (hr : ∀ i : Fin 4, r i ≠ 0) (v : Fin 16) : segreGrad r v ≠ 0 := by
  unfold segreGrad
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  split_ifs
  · exact one_ne_zero
  · exact hr i

private theorem init_insertBit_k_false (k : Fin 4) (v : Fin 16) (hv : v ≠ 15) :
    ∃ a : Fin 26, insertBit v k.castSucc false = initBit a := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (lower_of_ne_top' k.castSucc v hv)
  exact ⟨a, ((initIdxOpt_some_iff _ _).mp ha).symm⟩

private theorem insertBit_false_ne_of_ne (i : Fin 5) {u v : Fin 16} (huv : u ≠ v) :
    insertBit u i false ≠ insertBit v i false := by
  intro h
  have := congrArg vtx5 h
  rw [vtx_insertBit_eq', vtx_insertBit_eq'] at this
  apply huv; apply vtxEquiv.injective
  change vtx u = vtx v; funext m
  have hm := congrFun this (i.succAbove m)
  simpa using hm

/-- On `L_k`, any vertex `u < 15` with `vtx u k = true` is an initial vertex that does NOT appear
in ANY initial vertex of `L_{k+1}`! -/
private theorem insertBit_k_false_not_in_L_succ (k : Fin 4) (u : Fin 16)
    (hu1 : vtx u k = true) (v : Fin 16) :
    insertBit u k.castSucc false ≠ insertBit v k.succ false := by
  intro h
  have h1 := congrArg (fun w ↦ vtx5 w k.succ) h
  rw [vtx_insertBit_eq', vtx_insertBit_eq', Fin.insertNth_apply_same,
    show k.succ = k.castSucc.succAbove k by simp [Fin.succAbove],
    Fin.insertNth_apply_succAbove, hu1] at h1
  exact Bool.noConfusion h1

/-- Extract the symbolic polynomial `G(faceEval (linSolTorus r X) i false) ∈ MvPolynomial (Fin 26) K`. -/
private noncomputable def evalOnLowerPoly {K : Type*} [CommRing K] (r : Fin 4 → K)
    (i : Fin 5) (G : MvPolynomial (Vertex 4) K) : MvPolynomial (Fin 26) K :=
  aeval (fun v : Vertex 4 ↦
    let u := vtxBit v
    if u = 15 then
      -∑ w ∈ (Finset.univ : Finset (Fin 16)).erase 15,
        C (segreGrad r w) * match initIdxOpt (insertBit w i false) with | some a => X a | none => 0
    else
      match initIdxOpt (insertBit u i false) with | some a => X a | none => 0) G

private theorem eval_evalOnLowerPoly {K : Type*} [CommRing K] (r : Fin 4 → K)
    (i : Fin 5) (G : MvPolynomial (Vertex 4) K) (e : Fin 26 → K) :
    eval e (evalOnLowerPoly r i G) = eval (faceEval (linSolTorus r e) i false) G := by
  have hX : ∀ v : Vertex 4,
      eval e (if vtxBit v = 15 then
        -∑ w ∈ (Finset.univ : Finset (Fin 16)).erase 15,
          C (segreGrad r w) * match initIdxOpt (insertBit w i false) with | some a => X a | none => 0
      else
        match initIdxOpt (insertBit (vtxBit v) i false) with | some a => X a | none => 0) =
      faceEval (linSolTorus r e) i false v := by
    intro v
    unfold faceEval
    by_cases hv : vtxBit v = 15
    · rw [ite_eq_left hv, hv]
      have h15 : linSolTorus r e (insertBit 15 i false) = L1 r e i := by
        have hnone : initIdxOpt (insertBit 15 i false) = none := by
          rw [← insertBitFast_eq, ← initIdxOptFast_eq]; revert i; decide +kernel
        have hne : insertBit 15 i false ≠ 31 := by
          rw [← insertBitFast_eq]; revert i; decide +kernel
        have hmiss : missBit (insertBit 15 i false) = i := by
          rw [← missBitFast_eq _ hne hnone, ← insertBitFast_eq]; revert i; decide +kernel
        unfold linSolTorus z1Val
        rw [hnone, ite_eq_right hne, hmiss]
      rw [h15]; unfold L1
      simp only [map_neg, map_sum, map_mul, eval_C]
      congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
      cases initIdxOpt (insertBit w i false) <;> simp
    · rw [ite_eq_right hv]
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (lower_of_ne_top' i (vtxBit v) hv)
      rw [ha, eval_X, ← (initIdxOpt_some_iff _ _).mp ha, linSolTorus_init]
  unfold evalOnLowerPoly
  induction G using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p v hp => rw [map_mul, map_mul, map_mul, aeval_X, eval_X, hp, hX v]

private theorem evalOnLowerPoly_eq_of_faceEq {K : Type*} [Field K] [Infinite K]
    {r : Fin 4 → K} {G : MvPolynomial (Vertex 4) K} {k : Fin 4}
    (hfeq : ∀ e : Fin 26 → K,
      eval (faceEval (linSolTorus r e) k.castSucc false) G =
      eval (faceEval (linSolTorus r e) k.succ false) G) :
    evalOnLowerPoly r k.castSucc G = evalOnLowerPoly r k.succ G := by
  apply MvPolynomial.funext
  intro e
  rw [eval_evalOnLowerPoly, eval_evalOnLowerPoly]
  exact hfeq e

/-- The variable `a_u` corresponding to `insertBit u k.castSucc false` (`vtx u k = true`, `u < 15`)
does NOT appear in `evalOnLowerPoly r k.succ G`. -/
private theorem degreeOf_evalOnLowerPoly_succ_eq_zero {K : Type*} [Field K] (r : Fin 4 → K)
    (k : Fin 4) (G : MvPolynomial (Vertex 4) K) (u : Fin 16) (_hu15 : u ≠ 15) (huk : vtx u k = true)
    (a : Fin 26) (ha : initIdxOpt (insertBit u k.castSucc false) = some a) :
    (evalOnLowerPoly r k.succ G).degreeOf a = 0 := by
  have hne_all : ∀ w : Fin 16, initIdxOpt (insertBit w k.succ false) ≠ some a := by
    intro w heq
    have h1 := (initIdxOpt_some_iff _ _).mp ha
    have h2 := (initIdxOpt_some_iff _ _).mp heq
    exact insertBit_k_false_not_in_L_succ k u huk w (h1.symm.trans h2)
  unfold evalOnLowerPoly
  induction G using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    rw [map_add]
    exact Nat.eq_zero_of_le_zero ((degreeOf_add_le a _ _).trans (max_le (hp.le) (hq.le)))
  | mul_X p v hp =>
    rw [map_mul, aeval_X]
    have hXv : (if vtxBit v = 15 then
        -∑ w ∈ (Finset.univ : Finset (Fin 16)).erase 15,
          C (segreGrad r w) * match initIdxOpt (insertBit w k.succ false) with | some b => X b | none => 0
      else
        match initIdxOpt (insertBit (vtxBit v) k.succ false) with | some b => X b | none => 0).degreeOf a = 0 := by
      split_ifs
      · rw [degreeOf_neg]
        apply Nat.eq_zero_of_le_zero
        refine (degreeOf_sum_le a _ _).trans (Finset.sup_le fun w _ ↦ ?_)
        refine (degreeOf_C_mul_le _ _ _).trans ?_
        cases hopt : initIdxOpt (insertBit w k.succ false) with
        | none => simp
        | some b =>
          have hba : b ≠ a := fun h ↦ hne_all w (h ▸ hopt)
          rw [degreeOf_X]; simp [hba.symm]
      · cases hopt : initIdxOpt (insertBit (vtxBit v) k.succ false) with
        | none => simp
        | some b =>
          have hba : b ≠ a := fun h ↦ hne_all (vtxBit v) (h ▸ hopt)
          rw [degreeOf_X]; simp [hba.symm]
    exact Nat.eq_zero_of_le_zero ((degreeOf_mul_le a _ _).trans (by rw [hp, hXv]))

set_option maxRecDepth 20000 in
/-- **Condition 1 for `L`-face equality (`G(L_k) = G(L_{k+1})`):**
For any `r ∈ (Kˣ)⁴` and any multiaffine `G` (i.e. `∀ v, G.degreeOf v ≤ 1`), if
`G(L_k) = G(L_{k+1})` identically in `e : Fin 26 → K`, then `G.coeff (sqExp S) = 0`
for EVERY `S : Finset (Vertex 4)` containing at least two vertices with `v k = true`! -/
theorem cond1_L_of_faceEq {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {G : MvPolynomial (Vertex 4) K} (hGma : ∀ v, G.degreeOf v ≤ 1)
    {k : Fin 4}
    (hfeq : ∀ e : Fin 26 → K,
      eval (faceEval (linSolTorus r e) k.castSucc false) G =
      eval (faceEval (linSolTorus r e) k.succ false) G)
    {S : Finset (Vertex 4)}
    (hbad : 2 ≤ (S.filter fun v ↦ v k = true).card) :
    G.coeff (sqExp S) = 0 := by
  classical
  have : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hpeq : evalOnLowerPoly r k.castSucc G = evalOnLowerPoly r k.succ G :=
    evalOnLowerPoly_eq_of_faceEq hfeq
  -- Map each `v ∈ Vertex 4` (`v ≠ top4V`) to its unique initial index `idxL v : Fin 26` on `L_k`.
  let idxL (v : Vertex 4) : Fin 26 :=
    match initIdxOpt (insertBit (vtxBit v) k.castSucc false) with | some a => a | none => 0
  have hidxL_spec : ∀ v : Vertex 4, v ≠ top4V →
      initIdxOpt (insertBit (vtxBit v) k.castSucc false) = some (idxL v) := by
    intro v hv
    have hv15 : vtxBit v ≠ 15 := fun h ↦ hv (by rw [← vtx_vtxBit v, h, vtx_top])
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (lower_of_ne_top' k.castSucc (vtxBit v) hv15)
    simp [idxL, ha]
  have hidxL_inj : ∀ {u v : Vertex 4}, u ≠ top4V → v ≠ top4V → idxL u = idxL v → u = v := by
    intro u v hu hv heq
    have h1 := (initIdxOpt_some_iff _ _).mp (hidxL_spec u hu)
    have h2 := (initIdxOpt_some_iff _ _).mp (hidxL_spec v hv)
    rw [heq] at h1
    have hbit : vtxBit u = vtxBit v := by
      by_contra hne
      exact insertBit_false_ne_of_ne k.castSucc hne (h1.symm.trans h2)
    rw [← vtx_vtxBit u, ← vtx_vtxBit v, hbit]
  -- Explicit expansion of `evalOnLowerPoly r k.castSucc G` using `eq_sum_sqExp_of_multiaffine hGma`!
  let Llin : MvPolynomial (Fin 26) K :=
    -∑ w ∈ (Finset.univ : Finset (Fin 16)).erase 15, C (segreGrad r w) * X (idxL (vtx w))
  have hLlin_eq : (-∑ w ∈ (Finset.univ : Finset (Fin 16)).erase 15,
      C (segreGrad r w) * match initIdxOpt (insertBit w k.castSucc false) with | some a => X a | none => 0) =
      Llin := by
    refine congrArg Neg.neg (Finset.sum_congr (by ext w; simp) fun w hw ↦ ?_)
    have hw_top : vtx w ≠ top4V := fun h ↦ Finset.ne_of_mem_erase hw (by rw [← vtxBit_vtx w, h, ← vtx_top, vtxBit_vtx])
    have hsp := hidxL_spec (vtx w) hw_top
    rw [vtxBit_vtx] at hsp; rw [hsp]
  have hexp : evalOnLowerPoly r k.castSucc G =
      ∑ T : Finset (Vertex 4), C (G.coeff (sqExp T)) *
        (if top4V ∈ T then Llin * ∏ v ∈ T.erase top4V, X (idxL v)
         else ∏ v ∈ T, X (idxL v)) := by
    conv_lhs => rw [eq_sum_sqExp_of_multiaffine hGma]
    unfold evalOnLowerPoly
    rw [map_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [map_mul, aeval_C, algebraMap_eq, map_prod]
    congr 1
    by_cases htop : top4V ∈ T
    · rw [ite_eq_left htop, ← Finset.mul_prod_erase T _ htop]
      congr 1
      · have h15 : vtxBit top4V = 15 := by rw [← vtx_top, vtxBit_vtx]
        simp only [aeval_X, h15, ite_true, hLlin_eq]
      · refine Finset.prod_congr rfl fun v hv ↦ ?_
        have hne : v ≠ top4V := Finset.ne_of_mem_erase hv
        have hv15 : vtxBit v ≠ 15 := fun h ↦ hne (by rw [← vtx_vtxBit v, h, vtx_top])
        simp only [aeval_X, hv15, ite_false, hidxL_spec v hne]
    · rw [ite_eq_right htop]
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hne : v ≠ top4V := fun h ↦ htop (h ▸ hv)
      have hv15 : vtxBit v ≠ 15 := fun h ↦ hne (by rw [← vtx_vtxBit v, h, vtx_top])
      simp only [aeval_X, hv15, ite_false, hidxL_spec v hne]
  -- Helper: for any `u ≠ top4V` with `u k = true`, `coeff m (evalOnLowerPoly r k.castSucc G) = 0`
  -- whenever `m (idxL u) ≥ 1`!
  have hcoeff_zero_of_pos : ∀ (u : Vertex 4), u ≠ top4V → u k = true →
      ∀ (m : Fin 26 →₀ ℕ), 1 ≤ m (idxL u) →
        (evalOnLowerPoly r k.castSucc G).coeff m = 0 := by
    intro u hu huk m hm
    rw [hpeq]
    have hu15 : vtxBit u ≠ 15 := fun h ↦ hu (by rw [← vtx_vtxBit u, h, vtx_top])
    have huk' : vtx (vtxBit u) k = true := by rwa [vtx_vtxBit]
    have hdeg0 := degreeOf_evalOnLowerPoly_succ_eq_zero r k G (vtxBit u) hu15 huk' (idxL u) (hidxL_spec u hu)
    by_contra hne
    have hmem : m ∈ (evalOnLowerPoly r k.succ G).support := mem_support_iff.mpr hne
    have hle := monomial_le_degreeOf (idxL u) hmem
    omega
  -- Helper: `∏ v ∈ U, X (idxL v) = monomial (∑ v ∈ U, Finsupp.single (idxL v) 1) 1`
  let sqIdx (U : Finset (Vertex 4)) : Fin 26 →₀ ℕ := ∑ v ∈ U, Finsupp.single (idxL v) 1
  have hprod_eq_mon : ∀ U : Finset (Vertex 4),
      (∏ v ∈ U, (X (idxL v) : MvPolynomial (Fin 26) K)) = monomial (sqIdx U) 1 := by
    intro U
    induction U using Finset.induction_on with
    | empty => simp [sqIdx]
    | @insert v U hv ih =>
      rw [Finset.prod_insert hv, ih, X, monomial_mul_monomial, mul_one]
      dsimp only [sqIdx]
      rw [Finset.sum_insert hv]
  have hsqIdx_apply : ∀ (U : Finset (Vertex 4)), (∀ v ∈ U, v ≠ top4V) → ∀ u : Vertex 4, u ≠ top4V →
      sqIdx U (idxL u) = if u ∈ U then 1 else 0 := by
    intro U hU u hu
    simp only [sqIdx, Finsupp.finsetSum_apply, Finsupp.single_apply]
    by_cases hmem : u ∈ U
    · rw [ite_eq_left hmem, Finset.sum_eq_single u]
      · simp
      · intro v hv hvu
        have hne : idxL v ≠ idxL u := fun h ↦ hvu (hidxL_inj (hU v hv) hu h)
        simp [hne]
      · intro h; exact absurd hmem h
    · rw [ite_eq_right hmem]
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hne : idxL v ≠ idxL u := fun h ↦ hmem (hidxL_inj (hU v hv) hu h ▸ hv)
      simp [hne]
  -- Case 1: prove `G.coeff (sqExp T) = 0` for EVERY `T` with `top4V ∈ T` and some `u ∈ T.erase top4V` with `u k = true`!
  have hcase1 : ∀ (T : Finset (Vertex 4)) (u : Vertex 4),
      top4V ∈ T → u ∈ T.erase top4V → u k = true → G.coeff (sqExp T) = 0 := by
    intro T u htop hu huk
    have hu_ne : u ≠ top4V := Finset.ne_of_mem_erase hu
    let m : Fin 26 →₀ ℕ := Finsupp.single (idxL u) 1 + sqIdx (T.erase top4V)
    have hm_pos : 1 ≤ m (idxL u) := by
      simp only [m, Finsupp.add_apply, Finsupp.single_apply, ite_true]
      omega
    have h0 := hcoeff_zero_of_pos u hu_ne huk m hm_pos
    rw [hexp, coeff_sum] at h0
    -- Compute each term's coeff at `m`!
    -- Notice `m (idxL u) = 2`! So NO term with `top4V ∉ T'` (which has all exponents ≤ 1) can match `m`!
    -- And among terms with `top4V ∈ T'`, ONLY `T' = T` and `w = vtxBit u` can match `m`!
    have hm_u2 : m (idxL u) = 2 := by
      have h1 := hsqIdx_apply (T.erase top4V) (fun v hv ↦ Finset.ne_of_mem_erase hv) u hu_ne
      simp only [m, Finsupp.add_apply, Finsupp.single_apply, ite_true, h1, hu]
    have hterm : ∀ T' : Finset (Vertex 4),
        (C (G.coeff (sqExp T')) *
          (if top4V ∈ T' then Llin * ∏ v ∈ T'.erase top4V, X (idxL v)
           else ∏ v ∈ T', X (idxL v))).coeff m =
        if T' = T then -segreGrad r (vtxBit u) * G.coeff (sqExp T) else 0 := by
      intro T'
      rw [coeff_C_mul]
      by_cases hT' : top4V ∈ T'
      · rw [ite_eq_left hT', hprod_eq_mon]
        simp only [Llin, neg_mul, Finset.sum_mul, coeff_neg, coeff_sum, mul_assoc, coeff_C_mul]
        have hinner : ∀ w ∈ (Finset.univ : Finset (Fin 16)).erase 15,
            segreGrad r w * (X (idxL (vtx w)) * monomial (sqIdx (T'.erase top4V)) (1 : K)).coeff m =
            if w = vtxBit u ∧ T' = T then segreGrad r (vtxBit u) else 0 := by
          intro w hw
          have hmon : (X (idxL (vtx w)) * monomial (sqIdx (T'.erase top4V)) (1 : K)) =
              monomial (Finsupp.single (idxL (vtx w)) 1 + sqIdx (T'.erase top4V)) 1 := by
            rw [X, monomial_mul_monomial, mul_one]
          rw [hmon, coeff_monomial]
          by_cases hmeq : Finsupp.single (idxL (vtx w)) 1 + sqIdx (T'.erase top4V) = m
          · have hvw_ne : vtx w ≠ top4V := fun h ↦
              Finset.ne_of_mem_erase hw (by rw [← vtxBit_vtx w, h, ← vtx_top, vtxBit_vtx])
            have hwu : w = vtxBit u := by
              have hval := congrArg (fun f : Fin 26 →₀ ℕ ↦ f (idxL u)) hmeq
              rw [hm_u2, Finsupp.add_apply,
                hsqIdx_apply (T'.erase top4V) (fun v hv ↦ Finset.ne_of_mem_erase hv) u hu_ne] at hval
              have h1 : Finsupp.single (idxL (vtx w)) 1 (idxL u) = 1 := by
                split_ifs at hval <;> (simp only [Finsupp.single_apply] at hval ⊢; split_ifs at hval ⊢ <;> omega)
              have hidx_eq : idxL (vtx w) = idxL u := by
                by_contra hne; simp [hne] at h1
              have hv_eq : vtx w = u := hidxL_inj hvw_ne hu_ne hidx_eq
              rw [← hv_eq, vtxBit_vtx]
            subst hwu
            rw [vtx_vtxBit] at hmeq
            have hsq_eq : sqIdx (T'.erase top4V) = sqIdx (T.erase top4V) := add_left_cancel hmeq
            have hTeq : T' = T := by
              have herase : T'.erase top4V = T.erase top4V := by
                ext v
                by_cases hv : v = top4V
                · subst hv; simp
                · have hval := congrArg (fun f : Fin 26 →₀ ℕ ↦ f (idxL v)) hsq_eq
                  rw [hsqIdx_apply _ (fun x hx ↦ Finset.ne_of_mem_erase hx) v hv,
                      hsqIdx_apply _ (fun x hx ↦ Finset.ne_of_mem_erase hx) v hv] at hval
                  by_cases h1 : v ∈ T'.erase top4V <;> by_cases h2 : v ∈ T.erase top4V <;>
                    simp [h1, h2] at hval ⊢
              rw [← Finset.insert_erase hT', ← Finset.insert_erase htop, herase]
            simp [vtx_vtxBit, hTeq, m]
          · rw [ite_eq_right hmeq, mul_zero]
            symm; rw [ite_eq_right]
            rintro ⟨rfl, rfl⟩
            exact hmeq (by rw [vtx_vtxBit])
        rw [Finset.sum_congr rfl hinner]
        by_cases hEq : T' = T
        · subst hEq
          have hu15 : vtxBit u ∈ (Finset.univ : Finset (Fin 16)).erase 15 :=
            Finset.mem_erase.mpr ⟨fun h ↦ hu_ne (by rw [← vtx_vtxBit u, h, vtx_top]), Finset.mem_univ _⟩
          rw [Finset.sum_eq_single (vtxBit u)]
          · simp; ring
          · intro w _ hne; simp [hne]
          · intro h; exact absurd hu15 h
        · simp [hEq]
      · rw [ite_eq_right hT', hprod_eq_mon, coeff_monomial]
        have hne : sqIdx T' ≠ m := by
          intro heq
          have hval := congrArg (fun f : Fin 26 →₀ ℕ ↦ f (idxL u)) heq
          rw [hm_u2, hsqIdx_apply T' (fun v hv h ↦ hT' (h ▸ hv)) u hu_ne] at hval
          split_ifs at hval <;> omega
        have hTne : T' ≠ T := fun h ↦ hT' (h ▸ htop)
        simp [hne, hTne]
    rw [Finset.sum_congr rfl fun T' _ ↦ hterm T'] at h0
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h0
    have hgn : -segreGrad r (vtxBit u) ≠ 0 := neg_ne_zero.mpr (segreGrad_ne_zero hr (vtxBit u))
    exact (mul_eq_zero.mp h0).resolve_left hgn
  -- Now finish for `S`!
  by_cases htopS : top4V ∈ S
  · -- Since `2 ≤ (S.filter (· k = true)).card`, there is `u ∈ S` with `u ≠ top4V` and `u k = true`!
    have hex : ∃ u ∈ S.erase top4V, u k = true := by
      have hcard : 1 ≤ ((S.erase top4V).filter fun v ↦ v k = true).card := by
        have hsub : (S.filter fun v ↦ v k = true) ⊆ insert top4V ((S.erase top4V).filter fun v ↦ v k = true) := by
          intro v hv; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase] at hv ⊢
          by_cases hvt : v = top4V
          · left; exact hvt
          · right; exact ⟨⟨hvt, hv.1⟩, hv.2⟩
        have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
        omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hcard)
      exact ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
    obtain ⟨u, hu, huk⟩ := hex
    exact hcase1 S u htopS hu huk
  · -- Case 2: `top4V ∉ S`! Pick TWO distinct `u1, u2 ∈ S` with `u1 k = true`, `u2 k = true`!
    obtain ⟨u1, hu1f, u2, hu2f, hu12⟩ := Finset.one_lt_card.mp (by omega : 1 < (S.filter fun v ↦ v k = true).card)
    have hu1S : u1 ∈ S := (Finset.mem_filter.mp hu1f).1
    have hu1k : u1 k = true := (Finset.mem_filter.mp hu1f).2
    have hu2S : u2 ∈ S := (Finset.mem_filter.mp hu2f).1
    have hu2k : u2 k = true := (Finset.mem_filter.mp hu2f).2
    have hu1_ne : u1 ≠ top4V := fun h ↦ htopS (h ▸ hu1S)
    let m : Fin 26 →₀ ℕ := sqIdx S
    have hm_pos : 1 ≤ m (idxL u1) := by
      rw [hsqIdx_apply S (fun v hv h ↦ htopS (h ▸ hv)) u1 hu1_ne, ite_eq_left hu1S]
    have h0 := hcoeff_zero_of_pos u1 hu1_ne hu1k m hm_pos
    rw [hexp, coeff_sum] at h0
    -- Every term `T'` with `top4V ∈ T'` that could match `m = sqIdx S` has `T'.erase top4V ⊆ S` of size `|S| - 1`,
    -- so `T'.erase top4V` contains at least ONE of `u1, u2`, hence `G.coeff (sqExp T') = 0` by `hcase1`!
    have hterm : ∀ T' : Finset (Vertex 4),
        (C (G.coeff (sqExp T')) *
          (if top4V ∈ T' then Llin * ∏ v ∈ T'.erase top4V, X (idxL v)
           else ∏ v ∈ T', X (idxL v))).coeff m =
        if T' = S then G.coeff (sqExp S) else 0 := by
      intro T'
      rw [coeff_C_mul]
      by_cases hT' : top4V ∈ T'
      · have hneS : T' ≠ S := fun h ↦ htopS (h ▸ hT')
        rw [ite_eq_left hT', ite_eq_right hneS]
        by_cases hhit : u1 ∈ T'.erase top4V ∨ u2 ∈ T'.erase top4V
        · rcases hhit with h1 | h2
          · rw [hcase1 T' u1 hT' h1 hu1k, zero_mul]
          · rw [hcase1 T' u2 hT' h2 hu2k, zero_mul]
        · push Not at hhit
          -- Neither `u1` nor `u2` is in `T'.erase top4V`, so adding ONE variable `idxL (vtx w)` can hit at most
          -- ONE of `idxL u1, idxL u2`, contradicting `m (idxL u1) = 1 ∧ m (idxL u2) = 1`!
          rw [hprod_eq_mon]
          simp only [Llin, neg_mul, Finset.sum_mul, coeff_neg, coeff_sum, mul_assoc, coeff_C_mul]
          have hz : ∑ w ∈ (Finset.univ : Finset (Fin 16)).erase 15,
              segreGrad r w * (X (idxL (vtx w)) * monomial (sqIdx (T'.erase top4V)) (1 : K)).coeff m = 0 := by
            refine Finset.sum_eq_zero fun w hw ↦ ?_
            have hmon : (X (idxL (vtx w)) * monomial (sqIdx (T'.erase top4V)) (1 : K)) =
                monomial (Finsupp.single (idxL (vtx w)) 1 + sqIdx (T'.erase top4V)) 1 := by
              rw [X, monomial_mul_monomial, mul_one]
            rw [hmon, coeff_monomial, ite_eq_right, mul_zero]
            intro hmeq
            have hu2_ne : u2 ≠ top4V := fun h ↦ htopS (h ▸ hu2S)
            have hvw_ne : vtx w ≠ top4V := fun h ↦
              Finset.ne_of_mem_erase hw (by rw [← vtxBit_vtx w, h, ← vtx_top, vtxBit_vtx])
            have hv1 := congrArg (fun f : Fin 26 →₀ ℕ ↦ f (idxL u1)) hmeq
            have hv2 := congrArg (fun f : Fin 26 →₀ ℕ ↦ f (idxL u2)) hmeq
            rw [Finsupp.add_apply, hsqIdx_apply (T'.erase top4V) (fun v hv ↦ Finset.ne_of_mem_erase hv) u1 hu1_ne,
                ite_eq_right hhit.1, add_zero,
                hsqIdx_apply S (fun v hv h ↦ htopS (h ▸ hv)) u1 hu1_ne, ite_eq_left hu1S] at hv1
            rw [Finsupp.add_apply, hsqIdx_apply (T'.erase top4V) (fun v hv ↦ Finset.ne_of_mem_erase hv) u2 hu2_ne,
                ite_eq_right hhit.2, add_zero,
                hsqIdx_apply S (fun v hv h ↦ htopS (h ▸ hv)) u2 hu2_ne, ite_eq_left hu2S] at hv2
            have he1 : idxL (vtx w) = idxL u1 := by
              by_contra hne; simp [hne] at hv1
            have he2 : idxL (vtx w) = idxL u2 := by
              by_contra hne; simp [hne] at hv2
            exact hu12 (hidxL_inj hu1_ne hu2_ne (he1.symm.trans he2))
          rw [hz, neg_zero, mul_zero]
      · rw [ite_eq_right hT', hprod_eq_mon, coeff_monomial]
        by_cases hEq : T' = S
        · subst hEq; simp [m]
        · have hne : sqIdx T' ≠ m := by
            intro heq; apply hEq; ext v
            by_cases hv : v = top4V
            · subst hv; exact iff_of_false hT' htopS
            · have hval := congrArg (fun f : Fin 26 →₀ ℕ ↦ f (idxL v)) heq
              dsimp only [m] at hval
              rw [hsqIdx_apply T' (fun x hx h ↦ hT' (h ▸ hx)) v hv,
                  hsqIdx_apply S (fun x hx h ↦ htopS (h ▸ hx)) v hv] at hval
              by_cases h1 : v ∈ T' <;> by_cases h2 : v ∈ S <;>
                simp [h1, h2] at hval ⊢
          simp [hne, hEq]
    rw [Finset.sum_congr rfl fun T' _ ↦ hterm T'] at h0
    simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h0

/-! ### Antipodal duality (`r ↦ r⁻¹`) transferring `cond1_L_of_faceEq` to `U`-face equality! -/

private def anti16 (v : Fin 16) : Fin 16 := vtxBit (anti4V (vtx v))
private def anti32 (w : Fin 32) : Fin 32 := vtx5Bit (anti5V (vtx5 w))

private theorem anti16_invol (v : Fin 16) : anti16 (anti16 v) = v := by
  have : anti4V (anti4V (vtx v)) = vtx v := funext fun i ↦ Bool.not_not _
  simp only [anti16, vtx_vtxBit, this, vtxBit_vtx]

private theorem anti32_invol (w : Fin 32) : anti32 (anti32 w) = w := by
  have : anti5V (anti5V (vtx5 w)) = vtx5 w := funext fun i ↦ Bool.not_not _
  simp only [anti32, vtx5_vtx5Bit, this, vtx5Bit_vtx5]

private theorem anti32_insertBit (v : Fin 16) (i : Fin 5) (b : Bool) :
    anti32 (insertBit v i b) = insertBit (anti16 v) i (!b) := by
  suffices h : vtx5 (anti32 (insertBit v i b)) = vtx5 (insertBit (anti16 v) i (!b)) by
    simpa only [vtx5Bit_vtx5] using congrArg vtx5Bit h
  funext j
  simp only [anti32, vtx5_vtx5Bit, anti5V, vtx_insertBit_eq', anti16, vtx_vtxBit]
  refine Fin.succAboveCases i ?_ ?_ j
  · simp [Fin.insertNth_apply_same]
  · intro a; simp [Fin.insertNth_apply_succAbove, anti4V]

private theorem segreGrad_anti16 {K : Type*} [Field K] {r : Fin 4 → K}
    (hr : ∀ i : Fin 4, r i ≠ 0) (v : Fin 16) :
    segreGrad r (anti16 v) = (∏ i : Fin 4, r i) * segreGrad (fun i ↦ (r i)⁻¹) v := by
  unfold segreGrad
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hbit : vtx (anti16 v) i = !(vtx v i) := by simp [anti16, vtx_vtxBit, anti4V]
  rw [hbit]
  cases vtx v i
  · simp [mul_inv_cancel₀ (hr i)]
  · simp

set_option maxRecDepth 20000 in
/-- **Condition 1 for `U`-face equality (`G(U_k) = G(U_{k+1})`):**
Derived directly from `cond1_L_of_faceEq` via the antipodal involution `anti5V` and `r ↦ r⁻¹`! -/
theorem cond1_U_of_faceEq {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} (hr : ∀ i : Fin 4, r i ≠ 0)
    {G : MvPolynomial (Vertex 4) K} (hGma : ∀ v, G.degreeOf v ≤ 1)
    {k : Fin 4}
    (hfeq : ∀ e : Fin 26 → K,
      eval (faceEval (linSolTorus r e) k.castSucc true) G =
      eval (faceEval (linSolTorus r e) k.succ true) G)
    {S : Finset (Vertex 4)}
    (hbad : 2 ≤ (S.filter fun v ↦ v k = false).card) :
    G.coeff (sqExp S) = 0 := by
  classical
  let r' : Fin 4 → K := fun i ↦ (r i)⁻¹
  have hr' : ∀ i : Fin 4, r' i ≠ 0 := fun i ↦ inv_ne_zero (hr i)
  -- For any `e' : Fin 26 → K`, `w'(x) = linSolTorus r' e' (anti32 x)` solves ALL 10 linear faces for `r`!
  have hlin_all : ∀ (e' : Fin 26 → K) (i : Fin 5) (b : Bool),
      ∑ v : Fin 16, segreGrad r' v * linSolTorus r' e' (insertBit v i b) = 0 := by
    intro e' i b
    cases b
    · exact linSolTorus_lower_face r' e' i
    · -- Use `consecDefect_eq_zero_of_consistent5`? No, prove `linSolTorus_upper_face` directly via `T1`!
      -- Wait: even simpler! Every `i : Fin 5` satisfies `T1 r' e' i = T1 r' e' 0` by `CubeType.JetCert` or directly!
      -- Let's prove `linSolTorus_upper_face` cleanly by induction on `i`? Even simpler:
      -- `T1_eq_T1_zero` is ALREADY proved in `JetEngine.lean` (`T1_eq_T1_zero` / `linSolTorus` satisfies all upper faces)!
      -- Let's prove it directly in 10 lines using `Fin.succAbove`!
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (15 : Fin 16)), segreGrad_top, one_mul,
        insertBit_top_true']
      have hdiff : ∀ f : Fin 4,
          (∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
            segreGrad r' v * linSolTorus r' e' (insertBit v f.castSucc true)) =
          (∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
            segreGrad r' v * linSolTorus r' e' (insertBit v f.succ true)) := by
        intro f
        -- Compare `(insertBit v f.castSucc true)` vs `(insertBit v f.succ true)`:
        -- Split by `vtx v f = false` vs `vtx v f = true`!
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
        -- `∑_{v < 15} g_v x(U_f v) - ∑_{v < 15} g_v x(U_{f+1} v) = r'_f * (∑_u g_u x(L_{f+1} u) - ∑_u g_u x(L_f u)) = 0`!
        -- Wait: we only sum over `v ≠ 15` (all `v` with `vtx v f = false` have `v ≠ 15`!).
        have hsub : (∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
              segreGrad r' v * linSolTorus r' e' (insertBit v f.castSucc true)) -
            (∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
              segreGrad r' v * linSolTorus r' e' (insertBit v f.succ true)) =
            ∑ v ∈ Finset.univ.filter (fun v : Fin 16 ↦ vtx v f = false),
              segreGrad r' v * (linSolTorus r' e' (insertBit v f.castSucc true) -
                linSolTorus r' e' (insertBit v f.succ true)) := by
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
        -- Now relate the RHS to `r' f * (lower_face (f.succ) - lower_face (f.castSucc)) = 0`!
        have hLdiff : ∑ v ∈ Finset.univ.filter (fun v : Fin 16 ↦ vtx v f = false),
              segreGrad r' v * (linSolTorus r' e' (insertBit v f.castSucc true) -
                linSolTorus r' e' (insertBit v f.succ true)) =
            r' f * ((∑ u : Fin 16, segreGrad r' u * linSolTorus r' e' (insertBit u f.succ false)) -
                    (∑ u : Fin 16, segreGrad r' u * linSolTorus r' e' (insertBit u f.castSucc false))) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          have hEq_false : ∀ u : Fin 16, vtx u f = false →
              insertBit u f.succ false = insertBit u f.castSucc false := by
            intro u hu; rw [← insertBitFast_eq, ← insertBitFast_eq]
            have hall : ∀ (f' : Fin 4) (u' : Fin 16), vtx u' f' = false →
                insertBitFast u' f'.succ false = insertBitFast u' f'.castSucc false := by decide +kernel
            exact hall f u hu
          have hsub2 : Finset.univ.filter (fun u : Fin 16 ↦ vtx u f = true) ⊆ Finset.univ := Finset.subset_univ _
          rw [← Finset.sum_subset hsub2]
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
              have hsg : segreGrad r' v = r' f * segreGrad r' (vtxBit (Function.update (vtx v) f true)) := by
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
            segreGrad r' v * linSolTorus r' e' (insertBit v i true)) =
          (∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
            segreGrad r' v * linSolTorus r' e' (insertBit v 0 true)) := by
        fin_cases i
        · rfl
        · exact (hdiff 0).symm
        · exact (hdiff 1).symm.trans (hdiff 0).symm
        · exact (hdiff 2).symm.trans ((hdiff 1).symm.trans (hdiff 0).symm)
        · exact (hdiff 3).symm.trans ((hdiff 2).symm.trans ((hdiff 1).symm.trans (hdiff 0).symm))
      rw [heq0]
      have h0 := linSolTorus_upper0_face r' e'
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (15 : Fin 16)), segreGrad_top, one_mul,
        insertBit_top_true'] at h0
      exact h0
  -- Apply `cond1_L_of_faceEq` to `G' = rename anti4V G` at `r'`!
  let G' : MvPolynomial (Vertex 4) K := rename anti4V G
  have hG'ma : ∀ v, G'.degreeOf v ≤ 1 := by
    intro v
    have hG'eq : G' = ∑ T : Finset (Vertex 4),
        C (G.coeff (sqExp T)) * ∏ u ∈ T.image anti4V, X u := by
      change rename anti4V G = _
      conv_lhs => rw [eq_sum_sqExp_of_multiaffine hGma]
      rw [map_sum]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [map_mul, rename_C, map_prod]
      simp_rw [rename_X]
      rw [Finset.prod_image (fun a _ b _ h ↦ anti4V_bijective.1 h)]
    rw [hG'eq]
    refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun T _ ↦ ?_)
    exact (degreeOf_C_mul_le _ _ _).trans (degreeOf_prod_X_le_one _ v)
  have hfeq' : ∀ e' : Fin 26 → K,
      eval (faceEval (linSolTorus r' e') k.castSucc false) G' =
      eval (faceEval (linSolTorus r' e') k.succ false) G' := by
    intro e'
    let w : Fin 32 → K := fun x ↦ linSolTorus r' e' (anti32 x)
    have hw_face : ∀ (i : Fin 5) (b : Bool),
        ∑ v : Fin 16, segreGrad r v * w (insertBit v i b) = 0 := by
      intro i b
      have hbij : ∑ v : Fin 16, segreGrad r v * w (insertBit v i b) =
          ∑ u : Fin 16, segreGrad r (anti16 u) * w (insertBit (anti16 u) i b) := by
        refine (Fintype.sum_bijective anti16 (Function.Involutive.bijective anti16_invol) _ _ (fun _ ↦ rfl)).symm
      rw [hbij]
      have hterm : ∀ u : Fin 16,
          segreGrad r (anti16 u) * w (insertBit (anti16 u) i b) =
            (∏ m : Fin 4, r m) * (segreGrad r' u * linSolTorus r' e' (insertBit u i (!b))) := by
        intro u
        dsimp only [w]
        rw [segreGrad_anti16 hr u, anti32_insertBit, anti16_invol, mul_assoc]
      rw [Finset.sum_congr rfl fun u _ ↦ hterm u, ← Finset.mul_sum, hlin_all e' i (!b), mul_zero]
    have hw_eq : w = linSolTorus r (fun a ↦ w (initBit a)) :=
      linSolTorus_unique (fun j ↦ hw_face j false) (hw_face 0 true)
    have hU_eq (j : Fin 5) :
        eval (faceEval (linSolTorus r' e') j false) G' =
        eval (faceEval (linSolTorus r (fun a ↦ w (initBit a))) j true) G := by
      change eval (faceEval (linSolTorus r' e') j false) (rename anti4V G) = _
      rw [eval_rename]
      refine congrArg (fun f ↦ eval f G) (funext fun v ↦ ?_)
      simp only [Function.comp_apply, faceEval]
      rw [← hw_eq]
      dsimp only [w]
      have h1 : anti32 (insertBit (vtxBit v) j true) = insertBit (vtxBit (anti4V v)) j false := by
        rw [anti32_insertBit]; simp [anti16, vtx_vtxBit]
      rw [h1]
    rw [hU_eq k.castSucc, hU_eq k.succ]
    exact hfeq _
  let S' : Finset (Vertex 4) := S.image anti4V
  have hbad' : 2 ≤ (S'.filter fun v ↦ v k = true).card := by
    have hbij : (S'.filter fun v ↦ v k = true) = (S.filter fun v ↦ v k = false).image anti4V := by
      ext v; simp only [S', Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨u, hu, rfl⟩, hvk⟩
        refine ⟨u, ⟨hu, ?_⟩, rfl⟩
        simp only [anti4V, Bool.not_eq_true'] at hvk; exact hvk
      · rintro ⟨u, ⟨hu, huk⟩, rfl⟩
        exact ⟨⟨u, hu, rfl⟩, by simp [anti4V, huk]⟩
    rw [hbij, Finset.card_image_of_injective _ anti4V_bijective.1]
    exact hbad
  have hG'0 : G'.coeff (sqExp S') = 0 := cond1_L_of_faceEq hr' hG'ma hfeq' hbad'
  -- Finally, `(rename anti4V G).coeff (sqExp (S.image anti4V)) = G.coeff (sqExp S)`!
  have hcoeff_eq : G'.coeff (sqExp S') = G.coeff (sqExp S) := by
    have hG'eq : G' = ∑ T : Finset (Vertex 4),
        C (G.coeff (sqExp T)) * ∏ u ∈ T.image anti4V, X u := by
      change rename anti4V G = _
      conv_lhs => rw [eq_sum_sqExp_of_multiaffine hGma]
      rw [map_sum]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [map_mul, rename_C, map_prod]
      simp_rw [rename_X]
      rw [Finset.prod_image (fun a _ b _ h ↦ anti4V_bijective.1 h)]
    rw [hG'eq, coeff_sum]
    rw [Finset.sum_eq_single S]
    · rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial, ite_eq_left rfl, mul_one]
    · intro T _ hTS
      rw [coeff_C_mul, ← monomial_sqExp, coeff_monomial, ite_eq_right, mul_zero]
      intro hsq
      have himg : T.image anti4V = S.image anti4V := sqExp_injective hsq
      apply hTS; ext v
      have := congrArg (anti4V v ∈ ·) himg
      simpa [Finset.mem_image, anti4V_bijective.1.eq_iff] using this
    · intro h; exact absurd (Finset.mem_univ S) h
  rwa [hcoeff_eq] at hG'0

end IntegrableSystems.BHCC.ConstBgAllDeg
