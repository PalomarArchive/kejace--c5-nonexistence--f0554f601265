import IntegrableSystems.BHCC.GlobalO1.GlobalMain
import IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3Engine
import IntegrableSystems.BHCC.PolynomialSeriesCompletion

/-!
# Branch I Pair Definitions & Formal Power-Series Completions (`PairDefs`)

Provides the foundational interface for closing Branch I (`allDegDisc P ≠ 0`) of unrestricted O1:
1. `PairHasFormalCompletion Plo Pup`: every zero-constant-term initial power-series datum
   extends to a 5-cube power-series solution using `Plo` on all 5 lower faces and `Pup` on all 5
   upper faces.
2. `pairHasFormalCompletion_of_same`: embeds any single-polynomial `HasFormalCompletion P` into
   `PairHasFormalCompletion P P`.
3. `pairHasFormalCompletion_of_projSegrePair`: derives `PairHasFormalCompletion Plo Pup` directly
   from `PolynomialSource.exists_series_completion_at` at the 6-level affine background `(x, lam)`
   produced by `GlobalO1.exists_projSegrePair_of_allDegDisc_ne_zero`.
4. `ProjSegrePairData K`: unified structure bundling `(Plo, Pup, r)` with `r 3 = 1`, `∀ i, r i ≠ 0`,
   `IsMultiAffine`, `Irreducible`, `FullSupport`, `E1Edge (polyFn Plo)`, vanishing at `0`,
   common Segre gradient `segreGrad r`, and `PairHasFormalCompletion Plo Pup`.
5. `linPolySegre r`: the pure linear polynomial `∑ v, segreGrad r (vtxBit v) * X v`, its
   `PairHasFormalCompletion`, and the trivial `EdgeSectionMinorsZero` obstruction.

Zero `sorry`, zero `admit`, zero `native_decide`; standard axioms only.
-/

namespace IntegrableSystems.BHCC.GlobalO1Branch1

open Cube MvPolynomial Function BilinearRank
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.QuadricCert
open IntegrableSystems.BHCC.QuadricCert.Torus
open IntegrableSystems.BHCC.AllDegConstBg.TorusDeg3
open CubeType.TropicalCross CubeType.JetCert

section LinearCubeHelpers

variable {K : Type*} [CommRing K]

theorem vtx_insertBit_eq' (v : Fin 16) (i : Fin 5) (b : Bool) :
    vtx5 (insertBit v i b) = Fin.insertNth (α := fun _ ↦ Bool) i b (vtx v) := by
  have hall : ∀ (v : Fin 16) (i : Fin 5) (b : Bool) (j : Fin 5),
      vtx5 (insertBit v i b) j = Fin.insertNth (α := fun _ ↦ Bool) i b (vtx v) j := by decide +kernel
  funext j; exact hall v i b j

theorem vtx5_top' : vtx5 31 = (fun _ ↦ true : Vertex 5) := by
  funext j; revert j; decide

theorem initBit_vtx5' (a : Fin 26) : weight (vtx5 (initBit a)) < 4 := by
  revert a; decide +kernel

theorem lower_of_ne_top' (j : Fin 5) (v : Fin 16) (hv : v ≠ 15) :
    (initIdxOpt (insertBit v j false)).isSome = true := by
  revert j v hv; decide +kernel

theorem insertBit_top_true' (i : Fin 5) : insertBit 15 i true = 31 := by
  revert i; decide +kernel

theorem w4_eq_insertBit_top' (w : Fin 32) (hw : initIdxOpt w = none) (hne : w ≠ 31) :
    w = insertBit 15 (missBit w) false := by
  revert w hw hne; decide +kernel

theorem lagIdx_not_init' (i : Fin 5) (m : Fin 4) :
    initIdxOpt (insertBit (lagIdx m) i true) = none ∧
    insertBit (lagIdx m) i true ≠ 31 ∧
    missBit (insertBit (lagIdx m) i true) = i.succAbove m := by
  revert i m; decide +kernel

theorem lagIdx_injective' : Function.Injective lagIdx := by
  intro a b h; revert a b h; decide

theorem init_of_ne_lagIdx' (i : Fin 5) (v : Fin 16) (hv : v ≠ 15)
    (hnl : ∀ m : Fin 4, v ≠ lagIdx m) : (initIdxOpt (insertBit v i true)).isSome = true := by
  revert i v hv hnl; decide +kernel

/-- Face restriction of a 5-cube assignment `x : Fin 32 → K` to face `(i, side)`. -/
def faceEval {α : Type*} (x : Fin 32 → α) (i : Fin 5) (side : Bool) : Vertex 4 → α :=
  fun v ↦ x (insertBit (vtxBit v) i side)

theorem linSolTorus_unique {r : Fin 4 → K} {x : Fin 32 → K}
    (hlow : ∀ j : Fin 5, ∑ v : Fin 16, segreGrad r v * x (insertBit v j false) = 0)
    (hup0 : ∑ v : Fin 16, segreGrad r v * x (insertBit v 0 true) = 0) :
    x = linSolTorus r (fun a ↦ x (initBit a)) := by
  let e : Fin 26 → K := fun a ↦ x (initBit a)
  have hlow_eq : ∀ j : Fin 5, x (insertBit 15 j false) = L1 r e j := by
    intro j
    have hf := hlow j
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (15 : Fin 16)), segreGrad_top, one_mul] at hf
    unfold L1
    have hrest : ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15, segreGrad r v * x (insertBit v j false) =
        ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15, segreGrad r v *
          match initIdxOpt (insertBit v j false) with | some a => e a | none => 0 := by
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

theorem linSolTorus_init (r : Fin 4 → K) (e : Fin 26 → K) (a : Fin 26) :
    linSolTorus r e (initBit a) = e a := by
  unfold linSolTorus z1Val
  rw [(initIdxOpt_some_iff _ _).mpr rfl]

theorem linSolTorus_lower_face (r : Fin 4 → K) (e : Fin 26 → K) (j : Fin 5) :
    ∑ v : Fin 16, segreGrad r v * linSolTorus r e (insertBit v j false) = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (15 : Fin 16)), segreGrad_top, one_mul]
  have h15 : linSolTorus r e (insertBit 15 j false) = L1 r e j := by
    have hnone : initIdxOpt (insertBit 15 j false) = none := by revert j; decide +kernel
    have hne : insertBit 15 j false ≠ 31 := by revert j; decide +kernel
    have hmiss : missBit (insertBit 15 j false) = j := by revert j; decide +kernel
    unfold linSolTorus z1Val
    rw [hnone, ite_eq_right hne, hmiss]
  rw [h15]
  unfold L1
  have hrest : ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
      segreGrad r v * linSolTorus r e (insertBit v j false) =
      ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15, segreGrad r v *
        match initIdxOpt (insertBit v j false) with | some a => e a | none => 0 := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp (lower_of_ne_top' j v (Finset.ne_of_mem_erase hv))
    rw [hidx, ← (initIdxOpt_some_iff _ _).mp hidx, linSolTorus_init]
  rw [hrest]; exact neg_add_cancel _

theorem linSolTorus_upper0_face (r : Fin 4 → K) (e : Fin 26 → K) :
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
  rw [hrest]; exact neg_add_cancel _

theorem linSolTorus_add_smul (r : Fin 4 → K)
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

end LinearCubeHelpers

section BasicHelpers

variable {K : Type*} [CommRing K]

/-- Exact equality between `GlobalO1.segreVec r v` and `QuadricCert.segreGrad r (vtxBit v)`. -/
theorem segreVec_eq_segreGrad {F : Type*} [Field F] (r : Fin 4 → F) (v : Vertex 4) :
    segreVec r v = segreGrad r (vtxBit v) := by
  unfold segreVec segreGrad
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [vtx_vtxBit]
  cases v i <;> simp

/-- The pure linear Segre polynomial `∑ v, segreGrad r (vtxBit v) * X v`. -/
noncomputable def linPolySegre (r : Fin 4 → K) : MvPolynomial (Vertex 4) K :=
  ∑ v : Vertex 4, C (segreGrad r (vtxBit v)) * X v

theorem degreeOf_linPolySegre_le_one (r : Fin 4 → K) (v : Vertex 4) :
    (linPolySegre r).degreeOf v ≤ 1 := by
  unfold linPolySegre
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun u _ ↦ ?_)
  exact (degreeOf_C_mul_le _ v _).trans (degreeOf_X_le_one u v)

theorem eval_zero_linPolySegre (r : Fin 4 → K) :
    MvPolynomial.eval 0 (linPolySegre r) = 0 := by
  simp [linPolySegre]

theorem eval_zero_pderiv_linPolySegre (r : Fin 4 → K) (v : Vertex 4) :
    MvPolynomial.eval 0 (pderiv v (linPolySegre r)) = segreGrad r (vtxBit v) := by
  unfold linPolySegre
  rw [map_sum, map_sum, Finset.sum_eq_single v]
  · simp [pderiv_X, Pi.single_eq_same]
  · intro u _ huv
    simp [pderiv_X, Pi.single_eq_of_ne huv]
  · intro h; exact absurd (Finset.mem_univ v) h

theorem homogSqPart_linPolySegre_eq_zero (r : Fin 4 → K) {k : ℕ} (hk : k ≠ 1) :
    homogSqPart k (linPolySegre r) = 0 := by
  classical
  unfold homogSqPart
  refine Finset.sum_eq_zero fun S hS ↦ ?_
  have hcard : S.card = k := (Finset.mem_powersetCard.mp hS).2
  have hc0 : (linPolySegre r).coeff (sqExp S) = 0 := by
    unfold linPolySegre
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [coeff_C_mul, X, coeff_monomial, ite_eq_right, mul_zero]
    intro h
    have h1 : Finsupp.single v 1 = sqExp ({v} : Finset (Vertex 4)) := by simp [sqExp]
    rw [h1] at h
    have hS_eq : ({v} : Finset (Vertex 4)) = S := sqExp_injective h
    rw [← hS_eq] at hcard
    exact hk (by simpa using hcard.symm)
  rw [hc0, map_zero, zero_mul]

/-- Every linear polynomial `linPolySegre r` has `EdgeSectionMinorsZero` on every edge. -/
theorem edgeSectionMinorsZero_linPolySegre {F : Type*} [Field F] (r : Fin 4 → F)
    (d : Fin 4) (w : Vertex 3) :
    EdgeSectionMinorsZero (linPolySegre r) d w := by
  intro f
  have hma := degreeOf_linPolySegre_le_one r
  let g0 : F := segreGrad r (vtxBit (Fin.insertNth d false w))
  let g1 : F := segreGrad r (vtxBit (Fin.insertNth d true w))
  let u : Fin 4 → F := ![0, g0, g1, 0]
  let v : Fin 4 → F := ![0, 0, 0, 1]
  have hspan : ∀ i : Fin 3, ∃ β : F, edgeCoeffs d w (linPolySegre r) (f i) = (1 : F) • u + β • v := by
    intro i
    let rest : F := ∑ z ∈ (Finset.univ : Finset (Vertex 4)).erase (Fin.insertNth d false w) |>.erase
        (Fin.insertNth d true w), segreGrad r (vtxBit z) * f i z
    refine ⟨rest, ?_⟩
    apply bil_eq_iff_vec_eq
    intro x y
    have h1 : MvPolynomial.eval (replaceEdge d w (f i) ![x, y]) (linPolySegre r) =
        bil (edgeCoeffs d w (linPolySegre r) (f i)) x y :=
      (edgeBilinear_eval d w (linPolySegre r) (hma _) (hma _)).1 (f i) ![x, y]
    rw [← h1]
    have hne : (Fin.insertNth d false w : Vertex 4) ≠ Fin.insertNth d true w := by
      intro h; simpa using congrFun h d
    unfold linPolySegre
    rw [map_sum]
    simp only [map_mul, eval_C, eval_X]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.insertNth d true w)),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)]
    have hsum : ∑ z ∈ (Finset.univ.erase (Fin.insertNth d true w)).erase (Fin.insertNth d false w),
          segreGrad r (vtxBit z) * replaceEdge d w (f i) ![x, y] z = rest := by
      rw [Finset.erase_right_comm]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hz1 : z ≠ Fin.insertNth d true w := (Finset.mem_erase.mp hz).1
      have hz0 : z ≠ Fin.insertNth d false w := (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1
      simp [replaceEdge, hz0, hz1]
    rw [hsum]
    simp only [replaceEdge, update_self, update_of_ne hne, Matrix.cons_val_zero, Matrix.cons_val_one,
      bil, u, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two, Matrix.cons_val,
      Matrix.head_cons, Matrix.tail_cons, g0, g1]
    ring
  choose β hβ using hspan
  have hceq : (fun i ↦ edgeCoeffs d w (linPolySegre r) (f i)) = fun i ↦ (1 : F) • u + β i • v :=
    funext hβ
  dsimp only
  rw [hceq]
  exact ⟨coefficientMinor_eq_zero_of_two_span u v (fun _ ↦ 1) β 1 2 3,
    coefficientMinor_eq_zero_of_two_span u v (fun _ ↦ 1) β 0 1 3,
    coefficientMinor_eq_zero_of_two_span u v (fun _ ↦ 1) β 0 2 3,
    coefficientMinor_eq_zero_of_two_span u v (fun _ ↦ 1) β 0 1 2⟩

end BasicHelpers

section PairFormalCompletion

variable {K : Type*} [Field K]

/-- **Pair formal 5-cube power-series completion**: every zero-constant-term initial datum
`a : InitialData 4 (PowerSeries K)` extends to `z : Vertex 5 → PowerSeries K` with zero constant
terms solving `Plo` on all 5 lower faces and `Pup` on all 5 upper faces. -/
def PairHasFormalCompletion (Plo Pup : MvPolynomial (Vertex 4) K) : Prop :=
  ∀ (a : InitialData 4 (PowerSeries K)),
    (∀ v, PowerSeries.constantCoeff (a v) = 0) →
    ∃ z : Vertex 5 → PowerSeries K,
      (∀ v : InitialVertex 4, z v.val = a v) ∧
      (∀ w : Vertex 5, PowerSeries.constantCoeff (z w) = 0) ∧
      (∀ i : Fin 5, eval₂ PowerSeries.C (fun v ↦ z (Fin.insertNth i false v)) Plo = 0) ∧
      (∀ i : Fin 5, eval₂ PowerSeries.C (fun v ↦ z (Fin.insertNth i true v)) Pup = 0)

/-- Any single-polynomial `HasFormalCompletion P` immediately gives `PairHasFormalCompletion P P`. -/
theorem pairHasFormalCompletion_of_same {P : MvPolynomial (Vertex 4) K}
    (h : AllMinusAllDeg.HasFormalCompletion P) :
    PairHasFormalCompletion P P := by
  intro a ha
  obtain ⟨z, hinit, hconst, hface⟩ := h a ha
  exact ⟨z, hinit, hconst, fun i ↦ hface i false, fun i ↦ hface i true⟩

/-- `linPolySegre r` has formal completions over every field `K`! -/
theorem pairHasFormalCompletion_linPolySegre (r : Fin 4 → K) :
    PairHasFormalCompletion (linPolySegre r) (linPolySegre r) := by
  intro a ha
  let e : Fin 26 → PowerSeries K := fun idx ↦ a ⟨vtx5 (initBit idx), initBit_vtx5' idx⟩
  let z : Vertex 5 → PowerSeries K := fun w ↦ linSolTorus (fun i ↦ PowerSeries.C (r i)) e (vtx5Bit w)
  have hseg_map : ∀ v : Fin 16,
      segreGrad (fun i ↦ PowerSeries.C (r i)) v = PowerSeries.C (segreGrad r v) := by
    intro v; unfold segreGrad; rw [map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  have hlin_all : ∀ (i : Fin 5) (b : Bool),
      ∑ v : Fin 16, segreGrad (fun j ↦ PowerSeries.C (r j)) v *
        linSolTorus (fun j ↦ PowerSeries.C (r j)) e (insertBit v i b) = 0 := by
    intro i b
    cases b
    · exact linSolTorus_lower_face _ e i
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (15 : Fin 16)), segreGrad_top, one_mul,
        insertBit_top_true']
      have hdiff : ∀ f : Fin 4,
          (∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
            segreGrad (fun j ↦ PowerSeries.C (r j)) v *
              linSolTorus (fun j ↦ PowerSeries.C (r j)) e (insertBit v f.castSucc true)) =
          (∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
            segreGrad (fun j ↦ PowerSeries.C (r j)) v *
              linSolTorus (fun j ↦ PowerSeries.C (r j)) e (insertBit v f.succ true)) := by
        intro f
        set rS : Fin 4 → PowerSeries K := fun j ↦ PowerSeries.C (r j)
        have hEq_true : ∀ v : Fin 16, vtx v f = true →
            insertBit v f.castSucc true = insertBit v f.succ true := by
          have hall : ∀ (f' : Fin 4) (v' : Fin 16), vtx v' f' = true →
              insertBit v' f'.castSucc true = insertBit v' f'.succ true := by decide +kernel
          exact hall f
        have hSwap : ∀ v : Fin 16, vtx v f = false →
            insertBit v f.castSucc true = insertBit (vtxBit (Function.update (vtx v) f true)) f.succ false ∧
            insertBit v f.succ true = insertBit (vtxBit (Function.update (vtx v) f true)) f.castSucc false := by
          have hall : ∀ (f' : Fin 4) (v' : Fin 16), vtx v' f' = false →
              insertBit v' f'.castSucc true = insertBit (vtxBit (Function.update (vtx v') f' true)) f'.succ false ∧
              insertBit v' f'.succ true = insertBit (vtxBit (Function.update (vtx v') f' true)) f'.castSucc false := by
            decide +kernel
          exact hall f
        have hsub : (∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
              segreGrad rS v * linSolTorus rS e (insertBit v f.castSucc true)) -
            (∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
              segreGrad rS v * linSolTorus rS e (insertBit v f.succ true)) =
            ∑ v ∈ Finset.univ.filter (fun v : Fin 16 ↦ vtx v f = false),
              segreGrad rS v * (linSolTorus rS e (insertBit v f.castSucc true) -
                linSolTorus rS e (insertBit v f.succ true)) := by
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
              segreGrad rS v * (linSolTorus rS e (insertBit v f.castSucc true) -
                linSolTorus rS e (insertBit v f.succ true)) =
            rS f * ((∑ u : Fin 16, segreGrad rS u * linSolTorus rS e (insertBit u f.succ false)) -
                    (∑ u : Fin 16, segreGrad rS u * linSolTorus rS e (insertBit u f.castSucc false))) := by
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          have hEq_false : ∀ u : Fin 16, vtx u f = false →
              insertBit u f.succ false = insertBit u f.castSucc false := by
            have hall : ∀ (f' : Fin 4) (u' : Fin 16), vtx u' f' = false →
                insertBit u' f'.succ false = insertBit u' f'.castSucc false := by decide +kernel
            exact hall f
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
              have hsg : segreGrad rS v = rS f * segreGrad rS (vtxBit (Function.update (vtx v) f true)) := by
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
            segreGrad (fun j ↦ PowerSeries.C (r j)) v *
              linSolTorus (fun j ↦ PowerSeries.C (r j)) e (insertBit v i true)) =
          (∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
            segreGrad (fun j ↦ PowerSeries.C (r j)) v *
              linSolTorus (fun j ↦ PowerSeries.C (r j)) e (insertBit v 0 true)) := by
        fin_cases i
        · rfl
        · exact (hdiff 0).symm
        · exact (hdiff 1).symm.trans (hdiff 0).symm
        · exact (hdiff 2).symm.trans ((hdiff 1).symm.trans (hdiff 0).symm)
        · exact (hdiff 3).symm.trans ((hdiff 2).symm.trans ((hdiff 1).symm.trans (hdiff 0).symm))
      rw [heq0]
      have h0 := linSolTorus_upper0_face (fun j ↦ PowerSeries.C (r j)) e
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (15 : Fin 16)), segreGrad_top, one_mul,
        insertBit_top_true'] at h0
      exact h0
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · intro v
    have hopt_some : (initIdxOpt (vtx5Bit v.val)).isSome = true := by
      have hall : ∀ w : Fin 32, weight (vtx5 w) < 4 → (initIdxOpt w).isSome = true := by decide +kernel
      exact hall (vtx5Bit v.val) (by rw [vtx5_vtx5Bit]; exact v.property)
    obtain ⟨idx, hidx⟩ := Option.isSome_iff_exists.mp hopt_some
    have hbit := (initIdxOpt_some_iff _ _).mp hidx
    dsimp only [z]
    rw [← hbit, linSolTorus_init]
    dsimp only [e]
    congr 1; apply Subtype.ext; change vtx5 (initBit idx) = v.val; rw [hbit, vtx5_vtx5Bit]
  · intro w
    have hconst_face : ∀ (i : Fin 5) (b : Bool),
        ∑ v : Fin 16, segreGrad r v * PowerSeries.constantCoeff (linSolTorus (fun j ↦ PowerSeries.C (r j)) e (insertBit v i b)) = 0 := by
      intro i b
      have h0 := congrArg (PowerSeries.constantCoeff (R := K)) (hlin_all i b)
      rw [map_zero, map_sum] at h0
      refine (Finset.sum_congr rfl fun v _ ↦ ?_).symm.trans h0
      rw [map_mul, hseg_map, PowerSeries.constantCoeff_C]
    have huniq := linSolTorus_unique (r := r)
      (x := fun u ↦ PowerSeries.constantCoeff (linSolTorus (fun j ↦ PowerSeries.C (r j)) e u))
      (fun j ↦ hconst_face j false) (hconst_face 0 true)
    have hinit0 : (fun idx ↦ PowerSeries.constantCoeff (linSolTorus (fun j ↦ PowerSeries.C (r j)) e (initBit idx))) = 0 := by
      funext idx; rw [linSolTorus_init]; exact ha _
    have hzero_lin : ∀ u : Fin 32, linSolTorus r (0 : Fin 26 → K) u = 0 := by
      have hu := linSolTorus_unique (r := r) (x := (0 : Fin 32 → K))
        (fun j ↦ by simp) (by simp)
      exact fun u ↦ (congrFun hu u).symm
    rw [hinit0] at huniq
    exact (congrFun huniq (vtx5Bit w)).trans (hzero_lin (vtx5Bit w))
  · intro i
    simp only [linPolySegre, eval₂_sum, eval₂_mul, eval₂_C, eval₂_X, z]
    have heqv := Fintype.sum_equiv vtxEquiv
      (fun v : Fin 16 ↦ segreGrad (fun j ↦ PowerSeries.C (r j)) v *
        linSolTorus (fun j ↦ PowerSeries.C (r j)) e (insertBit v i false))
      (fun v : Vertex 4 ↦ PowerSeries.C (segreGrad r (vtxBit v)) *
        linSolTorus (fun j ↦ PowerSeries.C (r j)) e (vtx5Bit (Fin.insertNth i false v)))
      (fun v ↦ by
        simp only [vtxEquiv, Equiv.coe_fn_mk, vtxBit_vtx, hseg_map]
        rw [← vtx_insertBit_eq', vtx5Bit_vtx5])
    rw [← heqv]; exact hlin_all i false
  · intro i
    simp only [linPolySegre, eval₂_sum, eval₂_mul, eval₂_C, eval₂_X, z]
    have heqv := Fintype.sum_equiv vtxEquiv
      (fun v : Fin 16 ↦ segreGrad (fun j ↦ PowerSeries.C (r j)) v *
        linSolTorus (fun j ↦ PowerSeries.C (r j)) e (insertBit v i true))
      (fun v : Vertex 4 ↦ PowerSeries.C (segreGrad r (vtxBit v)) *
        linSolTorus (fun j ↦ PowerSeries.C (r j)) e (vtx5Bit (Fin.insertNth i true v)))
      (fun v ↦ by
        simp only [vtxEquiv, Equiv.coe_fn_mk, vtxBit_vtx, hseg_map]
        rw [← vtx_insertBit_eq', vtx5Bit_vtx5])
    rw [← heqv]; exact hlin_all i true

/-- Auxiliary: `eval₂ PowerSeries.C` of an affine substitution `substitute scale shift P`. -/
theorem eval₂_substitute_powerSeries (scale shift : Vertex 4 → K)
    (P : MvPolynomial (Vertex 4) K) (f : Vertex 4 → PowerSeries K) :
    eval₂ PowerSeries.C f (AffineCubeConjugacy.substitute scale shift P) =
      eval₂ PowerSeries.C (fun v ↦ PowerSeries.C (scale v) * f v + PowerSeries.C (shift v)) P := by
  change eval₂ PowerSeries.C f (aeval (fun v ↦ C (scale v) * X v + C (shift v)) P) = _
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => rw [map_add, eval₂_add, eval₂_add, hp, hq]
  | mul_X p v hp => rw [map_mul, eval₂_mul, eval₂_mul, aeval_X, hp]; simp

/-- For any multiaffine `P`, `slope4 (polyFn P) f = eval f (pderiv top4V P)` at every point `f`. -/
theorem slope4_polyFn_eq_pderiv {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P)
    (f : Vertex 4 → K) :
    slope4 (polyFn P) f = MvPolynomial.eval f (pderiv top4V P) := by
  classical
  have hp : ∀ S : Finset (Vertex 4),
      pderiv top4V (∏ v ∈ S, (X v : MvPolynomial (Vertex 4) K)) =
        if top4V ∈ S then ∏ v ∈ S.erase top4V, X v else 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.prod_insert ha, Derivation.leibniz, ih, pderiv_X]
      by_cases hta : a = top4V
      · subst hta
        simp [Pi.single_eq_same, Finset.erase_insert ha, ha]
      · have hne : top4V ≠ a := Ne.symm hta
        simp only [Pi.single_eq_of_ne hta, smul_eq_mul, mul_zero, add_zero,
          Finset.mem_insert, hne, false_or]
        split_ifs with hS
        · rw [Finset.erase_insert_of_ne hta, Finset.prod_insert (fun h ↦ ha (Finset.mem_of_mem_erase h))]
        · simp
  unfold slope4 polyFn
  conv_lhs => rw [eq_sum_sqExp_of_multiaffine hMA]
  conv_rhs => rw [eq_sum_sqExp_of_multiaffine hMA]
  simp only [map_sum, pderiv_C_mul, map_mul, eval_C, map_prod, eval_X, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [hp S]
  by_cases htop : top4V ∈ S
  · rw [ite_eq_left htop, ← Finset.mul_prod_erase S _ htop, ← Finset.mul_prod_erase S _ htop]
    have hrest (y : K) : ∏ v ∈ S.erase top4V, update f top4V y v = ∏ v ∈ S.erase top4V, f v :=
      Finset.prod_congr rfl fun v hv ↦ by rw [update_of_ne (Finset.ne_of_mem_erase hv)]
    rw [hrest 1, hrest 0, update_self, update_self, map_prod]
    simp only [eval_X]; ring
  · rw [ite_eq_right htop, map_zero, mul_zero]
    have hrest (y : K) : ∏ v ∈ S, update f top4V y v = ∏ v ∈ S, f v :=
      Finset.prod_congr rfl fun v hv ↦ by rw [update_of_ne (show v ≠ top4V from fun h ↦ htop (h ▸ hv))]
    rw [hrest 1, hrest 0, sub_self]

/-- **Bridge from `GlobalO1.exists_projSegrePair_of_allDegDisc_ne_zero` to `PairHasFormalCompletion`**:
any 6-level affine frame `(x, lam, cLo, cUp, r)` producing `(Plo, Pup)` with `Plo(0) = Pup(0) = 0`
and common Segre gradient `segreVec r` yields `PairHasFormalCompletion Plo Pup`! -/
theorem pairHasFormalCompletion_of_projSegrePair [Infinite K]
    {P : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine P) (hc : Consistent5 (polyFn P))
    (x lam : Fin 6 → K) (cLo cUp : K) (_r : Fin 4 → K)
    (hlam : ∀ k, lam k ≠ 0) (hcLo : cLo ≠ 0) (hcUp : cUp ≠ 0)
    (hPlo0 : MvPolynomial.eval 0
      (C cLo * AffineCubeConjugacy.substitute
        (fun v : Vertex 4 ↦ lam ⟨weight v, Nat.lt_trans (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v)) (by omega)⟩)
        (layerProfileLower x) P) = 0)
    (hPup0 : MvPolynomial.eval 0
      (C cUp * AffineCubeConjugacy.substitute
        (fun v : Vertex 4 ↦ lam ⟨weight v + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v))⟩)
        (layerProfileUpper x) P) = 0)
    (hPloTop : MvPolynomial.eval 0 (pderiv top4V
      (C cLo * AffineCubeConjugacy.substitute
        (fun v : Vertex 4 ↦ lam ⟨weight v, Nat.lt_trans (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v)) (by omega)⟩)
        (layerProfileLower x) P)) = 1)
    (hPupTop : MvPolynomial.eval 0 (pderiv top4V
      (C cUp * AffineCubeConjugacy.substitute
        (fun v : Vertex 4 ↦ lam ⟨weight v + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v))⟩)
        (layerProfileUpper x) P)) = 1) :
    PairHasFormalCompletion
      (C cLo * AffineCubeConjugacy.substitute
        (fun v : Vertex 4 ↦ lam ⟨weight v, Nat.lt_trans (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v)) (by omega)⟩)
        (layerProfileLower x) P)
      (C cUp * AffineCubeConjugacy.substitute
        (fun v : Vertex 4 ↦ lam ⟨weight v + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v))⟩)
        (layerProfileUpper x) P) := by
  let scaleLo : Vertex 4 → K := fun v ↦
    lam ⟨weight v, Nat.lt_trans (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v)) (by omega)⟩
  let scaleUp : Vertex 4 → K := fun v ↦
    lam ⟨weight v + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v))⟩
  let b : Vertex 5 → K := fun w ↦
    x ⟨weight w, Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le w)⟩
  have hPX : polyFn P (layerProfileLower x) = 0 := by
    rw [map_mul, eval_C, AffineCubeConjugacy.eval_substitute] at hPlo0
    simp only [Pi.zero_apply, mul_zero, zero_add] at hPlo0
    exact (mul_eq_zero.mp hPlo0).resolve_left hcLo
  have hPY : polyFn P (layerProfileUpper x) = 0 := by
    rw [map_mul, eval_C, AffineCubeConjugacy.eval_substitute] at hPup0
    simp only [Pi.zero_apply, mul_zero, zero_add] at hPup0
    exact (mul_eq_zero.mp hPup0).resolve_left hcUp
  have hSlopeX : slope4 (polyFn P) (layerProfileLower x) ≠ 0 := by
    rw [slope4_polyFn_eq_pderiv hMA]
    rw [pderiv_C_mul, pderiv_substitute_allDeg] at hPloTop
    simp only [map_mul, eval_C, AffineCubeConjugacy.eval_substitute, Pi.zero_apply,
      mul_zero, zero_add] at hPloTop
    intro h0; rw [h0] at hPloTop; simp at hPloTop
  have hSlopeY : slope4 (polyFn P) (layerProfileUpper x) ≠ 0 := by
    rw [slope4_polyFn_eq_pderiv hMA]
    rw [pderiv_C_mul, pderiv_substitute_allDeg] at hPupTop
    simp only [map_mul, eval_C, AffineCubeConjugacy.eval_substitute, Pi.zero_apply,
      mul_zero, zero_add] at hPupTop
    intro h0; rw [h0] at hPupTop; simp at hPupTop
  have hslope_upd (f : Vertex 4 → K) (y : K) :
      slope4 (polyFn P) (update f top4V y) = slope4 (polyFn P) f := by
    unfold slope4; simp [update_idem]
  have hb_low : ∀ i : Fin 5, (fun v ↦ b (Fin.insertNth i false v)) = layerProfileLower x := by
    intro i; funext v; simp [b, layerProfileLower, Cube.CountingCompletion.weight_insertNth]
  have hb_up : ∀ i : Fin 5, (fun v ↦ b (Fin.insertNth i true v)) = layerProfileUpper x := by
    intro i; funext v; simp [b, layerProfileUpper, Cube.CountingCompletion.weight_insertNth, add_comm]
  have hlow4_eq : ∀ j : Fin 5,
      update (lower4 (fun v : InitialVertex 4 ↦ b v.val) j) top4V (b (Fin.insertNth j false top4V)) =
        layerProfileLower x := by
    intro j
    have h := lowerFace_eq (f := b) (a := fun v : InitialVertex 4 ↦ b v.val) (fun _ ↦ rfl) j
    rw [← h, hb_low j]
  have hlowVal : ∀ j : Fin 5, lowerVal4 (polyFn P) (fun v : InitialVertex 4 ↦ b v.val) j =
      b (Fin.insertNth j false top4V) := by
    intro j
    have hsl : slope4 (polyFn P) (lower4 (fun v : InitialVertex 4 ↦ b v.val) j) ≠ 0 := by
      rw [← hslope_upd _ (b (Fin.insertNth j false top4V)), hlow4_eq j]; exact hSlopeX
    have hzero : polyFn P (update (lower4 (fun v : InitialVertex 4 ↦ b v.val) j) top4V
        (b (Fin.insertNth j false top4V))) = 0 := by
      rw [hlow4_eq j]; exact hPX
    exact ((solve4_spec (multiAffine4_polyFn hMA) _ hsl _).mp hzero).symm
  have hup4_eq : ∀ i : Fin 5,
      update (upper4 (polyFn P) (fun v : InitialVertex 4 ↦ b v.val) i) top4V (b (Fin.insertNth i true top4V)) =
        layerProfileUpper x := by
    intro i
    have hext : ∀ w : Vertex 5, w ≠ top5V → ext1 (polyFn P) (fun v : InitialVertex 4 ↦ b v.val) w = b w := by
      intro w hw
      by_cases hlt : weight w < 4
      · exact ext1_of_lt _ _ ⟨w, hlt⟩
      · have hw4 : weight w = 4 := by
          have hle := Cube.CountingCompletion.weight_le w
          have hne5 : weight w ≠ 5 := fun h5 ↦ hw (by
            have : ∀ u : Vertex 5, weight u = 5 → u = top5V := by decide
            exact this w h5)
          omega
        have hex : ∃ j : Fin 5, w = Fin.insertNth j false top4V := by
          have hall : ∀ u : Vertex 5, weight u = 4 → ∃ j : Fin 5, u = Fin.insertNth j false top4V := by decide
          exact hall w hw4
        obtain ⟨j, rfl⟩ := hex
        rw [ext1_lowerTop, hlowVal j]
    funext v
    by_cases hv : v = top4V
    · subst hv; rw [update_self, ← hb_up i]
    · rw [update_of_ne hv, upper4, ← hb_up i]
      have hne5 : Fin.insertNth i true v ≠ top5V := fun h ↦ hv (by
        funext m; have := congrFun h (i.succAbove m); simpa [top4V, top5V] using this)
      exact hext _ hne5
  have hFR : ForwardRegular4 (polyFn P) (fun v : InitialVertex 4 ↦ b v.val) := by
    constructor
    · intro j
      rw [← hslope_upd _ (b (Fin.insertNth j false top4V)), hlow4_eq j]; exact hSlopeX
    · intro i
      rw [← hslope_upd _ (b (Fin.insertNth i true top4V)), hup4_eq i]; exact hSlopeY
  intro a ha
  let a' : InitialData 4 (PowerSeries K) := fun v ↦
    PowerSeries.C (lam ⟨weight v.val, Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v.val)⟩) * a v +
      PowerSeries.C (b v.val)
  have ha' : ∀ v, PowerSeries.constantCoeff (a' v) = b v.val := fun v ↦ by
    simp [a', ha v]
  obtain ⟨y, hy_init, hy_const, hy_face⟩ :=
    PolynomialSource.exists_series_completion_at hMA hc b hFR
      (fun i ↦ by rw [hb_low i]; exact hPX) (by rw [hb_up 0]; exact hPY) a' ha'
  let z : Vertex 5 → PowerSeries K := fun w ↦
    PowerSeries.C (lam ⟨weight w, Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le w)⟩)⁻¹ *
      (y w - PowerSeries.C (b w))
  have hz_recover : ∀ w : Vertex 5,
      PowerSeries.C (lam ⟨weight w, Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le w)⟩) * z w +
        PowerSeries.C (b w) = y w := by
    intro w
    dsimp only [z]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (hlam _), map_one, one_mul, sub_add_cancel]
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · intro v
    dsimp only [z]
    rw [hy_init v]
    dsimp only [a']
    rw [add_sub_cancel_right, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hlam _), map_one, one_mul]
  · intro w
    simp [z, hy_const w]
  · intro i
    rw [eval₂_mul, eval₂_C, eval₂_substitute_powerSeries]
    have harg : (fun v : Vertex 4 ↦ PowerSeries.C (scaleLo v) * z (Fin.insertNth i false v) +
        PowerSeries.C (layerProfileLower x v)) = fun v ↦ y (Fin.insertNth i false v) := by
      funext v
      have hw : weight (Fin.insertNth i false v) = weight v := by
        simp [Cube.CountingCompletion.weight_insertNth]
      have hsc : scaleLo v = lam ⟨weight (Fin.insertNth i false v),
          Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le _)⟩ := by
        dsimp only [scaleLo]; congr 1; exact Fin.ext hw.symm
      have hsh : layerProfileLower x v = b (Fin.insertNth i false v) := by
        rw [← hb_low i]
      rw [hsc, hsh, hz_recover]
    rw [harg, hy_face i false, mul_zero]
  · intro i
    rw [eval₂_mul, eval₂_C, eval₂_substitute_powerSeries]
    have harg : (fun v : Vertex 4 ↦ PowerSeries.C (scaleUp v) * z (Fin.insertNth i true v) +
        PowerSeries.C (layerProfileUpper x v)) = fun v ↦ y (Fin.insertNth i true v) := by
      funext v
      have hw : weight (Fin.insertNth i true v) = weight v + 1 := by
        simp [Cube.CountingCompletion.weight_insertNth, add_comm]
      have hsc : scaleUp v = lam ⟨weight (Fin.insertNth i true v),
          Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le _)⟩ := by
        dsimp only [scaleUp]; congr 1; exact Fin.ext hw.symm
      have hsh : layerProfileUpper x v = b (Fin.insertNth i true v) := by
        rw [← hb_up i]
      rw [hsc, hsh, hz_recover]
    rw [harg, hy_face i true, mul_zero]

/-- Bundled projective 3-torus Segre pair data extracted from any `IsBHCCPoly P` with
`allDegDisc P ≠ 0`. -/
structure ProjSegrePairData (K : Type*) [Field K] where
  Plo : MvPolynomial (Vertex 4) K
  Pup : MvPolynomial (Vertex 4) K
  r : Fin 4 → K
  hr : ∀ i : Fin 4, r i ≠ 0
  hr3 : r 3 = 1
  hLoMA : IsMultiAffine Plo
  hUpMA : IsMultiAffine Pup
  hLoIrr : Irreducible Plo
  hLoFS : FullSupport Plo
  hLoE1 : E1Edge (polyFn Plo)
  hLo0 : MvPolynomial.eval 0 Plo = 0
  hUp0 : MvPolynomial.eval 0 Pup = 0
  hLoGrad : ∀ v : Vertex 4, MvPolynomial.eval 0 (pderiv v Plo) = segreGrad r (vtxBit v)
  hUpGrad : ∀ v : Vertex 4, MvPolynomial.eval 0 (pderiv v Pup) = segreGrad r (vtxBit v)
  hComp : PairHasFormalCompletion Plo Pup

/-- **Branch I Entry Point**: every `IsBHCCPoly P` with `allDegDisc P ≠ 0` over an algebraically
closed characteristic-zero field produces a `ProjSegrePairData K`. -/
theorem exists_projSegrePairData_of_allDegDisc_ne_zero [IsAlgClosed K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K} (h : IsBHCCPoly P) (hΔ : allDegDisc P ≠ 0) :
    Nonempty (ProjSegrePairData K) := by
  obtain ⟨hCand, hE1⟩ := allDegCandidate_of_isBHCCPoly h
  obtain ⟨x, lam, cLo, cUp, r, hlam, hcLo, hcUp, hr, hr3, hP0, hQ0, hgrad⟩ :=
    exists_projSegrePair_of_allDegDisc_ne_zero hCand.multiAffine hCand.consistent hΔ
  let scaleLo : Vertex 4 → K := fun v ↦
    lam ⟨weight v, Nat.lt_trans (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v)) (by omega)⟩
  let scaleUp : Vertex 4 → K := fun v ↦
    lam ⟨weight v + 1, Nat.succ_lt_succ (Nat.lt_succ_of_le (Cube.CountingCompletion.weight_le v))⟩
  let Plo := C cLo * AffineCubeConjugacy.substitute scaleLo (layerProfileLower x) P
  let Pup := C cUp * AffineCubeConjugacy.substitute scaleUp (layerProfileUpper x) P
  have hscLo : ∀ v, scaleLo v ≠ 0 := fun v ↦ hlam _
  have hscUp : ∀ v, scaleUp v ≠ 0 := fun v ↦ hlam _
  have hsubIrr : Irreducible (AffineCubeConjugacy.substitute scaleLo (layerProfileLower x) P) :=
    hCand.irreducible.map (affineSubstEquiv scaleLo (layerProfileLower x) hscLo).toMulEquiv
  have hsubMA : IsMultiAffine (AffineCubeConjugacy.substitute scaleLo (layerProfileLower x) P) :=
    fun v ↦ by rw [degreeOf_substitute_eq_allDeg scaleLo _ hscLo]; exact hCand.multiAffine v
  have hsubFS : FullSupport (AffineCubeConjugacy.substitute scaleLo (layerProfileLower x) P) :=
    fun v ↦ by
      rw [mem_vars_iff_degreeOf_ne_zero, degreeOf_substitute_eq_allDeg scaleLo _ hscLo]
      exact mem_vars_iff_degreeOf_ne_zero.mp (hCand.fullSupport v)
  have hLoIrr : Irreducible Plo := by
    have hu : Associated Plo (AffineCubeConjugacy.substitute scaleLo (layerProfileLower x) P) := by
      refine ⟨Units.map C.toMonoidHom (Units.mk0 cLo⁻¹ (inv_ne_zero hcLo)), ?_⟩
      show Plo * C cLo⁻¹ = AffineCubeConjugacy.substitute scaleLo (layerProfileLower x) P
      dsimp only [Plo]; rw [mul_comm (C cLo), mul_assoc, ← map_mul, mul_inv_cancel₀ hcLo, map_one, mul_one]
    exact hu.irreducible_iff.mpr hsubIrr
  have hLoFS : FullSupport Plo := fun v ↦ by
    rw [mem_vars_iff_degreeOf_ne_zero, degreeOf_mul_eq (by simp [hcLo]) hsubIrr.ne_zero,
      degreeOf_C, zero_add]
    exact mem_vars_iff_degreeOf_ne_zero.mp (hsubFS v)
  have hLoE1 : E1Edge (polyFn Plo) :=
    (e1Edge_C_mul_iff hcLo hsubIrr hsubMA hsubFS).mpr
      ((e1Edge_substitute_iff scaleLo (layerProfileLower x) hscLo hCand.irreducible
        hCand.multiAffine hCand.fullSupport).mpr hE1)
  have hLoMA : IsMultiAffine Plo := isMultiAffine_C_mul cLo hsubMA
  have hUpMA : IsMultiAffine Pup := isMultiAffine_C_mul cUp fun v ↦ by
    rw [degreeOf_substitute_eq_allDeg scaleUp _ hscUp]; exact hCand.multiAffine v
  have hLoTop : MvPolynomial.eval 0 (pderiv top4V Plo) = 1 := by
    rw [(hgrad top4V).1, segreVec_top4V]
  have hUpTop : MvPolynomial.eval 0 (pderiv top4V Pup) = 1 := by
    rw [(hgrad top4V).2, segreVec_top4V]
  exact ⟨{
    Plo := Plo
    Pup := Pup
    r := r
    hr := hr
    hr3 := hr3
    hLoMA := hLoMA
    hUpMA := hUpMA
    hLoIrr := hLoIrr
    hLoFS := hLoFS
    hLoE1 := hLoE1
    hLo0 := hP0
    hUp0 := hQ0
    hLoGrad := fun v ↦ by rw [(hgrad v).1, segreVec_eq_segreGrad]
    hUpGrad := fun v ↦ by rw [(hgrad v).2, segreVec_eq_segreGrad]
    hComp := pairHasFormalCompletion_of_projSegrePair hCand.multiAffine hCand.consistent
      x lam cLo cUp r hlam hcLo hcUp hP0 hQ0 hLoTop hUpTop
  }⟩

end PairFormalCompletion

end IntegrableSystems.BHCC.GlobalO1Branch1
