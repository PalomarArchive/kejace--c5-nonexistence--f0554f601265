module

public import IntegrableSystems.BHCC.QuadricCert.TwoStep.TwoStepNormalForm
public import IntegrableSystems.BHCC.QuadricCert.JetEngine

/-!
# Nonconstant second-jet extraction engine for two-step split quadratic layers

For any consistent multiaffine quadric `P` on the two-step normal form `(m, p, q, k)`:
* Proves the exact second-order `faceJetForcing` formula for any `IsQuadric P` at any
  (possibly nonconstant) background.
* Extracts `Q2TS m p q k t H e face - Q2TS m p q k t H e 0 = 0` for every `t ≠ 0` and every
  initial tangent `e : Fin 26 → K` directly from `exists_jet_tower_at`.
* Provides a pure-kernel computable symbolic row generator
  `twoStepJetRow (m : TwoStepMask) (face : Fin 5) (a b : Fin 26) (tdeg : Fin 4) : LinRow`
  in variables `0 = p, 1 = q, 2 = k`, with master soundness `linEval_twoStepJetRow_eq_zero`
  via 4-point Vandermonde at `t = 1, 2, 3, 4` (using `CharZero K`).
-/

@[expose] public section

namespace IntegrableSystems.BHCC.QuadricCert.TwoStep

open Cube MvPolynomial Function PolynomialJetTower
  IntegrableSystems.BHCC.Quadric
  CubeType.TropicalCross CubeType.JetCert

/-! ## 1. Exact order-2 `faceJetForcing` for any `IsQuadric P` at any background -/

section QuadricForcing

variable {K : Type*} [Field K]

private theorem quadCoeff_add (P Q : MvPolynomial (Vertex 4) K) (u v : Vertex 4) :
    quadCoeff (P + Q) u v = quadCoeff P u v + quadCoeff Q u v := by
  by_cases h : u = v <;> simp [quadCoeff, h]

private theorem quadCoeff_C_mul (c : K) (P : MvPolynomial (Vertex 4) K) (u v : Vertex 4) :
    quadCoeff (C c * P) u v = c * quadCoeff P u v := by
  by_cases h : u = v <;> simp [quadCoeff, h]

private theorem quadCoeff_zero (u v : Vertex 4) :
    quadCoeff (0 : MvPolynomial (Vertex 4) K) u v = 0 := by
  by_cases h : u = v <;> simp [quadCoeff, h]

private theorem quadCoeff_one (u v : Vertex 4) :
    quadCoeff (1 : MvPolynomial (Vertex 4) K) u v = 0 := by
  by_cases h : u = v
  · simp [quadCoeff, h]
  · simp only [quadCoeff, h, ite_false, coeff_one]
    have hne : (0 : Vertex 4 →₀ ℕ) ≠ Finsupp.single u 1 + Finsupp.single v 1 := by
      intro h0
      have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f u) h0.symm
      simp [h] at this
    simp [hne]

private theorem quadCoeff_X (w u v : Vertex 4) :
    quadCoeff (X w : MvPolynomial (Vertex 4) K) u v = 0 := by
  by_cases h : u = v
  · simp [quadCoeff, h]
  · simp only [quadCoeff, h, ite_false, coeff_X]
    have hne : Finsupp.single w (1 : ℕ) ≠ Finsupp.single u 1 + Finsupp.single v 1 := by
      intro heq
      have hsum := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f.sum fun _ e ↦ e) heq
      rw [Finsupp.sum_single_index rfl,
        Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl] at hsum
      omega
    simp [hne]

private theorem quadCoeff_X_mul_X {a b : Vertex 4} (hab : a ≠ b) (u v : Vertex 4) :
    quadCoeff (X a * X b : MvPolynomial (Vertex 4) K) u v =
      if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then 1 else 0 := by
  have hmon : (X a * X b : MvPolynomial (Vertex 4) K) =
      monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
    rw [X, X, monomial_mul_monomial, mul_one]
  by_cases huv : u = v
  · subst huv
    simp only [quadCoeff, ite_true]
    have hnot : ¬ ((u = a ∧ u = b) ∨ (u = b ∧ u = a)) := by
      rintro (⟨rfl, h1⟩ | ⟨rfl, h1⟩)
      · exact hab h1
      · exact hab h1.symm
    simp [hnot]
  · simp only [quadCoeff, huv, ite_false, hmon, coeff_monomial]
    congr 1; apply propext; constructor
    · intro heq
      have ha := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f a) heq
      have hb := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f b) heq
      simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true, hab, Ne.symm hab,
        ite_false, add_zero, zero_add] at ha hb
      by_cases hua : u = a
      · subst hua
        have hvb : v = b := by by_contra hvb; simp [hvb] at hb; exact hab hb
        exact Or.inl ⟨rfl, hvb⟩
      · have hva : v = a := by by_contra hva; simp [hua, hva] at ha
        subst hva
        have hub : u = b := by by_contra hub; simp [hub, hab] at hb
        exact Or.inr ⟨hub, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · exact add_comm _ _

/-- For ANY multiaffine quadric `P` and ANY series `x` (even with nonzero constant terms!),
the order-2 `faceJetForcing` is the pure quadratic form `∑ k, H k * x_u[1] * x_v[1]`. -/
theorem faceJetForcing_two_of_isQuadric {P : MvPolynomial (Vertex 4) K} (h : IsQuadric P)
    (x : Vertex 5 → PowerSeries K) (i : Fin 5) (b : Bool) :
    faceJetForcing P 2 x i b =
      ∑ k : Fin 120, quadHessian P k *
        PowerSeries.coeff 1 (x (vtx5 (insertBit (pairOf k).1 i b))) *
        PowerSeries.coeff 1 (x (vtx5 (insertBit (pairOf k).2 i b))) := by
  refine quadric_linear_ind h (fun Q ↦
      faceJetForcing Q 2 x i b =
        ∑ k : Fin 120, quadHessian Q k *
          PowerSeries.coeff 1 (x (vtx5 (insertBit (pairOf k).1 i b))) *
          PowerSeries.coeff 1 (x (vtx5 (insertBit (pairOf k).2 i b)))) ?_ ?_ ?_ ?_ ?_ ?_
  · simp [faceJetForcing, quadHessian, quadCoeff_zero]
  · intro p q hp hq
    simp only [faceJetForcing, eval₂_add, map_add, quadHessian, quadCoeff_add] at hp hq ⊢
    rw [hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  · intro c p hp
    simp only [faceJetForcing, eval₂_mul, eval₂_C, PowerSeries.coeff_C_mul, quadHessian,
      quadCoeff_C_mul] at hp ⊢
    rw [hp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  · simp [faceJetForcing, quadHessian, quadCoeff_one, PowerSeries.coeff_one]
  · intro v
    simp only [faceJetForcing, eval₂_X, coeff_prefix, lt_irrefl, ite_false, quadHessian,
      quadCoeff_X, zero_mul, Finset.sum_const_zero]
  · intro u v huv
    have hlhs : faceJetForcing (X u * X v : MvPolynomial (Vertex 4) K) 2 x i b =
        PowerSeries.coeff 1 (x (Fin.insertNth i b u)) *
        PowerSeries.coeff 1 (x (Fin.insertNth i b v)) := by
      unfold faceJetForcing
      rw [eval₂_mul, eval₂_X, eval₂_X, PowerSeries.coeff_mul]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c ↦
        PowerSeries.coeff a (jetPrefix 2 (fun w ↦ x (Fin.insertNth i b w)) u) *
        PowerSeries.coeff c (jetPrefix 2 (fun w ↦ x (Fin.insertNth i b w)) v))]
      simp [Finset.sum_range_succ, coeff_prefix]
    rw [hlhs]
    let u0 := vtxBit u
    let v0 := vtxBit v
    have huv0 : u0 ≠ v0 := fun heq ↦ huv (by
      have := congrArg vtx heq; simpa [u0, v0, vtx_vtxBit] using this)
    have hmatch (k : Fin 120) :
        ((vtx (pairOf k).1 = u ∧ vtx (pairOf k).2 = v) ∨
         (vtx (pairOf k).1 = v ∧ vtx (pairOf k).2 = u)) ↔
        k = (if u0 < v0 then pairIdx u0 v0 else pairIdx v0 u0) := by
      constructor
      · intro hor
        rcases lt_or_gt_of_ne huv0 with hlt | hgt
        · rw [ite_eq_left hlt]
          apply pairOf_injective; rw [pairOf_pairIdx u0 v0 hlt]
          rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Prod.ext (by rw [← vtxBit_vtx (pairOf k).1, h1])
                           (by rw [← vtxBit_vtx (pairOf k).2, h2])
          · exfalso
            have e1 : (pairOf k).1 = v0 := by rw [← vtxBit_vtx (pairOf k).1, h1]
            have e2 : (pairOf k).2 = u0 := by rw [← vtxBit_vtx (pairOf k).2, h2]
            have hkl := pairOf_lt k; omega
        · rw [ite_eq_right (not_lt.mpr (le_of_lt hgt))]
          apply pairOf_injective; rw [pairOf_pairIdx v0 u0 hgt]
          rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exfalso
            have e1 : (pairOf k).1 = u0 := by rw [← vtxBit_vtx (pairOf k).1, h1]
            have e2 : (pairOf k).2 = v0 := by rw [← vtxBit_vtx (pairOf k).2, h2]
            have hkl := pairOf_lt k; omega
          · exact Prod.ext (by rw [← vtxBit_vtx (pairOf k).1, h1])
                           (by rw [← vtxBit_vtx (pairOf k).2, h2])
      · intro hk; subst hk
        rcases lt_or_gt_of_ne huv0 with hlt | hgt
        · rw [ite_eq_left hlt, pairOf_pairIdx u0 v0 hlt]
          exact Or.inl ⟨vtx_vtxBit u, vtx_vtxBit v⟩
        · rw [ite_eq_right (not_lt.mpr (le_of_lt hgt)), pairOf_pairIdx v0 u0 hgt]
          exact Or.inr ⟨vtx_vtxBit v, vtx_vtxBit u⟩
    let k0 : Fin 120 := if u0 < v0 then pairIdx u0 v0 else pairIdx v0 u0
    rw [Finset.sum_eq_single k0]
    · simp only [quadHessian, quadCoeff_X_mul_X huv, hmatch, vtx5_insertBit]
      rcases lt_or_gt_of_ne huv0 with hlt | hgt
      · simp [k0, hlt, pairOf_pairIdx u0 v0 hlt, u0, v0, vtx_vtxBit]
      · simp [k0, not_lt.mpr (le_of_lt hgt), pairOf_pairIdx v0 u0 hgt, u0, v0, vtx_vtxBit, mul_comm]
    · intro k _ hk
      have hnot : ¬ ((vtx (pairOf k).1 = u ∧ vtx (pairOf k).2 = v) ∨
          (vtx (pairOf k).1 = v ∧ vtx (pairOf k).2 = u)) := fun ho ↦ hk ((hmatch k).mp ho)
      rw [quadHessian, quadCoeff_X_mul_X huv, ite_eq_right hnot, zero_mul, zero_mul]
    · intro hk0; exact absurd (Finset.mem_univ k0) hk0

end QuadricForcing

/-! ## 2. Semantic two-step second-jet definitions & extraction -/

section TwoStepJetSemantic

variable {K : Type*} [CommRing K]

/-- First-order lower solve `L1TS` with lower gradient `C_v + k * t * V_v`. -/
def L1TS (m : TwoStepMask) (p q k t : K) (e : Fin 26 → K) (j : Fin 5) : K :=
  -∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
    (segreGrad (m.segreParams p q) v + k * t * m.transVec v) *
      match initIdxOpt (insertBit v j false) with
      | some a => e a
      | none => 0

/-- First-order value at any 5-cube vertex `w : Fin 32`. -/
def z1TS (m : TwoStepMask) (p q k t : K) (e : Fin 26 → K) (t1 : K) (w : Fin 32) : K :=
  match initIdxOpt w with
  | some a => e a
  | none => if w = 31 then t1 else L1TS m p q k t e (missBit w)

/-- First-order upper solve `T1TS` (divided by `t ≠ 0`). -/
def T1TS (m : TwoStepMask) (p q k t : K) (e : Fin 26 → K) (i : Fin 5) : K :=
  -∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
    segreGrad (m.segreParams p q) v * z1TS m p q k t e 0 (insertBit v i true)

/-- Second-order lower solve `B2TS` on face `j : Fin 5`. -/
def B2TS (m : TwoStepMask) (p q k t : K) (h : Fin 120 → K) (e : Fin 26 → K) (j : Fin 5) : K :=
  -∑ idx : Fin 120, h idx *
    z1TS m p q k t e 0 (insertBit (pairOf idx).1 j false) *
    z1TS m p q k t e 0 (insertBit (pairOf idx).2 j false)

/-- Second-order value at any 5-cube vertex `w ≠ 31`. -/
def z2TS (m : TwoStepMask) (p q k t : K) (h : Fin 120 → K) (e : Fin 26 → K) (w : Fin 32) : K :=
  match initIdxOpt w with
  | some _ => 0
  | none => if w = 31 then 0 else B2TS m p q k t h e (missBit w)

/-- Second-order upper solve `Q2TS` (`t * coeff 2 (x 31)`) on upper face `i : Fin 5`. -/
def Q2TS (m : TwoStepMask) (p q k t : K) (h : Fin 120 → K) (e : Fin 26 → K) (i : Fin 5) : K :=
  -t * (∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
      segreGrad (m.segreParams p q) v * z2TS m p q k t h e (insertBit v i true)) -
    ∑ idx : Fin 120, h idx *
      z1TS m p q k t e (T1TS m p q k t e 0) (insertBit (pairOf idx).1 i true) *
      z1TS m p q k t e (T1TS m p q k t e 0) (insertBit (pairOf idx).2 i true)

end TwoStepJetSemantic

section TwoStepJetExtract

variable {K : Type*} [Field K]

private theorem sum_vertex4_eq_fin16' (f : Vertex 4 → K) :
    ∑ v : Vertex 4, f v = ∑ n : Fin 16, f (vtx n) :=
  (Fintype.sum_equiv vtxEquiv (fun n ↦ f (vtx n)) f fun _ ↦ rfl).symm

private theorem insertBit_false_ne_31' (v : Fin 16) (j : Fin 5) : insertBit v j false ≠ 31 := by
  revert v j; decide

private theorem initIdxOpt_31' : initIdxOpt 31 = none := by decide

/-- Extract `Q2TS m p q k t (quadHessian P) e face - Q2TS m p q k t (quadHessian P) e 0 = 0`
at any nonzero slope ratio `t ≠ 0` from `exists_jet_tower_at`. -/
theorem twoStep_Q2TS_eq_zero [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (h : IsQuadric P) (hc : Consistent5 (polyFn P))
    {m : TwoStepMask} {p q k t : K} (ht : t ≠ 0)
    (u : ℕ → K)
    (hu0 : eval (fun w : Vertex 4 ↦ u (weight w)) P = 0)
    (hu1 : eval (fun w : Vertex 4 ↦ u (weight w + 1)) P = 0)
    (hg0 : ∀ v : Fin 16,
      eval (fun w : Vertex 4 ↦ u (weight w)) (pderiv (vtx v) P) =
        segreGrad (m.segreParams p q) v + k * t * m.transVec v)
    (hg1 : ∀ v : Fin 16,
      eval (fun w : Vertex 4 ↦ u (weight w + 1)) (pderiv (vtx v) P) =
        t * segreGrad (m.segreParams p q) v)
    (face : Fin 5) (e : Fin 26 → K) :
    Q2TS m p q k t (quadHessian P) e face - Q2TS m p q k t (quadHessian P) e 0 = 0 := by
  let bg : Vertex 5 → K := fun z ↦ u (weight z)
  have hbg_low (j : Fin 5) :
      (fun w : Vertex 4 ↦ bg (Fin.insertNth j false w)) = fun w ↦ u (weight w) := by
    funext w; simp [bg, Cube.CountingCompletion.weight_insertNth]
  have hbg_up (i : Fin 5) :
      (fun w : Vertex 4 ↦ bg (Fin.insertNth i true w)) = fun w ↦ u (weight w + 1) := by
    funext w; simp [bg, Cube.CountingCompletion.weight_insertNth, add_comm]
  have hw_top4 : weight top4V = 4 := by decide
  have hupd_low : update (LayeredBackground.lowerProfile u) top4V (u 4) =
      fun w : Vertex 4 ↦ u (weight w) := by
    funext w
    by_cases hw : w = top4V
    · subst hw; simp [hw_top4]
    · rw [update_of_ne hw]
      have hlt := Cube.CountingCompletion.weight_lt_of_ne_top w hw
      simp [LayeredBackground.lowerProfile, hlt]
  have hl_eq : slope4 (polyFn P) (LayeredBackground.lowerProfile u) = 1 := by
    have hs : slope4 (polyFn P) (LayeredBackground.lowerProfile u) =
        slope4 (polyFn P) (update (LayeredBackground.lowerProfile u) top4V (u 4)) := by
      simp [slope4]
    rw [hs, slope4_eq_eval_pderiv_top4V h, hupd_low, ← vtx_top, hg0 15, segreGrad_top,
      TwoStepMask.transVec_top]
    ring
  have hl : slope4 (polyFn P) (LayeredBackground.lowerProfile u) ≠ 0 := by rw [hl_eq]; exact one_ne_zero
  have hsolve_low : solve4 (polyFn P) (LayeredBackground.lowerProfile u) = u 4 := by
    symm
    rw [← solve4_spec (multiAffine4_polyFn h.1) (LayeredBackground.lowerProfile u) hl]
    change eval (update (LayeredBackground.lowerProfile u) top4V (u 4)) P = 0
    rw [hupd_low]; exact hu0
  have hupd_up : update (LayeredBackground.upperProfile (polyFn P) u) top4V (u 5) =
      fun w : Vertex 4 ↦ u (weight w + 1) := by
    funext w
    by_cases hw : w = top4V
    · subst hw; simp [hw_top4]
    · rw [update_of_ne hw]
      have hlt := Cube.CountingCompletion.weight_lt_of_ne_top w hw
      simp only [LayeredBackground.upperProfile, hsolve_low]
      by_cases h3 : 1 + weight w < 4
      · simp [h3, add_comm]
      · have hw3 : 1 + weight w = 4 := by omega
        have hw3' : weight w + 1 = 4 := by omega
        simp [hw3, hw3']
  have hu_eq : slope4 (polyFn P) (LayeredBackground.upperProfile (polyFn P) u) = t := by
    have hs : slope4 (polyFn P) (LayeredBackground.upperProfile (polyFn P) u) =
        slope4 (polyFn P) (update (LayeredBackground.upperProfile (polyFn P) u) top4V (u 5)) := by
      simp [slope4]
    rw [hs, slope4_eq_eval_pderiv_top4V h, hupd_up, ← vtx_top, hg1 15, segreGrad_top, mul_one]
  have hu : slope4 (polyFn P) (LayeredBackground.upperProfile (polyFn P) u) ≠ 0 := hu_eq ▸ ht
  have hhr : ForwardRegular4 (polyFn P) (fun z : InitialVertex 4 ↦ bg z.val) :=
    (LayeredBackground.forwardRegular4_initial_iff (polyFn P) u).mpr ⟨hl, hu⟩
  let aInit : InitialData 4 (PowerSeries K) := fun z ↦
    PowerSeries.C (bg z.val) + PowerSeries.monomial 1 (toInitialData e z)
  have ha0 : ∀ z, PowerSeries.constantCoeff (aInit z) = bg z.val := fun z ↦ by
    change PowerSeries.constantCoeff (PowerSeries.C (bg z.val) + PowerSeries.monomial 1 (toInitialData e z)) = bg z.val
    rw [map_add, PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.coeff_monomial]
    simp
  have ha1 : ∀ z, PowerSeries.coeff 1 (aInit z) = toInitialData e z := fun z ↦ by
    simp [aInit]
  have ha2 : ∀ z, PowerSeries.coeff 2 (aInit z) = 0 := fun z ↦ by
    simp [aInit, PowerSeries.coeff_monomial]
  obtain ⟨x, hx_init, _, hrec⟩ :=
    exists_jet_tower_at h.1 hc bg hhr
      (fun j ↦ by show eval _ P = 0; rw [hbg_low j]; exact hu0)
      (by show eval _ P = 0; rw [hbg_up 0]; exact hu1)
      aInit ha0
  have hx1_init (w : Fin 32) (a' : Fin 26) (hw : initIdxOpt w = some a') :
      PowerSeries.coeff 1 (x (vtx5 w)) = e a' := by
    have hbit : initBit a' = w := (initIdxOpt_some_iff w a').mp hw
    subst hbit
    have := hx_init (initVtx a')
    change x (vtx5 (initBit a')) = aInit (initVtx a') at this
    rw [this, ha1, toInitialData_initVtx]
  have hx2_init (w : Fin 32) (a' : Fin 26) (hw : initIdxOpt w = some a') :
      PowerSeries.coeff 2 (x (vtx5 w)) = 0 := by
    have hbit : initBit a' = w := (initIdxOpt_some_iff w a').mp hw
    subst hbit
    have := hx_init (initVtx a')
    change x (vtx5 (initBit a')) = aInit (initVtx a') at this
    rw [this, ha2]
  -- Order 1, lower face `j`
  have hc1_w4 (j : Fin 5) : PowerSeries.coeff 1 (x (vtx5 (w4Bit j))) = L1TS m p q k t e j := by
    have hr := hrec 1 zero_lt_one j false
    rw [faceJetForcing_one_eq_zero, zero_add, sum_vertex4_eq_fin16'] at hr
    have hsum : ∑ n : Fin 16, eval (fun w ↦ bg (Fin.insertNth j false w)) (pderiv (vtx n) P) *
          PowerSeries.coeff 1 (x (Fin.insertNth j false (vtx n))) =
        ∑ n : Fin 16, (segreGrad (m.segreParams p q) n + k * t * m.transVec n) *
          PowerSeries.coeff 1 (x (vtx5 (insertBit n j false))) := by
      refine Finset.sum_congr rfl fun n _ ↦ by rw [hbg_low j, hg0 n, vtx5_insertBit]
    rw [hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (15 : Fin 16)), segreGrad_top,
      TwoStepMask.transVec_top] at hr
    have htop : PowerSeries.coeff 1 (x (vtx5 (w4Bit j))) =
        -∑ n ∈ (Finset.univ : Finset (Fin 16)).erase 15,
          (segreGrad (m.segreParams p q) n + k * t * m.transVec n) *
            PowerSeries.coeff 1 (x (vtx5 (insertBit n j false))) := by
      change PowerSeries.coeff 1 (x (vtx5 (insertBit 15 j false))) = _
      linear_combination hr
    rw [htop, L1TS]; congr 1
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hlt := insertBit_false_lt_top v (Finset.ne_of_mem_erase hv) j
    cases ho : initIdxOpt (insertBit v j false) with
    | none => exfalso; have := (initIdxOpt_none_iff _).mp ho; omega
    | some a' => rw [hx1_init _ a' ho]
  have hc1_ne31 (w : Fin 32) (hw : w ≠ 31) :
      PowerSeries.coeff 1 (x (vtx5 w)) = z1TS m p q k t e 0 w := by
    unfold z1TS
    cases ho : initIdxOpt w with
    | some a' => exact hx1_init w a' ho
    | none =>
      rw [ite_eq_right hw]
      have hwb := w4Bit_missBit_of_none w hw ho
      conv_lhs => rw [← hwb]
      exact hc1_w4 (missBit w)
  -- Order 1, upper face `i`
  have hc1_31 (i : Fin 5) : PowerSeries.coeff 1 (x (vtx5 31)) = T1TS m p q k t e i := by
    have hr := hrec 1 zero_lt_one i true
    rw [faceJetForcing_one_eq_zero, zero_add, sum_vertex4_eq_fin16'] at hr
    have hsum : ∑ n : Fin 16, eval (fun w ↦ bg (Fin.insertNth i true w)) (pderiv (vtx n) P) *
          PowerSeries.coeff 1 (x (Fin.insertNth i true (vtx n))) =
        t * ∑ n : Fin 16, segreGrad (m.segreParams p q) n *
          PowerSeries.coeff 1 (x (vtx5 (insertBit n i true))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ by rw [hbg_up i, hg1 n, vtx5_insertBit]; ring
    rw [hsum] at hr
    have hr0 := (mul_eq_zero.mp hr).resolve_left ht
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (15 : Fin 16)), segreGrad_top, one_mul,
      insertBit_true_top] at hr0
    have htop : PowerSeries.coeff 1 (x (vtx5 31)) =
        -∑ n ∈ (Finset.univ : Finset (Fin 16)).erase 15,
          segreGrad (m.segreParams p q) n * PowerSeries.coeff 1 (x (vtx5 (insertBit n i true))) := by
      linear_combination hr0
    rw [htop, T1TS]; congr 1
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    rw [hc1_ne31 _ (insertBit_true_ne_top v (Finset.ne_of_mem_erase hv) i)]
  have hc1_all (w : Fin 32) :
      PowerSeries.coeff 1 (x (vtx5 w)) = z1TS m p q k t e (T1TS m p q k t e 0) w := by
    by_cases hw : w = 31
    · subst hw; rw [hc1_31 0]; simp [z1TS, initIdxOpt_31']
    · rw [hc1_ne31 w hw]; unfold z1TS; cases initIdxOpt w <;> simp [hw]
  -- Order 2, lower face `j`
  have hc2_w4 (j : Fin 5) :
      PowerSeries.coeff 2 (x (vtx5 (w4Bit j))) = B2TS m p q k t (quadHessian P) e j := by
    have hr := hrec 2 (by omega) j false
    rw [faceJetForcing_two_of_isQuadric h, sum_vertex4_eq_fin16'] at hr
    have hsum : ∑ n : Fin 16, eval (fun w ↦ bg (Fin.insertNth j false w)) (pderiv (vtx n) P) *
          PowerSeries.coeff 2 (x (Fin.insertNth j false (vtx n))) =
        PowerSeries.coeff 2 (x (vtx5 (w4Bit j))) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (15 : Fin 16))]
      have hrest : ∑ n ∈ (Finset.univ : Finset (Fin 16)).erase 15,
          eval (fun w ↦ bg (Fin.insertNth j false w)) (pderiv (vtx n) P) *
            PowerSeries.coeff 2 (x (Fin.insertNth j false (vtx n))) = 0 := by
        apply Finset.sum_eq_zero; intro v hv
        rw [← vtx5_insertBit]
        have hlt := insertBit_false_lt_top v (Finset.ne_of_mem_erase hv) j
        cases ho : initIdxOpt (insertBit v j false) with
        | none => exfalso; have := (initIdxOpt_none_iff _).mp ho; omega
        | some a' => rw [hx2_init _ a' ho, mul_zero]
      rw [hrest, add_zero, hbg_low j, hg0 15, segreGrad_top, TwoStepMask.transVec_top,
        ← vtx5_insertBit]
      change (1 + k * t * 0) * PowerSeries.coeff 2 (x (vtx5 (w4Bit j))) = _
      ring
    rw [hsum] at hr
    have htop : PowerSeries.coeff 2 (x (vtx5 (w4Bit j))) =
        -∑ idx : Fin 120, quadHessian P idx *
          PowerSeries.coeff 1 (x (vtx5 (insertBit (pairOf idx).1 j false))) *
          PowerSeries.coeff 1 (x (vtx5 (insertBit (pairOf idx).2 j false))) := by
      linear_combination hr
    rw [htop, B2TS]; congr 1
    refine Finset.sum_congr rfl fun idx _ ↦ by
      rw [hc1_ne31 _ (insertBit_false_ne_31' _ j), hc1_ne31 _ (insertBit_false_ne_31' _ j)]
  have hc2_ne31 (w : Fin 32) (hw : w ≠ 31) :
      PowerSeries.coeff 2 (x (vtx5 w)) = z2TS m p q k t (quadHessian P) e w := by
    unfold z2TS
    cases ho : initIdxOpt w with
    | some a' => exact hx2_init w a' ho
    | none =>
      rw [ite_eq_right hw]
      have hwb := w4Bit_missBit_of_none w hw ho
      conv_lhs => rw [← hwb]
      exact hc2_w4 (missBit w)
  -- Order 2, upper face `i`
  have hc2_31 (i : Fin 5) :
      t * PowerSeries.coeff 2 (x (vtx5 31)) = Q2TS m p q k t (quadHessian P) e i := by
    have hr := hrec 2 (by omega) i true
    rw [faceJetForcing_two_of_isQuadric h, sum_vertex4_eq_fin16'] at hr
    have hsum : ∑ n : Fin 16, eval (fun w ↦ bg (Fin.insertNth i true w)) (pderiv (vtx n) P) *
          PowerSeries.coeff 2 (x (Fin.insertNth i true (vtx n))) =
        t * PowerSeries.coeff 2 (x (vtx5 31)) +
        t * ∑ n ∈ (Finset.univ : Finset (Fin 16)).erase 15,
          segreGrad (m.segreParams p q) n * PowerSeries.coeff 2 (x (vtx5 (insertBit n i true))) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (15 : Fin 16)), Finset.mul_sum]
      congr 1
      · rw [hbg_up i, hg1 15, segreGrad_top, mul_one, ← vtx5_insertBit, insertBit_true_top]
      · refine Finset.sum_congr rfl fun n _ ↦ by rw [hbg_up i, hg1 n, vtx5_insertBit]; ring
    rw [hsum] at hr
    have htop : t * PowerSeries.coeff 2 (x (vtx5 31)) =
        -t * (∑ n ∈ (Finset.univ : Finset (Fin 16)).erase 15,
          segreGrad (m.segreParams p q) n * PowerSeries.coeff 2 (x (vtx5 (insertBit n i true)))) -
        ∑ idx : Fin 120, quadHessian P idx *
          PowerSeries.coeff 1 (x (vtx5 (insertBit (pairOf idx).1 i true))) *
          PowerSeries.coeff 1 (x (vtx5 (insertBit (pairOf idx).2 i true))) := by
      linear_combination hr
    rw [htop, Q2TS]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun v hv ↦ by
        rw [hc2_ne31 _ (insertBit_true_ne_top v (Finset.ne_of_mem_erase hv) i)]
    · refine Finset.sum_congr rfl fun idx _ ↦ by rw [hc1_all, hc1_all]
  exact sub_eq_zero.mpr ((hc2_31 face).symm.trans (hc2_31 0))

end TwoStepJetExtract

/-! ## 3. Fast O(1) pure-kernel symbolic two-step row generator (`twoStepJetRow`) + Soundness -/

/-- Parameter map `0 ↦ p, 1 ↦ q, 2 ↦ k` into `K`. -/
def extPQK {K : Type*} [Zero K] (p q k : K) : ℕ → K
  | 0 => p
  | 1 => q
  | 2 => k
  | _ => 0

/-- O(1) lookup table for `initIdxOpt`. -/
def fastInitIdxOpt (w : Fin 32) : Option (Fin 26) :=
  match w.val with
  | 0 => some 0 | 1 => some 1 | 2 => some 2 | 3 => some 3
  | 4 => some 4 | 5 => some 5 | 6 => some 6 | 7 => some 7
  | 8 => some 8 | 9 => some 9 | 10 => some 10 | 11 => some 11
  | 12 => some 12 | 13 => some 13 | 14 => some 14 | 15 => none
  | 16 => some 15 | 17 => some 16 | 18 => some 17 | 19 => some 18
  | 20 => some 19 | 21 => some 20 | 22 => some 21 | 23 => none
  | 24 => some 22 | 25 => some 23 | 26 => some 24 | 27 => none
  | 28 => some 25 | 29 => none | 30 => none | _ => none

theorem fastInitIdxOpt_eq (w : Fin 32) : fastInitIdxOpt w = initIdxOpt w := by
  revert w; decide +kernel

/-- O(1) lookup table for `missBit` on weight-4 vertices. -/
def fastMissBit (w : Fin 32) : Fin 5 :=
  match w.val with
  | 30 => 0 | 29 => 1 | 27 => 2 | 23 => 3 | 15 => 4 | _ => 0

theorem fastMissBit_eq (w : Fin 32) (hw : w ≠ 31) (hn : initIdxOpt w = none) :
    fastMissBit w = missBit w := by
  revert w hw hn; decide +kernel

/-- O(1) bit insertion matching `insertBit`. -/
def fastInsertBit (v : Fin 16) (i : Fin 5) (b : Bool) : Fin 32 :=
  let sh : ℕ := match i with | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16
  let lo := v.val % sh
  let hi := v.val / sh
  ⟨(lo + (if b then sh else 0) + hi * (sh * 2)) % 32, Nat.mod_lt _ (by decide)⟩

theorem fastInsertBit_eq (v : Fin 16) (i : Fin 5) (b : Bool) :
    fastInsertBit v i b = insertBit v i b := by
  revert v i b; decide +kernel

/-- The 3 non-top active vertices of mask `m`:
* `vBoth m` (weight 2, `segreGrad = p * q`),
* `vA0 m` (weight 3, missing `act0`, `segreGrad = p`),
* `vA1 m` (weight 3, missing `act1`, `segreGrad = q`). -/
def TwoStepMask.vBoth : TwoStepMask → Fin 16
  | .m03 => 3 | .m05 => 5 | .m06 => 6 | .m09 => 9 | .m10 => 10 | .m12 => 12

def TwoStepMask.vA0 : TwoStepMask → Fin 16
  | .m03 => 11 | .m05 => 13 | .m06 => 14 | .m09 => 13 | .m10 => 14 | .m12 => 14

def TwoStepMask.vA1 : TwoStepMask → Fin 16
  | .m03 => 7 | .m05 => 7 | .m06 => 7 | .m09 => 11 | .m10 => 11 | .m12 => 13

/-- Balanced 5-tuple for O(1) lookup by `Fin 5`. -/
abbrev Vec5 (α : Type*) := α × α × α × α × α

def mkVec5 {α : Type*} (f : Fin 5 → α) : Vec5 α := (f 0, f 1, f 2, f 3, f 4)

def getVec5 {α : Type*} (t : Vec5 α) (i : Fin 5) : α :=
  match i.val with
  | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | 3 => t.2.2.2.1 | _ => t.2.2.2.2

theorem getVec5_mkVec5 {α : Type*} (f : Fin 5 → α) (i : Fin 5) : getVec5 (mkVec5 f) i = f i := by
  fin_cases i <;> rfl

/-- Balanced 16-tuple for O(1) lookup by `Fin 16`. -/
abbrev Vec4 (α : Type*) := (α × α) × (α × α)
abbrev Vec16 (α : Type*) := Vec4 (Vec4 α)

def mkVec16 {α : Type*} (f : Fin 16 → α) : Vec16 α :=
  ((((f 0, f 1), (f 2, f 3)), ((f 4, f 5), (f 6, f 7))),
   (((f 8, f 9), (f 10, f 11)), ((f 12, f 13), (f 14, f 15))))

def getVec16 {α : Type*} (t : Vec16 α) (v : Fin 16) : α :=
  match v.val with
  | 0 => t.1.1.1.1 | 1 => t.1.1.1.2 | 2 => t.1.1.2.1 | 3 => t.1.1.2.2
  | 4 => t.1.2.1.1 | 5 => t.1.2.1.2 | 6 => t.1.2.2.1 | 7 => t.1.2.2.2
  | 8 => t.2.1.1.1 | 9 => t.2.1.1.2 | 10 => t.2.1.2.1 | 11 => t.2.1.2.2
  | 12 => t.2.2.1.1 | 13 => t.2.2.1.2 | 14 => t.2.2.2.1 | _ => t.2.2.2.2

theorem getVec16_mkVec16 {α : Type*} (f : Fin 16 → α) (v : Fin 16) : getVec16 (mkVec16 f) v = f v := by
  fin_cases v <;> rfl

/-- Zero-duplication pattern-matching polynomial helpers (no call-by-name re-evaluation in kernel). -/
def paddF : FPoly → FPoly → FPoly
  | [], q => q
  | t :: p, [] => t :: p
  | t :: p, s :: q => paddAux t p (padd p) (s :: q)

def pmulF : FPoly → FPoly → FPoly
  | [], _ => []
  | _, [] => []
  | t :: p, s :: q => pmul (t :: p) (s :: q)

def pnegF : FPoly → FPoly
  | [] => []
  | t :: p => pscale (-1, []) (t :: p)

def pscaleMonoF (t : ℤ × FMono) : FPoly → FPoly
  | [] => []
  | s :: p => if izero t.1 then [] else pscale t (s :: p)

def pscaleIntF (c : ℤ) (m : FMono) : FPoly :=
  if izero c then [] else [(c, m)]

/-- Zero-duplication `LinRow` merge addition (never evaluates `padd p q` twice in kernel!). -/
def linAddAuxF (j : ℕ) (p : FPoly) (r1 : LinRow) (rec : LinRow → LinRow) : LinRow → LinRow
  | [] => match p with | [] => r1 | t :: ts => (j, t :: ts) :: r1
  | (k, q) :: r2 =>
    if Nat.beq j k then
      match paddF p q with
      | [] => rec r2
      | s :: ss => (j, s :: ss) :: rec r2
    else if Nat.blt j k then
      match p with
      | [] => rec ((k, q) :: r2)
      | t :: ts => (j, t :: ts) :: rec ((k, q) :: r2)
    else
      (k, q) :: linAddAuxF j p r1 rec r2

def linAddF : LinRow → LinRow → LinRow
  | [], r2 => r2
  | (j, p) :: r1, r2 => linAddAuxF j p r1 (linAddF r1) r2

/-- Zero-duplication `LinRow` scaling (never evaluates `pmul s p` twice in kernel!). -/
def linScaleF : FPoly → LinRow → LinRow
  | [], _ => []
  | _, [] => []
  | s0 :: ss, (j, p) :: rest =>
    match pmulF (s0 :: ss) p with
    | [] => linScaleF (s0 :: ss) rest
    | q0 :: qs => (j, q0 :: qs) :: linScaleF (s0 :: ss) rest

def linNegF : LinRow → LinRow
  | [] => []
  | (j, p) :: rest =>
    match pnegF p with
    | [] => linNegF rest
    | q0 :: qs => (j, q0 :: qs) :: linNegF rest

def linMergePairsF : List LinRow → List LinRow
  | [] => []
  | [r] => [r]
  | r1 :: r2 :: rest => linAddF r1 r2 :: linMergePairsF rest

def linSumF : ℕ → List LinRow → LinRow
  | _, [] => []
  | _, [r] => r
  | 0, r :: rs => (r :: rs).foldr linAddF []
  | fuel + 1, r :: rs => linSumF fuel (linMergePairsF (r :: rs))

/-- Fast O(1) first-order lower solve `L1TS = L0 + t * L1` using only the 5 active/transient slots. -/
def L1TSFast (m : TwoStepMask) (e : Fin 26 → ℤ) (j : Fin 5) : FPoly × FPoly :=
  let getE (v : Fin 16) : ℤ :=
    match fastInitIdxOpt (fastInsertBit v j false) with
    | some a => e a
    | none => 0
  let eBoth := getE m.vBoth
  let eA0 := getE m.vA0
  let eA1 := getE m.vA1
  let eT0 := getE m.transBit0
  let eT1 := getE m.transBit1
  let s0 := paddF (pscaleIntF (-eBoth) [(0, 1), (1, 1)])
              (paddF (pscaleIntF (-eA0) [(0, 1)]) (pscaleIntF (-eA1) [(1, 1)]))
  let s1 := pscaleIntF (eT1 - eT0) [(2, 1)]
  (s0, s1)

/-- Fast O(1) first-order value `z1TS` at `w : Fin 32` using precomputed `Ls` and `t1`. -/
def z1TSFast (e : Fin 26 → ℤ) (Ls : Vec5 (FPoly × FPoly)) (t1 : FPoly × FPoly) (w : Fin 32) :
    FPoly × FPoly :=
  match fastInitIdxOpt w with
  | some a => (if izero (e a) then [] else [(e a, [])], [])
  | none => if w = 31 then t1 else getVec5 Ls (fastMissBit w)

/-- Fast O(1) first-order upper solve `T1TS(0)` using only the 3 active non-top slots. -/
def T1TSFast0 (m : TwoStepMask) (e : Fin 26 → ℤ) (Ls : Vec5 (FPoly × FPoly)) : FPoly × FPoly :=
  let zBoth := z1TSFast e Ls ([], []) (fastInsertBit m.vBoth 0 true)
  let zA0 := z1TSFast e Ls ([], []) (fastInsertBit m.vA0 0 true)
  let zA1 := z1TSFast e Ls ([], []) (fastInsertBit m.vA1 0 true)
  let s0 := paddF (pscaleMonoF (-1, [(0, 1), (1, 1)]) zBoth.1)
              (paddF (pscaleMonoF (-1, [(0, 1)]) zA0.1) (pscaleMonoF (-1, [(1, 1)]) zA1.1))
  let s1 := paddF (pscaleMonoF (-1, [(0, 1), (1, 1)]) zBoth.2)
              (paddF (pscaleMonoF (-1, [(0, 1)]) zA0.2) (pscaleMonoF (-1, [(1, 1)]) zA1.2))
  (s0, s1)

/-- Single-degree product projections of `(a0 + t a1) * (b0 + t b1)`. -/
def mulLinTAt : Fin 3 → FPoly × FPoly → FPoly × FPoly → FPoly
  | 0, (a0, _), (b0, _) => pmulF a0 b0
  | 1, (a0, a1), (b0, b1) => paddF (pmulF a0 b1) (pmulF a1 b0)
  | 2, (_, a1), (_, b1) => pmulF a1 b1

/-- O(1) closed-form pair index in `0..119` for `0 ≤ u < v < 16`. -/
def pairIdxFast (u v : Fin 16) : ℕ :=
  u.val * (31 - u.val) / 2 + (v.val - u.val - 1)

theorem pairIdxFast_pairOf (k : Fin 120) :
    pairIdxFast (pairOf k).1 (pairOf k).2 = k.val := by
  revert k; decide +kernel

/-- Extract ONLY the nonzero `(v, z_v)` entries from a face (typically 1–4 entries out of 16!).
Each `f v` is pattern-matched ONCE, avoiding call-by-name re-evaluation in the Lean kernel. -/
def sparseZ (f : Fin 16 → FPoly × FPoly) : List (Fin 16) → List (Fin 16 × FPoly × FPoly)
  | [] => []
  | v :: vs =>
    match f v with
    | ([], []) => sparseZ f vs
    | (a, b) => (v, a, b) :: sparseZ f vs

/-- Pairwise products of `(u, zu)` against all later `(v, zv)` in a sparse face list. -/
def pairRowWithHead (d : Fin 3) (u : Fin 16) (zu : FPoly × FPoly) :
    List (Fin 16 × FPoly × FPoly) → LinRow
  | [] => []
  | (v, zv) :: rest =>
    match mulLinTAt d zu zv with
    | [] => pairRowWithHead d u zu rest
    | c0 :: cs => (pairIdxFast u v, c0 :: cs) :: pairRowWithHead d u zu rest

/-- All pairwise products `u < v` on a sparse face list (at most ~6 pairs instead of 120!). -/
def facePairLinRow (d : Fin 3) : List (Fin 16 × FPoly × FPoly) → LinRow
  | [] => []
  | (u, zu) :: rest => linAddF (pairRowWithHead d u zu rest) (facePairLinRow d rest)

/-- Fast sparse `LinRow` for the `t^tdeg` coefficient of `Q2TS` on upper face `i`. -/
def faceRowAt (m : TwoStepMask) (e : Fin 26 → ℤ) (Ls : Vec5 (FPoly × FPoly))
    (t1 : FPoly × FPoly) (i : Fin 5) (tdeg : Fin 4) : LinRow :=
  let all16 : List (Fin 16) := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
  match tdeg with
  | 0 =>
    let zU := sparseZ (fun v ↦ z1TSFast e Ls t1 (fastInsertBit v i true)) all16
    linNegF (facePairLinRow 0 zU)
  | 1 =>
    let zU := sparseZ (fun v ↦ z1TSFast e Ls t1 (fastInsertBit v i true)) all16
    let j0 := fastMissBit (fastInsertBit m.vA0 i true)
    let j1 := fastMissBit (fastInsertBit m.vA1 i true)
    let zL0 := sparseZ (fun v ↦ z1TSFast e Ls ([], []) (fastInsertBit v j0 false)) all16
    let zL1 := sparseZ (fun v ↦ z1TSFast e Ls ([], []) (fastInsertBit v j1 false)) all16
    linAddF (linNegF (facePairLinRow 1 zU))
      (linAddF (linScaleF [(1, [(0, 1)])] (facePairLinRow 0 zL0))
               (linScaleF [(1, [(1, 1)])] (facePairLinRow 0 zL1)))
  | 2 =>
    let zU := sparseZ (fun v ↦ z1TSFast e Ls t1 (fastInsertBit v i true)) all16
    let j0 := fastMissBit (fastInsertBit m.vA0 i true)
    let j1 := fastMissBit (fastInsertBit m.vA1 i true)
    let zL0 := sparseZ (fun v ↦ z1TSFast e Ls ([], []) (fastInsertBit v j0 false)) all16
    let zL1 := sparseZ (fun v ↦ z1TSFast e Ls ([], []) (fastInsertBit v j1 false)) all16
    linAddF (linNegF (facePairLinRow 2 zU))
      (linAddF (linScaleF [(1, [(0, 1)])] (facePairLinRow 1 zL0))
               (linScaleF [(1, [(1, 1)])] (facePairLinRow 1 zL1)))
  | 3 =>
    let j0 := fastMissBit (fastInsertBit m.vA0 i true)
    let j1 := fastMissBit (fastInsertBit m.vA1 i true)
    let zL0 := sparseZ (fun v ↦ z1TSFast e Ls ([], []) (fastInsertBit v j0 false)) all16
    let zL1 := sparseZ (fun v ↦ z1TSFast e Ls ([], []) (fastInsertBit v j1 false)) all16
    linAddF (linScaleF [(1, [(0, 1)])] (facePairLinRow 2 zL0))
            (linScaleF [(1, [(1, 1)])] (facePairLinRow 2 zL1))

/-- Symbolic `LinRow` for the `t^tdeg` coefficient of `Q2TS ... face - Q2TS ... 0` at tangent `e`. -/
def twoStepJetRowOfTangent (m : TwoStepMask) (face : Fin 5) (e : Fin 26 → ℤ)
    (tdeg : Fin 4) : LinRow :=
  let Ls := mkVec5 (L1TSFast m e)
  let t1 := T1TSFast0 m e Ls
  linAddF (faceRowAt m e Ls t1 face tdeg) (linNegF (faceRowAt m e Ls t1 0 tdeg))

/-- Symbolic `LinRow` for the `e_a * e_b * t^tdeg` coefficient on upper face `face`. -/
def twoStepJetRow (m : TwoStepMask) (face : Fin 5) (a b : Fin 26) (tdeg : Fin 4) : LinRow :=
  if a = b then
    twoStepJetRowOfTangent m face (basisInt a) tdeg
  else
    linAddF
      (twoStepJetRowOfTangent m face (fun x ↦ basisInt a x + basisInt b x) tdeg)
      (linNegF
        (linAddF (twoStepJetRowOfTangent m face (basisInt a) tdeg)
                 (twoStepJetRowOfTangent m face (basisInt b) tdeg)))

section TwoStepSymbolicSoundness

variable {K : Type*} [CommRing K]

private theorem eval_paddF (p q : FPoly) (c : ℕ → K) :
    FPoly.eval (paddF p q) c = FPoly.eval p c + FPoly.eval q c := by
  cases p with
  | nil => simp [paddF]
  | cons t p =>
    cases q with
    | nil => simp [paddF]
    | cons s q => exact eval_padd (t :: p) (s :: q) c

private theorem eval_pmulF (p q : FPoly) (c : ℕ → K) :
    FPoly.eval (pmulF p q) c = FPoly.eval p c * FPoly.eval q c := by
  cases p with
  | nil => simp [pmulF]
  | cons t p =>
    cases q with
    | nil => simp [pmulF]
    | cons s q => exact eval_pmul (t :: p) (s :: q) c

private theorem eval_pnegF (p : FPoly) (c : ℕ → K) :
    FPoly.eval (pnegF p) c = -FPoly.eval p c := by
  cases p with
  | nil => simp [pnegF]
  | cons t p => rw [pnegF, eval_pscale]; simp

private theorem eval_pscaleMonoF (t : ℤ × FMono) (p : FPoly) (c : ℕ → K) :
    FPoly.eval (pscaleMonoF t p) c = (t.1 : K) * FMono.eval t.2 c * FPoly.eval p c := by
  cases p with
  | nil => simp [pscaleMonoF]
  | cons s p =>
    unfold pscaleMonoF
    split_ifs with ht
    · rw [eq_zero_of_izero ht]; simp
    · exact eval_pscale t (s :: p) c

private theorem eval_pscaleIntF (a : ℤ) (m : FMono) (c : ℕ → K) :
    FPoly.eval (pscaleIntF a m) c = (a : K) * FMono.eval m c := by
  unfold pscaleIntF
  split_ifs with h
  · rw [eq_zero_of_izero h]; simp
  · simp [FPoly.eval]

private theorem linEval_linAddAuxF (j : ℕ) (p : FPoly) (r1 : LinRow) (rec : LinRow → LinRow)
    (c h : ℕ → K)
    (hrec : ∀ x, linEval c h (rec x) = linEval c h r1 + linEval c h x) (r2 : LinRow) :
    linEval c h (linAddAuxF j p r1 rec r2) = linEval c h ((j, p) :: r1) + linEval c h r2 := by
  induction r2 with
  | nil =>
    cases p <;> simp [linAddAuxF]
  | cons t r2 ih =>
    rcases t with ⟨k, q⟩
    unfold linAddAuxF
    by_cases hjk : Nat.beq j k = true
    · simp only [hjk, ite_true]
      have hk : j = k := Nat.eq_of_beq_eq_true hjk
      subst hk
      cases hs : paddF p q with
      | nil =>
        have hs0 : FPoly.eval p c + FPoly.eval q c = 0 := by
          rw [← eval_paddF, hs]; rfl
        simp only [hrec, linEval_cons]
        linear_combination -(h j) * hs0
      | cons s ss =>
        have hse : FPoly.eval (s :: ss) c = FPoly.eval p c + FPoly.eval q c := by
          rw [← hs, eval_paddF]
        simp only [linEval_cons, hrec, hse]; ring
    · simp only [hjk, Bool.false_eq_true, ite_false]
      by_cases hlt : Nat.blt j k = true
      · simp only [hlt, ite_true]
        cases p with
        | nil => simp only [hrec, linEval_cons, FPoly.eval_nil, zero_mul, zero_add]
        | cons t ts => simp only [linEval_cons, hrec]; ring
      · simp only [hlt, Bool.false_eq_true, ite_false, linEval_cons, ih]; ring

theorem linEval_linAddF (r1 r2 : LinRow) (c h : ℕ → K) :
    linEval c h (linAddF r1 r2) = linEval c h r1 + linEval c h r2 := by
  induction r1 generalizing r2 with
  | nil => simp [linAddF]
  | cons t r1 ih =>
    rcases t with ⟨j, p⟩
    exact linEval_linAddAuxF j p r1 (linAddF r1) c h ih r2

theorem linEval_linScaleF (s : FPoly) (r : LinRow) (c h : ℕ → K) :
    linEval c h (linScaleF s r) = FPoly.eval s c * linEval c h r := by
  cases s with
  | nil => simp [linScaleF]
  | cons s0 ss =>
    induction r with
    | nil => simp [linScaleF]
    | cons t rest ih =>
      rcases t with ⟨j, p⟩
      unfold linScaleF
      cases hq : pmulF (s0 :: ss) p with
      | nil =>
        have h0 : FPoly.eval (s0 :: ss) c * FPoly.eval p c = 0 := by
          rw [← eval_pmulF, hq]; rfl
        rw [ih, linEval_cons]
        linear_combination -(h j) * h0
      | cons q0 qs =>
        have hqe : FPoly.eval (q0 :: qs) c = FPoly.eval (s0 :: ss) c * FPoly.eval p c := by
          rw [← hq, eval_pmulF]
        simp only [linEval_cons, ih, hqe]; ring

theorem linEval_linNegF (r : LinRow) (c h : ℕ → K) :
    linEval c h (linNegF r) = -linEval c h r := by
  induction r with
  | nil => simp [linNegF]
  | cons t rest ih =>
    rcases t with ⟨j, p⟩
    unfold linNegF
    cases hq : pnegF p with
    | nil =>
      have h0 : -FPoly.eval p c = 0 := by rw [← eval_pnegF, hq]; rfl
      rw [ih, linEval_cons]
      linear_combination -(h j) * h0
    | cons q0 qs =>
      have hqe : FPoly.eval (q0 :: qs) c = -FPoly.eval p c := by rw [← hq, eval_pnegF]
      simp only [linEval_cons, ih, hqe]; ring

private theorem linEval_linMergePairsF (l : List LinRow) (c h : ℕ → K) :
    ((linMergePairsF l).map fun r ↦ linEval c h r).sum = (l.map fun r ↦ linEval c h r).sum := by
  induction l using linMergePairsF.induct with
  | case1 => rfl
  | case2 r => rfl
  | case3 r1 r2 rest ih =>
    simp only [linMergePairsF, List.map_cons, List.sum_cons, linEval_linAddF, ih]; ring

private theorem linEval_foldr_linAddF (l : List LinRow) (c h : ℕ → K) :
    linEval c h (l.foldr linAddF []) = (l.map fun r ↦ linEval c h r).sum := by
  induction l with
  | nil => rfl
  | cons r l ih => simp [linEval_linAddF, ih]

theorem linEval_linSumF (fuel : ℕ) (l : List LinRow) (c h : ℕ → K) :
    linEval c h (linSumF fuel l) = (l.map fun r ↦ linEval c h r).sum := by
  induction fuel generalizing l with
  | zero =>
    cases l with
    | nil => rfl
    | cons r rs =>
      cases rs with
      | nil => simp [linSumF]
      | cons r2 rs' => exact linEval_foldr_linAddF (r :: r2 :: rs') c h
  | succ fuel ih =>
    cases l with
    | nil => rfl
    | cons r rs =>
      cases rs with
      | nil => simp [linSumF]
      | cons r2 rs' => simp only [linSumF, ih, linEval_linMergePairsF]

private theorem segreGrad_mask_eq (m : TwoStepMask) (p q : K) (v : Fin 16) :
    segreGrad (m.segreParams p q) v =
      if v = 15 then 1
      else if v = m.vBoth then p * q
      else if v = m.vA0 then p
      else if v = m.vA1 then q
      else 0 := by
  have hbits : ∀ (m : TwoStepMask) (v : Fin 16),
      (v = 15 ∧ ∀ i, vtx v i = true) ∨
      (v = m.vBoth ∧ v ≠ 15 ∧ ∀ i, vtx v i = decide (i ≠ m.act0 ∧ i ≠ m.act1)) ∨
      (v = m.vA0 ∧ v ≠ 15 ∧ v ≠ m.vBoth ∧ ∀ i, vtx v i = decide (i ≠ m.act0)) ∨
      (v = m.vA1 ∧ v ≠ 15 ∧ v ≠ m.vBoth ∧ v ≠ m.vA0 ∧ ∀ i, vtx v i = decide (i ≠ m.act1)) ∨
      (v ≠ 15 ∧ v ≠ m.vBoth ∧ v ≠ m.vA0 ∧ v ≠ m.vA1 ∧ (vtx v m.zero0 = false ∨ vtx v m.zero1 = false)) := by
    intro m' v'; cases m' <;> revert v' <;> decide
  rcases hbits m v with ⟨rfl, hall⟩ | ⟨rfl, h15, hall⟩ | ⟨rfl, h15, hb, hall⟩ |
    ⟨rfl, h15, hb, ha0, hall⟩ | ⟨h15, hb, ha0, ha1, hz⟩
  · simp [segreGrad, hall]
  · simp only [h15, ite_false, ite_true, segreGrad, hall]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m.act0),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨m.act0_ne_act1.symm, Finset.mem_univ m.act1⟩)]
    have hrest : ∏ i ∈ (Finset.univ.erase m.act0).erase m.act1,
        (if decide (i ≠ m.act0 ∧ i ≠ m.act1) = true then (1 : K) else m.segreParams p q i) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have h1 : i ≠ m.act1 := Finset.ne_of_mem_erase hi
      have h0 : i ≠ m.act0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
      simp [h0, h1]
    rw [hrest, mul_one]
    simp [TwoStepMask.segreParams, m.act0_ne_act1.symm]
  · simp only [h15, hb, ite_false, ite_true, segreGrad, hall]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m.act0)]
    have hrest : ∏ i ∈ Finset.univ.erase m.act0,
        (if decide (i ≠ m.act0) = true then (1 : K) else m.segreParams p q i) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
    rw [hrest, mul_one]
    simp [TwoStepMask.segreParams]
  · simp only [h15, hb, ha0, ite_false, ite_true, segreGrad, hall]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m.act1)]
    have hrest : ∏ i ∈ Finset.univ.erase m.act1,
        (if decide (i ≠ m.act1) = true then (1 : K) else m.segreParams p q i) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ by simp [Finset.ne_of_mem_erase hi]
    rw [hrest, mul_one]
    simp [TwoStepMask.segreParams, m.act0_ne_act1.symm]
  · simp only [h15, hb, ha0, ha1, ite_false, segreGrad]
    rcases hz with hz0 | hz1
    · exact Finset.prod_eq_zero (Finset.mem_univ m.zero0)
        (by simp [hz0, TwoStepMask.segreParams, m.zero0_ne_act0, m.zero0_ne_act1])
    · exact Finset.prod_eq_zero (Finset.mem_univ m.zero1)
        (by simp [hz1, TwoStepMask.segreParams, m.zero1_ne_act0, m.zero1_ne_act1])

private theorem mask_slots_distinct (m : TwoStepMask) :
    m.vBoth ≠ 15 ∧ m.vA0 ≠ 15 ∧ m.vA1 ≠ 15 ∧
    m.vBoth ≠ m.vA0 ∧ m.vBoth ≠ m.vA1 ∧ m.vA0 ≠ m.vA1 := by
  cases m <;> decide

private theorem sum_erase15_segreGrad (m : TwoStepMask) (p q : K) (f : Fin 16 → K) :
    ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15, segreGrad (m.segreParams p q) v * f v =
      p * q * f m.vBoth + p * f m.vA0 + q * f m.vA1 := by
  obtain ⟨hb15, ha015, ha115, hba0, hba1, ha01⟩ := mask_slots_distinct m
  have hsub : ({m.vBoth, m.vA0, m.vA1} : Finset (Fin 16)) ⊆ (Finset.univ : Finset (Fin 16)).erase 15 := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ v⟩
    rcases hv with rfl | rfl | rfl <;> assumption
  rw [← Finset.sum_subset hsub]
  · simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, hba0, hba1, ha01,
      or_self, not_false_eq_true, Finset.sum_singleton, segreGrad_mask_eq, hb15, ha015, ha115,
      Ne.symm hba0, Ne.symm hba1, Ne.symm ha01, ite_false, ite_true]
    ring
  · intro v hv hnot
    have hv15 : v ≠ 15 := Finset.ne_of_mem_erase hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    rw [segreGrad_mask_eq, ite_eq_right hv15, ite_eq_right hnot.1,
      ite_eq_right hnot.2.1, ite_eq_right hnot.2.2, zero_mul]

private theorem sum_erase15_transVec (m : TwoStepMask) (f : Fin 16 → K) :
    ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15, m.transVec v * f v =
      f m.transBit0 - f m.transBit1 := by
  have ht0 := m.transBit0_ne_top
  have ht1 := m.transBit1_ne_top
  have h01 := m.transBit0_ne_transBit1
  have hsub : ({m.transBit0, m.transBit1} : Finset (Fin 16)) ⊆ (Finset.univ : Finset (Fin 16)).erase 15 := by
    intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ v⟩
    rcases hv with rfl | rfl <;> assumption
  rw [← Finset.sum_subset hsub]
  · simp only [Finset.sum_insert, Finset.mem_singleton, h01, not_false_eq_true,
      Finset.sum_singleton, TwoStepMask.transVec, Ne.symm h01, ite_true, ite_false]
    ring
  · intro v _ hnot
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    simp [TwoStepMask.transVec, hnot.1, hnot.2]

private theorem eval_L1TSFast (m : TwoStepMask) (p q k t : K) (e : Fin 26 → ℤ) (j : Fin 5) :
    FPoly.eval (L1TSFast m e j).1 (extPQK p q k) +
      t * FPoly.eval (L1TSFast m e j).2 (extPQK p q k) =
      L1TS m p q k t (fun a ↦ (e a : K)) j := by
  unfold L1TSFast L1TS
  simp only [eval_paddF, eval_pscaleIntF, FMono.eval_cons, FMono.eval_nil, extPQK,
    pow_one, mul_one, Int.cast_neg, Int.cast_sub]
  have hsplit :
      ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
        (segreGrad (m.segreParams p q) v + k * t * m.transVec v) *
          (match initIdxOpt (insertBit v j false) with | some a => (e a : K) | none => 0) =
      (∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
        segreGrad (m.segreParams p q) v *
          (match initIdxOpt (insertBit v j false) with | some a => (e a : K) | none => 0)) +
      k * t * (∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
        m.transVec v *
          (match initIdxOpt (insertBit v j false) with | some a => (e a : K) | none => 0)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  rw [hsplit, sum_erase15_segreGrad, sum_erase15_transVec]
  simp only [fastInitIdxOpt_eq, fastInsertBit_eq]
  cases initIdxOpt (insertBit m.vBoth j false) <;>
    cases initIdxOpt (insertBit m.vA0 j false) <;>
    cases initIdxOpt (insertBit m.vA1 j false) <;>
    cases initIdxOpt (insertBit m.transBit0 j false) <;>
    cases initIdxOpt (insertBit m.transBit1 j false) <;>
    simp <;> ring

private theorem eval_z1TSFast (m : TwoStepMask) (p q k t : K) (e : Fin 26 → ℤ)
    (t1 : FPoly × FPoly) (w : Fin 32) :
    FPoly.eval (z1TSFast e (mkVec5 (L1TSFast m e)) t1 w).1 (extPQK p q k) +
      t * FPoly.eval (z1TSFast e (mkVec5 (L1TSFast m e)) t1 w).2 (extPQK p q k) =
      z1TS m p q k t (fun a ↦ (e a : K))
        (FPoly.eval t1.1 (extPQK p q k) + t * FPoly.eval t1.2 (extPQK p q k)) w := by
  unfold z1TSFast z1TS
  rw [fastInitIdxOpt_eq]
  cases ho : initIdxOpt w with
  | some a =>
    dsimp only
    split_ifs with hz
    · rw [eq_zero_of_izero hz]; simp
    · simp [FPoly.eval]
  | none =>
    dsimp only
    split_ifs with h31
    · rfl
    · rw [getVec5_mkVec5, fastMissBit_eq w h31 ho]
      exact eval_L1TSFast m p q k t e (missBit w)

private theorem eval_T1TSFast0 (m : TwoStepMask) (p q k t : K) (e : Fin 26 → ℤ) :
    FPoly.eval (T1TSFast0 m e (mkVec5 (L1TSFast m e))).1 (extPQK p q k) +
      t * FPoly.eval (T1TSFast0 m e (mkVec5 (L1TSFast m e))).2 (extPQK p q k) =
      T1TS m p q k t (fun a ↦ (e a : K)) 0 := by
  unfold T1TSFast0 T1TS
  rw [sum_erase15_segreGrad]
  simp only [eval_paddF, eval_pscaleMonoF, FMono.eval_cons, FMono.eval_nil, extPQK,
    pow_one, mul_one, Int.cast_neg, Int.cast_one, neg_one_mul, fastInsertBit_eq]
  have hz (v : Fin 16) := eval_z1TSFast m p q k t e ([], []) (insertBit v 0 true)
  simp only [FPoly.eval_nil, mul_zero, add_zero] at hz
  linear_combination -(p * q * hz m.vBoth + p * hz m.vA0 + q * hz m.vA1)

private theorem insertBit_vBoth_lt4 (m : TwoStepMask) (i : Fin 5) :
    ∃ a : Fin 26, initIdxOpt (insertBit m.vBoth i true) = some a := by
  have hall : ∀ (m : TwoStepMask) (i : Fin 5), (initIdxOpt (insertBit m.vBoth i true)).isSome = true := by
    intro m' i'; cases m' <;> revert i' <;> decide +kernel
  cases h : initIdxOpt (insertBit m.vBoth i true) with
  | some a => exact ⟨a, rfl⟩
  | none => exfalso; have := hall m i; simp [h] at this

private theorem insertBit_vA0_w4 (m : TwoStepMask) (i : Fin 5) :
    initIdxOpt (insertBit m.vA0 i true) = none ∧ insertBit m.vA0 i true ≠ 31 := by
  cases m <;> revert i <;> decide +kernel

private theorem insertBit_vA1_w4 (m : TwoStepMask) (i : Fin 5) :
    initIdxOpt (insertBit m.vA1 i true) = none ∧ insertBit m.vA1 i true ≠ 31 := by
  cases m <;> revert i <;> decide +kernel

private theorem eval_mulLinTAt_poly (a b : FPoly × FPoly) (c : ℕ → K) (t : K) :
    FPoly.eval (mulLinTAt 0 a b) c +
    FPoly.eval (mulLinTAt 1 a b) c * t +
    FPoly.eval (mulLinTAt 2 a b) c * t ^ 2 =
      (FPoly.eval a.1 c + t * FPoly.eval a.2 c) * (FPoly.eval b.1 c + t * FPoly.eval b.2 c) := by
  rcases a with ⟨a0, a1⟩; rcases b with ⟨b0, b1⟩
  simp only [mulLinTAt, eval_pmulF, eval_paddF]
  ring

private theorem linEval_pairRowWithHead (c h : ℕ → K) (d : Fin 3)
    (u : Fin 16) (zu : FPoly × FPoly) (l : List (Fin 16)) (f : Fin 16 → FPoly × FPoly) :
    linEval c h (pairRowWithHead d u zu (sparseZ f l)) =
      (l.map fun v ↦ FPoly.eval (mulLinTAt d zu (f v)) c * h (pairIdxFast u v)).sum := by
  induction l with
  | nil => rfl
  | cons v vs ih =>
    simp only [sparseZ, List.map_cons, List.sum_cons]
    cases hfv : f v with
    | mk a b =>
      cases a with
      | nil =>
        cases b with
        | nil =>
          dsimp only
          have hm0 : FPoly.eval (mulLinTAt d zu ([], [])) c = 0 := by
            rcases zu with ⟨u0, u1⟩
            fin_cases d <;> simp [mulLinTAt, eval_pmulF, eval_paddF]
          rw [ih, hm0, zero_mul, zero_add]
        | cons b0 bs =>
          simp only [pairRowWithHead]
          cases hm : mulLinTAt d zu ([], b0 :: bs) with
          | nil => rw [ih]; simp
          | cons c0 cs => simp [linEval_cons, ih]
      | cons a0 as =>
        simp only [pairRowWithHead]
        cases hm : mulLinTAt d zu (a0 :: as, b) with
        | nil => rw [ih]; simp
        | cons c0 cs => simp [linEval_cons, ih]

private def listPairs : List (Fin 16) → List (Fin 16 × Fin 16)
  | [] => []
  | u :: rest => rest.map (fun v ↦ (u, v)) ++ listPairs rest

private theorem listPairs_all16 :
    listPairs [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15] = (List.finRange 120).map pairOf := by
  decide +kernel

private theorem linEval_facePairLinRow (c h : ℕ → K) (d : Fin 3)
    (f : Fin 16 → FPoly × FPoly) (l : List (Fin 16)) :
    linEval c h (facePairLinRow d (sparseZ f l)) =
      ((listPairs l).map fun pr ↦
        FPoly.eval (mulLinTAt d (f pr.1) (f pr.2)) c * h (pairIdxFast pr.1 pr.2)).sum := by
  induction l with
  | nil => rfl
  | cons u vs ih =>
    simp only [sparseZ, listPairs, List.map_append, List.sum_append, List.map_map]
    cases hfu : f u with
    | mk a b =>
      cases a with
      | nil =>
        cases b with
        | nil =>
          dsimp only
          rw [ih]
          have h0 : (vs.map fun v ↦ FPoly.eval (mulLinTAt d ([], []) (f v)) c *
              h (pairIdxFast u v)).sum = 0 := by
            refine List.sum_eq_zero fun x hx ↦ ?_
            obtain ⟨v, _, rfl⟩ := List.mem_map.mp hx
            have hm0 : FPoly.eval (mulLinTAt d ([], []) (f v)) c = 0 := by
              rcases f v with ⟨v0, v1⟩
              fin_cases d <;> simp [mulLinTAt, eval_pmulF, eval_paddF]
            rw [hm0, zero_mul]
          simp [Function.comp_def, hfu, h0]
        | cons b0 bs =>
          simp only [facePairLinRow, linEval_linAddF, linEval_pairRowWithHead, ih,
            Function.comp_def, hfu]
      | cons a0 as =>
        simp only [facePairLinRow, linEval_linAddF, linEval_pairRowWithHead, ih,
          Function.comp_def, hfu]

private theorem eval_facePairLinRow_poly (c : ℕ → K) (h : Fin 120 → K) (t : K)
    (f : Fin 16 → FPoly × FPoly) :
    let zs := sparseZ f [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
    linEval c (extH h) (facePairLinRow 0 zs) +
    linEval c (extH h) (facePairLinRow 1 zs) * t +
    linEval c (extH h) (facePairLinRow 2 zs) * t ^ 2 =
      ∑ idx : Fin 120, h idx *
        (FPoly.eval (f (pairOf idx).1).1 c + t * FPoly.eval (f (pairOf idx).1).2 c) *
        (FPoly.eval (f (pairOf idx).2).1 c + t * FPoly.eval (f (pairOf idx).2).2 c) := by
  dsimp only
  rw [linEval_facePairLinRow, linEval_facePairLinRow, linEval_facePairLinRow, listPairs_all16]
  have hsum (d : Fin 3) :
      (((List.finRange 120).map pairOf).map fun pr ↦
        FPoly.eval (mulLinTAt d (f pr.1) (f pr.2)) c * extH h (pairIdxFast pr.1 pr.2)).sum =
      ∑ idx : Fin 120, FPoly.eval (mulLinTAt d (f (pairOf idx).1) (f (pairOf idx).2)) c * h idx := by
    rw [List.map_map, ← List.sum_toFinset _ (List.nodup_finRange 120)]
    refine Finset.sum_congr (by ext k; simp) fun idx _ ↦ ?_
    simp only [Function.comp_apply, pairIdxFast_pairOf, extH, Fin.is_lt, dite_eq_left]
  rw [hsum 0, hsum 1, hsum 2]
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  have hp := eval_mulLinTAt_poly (f (pairOf idx).1) (f (pairOf idx).2) c t
  linear_combination h idx * hp

private theorem eval_faceRowAt_poly (m : TwoStepMask) (p q k t : K) (h : Fin 120 → K)
    (e : Fin 26 → ℤ) (i : Fin 5) :
    let Ls := mkVec5 (L1TSFast m e)
    let t1 := T1TSFast0 m e Ls
    linEval (extPQK p q k) (extH h) (faceRowAt m e Ls t1 i 0) +
    linEval (extPQK p q k) (extH h) (faceRowAt m e Ls t1 i 1) * t +
    linEval (extPQK p q k) (extH h) (faceRowAt m e Ls t1 i 2) * t ^ 2 +
    linEval (extPQK p q k) (extH h) (faceRowAt m e Ls t1 i 3) * t ^ 3 =
      Q2TS m p q k t h (fun a ↦ (e a : K)) i := by
  dsimp only
  set c := extPQK p q k
  set eK : Fin 26 → K := fun a ↦ (e a : K)
  set Ls := mkVec5 (L1TSFast m e)
  set t1 := T1TSFast0 m e Ls
  set j0 := fastMissBit (fastInsertBit m.vA0 i true)
  set j1 := fastMissBit (fastInsertBit m.vA1 i true)
  have hj0 : j0 = missBit (insertBit m.vA0 i true) := by
    have ⟨hn, hne⟩ := insertBit_vA0_w4 m i
    simp only [j0, fastInsertBit_eq]; exact fastMissBit_eq _ hne hn
  have hj1 : j1 = missBit (insertBit m.vA1 i true) := by
    have ⟨hn, hne⟩ := insertBit_vA1_w4 m i
    simp only [j1, fastInsertBit_eq]; exact fastMissBit_eq _ hne hn
  simp only [faceRowAt, linEval_linAddF, linEval_linNegF, linEval_linScaleF,
    FPoly.eval_cons, FPoly.eval_nil, FMono.eval_cons, FMono.eval_nil, c, extPQK,
    Int.cast_one, pow_one, mul_one, one_mul, add_zero]
  have hU := eval_facePairLinRow_poly (extPQK p q k) h t
    (fun v ↦ z1TSFast e Ls t1 (fastInsertBit v i true))
  have hL0 := eval_facePairLinRow_poly (extPQK p q k) h t
    (fun v ↦ z1TSFast e Ls ([], []) (fastInsertBit v j0 false))
  have hL1 := eval_facePairLinRow_poly (extPQK p q k) h t
    (fun v ↦ z1TSFast e Ls ([], []) (fastInsertBit v j1 false))
  have hU' :
      ∑ idx : Fin 120, h idx *
        (FPoly.eval (z1TSFast e Ls t1 (fastInsertBit (pairOf idx).1 i true)).1 (extPQK p q k) +
         t * FPoly.eval (z1TSFast e Ls t1 (fastInsertBit (pairOf idx).1 i true)).2 (extPQK p q k)) *
        (FPoly.eval (z1TSFast e Ls t1 (fastInsertBit (pairOf idx).2 i true)).1 (extPQK p q k) +
         t * FPoly.eval (z1TSFast e Ls t1 (fastInsertBit (pairOf idx).2 i true)).2 (extPQK p q k)) =
      ∑ idx : Fin 120, h idx *
        z1TS m p q k t eK (T1TS m p q k t eK 0) (insertBit (pairOf idx).1 i true) *
        z1TS m p q k t eK (T1TS m p q k t eK 0) (insertBit (pairOf idx).2 i true) := by
    refine Finset.sum_congr rfl fun idx _ ↦ by
      simp only [Ls, t1, fastInsertBit_eq, eval_z1TSFast, eval_T1TSFast0]; rfl
  have hL0' :
      ∑ idx : Fin 120, h idx *
        (FPoly.eval (z1TSFast e Ls ([], []) (fastInsertBit (pairOf idx).1 j0 false)).1 (extPQK p q k) +
         t * FPoly.eval (z1TSFast e Ls ([], []) (fastInsertBit (pairOf idx).1 j0 false)).2 (extPQK p q k)) *
        (FPoly.eval (z1TSFast e Ls ([], []) (fastInsertBit (pairOf idx).2 j0 false)).1 (extPQK p q k) +
         t * FPoly.eval (z1TSFast e Ls ([], []) (fastInsertBit (pairOf idx).2 j0 false)).2 (extPQK p q k)) =
      -B2TS m p q k t h eK j0 := by
    rw [B2TS, neg_neg]
    refine Finset.sum_congr rfl fun idx _ ↦ by
      simp only [Ls, fastInsertBit_eq, eval_z1TSFast, FPoly.eval_nil, mul_zero, add_zero]; rfl
  have hL1' :
      ∑ idx : Fin 120, h idx *
        (FPoly.eval (z1TSFast e Ls ([], []) (fastInsertBit (pairOf idx).1 j1 false)).1 (extPQK p q k) +
         t * FPoly.eval (z1TSFast e Ls ([], []) (fastInsertBit (pairOf idx).1 j1 false)).2 (extPQK p q k)) *
        (FPoly.eval (z1TSFast e Ls ([], []) (fastInsertBit (pairOf idx).2 j1 false)).1 (extPQK p q k) +
         t * FPoly.eval (z1TSFast e Ls ([], []) (fastInsertBit (pairOf idx).2 j1 false)).2 (extPQK p q k)) =
      -B2TS m p q k t h eK j1 := by
    rw [B2TS, neg_neg]
    refine Finset.sum_congr rfl fun idx _ ↦ by
      simp only [Ls, fastInsertBit_eq, eval_z1TSFast, FPoly.eval_nil, mul_zero, add_zero]; rfl
  rw [hU'] at hU; rw [hL0'] at hL0; rw [hL1'] at hL1
  unfold Q2TS
  rw [sum_erase15_segreGrad]
  have hzB : z2TS m p q k t h eK (insertBit m.vBoth i true) = 0 := by
    obtain ⟨a, ha⟩ := insertBit_vBoth_lt4 m i; simp [z2TS, ha]
  have hzA0 : z2TS m p q k t h eK (insertBit m.vA0 i true) = B2TS m p q k t h eK j0 := by
    obtain ⟨hn, hne⟩ := insertBit_vA0_w4 m i; simp [z2TS, hn, hne, hj0]
  have hzA1 : z2TS m p q k t h eK (insertBit m.vA1 i true) = B2TS m p q k t h eK j1 := by
    obtain ⟨hn, hne⟩ := insertBit_vA1_w4 m i; simp [z2TS, hn, hne, hj1]
  rw [hzB, hzA0, hzA1, mul_zero, zero_add]
  linear_combination -hU + t * p * hL0 + t * q * hL1

theorem eval_twoStepJetRowOfTangent_poly (m : TwoStepMask) (p q k t : K) (h : Fin 120 → K)
    (face : Fin 5) (e : Fin 26 → ℤ) :
    linEval (extPQK p q k) (extH h) (twoStepJetRowOfTangent m face e 0) +
    linEval (extPQK p q k) (extH h) (twoStepJetRowOfTangent m face e 1) * t +
    linEval (extPQK p q k) (extH h) (twoStepJetRowOfTangent m face e 2) * t ^ 2 +
    linEval (extPQK p q k) (extH h) (twoStepJetRowOfTangent m face e 3) * t ^ 3 =
      Q2TS m p q k t h (fun a ↦ (e a : K)) face -
      Q2TS m p q k t h (fun a ↦ (e a : K)) 0 := by
  simp only [twoStepJetRowOfTangent, linEval_linAddF, linEval_linNegF]
  have hF := eval_faceRowAt_poly m p q k t h e face
  have h0 := eval_faceRowAt_poly m p q k t h e 0
  linear_combination hF - h0

end TwoStepSymbolicSoundness

/-- 4-point Vandermonde inversion at `t = 1, 2, 3, 4` in characteristic zero. -/
private theorem poly_deg3_eq_zero {K : Type*} [Field K] [CharZero K] {c0 c1 c2 c3 : K}
    (h1 : c0 + c1 * 1 + c2 * 1 ^ 2 + c3 * 1 ^ 3 = 0)
    (h2 : c0 + c1 * 2 + c2 * 2 ^ 2 + c3 * 2 ^ 3 = 0)
    (h3 : c0 + c1 * 3 + c2 * 3 ^ 2 + c3 * 3 ^ 3 = 0)
    (h4 : c0 + c1 * 4 + c2 * 4 ^ 2 + c3 * 4 ^ 3 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 ∧ c3 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h : (6 : K) * c0 = 0 := by linear_combination 24 * h1 - 36 * h2 + 24 * h3 - 6 * h4
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  · have h : (6 : K) * c1 = 0 := by linear_combination -26 * h1 + 57 * h2 - 42 * h3 + 11 * h4
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  · have h : (6 : K) * c2 = 0 := by linear_combination 9 * h1 - 24 * h2 + 21 * h3 - 6 * h4
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  · have h : (6 : K) * c3 = 0 := by linear_combination -h1 + 3 * h2 - 3 * h3 + h4
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)

/-- **Master Soundness Theorem for `twoStepJetRow`**:
every symbolic two-step second-jet row vanishes at `(extPQK p q k, extH (quadHessian P))`. -/
theorem linEval_twoStepJetRow_eq_zero {K : Type*} [Field K] [CharZero K]
    {P : MvPolynomial (Vertex 4) K}
    (h : IsQuadric P) (hc : Consistent5 (polyFn P))
    {m : TwoStepMask} {p q k : K}
    (hbg : ∀ t : K, t ≠ 0 →
      ∃ u : ℕ → K,
        eval (fun w : Vertex 4 ↦ u (weight w)) P = 0 ∧
        eval (fun w : Vertex 4 ↦ u (weight w + 1)) P = 0 ∧
        (∀ v : Fin 16,
          eval (fun w : Vertex 4 ↦ u (weight w)) (pderiv (vtx v) P) =
            segreGrad (m.segreParams p q) v + k * t * m.transVec v) ∧
        (∀ v : Fin 16,
          eval (fun w : Vertex 4 ↦ u (weight w + 1)) (pderiv (vtx v) P) =
            t * segreGrad (m.segreParams p q) v))
    (face : Fin 5) (a b : Fin 26) (tdeg : Fin 4) :
    linEval (extPQK p q k) (extH (quadHessian P)) (twoStepJetRow m face a b tdeg) = 0 := by
  have htan (e : Fin 26 → ℤ) (d : Fin 4) :
      linEval (extPQK p q k) (extH (quadHessian P)) (twoStepJetRowOfTangent m face e d) = 0 := by
    have hval (t : K) (ht : t ≠ 0) :
        linEval (extPQK p q k) (extH (quadHessian P)) (twoStepJetRowOfTangent m face e 0) +
        linEval (extPQK p q k) (extH (quadHessian P)) (twoStepJetRowOfTangent m face e 1) * t +
        linEval (extPQK p q k) (extH (quadHessian P)) (twoStepJetRowOfTangent m face e 2) * t ^ 2 +
        linEval (extPQK p q k) (extH (quadHessian P)) (twoStepJetRowOfTangent m face e 3) * t ^ 3 = 0 := by
      rw [eval_twoStepJetRowOfTangent_poly]
      obtain ⟨u, hu0, hu1, hg0, hg1⟩ := hbg t ht
      exact twoStep_Q2TS_eq_zero h hc ht u hu0 hu1 hg0 hg1 face _
    obtain ⟨h0, h1, h2, h3⟩ := poly_deg3_eq_zero
      (hval 1 (by norm_num)) (hval 2 (by norm_num))
      (hval 3 (by norm_num)) (hval 4 (by norm_num))
    fin_cases d
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  unfold twoStepJetRow
  split_ifs
  · exact htan (basisInt a) tdeg
  · rw [linEval_linAddF, linEval_linNegF, linEval_linAddF, htan, htan, htan]
    ring

end IntegrableSystems.BHCC.QuadricCert.TwoStep
