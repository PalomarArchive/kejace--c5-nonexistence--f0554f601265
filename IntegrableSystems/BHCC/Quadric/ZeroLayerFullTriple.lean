module

public import IntegrableSystems.BHCC.Quadric.ZeroLayerBase
public import IntegrableSystems.BHCC.Quadric.ZeroLayerJacobian
public import IntegrableSystems.BHCC.Quadric.ZeroLayerPole

/-!
# Z2 (Part 1): Full-triple homogeneous / bottom-row reduction

Formalization of `docs/conjectures/o1-full-triple-homogeneous-reduction.md` §§1–6:
over a characteristic-zero field `K`, if an irreducible, full-support, consistent multiaffine
quadric `P` satisfies `layerPoly P = 0` and `∀ n : Fin 4, rCoeff P n ≠ 0`, then there exists
`κ : K`, `κ ≠ 0`, such that `∀ v : Vertex 4, quadCoeff P bot4V v = κ * hCoeff P v`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.Quadric

open Cube MvPolynomial Function

section LayerZeroBasics

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
/-- From `layerPoly P = 0`, both `layerA P = 0` and `layerB P = 0`. -/
theorem layerA_and_layerB_eq_zero_of_layerPoly_eq_zero [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hF : layerPoly P = 0) :
    layerA P = 0 ∧ layerB P = 0 := by
  have hAB := layerPoly_eq_A_B hQ
  rw [hF] at hAB
  -- Evaluate `X 4 ↦ 0` to kill `layerA P`, giving `layerB P = 0`:
  let ψ0 : MvPolynomial (Fin 5) K →ₐ[K] MvPolynomial (Fin 4) K :=
    MvPolynomial.aeval (fun k : Fin 5 ↦ if hk : k.1 < 4 then MvPolynomial.X ⟨k.1, hk⟩ else 0)
  have hψ0_cast : ∀ q : MvPolynomial (Fin 4) K, ψ0 (MvPolynomial.rename Fin.castSucc q) = q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp [ψ0]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | mul_X a k ih => rw [map_mul, rename_X, map_mul, ih]; simp [ψ0, k.2]
  have hB : layerB P = 0 := by
    have h1 := congrArg ψ0 hAB.symm
    rw [map_add, map_mul, hψ0_cast, hψ0_cast, map_zero] at h1
    have hX4 : ψ0 (MvPolynomial.X 4) = 0 := by simp [ψ0]
    rw [hX4, mul_zero, zero_add] at h1
    exact h1
  have hA : layerA P = 0 := by
    rw [hB, map_zero, add_zero] at hAB
    have hmul : MvPolynomial.rename Fin.castSucc (layerA P) = 0 :=
      (mul_eq_zero.mp hAB.symm).resolve_right (X_ne_zero 4)
    have h1 := congrArg ψ0 hmul
    rwa [hψ0_cast, map_zero] at h1
  exact ⟨hA, hB⟩

/-- The layered partial derivative polynomial `g_v(t₀, t₁, t₂, t₃) = (∂_v (topFree P))(t_{|w|})`. -/
noncomputable def gPoly (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) : MvPolynomial (Fin 4) K :=
  C (linCoeff P v) +
    ∑ w : Vertex 4,
      if hw : w = top4V then 0
      else C (quadCoeff P v w) *
        X ⟨Cube.weight w, by
          have hle := Cube.CountingCompletion.weight_le w
          have h4 : Cube.weight w ≠ 4 := fun h ↦ hw ((weight_eq_four_iff w).mp h)
          omega⟩

/-- The layered partial derivative `g_v ∈ LayerFrac K`. -/
noncomputable def gCoeff (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) : LayerFrac K :=
  algebraMap (MvPolynomial (Fin 4) K) (LayerFrac K) (gPoly P v)

/-- Linear deviation form `β_i = ∑_{v ≠ T} g_v * e_{lowerInit i v} ∈ DevPoly K`. -/
noncomputable def betaForm (P : MvPolynomial (Vertex 4) K) (i : Fin 5) : DevPoly K :=
  ∑ v : Vertex 4,
    if hv : v = top4V then 0
    else MvPolynomial.C (gCoeff P v) * MvPolynomial.X (lowerInit i v hv)

/-- Coefficient vector of `betaForm P i` on `InitialVertex 4`. -/
noncomputable def betaVec (P : MvPolynomial (Vertex 4) K) (i : Fin 5) (w : InitialVertex 4) :
    LayerFrac K :=
  (betaForm P i).coeff (Finsupp.single w 1)

omit [CharZero K] in
theorem betaForm_eq_sum_betaVec [CharZero K] (P : MvPolynomial (Vertex 4) K) (i : Fin 5) :
    betaForm P i = ∑ w : InitialVertex 4, MvPolynomial.C (betaVec P i w) * MvPolynomial.X w := by
  classical
  have hdeg : (betaForm P i).totalDegree ≤ 1 := by
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun v _ ↦ ?_)
    split_ifs
    · simp
    · exact (totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X])
  have h0 : (betaForm P i).coeff 0 = 0 := by
    simp only [betaForm, coeff_sum]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    split_ifs with hv
    · simp
    · rw [coeff_C_mul, coeff_X]
      simp [Finsupp.single_ne_zero.mpr one_ne_zero]
  ext d
  by_cases hd0 : d = 0
  · subst hd0; rw [h0]
    simp only [coeff_sum, coeff_C_mul, coeff_X]
    symm; refine Finset.sum_eq_zero fun w _ ↦ ?_
    have hne : Finsupp.single w (1 : ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
    simp [hne]
  · simp only [coeff_sum, coeff_C_mul, coeff_X]
    by_cases hle : d.sum (fun _ e ↦ e) ≤ 1
    · have hle' : ∑ u ∈ d.support, d u ≤ 1 := hle
      obtain ⟨w, hw⟩ : ∃ w, d = Finsupp.single w 1 := by
        obtain ⟨w, hwm⟩ := Finsupp.support_nonempty_iff.mpr hd0
        have hwpos : 0 < d w := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hwm)
        have hwle := Finset.single_le_sum (f := fun u ↦ d u) (fun _ _ ↦ Nat.zero_le _) hwm
        have hweq : d w = 1 := by omega
        refine ⟨w, ?_⟩
        ext u
        by_cases huw : u = w
        · subst u; simp [hweq]
        · rw [Finsupp.single_eq_of_ne huw]
          by_contra hunz
          have hum : u ∈ d.support := Finsupp.mem_support_iff.mpr hunz
          have hpair := Finset.add_le_sum (s := d.support) (f := fun x ↦ d x)
            (fun _ _ ↦ Nat.zero_le _) hwm hum (Ne.symm huw)
          have hupos : 0 < d u := Nat.pos_of_ne_zero hunz
          omega
      subst hw
      rw [Finset.sum_eq_single w]
      · simp [betaVec]
      · intro u _ huw
        have hne : Finsupp.single u (1 : ℕ) ≠ Finsupp.single w 1 := fun heq ↦ by
          have := congrArg (fun f : InitialVertex 4 →₀ ℕ ↦ f u) heq; simp [huw] at this
        simp [hne]
      · intro hw'; exact absurd (Finset.mem_univ w) hw'
    · have hzero : (betaForm P i).coeff d = 0 := by
        by_contra hne
        exact hle ((le_totalDegree (mem_support_iff.mpr hne)).trans hdeg)
      rw [hzero]
      symm
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      have hne : Finsupp.single w (1 : ℕ) ≠ d := fun heq ↦ hle (by rw [← heq]; simp)
      simp [hne]

omit [CharZero K] in
theorem coeff_betaForm_of_val_true [CharZero K] (P : MvPolynomial (Vertex 4) K) (i : Fin 5)
    {w : InitialVertex 4} (hw : w.1 i = true) :
    (betaForm P i).coeff (Finsupp.single w 1) = 0 := by
  simp only [betaForm, coeff_sum]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  split_ifs with hv
  · simp
  · rw [coeff_C_mul, coeff_X]
    have hne : lowerInit i v hv ≠ w := fun heq ↦ by
      have h1 := congrArg (fun u : InitialVertex 4 ↦ u.1 i) heq
      rw [lowerInit_val_self, hw] at h1; exact Bool.false_ne_true h1
    have hne' : Finsupp.single (lowerInit i v hv) (1 : ℕ) ≠ Finsupp.single w 1 := fun heq ↦
      hne (by have := congrArg (fun f : InitialVertex 4 →₀ ℕ ↦ f w) heq; simp [hne] at this)
    simp [hne']

omit [CharZero K] in
theorem coeff_betaForm_lowerInit [CharZero K] (P : MvPolynomial (Vertex 4) K) (i : Fin 5)
    {v : Vertex 4} (hv : v ≠ top4V) :
    (betaForm P i).coeff (Finsupp.single (lowerInit i v hv) 1) = gCoeff P v := by
  simp only [betaForm, coeff_sum]
  rw [Finset.sum_eq_single v]
  · simp [hv, coeff_C_mul, coeff_X]
  · intro u _ huv
    split_ifs with hu
    · simp
    · rw [coeff_C_mul, coeff_X]
      have hne : lowerInit i u hu ≠ lowerInit i v hv := fun heq ↦ huv (lowerInit_injective i hu hv heq)
      have hne' : Finsupp.single (lowerInit i u hu) (1 : ℕ) ≠ Finsupp.single (lowerInit i v hv) 1 := fun heq ↦
        hne (by have := congrArg (fun f : InitialVertex 4 →₀ ℕ ↦ f (lowerInit i v hv)) heq; simp [hne] at this)
      simp [hne']
  · intro h; exact absurd (Finset.mem_univ v) h

theorem coeff_betaForm_missPair (P : MvPolynomial (Vertex 4) K) {i j : Fin 5} (hij : i ≠ j) :
    (betaForm P i).coeff (Finsupp.single (missPair i j hij) 1) = gCoeff P (lagW3 (dIdx i j)) := by
  rw [missPair_symm hij, ← lowerInit_lagW3_dIdx hij.symm]
  exact coeff_betaForm_lowerInit P i (lagW3_ne_top4V _)

/-- `gPoly P bot4V = pderiv 0 (layerB P)`, so `layerB P = 0` implies `gPoly P bot4V = 0`. -/
theorem gPoly_bot4V_eq_pderiv_layerB {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) :
    gPoly P bot4V = pderiv 0 (layerB P) := by
  -- Both sides are K-linear in P! Prove via `quadric_linear_ind`.
  have hlin_zero : gPoly (0 : MvPolynomial (Vertex 4) K) bot4V = 0 := by
    simp [gPoly, linCoeff, quadCoeff]
  have hlin_add : ∀ p q : MvPolynomial (Vertex 4) K,
      gPoly (p + q) bot4V = gPoly p bot4V + gPoly q bot4V := by
    intro p q
    simp only [gPoly, linCoeff, quadCoeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
    have hsum : (∑ w : Vertex 4, if hw : w = top4V then (0 : MvPolynomial (Fin 4) K) else
        C (if bot4V = w then 0 else p.coeff (Finsupp.single bot4V 1 + Finsupp.single w 1) +
          q.coeff (Finsupp.single bot4V 1 + Finsupp.single w 1)) *
          X ⟨Cube.weight w, by have hle := Cube.CountingCompletion.weight_le w; have h4 : Cube.weight w ≠ 4 := fun h ↦ hw ((weight_eq_four_iff w).mp h); omega⟩) =
        (∑ w : Vertex 4, if hw : w = top4V then (0 : MvPolynomial (Fin 4) K) else
          C (if bot4V = w then 0 else p.coeff (Finsupp.single bot4V 1 + Finsupp.single w 1)) *
            X ⟨Cube.weight w, by have hle := Cube.CountingCompletion.weight_le w; have h4 : Cube.weight w ≠ 4 := fun h ↦ hw ((weight_eq_four_iff w).mp h); omega⟩) +
        (∑ w : Vertex 4, if hw : w = top4V then (0 : MvPolynomial (Fin 4) K) else
          C (if bot4V = w then 0 else q.coeff (Finsupp.single bot4V 1 + Finsupp.single w 1)) *
            X ⟨Cube.weight w, by have hle := Cube.CountingCompletion.weight_le w; have h4 : Cube.weight w ≠ 4 := fun h ↦ hw ((weight_eq_four_iff w).mp h); omega⟩) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      split_ifs <;> simp [map_add, add_mul]
    rw [hsum]; ring
  have hlin_smul : ∀ (c : K) (p : MvPolynomial (Vertex 4) K),
      gPoly (C c * p) bot4V = C c * gPoly p bot4V := by
    intro c p
    simp only [gPoly, linCoeff, quadCoeff, coeff_C_mul, mul_add, Finset.mul_sum]
    congr 1
    · rw [map_mul]
    · refine Finset.sum_congr rfl fun w _ ↦ ?_
      split_ifs <;> simp [map_mul, mul_assoc]
  have hB_add : ∀ p q : MvPolynomial (Vertex 4) K, layerB (p + q) = layerB p + layerB q := by
    intro p q; simp only [layerB, layerBeta_add, layerDelta_add, map_add]; ring
  have hB_zero : layerB (0 : MvPolynomial (Vertex 4) K) = 0 := by
    simp [layerB, layerBeta_zero, layerDelta_zero]
  refine quadric_linear_ind hQ (fun Q ↦ gPoly Q bot4V = pderiv 0 (layerB Q))
    (by rw [hlin_zero, hB_zero, map_zero])
    (fun p q hp hq ↦ by rw [hlin_add, hB_add, map_add, hp, hq])
    (fun c p hp ↦ by rw [hlin_smul, layerB_C_mul, Derivation.leibniz, pderiv_C, smul_eq_mul,
      smul_eq_mul, mul_zero, add_zero, hp])
    ?_ ?_ ?_
  · -- Q = 1
    have h1 : layerB (1 : MvPolynomial (Vertex 4) K) = 1 := by
      rw [← eval_layerB_eq 1 ⟨fun _ ↦ by simp, by simp⟩, map_one]
    rw [h1, pderiv_one]
    have hq : ∀ w : Vertex 4, quadCoeff (1 : MvPolynomial (Vertex 4) K) bot4V w = 0 := by
      intro w; by_cases hw : bot4V = w
      · simp [quadCoeff, hw]
      · simp only [quadCoeff, hw, ite_false, coeff_one]
        have hne : Finsupp.single bot4V (1 : ℕ) + Finsupp.single w 1 ≠ 0 := fun h ↦ by
          have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f bot4V) h; simp at this
        simp [hne.symm]
    have hl : linCoeff (1 : MvPolynomial (Vertex 4) K) bot4V = 0 := by
      simp only [linCoeff, coeff_one]
      have hne : Finsupp.single (bot4V : Vertex 4) (1 : ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
      simp [hne.symm]
    simp [gPoly, hl, hq]
  · -- Q = X v
    intro v
    have hXv : IsQuadric (X v : MvPolynomial (Vertex 4) K) :=
      ⟨fun w ↦ by by_cases hw : w = v <;> simp [degreeOf_X, hw], by simp⟩
    rw [← eval_layerB_eq (X v) hXv, aeval_X]
    have hq : ∀ w : Vertex 4, quadCoeff (X v : MvPolynomial (Vertex 4) K) bot4V w = 0 := by
      intro w; by_cases hw : bot4V = w
      · simp [quadCoeff, hw]
      · simp only [quadCoeff, hw, ite_false, coeff_X]
        have hne : Finsupp.single v (1 : ℕ) ≠ Finsupp.single bot4V 1 + Finsupp.single w 1 := fun h ↦ by
          have hsum := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f.sum fun _ e ↦ e) h
          rw [Finsupp.sum_single_index rfl,
            Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
            Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl] at hsum
          omega
        simp [hne]
    simp only [gPoly, hq, map_zero, zero_mul, linCoeff, coeff_X]
    by_cases hv : v = bot4V
    · subst hv
      have hne : (bot4V : Vertex 4) ≠ top4V := by
        intro h; have := congrFun h 0; simp [bot4V, top4V] at this
      simp [hne, bot4V, weight, pderiv_X]
    · have hne1 : Finsupp.single v (1 : ℕ) ≠ Finsupp.single bot4V 1 := fun h ↦
        hv (by have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f v) h; simp [hv] at this)
      simp only [hne1, ite_false, map_zero]
      split_ifs with htop
      · simp
      · rw [pderiv_X]
        have hw0 : (⟨Cube.weight v, by
            have hle := Cube.CountingCompletion.weight_le v
            have h4 : Cube.weight v ≠ 4 := fun h ↦ htop ((weight_eq_four_iff v).mp h)
            omega⟩ : Fin 4) ≠ 0 := fun h ↦ hv ((weight_eq_zero_iff v).mp (congrArg Fin.val h))
        simp [Pi.single_eq_of_ne hw0]
  · -- Q = X u * X v (u ≠ v)
    intro u v huv
    have hXuv : IsQuadric (X u * X v : MvPolynomial (Vertex 4) K) := by
      refine ⟨fun w ↦ ?_, (totalDegree_mul _ _).trans (by simp)⟩
      refine (degreeOf_mul_le w _ _).trans ?_
      by_cases hwu : w = u
      · subst hwu; simp [degreeOf_X, huv]
      · by_cases hwv : w = v
        · subst hwv; simp [degreeOf_X, Ne.symm huv]
        · simp [degreeOf_X, hwu, hwv]
    rw [← eval_layerB_eq (X u * X v) hXuv, map_mul, aeval_X, aeval_X]
    have hmon : (X u * X v : MvPolynomial (Vertex 4) K) =
        monomial (Finsupp.single u 1 + Finsupp.single v 1) 1 := by
      rw [X, X, monomial_mul_monomial, mul_one]
    have hl : linCoeff (X u * X v : MvPolynomial (Vertex 4) K) bot4V = 0 := by
      rw [linCoeff, hmon, coeff_monomial]
      have hne : Finsupp.single u (1 : ℕ) + Finsupp.single v 1 ≠ Finsupp.single bot4V 1 := fun h ↦ by
        have hsum := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f.sum fun _ e ↦ e) h
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
          Finsupp.sum_single_index rfl] at hsum
        omega
      simp [hne]
    rw [gPoly, hl, map_zero, zero_add]
    have hq_iff : ∀ w : Vertex 4, quadCoeff (X u * X v : MvPolynomial (Vertex 4) K) bot4V w =
        if (u = bot4V ∧ v = w) ∨ (v = bot4V ∧ u = w) then 1 else 0 := by
      intro w
      by_cases hbw : bot4V = w
      · subst hbw
        simp only [quadCoeff, ite_true]
        have hfalse : ¬((u = bot4V ∧ v = bot4V) ∨ (v = bot4V ∧ u = bot4V)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact huv rfl
        simp [hfalse]
      · simp only [quadCoeff, hbw, ite_false, hmon, coeff_monomial]
        congr 1; apply propext; constructor
        · intro heq
          have hb := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f bot4V) heq
          have hw := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f w) heq
          simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true, hbw, Ne.symm hbw,
            ite_false, add_zero, zero_add] at hb hw
          by_cases hub : u = bot4V
          · subst hub
            have hvw : v = w := by by_contra h; simp [hbw, h] at hw
            left; exact ⟨rfl, hvw⟩
          · have hvb : v = bot4V := by by_contra h; simp [hub, h] at hb
            subst hvb
            have huw : u = w := by by_contra h; simp [h, hbw] at hw
            right; exact ⟨rfl, huw⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · rfl
          · exact add_comm _ _
    have htop_ne : (bot4V : Vertex 4) ≠ top4V := by
      intro h; have := congrFun h 0; simp [bot4V, top4V] at this
    by_cases hub : u = bot4V
    · subst hub
      have hvb : v ≠ bot4V := Ne.symm huv
      by_cases hvtop : v = top4V
      · subst hvtop
        simp only [dite_true, mul_zero, map_zero]
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        split_ifs with hwt
        · rfl
        · rw [hq_iff w]; simp [Ne.symm hwt, hvb]
      · rw [Finset.sum_eq_single v]
        · simp only [hvtop, dite_false, hq_iff v]
          simp only [true_and, true_or, ite_true, map_one, one_mul]
          simp only [htop_ne, dite_false, Derivation.leibniz, smul_eq_mul, pderiv_X]
          have h0 : (⟨Cube.weight (bot4V : Vertex 4), by simp [bot4V, weight]⟩ : Fin 4) = 0 := by
            ext; simp [bot4V, weight]
          have hv0 : (⟨Cube.weight v, by
              have hle := Cube.CountingCompletion.weight_le v
              have h4 : Cube.weight v ≠ 4 := fun h ↦ hvtop ((weight_eq_four_iff v).mp h)
              omega⟩ : Fin 4) ≠ 0 := fun h ↦ hvb ((weight_eq_zero_iff v).mp (congrArg Fin.val h))
          simp [h0, Pi.single_eq_of_ne hv0]
        · intro w _ hwv
          by_cases hwt : w = top4V
          · simp [hwt]
          · simp only [hwt, dite_false, hq_iff w]; simp [Ne.symm hwv, hvb]
        · intro h; exact absurd (Finset.mem_univ v) h
    · by_cases hvb : v = bot4V
      · subst hvb
        by_cases hutop : u = top4V
        · subst hutop
          simp only [dite_true, zero_mul, map_zero]
          refine Finset.sum_eq_zero fun w _ ↦ ?_
          split_ifs with hwt
          · rfl
          · rw [hq_iff w]; simp [Ne.symm hwt, hub]
        · rw [Finset.sum_eq_single u]
          · simp only [hutop, dite_false, hq_iff u]
            simp only [true_and, or_true, ite_true, map_one, one_mul]
            simp only [htop_ne, dite_false, Derivation.leibniz, smul_eq_mul, pderiv_X]
            have h0 : (⟨Cube.weight (bot4V : Vertex 4), by simp [bot4V, weight]⟩ : Fin 4) = 0 := by
              ext; simp [bot4V, weight]
            have hu0 : (⟨Cube.weight u, by
                have hle := Cube.CountingCompletion.weight_le u
                have h4 : Cube.weight u ≠ 4 := fun h ↦ hutop ((weight_eq_four_iff u).mp h)
                omega⟩ : Fin 4) ≠ 0 := fun h ↦ hub ((weight_eq_zero_iff u).mp (congrArg Fin.val h))
            simp [h0, Pi.single_eq_of_ne hu0]
          · intro w _ hwu
            by_cases hwt : w = top4V
            · simp [hwt]
            · simp only [hwt, dite_false, hq_iff w]; simp [Ne.symm hwu, hub]
          · intro h; exact absurd (Finset.mem_univ u) h
      · -- Neither `u` nor `v` is `bot4V`
        have hlhs : (∑ w : Vertex 4, if hw : w = top4V then (0 : MvPolynomial (Fin 4) K) else
            C (quadCoeff (X u * X v : MvPolynomial (Vertex 4) K) bot4V w) *
              X ⟨Cube.weight w, by
                have hle := Cube.CountingCompletion.weight_le w
                have h4 : Cube.weight w ≠ 4 := fun h ↦ hw ((weight_eq_four_iff w).mp h)
                omega⟩) = 0 :=
          Finset.sum_eq_zero fun w _ ↦ by
            by_cases hwt : w = top4V
            · simp [hwt]
            · simp only [hwt, dite_false, hq_iff w]; simp [hub, hvb]
        rw [hlhs]
        by_cases hut : u = top4V
        · simp [hut]
        · by_cases hvt : v = top4V
          · simp [hvt]
          · simp only [hut, hvt, dite_false, Derivation.leibniz, pderiv_X]
            have hu0 : (⟨Cube.weight u, by
                have hle := Cube.CountingCompletion.weight_le u
                have h4 : Cube.weight u ≠ 4 := fun h ↦ hut ((weight_eq_four_iff u).mp h)
                omega⟩ : Fin 4) ≠ 0 := fun h ↦ hub ((weight_eq_zero_iff u).mp (congrArg Fin.val h))
            have hv0 : (⟨Cube.weight v, by
                have hle := Cube.CountingCompletion.weight_le v
                have h4 : Cube.weight v ≠ 4 := fun h ↦ hvt ((weight_eq_four_iff v).mp h)
                omega⟩ : Fin 4) ≠ 0 := fun h ↦ hvb ((weight_eq_zero_iff v).mp (congrArg Fin.val h))
            simp [Pi.single_eq_of_ne hu0, Pi.single_eq_of_ne hv0]

theorem gPoly_bot4V_eq_zero_of_layerB_zero {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    (hB : layerB P = 0) : gPoly P bot4V = 0 := by
  rw [gPoly_bot4V_eq_pderiv_layerB hQ, hB, map_zero]

/-- The `ε^1` coefficient of `perturbHom (lowerB4 (polyFn P) i)` is literally `betaForm P i`! -/
theorem coeff_one_perturbHom_lowerB4 {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P) (i : Fin 5) :
    (perturbHom (lowerB4 (polyFn P) i)).coeff 1 = betaForm P i := by
  -- Both sides are K-linear in `P`: prove by `quadric_linear_ind hQ`.
  let φB : MvPolynomial (Vertex 4) K → MvPolynomial (InitialVertex 4) K := fun Q ↦
    MvPolynomial.aeval (fun v : Vertex 4 ↦
      if hv : v = top4V then (0 : MvPolynomial (InitialVertex 4) K) else MvPolynomial.X (lowerInit i v hv)) Q
  have hB_eq : lowerB4 (polyFn P) i = φB P := by
    rw [lowerB4_eq_aeval hQ i, topFree]
    clear hQ
    induction P using MvPolynomial.induction_on with
    | C c => simp [φB]
    | add a b ha hb => simp only [map_add, φB] at ha hb ⊢; rw [ha, hb]
    | mul_X a v ih =>
      simp only [map_mul, φB] at ih ⊢
      rw [ih]; congr 1
      by_cases hv : v = top4V
      · subst hv; simp
      · simp [hv, lowerVec4, lower4_of_ne_top i hv, lowerInit]
  rw [hB_eq]
  have hbeta_zero : betaForm (0 : MvPolynomial (Vertex 4) K) i = 0 := by
    simp [betaForm, gCoeff, gPoly, linCoeff, quadCoeff]
  have hbeta_add : ∀ p q : MvPolynomial (Vertex 4) K,
      betaForm (p + q) i = betaForm p i + betaForm q i := by
    intro p q
    simp only [betaForm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with hv
    · simp
    · rw [← add_mul, ← map_add]
      congr 1; congr 1
      simp only [gCoeff, ← map_add]
      congr 1
      simp only [gPoly, linCoeff, quadCoeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
      have hsum : (∑ w : Vertex 4, if hw : w = top4V then (0 : MvPolynomial (Fin 4) K) else
          C (if v = w then 0 else p.coeff (Finsupp.single v 1 + Finsupp.single w 1) +
            q.coeff (Finsupp.single v 1 + Finsupp.single w 1)) *
            X ⟨Cube.weight w, by have hle := Cube.CountingCompletion.weight_le w; have h4 : Cube.weight w ≠ 4 := fun h ↦ hw ((weight_eq_four_iff w).mp h); omega⟩) =
          (∑ w : Vertex 4, if hw : w = top4V then (0 : MvPolynomial (Fin 4) K) else
            C (if v = w then 0 else p.coeff (Finsupp.single v 1 + Finsupp.single w 1)) *
              X ⟨Cube.weight w, by have hle := Cube.CountingCompletion.weight_le w; have h4 : Cube.weight w ≠ 4 := fun h ↦ hw ((weight_eq_four_iff w).mp h); omega⟩) +
          (∑ w : Vertex 4, if hw : w = top4V then (0 : MvPolynomial (Fin 4) K) else
            C (if v = w then 0 else q.coeff (Finsupp.single v 1 + Finsupp.single w 1)) *
              X ⟨Cube.weight w, by have hle := Cube.CountingCompletion.weight_le w; have h4 : Cube.weight w ≠ 4 := fun h ↦ hw ((weight_eq_four_iff w).mp h); omega⟩) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> simp [map_add, add_mul]
      rw [hsum]; ring
  have hbeta_smul : ∀ (c : K) (p : MvPolynomial (Vertex 4) K),
      betaForm (C c * p) i = MvPolynomial.C (kToE c) * betaForm p i := by
    intro c p
    simp only [betaForm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with hv
    · simp
    · rw [← mul_assoc, ← map_mul]
      congr 1; congr 1
      simp only [gCoeff, kToE, RingHom.comp_apply, ← map_mul]
      congr 1
      simp only [gPoly, linCoeff, quadCoeff, coeff_C_mul, mul_add, Finset.mul_sum]
      congr 1
      · rw [map_mul]
      · refine Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> simp [map_mul, mul_assoc]
  refine quadric_linear_ind hQ (fun Q ↦ (perturbHom (φB Q)).coeff 1 = betaForm Q i)
    (by simp [φB, hbeta_zero])
    (fun p q hp hq ↦ by simp only [φB, map_add, Polynomial.coeff_add, hbeta_add]; rw [hp, hq])
    (fun c p hp ↦ by
      simp only [φB, map_mul, aeval_C, algebraMap_eq, perturbHom_C, Polynomial.coeff_C_mul,
        hbeta_smul, hp])
    ?_ ?_ ?_
  · -- Q = 1
    simp only [φB, map_one, Polynomial.coeff_one, one_ne_zero, ite_false]
    symm
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    have h0 : gPoly (1 : MvPolynomial (Vertex 4) K) v = 0 := by
      have hl : linCoeff (1 : MvPolynomial (Vertex 4) K) v = 0 := by
        simp only [linCoeff, coeff_one]
        have hne : Finsupp.single v (1 : ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
        simp [hne.symm]
      have hq : ∀ w, quadCoeff (1 : MvPolynomial (Vertex 4) K) v w = 0 := by
        intro w; by_cases hvw : v = w
        · simp [quadCoeff, hvw]
        · simp only [quadCoeff, hvw, ite_false, coeff_one]
          have hne : Finsupp.single v (1 : ℕ) + Finsupp.single w 1 ≠ 0 := fun h ↦ by
            have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f v) h; simp at this
          simp [hne.symm]
      simp [gPoly, hl, hq]
    simp [gCoeff, h0]
  · -- Q = X v
    intro v
    simp only [φB, aeval_X]
    by_cases hv : v = top4V
    · subst hv; simp only [dite_true, map_zero, Polynomial.coeff_zero]
      symm; refine Finset.sum_eq_zero fun w _ ↦ ?_
      split_ifs with hwt
      · rfl
      · have h0 : gPoly (X top4V : MvPolynomial (Vertex 4) K) w = 0 := by
          have hl : linCoeff (X top4V : MvPolynomial (Vertex 4) K) w = 0 := by
            simp only [linCoeff, coeff_X]
            have hne : Finsupp.single (top4V : Vertex 4) (1 : ℕ) ≠ Finsupp.single w 1 := fun h ↦
              hwt (by have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f w) h; simp [hwt] at this)
            simp [hne]
          have hq : ∀ u, quadCoeff (X top4V : MvPolynomial (Vertex 4) K) w u = 0 := by
            intro u; by_cases hwu : w = u
            · simp [quadCoeff, hwu]
            · simp only [quadCoeff, hwu, ite_false, coeff_X]
              have hne : Finsupp.single (top4V : Vertex 4) (1 : ℕ) ≠
                  Finsupp.single w 1 + Finsupp.single u 1 := fun h ↦ by
                have hsum := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f.sum fun _ e ↦ e) h
                rw [Finsupp.sum_single_index rfl,
                  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
                  Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl] at hsum
                omega
              simp [hne]
          simp [gPoly, hl, hq]
        simp [gCoeff, h0]
    · simp only [hv, dite_false, perturbHom_X, Polynomial.coeff_add, Polynomial.coeff_C,
        one_ne_zero, ite_false, zero_add, Polynomial.coeff_X_mul]
      rw [betaForm, Finset.sum_eq_single v]
      · simp only [hv, dite_false]
        have h1 : gPoly (X v : MvPolynomial (Vertex 4) K) v = 1 := by
          have hl : linCoeff (X v : MvPolynomial (Vertex 4) K) v = 1 := by simp [linCoeff]
          have hq : ∀ u, quadCoeff (X v : MvPolynomial (Vertex 4) K) v u = 0 := by
            intro u; by_cases hvu : v = u
            · simp [quadCoeff, hvu]
            · simp only [quadCoeff, hvu, ite_false, coeff_X]
              have hne : Finsupp.single v (1 : ℕ) ≠ Finsupp.single v 1 + Finsupp.single u 1 := fun h ↦ by
                have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f u) h; simp [hvu] at this
              simp [hne]
          simp [gPoly, hl, hq]
        simp [gCoeff, h1]
      · intro w _ hwv
        have h0 : gPoly (X v : MvPolynomial (Vertex 4) K) w = 0 := by
          have hl : linCoeff (X v : MvPolynomial (Vertex 4) K) w = 0 := by
            simp only [linCoeff, coeff_X]
            have hne : Finsupp.single v (1 : ℕ) ≠ Finsupp.single w 1 := fun h ↦
              hwv (by have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f w) h; simp [hwv] at this)
            simp [hne]
          have hq : ∀ u, quadCoeff (X v : MvPolynomial (Vertex 4) K) w u = 0 := by
            intro u; by_cases hwu : w = u
            · simp [quadCoeff, hwu]
            · simp only [quadCoeff, hwu, ite_false, coeff_X]
              have hne : Finsupp.single v (1 : ℕ) ≠ Finsupp.single w 1 + Finsupp.single u 1 := fun h ↦ by
                have hsum := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f.sum fun _ e ↦ e) h
                rw [Finsupp.sum_single_index rfl,
                  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
                  Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl] at hsum
                omega
              simp [hne]
          simp [gPoly, hl, hq]
        simp [gCoeff, h0]
      · intro h; exact absurd (Finset.mem_univ v) h
  · -- Q = X u * X v (u ≠ v)
    intro u v huv
    have hmon : (X u * X v : MvPolynomial (Vertex 4) K) =
        monomial (Finsupp.single u 1 + Finsupp.single v 1) 1 := by
      rw [X, X, monomial_mul_monomial, mul_one]
    have hl : ∀ w, linCoeff (X u * X v : MvPolynomial (Vertex 4) K) w = 0 := by
      intro w; rw [linCoeff, hmon, coeff_monomial]
      have hne : Finsupp.single u (1 : ℕ) + Finsupp.single v 1 ≠ Finsupp.single w 1 := fun h ↦ by
        have hsum := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f.sum fun _ e ↦ e) h
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
          Finsupp.sum_single_index rfl] at hsum
        omega
      simp [hne]
    have hq_iff : ∀ a b : Vertex 4, quadCoeff (X u * X v : MvPolynomial (Vertex 4) K) a b =
        if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then 1 else 0 := by
      intro a b
      by_cases hab : a = b
      · subst b
        have hf : ¬(u = a ∧ v = a) := fun ⟨h1, h2⟩ ↦ huv (h1.trans h2.symm)
        simp [quadCoeff, hf]
      · simp only [quadCoeff, hab, ite_false, hmon, coeff_monomial]
        congr 1; apply propext; constructor
        · intro heq
          have ha := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f a) heq
          have hb := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f b) heq
          simp only [Finsupp.add_apply, Finsupp.single_apply, ite_true, hab, Ne.symm hab,
            ite_false, add_zero, zero_add] at ha hb
          by_cases hua : u = a
          · subst hua
            have hvb : v = b := by by_contra h; simp [hab, h] at hb
            left; exact ⟨rfl, hvb⟩
          · have hva : v = a := by by_contra h; simp [hua, h] at ha
            subst hva
            have hub : u = b := by by_contra h; simp [h, hab] at hb
            right; exact ⟨hub, rfl⟩
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · rfl
          · exact add_comm _ _
    simp only [φB, map_mul, aeval_X]
    by_cases hut : u = top4V
    · subst hut
      simp only [dite_true, zero_mul, map_zero, Polynomial.coeff_zero]
      symm; refine Finset.sum_eq_zero fun a _ ↦ ?_
      split_ifs with hat
      · rfl
      · have h0 : gPoly (X top4V * X v : MvPolynomial (Vertex 4) K) a = 0 := by
          rw [gPoly, hl, map_zero, zero_add]
          refine Finset.sum_eq_zero fun b _ ↦ ?_
          split_ifs with hbt
          · rfl
          · rw [hq_iff]; simp [Ne.symm hat, Ne.symm hbt]
        simp [gCoeff, h0]
    · by_cases hvt : v = top4V
      · subst hvt
        simp only [dite_true, mul_zero, map_zero, Polynomial.coeff_zero]
        symm; refine Finset.sum_eq_zero fun a _ ↦ ?_
        split_ifs with hat
        · rfl
        · have h0 : gPoly (X u * X top4V : MvPolynomial (Vertex 4) K) a = 0 := by
            rw [gPoly, hl, map_zero, zero_add]
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            split_ifs with hbt
            · rfl
            · rw [hq_iff]; simp [Ne.symm hat, Ne.symm hbt]
          simp [gCoeff, h0]
      · simp only [hut, hvt, dite_false, perturbHom_X]
        have hlhs : ((Polynomial.C (MvPolynomial.C (tE ⟨Cube.weight (lowerInit i u hut).1, by have := (lowerInit i u hut).2; omega⟩)) +
              Polynomial.X * Polynomial.C (MvPolynomial.X (lowerInit i u hut) : DevPoly K)) *
            (Polynomial.C (MvPolynomial.C (tE ⟨Cube.weight (lowerInit i v hvt).1, by have := (lowerInit i v hvt).2; omega⟩)) +
              Polynomial.X * Polynomial.C (MvPolynomial.X (lowerInit i v hvt) : DevPoly K))).coeff 1 =
            MvPolynomial.C (tE ⟨Cube.weight v, by
              have hle := Cube.CountingCompletion.weight_le v
              have h4 : Cube.weight v ≠ 4 := fun h ↦ hvt ((weight_eq_four_iff v).mp h)
              omega⟩) * MvPolynomial.X (lowerInit i u hut) +
            MvPolynomial.C (tE ⟨Cube.weight u, by
              have hle := Cube.CountingCompletion.weight_le u
              have h4 : Cube.weight u ≠ 4 := fun h ↦ hut ((weight_eq_four_iff u).mp h)
              omega⟩) * MvPolynomial.X (lowerInit i v hvt) := by
          let u4 : Fin 4 := ⟨Cube.weight u, by
            have hle := Cube.CountingCompletion.weight_le u
            have h4 : Cube.weight u ≠ 4 := fun h ↦ hut ((weight_eq_four_iff u).mp h)
            omega⟩
          let v4 : Fin 4 := ⟨Cube.weight v, by
            have hle := Cube.CountingCompletion.weight_le v
            have h4 : Cube.weight v ≠ 4 := fun h ↦ hvt ((weight_eq_four_iff v).mp h)
            omega⟩
          have hw_u : (⟨Cube.weight (lowerInit i u hut).1, by have := (lowerInit i u hut).2; omega⟩ : Fin 4) = u4 := by
            ext; exact weight_lowerInit i u hut
          have hw_v : (⟨Cube.weight (lowerInit i v hvt).1, by have := (lowerInit i v hvt).2; omega⟩ : Fin 4) = v4 := by
            ext; exact weight_lowerInit i v hvt
          rw [hw_u, hw_v]
          have hexp : (Polynomial.C (MvPolynomial.C (tE u4)) +
                Polynomial.X * Polynomial.C (MvPolynomial.X (lowerInit i u hut) : DevPoly K)) *
              (Polynomial.C (MvPolynomial.C (tE v4)) +
                Polynomial.X * Polynomial.C (MvPolynomial.X (lowerInit i v hvt) : DevPoly K)) =
              Polynomial.C (MvPolynomial.C (tE u4) * MvPolynomial.C (tE v4)) +
              Polynomial.X * Polynomial.C (MvPolynomial.C (tE v4) * MvPolynomial.X (lowerInit i u hut) +
                MvPolynomial.C (tE u4) * MvPolynomial.X (lowerInit i v hvt)) +
              Polynomial.X ^ 2 * Polynomial.C (MvPolynomial.X (lowerInit i u hut) * MvPolynomial.X (lowerInit i v hvt)) := by
            simp only [map_add, map_mul]; ring
          rw [hexp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C,
            Polynomial.coeff_X_mul, Polynomial.coeff_C_zero, Polynomial.coeff_X_pow_mul']
          simp [u4, v4]
        rw [hlhs, betaForm]
        have hu_mem : u ∈ (Finset.univ : Finset (Vertex 4)) := Finset.mem_univ u
        have hv_mem : v ∈ (Finset.univ : Finset (Vertex 4)).erase u :=
          Finset.mem_erase.mpr ⟨Ne.symm huv, Finset.mem_univ v⟩
        rw [← Finset.add_sum_erase _ _ hu_mem, ← Finset.add_sum_erase _ _ hv_mem]
        have hrest : ∑ a ∈ ((Finset.univ : Finset (Vertex 4)).erase u).erase v,
            (if ha : a = top4V then (0 : DevPoly K) else
              MvPolynomial.C (gCoeff (X u * X v) a) * MvPolynomial.X (lowerInit i a ha)) = 0 := by
          refine Finset.sum_eq_zero fun a ha ↦ ?_
          have hav : a ≠ v := (Finset.mem_erase.mp ha).1
          have hau : a ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
          split_ifs with hat
          · rfl
          · have h0 : gPoly (X u * X v : MvPolynomial (Vertex 4) K) a = 0 := by
              rw [gPoly, hl, map_zero, zero_add]
              refine Finset.sum_eq_zero fun b _ ↦ ?_
              by_cases hbt : b = top4V
              · simp [hbt]
              · simp only [hbt, dite_false, hq_iff]; simp [Ne.symm hau, Ne.symm hav]
            simp [gCoeff, h0]
        rw [hrest, add_zero]
        simp only [hut, hvt, dite_false]
        have hgu : gCoeff (X u * X v : MvPolynomial (Vertex 4) K) u =
            tE ⟨Cube.weight v, by
              have hle := Cube.CountingCompletion.weight_le v
              have h4 : Cube.weight v ≠ 4 := fun h ↦ hvt ((weight_eq_four_iff v).mp h)
              omega⟩ := by
          rw [gCoeff, gPoly, hl, map_zero, zero_add, Finset.sum_eq_single v]
          · simp only [hvt, dite_false, hq_iff]; simp [tE]
          · intro b _ hbv
            by_cases hbt : b = top4V
            · simp [hbt]
            · simp only [hbt, dite_false, hq_iff]; simp [Ne.symm hbv, Ne.symm huv]
          · intro h; exact absurd (Finset.mem_univ v) h
        have hgv : gCoeff (X u * X v : MvPolynomial (Vertex 4) K) v =
            tE ⟨Cube.weight u, by
              have hle := Cube.CountingCompletion.weight_le u
              have h4 : Cube.weight u ≠ 4 := fun h ↦ hut ((weight_eq_four_iff u).mp h)
              omega⟩ := by
          rw [gCoeff, gPoly, hl, map_zero, zero_add, Finset.sum_eq_single u]
          · simp only [hut, dite_false, hq_iff]; simp [tE]
          · intro b _ hbu
            by_cases hbt : b = top4V
            · simp [hbt]
            · simp only [hbt, dite_false, hq_iff]; simp [Ne.symm hbu, huv]
          · intro h; exact absurd (Finset.mem_univ u) h
        rw [hgu, hgv]

/-- When `layerB P = 0`, `perturbHom (upperLow P i)` has `coeff 0 = 0`! -/
theorem coeff_zero_perturbHom_upperLow_eq_zero {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    (hB : layerB P = 0) (i : Fin 5) :
    (perturbHom (upperLow P i)).coeff 0 = 0 := by
  -- Evaluate `layerB P = 0` at `X 3 ↦ 0` to get `eval_layer (lowPart P) = 0`!
  let kill3 : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K :=
    MvPolynomial.aeval (fun k : Fin 4 ↦ if k = 3 then 0 else MvPolynomial.X k)
  let ev : MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial (Fin 4) K :=
    MvPolynomial.aeval (fun v : Vertex 4 ↦
      if hv : v = top4V then (0 : MvPolynomial (Fin 4) K)
      else MvPolynomial.X ⟨Cube.weight v, by
        have hle := Cube.CountingCompletion.weight_le v
        have h4 : Cube.weight v ≠ 4 := fun h ↦ hv ((weight_eq_four_iff v).mp h)
        omega⟩)
  have hlow_ev0 : MvPolynomial.aeval (fun v : Vertex 4 ↦
      if hv : Cube.weight v ≤ 2 then (MvPolynomial.X ⟨Cube.weight v, by omega⟩ : MvPolynomial (Fin 4) K) else 0)
      (lowPart P) = 0 := by
    have h1 : kill3 (ev P) = 0 := by rw [eval_layerB_eq P hQ, hB, map_zero]
    rw [eq_topSlope_add_topFree hQ, map_add, map_mul, aeval_X,
      dite_eq_left_iff.mpr fun h ↦ absurd rfl h, zero_mul, zero_add,
      topFree_eq_split hQ, map_add, map_add, map_add, map_add] at h1
    have hX3 : ∀ n : Fin 4, kill3 (ev (X (lagW3 n))) = 0 := by
      intro n
      have hne := lagW3_ne_top4V n
      have hw : (⟨Cube.weight (lagW3 n), by
          have hle := Cube.CountingCompletion.weight_le (lagW3 n)
          have h4 : Cube.weight (lagW3 n) ≠ 4 := fun h ↦ hne ((weight_eq_four_iff _).mp h)
          omega⟩ : Fin 4) = 3 := by ext; exact weight_lagW3 n
      simp [ev, kill3, hne, hw]
    have htri1 : kill3 (ev (∑ n : Fin 4, X (lagW3 n) * tripleLin P n)) = 0 := by
      rw [map_sum, map_sum]; refine Finset.sum_eq_zero fun n _ ↦ by rw [map_mul, map_mul, hX3 n, zero_mul]
    have htri2 : kill3 (ev (∑ n : Fin 4, ∑ m : Fin 4,
        if n < m then C (sCoeff P n m) * X (lagW3 n) * X (lagW3 m) else 0)) = 0 := by
      rw [map_sum, map_sum]; refine Finset.sum_eq_zero fun n _ ↦ ?_
      rw [map_sum, map_sum]; refine Finset.sum_eq_zero fun m _ ↦ ?_
      split_ifs
      · rw [map_mul, map_mul, hX3 m, mul_zero]
      · simp
    rw [htri1, htri2, add_zero, add_zero] at h1
    have hcomp : kill3 (ev (lowPart P)) =
        MvPolynomial.aeval (fun v : Vertex 4 ↦
          if hv : Cube.weight v ≤ 2 then MvPolynomial.X ⟨Cube.weight v, by omega⟩ else 0) (lowPart P) := by
      have hvars : ∀ v ∈ (lowPart P).vars, Cube.weight v ≤ 2 := fun v hv ↦
        (Finset.mem_filter.mp (lowPart_vars_subset' P hv)).2
      generalize lowPart P = Q at hvars ⊢
      refine algHom_congr_of_vars (φ := kill3.comp ev) (p := Q) fun v hv ↦ ?_
      have hle := hvars v hv
      have hne : v ≠ top4V := fun h ↦ by subst h; simp [top4V, weight] at hle
      have hne3 : (⟨Cube.weight v, by omega⟩ : Fin 4) ≠ 3 := fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega
      simp [kill3, ev, hne, hle, hne3]
    rwa [hcomp] at h1
  -- Shift `0 ↦ 1, 1 ↦ 2, 2 ↦ 3` maps `hlow_ev0` to `coeff 0 (perturbHom (upperLow P i))`!
  rw [coeff_zero_perturbHom, upperLow]
  have hshift : MvPolynomial.rename (fun w : InitialVertex 4 ↦
        (⟨Cube.weight w.1, by have := w.2; omega⟩ : Fin 4))
      (MvPolynomial.aeval (upperInitVec (K := K) i) (lowPart P)) =
      MvPolynomial.aeval (fun k : Fin 4 ↦
        if hk : k.1 < 3 then (MvPolynomial.X ⟨k.1 + 1, by omega⟩ : MvPolynomial (Fin 4) K) else 0)
      (MvPolynomial.aeval (fun v : Vertex 4 ↦
        if hv : Cube.weight v ≤ 2 then (MvPolynomial.X ⟨Cube.weight v, by omega⟩ : MvPolynomial (Fin 4) K) else 0) (lowPart P)) := by
    have hvars : ∀ v ∈ (lowPart P).vars, Cube.weight v ≤ 2 := fun v hv ↦
      (Finset.mem_filter.mp (lowPart_vars_subset' P hv)).2
    generalize lowPart P = Q at hvars ⊢
    refine algHom_congr_of_vars (φ := (MvPolynomial.rename _).comp (MvPolynomial.aeval (upperInitVec (K := K) i)))
      (ψ := (MvPolynomial.aeval _).comp (MvPolynomial.aeval _)) (p := Q) fun v hv ↦ ?_
    have hle := hvars v hv
    have hlt : (⟨Cube.weight v, by omega⟩ : Fin 4).1 < 3 := by simp; omega
    simp only [AlgHom.comp_apply, aeval_X, upperInitVec, hle, dite_true, rename_X, hlt]
    congr 1; ext; exact weight_upperInit i v hle
  rw [hshift, hlow_ev0, map_zero, map_zero, map_zero]

end LayerZeroBasics

section RankCondition

variable {K : Type*} [Field K] [CharZero K]

/-- Any proper subset `J ⊂ Finset.univ` has `{aVec P i : i ∈ J}` linearly independent when
every `rCoeff P n ≠ 0`. -/
private theorem aVec_proper_linearIndependent {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hA : layerA P = 0) (hr : ∀ n : Fin 4, rCoeff P n ≠ 0)
    {J : Finset (Fin 5)} (hJ : J ≠ Finset.univ) :
    LinearIndependent (LayerFrac K) (fun i : J ↦ aVec P i.1) := by
  classical
  have hrE : ∀ n : Fin 4, kToE (rCoeff P n) ≠ 0 := fun n ↦ mt (kToE_eq_zero_iff _).mp (hr n)
  have hrE_sum : ∑ n : Fin 4, kToE (rCoeff P n) = 0 := by
    rw [← map_sum, sum_rCoeff_eq_zero_of_layerA_zero hQ hA, map_zero]
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let lam : Fin 5 → LayerFrac K := fun i ↦ if hi : i ∈ J then c ⟨i, hi⟩ else 0
  have hsum : ∑ i : Fin 5, lam i • aVec P i = 0 := by
    have h1 : ∑ i : Fin 5, lam i • aVec P i = ∑ i ∈ J, lam i • aVec P i :=
      (Finset.sum_subset (Finset.subset_univ J) fun i _ hi ↦ by simp [lam, hi]).symm
    rw [h1]
    have h2 : ∑ i ∈ J, lam i • aVec P i = ∑ i : J, c i • aVec P i.1 := by
      rw [← Finset.sum_attach J (fun i ↦ lam i • aVec P i)]
      refine Finset.sum_congr rfl fun i _ ↦ by simp [lam, i.2]
    rw [h2, hc]
  have hlam0 : lam = 0 := by
    by_contra hne
    have hker : IsHighKernel (fun n ↦ kToE (rCoeff P n)) lam := by
      intro i j hij
      have hne' : i ≠ j := ne_of_lt hij
      have h1 := congrFun hsum (missPair i j hne')
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hne', Finset.mem_univ j⟩
      rw [← Finset.add_sum_erase _ _ hj_mem] at h1
      have hrest : ∑ l ∈ (Finset.univ.erase i).erase j, lam l * aVec P l (missPair i j hne') = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by
          have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
          have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          rw [aVec, coeff_aForm_of_val_true P l (missPair_val_of_ne hne' hli hlj), mul_zero]
      rw [hrest, add_zero, aVec, aVec, coeff_aForm_missPair P hne',
        missPair_symm hne', coeff_aForm_missPair P (Ne.symm hne')] at h1
      exact h1
    obtain ⟨m, hm⟩ : ∃ m : Fin 5, m ∉ J := by
      by_contra hall; push Not at hall
      exact hJ (Finset.eq_univ_iff_forall.mpr hall)
    have hlm0 : lam m = 0 := by simp [lam, hm]
    rcases highKernel_cases ⟨0, hrE 0⟩ hrE_sum hker hne with
      ⟨_, α, _, hα, _, hlamEq⟩ | ⟨_, _, _, _, hrEq, _⟩ | ⟨_, _, _, _, hrEq, _⟩ | ⟨_, _, _, _, hrEq, _⟩
    · rw [hlamEq] at hlm0; fin_cases m <;> simp_all
    · exact hrE 2 (by simpa using congrFun hrEq 2)
    · exact hrE 0 (by simpa using congrFun hrEq 0)
    · exact hrE 0 (by simpa using congrFun hrEq 0)
  intro i
  have := congrFun hlam0 i.1
  simpa [lam, i.2] using this

private def sgnInt (n : ℕ) : ℤ := if Even n then 1 else -1

private theorem alternating_tri_cancel_int (p q s i : Fin 5) (hpq : p < q) (hqs : q < s) :
    sgnInt (p.1 + q.1) * (if i = p then sgnInt (dIdx p q).1 else if i = q then sgnInt (dIdx q p).1 else 0) +
    sgnInt (q.1 + s.1) * (if i = q then sgnInt (dIdx q s).1 else if i = s then sgnInt (dIdx s q).1 else 0) -
    sgnInt (p.1 + s.1) * (if i = p then sgnInt (dIdx p s).1 else if i = s then sgnInt (dIdx s p).1 else 0) = 0 := by
  revert p q s i hpq hqs; decide

/-- Alternating-`rE` triangle-circulation step: if `finrank UJ ≤ 5`, then `gCoeff P (lagW3 n)`
is alternating (`d 1 = -d 0 ∧ d 2 = d 0 ∧ d 3 = -d 0`). -/
private theorem li_rank_univ_alt_d_prop {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hA : layerA P = 0)
    (hr : ∀ n : Fin 4, rCoeff P n ≠ 0)
    (halt : kToE (rCoeff P 1) = -kToE (rCoeff P 0) ∧
      kToE (rCoeff P 2) = kToE (rCoeff P 0) ∧ kToE (rCoeff P 3) = -kToE (rCoeff P 0))
    (hle5 : Module.finrank (LayerFrac K)
      ((⨆ i ∈ (Finset.univ : Finset (Fin 5)), Submodule.span (LayerFrac K)
        ({aVec P i, betaVec P i} : Set (InitialVertex 4 → LayerFrac K))) :
          Submodule (LayerFrac K) (InitialVertex 4 → LayerFrac K)) ≤ 5) :
    gCoeff P (lagW3 1) = -gCoeff P (lagW3 0) ∧
    gCoeff P (lagW3 2) = gCoeff P (lagW3 0) ∧
    gCoeff P (lagW3 3) = -gCoeff P (lagW3 0) := by
  classical
  let E := LayerFrac K
  let rE : Fin 4 → E := fun n ↦ kToE (rCoeff P n)
  change rE 1 = -rE 0 ∧ rE 2 = rE 0 ∧ rE 3 = -rE 0 at halt
  have hrE : ∀ n : Fin 4, rE n ≠ 0 := fun n ↦ mt (kToE_eq_zero_iff _).mp (hr n)
  have hrE_sum : ∑ n : Fin 4, rE n = 0 := by
    simp only [rE, ← map_sum, sum_rCoeff_eq_zero_of_layerA_zero hQ hA, map_zero]
  let UJ : Submodule E (InitialVertex 4 → E) :=
    ⨆ i ∈ (Finset.univ : Finset (Fin 5)), Submodule.span E ({aVec P i, betaVec P i} : Set (InitialVertex 4 → E))
  change Module.finrank E UJ ≤ 5 at hle5
  have ha_mem : ∀ i ∈ (Finset.univ : Finset (Fin 5)), aVec P i ∈ UJ := fun i hi ↦
    Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
      (Submodule.subset_span (Set.mem_insert _ _)))
  have hbeta_mem : ∀ i ∈ (Finset.univ : Finset (Fin 5)), betaVec P i ∈ UJ := fun i hi ↦
    Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
      (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  let ρ := rE 0
  have hρ : ρ ≠ 0 := hrE 0
  -- Define triangle-circulation linear map `Φ : UJ →ₗ[E] (Fin 5 × Fin 5 × Fin 5 → E)`
  let sgn : ℕ → E := fun n ↦ if Even n then 1 else -1
  let triFn : (Fin 5 × Fin 5 × Fin 5) → (InitialVertex 4 → E) →ₗ[E] E := fun t ↦
    if ht : t.1 < t.2.1 ∧ t.2.1 < t.2.2 then
      { toFun := fun v ↦
          sgn (t.1.1 + t.2.1.1) * v (missPair t.1 t.2.1 (ne_of_lt ht.1)) +
          sgn (t.2.1.1 + t.2.2.1) * v (missPair t.2.1 t.2.2 (ne_of_lt ht.2)) -
          sgn (t.1.1 + t.2.2.1) * v (missPair t.1 t.2.2 (ne_of_lt (lt_trans ht.1 ht.2)))
        map_add' := fun u v ↦ by simp; ring
        map_smul' := fun c v ↦ by simp; ring }
    else 0
  let Φ : UJ →ₗ[E] (Fin 5 × Fin 5 × Fin 5 → E) :=
    { toFun := fun v t ↦ triFn t v.1
      map_add' := fun u v ↦ by funext t; exact map_add (triFn t) u.1 v.1
      map_smul' := fun c v ↦ by funext t; exact map_smul (triFn t) c v.1 }
  -- Every `aVec P i` is in `ker Φ`!
  have ha_ker : ∀ i : Fin 5, (⟨aVec P i, ha_mem i (Finset.mem_univ i)⟩ : UJ) ∈ LinearMap.ker Φ := by
    intro i
    rw [LinearMap.mem_ker]
    funext ⟨p, q, s⟩
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply, triFn]
    split_ifs with hlt
    · simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hpq : p ≠ q := ne_of_lt hlt.1
      have hqs : q ≠ s := ne_of_lt hlt.2
      have hps : p ≠ s := ne_of_lt (lt_trans hlt.1 hlt.2)
      have hval : ∀ (a b : Fin 5) (hab : a < b),
          aVec P i (missPair a b (ne_of_lt hab)) =
            if i = a then rE (dIdx a b) else if i = b then rE (dIdx b a) else 0 := by
        intro a b hab
        by_cases hia : i = a
        · subst hia; simp [aVec, rE, coeff_aForm_missPair P (ne_of_lt hab)]
        · by_cases hib : i = b
          · subst hib; simp [hia, aVec, rE, missPair_symm (ne_of_lt hab), coeff_aForm_missPair P (ne_of_gt hab)]
          · simp [hia, hib, aVec, coeff_aForm_of_val_true P i (missPair_val_of_ne (ne_of_lt hab) hia hib)]
      rw [hval p q hlt.1, hval q s hlt.2, hval p s (lt_trans hlt.1 hlt.2)]
      have hsgn_cast : ∀ n : ℕ, sgn n = (sgnInt n : E) := fun n ↦ by
        by_cases h : Even n <;> simp [sgn, sgnInt, h]
      have hsgnI : sgnInt 0 = 1 ∧ sgnInt 1 = -1 ∧ sgnInt 2 = 1 ∧ sgnInt 3 = -1 := by decide
      have hr_val : ∀ n : Fin 4, rE n = (sgnInt n.1 : E) * ρ := by
        intro n; fin_cases n
        · change rE 0 = (sgnInt 0 : E) * ρ; simp [hsgnI, ρ]
        · change rE 1 = (sgnInt 1 : E) * ρ; simp [hsgnI, ρ, halt.1]
        · change rE 2 = (sgnInt 2 : E) * ρ; simp [hsgnI, ρ, halt.2.1]
        · change rE 3 = (sgnInt 3 : E) * ρ; simp [hsgnI, ρ, halt.2.2]
      have hcast := congrArg (fun z : ℤ ↦ (z : E) * ρ) (alternating_tri_cancel_int p q s i hlt.1 hlt.2)
      rw [Int.cast_zero, zero_mul] at hcast
      refine Eq.trans ?_ hcast
      simp only [hsgn_cast, hr_val]
      by_cases hip : i = p
      · subst hip; simp only [hpq, hps, ite_true, ite_false, mul_zero, add_zero]; rw [Int.cast_sub, Int.cast_mul, Int.cast_mul]; ring
      · by_cases hiq : i = q
        · subst hiq; simp only [Ne.symm hpq, hqs, ite_true, ite_false, mul_zero, sub_zero]; rw [Int.cast_add, Int.cast_mul, Int.cast_mul]; ring
        · by_cases his : i = s
          · subst his; simp only [Ne.symm hps, Ne.symm hqs, ite_true, ite_false, mul_zero, zero_add]; rw [Int.cast_sub, Int.cast_mul, Int.cast_mul]; ring
          · simp [hip, hiq, his]
    · rfl
  -- Since `aVec P 0, 1, 2, 3` are linearly independent in `ker Φ`, `4 ≤ finrank (ker Φ)`, hence `finrank (range Φ) ≤ 1`!
  have hker_ge4 : 4 ≤ Module.finrank E (LinearMap.ker Φ) := by
    let s4 : Finset (Fin 5) := Finset.univ.erase 4
    have hs4_ne : s4 ≠ Finset.univ := fun h ↦ by
      have : (4 : Fin 5) ∈ s4 := by rw [h]; exact Finset.mem_univ 4
      simp [s4] at this
    have hind4 := aVec_proper_linearIndependent hQ hA hr hs4_ne
    let f : s4 → LinearMap.ker Φ := fun i ↦
      ⟨⟨aVec P i.1, ha_mem i.1 (Finset.mem_univ _)⟩, ha_ker i.1⟩
    have hf_ind : LinearIndependent E f :=
      LinearIndependent.of_comp (UJ.subtype.comp (LinearMap.ker Φ).subtype) hind4
    have hle := hf_ind.fintype_card_le_finrank
    have hcard : Fintype.card s4 = 4 := by
      rw [Fintype.card_coe]; simp [s4]
    omega
  have hrange_le1 : Module.finrank E (LinearMap.range Φ) ≤ 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker Φ
    omega
  -- Helper: if `Φ (betaVec P j) = 0` for any `j`, then `d_n = gCoeff P (lagW3 n)` is proportional to `rE`!
  let d : Fin 4 → E := fun n ↦ gCoeff P (lagW3 n)
  have hΦ_zero_imp : ∀ j : Fin 5,
      Φ ⟨betaVec P j, hbeta_mem j (Finset.mem_univ j)⟩ = 0 →
      d 1 = -d 0 ∧ d 2 = d 0 ∧ d 3 = -d 0 := by
    intro j hj0
    have heval : ∀ (p q s : Fin 5) (hpq : p < q) (hqs : q < s),
        sgn (p.1 + q.1) * betaVec P j (missPair p q (ne_of_lt hpq)) +
        sgn (q.1 + s.1) * betaVec P j (missPair q s (ne_of_lt hqs)) -
        sgn (p.1 + s.1) * betaVec P j (missPair p s (ne_of_lt (lt_trans hpq hqs))) = 0 := by
      intro p q s hpq hqs
      have h1 := congrFun hj0 (p, q, s)
      simpa [Φ, triFn, hpq, hqs] using h1
    have hval : ∀ (a b : Fin 5) (hab : a < b),
        betaVec P j (missPair a b (ne_of_lt hab)) =
          if j = a then d (dIdx a b) else if j = b then d (dIdx b a) else 0 := by
      intro a b hab
      by_cases hja : j = a
      · subst hja; simp [betaVec, d, coeff_betaForm_missPair P (ne_of_lt hab)]
      · by_cases hjb : j = b
        · subst hjb; simp [hja, betaVec, d, missPair_symm (ne_of_lt hab), coeff_betaForm_missPair P (ne_of_gt hab)]
        · simp [hja, hjb, betaVec, coeff_betaForm_of_val_true P j (missPair_val_of_ne (ne_of_lt hab) hja hjb)]
    have hsgn_val : sgn 1 = -1 ∧ sgn 2 = 1 ∧ sgn 3 = -1 ∧ sgn 4 = 1 ∧ sgn 5 = -1 ∧ sgn 6 = 1 ∧ sgn 7 = -1 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [sgn, show ¬ Even 1 by decide, show Even 2 by decide, show ¬ Even 3 by decide,
          show Even 4 by decide, show ¬ Even 5 by decide, show Even 6 by decide, show ¬ Even 7 by decide]
    fin_cases j
    · have e1 := heval 0 1 2 (by decide) (by decide)
      have e2 := heval 0 1 3 (by decide) (by decide)
      have e3 := heval 0 1 4 (by decide) (by decide)
      rw [hval 0 1 (by decide), hval 1 2 (by decide), hval 0 2 (by decide)] at e1
      rw [hval 0 1 (by decide), hval 1 3 (by decide), hval 0 3 (by decide)] at e2
      rw [hval 0 1 (by decide), hval 1 4 (by decide), hval 0 4 (by decide)] at e3
      simp [dIdx, hsgn_val] at e1 e2 e3
      exact ⟨by linear_combination -e1, by linear_combination e2, by linear_combination -e3⟩
    · have e1 := heval 0 1 2 (by decide) (by decide)
      have e2 := heval 0 1 3 (by decide) (by decide)
      have e3 := heval 0 1 4 (by decide) (by decide)
      rw [hval 0 1 (by decide), hval 1 2 (by decide), hval 0 2 (by decide)] at e1
      rw [hval 0 1 (by decide), hval 1 3 (by decide), hval 0 3 (by decide)] at e2
      rw [hval 0 1 (by decide), hval 1 4 (by decide), hval 0 4 (by decide)] at e3
      simp [dIdx, hsgn_val] at e1 e2 e3
      exact ⟨by linear_combination -e1, by linear_combination e2, by linear_combination -e3⟩
    · have e1 := heval 0 1 2 (by decide) (by decide)
      have e2 := heval 0 2 3 (by decide) (by decide)
      have e3 := heval 0 2 4 (by decide) (by decide)
      rw [hval 0 1 (by decide), hval 1 2 (by decide), hval 0 2 (by decide)] at e1
      rw [hval 0 2 (by decide), hval 2 3 (by decide), hval 0 3 (by decide)] at e2
      rw [hval 0 2 (by decide), hval 2 4 (by decide), hval 0 4 (by decide)] at e3
      simp [dIdx, hsgn_val] at e1 e2 e3
      exact ⟨by linear_combination -e1, by linear_combination -e2, by linear_combination e3⟩
    · have e1 := heval 0 1 3 (by decide) (by decide)
      have e2 := heval 0 2 3 (by decide) (by decide)
      have e3 := heval 0 3 4 (by decide) (by decide)
      rw [hval 0 1 (by decide), hval 1 3 (by decide), hval 0 3 (by decide)] at e1
      rw [hval 0 2 (by decide), hval 2 3 (by decide), hval 0 3 (by decide)] at e2
      rw [hval 0 3 (by decide), hval 3 4 (by decide), hval 0 4 (by decide)] at e3
      simp [dIdx, hsgn_val] at e1 e2 e3
      exact ⟨by linear_combination e1, by linear_combination -e2, by linear_combination -e3⟩
    · have e1 := heval 0 1 4 (by decide) (by decide)
      have e2 := heval 0 2 4 (by decide) (by decide)
      have e3 := heval 0 3 4 (by decide) (by decide)
      rw [hval 0 1 (by decide), hval 1 4 (by decide), hval 0 4 (by decide)] at e1
      rw [hval 0 2 (by decide), hval 2 4 (by decide), hval 0 4 (by decide)] at e2
      rw [hval 0 3 (by decide), hval 3 4 (by decide), hval 0 4 (by decide)] at e3
      simp [dIdx, hsgn_val] at e1 e2 e3
      exact ⟨by linear_combination -e1, by linear_combination e2, by linear_combination -e3⟩
  -- Deduce `d` is proportional to `rE`!
  have hd_prop : d 1 = -d 0 ∧ d 2 = d 0 ∧ d 3 = -d 0 := by
    by_cases hex0 : ∃ j : Fin 5, Φ ⟨betaVec P j, hbeta_mem j (Finset.mem_univ j)⟩ = 0
    · obtain ⟨j, hj0⟩ := hex0; exact hΦ_zero_imp j hj0
    · push Not at hex0
      -- Every `Φ (betaVec P j)` is nonzero in the ≤1-dim `range Φ`, so all are scalar multiples of each other!
      -- For any triple `(p, q, s)` with `p < q < s`, pick `j ∉ {p, q, s}`: its `(p,q,s)` coord is 0, hence `Φ (betaVec P 0) (p,q,s) = 0`!
      have hΦ0 : Φ ⟨betaVec P 0, hbeta_mem 0 (Finset.mem_univ 0)⟩ = 0 := by
        funext ⟨p, q, s⟩
        by_cases hlt : p < q ∧ q < s
        · obtain ⟨j, hjp, hjq, hjs⟩ : ∃ j : Fin 5, j ≠ p ∧ j ≠ q ∧ j ≠ s := by
            have hcard : ({p, q, s} : Finset (Fin 5)).card ≤ 3 :=
              (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
            have hne : ({p, q, s} : Finset (Fin 5)) ≠ Finset.univ := fun h ↦ by
              rw [h, Finset.card_univ, Fintype.card_fin] at hcard; omega
            obtain ⟨j, hj⟩ : ∃ j : Fin 5, j ∉ ({p, q, s} : Finset (Fin 5)) := by
              by_contra hall; push Not at hall
              exact hne (Finset.eq_univ_iff_forall.mpr hall)
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
            exact ⟨j, hj.1, hj.2.1, hj.2.2⟩
          -- Since `finrank (range Φ) ≤ 1` and `Φ (betaVec P j) ≠ 0`, `Φ (betaVec P 0) = c • Φ (betaVec P j)`!
          let v0 : LinearMap.range Φ := ⟨Φ ⟨betaVec P 0, hbeta_mem 0 (Finset.mem_univ 0)⟩, ⟨_, rfl⟩⟩
          let vj : LinearMap.range Φ := ⟨Φ ⟨betaVec P j, hbeta_mem j (Finset.mem_univ j)⟩, ⟨_, rfl⟩⟩
          have hdep : ¬ LinearIndependent E ![v0, vj] := fun hind ↦ by
            have := hind.fintype_card_le_finrank
            simp at this; omega
          have hdep' : ¬ ∀ g : Fin 2 → E, (∑ m, g m • (![v0, vj] : Fin 2 → LinearMap.range Φ) m = 0) → ∀ m, g m = 0 :=
            fun hall ↦ hdep (Fintype.linearIndependent_iff.mpr hall)
          push Not at hdep'
          obtain ⟨g, hgsum, k, hgk⟩ := hdep'
          simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hgsum
          have hg0 : g 0 ≠ 0 := by
            intro h0
            rw [h0, zero_smul, zero_add] at hgsum
            have hg1 : g 1 = 0 := (smul_eq_zero.mp hgsum).resolve_right (fun hvj ↦ hex0 j (congrArg Subtype.val hvj))
            fin_cases k
            · exact hgk h0
            · exact hgk hg1
          have hrel : v0.1 = (-(g 1 / g 0)) • vj.1 := by
            have h1 := congrArg Subtype.val hgsum
            simp only [Submodule.coe_add, Submodule.coe_smul, ZeroMemClass.coe_zero] at h1
            funext x
            have h2 := congrFun h1 x
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2 ⊢
            have h3 : g 0 * (v0.1 x - -(g 1 / g 0) * vj.1 x) = 0 := by
              rw [mul_sub, neg_mul, mul_neg, sub_neg_eq_add, ← mul_assoc, mul_div_cancel₀ _ hg0]
              linear_combination h2
            exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hg0)
          have hvj_zero : vj.1 (p, q, s) = 0 := by
            simp only [vj, Φ, triFn, hlt, LinearMap.coe_mk, AddHom.coe_mk]
            change sgn (p.1 + q.1) * (betaForm P j).coeff (Finsupp.single (missPair p q (ne_of_lt hlt.1)) 1) +
              sgn (q.1 + s.1) * (betaForm P j).coeff (Finsupp.single (missPair q s (ne_of_lt hlt.2)) 1) -
              sgn (p.1 + s.1) * (betaForm P j).coeff (Finsupp.single (missPair p s (ne_of_lt (lt_trans hlt.1 hlt.2))) 1) = 0
            rw [coeff_betaForm_of_val_true P j (missPair_val_of_ne _ hjp hjq),
              coeff_betaForm_of_val_true P j (missPair_val_of_ne _ hjq hjs),
              coeff_betaForm_of_val_true P j (missPair_val_of_ne _ hjp hjs)]
            ring
          change v0.1 (p, q, s) = 0
          rw [hrel, Pi.smul_apply, hvj_zero, smul_zero]
        · simp [Φ, triFn, hlt]
      exact absurd hΦ0 (hex0 0)
  exact hd_prop

/-- Alternating-`rE` case of Li's rank condition on `J = Finset.univ`. -/
private theorem li_rank_univ_alternating {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hA : layerA P = 0) (hB : layerB P = 0)
    (hr : ∀ n : Fin 4, rCoeff P n ≠ 0)
    (hnonprop : ¬ ∃ lam : LayerFrac K, ∀ v ∈ Finset.univ.erase top4V,
      gCoeff P v = lam * kToE (hCoeff P v))
    (halt : kToE (rCoeff P 1) = -kToE (rCoeff P 0) ∧
      kToE (rCoeff P 2) = kToE (rCoeff P 0) ∧ kToE (rCoeff P 3) = -kToE (rCoeff P 0))
    (hle5 : Module.finrank (LayerFrac K)
      ((⨆ i ∈ (Finset.univ : Finset (Fin 5)), Submodule.span (LayerFrac K)
        ({aVec P i, betaVec P i} : Set (InitialVertex 4 → LayerFrac K))) :
          Submodule (LayerFrac K) (InitialVertex 4 → LayerFrac K)) ≤ 5) :
    False := by
  classical
  let E := LayerFrac K
  let rE : Fin 4 → E := fun n ↦ kToE (rCoeff P n)
  change rE 1 = -rE 0 ∧ rE 2 = rE 0 ∧ rE 3 = -rE 0 at halt
  have hrE : ∀ n : Fin 4, rE n ≠ 0 := fun n ↦ mt (kToE_eq_zero_iff _).mp (hr n)
  have hrE_sum : ∑ n : Fin 4, rE n = 0 := by
    simp only [rE, ← map_sum, sum_rCoeff_eq_zero_of_layerA_zero hQ hA, map_zero]
  let UJ : Submodule E (InitialVertex 4 → E) :=
    ⨆ i ∈ (Finset.univ : Finset (Fin 5)), Submodule.span E ({aVec P i, betaVec P i} : Set (InitialVertex 4 → E))
  change Module.finrank E UJ ≤ 5 at hle5
  have ha_mem : ∀ i ∈ (Finset.univ : Finset (Fin 5)), aVec P i ∈ UJ := fun i hi ↦
    Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
      (Submodule.subset_span (Set.mem_insert _ _)))
  have hbeta_mem : ∀ i ∈ (Finset.univ : Finset (Fin 5)), betaVec P i ∈ UJ := fun i hi ↦
    Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
      (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  let ρ := rE 0
  have hρ : ρ ≠ 0 := hrE 0
  let d : Fin 4 → E := fun n ↦ gCoeff P (lagW3 n)
  have hd_prop : d 1 = -d 0 ∧ d 2 = d 0 ∧ d 3 = -d 0 :=
    li_rank_univ_alt_d_prop hQ hA hr halt hle5
  -- Now `lam := d 0 / ρ` satisfies `∀ n, d n = lam * rE n`!
  let lam : E := d 0 / ρ
  have hd_eq : ∀ n : Fin 4, d n = lam * rE n := by
    intro n
    fin_cases n
    · change d 0 = lam * rE 0; simp [lam, ρ, div_mul_cancel₀ _ hρ]
    · change d 1 = lam * rE 1; rw [hd_prop.1, halt.1]; dsimp only [lam, ρ]; rw [mul_neg, div_mul_cancel₀ _ hρ]
    · change d 2 = lam * rE 2; rw [hd_prop.2.1, halt.2.1]; simp only [lam, ρ, div_mul_cancel₀ _ hρ]
    · change d 3 = lam * rE 3; rw [hd_prop.2.2, halt.2.2]; dsimp only [lam, ρ]; rw [mul_neg, div_mul_cancel₀ _ hρ]
  -- Set `Gamma i := betaVec P i - lam • aVec P i ∈ UJ`; every `Gamma i` lies in `ker π_high`!
  let Triple := {w : InitialVertex 4 // Cube.weight w.1 = 3}
  let πHigh : UJ →ₗ[E] (Triple → E) :=
    { toFun := fun v w ↦ v.1 w.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  -- `πHigh (aVec P 0..3)` are linearly independent, so `4 ≤ finrank (range πHigh)`, hence `finrank (ker πHigh) ≤ 1`!
  have hrange_ge4 : 4 ≤ Module.finrank E (LinearMap.range πHigh) := by
    let s4 : Finset (Fin 5) := Finset.univ.erase 4
    let f : s4 → LinearMap.range πHigh := fun i ↦
      ⟨πHigh ⟨aVec P i.1, ha_mem i.1 (Finset.mem_univ _)⟩, ⟨_, rfl⟩⟩
    have hf_ind : LinearIndependent E f := by
      refine LinearIndependent.of_comp (LinearMap.range πHigh).subtype ?_
      refine Fintype.linearIndependent_iff.mpr fun c hc ↦ ?_
      let μ : Fin 5 → E := fun i ↦ if hi : i ∈ s4 then c ⟨i, hi⟩ else 0
      have hker : IsHighKernel rE μ := by
        intro i j hij
        have hne' : i ≠ j := ne_of_lt hij
        have h1 := congrFun hc ⟨missPair i j hne', weight_missPair hne'⟩
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Function.comp_apply,
          Submodule.coe_subtype, f, πHigh, LinearMap.coe_mk, AddHom.coe_mk] at h1
        have h2 : ∑ l : Fin 5, μ l * aVec P l (missPair i j hne') = 0 := by
          rw [← Finset.sum_subset (Finset.subset_univ s4) (fun l _ hl ↦ by simp [μ, hl])]
          rw [← Finset.sum_attach s4 (fun l ↦ μ l * aVec P l (missPair i j hne'))]
          simpa [μ] using h1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h2
        have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hne', Finset.mem_univ j⟩
        rw [← Finset.add_sum_erase _ _ hj_mem] at h2
        have hrest : ∑ l ∈ (Finset.univ.erase i).erase j, μ l * aVec P l (missPair i j hne') = 0 :=
          Finset.sum_eq_zero fun l hl ↦ by
            have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
            have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
            rw [aVec, coeff_aForm_of_val_true P l (missPair_val_of_ne hne' hli hlj), mul_zero]
        rw [hrest, add_zero, aVec, aVec, coeff_aForm_missPair P hne',
          missPair_symm hne', coeff_aForm_missPair P (Ne.symm hne')] at h2
        exact h2
      have hμ0 : μ = 0 := by
        by_contra hne
        have hμ4 : μ 4 = 0 := by simp [μ, s4]
        rcases highKernel_cases ⟨0, hrE 0⟩ hrE_sum hker hne with
          ⟨_, α, _, hα, _, hμEq⟩ | ⟨_, _, _, _, hrEq, _⟩ | ⟨_, _, _, _, hrEq, _⟩ | ⟨_, _, _, _, hrEq, _⟩
        · exact hα (by simpa [hμEq] using hμ4)
        · exact hrE 2 (by simpa using congrFun hrEq 2)
        · exact hrE 0 (by simpa using congrFun hrEq 0)
        · exact hrE 0 (by simpa using congrFun hrEq 0)
      intro i
      have := congrFun hμ0 i.1
      simpa [μ, i.2] using this
    have hle := hf_ind.fintype_card_le_finrank
    have hcard : Fintype.card s4 = 4 := by rw [Fintype.card_coe]; simp [s4]
    omega
  have hker_le1 : Module.finrank E (LinearMap.ker πHigh) ≤ 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker πHigh
    omega
  let Gamma : Fin 5 → UJ := fun i ↦
    ⟨betaVec P i - lam • aVec P i,
      Submodule.sub_mem _ (hbeta_mem i (Finset.mem_univ i))
        (Submodule.smul_mem _ lam (ha_mem i (Finset.mem_univ i)))⟩
  have hGamma_ker : ∀ i : Fin 5, Gamma i ∈ LinearMap.ker πHigh := by
    intro i
    rw [LinearMap.mem_ker]
    funext ⟨w, hw3⟩
    simp only [πHigh, LinearMap.coe_mk, AddHom.coe_mk, Gamma, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Pi.zero_apply]
    obtain ⟨a, b, hab, _, hw_eq⟩ := exists_missPair_of_weight_three w hw3
    change betaVec P i w - lam * aVec P i w = 0
    rw [hw_eq]
    by_cases hia : i = a
    · subst hia
      rw [betaVec, aVec, coeff_betaForm_missPair P hab, coeff_aForm_missPair P hab]
      exact sub_eq_zero.mpr (hd_eq (dIdx i b))
    · by_cases hib : i = b
      · subst hib
        rw [missPair_symm hab, betaVec, aVec,
          coeff_betaForm_missPair P (Ne.symm hab), coeff_aForm_missPair P (Ne.symm hab)]
        exact sub_eq_zero.mpr (hd_eq (dIdx i a))
      · have ht : (missPair a b hab).1 i = true := missPair_val_of_ne hab hia hib
        rw [betaVec, aVec, coeff_betaForm_of_val_true P i ht, coeff_aForm_of_val_true P i ht,
          mul_zero, sub_self]
  -- By `hnonprop`, pick `v ≠ top4V` with `gCoeff P v ≠ lam * kToE (hCoeff P v)`; necessarily `1 ≤ weight v ≤ 2`!
  obtain ⟨v₀, hv₀mem, hv₀ne⟩ : ∃ v ∈ Finset.univ.erase top4V, gCoeff P v ≠ lam * kToE (hCoeff P v) := by
    by_contra hall; push Not at hall; exact hnonprop ⟨lam, hall⟩
  have hv₀_not_top : v₀ ≠ top4V := (Finset.mem_erase.mp hv₀mem).1
  have hv₀_not_bot : v₀ ≠ bot4V := by
    intro hbot; subst hbot
    apply hv₀ne
    rw [gCoeff, gPoly_bot4V_eq_zero_of_layerB_zero hQ hB, map_zero,
      hCoeff_bot4V_eq_zero_of_layerA_zero hQ hA, map_zero, mul_zero]
  have hv₀_pos : 1 ≤ Cube.weight v₀ := by
    by_contra hlt; have hw0 : Cube.weight v₀ = 0 := by omega
    exact hv₀_not_bot ((weight_eq_zero_iff v₀).mp hw0)
  have hGamma_ne : ∀ i : Fin 5, Gamma i ≠ 0 := by
    intro i h0
    have h1 := congrFun (congrArg Subtype.val h0) (lowerInit i v₀ hv₀_not_top)
    simp only [Gamma, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero,
      Pi.zero_apply, betaVec, aVec, coeff_betaForm_lowerInit P i hv₀_not_top,
      coeff_aForm_lowerInit P i hv₀_not_top] at h1
    exact hv₀ne (sub_eq_zero.mp h1)
  -- Let `w₀ = lowerInit 0 v₀`: since `weight w₀ ≥ 1`, pick `i : Fin 5` with `w₀.1 i = true`!
  let w₀ : InitialVertex 4 := lowerInit 0 v₀ hv₀_not_top
  have hw₀_pos : 0 < Cube.weight w₀.1 := by rw [weight_lowerInit]; omega
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin 5, w₀.1 i = true := by
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hw₀_pos
    exact ⟨i, (Finset.mem_filter.mp hi).2⟩
  -- `Gamma 0` and `Gamma i₀` are linearly independent in `ker πHigh`, contradicting `hker_le1`!
  let g0 : LinearMap.ker πHigh := ⟨Gamma 0, hGamma_ker 0⟩
  let gi : LinearMap.ker πHigh := ⟨Gamma i₀, hGamma_ker i₀⟩
  have hgi_w0 : (Gamma i₀).1 w₀ = 0 := by
    simp only [Gamma, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, betaVec, aVec,
      coeff_betaForm_of_val_true P i₀ hi₀, coeff_aForm_of_val_true P i₀ hi₀, mul_zero, sub_self]
  have hg0_w0 : (Gamma 0).1 w₀ ≠ 0 := by
    intro h0
    simp only [Gamma, w₀, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, betaVec, aVec,
      coeff_betaForm_lowerInit P 0 hv₀_not_top, coeff_aForm_lowerInit P 0 hv₀_not_top] at h0
    exact hv₀ne (sub_eq_zero.mp h0)
  have hind_amb : LinearIndependent E ![(Gamma 0).1, (Gamma i₀).1] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hw := congrFun hc w₀
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hgi_w0, mul_zero, add_zero] at hw
    have hc0 : c 0 = 0 := (mul_eq_zero.mp hw).resolve_right hg0_w0
    have hc1 : c 1 = 0 := by
      rw [Fin.sum_univ_two, hc0, zero_smul, zero_add] at hc
      by_contra h1
      exact hGamma_ne i₀ (Subtype.ext (by
        ext w
        have hw' := congrFun hc w
        simp only [Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul,
          Pi.zero_apply] at hw'
        exact (mul_eq_zero.mp hw').resolve_left h1))
    fin_cases i
    · exact hc0
    · exact hc1
  have hind_ker : LinearIndependent E ![g0, gi] :=
    LinearIndependent.of_comp (UJ.subtype.comp (LinearMap.ker πHigh).subtype) (by
      convert hind_amb using 1; ext i w; fin_cases i <;> rfl)
  have hcard := hind_ker.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hcard
  omega

/-- **Li's rank condition (`§2.3`)**: if `layerPoly P = 0`, `∀ n, rCoeff P n ≠ 0`, and `gCoeff P`
is not proportional to `hCoeff P` over `LayerFrac K`, then for every nonempty `J ⊆ Fin 5`,
`|J| + 1 ≤ finrank (⨆ i ∈ J, span {aVec P i, betaVec P i})`. -/
theorem li_rank_condition_of_nonprop {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hA : layerA P = 0) (hB : layerB P = 0)
    (hr : ∀ n : Fin 4, rCoeff P n ≠ 0)
    (hnonprop : ¬ ∃ lam : LayerFrac K, ∀ v ∈ Finset.univ.erase top4V,
      gCoeff P v = lam * kToE (hCoeff P v)) :
    ∀ J : Finset (Fin 5), J.Nonempty →
      J.card + 1 ≤ Module.finrank (LayerFrac K)
        ((⨆ i ∈ J, Submodule.span (LayerFrac K)
          ({aVec P i, betaVec P i} : Set (InitialVertex 4 → LayerFrac K))) :
            Submodule (LayerFrac K) (InitialVertex 4 → LayerFrac K)) := by
  classical
  let E := LayerFrac K
  set rE : Fin 4 → E := fun n ↦ kToE (rCoeff P n)
  have hrE : ∀ n : Fin 4, rE n ≠ 0 := fun n ↦ mt (kToE_eq_zero_iff _).mp (hr n)
  have hrE_sum : ∑ n : Fin 4, rE n = 0 := by
    simp only [rE, ← map_sum, sum_rCoeff_eq_zero_of_layerA_zero hQ hA, map_zero]
  have hbeta_ne_smul : ∀ (i : Fin 5) (c : E), betaVec P i ≠ c • aVec P i := by
    intro i c heq
    apply hnonprop
    refine ⟨c, fun v hv ↦ ?_⟩
    have hvne : v ≠ top4V := (Finset.mem_erase.mp hv).1
    have h1 := congrFun heq (lowerInit i v hvne)
    simp only [Pi.smul_apply, smul_eq_mul, betaVec, aVec,
      coeff_betaForm_lowerInit P i hvne, coeff_aForm_lowerInit P i hvne] at h1
    exact h1
  -- Helper: evaluating `betaVec P 0 = ∑ j : Fin 5, c j • aVec P j` on edges `(p, q)` with `1 ≤ p < q ≤ 4`
  have hbeta0_edges : ∀ c : Fin 5 → E,
      betaVec P 0 = ∑ j : Fin 5, c j • aVec P j →
      c 2 = -c 1 ∧ c 3 = c 1 ∧ c 4 = -c 1 ∧
      c 1 * (rE 2 + rE 1) = 0 ∧ c 1 * (rE 3 - rE 1) = 0 := by
    intro c hce
    have hedge : ∀ p q : Fin 5, p ≠ 0 → q ≠ 0 → p ≠ q →
        c p * rE (dIdx p q) + c q * rE (dIdx q p) = 0 := by
      intro p q hp0 hq0 hpq
      have h1 := congrFun hce (missPair p q hpq)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
      have h0t : (missPair p q hpq).1 0 = true := missPair_val_of_ne hpq (Ne.symm hp0) (Ne.symm hq0)
      rw [betaVec, coeff_betaForm_of_val_true P 0 h0t] at h1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p)] at h1
      have hq_mem : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨Ne.symm hpq, Finset.mem_univ q⟩
      rw [← Finset.add_sum_erase _ _ hq_mem] at h1
      have hrest : ∑ l ∈ (Finset.univ.erase p).erase q, c l * aVec P l (missPair p q hpq) = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by
          have hlq : l ≠ q := (Finset.mem_erase.mp hl).1
          have hlp : l ≠ p := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
          rw [aVec, coeff_aForm_of_val_true P l (missPair_val_of_ne hpq hlp hlq), mul_zero]
      rw [hrest, add_zero, aVec, aVec, coeff_aForm_missPair P hpq,
        missPair_symm hpq, coeff_aForm_missPair P (Ne.symm hpq)] at h1
      exact h1.symm
    have h12 := hedge 1 2 (by decide) (by decide) (by decide)
    have h23 := hedge 2 3 (by decide) (by decide) (by decide)
    have h34 := hedge 3 4 (by decide) (by decide) (by decide)
    have h13 := hedge 1 3 (by decide) (by decide) (by decide)
    have h14 := hedge 1 4 (by decide) (by decide) (by decide)
    have hc2 : c 2 = -c 1 := by
      have : (c 1 + c 2) * rE 1 = 0 := by
        have h12' : c 1 * rE 1 + c 2 * rE 1 = 0 := by simpa [dIdx] using h12
        linear_combination h12'
      linear_combination (mul_eq_zero.mp this).resolve_right (hrE 1)
    have hc3 : c 3 = c 1 := by
      have : (c 2 + c 3) * rE 2 = 0 := by
        have h23' : c 2 * rE 2 + c 3 * rE 2 = 0 := by simpa [dIdx] using h23
        linear_combination h23'
      have h23'' := (mul_eq_zero.mp this).resolve_right (hrE 2)
      linear_combination h23'' - hc2
    have hc4 : c 4 = -c 1 := by
      have : (c 3 + c 4) * rE 3 = 0 := by
        have h34' : c 3 * rE 3 + c 4 * rE 3 = 0 := by simpa [dIdx] using h34
        linear_combination h34'
      have h34'' := (mul_eq_zero.mp this).resolve_right (hrE 3)
      linear_combination h34'' - hc3
    refine ⟨hc2, hc3, hc4, ?_, ?_⟩
    · have h13' : c 1 * rE 2 + c 3 * rE 1 = 0 := by simpa [dIdx] using h13
      rw [hc3] at h13'; linear_combination h13'
    · have h14' : c 1 * rE 3 + c 4 * rE 1 = 0 := by simpa [dIdx] using h14
      rw [hc4] at h14'; linear_combination h14'
  intro J hJne
  let UJ : Submodule E (InitialVertex 4 → E) :=
    ⨆ i ∈ J, Submodule.span E ({aVec P i, betaVec P i} : Set (InitialVertex 4 → E))
  have ha_mem : ∀ i ∈ J, aVec P i ∈ UJ := fun i hi ↦
    Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
      (Submodule.subset_span (Set.mem_insert _ _)))
  have hbeta_mem : ∀ i ∈ J, betaVec P i ∈ UJ := fun i hi ↦
    Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi
      (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  by_cases hJfull : J = Finset.univ
  · -- Full set `J = Finset.univ` (`J.card = 5`): need `6 ≤ finrank UJ`
    subst hJfull
    change 6 ≤ Module.finrank E UJ
    by_contra hlt
    have hle5 : Module.finrank E UJ ≤ 5 := by omega
    by_cases halt : rE 1 = -rE 0 ∧ rE 2 = rE 0 ∧ rE 3 = -rE 0
    · exact li_rank_univ_alternating hQ hA hB hr hnonprop halt hle5
    · -- Non-alternating `rE`: all 5 `aVec P i` are linearly independent!
      have ha_ind5 : LinearIndependent E (aVec P) := by
        rw [Fintype.linearIndependent_iff]
        intro lam hsum
        by_contra hne
        have hlam_ne : lam ≠ 0 := by
          intro h0; apply hne; intro i; rw [h0]; rfl
        have hker : IsHighKernel rE lam := by
          intro i j hij
          have hne' : i ≠ j := ne_of_lt hij
          have h1 := congrFun hsum (missPair i j hne')
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h1
          have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hne', Finset.mem_univ j⟩
          rw [← Finset.add_sum_erase _ _ hj_mem] at h1
          have hrest : ∑ l ∈ (Finset.univ.erase i).erase j, lam l * aVec P l (missPair i j hne') = 0 :=
            Finset.sum_eq_zero fun l hl ↦ by
              have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
              have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
              rw [aVec, coeff_aForm_of_val_true P l (missPair_val_of_ne hne' hli hlj), mul_zero]
          rw [hrest, add_zero, aVec, aVec, coeff_aForm_missPair P hne',
            missPair_symm hne', coeff_aForm_missPair P (Ne.symm hne')] at h1
          exact h1
        rcases highKernel_cases ⟨0, hrE 0⟩ hrE_sum hker hlam_ne with
          ⟨ρ, _, _, _, hrEq, _⟩ | ⟨_, _, _, _, hrEq, _⟩ | ⟨_, _, _, _, hrEq, _⟩ | ⟨_, _, _, _, hrEq, _⟩
        · rw [hrEq] at halt; exact halt ⟨by simp, by simp, by simp⟩
        · exact hrE 2 (by simpa using congrFun hrEq 2)
        · exact hrE 0 (by simpa using congrFun hrEq 0)
        · exact hrE 0 (by simpa using congrFun hrEq 0)
      -- Since `finrank (span range aVec) = 5` and `finrank UJ ≤ 5`, `betaVec P 0 ∈ span range aVec`!
      have hspan_eq : Submodule.span E (Set.range (aVec P)) = UJ := by
        apply Submodule.eq_of_le_of_finrank_eq
        · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact ha_mem i (Finset.mem_univ i)
        · have hge : Module.finrank E (Submodule.span E (Set.range (aVec P))) ≤ Module.finrank E UJ :=
            Submodule.finrank_mono (show Submodule.span E (Set.range (aVec P)) ≤ UJ by
              rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact ha_mem i (Finset.mem_univ i))
          have h5 : Module.finrank E (Submodule.span E (Set.range (aVec P))) = 5 := by
            rw [finrank_span_eq_card ha_ind5, Fintype.card_fin]
          exact le_antisymm hge (hle5.trans h5.symm.le)
      have hmem0 : betaVec P 0 ∈ Submodule.span E (Set.range (aVec P)) :=
        hspan_eq ▸ hbeta_mem 0 (Finset.mem_univ 0)
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem0
      obtain ⟨c, hc⟩ := hmem0
      obtain ⟨hc2, hc3, hc4, h13, h14⟩ := hbeta0_edges c hc.symm
      have hc1 : c 1 = 0 := by
        by_contra h1ne
        have hr21 : rE 2 = -rE 1 := by
          have := (mul_eq_zero.mp h13).resolve_left h1ne; linear_combination this
        have hr31 : rE 3 = rE 1 := by
          have := (mul_eq_zero.mp h14).resolve_left h1ne; linear_combination this
        have hr01 : rE 0 = -rE 1 := by
          have := hrE_sum; simp only [Fin.sum_univ_four] at this
          linear_combination this - hr21 - hr31
        exact halt ⟨by linear_combination hr01, by linear_combination hr21 - hr01, by linear_combination hr31 + hr01⟩
      have hEq : betaVec P 0 = c 0 • aVec P 0 := by
        rw [← hc, Fin.sum_univ_five, hc1, hc2, hc3, hc4, hc1]
        simp
      exact hbeta_ne_smul 0 (c 0) hEq
  · -- Proper subset `J ≠ Finset.univ`: `{aVec P i : i ∈ J}` is linearly independent!
    have hindJ := aVec_proper_linearIndependent hQ hA hr hJfull
    change J.card + 1 ≤ Module.finrank E UJ
    by_contra hlt
    have hle : Module.finrank E UJ ≤ J.card := by omega
    have hspan_le : Submodule.span E (Set.range (fun i : J ↦ aVec P i.1)) ≤ UJ := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact ha_mem i.1 i.2
    have hspan_eq : Submodule.span E (Set.range (fun i : J ↦ aVec P i.1)) = UJ := by
      apply Submodule.eq_of_le_of_finrank_eq hspan_le
      have hge : Module.finrank E (Submodule.span E (Set.range (fun i : J ↦ aVec P i.1))) ≤ Module.finrank E UJ :=
        Submodule.finrank_mono hspan_le
      have hcard : Module.finrank E (Submodule.span E (Set.range (fun i : J ↦ aVec P i.1))) = J.card := by
        rw [finrank_span_eq_card hindJ, Fintype.card_coe]
      exact le_antisymm hge (hle.trans hcard.symm.le)
    by_cases h0J : (0 : Fin 5) ∈ J
    · have hmem0 : betaVec P 0 ∈ Submodule.span E (Set.range (fun i : J ↦ aVec P i.1)) :=
        hspan_eq ▸ hbeta_mem 0 h0J
      rw [Submodule.mem_span_range_iff_exists_fun] at hmem0
      obtain ⟨c, hc⟩ := hmem0
      let c5 : Fin 5 → E := fun j ↦ if hj : j ∈ J then c ⟨j, hj⟩ else 0
      have hc5 : betaVec P 0 = ∑ j : Fin 5, c5 j • aVec P j := by
        rw [← hc]
        have h1 : ∑ j : Fin 5, c5 j • aVec P j = ∑ j ∈ J, c5 j • aVec P j :=
          (Finset.sum_subset (Finset.subset_univ J) fun j _ hj ↦ by simp [c5, hj]).symm
        rw [h1, ← Finset.sum_attach J (fun j ↦ c5 j • aVec P j)]
        refine Finset.sum_congr rfl fun j _ ↦ by simp [c5, j.2]
      obtain ⟨hc2, hc3, hc4, _, _⟩ := hbeta0_edges c5 hc5
      obtain ⟨m, hm⟩ : ∃ m : Fin 5, m ∉ J := by
        by_contra hall; push Not at hall; exact hJfull (Finset.eq_univ_iff_forall.mpr hall)
      have hm0 : m ≠ 0 := fun h ↦ hm (h ▸ h0J)
      have hcm0 : c5 m = 0 := by simp [c5, hm]
      have hc1 : c5 1 = 0 := by
        fin_cases m
        · exact absurd rfl hm0
        · exact hcm0
        · change c5 2 = 0 at hcm0; linear_combination hc2 - hcm0
        · change c5 3 = 0 at hcm0; linear_combination -hc3 + hcm0
        · change c5 4 = 0 at hcm0; linear_combination hc4 - hcm0
      have hEq : betaVec P 0 = c5 0 • aVec P 0 := by
        rw [hc5, Fin.sum_univ_five, hc1, hc2, hc3, hc4, hc1]; simp
      exact hbeta_ne_smul 0 (c5 0) hEq
    · -- `0 ∉ J`: pick `i ∈ J` and evaluate `betaVec P i = ∑_{j ∈ J} c j • aVec P j` at `missPair 0 j`!
      obtain ⟨i, hi⟩ := hJne
      have hmemi : betaVec P i ∈ Submodule.span E (Set.range (fun j : J ↦ aVec P j.1)) :=
        hspan_eq ▸ hbeta_mem i hi
      rw [Submodule.mem_span_range_iff_exists_fun] at hmemi
      obtain ⟨c, hc⟩ := hmemi
      have hcj0 : ∀ j : J, j.1 ≠ i → c j = 0 := by
        intro j hji
        have hj0 : j.1 ≠ 0 := fun h ↦ h0J (h ▸ j.2)
        have hi0 : i ≠ 0 := fun h ↦ h0J (h ▸ hi)
        have h1 := congrFun hc (missPair 0 j.1 (Ne.symm hj0))
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
        rw [betaVec, coeff_betaForm_of_val_true P i (missPair_val_of_ne (Ne.symm hj0) hi0 (Ne.symm hji))] at h1
        rw [Finset.sum_eq_single j] at h1
        · rw [aVec, missPair_symm (Ne.symm hj0), coeff_aForm_missPair P hj0] at h1
          have hd : dIdx j.1 0 = 0 := by
            rcases j with ⟨jv, hjv⟩; fin_cases jv <;> first | exact absurd rfl hj0 | rfl
          rw [hd] at h1
          exact (mul_eq_zero.mp h1).resolve_right (hrE 0)
        · intro l _ hlj
          have hl0 : l.1 ≠ 0 := fun h ↦ h0J (h ▸ l.2)
          have hlj' : l.1 ≠ j.1 := fun h ↦ hlj (Subtype.ext h)
          rw [aVec, coeff_aForm_of_val_true P l.1 (missPair_val_of_ne (Ne.symm hj0) hl0 hlj'), mul_zero]
        · intro h; exact absurd (Finset.mem_univ j) h
      have hEq : betaVec P i = c ⟨i, hi⟩ • aVec P i := by
        rw [← hc, Finset.sum_eq_single ⟨i, hi⟩]
        · intro j _ hji; rw [hcj0 j (fun h ↦ hji (Subtype.ext h)), zero_smul]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact hbeta_ne_smul i (c ⟨i, hi⟩) hEq

end RankCondition

section FullTripleReduction

variable {K : Type*} [Field K] [CharZero K]

/-- Weight-≤2 initial vertices and weight-3 initial vertices. -/
abbrev LowInit := {w : InitialVertex 4 // Cube.weight w.1 ≤ 2}
abbrev TripleInit := {w : InitialVertex 4 // Cube.weight w.1 = 3}

/-- The coefficient field `F_low = E(e_M : |M| ≤ 2)` over the low initial deviations. -/
abbrev LowFrac (K : Type*) [Field K] := FractionRing (MvPolynomial LowInit (LayerFrac K))

/-- Polynomial ring `R_w = F_low[e_M : |M| = 3]` in the 10 triple deviations. -/
abbrev TriplePoly (K : Type*) [Field K] := MvPolynomial TripleInit (LowFrac K)

/-- Canonical ring embedding `DevPoly K →+* TriplePoly K` splitting low and triple variables. -/
noncomputable def splitHom : DevPoly K →+* TriplePoly K :=
  MvPolynomial.eval₂Hom
    (MvPolynomial.C.comp ((algebraMap (MvPolynomial LowInit (LayerFrac K)) (LowFrac K)).comp MvPolynomial.C))
    (fun w : InitialVertex 4 ↦
      if hw : Cube.weight w.1 = 3 then MvPolynomial.X ⟨w, hw⟩
      else MvPolynomial.C (algebraMap (MvPolynomial LowInit (LayerFrac K)) (LowFrac K)
        (MvPolynomial.X ⟨w, by have := w.2; omega⟩)))

omit [CharZero K] in
@[simp] theorem splitHom_C [CharZero K] (e : LayerFrac K) :
    splitHom (MvPolynomial.C e) =
      MvPolynomial.C (algebraMap (MvPolynomial LowInit (LayerFrac K)) (LowFrac K) (MvPolynomial.C e)) := by
  simp [splitHom]

omit [CharZero K] in
theorem splitHom_X_triple [CharZero K] (w : InitialVertex 4) (hw : Cube.weight w.1 = 3) :
    splitHom (MvPolynomial.X w : DevPoly K) = MvPolynomial.X ⟨w, hw⟩ := by
  simp [splitHom, hw]

omit [CharZero K] in
theorem splitHom_X_low [CharZero K] (w : InitialVertex 4) (hw : Cube.weight w.1 ≤ 2) :
    splitHom (MvPolynomial.X w : DevPoly K) =
      MvPolynomial.C (algebraMap (MvPolynomial LowInit (LayerFrac K)) (LowFrac K)
        (MvPolynomial.X ⟨w, hw⟩)) := by
  have hne : Cube.weight w.1 ≠ 3 := by omega
  simp [splitHom, hne]

omit [CharZero K] in
/-- Auxiliary polynomial-level split `DevPoly K →+* MvPolynomial TripleInit (MvPolynomial LowInit (LayerFrac K))`
(injective, used to prove `splitHom` is injective). -/
private theorem splitHom_injective [CharZero K] : Function.Injective (splitHom (K := K)) := by
  let e : InitialVertex 4 ≃ TripleInit ⊕ LowInit :=
    { toFun := fun w ↦ if hw : Cube.weight w.1 = 3 then Sum.inl ⟨w, hw⟩
        else Sum.inr ⟨w, by have := w.2; omega⟩
      invFun := fun s ↦ s.elim Subtype.val Subtype.val
      left_inv := fun w ↦ by dsimp; split_ifs <;> rfl
      right_inv := fun s ↦ by
        rcases s with ⟨w, hw⟩ | ⟨w, hw⟩
        · simp [hw]
        · have hne : Cube.weight w.1 ≠ 3 := by omega
          simp [hne] }
  let φ1 : DevPoly K ≃+* MvPolynomial TripleInit (MvPolynomial LowInit (LayerFrac K)) :=
    (MvPolynomial.renameEquiv (LayerFrac K) e).toRingEquiv.trans
      (MvPolynomial.sumRingEquiv (LayerFrac K) TripleInit LowInit)
  let φ2 : MvPolynomial TripleInit (MvPolynomial LowInit (LayerFrac K)) →+* TriplePoly K :=
    MvPolynomial.map (algebraMap (MvPolynomial LowInit (LayerFrac K)) (LowFrac K))
  have hcomp : splitHom (K := K) = φ2.comp φ1.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [splitHom, φ2, φ1, MvPolynomial.sumRingEquiv_C]
    · intro w
      by_cases hw : Cube.weight w.1 = 3
      · simp [splitHom, φ2, φ1, e, hw, MvPolynomial.sumRingEquiv_X_inl]
      · simp [splitHom, φ2, φ1, e, hw, MvPolynomial.sumRingEquiv_X_inr]
  rw [hcomp]
  have hφ2_inj : Function.Injective φ2 :=
    MvPolynomial.map_injective _ (IsFractionRing.injective _ _)
  exact hφ2_inj.comp φ1.injective

/-- Shifted low-part gradient `dShiftPoly P v = (pderiv v (lowPart P))(t_{|w|+1})` in `K[t₀,t₁,t₂,t₃]`. -/
noncomputable def dShiftPoly (P : MvPolynomial (Vertex 4) K) (v : Vertex 4) : MvPolynomial (Fin 4) K :=
  MvPolynomial.aeval (fun w : Vertex 4 ↦
    if hw : Cube.weight w ≤ 2 then MvPolynomial.X ⟨Cube.weight w + 1, by omega⟩ else 0)
    (pderiv v (lowPart P))

/-- The `ε^1` coefficient of `perturbHom (upperLow P i)` is
`∑_{v ∈ lowVerts} C (algebraMap (dShiftPoly P v)) * X (upperInit i v)`. -/
private theorem coeff_one_perturbHom_upperLow (P : MvPolynomial (Vertex 4) K) (i : Fin 5) :
    (perturbHom (upperLow P i)).coeff 1 =
      ∑ v : Vertex 4,
        if hv : Cube.weight v ≤ 2 then
          MvPolynomial.C (algebraMap (MvPolynomial (Fin 4) K) (LayerFrac K) (dShiftPoly P v)) *
            MvPolynomial.X (upperInit i v hv)
        else 0 := by
  let evU : MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial (InitialVertex 4) K :=
    MvPolynomial.aeval (upperInitVec i)
  let evS : MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial (Fin 4) K :=
    MvPolynomial.aeval (fun v : Vertex 4 ↦
      if hv : Cube.weight v ≤ 2 then MvPolynomial.X ⟨Cube.weight v + 1, by omega⟩ else 0)
  have h0 : ∀ Q : MvPolynomial (Vertex 4) K,
      (perturbHom (evU Q)).coeff 0 =
        MvPolynomial.C (algebraMap (MvPolynomial (Fin 4) K) (LayerFrac K) (evS Q)) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp [evU, evS, kToE]
    | add p q hp hq =>
      rw [map_add, map_add, Polynomial.coeff_add, hp, hq, map_add, map_add, map_add]
    | mul_X p w ih =>
      rw [map_mul, map_mul, Polynomial.mul_coeff_zero, ih, map_mul, map_mul, map_mul]
      refine congrArg (MvPolynomial.C (algebraMap (MvPolynomial (Fin 4) K) (LayerFrac K) (evS p)) * ·) ?_
      simp only [evU, evS, aeval_X, upperInitVec]
      by_cases hw : Cube.weight w ≤ 2
      · simp only [hw, dite_true, perturbHom_X, Polynomial.coeff_add, Polynomial.coeff_C_zero,
          Polynomial.coeff_X_mul_zero, add_zero]
        refine congrArg (MvPolynomial.C ·) ?_
        simp only [tE]; refine congrArg (algebraMap (MvPolynomial (Fin 4) K) (LayerFrac K) ·) ?_
        refine congrArg MvPolynomial.X ?_; ext; exact weight_upperInit i w hw
      · simp [hw]
  have h1 : ∀ Q : MvPolynomial (Vertex 4) K,
      (perturbHom (evU Q)).coeff 1 =
        ∑ v : Vertex 4,
          if hv : Cube.weight v ≤ 2 then
            MvPolynomial.C (algebraMap (MvPolynomial (Fin 4) K) (LayerFrac K) (evS (pderiv v Q))) *
              MvPolynomial.X (upperInit i v hv)
          else 0 := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C c => simp [evU, evS]
    | add p q hp hq =>
      rw [map_add, map_add, Polynomial.coeff_add, hp, hq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> simp [map_add, add_mul]
    | mul_X p w ih =>
      by_cases hw : Cube.weight w ≤ 2
      · have hmul : perturbHom (evU (p * X w)) =
            perturbHom (evU p) *
              (Polynomial.C (MvPolynomial.C (tE ⟨Cube.weight w + 1, by omega⟩)) +
                Polynomial.X * Polynomial.C (MvPolynomial.X (upperInit i w hw) : DevPoly K)) := by
          rw [map_mul, map_mul]
          congr 1
          simp only [evU, aeval_X, upperInitVec, hw, dite_true, perturbHom_X]
          congr 1; congr 1; congr 1; congr 1; ext; exact weight_upperInit i w hw
        rw [hmul, mul_add, Polynomial.coeff_add, mul_comm (perturbHom (evU p)) (Polynomial.C _),
          Polynomial.coeff_C_mul, ih, ← mul_assoc, mul_comm (perturbHom (evU p)) Polynomial.X,
          mul_assoc, Polynomial.coeff_X_mul, mul_comm (perturbHom (evU p)) (Polynomial.C _),
          Polynomial.coeff_C_mul, h0 p]
        have hrhs : (∑ v : Vertex 4,
            if hv : Cube.weight v ≤ 2 then
              MvPolynomial.C (algebraMap (MvPolynomial (Fin 4) K) (LayerFrac K) (evS (pderiv v (p * X w)))) *
                MvPolynomial.X (upperInit i v hv)
            else 0) =
            MvPolynomial.C (tE ⟨Cube.weight w + 1, by omega⟩) *
              (∑ v : Vertex 4,
                if hv : Cube.weight v ≤ 2 then
                  MvPolynomial.C (algebraMap (MvPolynomial (Fin 4) K) (LayerFrac K) (evS (pderiv v p))) *
                    MvPolynomial.X (upperInit i v hv)
                else 0) +
            MvPolynomial.C (algebraMap (MvPolynomial (Fin 4) K) (LayerFrac K) (evS p)) *
              MvPolynomial.X (upperInit i w hw) := by
          rw [Finset.mul_sum]
          have hterm : ∀ v : Vertex 4,
              (if hv : Cube.weight v ≤ 2 then
                MvPolynomial.C (algebraMap (MvPolynomial (Fin 4) K) (LayerFrac K) (evS (pderiv v (p * X w)))) *
                  MvPolynomial.X (upperInit i v hv)
              else (0 : DevPoly K)) =
              MvPolynomial.C (tE ⟨Cube.weight w + 1, by omega⟩) *
                (if hv : Cube.weight v ≤ 2 then
                  MvPolynomial.C (algebraMap (MvPolynomial (Fin 4) K) (LayerFrac K) (evS (pderiv v p))) *
                    MvPolynomial.X (upperInit i v hv)
                else 0) +
              if v = w then
                MvPolynomial.C (algebraMap (MvPolynomial (Fin 4) K) (LayerFrac K) (evS p)) *
                  MvPolynomial.X (upperInit i w hw)
              else 0 := by
            intro v
            split_ifs with hv hvw hvw
            · subst hvw
              rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X]
              simp only [Pi.single_eq_same, mul_one, map_add, map_mul, evS, aeval_X, hw, dite_true, tE]
              ring
            · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X]
              simp only [Pi.single_eq_of_ne (Ne.symm hvw), mul_zero, zero_add, map_mul, evS, aeval_X,
                hw, dite_true, tE]
              ring
            · exact absurd (hvw ▸ hw) hv
            · simp
          rw [Finset.sum_congr rfl (fun v _ ↦ hterm v), Finset.sum_add_distrib, Finset.sum_ite_eq',
            ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ w) h]
        rw [hrhs]; ring
      · have hlhs : perturbHom (evU (p * X w)) = 0 := by
          simp [evU, upperInitVec, hw]
        rw [hlhs, Polynomial.coeff_zero]
        symm
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        split_ifs with hv
        · have hvw : v ≠ w := fun h ↦ hw (h ▸ hv)
          rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X,
            Pi.single_eq_of_ne (Ne.symm hvw), mul_zero, zero_add, map_mul]
          have hXw : evS (X w) = 0 := by simp [evS, hw]
          rw [hXw, zero_mul, map_zero, map_zero, zero_mul]
        · rfl
  exact h1 (lowPart P)

/-- Low-order coefficients of `perturbHom (upperA4 (polyFn P) i)` when `layerPoly P = 0`. -/
private theorem perturbHom_upperA4_layerZero {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    (hA : layerA P = 0) (hB : layerB P = 0) (hL : ∀ j : Fin 5, lowerA4 (polyFn P) j ≠ 0) (i : Fin 5) :
    (∀ m < 4, (perturbHom (upperA4 (polyFn P) i)).coeff m = 0) ∧
    (perturbHom (upperA4 (polyFn P) i)).coeff 4 =
      -∑ j ∈ Finset.univ.erase i,
        MvPolynomial.C (kToE (rCoeff P (dIdx i j))) * betaForm P j *
          ∏ l ∈ (Finset.univ.erase i).erase j, aForm P l ∧
    (perturbHom (upperA4 (polyFn P) i)).coeff 5 =
      uSlopeForm P i * (∏ l ∈ Finset.univ.erase i, aForm P l) -
      ∑ j ∈ Finset.univ.erase i,
        MvPolynomial.C (kToE (rCoeff P (dIdx i j))) *
          (perturbHom (lowerB4 (polyFn P) j)).coeff 2 *
          ∏ l ∈ (Finset.univ.erase i).erase j, aForm P l := by
  have hup := upperA4_eq_quadric hQ hL i
  have hcard4 : (Finset.univ.erase i).card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hφ : perturbHom (upperA4 (polyFn P) i) =
      Polynomial.X ^ 5 * Polynomial.C (uSlopeForm P i * ∏ l ∈ Finset.univ.erase i, aForm P l) -
      ∑ j ∈ Finset.univ.erase i,
        Polynomial.X ^ 3 *
          (Polynomial.C (MvPolynomial.C (kToE (rCoeff P (dIdx i j))) *
            ∏ l ∈ (Finset.univ.erase i).erase j, aForm P l) *
          perturbHom (lowerB4 (polyFn P) j)) := by
    rw [hup, map_sub, map_mul, perturbHom_upperRawSlope P hQ hA i,
      perturbHom_prod_lowerA4 P hQ hA, hcard4, map_sum]
    congr 1
    · rw [map_mul]; ring
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [map_mul, map_mul, perturbHom_C, perturbHom_prod_lowerA4 P hQ hA,
        Finset.card_erase_of_mem hj, hcard4, map_mul]
      ring
  have hB0 : ∀ j : Fin 5, (perturbHom (lowerB4 (polyFn P) j)).coeff 0 = 0 := by
    intro j; rw [coeff_zero_perturbHom_lowerB4 P hQ j, hB, map_zero, map_zero]
  rw [hφ]
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega),
      zero_sub, Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_zero, neg_zero]
    intro j _
    by_cases hm3 : m < 3
    · rw [Polynomial.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega)]
    · have hm_eq : m = 3 := by omega
      subst hm_eq
      rw [Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr (by omega), Nat.sub_self,
        Polynomial.coeff_C_mul, hB0 j, mul_zero]
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega),
      zero_sub, Polynomial.finsetSum_coeff]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr (by omega), show 4 - 3 = 1 by rfl,
      Polynomial.coeff_C_mul, coeff_one_perturbHom_lowerB4 hQ j]
    ring
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr (by omega),
      Nat.sub_self, Polynomial.coeff_C_zero, Polynomial.finsetSum_coeff]
    refine congrArg (uSlopeForm P i * (∏ l ∈ Finset.univ.erase i, aForm P l) - ·) ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr (by omega), show 5 - 3 = 2 by rfl,
      Polynomial.coeff_C_mul]
    exact mul_right_comm _ _ _

/-- Low-order coefficients of `perturbHom (upperB4 (polyFn P) i)` when `layerPoly P = 0`. -/
private theorem perturbHom_upperB4_layerZero {P : MvPolynomial (Vertex 4) K} (hQ : IsQuadric P)
    (hA : layerA P = 0) (hB : layerB P = 0) (hL : ∀ j : Fin 5, lowerA4 (polyFn P) j ≠ 0) (i : Fin 5) :
    (∀ m < 4, (perturbHom (upperB4 (polyFn P) i)).coeff m = 0) ∧
    (perturbHom (upperB4 (polyFn P) i)).coeff 4 =
      -(∑ j ∈ Finset.univ.erase i,
          MvPolynomial.C (Cval P (dIdx i j)) * betaForm P j *
            ∏ l ∈ (Finset.univ.erase i).erase j, aForm P l) +
      ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
        if j < k then
          MvPolynomial.C (kToE (sCoeff P (dIdx i j) (dIdx i k))) * betaForm P j * betaForm P k *
            ∏ l ∈ ((Finset.univ.erase i).erase j).erase k, aForm P l
        else 0 := by
  have hup := upperB4_eq_quadric hQ hL i
  have hcard4 : (Finset.univ.erase i).card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hB0 : ∀ j : Fin 5, (perturbHom (lowerB4 (polyFn P) j)).coeff 0 = 0 := fun j ↦ by
    rw [coeff_zero_perturbHom_lowerB4 P hQ j, hB, map_zero, map_zero]
  have hUL0 : (perturbHom (upperLow P i)).coeff 0 = 0 :=
    coeff_zero_perturbHom_upperLow_eq_zero hQ hB i
  have hφ : perturbHom (upperB4 (polyFn P) i) =
      Polynomial.X ^ 4 * (Polynomial.C (∏ l ∈ Finset.univ.erase i, aForm P l) * perturbHom (upperLow P i)) -
      (∑ j ∈ Finset.univ.erase i,
        Polynomial.X ^ 3 * (Polynomial.C (∏ l ∈ (Finset.univ.erase i).erase j, aForm P l) *
          (perturbHom (upperC P i j) * perturbHom (lowerB4 (polyFn P) j)))) +
      ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
        if j < k then
          Polynomial.X ^ 2 *
            (Polynomial.C (MvPolynomial.C (kToE (sCoeff P (dIdx i j) (dIdx i k))) *
              ∏ l ∈ ((Finset.univ.erase i).erase j).erase k, aForm P l) *
            (perturbHom (lowerB4 (polyFn P) j) * perturbHom (lowerB4 (polyFn P) k)))
        else 0 := by
    rw [hup, map_add, map_sub, map_mul, perturbHom_prod_lowerA4 P hQ hA, hcard4, map_sum, map_sum]
    refine congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) ?_
    · ring
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [map_mul, map_mul, perturbHom_prod_lowerA4 P hQ hA, Finset.card_erase_of_mem hj, hcard4]
      ring
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      split_ifs with hjk
      · rw [map_mul, map_mul, map_mul, perturbHom_C, perturbHom_prod_lowerA4 P hQ hA]
        have hk' : k ∈ (Finset.univ.erase i).erase j := Finset.mem_erase.mpr ⟨ne_of_gt hjk, hk⟩
        rw [Finset.card_erase_of_mem hk', Finset.card_erase_of_mem hj, hcard4, map_mul]
        ring
      · simp
  have hmul_low : ∀ j k : Fin 5, ∀ m < 2,
      (perturbHom (lowerB4 (polyFn P) j) * perturbHom (lowerB4 (polyFn P) k)).coeff m = 0 := by
    intro j k m hm
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero fun xy hxy ↦ ?_
    have hsum := Finset.mem_antidiagonal.mp hxy
    by_cases h1 : xy.1 = 0
    · rw [h1, hB0 j, zero_mul]
    · have h2 : xy.2 = 0 := by omega
      rw [h2, hB0 k, mul_zero]
  have hmul_two : ∀ j k : Fin 5,
      (perturbHom (lowerB4 (polyFn P) j) * perturbHom (lowerB4 (polyFn P) k)).coeff 2 =
        betaForm P j * betaForm P k := by
    intro j k
    rw [show (2 : ℕ) = 1 + 1 from rfl, Polynomial.coeff_mul, Finset.sum_eq_single (1, 1)]
    · rw [coeff_one_perturbHom_lowerB4 hQ j, coeff_one_perturbHom_lowerB4 hQ k]
    · intro xy hxy hne
      have hsum := Finset.mem_antidiagonal.mp hxy
      by_cases h1 : xy.1 = 0
      · rw [h1, hB0 j, zero_mul]
      · have h2 : xy.2 = 0 := by
          by_contra h2; exact hne (Prod.ext (by omega) (by omega))
        rw [h2, hB0 k, mul_zero]
    · intro h; exact absurd ((Finset.mem_antidiagonal (n := 1 + 1) (a := (1, 1))).mpr rfl) h
  rw [hφ]
  refine ⟨?_, ?_⟩
  · intro m hm
    rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul',
      ite_eq_right_iff.mpr (by omega), zero_sub, Polynomial.finsetSum_coeff,
      Finset.sum_eq_zero, neg_zero, zero_add, Polynomial.finsetSum_coeff]
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs
      · by_cases hm2 : m < 2
        · rw [Polynomial.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega)]
        · rw [Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr (by omega),
            Polynomial.coeff_C_mul, hmul_low j k (m - 2) (by omega), mul_zero]
      · simp
    · intro j _
      by_cases hm3 : m < 3
      · rw [Polynomial.coeff_X_pow_mul', ite_eq_right_iff.mpr (by omega)]
      · have hm_eq : m = 3 := by omega
        subst hm_eq
        rw [Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr (by omega), Nat.sub_self,
          Polynomial.coeff_C_mul, Polynomial.mul_coeff_zero, hB0 j, mul_zero, mul_zero]
  · rw [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul',
      ite_eq_left_iff.mpr (by omega), Nat.sub_self, Polynomial.coeff_C_mul, hUL0, mul_zero,
      zero_sub, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr (by omega), show 4 - 3 = 1 by rfl,
        Polynomial.coeff_C_mul, perturbHom_upperC, add_mul, Polynomial.coeff_add,
        Polynomial.coeff_C_mul, coeff_one_perturbHom_lowerB4 hQ j, mul_assoc,
        Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, hB0 j, mul_zero, add_zero]
      ring
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs
      · rw [Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr (by omega), show 4 - 2 = 2 by rfl,
          Polynomial.coeff_C_mul, hmul_two j k]
        ring
      · simp

/-- When `layerPoly P = 0` and `s = 0`, `coeff 5` of `perturbHom (upperB4 (polyFn P) i)`. -/
private theorem coeff_five_perturbHom_upperB4_of_s_zero {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hA : layerA P = 0) (hB : layerB P = 0)
    (hL : ∀ j : Fin 5, lowerA4 (polyFn P) j ≠ 0)
    (hs : ∀ n m : Fin 4, sCoeff P n m = 0) (i : Fin 5) :
    (perturbHom (upperB4 (polyFn P) i)).coeff 5 =
      (perturbHom (upperLow P i)).coeff 1 * (∏ l ∈ Finset.univ.erase i, aForm P l) -
      ∑ j ∈ Finset.univ.erase i,
        (MvPolynomial.C (Cval P (dIdx i j)) * (perturbHom (lowerB4 (polyFn P) j)).coeff 2 +
          cForm P i j * betaForm P j) *
          ∏ l ∈ (Finset.univ.erase i).erase j, aForm P l := by
  have _ := hB
  have hup := upperB4_eq_quadric hQ hL i
  have hcard4 : (Finset.univ.erase i).card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hdouble0 : (∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
      if j < k then
        C (sCoeff P (dIdx i j) (dIdx i k)) * lowerB4 (polyFn P) j * lowerB4 (polyFn P) k *
          ∏ l ∈ ((Finset.univ.erase i).erase j).erase k, lowerA4 (polyFn P) l
      else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ by split_ifs <;> simp [hs]
  rw [hdouble0, add_zero] at hup
  have hφ : perturbHom (upperB4 (polyFn P) i) =
      Polynomial.X ^ 4 * (Polynomial.C (∏ l ∈ Finset.univ.erase i, aForm P l) * perturbHom (upperLow P i)) -
      ∑ j ∈ Finset.univ.erase i,
        Polynomial.X ^ 3 * (Polynomial.C (∏ l ∈ (Finset.univ.erase i).erase j, aForm P l) *
          (perturbHom (upperC P i j) * perturbHom (lowerB4 (polyFn P) j))) := by
    rw [hup, map_sub, map_mul, perturbHom_prod_lowerA4 P hQ hA, hcard4, map_sum]
    refine congrArg₂ (· - ·) ?_ ?_
    · ring
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [map_mul, map_mul, perturbHom_prod_lowerA4 P hQ hA, Finset.card_erase_of_mem hj, hcard4]
      ring
  rw [hφ, Polynomial.coeff_sub, Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr (by omega),
    show 5 - 4 = 1 by rfl, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  refine congrArg₂ (· - ·) ?_ ?_
  · ring
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.coeff_X_pow_mul', ite_eq_left_iff.mpr (by omega), show 5 - 3 = 2 by rfl,
      Polynomial.coeff_C_mul, perturbHom_upperC, add_mul, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, mul_assoc, Polynomial.coeff_X_mul, Polynomial.coeff_C_mul,
      coeff_one_perturbHom_lowerB4 hQ j]
    ring

/-- Steps 1–2 of the full-triple reduction: Li's rank condition + algebraic independence of
`z_i = -β_i / a_i` kills `sCoeff P = 0` and forces proportionality `Cval P n = Lval * rE n`
and `gCoeff P (lagW3 n) = ellMinus * rE n`. -/
private theorem fullTriple_step1_2 {P : MvPolynomial (Vertex 4) K}
    (h : QuadricCandidate P) (hF : layerPoly P = 0) (hr : ∀ n : Fin 4, rCoeff P n ≠ 0)
    (hnonprop : ¬ ∃ lam : LayerFrac K, ∀ v ∈ Finset.univ.erase top4V,
      gCoeff P v = lam * kToE (hCoeff P v)) :
    (∀ a b : Fin 4, sCoeff P a b = 0) ∧
    ∃ Lval ellMinus : LayerFrac K,
      (∀ n : Fin 4, Cval P n = Lval * kToE (rCoeff P n)) ∧
      (∀ n : Fin 4, gCoeff P (lagW3 n) = ellMinus * kToE (rCoeff P n)) := by
  have hQ := h.isQuadric
  obtain ⟨hA, hB⟩ := layerA_and_layerB_eq_zero_of_layerPoly_eq_zero hQ hF
  let E := LayerFrac K
  let rE : Fin 4 → E := fun n ↦ kToE (rCoeff P n)
  let sE : Fin 4 → Fin 4 → E := fun a b ↦ kToE (sCoeff P a b)
  have hrE : ∀ n : Fin 4, rE n ≠ 0 := fun n ↦ mt (kToE_eq_zero_iff _).mp (hr n)
  have hrE_sum : ∑ n : Fin 4, rE n = 0 := by
    simp only [rE, ← map_sum, sum_rCoeff_eq_zero_of_layerA_zero hQ hA, map_zero]
  have ha_ne : ∀ i : Fin 5, aForm P i ≠ 0 := by
    intro i h0
    let j := i.succAbove 0
    have h1 := congrArg (fun p : DevPoly K ↦ p.coeff (Finsupp.single (missPair i j (Ne.symm (Fin.succAbove_ne i 0))) 1)) h0
    rw [coeff_aForm_missPair P (Ne.symm (Fin.succAbove_ne i 0)), dIdx_succAbove,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
    exact hrE 0 h1
  -- Step 1: Li's rank condition + Jacobian theorem → algebraic independence of `z_i = -β_i / a_i`!
  have hli := li_rank_condition_of_nonprop hQ hA hB hr hnonprop
  have hv₀ := exists_jacobian_indep_of_li_rank (by decide : 2 ≤ 5) (aVec P) (betaVec P) hli
  have halg_ind := algIndep_neg_div_of_jacobian (aVec P) (betaVec P)
    (fun i ↦ by rw [← aForm_eq_sum_aVec]; exact ha_ne i) hv₀
  let z : Fin 5 → FractionRing (DevPoly K) := fun i ↦
    -(algebraMap (DevPoly K) (FractionRing (DevPoly K)) (betaForm P i)) /
      algebraMap (DevPoly K) (FractionRing (DevPoly K)) (aForm P i)
  have hz_inj : Function.Injective (MvPolynomial.aeval z :
      MvPolynomial (Fin 5) E →ₐ[E] FractionRing (DevPoly K)) := by
    have hz_eq : z = fun i ↦
        -(algebraMap (DevPoly K) (FractionRing (DevPoly K))
          (∑ x : InitialVertex 4, MvPolynomial.C (betaVec P i x) * MvPolynomial.X x)) /
        algebraMap (DevPoly K) (FractionRing (DevPoly K))
          (∑ x : InitialVertex 4, MvPolynomial.C (aVec P i x) * MvPolynomial.X x) := by
      funext i; rw [← aForm_eq_sum_aVec, ← betaForm_eq_sum_betaVec]
    rw [hz_eq]
    exact halg_ind
  -- Step 2: `coeff 8` of `perturbHom (crossPoly4 i j) = 0` gives `Spoly i * Lpoly j = Spoly j * Lpoly i`,
  -- hence `sCoeff = 0` and `Cval P n = Lval * rE n`!
  have hMA := multiAffine4_polyFn h.multiAffine
  have hLne : ∀ j : Fin 5, lowerA4 (polyFn P) j ≠ 0 :=
    lowerA4_ne_zero_of_consistent5 hMA h.consistent
  have hcross_φ : ∀ i j : Fin 5,
      perturbHom (upperB4 (polyFn P) i) * perturbHom (upperA4 (polyFn P) j) =
      perturbHom (upperB4 (polyFn P) j) * perturbHom (upperA4 (polyFn P) i) := fun i j ↦ by
    rw [← map_mul, ← map_mul,
      sub_eq_zero.mp (crossPoly4_eq_zero_of_consistent5 hMA h.consistent i j)]
  let Lpoly : Fin 5 → MvPolynomial (Fin 5) E := fun i ↦
    ∑ j ∈ Finset.univ.erase i, MvPolynomial.C (rE (dIdx i j)) * MvPolynomial.X j
  let Spoly : Fin 5 → MvPolynomial (Fin 5) E := fun i ↦
    (∑ j ∈ Finset.univ.erase i, MvPolynomial.C (Cval P (dIdx i j)) * MvPolynomial.X j) +
    ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
      if j < k then
        MvPolynomial.C (sE (dIdx i j) (dIdx i k)) * MvPolynomial.X j * MvPolynomial.X k
      else 0
  have hSL : ∀ i j : Fin 5, Spoly i * Lpoly j = Spoly j * Lpoly i := by
    intro i j
    apply hz_inj
    rw [map_mul, map_mul]
    let ιF := algebraMap (DevPoly K) (FractionRing (DevPoly K))
    have hιa_ne : ∀ l : Fin 5, ιF (aForm P l) ≠ 0 := fun l h0 ↦
      ha_ne l (IsFractionRing.injective (DevPoly K) (FractionRing (DevPoly K)) (by rwa [map_zero]))
    have hprod_ne : ∀ m : Fin 5, ιF (∏ l ∈ Finset.univ.erase m, aForm P l) ≠ 0 := fun m ↦ by
      rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun l _ ↦ hιa_ne l
    have hA4_eq : ∀ m : Fin 5,
        ιF ((perturbHom (upperA4 (polyFn P) m)).coeff 4) =
          ιF (∏ l ∈ Finset.univ.erase m, aForm P l) * MvPolynomial.aeval z (Lpoly m) := by
      intro m
      dsimp only [Lpoly]
      rw [(perturbHom_upperA4_layerZero hQ hA hB hLne m).2.1, map_neg, map_sum, map_sum,
        Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [map_mul, map_mul, map_mul, aeval_C, aeval_X, map_prod, map_prod]
      have hfac : (∏ l ∈ Finset.univ.erase m, ιF (aForm P l)) =
          ιF (aForm P k) * ∏ l ∈ (Finset.univ.erase m).erase k, ιF (aForm P l) :=
        (Finset.mul_prod_erase _ _ hk).symm
      rw [hfac, show algebraMap E (FractionRing (DevPoly K)) (rE (dIdx m k)) =
          ιF (MvPolynomial.C (kToE (rCoeff P (dIdx m k)))) from rfl,
        show z k = -(ιF (betaForm P k)) / ιF (aForm P k) from rfl]
      have hne := hιa_ne k
      field_simp [hne]
    have hB4_eq : ∀ m : Fin 5,
        ιF ((perturbHom (upperB4 (polyFn P) m)).coeff 4) =
          ιF (∏ l ∈ Finset.univ.erase m, aForm P l) * MvPolynomial.aeval z (Spoly m) := by
      intro m
      dsimp only [Spoly]
      rw [(perturbHom_upperB4_layerZero hQ hA hB hLne m).2, map_add, map_add, mul_add]
      congr 1
      · rw [map_neg, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [map_mul, map_mul, map_mul, aeval_C, aeval_X, map_prod, map_prod]
        have hfac : (∏ l ∈ Finset.univ.erase m, ιF (aForm P l)) =
            ιF (aForm P k) * ∏ l ∈ (Finset.univ.erase m).erase k, ιF (aForm P l) :=
          (Finset.mul_prod_erase _ _ hk).symm
        rw [hfac, show algebraMap E (FractionRing (DevPoly K)) (Cval P (dIdx m k)) =
            ιF (MvPolynomial.C (Cval P (dIdx m k))) from rfl,
          show z k = -(ιF (betaForm P k)) / ιF (aForm P k) from rfl]
        have hne := hιa_ne k
        field_simp [hne]
      · rw [map_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [map_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b hb ↦ ?_
        split_ifs with hab
        · rw [map_mul, map_mul, map_mul, map_mul, map_mul, aeval_C, aeval_X, aeval_X, map_prod, map_prod]
          have hb' : b ∈ (Finset.univ.erase m).erase a := Finset.mem_erase.mpr ⟨ne_of_gt hab, hb⟩
          have hfac : (∏ l ∈ Finset.univ.erase m, ιF (aForm P l)) =
              ιF (aForm P a) * (ιF (aForm P b) *
                ∏ l ∈ ((Finset.univ.erase m).erase a).erase b, ιF (aForm P l)) := by
            rw [← Finset.mul_prod_erase _ _ ha, ← Finset.mul_prod_erase _ _ hb']
          rw [hfac, show algebraMap E (FractionRing (DevPoly K)) (sE (dIdx m a) (dIdx m b)) =
              ιF (MvPolynomial.C (kToE (sCoeff P (dIdx m a) (dIdx m b)))) from rfl,
            show z a = -(ιF (betaForm P a)) / ιF (aForm P a) from rfl,
            show z b = -(ιF (betaForm P b)) / ιF (aForm P b) from rfl]
          have ha0 := hιa_ne a
          have hb0 := hιa_ne b
          field_simp [ha0, hb0]
        · simp
    have h8 := congrArg (fun p : Polynomial (DevPoly K) ↦ ιF (p.coeff 8)) (hcross_φ i j)
    have hAi := (perturbHom_upperA4_layerZero hQ hA hB hLne i).1
    have hAj := (perturbHom_upperA4_layerZero hQ hA hB hLne j).1
    have hBi := (perturbHom_upperB4_layerZero hQ hA hB hLne i).1
    have hBj := (perturbHom_upperB4_layerZero hQ hA hB hLne j).1
    have hmul8 : ∀ p q : Polynomial (DevPoly K), (∀ m < 4, p.coeff m = 0) →
        (∀ m < 4, q.coeff m = 0) → (p * q).coeff 8 = p.coeff 4 * q.coeff 4 := by
      intro p q hp hq
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (4, 4)]
      · intro xy hxy hne
        have hsum := Finset.mem_antidiagonal.mp hxy
        by_cases h1 : xy.1 < 4
        · rw [hp xy.1 h1, zero_mul]
        · have h2 : xy.2 < 4 := by by_contra hge; exact hne (Prod.ext (by omega) (by omega))
          rw [hq xy.2 h2, mul_zero]
      · intro h; exact absurd ((Finset.mem_antidiagonal (n := 8) (a := (4, 4))).mpr rfl) h
    rw [hmul8 _ _ hBi hAj, hmul8 _ _ hBj hAi, map_mul, map_mul,
      hB4_eq i, hA4_eq j, hB4_eq j, hA4_eq i] at h8
    have hfac : (ιF (∏ l ∈ Finset.univ.erase i, aForm P l) *
          ιF (∏ l ∈ Finset.univ.erase j, aForm P l)) *
        (MvPolynomial.aeval z (Spoly i) * MvPolynomial.aeval z (Lpoly j) -
          MvPolynomial.aeval z (Spoly j) * MvPolynomial.aeval z (Lpoly i)) = 0 := by
      linear_combination h8
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left
      (mul_ne_zero (hprod_ne i) (hprod_ne j)))
  -- Deduce `Spoly i = C Lval * Lpoly i`, hence `sCoeff = 0` and `Cval P n = Lval * rE n`!
  have hL_deg : ∀ i : Fin 5, (Lpoly i).totalDegree ≤ 1 := fun i ↦
    (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦
      (totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X]))
  have hL_coeff : ∀ i j : Fin 5, (Lpoly i).coeff (Finsupp.single j 1) =
      if j = i then 0 else rE (dIdx i j) := by
    intro i j
    simp only [Lpoly, coeff_sum, coeff_C_mul, coeff_X]
    by_cases hji : j = i
    · subst hji; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hne : Finsupp.single k (1 : ℕ) ≠ Finsupp.single j 1 := fun heq ↦
        hkj (by have := congrArg (fun f : Fin 5 →₀ ℕ ↦ f k) heq; simp [hkj] at this)
      simp [hne]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hji, Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        have hne : Finsupp.single k (1 : ℕ) ≠ Finsupp.single j 1 := fun heq ↦
          hkj (by have := congrArg (fun f : Fin 5 →₀ ℕ ↦ f k) heq; simp [hkj] at this)
        simp [hne]
      · intro hj; exact absurd (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) hj
  have hL_ne : ∀ i : Fin 5, Lpoly i ≠ 0 := by
    intro i h0
    have h1 := congrArg (fun p : MvPolynomial (Fin 5) E ↦ p.coeff (Finsupp.single (i.succAbove 0) 1)) h0
    rw [hL_coeff, ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.succAbove_ne i 0)),
      dIdx_succAbove, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
    exact hrE 0 h1
  have hL0_prime : Prime (Lpoly 0) := by
    refine prime_of_totalDegree_le_one (hL_deg 0) (y := 1) ?_
    rw [hL_coeff 0 1, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)]; exact hrE 0
  have hL0_not_dvd_L1 : ¬ Lpoly 0 ∣ Lpoly 1 := by
    intro hdvd
    obtain ⟨c, hc0, hc⟩ := eq_C_mul_of_prime_dvd_deg_le_one hL0_prime (hL_deg 0) (hL_deg 1) (hL_ne 1) hdvd
    have h1 := congrArg (fun p : MvPolynomial (Fin 5) E ↦ p.coeff (Finsupp.single 1 1)) hc
    rw [hL_coeff 1 1, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, coeff_C_mul,
      hL_coeff 0 1, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)] at h1
    exact (mul_ne_zero hc0 (hrE 0)) h1.symm
  obtain ⟨Kpoly, hK0⟩ : Lpoly 0 ∣ Spoly 0 :=
    (hL0_prime.dvd_or_dvd ⟨Spoly 1, by rw [hSL 0 1, mul_comm]⟩).resolve_right hL0_not_dvd_L1
  have hK_all : ∀ i : Fin 5, Spoly i = Kpoly * Lpoly i := fun i ↦
    mul_right_cancel₀ (hL_ne 0) (by rw [← hSL 0 i, hK0]; ring)
  have hK_const : Kpoly = MvPolynomial.C (Kpoly.coeff 0) := by
    have hK_deg : ∀ i : Fin 5, Kpoly.degreeOf i = 0 := by
      intro i
      have hSi_deg : (Spoly i).degreeOf i = 0 := by
        refine Nat.eq_zero_of_le_zero ((degreeOf_add_le i _ _).trans (max_le ?_ ?_))
        · refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun j hj ↦ ?_)
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          exact (degreeOf_mul_le i _ _).trans (by simp [degreeOf_C, degreeOf_X, Ne.symm hji])
        · refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun j hj ↦ ?_)
          refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun k hk ↦ ?_)
          split_ifs
          · have hji : j ≠ i := (Finset.mem_erase.mp hj).1
            have hki : k ≠ i := (Finset.mem_erase.mp hk).1
            refine (degreeOf_mul_le i _ _).trans ?_
            have h1 : (MvPolynomial.C (sE (dIdx i j) (dIdx i k)) * MvPolynomial.X j).degreeOf i = 0 :=
              Nat.eq_zero_of_le_zero ((degreeOf_mul_le i _ _).trans (by simp [degreeOf_C, degreeOf_X, Ne.symm hji]))
            simp [h1, degreeOf_X, Ne.symm hki]
          · simp
      have hLi_deg : (Lpoly i).degreeOf i = 0 :=
        Nat.eq_zero_of_le_zero ((degreeOf_sum_le i _ _).trans (Finset.sup_le fun j hj ↦
          (degreeOf_mul_le i _ _).trans (by simp [degreeOf_C, degreeOf_X, Ne.symm (Finset.mem_erase.mp hj).1])))
      by_cases hK0' : Kpoly = 0
      · simp [hK0']
      · have hm := degreeOf_mul_eq (p := Kpoly) (q := Lpoly i) (n := i) hK0' (hL_ne i)
        rw [← hK_all i, hSi_deg, hLi_deg] at hm
        omega
    ext d
    by_cases hd : d = 0
    · subst hd; simp
    · rw [coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hd]
      by_contra hne
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd
      have hpos : 0 < d i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)
      have hle : d i ≤ Kpoly.degreeOf i := monomial_le_degreeOf i (mem_support_iff.mpr hne)
      rw [hK_deg i] at hle; omega
  let Lval : E := Kpoly.coeff 0
  have hS0_eq : Spoly 0 = MvPolynomial.C Lval * Lpoly 0 := by rw [hK_all 0, hK_const]
  -- Extract `sCoeff P a b = 0` and `Cval P n = Lval * rE n` from `hS0_eq`!
  have hs_zero : ∀ a b : Fin 4, sCoeff P a b = 0 := by
    have hquad : ∀ a b : Fin 4, a < b → sE a b = 0 := by
      intro a b hab
      let ja := (0 : Fin 5).succAbove a
      let jb := (0 : Fin 5).succAbove b
      have hja0 : ja ≠ 0 := Fin.succAbove_ne 0 a
      have hjb0 : jb ≠ 0 := Fin.succAbove_ne 0 b
      have hjab : ja < jb := Fin.succAbove_lt_succAbove_iff.mpr hab
      let d := Finsupp.single ja 1 + Finsupp.single jb 1
      have hdeg_d : d.sum (fun _ e ↦ e) = 2 := by
        rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
          Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
      have hrhs0 : (MvPolynomial.C Lval * Lpoly 0).coeff d = 0 := by
        rw [coeff_C_mul]
        have h0 : (Lpoly 0).coeff d = 0 := by
          by_contra hne
          have hle : d.sum (fun _ e ↦ e) ≤ 1 :=
            (le_totalDegree (mem_support_iff.mpr hne)).trans (hL_deg 0)
          omega
        rw [h0, mul_zero]
      have hlin0 : (∑ j ∈ Finset.univ.erase (0 : Fin 5), MvPolynomial.C (Cval P (dIdx 0 j)) * MvPolynomial.X j).coeff d = 0 := by
        rw [coeff_sum]; refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [coeff_C_mul, coeff_X]
        have hne : Finsupp.single j (1 : ℕ) ≠ d := fun heq ↦ by
          have := congrArg (fun f : Fin 5 →₀ ℕ ↦ f.sum fun _ e ↦ e) heq
          rw [Finsupp.sum_single_index rfl, hdeg_d] at this; omega
        simp [hne]
      have h1 := congrArg (fun p : MvPolynomial (Fin 5) E ↦ p.coeff d) hS0_eq
      dsimp only [Spoly] at h1
      rw [hrhs0, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hlin0, zero_add, coeff_sum] at h1
      rw [Finset.sum_eq_single ja] at h1
      · rw [coeff_sum, Finset.sum_eq_single jb] at h1
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hjab h, mul_assoc, coeff_C_mul] at h1
          have hmon : (MvPolynomial.X ja * MvPolynomial.X jb : MvPolynomial (Fin 5) E) =
              monomial d 1 := by rw [X, X, monomial_mul_monomial, mul_one]
          rw [hmon, coeff_monomial, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, mul_one,
            dIdx_succAbove, dIdx_succAbove] at h1
          exact h1
        · intro k _ hkb
          split_ifs
          · rw [mul_assoc, coeff_C_mul]
            have hmon : (MvPolynomial.X ja * MvPolynomial.X k : MvPolynomial (Fin 5) E) =
                monomial (Finsupp.single ja 1 + Finsupp.single k 1) 1 := by
              rw [X, X, monomial_mul_monomial, mul_one]
            rw [hmon, coeff_monomial]
            have hne : Finsupp.single ja (1 : ℕ) + Finsupp.single k 1 ≠ d := fun heq ↦ by
              have := congrArg (fun f : Fin 5 →₀ ℕ ↦ f jb) heq
              simp [d, ne_of_lt hjab, Ne.symm hkb] at this
            simp [hne]
          · simp
        · intro h; exact absurd (Finset.mem_erase.mpr ⟨hjb0, Finset.mem_univ jb⟩) h
      · intro j _ hjja
        rw [coeff_sum]; refine Finset.sum_eq_zero fun k _ ↦ ?_
        split_ifs with hjk
        · rw [mul_assoc, coeff_C_mul]
          have hmon : (MvPolynomial.X j * MvPolynomial.X k : MvPolynomial (Fin 5) E) =
              monomial (Finsupp.single j 1 + Finsupp.single k 1) 1 := by
            rw [X, X, monomial_mul_monomial, mul_one]
          rw [hmon, coeff_monomial]
          have hne : Finsupp.single j (1 : ℕ) + Finsupp.single k 1 ≠ d := fun heq ↦ by
            have h2 := congrArg (fun f : Fin 5 →₀ ℕ ↦ f ja) heq
            by_cases hkj : k = ja
            · subst hkj
              have h3 := congrArg (fun f : Fin 5 →₀ ℕ ↦ f j) heq
              have hjl : j ≠ jb := ne_of_lt (lt_trans hjk hjab)
              simp [d, hjja, hjl] at h3
            · simp [d, hjja, hkj, ne_of_lt hjab] at h2
          simp [hne]
        · simp
      · intro h; exact absurd (Finset.mem_erase.mpr ⟨hja0, Finset.mem_univ ja⟩) h
    intro a b
    by_cases hab : a = b
    · subst hab; exact sCoeff_self P a
    · rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact (kToE_eq_zero_iff _).mp (hquad a b hlt)
      · rw [sCoeff_symm]; exact (kToE_eq_zero_iff _).mp (hquad b a hgt)
  have hCval : ∀ n : Fin 4, Cval P n = Lval * rE n := by
    intro n
    let jn := (0 : Fin 5).succAbove n
    have hjn0 : jn ≠ 0 := Fin.succAbove_ne 0 n
    have h1 := congrArg (fun p : MvPolynomial (Fin 5) E ↦ p.coeff (Finsupp.single jn 1)) hS0_eq
    have hq0 : (∑ j ∈ Finset.univ.erase (0 : Fin 5), ∑ k ∈ Finset.univ.erase (0 : Fin 5),
        if j < k then MvPolynomial.C (sE (dIdx 0 j) (dIdx 0 k)) * MvPolynomial.X j * MvPolynomial.X k else 0) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ by
        split_ifs <;> simp [sE, hs_zero]
    dsimp only [Spoly] at h1
    rw [hq0, add_zero, coeff_C_mul, hL_coeff 0 jn,
      ite_eq_right_iff.mpr fun h ↦ absurd h hjn0, dIdx_succAbove, coeff_sum] at h1
    rw [Finset.sum_eq_single jn] at h1
    · have hd0 : dIdx 0 jn = n := dIdx_succAbove 0 n
      simpa [hd0] using h1
    · intro k _ hkn
      rw [coeff_C_mul, coeff_X]
      have hne : Finsupp.single k (1 : ℕ) ≠ Finsupp.single jn 1 := fun heq ↦
        hkn (by have := congrArg (fun f : Fin 5 →₀ ℕ ↦ f k) heq; simp [hkn] at this)
      simp [hne]
    · intro h; exact absurd (Finset.mem_erase.mpr ⟨hjn0, Finset.mem_univ jn⟩) h
  -- Construct `ell_minus_E` so that `∀ n, gCoeff P (lagW3 n) = ell_minus_E * rE n`!
  let unshift : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K :=
    MvPolynomial.aeval (fun k : Fin 4 ↦
      if hk : 0 < k.1 then MvPolynomial.X ⟨k.1 - 1, by omega⟩ else 0)
  let ellPlusPoly : MvPolynomial (Fin 4) K := C (rCoeff P 0)⁻¹ * Cpoly P 0
  let ellMinusPoly : MvPolynomial (Fin 4) K := unshift ellPlusPoly
  let ellMinus : E := algebraMap (MvPolynomial (Fin 4) K) E ellMinusPoly
  have hLval_eq : Lval = algebraMap (MvPolynomial (Fin 4) K) E ellPlusPoly := by
    have h0 := hCval 0
    rw [← algebraMap_Cpoly] at h0
    have hr0 := hrE 0
    have h1 : algebraMap (MvPolynomial (Fin 4) K) E ellPlusPoly * rE 0 =
        algebraMap (MvPolynomial (Fin 4) K) E (Cpoly P 0) := by
      simp only [ellPlusPoly, rE, kToE, RingHom.comp_apply, map_mul]
      rw [mul_comm, ← mul_assoc, ← map_mul, ← C_mul, mul_inv_cancel₀ (hr 0), map_one, map_one, one_mul]
    exact mul_right_cancel₀ hr0 (h0.symm.trans h1.symm)
  have hg_lagW3 : ∀ n : Fin 4, gCoeff P (lagW3 n) = ellMinus * rE n := by
    intro n
    have hCpoly_eq : Cpoly P n = ellPlusPoly * C (rCoeff P n) := by
      apply IsFractionRing.injective (MvPolynomial (Fin 4) K) E
      rw [algebraMap_Cpoly, map_mul, ← hLval_eq, hCval n]
      rfl
    have hg_eq_unshift : gPoly P (lagW3 n) = unshift (Cpoly P n) := by
      simp only [gPoly, Cpoly, map_add, map_sum]
      refine congrArg₂ (· + ·) (by simp [unshift]) ?_
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rcases vertex4_cases w with hle | ⟨m, rfl⟩ | rfl
      · have hwne : w ≠ top4V := fun h ↦ by subst h; simp [top4V, weight] at hle
        simp only [hwne, hle, dite_false, dite_true, map_mul, unshift, aeval_C, algebraMap_eq, aeval_X]
        have hpos : 0 < (⟨Cube.weight w + 1, by omega⟩ : Fin 4).1 := by simp
        simp [hpos]
      · have hne : lagW3 m ≠ top4V := lagW3_ne_top4V m
        have hgt : ¬ Cube.weight (lagW3 m) ≤ 2 := by rw [weight_lagW3]; omega
        simp only [hne, hgt, dite_false, map_zero]
        have hs0 : quadCoeff P (lagW3 n) (lagW3 m) = 0 := hs_zero n m
        simp [hs0]
      · have hgt : ¬ Cube.weight (top4V : Vertex 4) ≤ 2 := by simp [top4V, weight]
        simp only [dite_true, hgt, dite_false, map_zero]
    rw [gCoeff, hg_eq_unshift, hCpoly_eq, map_mul, aeval_C, algebraMap_eq, map_mul]
    rfl
  exact ⟨hs_zero, Lval, ellMinus, hCval, hg_lagW3⟩

/-- Step 3 of the full-triple reduction: taking the `ε^9` coefficient of the subtracted cross
relation yields `R'num i * D'poly j = R'num j * D'poly i` in `DevPoly K`. -/
private theorem fullTriple_step3 {P : MvPolynomial (Vertex 4) K}
    (hQ : IsQuadric P) (hA : layerA P = 0) (hB : layerB P = 0)
    (hLne : ∀ j : Fin 5, lowerA4 (polyFn P) j ≠ 0)
    (hcross_φ : ∀ i j : Fin 5,
      perturbHom (upperB4 (polyFn P) i) * perturbHom (upperA4 (polyFn P) j) =
      perturbHom (upperB4 (polyFn P) j) * perturbHom (upperA4 (polyFn P) i))
    (hs_zero : ∀ a b : Fin 4, sCoeff P a b = 0)
    (Lval ellMinus : LayerFrac K)
    (hCval : ∀ n : Fin 4, Cval P n = Lval * kToE (rCoeff P n)) :
    let rE : Fin 4 → LayerFrac K := fun n ↦ kToE (rCoeff P n)
    let gammaForm : Fin 5 → DevPoly K := fun i ↦ betaForm P i - MvPolynomial.C ellMinus * aForm P i
    let d'Form : Fin 5 → DevPoly K := fun i ↦ (perturbHom (upperLow P i)).coeff 1
    let KForm : Fin 5 → DevPoly K := fun i ↦
      d'Form i - MvPolynomial.C Lval * uSlopeForm P i -
        MvPolynomial.C ellMinus * ∑ j ∈ Finset.univ.erase i, cForm P i j
    let D'poly : Fin 5 → DevPoly K := fun i ↦
      ∑ j ∈ Finset.univ.erase i,
        MvPolynomial.C (rE (dIdx i j)) * gammaForm j * ∏ l ∈ (Finset.univ.erase i).erase j, aForm P l
    let R'num : Fin 5 → DevPoly K := fun i ↦
      KForm i * (∏ l ∈ Finset.univ.erase i, aForm P l) -
        ∑ j ∈ Finset.univ.erase i,
          cForm P i j * gammaForm j * ∏ l ∈ (Finset.univ.erase i).erase j, aForm P l
    ∀ i j : Fin 5, R'num i * D'poly j = R'num j * D'poly i := by
  intro rE gammaForm d'Form KForm D'poly R'num
  let sE : Fin 4 → Fin 4 → LayerFrac K := fun a b ↦ kToE (sCoeff P a b)
  have hrE_sum : ∑ n : Fin 4, rE n = 0 := by
    simp only [rE, ← map_sum, sum_rCoeff_eq_zero_of_layerA_zero hQ hA, map_zero]
  intro i j
  let G : Fin 5 → Polynomial (DevPoly K) := fun m ↦
    perturbHom (upperB4 (polyFn P) m) -
      Polynomial.C (MvPolynomial.C Lval) * perturbHom (upperA4 (polyFn P) m)
  have hG_cross : G i * perturbHom (upperA4 (polyFn P) j) =
      G j * perturbHom (upperA4 (polyFn P) i) := by
    dsimp only [G]
    exact poly_sub_mul_cross (R := Polynomial (DevPoly K)) (hcross_φ i j)
  have hA4_D' : ∀ m : Fin 5, (perturbHom (upperA4 (polyFn P) m)).coeff 4 = -D'poly m := by
    intro m
    rw [(perturbHom_upperA4_layerZero hQ hA hB hLne m).2.1]
    apply congrArg Neg.neg
    have hbeta_eq : ∀ k : Fin 5, betaForm P k = MvPolynomial.C ellMinus * aForm P k + gammaForm k :=
      fun k ↦ by simp only [gammaForm]; ring
    have hsplit : (∑ k ∈ Finset.univ.erase m,
        MvPolynomial.C (rE (dIdx m k)) * betaForm P k * ∏ l ∈ (Finset.univ.erase m).erase k, aForm P l) =
        MvPolynomial.C ellMinus * (∑ k ∈ Finset.univ.erase m, MvPolynomial.C (rE (dIdx m k))) *
          (∏ l ∈ Finset.univ.erase m, aForm P l) + D'poly m := by
      dsimp only [D'poly]
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hbeta_eq k, ← Finset.mul_prod_erase _ _ hk]; ring
    have hsum_r : ∑ k ∈ Finset.univ.erase m, MvPolynomial.C (rE (dIdx m k)) = (0 : DevPoly K) := by
      rw [← map_sum]
      have hbij : ∑ k ∈ Finset.univ.erase m, rE (dIdx m k) = ∑ n : Fin 4, rE n := by
        symm; refine Finset.sum_bij (fun n _ ↦ m.succAbove n)
          (fun n _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne m n, Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ Fin.succAbove_right_injective h)
          (fun k hk ↦ ⟨dIdx m k, Finset.mem_univ _, succAbove_dIdx (Finset.mem_erase.mp hk).1⟩)
          (fun n _ ↦ by rw [dIdx_succAbove])
      rw [hbij, hrE_sum, map_zero]
    rw [hsplit, hsum_r, mul_zero, zero_mul, zero_add]
  have hG_low : ∀ m : Fin 5, ∀ d < 5, (G m).coeff d = 0 := by
    intro m d hd
    simp only [G, Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    by_cases hd4 : d < 4
    · rw [(perturbHom_upperB4_layerZero hQ hA hB hLne m).1 d hd4,
        (perturbHom_upperA4_layerZero hQ hA hB hLne m).1 d hd4, mul_zero, sub_zero]
    · have hd_eq : d = 4 := by omega
      subst hd_eq
      rw [(perturbHom_upperB4_layerZero hQ hA hB hLne m).2,
        (perturbHom_upperA4_layerZero hQ hA hB hLne m).2.1]
      have hq0 : (∑ a ∈ Finset.univ.erase m, ∑ b ∈ Finset.univ.erase m,
          if a < b then MvPolynomial.C (sE (dIdx m a) (dIdx m b)) * betaForm P a * betaForm P b *
            ∏ l ∈ ((Finset.univ.erase m).erase a).erase b, aForm P l else 0) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by split_ifs <;> simp [sE, hs_zero]
      have hsum : (∑ k ∈ Finset.univ.erase m, MvPolynomial.C Lval *
          (MvPolynomial.C (rE (dIdx m k)) * betaForm P k * ∏ l ∈ (Finset.univ.erase m).erase k, aForm P l)) =
          ∑ k ∈ Finset.univ.erase m,
            MvPolynomial.C (Cval P (dIdx m k)) * betaForm P k * ∏ l ∈ (Finset.univ.erase m).erase k, aForm P l := by
        refine Finset.sum_congr rfl fun k _ ↦ by rw [hCval (dIdx m k), map_mul]; ring
      rw [hq0, add_zero]
      have hstep : -(∑ k ∈ Finset.univ.erase m,
          MvPolynomial.C (Cval P (dIdx m k)) * betaForm P k * ∏ l ∈ (Finset.univ.erase m).erase k, aForm P l) -
          MvPolynomial.C Lval * -(∑ k ∈ Finset.univ.erase m,
            MvPolynomial.C (rE (dIdx m k)) * betaForm P k * ∏ l ∈ (Finset.univ.erase m).erase k, aForm P l) =
          MvPolynomial.C Lval * (∑ k ∈ Finset.univ.erase m,
            MvPolynomial.C (rE (dIdx m k)) * betaForm P k * ∏ l ∈ (Finset.univ.erase m).erase k, aForm P l) -
          ∑ k ∈ Finset.univ.erase m,
            MvPolynomial.C (Cval P (dIdx m k)) * betaForm P k * ∏ l ∈ (Finset.univ.erase m).erase k, aForm P l := by
        ring
      rw [hstep, Finset.mul_sum, hsum, sub_self]
  have hG_5 : ∀ m : Fin 5, (G m).coeff 5 = R'num m := by
    intro m
    simp only [G, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      coeff_five_perturbHom_upperB4_of_s_zero hQ hA hB hLne hs_zero m,
      (perturbHom_upperA4_layerZero hQ hA hB hLne m).2.2]
    have hcancel : (∑ k ∈ Finset.univ.erase m,
        (MvPolynomial.C (Cval P (dIdx m k)) * (perturbHom (lowerB4 (polyFn P) k)).coeff 2 +
          cForm P m k * betaForm P k) * ∏ l ∈ (Finset.univ.erase m).erase k, aForm P l) -
        MvPolynomial.C Lval * (∑ k ∈ Finset.univ.erase m,
          MvPolynomial.C (rE (dIdx m k)) * (perturbHom (lowerB4 (polyFn P) k)).coeff 2 *
            ∏ l ∈ (Finset.univ.erase m).erase k, aForm P l) =
        ∑ k ∈ Finset.univ.erase m,
          cForm P m k * betaForm P k * ∏ l ∈ (Finset.univ.erase m).erase k, aForm P l := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [hCval (dIdx m k), map_mul]; ring
    have hbeta_split : (∑ k ∈ Finset.univ.erase m,
        cForm P m k * betaForm P k * ∏ l ∈ (Finset.univ.erase m).erase k, aForm P l) =
        MvPolynomial.C ellMinus * (∑ k ∈ Finset.univ.erase m, cForm P m k) *
          (∏ l ∈ Finset.univ.erase m, aForm P l) +
        ∑ k ∈ Finset.univ.erase m,
          cForm P m k * gammaForm k * ∏ l ∈ (Finset.univ.erase m).erase k, aForm P l := by
      rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hb : betaForm P k = MvPolynomial.C ellMinus * aForm P k + gammaForm k := by
        simp only [gammaForm]; ring
      rw [hb, ← Finset.mul_prod_erase _ _ hk]; ring
    have hstep : d'Form m * (∏ l ∈ Finset.univ.erase m, aForm P l) -
        (∑ k ∈ Finset.univ.erase m,
          (MvPolynomial.C (Cval P (dIdx m k)) * (perturbHom (lowerB4 (polyFn P) k)).coeff 2 +
            cForm P m k * betaForm P k) * ∏ l ∈ (Finset.univ.erase m).erase k, aForm P l) -
        MvPolynomial.C Lval * (uSlopeForm P m * (∏ l ∈ Finset.univ.erase m, aForm P l) -
          ∑ k ∈ Finset.univ.erase m,
            MvPolynomial.C (rE (dIdx m k)) * (perturbHom (lowerB4 (polyFn P) k)).coeff 2 *
              ∏ l ∈ (Finset.univ.erase m).erase k, aForm P l) = R'num m := by
      have h1 : d'Form m * (∏ l ∈ Finset.univ.erase m, aForm P l) -
          (∑ k ∈ Finset.univ.erase m,
            (MvPolynomial.C (Cval P (dIdx m k)) * (perturbHom (lowerB4 (polyFn P) k)).coeff 2 +
              cForm P m k * betaForm P k) * ∏ l ∈ (Finset.univ.erase m).erase k, aForm P l) -
          MvPolynomial.C Lval * (uSlopeForm P m * (∏ l ∈ Finset.univ.erase m, aForm P l) -
            ∑ k ∈ Finset.univ.erase m,
              MvPolynomial.C (rE (dIdx m k)) * (perturbHom (lowerB4 (polyFn P) k)).coeff 2 *
                ∏ l ∈ (Finset.univ.erase m).erase k, aForm P l) =
          (d'Form m - MvPolynomial.C Lval * uSlopeForm P m) * (∏ l ∈ Finset.univ.erase m, aForm P l) -
          ((∑ k ∈ Finset.univ.erase m,
            (MvPolynomial.C (Cval P (dIdx m k)) * (perturbHom (lowerB4 (polyFn P) k)).coeff 2 +
              cForm P m k * betaForm P k) * ∏ l ∈ (Finset.univ.erase m).erase k, aForm P l) -
          MvPolynomial.C Lval * ∑ k ∈ Finset.univ.erase m,
            MvPolynomial.C (rE (dIdx m k)) * (perturbHom (lowerB4 (polyFn P) k)).coeff 2 *
              ∏ l ∈ (Finset.univ.erase m).erase k, aForm P l) := by ring
      rw [h1, hcancel, hbeta_split]
      simp only [R'num, KForm]; ring
    exact hstep
  have h9 := congrArg (fun p : Polynomial (DevPoly K) ↦ p.coeff 9) hG_cross
  have hmul9 : ∀ p q : Polynomial (DevPoly K), (∀ m < 5, p.coeff m = 0) →
      (∀ m < 4, q.coeff m = 0) → (p * q).coeff 9 = p.coeff 5 * q.coeff 4 := by
    intro p q hp hq
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (5, 4)]
    · intro xy hxy hne
      have hsum := Finset.mem_antidiagonal.mp hxy
      by_cases h1 : xy.1 < 5
      · rw [hp xy.1 h1, zero_mul]
      · have h2 : xy.2 < 4 := by by_contra hge; exact hne (Prod.ext (by omega) (by omega))
        rw [hq xy.2 h2, mul_zero]
    · intro h; exact absurd ((Finset.mem_antidiagonal (n := 9) (a := (5, 4))).mpr rfl) h
  rw [hmul9 _ _ (hG_low i) (perturbHom_upperA4_layerZero hQ hA hB hLne j).1,
    hmul9 _ _ (hG_low j) (perturbHom_upperA4_layerZero hQ hA hB hLne i).1,
    hG_5 i, hG_5 j, hA4_D' i, hA4_D' j] at h9
  linear_combination -h9

/-- Step 5 of the full-triple reduction: UFD pole removal in `TriplePoly K` shows that any
coprime common denominator `Hden` of `RW i / DW i` is a unit. -/
private theorem fullTriple_step5_Hden_isUnit {P : MvPolynomial (Vertex 4) K}
    (hr : ∀ n : Fin 4, rCoeff P n ≠ 0)
    (aW DW RW : Fin 5 → TriplePoly K) (γF : Fin 5 → LowFrac K)
    (hγF_ne : ∀ i : Fin 5, γF i ≠ 0)
    (haW_deg : ∀ i : Fin 5, (aW i).totalDegree ≤ 1)
    (haW_miss : ∀ {i j : Fin 5} (hij : i ≠ j),
      (aW i).coeff (Finsupp.single ⟨missPair i j hij, weight_missPair hij⟩ 1) =
        ((algebraMap (MvPolynomial LowInit (LayerFrac K)) (LowFrac K)).comp MvPolynomial.C) (kToE (rCoeff P (dIdx i j))))
    (haW_true : ∀ (i : Fin 5) (w : TripleInit), w.1.1 i = true →
      (aW i).coeff (Finsupp.single w 1) = 0)
    (haW_prime : ∀ i : Fin 5, Prime (aW i))
    (hDW_eq : ∀ i : Fin 5, DW i =
      ∑ j ∈ Finset.univ.erase i,
        MvPolynomial.C (((algebraMap (MvPolynomial LowInit (LayerFrac K)) (LowFrac K)).comp MvPolynomial.C) (kToE (rCoeff P (dIdx i j))) * γF j) *
          ∏ l ∈ (Finset.univ.erase i).erase j, aW l)
    (hDW_not_dvd_aW : ∀ {i j : Fin 5}, i ≠ j → ¬ aW j ∣ DW i)
    (Hnum Hden : TriplePoly K) (hHden_ne : Hden ≠ 0)
    (hRH : ∀ i : Fin 5, RW i * Hden = Hnum * DW i)
    (hcop : ∀ p : TriplePoly K, Prime p → p ∣ Hnum → p ∣ Hden → False) :
    IsUnit Hden := by
  let E := LayerFrac K
  let rE : Fin 4 → E := fun n ↦ kToE (rCoeff P n)
  have hrE : ∀ n : Fin 4, rE n ≠ 0 := fun n ↦ mt (kToE_eq_zero_iff _).mp (hr n)
  let ιEtoF : E →+* LowFrac K :=
    (algebraMap (MvPolynomial LowInit E) (LowFrac K)).comp MvPolynomial.C
  have hιEtoF_inj : Function.Injective ιEtoF :=
    (IsFractionRing.injective (MvPolynomial LowInit E) (LowFrac K)).comp (MvPolynomial.C_injective LowInit E)
  let missPairT : ∀ {i j : Fin 5}, i ≠ j → TripleInit := fun {i j} hij ↦
    ⟨missPair i j hij, weight_missPair hij⟩
  by_contra hnu
  obtain ⟨fs, hfs_prime, hfs_assoc⟩ := UniqueFactorizationMonoid.exists_prime_factors Hden hHden_ne
  have hfs_ne : fs ≠ 0 := fun h0 ↦
    hnu (by rw [h0, Multiset.prod_zero] at hfs_assoc; exact hfs_assoc.isUnit_iff.mp isUnit_one)
  obtain ⟨p, hp_mem⟩ := Multiset.exists_mem_of_ne_zero hfs_ne
  have hp_prime : Prime p := hfs_prime p hp_mem
  have hp_Hden : p ∣ Hden := hfs_assoc.dvd_iff_dvd_right.mp (Multiset.dvd_prod hp_mem)
  have hp_not_Hnum : ¬ p ∣ Hnum := fun hpf ↦ hcop p hp_prime hpf hp_Hden
  have hp_DW : ∀ i : Fin 5, p ∣ DW i := fun i ↦
    (hp_prime.dvd_or_dvd (hRH i ▸ dvd_mul_of_dvd_right hp_Hden _)).resolve_left hp_not_Hnum
  by_cases ha_dvd : ∃ j : Fin 5, p ∣ aW j
  · obtain ⟨j, hpj⟩ := ha_dvd
    have hpa : Associated p (aW j) :=
      hp_prime.irreducible.associated_of_dvd (haW_prime j).irreducible hpj
    let i : Fin 5 := if j = 0 then 1 else 0
    have hij : i ≠ j := by fin_cases j <;> decide
    exact hDW_not_dvd_aW hij (hpa.dvd_iff_dvd_left.mp (hp_DW i))
  · -- `∀ j, ¬ p ∣ aW j`: adjacent differences give `p ∣ C (γF 1) * aW 0 - C (γF 0) * aW 1` and
    -- `p ∣ C (γF 2) * aW 1 - C (γF 1) * aW 2`!
    push Not at ha_dvd
    have hadj : ∀ k : Fin 4,
        aW k.castSucc * DW k.castSucc - aW k.succ * DW k.succ =
          MvPolynomial.C (ιEtoF (rE k)) *
            (MvPolynomial.C (γF k.succ) * aW k.castSucc - MvPolynomial.C (γF k.castSucc) * aW k.succ) *
            ∏ l ∈ (Finset.univ.erase k.castSucc).erase k.succ, aW l := by
      intro k
      have hk_ne : k.castSucc ≠ k.succ := by
        intro h; have := congrArg Fin.val h; simp at this
      have h1 : aW k.castSucc * DW k.castSucc =
          ∑ j ∈ Finset.univ.erase k.castSucc,
            MvPolynomial.C (ιEtoF (rE (dIdx k.castSucc j)) * γF j) *
              ∏ l ∈ Finset.univ.erase j, aW l := by
        rw [hDW_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hkj : k.castSucc ∈ Finset.univ.erase j :=
          Finset.mem_erase.mpr ⟨Ne.symm (Finset.mem_erase.mp hj).1, Finset.mem_univ _⟩
        have hp : ∏ l ∈ Finset.univ.erase j, aW l =
            aW k.castSucc * ∏ l ∈ (Finset.univ.erase k.castSucc).erase j, aW l := by
          rw [Finset.erase_right_comm, Finset.mul_prod_erase _ _ hkj]
        rw [hp]; ring
      have h2 : aW k.succ * DW k.succ =
          ∑ j ∈ Finset.univ.erase k.succ,
            MvPolynomial.C (ιEtoF (rE (dIdx k.succ j)) * γF j) *
              ∏ l ∈ Finset.univ.erase j, aW l := by
        rw [hDW_eq, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hkj : k.succ ∈ Finset.univ.erase j :=
          Finset.mem_erase.mpr ⟨Ne.symm (Finset.mem_erase.mp hj).1, Finset.mem_univ _⟩
        have hp : ∏ l ∈ Finset.univ.erase j, aW l =
            aW k.succ * ∏ l ∈ (Finset.univ.erase k.succ).erase j, aW l := by
          rw [Finset.erase_right_comm, Finset.mul_prod_erase _ _ hkj]
        rw [hp]; ring
      rw [h1, h2]
      have hm1 : k.succ ∈ Finset.univ.erase k.castSucc :=
        Finset.mem_erase.mpr ⟨Ne.symm hk_ne, Finset.mem_univ _⟩
      have hm2 : k.castSucc ∈ Finset.univ.erase k.succ :=
        Finset.mem_erase.mpr ⟨hk_ne, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hm1, ← Finset.add_sum_erase _ _ hm2]
      have htail : (∑ j ∈ (Finset.univ.erase k.castSucc).erase k.succ,
          MvPolynomial.C (ιEtoF (rE (dIdx k.castSucc j)) * γF j) * ∏ l ∈ Finset.univ.erase j, aW l) =
          ∑ j ∈ (Finset.univ.erase k.succ).erase k.castSucc,
            MvPolynomial.C (ιEtoF (rE (dIdx k.succ j)) * γF j) * ∏ l ∈ Finset.univ.erase j, aW l := by
        rw [Finset.erase_right_comm]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hj0 : j ≠ k.castSucc := (Finset.mem_erase.mp hj).1
        have hj1 : j ≠ k.succ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
        have hd : dIdx k.castSucc j = dIdx k.succ j := by
          fin_cases k <;> fin_cases j <;> first | exact absurd rfl hj0 | exact absurd rfl hj1 | rfl
        rw [hd]
      rw [htail]
      have hd1 : dIdx k.castSucc k.succ = k := by fin_cases k <;> rfl
      have hd2 : dIdx k.succ k.castSucc = k := by fin_cases k <;> rfl
      rw [hd1, hd2, map_mul, map_mul]
      have hp1 : ∏ l ∈ Finset.univ.erase k.succ, aW l =
          aW k.castSucc * ∏ l ∈ (Finset.univ.erase k.castSucc).erase k.succ, aW l := by
        rw [Finset.erase_right_comm, Finset.mul_prod_erase _ _ hm2]
      have hp2 : ∏ l ∈ Finset.univ.erase k.castSucc, aW l =
          aW k.succ * ∏ l ∈ (Finset.univ.erase k.castSucc).erase k.succ, aW l := by
        rw [Finset.mul_prod_erase _ _ hm1]
      rw [hp1, hp2]; ring
    have hp_lin : ∀ k : Fin 4,
        p ∣ MvPolynomial.C (γF k.succ) * aW k.castSucc - MvPolynomial.C (γF k.castSucc) * aW k.succ := by
      intro k
      have hd : p ∣ MvPolynomial.C (ιEtoF (rE k)) *
          (MvPolynomial.C (γF k.succ) * aW k.castSucc - MvPolynomial.C (γF k.castSucc) * aW k.succ) *
          ∏ l ∈ (Finset.univ.erase k.castSucc).erase k.succ, aW l := by
        rw [← hadj k]
        exact dvd_sub (dvd_mul_of_dvd_right (hp_DW k.castSucc) _) (dvd_mul_of_dvd_right (hp_DW k.succ) _)
      have hnot_prod : ¬ p ∣ ∏ l ∈ (Finset.univ.erase k.castSucc).erase k.succ, aW l := fun hdp ↦ by
        obtain ⟨l, _, hpl⟩ := (hp_prime.dvd_finsetProd_iff aW).mp hdp
        exact ha_dvd l hpl
      have h1 := (hp_prime.dvd_or_dvd hd).resolve_right hnot_prod
      have hr_unit : IsUnit (MvPolynomial.C (ιEtoF (rE k)) : TriplePoly K) :=
        (isUnit_iff_ne_zero.mpr (mt (map_eq_zero_iff ιEtoF hιEtoF_inj).mp (hrE k))).map MvPolynomial.C
      exact (hp_prime.dvd_or_dvd h1).resolve_left fun h0 ↦ hp_prime.not_isUnit (isUnit_of_dvd_unit h0 hr_unit)
    let L01 : TriplePoly K := MvPolynomial.C (γF 1) * aW 0 - MvPolynomial.C (γF 0) * aW 1
    let L12 : TriplePoly K := MvPolynomial.C (γF 2) * aW 1 - MvPolynomial.C (γF 1) * aW 2
    have hL01_deg : L01.totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le
        ((totalDegree_mul _ _).trans (by simp [totalDegree_C, haW_deg 0]))
        ((totalDegree_mul _ _).trans (by simp [totalDegree_C, haW_deg 1])))
    have hL12_deg : L12.totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le
        ((totalDegree_mul _ _).trans (by simp [totalDegree_C, haW_deg 1]))
        ((totalDegree_mul _ _).trans (by simp [totalDegree_C, haW_deg 2])))
    have hL01_ne : L01 ≠ 0 := by
      intro h0
      have h1 := congrArg (fun q : TriplePoly K ↦ q.coeff (Finsupp.single (missPairT (by decide : (0 : Fin 5) ≠ 3)) 1)) h0
      rw [coeff_sub, coeff_C_mul, coeff_C_mul, haW_miss,
        haW_true 1 _ (by simp [missPairT, missPair]), mul_zero, sub_zero,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
      exact (mul_ne_zero (hγF_ne 1) (mt (map_eq_zero_iff ιEtoF hιEtoF_inj).mp (hrE _))) h1
    have hL12_ne : L12 ≠ 0 := by
      intro h0
      have h1 := congrArg (fun q : TriplePoly K ↦ q.coeff (Finsupp.single (missPairT (by decide : (2 : Fin 5) ≠ 3)) 1)) h0
      rw [coeff_sub, coeff_C_mul, coeff_C_mul, haW_true 1 _ (by simp [missPairT, missPair]),
        mul_zero, zero_sub, haW_miss, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
      exact neg_ne_zero.mpr (mul_ne_zero (hγF_ne 1) (mt (map_eq_zero_iff ιEtoF hιEtoF_inj).mp (hrE _))) h1
    have hp_deg : p.totalDegree ≤ 1 := by
      obtain ⟨q, hq⟩ := hp_lin 0
      have hq_ne : q ≠ 0 := right_ne_zero_of_mul (show p * q ≠ 0 by rw [← hq]; exact hL01_ne)
      have hm := totalDegree_mul_of_isDomain hp_prime.ne_zero hq_ne
      rw [← hq] at hm
      change L01.totalDegree = p.totalDegree + q.totalDegree at hm
      omega
    obtain ⟨c1, hc1_ne, hc1⟩ := eq_C_mul_of_prime_dvd_deg_le_one hp_prime hp_deg hL01_deg hL01_ne (hp_lin 0)
    obtain ⟨c2, hc2_ne, hc2⟩ := eq_C_mul_of_prime_dvd_deg_le_one hp_prime hp_deg hL12_deg hL12_ne (hp_lin 1)
    -- Compare coefficient of `missPair 0 3` in `C c2 * L01 = C c1 * L12`!
    -- On `missPair 0 3`: `aW 1` and `aW 2` vanish, while `aW 0` has `rE 2 ≠ 0`!
    have heq12 : MvPolynomial.C c2 * L01 = MvPolynomial.C c1 * L12 := by
      rw [hc1, hc2]; ring
    have hm03 := congrArg (fun q : TriplePoly K ↦
      q.coeff (Finsupp.single (missPairT (by decide : (0 : Fin 5) ≠ 3)) 1)) heq12
    rw [coeff_C_mul, coeff_C_mul, coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul,
      coeff_C_mul, coeff_C_mul, haW_miss,
      haW_true 1 _ (by simp [missPairT, missPair]),
      haW_true 2 _ (by simp [missPairT, missPair])] at hm03
    simp only [mul_zero, sub_zero, sub_self] at hm03
    exact (mul_ne_zero hc2_ne (mul_ne_zero (hγF_ne 1) (mt (map_eq_zero_iff ιEtoF hιEtoF_inj).mp (hrE _)))) hm03

/-- Step 6 of the full-triple reduction: the polynomial quotient `H` satisfies `H.totalDegree ≤ 1`. -/
private theorem fullTriple_step6_H_deg_le1 {P : MvPolynomial (Vertex 4) K}
    (hr : ∀ n : Fin 4, rCoeff P n ≠ 0)
    (aW KW DW RW : Fin 5 → TriplePoly K) (cW : Fin 5 → Fin 5 → TriplePoly K)
    (γF : Fin 5 → LowFrac K) (H : TriplePoly K)
    (hγF_ne : ∀ i : Fin 5, γF i ≠ 0)
    (haW_deg : ∀ i : Fin 5, (aW i).totalDegree ≤ 1)
    (hcW_deg : ∀ i j : Fin 5, (cW i j).totalDegree ≤ 1)
    (hKW_deg : ∀ i : Fin 5, (KW i).totalDegree ≤ 1)
    (haW_miss : ∀ {i j : Fin 5} (hij : i ≠ j),
      (aW i).coeff (Finsupp.single ⟨missPair i j hij, weight_missPair hij⟩ 1) =
        ((algebraMap (MvPolynomial LowInit (LayerFrac K)) (LowFrac K)).comp MvPolynomial.C) (kToE (rCoeff P (dIdx i j))))
    (haW_true : ∀ (i : Fin 5) (w : TripleInit), w.1.1 i = true →
      (aW i).coeff (Finsupp.single w 1) = 0)
    (haW_prime : ∀ i : Fin 5, Prime (aW i))
    (hDW_eq : ∀ i : Fin 5, DW i =
      ∑ j ∈ Finset.univ.erase i,
        MvPolynomial.C (((algebraMap (MvPolynomial LowInit (LayerFrac K)) (LowFrac K)).comp MvPolynomial.C) (kToE (rCoeff P (dIdx i j))) * γF j) *
          ∏ l ∈ (Finset.univ.erase i).erase j, aW l)
    (hRW_eq : ∀ i : Fin 5, RW i =
      KW i * (∏ l ∈ Finset.univ.erase i, aW l) -
        ∑ j ∈ Finset.univ.erase i,
          cW i j * MvPolynomial.C (γF j) * ∏ l ∈ (Finset.univ.erase i).erase j, aW l)
    (hDW_ne : ∀ i : Fin 5, DW i ≠ 0)
    (hRH_all : ∀ i : Fin 5, RW i = H * DW i)
    (hres_dvd : ∀ i j : Fin 5, i ≠ j →
      aW j ∣ cW i j + MvPolynomial.C (((algebraMap (MvPolynomial LowInit (LayerFrac K)) (LowFrac K)).comp MvPolynomial.C) (kToE (rCoeff P (dIdx i j)))) * H) :
    H.totalDegree ≤ 1 := by
  let E := LayerFrac K
  let rE : Fin 4 → E := fun n ↦ kToE (rCoeff P n)
  have hrE : ∀ n : Fin 4, rE n ≠ 0 := fun n ↦ mt (kToE_eq_zero_iff _).mp (hr n)
  let ιEtoF : E →+* LowFrac K :=
    (algebraMap (MvPolynomial LowInit E) (LowFrac K)).comp MvPolynomial.C
  have hιEtoF_inj : Function.Injective ιEtoF :=
    (IsFractionRing.injective (MvPolynomial LowInit E) (LowFrac K)).comp (MvPolynomial.C_injective LowInit E)
  let missPairT : ∀ {i j : Fin 5}, i ≠ j → TripleInit := fun {i j} hij ↦
    ⟨missPair i j hij, weight_missPair hij⟩
  have hdeg_wt : ∀ d : TripleInit →₀ ℕ, Finsupp.degree d = Finsupp.weight 1 d := fun d ↦ by
    simp [Finsupp.degree, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]; rfl
  -- Compute `totalDegree (DW 0) = 3` by checking its degree-3 homogeneous component is nonzero!
  let alphaW : Fin 5 → TriplePoly K := fun i ↦ (aW i).homogeneousComponent 1
  have hDW0_deg3 : (DW 0).totalDegree = 3 := by
    have hle3 : (DW 0).totalDegree ≤ 3 := by
      rw [hDW_eq 0]
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj ↦ ?_)
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, zero_add]
      refine (totalDegree_finsetProd _ _).trans ?_
      have hcard3 : ((Finset.univ.erase (0 : Fin 5)).erase j).card = 3 := by
        rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
      calc ∑ l ∈ (Finset.univ.erase (0 : Fin 5)).erase j, (aW l).totalDegree
          ≤ ∑ _l ∈ (Finset.univ.erase (0 : Fin 5)).erase j, 1 := Finset.sum_le_sum fun l _ ↦ haW_deg l
        _ = 3 := by simp [hcard3]
    -- If `(DW 0).totalDegree < 3`, then `(DW 0).homogeneousComponent 3 = 0`.
    -- Compute `(DW 0).homogeneousComponent 3 = ∑_{j ≠ 0} C (rE * γF j) * ∏_{l ≠ 0, j} alphaW l`!
    have hhom3 : (DW 0).homogeneousComponent 3 =
        ∑ j ∈ Finset.univ.erase (0 : Fin 5),
          MvPolynomial.C (ιEtoF (rE (dIdx 0 j)) * γF j) *
            ∏ l ∈ (Finset.univ.erase (0 : Fin 5)).erase j, alphaW l := by
      rw [hDW_eq 0, map_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hcard3 : ((Finset.univ.erase (0 : Fin 5)).erase j).card = 3 := by
        rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
      -- Helper: for any product of degree-≤1 polynomials, its top homogeneous component is the product of their degree-1 components!
      have hprod_top : ∀ (s : Finset (Fin 5)),
          (∏ l ∈ s, aW l).homogeneousComponent s.card = ∏ l ∈ s, alphaW l := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          ext d; rw [Finset.prod_empty, Finset.prod_empty, Finset.card_empty, coeff_homogeneousComponent, coeff_one]
          by_cases hd : d = 0
          · subst hd; simp
          · have hne : Finsupp.degree d ≠ 0 := by
              intro h0
              obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr hd
              have hpos : 0 < d x := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hx)
              have hle : d x ≤ Finsupp.degree d :=
                Finset.single_le_sum (f := fun y ↦ d y) (fun _ _ ↦ Nat.zero_le _) hx
              omega
            simp [Ne.symm hd, hne]
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
          have hdeg_s : (∏ l ∈ s, aW l).totalDegree ≤ s.card := by
            refine (totalDegree_finsetProd _ _).trans ?_
            calc ∑ l ∈ s, (aW l).totalDegree ≤ ∑ _l ∈ s, 1 := Finset.sum_le_sum fun l _ ↦ haW_deg l
              _ = s.card := by simp
          ext d
          rw [coeff_homogeneousComponent]
          by_cases hd : Finsupp.degree d = s.card + 1
          · rw [ite_eq_left_iff.mpr fun h ↦ absurd hd h, coeff_mul, coeff_mul]
            refine Finset.sum_congr rfl fun xy hxy ↦ ?_
            have hadd := Finset.mem_antidiagonal.mp hxy
            by_cases ha0 : (aW a).coeff xy.1 = 0
            · rw [ha0, zero_mul, coeff_homogeneousComponent]
              split_ifs <;> simp [ha0]
            · by_cases hs0 : (∏ l ∈ s, aW l).coeff xy.2 = 0
              · rw [hs0, mul_zero, ← ih,
                  show ((∏ l ∈ s, aW l).homogeneousComponent s.card).coeff xy.2 = 0 by
                    rw [coeff_homogeneousComponent]; split_ifs <;> simp [hs0],
                  mul_zero]
              · have h1 : Finsupp.degree xy.1 ≤ 1 := (le_totalDegree (mem_support_iff.mpr ha0)).trans (haW_deg a)
                have h2 : Finsupp.degree xy.2 ≤ s.card := (le_totalDegree (mem_support_iff.mpr hs0)).trans hdeg_s
                have hsum : Finsupp.degree (xy.1 + xy.2) = Finsupp.degree xy.1 + Finsupp.degree xy.2 :=
                  map_add Finsupp.degree xy.1 xy.2
                rw [hadd] at hsum
                have h1eq : Finsupp.degree xy.1 = 1 := by omega
                have h2eq : Finsupp.degree xy.2 = s.card := by omega
                rw [← ih, coeff_homogeneousComponent, coeff_homogeneousComponent,
                  ite_eq_left_iff.mpr fun h ↦ absurd h1eq h,
                  ite_eq_left_iff.mpr fun h ↦ absurd h2eq h]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd]
            have hhom : (alphaW a * ∏ l ∈ s, alphaW l).IsHomogeneous (s.card + 1) := by
              have hp : (∏ l ∈ s, alphaW l).IsHomogeneous s.card := by
                simpa using IsHomogeneous.prod s alphaW (fun _ ↦ 1) (fun l _ ↦ homogeneousComponent_isHomogeneous 1 _)
              rw [add_comm]; exact (homogeneousComponent_isHomogeneous 1 _).mul hp
            by_contra hne
            exact hd ((hdeg_wt d).trans (hhom (Ne.symm hne)))
      rw [← hcard3, ← hprod_top ((Finset.univ.erase (0 : Fin 5)).erase j)]
      ext d
      rw [coeff_homogeneousComponent, coeff_C_mul, coeff_C_mul, coeff_homogeneousComponent]
      split_ifs
      · rfl
      · simp
    have hhom3_ne : (DW 0).homogeneousComponent 3 ≠ 0 := by
      intro h0
      rw [hhom3] at h0
      -- Evaluate at the point where `alphaW 1 = 0` and `alphaW 2, alphaW 3, alphaW 4` are nonzero!
      -- Even simpler: `alphaW 1` is prime and does not divide `alphaW 2, alphaW 3, alphaW 4`!
      have halpha_coeff : ∀ (i : Fin 5) (w : TripleInit),
          (alphaW i).coeff (Finsupp.single w 1) = (aW i).coeff (Finsupp.single w 1) := by
        intro i w
        rw [coeff_homogeneousComponent, ite_eq_left_iff.mpr fun h ↦ absurd (by simp) h]
      have halpha_deg : ∀ i : Fin 5, (alphaW i).totalDegree ≤ 1 := fun i ↦
        (homogeneousComponent_isHomogeneous 1 _).totalDegree_le
      have halpha1_prime : Prime (alphaW 1) := by
        refine prime_of_totalDegree_le_one (halpha_deg 1) (y := missPairT (by decide : (1 : Fin 5) ≠ 0)) ?_
        rw [halpha_coeff, haW_miss]; exact mt (map_eq_zero_iff ιEtoF hιEtoF_inj).mp (hrE _)
      have halpha_not_dvd : ∀ l ∈ (Finset.univ.erase (0 : Fin 5)).erase 1, ¬ alphaW 1 ∣ alphaW l := by
        intro l hl hdvd
        have hl1 : l ≠ 1 := (Finset.mem_erase.mp hl).1
        have hl0 : l ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        have halpha_l_ne : alphaW l ≠ 0 := by
          intro h; have := congrArg (fun q : TriplePoly K ↦ q.coeff (Finsupp.single (missPairT hl0) 1)) h
          rw [halpha_coeff, haW_miss, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this
          exact hrE _ ((map_eq_zero_iff ιEtoF hιEtoF_inj).mp this)
        obtain ⟨c, hc0, hc⟩ := eq_C_mul_of_prime_dvd_deg_le_one halpha1_prime (halpha_deg 1) (halpha_deg l) halpha_l_ne hdvd
        have h1 := congrArg (fun q : TriplePoly K ↦ q.coeff (Finsupp.single (missPairT (by decide : (1 : Fin 5) ≠ 0)) 1)) hc
        rw [halpha_coeff, haW_true l _ (missPair_val_of_ne (by decide : (1 : Fin 5) ≠ 0) hl1 hl0),
          coeff_C_mul, halpha_coeff, haW_miss] at h1
        exact (mul_ne_zero hc0 (mt (map_eq_zero_iff ιEtoF hιEtoF_inj).mp (hrE _))) h1.symm
      have h1mem : (1 : Fin 5) ∈ Finset.univ.erase 0 := by decide
      have hdvd0 : alphaW 1 ∣ (∑ j ∈ Finset.univ.erase (0 : Fin 5),
          MvPolynomial.C (ιEtoF (rE (dIdx 0 j)) * γF j) *
            ∏ l ∈ (Finset.univ.erase (0 : Fin 5)).erase j, alphaW l) := by rw [h0]; exact dvd_zero _
      rw [← Finset.add_sum_erase _ _ h1mem] at hdvd0
      have htail : alphaW 1 ∣ ∑ j ∈ (Finset.univ.erase (0 : Fin 5)).erase 1,
          MvPolynomial.C (ιEtoF (rE (dIdx 0 j)) * γF j) *
            ∏ l ∈ (Finset.univ.erase (0 : Fin 5)).erase j, alphaW l :=
        Finset.dvd_sum fun j hj ↦ dvd_mul_of_dvd_right
          (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm (Finset.mem_erase.mp hj).1, h1mem⟩)) _
      have hterm : alphaW 1 ∣ MvPolynomial.C (ιEtoF (rE (dIdx 0 1)) * γF 1) *
          ∏ l ∈ (Finset.univ.erase (0 : Fin 5)).erase 1, alphaW l := by
        have := dvd_sub hdvd0 htail; rwa [add_sub_cancel_right] at this
      have hc_ne : ιEtoF (rE (dIdx 0 1)) * γF 1 ≠ 0 :=
        mul_ne_zero (mt (map_eq_zero_iff ιEtoF hιEtoF_inj).mp (hrE _)) (hγF_ne 1)
      have hprod : alphaW 1 ∣ ∏ l ∈ (Finset.univ.erase (0 : Fin 5)).erase 1, alphaW l :=
        (halpha1_prime.dvd_or_dvd hterm).resolve_left fun h' ↦
          halpha1_prime.not_isUnit (isUnit_of_dvd_unit h' ((isUnit_iff_ne_zero.mpr hc_ne).map MvPolynomial.C))
      obtain ⟨l, hl, h1l⟩ := (halpha1_prime.dvd_finsetProd_iff alphaW).mp hprod
      exact halpha_not_dvd l hl h1l
    have hge3 : 3 ≤ (DW 0).totalDegree := by
      by_contra hlt
      apply hhom3_ne
      ext d
      rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      split_ifs with hd
      · by_contra hne
        have hle : Finsupp.degree d ≤ (DW 0).totalDegree := le_totalDegree (mem_support_iff.mpr hne)
        omega
      · rfl
    omega
  have hRW0_deg : (RW 0).totalDegree ≤ 5 := by
    rw [hRW_eq 0]
    have hp4 : (∏ l ∈ Finset.univ.erase (0 : Fin 5), aW l).totalDegree ≤ 4 := by
      refine (totalDegree_finsetProd _ _).trans ?_
      calc ∑ l ∈ Finset.univ.erase (0 : Fin 5), (aW l).totalDegree
          ≤ ∑ _l ∈ Finset.univ.erase (0 : Fin 5), 1 := Finset.sum_le_sum fun l _ ↦ haW_deg l
        _ = 4 := by simp
    refine (totalDegree_sub _ _).trans (max_le
      ((totalDegree_mul _ _).trans (by have := hKW_deg 0; omega))
      ((totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj ↦ ?_)))
    have hp3 : (∏ l ∈ (Finset.univ.erase (0 : Fin 5)).erase j, aW l).totalDegree ≤ 3 := by
      refine (totalDegree_finsetProd _ _).trans ?_
      have hcard3 : ((Finset.univ.erase (0 : Fin 5)).erase j).card = 3 := by
        rw [Finset.card_erase_of_mem hj, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
      calc ∑ l ∈ (Finset.univ.erase (0 : Fin 5)).erase j, (aW l).totalDegree
          ≤ ∑ _l ∈ (Finset.univ.erase (0 : Fin 5)).erase j, 1 := Finset.sum_le_sum fun l _ ↦ haW_deg l
        _ = 3 := by simp [hcard3]
    refine (totalDegree_mul _ _).trans ?_
    have h1 : (cW 0 j * MvPolynomial.C (γF j)).totalDegree ≤ 1 :=
      (totalDegree_mul _ _).trans (by have := hcW_deg 0 j; simp [totalDegree_C]; omega)
    omega
  have hH_deg_le2 : H.totalDegree ≤ 2 := by
    by_cases hH0 : H = 0
    · simp [hH0]
    · have hm := totalDegree_mul_of_isDomain hH0 (hDW_ne 0)
      rw [← hRH_all 0, hDW0_deg3] at hm
      omega
  -- If `H.totalDegree = 2`, then `H₂ := H.homogeneousComponent 2 ≠ 0` is divisible by `alphaW 0, alphaW 1, alphaW 2`!
  by_contra hgt1
  have hH_deg2 : H.totalDegree = 2 := by omega
  let H₂ : TriplePoly K := H.homogeneousComponent 2
  have hH2_ne : H₂ ≠ 0 := by
    intro h0
    have hle1 : H.totalDegree ≤ 1 := by
      rw [MvPolynomial.totalDegree]
      refine Finset.sup_le fun d hd ↦ ?_
      have hle2 : Finsupp.degree d ≤ 2 := (le_totalDegree hd).trans hH_deg_le2
      have hne2 : Finsupp.degree d ≠ 2 := fun heq ↦ by
        have h1 := congrArg (fun q : TriplePoly K ↦ q.coeff d) h0
        rw [coeff_homogeneousComponent, ite_eq_left_iff.mpr fun h ↦ absurd heq h,
          AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
        exact mem_support_iff.mp hd h1
      change Finsupp.degree d ≤ 1
      omega
    omega
  have halpha_dvd_H2 : ∀ j : Fin 5, alphaW j ∣ H₂ := by
    intro j
    let i : Fin 5 := if j = 0 then 1 else 0
    have hij : i ≠ j := by fin_cases j <;> decide
    obtain ⟨q, hq⟩ := hres_dvd i j hij
    have hq_deg : q.totalDegree ≤ 1 := by
      by_cases hq0 : q = 0
      · simp [hq0]
      · have hlhs_deg : (cW i j + MvPolynomial.C (ιEtoF (rE (dIdx i j))) * H).totalDegree ≤ 2 :=
          (totalDegree_add _ _).trans (max_le ((hcW_deg i j).trans (by omega))
            ((totalDegree_mul _ _).trans (by simp [totalDegree_C, hH_deg_le2])))
        have ha_deg1 : (aW j).totalDegree = 1 := by
          have hge1 : 1 ≤ (aW j).totalDegree := by
            by_contra hlt
            have h0 : (aW j).totalDegree = 0 := by omega
            have hC := totalDegree_eq_zero_iff_eq_C.mp h0
            have hc0 : (aW j).coeff 0 ≠ 0 := fun h ↦ (haW_prime j).ne_zero (by rw [hC, h, map_zero])
            exact (haW_prime j).not_isUnit (by rw [hC]; exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
          have := haW_deg j; omega
        have hm := totalDegree_mul_of_isDomain (haW_prime j).ne_zero hq0
        rw [← hq, ha_deg1] at hm
        change (cW i j + MvPolynomial.C (ιEtoF (rE (dIdx i j))) * H).totalDegree = 1 + q.totalDegree at hm
        omega
    have h2 := congrArg (MvPolynomial.homogeneousComponent 2) hq
    have hc2 : (cW i j).homogeneousComponent 2 = 0 := by
      ext d; rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      split_ifs with hd
      · by_contra hne
        have hle : Finsupp.degree d ≤ 1 := (le_totalDegree (mem_support_iff.mpr hne)).trans (hcW_deg i j)
        omega
      · rfl
    have hmul2 : (aW j * q).homogeneousComponent 2 = alphaW j * q.homogeneousComponent 1 := by
      ext d; rw [coeff_homogeneousComponent]
      by_cases hd : Finsupp.degree d = 2
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hd h, coeff_mul, coeff_mul]
        refine Finset.sum_congr rfl fun xy hxy ↦ ?_
        have hadd := Finset.mem_antidiagonal.mp hxy
        by_cases ha0 : (aW j).coeff xy.1 = 0
        · rw [ha0, zero_mul, coeff_homogeneousComponent]; split_ifs <;> simp [ha0]
        · by_cases hq0 : q.coeff xy.2 = 0
          · rw [hq0, mul_zero,
              show (q.homogeneousComponent 1).coeff xy.2 = 0 by
                rw [coeff_homogeneousComponent]; split_ifs <;> simp [hq0],
              mul_zero]
          · have h1 : Finsupp.degree xy.1 ≤ 1 := (le_totalDegree (mem_support_iff.mpr ha0)).trans (haW_deg j)
            have h2' : Finsupp.degree xy.2 ≤ 1 := (le_totalDegree (mem_support_iff.mpr hq0)).trans hq_deg
            have hsum : Finsupp.degree (xy.1 + xy.2) = Finsupp.degree xy.1 + Finsupp.degree xy.2 :=
              map_add Finsupp.degree xy.1 xy.2
            rw [hadd] at hsum
            have h1eq : Finsupp.degree xy.1 = 1 := by omega
            have h2eq : Finsupp.degree xy.2 = 1 := by omega
            rw [coeff_homogeneousComponent, coeff_homogeneousComponent,
              ite_eq_left_iff.mpr fun h ↦ absurd h1eq h,
              ite_eq_left_iff.mpr fun h ↦ absurd h2eq h]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd]
        have hhom : (alphaW j * q.homogeneousComponent 1).IsHomogeneous 2 :=
          (homogeneousComponent_isHomogeneous 1 _).mul (homogeneousComponent_isHomogeneous 1 _)
        by_contra hne; exact hd ((hdeg_wt d).trans (hhom (Ne.symm hne)))
    have hr2 : (MvPolynomial.C (ιEtoF (rE (dIdx i j))) * H).homogeneousComponent 2 =
        MvPolynomial.C (ιEtoF (rE (dIdx i j))) * H₂ := by
      ext d; rw [coeff_homogeneousComponent, coeff_C_mul, coeff_C_mul, coeff_homogeneousComponent]
      split_ifs <;> simp
    rw [map_add, hc2, zero_add, hr2, hmul2] at h2
    have hr_ne : ιEtoF (rE (dIdx i j)) ≠ 0 := mt (map_eq_zero_iff ιEtoF hιEtoF_inj).mp (hrE _)
    refine ⟨MvPolynomial.C (ιEtoF (rE (dIdx i j)))⁻¹ * q.homogeneousComponent 1, ?_⟩
    calc H₂ = MvPolynomial.C (ιEtoF (rE (dIdx i j)))⁻¹ * (MvPolynomial.C (ιEtoF (rE (dIdx i j))) * H₂) := by
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hr_ne, map_one, one_mul]
      _ = MvPolynomial.C (ιEtoF (rE (dIdx i j)))⁻¹ * (alphaW j * q.homogeneousComponent 1) := by rw [h2]
      _ = alphaW j * (MvPolynomial.C (ιEtoF (rE (dIdx i j)))⁻¹ * q.homogeneousComponent 1) := by ring
  -- `alphaW 0, alphaW 1, alphaW 2` are pairwise nonassociate primes dividing `H₂`, giving `3 ≤ 2`!
  have halpha_prime : ∀ j : Fin 5, Prime (alphaW j) := fun j ↦ by
    refine prime_of_totalDegree_le_one (homogeneousComponent_isHomogeneous 1 _).totalDegree_le
      (y := missPairT (Ne.symm (Fin.succAbove_ne j 0))) ?_
    rw [coeff_homogeneousComponent, ite_eq_left_iff.mpr (fun h ↦ absurd (by simp) h), haW_miss, dIdx_succAbove]
    exact mt (map_eq_zero_iff ιEtoF hιEtoF_inj).mp (hrE 0)
  have halpha_ndvd : ∀ i j : Fin 5, i ≠ j → ¬ alphaW i ∣ alphaW j := by
    intro i j hij hdvd
    obtain ⟨c, hc0, hc⟩ := eq_C_mul_of_prime_dvd_deg_le_one (halpha_prime i)
      (homogeneousComponent_isHomogeneous 1 _).totalDegree_le
      (homogeneousComponent_isHomogeneous 1 _).totalDegree_le (halpha_prime j).ne_zero hdvd
    obtain ⟨m, hmi, hmj⟩ : ∃ m : Fin 5, m ≠ i ∧ m ≠ j := by
      have hne : ({i, j} : Finset (Fin 5)) ≠ Finset.univ := fun h ↦ by
        have hle := Finset.card_insert_le i {j}; rw [h, Finset.card_univ, Fintype.card_fin] at hle; simp at hle
      obtain ⟨m, hm⟩ : ∃ m : Fin 5, m ∉ ({i, j} : Finset (Fin 5)) := by
        by_contra hall; push Not at hall; exact hne (Finset.eq_univ_iff_forall.mpr hall)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm; exact ⟨m, hm.1, hm.2⟩
    have h1 := congrArg (fun q : TriplePoly K ↦ q.coeff (Finsupp.single (missPairT (Ne.symm hmi)) 1)) hc
    rw [coeff_homogeneousComponent, ite_eq_left_iff.mpr (fun h ↦ absurd (by simp) h),
      haW_true j _ (missPair_val_of_ne (Ne.symm hmi) (Ne.symm hij) hmj.symm),
      coeff_C_mul, coeff_homogeneousComponent, ite_eq_left_iff.mpr (fun h ↦ absurd (by simp) h), haW_miss] at h1
    exact (mul_ne_zero hc0 (mt (map_eq_zero_iff ιEtoF hιEtoF_inj).mp (hrE _))) h1.symm
  obtain ⟨q0, hq0⟩ := halpha_dvd_H2 0
  have h1_q0 : alphaW 1 ∣ q0 :=
    ((halpha_prime 1).dvd_or_dvd (hq0 ▸ halpha_dvd_H2 1)).resolve_left (halpha_ndvd 1 0 (by decide))
  obtain ⟨q1, hq1⟩ := h1_q0
  have h2_q1 : alphaW 2 ∣ q1 := by
    have h20 : alphaW 2 ∣ alphaW 0 * (alphaW 1 * q1) := by rw [← hq1, ← hq0]; exact halpha_dvd_H2 2
    have h21 := ((halpha_prime 2).dvd_or_dvd h20).resolve_left (halpha_ndvd 2 0 (by decide))
    exact ((halpha_prime 2).dvd_or_dvd h21).resolve_left (halpha_ndvd 2 1 (by decide))
  obtain ⟨q2, hq2⟩ := h2_q1
  have hH2_fac : H₂ = alphaW 0 * (alphaW 1 * (alphaW 2 * q2)) := by rw [hq0, hq1, hq2]
  have hq2_ne : q2 ≠ 0 := by
    intro h0; apply hH2_ne; rw [hH2_fac, h0, mul_zero, mul_zero, mul_zero]
  have halpha_deg1 : ∀ j : Fin 5, (alphaW j).totalDegree = 1 := fun j ↦ by
    have hle : (alphaW j).totalDegree ≤ 1 := (homogeneousComponent_isHomogeneous 1 (aW j)).totalDegree_le
    have hge : 1 ≤ (alphaW j).totalDegree := by
      by_contra hlt; have h0 : (alphaW j).totalDegree = 0 := by omega
      have hC := totalDegree_eq_zero_iff_eq_C.mp h0
      have hc0 : (alphaW j).coeff 0 ≠ 0 := fun h ↦ (halpha_prime j).ne_zero (by rw [hC, h, map_zero])
      exact (halpha_prime j).not_isUnit (by rw [hC]; exact (isUnit_iff_ne_zero.mpr hc0).map MvPolynomial.C)
    omega
  have hdeg_prod : H₂.totalDegree = 3 + q2.totalDegree := by
    rw [hH2_fac,
      totalDegree_mul_of_isDomain (halpha_prime 0).ne_zero
        (mul_ne_zero (halpha_prime 1).ne_zero (mul_ne_zero (halpha_prime 2).ne_zero hq2_ne)),
      totalDegree_mul_of_isDomain (halpha_prime 1).ne_zero (mul_ne_zero (halpha_prime 2).ne_zero hq2_ne),
      totalDegree_mul_of_isDomain (halpha_prime 2).ne_zero hq2_ne,
      halpha_deg1 0, halpha_deg1 1, halpha_deg1 2]
    omega
  have hH2_le2 : H₂.totalDegree ≤ 2 := (homogeneousComponent_isHomogeneous 2 H).totalDegree_le
  omega

/-- Step 7 of the full-triple reduction: from `H.totalDegree ≤ 1` and the residues
`aW j ∣ cW i j + C (ιEtoF (rE (dIdx i j))) * H`, deduce `H = 0` and `∀ i ≠ j, cW i j = 0`. -/
private theorem fullTriple_step7_H_zero {P : MvPolynomial (Vertex 4) K}
    (hr : ∀ n : Fin 4, rCoeff P n ≠ 0)
    (aW : Fin 5 → TriplePoly K) (H : TriplePoly K)
    (haW_deg : ∀ i : Fin 5, (aW i).totalDegree ≤ 1)
    (hcW_deg : ∀ i j : Fin 5, (splitHom (cForm P i j)).totalDegree ≤ 1)
    (haW_miss : ∀ {i j : Fin 5} (hij : i ≠ j),
      (aW i).coeff (Finsupp.single ⟨missPair i j hij, weight_missPair hij⟩ 1) =
        ((algebraMap (MvPolynomial LowInit (LayerFrac K)) (LowFrac K)).comp MvPolynomial.C) (kToE (rCoeff P (dIdx i j))))
    (haW_true : ∀ (i : Fin 5) (w : TripleInit), w.1.1 i = true →
      (aW i).coeff (Finsupp.single w 1) = 0)
    (hcW_false : ∀ (i j : Fin 5) (w : TripleInit), w.1.1 i = false →
      (splitHom (cForm P i j)).coeff (Finsupp.single w 1) = 0)
    (haW_prime : ∀ i : Fin 5, Prime (aW i))
    (hres_dvd : ∀ i j : Fin 5, i ≠ j →
      aW j ∣ splitHom (cForm P i j) + MvPolynomial.C (((algebraMap (MvPolynomial LowInit (LayerFrac K)) (LowFrac K)).comp MvPolynomial.C) (kToE (rCoeff P (dIdx i j)))) * H)
    (hH_deg_le1 : H.totalDegree ≤ 1) :
    H = 0 ∧ ∀ i j : Fin 5, i ≠ j → splitHom (cForm P i j) = 0 := by
  let E := LayerFrac K
  let rE : Fin 4 → E := fun n ↦ kToE (rCoeff P n)
  have hrE : ∀ n : Fin 4, rE n ≠ 0 := fun n ↦ mt (kToE_eq_zero_iff _).mp (hr n)
  let ιEtoF : E →+* LowFrac K :=
    (algebraMap (MvPolynomial LowInit E) (LowFrac K)).comp MvPolynomial.C
  have hιEtoF_inj : Function.Injective ιEtoF :=
    (IsFractionRing.injective (MvPolynomial LowInit E) (LowFrac K)).comp (MvPolynomial.C_injective LowInit E)
  let cW : Fin 5 → Fin 5 → TriplePoly K := fun i j ↦ splitHom (cForm P i j)
  let missPairT : ∀ {i j : Fin 5}, i ≠ j → TripleInit := fun {i j} hij ↦
    ⟨missPair i j hij, weight_missPair hij⟩
  -- then private triple coordinates kill `H` on triples, kill `k i j`, and kill `H` and `cW i j`!
  have hres_eq : ∀ i j : Fin 5, i ≠ j →
      ∃ k : LowFrac K, cW i j + MvPolynomial.C (ιEtoF (rE (dIdx i j))) * H = MvPolynomial.C k * aW j := by
    intro i j hij
    have hdvd := hres_dvd i j hij
    by_cases h0 : cW i j + MvPolynomial.C (ιEtoF (rE (dIdx i j))) * H = 0
    · exact ⟨0, by rw [h0, map_zero, zero_mul]⟩
    · have hlhs_deg : (cW i j + MvPolynomial.C (ιEtoF (rE (dIdx i j))) * H).totalDegree ≤ 1 :=
        (totalDegree_add _ _).trans (max_le (hcW_deg i j)
          ((totalDegree_mul _ _).trans (by simp [totalDegree_C, hH_deg_le1])))
      obtain ⟨k, _, hk⟩ := eq_C_mul_of_prime_dvd_deg_le_one (haW_prime j) (haW_deg j) hlhs_deg h0 hdvd
      exact ⟨k, hk⟩
  -- Every triple coefficient of `H` is 0, so `H = C h0`!
  have hH_triple_zero : ∀ w : TripleInit, H.coeff (Finsupp.single w 1) = 0 := by
    intro ⟨w, hw3⟩
    obtain ⟨a, b, hab, _, rfl⟩ := exists_missPair_of_weight_three w hw3
    obtain ⟨j, hja, hjb⟩ : ∃ j : Fin 5, j ≠ a ∧ j ≠ b := by
      have hne : ({a, b} : Finset (Fin 5)) ≠ Finset.univ := fun h ↦ by
        have hle := Finset.card_insert_le a {b}; rw [h, Finset.card_univ, Fintype.card_fin] at hle; simp at hle
      obtain ⟨j, hj⟩ : ∃ j : Fin 5, j ∉ ({a, b} : Finset (Fin 5)) := by
        by_contra hall; push Not at hall; exact hne (Finset.eq_univ_iff_forall.mpr hall)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj; exact ⟨j, hj.1, hj.2⟩
    obtain ⟨k, hk⟩ := hres_eq a j (Ne.symm hja)
    have h1 := congrArg (fun q : TriplePoly K ↦ q.coeff (Finsupp.single ⟨missPair a b hab, hw3⟩ 1)) hk
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul,
      hcW_false a j ⟨missPair a b hab, hw3⟩ (missPair_val_left hab),
      coeff_C_mul, haW_true j ⟨missPair a b hab, hw3⟩ (missPair_val_of_ne hab hja hjb),
      zero_add, mul_zero] at h1
    exact (mul_eq_zero.mp h1).resolve_left (mt (map_eq_zero_iff ιEtoF hιEtoF_inj).mp (hrE _))
  have hH_const : H = MvPolynomial.C (H.coeff 0) := by
    ext d
    by_cases hd : d = 0
    · subst hd; simp
    · rw [coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h.symm hd]
      by_contra hne
      have hle : ∑ x ∈ d.support, d x ≤ 1 := (le_totalDegree (mem_support_iff.mpr hne)).trans hH_deg_le1
      obtain ⟨w, hw⟩ : ∃ w, d = Finsupp.single w 1 := by
        obtain ⟨w, hwm⟩ := Finsupp.support_nonempty_iff.mpr hd
        have hwpos : 0 < d w := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hwm)
        have hwle := Finset.single_le_sum (f := fun u ↦ d u) (fun _ _ ↦ Nat.zero_le _) hwm
        have hweq : d w = 1 := by omega
        refine ⟨w, ?_⟩
        ext u; by_cases huw : u = w
        · subst huw; simp [hweq]
        · rw [Finsupp.single_eq_of_ne huw]
          by_contra hunz
          have hum : u ∈ d.support := Finsupp.mem_support_iff.mpr hunz
          have hpair := Finset.add_le_sum (s := d.support) (f := fun x ↦ d x)
            (fun _ _ ↦ Nat.zero_le _) hwm hum (Ne.symm huw)
          have hupos : 0 < d u := Nat.pos_of_ne_zero hunz; omega
      subst hw
      exact hne (hH_triple_zero w)
  -- Kill every `k` in `hres_eq`, leaving `cW i j + C (ιEtoF (rE (dIdx i j))) * H = 0`!
  have hcW_add_H : ∀ i j : Fin 5, i ≠ j →
      cW i j + MvPolynomial.C (ιEtoF (rE (dIdx i j))) * H = 0 := by
    intro i j hij
    obtain ⟨k, hk⟩ := hres_eq i j hij
    have h1 := congrArg (fun q : TriplePoly K ↦ q.coeff (Finsupp.single (missPairT hij) 1)) hk
    have hH0 : H.coeff (Finsupp.single (missPairT hij) 1) = 0 := hH_triple_zero _
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, hcW_false i j _ (missPair_val_left hij),
      hH0, mul_zero, add_zero, coeff_C_mul] at h1
    have ha_val : (aW j).coeff (Finsupp.single (missPairT hij) 1) = ιEtoF (rE (dIdx j i)) := by
      have heq : missPairT hij = missPairT (Ne.symm hij) := Subtype.ext (missPair_symm hij)
      rw [heq]; exact haW_miss (Ne.symm hij)
    rw [ha_val] at h1
    have hk0 : k = 0 := (mul_eq_zero.mp h1.symm).resolve_right
      (mt (map_eq_zero_iff ιEtoF hιEtoF_inj).mp (hrE _))
    rw [hk, hk0, map_zero, zero_mul]
  -- Deduce `H = 0` and every `cForm P i j = 0`!
  have hH_zero : H = 0 := by
    -- Look at `H.coeff 0`: for every `i : Fin 5`, picking `j ≠ i`, `cW i j` is constant in `TripleInit`
    -- AND lies in `MvPolynomial LowInit E`, supported ONLY on `w` with `w.1.1 i = true`!
    have hc_const_eq : ∀ i j : Fin 5, i ≠ j →
        H.coeff 0 = -(ιEtoF (rE (dIdx i j)))⁻¹ * (cW i j).coeff 0 := by
      intro i j hij
      have h1 := congrArg (fun q : TriplePoly K ↦ q.coeff 0) (hcW_add_H i j hij)
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
      have hr_ne := mt (map_eq_zero_iff ιEtoF hιEtoF_inj).mp (hrE (dIdx i j))
      have h2 : ιEtoF (rE (dIdx i j)) * H.coeff 0 = -(cW i j).coeff 0 := by linear_combination h1
      calc H.coeff 0 = (ιEtoF (rE (dIdx i j)))⁻¹ * (ιEtoF (rE (dIdx i j)) * H.coeff 0) := by
            rw [← mul_assoc, inv_mul_cancel₀ hr_ne, one_mul]
        _ = -(ιEtoF (rE (dIdx i j)))⁻¹ * (cW i j).coeff 0 := by rw [h2]; ring
    -- Compute `(cW i j).coeff 0` as `algebraMap` of a polynomial in `MvPolynomial LowInit E`!
    let cLow : Fin 5 → Fin 5 → MvPolynomial LowInit E := fun i j ↦
      ∑ v : Vertex 4,
        if hv : Cube.weight v ≤ 1 then
          MvPolynomial.C (kToE (quadCoeff P (lagW3 (dIdx i j)) v)) *
            MvPolynomial.X ⟨upperInit i v (by omega), by rw [weight_upperInit]; omega⟩
        else 0
    have hcW_c0 : ∀ i j : Fin 5,
        (cW i j).coeff 0 = algebraMap (MvPolynomial LowInit E) (LowFrac K) (cLow i j) := by
      intro i j
      simp only [cW, cForm, map_sum, coeff_sum, cLow]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv1 : Cube.weight v ≤ 1
      · have hv2 : Cube.weight v ≤ 2 := by omega
        have hle : Cube.weight (upperInit i v hv2).1 ≤ 2 := by rw [weight_upperInit]; omega
        simp only [hv2, hv1, dite_true]
        rw [map_mul, splitHom_C, splitHom_X_low _ hle, ← map_mul, coeff_C,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h, map_mul]
      · by_cases hv2 : Cube.weight v ≤ 2
        · have hw3 : Cube.weight (upperInit i v hv2).1 = 3 := by rw [weight_upperInit]; omega
          simp only [hv2, hv1, dite_true, dite_false, map_zero, map_mul, splitHom_C,
            splitHom_X_triple _ hw3, coeff_C_mul, coeff_X]
          simp [Finsupp.single_ne_zero.mpr one_ne_zero]
        · simp [hv1, hv2]
    -- Let `hPoly := C (-(rE (dIdx 0 1))⁻¹) * cLow 0 1 ∈ MvPolynomial LowInit E`!
    let hPoly : MvPolynomial LowInit E := MvPolynomial.C (-(rE (dIdx 0 1))⁻¹) * cLow 0 1
    have hH0_eq : H.coeff 0 = algebraMap (MvPolynomial LowInit E) (LowFrac K) hPoly := by
      rw [hc_const_eq 0 1 (by decide), hcW_c0 0 1]
      dsimp only [hPoly]
      rw [map_mul]
      change -(ιEtoF (rE (dIdx 0 1)))⁻¹ * algebraMap _ _ (cLow 0 1) =
        ιEtoF (-(rE (dIdx 0 1))⁻¹) * algebraMap _ _ (cLow 0 1)
      rw [map_neg, map_inv₀]
    -- For every `i : Fin 5`, `hPoly` equals a scalar multiple of `cLow i j`, so every variable in `hPoly` has `w.1.1 i = true`!
    have hhPoly_eq : ∀ i : Fin 5, ∃ (j : Fin 5) (c : E), hPoly = MvPolynomial.C c * cLow i j := by
      intro i
      let j : Fin 5 := if i = 0 then 1 else 0
      have hij : i ≠ j := by fin_cases i <;> decide
      refine ⟨j, -(rE (dIdx i j))⁻¹, ?_⟩
      apply IsFractionRing.injective (MvPolynomial LowInit E) (LowFrac K)
      rw [← hH0_eq, hc_const_eq i j hij, hcW_c0 i j, map_mul]
      change -(ιEtoF (rE (dIdx i j)))⁻¹ * algebraMap _ _ (cLow i j) =
        ιEtoF (-(rE (dIdx i j))⁻¹) * algebraMap _ _ (cLow i j)
      rw [map_neg, map_inv₀]
    have hhPoly_zero : hPoly = 0 := by
      -- Every `cLow i j` is a linear combination of `X w` with `w.1.1 i = true`; no `w : LowInit` has `w.1.1 i = true` for all `i : Fin 5`!
      ext d
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_cases hd0 : d = 0
      · subst hd0
        obtain ⟨j, c, hEq⟩ := hhPoly_eq 0
        rw [hEq, coeff_C_mul, coeff_sum]
        rw [Finset.sum_eq_zero, mul_zero]
        intro v _
        split_ifs with hv
        · rw [coeff_C_mul, coeff_X]
          simp [Finsupp.single_ne_zero.mpr one_ne_zero]
        · simp
      · obtain ⟨w, hwm⟩ := Finsupp.support_nonempty_iff.mpr hd0
        -- Since `weight w.1.1 ≤ 2 < 5`, pick `i : Fin 5` with `w.1.1 i = false`!
        obtain ⟨i, hi⟩ : ∃ i : Fin 5, w.1.1 i = false := by
          by_contra hall; push Not at hall
          have hwt5 : Cube.weight w.1.1 = 5 := by
            have hfilt : (Finset.univ.filter fun i : Fin 5 ↦ w.1.1 i = true) = Finset.univ := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              cases hvi : w.1.1 i
              · exact absurd hvi (hall i)
              · simp
            simp [Cube.weight, hfilt]
          have := w.2; omega
        obtain ⟨j, c, hEq⟩ := hhPoly_eq i
        rw [hEq, coeff_C_mul, coeff_sum]
        rw [Finset.sum_eq_zero, mul_zero]
        intro v _
        split_ifs with hv
        · rw [coeff_C_mul, coeff_X]
          have hne : Finsupp.single (⟨upperInit i v (by omega), by rw [weight_upperInit]; omega⟩ : LowInit) (1 : ℕ) ≠ d := by
            intro heq
            have hw_pos : 0 < d w := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hwm)
            rw [← heq] at hw_pos
            have hw_eq : (⟨upperInit i v (by omega), by rw [weight_upperInit]; omega⟩ : LowInit) = w := by
              by_contra hne'
              rw [Finsupp.single_eq_of_ne (Ne.symm hne')] at hw_pos; omega
            have h1 := congrArg (fun u : LowInit ↦ u.1.1 i) hw_eq
            rw [upperInit_val_self, hi] at h1; exact Bool.false_ne_true h1.symm
          simp [hne]
        · simp
    rw [hH_const, hH0_eq, hhPoly_zero, map_zero, map_zero]
  refine ⟨hH_zero, fun i j hij ↦ ?_⟩
  have h1 := hcW_add_H i j hij
  rwa [hH_zero, mul_zero, add_zero] at h1

/-- **Main nonproportionality contradiction (`§§2–5`)**: if `layerPoly P = 0` and every
`rCoeff P n ≠ 0`, then `gCoeff P` is proportional to `hCoeff P` over `LayerFrac K`. -/
theorem gCoeff_proportional_of_fullTriple {P : MvPolynomial (Vertex 4) K}
    (h : QuadricCandidate P) (hF : layerPoly P = 0) (hr : ∀ n : Fin 4, rCoeff P n ≠ 0) :
    ∃ lam : LayerFrac K, ∀ v ∈ Finset.univ.erase top4V,
      gCoeff P v = lam * kToE (hCoeff P v) := by
  have hQ := h.isQuadric
  obtain ⟨hA, hB⟩ := layerA_and_layerB_eq_zero_of_layerPoly_eq_zero hQ hF
  by_contra hnonprop
  let E := LayerFrac K
  let rE : Fin 4 → E := fun n ↦ kToE (rCoeff P n)
  let sE : Fin 4 → Fin 4 → E := fun a b ↦ kToE (sCoeff P a b)
  have hrE : ∀ n : Fin 4, rE n ≠ 0 := fun n ↦ mt (kToE_eq_zero_iff _).mp (hr n)
  have hrE_sum : ∑ n : Fin 4, rE n = 0 := by
    simp only [rE, ← map_sum, sum_rCoeff_eq_zero_of_layerA_zero hQ hA, map_zero]
  have hMA := multiAffine4_polyFn h.multiAffine
  have hLne : ∀ j : Fin 5, lowerA4 (polyFn P) j ≠ 0 :=
    lowerA4_ne_zero_of_consistent5 hMA h.consistent
  have hcross_φ : ∀ i j : Fin 5,
      perturbHom (upperB4 (polyFn P) i) * perturbHom (upperA4 (polyFn P) j) =
      perturbHom (upperB4 (polyFn P) j) * perturbHom (upperA4 (polyFn P) i) := fun i j ↦ by
    rw [← map_mul, ← map_mul,
      sub_eq_zero.mp (crossPoly4_eq_zero_of_consistent5 hMA h.consistent i j)]
  obtain ⟨hs_zero, Lval, ellMinus, hCval, hg_lagW3⟩ := fullTriple_step1_2 h hF hr hnonprop
  -- Step 3: Define `gammaForm i := betaForm P i - C ellMinus * aForm P i` (pure low-coordinate, nonzero!),
  -- and take `coeff 9` of `G_i * perturbHom (upperA4 j) = G_j * perturbHom (upperA4 i)`!
  let gammaForm : Fin 5 → DevPoly K := fun i ↦ betaForm P i - MvPolynomial.C ellMinus * aForm P i
  have hgamma_low : ∀ i : Fin 5, gammaForm i =
      ∑ v : Vertex 4,
        if hv : Cube.weight v ≤ 2 then
          MvPolynomial.C (gCoeff P v - ellMinus * kToE (hCoeff P v)) *
            MvPolynomial.X (lowerInit i v (fun h ↦ by subst h; simp [top4V, weight] at hv))
        else 0 := by
    intro i
    simp only [gammaForm, betaForm, aForm, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rcases vertex4_cases v with hle | ⟨m, rfl⟩ | rfl
    · have hvne : v ≠ top4V := fun h ↦ by subst h; simp [top4V, weight] at hle
      simp only [hvne, hle, dite_false, dite_true]
      rw [← mul_assoc, ← map_mul, ← sub_mul, ← map_sub]
    · have hne : lagW3 m ≠ top4V := lagW3_ne_top4V m
      have hgt : ¬ Cube.weight (lagW3 m) ≤ 2 := by rw [weight_lagW3]; omega
      simp only [hne, hgt, dite_false]
      rw [← mul_assoc, ← map_mul, ← sub_mul, ← map_sub]
      change MvPolynomial.C (gCoeff P (lagW3 m) - ellMinus * rE m) * _ = 0
      rw [hg_lagW3 m, sub_self, map_zero, zero_mul]
    · have hgt : ¬ Cube.weight (top4V : Vertex 4) ≤ 2 := by simp [top4V, weight]
      simp [hgt]
  have hgamma_ne : ∀ i : Fin 5, gammaForm i ≠ 0 := by
    intro i h0
    apply hnonprop
    refine ⟨ellMinus, fun v hv ↦ ?_⟩
    have hvne : v ≠ top4V := (Finset.mem_erase.mp hv).1
    have h1 := congrArg (fun p : DevPoly K ↦ p.coeff (Finsupp.single (lowerInit i v hvne) 1)) h0
    rw [coeff_sub, coeff_C_mul, coeff_betaForm_lowerInit P i hvne, coeff_aForm_lowerInit P i hvne,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
    exact sub_eq_zero.mp h1
  let d'Form : Fin 5 → DevPoly K := fun i ↦ (perturbHom (upperLow P i)).coeff 1
  let KForm : Fin 5 → DevPoly K := fun i ↦
    d'Form i - MvPolynomial.C Lval * uSlopeForm P i -
      MvPolynomial.C ellMinus * ∑ j ∈ Finset.univ.erase i, cForm P i j
  let D'poly : Fin 5 → DevPoly K := fun i ↦
    ∑ j ∈ Finset.univ.erase i,
      MvPolynomial.C (rE (dIdx i j)) * gammaForm j * ∏ l ∈ (Finset.univ.erase i).erase j, aForm P l
  let R'num : Fin 5 → DevPoly K := fun i ↦
    KForm i * (∏ l ∈ Finset.univ.erase i, aForm P l) -
      ∑ j ∈ Finset.univ.erase i,
        cForm P i j * gammaForm j * ∏ l ∈ (Finset.univ.erase i).erase j, aForm P l
  have hR'D' : ∀ i j : Fin 5, R'num i * D'poly j = R'num j * D'poly i :=
    fullTriple_step3 hQ hA hB hLne hcross_φ hs_zero Lval ellMinus hCval
  -- Step 4: Map into `R_w = TriplePoly K = MvPolynomial TripleInit (LowFrac K)` via `splitHom`!
  let ιEtoF : E →+* LowFrac K :=
    (algebraMap (MvPolynomial LowInit E) (LowFrac K)).comp MvPolynomial.C
  have hιEtoF_inj : Function.Injective ιEtoF :=
    (IsFractionRing.injective (MvPolynomial LowInit E) (LowFrac K)).comp (MvPolynomial.C_injective LowInit E)
  let aW : Fin 5 → TriplePoly K := fun i ↦ splitHom (aForm P i)
  let cW : Fin 5 → Fin 5 → TriplePoly K := fun i j ↦ splitHom (cForm P i j)
  let KW : Fin 5 → TriplePoly K := fun i ↦ splitHom (KForm i)
  let DW : Fin 5 → TriplePoly K := fun i ↦ splitHom (D'poly i)
  let RW : Fin 5 → TriplePoly K := fun i ↦ splitHom (R'num i)
  -- Each `splitHom (gammaForm i)` is a NONZERO CONSTANT `C (γF i)` in `TriplePoly K`!
  let γPoly : Fin 5 → MvPolynomial LowInit E := fun i ↦
    ∑ v : Vertex 4,
      if hv : Cube.weight v ≤ 2 then
        MvPolynomial.C (gCoeff P v - ellMinus * kToE (hCoeff P v)) *
          MvPolynomial.X ⟨lowerInit i v (fun h ↦ by subst h; simp [top4V, weight] at hv), by
            rw [weight_lowerInit]; exact hv⟩
      else 0
  let γF : Fin 5 → LowFrac K := fun i ↦ algebraMap (MvPolynomial LowInit E) (LowFrac K) (γPoly i)
  have hgamma_split : ∀ i : Fin 5, splitHom (gammaForm i) = MvPolynomial.C (γF i) := by
    intro i
    dsimp only [γF, γPoly]
    rw [hgamma_low i, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs with hv
    · have hle : Cube.weight (lowerInit i v (fun h ↦ by subst h; simp [top4V, weight] at hv)).1 ≤ 2 := by
        rw [weight_lowerInit]; exact hv
      rw [map_mul, splitHom_C, splitHom_X_low _ hle, map_mul, map_mul]
    · simp
  have hγF_ne : ∀ i : Fin 5, γF i ≠ 0 := by
    intro i h0
    apply hgamma_ne i
    apply splitHom_injective
    rw [hgamma_split i, h0, map_zero, map_zero]
  -- Total degree ≤ 1 and triple-variable coefficients of `aW i`, `cW i j`, `KW i`!
  have hsplit_deg_le : ∀ f : DevPoly K, f.totalDegree ≤ 1 → (splitHom f).totalDegree ≤ 1 := by
    intro f hf
    rw [f.as_sum, map_sum]
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd ↦ ?_)
    have hsum_le : d.sum (fun _ e ↦ e) ≤ 1 := (le_totalDegree hd).trans hf
    rw [MvPolynomial.monomial_eq, map_mul, splitHom_C, map_finsuppProd]
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    refine (Finset.sum_le_sum fun w _ ↦ ?_).trans hsum_le
    dsimp only
    rw [map_pow]
    refine (totalDegree_pow _ _).trans ?_
    by_cases hw : Cube.weight w.1 = 3
    · rw [splitHom_X_triple w hw, totalDegree_X, mul_one]
    · rw [splitHom_X_low w (by have := w.2; omega), totalDegree_C, mul_zero]; exact Nat.zero_le _
  have haW_deg : ∀ i : Fin 5, (aW i).totalDegree ≤ 1 := fun i ↦
    hsplit_deg_le _ ((aForm_isHomogeneous P i).totalDegree_le)
  have hcW_deg : ∀ i j : Fin 5, (cW i j).totalDegree ≤ 1 := fun i j ↦
    hsplit_deg_le _ ((cForm_isHomogeneous P i j).totalDegree_le)
  have hKW_deg : ∀ i : Fin 5, (KW i).totalDegree ≤ 1 := by
    intro i
    refine hsplit_deg_le _ ?_
    have hd'_deg : (d'Form i).totalDegree ≤ 1 := by
      rw [show d'Form i = (perturbHom (upperLow P i)).coeff 1 from rfl,
        coeff_one_perturbHom_upperLow P i]
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun v _ ↦ ?_)
      split_ifs
      · exact (totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X])
      · simp
    have hu_deg : (uSlopeForm P i).totalDegree ≤ 1 := by
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun v _ ↦ ?_)
      split_ifs
      · exact (totalDegree_mul _ _).trans (by simp [totalDegree_C, totalDegree_X])
      · simp
    have hc_sum_deg : (∑ j ∈ Finset.univ.erase i, cForm P i j).totalDegree ≤ 1 :=
      (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ ↦ (cForm_isHomogeneous P i j).totalDegree_le)
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le hd'_deg
      ((totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hu_deg))))
      ((totalDegree_mul _ _).trans (by rw [totalDegree_C, zero_add]; exact hc_sum_deg)))
  -- Triple-variable coefficient of `splitHom f` for linear `f`:
  have hsplit_coeff_triple : ∀ (f : DevPoly K), f.totalDegree ≤ 1 →
      ∀ (w : TripleInit), (splitHom f).coeff (Finsupp.single w 1) =
        ιEtoF (f.coeff (Finsupp.single w.1 1)) := by
    intro f hf ⟨w, hw3⟩
    conv_lhs => rw [f.as_sum, map_sum, coeff_sum]
    have hterm : ∀ d ∈ f.support,
        (splitHom (monomial d (f.coeff d))).coeff (Finsupp.single (⟨w, hw3⟩ : TripleInit) 1) =
          if d = Finsupp.single w 1 then ιEtoF (f.coeff d) else 0 := by
      intro d hd
      have hsum_le : ∑ x ∈ d.support, d x ≤ 1 := (le_totalDegree hd).trans hf
      by_cases hd0 : d = 0
      · subst hd0
        have hne1 : (0 : InitialVertex 4 →₀ ℕ) ≠ Finsupp.single w 1 :=
          (Finsupp.single_ne_zero.mpr one_ne_zero).symm
        have hne2 : (0 : TripleInit →₀ ℕ) ≠ Finsupp.single (⟨w, hw3⟩ : TripleInit) 1 :=
          (Finsupp.single_ne_zero.mpr one_ne_zero).symm
        simp [monomial_zero', hne1, hne2]
      · obtain ⟨u, rfl⟩ : ∃ u, d = Finsupp.single u 1 := by
          obtain ⟨u, hum⟩ := Finsupp.support_nonempty_iff.mpr hd0
          have hpos : 0 < d u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hum)
          have hle := Finset.single_le_sum (f := fun x ↦ d x) (fun _ _ ↦ Nat.zero_le _) hum
          have hu1 : d u = 1 := by omega
          refine ⟨u, ?_⟩
          ext x
          by_cases hxu : x = u
          · subst hxu; simp [hu1]
          · rw [Finsupp.single_eq_of_ne hxu]
            by_contra hxz
            have hxm : x ∈ d.support := Finsupp.mem_support_iff.mpr hxz
            have hpair := Finset.add_le_sum (s := d.support) (f := fun y ↦ d y)
              (fun _ _ ↦ Nat.zero_le _) hum hxm (Ne.symm hxu)
            have hxpos : 0 < d x := Nat.pos_of_ne_zero hxz
            omega
        rw [← C_mul_X_eq_monomial, map_mul, splitHom_C]
        by_cases hu3 : Cube.weight u.1 = 3
        · rw [splitHom_X_triple u hu3, coeff_C_mul, coeff_X]
          by_cases huw : u = w
          · subst huw; simp [ιEtoF]; rfl
          · have h1 : (⟨u, hu3⟩ : TripleInit) ≠ ⟨w, hw3⟩ := fun h ↦ huw (congrArg Subtype.val h)
            have hne1 : Finsupp.single (⟨u, hu3⟩ : TripleInit) (1 : ℕ) ≠ Finsupp.single (⟨w, hw3⟩ : TripleInit) 1 := fun h ↦
              h1 (by have := congrArg (fun g : TripleInit →₀ ℕ ↦ g ⟨w, hw3⟩) h; simp [h1] at this)
            have hne2 : Finsupp.single u (1 : ℕ) ≠ Finsupp.single w 1 := fun h ↦
              huw (by have := congrArg (fun g : InitialVertex 4 →₀ ℕ ↦ g w) h; simp [huw] at this)
            simp [hne1, hne2]
        · rw [splitHom_X_low u (by have := u.2; omega), ← map_mul, coeff_C]
          have hne1 : (0 : TripleInit →₀ ℕ) ≠ Finsupp.single (⟨w, hw3⟩ : TripleInit) 1 :=
            (Finsupp.single_ne_zero.mpr one_ne_zero).symm
          have huw : u ≠ w := fun h ↦ hu3 (h ▸ hw3)
          have hne2 : Finsupp.single u (1 : ℕ) ≠ Finsupp.single w 1 := fun h ↦
            huw (by have := congrArg (fun g : InitialVertex 4 →₀ ℕ ↦ g w) h; simp [huw] at this)
          simp [hne1, hne2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · rw [notMem_support_iff.mp hmem, map_zero]
  let missPairT : ∀ {i j : Fin 5}, i ≠ j → TripleInit := fun {i j} hij ↦
    ⟨missPair i j hij, weight_missPair hij⟩
  have haW_miss : ∀ {i j : Fin 5} (hij : i ≠ j),
      (aW i).coeff (Finsupp.single (missPairT hij) 1) = ιEtoF (rE (dIdx i j)) := by
    intro i j hij
    rw [hsplit_coeff_triple _ ((aForm_isHomogeneous P i).totalDegree_le), coeff_aForm_missPair P hij]
  have haW_true : ∀ (i : Fin 5) (w : TripleInit), w.1.1 i = true →
      (aW i).coeff (Finsupp.single w 1) = 0 := by
    intro i w hw
    rw [hsplit_coeff_triple _ ((aForm_isHomogeneous P i).totalDegree_le),
      coeff_aForm_of_val_true P i hw, map_zero]
  have hcW_false : ∀ (i j : Fin 5) (w : TripleInit), w.1.1 i = false →
      (cW i j).coeff (Finsupp.single w 1) = 0 := by
    intro i j w hw
    rw [hsplit_coeff_triple _ ((cForm_isHomogeneous P i j).totalDegree_le),
      coeff_cForm_of_val_false P i j hw, map_zero]
  have haW_prime : ∀ i : Fin 5, Prime (aW i) := by
    intro i
    refine prime_of_totalDegree_le_one (haW_deg i) (y := missPairT (Ne.symm (Fin.succAbove_ne i 0))) ?_
    rw [haW_miss, dIdx_succAbove]
    exact mt (map_eq_zero_iff ιEtoF hιEtoF_inj).mp (hrE 0)
  have haW_not_dvd : ∀ {i j : Fin 5}, i ≠ j → ¬ aW i ∣ aW j := by
    intro i j hij hdvd
    obtain ⟨c, hc0, hc⟩ := eq_C_mul_of_prime_dvd_deg_le_one (haW_prime i) (haW_deg i) (haW_deg j)
      (haW_prime j).ne_zero hdvd
    -- Pick `m ≠ i, j`! On `missPair i m`, `aW i` has `rE (dIdx i m) ≠ 0` while `aW j` has `0`!
    obtain ⟨m, hmi, hmj⟩ : ∃ m : Fin 5, m ≠ i ∧ m ≠ j := by
      have hne : ({i, j} : Finset (Fin 5)) ≠ Finset.univ := fun h ↦ by
        have hle := Finset.card_insert_le i {j}
        rw [h, Finset.card_univ, Fintype.card_fin] at hle; simp at hle
      obtain ⟨m, hm⟩ : ∃ m : Fin 5, m ∉ ({i, j} : Finset (Fin 5)) := by
        by_contra hall; push Not at hall; exact hne (Finset.eq_univ_iff_forall.mpr hall)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      exact ⟨m, hm.1, hm.2⟩
    have h1 := congrArg (fun p : TriplePoly K ↦ p.coeff (Finsupp.single (missPairT (Ne.symm hmi)) 1)) hc
    rw [haW_true j _ (missPair_val_of_ne (Ne.symm hmi) (Ne.symm hij) hmj.symm), coeff_C_mul,
      haW_miss (Ne.symm hmi)] at h1
    exact (mul_ne_zero hc0 (mt (map_eq_zero_iff ιEtoF hιEtoF_inj).mp (hrE _))) h1.symm
  -- Also `DW i` expands in `TriplePoly K` and is nonzero!
  have hDW_eq : ∀ i : Fin 5, DW i =
      ∑ j ∈ Finset.univ.erase i,
        MvPolynomial.C (ιEtoF (rE (dIdx i j)) * γF j) * ∏ l ∈ (Finset.univ.erase i).erase j, aW l := by
    intro i
    simp only [DW, D'poly, map_sum, map_mul, map_prod, hgamma_split]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [splitHom_C]; rfl
  have hRW_eq : ∀ i : Fin 5, RW i =
      KW i * (∏ l ∈ Finset.univ.erase i, aW l) -
        ∑ j ∈ Finset.univ.erase i,
          cW i j * MvPolynomial.C (γF j) * ∏ l ∈ (Finset.univ.erase i).erase j, aW l := by
    intro i
    simp only [RW, R'num, map_sub, map_mul, map_sum, map_prod, hgamma_split]; rfl
  have hDW_not_dvd_aW : ∀ {i j : Fin 5}, i ≠ j → ¬ aW j ∣ DW i := by
    intro i j hij hdvd
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    rw [hDW_eq i, ← Finset.add_sum_erase _ _ hj_mem] at hdvd
    have htail : aW j ∣ ∑ k ∈ (Finset.univ.erase i).erase j,
        MvPolynomial.C (ιEtoF (rE (dIdx i k)) * γF k) * ∏ l ∈ (Finset.univ.erase i).erase k, aW l :=
      Finset.dvd_sum fun k hk ↦ dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm (Finset.mem_erase.mp hk).1, hj_mem⟩)) _
    have hterm : aW j ∣ MvPolynomial.C (ιEtoF (rE (dIdx i j)) * γF j) *
        ∏ l ∈ (Finset.univ.erase i).erase j, aW l := by
      have := dvd_sub hdvd htail; rwa [add_sub_cancel_right] at this
    have hc_ne : ιEtoF (rE (dIdx i j)) * γF j ≠ 0 :=
      mul_ne_zero (mt (map_eq_zero_iff ιEtoF hιEtoF_inj).mp (hrE _)) (hγF_ne j)
    have hprod : aW j ∣ ∏ l ∈ (Finset.univ.erase i).erase j, aW l :=
      ((haW_prime j).dvd_or_dvd hterm).resolve_left fun h0 ↦
        (haW_prime j).not_isUnit (isUnit_of_dvd_unit h0 ((isUnit_iff_ne_zero.mpr hc_ne).map MvPolynomial.C))
    obtain ⟨l, hl, hjl⟩ := ((haW_prime j).dvd_finsetProd_iff aW).mp hprod
    exact haW_not_dvd (Ne.symm (Finset.mem_erase.mp hl).1) hjl
  have hDW_ne : ∀ i : Fin 5, DW i ≠ 0 := by
    intro i h0
    have hj : (if i = 0 then (1 : Fin 5) else 0) ≠ i := by fin_cases i <;> decide
    exact hDW_not_dvd_aW (Ne.symm hj) (by rw [h0]; exact dvd_zero _)
  -- Step 5: UFD pole removal in `TriplePoly K`!
  have hRWDW : ∀ i j : Fin 5, RW i * DW j = RW j * DW i := fun i j ↦ by
    simp only [RW, DW, ← map_mul, hR'D' i j]
  obtain ⟨Hnum, Hden, hHden_ne, hRH0, hcop⟩ :=
    exists_coprime_pair (RW 0) (DW 0) (hDW_ne 0)
  have hRH : ∀ i : Fin 5, RW i * Hden = Hnum * DW i := by
    intro i
    have h1 : (RW i * Hden) * DW 0 = (Hnum * DW i) * DW 0 := by
      calc RW i * Hden * DW 0 = (RW i * DW 0) * Hden := by ring
        _ = (RW 0 * DW i) * Hden := by rw [hRWDW i 0]
        _ = (RW 0 * Hden) * DW i := by ring
        _ = (Hnum * DW 0) * DW i := by rw [hRH0]
        _ = Hnum * DW i * DW 0 := by ring
    exact mul_right_cancel₀ (hDW_ne 0) h1
  have hHden_unit : IsUnit Hden :=
    fullTriple_step5_Hden_isUnit hr aW DW RW γF hγF_ne haW_deg haW_miss haW_true haW_prime hDW_eq hDW_not_dvd_aW Hnum Hden hHden_ne hRH hcop
  -- Step 6: Extract `H ∈ TriplePoly K` with `RW i = H * DW i`, prove `totalDegree H ≤ 1`!
  obtain ⟨u, hu_ne, hHden_C⟩ : ∃ u : LowFrac K, u ≠ 0 ∧ Hden = MvPolynomial.C u := by
    have hdeg0 : Hden.totalDegree = 0 := by
      obtain ⟨inv, hinv⟩ := isUnit_iff_exists_inv.mp hHden_unit
      have hm := totalDegree_mul_of_isDomain hHden_ne (right_ne_zero_of_mul (hinv.symm ▸ one_ne_zero))
      rw [hinv, totalDegree_one] at hm; omega
    have hC := totalDegree_eq_zero_iff_eq_C.mp hdeg0
    exact ⟨Hden.coeff 0, fun h0 ↦ hHden_ne (by rw [hC, h0, map_zero]), hC⟩
  let H : TriplePoly K := MvPolynomial.C u⁻¹ * Hnum
  have hRH_all : ∀ i : Fin 5, RW i = H * DW i := fun i ↦ by
    have h1 := hRH i; rw [hHden_C] at h1
    calc RW i = MvPolynomial.C u⁻¹ * (RW i * MvPolynomial.C u) := by
          rw [mul_comm (RW i), ← mul_assoc, ← map_mul, inv_mul_cancel₀ hu_ne, map_one, one_mul]
      _ = MvPolynomial.C u⁻¹ * (Hnum * DW i) := by rw [h1]
      _ = H * DW i := by simp only [H]; ring
  -- Residue at `aW j`: `aW j ∣ cW i j + C (ιEtoF (rE (dIdx i j))) * H` for all `i ≠ j`!
  have hres_dvd : ∀ i j : Fin 5, i ≠ j →
      aW j ∣ cW i j + MvPolynomial.C (ιEtoF (rE (dIdx i j))) * H := by
    intro i j hij
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    have hrearr : KW i * (∏ l ∈ Finset.univ.erase i, aW l) =
        ∑ m ∈ Finset.univ.erase i,
          (cW i m + MvPolynomial.C (ιEtoF (rE (dIdx i m))) * H) * MvPolynomial.C (γF m) *
            ∏ l ∈ (Finset.univ.erase i).erase m, aW l := by
      have h1 := hRH_all i
      rw [hRW_eq i, hDW_eq i, Finset.mul_sum] at h1
      have h2 : ∑ m ∈ Finset.univ.erase i,
          (cW i m + MvPolynomial.C (ιEtoF (rE (dIdx i m))) * H) * MvPolynomial.C (γF m) *
            ∏ l ∈ (Finset.univ.erase i).erase m, aW l =
          (∑ m ∈ Finset.univ.erase i, cW i m * MvPolynomial.C (γF m) *
            ∏ l ∈ (Finset.univ.erase i).erase m, aW l) +
          ∑ m ∈ Finset.univ.erase i, H * (MvPolynomial.C (ιEtoF (rE (dIdx i m)) * γF m) *
            ∏ l ∈ (Finset.univ.erase i).erase m, aW l) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ by rw [map_mul]; ring
      rw [h2]; linear_combination h1
    rw [← Finset.add_sum_erase _ _ hj_mem] at hrearr
    have hlhs_dvd : aW j ∣ KW i * ∏ l ∈ Finset.univ.erase i, aW l :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hj_mem) _
    have htail_dvd : aW j ∣ ∑ m ∈ (Finset.univ.erase i).erase j,
        (cW i m + MvPolynomial.C (ιEtoF (rE (dIdx i m))) * H) * MvPolynomial.C (γF m) *
          ∏ l ∈ (Finset.univ.erase i).erase m, aW l :=
      Finset.dvd_sum fun m hm ↦ dvd_mul_of_dvd_right
        (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨Ne.symm (Finset.mem_erase.mp hm).1, hj_mem⟩)) _
    have hterm_dvd : aW j ∣ (cW i j + MvPolynomial.C (ιEtoF (rE (dIdx i j))) * H) *
        MvPolynomial.C (γF j) * ∏ l ∈ (Finset.univ.erase i).erase j, aW l := by
      have := dvd_sub (hrearr ▸ hlhs_dvd) htail_dvd
      rwa [add_sub_cancel_right] at this
    have hnot_prod : ¬ aW j ∣ ∏ l ∈ (Finset.univ.erase i).erase j, aW l := fun hdp ↦ by
      obtain ⟨l, hl, hjl⟩ := ((haW_prime j).dvd_finsetProd_iff aW).mp hdp
      exact haW_not_dvd (Ne.symm (Finset.mem_erase.mp hl).1) hjl
    have h1 := ((haW_prime j).dvd_or_dvd hterm_dvd).resolve_right hnot_prod
    have hγ_unit : IsUnit (MvPolynomial.C (γF j) : TriplePoly K) :=
      (isUnit_iff_ne_zero.mpr (hγF_ne j)).map MvPolynomial.C
    exact ((haW_prime j).dvd_or_dvd h1).resolve_right fun h0 ↦
      (haW_prime j).not_isUnit (isUnit_of_dvd_unit h0 hγ_unit)
  -- Show `H.totalDegree ≤ 1`: first bound `H.totalDegree ≤ 2`, then use 3 distinct primes `alphaW 0, 1, 2`!
  have hH_deg_le1 : H.totalDegree ≤ 1 :=
    fullTriple_step6_H_deg_le1 hr aW KW DW RW cW γF H hγF_ne haW_deg hcW_deg hKW_deg haW_miss haW_true haW_prime hDW_eq hRW_eq hDW_ne hRH_all hres_dvd
  -- Step 7: From `totalDegree H ≤ 1`, deduce `H = 0` and `∀ i ≠ j, cW i j = 0`!
  obtain ⟨hH_zero, hcW_zero⟩ : H = 0 ∧ ∀ i j : Fin 5, i ≠ j → cW i j = 0 :=
    fullTriple_step7_H_zero hr aW H haW_deg hcW_deg haW_miss haW_true hcW_false haW_prime hres_dvd hH_deg_le1
  -- Step 8: `H = 0` → `cForm P i j = 0`, `KW i = 0`, hence `gCoeff = c₀ * hCoeff`, contradicting `hnonprop`!
  have hcForm_zero : ∀ i j : Fin 5, i ≠ j → cForm P i j = 0 := fun i j hij ↦ by
    apply splitHom_injective
    rw [map_zero]
    exact hcW_zero i j hij
  have hquad_tri_low : ∀ (n : Fin 4), ∀ v ∈ lowVerts, quadCoeff P (lagW3 n) v = 0 := by
    intro n v hv
    have hvle : Cube.weight v ≤ 2 := (Finset.mem_filter.mp hv).2
    let i : Fin 5 := 0
    let j : Fin 5 := i.succAbove n
    have hij : i ≠ j := Ne.symm (Fin.succAbove_ne i n)
    have h1 := congrArg (fun p : DevPoly K ↦ p.coeff (Finsupp.single (upperInit i v hvle) 1))
      (hcForm_zero i j hij)
    rw [cForm, coeff_sum, Finset.sum_eq_single v] at h1
    · simp only [hvle, dite_true, coeff_C_mul, coeff_X, ite_true, mul_one,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
      exact (kToE_eq_zero_iff _).mp h1
    · intro u _ huv
      split_ifs with hule
      · rw [coeff_C_mul, coeff_X]
        have hne : upperInit i u hule ≠ upperInit i v hvle := fun heq ↦ huv (upperInit_injective i hule hvle heq)
        have hne' : Finsupp.single (upperInit i u hule) (1 : ℕ) ≠ Finsupp.single (upperInit i v hvle) 1 := fun heq ↦
          hne (by have := congrArg (fun f : InitialVertex 4 →₀ ℕ ↦ f (upperInit i v hvle)) heq; simp [hne] at this)
        simp [hne']
      · simp
    · intro h; exact absurd (Finset.mem_univ v) h
  -- Hence `Cpoly P n = C (linCoeff P (lagW3 n))`, so `Lval = ellMinus = kToE c₀`!
  let c₀ : K := (rCoeff P 0)⁻¹ * linCoeff P (lagW3 0)
  have hCpoly0_const : Cpoly P 0 = C (linCoeff P (lagW3 0)) := by
    simp only [Cpoly]
    have hsum0 : (∑ v : Vertex 4, if hv : Cube.weight v ≤ 2 then
        C (quadCoeff P (lagW3 0) v) * X (⟨Cube.weight v + 1, by omega⟩ : Fin 4) else 0) = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by
        split_ifs with hv
        · rw [hquad_tri_low 0 v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩), map_zero, zero_mul]
        · rfl
    rw [hsum0, add_zero]
  have hLval_c0 : Lval = kToE c₀ := by
    apply mul_right_cancel₀ (hrE 0)
    rw [← hCval 0, ← algebraMap_Cpoly, hCpoly0_const]
    simp only [rE, c₀, kToE, RingHom.comp_apply, map_mul]
    rw [mul_comm (algebraMap _ _ (C (rCoeff P 0)⁻¹)), mul_assoc, ← map_mul, ← C_mul,
      inv_mul_cancel₀ (hr 0), map_one, map_one, mul_one]
  have hellMinus_c0 : ellMinus = kToE c₀ := by
    have hg0_const : gPoly P (lagW3 0) = C (linCoeff P (lagW3 0)) := by
      rw [gPoly]
      have hsum0 : (∑ w : Vertex 4, if hw : w = top4V then (0 : MvPolynomial (Fin 4) K) else
          C (quadCoeff P (lagW3 0) w) * X ⟨Cube.weight w, by
            have hle := Cube.CountingCompletion.weight_le w
            have h4 : Cube.weight w ≠ 4 := fun h ↦ hw ((weight_eq_four_iff w).mp h)
            omega⟩) = 0 :=
        Finset.sum_eq_zero fun w _ ↦ by
          rcases vertex4_cases w with hle | ⟨m, rfl⟩ | rfl
          · have hne : w ≠ top4V := fun h ↦ by subst h; simp [top4V, weight] at hle
            simp only [hne, dite_false, hquad_tri_low 0 w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hle⟩),
              map_zero, zero_mul]
          · have hne : lagW3 m ≠ top4V := lagW3_ne_top4V m
            have hs0 : quadCoeff P (lagW3 0) (lagW3 m) = 0 := hs_zero 0 m
            simp only [hne, dite_false, hs0, map_zero, zero_mul]
          · simp
      rw [hsum0, add_zero]
    apply mul_right_cancel₀ (hrE 0)
    rw [← hg_lagW3 0, gCoeff, hg0_const]
    simp only [rE, c₀, kToE, RingHom.comp_apply, map_mul]
    rw [mul_comm (algebraMap _ _ (C (rCoeff P 0)⁻¹)), mul_assoc, ← map_mul, ← C_mul,
      inv_mul_cancel₀ (hr 0), map_one, map_one, mul_one]
  -- From `H = 0` and `cW 0 j = 0`, `RW 0 = 0`, so `KW 0 * ∏_{l ≠ 0} aW l = 0`, hence `d'Form 0 = C (kToE c₀) * uSlopeForm P 0`!
  have hK0_zero : KForm 0 = 0 := by
    apply splitHom_injective
    rw [map_zero]
    have h1 := hRH_all 0
    rw [hH_zero, zero_mul, hRW_eq 0] at h1
    have hsum0 : (∑ j ∈ Finset.univ.erase (0 : Fin 5),
        cW 0 j * MvPolynomial.C (γF j) * ∏ l ∈ (Finset.univ.erase (0 : Fin 5)).erase j, aW l) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        have h0j : (0 : Fin 5) ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
        simp [cW, hcForm_zero 0 j h0j]
    rw [hsum0, sub_zero] at h1
    have hprod_ne : (∏ l ∈ Finset.univ.erase (0 : Fin 5), aW l) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun l _ ↦ (haW_prime l).ne_zero
    exact (mul_eq_zero.mp h1).resolve_right hprod_ne
  have hd'0_eq : d'Form 0 = MvPolynomial.C (kToE c₀) * uSlopeForm P 0 := by
    have hsum0 : (∑ j ∈ Finset.univ.erase (0 : Fin 5), cForm P 0 j) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ hcForm_zero 0 j (Ne.symm (Finset.mem_erase.mp hj).1)
    simp only [KForm, hsum0, mul_zero, sub_zero, hLval_c0] at hK0_zero
    exact sub_eq_zero.mp hK0_zero
  -- Compare coeff of `upperInit 0 v` for every `v ∈ lowVerts`: `dShiftPoly P v = C (c₀ * hCoeff P v)`!
  have hg_low_eq : ∀ v ∈ lowVerts, gCoeff P v = kToE c₀ * kToE (hCoeff P v) := by
    intro v hv
    have hvle : Cube.weight v ≤ 2 := (Finset.mem_filter.mp hv).2
    have hdShift_eq : dShiftPoly P v = C (c₀ * hCoeff P v) := by
      apply IsFractionRing.injective (MvPolynomial (Fin 4) K) E
      have h1 := congrArg (fun p : DevPoly K ↦ p.coeff (Finsupp.single (upperInit 0 v hvle) 1)) hd'0_eq
      rw [show d'Form 0 = (perturbHom (upperLow P 0)).coeff 1 from rfl,
        coeff_one_perturbHom_upperLow P 0, coeff_sum, Finset.sum_eq_single v] at h1
      · rw [coeff_C_mul, uSlopeForm, coeff_sum, Finset.sum_eq_single v] at h1
        · simp only [hvle, dite_true, coeff_C_mul, coeff_X, ite_true, mul_one] at h1
          rw [h1]; simp only [c₀, kToE, RingHom.comp_apply, map_mul]; rfl
        · intro u _ huv
          split_ifs with hule
          · rw [coeff_C_mul, coeff_X]
            have hne : upperInit 0 u hule ≠ upperInit 0 v hvle := fun heq ↦ huv (upperInit_injective 0 hule hvle heq)
            have hne' : Finsupp.single (upperInit 0 u hule) (1 : ℕ) ≠ Finsupp.single (upperInit 0 v hvle) 1 := fun heq ↦
              hne (by have := congrArg (fun f : InitialVertex 4 →₀ ℕ ↦ f (upperInit 0 v hvle)) heq; simp [hne] at this)
            simp [hne']
          · simp
        · intro h; exact absurd (Finset.mem_univ v) h
      · intro u _ huv
        split_ifs with hule
        · rw [coeff_C_mul, coeff_X]
          have hne : upperInit 0 u hule ≠ upperInit 0 v hvle := fun heq ↦ huv (upperInit_injective 0 hule hvle heq)
          have hne' : Finsupp.single (upperInit 0 u hule) (1 : ℕ) ≠ Finsupp.single (upperInit 0 v hvle) 1 := fun heq ↦
            hne (by have := congrArg (fun f : InitialVertex 4 →₀ ℕ ↦ f (upperInit 0 v hvle)) heq; simp [hne] at this)
          simp [hne']
        · simp
      · intro h; exact absurd (Finset.mem_univ v) h
    -- Relate `gPoly P v` to `unshift (dShiftPoly P v)`!
    have hpderiv_low : pderiv v (lowPart P) =
        C (linCoeff P v) + ∑ w ∈ lowVerts, C (quadCoeff P v w) * X w := by
      have hv_not_top : v ≠ top4V := fun h ↦ by
        subst h; have := (Finset.mem_filter.mp hv).2; simp [top4V, weight] at this
      have hpd_P := pderiv_eq_of_isQuadric hQ v
      conv_lhs at hpd_P => rw [eq_topSlope_add_topFree hQ, topFree_eq_split hQ]
      -- Specialize `X top4V ↦ 0` and `X (lagW3 n) ↦ 0` on both sides!
      let killHigh : MvPolynomial (Vertex 4) K →ₐ[K] MvPolynomial (Vertex 4) K :=
        MvPolynomial.aeval (fun w : Vertex 4 ↦ if Cube.weight w ≤ 2 then X w else 0)
      have hkill_low : ∀ q : MvPolynomial (Vertex 4) K, (∀ w ∈ q.vars, Cube.weight w ≤ 2) →
          killHigh q = q := by
        intro q hqv
        have : killHigh q = AlgHom.id K (MvPolynomial (Vertex 4) K) q :=
          algHom_congr_of_vars fun w hw ↦ by simp [killHigh, hqv w hw]
        simpa using this
      have hpd_low_vars : ∀ w ∈ (pderiv v (lowPart P)).vars, Cube.weight w ≤ 2 := by
        intro w hw
        obtain ⟨d, hd, hwd⟩ := (mem_vars_iff_mem_support w).mp hw
        rw [mem_support_iff, coeff_pderiv] at hd
        have hcne : (lowPart P).coeff (d + Finsupp.single v 1) ≠ 0 := left_ne_zero_of_mul hd
        have hw' : w ∈ (d + Finsupp.single v 1).support :=
          Finsupp.mem_support_iff.mpr (by
            have := Finsupp.mem_support_iff.mp hwd
            rw [Finsupp.add_apply]; omega)
        exact (Finset.mem_filter.mp (lowPart_vars_subset' P ((mem_vars_iff_mem_support w).mpr
          ⟨d + Finsupp.single v 1, mem_support_iff.mpr hcne, hw'⟩))).2
      have h1 := congrArg killHigh hpd_P
      rw [map_add, map_add, map_add, map_add, map_add, map_add, Derivation.leibniz, smul_eq_mul,
        smul_eq_mul, pderiv_X, Pi.single_eq_of_ne (Ne.symm hv_not_top), mul_zero, add_zero, map_mul,
        show killHigh (X top4V) = 0 by simp [killHigh, top4V, weight], zero_mul, zero_add,
        hkill_low _ hpd_low_vars] at h1
      have htri1 : killHigh (pderiv v (∑ n : Fin 4, X (lagW3 n) * tripleLin P n)) = 0 := by
        rw [map_sum, map_sum]; refine Finset.sum_eq_zero fun n _ ↦ ?_
        have hvn : v ≠ lagW3 n := fun h ↦ by
          subst h; have := (Finset.mem_filter.mp hv).2; rw [weight_lagW3] at this; omega
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, pderiv_X, Pi.single_eq_of_ne (Ne.symm hvn),
          mul_zero, add_zero, map_mul, show killHigh (X (lagW3 n)) = 0 by simp [killHigh, weight_lagW3],
          zero_mul]
      have htri2 : killHigh (pderiv v (∑ n : Fin 4, ∑ m : Fin 4,
          if n < m then C (sCoeff P n m) * X (lagW3 n) * X (lagW3 m) else 0)) = 0 := by
        rw [map_sum, map_sum]; refine Finset.sum_eq_zero fun n _ ↦ ?_
        rw [map_sum, map_sum]; refine Finset.sum_eq_zero fun m _ ↦ ?_
        split_ifs <;> simp [hs_zero]
      rw [htri1, htri2, add_zero, add_zero] at h1
      rw [h1, map_add, map_sum]
      refine congrArg₂ (· + ·) (by simp [killHigh]) ?_
      symm
      refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_
      · intro w hw
        have hnot : ¬ Cube.weight w ≤ 2 := fun hle ↦
          (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hle⟩)
        simp [killHigh, hnot]
      · intro w hw
        have hle : Cube.weight w ≤ 2 := (Finset.mem_filter.mp hw).2
        simp [killHigh, hle]
    let unshift : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 4) K :=
      MvPolynomial.aeval (fun k : Fin 4 ↦
        if hk : 0 < k.1 then MvPolynomial.X ⟨k.1 - 1, by omega⟩ else 0)
    have hg_eq_un : gPoly P v = unshift (dShiftPoly P v) := by
      rw [dShiftPoly, hpderiv_low]
      simp only [gPoly, map_add, map_sum, map_mul, aeval_C, algebraMap_eq, aeval_X]
      refine congrArg₂ (· + ·) (by simp [unshift]) ?_
      symm
      refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_
      · intro w hw
        rw [Finset.mem_sdiff] at hw
        rcases vertex4_cases w with hle | ⟨m, rfl⟩ | rfl
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hle⟩) hw.2
        · have hne : lagW3 m ≠ top4V := lagW3_ne_top4V m
          simp only [hne, dite_false]
          rw [quadCoeff_symm, hquad_tri_low m v hv, map_zero, zero_mul]
        · simp
      · intro w hw
        have hle : Cube.weight w ≤ 2 := (Finset.mem_filter.mp hw).2
        have hwne : w ≠ top4V := fun h ↦ by subst h; simp [top4V, weight] at hle
        simp only [hwne, dite_false]
        have hpos : (0 : Fin 4) < ⟨Cube.weight w + 1, by omega⟩ := by simp [Fin.lt_def]
        simp [unshift, hle, hpos]
    rw [gCoeff, hg_eq_un, hdShift_eq, aeval_C, algebraMap_eq, map_mul, map_mul]
    rfl
  -- Combine `hg_low_eq` and `hg_lagW3` to contradict `hnonprop`!
  apply hnonprop
  refine ⟨kToE c₀, fun v hv ↦ ?_⟩
  rcases vertex4_cases v with hle | ⟨n, rfl⟩ | rfl
  · exact hg_low_eq v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hle⟩)
  · rw [hg_lagW3 n, hellMinus_c0]; rfl
  · exact absurd rfl (Finset.mem_erase.mp hv).1

/-- **Z2 Part 1 (Bottom-row consequence)**: if `layerPoly P = 0` and every `rCoeff P n ≠ 0`,
then there exists `κ : K`, `κ ≠ 0`, such that `∀ v : Vertex 4, quadCoeff P bot4V v = κ * hCoeff P v`. -/
theorem fullTriple_bottom_row {P : MvPolynomial (Vertex 4) K}
    (h : QuadricCandidate P) (hF : layerPoly P = 0) (hr : ∀ n : Fin 4, rCoeff P n ≠ 0) :
    ∃ κ : K, κ ≠ 0 ∧ ∀ v : Vertex 4, quadCoeff P bot4V v = κ * hCoeff P v := by
  have hQ := h.isQuadric
  obtain ⟨hA, hB⟩ := layerA_and_layerB_eq_zero_of_layerPoly_eq_zero hQ hF
  obtain ⟨lam, hlam⟩ := gCoeff_proportional_of_fullTriple h hF hr
  let lamPoly : MvPolynomial (Fin 4) K := C (rCoeff P 0)⁻¹ * gPoly P (lagW3 0)
  have hlam_eq : lam = algebraMap (MvPolynomial (Fin 4) K) (LayerFrac K) lamPoly := by
    have h0 := hlam (lagW3 0) (Finset.mem_erase.mpr ⟨lagW3_ne_top4V 0, Finset.mem_univ _⟩)
    have hr0 : kToE (rCoeff P 0) ≠ 0 := mt (kToE_eq_zero_iff _).mp (hr 0)
    have h1 : algebraMap (MvPolynomial (Fin 4) K) (LayerFrac K) lamPoly * kToE (rCoeff P 0) =
        gCoeff P (lagW3 0) := by
      simp only [lamPoly, gCoeff, kToE, RingHom.comp_apply, map_mul]
      rw [mul_comm, ← mul_assoc, ← map_mul, ← C_mul, mul_inv_cancel₀ (hr 0), map_one, map_one, one_mul]
    exact mul_right_cancel₀ hr0 (h0.symm.trans h1.symm)
  have hgPoly_eq : ∀ v ≠ top4V, gPoly P v = lamPoly * C (hCoeff P v) := by
    intro v hv
    apply IsFractionRing.injective (MvPolynomial (Fin 4) K) (LayerFrac K)
    rw [map_mul, ← hlam_eq]
    exact hlam v (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩)
  let κ : K := lamPoly.coeff (Finsupp.single 0 1)
  have hrow : ∀ v : Vertex 4, quadCoeff P bot4V v = κ * hCoeff P v := by
    intro v
    by_cases hv : v = top4V
    · subst hv
      rw [hCoeff, quadCoeff_self, mul_zero, quadCoeff_symm]
      exact hCoeff_bot4V_eq_zero_of_layerA_zero hQ hA
    · have h1 := congrArg (fun p : MvPolynomial (Fin 4) K ↦ p.coeff (Finsupp.single 0 1)) (hgPoly_eq v hv)
      rw [mul_comm, coeff_C_mul] at h1
      have hbot_ne_top : (bot4V : Vertex 4) ≠ top4V := by
        intro h0; have := congrFun h0 0; simp [bot4V, top4V] at this
      have hlhs : (gPoly P v).coeff (Finsupp.single 0 1) = quadCoeff P v bot4V := by
        rw [gPoly, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C,
          ite_eq_right_iff.mpr (fun h ↦ absurd h.symm (Finsupp.single_ne_zero.mpr one_ne_zero)),
          zero_add, coeff_sum]
        rw [Finset.sum_eq_single bot4V]
        · simp only [hbot_ne_top, dite_false, coeff_C_mul, coeff_X]
          have h0 : (⟨Cube.weight (bot4V : Vertex 4), by simp [bot4V, weight]⟩ : Fin 4) = 0 := by
            ext; simp [bot4V, weight]
          simp [h0]
        · intro w _ hwb
          split_ifs with hwt
          · simp
          · rw [coeff_C_mul, coeff_X]
            let w4 : Fin 4 := ⟨Cube.weight w, by
              have hle := Cube.CountingCompletion.weight_le w
              have h4 : Cube.weight w ≠ 4 := fun h ↦ hwt ((weight_eq_four_iff w).mp h)
              omega⟩
            have hw0 : w4 ≠ 0 := fun h ↦ hwb ((weight_eq_zero_iff w).mp (congrArg Fin.val h))
            have hne : Finsupp.single w4 (1 : ℕ) ≠ Finsupp.single 0 1 := fun h ↦
              hw0 (by have := congrArg (fun f : Fin 4 →₀ ℕ ↦ f 0) h; simp [hw0] at this)
            change quadCoeff P v w * (if Finsupp.single w4 1 = Finsupp.single 0 1 then 1 else 0) = 0
            simp [hne]
        · intro h; exact absurd (Finset.mem_univ bot4V) h
      rw [hlhs, quadCoeff_symm] at h1
      exact h1.trans (mul_comm _ _)
  have hκ_ne : κ ≠ 0 := by
    intro hκ0
    have hq0 : ∀ v : Vertex 4, quadCoeff P bot4V v = 0 := fun v ↦ by rw [hrow v, hκ0, zero_mul]
    have hl0 : linCoeff P bot4V = 0 := by
      have h1 := congrArg (fun p : MvPolynomial (Fin 4) K ↦ p.coeff 0)
        (gPoly_bot4V_eq_zero_of_layerB_zero hQ hB)
      rw [gPoly, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, ite_eq_left_iff.mpr fun h ↦ absurd rfl h, coeff_sum,
        Finset.sum_eq_zero, add_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
      · exact h1
      · intro w _
        split_ifs with hwt
        · simp
        · rw [coeff_C_mul, coeff_X]
          simp [Finsupp.single_ne_zero.mpr one_ne_zero]
    have hpd0 : pderiv bot4V P = 0 := by
      rw [pderiv_eq_of_isQuadric hQ bot4V, hl0, map_zero, zero_add]
      exact Finset.sum_eq_zero fun w _ ↦ by rw [hq0 w, map_zero, zero_mul]
    have hdeg_pos : 0 < P.degreeOf bot4V :=
      Nat.pos_of_ne_zero (mem_vars_iff_degreeOf_ne_zero.mp (h.fullSupport bot4V))
    have hdeg1 : P.degreeOf bot4V = 1 := by have := hQ.1 bot4V; omega
    obtain ⟨d, hd_mem, hd_val⟩ : ∃ d ∈ P.support, d bot4V = 1 := by
      rw [MvPolynomial.degreeOf_eq_sup] at hdeg1
      have hne : P.support.Nonempty := by
        by_contra he; rw [Finset.not_nonempty_iff_eq_empty.mp he] at hdeg1; simp at hdeg1
      obtain ⟨d, hd, hmax⟩ := Finset.exists_mem_eq_sup P.support hne (fun m ↦ m bot4V)
      exact ⟨d, hd, by omega⟩
    let d' : Vertex 4 →₀ ℕ := d - Finsupp.single bot4V 1
    have hd_eq : d' + Finsupp.single bot4V 1 = d := by
      ext w; by_cases hw : w = bot4V
      · subst hw; simp [d', hd_val]
      · simp [d', hw]
    have hcoeff0 := congrArg (fun p : MvPolynomial (Vertex 4) K ↦ p.coeff d') hpd0
    rw [coeff_pderiv, hd_eq, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hcoeff0
    have hpos_cast : ((d' bot4V : ℕ) + 1 : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (d' bot4V)
    exact mem_support_iff.mp hd_mem ((mul_eq_zero.mp hcoeff0).resolve_right hpos_cast)
  exact ⟨κ, hκ_ne, hrow⟩

end FullTripleReduction

end IntegrableSystems.BHCC.Quadric
