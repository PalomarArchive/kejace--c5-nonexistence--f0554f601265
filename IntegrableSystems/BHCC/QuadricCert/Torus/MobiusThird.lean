module

public import IntegrableSystems.BHCC.QuadricCert.Torus.TorusCommon
public import IntegrableSystems.BHCC.SymmetricQuad

/-!
# Third-jet exclusion of the Möbius Hessian direction on the nonzero torus

Given `h k = κ * (g_u + g_v)` with `∀ i, r i ≠ 0` and `Consistent5 (polyFn (quadPoly r h))`:
1. Eleven 4-term single-vertex third-jet discrepancies force either `r 0 = r 1 = r 2 = r 3`
   or `∀ i, r i = 1 ∨ r i = -1`.
2. On the diagonal `r = (t, t, t, t)`, two single-vertex third-jet discrepancies give
   `2 κ² t⁶ (t - 1) (t + 3) = 0` and `6 κ² t⁸ (t - 1) (t² + 2t + 2) = 0`, forcing `t = 1`.
3. On the 15 non-all-ones sign vectors `(±1, ±1, ±1, ±1) ≠ (1, 1, 1, 1)`, one single-vertex
   third-jet discrepancy evaluates to `c * κ²` with `c ∈ {-8, -4, 8}`, contradiction.
4. At `r = (1, 1, 1, 1)`, `polyFn (quadPoly r h) = symmetricQuad (2 * κ) 1 0`, so
   `symmetricQuad_quadraticCoeff_eq_zero_of_consistent5` forces `κ = 0`, contradiction.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.QuadricCert.Torus

open Cube CubeType.TropicalCross CubeType.JetCert

/-! ## Symbolic third-jet identities for the Möbius direction -/

private def mobHSymK (rSym : Fin 4 → FPoly) (kVar : ℕ) (k : Fin 120) : FPoly :=
  pmul (FPoly.var kVar) (padd (segreGradSym rSym (pairOf k).1) (segreGradSym rSym (pairOf k).2))

private def mob3 (a : Fin 26) (face : Fin 5) : FPoly :=
  fastEvalΔ3Sym stdRSym (mobHSymK stdRSym 4) face (basisInt a)

private def mob3Diag (a : Fin 26) (face : Fin 5) : FPoly :=
  let rDiag : Fin 4 → FPoly := fun _ ↦ FPoly.var 0
  fastEvalΔ3Sym rDiag (mobHSymK rDiag 1) face (basisInt a)

private def constRSym (s0 s1 s2 s3 : ℤ) : Fin 4 → FPoly
  | 0 => [(s0, [])]
  | 1 => [(s1, [])]
  | 2 => [(s2, [])]
  | 3 => [(s3, [])]

private def mob3Sign (s0 s1 s2 s3 : ℤ) (a : Fin 26) (face : Fin 5) : FPoly :=
  let rC := constRSym s0 s1 s2 s3
  fastEvalΔ3Sym rC (mobHSymK rC 0) face (basisInt a)

/-- Helper: `r_i - r_j` as an `FPoly`. -/
private def rDiff (i j : ℕ) : FPoly :=
  padd (FPoly.var i) (pscale (-1, []) (FPoly.var j))

/-- Helper: `r_i^2 - 1` as an `FPoly`. -/
private def rSqSub1 (i : ℕ) : FPoly :=
  padd [(1, [(i, 2)])] [(-1, [])]

/-- Helper: `r_p * r_q * κ^2 * (r_i - r_j) * (r_m^2 - 1)` as an `FPoly`. -/
private def fourTermTarget (p q i j m : ℕ) : FPoly :=
  pmul (pmul (FPoly.var p) (FPoly.var q))
    (pmul [(1, [(4, 2)])] (pmul (rDiff i j) (rSqSub1 m)))

/-! ### 1. Eleven 4-term identities separating the diagonal from `{±1}⁴` -/

private theorem mob3_7_3 : pbeq (mob3 7 3) (fourTermTarget 3 3 2 3 3) = true := by decide +kernel
private theorem mob3_11_2 : pbeq (mob3 11 2) (fourTermTarget 2 3 1 2 3) = true := by decide +kernel
private theorem mob3_13_1 : pbeq (mob3 13 1) (fourTermTarget 1 3 0 1 3) = true := by decide +kernel
private theorem mob3_18_2 : pbeq (mob3 18 2) (fourTermTarget 2 2 1 2 2) = true := by decide +kernel
private theorem mob3_18_4 : pbeq (mob3 18 4) (fourTermTarget 2 2 1 3 2) = true := by decide +kernel
private theorem mob3_20_1 : pbeq (mob3 20 1) (fourTermTarget 1 2 0 1 2) = true := by decide +kernel
private theorem mob3_21_4 : pbeq (mob3 21 4) (fourTermTarget 0 2 2 3 0) = true := by decide +kernel
private theorem mob3_23_1 : pbeq (mob3 23 1) (fourTermTarget 1 1 0 1 1) = true := by decide +kernel
private theorem mob3_23_3 : pbeq (mob3 23 3) (fourTermTarget 1 1 0 2 1) = true := by decide +kernel
private theorem mob3_24_3 : pbeq (mob3 24 3) (fourTermTarget 0 1 1 2 0) = true := by decide +kernel
private theorem mob3_25_2 : pbeq (mob3 25 2) (fourTermTarget 0 0 0 1 0) = true := by decide +kernel

/-! ### 2. Two diagonal univariate identities -/

private def diagTarget1 : FPoly :=
  pmul [(2, [(0, 6), (1, 2)])]
    (pmul (padd (FPoly.var 0) [(-1, [])]) (padd (FPoly.var 0) [(3, [])]))

private def diagTarget2 : FPoly :=
  pmul [(6, [(0, 8), (1, 2)])]
    (pmul (padd (FPoly.var 0) [(-1, [])])
      (padd [(1, [(0, 2)])] (padd [(2, [(0, 1)])] [(2, [])])))

private theorem mob3Diag_6_1 : pbeq (mob3Diag 6 1) diagTarget1 = true := by decide +kernel
private theorem mob3Diag_2_1 : pbeq (mob3Diag 2 1) diagTarget2 = true := by decide +kernel

/-! ### 3. Fifteen non-all-ones sign vector witnesses -/

private theorem sign_mmmm : pbeq (mob3Sign (-1) (-1) (-1) (-1) 6 1) [(-8, [(0, 2)])] = true := by decide +kernel
private theorem sign_mmmp : pbeq (mob3Sign (-1) (-1) (-1) 1 17 1) [(-8, [(0, 2)])] = true := by decide +kernel
private theorem sign_mmpm : pbeq (mob3Sign (-1) (-1) 1 (-1) 12 2) [(-8, [(0, 2)])] = true := by decide +kernel
private theorem sign_mmpp : pbeq (mob3Sign (-1) (-1) 1 1 6 3) [(8, [(0, 2)])] = true := by decide +kernel
private theorem sign_mpmm : pbeq (mob3Sign (-1) 1 (-1) (-1) 6 1) [(-8, [(0, 2)])] = true := by decide +kernel
private theorem sign_mpmp : pbeq (mob3Sign (-1) 1 (-1) 1 2 2) [(-4, [(0, 2)])] = true := by decide +kernel
private theorem sign_mppm : pbeq (mob3Sign (-1) 1 1 (-1) 17 2) [(8, [(0, 2)])] = true := by decide +kernel
private theorem sign_mppp : pbeq (mob3Sign (-1) 1 1 1 6 3) [(8, [(0, 2)])] = true := by decide +kernel
private theorem sign_pmmm : pbeq (mob3Sign 1 (-1) (-1) (-1) 6 1) [(-8, [(0, 2)])] = true := by decide +kernel
private theorem sign_pmmp : pbeq (mob3Sign 1 (-1) (-1) 1 10 2) [(-8, [(0, 2)])] = true := by decide +kernel
private theorem sign_pmpm : pbeq (mob3Sign 1 (-1) 1 (-1) 2 2) [(-4, [(0, 2)])] = true := by decide +kernel
private theorem sign_pmpp : pbeq (mob3Sign 1 (-1) 1 1 2 2) [(-4, [(0, 2)])] = true := by decide +kernel
private theorem sign_ppmm : pbeq (mob3Sign 1 1 (-1) (-1) 12 4) [(-8, [(0, 2)])] = true := by decide +kernel
private theorem sign_ppmp : pbeq (mob3Sign 1 1 (-1) 1 19 3) [(-8, [(0, 2)])] = true := by decide +kernel
private theorem sign_pppm : pbeq (mob3Sign 1 1 1 (-1) 12 4) [(-8, [(0, 2)])] = true := by decide +kernel

/-! ## Semantic deductions -/

private def extRK {K : Type*} [Zero K] (r : Fin 4 → K) (κ : K) : ℕ → K
  | 0 => r 0
  | 1 => r 1
  | 2 => r 2
  | 3 => r 3
  | 4 => κ
  | _ => 0

private theorem eval_stdRSym_extRK {K : Type*} [CommRing K] (r : Fin 4 → K) (κ : K) (i : Fin 4) :
    FPoly.eval (stdRSym i) (extRK r κ) = r i := by
  fin_cases i <;> simp [stdRSym, FPoly.var, extRK, FPoly.eval, FMono.eval]

private theorem eval_mobHSymK {K : Type*} [CommRing K] (rSym : Fin 4 → FPoly) (kVar : ℕ)
    (c : ℕ → K) (r : Fin 4 → K) (hr : ∀ i, FPoly.eval (rSym i) c = r i) (k : Fin 120) :
    FPoly.eval (mobHSymK rSym kVar k) c = c kVar * mobiusH r k := by
  unfold mobHSymK mobiusH
  rw [eval_pmul, eval_padd, eval_segreGradSym, eval_segreGradSym]
  have hrf : (fun i : Fin 4 ↦ FPoly.eval (rSym i) c) = r := funext hr
  rw [hrf]
  simp [FPoly.var, FPoly.eval, FMono.eval]

private theorem eq_of_fourTerm {K : Type*} [Field K] [Infinite K]
    {r : Fin 4 → K} {h : Fin 120 → K} {κ : K}
    (hr : ∀ i : Fin 4, r i ≠ 0) (hκ : κ ≠ 0)
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (hmob : ∀ k : Fin 120, h k = κ * mobiusH r k)
    (a : Fin 26) (face : Fin 5) (p q i j m : Fin 4)
    (hbeq : pbeq (mob3 a face) (fourTermTarget p.val q.val i.val j.val m.val) = true)
    (hm : r m ^ 2 ≠ 1) :
    r i = r j := by
  have hz : FPoly.eval (mob3 a face) (extRK r κ) = 0 :=
    fastEvalΔ3Sym_eq_zero hc stdRSym (mobHSymK stdRSym 4) (extRK r κ)
      (eval_stdRSym_extRK r κ)
      (fun k ↦ (eval_mobHSymK stdRSym 4 (extRK r κ) r (eval_stdRSym_extRK r κ) k).trans
        (by simp [extRK, hmob k]))
      face (basisInt a)
  rw [eq_of_pbeq hbeq] at hz
  unfold fourTermTarget rDiff rSqSub1 at hz
  simp only [eval_pmul, eval_padd, eval_pscale] at hz
  have hv : ∀ t : Fin 4, FPoly.eval (FPoly.var t.val) (extRK r κ) = r t := eval_stdRSym_extRK r κ
  rw [hv p, hv q, hv i, hv j] at hz
  have hκ2 : FPoly.eval [(1, [(4, 2)])] (extRK r κ) = κ ^ 2 := by
    simp [FPoly.eval, FMono.eval, extRK]
  have hsq : FPoly.eval [(1, [(m.val, 2)])] (extRK r κ) = r m ^ 2 := by
    fin_cases m <;> simp [FPoly.eval, FMono.eval, extRK]
  have hm1 : FPoly.eval [(-1, [])] (extRK r κ) = (-1 : K) := by simp [FPoly.eval, FMono.eval]
  rw [hκ2, hsq, hm1] at hz
  simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul] at hz
  have hne1 : r p * r q ≠ 0 := mul_ne_zero (hr p) (hr q)
  have hne2 : κ ^ 2 ≠ 0 := pow_ne_zero 2 hκ
  have hne3 : r m ^ 2 + (-1 : K) ≠ 0 := fun h0 ↦ hm (by linear_combination h0)
  have hrest := (mul_eq_zero.mp hz).resolve_left hne1
  have hrest2 := (mul_eq_zero.mp hrest).resolve_left hne2
  have hdiff := (mul_eq_zero.mp hrest2).resolve_right hne3
  linear_combination hdiff

private theorem diag_eq_one {K : Type*} [Field K] [CharZero K]
    {t : K} {h : Fin 120 → K} {κ : K}
    (ht : t ≠ 0) (hκ : κ ≠ 0)
    (hc : Consistent5 (polyFn (quadPoly (fun _ ↦ t) h)))
    (hmob : ∀ k : Fin 120, h k = κ * mobiusH (fun _ ↦ t) k) :
    t = 1 := by
  have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  let c : ℕ → K := fun n ↦ match n with | 0 => t | 1 => κ | _ => 0
  have hhr : ∀ i : Fin 4, FPoly.eval (FPoly.var 0) c = t := fun _ ↦ by
    simp [FPoly.var, FPoly.eval, FMono.eval, c]
  have hhh : ∀ k : Fin 120, FPoly.eval (mobHSymK (fun _ ↦ FPoly.var 0) 1 k) c = h k := fun k ↦
    (eval_mobHSymK (fun _ ↦ FPoly.var 0) 1 c (fun _ ↦ t) hhr k).trans (by simp [c, hmob k])
  have hz1 : FPoly.eval (mob3Diag 6 1) c = 0 :=
    fastEvalΔ3Sym_eq_zero hc (fun _ ↦ FPoly.var 0) (mobHSymK (fun _ ↦ FPoly.var 0) 1) c hhr hhh 1 (basisInt 6)
  have hz2 : FPoly.eval (mob3Diag 2 1) c = 0 :=
    fastEvalΔ3Sym_eq_zero hc (fun _ ↦ FPoly.var 0) (mobHSymK (fun _ ↦ FPoly.var 0) 1) c hhr hhh 1 (basisInt 2)
  rw [eq_of_pbeq mob3Diag_6_1] at hz1
  rw [eq_of_pbeq mob3Diag_2_1] at hz2
  unfold diagTarget1 at hz1
  unfold diagTarget2 at hz2
  rw [eval_pmul, eval_pmul, eval_padd, eval_padd] at hz1
  rw [eval_pmul, eval_pmul, eval_padd, eval_padd, eval_padd] at hz2
  simp only [FPoly.var, FPoly.eval, FMono.eval,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.sum_cons, List.sum_nil,
    add_zero, mul_one, one_mul, pow_one, Int.cast_ofNat, Int.cast_neg, Int.cast_one, c] at hz1 hz2
  have hfac1 : (t + -1) * (t + 3) = 0 := by
    have hne : (2 : K) * (t ^ 6 * κ ^ 2) ≠ 0 :=
      mul_ne_zero (by norm_num) (mul_ne_zero (pow_ne_zero 6 ht) (pow_ne_zero 2 hκ))
    exact (mul_eq_zero.mp hz1).resolve_left hne
  rcases mul_eq_zero.mp hfac1 with h1 | hm3
  · linear_combination h1
  · exfalso
    have ht3 : t = -3 := by linear_combination hm3
    rw [ht3] at hz2
    have hne : (6 : K) * ((-3 : K) ^ 8 * κ ^ 2) * ((-3 + -1) * ((-3) ^ 2 + (2 * -3 + 2))) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num)
        (mul_ne_zero (pow_ne_zero 8 (by norm_num)) (pow_ne_zero 2 hκ))) ?_
      norm_num
    exact hne hz2

private theorem false_of_sign_witness {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K} {κ : K}
    (hκ : κ ≠ 0)
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (hmob : ∀ k : Fin 120, h k = κ * mobiusH r k)
    (s0 s1 s2 s3 : ℤ)
    (hr0 : r 0 = (s0 : K)) (hr1 : r 1 = (s1 : K)) (hr2 : r 2 = (s2 : K)) (hr3 : r 3 = (s3 : K))
    (a : Fin 26) (face : Fin 5) (val : ℤ) (hval : val ≠ 0)
    (hbeq : pbeq (mob3Sign s0 s1 s2 s3 a face) [(val, [(0, 2)])] = true) :
    False := by
  have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
  let c : ℕ → K := fun n ↦ match n with | 0 => κ | _ => 0
  have hhr : ∀ i : Fin 4, FPoly.eval (constRSym s0 s1 s2 s3 i) c = r i := by
    intro i; fin_cases i <;> simp [constRSym, FPoly.eval, FMono.eval, hr0, hr1, hr2, hr3]
  have hhh : ∀ k : Fin 120, FPoly.eval (mobHSymK (constRSym s0 s1 s2 s3) 0 k) c = h k := fun k ↦
    (eval_mobHSymK (constRSym s0 s1 s2 s3) 0 c r hhr k).trans (by simp [c, hmob k])
  have hz : FPoly.eval (mob3Sign s0 s1 s2 s3 a face) c = 0 :=
    fastEvalΔ3Sym_eq_zero hc (constRSym s0 s1 s2 s3) (mobHSymK (constRSym s0 s1 s2 s3) 0) c
      hhr hhh face (basisInt a)
  rw [eq_of_pbeq hbeq] at hz
  simp only [FPoly.eval, FMono.eval, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    List.sum_cons, List.sum_nil, add_zero, mul_one, c] at hz
  exact mul_ne_zero (Int.cast_ne_zero.mpr hval) (pow_ne_zero 2 hκ) hz

private theorem polyFn_quadPoly_ones_eq_symmetricQuad {K : Type*} [Field K] [CharZero K] (κ : K) :
    polyFn (quadPoly (fun _ ↦ (1 : K)) (fun _ ↦ 2 * κ)) = symmetricQuad (2 * κ) 1 0 := by
  funext f
  rw [polyFn_quadPoly]
  have hseg : ∀ v : Fin 16, segreGrad (fun _ ↦ (1 : K)) v = 1 := fun v ↦ by
    simp [segreGrad]
  simp_rw [hseg, one_mul]
  have hlin : ∑ v : Fin 16, f (vtx v) = ∑ v : Vertex 4, f v :=
    Fintype.sum_equiv vtxEquiv (fun v ↦ f (vtx v)) f fun _ ↦ rfl
  have hsq : ∑ v : Fin 16, f (vtx v) ^ 2 = ∑ v : Vertex 4, f v ^ 2 :=
    Fintype.sum_equiv vtxEquiv (fun v ↦ f (vtx v) ^ 2) (fun v ↦ f v ^ 2) fun _ ↦ rfl
  have hpair : 2 * ∑ k : Fin 120, f (vtx (pairOf k).1) * f (vtx (pairOf k).2) =
      (∑ v : Fin 16, f (vtx v)) ^ 2 - ∑ v : Fin 16, f (vtx v) ^ 2 := by
    have hexp : (∑ u : Fin 16, f (vtx u)) ^ 2 =
        ∑ u : Fin 16, ∑ v : Fin 16, f (vtx u) * f (vtx v) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hexp]
    have huniv : (Finset.univ : Finset (Fin 16)) ×ˢ (Finset.univ : Finset (Fin 16)) =
        (Finset.univ.filter (fun p : Fin 16 × Fin 16 ↦ p.1 = p.2)) ∪
        ((Finset.univ.filter (fun p : Fin 16 × Fin 16 ↦ p.1 < p.2)) ∪
         (Finset.univ.filter (fun p : Fin 16 × Fin 16 ↦ p.2 < p.1))) := by
      ext ⟨u, v⟩
      simp only [Finset.mem_product, Finset.mem_univ, and_self, Finset.mem_union,
        Finset.mem_filter, true_and, true_iff]
      rcases lt_trichotomy u v with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    have hsum_all : (∑ u : Fin 16, ∑ v : Fin 16, f (vtx u) * f (vtx v)) =
        (∑ v : Fin 16, f (vtx v) ^ 2) +
        2 * ∑ p ∈ (Finset.univ : Finset (Fin 16 × Fin 16)).filter (fun p ↦ p.1 < p.2),
          f (vtx p.1) * f (vtx p.2) := by
      rw [← Finset.sum_product', huniv, Finset.sum_union, Finset.sum_union]
      · have hdiag : ∑ p ∈ Finset.univ.filter (fun p : Fin 16 × Fin 16 ↦ p.1 = p.2),
            f (vtx p.1) * f (vtx p.2) = ∑ v : Fin 16, f (vtx v) ^ 2 := by
          refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro p1 hp1 p2 hp2 he
            have e1 : p1.1 = p1.2 := (Finset.mem_filter.mp hp1).2
            have e2 : p2.1 = p2.2 := (Finset.mem_filter.mp hp2).2
            exact Prod.ext he (e1.symm.trans (he.trans e2))
          · intro v _; exact ⟨(v, v), by simp, rfl⟩
          · intro p hp
            have ep : p.1 = p.2 := (Finset.mem_filter.mp hp).2
            rw [ep, sq]
        have hswap : ∑ p ∈ Finset.univ.filter (fun p : Fin 16 × Fin 16 ↦ p.2 < p.1),
            f (vtx p.1) * f (vtx p.2) =
          ∑ p ∈ Finset.univ.filter (fun p : Fin 16 × Fin 16 ↦ p.1 < p.2),
            f (vtx p.1) * f (vtx p.2) := by
          refine Finset.sum_bij (fun p _ ↦ (p.2, p.1)) ?_ ?_ ?_ ?_
          · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
          · intro p1 _ p2 _ he; exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
          · intro p hp
            exact ⟨(p.2, p.1), by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp, rfl⟩
          · intro p _; ring
        rw [hdiag, hswap]; ring
      · rw [Finset.disjoint_left]; intro p h1 h2
        have a1 := (Finset.mem_filter.mp h1).2
        have a2 := (Finset.mem_filter.mp h2).2
        omega
      · rw [Finset.disjoint_left]; intro p h1 h2
        have a1 := (Finset.mem_filter.mp h1).2
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h2
        rcases h2 with h2 | h2 <;> omega
    have hbij : ∑ k : Fin 120, f (vtx (pairOf k).1) * f (vtx (pairOf k).2) =
        ∑ p ∈ (Finset.univ : Finset (Fin 16 × Fin 16)).filter (fun p ↦ p.1 < p.2),
          f (vtx p.1) * f (vtx p.2) := by
      refine Finset.sum_bij (fun (k : Fin 120) _ ↦ pairOf k) ?_ ?_ ?_ ?_
      · intro k _; simp [pairOf_lt k]
      · intro k1 _ k2 _ he; exact pairOf_injective he
      · intro p hp
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        exact ⟨pairIdx p.1 p.2, Finset.mem_univ _, pairOf_pairIdx p.1 p.2 hlt⟩
      · intro _ _; rfl
    rw [hsum_all, hbij]
    ring
  have hquad : ∑ k : Fin 120, 2 * κ * f (vtx (pairOf k).1) * f (vtx (pairOf k).2) =
      κ * (2 * ∑ k : Fin 120, f (vtx (pairOf k).1) * f (vtx (pairOf k).2)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hquad, hpair, hlin, hsq]
  unfold symmetricQuad
  field_simp
  ring

/-- **Möbius Third-Jet Exclusion Theorem**:
every `Consistent5` normalized quadric on the nonzero torus with pure Möbius Hessian has `h = 0`. -/
theorem mobius_quadric_h_eq_zero {K : Type*} [Field K] [CharZero K]
    {r : Fin 4 → K} {h : Fin 120 → K}
    (hr : ∀ i : Fin 4, r i ≠ 0)
    (hc : Consistent5 (polyFn (quadPoly r h)))
    (κ : K) (hmob : ∀ k : Fin 120, h k = κ * mobiusH r k) :
    ∀ k : Fin 120, h k = 0 := by
  by_cases hκ : κ = 0
  · intro k; simp [hmob k, hκ]
  · exfalso
    have : Infinite K := Infinite.of_injective Nat.cast Nat.cast_injective
    have hr_ones : r = fun _ ↦ (1 : K) := by
      have hdiag_or_pm : (∃ t : K, r = fun _ ↦ t) ∨ (∀ i : Fin 4, r i = 1 ∨ r i = -1) := by
        by_cases h0 : r 0 ^ 2 = 1
        · by_cases h1 : r 1 ^ 2 = 1
          · by_cases h2 : r 2 ^ 2 = 1
            · by_cases h3 : r 3 ^ 2 = 1
              · right
                intro i
                have hsq : r i ^ 2 = 1 := by fin_cases i <;> assumption
                exact sq_eq_one_iff.mp hsq
              · left
                have e23 := eq_of_fourTerm hr hκ hc hmob 7 3 3 3 2 3 3 mob3_7_3 h3
                have e12 := eq_of_fourTerm hr hκ hc hmob 11 2 2 3 1 2 3 mob3_11_2 h3
                have e01 := eq_of_fourTerm hr hκ hc hmob 13 1 1 3 0 1 3 mob3_13_1 h3
                exact ⟨r 3, by funext i; fin_cases i <;> simp [e01, e12, e23]⟩
            · left
              have e12 := eq_of_fourTerm hr hκ hc hmob 18 2 2 2 1 2 2 mob3_18_2 h2
              have e13 := eq_of_fourTerm hr hκ hc hmob 18 4 2 2 1 3 2 mob3_18_4 h2
              have e01 := eq_of_fourTerm hr hκ hc hmob 20 1 1 2 0 1 2 mob3_20_1 h2
              exact ⟨r 2, by funext i; fin_cases i <;> simp [e01, e12, e13.symm.trans e12]⟩
          · left
            have e01 := eq_of_fourTerm hr hκ hc hmob 23 1 1 1 0 1 1 mob3_23_1 h1
            have e02 := eq_of_fourTerm hr hκ hc hmob 23 3 1 1 0 2 1 mob3_23_3 h1
            have h2 : r 2 ^ 2 ≠ 1 := by rwa [← e02, e01]
            have e13 := eq_of_fourTerm hr hκ hc hmob 18 4 2 2 1 3 2 mob3_18_4 h2
            exact ⟨r 1, by funext i; fin_cases i <;> simp [e01, e02.symm.trans e01, e13.symm]⟩
        · left
          have e01 := eq_of_fourTerm hr hκ hc hmob 25 2 0 0 0 1 0 mob3_25_2 h0
          have e12 := eq_of_fourTerm hr hκ hc hmob 24 3 0 1 1 2 0 mob3_24_3 h0
          have e23 := eq_of_fourTerm hr hκ hc hmob 21 4 0 2 2 3 0 mob3_21_4 h0
          exact ⟨r 0, by funext i; fin_cases i <;> simp [e01.symm, e12.symm, e23.symm]⟩
      rcases hdiag_or_pm with ⟨t, rfl⟩ | hpm
      · have ht1 := diag_eq_one (hr 0) hκ hc hmob
        subst ht1; rfl
      · rcases hpm 0 with h0 | h0 <;> rcases hpm 1 with h1 | h1 <;>
          rcases hpm 2 with h2 | h2 <;> rcases hpm 3 with h3 | h3
        · funext i; fin_cases i <;> assumption
        · exact absurd (false_of_sign_witness hκ hc hmob 1 1 1 (-1)
            (by simpa using h0) (by simpa using h1) (by simpa using h2) (by simpa using h3)
            12 4 (-8) (by decide) sign_pppm) False.elim
        · exact absurd (false_of_sign_witness hκ hc hmob 1 1 (-1) 1
            (by simpa using h0) (by simpa using h1) (by simpa using h2) (by simpa using h3)
            19 3 (-8) (by decide) sign_ppmp) False.elim
        · exact absurd (false_of_sign_witness hκ hc hmob 1 1 (-1) (-1)
            (by simpa using h0) (by simpa using h1) (by simpa using h2) (by simpa using h3)
            12 4 (-8) (by decide) sign_ppmm) False.elim
        · exact absurd (false_of_sign_witness hκ hc hmob 1 (-1) 1 1
            (by simpa using h0) (by simpa using h1) (by simpa using h2) (by simpa using h3)
            2 2 (-4) (by decide) sign_pmpp) False.elim
        · exact absurd (false_of_sign_witness hκ hc hmob 1 (-1) 1 (-1)
            (by simpa using h0) (by simpa using h1) (by simpa using h2) (by simpa using h3)
            2 2 (-4) (by decide) sign_pmpm) False.elim
        · exact absurd (false_of_sign_witness hκ hc hmob 1 (-1) (-1) 1
            (by simpa using h0) (by simpa using h1) (by simpa using h2) (by simpa using h3)
            10 2 (-8) (by decide) sign_pmmp) False.elim
        · exact absurd (false_of_sign_witness hκ hc hmob 1 (-1) (-1) (-1)
            (by simpa using h0) (by simpa using h1) (by simpa using h2) (by simpa using h3)
            6 1 (-8) (by decide) sign_pmmm) False.elim
        · exact absurd (false_of_sign_witness hκ hc hmob (-1) 1 1 1
            (by simpa using h0) (by simpa using h1) (by simpa using h2) (by simpa using h3)
            6 3 8 (by decide) sign_mppp) False.elim
        · exact absurd (false_of_sign_witness hκ hc hmob (-1) 1 1 (-1)
            (by simpa using h0) (by simpa using h1) (by simpa using h2) (by simpa using h3)
            17 2 8 (by decide) sign_mppm) False.elim
        · exact absurd (false_of_sign_witness hκ hc hmob (-1) 1 (-1) 1
            (by simpa using h0) (by simpa using h1) (by simpa using h2) (by simpa using h3)
            2 2 (-4) (by decide) sign_mpmp) False.elim
        · exact absurd (false_of_sign_witness hκ hc hmob (-1) 1 (-1) (-1)
            (by simpa using h0) (by simpa using h1) (by simpa using h2) (by simpa using h3)
            6 1 (-8) (by decide) sign_mpmm) False.elim
        · exact absurd (false_of_sign_witness hκ hc hmob (-1) (-1) 1 1
            (by simpa using h0) (by simpa using h1) (by simpa using h2) (by simpa using h3)
            6 3 8 (by decide) sign_mmpp) False.elim
        · exact absurd (false_of_sign_witness hκ hc hmob (-1) (-1) 1 (-1)
            (by simpa using h0) (by simpa using h1) (by simpa using h2) (by simpa using h3)
            12 2 (-8) (by decide) sign_mmpm) False.elim
        · exact absurd (false_of_sign_witness hκ hc hmob (-1) (-1) (-1) 1
            (by simpa using h0) (by simpa using h1) (by simpa using h2) (by simpa using h3)
            17 1 (-8) (by decide) sign_mmmp) False.elim
        · exact absurd (false_of_sign_witness hκ hc hmob (-1) (-1) (-1) (-1)
            (by simpa using h0) (by simpa using h1) (by simpa using h2) (by simpa using h3)
            6 1 (-8) (by decide) sign_mmmm) False.elim
    have hh_const : h = fun _ ↦ 2 * κ := by
      funext k
      rw [hmob k, hr_ones, mobiusH]
      have hseg : ∀ v : Fin 16, segreGrad (fun _ ↦ (1 : K)) v = 1 := fun v ↦ by simp [segreGrad]
      rw [hseg, hseg]; ring
    rw [hr_ones, hh_const, polyFn_quadPoly_ones_eq_symmetricQuad] at hc
    have h2κ : 2 * κ = 0 := symmetricQuad_quadraticCoeff_eq_zero_of_consistent5 (2 * κ) 1 0 hc
    exact hκ ((mul_eq_zero.mp h2κ).resolve_left two_ne_zero)

end IntegrableSystems.BHCC.QuadricCert.Torus
