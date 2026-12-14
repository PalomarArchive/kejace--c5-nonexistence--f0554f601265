/-
Copyright (c) 2026 DDG Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2FlatBotRevS2Ge3Cell03ExcBase

/-!
# The DPV cell `{0,3}`, `a = 0`, exceptional `ρ`: from the 4-cube to the ten slots

`exc_vertex4`: the analogue of `Cell03LO04.lo04_vertex4` at an exceptional `ρ = g3 / g0`. Two
nonzero homogeneous multiaffine top-free polynomials `H`, `L` on the 4-cube with
`H(J₀ η) L(J₄ η) = H(J₄ η) L(J₀ η)` and `H(J₀ η) L(J₃ η) = H(J₃ η) L(J₀ η)` are `(c L, L)`,
`(c λ₁ L, L)` or `(H, c⁻¹ λ₁ H)`, provided the ten-slot structure statement `ExcFin10 (g3 / g0)`
holds.

The proof is that of `lo04_vertex4` with one extra step. After reducing to lowest terms,
`H = G H'`, `L = G L'`, either
* `G` does not vanish along `J₃`: then the identity for the face `3` descends to `H'`, `L'` and
  becomes `H̃(M₃ u) L̃(u) = H̃(u) L̃(M₃ u)` on the ten slots (`E_face3`); or
* `G` vanishes along `J₃`: since `J₃` reaches every slot other than `top`, `w23`, `l1`, `l2`
  (`loJ3_eta3`), `G` involves one of `w23`, `l1`, `l2`, and multiaffinity of `G H'`, `G L'` makes
  `H'`, `L'` free of that slot.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.Cell03Exc

open MvPolynomial Function IntegrableSystems.Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1LevelIdeal (lagW3Idx)
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z (w2V loJ)
open IntegrableSystems.BHCC.GlobalO1Branch2W2.Cell03LO04

variable {K : Type*} [Field K]

/-! ### 1. Derivatives along `J₀`, `J₄` -/

private theorem pderiv_pJ (g0 g3 : K) (i : Fin 5) (x : Vertex 5) (v : Vertex 4) :
    pderiv x (pJ g0 g3 i v) =
      if Cube.weight v < 3 then (if Fin.insertNth i true v = x then 1 else 0)
      else if Cube.weight v = 3 then
        C g0 * (if Fin.insertNth (i.succAbove (lagW3Idx v)) false (lagW3 0) = x then 1 else 0) +
          C g3 * (if Fin.insertNth (i.succAbove (lagW3Idx v)) false (lagW3 3) = x then 1 else 0)
      else 0 := by
  unfold pJ
  split_ifs <;> simp_all [pderiv_X, Pi.single_apply, eq_comm]

/-- Chain rule when `x` occurs in `J_i` only at the slot `v0`. -/
private theorem pderiv_aeval_pJ_single (g0 g3 : K) (i : Fin 5) (x : Vertex 5) (v0 : Vertex 4)
    (h1 : ∀ v : Vertex 4, Cube.weight v < 3 → (Fin.insertNth i true v = x ↔ v = v0))
    (h2 : ∀ v : Vertex 4, Cube.weight v = 3 →
      Fin.insertNth (i.succAbove (lagW3Idx v)) false (lagW3 0) ≠ x ∧
        Fin.insertNth (i.succAbove (lagW3Idx v)) false (lagW3 3) ≠ x)
    (hv0 : Cube.weight v0 < 3) (F : MvPolynomial (Vertex 4) K) :
    pderiv x (aeval (pJ g0 g3 i) F) = aeval (pJ g0 g3 i) (pderiv v0 F) := by
  rw [FiveFace.derivation_aeval (pderiv x) (pJ g0 g3 i) F,
    Finset.sum_eq_single v0]
  · rw [pderiv_pJ]
    simp [hv0, (h1 v0 hv0).mpr rfl]
  · intro v _ hv
    rw [pderiv_pJ]
    split_ifs with h3 h4
    · exact absurd ((h1 v h3).mp h4) hv
    all_goals first
      | exact absurd ‹_› (h2 v ‹_›).1
      | exact absurd ‹_› (h2 v ‹_›).2
      | simp
  · simp

/-- Chain rule when `x` does not occur in `J_i`. -/
private theorem pderiv_aeval_pJ_zero (g0 g3 : K) (i : Fin 5) (x : Vertex 5)
    (h1 : ∀ v : Vertex 4, Cube.weight v < 3 → Fin.insertNth i true v ≠ x)
    (h2 : ∀ v : Vertex 4, Cube.weight v = 3 →
      Fin.insertNth (i.succAbove (lagW3Idx v)) false (lagW3 0) ≠ x ∧
        Fin.insertNth (i.succAbove (lagW3Idx v)) false (lagW3 3) ≠ x)
    (F : MvPolynomial (Vertex 4) K) :
    pderiv x (aeval (pJ g0 g3 i) F) = 0 := by
  rw [FiveFace.derivation_aeval (pderiv x) (pJ g0 g3 i) F]
  refine Finset.sum_eq_zero fun v _ ↦ ?_
  rw [pderiv_pJ]
  split_ifs with h3 h4 h5 h6 h7 h8
  · exact absurd h4 (h1 v h3)
  all_goals first
    | exact absurd ‹_› (h2 v ‹_›).1
    | exact absurd ‹_› (h2 v ‹_›).2
    | simp

/-! ### 2. Generic facts on multivariate polynomials -/

section Generic

variable {σ : Type*}

private theorem degreeOf_pderiv_le_exb (i j : σ) (p : MvPolynomial σ K) :
    degreeOf j (pderiv i p) ≤ degreeOf j p := by
  classical
  rw [degreeOf_le_iff]
  intro m hm
  have hc := coeff_pderiv (i := i) p m
  have hm' : m + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff] at hm ⊢
    intro h0
    rw [hc, h0, zero_mul] at hm
    exact hm rfl
  calc m j ≤ (m + Finsupp.single i 1 : σ →₀ ℕ) j := by simp
    _ ≤ degreeOf j p := monomial_le_degreeOf j hm'

/-- In characteristic zero, a polynomial killed by `∂_p` has degree `0` in `X_p`. -/
private theorem degreeOf_eq_zero_of_pderiv_exb [CharZero K] {g : MvPolynomial σ K} {p : σ}
    (hg : pderiv p g = 0) : g.degreeOf p = 0 := by
  classical
  by_contra hne
  obtain ⟨m, hm, hmp⟩ : ∃ m ∈ g.support, m p ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hne
    rw [degreeOf_eq_sup]
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm ↦ (hc m hm).le)
  have hc := coeff_pderiv (i := p) g (m - Finsupp.single p 1)
  have hm' : m - Finsupp.single p 1 + Finsupp.single p 1 = m := by
    ext b
    by_cases hb : b = p
    · subst hb; simp; omega
    · simp [Ne.symm hb]
  rw [hm', hg] at hc
  have hne' : (((m - Finsupp.single p 1 : σ →₀ ℕ) p : ℕ) : K) + 1 ≠ 0 :=
    Nat.cast_add_one_ne_zero _
  apply mem_support_iff.mp hm
  refine (mul_eq_zero.mp ?_).resolve_right hne'
  rw [← hc]
  simp

/-- Relative primality descends along a ring hom with a left inverse. -/
private theorem isRelPrime_of_map_exb {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (ψ : S →+* R) (hψ : ∀ x, ψ (φ x) = x) {a b : R}
    (h : IsRelPrime (φ a) (φ b)) : IsRelPrime a b := by
  intro d hda hdb
  have hu := (h (map_dvd φ hda) (map_dvd φ hdb)).map ψ
  rwa [hψ] at hu

/-- **Coprime Wronskian.** If `B ∂A = A ∂B` with `A`, `B` coprime and `B` homogeneous and
nonzero, then `∂B = 0` and `∂A = 0`. -/
private theorem pderiv_eq_zero_of_wron_exb [DecidableEq σ] {A B : MvPolynomial σ K} {a : ℕ}
    (hrel : IsRelPrime A B) (hB0 : B ≠ 0) (hBh : B.IsHomogeneous a) (v : σ)
    (hW : B * pderiv v A - A * pderiv v B = 0) : pderiv v B = 0 ∧ pderiv v A = 0 := by
  have hdvd : B ∣ A * pderiv v B := ⟨pderiv v A, by linear_combination -hW⟩
  have hdvd' : B ∣ pderiv v B := hrel.symm.dvd_of_dvd_mul_left hdvd
  have hB' : pderiv v B = 0 := by
    by_contra hne
    obtain ⟨R, hR⟩ := hdvd'
    have hR0 : R ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hR
      exact hne hR
    have h1 := totalDegree_mul_of_isDomain hB0 hR0
    have h2 := (hBh.pderiv (i := v)).totalDegree hne
    have h3 := hBh.totalDegree hB0
    have hv : v ∈ B.vars := by
      by_contra hv
      exact hne (pderiv_eq_zero_of_notMem_vars hv)
    have h4 : 1 ≤ B.totalDegree :=
      le_trans (Nat.one_le_iff_ne_zero.mpr (mem_vars_iff_degreeOf_ne_zero.mp hv))
        (degreeOf_le_totalDegree B v)
    rw [hR] at h2
    omega
  refine ⟨hB', ?_⟩
  have : B * pderiv v A = 0 := by rw [hB', mul_zero, sub_zero] at hW; exact hW
  exact (mul_eq_zero.mp this).resolve_left hB0

/-- Scaling of the variables. -/
private def scl (c : σ → K) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval fun i ↦ C (c i) * X i

private theorem coeff_scl (c : σ → K) (p : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (scl c p).coeff m = (m.prod fun i e ↦ c i ^ e) * p.coeff m := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    have hm : scl c (monomial u a) = monomial u (a * u.prod fun i e ↦ c i ^ e) := by
      have hp : (u.prod fun i k ↦ (C (c i) * X i : MvPolynomial σ K) ^ k) =
          C (u.prod fun i k ↦ c i ^ k) * u.prod fun i k ↦ (X i : MvPolynomial σ K) ^ k := by
        simp_rw [mul_pow]
        rw [Finsupp.prod_mul, map_finsuppProd]
        simp only [map_pow]
      rw [scl, aeval_monomial, algebraMap_eq, hp, monomial_eq, C_mul, mul_assoc]
    rw [hm, coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst h; ring
    · simp
  | add p q hp hq => simp [hp, hq, mul_add]

private theorem coeff_scl_eq_zero_iff {c : σ → K} (hc : ∀ i, c i ≠ 0) (p : MvPolynomial σ K)
    (m : σ →₀ ℕ) : (scl c p).coeff m = 0 ↔ p.coeff m = 0 := by
  rw [coeff_scl]
  have : (m.prod fun i e ↦ c i ^ e) ≠ 0 := by
    rw [Finsupp.prod_ne_zero_iff]
    exact fun i _ ↦ pow_ne_zero _ (hc i)
  constructor
  · intro h; exact (mul_eq_zero.mp h).resolve_left this
  · intro h; rw [h, mul_zero]

private theorem support_scl {c : σ → K} (hc : ∀ i, c i ≠ 0) (p : MvPolynomial σ K) :
    (scl c p).support = p.support := by
  ext m
  simp only [mem_support_iff, ne_eq, coeff_scl_eq_zero_iff hc]

private theorem degreeOf_scl {c : σ → K} (hc : ∀ i, c i ≠ 0) (p : MvPolynomial σ K) (j : σ) :
    degreeOf j (scl c p) = degreeOf j p := by
  classical
  rw [degreeOf_eq_sup, degreeOf_eq_sup, support_scl hc]

private theorem isHomogeneous_scl {c : σ → K} (hc : ∀ i, c i ≠ 0) {p : MvPolynomial σ K} {n : ℕ}
    (hp : p.IsHomogeneous n) : (scl c p).IsHomogeneous n := by
  intro d hd
  apply hp
  rwa [ne_eq, ← coeff_scl_eq_zero_iff hc]

private theorem scl_scl (c c' : σ → K) (p : MvPolynomial σ K) :
    scl c' (scl c p) = scl (fun i ↦ c' i * c i) p := by
  have h : (scl c').comp (scl c) = scl (fun i ↦ c' i * c i) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [scl, AlgHom.comp_apply, aeval_X, map_mul, aeval_C, algebraMap_eq]
    ring
  exact congrArg (fun f ↦ f p) h

private theorem scl_one (p : MvPolynomial σ K) : scl (fun _ ↦ (1 : K)) p = p := by
  simp [scl]

end Generic

/-! ### 3. The slots `bot`, `s₀, …, s₃` -/

/-- The slots `bot, s₀, s₁, s₂, s₃`. -/
private def lowV : Fin 5 → Vertex 4 := ![bot4V, singV 0, singV 1, singV 2, singV 3]

/-- The variable of `J₀` at the slot `lowV j`. -/
private def lowX (j : Fin 5) : Vertex 5 := Fin.insertNth 0 true (lowV j)

private theorem pd_face0 (g0 g3 : K) (j : Fin 5) (F : MvPolynomial (Vertex 4) K) :
    pderiv (lowX j) (aeval (pJ g0 g3 0) F) = aeval (pJ g0 g3 0) (pderiv (lowV j) F) := by
  have h1 : ∀ j : Fin 5, ∀ v : Vertex 4, Cube.weight v < 3 →
      (Fin.insertNth 0 true v = lowX j ↔ v = lowV j) := by decide
  have h2 : ∀ j : Fin 5, ∀ v : Vertex 4, Cube.weight v = 3 →
      Fin.insertNth ((0 : Fin 5).succAbove (lagW3Idx v)) false (lagW3 0) ≠ lowX j ∧
        Fin.insertNth ((0 : Fin 5).succAbove (lagW3Idx v)) false (lagW3 3) ≠ lowX j := by
    decide
  have h3 : ∀ j : Fin 5, Cube.weight (lowV j) < 3 := by decide
  exact pderiv_aeval_pJ_single g0 g3 0 (lowX j) (lowV j) (h1 j) (h2 j) (h3 j) F

private theorem pd_face4_zero (g0 g3 : K) (j : Fin 4) (F : MvPolynomial (Vertex 4) K) :
    pderiv (lowX j.castSucc) (aeval (pJ g0 g3 4) F) = 0 := by
  have h1 : ∀ j : Fin 4, ∀ v : Vertex 4, Cube.weight v < 3 →
      Fin.insertNth 4 true v ≠ lowX j.castSucc := by decide
  have h2 : ∀ j : Fin 4, ∀ v : Vertex 4, Cube.weight v = 3 →
      Fin.insertNth ((4 : Fin 5).succAbove (lagW3Idx v)) false (lagW3 0) ≠ lowX j.castSucc ∧
        Fin.insertNth ((4 : Fin 5).succAbove (lagW3Idx v)) false (lagW3 3) ≠
          lowX j.castSucc := by
    decide
  exact pderiv_aeval_pJ_zero g0 g3 4 (lowX j.castSucc) (h1 j) (h2 j) F

private theorem pd_face4_s3 (g0 g3 : K) (F : MvPolynomial (Vertex 4) K) :
    pderiv (lowX 4) (aeval (pJ g0 g3 4) F) = aeval (pJ g0 g3 4) (pderiv (lowV 1) F) := by
  have h1 : ∀ v : Vertex 4, Cube.weight v < 3 →
      (Fin.insertNth 4 true v = lowX 4 ↔ v = lowV 1) := by decide
  have h2 : ∀ v : Vertex 4, Cube.weight v = 3 →
      Fin.insertNth ((4 : Fin 5).succAbove (lagW3Idx v)) false (lagW3 0) ≠ lowX 4 ∧
        Fin.insertNth ((4 : Fin 5).succAbove (lagW3Idx v)) false (lagW3 3) ≠ lowX 4 := by
    decide
  exact pderiv_aeval_pJ_single g0 g3 4 (lowX 4) (lowV 1) h1 h2 (by decide) F

/-- A derived identity `P(∂A) Q(B) = Q(A) P(∂B)` next to `P(A) Q(B) = Q(A) P(B)` forces
`∂A = ∂B = 0` for a coprime top-free pair. -/
private theorem wron_step_exb [CharZero K] {g0 g3 : K} (hg0 : g0 ≠ 0) (hg3 : g3 ≠ 0)
    {A B : MvPolynomial (Vertex 4) K} {a : ℕ} (hrel : IsRelPrime A B) (hB0 : B ≠ 0)
    (hBh : B.IsHomogeneous a) (hAt : A.degreeOf top4V = 0) (hBt : B.degreeOf top4V = 0)
    (v : Vertex 4)
    (hd : aeval (pJ g0 g3 0) (pderiv v A) * aeval (pJ g0 g3 4) B =
      aeval (pJ g0 g3 4) A * aeval (pJ g0 g3 0) (pderiv v B))
    (hI : aeval (pJ g0 g3 0) A * aeval (pJ g0 g3 4) B =
      aeval (pJ g0 g3 4) A * aeval (pJ g0 g3 0) B) :
    pderiv v B = 0 ∧ pderiv v A = 0 := by
  have hQB : aeval (pJ g0 g3 4) B ≠ 0 := fun h ↦ hB0 (eq_zero_of_pJ4 g0 hg3 hBt h)
  have hPW : aeval (pJ g0 g3 0) (B * pderiv v A - A * pderiv v B) * aeval (pJ g0 g3 4) B = 0 := by
    simp only [map_sub, map_mul]
    linear_combination aeval (pJ g0 g3 0) B * hd - aeval (pJ g0 g3 0) (pderiv v B) * hI
  have hWt : (B * pderiv v A - A * pderiv v B).degreeOf top4V = 0 := by
    have e1 := degreeOf_sub_le top4V (B * pderiv v A) (A * pderiv v B)
    have e2 := degreeOf_mul_le top4V B (pderiv v A)
    have e3 := degreeOf_mul_le top4V A (pderiv v B)
    have e4 := degreeOf_pderiv_le_exb v top4V A
    have e5 := degreeOf_pderiv_le_exb v top4V B
    omega
  have hPW0 := (mul_eq_zero.mp hPW).resolve_right hQB
  have hW : B * pderiv v A - A * pderiv v B = 0 := eq_zero_of_pJ0 g3 hg0 hWt hPW0
  exact pderiv_eq_zero_of_wron_exb hrel hB0 hBh v hW

/-! ### 4. The face `3` reaches every slot except `top`, `w23`, `l1`, `l2` -/

/-- Evaluation depends only on the coordinates of the variables that occur. -/
private theorem eval_eq_of_degreeOf (F : MvPolynomial (Vertex 4) K) (w w' : Vertex 4 → K)
    (h : ∀ v, F.degreeOf v ≠ 0 → w v = w' v) : eval w F = eval w' F := by
  refine hom_congr_vars (by ext; simp) (fun v hv _ ↦ ?_) rfl
  simp [h v (mem_vars_iff_degreeOf_ne_zero.mp hv)]

/-- The vertex `{a, b, c}` of the 5-cube. -/
private def tri (a b c : Fin 5) : Vertex 5 := fun j ↦ decide (j = a ∨ j = b ∨ j = c)

/-- The point of face `3` reaching `w` away from `top`, `w23`, `l1`, `l2`. -/
private def eta3 (g0 g3 : K) (w : Vertex 4 → K) (u : Vertex 5) : K :=
  if u = tri 2 3 4 then (w (lagW3 0) - g3 * w (w2V 2)) / g0
  else if u = tri 0 1 2 then (w (lagW3 3) - g0 * w (w2V 2)) / g3
  else if u 3 = true then w (fun j ↦ u ((3 : Fin 5).succAbove j))
  else 0

private theorem loJ3_eta3 {g0 g3 : K} (hg0 : g0 ≠ 0) (hg3 : g3 ≠ 0) (w : Vertex 4 → K)
    (v : Vertex 4) (hv : v ≠ top4V) (h0 : v ≠ w2V 0) (h1 : v ≠ lagW3 1) (h2 : v ≠ lagW3 2) :
    loJ g0 g3 3 (eta3 g0 g3 w) v = w v := by
  unfold loJ
  split_ifs with hw hw3
  · have e1 : ∀ v : Vertex 4, Cube.weight v < 3 → v ≠ w2V 0 →
        (Fin.insertNth 3 true v : Vertex 5) ≠ tri 2 3 4 := by decide
    have e2 : ∀ v : Vertex 4, (Fin.insertNth 3 true v : Vertex 5) ≠ tri 0 1 2 := by decide
    have e3 : ∀ v : Vertex 4, (Fin.insertNth 3 true v : Vertex 5) 3 = true := by decide
    have e4 : ∀ v : Vertex 4,
        (fun j ↦ (Fin.insertNth 3 true v : Vertex 5) ((3 : Fin 5).succAbove j)) = v := by decide
    simp only [eta3, e1 v hw h0, e2, e3, e4, ite_false, ite_true]
  · have hc : ∀ v : Vertex 4, Cube.weight v = 3 → v ≠ lagW3 1 → v ≠ lagW3 2 →
        v = lagW3 0 ∨ v = lagW3 3 := by decide
    have f1 : (Fin.insertNth ((3 : Fin 5).succAbove (lagW3Idx (lagW3 0))) false (lagW3 0) :
        Vertex 5) = tri 2 3 4 := by decide
    have f2 : (Fin.insertNth ((3 : Fin 5).succAbove (lagW3Idx (lagW3 0))) false (lagW3 3) :
        Vertex 5) = tri 1 2 3 := by decide
    have f3 : (Fin.insertNth ((3 : Fin 5).succAbove (lagW3Idx (lagW3 3))) false (lagW3 0) :
        Vertex 5) = tri 1 2 3 := by decide
    have f4 : (Fin.insertNth ((3 : Fin 5).succAbove (lagW3Idx (lagW3 3))) false (lagW3 3) :
        Vertex 5) = tri 0 1 2 := by decide
    have t1 : tri 1 2 3 ≠ tri 2 3 4 := by decide
    have t2 : tri 1 2 3 ≠ tri 0 1 2 := by decide
    have t3 : tri 1 2 3 3 = true := by decide
    have t4 : (fun j ↦ tri 1 2 3 ((3 : Fin 5).succAbove j)) = w2V 2 := by decide
    have t5 : tri 0 1 2 ≠ tri 2 3 4 := by decide
    rcases hc v hw3 h1 h2 with rfl | rfl
    · simp only [f1, f2, eta3, t1, t2, t3, t4, ite_false, ite_true]
      field_simp
      ring
    · simp only [f3, f4, eta3, t1, t2, t3, t4, t5, ite_false, ite_true]
      field_simp
      ring
  · exact absurd (v4_top_of v hw hw3) hv

/-- **Face `3`.** A polynomial free of `top`, `w23`, `l1`, `l2` killed by `J₃` is zero. -/
private theorem eq_zero_of_pJ3 [CharZero K] {g0 g3 : K} (hg0 : g0 ≠ 0) (hg3 : g3 ≠ 0)
    {F : MvPolynomial (Vertex 4) K} (ht : F.degreeOf top4V = 0) (h0 : F.degreeOf (w2V 0) = 0)
    (h1 : F.degreeOf (lagW3 1) = 0) (h2 : F.degreeOf (lagW3 2) = 0)
    (h : aeval (pJ g0 g3 3) F = 0) : F = 0 := by
  apply MvPolynomial.funext
  intro w
  rw [map_zero, eval_eq_of_degreeOf F w (loJ g0 g3 3 (eta3 g0 g3 w)) (fun v hv ↦ ?_),
    eval_loJ_eq, h, map_zero]
  refine (loJ3_eta3 hg0 hg3 w v ?_ ?_ ?_ ?_).symm <;> rintro rfl <;> contradiction

/-! ### 5. The ten slots -/

/-- The ten slots `(w01, w02, w03, w12, w13, w23, l0, l1, l2, l3)`. -/
private def slot : Fin 10 → Vertex 4 :=
  ![w2V 5, w2V 4, w2V 3, w2V 2, w2V 1, w2V 0, lagW3 0, lagW3 1, lagW3 2, lagW3 3]

private theorem slot_injective : Function.Injective slot := by decide

private theorem v4_cases_exb : ∀ v : Vertex 4,
    v = top4V ∨ (∃ j : Fin 5, v = lowV j) ∨ ∃ i : Fin 10, slot i = v := by decide

/-- The scaling `1` on `W₂`, `g0` on `W₃`. -/
private def sv (g0 : K) (i : Fin 10) : K := if (i : ℕ) < 6 then 1 else g0

/-- The point `η(u)` of the note (section 3) as polynomials in `u`. -/
private def eV (ρ : K) (u : Vertex 5) : MvPolynomial (Fin 10) K :=
  if u = tri 0 1 2 then X 0 else if u = tri 0 1 3 then X 1 else if u = tri 0 1 4 then X 2
  else if u = tri 0 2 3 then X 3 else if u = tri 0 2 4 then X 4 else if u = tri 0 3 4 then X 5
  else if u = tri 2 3 4 then X 6 - C ρ * X 3 else if u = tri 1 3 4 then X 7 - C ρ * X 1
  else if u = tri 1 2 4 then X 8 - C ρ * X 0 else if u = tri 1 2 3 then X 9 - C ρ * X 0 else 0

private theorem eV_face0 (g0 ρ : K) (i : Fin 10) :
    aeval (eV ρ) (pJ g0 (g0 * ρ) 0 (slot i)) = C (sv g0 i) * X i := by
  fin_cases i <;> simp (config := {decide := true}) [pJ, eV, slot, sv] <;> ring

private theorem eV_face4 (g0 ρ : K) (i : Fin 10) :
    aeval (eV ρ) (pJ g0 (g0 * ρ) 4 (slot i)) = C (sv g0 i) * mSub ρ i := by
  fin_cases i <;> simp (config := {decide := true}) [pJ, eV, slot, sv, mSub] <;> ring

private theorem eV_face3 (g0 ρ : K) (i : Fin 10) :
    aeval (eV ρ) (pJ g0 (g0 * ρ) 3 (slot i)) = C (sv g0 i) * m3Sub ρ i := by
  fin_cases i <;> simp (config := {decide := true}) [pJ, eV, slot, sv, m3Sub] <;> ring

private theorem E_face0 (g0 ρ : K) (h : MvPolynomial (Fin 10) K) :
    aeval (eV ρ) (aeval (pJ g0 (g0 * ρ) 0) (rename slot h)) = scl (sv g0) h := by
  have e := congrArg (fun f ↦ f (rename slot h))
    (MvPolynomial.comp_aeval (R := K) (pJ g0 (g0 * ρ) 0) (aeval (eV ρ)))
  simp only [AlgHom.comp_apply] at e
  have hf : ((fun v ↦ aeval (eV ρ) (pJ g0 (g0 * ρ) 0 v)) ∘ slot) = fun i ↦ C (sv g0 i) * X i := by
    funext i
    rw [Function.comp_apply, eV_face0 g0 ρ i]
  rw [e, aeval_rename, hf]
  rfl

private theorem E_face4 (g0 ρ : K) (h : MvPolynomial (Fin 10) K) :
    aeval (eV ρ) (aeval (pJ g0 (g0 * ρ) 4) (rename slot h)) = aeval (mSub ρ) (scl (sv g0) h) := by
  have e := congrArg (fun f ↦ f (rename slot h))
    (MvPolynomial.comp_aeval (R := K) (pJ g0 (g0 * ρ) 4) (aeval (eV ρ)))
  have e2 := congrArg (fun f ↦ f h)
    (MvPolynomial.comp_aeval (R := K) (fun i ↦ C (sv g0 i) * X i) (aeval (mSub ρ)))
  simp only [AlgHom.comp_apply] at e e2
  have hf : ((fun v ↦ aeval (eV ρ) (pJ g0 (g0 * ρ) 4 v)) ∘ slot) =
      fun i ↦ aeval (mSub ρ) (C (sv g0 i) * X i) := by
    funext i
    rw [Function.comp_apply, eV_face4 g0 ρ i]
    simp only [map_mul, aeval_C, aeval_X, algebraMap_eq]
  rw [e, aeval_rename, hf, scl, e2]

private theorem E_face3 (g0 ρ : K) (h : MvPolynomial (Fin 10) K) :
    aeval (eV ρ) (aeval (pJ g0 (g0 * ρ) 3) (rename slot h)) =
      aeval (m3Sub ρ) (scl (sv g0) h) := by
  have e := congrArg (fun f ↦ f (rename slot h))
    (MvPolynomial.comp_aeval (R := K) (pJ g0 (g0 * ρ) 3) (aeval (eV ρ)))
  have e2 := congrArg (fun f ↦ f h)
    (MvPolynomial.comp_aeval (R := K) (fun i ↦ C (sv g0 i) * X i) (aeval (m3Sub ρ)))
  simp only [AlgHom.comp_apply] at e e2
  have hf : ((fun v ↦ aeval (eV ρ) (pJ g0 (g0 * ρ) 3 v)) ∘ slot) =
      fun i ↦ aeval (m3Sub ρ) (C (sv g0 i) * X i) := by
    funext i
    rw [Function.comp_apply, eV_face3 g0 ρ i]
    simp only [map_mul, aeval_C, aeval_X, algebraMap_eq]
  rw [e, aeval_rename, hf, scl, e2]

private theorem lam1V_eq_exb (g0 ρ : K) (hg0 : g0 ≠ 0) :
    lam1V g0 (g0 * ρ) = C (g0 ^ 2) * rename slot (scl (fun i ↦ (sv g0 i)⁻¹) (lam1 ρ)) := by
  have e' : (C g0 : MvPolynomial (Vertex 4) K) * C g0⁻¹ = 1 := by
    rw [← C_mul, mul_inv_cancel₀ hg0, C_1]
  simp [lam1V, lam1, scl, slot, sv, map_mul, map_sub, map_add, map_pow]
  linear_combination (-(C g0 * X (lagW3 0) + C g0 * C ρ * X (lagW3 3))) * e'

/-! ### 6. The bridge -/

/-- **The exceptional structure statement on the 4-cube from the ten-slot version.** Two nonzero
homogeneous multiaffine top-free polynomials `H`, `L` on the 4-cube with
`H(J₀ η) L(J₄ η) = H(J₄ η) L(J₀ η)` and `H(J₀ η) L(J₃ η) = H(J₃ η) L(J₀ η)` for all `η`
(`J_i = S2Z.loJ g0 g3 i`) are, up to a common factor, `(c, 1)`, `(c λ₁, 1)` or `(1, c λ₁)`,
provided `ExcFin10 (g3 / g0)` holds. -/
theorem exc_vertex4 [CharZero K] {g0 g3 : K} (hg0 : g0 ≠ 0) (hg3 : g3 ≠ 0)
    (hfin : ExcFin10 (g3 / g0))
    {H L : MvPolynomial (Vertex 4) K} {k a : ℕ}
    (hH : H.IsHomogeneous k) (hL : L.IsHomogeneous a) (hH0 : H ≠ 0) (hL0 : L ≠ 0)
    (hHMA : ∀ v, H.degreeOf v ≤ 1) (hLMA : ∀ v, L.degreeOf v ≤ 1)
    (hHtop : H.degreeOf top4V = 0) (hLtop : L.degreeOf top4V = 0)
    (hLO4 : ∀ η : Vertex 5 → K,
      eval (S2Z.loJ g0 g3 0 η) H * eval (S2Z.loJ g0 g3 4 η) L =
        eval (S2Z.loJ g0 g3 4 η) H * eval (S2Z.loJ g0 g3 0 η) L)
    (hLO3 : ∀ η : Vertex 5 → K,
      eval (S2Z.loJ g0 g3 0 η) H * eval (S2Z.loJ g0 g3 3 η) L =
        eval (S2Z.loJ g0 g3 3 η) H * eval (S2Z.loJ g0 g3 0 η) L) :
    (∃ c : K, H = C c * L) ∨ (∃ c : K, H = C c * Cell03LO04.lam1V g0 g3 * L) ∨
      (∃ c : K, C c * L = Cell03LO04.lam1V g0 g3 * H) := by
  classical
  obtain ⟨ρ, rfl⟩ : ∃ ρ, g3 = g0 * ρ := ⟨g3 / g0, by field_simp⟩
  rw [mul_div_cancel_left₀ ρ hg0] at hfin
  -- the identities as polynomials in `η`
  have hI : aeval (pJ g0 (g0 * ρ) 0) H * aeval (pJ g0 (g0 * ρ) 4) L =
      aeval (pJ g0 (g0 * ρ) 4) H * aeval (pJ g0 (g0 * ρ) 0) L := by
    apply MvPolynomial.funext
    intro η
    simp only [map_mul, ← eval_loJ_eq]
    exact hLO4 η
  have hI3 : aeval (pJ g0 (g0 * ρ) 0) H * aeval (pJ g0 (g0 * ρ) 3) L =
      aeval (pJ g0 (g0 * ρ) 3) H * aeval (pJ g0 (g0 * ρ) 0) L := by
    apply MvPolynomial.funext
    intro η
    simp only [map_mul, ← eval_loJ_eq]
    exact hLO3 η
  -- lowest terms
  obtain ⟨H', L', G, hrel, rfl, rfl⟩ :=
    UniqueFactorizationMonoid.exists_reduced_factors' H L hL0
  have hG0 : G ≠ 0 := left_ne_zero_of_mul hL0
  have hH'0 : H' ≠ 0 := right_ne_zero_of_mul hH0
  have hL'0 : L' ≠ 0 := right_ne_zero_of_mul hL0
  obtain ⟨_, k', _, _, hH'h⟩ := S2Z.isHomogeneous_of_mul_isHomogeneous hG0 hH'0 hH
  obtain ⟨_, a', _, _, hL'h⟩ := S2Z.isHomogeneous_of_mul_isHomogeneous hG0 hL'0 hL
  have hdH : ∀ v, degreeOf v H' ≤ degreeOf v (G * H') := fun v ↦ by
    rw [degreeOf_mul_eq hG0 hH'0]; omega
  have hdL : ∀ v, degreeOf v L' ≤ degreeOf v (G * L') := fun v ↦ by
    rw [degreeOf_mul_eq hG0 hL'0]; omega
  have hGt : degreeOf top4V G = 0 := by
    have := degreeOf_mul_eq (n := top4V) hG0 hH'0; omega
  have hH't : degreeOf top4V H' = 0 := by have := hdH top4V; omega
  have hL't : degreeOf top4V L' = 0 := by have := hdL top4V; omega
  have hPG : aeval (pJ g0 (g0 * ρ) 0) G ≠ 0 := fun h ↦ hG0 (eq_zero_of_pJ0 _ hg0 hGt h)
  have hQG : aeval (pJ g0 (g0 * ρ) 4) G ≠ 0 := fun h ↦ hG0 (eq_zero_of_pJ4 _ hg3 hGt h)
  have hI' : aeval (pJ g0 (g0 * ρ) 0) H' * aeval (pJ g0 (g0 * ρ) 4) L' =
      aeval (pJ g0 (g0 * ρ) 4) H' * aeval (pJ g0 (g0 * ρ) 0) L' := by
    simp only [map_mul] at hI
    have h0 : (aeval (pJ g0 (g0 * ρ) 0) G * aeval (pJ g0 (g0 * ρ) 4) G) *
        (aeval (pJ g0 (g0 * ρ) 0) H' * aeval (pJ g0 (g0 * ρ) 4) L' -
          aeval (pJ g0 (g0 * ρ) 4) H' * aeval (pJ g0 (g0 * ρ) 0) L') = 0 := by
      linear_combination hI
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero hPG hQG))
  -- the slots `bot`, `s₀`, `s₁`, `s₂`
  have hlow : ∀ j : Fin 4, pderiv (lowV j.castSucc) L' = 0 ∧ pderiv (lowV j.castSucc) H' = 0 := by
    intro j
    have hd := congrArg (pderiv (lowX j.castSucc)) hI'
    simp only [Derivation.leibniz, smul_eq_mul, pd_face0, pd_face4_zero] at hd
    exact wron_step_exb hg0 hg3 hrel hL'0 hL'h hH't hL't _ (by linear_combination hd) hI'
  -- the slot `s₃`
  have h4 : pderiv (lowV 4) L' = 0 ∧ pderiv (lowV 4) H' = 0 := by
    have hd := congrArg (pderiv (lowX 4)) hI'
    have e1 : pderiv (lowV 1) L' = 0 := (hlow 1).1
    have e2 : pderiv (lowV 1) H' = 0 := (hlow 1).2
    simp only [Derivation.leibniz, smul_eq_mul, pd_face0, pd_face4_s3, e1, e2, map_zero] at hd
    exact wron_step_exb hg0 hg3 hrel hL'0 hL'h hH't hL't _ (by linear_combination hd) hI'
  have hfree : ∀ j : Fin 5, degreeOf (lowV j) H' = 0 ∧ degreeOf (lowV j) L' = 0 := by
    intro j
    have hj : pderiv (lowV j) L' = 0 ∧ pderiv (lowV j) H' = 0 := by
      fin_cases j
      exacts [hlow 0, hlow 1, hlow 2, hlow 3, h4]
    exact ⟨degreeOf_eq_zero_of_pderiv_exb hj.2, degreeOf_eq_zero_of_pderiv_exb hj.1⟩
  -- `H'`, `L'` live on the ten slots
  have hvars : ∀ F : MvPolynomial (Vertex 4) K, F.degreeOf top4V = 0 →
      (∀ j, F.degreeOf (lowV j) = 0) → (F.vars : Set (Vertex 4)) ⊆ Set.range slot := by
    intro F ht hl v hv
    have hv' := mem_vars_iff_degreeOf_ne_zero.mp (Finset.mem_coe.mp hv)
    rcases v4_cases_exb v with rfl | ⟨j, rfl⟩ | ⟨i, rfl⟩
    · exact absurd ht hv'
    · exact absurd (hl j) hv'
    · exact ⟨i, rfl⟩
  obtain ⟨h, rfl⟩ := exists_rename_eq_of_vars_subset_range H' slot slot_injective
    (hvars H' hH't fun j ↦ (hfree j).1)
  obtain ⟨l, rfl⟩ := exists_rename_eq_of_vars_subset_range L' slot slot_injective
    (hvars L' hL't fun j ↦ (hfree j).2)
  -- the scaled ten-variable pair
  have hsv : ∀ i, sv g0 i ≠ 0 := fun i ↦ by
    unfold sv; split_ifs
    · exact one_ne_zero
    · exact hg0
  have hback : ∀ p, scl (fun i ↦ (sv g0 i)⁻¹) (scl (sv g0) p) = p := fun p ↦ by
    have e : (fun i ↦ (sv g0 i)⁻¹ * sv g0 i) = fun _ ↦ (1 : K) :=
      funext fun i ↦ inv_mul_cancel₀ (hsv i)
    rw [scl_scl, e, scl_one]
  have hfwd : ∀ p, scl (sv g0) (scl (fun i ↦ (sv g0 i)⁻¹) p) = p := fun p ↦ by
    have e : (fun i ↦ sv g0 i * (sv g0 i)⁻¹) = fun _ ↦ (1 : K) :=
      funext fun i ↦ mul_inv_cancel₀ (hsv i)
    rw [scl_scl, e, scl_one]
  have hne : ∀ p : MvPolynomial (Fin 10) K, rename slot p ≠ 0 → scl (sv g0) p ≠ 0 := by
    intro p hp h0
    have := congrArg (scl fun i ↦ (sv g0 i)⁻¹) h0
    rw [hback, map_zero] at this
    exact hp (by rw [this, map_zero])
  have hMA : ∀ p : MvPolynomial (Fin 10) K, (∀ v, degreeOf v (rename slot p) ≤ 1) →
      IsMA (scl (sv g0) p) := by
    intro p hp i
    rw [degreeOf_scl hsv, ← degreeOf_rename_of_injective slot_injective]
    exact hp _
  have hrel1 : IsRelPrime h l :=
    isRelPrime_of_map_exb (rename slot).toRingHom (killCompl slot_injective).toRingHom
      (fun x ↦ killCompl_rename_app slot_injective x) hrel
  have hrelT : IsRelPrime (scl (sv g0) h) (scl (sv g0) l) := by
    apply isRelPrime_of_map_exb (scl fun i ↦ (sv g0 i)⁻¹).toRingHom (scl (sv g0)).toRingHom
      (fun x ↦ hfwd x)
    show IsRelPrime (scl _ (scl _ h)) (scl _ (scl _ l))
    rw [hback, hback]
    exact hrel1
  have hident : aeval (mSub ρ) (scl (sv g0) h) * scl (sv g0) l =
      scl (sv g0) h * aeval (mSub ρ) (scl (sv g0) l) := by
    have e := congrArg (aeval (eV ρ)) hI'
    simp only [map_mul, E_face0, E_face4] at e
    linear_combination -e
  -- the extra step: the face `3`, or a slot `w23`, `l1`, `l2` that `G` involves
  have hextra : aeval (m3Sub ρ) (scl (sv g0) h) * scl (sv g0) l =
        scl (sv g0) h * aeval (m3Sub ρ) (scl (sv g0) l) ∨
      ((scl (sv g0) h).degreeOf 5 = 0 ∧ (scl (sv g0) l).degreeOf 5 = 0) ∨
      ((scl (sv g0) h).degreeOf 7 = 0 ∧ (scl (sv g0) l).degreeOf 7 = 0) ∨
      ((scl (sv g0) h).degreeOf 8 = 0 ∧ (scl (sv g0) l).degreeOf 8 = 0) := by
    by_cases hG3 : aeval (pJ g0 (g0 * ρ) 3) G = 0
    · right
      have hdeg : ∀ i : Fin 10, G.degreeOf (slot i) ≠ 0 →
          (scl (sv g0) h).degreeOf i = 0 ∧ (scl (sv g0) l).degreeOf i = 0 := by
        intro i hi
        rw [degreeOf_scl hsv, degreeOf_scl hsv,
          ← degreeOf_rename_of_injective (p := h) slot_injective i,
          ← degreeOf_rename_of_injective (p := l) slot_injective i]
        have e1 := hHMA (slot i)
        have e2 := hLMA (slot i)
        rw [degreeOf_mul_eq hG0 hH'0] at e1
        rw [degreeOf_mul_eq hG0 hL'0] at e2
        omega
      by_cases d5 : G.degreeOf (slot 5) = 0
      · by_cases d7 : G.degreeOf (slot 7) = 0
        · by_cases d8 : G.degreeOf (slot 8) = 0
          · exact absurd (eq_zero_of_pJ3 hg0 hg3 hGt d5 d7 d8 hG3) hG0
          · exact Or.inr (Or.inr (hdeg 8 d8))
        · exact Or.inr (Or.inl (hdeg 7 d7))
      · exact Or.inl (hdeg 5 d5)
    · left
      simp only [map_mul] at hI3
      have h0 : (aeval (pJ g0 (g0 * ρ) 0) G * aeval (pJ g0 (g0 * ρ) 3) G) *
          (aeval (pJ g0 (g0 * ρ) 0) (rename slot h) * aeval (pJ g0 (g0 * ρ) 3) (rename slot l) -
            aeval (pJ g0 (g0 * ρ) 3) (rename slot h) *
              aeval (pJ g0 (g0 * ρ) 0) (rename slot l)) = 0 := by
        linear_combination hI3
      have hI3' := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left (mul_ne_zero hPG hG3))
      have e := congrArg (aeval (eV ρ)) hI3'
      simp only [map_mul, E_face0, E_face3] at e
      linear_combination -e
  have key := hfin (scl (sv g0) h) (scl (sv g0) l) k' a'
    (isHomogeneous_scl hsv ((IsHomogeneous.rename_isHomogeneous_iff slot_injective).mp hH'h))
    (isHomogeneous_scl hsv ((IsHomogeneous.rename_isHomogeneous_iff slot_injective).mp hL'h))
    (hne h hH'0) (hne l hL'0)
    (hMA h fun v ↦ (hdH v).trans (hHMA v)) (hMA l fun v ↦ (hdL v).trans (hLMA v))
    hrelT hident hextra
  -- back to the 4-cube
  have hTlam := lam1V_eq_exb g0 ρ hg0
  have hT : ∀ p q : MvPolynomial (Fin 10) K, p = q →
      rename slot (scl (fun i ↦ (sv g0 i)⁻¹) p) = rename slot (scl (fun i ↦ (sv g0 i)⁻¹) q) :=
    fun p q hpq ↦ by rw [hpq]
  rcases key with ⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩
  · left
    refine ⟨c, ?_⟩
    have e := hT _ _ hc
    simp only [map_mul, algHom_C, hback, algebraMap_eq] at e
    linear_combination G * e
  · right; left
    refine ⟨c * (g0 ^ 2)⁻¹, ?_⟩
    have e := hT _ _ hc
    simp only [map_mul, algHom_C, hback, algebraMap_eq] at e
    have ec : (C (c * (g0 ^ 2)⁻¹) : MvPolynomial (Vertex 4) K) * C (g0 ^ 2) = C c := by
      rw [← C_mul]
      congr 1
      field_simp
    linear_combination G * e - C (c * (g0 ^ 2)⁻¹) * G * rename slot l * hTlam -
      G * rename slot (scl (fun i ↦ (sv g0 i)⁻¹) (lam1 ρ)) * rename slot l * ec
  · right; right
    refine ⟨c * g0 ^ 2, ?_⟩
    have e := hT _ _ hc
    simp only [map_mul, algHom_C, hback, algebraMap_eq] at e
    have ec : (C (c * g0 ^ 2) : MvPolynomial (Vertex 4) K) = C c * C (g0 ^ 2) := C_mul
    linear_combination (-(G * rename slot h)) * hTlam + (C (g0 ^ 2) * G) * e +
      (G * rename slot l) * ec

end IntegrableSystems.BHCC.GlobalO1Branch2W2.Cell03Exc
