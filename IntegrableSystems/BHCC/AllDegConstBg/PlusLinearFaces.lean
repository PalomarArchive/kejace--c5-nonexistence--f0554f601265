module

public import IntegrableSystems.BHCC.AllDegConstBg.PlusDefs
public import IntegrableSystems.BHCC.AllMinusAllDeg.LinearFaces
public import IntegrableSystems.BHCC.AllMinusAllDeg.ThirdJet
public import IntegrableSystems.BHCC.AllMinusAllDeg.HighDegInjectivity

/-!
# All-plus linear 5-cube faces, sign-twist duality, and the even-degree operator `defectEven`

Defines:
- `linSolPlus z x := g5 x * linSol (fun v ↦ g5 v.val * z v) x`, the unique all-plus linear
  5-cube solution solving `∑ v, x_{F(v)} = 0` on all ten 4-faces;
- `defectPlus F z i := F(L⁺_i) - F(L⁺_0) + F(U⁺_i) - F(U⁺_0)` (the all-plus defect operator);
- `defectEven G y i := G(L_i) - G(L_0) + G(U_i) - G(U_0)` on `AllMinusAllDeg.linSol`;
- Exact sign-twist duality `defectPlus_eq_defectEval_of_odd` and `defectPlus_eq_defectEven_of_even`:
  * For every ODD `d`, `defectPlus F = 0 ↔ AllMinusAllDeg.defectEval (signTwist F) = 0`,
    giving `ker_defectPlus_deg3` and `defectPlus_injective_of_odd_ge_five` as immediate corollaries
    of `AllMinusAllDeg` with ZERO extra certificates!
  * For every EVEN `d`, `defectPlus F = 0 ↔ defectEven (signTwist F) = 0`, where `defectEven`
    commutes directly with `δ = ∑_v ∂_v`, `rev4V`, and `anti4V`!
-/

@[expose] public section

namespace IntegrableSystems.BHCC.AllDegConstBg

open Cube MvPolynomial IntegrableSystems.BHCC
open IntegrableSystems.BHCC.AllMinusAllDeg

section PlusLinear

variable {R : Type*} [CommRing R]

/-- The unique 5-cube extension of `z` solving all ten all-plus linear face equations
`∑ v, x_{F(v)} = 0`. -/
def linSolPlus (z : InitialData 4 R) (x : Vertex 5) : R :=
  g5 x * linSol (fun v ↦ g5 v.val * z v) x

/-- Lower face `j` of the all-plus linear 5-cube solution. -/
def linLowerPlus (z : InitialData 4 R) (j : Fin 5) : Vertex 4 → R :=
  fun v ↦ linSolPlus z (Fin.insertNth j false v)

/-- Upper face `i` of the all-plus linear 5-cube solution. -/
def linUpperPlus (z : InitialData 4 R) (i : Fin 5) : Vertex 4 → R :=
  fun v ↦ linSolPlus z (Fin.insertNth i true v)

theorem linSolPlus_initial (z : InitialData 4 R) (v : InitialVertex 4) :
    linSolPlus z v.val = z v := by
  unfold linSolPlus
  rw [linSol_initial, ← mul_assoc, altSign_sq, one_mul]

theorem linSolPlus_face (z : InitialData 4 R) (i : Fin 5) (b : Bool) :
    ∑ v : Vertex 4, linSolPlus z (Fin.insertNth i b v) = 0 := by
  unfold linSolPlus
  cases b
  · have h := linSol_face (fun v ↦ g5 v.val * z v) i false
    simpa only [g5_insertNth_false] using h
  · have h := linSol_face (fun v ↦ g5 v.val * z v) i true
    simp only [g5_insertNth_true, neg_mul, Finset.sum_neg_distrib, h, neg_zero]

theorem linSolPlus_unique {z : InitialData 4 R} {w : Vertex 5 → R}
    (hinit : ∀ v : InitialVertex 4, w v.val = z v)
    (hlow : ∀ j : Fin 5, ∑ v : Vertex 4, w (Fin.insertNth j false v) = 0)
    (hup0 : ∑ v : Vertex 4, w (Fin.insertNth 0 true v) = 0) :
    w = linSolPlus z := by
  let w' : Vertex 5 → R := fun x ↦ g5 x * w x
  have hw' : w' = linSol (fun v ↦ g5 v.val * z v) := by
    refine linSol_unique (fun v ↦ by simp [w', hinit v]) (fun j ↦ ?_) ?_
    · have h : ∑ v : Vertex 4, g4 v * w' (Fin.insertNth j false v) =
          ∑ v : Vertex 4, w (Fin.insertNth j false v) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [w', g5_insertNth_false, ← mul_assoc, altSign_sq, one_mul]
      rw [h, hlow j]
    · have h : ∑ v : Vertex 4, g4 v * w' (Fin.insertNth 0 true v) =
          -∑ v : Vertex 4, w (Fin.insertNth 0 true v) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp only [w', g5_insertNth_true, mul_neg, neg_mul, ← mul_assoc, altSign_sq, one_mul]
      rw [h, hup0, neg_zero]
  funext x
  have hx := congrFun hw' x
  unfold linSolPlus
  rw [← hx]
  simp only [w', ← mul_assoc, altSign_sq, one_mul]

/-- Linear all-plus face sum on a lower face when all initial vertices vanish. -/
theorem sum_lowerPlus_of_initial_zero {δ : Vertex 5 → R}
    (hinit : ∀ v : InitialVertex 4, δ v.val = 0) (j : Fin 5) :
    ∑ v : Vertex 4, δ (Fin.insertNth j false v) = δ (Fin.insertNth j false top4V) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ top4V)]
  have hzero :
      ∑ v ∈ (Finset.univ : Finset (Vertex 4)).erase top4V, δ (Fin.insertNth j false v) = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    exact hinit ⟨_, lower4_of_ne_top j (Finset.ne_of_mem_erase hv)⟩
  rw [hzero, add_zero]

/-- Linear all-plus face sum on an upper face when all initial vertices vanish. -/
theorem sum_upperPlus_of_initial_zero {δ : Vertex 5 → R}
    (hinit : ∀ v : InitialVertex 4, δ v.val = 0) (i : Fin 5) :
    ∑ v : Vertex 4, δ (Fin.insertNth i true v) =
      δ top5V + ∑ j ∈ (Finset.univ : Finset (Fin 5)).erase i, δ (Fin.insertNth j false top4V) := by
  let δ' : Vertex 5 → R := fun x ↦ g5 x * δ x
  have hinit' : ∀ v : InitialVertex 4, δ' v.val = 0 := fun v ↦ by simp [δ', hinit v]
  have h := sum_upper_of_initial_zero hinit' i
  have hlhs : ∑ v : Vertex 4, g4 v * δ' (Fin.insertNth i true v) =
      -∑ v : Vertex 4, δ (Fin.insertNth i true v) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [δ', g5_insertNth_true, mul_neg, neg_mul, ← mul_assoc, altSign_sq, one_mul]
  have htop5 : g5 (R := R) top5V = -1 := by
    have hw : weight top5V = 5 := by decide
    norm_num [g5, altSign, hw]
  have hlow4 (j : Fin 5) : g5 (R := R) (Fin.insertNth j false top4V) = 1 := by
    rw [g5_insertNth_false, g4_top]
  rw [hlhs] at h
  have hsum_r : ∑ j ∈ (Finset.univ : Finset (Fin 5)).erase i,
        (-1 : R) * δ' (Fin.insertNth j false top4V) =
      -∑ j ∈ (Finset.univ : Finset (Fin 5)).erase i, δ (Fin.insertNth j false top4V) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [δ', hlow4 j, one_mul, neg_one_mul]
  rw [hsum_r] at h
  simp only [δ', htop5, neg_one_mul] at h
  linear_combination -h

/-! ## The all-plus defect operator `defectPlus` and the twisted operator `defectEven` -/

/-- All-plus 5-cube defect operator: `P(L⁺_i) - P(L⁺_0) + P(U⁺_i) - P(U⁺_0)`. -/
def defectPlus (P : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (i : Fin 5) : R :=
  eval (linLowerPlus z i) P - eval (linLowerPlus z 0) P +
  eval (linUpperPlus z i) P - eval (linUpperPlus z 0) P

/-- Even-degree twisted defect operator on `AllMinusAllDeg.linSol`:
`G(L_i) - G(L_0) + G(U_i) - G(U_0)`. -/
def defectEven (G : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (i : Fin 5) : R :=
  eval (linLower z i) G - eval (linLower z 0) G +
  eval (linUpper z i) G - eval (linUpper z 0) G

@[simp] theorem defectEven_zero (z : InitialData 4 R) (i : Fin 5) :
    defectEven (0 : MvPolynomial (Vertex 4) R) z i = 0 := by simp [defectEven]

theorem defectEven_add (P Q : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (i : Fin 5) :
    defectEven (P + Q) z i = defectEven P z i + defectEven Q z i := by
  simp only [defectEven, map_add]; ring

theorem defectEven_sub (P Q : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (i : Fin 5) :
    defectEven (P - Q) z i = defectEven P z i - defectEven Q z i := by
  simp only [defectEven, map_sub]; ring

theorem defectEven_smul (c : R) (P : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (i : Fin 5) :
    defectEven (c • P) z i = c * defectEven P z i := by
  simp only [defectEven, smul_eq_C_mul, map_mul, eval_C]; ring

theorem defectEven_C_mul (c : R) (P : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (i : Fin 5) :
    defectEven (C c * P) z i = c * defectEven P z i := by
  simp only [defectEven, map_mul, eval_C]; ring

theorem defectEven_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Vertex 4) R)
    (z : InitialData 4 R) (i : Fin 5) :
    defectEven (∑ a ∈ s, f a) z i = ∑ a ∈ s, defectEven (f a) z i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, defectEven_add, ih]

theorem defectEven_map {S : Type*} [CommRing S] (φ : R →+* S)
    (P : MvPolynomial (Vertex 4) R) (z : InitialData 4 R) (i : Fin 5) :
    defectEven (MvPolynomial.map φ P) (fun v ↦ φ (z v)) i = φ (defectEven P z i) := by
  simp only [defectEven, map_add, map_sub]
  have hL (j : Fin 5) :
      eval (linLower (fun v ↦ φ (z v)) j) (MvPolynomial.map φ P) = φ (eval (linLower z j) P) := by
    have hfun : linLower (fun v ↦ φ (z v)) j = fun v ↦ φ (linLower z j v) :=
      funext fun v ↦ linLower_map φ z j v
    rw [hfun, eval_map_comp]
  have hU (j : Fin 5) :
      eval (linUpper (fun v ↦ φ (z v)) j) (MvPolynomial.map φ P) = φ (eval (linUpper z j) P) := by
    have hfun : linUpper (fun v ↦ φ (z v)) j = fun v ↦ φ (linUpper z j v) :=
      funext fun v ↦ linUpper_map φ z j v
    rw [hfun, eval_map_comp]
  rw [hL i, hL 0, hU i, hU 0]

/-! ## Sign-twist duality between `defectPlus`, `defectEval`, and `defectEven` -/

theorem eval_linLowerPlus_eq_signTwist (F : MvPolynomial (Vertex 4) R)
    (z : InitialData 4 R) (j : Fin 5) :
    eval (linLowerPlus z j) F = eval (linLower (fun v ↦ g5 v.val * z v) j) (signTwist F) := by
  rw [eval_signTwist]
  have hfun : linLowerPlus z j = fun v ↦ g4 v * linLower (fun v ↦ g5 v.val * z v) j v := by
    funext v
    simp [linLowerPlus, linSolPlus, linLower, g5_insertNth_false]
  rw [hfun]

theorem eval_linUpperPlus_eq_signTwist {d : ℕ} {F : MvPolynomial (Vertex 4) R}
    (hF : homogSqPart d F = F) (z : InitialData 4 R) (i : Fin 5) :
    eval (linUpperPlus z i) F =
      (-1 : R) ^ d * eval (linUpper (fun v ↦ g5 v.val * z v) i) (signTwist F) := by
  have hst : homogSqPart d (signTwist F) = signTwist F := by
    rw [← signTwist_homogSqPart, hF]
  rw [← hst, ← eval_neg_homogSqPart, hst, eval_signTwist]
  have hfun : linUpperPlus z i = fun v ↦ g4 v * -linUpper (fun v ↦ g5 v.val * z v) i v := by
    funext v
    simp [linUpperPlus, linSolPlus, linUpper, g5_insertNth_true]
  rw [hfun]

/-- For ODD `d`, `defectPlus F z i` equals `AllMinusAllDeg.defectEval (signTwist F) y i`. -/
theorem defectPlus_eq_defectEval_of_odd {d : ℕ} (hodd : Odd d)
    {F : MvPolynomial (Vertex 4) R} (hF : homogSqPart d F = F)
    (z : InitialData 4 R) (i : Fin 5) :
    defectPlus F z i = defectEval (signTwist F) (fun v ↦ g5 v.val * z v) i := by
  unfold defectPlus defectEval
  rw [eval_linLowerPlus_eq_signTwist, eval_linLowerPlus_eq_signTwist,
    eval_linUpperPlus_eq_signTwist hF, eval_linUpperPlus_eq_signTwist hF,
    hodd.neg_one_pow]
  ring

/-- For EVEN `d`, `defectPlus F z i` equals `defectEven (signTwist F) y i`. -/
theorem defectPlus_eq_defectEven_of_even {d : ℕ} (heven : Even d)
    {F : MvPolynomial (Vertex 4) R} (hF : homogSqPart d F = F)
    (z : InitialData 4 R) (i : Fin 5) :
    defectPlus F z i = defectEven (signTwist F) (fun v ↦ g5 v.val * z v) i := by
  unfold defectPlus defectEven
  rw [eval_linLowerPlus_eq_signTwist, eval_linLowerPlus_eq_signTwist,
    eval_linUpperPlus_eq_signTwist hF, eval_linUpperPlus_eq_signTwist hF,
    heven.neg_one_pow]
  ring

private theorem twist_init_invol (y : InitialData 4 R) :
    (fun v : InitialVertex 4 ↦ g5 v.val * (g5 v.val * y v)) = y := by
  funext v
  rw [← mul_assoc, altSign_sq, one_mul]

/-- If `defectPlus F = 0` for homogeneous ODD `F`, then `defectEval (signTwist F) = 0`. -/
theorem defectEval_signTwist_of_defectPlus_odd {d : ℕ} (hodd : Odd d)
    {F : MvPolynomial (Vertex 4) R} (hF : homogSqPart d F = F)
    (hdef : ∀ (z : InitialData 4 R) (i : Fin 5), defectPlus F z i = 0)
    (y : InitialData 4 R) (i : Fin 5) :
    defectEval (signTwist F) y i = 0 := by
  have h := hdef (fun v ↦ g5 v.val * y v) i
  rw [defectPlus_eq_defectEval_of_odd hodd hF, twist_init_invol] at h
  exact h

/-- If `defectPlus F = 0` for homogeneous EVEN `F`, then `defectEven (signTwist F) = 0`. -/
theorem defectEven_signTwist_of_defectPlus_even {d : ℕ} (heven : Even d)
    {F : MvPolynomial (Vertex 4) R} (hF : homogSqPart d F = F)
    (hdef : ∀ (z : InitialData 4 R) (i : Fin 5), defectPlus F z i = 0)
    (y : InitialData 4 R) (i : Fin 5) :
    defectEven (signTwist F) y i = 0 := by
  have h := hdef (fun v ↦ g5 v.val * y v) i
  rw [defectPlus_eq_defectEven_of_even heven hF, twist_init_invol] at h
  exact h

end PlusLinear

/-! ## Immediate ODD-degree corollaries from `AllMinusAllDeg` (zero certificates!) -/

/-- **Degree-3 all-plus kernel:** `ker(defectPlus)` on cubics is spanned by `elemSym 3`. -/
theorem ker_defectPlus_deg3 {K : Type*} [Field K] [CharZero K]
    (C3 : MvPolynomial (Vertex 4) K)
    (hC3 : homogSqPart 3 C3 = C3)
    (hdef : ∀ (z : InitialData 4 K) (i : Fin 5), defectPlus C3 z i = 0) :
    ∃ κ : K, C3 = C κ * elemSym 3 := by
  have hst : homogSqPart 3 (signTwist C3) = signTwist C3 := by
    rw [← signTwist_homogSqPart, hC3]
  have hdef' : ∀ (y : InitialData 4 K) (i : Fin 5), defectEval (signTwist C3) y i = 0 :=
    defectEval_signTwist_of_defectPlus_odd ⟨1, rfl⟩ hC3 hdef
  have hspan := ker_defectEval_deg3 (signTwist C3) hst hdef'
  rw [Submodule.mem_span_singleton] at hspan
  obtain ⟨κ, hκ⟩ := hspan
  refine ⟨κ, ?_⟩
  have hmv := congrArg (toMvPoly 3) hκ
  rw [map_smul, toMvPoly_ofMvPoly, toMvPoly_ofMvPoly, hst, smul_eq_C_mul] at hmv
  have he3 : homogSqPart 3 (elemSymSigned (n := 4) (R := K) 3) = elemSymSigned 3 := by
    rw [← signTwist_elemSym, ← signTwist_homogSqPart, homogSqPart_elemSym, ite_eq_left rfl]
  rw [he3] at hmv
  apply signTwist_injective
  rw [map_mul, signTwist_C, signTwist_elemSym]
  exact hmv.symm

/-- **Odd higher-degree all-plus injectivity (`d = 5, 7, 9, 11, 13, 15`):**
direct corollary of `AllMinusAllDeg.defectEval_injective_of_ge_four`. -/
theorem defectPlus_injective_of_odd_ge_five {K : Type*} [Field K] [CharZero K]
    {d : ℕ} (hd : 5 ≤ d) (hodd : Odd d)
    (F : MvPolynomial (Vertex 4) K)
    (hF : homogSqPart d F = F)
    (hdef : ∀ (z : InitialData 4 K) (i : Fin 5), defectPlus F z i = 0) :
    F = 0 := by
  have hst : homogSqPart d (signTwist F) = signTwist F := by
    rw [← signTwist_homogSqPart, hF]
  have hdef' : ∀ (y : InitialData 4 K) (i : Fin 5), defectEval (signTwist F) y i = 0 :=
    defectEval_signTwist_of_defectPlus_odd hodd hF hdef
  have h0 := defectEval_injective_of_ge_four (by omega) (signTwist F) hst hdef'
  exact signTwist_injective (by rw [h0, map_zero])

/-! ## Translation lowering and `C₂ × C₂` symmetries of `defectEven` -/

private theorem eval_poly_shift' {σ R : Type*} [CommRing R] (x : σ → R) (s : R)
    (F : MvPolynomial σ R) :
    Polynomial.eval s (eval₂ Polynomial.C (fun v ↦ Polynomial.C (x v) + Polynomial.X) F) =
      eval (fun v ↦ x v + s) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq => simp [eval₂_add, map_add, ihp, ihq]
  | mul_X p v ihp => simp [eval₂_mul, map_mul, ihp]

private theorem coeff_zero_poly_shift' {σ R : Type*} [CommRing R] (x : σ → R)
    (F : MvPolynomial σ R) :
    (eval₂ Polynomial.C (fun v ↦ Polynomial.C (x v) + Polynomial.X) F).coeff 0 = eval x F := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_poly_shift']
  simp

private theorem coeff_one_poly_shift' {σ R : Type*} [Fintype σ] [CommRing R] (x : σ → R)
    (F : MvPolynomial σ R) :
    (eval₂ Polynomial.C (fun v ↦ Polynomial.C (x v) + Polynomial.X) F).coeff 1 =
      eval x (∑ v : σ, pderiv v F) := by
  classical
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq =>
    rw [eval₂_add, Polynomial.coeff_add, ihp, ihq]
    simp only [map_add, Finset.sum_add_distrib]
  | mul_X p v ihp =>
    rw [eval₂_mul, eval₂_X, mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C,
      Polynomial.coeff_mul_X, coeff_zero_poly_shift', ihp]
    have hpd : ∑ u : σ, pderiv u (p * X v) = (∑ u : σ, pderiv u p) * X v + p := by
      simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      have h1 : ∑ u : σ, (Pi.single u (1 : MvPolynomial σ R) v) = 1 := by
        rw [Finset.sum_eq_single v]
        · simp
        · intro u _ huv; simp [Pi.single_eq_of_ne (Ne.symm huv)]
        · intro h; exact absurd (Finset.mem_univ v) h
      rw [h1, mul_one]; ring
    rw [hpd, map_add, map_mul, eval_X]

/-- Translation lowering for `defectEven`: `defectEven G = 0 → defectEven (∑ v, ∂_v G) = 0`. -/
theorem defectEven_delta_of_zero {K : Type*} [Field K] [Infinite K]
    {F : MvPolynomial (Vertex 4) K}
    (hdef : ∀ (z : InitialData 4 K) (i : Fin 5), defectEven F z i = 0)
    (z : InitialData 4 K) (i : Fin 5) :
    defectEven (∑ v : Vertex 4, pderiv v F) z i = 0 := by
  classical
  let poly : Polynomial K :=
    eval₂ Polynomial.C (fun v ↦ Polynomial.C (linLower z i v) + Polynomial.X) F -
    eval₂ Polynomial.C (fun v ↦ Polynomial.C (linLower z 0 v) + Polynomial.X) F +
    eval₂ Polynomial.C (fun v ↦ Polynomial.C (linUpper z i v) + Polynomial.X) F -
    eval₂ Polynomial.C (fun v ↦ Polynomial.C (linUpper z 0 v) + Polynomial.X) F
  have hvanish : ∀ s : K, Polynomial.eval s poly = 0 := by
    intro s
    simp only [poly, Polynomial.eval_add, Polynomial.eval_sub, eval_poly_shift']
    have hL (j : Fin 5) : (fun v ↦ linLower z j v + s) = linLower (fun u ↦ z u + s) j := by
      funext v; exact (linSol_add_const z s (Fin.insertNth j false v)).symm
    have hU (j : Fin 5) : (fun v ↦ linUpper z j v + s) = linUpper (fun u ↦ z u + s) j := by
      funext v; exact (linSol_add_const z s (Fin.insertNth j true v)).symm
    rw [hL i, hL 0, hU i, hU 0]
    exact hdef (fun u ↦ z u + s) i
  have hpoly0 : poly = 0 := by
    by_contra hne
    obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset poly.roots.toFinset
    exact hs (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hvanish s)))
  have hc1 : poly.coeff 1 = 0 := by rw [hpoly0, Polynomial.coeff_zero]
  simpa only [poly, Polynomial.coeff_add, Polynomial.coeff_sub, coeff_one_poly_shift',
    defectEven] using hc1

/-- `defectEven` vanishing is invariant under coordinate reversal `rev4V`. -/
theorem defectEven_rename_rev4 {R : Type*} [CommRing R]
    {F : MvPolynomial (Vertex 4) R}
    (hdef : ∀ (z : InitialData 4 R) (i : Fin 5), defectEven F z i = 0)
    (z : InitialData 4 R) (i : Fin 5) :
    defectEven (rename rev4V F) z i = 0 := by
  let z' : InitialData 4 R := fun v ↦ z ⟨rev5V v.val, by rw [weight_rev5V]; exact v.2⟩
  have hsol : (fun x ↦ linSol z (rev5V x)) = linSol z' := by
    refine linSol_unique (fun v ↦ ?_) (fun j ↦ ?_) ?_
    · exact linSol_initial z ⟨rev5V v.val, by rw [weight_rev5V]; exact v.2⟩
    · have hsum :
          ∑ v : Vertex 4, g4 v * linSol z (rev5V (Fin.insertNth j false v)) =
            ∑ v : Vertex 4, g4 (rev4V v) * linSol z (Fin.insertNth (Fin.rev j) false (rev4V v)) := by
        refine Finset.sum_congr rfl fun v _ ↦ by rw [g4_rev4V, rev5V_insertNth]
      rw [hsum]
      exact (Fintype.sum_bijective rev4V rev4V_bijective _ _ (fun _ ↦ rfl)).trans
        (linSol_face z (Fin.rev j) false)
    · have hsum :
          ∑ v : Vertex 4, g4 v * linSol z (rev5V (Fin.insertNth 0 true v)) =
            ∑ v : Vertex 4, g4 (rev4V v) * linSol z (Fin.insertNth (Fin.rev 0) true (rev4V v)) := by
        refine Finset.sum_congr rfl fun v _ ↦ by rw [g4_rev4V, rev5V_insertNth]
      rw [hsum]
      exact (Fintype.sum_bijective rev4V rev4V_bijective _ _ (fun _ ↦ rfl)).trans
        (linSol_face z (Fin.rev 0) true)
  have hL (j : Fin 5) : linLower z j ∘ rev4V = linLower z' (Fin.rev j) := by
    funext v
    have h1 : Fin.insertNth j false (rev4V v) = rev5V (Fin.insertNth (Fin.rev j) false v) := by
      rw [rev5V_insertNth, Fin.rev_rev]
    simp only [Function.comp_apply, linLower, h1]
    exact congrFun hsol (Fin.insertNth (Fin.rev j) false v)
  have hU (j : Fin 5) : linUpper z j ∘ rev4V = linUpper z' (Fin.rev j) := by
    funext v
    have h1 : Fin.insertNth j true (rev4V v) = rev5V (Fin.insertNth (Fin.rev j) true v) := by
      rw [rev5V_insertNth, Fin.rev_rev]
    simp only [Function.comp_apply, linUpper, h1]
    exact congrFun hsol (Fin.insertNth (Fin.rev j) true v)
  have h1 := hdef z' (Fin.rev i)
  have h2 := hdef z' (Fin.rev 0)
  simp only [defectEven, eval_rename, hL, hU] at h1 h2 ⊢
  linear_combination h1 - h2

/-- `defectEven` vanishing is invariant under the bit-flip involution `anti4V`. -/
theorem defectEven_rename_anti4 {R : Type*} [CommRing R]
    {F : MvPolynomial (Vertex 4) R}
    (hdef : ∀ (z : InitialData 4 R) (i : Fin 5), defectEven F z i = 0)
    (z : InitialData 4 R) (i : Fin 5) :
    defectEven (rename anti4V F) z i = 0 := by
  let w : Vertex 5 → R := fun x ↦ linSol z (anti5V x)
  let z' : InitialData 4 R := fun v ↦ w v.val
  have hsol : w = linSol z' := by
    refine linSol_unique (fun _ ↦ rfl) (fun j ↦ ?_) ?_
    · have hsum :
          ∑ v : Vertex 4, g4 v * w (Fin.insertNth j false v) =
            ∑ v : Vertex 4, g4 (anti4V v) * linSol z (Fin.insertNth j true (anti4V v)) := by
        refine Finset.sum_congr rfl fun v _ ↦ by simp only [w, g4_anti4V, anti5V_insertNth, Bool.not_false]
      rw [hsum]
      exact (Fintype.sum_bijective anti4V anti4V_bijective _ _ (fun _ ↦ rfl)).trans
        (linSol_face z j true)
    · have hsum :
          ∑ v : Vertex 4, g4 v * w (Fin.insertNth 0 true v) =
            ∑ v : Vertex 4, g4 (anti4V v) * linSol z (Fin.insertNth 0 false (anti4V v)) := by
        refine Finset.sum_congr rfl fun v _ ↦ by simp only [w, g4_anti4V, anti5V_insertNth, Bool.not_true]
      rw [hsum]
      exact (Fintype.sum_bijective anti4V anti4V_bijective _ _ (fun _ ↦ rfl)).trans
        (linSol_face z 0 false)
  have hL (j : Fin 5) : linLower z j ∘ anti4V = linUpper z' j := by
    funext v
    have h1 : Fin.insertNth j false (anti4V v) = anti5V (Fin.insertNth j true v) := by
      rw [anti5V_insertNth, Bool.not_true]
    simp only [Function.comp_apply, linLower, linUpper, h1]
    exact congrFun hsol (Fin.insertNth j true v)
  have hU (j : Fin 5) : linUpper z j ∘ anti4V = linLower z' j := by
    funext v
    have h1 : Fin.insertNth j true (anti4V v) = anti5V (Fin.insertNth j false v) := by
      rw [anti5V_insertNth, Bool.not_false]
    simp only [Function.comp_apply, linLower, linUpper, h1]
    exact congrFun hsol (Fin.insertNth j false v)
  have h := hdef z' i
  simp only [defectEven, eval_rename, hL, hU] at h ⊢
  linear_combination h

end IntegrableSystems.BHCC.AllDegConstBg
