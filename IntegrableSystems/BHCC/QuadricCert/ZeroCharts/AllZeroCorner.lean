module

public import IntegrableSystems.BHCC.QuadricCert.ZeroCharts.FastJet

/-!
# All-zero Segre point exclusion (`r = (0, 0, 0, 0)`)

Kernel-checked three-stage jet tower:
1. Second jet (`55` single-term rows): kills all pairs `(u, v)` with `weight u ≤ 2 ∧ weight v ≤ 2`.
2. Third jet (`44` triangular square powers `c * h_k^2`): kills all pairs between weight 3 and weight ≤ 2.
3. Fourth jet (`6` triangular cube powers `c * h_k^3`): kills all 6 pairs between weight-3 vertices.

Only pairs `(v, 15)` (`v < 15`) survive, giving `quadPoly 0 h = X_top * (1 + ∑ a_v X_v)`,
which contradicts `Irreducible ∧ FullSupport`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.QuadricCert.ZeroCharts

open Cube MvPolynomial Function ConstantGradient
  CubeType.TropicalCross CubeType.JetCert IntegrableSystems.BHCC.QuadricCert

/-! ## Fast sparse symbolic evaluators at `r = 0` -/

private def z1Zero (e : Fin 26 → ℤ) (w : Fin 32) : ℤ :=
  match initIdxFast w with
  | some a => e a
  | none => 0

private def b2Fast (active : List (Fin 120)) (e : Fin 26 → ℤ) (j : Fin 5) : FPoly :=
  pscale (-1, []) <| psum 64 <| active.map fun k ↦
    let p := pairOfFast k
    let zu := z1Zero e (insertBitFast p.1 j false)
    let zv := z1Zero e (insertBitFast p.2 j false)
    if izero zu || izero zv then [] else [(zu * zv, [(k.val, 1)])]

private def q2Fast (active : List (Fin 120)) (e : Fin 26 → ℤ) (i : Fin 5) : FPoly :=
  pscale (-1, []) <| psum 64 <| active.map fun k ↦
    let p := pairOfFast k
    let zu := z1Zero e (insertBitFast p.1 i true)
    let zv := z1Zero e (insertBitFast p.2 i true)
    if izero zu || izero zv then [] else [(zu * zv, [(k.val, 1)])]

private def z2Fast (active : List (Fin 120)) (e : Fin 26 → ℤ) (t2 : FPoly) (w : Fin 32) : FPoly :=
  match w.val with
  | 31 => t2
  | 30 => b2Fast active e 0
  | 29 => b2Fast active e 1
  | 27 => b2Fast active e 2
  | 23 => b2Fast active e 3
  | 15 => b2Fast active e 4
  | _ => []

private def b3Fast (active : List (Fin 120)) (e : Fin 26 → ℤ) (j : Fin 5) : FPoly :=
  pscale (-1, []) <| psum 64 <| active.map fun k ↦
    let p := pairOfFast k
    let u := insertBitFast p.1 j false
    let v := insertBitFast p.2 j false
    let zu := z1Zero e u
    let zv := z1Zero e v
    let t1 := if izero zu then [] else pscale (zu, [(k.val, 1)]) (z2Fast active e [] v)
    let t2 := if izero zv then [] else pscale (zv, [(k.val, 1)]) (z2Fast active e [] u)
    padd t1 t2

private def q3Fast (active : List (Fin 120)) (e : Fin 26 → ℤ) (i : Fin 5) : FPoly :=
  let t2 := q2Fast active e 0
  pscale (-1, []) <| psum 64 <| active.map fun k ↦
    let p := pairOfFast k
    let u := insertBitFast p.1 i true
    let v := insertBitFast p.2 i true
    let zu := z1Zero e u
    let zv := z1Zero e v
    let t1 := if izero zu then [] else pscale (zu, [(k.val, 1)]) (z2Fast active e t2 v)
    let t2' := if izero zv then [] else pscale (zv, [(k.val, 1)]) (z2Fast active e t2 u)
    padd t1 t2'

private def z3Fast (active : List (Fin 120)) (e : Fin 26 → ℤ) (t3 : FPoly) (w : Fin 32) : FPoly :=
  match w.val with
  | 31 => t3
  | 30 => b3Fast active e 0
  | 29 => b3Fast active e 1
  | 27 => b3Fast active e 2
  | 23 => b3Fast active e 3
  | 15 => b3Fast active e 4
  | _ => []

private def q4Fast (active : List (Fin 120)) (e : Fin 26 → ℤ) (i : Fin 5) : FPoly :=
  let t2 := q2Fast active e 0
  let t3 := q3Fast active e 0
  pscale (-1, []) <| psum 64 <| active.map fun k ↦
    let p := pairOfFast k
    let u := insertBitFast p.1 i true
    let v := insertBitFast p.2 i true
    let zu := z1Zero e u
    let zv := z1Zero e v
    let p1 := if izero zu then [] else pscale (zu, [(k.val, 1)]) (z3Fast active e t3 v)
    let p2 :=
      match initIdxFast u, initIdxFast v with
      | none, none =>
        let z2u := z2Fast active e t2 u
        if fpolyEmpty z2u then []
        else pscale (1, [(k.val, 1)]) (pmul z2u (z2Fast active e t2 v))
      | _, _ => []
    let p3 := if izero zv then [] else pscale (zv, [(k.val, 1)]) (z3Fast active e t3 u)
    padd (padd p1 p2) p3

private def evalΔ3Fast (active : List (Fin 120)) (face : Fin 5) (e : Fin 26 → ℤ) : FPoly :=
  padd (q3Fast active e face) (pscale (-1, []) (q3Fast active e 0))

private def thirdMonomFast (active : List (Fin 120)) (face : Fin 5) (a b c : Fin 26) : FPoly :=
  let eval := evalΔ3Fast active face
  if a = b ∧ b = c then
    eval (basisInt a)
  else if a = b then
    padd (padd (eval (fun x ↦ basisInt c x + basisInt a x))
               (eval (fun x ↦ basisInt c x - basisInt a x)))
         (pscale (-2, []) (eval (basisInt c)))
  else if a = c then
    padd (padd (eval (fun x ↦ basisInt b x + basisInt a x))
               (eval (fun x ↦ basisInt b x - basisInt a x)))
         (pscale (-2, []) (eval (basisInt b)))
  else if b = c then
    padd (padd (eval (fun x ↦ basisInt a x + basisInt b x))
               (eval (fun x ↦ basisInt a x - basisInt b x)))
         (pscale (-2, []) (eval (basisInt a)))
  else
    psum 16
      [ eval (fun x ↦ basisInt a x + basisInt b x + basisInt c x),
        pscale (-1, []) (eval (fun x ↦ basisInt a x + basisInt b x)),
        pscale (-1, []) (eval (fun x ↦ basisInt a x + basisInt c x)),
        pscale (-1, []) (eval (fun x ↦ basisInt b x + basisInt c x)),
        eval (basisInt a),
        eval (basisInt b),
        eval (basisInt c) ]

private def evalΔ4Fast (active : List (Fin 120)) (face : Fin 5) (e : Fin 26 → ℤ) : FPoly :=
  padd (q4Fast active e face) (pscale (-1, []) (q4Fast active e 0))

private def fourthSq2Fast (active : List (Fin 120)) (face : Fin 5) (a b c : Fin 26) : FPoly :=
  let eval := evalΔ4Fast active face
  psum 16
    [ eval (fun x ↦ basisInt a x + basisInt b x + basisInt c x),
      eval (fun x ↦ -basisInt a x + basisInt b x + basisInt c x),
      pscale (-1, []) (eval (fun x ↦ basisInt a x + basisInt b x)),
      pscale (-1, []) (eval (fun x ↦ -basisInt a x + basisInt b x)),
      pscale (-1, []) (eval (fun x ↦ basisInt a x + basisInt c x)),
      pscale (-1, []) (eval (fun x ↦ -basisInt a x + basisInt c x)),
      pscale (2, []) (eval (basisInt a)),
      pscale (-2, []) (eval (fun x ↦ basisInt b x + basisInt c x)),
      pscale (2, []) (eval (basisInt b)),
      pscale (2, []) (eval (basisInt c)) ]

/-! ## Soundness of fast sparse evaluators at `r = 0` -/

private theorem segreGrad_allZero_eq_zero {K : Type*} [CommRing K]
    (v : Fin 16) (hv : v ≠ 15) : segreGrad (fun _ : Fin 4 ↦ (0 : K)) v = 0 := by
  have hex : ∃ i : Fin 4, vtx v i = false := by revert v hv; decide
  obtain ⟨i, hi⟩ := hex
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private theorem L1_allZero {K : Type*} [CommRing K] (e : Fin 26 → K) (j : Fin 5) :
    L1 (fun _ ↦ 0) e j = 0 := by
  unfold L1
  rw [Finset.sum_eq_zero]
  · simp
  · intro v hv; rw [segreGrad_allZero_eq_zero v (Finset.ne_of_mem_erase hv), zero_mul]

private theorem T1_allZero {K : Type*} [CommRing K] (e : Fin 26 → K) (i : Fin 5) :
    T1 (fun _ ↦ 0) e i = 0 := by
  unfold T1
  rw [Finset.sum_eq_zero]
  · simp
  · intro v hv; rw [segreGrad_allZero_eq_zero v (Finset.ne_of_mem_erase hv), zero_mul]

private theorem z1Val_allZero {K : Type*} [CommRing K] (e : Fin 26 → ℤ) (w : Fin 32) :
    z1Val (fun _ ↦ (0 : K)) (fun a ↦ (e a : K)) 0 w = (z1Zero e w : K) := by
  unfold z1Val z1Zero
  rw [initIdxFast_eq]
  cases initIdxOpt w with
  | some a => rfl
  | none => split_ifs <;> simp [L1_allZero]

private theorem sum_active_eq_univ {K : Type*} [CommRing K]
    (active : List (Fin 120)) (hnodup : active.Nodup) (f : Fin 120 → K)
    (hzero : ∀ k : Fin 120, k ∉ active → f k = 0) :
    (active.map f).sum = ∑ k : Fin 120, f k := by
  rw [← List.sum_toFinset _ hnodup]
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
  exact hzero k (by simpa using hk)

private theorem eval_b2Fast {K : Type*} [CommRing K] {h : Fin 120 → K}
    (active : List (Fin 120)) (hnodup : active.Nodup) (hz : ∀ k, k ∉ active → h k = 0)
    (e : Fin 26 → ℤ) (j : Fin 5) :
    FPoly.eval (b2Fast active e j) (extH h) = B2 (fun _ ↦ 0) h (fun a ↦ (e a : K)) j := by
  unfold b2Fast B2
  rw [eval_pscale, eval_psum, List.map_map]
  simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
  congr 1
  rw [← sum_active_eq_univ active hnodup (fun k ↦ h k * z1Val (fun _ ↦ 0) (fun a ↦ (e a : K)) 0
      (insertBit (pairOf k).1 j false) * z1Val (fun _ ↦ 0) (fun a ↦ (e a : K)) 0
      (insertBit (pairOf k).2 j false))]
  · congr 1
    apply List.map_congr_left
    intro k _
    dsimp only [Function.comp_apply]
    rw [pairOfFast_eq, insertBitFast_eq, insertBitFast_eq, z1Val_allZero, z1Val_allZero]
    split_ifs with hor
    · simp only [Bool.or_eq_true] at hor
      rcases hor with h1 | h2
      · simp [eq_zero_of_izero h1]
      · simp [eq_zero_of_izero h2]
    · simp only [FPoly.eval_cons, FPoly.eval_nil, FMono.eval_cons, FMono.eval_nil,
        Int.cast_mul, pow_one, mul_one, add_zero, extH, Fin.is_lt, dite_true]
      ring
  · intro k hk; simp [hz k hk]

private theorem eval_q2Fast {K : Type*} [CommRing K] {h : Fin 120 → K}
    (active : List (Fin 120)) (hnodup : active.Nodup) (hz : ∀ k, k ∉ active → h k = 0)
    (e : Fin 26 → ℤ) (i : Fin 5) :
    FPoly.eval (q2Fast active e i) (extH h) = Q2 (fun _ ↦ 0) h (fun a ↦ (e a : K)) i := by
  unfold q2Fast Q2
  have hlin : ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
      segreGrad (fun _ : Fin 4 ↦ (0 : K)) v * z2Val (fun _ ↦ 0) h (fun a ↦ (e a : K)) 0
        (insertBit v i true) = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by rw [segreGrad_allZero_eq_zero v (Finset.ne_of_mem_erase hv), zero_mul]
  rw [hlin, neg_zero, zero_sub, T1_allZero, eval_pscale, eval_psum, List.map_map]
  simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
  congr 1
  rw [← sum_active_eq_univ active hnodup (fun k ↦ h k * z1Val (fun _ ↦ 0) (fun a ↦ (e a : K)) 0
      (insertBit (pairOf k).1 i true) * z1Val (fun _ ↦ 0) (fun a ↦ (e a : K)) 0
      (insertBit (pairOf k).2 i true))]
  · congr 1
    apply List.map_congr_left
    intro k _
    dsimp only [Function.comp_apply]
    rw [pairOfFast_eq, insertBitFast_eq, insertBitFast_eq, z1Val_allZero, z1Val_allZero]
    split_ifs with hor
    · simp only [Bool.or_eq_true] at hor
      rcases hor with h1 | h2
      · simp [eq_zero_of_izero h1]
      · simp [eq_zero_of_izero h2]
    · simp only [FPoly.eval_cons, FPoly.eval_nil, FMono.eval_cons, FMono.eval_nil,
        Int.cast_mul, pow_one, mul_one, add_zero, extH, Fin.is_lt, dite_true]
      ring
  · intro k hk; simp [hz k hk]

private theorem eval_z2Fast {K : Type*} [CommRing K] {h : Fin 120 → K}
    (active : List (Fin 120)) (hnodup : active.Nodup) (hz : ∀ k, k ∉ active → h k = 0)
    (e : Fin 26 → ℤ) (t2 : FPoly) (w : Fin 32) :
    FPoly.eval (z2Fast active e t2 w) (extH h) =
      z2Val (fun _ ↦ 0) h (fun a ↦ (e a : K)) (FPoly.eval t2 (extH h)) w := by
  unfold z2Fast z2Val
  cases ho : initIdxOpt w with
  | some a' =>
    have hnotw4 : w.val ≠ 31 ∧ w.val ≠ 30 ∧ w.val ≠ 29 ∧ w.val ≠ 27 ∧ w.val ≠ 23 ∧ w.val ≠ 15 := by
      have hall : ∀ w : Fin 32, initIdxOpt w ≠ none →
          w.val ≠ 31 ∧ w.val ≠ 30 ∧ w.val ≠ 29 ∧ w.val ≠ 27 ∧ w.val ≠ 23 ∧ w.val ≠ 15 := by decide +kernel
      exact hall w (by rw [ho]; simp)
    rcases hnotw4 with ⟨h31, h30, h29, h27, h23, h15⟩
    rcases w with ⟨n, hn⟩; dsimp only at h31 h30 h29 h27 h23 h15 ⊢
    interval_cases n <;> first | contradiction | rfl
  | none =>
    have hcases : w.val = 31 ∨ w.val = 30 ∨ w.val = 29 ∨ w.val = 27 ∨ w.val = 23 ∨ w.val = 15 := by
      have hall : ∀ w : Fin 32, initIdxOpt w = none →
          w.val = 31 ∨ w.val = 30 ∨ w.val = 29 ∨ w.val = 27 ∨ w.val = 23 ∨ w.val = 15 := by decide +kernel
      exact hall w ho
    rcases hcases with h | h | h | h | h | h
    · have hw : w = 31 := Fin.ext h; rw [h, hw]; simp
    · have hw : w = 30 := Fin.ext h; have hm : missBit 30 = 0 := by decide
      rw [h, hw]; simp [hm, eval_b2Fast active hnodup hz]
    · have hw : w = 29 := Fin.ext h; have hm : missBit 29 = 1 := by decide
      rw [h, hw]; simp [hm, eval_b2Fast active hnodup hz]
    · have hw : w = 27 := Fin.ext h; have hm : missBit 27 = 2 := by decide
      rw [h, hw]; simp [hm, eval_b2Fast active hnodup hz]
    · have hw : w = 23 := Fin.ext h; have hm : missBit 23 = 3 := by decide
      rw [h, hw]; simp [hm, eval_b2Fast active hnodup hz]
    · have hw : w = 15 := Fin.ext h; have hm : missBit 15 = 4 := by decide
      rw [h, hw]; simp [hm, eval_b2Fast active hnodup hz]

private theorem eval_b3Fast {K : Type*} [CommRing K] {h : Fin 120 → K}
    (active : List (Fin 120)) (hnodup : active.Nodup) (hz : ∀ k, k ∉ active → h k = 0)
    (e : Fin 26 → ℤ) (j : Fin 5) :
    FPoly.eval (b3Fast active e j) (extH h) = B3 (fun _ ↦ 0) h (fun a ↦ (e a : K)) j := by
  unfold b3Fast B3
  rw [eval_pscale, eval_psum, List.map_map]
  simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
  congr 1
  rw [← sum_active_eq_univ active hnodup (fun k ↦ h k *
      (z1Val (fun _ ↦ 0) (fun a ↦ (e a : K)) 0 (insertBit (pairOf k).1 j false) *
       z2Val (fun _ ↦ 0) h (fun a ↦ (e a : K)) 0 (insertBit (pairOf k).2 j false) +
       z2Val (fun _ ↦ 0) h (fun a ↦ (e a : K)) 0 (insertBit (pairOf k).1 j false) *
       z1Val (fun _ ↦ 0) (fun a ↦ (e a : K)) 0 (insertBit (pairOf k).2 j false)))]
  · congr 1
    apply List.map_congr_left
    intro k _
    dsimp only [Function.comp_apply]
    rw [pairOfFast_eq, insertBitFast_eq, insertBitFast_eq, eval_padd, z1Val_allZero, z1Val_allZero, mul_add]
    congr 1
    · split_ifs with h1
      · simp [eq_zero_of_izero h1]
      · rw [eval_pscale, eval_z2Fast active hnodup hz]
        simp only [FMono.eval_cons, FMono.eval_nil, pow_one, mul_one, extH, Fin.is_lt, dite_true,
          FPoly.eval_nil]
        ring
    · split_ifs with h2
      · simp [eq_zero_of_izero h2]
      · rw [eval_pscale, eval_z2Fast active hnodup hz]
        simp only [FMono.eval_cons, FMono.eval_nil, pow_one, mul_one, extH, Fin.is_lt, dite_true,
          FPoly.eval_nil]
        ring
  · intro k hk; simp [hz k hk]

private theorem eval_q3Fast {K : Type*} [CommRing K] {h : Fin 120 → K}
    (active : List (Fin 120)) (hnodup : active.Nodup) (hz : ∀ k, k ∉ active → h k = 0)
    (e : Fin 26 → ℤ) (i : Fin 5) :
    FPoly.eval (q3Fast active e i) (extH h) = Q3 (fun _ ↦ 0) h (fun a ↦ (e a : K)) i := by
  unfold q3Fast Q3
  dsimp only
  have hlin : ∑ v ∈ (Finset.univ : Finset (Fin 16)).erase 15,
      segreGrad (fun _ : Fin 4 ↦ (0 : K)) v * z3Val (fun _ ↦ 0) h (fun a ↦ (e a : K)) 0
        (insertBit v i true) = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by rw [segreGrad_allZero_eq_zero v (Finset.ne_of_mem_erase hv), zero_mul]
  rw [hlin, neg_zero, zero_sub, T1_allZero, eval_pscale, eval_psum, List.map_map]
  simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
  congr 1
  rw [← sum_active_eq_univ active hnodup (fun k ↦ h k *
      (z1Val (fun _ ↦ 0) (fun a ↦ (e a : K)) 0 (insertBit (pairOf k).1 i true) *
       z2Val (fun _ ↦ 0) h (fun a ↦ (e a : K)) (Q2 (fun _ ↦ 0) h (fun a ↦ (e a : K)) 0)
         (insertBit (pairOf k).2 i true) +
       z2Val (fun _ ↦ 0) h (fun a ↦ (e a : K)) (Q2 (fun _ ↦ 0) h (fun a ↦ (e a : K)) 0)
         (insertBit (pairOf k).1 i true) *
       z1Val (fun _ ↦ 0) (fun a ↦ (e a : K)) 0 (insertBit (pairOf k).2 i true)))]
  · congr 1
    apply List.map_congr_left
    intro k _
    dsimp only [Function.comp_apply]
    rw [pairOfFast_eq, insertBitFast_eq, insertBitFast_eq, eval_padd, z1Val_allZero, z1Val_allZero, mul_add]
    congr 1
    · split_ifs with h1
      · simp [eq_zero_of_izero h1]
      · rw [eval_pscale, eval_z2Fast active hnodup hz, eval_q2Fast active hnodup hz]
        simp only [FMono.eval_cons, FMono.eval_nil, pow_one, mul_one, extH, Fin.is_lt, dite_true]
        ring
    · split_ifs with h2
      · simp [eq_zero_of_izero h2]
      · rw [eval_pscale, eval_z2Fast active hnodup hz, eval_q2Fast active hnodup hz]
        simp only [FMono.eval_cons, FMono.eval_nil, pow_one, mul_one, extH, Fin.is_lt, dite_true]
        ring
  · intro k hk; simp [hz k hk]

private theorem eval_z3Fast {K : Type*} [CommRing K] {h : Fin 120 → K}
    (active : List (Fin 120)) (hnodup : active.Nodup) (hz : ∀ k, k ∉ active → h k = 0)
    (e : Fin 26 → ℤ) (t3 : FPoly) (w : Fin 32) :
    FPoly.eval (z3Fast active e t3 w) (extH h) =
      z3Val (fun _ ↦ 0) h (fun a ↦ (e a : K)) (FPoly.eval t3 (extH h)) w := by
  unfold z3Fast z3Val
  cases ho : initIdxOpt w with
  | some a' =>
    have hnotw4 : w.val ≠ 31 ∧ w.val ≠ 30 ∧ w.val ≠ 29 ∧ w.val ≠ 27 ∧ w.val ≠ 23 ∧ w.val ≠ 15 := by
      have hall : ∀ w : Fin 32, initIdxOpt w ≠ none →
          w.val ≠ 31 ∧ w.val ≠ 30 ∧ w.val ≠ 29 ∧ w.val ≠ 27 ∧ w.val ≠ 23 ∧ w.val ≠ 15 := by decide +kernel
      exact hall w (by rw [ho]; simp)
    rcases hnotw4 with ⟨h31, h30, h29, h27, h23, h15⟩
    rcases w with ⟨n, hn⟩; dsimp only at h31 h30 h29 h27 h23 h15 ⊢
    interval_cases n <;> first | contradiction | rfl
  | none =>
    have hcases : w.val = 31 ∨ w.val = 30 ∨ w.val = 29 ∨ w.val = 27 ∨ w.val = 23 ∨ w.val = 15 := by
      have hall : ∀ w : Fin 32, initIdxOpt w = none →
          w.val = 31 ∨ w.val = 30 ∨ w.val = 29 ∨ w.val = 27 ∨ w.val = 23 ∨ w.val = 15 := by decide +kernel
      exact hall w ho
    rcases hcases with h | h | h | h | h | h
    · have hw : w = 31 := Fin.ext h; rw [h, hw]; simp
    · have hw : w = 30 := Fin.ext h; have hm : missBit 30 = 0 := by decide
      rw [h, hw]; simp [hm, eval_b3Fast active hnodup hz]
    · have hw : w = 29 := Fin.ext h; have hm : missBit 29 = 1 := by decide
      rw [h, hw]; simp [hm, eval_b3Fast active hnodup hz]
    · have hw : w = 27 := Fin.ext h; have hm : missBit 27 = 2 := by decide
      rw [h, hw]; simp [hm, eval_b3Fast active hnodup hz]
    · have hw : w = 23 := Fin.ext h; have hm : missBit 23 = 3 := by decide
      rw [h, hw]; simp [hm, eval_b3Fast active hnodup hz]
    · have hw : w = 15 := Fin.ext h; have hm : missBit 15 = 4 := by decide
      rw [h, hw]; simp [hm, eval_b3Fast active hnodup hz]

private theorem eval_q4Fast {K : Type*} [CommRing K] {h : Fin 120 → K}
    (active : List (Fin 120)) (hnodup : active.Nodup) (hz : ∀ k, k ∉ active → h k = 0)
    (e : Fin 26 → ℤ) (i : Fin 5) :
    FPoly.eval (q4Fast active e i) (extH h) = Q4Zero h (fun a ↦ (e a : K)) i := by
  unfold q4Fast Q4Zero
  dsimp only
  rw [eval_pscale, eval_psum, List.map_map]
  simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
  congr 1
  rw [← sum_active_eq_univ active hnodup (fun k ↦ h k *
      (z1Val (fun _ ↦ 0) (fun a ↦ (e a : K)) 0 (insertBit (pairOf k).1 i true) *
       z3Val (fun _ ↦ 0) h (fun a ↦ (e a : K)) (Q3 (fun _ ↦ 0) h (fun a ↦ (e a : K)) 0)
         (insertBit (pairOf k).2 i true) +
       z2Val (fun _ ↦ 0) h (fun a ↦ (e a : K)) (Q2 (fun _ ↦ 0) h (fun a ↦ (e a : K)) 0)
         (insertBit (pairOf k).1 i true) *
       z2Val (fun _ ↦ 0) h (fun a ↦ (e a : K)) (Q2 (fun _ ↦ 0) h (fun a ↦ (e a : K)) 0)
         (insertBit (pairOf k).2 i true) +
       z3Val (fun _ ↦ 0) h (fun a ↦ (e a : K)) (Q3 (fun _ ↦ 0) h (fun a ↦ (e a : K)) 0)
         (insertBit (pairOf k).1 i true) *
       z1Val (fun _ ↦ 0) (fun a ↦ (e a : K)) 0 (insertBit (pairOf k).2 i true)))]
  · congr 1
    apply List.map_congr_left
    intro k _
    dsimp only [Function.comp_apply]
    rw [pairOfFast_eq, insertBitFast_eq, insertBitFast_eq, initIdxFast_eq, initIdxFast_eq,
      eval_padd, eval_padd, z1Val_allZero, z1Val_allZero, mul_add, mul_add]
    congr 1
    · congr 1
      · split_ifs with h1
        · simp [eq_zero_of_izero h1]
        · rw [eval_pscale, eval_z3Fast active hnodup hz, eval_q3Fast active hnodup hz]
          simp only [FMono.eval_cons, FMono.eval_nil, pow_one, mul_one, extH, Fin.is_lt, dite_true]
          ring
      · cases hu : initIdxOpt (insertBit (pairOf k).1 i true) with
        | some a =>
          simp only [z2Val, hu, zero_mul, mul_zero, FPoly.eval_nil]
        | none =>
          cases hv : initIdxOpt (insertBit (pairOf k).2 i true) with
          | some b =>
            simp only [z2Val, hv, mul_zero, FPoly.eval_nil]
          | none =>
            dsimp only
            split_ifs with he
            · have hz2u : z2Val (fun _ ↦ 0) h (fun a ↦ (e a : K))
                  (Q2 (fun _ ↦ 0) h (fun a ↦ (e a : K)) 0)
                  (insertBit (pairOf k).1 i true) = 0 := by
                rw [← eval_q2Fast active hnodup hz, ← eval_z2Fast active hnodup hz]
                exact eval_eq_zero_of_fpolyEmpty he (extH h)
              simp [hz2u]
            · rw [eval_pscale, eval_pmul, eval_z2Fast active hnodup hz,
                eval_z2Fast active hnodup hz, eval_q2Fast active hnodup hz]
              simp only [FMono.eval_cons, FMono.eval_nil, Int.cast_one, one_mul, pow_one, mul_one,
                extH, Fin.is_lt, dite_true]
    · split_ifs with h2
      · simp [eq_zero_of_izero h2]
      · rw [eval_pscale, eval_z3Fast active hnodup hz, eval_q3Fast active hnodup hz]
        simp only [FMono.eval_cons, FMono.eval_nil, pow_one, mul_one, extH, Fin.is_lt, dite_true]
        ring
  · intro k hk; simp [hz k hk]

private theorem thirdMonomFast_eq_zero {K : Type*} [Field K] [Infinite K]
    {h : Fin 120 → K} (hc : Consistent5 (polyFn (quadPoly (fun _ ↦ 0) h)))
    (active : List (Fin 120)) (hnodup : active.Nodup) (hz : ∀ k, k ∉ active → h k = 0)
    (face : Fin 5) (a b c : Fin 26) :
    FPoly.eval (thirdMonomFast active face a b c) (extH h) = 0 := by
  have hev : ∀ e : Fin 26 → ℤ, FPoly.eval (evalΔ3Fast active face e) (extH h) = 0 := fun e ↦ by
    unfold evalΔ3Fast
    rw [eval_padd, eval_pscale, eval_q3Fast active hnodup hz, eval_q3Fast active hnodup hz]
    simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
    have := thirdJet_eq_zero hc face (fun a ↦ (e a : K))
    linear_combination this
  unfold thirdMonomFast
  split_ifs
  · exact hev _
  · simp [eval_padd, eval_pscale, hev]
  · simp [eval_padd, eval_pscale, hev]
  · simp [eval_padd, eval_pscale, hev]
  · simp [eval_psum, eval_pscale, hev]

private theorem fourthSq2Fast_eq_zero {K : Type*} [Field K] [Infinite K]
    {h : Fin 120 → K} (hc : Consistent5 (polyFn (quadPoly (fun _ ↦ 0) h)))
    (active : List (Fin 120)) (hnodup : active.Nodup) (hz : ∀ k, k ∉ active → h k = 0)
    (face : Fin 5) (a b c : Fin 26) :
    FPoly.eval (fourthSq2Fast active face a b c) (extH h) = 0 := by
  have hev : ∀ e : Fin 26 → ℤ, FPoly.eval (evalΔ4Fast active face e) (extH h) = 0 := fun e ↦ by
    unfold evalΔ4Fast
    rw [eval_padd, eval_pscale, eval_q4Fast active hnodup hz, eval_q4Fast active hnodup hz]
    simp only [FMono.eval_nil, Int.cast_neg, Int.cast_one, mul_one, neg_one_mul]
    have := fourthJetZero_eq_zero hc face (fun a ↦ (e a : K))
    linear_combination this
  unfold fourthSq2Fast
  simp [eval_psum, eval_pscale, hev]

/-! ## Three-stage tower checker and certificate data -/

private def checkWtLe2Step (s : Fin 120 × Fin 5 × Fin 26 × Fin 26 × ℤ) : Bool :=
  !izero s.2.2.2.2 &&
  linBeq (secondJetRowFast (fun _ ↦ true) s.2.1 s.2.2.1 s.2.2.2.1) [(s.1.val, [(s.2.2.2.2, [])])]

private def checkThirdTower (active : List (Fin 120)) :
    List (Fin 120 × Fin 5 × Fin 26 × Fin 26 × Fin 26 × ℤ) → Bool
  | [] => true
  | (k, face, a, b, c, coeff) :: rest =>
    !izero coeff &&
    pbeq (thirdMonomFast active face a b c) [(coeff, [(k.val, 2)])] &&
    checkThirdTower (active.filter (· != k)) rest

private def checkFourthTower (active : List (Fin 120)) :
    List (Fin 120 × Fin 5 × Fin 26 × Fin 26 × Fin 26 × ℤ) → Bool
  | [] => true
  | (k, face, a, b, c, coeff) :: rest =>
    !izero coeff &&
    pbeq (fourthSq2Fast active face a b c) [(coeff, [(k.val, 3)])] &&
    checkFourthTower (active.filter (· != k)) rest

private def wtLe2Steps : List (Fin 120 × Fin 5 × Fin 26 × Fin 26 × ℤ) := [
  (0, 1, 1, 3, 1),
  (1, 1, 1, 5, 1),
  (2, 1, 1, 7, 1),
  (3, 1, 1, 9, 1),
  (4, 1, 1, 11, 1),
  (5, 1, 1, 13, 1),
  (7, 1, 1, 16, 1),
  (8, 1, 1, 18, 1),
  (9, 1, 1, 20, 1),
  (11, 1, 1, 23, 1),
  (15, 1, 3, 5, 1),
  (16, 2, 3, 7, 1),
  (17, 1, 3, 9, 1),
  (18, 2, 3, 11, 1),
  (19, 1, 3, 13, 1),
  (21, 1, 3, 16, 1),
  (22, 2, 3, 18, 1),
  (23, 1, 3, 20, 1),
  (25, 1, 3, 23, 1),
  (29, 1, 5, 7, 1),
  (30, 1, 5, 9, 1),
  (31, 1, 5, 11, 1),
  (32, 1, 5, 13, 1),
  (34, 1, 5, 16, 1),
  (35, 1, 5, 18, 1),
  (36, 1, 5, 20, 1),
  (38, 1, 5, 23, 1),
  (42, 1, 7, 9, 1),
  (43, 2, 7, 11, 1),
  (44, 1, 7, 13, 1),
  (46, 1, 7, 16, 1),
  (47, 2, 7, 18, 1),
  (48, 1, 7, 20, 1),
  (50, 1, 7, 23, 1),
  (54, 1, 9, 11, 1),
  (55, 1, 9, 13, 1),
  (57, 1, 9, 16, 1),
  (58, 1, 9, 18, 1),
  (59, 1, 9, 20, 1),
  (61, 1, 9, 23, 1),
  (65, 1, 11, 13, 1),
  (67, 1, 11, 16, 1),
  (68, 2, 11, 18, 1),
  (69, 1, 11, 20, 1),
  (71, 1, 11, 23, 1),
  (76, 1, 13, 16, 1),
  (77, 1, 13, 18, 1),
  (78, 1, 13, 20, 1),
  (80, 1, 13, 23, 1),
  (92, 1, 16, 18, 1),
  (93, 1, 16, 20, 1),
  (95, 1, 16, 23, 1),
  (99, 1, 18, 20, 1),
  (101, 1, 18, 23, 1),
  (106, 1, 20, 23, 1)
]

private def thirdTowerSteps : List (Fin 120 × Fin 5 × Fin 26 × Fin 26 × Fin 26 × ℤ) := [
  (6, 3, 0, 7, 8, 1),
  (10, 2, 0, 4, 18, 1),
  (12, 1, 0, 2, 23, 1),
  (13, 1, 0, 1, 25, -1),
  (27, 1, 1, 3, 25, -1),
  (33, 3, 2, 7, 10, 1),
  (37, 2, 2, 6, 18, 1),
  (39, 1, 2, 5, 23, -1),
  (40, 1, 4, 5, 25, -1),
  (52, 1, 5, 7, 25, -1),
  (56, 3, 4, 7, 12, 1),
  (60, 1, 4, 9, 18, -1),
  (62, 1, 8, 10, 23, 1),
  (63, 1, 8, 9, 25, -1),
  (73, 1, 9, 11, 25, -1),
  (79, 1, 6, 13, 18, -1),
  (82, 1, 12, 13, 25, -1),
  (84, 1, 7, 8, 16, -1),
  (86, 3, 7, 10, 20, -1),
  (94, 2, 15, 18, 19, 1),
  (96, 1, 15, 17, 23, 1),
  (97, 1, 15, 16, 25, -1),
  (103, 1, 16, 18, 25, -1),
  (108, 1, 19, 20, 25, -1),
  (115, 1, 22, 23, 25, -1),
  (114, 2, 22, 23, 25, 1),
  (75, 3, 6, 7, 14, 1),
  (88, 2, 7, 12, 25, 1),
  (81, 4, 12, 21, 23, 1),
  (105, 2, 17, 18, 21, 1),
  (107, 3, 19, 23, 24, 1),
  (110, 1, 18, 19, 23, -1),
  (26, 2, 1, 3, 23, -1),
  (51, 2, 3, 7, 23, -1),
  (85, 2, 7, 9, 18, -1),
  (70, 2, 5, 11, 18, -1),
  (24, 2, 1, 3, 18, -1),
  (20, 2, 1, 3, 7, -1),
  (66, 2, 5, 7, 11, -1),
  (72, 2, 9, 11, 23, -1),
  (102, 2, 16, 18, 23, -1),
  (100, 2, 16, 18, 18, -2),
  (49, 3, 3, 7, 18, -1),
  (45, 3, 3, 7, 7, -2)
]

private def fourthTowerSteps : List (Fin 120 × Fin 5 × Fin 26 × Fin 26 × Fin 26 × ℤ) := [
  (87, 3, 7, 11, 18, 2),
  (90, 1, 14, 7, 25, -2),
  (111, 2, 18, 20, 23, 2),
  (112, 1, 21, 18, 25, -2),
  (117, 1, 23, 24, 25, 2),
  (89, 2, 13, 7, 23, -2)
]

private def activeAfter1 : List (Fin 120) :=
  (List.finRange 120).filter fun k ↦ !(wtLe2Steps.map Prod.fst).elem k

private def activeAfter2 : List (Fin 120) :=
  thirdTowerSteps.foldl (fun acc s ↦ acc.filter (· != s.1)) activeAfter1

private def activeAfter3 : List (Fin 120) :=
  fourthTowerSteps.foldl (fun acc s ↦ acc.filter (· != s.1)) activeAfter2

private theorem h_eq_zero_of_stage1 {K : Type*} [Field K] [CharZero K]
    {h : Fin 120 → K} (hc : Consistent5 (polyFn (quadPoly (fun _ ↦ 0) h)))
    (hok : wtLe2Steps.all checkWtLe2Step = true) :
    ∀ k : Fin 120, k ∉ activeAfter1 → h k = 0 := by
  intro k hk
  have hmem : k ∈ wtLe2Steps.map Prod.fst := by
    by_contra hnot
    apply hk
    simp [activeAfter1, hnot]
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hmem
  have hcheck := (List.all_eq_true.mp hok) s hs
  simp only [checkWtLe2Step, Bool.and_eq_true, Bool.not_eq_true'] at hcheck
  obtain ⟨hnez, hbeq⟩ := hcheck
  have hrow := linEval_secondJetRowFast_eq_zero (fun _ ↦ true) (fun _ _ ↦ rfl) hc
    s.2.1 s.2.2.1 s.2.2.2.1
  rw [linEval_of_linBeq hbeq (extR (fun _ ↦ (0 : K))) (extH h)] at hrow
  simp only [linEval_cons, linEval_nil, FPoly.eval_cons, FPoly.eval_nil, FMono.eval_nil,
    mul_one, add_zero, extH, Fin.is_lt, dite_true] at hrow
  have hc_ne : (s.2.2.2.2 : K) ≠ 0 := by
    apply Int.cast_ne_zero.mpr
    intro h0; rw [h0] at hnez; simp [izero] at hnez
  exact (mul_eq_zero.mp hrow).resolve_left hc_ne

private theorem h_eq_zero_of_thirdTower {K : Type*} [Field K] [CharZero K]
    {h : Fin 120 → K} (hc : Consistent5 (polyFn (quadPoly (fun _ ↦ 0) h))) :
    ∀ (steps : List (Fin 120 × Fin 5 × Fin 26 × Fin 26 × Fin 26 × ℤ))
      (active : List (Fin 120)),
      active.Nodup →
      (∀ k : Fin 120, k ∉ active → h k = 0) →
      checkThirdTower active steps = true →
      ∀ k : Fin 120, k ∉ steps.foldl (fun acc s ↦ acc.filter (· != s.1)) active → h k = 0
  | [], active, _, hz, _ => hz
  | (k, face, a, b, c, coeff) :: rest, active, hnd, hz, hok => by
    simp only [checkThirdTower, Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨⟨hnez, hbeq⟩, hrest⟩ := hok
    have hmon := thirdMonomFast_eq_zero hc active hnd hz face a b c
    rw [eq_of_pbeq hbeq] at hmon
    simp only [FPoly.eval_cons, FPoly.eval_nil, FMono.eval_cons, FMono.eval_nil,
      mul_one, add_zero, extH, Fin.is_lt, dite_true] at hmon
    have hc_ne : (coeff : K) ≠ 0 := by
      apply Int.cast_ne_zero.mpr
      intro h0; rw [h0] at hnez; simp [izero] at hnez
    have hk0 : h k = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hmon).resolve_left hc_ne)
    have hz' : ∀ j : Fin 120, j ∉ active.filter (· != k) → h j = 0 := by
      intro j hj
      by_cases hjk : j = k
      · subst hjk; exact hk0
      · exact hz j fun hmem ↦ hj (List.mem_filter.mpr ⟨hmem, by simp [hjk]⟩)
    exact h_eq_zero_of_thirdTower hc rest (active.filter (· != k)) (hnd.filter _) hz' hrest

private theorem h_eq_zero_of_fourthTower {K : Type*} [Field K] [CharZero K]
    {h : Fin 120 → K} (hc : Consistent5 (polyFn (quadPoly (fun _ ↦ 0) h))) :
    ∀ (steps : List (Fin 120 × Fin 5 × Fin 26 × Fin 26 × Fin 26 × ℤ))
      (active : List (Fin 120)),
      active.Nodup →
      (∀ k : Fin 120, k ∉ active → h k = 0) →
      checkFourthTower active steps = true →
      ∀ k : Fin 120, k ∉ steps.foldl (fun acc s ↦ acc.filter (· != s.1)) active → h k = 0
  | [], active, _, hz, _ => hz
  | (k, face, a, b, c, coeff) :: rest, active, hnd, hz, hok => by
    simp only [checkFourthTower, Bool.and_eq_true, Bool.not_eq_true'] at hok
    obtain ⟨⟨hnez, hbeq⟩, hrest⟩ := hok
    have hmon := fourthSq2Fast_eq_zero hc active hnd hz face a b c
    rw [eq_of_pbeq hbeq] at hmon
    simp only [FPoly.eval_cons, FPoly.eval_nil, FMono.eval_cons, FMono.eval_nil,
      mul_one, add_zero, extH, Fin.is_lt, dite_true] at hmon
    have hc_ne : (coeff : K) ≠ 0 := by
      apply Int.cast_ne_zero.mpr
      intro h0; rw [h0] at hnez; simp [izero] at hnez
    have hk0 : h k = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hmon).resolve_left hc_ne)
    have hz' : ∀ j : Fin 120, j ∉ active.filter (· != k) → h j = 0 := by
      intro j hj
      by_cases hjk : j = k
      · subst hjk; exact hk0
      · exact hz j fun hmem ↦ hj (List.mem_filter.mpr ⟨hmem, by simp [hjk]⟩)
    exact h_eq_zero_of_fourthTower hc rest (active.filter (· != k)) (hnd.filter _) hz' hrest

private theorem stage1_ok : wtLe2Steps.all checkWtLe2Step = true := by decide +kernel
private theorem stage2_ok : checkThirdTower activeAfter1 thirdTowerSteps = true := by decide +kernel
private theorem stage3_ok : checkFourthTower activeAfter2 fourthTowerSteps = true := by decide +kernel
private theorem activeAfter3_only_top :
    activeAfter3.all (fun k ↦ decide ((pairOf k).2 = 15)) = true := by decide +kernel

private theorem activeAfter1_nodup : activeAfter1.Nodup :=
  (List.nodup_finRange 120).filter _

private theorem foldl_filter_nodup {α : Type*} {β : Type*} [BEq α]
    (l : List β) (f : β → α) (acc : List α) (hnd : acc.Nodup) :
    (l.foldl (fun a s ↦ a.filter (· != f s)) acc).Nodup := by
  induction l generalizing acc with
  | nil => exact hnd
  | cons s rest ih => exact ih _ (hnd.filter _)

/-- **All-zero Segre point exclusion**: no consistent multiaffine quadric with `r = (0, 0, 0, 0)`
is both irreducible and full support. -/
theorem all_zero_corner_false {K : Type*} [Field K] [CharZero K]
    {h : Fin 120 → K}
    (hc : Consistent5 (polyFn (quadPoly (fun _ ↦ 0) h)))
    (hirr : Irreducible (quadPoly (fun _ ↦ 0) h))
    (hsupp : ∀ v : Cube.Vertex 4, v ∈ (quadPoly (fun _ ↦ 0) h).vars) :
    False := by
  have hz1 : ∀ k : Fin 120, k ∉ activeAfter1 → h k = 0 := h_eq_zero_of_stage1 hc stage1_ok
  have hz2 : ∀ k : Fin 120, k ∉ activeAfter2 → h k = 0 :=
    h_eq_zero_of_thirdTower hc thirdTowerSteps activeAfter1 activeAfter1_nodup hz1 stage2_ok
  have hnd2 : activeAfter2.Nodup := foldl_filter_nodup thirdTowerSteps Prod.fst activeAfter1 activeAfter1_nodup
  have hz3 : ∀ k : Fin 120, k ∉ activeAfter3 → h k = 0 :=
    h_eq_zero_of_fourthTower hc fourthTowerSteps activeAfter2 hnd2 hz2 stage3_ok
  have hnonTop : ∀ k : Fin 120, (pairOf k).2 ≠ 15 → h k = 0 := by
    intro k hk
    apply hz3 k
    intro hmem
    have hdec := (List.all_eq_true.mp activeAfter3_only_top) k hmem
    exact hk (of_decide_eq_true hdec)
  let a : Fin 16 → K := fun v ↦ if v = 15 then 0 else h (pairIdx v 15)
  have ha_supp : ∀ v : Fin 16, segreGrad (fun _ : Fin 4 ↦ (0 : K)) v ≠ 0 → a v = 0 := by
    intro v hgv
    by_cases hv : v = 15
    · simp [a, hv]
    · exact absurd (segreGrad_allZero_eq_zero v hv) hgv
  have hh : ∀ k : Fin 120,
      h k = a (pairOf k).1 * segreGrad (fun _ : Fin 4 ↦ (0 : K)) (pairOf k).2 +
            a (pairOf k).2 * segreGrad (fun _ : Fin 4 ↦ (0 : K)) (pairOf k).1 := by
    intro k
    by_cases h2 : (pairOf k).2 = 15
    · have h1 : (pairOf k).1 ≠ 15 := by
        have := pairOf_lt k; omega
      have hidx : pairIdx (pairOf k).1 15 = k := by
        rw [← h2]; exact pairIdx_pairOf k
      rw [h2, segreGrad_top, segreGrad_allZero_eq_zero _ h1]
      simp [a, h1, hidx]
    · have h1 : (pairOf k).1 ≠ 15 := by
        have := pairOf_lt k; omega
      rw [hnonTop k h2, segreGrad_allZero_eq_zero _ h2, segreGrad_allZero_eq_zero _ h1]
      simp
  exact not_irreducible_and_fullSupport_of_factor ⟨0, rfl⟩ a ha_supp hh ⟨hirr, hsupp⟩

end IntegrableSystems.BHCC.QuadricCert.ZeroCharts
