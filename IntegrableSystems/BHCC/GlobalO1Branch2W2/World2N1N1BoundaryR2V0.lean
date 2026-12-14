module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2N1N1BoundaryR2Rev

/-!
# World II, stratum `(1,1)`: the other half of (R1), by a one-face blow-up (lane N11H, step 3)

Lemma 15.1 of `docs/conjectures/o1-branch2-world2.md`, part (ii), in the form of §15.10 (iv):
at a layered zero with `G ≡ 0` whose order-2 part of `botTopDisc` is `c (X v₁ − X v₂)²`, `c ≠ 0`,
and whose slot Wronskian of slot `m` is nonzero at the diagonal point `(φ, φ, φ, φ)` (G2), the
gradient `DA = ∇(∂_top P)` vanishes at every `w ≠ top` with `w m = true`
(`layeredGradA_eq_zero_of_blowup`): `DA` is supported, off the bottom vertex, on
`V₀ = {v : v m = false}`.

Proof: if `DA w ≠ 0`, blow up lower face `m.castSucc` along the direction
`σ = s₀ e_bot + e_{w} + e_{v₁}` (read in that face), with `s₀` chosen so that its first-order slope
vanishes, while the slope of face `m.succ` is `−DA w ≠ 0`; the second-order path `a₀ + ε σ + ε² T e_bot`
(`secondOrder_pair_cross`) gives limit values `z m.succ = φ ≠ z m.castSucc`, so by the slot principle
(`crossΞ_slot`) the slot Wronskian vanishes at the common values. These tend to `φ` as `T → ∞`
(`exists_scaling_T`), against (G2).
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal

section R2Scaling

variable {K : Type*} [Field K]

/-- A polynomial evaluated at the ratios `−pb i / pa i`, with the denominators cleared. -/
private theorem exists_cleared_v0 {τ : Type*} {n : ℕ} (pa pb : Fin n → MvPolynomial τ K)
    (G : MvPolynomial (Fin n) K) :
    ∃ (Cl : MvPolynomial τ K) (D : ℕ), ∀ u : τ → K, (∀ i, eval u (pa i) ≠ 0) →
      eval u Cl = (∏ j : Fin n, eval u (pa j) ^ D) *
        eval (fun i ↦ -eval u (pb i) / eval u (pa i)) G := by
  classical
  set D := G.totalDegree
  refine ⟨∑ m ∈ G.support, C (G.coeff m) * ∏ j : Fin n, ((-pb j) ^ m j * pa j ^ (D - m j)), D,
    fun u hune ↦ ?_⟩
  have hmj_le (m : Fin n →₀ ℕ) (hm : m ∈ G.support) (j : Fin n) : m j ≤ D := by
    by_cases h0 : m j = 0
    · omega
    · exact (Finset.single_le_sum (f := fun i ↦ m i) (fun _ _ ↦ Nat.zero_le _)
        (Finsupp.mem_support_iff.mpr h0)).trans (le_totalDegree hm)
  let z : Fin n → K := fun j ↦ -eval u (pb j) / eval u (pa j)
  simp only [map_sum, map_mul, eval_C, map_prod, map_pow, map_neg]
  conv_rhs => rw [G.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  have hprod_eq : (∏ j : Fin n, eval u (pa j) ^ D) * (∏ j : Fin n, z j ^ m j) =
      ∏ j : Fin n, ((-eval u (pb j)) ^ m j * eval u (pa j) ^ (D - m j)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hmj := hmj_le m hm j
    have hpow_split :
        eval u (pa j) ^ D = eval u (pa j) ^ m j * eval u (pa j) ^ (D - m j) := by
      rw [← pow_add, Nat.add_sub_cancel' hmj]
    have hpa_ne : eval u (pa j) ^ m j ≠ 0 := pow_ne_zero _ (hune j)
    dsimp only [z]
    rw [div_pow, hpow_split]
    field_simp [hpa_ne]
  calc G.coeff m * ∏ j : Fin n, ((-eval u (pb j)) ^ m j * eval u (pa j) ^ (D - m j))
      = G.coeff m * ((∏ j : Fin n, eval u (pa j) ^ D) * ∏ j : Fin n, z j ^ m j) := by
        rw [hprod_eq]
    _ = (∏ j : Fin n, eval u (pa j) ^ D) * (G.coeff m * ∏ j : Fin n, z j ^ m j) := by ring

/-- **Scaling to the diagonal point.** If a polynomial `G` does not vanish at the diagonal point
`(φ, …, φ)`, then for some `T` all `α T + e j` are nonzero and `G` does not vanish at the point
`(φ − d j / (α T + e j))_j` (these points tend to the diagonal point as `T → ∞`). -/
theorem exists_scaling_T [Infinite K] {n : ℕ} (G : MvPolynomial (Fin n) K) {φ α : K}
    (hα : α ≠ 0) (hG : eval (fun _ ↦ φ) G ≠ 0) (d e : Fin n → K) :
    ∃ T : K, (∀ j, α * T + e j ≠ 0) ∧ eval (fun j ↦ φ - d j / (α * T + e j)) G ≠ 0 := by
  classical
  let s : MvPolynomial Unit K := X ()
  let pa : Fin n → MvPolynomial Unit K := fun j ↦ C α + C (e j) * s
  let pb : Fin n → MvPolynomial Unit K := fun j ↦ -(C φ * pa j - C (d j) * s)
  obtain ⟨Cl, D, hCl⟩ := exists_cleared_v0 pa pb G
  have hpa0 (j : Fin n) : eval 0 (pa j) = α := by simp [pa, s]
  have hCl0 : eval 0 Cl ≠ 0 := by
    rw [hCl 0 (fun j ↦ by rw [hpa0]; exact hα)]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (by
      rw [hpa0]; exact hα)) ?_
    have hv : (fun i ↦ -eval 0 (pb i) / eval 0 (pa i)) = fun _ ↦ φ := by
      funext i; rw [hpa0]; simp [pb, pa, s]
      exact mul_div_cancel_right₀ φ hα
    rw [hv]; exact hG
  have hpa_ne (j : Fin n) : pa j ≠ 0 := fun h ↦ hα (by rw [← hpa0 j, h, map_zero])
  have hs_ne : s ≠ 0 := X_ne_zero _
  have hg : Cl * s * ∏ j, pa j ≠ 0 :=
    mul_ne_zero (mul_ne_zero (fun h ↦ hCl0 (by rw [h, map_zero])) hs_ne)
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hpa_ne j)
  obtain ⟨u, hu⟩ : ∃ u : Unit → K, eval u (Cl * s * ∏ j, pa j) ≠ 0 := by
    by_contra hcon; push Not at hcon
    exact hg (MvPolynomial.funext fun x ↦ by rw [hcon x, map_zero])
  simp only [map_mul, map_prod] at hu
  have hClu : eval u Cl ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hu)
  have hsu : u () ≠ 0 := by
    have := right_ne_zero_of_mul (left_ne_zero_of_mul hu); simpa [s] using this
  have hpau (j : Fin n) : eval u (pa j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hu) j (Finset.mem_univ j)
  have hpau' (j : Fin n) : α + e j * u () ≠ 0 := by
    have := hpau j; simpa [pa, s] using this
  refine ⟨1 / u (), fun j ↦ ?_, ?_⟩
  · have : α * (1 / u ()) + e j = (α + e j * u ()) / u () := by field_simp
    rw [this]; exact div_ne_zero (hpau' j) hsu
  · have hv : (fun j ↦ φ - d j / (α * (1 / u ()) + e j)) =
        fun i ↦ -eval u (pb i) / eval u (pa i) := by
      funext j
      have h1 := hpau' j
      simp only [pb, pa, s, map_neg, map_sub, map_mul, map_add, eval_C, eval_X]
      rw [show α * (1 / u ()) + e j = (α + e j * u ()) / u () by field_simp, div_div_eq_mul_div,
        neg_neg, eq_div_iff h1]
      have h1'' : α + u () * e j ≠ 0 := by rwa [mul_comm (u ())]
      field_simp
    rw [hv]
    intro h0
    apply hClu
    rw [hCl u hpau, h0, mul_zero]

end R2Scaling

section R2V0

variable {K : Type*} [Field K]

private theorem lower4_top_v0 (σ : InitialData 4 K) (j : Fin 5) : lower4 σ j top4V = 0 := by
  have hw4 : Cube.weight (Fin.insertNth j false top4V : Vertex 5) = 4 := by revert j; decide
  simp [lower4, ext0, hw4]

private def slotSub_v0 (m : Fin 4) (c : K) (F : MvPolynomial (Fin 4) K) :
    MvPolynomial (Fin 4) K :=
  aeval (fun k : Fin 4 ↦ if k = m then C c else X k) F

private theorem eval_slotSub_v0 (m : Fin 4) (c : K) (F : MvPolynomial (Fin 4) K)
    (y : Fin 4 → K) : eval y (slotSub_v0 m c F) = eval (update y m c) F := by
  rw [slotSub_v0, eval_aeval_eq]
  refine congrArg (fun f ↦ eval f F) (funext fun k ↦ ?_)
  by_cases hk : k = m
  · subst hk; simp
  · simp [hk]

/-- The slot Wronskian `crossΞ (update y m 1) (update y m 0)` as a polynomial in `y`. -/
private def slotW_v0 (m : Fin 4) (A B : MvPolynomial (Fin 4) K) : MvPolynomial (Fin 4) K :=
  slotSub_v0 m 1 B * slotSub_v0 m 0 A - slotSub_v0 m 0 B * slotSub_v0 m 1 A

private theorem eval_slotW_v0 (m : Fin 4) (A B : MvPolynomial (Fin 4) K) (y : Fin 4 → K) :
    eval y (slotW_v0 m A B) = crossΞ A B (update y m 1) (update y m 0) := by
  simp only [slotW_v0, map_sub, map_mul, eval_slotSub_v0, crossΞ]

private theorem castSucc_succAbove_of_ne_v0 : ∀ (m m' : Fin 4), m' ≠ m →
    m.castSucc.succAbove m' = m.succ.succAbove m' := by
  decide

private theorem ins_cast_eq_succ_v0 : ∀ (m : Fin 4) (v : Vertex 4), v m = false →
    (Fin.insertNth m.castSucc false v : Vertex 5) = Fin.insertNth m.succ false v := by
  decide

private theorem ins_succ_ne_cast_v0 : ∀ (m : Fin 4) (v w : Vertex 4), w m = true →
    (Fin.insertNth m.succ false v : Vertex 5) ≠ Fin.insertNth m.castSucc false w := by
  decide

private theorem ins_inj_v0 (j : Fin 5) {v w : Vertex 4}
    (h : (Fin.insertNth j false v : Vertex 5) = Fin.insertNth j false w) : v = w := by
  have := congrArg (Fin.removeNth j) h
  simpa using this

private theorem ins_bot_v0 : ∀ j : Fin 5, (Fin.insertNth j false bot4V : Vertex 5) = fun _ ↦ false := by
  decide

/-- **(R1), support on `V₀`, by a one-face blow-up.** See the module docstring. -/
theorem layeredGradA_eq_zero_of_blowup [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine P) (hcross : ∀ i j : Fin 5, crossPoly4 (polyFn P) i j = 0)
    (x₀ x₁ x₂ x₃ : K)
    (hA0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) (pderiv top4V P) = 0)
    (hB0 : eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0) P = 0)
    (hG : ∀ v, layeredGradG P x₀ x₁ x₂ x₃ v = 0)
    (hα : layeredGradA P x₀ x₁ x₂ x₃ bot4V ≠ 0) (m : Fin 4)
    (hW : let φ := -layeredGradB P x₀ x₁ x₂ x₃ bot4V / layeredGradA P x₀ x₁ x₂ x₃ bot4V
      eval (update (fun _ ↦ φ) m 1) (topB P x₁ x₂ x₃) *
          eval (update (fun _ ↦ φ) m 0) (topA P x₁ x₂ x₃) -
        eval (update (fun _ ↦ φ) m 0) (topB P x₁ x₂ x₃) *
          eval (update (fun _ ↦ φ) m 1) (topA P x₁ x₂ x₃) ≠ 0)
    {v₁ v₂ : Vertex 4} (h12 : v₁ ≠ v₂) (hv₁ : v₁ m = false) (hv₂ : v₂ m = false)
    (hv₁b : v₁ ≠ bot4V) (hv₂b : v₂ ≠ bot4V) {c : K} (hc : c ≠ 0)
    (hD2 : homogPartBT 2 (shiftPolyBT (midProf ![x₁, x₂, x₃]) (botTopDisc P)) =
      C c * (X v₁ - X v₂) ^ 2)
    (w : Vertex 4) (hwm : w m = true) (hwt : w ≠ top4V) :
    layeredGradA P x₀ x₁ x₂ x₃ w = 0 := by
  classical
  by_contra hDAw
  set W : Vertex 4 → K := topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 with hW_def
  set α := layeredGradA P x₀ x₁ x₂ x₃ bot4V with hα_def
  set φ := -layeredGradB P x₀ x₁ x₂ x₃ bot4V / α with hφ_def
  set DA := layeredGradA P x₀ x₁ x₂ x₃ with hDA_def
  set cs : Fin 5 := m.castSucc
  set sc : Fin 5 := m.succ
  have hwb : w ≠ bot4V := fun h ↦ by rw [h] at hwm; exact Bool.noConfusion hwm
  have hv₁t : v₁ ≠ top4V := fun h ↦ by rw [h] at hv₁; exact Bool.noConfusion hv₁
  have hv₂t : v₂ ≠ top4V := fun h ↦ by rw [h] at hv₂; exact Bool.noConfusion hv₂
  have hwv₁ : w ≠ v₁ := fun h ↦ by rw [h] at hwm; rw [hwm] at hv₁; exact Bool.noConfusion hv₁
  have hwv₂ : w ≠ v₂ := fun h ↦ by rw [h] at hwm; rw [hwm] at hv₂; exact Bool.noConfusion hv₂
  set s₀ : K := -(DA w + DA v₁) / α
  -- the direction `σ` and its restrictions to the lower faces
  let pb : Vertex 5 := Fin.insertNth cs false bot4V
  let pw : Vertex 5 := Fin.insertNth cs false w
  let p1 : Vertex 5 := Fin.insertNth cs false v₁
  let fσ : Vertex 5 → K := fun y ↦ if y = pb then s₀ else if y = pw then 1 else if y = p1 then 1 else 0
  let σ : InitialData 4 K := fun x ↦ fσ x.val
  let fτ (T : K) : Vertex 5 → K := fun y ↦ if y = pb then T else 0
  let τT (T : K) : InitialData 4 K := fun x ↦ fτ T x.val
  have hlow (j : Fin 5) (f : Vertex 5 → K) (v : Vertex 4) :
      lower4 (fun x : InitialVertex 4 ↦ f x.val) j v =
        if v = top4V then 0 else f (Fin.insertNth j false v) := by
    by_cases hv : v = top4V
    · subst hv; rw [if_pos rfl]; exact lower4_top_v0 _ j
    · rw [if_neg hv]
      simp [lower4, ext0, lower4_of_ne_top j hv]
  have hσcs : lower4 σ cs = fun v ↦
      if v = bot4V then s₀ else if v = w then 1 else if v = v₁ then 1 else 0 := by
    funext v
    show lower4 (fun x : InitialVertex 4 ↦ fσ x.val) _ v = _
    rw [hlow]
    simp only [fσ]
    by_cases hvt : v = top4V
    · subst hvt; simp [Ne.symm hwt, Ne.symm hv₁t, (by decide : top4V ≠ (bot4V : Vertex 4))]
    · simp only [if_neg hvt, pb, pw, p1]
      by_cases h1 : v = bot4V
      · subst h1; simp
      · rw [if_neg (fun h ↦ h1 (ins_inj_v0 _ h)), if_neg h1]
        by_cases h2 : v = w
        · subst h2; simp
        · rw [if_neg (fun h ↦ h2 (ins_inj_v0 _ h)), if_neg h2]
          by_cases h3 : v = v₁
          · subst h3; simp
          · rw [if_neg (fun h ↦ h3 (ins_inj_v0 _ h)), if_neg h3]
  have hσsc : lower4 σ sc = fun v ↦ if v = bot4V then s₀ else if v = v₁ then 1 else 0 := by
    funext v
    show lower4 (fun x : InitialVertex 4 ↦ fσ x.val) _ v = _
    rw [hlow]
    simp only [fσ]
    by_cases hvt : v = top4V
    · subst hvt; simp [Ne.symm hv₁t, (by decide : top4V ≠ (bot4V : Vertex 4))]
    · simp only [if_neg hvt, pb, pw, p1]
      have hb : (Fin.insertNth cs false bot4V : Vertex 5) = Fin.insertNth sc false bot4V :=
        ins_cast_eq_succ_v0 m bot4V rfl
      have h1' : (Fin.insertNth cs false v₁ : Vertex 5) = Fin.insertNth sc false v₁ :=
        ins_cast_eq_succ_v0 m v₁ hv₁
      simp only [hb, h1']
      by_cases h1 : v = bot4V
      · subst h1; simp
      · rw [if_neg (fun h ↦ h1 (ins_inj_v0 _ h)), if_neg h1]
        by_cases h3 : v = v₁
        · subst h3; simp
        · rw [if_neg (fun h ↦ h3 (ins_inj_v0 _ h)), if_neg h3,
            if_neg (ins_succ_ne_cast_v0 m v w hwm)]
  have hτ (T : K) (j : Fin 5) : lower4 (τT T) j = fun v ↦ if v = bot4V then T else 0 := by
    funext v
    show lower4 (fun x : InitialVertex 4 ↦ fτ T x.val) _ v = _
    rw [hlow]
    simp only [fτ]
    by_cases hvt : v = top4V
    · subst hvt; simp [(by decide : top4V ≠ (bot4V : Vertex 4))]
    · rw [if_neg hvt]
      have hpb : pb = Fin.insertNth j false bot4V := by simp only [pb]; rw [ins_bot_v0, ins_bot_v0]
      rw [hpb]
      by_cases h1 : v = bot4V
      · subst h1; simp
      · rw [if_neg (fun h ↦ h1 (ins_inj_v0 _ h)), if_neg h1]
  -- slopes of the two faces
  have hsum3 (a b c' : K) :
      ∑ v, (if v = bot4V then a else if v = w then b else if v = v₁ then c' else 0) * DA v =
        a * DA bot4V + b * DA w + c' * DA v₁ := by
    have hpt (v : Vertex 4) :
        (if v = bot4V then a else if v = w then b else if v = v₁ then c' else 0) * DA v =
          (if v = bot4V then a * DA bot4V else 0) + (if v = w then b * DA w else 0) +
            (if v = v₁ then c' * DA v₁ else 0) := by
      by_cases h1 : v = bot4V
      · subst h1; simp [Ne.symm hwb, Ne.symm hv₁b]
      · by_cases h2 : v = w
        · subst h2; simp [h1, hwv₁]
        · by_cases h3 : v = v₁
          · subst h3; simp [h1, h2]
          · simp [h1, h2, h3]
    simp only [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hσsc' : lower4 σ sc = fun v ↦
      if v = bot4V then s₀ else if v = w then 0 else if v = v₁ then 1 else 0 := by
    rw [hσsc]; funext v
    by_cases h1 : v = bot4V
    · simp [h1]
    · by_cases h2 : v = w
      · subst h2; simp [h1, hwv₁]
      · simp [h1, h2]
  have hslcs : layeredSlopeForm P x₀ x₁ x₂ x₃ σ cs = 0 := by
    unfold layeredSlopeForm
    rw [hσcs, hsum3]
    change s₀ * α + 1 * DA w + 1 * DA v₁ = 0
    simp only [s₀]; field_simp; ring
  have hslsc : layeredSlopeForm P x₀ x₁ x₂ x₃ σ sc ≠ 0 := by
    unfold layeredSlopeForm
    rw [hσsc', hsum3]
    change s₀ * α + 0 * DA w + 1 * DA v₁ ≠ 0
    have : s₀ * α + 0 * DA w + 1 * DA v₁ = -DA w := by simp only [s₀]; field_simp; ring
    rw [this]; exact neg_ne_zero.mpr hDAw
  -- the order-2 part of `botTopDisc` along face `cs`
  set D₂ := homogPartBT 2 (shiftPolyBT (midProf ![x₁, x₂, x₃]) (botTopDisc P)) with hD₂
  have hD2cs : eval (lower4 σ cs) D₂ = c := by
    rw [hD2, hσcs]
    simp [hv₁b, Ne.symm hwv₁, hv₂b, Ne.symm hwv₂, Ne.symm h12]
  -- the second-order data
  set e : Fin 5 → K := fun j ↦
    (path2R2 (pderiv top4V P) W (lower4 σ j) 0).coeff 2 with he
  have hκ_eq (T : K) (j : Fin 5) :
      (path2R2 (pderiv top4V P) W (lower4 σ j) (lower4 (τT T) j)).coeff 2 = α * T + e j := by
    rw [coeff_two_path2R2, hτ]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    change T * DA bot4V + _ = _
    rw [mul_comm]
  set d : Fin 5 → K := fun j ↦
    if layeredSlopeForm P x₀ x₁ x₂ x₃ σ j = 0 then eval (lower4 σ j) D₂ / α else 0 with hd
  set A := topA P x₁ x₂ x₃
  set B := topB P x₁ x₂ x₃
  let G5 : MvPolynomial (Fin 5) K := rename (fun k : Fin 4 ↦ sc.succAbove k) (slotW_v0 m A B)
  have hG5 (z : Fin 5 → K) : eval z G5 = crossΞ A B (update (fun k ↦ z (sc.succAbove k)) m 1)
      (update (fun k ↦ z (sc.succAbove k)) m 0) := by
    simp only [G5, eval_rename]; exact eval_slotW_v0 m A B _
  have hGφ : eval (fun _ ↦ φ) G5 ≠ 0 := by
    rw [hG5]; exact hW
  obtain ⟨T, hT, hTz⟩ := exists_scaling_T G5 hα hGφ d e
  have hκ : ∀ j : Fin 5, layeredSlopeForm P x₀ x₁ x₂ x₃ σ j = 0 →
      (path2R2 (pderiv top4V P) W (lower4 σ j) (lower4 (τT T) j)).coeff 2 ≠ 0 :=
    fun j _ ↦ by rw [hκ_eq]; exact hT j
  have hcr := secondOrder_pair_cross hMA x₀ x₁ x₂ x₃ hA0 hB0 hG hα cs sc (hcross _ _) σ (τT T) hκ
  set z : Fin 5 → K := fun j ↦ φ - d j / (α * T + e j) with hz
  have hzj (j : Fin 5) :
      (if layeredSlopeForm P x₀ x₁ x₂ x₃ σ j = 0 then
        φ - eval (lower4 σ j) D₂ /
          (α * (path2R2 (pderiv top4V P) W (lower4 σ j) (lower4 (τT T) j)).coeff 2)
      else φ) = z j := by
    rw [hκ_eq]
    simp only [hz, hd]
    split_ifs
    · have := hT j
      field_simp
    · simp
  have hcr' : eval (fun m' ↦ z (cs.succAbove m')) B * eval (fun m' ↦ z (sc.succAbove m')) A =
      eval (fun m' ↦ z (sc.succAbove m')) B * eval (fun m' ↦ z (cs.succAbove m')) A := by
    have e1 : ∀ k : Fin 5, (fun m' ↦ z (k.succAbove m')) = fun m' ↦
        (if layeredSlopeForm P x₀ x₁ x₂ x₃ σ (k.succAbove m') = 0 then
          φ - eval (lower4 σ (k.succAbove m')) D₂ /
            (α * (path2R2 (pderiv top4V P) W (lower4 σ (k.succAbove m'))
              (lower4 (τT T) (k.succAbove m'))).coeff 2)
        else φ) := fun k ↦ funext fun m' ↦ (hzj _).symm
    rw [e1 cs, e1 sc]
    exact hcr
  clear hcr
  -- the slot principle at slot `m`
  set y : Fin 4 → K := fun k ↦ z (sc.succAbove k)
  have hpt1 : (fun m' ↦ z (cs.succAbove m')) = update y m (z sc) := by
    funext m'
    by_cases hm' : m' = m
    · subst hm'; rw [update_self, Fin.succAbove_castSucc_self]
    · rw [update_of_ne hm', castSucc_succAbove_of_ne_v0 m m' hm']
  have hpt2 : (fun m' ↦ z (sc.succAbove m')) = update y m (z cs) := by
    funext m'
    by_cases hm' : m' = m
    · subst hm'; rw [update_self, Fin.succAbove_succ_self]
    · rw [update_of_ne hm']
  rw [hpt1] at hcr'
  have hcrΞ : crossΞ A B (update y m (z sc)) (update y m (z cs)) = 0 := by
    rw [← hpt2]; unfold crossΞ; rw [hcr', sub_self]
  have hzsc : z sc = φ := by
    simp only [hz, hd, if_neg hslsc, zero_div, sub_zero]
  have hzcs : z cs ≠ z sc := by
    rw [hzsc]
    simp only [hz, hd, if_pos hslcs, hD2cs]
    intro h
    have h' : c / α / (α * T + e cs) = 0 := by linear_combination -h
    rcases div_eq_zero_iff.mp h' with h0 | h0
    · exact hc ((div_eq_zero_iff.mp h0).resolve_right hα)
    · exact hT cs h0
  have hslot := crossΞ_slot (isMultiAffine_topA hMA x₁ x₂ x₃ m) (isMultiAffine_topB hMA x₁ x₂ x₃ m)
    y (Ne.symm hzcs) hcrΞ 1 0
  apply hTz
  rw [hG5]
  exact hslot

end R2V0

end IntegrableSystems.BHCC.GlobalO1Branch2W2
