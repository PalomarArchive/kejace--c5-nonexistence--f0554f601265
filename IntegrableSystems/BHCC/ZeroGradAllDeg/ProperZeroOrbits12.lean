module

public import IntegrableSystems.BHCC.ZeroGradAllDeg.ProperZeroEngine

/-!
# Proper-Zero Strata Exclusion: Orbits with `|Z| ∈ {1, 2}` (`ProperZeroOrbits12.lean`)

Closes all 6 reversal orbits with 1 or 2 zero Segre gradient coordinates:
- `|Z| = 1`: `Z = {0}` and `Z = {1}`
- `|Z| = 2`: `Z = {0, 1}`, `Z = {0, 2}`, `Z = {0, 3}`, `Z = {1, 2}`

Each orbit proves the inductive step (`n ≥ 2`):
under `IH(n) : ∀ m, 1 ≤ m → m < n → ∀ v, ¬inSZ Z v → (phiPart P m).degreeOf v = 0`,
we obtain `∀ v, ¬inSZ Z v → (phiPart P n).degreeOf v = 0`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.ZeroGradAllDeg


open Cube MvPolynomial ConstantGradient PolynomialSource
  IntegrableSystems.BHCC IntegrableSystems.BHCC.QuadricCert

section SharedHelpers12

variable {K : Type*} [Field K]

/-- Linear form `L_SZ r = -∑_{u ≠ top4V} segreGrad r u * X u` in `MvPolynomial (Vertex 4) K`. -/
noncomputable def L_SZ (r : Fin 4 → K) : MvPolynomial (Vertex 4) K :=
  -∑ u ∈ (Finset.univ : Finset (Vertex 4)).erase top4V,
    C (segreGrad r (vtxBit u)) * X u

private theorem fin16_erase_15_eq :
    ((Finset.univ : Finset (Fin 16)).erase 15) =
      {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14} := by decide

theorem sum_erase_15 {R : Type*} [AddCommMonoid R] (f : Fin 16 → R) :
    ∑ b ∈ (Finset.univ : Finset (Fin 16)).erase 15, f b =
      f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 +
        (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + f 14))))))))))))) := by
  rw [fin16_erase_15_eq]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]

theorem sum_vtx_erase_top {R : Type*} [AddCommMonoid R] (f : Vertex 4 → R) :
    ∑ u ∈ (Finset.univ : Finset (Vertex 4)).erase top4V, f u =
      ∑ b ∈ (Finset.univ : Finset (Fin 16)).erase 15, f (vtx b) := by
  refine Finset.sum_bij (fun u _ ↦ vtxBit u) ?_ ?_ ?_ ?_
  · intro u hu
    refine Finset.mem_erase.mpr ⟨fun h ↦ Finset.ne_of_mem_erase hu ?_, Finset.mem_univ _⟩
    rw [← vtx_vtxBit u, h, vtx_top]
  · intro u1 _ u2 _ h; rw [← vtx_vtxBit u1, ← vtx_vtxBit u2, h]
  · intro b hb
    refine ⟨vtx b, Finset.mem_erase.mpr ⟨fun h ↦ Finset.ne_of_mem_erase hb ?_, Finset.mem_univ _⟩, vtxBit_vtx b⟩
    exact vtx_injective (h.trans vtx_top.symm)
  · intro u _; rw [vtx_vtxBit]

theorem eval_L_SZ (r : Fin 4 → K) (u : Vertex 4 → K) :
    eval u (L_SZ r) =
      -∑ b ∈ (Finset.univ : Finset (Fin 16)).erase 15, segreGrad r b * u (vtx b) := by
  unfold L_SZ
  rw [map_neg, map_sum, sum_vtx_erase_top]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [map_mul, eval_C, eval_X, vtxBit_vtx]

theorem z1Val_of_initIdxOpt_some (r : Fin 4 → K) (e : Fin 26 → K) {w : Fin 32} {idx : Fin 26}
    (h : initIdxOpt w = some idx) : z1Val r e 0 w = e idx := by
  unfold z1Val; rw [h]

theorem z1Val_of_w4Bit (r : Fin 4 → K) (e : Fin 26 → K) (j : Fin 5) :
    z1Val r e 0 (w4Bit j) = L1 r e j := by
  unfold z1Val
  rw [initIdxOpt_w4Bit, ite_eq_right (w4Bit_ne_31 j), missBit_w4Bit]

theorem segreGrad_vtxBit_eval (r : Fin 4 → K) (b : Fin 16) :
    segreGrad r b =
      (if vtx b 0 = true then 1 else r 0) *
      (if vtx b 1 = true then 1 else r 1) *
      (if vtx b 2 = true then 1 else r 2) *
      (if vtx b 3 = true then 1 else r 3) := by
  unfold segreGrad
  rw [Fin.prod_univ_four]


theorem L1_eq_sum_init (r : Fin 4 → K) (e : Fin 26 → K) (j : Fin 5) :
    L1 r e j = -∑ a : Fin 26,
      if vtx5 (initBit a) j = false then
        segreGrad r (vtxBit (fun q : Fin 4 ↦ vtx5 (initBit a) (j.succAbove q))) * e a
      else 0 := by
  unfold L1
  congr 1
  rw [← Finset.sum_filter]
  have hall : ∀ (x : Fin 16) (k : Fin 5), x ≠ 15 → (initIdxOpt (insertBit x k false)).isSome = true := by decide
  refine Finset.sum_bij
    (fun b hb ↦ (initIdxOpt (insertBit b j false)).get (hall b j (Finset.ne_of_mem_erase hb)))
    ?_ ?_ ?_ ?_
  · intro b hb
    set a := (initIdxOpt (insertBit b j false)).get (hall b j (Finset.ne_of_mem_erase hb))
    have ha : initIdxOpt (insertBit b j false) = some a := (Option.some_get _).symm
    have hw : initBit a = insertBit b j false := (initIdxOpt_some_iff _ _).mp ha
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩
    rw [hw, vtx5_insertBit]; simp
  · intro b1 h1 b2 h2 heq
    have ha1 : initIdxOpt (insertBit b1 j false) = some ((initIdxOpt (insertBit b1 j false)).get (hall b1 j (Finset.ne_of_mem_erase h1))) :=
      (Option.some_get _).symm
    have ha2 : initIdxOpt (insertBit b2 j false) = some ((initIdxOpt (insertBit b2 j false)).get (hall b2 j (Finset.ne_of_mem_erase h2))) :=
      (Option.some_get _).symm
    rw [heq] at ha1
    exact insertBit_false_injective j (((initIdxOpt_some_iff _ _).mp ha1).symm.trans ((initIdxOpt_some_iff _ _).mp ha2))
  · intro a ha
    have hbf : vtx5 (initBit a) j = false := (Finset.mem_filter.mp ha).2
    let b : Fin 16 := vtxBit (fun q : Fin 4 ↦ vtx5 (initBit a) (j.succAbove q))
    have hins : insertBit b j false = initBit a := by
      have h1 : ∀ (x : Fin 26) (k : Fin 5), vtx5 (initBit x) k = false →
          insertBit (vtxBit (fun q : Fin 4 ↦ vtx5 (initBit x) (k.succAbove q))) k false = initBit x := by decide
      exact h1 a j hbf
    have hb15 : b ≠ 15 := by
      intro h15; rw [h15] at hins
      have hnone : ∀ k : Fin 5, initIdxOpt (insertBit 15 k false) = none := by decide
      have h1 := hnone j; rw [hins, initIdxOpt_initBit] at h1; exact Option.some_ne_none a h1
    refine ⟨b, Finset.mem_erase.mpr ⟨hb15, Finset.mem_univ b⟩, ?_⟩
    have ha_eq : initIdxOpt (insertBit b j false) = some a := by rw [hins, initIdxOpt_initBit]
    have hget : some ((initIdxOpt (insertBit b j false)).get (hall b j hb15)) = some a :=
      (Option.some_get _).trans ha_eq
    exact Option.some.inj hget
  · intro b hb
    set a := (initIdxOpt (insertBit b j false)).get (hall b j (Finset.ne_of_mem_erase hb))
    have ha : initIdxOpt (insertBit b j false) = some a := (Option.some_get _).symm
    have hw : initBit a = insertBit b j false := (initIdxOpt_some_iff _ _).mp ha
    have hrem : ∀ (x : Fin 16) (k : Fin 5),
        vtxBit (fun q : Fin 4 ↦ vtx5 (insertBit x k false) (k.succAbove q)) = x := by decide
    have hb_eq : vtxBit (fun q : Fin 4 ↦ vtx5 (initBit a) (j.succAbove q)) = b := by rw [hw, hrem]
    rw [ha, hb_eq]

def sparse2 (a₁ a₂ : Fin 26) (c₁ c₂ : K) : Fin 26 → K :=
  fun idx ↦ if idx = a₁ then c₁ else if idx = a₂ then c₂ else 0

def sparse3 (a₁ a₂ a₃ : Fin 26) (c₁ c₂ c₃ : K) : Fin 26 → K :=
  fun idx ↦ if idx = a₁ then c₁ else if idx = a₂ then c₂ else if idx = a₃ then c₃ else 0

theorem L1_sparse2 (r : Fin 4 → K) {a₁ a₂ : Fin 26} (h12 : a₁ ≠ a₂) (c₁ c₂ : K) (j : Fin 5) :
    L1 r (sparse2 a₁ a₂ c₁ c₂) j =
      -((if vtx5 (initBit a₁) j = false then segreGrad r (vtxBit (fun q : Fin 4 ↦ vtx5 (initBit a₁) (j.succAbove q))) * c₁ else 0) +
        (if vtx5 (initBit a₂) j = false then segreGrad r (vtxBit (fun q : Fin 4 ↦ vtx5 (initBit a₂) (j.succAbove q))) * c₂ else 0)) := by
  rw [L1_eq_sum_init]; congr 1
  have hsub : ∀ a ∈ (Finset.univ : Finset (Fin 26)), a ∉ ({a₁, a₂} : Finset (Fin 26)) →
      (if vtx5 (initBit a) j = false then segreGrad r (vtxBit (fun q : Fin 4 ↦ vtx5 (initBit a) (j.succAbove q))) * sparse2 a₁ a₂ c₁ c₂ a else 0) = 0 := by
    intro a _ ha
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    simp [sparse2, ha.1, ha.2]
  rw [← Finset.sum_subset (Finset.subset_univ {a₁, a₂}) hsub, Finset.sum_pair h12]
  simp [sparse2, Ne.symm h12]

theorem L1_sparse3 (r : Fin 4 → K) {a₁ a₂ a₃ : Fin 26} (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h23 : a₂ ≠ a₃)
    (c₁ c₂ c₃ : K) (j : Fin 5) :
    L1 r (sparse3 a₁ a₂ a₃ c₁ c₂ c₃) j =
      -((if vtx5 (initBit a₁) j = false then segreGrad r (vtxBit (fun q : Fin 4 ↦ vtx5 (initBit a₁) (j.succAbove q))) * c₁ else 0) +
        ((if vtx5 (initBit a₂) j = false then segreGrad r (vtxBit (fun q : Fin 4 ↦ vtx5 (initBit a₂) (j.succAbove q))) * c₂ else 0) +
         (if vtx5 (initBit a₃) j = false then segreGrad r (vtxBit (fun q : Fin 4 ↦ vtx5 (initBit a₃) (j.succAbove q))) * c₃ else 0))) := by
  rw [L1_eq_sum_init]; congr 1
  have hsub : ∀ a ∈ (Finset.univ : Finset (Fin 26)), a ∉ ({a₁, a₂, a₃} : Finset (Fin 26)) →
      (if vtx5 (initBit a) j = false then segreGrad r (vtxBit (fun q : Fin 4 ↦ vtx5 (initBit a) (j.succAbove q))) * sparse3 a₁ a₂ a₃ c₁ c₂ c₃ a else 0) = 0 := by
    intro a _ ha
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    simp [sparse3, ha.1, ha.2.1, ha.2.2]
  rw [← Finset.sum_subset (Finset.subset_univ {a₁, a₂, a₃}) hsub,
      Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
  simp [sparse3, Ne.symm h12, Ne.symm h13, Ne.symm h23]

theorem eval_L_SZ_of_SZ {r : Fin 4 → K} {Z : Finset (Fin 4)} (hZ0 : ∀ k ∈ Z, r k = 0)
    (S : Finset (Fin 16)) (hS_sub : S ⊆ (Finset.univ : Finset (Fin 16)).erase 15)
    (hS_cov : ∀ b ∈ (Finset.univ : Finset (Fin 16)).erase 15, inSZ Z (vtx b) → b ∈ S)
    (u : Vertex 4 → K) :
    eval u (L_SZ r) = -∑ b ∈ S, segreGrad r b * u (vtx b) := by
  rw [eval_L_SZ]; congr 1
  refine (Finset.sum_subset hS_sub fun b hb hnot ↦ ?_).symm
  have hnotSZ : ¬inSZ Z (vtx b) := fun h ↦ hnot (hS_cov b hb h)
  have hvt : vtx b ≠ top4V := fun h ↦ Finset.ne_of_mem_erase hb (by rw [← vtxBit_vtx b, h, ← vtx_top, vtxBit_vtx])
  have hseg := segreGrad_eq_zero_of_not_inSZ hZ0 hvt hnotSZ
  rw [vtxBit_vtx] at hseg; rw [hseg, zero_mul]

/-- Fast concrete `z1Val` reducer: evaluates `z1Val r e 0 (insertBit b i true)` when it is `initBit idx`. -/
theorem z1Val_at_some (r : Fin 4 → K) (e : Fin 26 → K) (b : Fin 16) (i : Fin 5) (idx : Fin 26)
    (h : initIdxOpt (insertBit b i true) = some idx) :
    z1Val r e 0 (insertBit b i true) = e idx := z1Val_of_initIdxOpt_some r e h

/-- Fast concrete `z1Val` reducer: evaluates `z1Val r e 0 (insertBit b i true)` when it is `w4Bit j`. -/
theorem z1Val_at_w4 (r : Fin 4 → K) (e : Fin 26 → K) (b : Fin 16) (i j : Fin 5)
    (h : insertBit b i true = w4Bit j) :
    z1Val r e 0 (insertBit b i true) = L1 r e j := by rw [h, z1Val_of_w4Bit]

theorem segreGrad_eq_val (r : Fin 4 → K) (b : Fin 16) :
    segreGrad r b =
      (if vtx b 0 = true then 1 else r 0) *
      (if vtx b 1 = true then 1 else r 1) *
      (if vtx b 2 = true then 1 else r 2) *
      (if vtx b 3 = true then 1 else r 3) := segreGrad_vtxBit_eval r b

theorem segreGrad_0 (r : Fin 4 → K) : segreGrad r 0 = r 0 * r 1 * r 2 * r 3 := by
  rw [segreGrad_vtxBit_eval]; simp only [show vtx 0 0 = false by decide, show vtx 0 1 = false by decide, show vtx 0 2 = false by decide, show vtx 0 3 = false by decide, ↓reduceIte, Bool.false_eq_true]
theorem segreGrad_1 (r : Fin 4 → K) : segreGrad r 1 = r 1 * r 2 * r 3 := by
  rw [segreGrad_vtxBit_eval]; simp only [show vtx 1 0 = true by decide, show vtx 1 1 = false by decide, show vtx 1 2 = false by decide, show vtx 1 3 = false by decide, ↓reduceIte, Bool.false_eq_true, one_mul]
theorem segreGrad_2 (r : Fin 4 → K) : segreGrad r 2 = r 0 * r 2 * r 3 := by
  rw [segreGrad_vtxBit_eval]; simp only [show vtx 2 0 = false by decide, show vtx 2 1 = true by decide, show vtx 2 2 = false by decide, show vtx 2 3 = false by decide, ↓reduceIte, Bool.false_eq_true, mul_one]
theorem segreGrad_3 (r : Fin 4 → K) : segreGrad r 3 = r 2 * r 3 := by
  rw [segreGrad_vtxBit_eval]; simp only [show vtx 3 0 = true by decide, show vtx 3 1 = true by decide, show vtx 3 2 = false by decide, show vtx 3 3 = false by decide, ↓reduceIte, Bool.false_eq_true, one_mul, mul_one]
theorem segreGrad_4 (r : Fin 4 → K) : segreGrad r 4 = r 0 * r 1 * r 3 := by
  rw [segreGrad_vtxBit_eval]; simp only [show vtx 4 0 = false by decide, show vtx 4 1 = false by decide, show vtx 4 2 = true by decide, show vtx 4 3 = false by decide, ↓reduceIte, Bool.false_eq_true, mul_one]
theorem segreGrad_5 (r : Fin 4 → K) : segreGrad r 5 = r 1 * r 3 := by
  rw [segreGrad_vtxBit_eval]; simp only [show vtx 5 0 = true by decide, show vtx 5 1 = false by decide, show vtx 5 2 = true by decide, show vtx 5 3 = false by decide, ↓reduceIte, Bool.false_eq_true, one_mul, mul_one]
theorem segreGrad_6 (r : Fin 4 → K) : segreGrad r 6 = r 0 * r 3 := by
  rw [segreGrad_vtxBit_eval]; simp only [show vtx 6 0 = false by decide, show vtx 6 1 = true by decide, show vtx 6 2 = true by decide, show vtx 6 3 = false by decide, ↓reduceIte, Bool.false_eq_true, mul_one]
theorem segreGrad_7 (r : Fin 4 → K) : segreGrad r 7 = r 3 := by
  rw [segreGrad_vtxBit_eval]; simp only [show vtx 7 0 = true by decide, show vtx 7 1 = true by decide, show vtx 7 2 = true by decide, show vtx 7 3 = false by decide, ↓reduceIte, Bool.false_eq_true, one_mul, mul_one]
theorem segreGrad_8 (r : Fin 4 → K) : segreGrad r 8 = r 0 * r 1 * r 2 := by
  rw [segreGrad_vtxBit_eval]; simp only [show vtx 8 0 = false by decide, show vtx 8 1 = false by decide, show vtx 8 2 = false by decide, show vtx 8 3 = true by decide, ↓reduceIte, Bool.false_eq_true, mul_one]
theorem segreGrad_9 (r : Fin 4 → K) : segreGrad r 9 = r 1 * r 2 := by
  rw [segreGrad_vtxBit_eval]; simp only [show vtx 9 0 = true by decide, show vtx 9 1 = false by decide, show vtx 9 2 = false by decide, show vtx 9 3 = true by decide, ↓reduceIte, Bool.false_eq_true, one_mul, mul_one]
theorem segreGrad_10 (r : Fin 4 → K) : segreGrad r 10 = r 0 * r 2 := by
  rw [segreGrad_vtxBit_eval]; simp only [show vtx 10 0 = false by decide, show vtx 10 1 = true by decide, show vtx 10 2 = false by decide, show vtx 10 3 = true by decide, ↓reduceIte, Bool.false_eq_true, mul_one]
theorem segreGrad_11 (r : Fin 4 → K) : segreGrad r 11 = r 2 := by
  rw [segreGrad_vtxBit_eval]; simp only [show vtx 11 0 = true by decide, show vtx 11 1 = true by decide, show vtx 11 2 = false by decide, show vtx 11 3 = true by decide, ↓reduceIte, Bool.false_eq_true, one_mul, mul_one]
theorem segreGrad_12 (r : Fin 4 → K) : segreGrad r 12 = r 0 * r 1 := by
  rw [segreGrad_vtxBit_eval]; simp only [show vtx 12 0 = false by decide, show vtx 12 1 = false by decide, show vtx 12 2 = true by decide, show vtx 12 3 = true by decide, ↓reduceIte, Bool.false_eq_true, mul_one]
theorem segreGrad_13 (r : Fin 4 → K) : segreGrad r 13 = r 1 := by
  rw [segreGrad_vtxBit_eval]; simp only [show vtx 13 0 = true by decide, show vtx 13 1 = false by decide, show vtx 13 2 = true by decide, show vtx 13 3 = true by decide, ↓reduceIte, Bool.false_eq_true, one_mul, mul_one]
theorem segreGrad_14 (r : Fin 4 → K) : segreGrad r 14 = r 0 := by
  rw [segreGrad_vtxBit_eval]; simp only [show vtx 14 0 = false by decide, show vtx 14 1 = true by decide, show vtx 14 2 = true by decide, show vtx 14 3 = true by decide, ↓reduceIte, Bool.false_eq_true, mul_one]

theorem degreeOf_L_SZ_eq_zero_of_not_inSZ {r : Fin 4 → K} {Z : Finset (Fin 4)}
    (hZ0 : ∀ k ∈ Z, r k = 0) {v : Vertex 4} (hnot : ¬inSZ Z v) :
    (L_SZ r).degreeOf v = 0 := by
  unfold L_SZ
  rw [degreeOf_neg]
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_sum_le v _ _).trans (Finset.sup_le fun u hu ↦ ?_)
  by_cases huv : u = v
  · subst huv
    rw [segreGrad_eq_zero_of_not_inSZ hZ0 (Finset.ne_of_mem_erase hu) hnot, map_zero, zero_mul, degreeOf_zero]
  · refine (degreeOf_mul_le v _ _).trans ?_
    rw [degreeOf_C, zero_add, degreeOf_X, ite_eq_right (Ne.symm huv)]

theorem pderiv_comm_vtx (u v : Vertex 4) (Q : MvPolynomial (Vertex 4) K) :
    pderiv u (pderiv v Q) = pderiv v (pderiv u Q) := by
  ext m
  simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply]
  have h1 : m + Finsupp.single u 1 + Finsupp.single v 1 = m + Finsupp.single v 1 + Finsupp.single u 1 := by
    rw [add_right_comm]
  rw [h1]
  by_cases huv : u = v
  · subst huv; ring
  · have hvu : v ≠ u := Ne.symm huv
    simp [huv, hvu]; ring

/-- Evaluate `pbMapC1 r p (vtx b)` when `insertBit b p.succ true` is an initial vertex `initBit idx`
with `p.castSucc`-bit `false`. -/
theorem pbMapC1_of_some (r : Fin 4 → K) (p : Fin 4) (b b' : Fin 16) (idx : Fin 26)
    (h1 : initIdxOpt (insertBit b p.succ true) = some idx)
    (h2 : vtx5 (initBit idx) p.castSucc = false)
    (h3 : (fun q : Fin 4 ↦ vtx5 (initBit idx) (p.castSucc.succAbove q)) = vtx b') :
    pbMapC1 r p (vtx b) = X (vtx b') := by
  unfold pbMapC1 up1Poly
  dsimp only
  rw [vtxBit_vtx, h1, eval₂_X, ite_eq_left h2, h3]

/-- Evaluate `pbMapC2 r p (vtx b)` when `insertBit b p.castSucc true` is an initial vertex `initBit idx`
with `p.succ`-bit `false`. -/
theorem pbMapC2_of_some (r : Fin 4 → K) (p : Fin 4) (b b' : Fin 16) (idx : Fin 26)
    (h1 : initIdxOpt (insertBit b p.castSucc true) = some idx)
    (h2 : vtx5 (initBit idx) p.succ = false)
    (h3 : (fun q : Fin 4 ↦ vtx5 (initBit idx) (p.succ.succAbove q)) = vtx b') :
    pbMapC2 r p (vtx b) = X (vtx b') := by
  unfold pbMapC2 up1Poly
  dsimp only
  rw [vtxBit_vtx, h1, eval₂_X, ite_eq_left h2, h3]

private theorem eval₂_lift_lowPolyMap_vtx (j : Fin 5) {u : Vertex 4} (hut : u ≠ top4V) :
    eval₂ (C : K →+* MvPolynomial (Vertex 4) K)
      (fun idx : Fin 26 ↦
        if vtx5 (initBit idx) j = false then
          X (fun q : Fin 4 ↦ vtx5 (initBit idx) (j.succAbove q))
        else 0)
      (lowPolyMap j u) = X u := by
  have hu15 : vtxBit u ≠ 15 := fun h ↦ hut (by rw [← vtx_vtxBit u, h, vtx_top])
  have his : (initIdxOpt (insertBit (vtxBit u) j false)).isSome = true := by
    have hall : ∀ (x : Fin 16) (k : Fin 5), x ≠ 15 → (initIdxOpt (insertBit x k false)).isSome = true := by decide
    exact hall (vtxBit u) j hu15
  rcases Option.isSome_iff_exists.mp his with ⟨idx, hidx⟩
  unfold lowPolyMap
  rw [hidx, eval₂_X]
  have hw : initBit idx = insertBit (vtxBit u) j false := (initIdxOpt_some_iff _ _).mp hidx
  have hb : vtx5 (initBit idx) j = false := by rw [hw, vtx5_insertBit]; simp
  rw [ite_eq_left hb]
  congr 1
  funext q
  rw [hw, vtx5_insertBit, Fin.insertNth_apply_succAbove, vtx_vtxBit]

/-- Evaluate `pbMapC1 r p (lagW3 p) = L_SZ r`. -/
theorem pbMapC1_lagW3 (r : Fin 4 → K) (p : Fin 4) :
    pbMapC1 r p (lagW3 p) = L_SZ r := by
  have hsucc : p.succ.succAbove p = p.castSucc := by
    have h : ∀ q : Fin 4, q.succ.succAbove q = q.castSucc := by decide
    exact h p
  unfold pbMapC1 up1Poly L_SZ
  dsimp only
  rw [vtxBit_lagW3, insertBit_lagIdx_true, hsucc, initIdxOpt_w4Bit,
      ite_eq_right (w4Bit_ne_31 _), missBit_w4Bit, eval₂_neg, eval₂_sum]
  congr 1
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [eval₂_mul, eval₂_C, eval₂_lift_lowPolyMap_vtx p.castSucc (Finset.ne_of_mem_erase hu)]

/-- Evaluate `pbMapC2 r p (lagW3 p) = L_SZ r`. -/
theorem pbMapC2_lagW3 (r : Fin 4 → K) (p : Fin 4) :
    pbMapC2 r p (lagW3 p) = L_SZ r := by
  have hsucc : p.castSucc.succAbove p = p.succ := by
    have h : ∀ q : Fin 4, q.castSucc.succAbove q = q.succ := by decide
    exact h p
  unfold pbMapC2 up1Poly L_SZ
  dsimp only
  rw [vtxBit_lagW3, insertBit_lagIdx_true, hsucc, initIdxOpt_w4Bit,
      ite_eq_right (w4Bit_ne_31 _), missBit_w4Bit, eval₂_neg, eval₂_sum]
  congr 1
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [eval₂_mul, eval₂_C, eval₂_lift_lowPolyMap_vtx p.succ (Finset.ne_of_mem_erase hu)]

/-- A homogeneous degree-`m` polynomial depending ONLY on a single variable `v0` equals `C c * X v0 ^ m`. -/
theorem eq_C_mul_X_pow_of_hom_single_var {Q : MvPolynomial (Vertex 4) K} {m : ℕ}
    (hhom : Q.IsHomogeneous m) {v0 : Vertex 4}
    (hindep : ∀ u, u ≠ v0 → Q.degreeOf u = 0) :
    ∃ c : K, Q = C c * X v0 ^ m := by
  classical
  refine ⟨Q.coeff (Finsupp.single v0 m), ?_⟩
  ext s
  rw [coeff_C_mul, show (X v0 : MvPolynomial (Vertex 4) K) ^ m = monomial (Finsupp.single v0 m) 1 by
    rw [X_pow_eq_monomial], coeff_monomial]
  by_cases hs : s = Finsupp.single v0 m
  · subst hs; simp
  · rw [ite_eq_right (Ne.symm hs), mul_zero]
    by_contra hne
    have hsupp : s ∈ Q.support := mem_support_iff.mpr hne
    have hs_other : ∀ u, u ≠ v0 → s u = 0 := fun u hu ↦
      Nat.eq_zero_of_le_zero ((monomial_le_degreeOf u hsupp).trans_eq (hindep u hu))
    have hsdeg : s.degree = m := by
      change ∑ x ∈ _, _ = m
      simpa [Finsupp.weight_apply, Finsupp.sum] using hhom (mem_support_iff.mp hsupp)
    have hsv0 : s v0 = m := by
      have hsum : s.degree = s v0 := by
        change ∑ u ∈ s.support, s u = s v0
        by_cases hv : v0 ∈ s.support
        · rw [Finset.sum_eq_single v0]
          · intro u _ huv; exact hs_other u huv
          · intro hnot; exact absurd hv hnot
        · rw [Finsupp.notMem_support_iff.mp hv]
          refine Finset.sum_eq_zero fun u hu ↦ hs_other u (fun h ↦ hv (h ▸ hu))
      omega
    apply hs
    ext u
    by_cases hu : u = v0
    · subst hu; simp [hsv0]
    · simp [hu, hs_other u hu]

/-- A homogeneous degree-`m` (`1 ≤ m`) polynomial depending ONLY on `{v0, w0}` (`w0 ≠ v0`) with
`degreeOf w0 ≤ 1` has the form `C a * X v0 ^ m + C b * X w0 * X v0 ^ (m - 1)`. -/
theorem eq_two_var_affine_of_hom {Q : MvPolynomial (Vertex 4) K} {m : ℕ} (hm : 1 ≤ m)
    (hhom : Q.IsHomogeneous m) {v0 w0 : Vertex 4} (hne_vw : w0 ≠ v0)
    (hma : Q.degreeOf w0 ≤ 1)
    (hindep : ∀ u, u ≠ v0 → u ≠ w0 → Q.degreeOf u = 0) :
    ∃ a b : K, Q = C a * X v0 ^ m + C b * X w0 * X v0 ^ (m - 1) := by
  classical
  let s1 : Vertex 4 →₀ ℕ := Finsupp.single v0 m
  let s2 : Vertex 4 →₀ ℕ := Finsupp.single w0 1 + Finsupp.single v0 (m - 1)
  have hs12 : s1 ≠ s2 := by
    intro h
    have := congrArg (fun f : Vertex 4 →₀ ℕ ↦ f w0) h
    simp [s1, s2, hne_vw] at this
  refine ⟨Q.coeff s1, Q.coeff s2, ?_⟩
  ext s
  have hmon1 : (X v0 : MvPolynomial (Vertex 4) K) ^ m = monomial s1 1 := by
    rw [X_pow_eq_monomial]
  have hmon2 : (X w0 : MvPolynomial (Vertex 4) K) * X v0 ^ (m - 1) = monomial s2 1 := by
    rw [X_pow_eq_monomial, X, monomial_mul_monomial, one_mul]
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_assoc, coeff_C_mul, coeff_C_mul, hmon1, hmon2,
      coeff_monomial, coeff_monomial]
  by_cases h1 : s = s1
  · subst h1; simp [hs12.symm]
  · by_cases h2 : s = s2
    · subst h2; simp [hs12]
    · rw [ite_eq_right (Ne.symm h1), ite_eq_right (Ne.symm h2), mul_zero, mul_zero, add_zero]
      by_contra hne
      have hsupp : s ∈ Q.support := mem_support_iff.mpr hne
      have hs_other : ∀ u, u ≠ v0 → u ≠ w0 → s u = 0 := fun u h1' h2' ↦
        Nat.eq_zero_of_le_zero ((monomial_le_degreeOf u hsupp).trans_eq (hindep u h1' h2'))
      have hsw_le : s w0 ≤ 1 := (monomial_le_degreeOf w0 hsupp).trans hma
      have hsdeg : s.degree = m := by
        change ∑ x ∈ _, _ = m
        simpa [Finsupp.weight_apply, Finsupp.sum] using hhom (mem_support_iff.mp hsupp)
      have hsum_vw : s.degree = s v0 + s w0 := by
        change ∑ u ∈ s.support, s u = s v0 + s w0
        have hsub : s.support ⊆ {v0, w0} := fun u hu ↦ by
          by_contra hnot
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
          exact Finsupp.mem_support_iff.mp hu (hs_other u hnot.1 hnot.2)
        rw [Finset.sum_subset hsub (fun u _ hnot ↦ Finsupp.notMem_support_iff.mp hnot),
            Finset.sum_pair (Ne.symm hne_vw)]
      rcases Nat.eq_zero_or_pos (s w0) with hsw0 | hsw1
      · apply h1; ext u
        by_cases hu : u = v0
        · subst hu; simp [s1]; omega
        · by_cases huw : u = w0
          · subst huw; simp [s1, hne_vw, hsw0]
          · simp [s1, hu, hs_other u hu huw]
      · have hsw_eq : s w0 = 1 := by omega
        apply h2; ext u
        by_cases hu : u = v0
        · subst hu; simp [s2, Ne.symm hne_vw]; omega
        · by_cases huw : u = w0
          · subst huw; simp [s2, hne_vw, hsw_eq]
          · simp [s2, hu, huw, hs_other u hu huw]

/-- Universal `|Z| = 1` decomposition: if `Phi` is multiaffine outside `S_Z` and every non-`S_Z`
partial derivative `pderiv v Phi = R v` depends ONLY on `S_Z`, then
`Phi = Phi_SZ + ∑ v ∉ S_Z, X v * R v` with `Phi_SZ` depending ONLY on `S_Z`! -/
theorem decomp_Z1 [CharZero K] {Z : Finset (Fin 4)} {Phi : MvPolynomial (Vertex 4) K}
    (hPhi_top : Phi.degreeOf top4V = 0)
    (hma : ∀ v, ¬inSZ Z v → Phi.degreeOf v ≤ 1)
    (R : Vertex 4 → MvPolynomial (Vertex 4) K)
    (hR : ∀ v, v ≠ top4V → ¬inSZ Z v → pderiv v Phi = R v)
    (hR_SZ : ∀ v, v ≠ top4V → ¬inSZ Z v → ∀ u, ¬inSZ Z u → (R v).degreeOf u = 0) :
    ∃ Phi_SZ : MvPolynomial (Vertex 4) K,
      (∀ u, ¬inSZ Z u → Phi_SZ.degreeOf u = 0) ∧
      Phi = Phi_SZ + ∑ v ∈ ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ ¬inSZ Z v),
        X v * R v := by
  have _ := hma
  classical
  let S := ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ ¬inSZ Z v)
  let Phi_SZ := Phi - ∑ v ∈ S, X v * R v
  refine ⟨Phi_SZ, ?_, by dsimp only [Phi_SZ]; abel⟩
  intro u hunot
  by_cases hut : u = top4V
  · subst hut
    apply Nat.eq_zero_of_le_zero
    refine (degreeOf_sub_le top4V _ _).trans (max_le (le_of_eq hPhi_top) ?_)
    refine (degreeOf_sum_le top4V _ _).trans (Finset.sup_le fun v hv ↦ ?_)
    have hvt : v ≠ top4V := Finset.ne_of_mem_erase (Finset.mem_filter.mp hv).1
    have hvnot : ¬inSZ Z v := (Finset.mem_filter.mp hv).2
    refine (degreeOf_mul_le top4V _ _).trans ?_
    rw [degreeOf_X, ite_eq_right (Ne.symm hvt), zero_add, hR_SZ v hvt hvnot top4V hunot]
  · apply degreeOf_eq_zero_of_pderiv_eq_zero
    dsimp only [Phi_SZ]
    rw [map_sub, map_sum, hR u hut hunot]
    have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hut, Finset.mem_univ _⟩, hunot⟩
    rw [Finset.sum_eq_single u]
    · have hpdR : pderiv u (R u) = 0 :=
        pderiv_eq_zero_of_notMem_vars (fun hv ↦ (mem_vars_iff_degreeOf_ne_zero.mp hv) (hR_SZ u hut hunot u hunot))
      rw [Derivation.leibniz, pderiv_X_self, hpdR]; simp
    · intro v hv hvu
      have hvt : v ≠ top4V := Finset.ne_of_mem_erase (Finset.mem_filter.mp hv).1
      have hvnot : ¬inSZ Z v := (Finset.mem_filter.mp hv).2
      have hpdR : pderiv u (R v) = 0 :=
        pderiv_eq_zero_of_notMem_vars (fun hmem ↦ (mem_vars_iff_degreeOf_ne_zero.mp hmem) (hR_SZ v hvt hvnot u hunot))
      rw [Derivation.leibniz, pderiv_X_of_ne hvu, hpdR]; simp
    · intro hnot; exact absurd huS hnot

/-- Universal `|Z| = 2` decomposition: given 4 disjoint pairs `(u m, w m)` (`m : Fin 4`) covering all
non-`S_Z` vertices where `Phi` is not already independent, with exact partial derivatives
`Du m, Dw m` and mixed partial `Dbw m` depending ONLY on `S_Z`, decomposes `Phi = Phi_SZ + ∑ ...`. -/
theorem decomp_Z2 [CharZero K] {Z : Finset (Fin 4)} {Phi : MvPolynomial (Vertex 4) K}
    (hPhi_top : Phi.degreeOf top4V = 0)
    (u w : Fin 4 → Vertex 4)
    (hu_inj : Function.Injective u) (hw_inj : Function.Injective w)
    (huw_disj : ∀ m1 m2 : Fin 4, u m1 ≠ w m2)
    (hu_notSZ : ∀ m : Fin 4, ¬inSZ Z (u m)) (hw_notSZ : ∀ m : Fin 4, ¬inSZ Z (w m))
    (hu_ne_top : ∀ m : Fin 4, u m ≠ top4V) (hw_ne_top : ∀ m : Fin 4, w m ≠ top4V)
    (hother0 : ∀ v : Vertex 4, ¬inSZ Z v → (∀ m, v ≠ u m) → (∀ m, v ≠ w m) → Phi.degreeOf v = 0)
    (Du Dw Dbw : Fin 4 → MvPolynomial (Vertex 4) K)
    (hDu : ∀ m, pderiv (u m) Phi = Du m)
    (hDw : ∀ m, pderiv (w m) Phi = Dw m)
    (hDbw : ∀ m, pderiv (w m) (Du m) = Dbw m)
    (hDu_indep : ∀ m v, ¬inSZ Z v → v ≠ w m → (Du m).degreeOf v = 0)
    (hDw_indep : ∀ m v, ¬inSZ Z v → v ≠ u m → (Dw m).degreeOf v = 0)
    (hDbw_SZ : ∀ m v, ¬inSZ Z v → (Dbw m).degreeOf v = 0) :
    ∃ Phi_SZ : MvPolynomial (Vertex 4) K,
      (∀ v, ¬inSZ Z v → Phi_SZ.degreeOf v = 0) ∧
      Phi = Phi_SZ + ∑ m : Fin 4,
        (X (u m) * Du m + X (w m) * Dw m - X (u m) * X (w m) * Dbw m) := by
  have _ := hu_notSZ; have _ := hw_notSZ
  let R := ∑ m : Fin 4, (X (u m) * Du m + X (w m) * Dw m - X (u m) * X (w m) * Dbw m)
  let Phi_SZ := Phi - R
  refine ⟨Phi_SZ, ?_, by dsimp only [Phi_SZ]; abel⟩
  intro v hvnot
  have hpd_zero_of_deg0 : ∀ (Q : MvPolynomial (Vertex 4) K), Q.degreeOf v = 0 → pderiv v Q = 0 :=
    fun Q h0 ↦ pderiv_eq_zero_of_notMem_vars (fun hv' ↦ (mem_vars_iff_degreeOf_ne_zero.mp hv') h0)
  by_cases hvt : v = top4V
  · subst hvt
    apply Nat.eq_zero_of_le_zero
    refine (degreeOf_sub_le top4V _ _).trans (max_le (le_of_eq hPhi_top) ?_)
    refine (degreeOf_sum_le top4V _ _).trans (Finset.sup_le fun m _ ↦ ?_)
    refine (degreeOf_sub_le top4V _ _).trans (max_le ?_ ?_)
    · refine (degreeOf_add_le top4V _ _).trans (max_le ?_ ?_)
      · refine (degreeOf_mul_le top4V _ _).trans ?_
        rw [degreeOf_X, ite_eq_right (Ne.symm (hu_ne_top m)), zero_add, hDu_indep m top4V hvnot (Ne.symm (hw_ne_top m))]
      · refine (degreeOf_mul_le top4V _ _).trans ?_
        rw [degreeOf_X, ite_eq_right (Ne.symm (hw_ne_top m)), zero_add, hDw_indep m top4V hvnot (Ne.symm (hu_ne_top m))]
    · refine (degreeOf_mul_le top4V _ _).trans ?_
      have hm1 : (X (u m) * X (w m) : MvPolynomial (Vertex 4) K).degreeOf top4V = 0 :=
        Nat.eq_zero_of_le_zero ((degreeOf_mul_le top4V _ _).trans
          (by rw [degreeOf_X, degreeOf_X, ite_eq_right (Ne.symm (hu_ne_top m)), ite_eq_right (Ne.symm (hw_ne_top m))]))
      rw [hm1, zero_add, hDbw_SZ m top4V hvnot]
  · apply degreeOf_eq_zero_of_pderiv_eq_zero
    dsimp only [Phi_SZ, R]
    rw [map_sub, map_sum]
    by_cases hvu : ∃ m0, v = u m0
    · obtain ⟨m0, rfl⟩ := hvu
      rw [hDu m0, Finset.sum_eq_single m0]
      · have h1 : pderiv (u m0) (Du m0) = 0 := hpd_zero_of_deg0 _ (hDu_indep m0 (u m0) hvnot (huw_disj m0 m0))
        have h2 : pderiv (u m0) (Dw m0) = Dbw m0 := by
          rw [← hDw m0, pderiv_comm_vtx, hDu m0, hDbw m0]
        have h3 : pderiv (u m0) (Dbw m0) = 0 := hpd_zero_of_deg0 _ (hDbw_SZ m0 (u m0) hvnot)
        rw [map_sub, map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
            pderiv_X_self, pderiv_X_of_ne (Ne.symm (huw_disj m0 m0)), h1, h2, h3]
        simp only [smul_eq_mul]; ring
      · intro m _ hne
        have h1 : pderiv (u m0) (Du m) = 0 := hpd_zero_of_deg0 _ (hDu_indep m (u m0) hvnot (huw_disj m0 m))
        have h2 : pderiv (u m0) (Dw m) = 0 :=
          hpd_zero_of_deg0 _ (hDw_indep m (u m0) hvnot (fun h ↦ hne (hu_inj h.symm)))
        have h3 : pderiv (u m0) (Dbw m) = 0 := hpd_zero_of_deg0 _ (hDbw_SZ m (u m0) hvnot)
        rw [map_sub, map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
            pderiv_X_of_ne (fun h ↦ hne (hu_inj h)), pderiv_X_of_ne (Ne.symm (huw_disj m0 m)), h1, h2, h3]
        simp only [smul_eq_mul]; ring
      · intro hnot; exact absurd (Finset.mem_univ m0) hnot
    · by_cases hvw : ∃ m0, v = w m0
      · obtain ⟨m0, rfl⟩ := hvw
        rw [hDw m0, Finset.sum_eq_single m0]
        · have h1 : pderiv (w m0) (Du m0) = Dbw m0 := hDbw m0
          have h2 : pderiv (w m0) (Dw m0) = 0 :=
            hpd_zero_of_deg0 _ (hDw_indep m0 (w m0) hvnot (Ne.symm (huw_disj m0 m0)))
          have h3 : pderiv (w m0) (Dbw m0) = 0 := hpd_zero_of_deg0 _ (hDbw_SZ m0 (w m0) hvnot)
          rw [map_sub, map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
              pderiv_X_of_ne (huw_disj m0 m0), pderiv_X_self, h1, h2, h3]
          simp only [smul_eq_mul]; ring
        · intro m _ hne
          have h1 : pderiv (w m0) (Du m) = 0 :=
            hpd_zero_of_deg0 _ (hDu_indep m (w m0) hvnot (fun h ↦ hne (hw_inj h.symm)))
          have h2 : pderiv (w m0) (Dw m) = 0 :=
            hpd_zero_of_deg0 _ (hDw_indep m (w m0) hvnot (Ne.symm (huw_disj m m0)))
          have h3 : pderiv (w m0) (Dbw m) = 0 := hpd_zero_of_deg0 _ (hDbw_SZ m (w m0) hvnot)
          rw [map_sub, map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
              pderiv_X_of_ne (huw_disj m m0), pderiv_X_of_ne (fun h ↦ hne (hw_inj h)), h1, h2, h3]
          simp only [smul_eq_mul]; ring
        · intro hnot; exact absurd (Finset.mem_univ m0) hnot
      · push Not at hvu hvw
        rw [hpd_zero_of_deg0 Phi (hother0 v hvnot hvu hvw)]
        have hsum0 : (∑ m : Fin 4, pderiv v (X (u m) * Du m + X (w m) * Dw m - X (u m) * X (w m) * Dbw m)) = 0 := by
          refine Finset.sum_eq_zero fun m _ ↦ ?_
          have h1 : pderiv v (Du m) = 0 := hpd_zero_of_deg0 _ (hDu_indep m v hvnot (hvw m))
          have h2 : pderiv v (Dw m) = 0 := hpd_zero_of_deg0 _ (hDw_indep m v hvnot (hvu m))
          have h3 : pderiv v (Dbw m) = 0 := hpd_zero_of_deg0 _ (hDbw_SZ m v hvnot)
          rw [map_sub, map_add, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz,
              pderiv_X_of_ne (Ne.symm (hvu m)), pderiv_X_of_ne (Ne.symm (hvw m)), h1, h2, h3]
          simp only [smul_eq_mul]; ring
        rw [hsum0, sub_zero]

/-- Pointwise evaluation corollary of `phiPart_adj_eq` when `phiPart P n = Phi_SZ + R`:
`Phi_SZ` cancels identically between `k.castSucc` and `k.succ`, leaving `eval (U_{k.castSucc}) R = eval (U_{k.succ}) R`! -/
theorem eval_adj_remainder_eq [Infinite K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0) {r : Fin 4 → K}
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    {Z : Finset (Fin 4)} {n : ℕ} (hn : 1 ≤ n)
    (hIH : ∀ m, 1 ≤ m → m < n → ∀ v, ¬inSZ Z v → (phiPart P m).degreeOf v = 0)
    {k : Fin 4} (hk : k ∈ Z)
    {Phi_SZ R : MvPolynomial (Vertex 4) K}
    (hSZ : ∀ v, ¬inSZ Z v → Phi_SZ.degreeOf v = 0)
    (hdecomp : phiPart P n = Phi_SZ + R)
    (e : Fin 26 → K) :
    eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) k.castSucc true)) R =
      eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) k.succ true)) R := by
  have hadj := congrArg (eval e) (phiPart_adj_eq hP hc h0 hg hn hIH hk)
  rw [hdecomp, eval₂_add, eval₂_add, map_add, map_add] at hadj
  have heval_eq : ∀ (Q : MvPolynomial (Vertex 4) K) (i : Fin 5),
      eval e (eval₂ C (up1Poly r i) Q) =
        eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) i true)) Q := by
    intro Q i
    rw [eval_eval₂]
    have hcomp : (eval e).comp (C : K →+* MvPolynomial (Fin 26) K) = RingHom.id K := by ext a; simp
    change eval₂ ((eval e).comp C) _ Q = _
    rw [hcomp]
    simp only [eval_up1Poly]
    rfl
  rw [heval_eq Phi_SZ k.castSucc, heval_eq R k.castSucc,
      heval_eq Phi_SZ k.succ, heval_eq R k.succ] at hadj
  have hSZ_eq : eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) k.castSucc true)) Phi_SZ =
      eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) k.succ true)) Phi_SZ := by
    classical
    rw [Phi_SZ.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [eval_monomial, eval_monomial]
    congr 1
    rw [Finsupp.prod, Finsupp.prod]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hvSZ : inSZ Z v := by
      by_contra hnot
      have hpos : 0 < s v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
      have hle := (monomial_le_degreeOf v hs).trans_eq (hSZ v hnot)
      omega
    rw [insertBit_adj_eq_of_bit_true (vtxBit v) k (by rw [vtx_vtxBit]; exact hvSZ.2 k hk)]
  rw [hSZ_eq] at hadj
  exact add_left_cancel hadj

/-- Universal `ruleBloc` killer for `pderiv (vtx 0) Phi_n = 0` on ALL four `|Z| = 2` orbits!
If `Q` depends ONLY on a finset `S` of vertices that `up1Poly r i` maps to DISTINCT `X idx` variables,
and `eval₂ C (up1Poly r i) Q = 0`, then `Q = 0`! -/
theorem eq_zero_of_eval₂_up1Poly_eq_zero_of_vars_subset {r : Fin 4 → K} {i : Fin 5}
    {Q : MvPolynomial (Vertex 4) K} {S : Finset (Vertex 4)}
    (hS : ∀ u, u ∉ S → Q.degreeOf u = 0)
    (hmap : ∀ u ∈ S, ∃ idx : Fin 26, initIdxOpt (insertBit (vtxBit u) i true) = some idx)
    (hzero : eval₂ C (up1Poly r i) Q = 0) :
    Q = 0 := by
  classical
  -- Map each `u ∈ S` to its `idx`, and verify injectivity on `S`!
  let f : Vertex 4 → Fin 26 := fun u ↦
    if hu : u ∈ S then Classical.choose (hmap u hu) else 0
  have hf_up : ∀ u ∈ S, up1Poly r i u = X (f u) := by
    intro u hu
    unfold up1Poly; dsimp only
    rw [Classical.choose_spec (hmap u hu)]
    simp [f, hu]
  have hf_inj : Set.InjOn f S := by
    intro u1 h1 u2 h2 heq
    have hs1 := Classical.choose_spec (hmap u1 h1)
    have hs2 := Classical.choose_spec (hmap u2 h2)
    have hidx_eq : Classical.choose (hmap u1 h1) = Classical.choose (hmap u2 h2) := by
      dsimp only [f] at heq; split_ifs at heq <;> first | exact heq | contradiction
    rw [← hidx_eq] at hs2
    have hw1 := (initIdxOpt_some_iff _ _).mp hs1
    have hw2 := (initIdxOpt_some_iff _ _).mp hs2
    have hbit := insertBit_true_injective i (hw1.symm.trans hw2)
    rw [← vtx_vtxBit u1, ← vtx_vtxBit u2, hbit]
  -- Extract coefficient of `Finsupp.mapDomain f s` in `eval₂ C (up1Poly r i) Q = 0`!
  ext s
  rw [AddMonoidAlgebra.coeff_zero]
  by_contra hne
  have hs_mem : s ∈ Q.support := mem_support_iff.mpr hne
  have hs_sub : ∀ u ∈ s.support, u ∈ S := fun u hu ↦ by
    by_contra hnot
    have hpos : 0 < s u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu)
    have hle := (monomial_le_degreeOf u hs_mem).trans_eq (hS u hnot)
    omega
  have hc := congrArg (fun R : MvPolynomial (Fin 26) K ↦ R.coeff (Finsupp.mapDomain f s)) hzero
  rw [AddMonoidAlgebra.coeff_zero, Q.as_sum, eval₂_sum, coeff_sum] at hc
  have hterm : ∀ t ∈ Q.support,
      (eval₂ C (up1Poly r i) (monomial t (Q.coeff t))).coeff (Finsupp.mapDomain f s) =
        if t = s then Q.coeff s else 0 := by
    intro t ht
    have ht_sub : ∀ u ∈ t.support, u ∈ S := fun u hu ↦ by
      by_contra hnot
      have hpos : 0 < t u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu)
      have hle := (monomial_le_degreeOf u ht).trans_eq (hS u hnot)
      omega
    have heval_mon : eval₂ C (up1Poly r i) (monomial t (Q.coeff t)) =
        monomial (Finsupp.mapDomain f t) (Q.coeff t) := by
      rw [eval₂_monomial, monomial_eq]
      congr 1
      rw [Finsupp.prod]
      have hprod : ∏ u ∈ t.support, up1Poly r i u ^ t u =
          ∏ u ∈ t.support, (X (f u) : MvPolynomial (Fin 26) K) ^ t u :=
        Finset.prod_congr rfl fun u hu ↦ by rw [hf_up u (ht_sub u hu)]
      rw [hprod]
      have hXpow : ∀ (T : Finset (Vertex 4)), (∀ u ∈ T, u ∈ S) →
          ∏ u ∈ T, (X (f u) : MvPolynomial (Fin 26) K) ^ t u =
            monomial (∑ u ∈ T, Finsupp.single (f u) (t u)) 1 := by
        intro T; induction T using Finset.induction_on with
        | empty => intro _; simp [monomial_zero']
        | @insert u T huT ihT =>
          intro hT
          rw [Finset.prod_insert huT, Finset.sum_insert huT, X_pow_eq_monomial,
              ihT (fun x hx ↦ hT x (Finset.mem_insert_of_mem hx)), monomial_mul_monomial, one_mul]
      rw [hXpow t.support ht_sub]
      have hmap_sum : Finsupp.mapDomain f t = ∑ u ∈ t.support, Finsupp.single (f u) (t u) := by
        rw [Finsupp.mapDomain, Finsupp.sum]
      rw [← hmap_sum, monomial_eq, map_one, one_mul]
    rw [heval_mon, coeff_monomial]
    by_cases hts : t = s
    · subst hts; simp
    · rw [ite_eq_right hts]
      have hne_md : Finsupp.mapDomain f t ≠ Finsupp.mapDomain f s := by
        intro heq
        apply hts
        ext u
        by_cases hu : u ∈ S
        · have hmd : ∀ (g : Vertex 4 →₀ ℕ), (∀ x ∈ g.support, x ∈ S) →
              (Finsupp.mapDomain f g) (f u) = g u := by
            intro g hg
            rw [Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply]
            by_cases hug : u ∈ g.support
            · rw [Finset.sum_eq_single u]
              · simp
              · intro x hx hxu
                rw [Finsupp.single_apply, ite_eq_right (fun h ↦ hxu (hf_inj (hg x hx) hu h))]
              · intro hnot; exact absurd hug hnot
            · rw [Finsupp.notMem_support_iff.mp hug]
              refine Finset.sum_eq_zero fun x hx ↦ ?_
              rw [Finsupp.single_apply, ite_eq_right (fun h ↦ hug (hf_inj (hg x hx) hu h ▸ hx))]
          have := congrArg (fun g : Fin 26 →₀ ℕ ↦ g (f u)) heq
          rwa [hmd t ht_sub, hmd s hs_sub] at this
        · have htu : t u = 0 := by
            by_contra h0; exact hu (ht_sub u (Finsupp.mem_support_iff.mpr h0))
          have hsu : s u = 0 := by
            by_contra h0; exact hu (hs_sub u (Finsupp.mem_support_iff.mpr h0))
          rw [htu, hsu]
      rw [ite_eq_right hne_md]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' Q.support s, ite_eq_left hs_mem] at hc
  exact hne hc

/-- Helper: if `∀ v, ¬inSZ Z v → Q.degreeOf v = 0` is implied by `pderiv v Q = 0` for all `v ∉ S_Z`,
plus `Q.degreeOf top4V = 0`. -/
theorem degreeOf_eq_zero_of_all_pderiv_zero [CharZero K] {Z : Finset (Fin 4)}
    {Phi : MvPolynomial (Vertex 4) K} (hPhi_top : Phi.degreeOf top4V = 0)
    (hpd0 : ∀ v, v ≠ top4V → ¬inSZ Z v → pderiv v Phi = 0) :
    ∀ v, ¬inSZ Z v → Phi.degreeOf v = 0 := by
  intro v hv
  by_cases hvt : v = top4V
  · subst hvt; exact hPhi_top
  · exact degreeOf_eq_zero_of_pderiv_eq_zero (hpd0 v hvt hv)

/-- Helper: `isHomogeneous` of `pderiv v Q` when `Q` is homogeneous of degree `n` (`1 ≤ n`). -/
theorem isHomogeneous_pderiv_of_ge_one {Q : MvPolynomial (Vertex 4) K} {n : ℕ} (hn : 1 ≤ n)
    (hhom : Q.IsHomogeneous n) (v : Vertex 4) : (pderiv v Q).IsHomogeneous (n - 1) := by
  have _ := hn
  intro d hd
  rw [coeff_pderiv] at hd
  have hq : Q.coeff (d + Finsupp.single v 1) ≠ 0 := fun h ↦ hd (by simp [h])
  have hdeg := hhom hq
  have hd_eq : Finsupp.degree (d + Finsupp.single v 1) = Finsupp.degree d + 1 := by
    rw [map_add, Finsupp.degree_single]
  have hd_w : Finsupp.degree (d + Finsupp.single v 1) = n := by
    change ∑ x ∈ _, _ = n
    simpa [Finsupp.weight_apply, Finsupp.sum] using hdeg
  have hdd : Finsupp.degree d = n - 1 := by omega
  show Finsupp.weight (1 : Vertex 4 → ℕ) d = n - 1
  rw [Finsupp.degree_apply] at hdd
  rw [Finsupp.weight_apply]
  simpa [Finsupp.sum] using hdd

end SharedHelpers12

/-! ## Orbit 1: `Z = {0}` (`r 0 = 0`, `r 1, r 2, r 3 ≠ 0`) -/

section OrbitZ0

variable {K : Type*} [Field K]

abbrev Z0 : Finset (Fin 4) := {0}

theorem orbit_Z0_step [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0) {r : Fin 4 → K}
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    (hr0 : r 0 = 0) (hr1 : r 1 ≠ 0) (hr2 : r 2 ≠ 0) (hr3 : r 3 ≠ 0)
    {n : ℕ} (hn2 : 2 ≤ n)
    (hIH : ∀ m, 1 ≤ m → m < n → ∀ v, ¬inSZ Z0 v → (phiPart P m).degreeOf v = 0) :
    ∀ v, ¬inSZ Z0 v → (phiPart P n).degreeOf v = 0 := by
  have hZ0 : ∀ k ∈ Z0, r k = 0 := fun k hk ↦ by
    have : k = 0 := Finset.mem_singleton.mp hk; subst this; exact hr0
  set Phi := phiPart P n
  have hPhi_top : Phi.degreeOf top4V = 0 := degreeOf_top4V_phiPart (hP top4V) n
  have hPhi_ma : ∀ v, ¬inSZ Z0 v → Phi.degreeOf v ≤ 1 := fun v hv ↦
    degreeOf_phiPart_le_one_of_lt hP (fun m hm ↦ by
      rcases Nat.eq_zero_or_pos m with rfl | hm1
      · rw [phiPart_zero, degreeOf_zero]
      · exact hIH m hm1 hm v hv)
  -- Step 1: Rule C4 at `w = 0 (idx = 0)` on `p = 1, 2, 3` restricts `pderiv (vtx 0) Phi` to `{vtx 1}`!
  have hc4_1 := ruleC4 hP hc h0 hg hZ0 hn2 hIH (p := 1) hr1 (idx := 0) (by decide) (by decide) (by decide)
  have hc4_2 := ruleC4 hP hc h0 hg hZ0 hn2 hIH (p := 2) hr2 (idx := 0) (by decide) (by decide) (by decide)
  have hc4_3 := ruleC4 hP hc h0 hg hZ0 hn2 hIH (p := 3) hr3 (idx := 0) (by decide) (by decide) (by decide)
  have hv0_eq1 : (fun q : Fin 4 ↦ vtx5 (initBit 0) ((1 : Fin 4).castSucc.succAbove q)) = vtx 0 := by decide
  have hv0_eq2 : (fun q : Fin 4 ↦ vtx5 (initBit 0) ((2 : Fin 4).castSucc.succAbove q)) = vtx 0 := by decide
  have hv0_eq3 : (fun q : Fin 4 ↦ vtx5 (initBit 0) ((3 : Fin 4).castSucc.succAbove q)) = vtx 0 := by decide
  rw [hv0_eq1] at hc4_1; rw [hv0_eq2] at hc4_2; rw [hv0_eq3] at hc4_3
  have hd0_indep : ∀ u, u ≠ vtx 1 → (pderiv (vtx 0) Phi).degreeOf u = 0 := by
    intro u hu
    by_cases h1 : u 1 = true
    · exact hc4_1 u h1
    · by_cases h2 : u 2 = true
      · exact hc4_2 u h2
      · by_cases h3 : u 3 = true
        · exact hc4_3 u h3
        · have hu0 : u = vtx 0 := by
            have hu_b : vtxBit u = 0 ∨ vtxBit u = 1 := by
              have h1f : u 1 = false := Bool.eq_false_iff.mpr h1
              have h2f : u 2 = false := Bool.eq_false_iff.mpr h2
              have h3f : u 3 = false := Bool.eq_false_iff.mpr h3
              have : ∀ b : Fin 16, vtx b 1 = false → vtx b 2 = false → vtx b 3 = false → b = 0 ∨ b = 1 := by decide
              exact this (vtxBit u) (by rw [vtx_vtxBit]; exact h1f) (by rw [vtx_vtxBit]; exact h2f)
                (by rw [vtx_vtxBit]; exact h3f)
            rcases hu_b with hb | hb
            · rw [← vtx_vtxBit u, hb]
            · exact absurd (by rw [← vtx_vtxBit u, hb]) hu
          subst hu0
          have hma0 : Phi.degreeOf (vtx 0) ≤ 1 := hPhi_ma (vtx 0) (by decide)
          have hle := degreeOf_pderiv_le (vtx 0) (vtx 0) Phi
          -- `pderiv v Q` reduces degree in `v` by 1, so `degreeOf v ≤ 1 → degreeOf v (pderiv v Q) = 0`!
          apply degreeOf_eq_zero_of_pderiv_eq_zero
          ext m; rw [coeff_pderiv, coeff_pderiv, AddMonoidAlgebra.coeff_zero]
          have hdeg_ge2 : Phi.coeff (m + Finsupp.single (vtx 0) 1 + Finsupp.single (vtx 0) 1) = 0 := by
            by_contra hne
            have hle' := (monomial_le_degreeOf (vtx 0) (mem_support_iff.mpr hne)).trans hma0
            simp at hle'
          rw [hdeg_ge2, zero_mul, zero_mul]; rfl
  obtain ⟨c, hd0⟩ := eq_C_mul_X_pow_of_hom_single_var
    (isHomogeneous_pderiv_of_ge_one (by omega) (isHomogeneous_phiPart P n) (vtx 0)) hd0_indep
  -- Step 2: 7 `pullback_C1` steps determine ALL 8 non-`S_Z` partial derivatives!
  have hd2 : pderiv (vtx 2) Phi = C (c * (r 1)⁻¹) * X (vtx 3) ^ (n - 1) := by
    have hpb := pullback_C1 hP hc h0 hg hZ0 hn2 hIH (p := 1) hr1 (idx := 4) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 4) ((1 : Fin 4).castSucc.succAbove q)) = vtx 2 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 4) ((1 : Fin 4).succ.succAbove q)) = vtx 0 by decide,
        hd0, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
        pbMapC1_of_some r 1 1 3 5 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, ← mul_assoc, ← map_mul, mul_comm (r 1)⁻¹ c]
  have hd4 : pderiv (vtx 4) Phi = C (c * (r 2)⁻¹) * X (vtx 5) ^ (n - 1) := by
    have hpb := pullback_C1 hP hc h0 hg hZ0 hn2 hIH (p := 2) hr2 (idx := 8) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 8) ((2 : Fin 4).castSucc.succAbove q)) = vtx 4 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 8) ((2 : Fin 4).succ.succAbove q)) = vtx 0 by decide,
        hd0, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
        pbMapC1_of_some r 2 1 5 9 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, ← mul_assoc, ← map_mul, mul_comm (r 2)⁻¹ c]
  have hd6 : pderiv (vtx 6) Phi = C (c * (r 1)⁻¹ * (r 2)⁻¹) * X (vtx 7) ^ (n - 1) := by
    have hpb := pullback_C1 hP hc h0 hg hZ0 hn2 hIH (p := 1) hr1 (idx := 12) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 12) ((1 : Fin 4).castSucc.succAbove q)) = vtx 6 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 12) ((1 : Fin 4).succ.succAbove q)) = vtx 4 by decide,
        hd4, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
        pbMapC1_of_some r 1 5 7 13 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, ← mul_assoc, ← map_mul]; congr 2; ring
  have hd8 : pderiv (vtx 8) Phi = C (c * (r 3)⁻¹) * X (vtx 9) ^ (n - 1) := by
    have hpb := pullback_C1 hP hc h0 hg hZ0 hn2 hIH (p := 3) hr3 (idx := 15) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 15) ((3 : Fin 4).castSucc.succAbove q)) = vtx 8 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 15) ((3 : Fin 4).succ.succAbove q)) = vtx 0 by decide,
        hd0, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
        pbMapC1_of_some r 3 1 9 16 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, ← mul_assoc, ← map_mul, mul_comm (r 3)⁻¹ c]
  have hd10 : pderiv (vtx 10) Phi = C (c * (r 1)⁻¹ * (r 3)⁻¹) * X (vtx 11) ^ (n - 1) := by
    have hpb := pullback_C1 hP hc h0 hg hZ0 hn2 hIH (p := 1) hr1 (idx := 19) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 19) ((1 : Fin 4).castSucc.succAbove q)) = vtx 10 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 19) ((1 : Fin 4).succ.succAbove q)) = vtx 8 by decide,
        hd8, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
        pbMapC1_of_some r 1 9 11 20 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, ← mul_assoc, ← map_mul]; congr 2; ring
  have hd12 : pderiv (vtx 12) Phi = C (c * (r 2)⁻¹ * (r 3)⁻¹) * X (vtx 13) ^ (n - 1) := by
    have hpb := pullback_C1 hP hc h0 hg hZ0 hn2 hIH (p := 2) hr2 (idx := 22) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 22) ((2 : Fin 4).castSucc.succAbove q)) = vtx 12 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 22) ((2 : Fin 4).succ.succAbove q)) = vtx 8 by decide,
        hd8, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
        pbMapC1_of_some r 2 9 13 23 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, ← mul_assoc, ← map_mul]; congr 2; ring
  have hd14 : pderiv (vtx 14) Phi = C (c * (r 1)⁻¹ * (r 2)⁻¹ * (r 3)⁻¹) * L_SZ r ^ (n - 1) := by
    have hpb := pullback_C1 hP hc h0 hg hZ0 hn2 hIH (p := 1) hr1 (idx := 25) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 25) ((1 : Fin 4).castSucc.succAbove q)) = vtx 14 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 25) ((1 : Fin 4).succ.succAbove q)) = vtx 12 by decide,
        hd12, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
        show vtx 13 = lagW3 1 by decide, pbMapC1_lagW3] at hpb
    rw [hpb, ← mul_assoc, ← map_mul]; congr 2; ring
  -- Step 3: Decompose `Phi = Phi_SZ + R` and evaluate `phiPart_adj_eq` (`k = 0`) at `e = {2: 1, 7: 1}`!
  let Rfun : Vertex 4 → MvPolynomial (Vertex 4) K := fun v ↦
    match (vtxBit v).1 with
    | 0 => C c * X (vtx 1) ^ (n - 1)
    | 2 => C (c * (r 1)⁻¹) * X (vtx 3) ^ (n - 1)
    | 4 => C (c * (r 2)⁻¹) * X (vtx 5) ^ (n - 1)
    | 6 => C (c * (r 1)⁻¹ * (r 2)⁻¹) * X (vtx 7) ^ (n - 1)
    | 8 => C (c * (r 3)⁻¹) * X (vtx 9) ^ (n - 1)
    | 10 => C (c * (r 1)⁻¹ * (r 3)⁻¹) * X (vtx 11) ^ (n - 1)
    | 12 => C (c * (r 2)⁻¹ * (r 3)⁻¹) * X (vtx 13) ^ (n - 1)
    | 14 => C (c * (r 1)⁻¹ * (r 2)⁻¹ * (r 3)⁻¹) * L_SZ r ^ (n - 1)
    | _ => 0
  have hR_eq : ∀ v, v ≠ top4V → ¬inSZ Z0 v → pderiv v Phi = Rfun v := by
    intro v hvt hvnot
    have hb_cases : vtxBit v = 0 ∨ vtxBit v = 2 ∨ vtxBit v = 4 ∨ vtxBit v = 6 ∨
        vtxBit v = 8 ∨ vtxBit v = 10 ∨ vtxBit v = 12 ∨ vtxBit v = 14 := by
      have hv0 : v 0 = false := by
        by_contra h
        apply hvnot; refine ⟨hvt, fun k hk ↦ ?_⟩
        have : k = 0 := Finset.mem_singleton.mp hk; subst this
        exact Bool.eq_true_of_not_eq_false h
      have : ∀ b : Fin 16, vtx b 0 = false → b = 0 ∨ b = 2 ∨ b = 4 ∨ b = 6 ∨ b = 8 ∨ b = 10 ∨ b = 12 ∨ b = 14 := by decide
      exact this (vtxBit v) (by rw [vtx_vtxBit]; exact hv0)
    rcases hb_cases with h | h | h | h | h | h | h | h
    · rw [← vtx_vtxBit v, h]; simp only [Rfun, vtxBit_vtx]; exact hd0
    · rw [← vtx_vtxBit v, h]; simp only [Rfun, vtxBit_vtx]; exact hd2
    · rw [← vtx_vtxBit v, h]; simp only [Rfun, vtxBit_vtx]; exact hd4
    · rw [← vtx_vtxBit v, h]; simp only [Rfun, vtxBit_vtx]; exact hd6
    · rw [← vtx_vtxBit v, h]; simp only [Rfun, vtxBit_vtx]; exact hd8
    · rw [← vtx_vtxBit v, h]; simp only [Rfun, vtxBit_vtx]; exact hd10
    · rw [← vtx_vtxBit v, h]; simp only [Rfun, vtxBit_vtx]; exact hd12
    · rw [← vtx_vtxBit v, h]; simp only [Rfun, vtxBit_vtx]; exact hd14
  have hR_SZ : ∀ v, v ≠ top4V → ¬inSZ Z0 v → ∀ u, ¬inSZ Z0 u → (Rfun v).degreeOf u = 0 := by
    intro v _ _ u hu
    have hpow0 : ∀ (b : Fin 16), inSZ Z0 (vtx b) → ∀ (a : K), (C a * X (vtx b) ^ (n - 1)).degreeOf u = 0 := by
      intro b hb a
      have hne : vtx b ≠ u := fun h ↦ hu (h ▸ hb)
      apply Nat.eq_zero_of_le_zero
      refine (degreeOf_mul_le u _ _).trans ?_
      rw [degreeOf_C, zero_add]
      exact (degreeOf_pow_le u _ _).trans (by rw [degreeOf_X, ite_eq_right (Ne.symm hne), mul_zero])
    have hL0 : ∀ (a : K), (C a * L_SZ r ^ (n - 1)).degreeOf u = 0 := fun a ↦ by
      apply Nat.eq_zero_of_le_zero
      refine (degreeOf_mul_le u _ _).trans ?_
      rw [degreeOf_C, zero_add]
      exact (degreeOf_pow_le u _ _).trans (by rw [degreeOf_L_SZ_eq_zero_of_not_inSZ hZ0 hu, mul_zero])
    generalize hvb : vtxBit v = b
    have hR_b : Rfun v = match b.1 with
        | 0 => C c * X (vtx 1) ^ (n - 1)
        | 2 => C (c * (r 1)⁻¹) * X (vtx 3) ^ (n - 1)
        | 4 => C (c * (r 2)⁻¹) * X (vtx 5) ^ (n - 1)
        | 6 => C (c * (r 1)⁻¹ * (r 2)⁻¹) * X (vtx 7) ^ (n - 1)
        | 8 => C (c * (r 3)⁻¹) * X (vtx 9) ^ (n - 1)
        | 10 => C (c * (r 1)⁻¹ * (r 3)⁻¹) * X (vtx 11) ^ (n - 1)
        | 12 => C (c * (r 2)⁻¹ * (r 3)⁻¹) * X (vtx 13) ^ (n - 1)
        | 14 => C (c * (r 1)⁻¹ * (r 2)⁻¹ * (r 3)⁻¹) * L_SZ r ^ (n - 1)
        | _ => 0 := by dsimp only [Rfun]; rw [hvb]
    rw [hR_b]
    fin_cases b
    · dsimp only; exact hpow0 1 (by decide) _
    · simp
    · dsimp only; exact hpow0 3 (by decide) _
    · simp
    · dsimp only; exact hpow0 5 (by decide) _
    · simp
    · dsimp only; exact hpow0 7 (by decide) _
    · simp
    · dsimp only; exact hpow0 9 (by decide) _
    · simp
    · dsimp only; exact hpow0 11 (by decide) _
    · simp
    · dsimp only; exact hpow0 13 (by decide) _
    · simp
    · dsimp only; exact hL0 _
    · simp
  obtain ⟨Phi_SZ, hSZ, hdecomp⟩ := decomp_Z1 hPhi_top hPhi_ma Rfun hR_eq hR_SZ
  -- Evaluate at `e = {2: 1, 7: 1}` on `k = 0` (`U_0 = U_1`)!
  let e : Fin 26 → K := sparse2 2 7 (1) (1)
  have hL1_0 : L1 r e 0 = -(r 1 * r 2 * r 3) := by
    rw [L1_sparse2 r (by decide : (2 : Fin 26) ≠ 7)]
    simp only [show vtx5 (initBit 2) 0 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 2) ((0 : Fin 5).succAbove q)) = 1 by decide, show vtx5 (initBit 7) 0 = true by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_1]
    ring
  have hL1_1 : L1 r e 1 = 0 := by
    rw [L1_sparse2 r (by decide : (2 : Fin 26) ≠ 7)]
    simp only [show vtx5 (initBit 2) 1 = true by decide, show vtx5 (initBit 7) 1 = true by decide, Bool.true_eq_false, ↓reduceIte]
    ring
  have hL1_2 : L1 r e 2 = 0 := by
    rw [L1_sparse2 r (by decide : (2 : Fin 26) ≠ 7)]
    simp only [show vtx5 (initBit 2) 2 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 2) ((2 : Fin 5).succAbove q)) = 2 by decide, show vtx5 (initBit 7) 2 = true by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_2, hr0]
    ring
  have hL1_3 : L1 r e 3 = -(r 3) := by
    rw [L1_sparse2 r (by decide : (2 : Fin 26) ≠ 7)]
    simp only [show vtx5 (initBit 2) 3 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 2) ((3 : Fin 5).succAbove q)) = 2 by decide, show vtx5 (initBit 7) 3 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 7) ((3 : Fin 5).succAbove q)) = 7 by decide, ↓reduceIte, segreGrad_2, segreGrad_7, hr0]
    ring
  have hL1_4 : L1 r e 4 = -(r 3) := by
    rw [L1_sparse2 r (by decide : (2 : Fin 26) ≠ 7)]
    simp only [show vtx5 (initBit 2) 4 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 2) ((4 : Fin 5).succAbove q)) = 2 by decide, show vtx5 (initBit 7) 4 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 7) ((4 : Fin 5).succAbove q)) = 7 by decide, ↓reduceIte, segreGrad_2, segreGrad_7, hr0]
    ring
  have hz_0_0 : z1Val r e 0 (insertBit 0 0 true) = 0 := by
    rw [z1Val_at_some r e 0 0 1 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_1_0 : z1Val r e 0 (insertBit 1 0 true) = 0 := by
    rw [z1Val_at_some r e 1 0 3 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_2_0 : z1Val r e 0 (insertBit 2 0 true) = 0 := by
    rw [z1Val_at_some r e 2 0 5 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_3_0 : z1Val r e 0 (insertBit 3 0 true) = 1 := by
    rw [z1Val_at_some r e 3 0 7 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_4_0 : z1Val r e 0 (insertBit 4 0 true) = 0 := by
    rw [z1Val_at_some r e 4 0 9 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_5_0 : z1Val r e 0 (insertBit 5 0 true) = 0 := by
    rw [z1Val_at_some r e 5 0 11 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_6_0 : z1Val r e 0 (insertBit 6 0 true) = 0 := by
    rw [z1Val_at_some r e 6 0 13 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_7_0 : z1Val r e 0 (insertBit 7 0 true) = L1 r e 4 := z1Val_at_w4 r e 7 0 4 (by decide)
  have hz_8_0 : z1Val r e 0 (insertBit 8 0 true) = 0 := by
    rw [z1Val_at_some r e 8 0 16 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_9_0 : z1Val r e 0 (insertBit 9 0 true) = 0 := by
    rw [z1Val_at_some r e 9 0 18 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_10_0 : z1Val r e 0 (insertBit 10 0 true) = 0 := by
    rw [z1Val_at_some r e 10 0 20 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_11_0 : z1Val r e 0 (insertBit 11 0 true) = L1 r e 3 := z1Val_at_w4 r e 11 0 3 (by decide)
  have hz_12_0 : z1Val r e 0 (insertBit 12 0 true) = 0 := by
    rw [z1Val_at_some r e 12 0 23 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_13_0 : z1Val r e 0 (insertBit 13 0 true) = L1 r e 2 := z1Val_at_w4 r e 13 0 2 (by decide)
  have hz_14_0 : z1Val r e 0 (insertBit 14 0 true) = L1 r e 1 := z1Val_at_w4 r e 14 0 1 (by decide)
  have hz_0_1 : z1Val r e 0 (insertBit 0 1 true) = 1 := by
    rw [z1Val_at_some r e 0 1 2 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_1_1 : z1Val r e 0 (insertBit 1 1 true) = 0 := by
    rw [z1Val_at_some r e 1 1 3 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_2_1 : z1Val r e 0 (insertBit 2 1 true) = 0 := by
    rw [z1Val_at_some r e 2 1 6 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_3_1 : z1Val r e 0 (insertBit 3 1 true) = 1 := by
    rw [z1Val_at_some r e 3 1 7 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_4_1 : z1Val r e 0 (insertBit 4 1 true) = 0 := by
    rw [z1Val_at_some r e 4 1 10 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_5_1 : z1Val r e 0 (insertBit 5 1 true) = 0 := by
    rw [z1Val_at_some r e 5 1 11 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_6_1 : z1Val r e 0 (insertBit 6 1 true) = 0 := by
    rw [z1Val_at_some r e 6 1 14 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_7_1 : z1Val r e 0 (insertBit 7 1 true) = L1 r e 4 := z1Val_at_w4 r e 7 1 4 (by decide)
  have hz_8_1 : z1Val r e 0 (insertBit 8 1 true) = 0 := by
    rw [z1Val_at_some r e 8 1 17 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_9_1 : z1Val r e 0 (insertBit 9 1 true) = 0 := by
    rw [z1Val_at_some r e 9 1 18 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_10_1 : z1Val r e 0 (insertBit 10 1 true) = 0 := by
    rw [z1Val_at_some r e 10 1 21 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_11_1 : z1Val r e 0 (insertBit 11 1 true) = L1 r e 3 := z1Val_at_w4 r e 11 1 3 (by decide)
  have hz_12_1 : z1Val r e 0 (insertBit 12 1 true) = 0 := by
    rw [z1Val_at_some r e 12 1 24 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_13_1 : z1Val r e 0 (insertBit 13 1 true) = L1 r e 2 := z1Val_at_w4 r e 13 1 2 (by decide)
  have hz_14_1 : z1Val r e 0 (insertBit 14 1 true) = L1 r e 0 := z1Val_at_w4 r e 14 1 0 (by decide)
  have heq := eval_adj_remainder_eq hP hc h0 hg (by omega) hIH (k := 0) (by decide) hSZ hdecomp e
  have hfilt : ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ ¬inSZ Z0 v) =
      {vtx 0, vtx 2, vtx 4, vtx 6, vtx 8, vtx 10, vtx 12, vtx 14} := by decide
  rw [hfilt] at heq
  simp only [map_sum] at heq
  repeat rw [Finset.sum_insert (by decide)] at heq
  repeat rw [Finset.sum_singleton] at heq
  rw [show Rfun (vtx 0) = C c * X (vtx 1) ^ (n - 1) from rfl,
      show Rfun (vtx 2) = C (c * (r 1)⁻¹) * X (vtx 3) ^ (n - 1) from rfl,
      show Rfun (vtx 4) = C (c * (r 2)⁻¹) * X (vtx 5) ^ (n - 1) from rfl,
      show Rfun (vtx 6) = C (c * (r 1)⁻¹ * (r 2)⁻¹) * X (vtx 7) ^ (n - 1) from rfl,
      show Rfun (vtx 8) = C (c * (r 3)⁻¹) * X (vtx 9) ^ (n - 1) from rfl,
      show Rfun (vtx 10) = C (c * (r 1)⁻¹ * (r 3)⁻¹) * X (vtx 11) ^ (n - 1) from rfl,
      show Rfun (vtx 12) = C (c * (r 2)⁻¹ * (r 3)⁻¹) * X (vtx 13) ^ (n - 1) from rfl,
      show Rfun (vtx 14) = C (c * (r 1)⁻¹ * (r 2)⁻¹ * (r 3)⁻¹) * L_SZ r ^ (n - 1) from rfl] at heq
  simp only [map_mul, eval_X, eval_C, map_pow, vtxBit_vtx,
    eval_L_SZ_of_SZ hZ0 ({1, 3, 5, 7, 9, 11, 13} : Finset (Fin 16)) (by decide) (by decide)] at heq
  repeat rw [Finset.sum_insert (by decide)] at heq
  repeat rw [Finset.sum_singleton] at heq
  simp only [show (0 : Fin 4).castSucc = 0 by decide, show (0 : Fin 4).succ = 1 by decide,
    hz_0_0, hz_1_0, hz_2_0, hz_3_0, hz_4_0, hz_5_0, hz_6_0, hz_7_0, hz_8_0, hz_9_0, hz_10_0, hz_11_0, hz_12_0, hz_13_0, hz_14_0, hz_0_1, hz_1_1, hz_2_1, hz_3_1, hz_4_1, hz_5_1, hz_6_1, hz_7_1, hz_8_1, hz_9_1, hz_10_1, hz_11_1, hz_12_1, hz_13_1, hz_14_1, hL1_0, hL1_1, hL1_2, hL1_3, hL1_4, segreGrad_1, segreGrad_3, segreGrad_5, segreGrad_7, segreGrad_9, segreGrad_11, segreGrad_13] at heq
  simp only [zero_pow (by omega : n - 1 ≠ 0), mul_zero, zero_mul, add_zero, zero_add, mul_one] at heq
  replace heq := sub_eq_zero.mpr heq
  ring_nf at heq
  have hc0 : c = 0 := by
    field_simp [hr1, hr2, hr3] at heq
    simp [hr3] at heq
    exact heq
  exact degreeOf_eq_zero_of_all_pderiv_zero hPhi_top fun v hvt hvnot ↦ by
    rw [hR_eq v hvt hvnot]
    dsimp only [Rfun]
    generalize hvb : vtxBit v = b
    fin_cases b <;> simp [hc0]

end OrbitZ0

/-! ## Orbit 2: `Z = {1}` (`r 1 = 0`, `r 0, r 2, r 3 ≠ 0`) -/

section OrbitZ1

variable {K : Type*} [Field K]

abbrev Z1 : Finset (Fin 4) := {1}

theorem orbit_Z1_step [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0) {r : Fin 4 → K}
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    (hr0 : r 0 ≠ 0) (hr1 : r 1 = 0) (hr2 : r 2 ≠ 0) (hr3 : r 3 ≠ 0)
    {n : ℕ} (hn2 : 2 ≤ n)
    (hIH : ∀ m, 1 ≤ m → m < n → ∀ v, ¬inSZ Z1 v → (phiPart P m).degreeOf v = 0) :
    ∀ v, ¬inSZ Z1 v → (phiPart P n).degreeOf v = 0 := by
  have hZ1 : ∀ k ∈ Z1, r k = 0 := fun k hk ↦ by
    have : k = 1 := Finset.mem_singleton.mp hk; subst this; exact hr1
  set Phi := phiPart P n
  have hPhi_top : Phi.degreeOf top4V = 0 := degreeOf_top4V_phiPart (hP top4V) n
  have hPhi_ma : ∀ v, ¬inSZ Z1 v → Phi.degreeOf v ≤ 1 := fun v hv ↦
    degreeOf_phiPart_le_one_of_lt hP (fun m hm ↦ by
      rcases Nat.eq_zero_or_pos m with rfl | hm1
      · rw [phiPart_zero, degreeOf_zero]
      · exact hIH m hm1 hm v hv)
  -- Step 1: Rule C4 at `w = 0 (idx = 0)` on `p = 0, 2, 3` restricts `pderiv (vtx 0) Phi` to `{vtx 2}`!
  have hc4_0 := ruleC4 hP hc h0 hg hZ1 hn2 hIH (p := 0) hr0 (idx := 0) (by decide) (by decide) (by decide)
  have hc4_2 := ruleC4 hP hc h0 hg hZ1 hn2 hIH (p := 2) hr2 (idx := 0) (by decide) (by decide) (by decide)
  have hc4_3 := ruleC4 hP hc h0 hg hZ1 hn2 hIH (p := 3) hr3 (idx := 0) (by decide) (by decide) (by decide)
  rw [show (fun q : Fin 4 ↦ vtx5 (initBit 0) ((0 : Fin 4).castSucc.succAbove q)) = vtx 0 by decide] at hc4_0
  rw [show (fun q : Fin 4 ↦ vtx5 (initBit 0) ((2 : Fin 4).castSucc.succAbove q)) = vtx 0 by decide] at hc4_2
  rw [show (fun q : Fin 4 ↦ vtx5 (initBit 0) ((3 : Fin 4).castSucc.succAbove q)) = vtx 0 by decide] at hc4_3
  have hd0_indep : ∀ u, u ≠ vtx 2 → (pderiv (vtx 0) Phi).degreeOf u = 0 := by
    intro u hu
    by_cases h0' : u 0 = true
    · exact hc4_0 u h0'
    · by_cases h2 : u 2 = true
      · exact hc4_2 u h2
      · by_cases h3 : u 3 = true
        · exact hc4_3 u h3
        · have hu0 : u = vtx 0 := by
            have : ∀ b : Fin 16, vtx b 0 = false → vtx b 2 = false → vtx b 3 = false → b = 0 ∨ b = 2 := by decide
            rcases this (vtxBit u) (by rw [vtx_vtxBit]; exact Bool.eq_false_iff.mpr h0')
              (by rw [vtx_vtxBit]; exact Bool.eq_false_iff.mpr h2)
              (by rw [vtx_vtxBit]; exact Bool.eq_false_iff.mpr h3) with hb | hb
            · rw [← vtx_vtxBit u, hb]
            · exact absurd (by rw [← vtx_vtxBit u, hb]) hu
          subst hu0
          have hma0 : Phi.degreeOf (vtx 0) ≤ 1 := hPhi_ma (vtx 0) (by decide)
          apply degreeOf_eq_zero_of_pderiv_eq_zero
          ext m; rw [coeff_pderiv, coeff_pderiv, AddMonoidAlgebra.coeff_zero]
          have hdeg_ge2 : Phi.coeff (m + Finsupp.single (vtx 0) 1 + Finsupp.single (vtx 0) 1) = 0 := by
            by_contra hne
            have hle' := (monomial_le_degreeOf (vtx 0) (mem_support_iff.mpr hne)).trans hma0
            simp at hle'
          rw [hdeg_ge2, zero_mul, zero_mul]; rfl
  obtain ⟨c, hd0⟩ := eq_C_mul_X_pow_of_hom_single_var
    (isHomogeneous_pderiv_of_ge_one (by omega) (isHomogeneous_phiPart P n) (vtx 0)) hd0_indep
  -- Step 2: 1 `pullback_C2` + 6 `pullback_C1` steps determine ALL 8 non-`S_Z` partials!
  have hd1 : pderiv (vtx 1) Phi = C (c * (r 0)⁻¹) * X (vtx 3) ^ (n - 1) := by
    have hpb := pullback_C2 hP hc h0 hg hZ1 hn2 hIH (p := 0) hr0 (idx := 1) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 1) ((0 : Fin 4).succ.succAbove q)) = vtx 1 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 1) ((0 : Fin 4).castSucc.succAbove q)) = vtx 0 by decide,
        hd0, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
        pbMapC2_of_some r 0 2 3 5 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, ← mul_assoc, ← map_mul, mul_comm (r 0)⁻¹ c]
  have hd4 : pderiv (vtx 4) Phi = C (c * (r 2)⁻¹) * X (vtx 6) ^ (n - 1) := by
    have hpb := pullback_C1 hP hc h0 hg hZ1 hn2 hIH (p := 2) hr2 (idx := 8) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 8) ((2 : Fin 4).castSucc.succAbove q)) = vtx 4 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 8) ((2 : Fin 4).succ.succAbove q)) = vtx 0 by decide,
        hd0, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
        pbMapC1_of_some r 2 2 6 10 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, ← mul_assoc, ← map_mul, mul_comm (r 2)⁻¹ c]
  have hd5 : pderiv (vtx 5) Phi = C (c * (r 0)⁻¹ * (r 2)⁻¹) * X (vtx 7) ^ (n - 1) := by
    have hpb := pullback_C1 hP hc h0 hg hZ1 hn2 hIH (p := 2) hr2 (idx := 9) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 9) ((2 : Fin 4).castSucc.succAbove q)) = vtx 5 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 9) ((2 : Fin 4).succ.succAbove q)) = vtx 1 by decide,
        hd1, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
        pbMapC1_of_some r 2 3 7 11 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, ← mul_assoc, ← map_mul]; congr 2; ring
  have hd8 : pderiv (vtx 8) Phi = C (c * (r 3)⁻¹) * X (vtx 10) ^ (n - 1) := by
    have hpb := pullback_C1 hP hc h0 hg hZ1 hn2 hIH (p := 3) hr3 (idx := 15) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 15) ((3 : Fin 4).castSucc.succAbove q)) = vtx 8 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 15) ((3 : Fin 4).succ.succAbove q)) = vtx 0 by decide,
        hd0, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
        pbMapC1_of_some r 3 2 10 17 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, ← mul_assoc, ← map_mul, mul_comm (r 3)⁻¹ c]
  have hd9 : pderiv (vtx 9) Phi = C (c * (r 0)⁻¹ * (r 3)⁻¹) * X (vtx 11) ^ (n - 1) := by
    have hpb := pullback_C1 hP hc h0 hg hZ1 hn2 hIH (p := 3) hr3 (idx := 16) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 16) ((3 : Fin 4).castSucc.succAbove q)) = vtx 9 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 16) ((3 : Fin 4).succ.succAbove q)) = vtx 1 by decide,
        hd1, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
        pbMapC1_of_some r 3 3 11 18 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, ← mul_assoc, ← map_mul]; congr 2; ring
  have hd12 : pderiv (vtx 12) Phi = C (c * (r 2)⁻¹ * (r 3)⁻¹) * X (vtx 14) ^ (n - 1) := by
    have hpb := pullback_C1 hP hc h0 hg hZ1 hn2 hIH (p := 2) hr2 (idx := 22) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 22) ((2 : Fin 4).castSucc.succAbove q)) = vtx 12 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 22) ((2 : Fin 4).succ.succAbove q)) = vtx 8 by decide,
        hd8, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
        pbMapC1_of_some r 2 10 14 24 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, ← mul_assoc, ← map_mul]; congr 2; ring
  have hd13 : pderiv (vtx 13) Phi = C (c * (r 0)⁻¹ * (r 2)⁻¹ * (r 3)⁻¹) * L_SZ r ^ (n - 1) := by
    have hpb := pullback_C1 hP hc h0 hg hZ1 hn2 hIH (p := 2) hr2 (idx := 23) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 23) ((2 : Fin 4).castSucc.succAbove q)) = vtx 13 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 23) ((2 : Fin 4).succ.succAbove q)) = vtx 9 by decide,
        hd9, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X,
        show vtx 11 = lagW3 2 by decide, pbMapC1_lagW3] at hpb
    rw [hpb, ← mul_assoc, ← map_mul]; congr 2; ring
  let Rfun : Vertex 4 → MvPolynomial (Vertex 4) K := fun v ↦
    match (vtxBit v).1 with
    | 0 => C c * X (vtx 2) ^ (n - 1)
    | 1 => C (c * (r 0)⁻¹) * X (vtx 3) ^ (n - 1)
    | 4 => C (c * (r 2)⁻¹) * X (vtx 6) ^ (n - 1)
    | 5 => C (c * (r 0)⁻¹ * (r 2)⁻¹) * X (vtx 7) ^ (n - 1)
    | 8 => C (c * (r 3)⁻¹) * X (vtx 10) ^ (n - 1)
    | 9 => C (c * (r 0)⁻¹ * (r 3)⁻¹) * X (vtx 11) ^ (n - 1)
    | 12 => C (c * (r 2)⁻¹ * (r 3)⁻¹) * X (vtx 14) ^ (n - 1)
    | 13 => C (c * (r 0)⁻¹ * (r 2)⁻¹ * (r 3)⁻¹) * L_SZ r ^ (n - 1)
    | _ => 0
  have hR_eq : ∀ v, v ≠ top4V → ¬inSZ Z1 v → pderiv v Phi = Rfun v := by
    intro v hvt hvnot
    have hb_cases : vtxBit v = 0 ∨ vtxBit v = 1 ∨ vtxBit v = 4 ∨ vtxBit v = 5 ∨
        vtxBit v = 8 ∨ vtxBit v = 9 ∨ vtxBit v = 12 ∨ vtxBit v = 13 := by
      have hv1 : v 1 = false := by
        by_contra h
        apply hvnot; refine ⟨hvt, fun k hk ↦ ?_⟩
        have : k = 1 := Finset.mem_singleton.mp hk; subst this
        exact Bool.eq_true_of_not_eq_false h
      have : ∀ b : Fin 16, vtx b 1 = false → b = 0 ∨ b = 1 ∨ b = 4 ∨ b = 5 ∨ b = 8 ∨ b = 9 ∨ b = 12 ∨ b = 13 := by decide
      exact this (vtxBit v) (by rw [vtx_vtxBit]; exact hv1)
    rcases hb_cases with h | h | h | h | h | h | h | h
    · rw [← vtx_vtxBit v, h]; simp only [Rfun, vtxBit_vtx]; exact hd0
    · rw [← vtx_vtxBit v, h]; simp only [Rfun, vtxBit_vtx]; exact hd1
    · rw [← vtx_vtxBit v, h]; simp only [Rfun, vtxBit_vtx]; exact hd4
    · rw [← vtx_vtxBit v, h]; simp only [Rfun, vtxBit_vtx]; exact hd5
    · rw [← vtx_vtxBit v, h]; simp only [Rfun, vtxBit_vtx]; exact hd8
    · rw [← vtx_vtxBit v, h]; simp only [Rfun, vtxBit_vtx]; exact hd9
    · rw [← vtx_vtxBit v, h]; simp only [Rfun, vtxBit_vtx]; exact hd12
    · rw [← vtx_vtxBit v, h]; simp only [Rfun, vtxBit_vtx]; exact hd13
  have hR_SZ : ∀ v, v ≠ top4V → ¬inSZ Z1 v → ∀ u, ¬inSZ Z1 u → (Rfun v).degreeOf u = 0 := by
    intro v _ _ u hu
    have hpow0 : ∀ (b : Fin 16), inSZ Z1 (vtx b) → ∀ (a : K), (C a * X (vtx b) ^ (n - 1)).degreeOf u = 0 := by
      intro b hb a
      have hne : vtx b ≠ u := fun h ↦ hu (h ▸ hb)
      apply Nat.eq_zero_of_le_zero
      refine (degreeOf_mul_le u _ _).trans ?_
      rw [degreeOf_C, zero_add]
      exact (degreeOf_pow_le u _ _).trans (by rw [degreeOf_X, ite_eq_right (Ne.symm hne), mul_zero])
    have hL0 : ∀ (a : K), (C a * L_SZ r ^ (n - 1)).degreeOf u = 0 := fun a ↦ by
      apply Nat.eq_zero_of_le_zero
      refine (degreeOf_mul_le u _ _).trans ?_
      rw [degreeOf_C, zero_add]
      exact (degreeOf_pow_le u _ _).trans (by rw [degreeOf_L_SZ_eq_zero_of_not_inSZ hZ1 hu, mul_zero])
    generalize hvb : vtxBit v = b
    have hR_b : Rfun v = match b.1 with
        | 0 => C c * X (vtx 2) ^ (n - 1)
        | 1 => C (c * (r 0)⁻¹) * X (vtx 3) ^ (n - 1)
        | 4 => C (c * (r 2)⁻¹) * X (vtx 6) ^ (n - 1)
        | 5 => C (c * (r 0)⁻¹ * (r 2)⁻¹) * X (vtx 7) ^ (n - 1)
        | 8 => C (c * (r 3)⁻¹) * X (vtx 10) ^ (n - 1)
        | 9 => C (c * (r 0)⁻¹ * (r 3)⁻¹) * X (vtx 11) ^ (n - 1)
        | 12 => C (c * (r 2)⁻¹ * (r 3)⁻¹) * X (vtx 14) ^ (n - 1)
        | 13 => C (c * (r 0)⁻¹ * (r 2)⁻¹ * (r 3)⁻¹) * L_SZ r ^ (n - 1)
        | _ => 0 := by dsimp only [Rfun]; rw [hvb]
    rw [hR_b]
    fin_cases b
    · dsimp only; exact hpow0 2 (by decide) _
    · dsimp only; exact hpow0 3 (by decide) _
    · simp
    · simp
    · dsimp only; exact hpow0 6 (by decide) _
    · dsimp only; exact hpow0 7 (by decide) _
    · simp
    · simp
    · dsimp only; exact hpow0 10 (by decide) _
    · dsimp only; exact hpow0 11 (by decide) _
    · simp
    · simp
    · dsimp only; exact hpow0 14 (by decide) _
    · dsimp only; exact hL0 _
    · simp
    · simp
  obtain ⟨Phi_SZ, hSZ, hdecomp⟩ := decomp_Z1 hPhi_top hPhi_ma Rfun hR_eq hR_SZ
  -- Evaluate at `e = {0: 1, 4: 1}` on `k = 1` (`U_1 = U_2`)!
  let e : Fin 26 → K := sparse2 0 4 (1) (1)
  have hL1_0 : L1 r e 0 = -(r 0 * r 2 * r 3) := by
    rw [L1_sparse2 r (by decide : (0 : Fin 26) ≠ 4)]
    simp only [show vtx5 (initBit 0) 0 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 0) ((0 : Fin 5).succAbove q)) = 0 by decide, show vtx5 (initBit 4) 0 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 4) ((0 : Fin 5).succAbove q)) = 2 by decide, ↓reduceIte, segreGrad_0, segreGrad_2, hr1]
    ring
  have hL1_1 : L1 r e 1 = -(r 0 * r 2 * r 3) := by
    rw [L1_sparse2 r (by decide : (0 : Fin 26) ≠ 4)]
    simp only [show vtx5 (initBit 0) 1 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 0) ((1 : Fin 5).succAbove q)) = 0 by decide, show vtx5 (initBit 4) 1 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 4) ((1 : Fin 5).succAbove q)) = 2 by decide, ↓reduceIte, segreGrad_0, segreGrad_2, hr1]
    ring
  have hL1_2 : L1 r e 2 = 0 := by
    rw [L1_sparse2 r (by decide : (0 : Fin 26) ≠ 4)]
    simp only [show vtx5 (initBit 0) 2 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 0) ((2 : Fin 5).succAbove q)) = 0 by decide, show vtx5 (initBit 4) 2 = true by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_0, hr1]
    ring
  have hL1_3 : L1 r e 3 = 0 := by
    rw [L1_sparse2 r (by decide : (0 : Fin 26) ≠ 4)]
    simp only [show vtx5 (initBit 0) 3 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 0) ((3 : Fin 5).succAbove q)) = 0 by decide, show vtx5 (initBit 4) 3 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 4) ((3 : Fin 5).succAbove q)) = 4 by decide, ↓reduceIte, segreGrad_0, segreGrad_4, hr1]
    ring
  have hL1_4 : L1 r e 4 = 0 := by
    rw [L1_sparse2 r (by decide : (0 : Fin 26) ≠ 4)]
    simp only [show vtx5 (initBit 0) 4 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 0) ((4 : Fin 5).succAbove q)) = 0 by decide, show vtx5 (initBit 4) 4 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 4) ((4 : Fin 5).succAbove q)) = 4 by decide, ↓reduceIte, segreGrad_0, segreGrad_4, hr1]
    ring
  have hz_0_1 : z1Val r e 0 (insertBit 0 1 true) = 0 := by
    rw [z1Val_at_some r e 0 1 2 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_1_1 : z1Val r e 0 (insertBit 1 1 true) = 0 := by
    rw [z1Val_at_some r e 1 1 3 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_2_1 : z1Val r e 0 (insertBit 2 1 true) = 0 := by
    rw [z1Val_at_some r e 2 1 6 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_3_1 : z1Val r e 0 (insertBit 3 1 true) = 0 := by
    rw [z1Val_at_some r e 3 1 7 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_4_1 : z1Val r e 0 (insertBit 4 1 true) = 0 := by
    rw [z1Val_at_some r e 4 1 10 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_5_1 : z1Val r e 0 (insertBit 5 1 true) = 0 := by
    rw [z1Val_at_some r e 5 1 11 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_6_1 : z1Val r e 0 (insertBit 6 1 true) = 0 := by
    rw [z1Val_at_some r e 6 1 14 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_7_1 : z1Val r e 0 (insertBit 7 1 true) = L1 r e 4 := z1Val_at_w4 r e 7 1 4 (by decide)
  have hz_8_1 : z1Val r e 0 (insertBit 8 1 true) = 0 := by
    rw [z1Val_at_some r e 8 1 17 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_9_1 : z1Val r e 0 (insertBit 9 1 true) = 0 := by
    rw [z1Val_at_some r e 9 1 18 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_10_1 : z1Val r e 0 (insertBit 10 1 true) = 0 := by
    rw [z1Val_at_some r e 10 1 21 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_11_1 : z1Val r e 0 (insertBit 11 1 true) = L1 r e 3 := z1Val_at_w4 r e 11 1 3 (by decide)
  have hz_12_1 : z1Val r e 0 (insertBit 12 1 true) = 0 := by
    rw [z1Val_at_some r e 12 1 24 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_13_1 : z1Val r e 0 (insertBit 13 1 true) = L1 r e 2 := z1Val_at_w4 r e 13 1 2 (by decide)
  have hz_14_1 : z1Val r e 0 (insertBit 14 1 true) = L1 r e 0 := z1Val_at_w4 r e 14 1 0 (by decide)
  have hz_0_2 : z1Val r e 0 (insertBit 0 2 true) = 1 := by
    rw [z1Val_at_some r e 0 2 4 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_1_2 : z1Val r e 0 (insertBit 1 2 true) = 0 := by
    rw [z1Val_at_some r e 1 2 5 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_2_2 : z1Val r e 0 (insertBit 2 2 true) = 0 := by
    rw [z1Val_at_some r e 2 2 6 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_3_2 : z1Val r e 0 (insertBit 3 2 true) = 0 := by
    rw [z1Val_at_some r e 3 2 7 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_4_2 : z1Val r e 0 (insertBit 4 2 true) = 0 := by
    rw [z1Val_at_some r e 4 2 12 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_5_2 : z1Val r e 0 (insertBit 5 2 true) = 0 := by
    rw [z1Val_at_some r e 5 2 13 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_6_2 : z1Val r e 0 (insertBit 6 2 true) = 0 := by
    rw [z1Val_at_some r e 6 2 14 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_7_2 : z1Val r e 0 (insertBit 7 2 true) = L1 r e 4 := z1Val_at_w4 r e 7 2 4 (by decide)
  have hz_8_2 : z1Val r e 0 (insertBit 8 2 true) = 0 := by
    rw [z1Val_at_some r e 8 2 19 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_9_2 : z1Val r e 0 (insertBit 9 2 true) = 0 := by
    rw [z1Val_at_some r e 9 2 20 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_10_2 : z1Val r e 0 (insertBit 10 2 true) = 0 := by
    rw [z1Val_at_some r e 10 2 21 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_11_2 : z1Val r e 0 (insertBit 11 2 true) = L1 r e 3 := z1Val_at_w4 r e 11 2 3 (by decide)
  have hz_12_2 : z1Val r e 0 (insertBit 12 2 true) = 0 := by
    rw [z1Val_at_some r e 12 2 25 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
  have hz_13_2 : z1Val r e 0 (insertBit 13 2 true) = L1 r e 1 := z1Val_at_w4 r e 13 2 1 (by decide)
  have hz_14_2 : z1Val r e 0 (insertBit 14 2 true) = L1 r e 0 := z1Val_at_w4 r e 14 2 0 (by decide)
  have heq := eval_adj_remainder_eq hP hc h0 hg (by omega) hIH (k := 1) (by decide) hSZ hdecomp e
  have hfilt : ((Finset.univ : Finset (Vertex 4)).erase top4V).filter (fun v ↦ ¬inSZ Z1 v) =
      {vtx 0, vtx 1, vtx 4, vtx 5, vtx 8, vtx 9, vtx 12, vtx 13} := by decide
  rw [hfilt] at heq
  simp only [map_sum] at heq
  repeat rw [Finset.sum_insert (by decide)] at heq
  repeat rw [Finset.sum_singleton] at heq
  rw [show Rfun (vtx 0) = C c * X (vtx 2) ^ (n - 1) from rfl,
      show Rfun (vtx 1) = C (c * (r 0)⁻¹) * X (vtx 3) ^ (n - 1) from rfl,
      show Rfun (vtx 4) = C (c * (r 2)⁻¹) * X (vtx 6) ^ (n - 1) from rfl,
      show Rfun (vtx 5) = C (c * (r 0)⁻¹ * (r 2)⁻¹) * X (vtx 7) ^ (n - 1) from rfl,
      show Rfun (vtx 8) = C (c * (r 3)⁻¹) * X (vtx 10) ^ (n - 1) from rfl,
      show Rfun (vtx 9) = C (c * (r 0)⁻¹ * (r 3)⁻¹) * X (vtx 11) ^ (n - 1) from rfl,
      show Rfun (vtx 12) = C (c * (r 2)⁻¹ * (r 3)⁻¹) * X (vtx 14) ^ (n - 1) from rfl,
      show Rfun (vtx 13) = C (c * (r 0)⁻¹ * (r 2)⁻¹ * (r 3)⁻¹) * L_SZ r ^ (n - 1) from rfl] at heq
  simp only [map_mul, eval_X, eval_C, map_pow, vtxBit_vtx,
    eval_L_SZ_of_SZ hZ1 ({2, 3, 6, 7, 10, 11, 14} : Finset (Fin 16)) (by decide) (by decide)] at heq
  repeat rw [Finset.sum_insert (by decide)] at heq
  repeat rw [Finset.sum_singleton] at heq
  simp only [show (1 : Fin 4).castSucc = 1 by decide, show (1 : Fin 4).succ = 2 by decide,
    hz_0_1, hz_1_1, hz_2_1, hz_3_1, hz_4_1, hz_5_1, hz_6_1, hz_7_1, hz_8_1, hz_9_1, hz_10_1, hz_11_1, hz_12_1, hz_13_1, hz_14_1, hz_0_2, hz_1_2, hz_2_2, hz_3_2, hz_4_2, hz_5_2, hz_6_2, hz_7_2, hz_8_2, hz_9_2, hz_10_2, hz_11_2, hz_12_2, hz_13_2, hz_14_2, hL1_0, hL1_1, hL1_2, hL1_3, hL1_4, segreGrad_2, segreGrad_3, segreGrad_6, segreGrad_7, segreGrad_10, segreGrad_11, segreGrad_14] at heq
  simp only [zero_pow (by omega : n - 1 ≠ 0), mul_zero, zero_mul, add_zero, zero_add] at heq
  replace heq := sub_eq_zero.mpr heq
  ring_nf at heq
  have hc0 : c = 0 := by
    field_simp [hr0, hr2, hr3] at heq
    simp [hr0, hr2, hr3] at heq
    exact heq
  exact degreeOf_eq_zero_of_all_pderiv_zero hPhi_top fun v hvt hvnot ↦ by
    rw [hR_eq v hvt hvnot]
    dsimp only [Rfun]
    generalize hvb : vtxBit v = b
    fin_cases b <;> simp [hc0]

end OrbitZ1

/-! ## Shared Universal `|Z| = 2` Helper (Kills `vtx 0`, Propagates 4 Zero Vertices, Decomposes `Phi`) -/

section SharedZ2

variable {K : Type*} [Field K]

/-- On any `|Z| = 2` orbit, if `pderiv u0 Phi = C a * X v0 ^ (n-1) + C b * X w0 * X v0 ^ (n-2)` and
`pderiv w0 Phi = C c * X v0 ^ (n-1) + C b' * X u0 * X v0 ^ (n-2)`, then `b' = b` by mixed partials! -/
theorem eq_mixed_coeff_of_two_var [CharZero K] {Phi : MvPolynomial (Vertex 4) K}
    {u0 w0 v0 : Vertex 4} (_huw : u0 ≠ w0) (huv : u0 ≠ v0) (hwv : w0 ≠ v0)
    {n : ℕ} (_hn2 : 2 ≤ n) {a b c b' : K}
    (hu : pderiv u0 Phi = C a * X v0 ^ (n - 1) + C b * X w0 * X v0 ^ (n - 2))
    (hw : pderiv w0 Phi = C c * X v0 ^ (n - 1) + C b' * X u0 * X v0 ^ (n - 2)) :
    b' = b := by
  have hcomm : pderiv w0 (pderiv u0 Phi) = pderiv u0 (pderiv w0 Phi) := pderiv_comm_vtx w0 u0 Phi
  rw [hu, hw] at hcomm
  have hL : pderiv w0 (C a * X v0 ^ (n - 1) + C b * X w0 * X v0 ^ (n - 2)) = C b * X v0 ^ (n - 2) := by
    rw [map_add, pderiv_C_mul, pderiv_pow, pderiv_X_of_ne (Ne.symm hwv),
        mul_assoc (C b), pderiv_C_mul, Derivation.leibniz, pderiv_X_self, pderiv_pow,
        pderiv_X_of_ne (Ne.symm hwv)]
    simp only [smul_eq_mul]; ring
  have hR : pderiv u0 (C c * X v0 ^ (n - 1) + C b' * X u0 * X v0 ^ (n - 2)) = C b' * X v0 ^ (n - 2) := by
    rw [map_add, pderiv_C_mul, pderiv_pow, pderiv_X_of_ne (Ne.symm huv),
        mul_assoc (C b'), pderiv_C_mul, Derivation.leibniz, pderiv_X_self, pderiv_pow,
        pderiv_X_of_ne (Ne.symm huv)]
    simp only [smul_eq_mul]; ring
  rw [hL, hR] at hcomm
  have hc := congrArg (fun Q : MvPolynomial (Vertex 4) K ↦ Q.coeff (Finsupp.single v0 (n - 2))) hcomm
  simp [X_pow_eq_monomial] at hc
  exact hc.symm

/-- Degree reduction helper: if `Phi.degreeOf v ≤ 1`, then `(pderiv v Phi).degreeOf v = 0`. -/
theorem degreeOf_pderiv_self_zero [CharZero K] {Phi : MvPolynomial (Vertex 4) K} {v : Vertex 4}
    (hma : Phi.degreeOf v ≤ 1) : (pderiv v Phi).degreeOf v = 0 := by
  apply degreeOf_eq_zero_of_pderiv_eq_zero
  ext m; rw [coeff_pderiv, coeff_pderiv, AddMonoidAlgebra.coeff_zero]
  have hdeg_ge2 : Phi.coeff (m + Finsupp.single v 1 + Finsupp.single v 1) = 0 := by
    by_contra hne
    have hle' := (monomial_le_degreeOf v (mem_support_iff.mpr hne)).trans hma
    simp at hle'
  rw [hdeg_ge2, zero_mul, zero_mul]; rfl

/-- Universal closed-form evaluation helper for `|Z| = 2` remainders:
given `(u_m, w_m, base_m, scale_m)` (`m : Fin 4`), defines the exact `|Z| = 2` remainder polynomial. -/
noncomputable def remZ2 (a b c : K) (n : ℕ) (u w : Fin 4 → Vertex 4)
    (base : Fin 4 → MvPolynomial (Vertex 4) K) (sc : Fin 4 → K) : MvPolynomial (Vertex 4) K :=
  ∑ m : Fin 4,
    (X (u m) * (C (a * sc m) * base m ^ (n - 1) + C (b * sc m) * X (w m) * base m ^ (n - 2)) +
     X (w m) * (C (c * sc m) * base m ^ (n - 1) + C (b * sc m) * X (u m) * base m ^ (n - 2)) -
     X (u m) * X (w m) * (C (b * sc m) * base m ^ (n - 2)))

theorem eval_remZ2 (a b c : K) (n : ℕ) (u w : Fin 4 → Vertex 4)
    (base : Fin 4 → MvPolynomial (Vertex 4) K) (sc : Fin 4 → K) (val : Vertex 4 → K) :
    eval val (remZ2 a b c n u w base sc) =
      ∑ m : Fin 4, sc m *
        (a * val (u m) * (eval val (base m)) ^ (n - 1) +
         c * val (w m) * (eval val (base m)) ^ (n - 1) +
         b * val (u m) * val (w m) * (eval val (base m)) ^ (n - 2)) := by
  unfold remZ2
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [map_sub, map_add, map_mul, map_pow, eval_X, eval_C]
  ring

/-- Universal `z1Val` unfolding equation for concrete `e` simplification. -/
theorem z1Val_unfold_eval (r : Fin 4 → K) (e : Fin 26 → K) (i : Fin 5) (b : Fin 16) :
    z1Val r e 0 (insertBit b i true) =
      match initIdxOpt (insertBit b i true) with
      | some idx => e idx
      | none => if insertBit b i true = 31 then 0 else L1 r e (missBit (insertBit b i true)) := rfl

end SharedZ2

/-! ## Orbit 3: `Z = {0, 1}` (`r 0 = r 1 = 0`, `r 2, r 3 ≠ 0`) -/

section OrbitZ01

variable {K : Type*} [Field K]

abbrev Z01 : Finset (Fin 4) := {0, 1}

set_option maxHeartbeats 1200000 in
theorem orbit_Z01_step [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0) {r : Fin 4 → K}
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    (hr0 : r 0 = 0) (hr1 : r 1 = 0) (hr2 : r 2 ≠ 0) (hr3 : r 3 ≠ 0)
    {n : ℕ} (hn2 : 2 ≤ n)
    (hIH : ∀ m, 1 ≤ m → m < n → ∀ v, ¬inSZ Z01 v → (phiPart P m).degreeOf v = 0) :
    ∀ v, ¬inSZ Z01 v → (phiPart P n).degreeOf v = 0 := by
  have hZ : ∀ k ∈ Z01, r k = 0 := fun k hk ↦ by
    rcases Finset.mem_insert.mp hk with rfl | h1
    · exact hr0
    · rw [Finset.mem_singleton.mp h1]; exact hr1
  set Phi := phiPart P n
  have hPhi_top : Phi.degreeOf top4V = 0 := degreeOf_top4V_phiPart (hP top4V) n
  have hPhi_ma : ∀ v, ¬inSZ Z01 v → Phi.degreeOf v ≤ 1 := fun v hv ↦
    degreeOf_phiPart_le_one_of_lt hP (fun m hm ↦ by
      rcases Nat.eq_zero_or_pos m with rfl | hm1
      · rw [phiPart_zero, degreeOf_zero]
      · exact hIH m hm1 hm v hv)
  -- Step 1: Kill `pderiv (vtx 0) Phi = 0` via C4 (`p = 2, 3`, `idx = 0`) + Bloc (`k = 0`, `idx = 1`)!
  have hd0 : pderiv (vtx 0) Phi = 0 := by
    have hc4_2 := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 2) hr2 (idx := 0) (by decide) (by decide) (by decide)
    have hc4_3 := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 0) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 0) ((2 : Fin 4).castSucc.succAbove q)) = vtx 0 by decide] at hc4_2
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 0) ((3 : Fin 4).castSucc.succAbove q)) = vtx 0 by decide] at hc4_3
    have hbl := ruleBloc_left hP hc h0 hg hZ (by omega) hIH (k := 0) (by decide) (idx := 1) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 1) ((0 : Fin 4).castSucc.succAbove q)) = vtx 0 by decide] at hbl
    refine eq_zero_of_eval₂_up1Poly_eq_zero_of_vars_subset (S := {vtx 1, vtx 2, vtx 3}) ?_ ?_ hbl
    · intro u hu
      by_cases h2 : u 2 = true
      · exact hc4_2 u h2
      · by_cases h3 : u 3 = true
        · exact hc4_3 u h3
        · have hu0 : u = vtx 0 := by
            have : ∀ b : Fin 16, vtx b 2 = false → vtx b 3 = false → b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by decide
            rcases this (vtxBit u) (by rw [vtx_vtxBit]; exact Bool.eq_false_iff.mpr h2)
              (by rw [vtx_vtxBit]; exact Bool.eq_false_iff.mpr h3) with hb | hb | hb | hb
            · rw [← vtx_vtxBit u, hb]
            · exact absurd (by rw [← vtx_vtxBit u, hb]; simp) hu
            · exact absurd (by rw [← vtx_vtxBit u, hb]; simp) hu
            · exact absurd (by rw [← vtx_vtxBit u, hb]; simp) hu
          subst hu0; exact degreeOf_pderiv_self_zero (hPhi_ma (vtx 0) (by decide))
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact ⟨3, by decide⟩
      · exact ⟨5, by decide⟩
      · exact ⟨7, by decide⟩
  -- Step 2: Propagate `∂_0 = 0` to `∂_4 = ∂_8 = ∂_{12} = 0` via `pullback_C1`!
  have hd4 : pderiv (vtx 4) Phi = 0 := by
    have hpb := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 2) hr2 (idx := 8) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 8) ((2 : Fin 4).castSucc.succAbove q)) = vtx 4 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 8) ((2 : Fin 4).succ.succAbove q)) = vtx 0 by decide,
        hd0, eval₂_zero, mul_zero] at hpb
    exact hpb
  have hd8 : pderiv (vtx 8) Phi = 0 := by
    have hpb := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 15) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 15) ((3 : Fin 4).castSucc.succAbove q)) = vtx 8 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 15) ((3 : Fin 4).succ.succAbove q)) = vtx 0 by decide,
        hd0, eval₂_zero, mul_zero] at hpb
    exact hpb
  have hd12 : pderiv (vtx 12) Phi = 0 := by
    have hpb := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 2) hr2 (idx := 22) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 22) ((2 : Fin 4).castSucc.succAbove q)) = vtx 12 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 22) ((2 : Fin 4).succ.succAbove q)) = vtx 8 by decide,
        hd8, eval₂_zero, mul_zero] at hpb
    exact hpb
  -- Step 3: C4 on `vtx 1` and `vtx 2` gives 3 scalars `a, b, c : K`!
  have hd1_indep : ∀ u, u ≠ vtx 3 → u ≠ vtx 2 → (pderiv (vtx 1) Phi).degreeOf u = 0 := by
    have hc4_2 := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 2) hr2 (idx := 1) (by decide) (by decide) (by decide)
    have hc4_3 := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 1) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 1) ((2 : Fin 4).castSucc.succAbove q)) = vtx 1 by decide] at hc4_2
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 1) ((3 : Fin 4).castSucc.succAbove q)) = vtx 1 by decide] at hc4_3
    intro u hu3 hu2
    by_cases h2 : u 2 = true
    · exact hc4_2 u h2
    · by_cases h3 : u 3 = true
      · exact hc4_3 u h3
      · have : ∀ b : Fin 16, vtx b 2 = false → vtx b 3 = false → b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by decide
        rcases this (vtxBit u) (by rw [vtx_vtxBit]; exact Bool.eq_false_iff.mpr h2)
          (by rw [vtx_vtxBit]; exact Bool.eq_false_iff.mpr h3) with hb | hb | hb | hb
        · have : u = vtx 0 := by rw [← vtx_vtxBit u, hb]
          subst this; apply degreeOf_eq_zero_of_pderiv_eq_zero; rw [pderiv_comm_vtx, hd0, map_zero]
        · have : u = vtx 1 := by rw [← vtx_vtxBit u, hb]
          subst this; exact degreeOf_pderiv_self_zero (hPhi_ma (vtx 1) (by decide))
        · exact absurd (by rw [← vtx_vtxBit u, hb]) hu2
        · exact absurd (by rw [← vtx_vtxBit u, hb]) hu3
  have hd2_indep : ∀ u, u ≠ vtx 3 → u ≠ vtx 1 → (pderiv (vtx 2) Phi).degreeOf u = 0 := by
    have hc4_2 := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 2) hr2 (idx := 2) (by decide) (by decide) (by decide)
    have hc4_3 := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 2) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 2) ((2 : Fin 4).castSucc.succAbove q)) = vtx 2 by decide] at hc4_2
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 2) ((3 : Fin 4).castSucc.succAbove q)) = vtx 2 by decide] at hc4_3
    intro u hu3 hu1
    by_cases h2 : u 2 = true
    · exact hc4_2 u h2
    · by_cases h3 : u 3 = true
      · exact hc4_3 u h3
      · have : ∀ b : Fin 16, vtx b 2 = false → vtx b 3 = false → b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by decide
        rcases this (vtxBit u) (by rw [vtx_vtxBit]; exact Bool.eq_false_iff.mpr h2)
          (by rw [vtx_vtxBit]; exact Bool.eq_false_iff.mpr h3) with hb | hb | hb | hb
        · have : u = vtx 0 := by rw [← vtx_vtxBit u, hb]
          subst this; apply degreeOf_eq_zero_of_pderiv_eq_zero; rw [pderiv_comm_vtx, hd0, map_zero]
        · exact absurd (by rw [← vtx_vtxBit u, hb]) hu1
        · have : u = vtx 2 := by rw [← vtx_vtxBit u, hb]
          subst this; exact degreeOf_pderiv_self_zero (hPhi_ma (vtx 2) (by decide))
        · exact absurd (by rw [← vtx_vtxBit u, hb]) hu3
  obtain ⟨a, b, hd1⟩ := eq_two_var_affine_of_hom (by omega)
    (isHomogeneous_pderiv_of_ge_one (by omega) (isHomogeneous_phiPart P n) (vtx 1))
    (by decide) ((degreeOf_pderiv_le _ _ _).trans (hPhi_ma (vtx 2) (by decide))) hd1_indep
  obtain ⟨c, b', hd2'⟩ := eq_two_var_affine_of_hom (by omega)
    (isHomogeneous_pderiv_of_ge_one (by omega) (isHomogeneous_phiPart P n) (vtx 2))
    (by decide) ((degreeOf_pderiv_le _ _ _).trans (hPhi_ma (vtx 1) (by decide))) hd2_indep
  rw [show n - 1 - 1 = n - 2 by omega] at hd1 hd2'
  have hbb' : b' = b := eq_mixed_coeff_of_two_var (by decide) (by decide) (by decide) hn2 hd1 hd2'
  rw [hbb'] at hd2'
  have hd2 := hd2'
  -- Step 4: 6 `pullback_C1` steps propagate `(hd1, hd2)` to `(5, 6), (9, 10), (13, 14)`!
  have hd5 : pderiv (vtx 5) Phi = C (a * (r 2)⁻¹) * X (vtx 7) ^ (n - 1) + C (b * (r 2)⁻¹) * X (vtx 6) * X (vtx 7) ^ (n - 2) := by
    have hpb := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 2) hr2 (idx := 9) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 9) ((2 : Fin 4).castSucc.succAbove q)) = vtx 5 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 9) ((2 : Fin 4).succ.succAbove q)) = vtx 1 by decide,
        hd1, eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, eval₂_pow, eval₂_pow, eval₂_X, eval₂_X,
        pbMapC1_of_some r 2 3 7 11 (by decide) (by decide) (by decide),
        pbMapC1_of_some r 2 2 6 10 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, mul_add]; congr 1 <;> (simp only [← mul_assoc, ← map_mul]; congr 2; ring)
  have hd6 : pderiv (vtx 6) Phi = C (c * (r 2)⁻¹) * X (vtx 7) ^ (n - 1) + C (b * (r 2)⁻¹) * X (vtx 5) * X (vtx 7) ^ (n - 2) := by
    have hpb := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 2) hr2 (idx := 10) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 10) ((2 : Fin 4).castSucc.succAbove q)) = vtx 6 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 10) ((2 : Fin 4).succ.succAbove q)) = vtx 2 by decide,
        hd2, eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, eval₂_pow, eval₂_pow, eval₂_X, eval₂_X,
        pbMapC1_of_some r 2 3 7 11 (by decide) (by decide) (by decide),
        pbMapC1_of_some r 2 1 5 9 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, mul_add]; congr 1 <;> (simp only [← mul_assoc, ← map_mul]; congr 2; ring)
  have hd9 : pderiv (vtx 9) Phi = C (a * (r 3)⁻¹) * X (vtx 11) ^ (n - 1) + C (b * (r 3)⁻¹) * X (vtx 10) * X (vtx 11) ^ (n - 2) := by
    have hpb := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 16) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 16) ((3 : Fin 4).castSucc.succAbove q)) = vtx 9 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 16) ((3 : Fin 4).succ.succAbove q)) = vtx 1 by decide,
        hd1, eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, eval₂_pow, eval₂_pow, eval₂_X, eval₂_X,
        pbMapC1_of_some r 3 3 11 18 (by decide) (by decide) (by decide),
        pbMapC1_of_some r 3 2 10 17 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, mul_add]; congr 1 <;> (simp only [← mul_assoc, ← map_mul]; congr 2; ring)
  have hd10 : pderiv (vtx 10) Phi = C (c * (r 3)⁻¹) * X (vtx 11) ^ (n - 1) + C (b * (r 3)⁻¹) * X (vtx 9) * X (vtx 11) ^ (n - 2) := by
    have hpb := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 17) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 17) ((3 : Fin 4).castSucc.succAbove q)) = vtx 10 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 17) ((3 : Fin 4).succ.succAbove q)) = vtx 2 by decide,
        hd2, eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, eval₂_pow, eval₂_pow, eval₂_X, eval₂_X,
        pbMapC1_of_some r 3 3 11 18 (by decide) (by decide) (by decide),
        pbMapC1_of_some r 3 1 9 16 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, mul_add]; congr 1 <;> (simp only [← mul_assoc, ← map_mul]; congr 2; ring)
  have hd13 : pderiv (vtx 13) Phi = C (a * ((r 2)⁻¹ * (r 3)⁻¹)) * L_SZ r ^ (n - 1) + C (b * ((r 2)⁻¹ * (r 3)⁻¹)) * X (vtx 14) * L_SZ r ^ (n - 2) := by
    have hpb := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 2) hr2 (idx := 23) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 23) ((2 : Fin 4).castSucc.succAbove q)) = vtx 13 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 23) ((2 : Fin 4).succ.succAbove q)) = vtx 9 by decide,
        hd9, eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, eval₂_pow, eval₂_pow, eval₂_X, eval₂_X,
        show vtx 11 = lagW3 2 by decide, pbMapC1_lagW3,
        pbMapC1_of_some r 2 10 14 24 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, mul_add]; congr 1 <;> (simp only [← mul_assoc, ← map_mul]; congr 2; ring)
  have hd14 : pderiv (vtx 14) Phi = C (c * ((r 2)⁻¹ * (r 3)⁻¹)) * L_SZ r ^ (n - 1) + C (b * ((r 2)⁻¹ * (r 3)⁻¹)) * X (vtx 13) * L_SZ r ^ (n - 2) := by
    have hpb := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 2) hr2 (idx := 24) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 24) ((2 : Fin 4).castSucc.succAbove q)) = vtx 14 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 24) ((2 : Fin 4).succ.succAbove q)) = vtx 10 by decide,
        hd10, eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, eval₂_pow, eval₂_pow, eval₂_X, eval₂_X,
        show vtx 11 = lagW3 2 by decide, pbMapC1_lagW3,
        pbMapC1_of_some r 2 9 13 23 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, mul_add]; congr 1 <;> (simp only [← mul_assoc, ← map_mul]; congr 2; ring)
  -- Step 5: Decompose `Phi = Phi_SZ + remZ2`!
  let uF : Fin 4 → Vertex 4 := ![vtx 1, vtx 5, vtx 9, vtx 13]
  let wF : Fin 4 → Vertex 4 := ![vtx 2, vtx 6, vtx 10, vtx 14]
  let baseF : Fin 4 → MvPolynomial (Vertex 4) K := ![X (vtx 3), X (vtx 7), X (vtx 11), L_SZ r]
  let scF : Fin 4 → K := ![1, (r 2)⁻¹, (r 3)⁻¹, (r 2)⁻¹ * (r 3)⁻¹]
  have hbase_SZ : ∀ m v, ¬inSZ Z01 v → (baseF m).degreeOf v = 0 := by
    intro m v hv
    fin_cases m
    · change (X (vtx 3) : MvPolynomial (Vertex 4) K).degreeOf v = 0
      rw [degreeOf_X, ite_eq_right (fun (h : v = vtx 3) ↦ hv (h.symm ▸ (by decide : inSZ Z01 (vtx 3))))]
    · change (X (vtx 7) : MvPolynomial (Vertex 4) K).degreeOf v = 0
      rw [degreeOf_X, ite_eq_right (fun (h : v = vtx 7) ↦ hv (h.symm ▸ (by decide : inSZ Z01 (vtx 7))))]
    · change (X (vtx 11) : MvPolynomial (Vertex 4) K).degreeOf v = 0
      rw [degreeOf_X, ite_eq_right (fun (h : v = vtx 11) ↦ hv (h.symm ▸ (by decide : inSZ Z01 (vtx 11))))]
    · exact degreeOf_L_SZ_eq_zero_of_not_inSZ hZ hv
  obtain ⟨Phi_SZ, hSZ, hdecomp⟩ := decomp_Z2 (Z := Z01) hPhi_top uF wF
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun v hv hnu hnw ↦ by
      have : ∀ b : Fin 16, ¬inSZ Z01 (vtx b) →
          (∀ m, vtx b ≠ uF m) → (∀ m, vtx b ≠ wF m) → b = 0 ∨ b = 4 ∨ b = 8 ∨ b = 12 ∨ b = 15 := by decide
      rcases this (vtxBit v) (by rwa [vtx_vtxBit]) (fun m ↦ by rw [vtx_vtxBit]; exact hnu m)
        (fun m ↦ by rw [vtx_vtxBit]; exact hnw m) with hb | hb | hb | hb | hb
      · rw [← vtx_vtxBit v, hb]; exact degreeOf_eq_zero_of_pderiv_eq_zero hd0
      · rw [← vtx_vtxBit v, hb]; exact degreeOf_eq_zero_of_pderiv_eq_zero hd4
      · rw [← vtx_vtxBit v, hb]; exact degreeOf_eq_zero_of_pderiv_eq_zero hd8
      · rw [← vtx_vtxBit v, hb]; exact degreeOf_eq_zero_of_pderiv_eq_zero hd12
      · rw [← vtx_vtxBit v, hb, vtx_top]; exact hPhi_top)
    (fun m ↦ C (a * scF m) * baseF m ^ (n - 1) + C (b * scF m) * X (wF m) * baseF m ^ (n - 2))
    (fun m ↦ C (c * scF m) * baseF m ^ (n - 1) + C (b * scF m) * X (uF m) * baseF m ^ (n - 2))
    (fun m ↦ C (b * scF m) * baseF m ^ (n - 2))
    (fun m ↦ by
      fin_cases m
      · change pderiv (vtx 1) Phi = C (a * 1) * X (vtx 3) ^ (n - 1) + C (b * 1) * X (vtx 2) * X (vtx 3) ^ (n - 2)
        simp only [mul_one]; exact hd1
      · change pderiv _ Phi = _; exact hd5
      · change pderiv _ Phi = _; exact hd9
      · change pderiv _ Phi = _; exact hd13)
    (fun m ↦ by
      fin_cases m
      · change pderiv (vtx 2) Phi = C (c * 1) * X (vtx 3) ^ (n - 1) + C (b * 1) * X (vtx 1) * X (vtx 3) ^ (n - 2)
        simp only [mul_one]; exact hd2
      · change pderiv _ Phi = _; exact hd6
      · change pderiv _ Phi = _; exact hd10
      · change pderiv _ Phi = _; exact hd14)
    (fun m ↦ by
      have hpdB : pderiv (wF m) (baseF m) = 0 :=
        pderiv_eq_zero_of_notMem_vars (fun h ↦ (mem_vars_iff_degreeOf_ne_zero.mp h) (hbase_SZ m (wF m) (by fin_cases m <;> decide)))
      rw [map_add, pderiv_C_mul, pderiv_pow, hpdB, mul_assoc (C (b * scF m)), pderiv_C_mul, Derivation.leibniz,
          pderiv_X_self, pderiv_pow, hpdB]
      simp only [smul_eq_mul]; ring)
    (fun m v hv hvw ↦ by
      apply Nat.eq_zero_of_le_zero
      refine (degreeOf_add_le v _ _).trans (max_le ?_ ?_)
      · refine (degreeOf_mul_le v _ _).trans ?_; rw [degreeOf_C, zero_add]
        exact (degreeOf_pow_le v _ _).trans (by rw [hbase_SZ m v hv, mul_zero])
      · refine (degreeOf_mul_le v _ _).trans ?_
        have h1 : (C (b * scF m) * X (wF m)).degreeOf v = 0 :=
          Nat.eq_zero_of_le_zero ((degreeOf_mul_le v _ _).trans (by rw [degreeOf_C, zero_add, degreeOf_X, ite_eq_right hvw]))
        rw [h1, zero_add]; exact (degreeOf_pow_le v _ _).trans (by rw [hbase_SZ m v hv, mul_zero]))
    (fun m v hv hvu ↦ by
      apply Nat.eq_zero_of_le_zero
      refine (degreeOf_add_le v _ _).trans (max_le ?_ ?_)
      · refine (degreeOf_mul_le v _ _).trans ?_; rw [degreeOf_C, zero_add]
        exact (degreeOf_pow_le v _ _).trans (by rw [hbase_SZ m v hv, mul_zero])
      · refine (degreeOf_mul_le v _ _).trans ?_
        have h1 : (C (b * scF m) * X (uF m)).degreeOf v = 0 :=
          Nat.eq_zero_of_le_zero ((degreeOf_mul_le v _ _).trans (by rw [degreeOf_C, zero_add, degreeOf_X, ite_eq_right hvu]))
        rw [h1, zero_add]; exact (degreeOf_pow_le v _ _).trans (by rw [hbase_SZ m v hv, mul_zero]))
    (fun m v hv ↦ by
      apply Nat.eq_zero_of_le_zero
      refine (degreeOf_mul_le v _ _).trans ?_; rw [degreeOf_C, zero_add]
      exact (degreeOf_pow_le v _ _).trans (by rw [hbase_SZ m v hv, mul_zero]))
  change Phi = Phi_SZ + remZ2 a b c n uF wF baseF scF at hdecomp
  -- Step 6: Evaluate `phiPart_adj_eq` on our pure-monomial witnesses to force `b = 0, c = 0, a = 0`!
  have heval : ∀ (k : Fin 4), k ∈ Z01 → ∀ (e : Fin 26 → K),
      (∑ m : Fin 4, scF m *
        (a * z1Val r e 0 (insertBit (vtxBit (uF m)) k.castSucc true) *
            (eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) k.castSucc true)) (baseF m)) ^ (n - 1) +
         c * z1Val r e 0 (insertBit (vtxBit (wF m)) k.castSucc true) *
            (eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) k.castSucc true)) (baseF m)) ^ (n - 1) +
         b * z1Val r e 0 (insertBit (vtxBit (uF m)) k.castSucc true) *
            z1Val r e 0 (insertBit (vtxBit (wF m)) k.castSucc true) *
            (eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) k.castSucc true)) (baseF m)) ^ (n - 2))) =
      (∑ m : Fin 4, scF m *
        (a * z1Val r e 0 (insertBit (vtxBit (uF m)) k.succ true) *
            (eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) k.succ true)) (baseF m)) ^ (n - 1) +
         c * z1Val r e 0 (insertBit (vtxBit (wF m)) k.succ true) *
            (eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) k.succ true)) (baseF m)) ^ (n - 1) +
         b * z1Val r e 0 (insertBit (vtxBit (uF m)) k.succ true) *
            z1Val r e 0 (insertBit (vtxBit (wF m)) k.succ true) *
            (eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) k.succ true)) (baseF m)) ^ (n - 2))) := by
    intro k hk e
    have h := eval_adj_remainder_eq hP hc h0 hg (by omega) hIH hk hSZ hdecomp e
    rwa [eval_remZ2, eval_remZ2] at h
  -- Witness A: `(0, 1)` at `e = {5: 1, 11: 1}` gives `b = c * r 2`!
  have hbc : b = c * r 2 := by
    let e : Fin 26 → K := sparse2 5 11 (1) (1)
    have hL1_0 : L1 r e 0 = 0 := by
      rw [L1_sparse2 r (by decide : (5 : Fin 26) ≠ 11)]
      simp only [show vtx5 (initBit 5) 0 = true by decide, show vtx5 (initBit 11) 0 = true by decide, Bool.true_eq_false, ↓reduceIte]
      ring
    have hL1_1 : L1 r e 1 = -(r 2 * r 3) := by
      rw [L1_sparse2 r (by decide : (5 : Fin 26) ≠ 11)]
      simp only [show vtx5 (initBit 5) 1 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 5) ((1 : Fin 5).succAbove q)) = 3 by decide, show vtx5 (initBit 11) 1 = true by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_3]
      ring
    have hL1_2 : L1 r e 2 = -(r 3) := by
      rw [L1_sparse2 r (by decide : (5 : Fin 26) ≠ 11)]
      simp only [show vtx5 (initBit 5) 2 = true by decide, show vtx5 (initBit 11) 2 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 11) ((2 : Fin 5).succAbove q)) = 7 by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_7]
      ring
    have hL1_3 : L1 r e 3 = 0 := by
      rw [L1_sparse2 r (by decide : (5 : Fin 26) ≠ 11)]
      simp only [show vtx5 (initBit 5) 3 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 5) ((3 : Fin 5).succAbove q)) = 5 by decide, show vtx5 (initBit 11) 3 = true by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_5, hr1]
      ring
    have hL1_4 : L1 r e 4 = -(r 2) := by
      rw [L1_sparse2 r (by decide : (5 : Fin 26) ≠ 11)]
      simp only [show vtx5 (initBit 5) 4 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 5) ((4 : Fin 5).succAbove q)) = 5 by decide, show vtx5 (initBit 11) 4 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 11) ((4 : Fin 5).succAbove q)) = 11 by decide, ↓reduceIte, segreGrad_5, segreGrad_11, hr1]
      ring
    have hz_1_0 : z1Val r e 0 (insertBit 1 0 true) = 0 := by
      rw [z1Val_at_some r e 1 0 3 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_5_0 : z1Val r e 0 (insertBit 5 0 true) = 1 := by
      rw [z1Val_at_some r e 5 0 11 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_9_0 : z1Val r e 0 (insertBit 9 0 true) = 0 := by
      rw [z1Val_at_some r e 9 0 18 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_13_0 : z1Val r e 0 (insertBit 13 0 true) = L1 r e 2 := z1Val_at_w4 r e 13 0 2 (by decide)
    have hz_2_0 : z1Val r e 0 (insertBit 2 0 true) = 1 := by
      rw [z1Val_at_some r e 2 0 5 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_6_0 : z1Val r e 0 (insertBit 6 0 true) = 0 := by
      rw [z1Val_at_some r e 6 0 13 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_10_0 : z1Val r e 0 (insertBit 10 0 true) = 0 := by
      rw [z1Val_at_some r e 10 0 20 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_14_0 : z1Val r e 0 (insertBit 14 0 true) = L1 r e 1 := z1Val_at_w4 r e 14 0 1 (by decide)
    have hz_3_0 : z1Val r e 0 (insertBit 3 0 true) = 0 := by
      rw [z1Val_at_some r e 3 0 7 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_7_0 : z1Val r e 0 (insertBit 7 0 true) = L1 r e 4 := z1Val_at_w4 r e 7 0 4 (by decide)
    have hz_11_0 : z1Val r e 0 (insertBit 11 0 true) = L1 r e 3 := z1Val_at_w4 r e 11 0 3 (by decide)
    have hz_1_1 : z1Val r e 0 (insertBit 1 1 true) = 0 := by
      rw [z1Val_at_some r e 1 1 3 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_5_1 : z1Val r e 0 (insertBit 5 1 true) = 1 := by
      rw [z1Val_at_some r e 5 1 11 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_9_1 : z1Val r e 0 (insertBit 9 1 true) = 0 := by
      rw [z1Val_at_some r e 9 1 18 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_13_1 : z1Val r e 0 (insertBit 13 1 true) = L1 r e 2 := z1Val_at_w4 r e 13 1 2 (by decide)
    have hz_2_1 : z1Val r e 0 (insertBit 2 1 true) = 0 := by
      rw [z1Val_at_some r e 2 1 6 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_6_1 : z1Val r e 0 (insertBit 6 1 true) = 0 := by
      rw [z1Val_at_some r e 6 1 14 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_10_1 : z1Val r e 0 (insertBit 10 1 true) = 0 := by
      rw [z1Val_at_some r e 10 1 21 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_14_1 : z1Val r e 0 (insertBit 14 1 true) = L1 r e 0 := z1Val_at_w4 r e 14 1 0 (by decide)
    have hz_3_1 : z1Val r e 0 (insertBit 3 1 true) = 0 := by
      rw [z1Val_at_some r e 3 1 7 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_7_1 : z1Val r e 0 (insertBit 7 1 true) = L1 r e 4 := z1Val_at_w4 r e 7 1 4 (by decide)
    have hz_11_1 : z1Val r e 0 (insertBit 11 1 true) = L1 r e 3 := z1Val_at_w4 r e 11 1 3 (by decide)
    have h := heval 0 (by decide) e
    simp only [Fin.sum_univ_four, uF, wF, baseF, scF, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      eval_X, eval_L_SZ_of_SZ hZ ({3, 7, 11} : Finset (Fin 16)) (by decide) (by decide)] at h
    repeat rw [Finset.sum_insert (by decide)] at h
    repeat rw [Finset.sum_singleton] at h
    simp only [vtxBit_vtx, show (0 : Fin 4).castSucc = 0 by decide, show (0 : Fin 4).succ = 1 by decide,
      hz_1_0, hz_5_0, hz_9_0, hz_13_0, hz_2_0, hz_6_0, hz_10_0, hz_14_0, hz_3_0, hz_7_0, hz_11_0, hz_1_1, hz_5_1, hz_9_1, hz_13_1, hz_2_1, hz_6_1, hz_10_1, hz_14_1, hz_3_1, hz_7_1, hz_11_1, hL1_0, hL1_1, hL1_2, hL1_3, hL1_4, segreGrad_3, segreGrad_7, segreGrad_11] at h
    simp only [zero_pow (by omega : n - 1 ≠ 0), mul_zero, zero_mul, add_zero, zero_add, mul_one] at h
    replace h := sub_eq_zero.mpr h
    ring_nf at h
    have hpow2 : r 2 ^ (n - 1) = r 2 ^ (n - 2) * r 2 := by rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
    have hpow3 : r 3 ^ (n - 1) = r 3 ^ (n - 2) * r 3 := by rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]
    rw [hpow2, hpow3] at h
    field_simp [hr2, hr3] at h
    simp [hr2, hr3] at h
    linear_combination h
  -- Witness B: Kill `b = 0` and `c = 0` (split `n = 2` vs `3 ≤ n`)!
  have hbc0 : b = 0 ∧ c = 0 := by
    by_cases hn_eq2 : n = 2
    · -- `n = 2`: pair `(1, 2)` at `e = {6: 1, 13: 1}` gives `0 = b * (r 2)⁻¹ * (r 3)⁻¹ * (-r 3) * (-r 2 * r 3)` = `b * r 3`!
      subst hn_eq2
      let e : Fin 26 → K := sparse2 6 13 (1) (1)
      have hL1_0 : L1 r e 0 = -(r 2 * r 3) := by
        rw [L1_sparse2 r (by decide : (6 : Fin 26) ≠ 13)]
        simp only [show vtx5 (initBit 6) 0 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 6) ((0 : Fin 5).succAbove q)) = 3 by decide, show vtx5 (initBit 13) 0 = true by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_3]
        ring
      have hL1_1 : L1 r e 1 = -(r 3) := by
        rw [L1_sparse2 r (by decide : (6 : Fin 26) ≠ 13)]
        simp only [show vtx5 (initBit 6) 1 = true by decide, show vtx5 (initBit 13) 1 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 13) ((1 : Fin 5).succAbove q)) = 7 by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_7]
        ring
      have hL1_2 : L1 r e 2 = 0 := by
        rw [L1_sparse2 r (by decide : (6 : Fin 26) ≠ 13)]
        simp only [show vtx5 (initBit 6) 2 = true by decide, show vtx5 (initBit 13) 2 = true by decide, Bool.true_eq_false, ↓reduceIte]
        ring
      have hL1_3 : L1 r e 3 = 0 := by
        rw [L1_sparse2 r (by decide : (6 : Fin 26) ≠ 13)]
        simp only [show vtx5 (initBit 6) 3 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 6) ((3 : Fin 5).succAbove q)) = 6 by decide, show vtx5 (initBit 13) 3 = true by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_6, hr0]
        ring
      have hL1_4 : L1 r e 4 = 0 := by
        rw [L1_sparse2 r (by decide : (6 : Fin 26) ≠ 13)]
        simp only [show vtx5 (initBit 6) 4 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 6) ((4 : Fin 5).succAbove q)) = 6 by decide, show vtx5 (initBit 13) 4 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 13) ((4 : Fin 5).succAbove q)) = 13 by decide, ↓reduceIte, segreGrad_6, segreGrad_13, hr0, hr1]
        ring
      have hz_1_1 : z1Val r e 0 (insertBit 1 1 true) = 0 := by
        rw [z1Val_at_some r e 1 1 3 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
      have hz_5_1 : z1Val r e 0 (insertBit 5 1 true) = 0 := by
        rw [z1Val_at_some r e 5 1 11 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
      have hz_9_1 : z1Val r e 0 (insertBit 9 1 true) = 0 := by
        rw [z1Val_at_some r e 9 1 18 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
      have hz_13_1 : z1Val r e 0 (insertBit 13 1 true) = L1 r e 2 := z1Val_at_w4 r e 13 1 2 (by decide)
      have hz_2_1 : z1Val r e 0 (insertBit 2 1 true) = 1 := by
        rw [z1Val_at_some r e 2 1 6 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
      have hz_6_1 : z1Val r e 0 (insertBit 6 1 true) = 0 := by
        rw [z1Val_at_some r e 6 1 14 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
      have hz_10_1 : z1Val r e 0 (insertBit 10 1 true) = 0 := by
        rw [z1Val_at_some r e 10 1 21 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
      have hz_14_1 : z1Val r e 0 (insertBit 14 1 true) = L1 r e 0 := z1Val_at_w4 r e 14 1 0 (by decide)
      have hz_3_1 : z1Val r e 0 (insertBit 3 1 true) = 0 := by
        rw [z1Val_at_some r e 3 1 7 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
      have hz_7_1 : z1Val r e 0 (insertBit 7 1 true) = L1 r e 4 := z1Val_at_w4 r e 7 1 4 (by decide)
      have hz_11_1 : z1Val r e 0 (insertBit 11 1 true) = L1 r e 3 := z1Val_at_w4 r e 11 1 3 (by decide)
      have hz_1_2 : z1Val r e 0 (insertBit 1 2 true) = 0 := by
        rw [z1Val_at_some r e 1 2 5 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
      have hz_5_2 : z1Val r e 0 (insertBit 5 2 true) = 1 := by
        rw [z1Val_at_some r e 5 2 13 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
      have hz_9_2 : z1Val r e 0 (insertBit 9 2 true) = 0 := by
        rw [z1Val_at_some r e 9 2 20 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
      have hz_13_2 : z1Val r e 0 (insertBit 13 2 true) = L1 r e 1 := z1Val_at_w4 r e 13 2 1 (by decide)
      have hz_2_2 : z1Val r e 0 (insertBit 2 2 true) = 1 := by
        rw [z1Val_at_some r e 2 2 6 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
      have hz_6_2 : z1Val r e 0 (insertBit 6 2 true) = 0 := by
        rw [z1Val_at_some r e 6 2 14 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
      have hz_10_2 : z1Val r e 0 (insertBit 10 2 true) = 0 := by
        rw [z1Val_at_some r e 10 2 21 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
      have hz_14_2 : z1Val r e 0 (insertBit 14 2 true) = L1 r e 0 := z1Val_at_w4 r e 14 2 0 (by decide)
      have hz_3_2 : z1Val r e 0 (insertBit 3 2 true) = 0 := by
        rw [z1Val_at_some r e 3 2 7 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
      have hz_7_2 : z1Val r e 0 (insertBit 7 2 true) = L1 r e 4 := z1Val_at_w4 r e 7 2 4 (by decide)
      have hz_11_2 : z1Val r e 0 (insertBit 11 2 true) = L1 r e 3 := z1Val_at_w4 r e 11 2 3 (by decide)
      have h := heval 1 (by decide) e
      simp only [Fin.sum_univ_four, uF, wF, baseF, scF, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        eval_X, eval_L_SZ_of_SZ hZ ({3, 7, 11} : Finset (Fin 16)) (by decide) (by decide)] at h
      repeat rw [Finset.sum_insert (by decide)] at h
      repeat rw [Finset.sum_singleton] at h
      simp only [vtxBit_vtx, show (1 : Fin 4).castSucc = 1 by decide, show (1 : Fin 4).succ = 2 by decide,
        hz_1_1, hz_5_1, hz_9_1, hz_13_1, hz_2_1, hz_6_1, hz_10_1, hz_14_1, hz_3_1, hz_7_1, hz_11_1, hz_1_2, hz_5_2, hz_9_2, hz_13_2, hz_2_2, hz_6_2, hz_10_2, hz_14_2, hz_3_2, hz_7_2, hz_11_2, hL1_0, hL1_1, hL1_2, hL1_3, hL1_4, segreGrad_3, segreGrad_7, segreGrad_11] at h
      simp only [Nat.reduceSub, pow_one, pow_zero, mul_zero, zero_mul, add_zero, zero_add, mul_one] at h
      ring_nf at h
      have hb0 : b = 0 := by
        field_simp [hr2, hr3] at h
        simp only [zero_eq_mul, hr3, false_or] at h
        exact h
      exact ⟨hb0, (mul_eq_zero.mp (hbc.symm.trans hb0)).resolve_right hr2⟩
    · -- `3 ≤ n`: pair `(0, 1)` at `e = {13: 1, 7: 1, 19 (idx 18): -r3^2 / r2^2}` has `L_SZ = 0`, killing `c`!
      have hn3 : 3 ≤ n := by omega
      let e : Fin 26 → K := sparse3 13 7 18 (1) (1) (-(r 3 ^ 2 / r 2 ^ 2))
      have hL1_0 : L1 r e 0 = 0 := by
        rw [L1_sparse3 r (by decide : (13 : Fin 26) ≠ 7) (by decide : (13 : Fin 26) ≠ 18) (by decide : (7 : Fin 26) ≠ 18)]
        simp only [show vtx5 (initBit 13) 0 = true by decide, show vtx5 (initBit 7) 0 = true by decide, show vtx5 (initBit 18) 0 = true by decide, Bool.true_eq_false, ↓reduceIte]
        ring
      have hL1_1 : L1 r e 1 = -(r 3) := by
        rw [L1_sparse3 r (by decide : (13 : Fin 26) ≠ 7) (by decide : (13 : Fin 26) ≠ 18) (by decide : (7 : Fin 26) ≠ 18)]
        simp only [show vtx5 (initBit 13) 1 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 13) ((1 : Fin 5).succAbove q)) = 7 by decide, show vtx5 (initBit 7) 1 = true by decide, show vtx5 (initBit 18) 1 = true by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_7]
        ring
      have hL1_2 : L1 r e 2 = -(r 2 * (-(r 3 ^ 2 / r 2 ^ 2))) := by
        rw [L1_sparse3 r (by decide : (13 : Fin 26) ≠ 7) (by decide : (13 : Fin 26) ≠ 18) (by decide : (7 : Fin 26) ≠ 18)]
        simp only [show vtx5 (initBit 13) 2 = true by decide, show vtx5 (initBit 7) 2 = true by decide, show vtx5 (initBit 18) 2 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 18) ((2 : Fin 5).succAbove q)) = 11 by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_11]
        ring
      have hL1_3 : L1 r e 3 = -(r 3 + r 2 * (-(r 3 ^ 2 / r 2 ^ 2))) := by
        rw [L1_sparse3 r (by decide : (13 : Fin 26) ≠ 7) (by decide : (13 : Fin 26) ≠ 18) (by decide : (7 : Fin 26) ≠ 18)]
        simp only [show vtx5 (initBit 13) 3 = true by decide, show vtx5 (initBit 7) 3 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 7) ((3 : Fin 5).succAbove q)) = 7 by decide, show vtx5 (initBit 18) 3 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 18) ((3 : Fin 5).succAbove q)) = 11 by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_7, segreGrad_11]
        ring
      have hL1_4 : L1 r e 4 = -(r 3) := by
        rw [L1_sparse3 r (by decide : (13 : Fin 26) ≠ 7) (by decide : (13 : Fin 26) ≠ 18) (by decide : (7 : Fin 26) ≠ 18)]
        simp only [show vtx5 (initBit 13) 4 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 13) ((4 : Fin 5).succAbove q)) = 13 by decide, show vtx5 (initBit 7) 4 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 7) ((4 : Fin 5).succAbove q)) = 7 by decide, show vtx5 (initBit 18) 4 = true by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_7, segreGrad_13, hr1]
        ring
      have hz_1_0 : z1Val r e 0 (insertBit 1 0 true) = 0 := by
        rw [z1Val_at_some r e 1 0 3 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
      have hz_5_0 : z1Val r e 0 (insertBit 5 0 true) = 0 := by
        rw [z1Val_at_some r e 5 0 11 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
      have hz_9_0 : z1Val r e 0 (insertBit 9 0 true) = -(r 3 ^ 2 / r 2 ^ 2) := by
        rw [z1Val_at_some r e 9 0 18 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
      have hz_13_0 : z1Val r e 0 (insertBit 13 0 true) = L1 r e 2 := z1Val_at_w4 r e 13 0 2 (by decide)
      have hz_2_0 : z1Val r e 0 (insertBit 2 0 true) = 0 := by
        rw [z1Val_at_some r e 2 0 5 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
      have hz_6_0 : z1Val r e 0 (insertBit 6 0 true) = 1 := by
        rw [z1Val_at_some r e 6 0 13 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
      have hz_10_0 : z1Val r e 0 (insertBit 10 0 true) = 0 := by
        rw [z1Val_at_some r e 10 0 20 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
      have hz_14_0 : z1Val r e 0 (insertBit 14 0 true) = L1 r e 1 := z1Val_at_w4 r e 14 0 1 (by decide)
      have hz_3_0 : z1Val r e 0 (insertBit 3 0 true) = 1 := by
        rw [z1Val_at_some r e 3 0 7 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
      have hz_7_0 : z1Val r e 0 (insertBit 7 0 true) = L1 r e 4 := z1Val_at_w4 r e 7 0 4 (by decide)
      have hz_11_0 : z1Val r e 0 (insertBit 11 0 true) = L1 r e 3 := z1Val_at_w4 r e 11 0 3 (by decide)
      have hz_1_1 : z1Val r e 0 (insertBit 1 1 true) = 0 := by
        rw [z1Val_at_some r e 1 1 3 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
      have hz_5_1 : z1Val r e 0 (insertBit 5 1 true) = 0 := by
        rw [z1Val_at_some r e 5 1 11 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
      have hz_9_1 : z1Val r e 0 (insertBit 9 1 true) = -(r 3 ^ 2 / r 2 ^ 2) := by
        rw [z1Val_at_some r e 9 1 18 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
      have hz_13_1 : z1Val r e 0 (insertBit 13 1 true) = L1 r e 2 := z1Val_at_w4 r e 13 1 2 (by decide)
      have hz_2_1 : z1Val r e 0 (insertBit 2 1 true) = 0 := by
        rw [z1Val_at_some r e 2 1 6 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
      have hz_6_1 : z1Val r e 0 (insertBit 6 1 true) = 0 := by
        rw [z1Val_at_some r e 6 1 14 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
      have hz_10_1 : z1Val r e 0 (insertBit 10 1 true) = 0 := by
        rw [z1Val_at_some r e 10 1 21 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
      have hz_14_1 : z1Val r e 0 (insertBit 14 1 true) = L1 r e 0 := z1Val_at_w4 r e 14 1 0 (by decide)
      have hz_3_1 : z1Val r e 0 (insertBit 3 1 true) = 1 := by
        rw [z1Val_at_some r e 3 1 7 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
      have hz_7_1 : z1Val r e 0 (insertBit 7 1 true) = L1 r e 4 := z1Val_at_w4 r e 7 1 4 (by decide)
      have hz_11_1 : z1Val r e 0 (insertBit 11 1 true) = L1 r e 3 := z1Val_at_w4 r e 11 1 3 (by decide)
      have h := heval 0 (by decide) e
      simp only [Fin.sum_univ_four, uF, wF, baseF, scF, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        eval_X, eval_L_SZ_of_SZ hZ ({3, 7, 11} : Finset (Fin 16)) (by decide) (by decide)] at h
      repeat rw [Finset.sum_insert (by decide)] at h
      repeat rw [Finset.sum_singleton] at h
      simp only [vtxBit_vtx, show (0 : Fin 4).castSucc = 0 by decide, show (0 : Fin 4).succ = 1 by decide,
        hz_1_0, hz_5_0, hz_9_0, hz_13_0, hz_2_0, hz_6_0, hz_10_0, hz_14_0, hz_3_0, hz_7_0, hz_11_0, hz_1_1, hz_5_1, hz_9_1, hz_13_1, hz_2_1, hz_6_1, hz_10_1, hz_14_1, hz_3_1, hz_7_1, hz_11_1, hL1_0, hL1_1, hL1_2, hL1_3, hL1_4, segreGrad_3, segreGrad_7, segreGrad_11] at h
      simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one] at h
      ring_nf at h
      have hL0 : -(r 2 ^ 2 * (r 2)⁻¹ ^ 2 * r 3 ^ 2) + r 3 ^ 2 = 0 := by field_simp [hr2]; ring
      have hL0' : r 3 ^ 2 - r 2 ^ 2 * (r 2)⁻¹ ^ 2 * r 3 ^ 2 = 0 := by field_simp [hr2]; ring
      simp only [hL0, zero_pow (by omega : n - 1 ≠ 0), zero_pow (by omega : n - 2 ≠ 0),
        mul_zero] at h
      have hc0 : c = 0 := by
        replace h := sub_eq_zero.mpr h
        ring_nf at h
        field_simp [hr2, hr3] at h
        simp [hr3] at h
        exact h
      exact ⟨by rw [hbc, hc0, zero_mul], hc0⟩
  obtain ⟨hb0, hc0⟩ := hbc0
  -- Witness C: Kill `a = 0` via pair `(1, 2)` at `e = {5: 1, 11: 1, 13: 1}`!
  have ha0 : a = 0 := by
    let e : Fin 26 → K := sparse3 5 11 13 (1) (1) (1)
    have hL1_0 : L1 r e 0 = 0 := by
      rw [L1_sparse3 r (by decide : (5 : Fin 26) ≠ 11) (by decide : (5 : Fin 26) ≠ 13) (by decide : (11 : Fin 26) ≠ 13)]
      simp only [show vtx5 (initBit 5) 0 = true by decide, show vtx5 (initBit 11) 0 = true by decide, show vtx5 (initBit 13) 0 = true by decide, Bool.true_eq_false, ↓reduceIte]
      ring
    have hL1_1 : L1 r e 1 = -(r 2 * r 3 + r 3) := by
      rw [L1_sparse3 r (by decide : (5 : Fin 26) ≠ 11) (by decide : (5 : Fin 26) ≠ 13) (by decide : (11 : Fin 26) ≠ 13)]
      simp only [show vtx5 (initBit 5) 1 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 5) ((1 : Fin 5).succAbove q)) = 3 by decide, show vtx5 (initBit 11) 1 = true by decide, show vtx5 (initBit 13) 1 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 13) ((1 : Fin 5).succAbove q)) = 7 by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_3, segreGrad_7]
      ring
    have hL1_2 : L1 r e 2 = -(r 3) := by
      rw [L1_sparse3 r (by decide : (5 : Fin 26) ≠ 11) (by decide : (5 : Fin 26) ≠ 13) (by decide : (11 : Fin 26) ≠ 13)]
      simp only [show vtx5 (initBit 5) 2 = true by decide, show vtx5 (initBit 11) 2 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 11) ((2 : Fin 5).succAbove q)) = 7 by decide, show vtx5 (initBit 13) 2 = true by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_7]
      ring
    have hL1_3 : L1 r e 3 = 0 := by
      rw [L1_sparse3 r (by decide : (5 : Fin 26) ≠ 11) (by decide : (5 : Fin 26) ≠ 13) (by decide : (11 : Fin 26) ≠ 13)]
      simp only [show vtx5 (initBit 5) 3 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 5) ((3 : Fin 5).succAbove q)) = 5 by decide, show vtx5 (initBit 11) 3 = true by decide, show vtx5 (initBit 13) 3 = true by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_5, hr1]
      ring
    have hL1_4 : L1 r e 4 = -(r 2) := by
      rw [L1_sparse3 r (by decide : (5 : Fin 26) ≠ 11) (by decide : (5 : Fin 26) ≠ 13) (by decide : (11 : Fin 26) ≠ 13)]
      simp only [show vtx5 (initBit 5) 4 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 5) ((4 : Fin 5).succAbove q)) = 5 by decide, show vtx5 (initBit 11) 4 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 11) ((4 : Fin 5).succAbove q)) = 11 by decide, show vtx5 (initBit 13) 4 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 13) ((4 : Fin 5).succAbove q)) = 13 by decide, ↓reduceIte, segreGrad_5, segreGrad_11, segreGrad_13, hr1]
      ring
    have hz_1_1 : z1Val r e 0 (insertBit 1 1 true) = 0 := by
      rw [z1Val_at_some r e 1 1 3 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_5_1 : z1Val r e 0 (insertBit 5 1 true) = 1 := by
      rw [z1Val_at_some r e 5 1 11 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_9_1 : z1Val r e 0 (insertBit 9 1 true) = 0 := by
      rw [z1Val_at_some r e 9 1 18 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_13_1 : z1Val r e 0 (insertBit 13 1 true) = L1 r e 2 := z1Val_at_w4 r e 13 1 2 (by decide)
    have hz_2_1 : z1Val r e 0 (insertBit 2 1 true) = 0 := by
      rw [z1Val_at_some r e 2 1 6 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_6_1 : z1Val r e 0 (insertBit 6 1 true) = 0 := by
      rw [z1Val_at_some r e 6 1 14 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_10_1 : z1Val r e 0 (insertBit 10 1 true) = 0 := by
      rw [z1Val_at_some r e 10 1 21 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_14_1 : z1Val r e 0 (insertBit 14 1 true) = L1 r e 0 := z1Val_at_w4 r e 14 1 0 (by decide)
    have hz_3_1 : z1Val r e 0 (insertBit 3 1 true) = 0 := by
      rw [z1Val_at_some r e 3 1 7 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_7_1 : z1Val r e 0 (insertBit 7 1 true) = L1 r e 4 := z1Val_at_w4 r e 7 1 4 (by decide)
    have hz_11_1 : z1Val r e 0 (insertBit 11 1 true) = L1 r e 3 := z1Val_at_w4 r e 11 1 3 (by decide)
    have hz_1_2 : z1Val r e 0 (insertBit 1 2 true) = 1 := by
      rw [z1Val_at_some r e 1 2 5 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_5_2 : z1Val r e 0 (insertBit 5 2 true) = 1 := by
      rw [z1Val_at_some r e 5 2 13 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_9_2 : z1Val r e 0 (insertBit 9 2 true) = 0 := by
      rw [z1Val_at_some r e 9 2 20 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_13_2 : z1Val r e 0 (insertBit 13 2 true) = L1 r e 1 := z1Val_at_w4 r e 13 2 1 (by decide)
    have hz_2_2 : z1Val r e 0 (insertBit 2 2 true) = 0 := by
      rw [z1Val_at_some r e 2 2 6 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_6_2 : z1Val r e 0 (insertBit 6 2 true) = 0 := by
      rw [z1Val_at_some r e 6 2 14 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_10_2 : z1Val r e 0 (insertBit 10 2 true) = 0 := by
      rw [z1Val_at_some r e 10 2 21 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_14_2 : z1Val r e 0 (insertBit 14 2 true) = L1 r e 0 := z1Val_at_w4 r e 14 2 0 (by decide)
    have hz_3_2 : z1Val r e 0 (insertBit 3 2 true) = 0 := by
      rw [z1Val_at_some r e 3 2 7 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_7_2 : z1Val r e 0 (insertBit 7 2 true) = L1 r e 4 := z1Val_at_w4 r e 7 2 4 (by decide)
    have hz_11_2 : z1Val r e 0 (insertBit 11 2 true) = L1 r e 3 := z1Val_at_w4 r e 11 2 3 (by decide)
    have h := heval 1 (by decide) e
    simp only [Fin.sum_univ_four, uF, wF, baseF, scF, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      eval_X, eval_L_SZ_of_SZ hZ ({3, 7, 11} : Finset (Fin 16)) (by decide) (by decide)] at h
    repeat rw [Finset.sum_insert (by decide)] at h
    repeat rw [Finset.sum_singleton] at h
    simp only [vtxBit_vtx, show (1 : Fin 4).castSucc = 1 by decide, show (1 : Fin 4).succ = 2 by decide,
      hz_1_1, hz_5_1, hz_9_1, hz_13_1, hz_2_1, hz_6_1, hz_10_1, hz_14_1, hz_3_1, hz_7_1, hz_11_1, hz_1_2, hz_5_2, hz_9_2, hz_13_2, hz_2_2, hz_6_2, hz_10_2, hz_14_2, hz_3_2, hz_7_2, hz_11_2, hL1_0, hL1_1, hL1_2, hL1_3, hL1_4, segreGrad_3, segreGrad_7, segreGrad_11, hb0, hc0] at h
    simp only [zero_pow (by omega : n - 1 ≠ 0), mul_zero, zero_mul, add_zero, zero_add, mul_one] at h
    replace h := sub_eq_zero.mpr h
    ring_nf at h
    field_simp [hr2, hr3] at h
    simp [hr2, hr3] at h
    exact h
  rw [ha0, hb0, hc0] at hdecomp
  have hrem0 : remZ2 (0 : K) 0 0 n uF wF baseF scF = 0 := by unfold remZ2; simp
  rw [hrem0, add_zero] at hdecomp
  intro v hv; rw [hdecomp]; exact hSZ v hv

end OrbitZ01

/-! ## Orbit 4: `Z = {0, 2}` (`r 0 = r 2 = 0`, `r 1, r 3 ≠ 0`) -/

section OrbitZ02

variable {K : Type*} [Field K]

abbrev Z02 : Finset (Fin 4) := {0, 2}

set_option maxHeartbeats 600000 in
theorem orbit_Z02_step [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0) {r : Fin 4 → K}
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    (hr0 : r 0 = 0) (hr1 : r 1 ≠ 0) (hr2 : r 2 = 0) (hr3 : r 3 ≠ 0)
    {n : ℕ} (hn2 : 2 ≤ n)
    (hIH : ∀ m, 1 ≤ m → m < n → ∀ v, ¬inSZ Z02 v → (phiPart P m).degreeOf v = 0) :
    ∀ v, ¬inSZ Z02 v → (phiPart P n).degreeOf v = 0 := by
  have hZ : ∀ k ∈ Z02, r k = 0 := fun k hk ↦ by
    rcases Finset.mem_insert.mp hk with rfl | h1
    · exact hr0
    · rw [Finset.mem_singleton.mp h1]; exact hr2
  set Phi := phiPart P n
  have hPhi_top : Phi.degreeOf top4V = 0 := degreeOf_top4V_phiPart (hP top4V) n
  have hPhi_ma : ∀ v, ¬inSZ Z02 v → Phi.degreeOf v ≤ 1 := fun v hv ↦
    degreeOf_phiPart_le_one_of_lt hP (fun m hm ↦ by
      rcases Nat.eq_zero_or_pos m with rfl | hm1
      · rw [phiPart_zero, degreeOf_zero]
      · exact hIH m hm1 hm v hv)
  -- Step 1: Kill `∂_0 = 0` via C4 (`p = 1, 3`, `idx = 0`) + Bloc (`k = 0`, `idx = 1`)!
  have hd0 : pderiv (vtx 0) Phi = 0 := by
    have hc4_1 := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 1) hr1 (idx := 0) (by decide) (by decide) (by decide)
    have hc4_3 := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 0) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 0) ((1 : Fin 4).castSucc.succAbove q)) = vtx 0 by decide] at hc4_1
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 0) ((3 : Fin 4).castSucc.succAbove q)) = vtx 0 by decide] at hc4_3
    have hbl := ruleBloc_left hP hc h0 hg hZ (by omega) hIH (k := 0) (by decide) (idx := 1) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 1) ((0 : Fin 4).castSucc.succAbove q)) = vtx 0 by decide] at hbl
    refine eq_zero_of_eval₂_up1Poly_eq_zero_of_vars_subset (S := {vtx 1, vtx 4, vtx 5}) ?_ ?_ hbl
    · intro u hu
      by_cases h1 : u 1 = true
      · exact hc4_1 u h1
      · by_cases h3 : u 3 = true
        · exact hc4_3 u h3
        · have : ∀ b : Fin 16, vtx b 1 = false → vtx b 3 = false → b = 0 ∨ b = 1 ∨ b = 4 ∨ b = 5 := by decide
          rcases this (vtxBit u) (by rw [vtx_vtxBit]; exact Bool.eq_false_iff.mpr h1)
            (by rw [vtx_vtxBit]; exact Bool.eq_false_iff.mpr h3) with hb | hb | hb | hb
          · rw [← vtx_vtxBit u, hb]; exact degreeOf_pderiv_self_zero (hPhi_ma (vtx 0) (by decide))
          · exact absurd (by rw [← vtx_vtxBit u, hb]; simp) hu
          · exact absurd (by rw [← vtx_vtxBit u, hb]; simp) hu
          · exact absurd (by rw [← vtx_vtxBit u, hb]; simp) hu
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact ⟨3, by decide⟩
      · exact ⟨9, by decide⟩
      · exact ⟨11, by decide⟩
  -- Step 2: Propagate `∂_0 = 0` to `∂_2 = ∂_8 = ∂_{10} = 0` via `pullback_C1`!
  have hd2 : pderiv (vtx 2) Phi = 0 := by
    have hpb := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 1) hr1 (idx := 4) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 4) ((1 : Fin 4).castSucc.succAbove q)) = vtx 2 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 4) ((1 : Fin 4).succ.succAbove q)) = vtx 0 by decide,
        hd0, eval₂_zero, mul_zero] at hpb; exact hpb
  have hd8 : pderiv (vtx 8) Phi = 0 := by
    have hpb := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 15) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 15) ((3 : Fin 4).castSucc.succAbove q)) = vtx 8 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 15) ((3 : Fin 4).succ.succAbove q)) = vtx 0 by decide,
        hd0, eval₂_zero, mul_zero] at hpb; exact hpb
  have hd10 : pderiv (vtx 10) Phi = 0 := by
    have hpb := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 1) hr1 (idx := 19) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 19) ((1 : Fin 4).castSucc.succAbove q)) = vtx 10 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 19) ((1 : Fin 4).succ.succAbove q)) = vtx 8 by decide,
        hd8, eval₂_zero, mul_zero] at hpb; exact hpb
  -- Step 3: C4 on `vtx 1` (`idx=1`) and `vtx 4` (`idx=8` for `p=1`? No! `idx=4` has `w=4`: `w_3=w_4=0` and `w_1=0,w_2=1`! Wait: check `vtx 4` on `p=1`! For `vtx 4`, `p=1`: use `pullback_C1`? No, check `w=8` -> `idx=8`: `w_1=w_2=0` gives `vtx 4`!)
  have hd1_indep : ∀ u, u ≠ vtx 5 → u ≠ vtx 4 → (pderiv (vtx 1) Phi).degreeOf u = 0 := by
    have hc4_1 := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 1) hr1 (idx := 1) (by decide) (by decide) (by decide)
    have hc4_3 := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 1) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 1) ((1 : Fin 4).castSucc.succAbove q)) = vtx 1 by decide] at hc4_1
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 1) ((3 : Fin 4).castSucc.succAbove q)) = vtx 1 by decide] at hc4_3
    intro u hu5 hu4
    by_cases h1 : u 1 = true
    · exact hc4_1 u h1
    · by_cases h3 : u 3 = true
      · exact hc4_3 u h3
      · have : ∀ b : Fin 16, vtx b 1 = false → vtx b 3 = false → b = 0 ∨ b = 1 ∨ b = 4 ∨ b = 5 := by decide
        rcases this (vtxBit u) (by rw [vtx_vtxBit]; exact Bool.eq_false_iff.mpr h1)
          (by rw [vtx_vtxBit]; exact Bool.eq_false_iff.mpr h3) with hb | hb | hb | hb
        · rw [← vtx_vtxBit u, hb]; apply degreeOf_eq_zero_of_pderiv_eq_zero; rw [pderiv_comm_vtx, hd0, map_zero]
        · rw [← vtx_vtxBit u, hb]; exact degreeOf_pderiv_self_zero (hPhi_ma (vtx 1) (by decide))
        · exact absurd (by rw [← vtx_vtxBit u, hb]) hu4
        · exact absurd (by rw [← vtx_vtxBit u, hb]) hu5
  have hd4_indep : ∀ u, u ≠ vtx 5 → u ≠ vtx 1 → (pderiv (vtx 4) Phi).degreeOf u = 0 := by
    have hc4_1 := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 1) hr1 (idx := 8) (by decide) (by decide) (by decide)
    have hc4_3 := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 4) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 8) ((1 : Fin 4).castSucc.succAbove q)) = vtx 4 by decide] at hc4_1
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 4) ((3 : Fin 4).castSucc.succAbove q)) = vtx 4 by decide] at hc4_3
    intro u hu5 hu1
    by_cases h1 : u 1 = true
    · exact hc4_1 u h1
    · by_cases h3 : u 3 = true
      · exact hc4_3 u h3
      · have : ∀ b : Fin 16, vtx b 1 = false → vtx b 3 = false → b = 0 ∨ b = 1 ∨ b = 4 ∨ b = 5 := by decide
        rcases this (vtxBit u) (by rw [vtx_vtxBit]; exact Bool.eq_false_iff.mpr h1)
          (by rw [vtx_vtxBit]; exact Bool.eq_false_iff.mpr h3) with hb | hb | hb | hb
        · rw [← vtx_vtxBit u, hb]; apply degreeOf_eq_zero_of_pderiv_eq_zero; rw [pderiv_comm_vtx, hd0, map_zero]
        · exact absurd (by rw [← vtx_vtxBit u, hb]) hu1
        · rw [← vtx_vtxBit u, hb]; exact degreeOf_pderiv_self_zero (hPhi_ma (vtx 4) (by decide))
        · exact absurd (by rw [← vtx_vtxBit u, hb]) hu5
  obtain ⟨a, b, hd1⟩ := eq_two_var_affine_of_hom (by omega)
    (isHomogeneous_pderiv_of_ge_one (by omega) (isHomogeneous_phiPart P n) (vtx 1))
    (by decide) ((degreeOf_pderiv_le _ _ _).trans (hPhi_ma (vtx 4) (by decide))) hd1_indep
  obtain ⟨c, b', hd4'⟩ := eq_two_var_affine_of_hom (by omega)
    (isHomogeneous_pderiv_of_ge_one (by omega) (isHomogeneous_phiPart P n) (vtx 4))
    (by decide) ((degreeOf_pderiv_le _ _ _).trans (hPhi_ma (vtx 1) (by decide))) hd4_indep
  rw [show n - 1 - 1 = n - 2 by omega] at hd1 hd4'
  have hbb' : b' = b := eq_mixed_coeff_of_two_var (by decide) (by decide) (by decide) hn2 hd1 hd4'
  rw [hbb'] at hd4'; have hd4 := hd4'
  -- Step 4: 6 pullback steps `(1->3 C2 p1 w3), (4->6 C1 p1 w12), (1->9 C1 p3 w17), (4->12 C1 p3 w20), (3->11 C1 p3 w19), (6->14 C1 p3 w22)`!
  have hd3 : pderiv (vtx 3) Phi = C (a * (r 1)⁻¹) * X (vtx 7) ^ (n - 1) + C (b * (r 1)⁻¹) * X (vtx 6) * X (vtx 7) ^ (n - 2) := by
    have hpb := pullback_C2 hP hc h0 hg hZ hn2 hIH (p := 1) hr1 (idx := 3) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 3) ((1 : Fin 4).succ.succAbove q)) = vtx 3 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 3) ((1 : Fin 4).castSucc.succAbove q)) = vtx 1 by decide,
        hd1, eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, eval₂_pow, eval₂_pow, eval₂_X, eval₂_X,
        pbMapC2_of_some r 1 5 7 11 (by decide) (by decide) (by decide),
        pbMapC2_of_some r 1 4 6 10 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, mul_add]; congr 1 <;> (simp only [← mul_assoc, ← map_mul]; congr 2; ring)
  have hd6 : pderiv (vtx 6) Phi = C (c * (r 1)⁻¹) * X (vtx 7) ^ (n - 1) + C (b * (r 1)⁻¹) * X (vtx 3) * X (vtx 7) ^ (n - 2) := by
    have hpb := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 1) hr1 (idx := 12) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 12) ((1 : Fin 4).castSucc.succAbove q)) = vtx 6 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 12) ((1 : Fin 4).succ.succAbove q)) = vtx 4 by decide,
        hd4, eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, eval₂_pow, eval₂_pow, eval₂_X, eval₂_X,
        pbMapC1_of_some r 1 5 7 13 (by decide) (by decide) (by decide),
        pbMapC1_of_some r 1 1 3 5 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, mul_add]; congr 1 <;> (simp only [← mul_assoc, ← map_mul]; congr 2; ring)
  have hd9 : pderiv (vtx 9) Phi = C (a * (r 3)⁻¹) * X (vtx 13) ^ (n - 1) + C (b * (r 3)⁻¹) * X (vtx 12) * X (vtx 13) ^ (n - 2) := by
    have hpb := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 16) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 16) ((3 : Fin 4).castSucc.succAbove q)) = vtx 9 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 16) ((3 : Fin 4).succ.succAbove q)) = vtx 1 by decide,
        hd1, eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, eval₂_pow, eval₂_pow, eval₂_X, eval₂_X,
        pbMapC1_of_some r 3 5 13 20 (by decide) (by decide) (by decide),
        pbMapC1_of_some r 3 4 12 19 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, mul_add]; congr 1 <;> (simp only [← mul_assoc, ← map_mul]; congr 2; ring)
  have hd12 : pderiv (vtx 12) Phi = C (c * (r 3)⁻¹) * X (vtx 13) ^ (n - 1) + C (b * (r 3)⁻¹) * X (vtx 9) * X (vtx 13) ^ (n - 2) := by
    have hpb := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 19) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 19) ((3 : Fin 4).castSucc.succAbove q)) = vtx 12 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 19) ((3 : Fin 4).succ.succAbove q)) = vtx 4 by decide,
        hd4, eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, eval₂_pow, eval₂_pow, eval₂_X, eval₂_X,
        pbMapC1_of_some r 3 5 13 20 (by decide) (by decide) (by decide),
        pbMapC1_of_some r 3 1 9 16 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, mul_add]; congr 1 <;> (simp only [← mul_assoc, ← map_mul]; congr 2; ring)
  have hd11 : pderiv (vtx 11) Phi = C (a * ((r 1)⁻¹ * (r 3)⁻¹)) * L_SZ r ^ (n - 1) + C (b * ((r 1)⁻¹ * (r 3)⁻¹)) * X (vtx 14) * L_SZ r ^ (n - 2) := by
    have hpb := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 18) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 18) ((3 : Fin 4).castSucc.succAbove q)) = vtx 11 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 18) ((3 : Fin 4).succ.succAbove q)) = vtx 3 by decide,
        hd3, eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, eval₂_pow, eval₂_pow, eval₂_X, eval₂_X,
        show vtx 7 = lagW3 3 by decide, pbMapC1_lagW3,
        pbMapC1_of_some r 3 6 14 21 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, mul_add]; congr 1 <;> (simp only [← mul_assoc, ← map_mul]; congr 2; ring)
  have hd14 : pderiv (vtx 14) Phi = C (c * ((r 1)⁻¹ * (r 3)⁻¹)) * L_SZ r ^ (n - 1) + C (b * ((r 1)⁻¹ * (r 3)⁻¹)) * X (vtx 11) * L_SZ r ^ (n - 2) := by
    have hpb := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 21) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 21) ((3 : Fin 4).castSucc.succAbove q)) = vtx 14 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 21) ((3 : Fin 4).succ.succAbove q)) = vtx 6 by decide,
        hd6, eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, eval₂_pow, eval₂_pow, eval₂_X, eval₂_X,
        show vtx 7 = lagW3 3 by decide, pbMapC1_lagW3,
        pbMapC1_of_some r 3 3 11 18 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, mul_add]; congr 1 <;> (simp only [← mul_assoc, ← map_mul]; congr 2; ring)
  let uF : Fin 4 → Vertex 4 := ![vtx 1, vtx 3, vtx 9, vtx 11]
  let wF : Fin 4 → Vertex 4 := ![vtx 4, vtx 6, vtx 12, vtx 14]
  let baseF : Fin 4 → MvPolynomial (Vertex 4) K := ![X (vtx 5), X (vtx 7), X (vtx 13), L_SZ r]
  let scF : Fin 4 → K := ![1, (r 1)⁻¹, (r 3)⁻¹, (r 1)⁻¹ * (r 3)⁻¹]
  have hbase_SZ : ∀ m v, ¬inSZ Z02 v → (baseF m).degreeOf v = 0 := by
    intro m v hv
    fin_cases m
    · change (X (vtx 5) : MvPolynomial (Vertex 4) K).degreeOf v = 0
      rw [degreeOf_X, ite_eq_right (fun (h : v = vtx 5) ↦ hv (h.symm ▸ (by decide : inSZ Z02 (vtx 5))))]
    · change (X (vtx 7) : MvPolynomial (Vertex 4) K).degreeOf v = 0
      rw [degreeOf_X, ite_eq_right (fun (h : v = vtx 7) ↦ hv (h.symm ▸ (by decide : inSZ Z02 (vtx 7))))]
    · change (X (vtx 13) : MvPolynomial (Vertex 4) K).degreeOf v = 0
      rw [degreeOf_X, ite_eq_right (fun (h : v = vtx 13) ↦ hv (h.symm ▸ (by decide : inSZ Z02 (vtx 13))))]
    · exact degreeOf_L_SZ_eq_zero_of_not_inSZ hZ hv
  obtain ⟨Phi_SZ, hSZ, hdecomp⟩ := decomp_Z2 (Z := Z02) hPhi_top uF wF
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun v hv hnu hnw ↦ by
      have : ∀ b : Fin 16, ¬inSZ Z02 (vtx b) →
          (∀ m, vtx b ≠ uF m) → (∀ m, vtx b ≠ wF m) → b = 0 ∨ b = 2 ∨ b = 8 ∨ b = 10 ∨ b = 15 := by decide
      rcases this (vtxBit v) (by rwa [vtx_vtxBit]) (fun m ↦ by rw [vtx_vtxBit]; exact hnu m)
        (fun m ↦ by rw [vtx_vtxBit]; exact hnw m) with hb | hb | hb | hb | hb
      · rw [← vtx_vtxBit v, hb]; exact degreeOf_eq_zero_of_pderiv_eq_zero hd0
      · rw [← vtx_vtxBit v, hb]; exact degreeOf_eq_zero_of_pderiv_eq_zero hd2
      · rw [← vtx_vtxBit v, hb]; exact degreeOf_eq_zero_of_pderiv_eq_zero hd8
      · rw [← vtx_vtxBit v, hb]; exact degreeOf_eq_zero_of_pderiv_eq_zero hd10
      · rw [← vtx_vtxBit v, hb, vtx_top]; exact hPhi_top)
    (fun m ↦ C (a * scF m) * baseF m ^ (n - 1) + C (b * scF m) * X (wF m) * baseF m ^ (n - 2))
    (fun m ↦ C (c * scF m) * baseF m ^ (n - 1) + C (b * scF m) * X (uF m) * baseF m ^ (n - 2))
    (fun m ↦ C (b * scF m) * baseF m ^ (n - 2))
    (fun m ↦ by
      fin_cases m
      · change pderiv (vtx 1) Phi = C (a * 1) * X (vtx 5) ^ (n - 1) + C (b * 1) * X (vtx 4) * X (vtx 5) ^ (n - 2)
        simp only [mul_one]; exact hd1
      · change pderiv _ Phi = _; exact hd3
      · change pderiv _ Phi = _; exact hd9
      · change pderiv _ Phi = _; exact hd11)
    (fun m ↦ by
      fin_cases m
      · change pderiv (vtx 4) Phi = C (c * 1) * X (vtx 5) ^ (n - 1) + C (b * 1) * X (vtx 1) * X (vtx 5) ^ (n - 2)
        simp only [mul_one]; exact hd4
      · change pderiv _ Phi = _; exact hd6
      · change pderiv _ Phi = _; exact hd12
      · change pderiv _ Phi = _; exact hd14)
    (fun m ↦ by
      have hpdB : pderiv (wF m) (baseF m) = 0 :=
        pderiv_eq_zero_of_notMem_vars (fun h ↦ (mem_vars_iff_degreeOf_ne_zero.mp h) (hbase_SZ m (wF m) (by fin_cases m <;> decide)))
      rw [map_add, pderiv_C_mul, pderiv_pow, hpdB, mul_assoc (C (b * scF m)), pderiv_C_mul, Derivation.leibniz,
          pderiv_X_self, pderiv_pow, hpdB]; simp only [smul_eq_mul]; ring)
    (fun m v hv hvw ↦ by
      apply Nat.eq_zero_of_le_zero; refine (degreeOf_add_le v _ _).trans (max_le ?_ ?_)
      · refine (degreeOf_mul_le v _ _).trans ?_; rw [degreeOf_C, zero_add]
        exact (degreeOf_pow_le v _ _).trans (by rw [hbase_SZ m v hv, mul_zero])
      · refine (degreeOf_mul_le v _ _).trans ?_
        have h1 : (C (b * scF m) * X (wF m)).degreeOf v = 0 :=
          Nat.eq_zero_of_le_zero ((degreeOf_mul_le v _ _).trans (by rw [degreeOf_C, zero_add, degreeOf_X, ite_eq_right hvw]))
        rw [h1, zero_add]; exact (degreeOf_pow_le v _ _).trans (by rw [hbase_SZ m v hv, mul_zero]))
    (fun m v hv hvu ↦ by
      apply Nat.eq_zero_of_le_zero; refine (degreeOf_add_le v _ _).trans (max_le ?_ ?_)
      · refine (degreeOf_mul_le v _ _).trans ?_; rw [degreeOf_C, zero_add]
        exact (degreeOf_pow_le v _ _).trans (by rw [hbase_SZ m v hv, mul_zero])
      · refine (degreeOf_mul_le v _ _).trans ?_
        have h1 : (C (b * scF m) * X (uF m)).degreeOf v = 0 :=
          Nat.eq_zero_of_le_zero ((degreeOf_mul_le v _ _).trans (by rw [degreeOf_C, zero_add, degreeOf_X, ite_eq_right hvu]))
        rw [h1, zero_add]; exact (degreeOf_pow_le v _ _).trans (by rw [hbase_SZ m v hv, mul_zero]))
    (fun m v hv ↦ by
      apply Nat.eq_zero_of_le_zero; refine (degreeOf_mul_le v _ _).trans ?_; rw [degreeOf_C, zero_add]
      exact (degreeOf_pow_le v _ _).trans (by rw [hbase_SZ m v hv, mul_zero]))
  change Phi = Phi_SZ + remZ2 a b c n uF wF baseF scF at hdecomp
  have heval : ∀ (k : Fin 4), k ∈ Z02 → ∀ (e : Fin 26 → K),
      (∑ m : Fin 4, scF m *
        (a * z1Val r e 0 (insertBit (vtxBit (uF m)) k.castSucc true) *
            (eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) k.castSucc true)) (baseF m)) ^ (n - 1) +
         c * z1Val r e 0 (insertBit (vtxBit (wF m)) k.castSucc true) *
            (eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) k.castSucc true)) (baseF m)) ^ (n - 1) +
         b * z1Val r e 0 (insertBit (vtxBit (uF m)) k.castSucc true) *
            z1Val r e 0 (insertBit (vtxBit (wF m)) k.castSucc true) *
            (eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) k.castSucc true)) (baseF m)) ^ (n - 2))) =
      (∑ m : Fin 4, scF m *
        (a * z1Val r e 0 (insertBit (vtxBit (uF m)) k.succ true) *
            (eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) k.succ true)) (baseF m)) ^ (n - 1) +
         c * z1Val r e 0 (insertBit (vtxBit (wF m)) k.succ true) *
            (eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) k.succ true)) (baseF m)) ^ (n - 1) +
         b * z1Val r e 0 (insertBit (vtxBit (uF m)) k.succ true) *
            z1Val r e 0 (insertBit (vtxBit (wF m)) k.succ true) *
            (eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) k.succ true)) (baseF m)) ^ (n - 2))) := by
    intro k hk e
    have h := eval_adj_remainder_eq hP hc h0 hg (by omega) hIH hk hSZ hdecomp e
    rwa [eval_remZ2, eval_remZ2] at h
  -- Witness 1: `(0, 1)`, `{0: 1, 9: 1}` kills `c`!
  have hc0 : c = 0 := by
    let e : Fin 26 → K := sparse2 0 9 (1) (1)
    have hL1_0 : L1 r e 0 = 0 := by
      rw [L1_sparse2 r (by decide : (0 : Fin 26) ≠ 9)]
      simp only [show vtx5 (initBit 0) 0 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 0) ((0 : Fin 5).succAbove q)) = 0 by decide, show vtx5 (initBit 9) 0 = true by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_0, hr0, hr2]
      ring
    have hL1_1 : L1 r e 1 = -(r 1 * r 3) := by
      rw [L1_sparse2 r (by decide : (0 : Fin 26) ≠ 9)]
      simp only [show vtx5 (initBit 0) 1 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 0) ((1 : Fin 5).succAbove q)) = 0 by decide, show vtx5 (initBit 9) 1 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 9) ((1 : Fin 5).succAbove q)) = 5 by decide, ↓reduceIte, segreGrad_0, segreGrad_5, hr0, hr2]
      ring
    have hL1_2 : L1 r e 2 = -(r 1 * r 3) := by
      rw [L1_sparse2 r (by decide : (0 : Fin 26) ≠ 9)]
      simp only [show vtx5 (initBit 0) 2 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 0) ((2 : Fin 5).succAbove q)) = 0 by decide, show vtx5 (initBit 9) 2 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 9) ((2 : Fin 5).succAbove q)) = 5 by decide, ↓reduceIte, segreGrad_0, segreGrad_5, hr0, hr2]
      ring
    have hL1_3 : L1 r e 3 = 0 := by
      rw [L1_sparse2 r (by decide : (0 : Fin 26) ≠ 9)]
      simp only [show vtx5 (initBit 0) 3 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 0) ((3 : Fin 5).succAbove q)) = 0 by decide, show vtx5 (initBit 9) 3 = true by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_0, hr0, hr2]
      ring
    have hL1_4 : L1 r e 4 = 0 := by
      rw [L1_sparse2 r (by decide : (0 : Fin 26) ≠ 9)]
      simp only [show vtx5 (initBit 0) 4 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 0) ((4 : Fin 5).succAbove q)) = 0 by decide, show vtx5 (initBit 9) 4 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 9) ((4 : Fin 5).succAbove q)) = 9 by decide, ↓reduceIte, segreGrad_0, segreGrad_9, hr0, hr2]
      ring
    have hz_1_0 : z1Val r e 0 (insertBit 1 0 true) = 0 := by
      rw [z1Val_at_some r e 1 0 3 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_3_0 : z1Val r e 0 (insertBit 3 0 true) = 0 := by
      rw [z1Val_at_some r e 3 0 7 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_9_0 : z1Val r e 0 (insertBit 9 0 true) = 0 := by
      rw [z1Val_at_some r e 9 0 18 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_11_0 : z1Val r e 0 (insertBit 11 0 true) = L1 r e 3 := z1Val_at_w4 r e 11 0 3 (by decide)
    have hz_4_0 : z1Val r e 0 (insertBit 4 0 true) = 1 := by
      rw [z1Val_at_some r e 4 0 9 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_6_0 : z1Val r e 0 (insertBit 6 0 true) = 0 := by
      rw [z1Val_at_some r e 6 0 13 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_12_0 : z1Val r e 0 (insertBit 12 0 true) = 0 := by
      rw [z1Val_at_some r e 12 0 23 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_14_0 : z1Val r e 0 (insertBit 14 0 true) = L1 r e 1 := z1Val_at_w4 r e 14 0 1 (by decide)
    have hz_5_0 : z1Val r e 0 (insertBit 5 0 true) = 0 := by
      rw [z1Val_at_some r e 5 0 11 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_7_0 : z1Val r e 0 (insertBit 7 0 true) = L1 r e 4 := z1Val_at_w4 r e 7 0 4 (by decide)
    have hz_13_0 : z1Val r e 0 (insertBit 13 0 true) = L1 r e 2 := z1Val_at_w4 r e 13 0 2 (by decide)
    have hz_1_1 : z1Val r e 0 (insertBit 1 1 true) = 0 := by
      rw [z1Val_at_some r e 1 1 3 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_3_1 : z1Val r e 0 (insertBit 3 1 true) = 0 := by
      rw [z1Val_at_some r e 3 1 7 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_9_1 : z1Val r e 0 (insertBit 9 1 true) = 0 := by
      rw [z1Val_at_some r e 9 1 18 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_11_1 : z1Val r e 0 (insertBit 11 1 true) = L1 r e 3 := z1Val_at_w4 r e 11 1 3 (by decide)
    have hz_4_1 : z1Val r e 0 (insertBit 4 1 true) = 0 := by
      rw [z1Val_at_some r e 4 1 10 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_6_1 : z1Val r e 0 (insertBit 6 1 true) = 0 := by
      rw [z1Val_at_some r e 6 1 14 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_12_1 : z1Val r e 0 (insertBit 12 1 true) = 0 := by
      rw [z1Val_at_some r e 12 1 24 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_14_1 : z1Val r e 0 (insertBit 14 1 true) = L1 r e 0 := z1Val_at_w4 r e 14 1 0 (by decide)
    have hz_5_1 : z1Val r e 0 (insertBit 5 1 true) = 0 := by
      rw [z1Val_at_some r e 5 1 11 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_7_1 : z1Val r e 0 (insertBit 7 1 true) = L1 r e 4 := z1Val_at_w4 r e 7 1 4 (by decide)
    have hz_13_1 : z1Val r e 0 (insertBit 13 1 true) = L1 r e 2 := z1Val_at_w4 r e 13 1 2 (by decide)
    have h := heval 0 (by decide) e
    simp only [Fin.sum_univ_four, uF, wF, baseF, scF, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      eval_X, eval_L_SZ_of_SZ hZ ({5, 7, 13} : Finset (Fin 16)) (by decide) (by decide)] at h
    repeat rw [Finset.sum_insert (by decide)] at h
    repeat rw [Finset.sum_singleton] at h
    simp only [vtxBit_vtx, show (0 : Fin 4).castSucc = 0 by decide, show (0 : Fin 4).succ = 1 by decide,
      hz_1_0, hz_3_0, hz_9_0, hz_11_0, hz_4_0, hz_6_0, hz_12_0, hz_14_0, hz_5_0, hz_7_0, hz_13_0, hz_1_1, hz_3_1, hz_9_1, hz_11_1, hz_4_1, hz_6_1, hz_12_1, hz_14_1, hz_5_1, hz_7_1, hz_13_1, hL1_0, hL1_1, hL1_2, hL1_3, hL1_4, segreGrad_5, segreGrad_7, segreGrad_13] at h
    simp only [zero_pow (by omega : n - 1 ≠ 0), mul_zero, zero_mul, add_zero, zero_add, mul_one] at h
    replace h := sub_eq_zero.mpr h
    ring_nf at h
    field_simp [hr1, hr3] at h
    simp [hr1, hr3] at h
    exact h
  -- Witness 2: `(0, 1)`, `{5: 1, 10: 1}` (with `c = 0`) kills `b`!
  have hb0 : b = 0 := by
    let e : Fin 26 → K := sparse2 5 10 (1) (1)
    have hL1_0 : L1 r e 0 = -(r 1 * r 3) := by
      rw [L1_sparse2 r (by decide : (5 : Fin 26) ≠ 10)]
      simp only [show vtx5 (initBit 5) 0 = true by decide, show vtx5 (initBit 10) 0 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 10) ((0 : Fin 5).succAbove q)) = 5 by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_5]
      ring
    have hL1_1 : L1 r e 1 = 0 := by
      rw [L1_sparse2 r (by decide : (5 : Fin 26) ≠ 10)]
      simp only [show vtx5 (initBit 5) 1 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 5) ((1 : Fin 5).succAbove q)) = 3 by decide, show vtx5 (initBit 10) 1 = true by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_3, hr2]
      ring
    have hL1_2 : L1 r e 2 = 0 := by
      rw [L1_sparse2 r (by decide : (5 : Fin 26) ≠ 10)]
      simp only [show vtx5 (initBit 5) 2 = true by decide, show vtx5 (initBit 10) 2 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 10) ((2 : Fin 5).succAbove q)) = 6 by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_6, hr0]
      ring
    have hL1_3 : L1 r e 3 = -(r 1 * r 3) := by
      rw [L1_sparse2 r (by decide : (5 : Fin 26) ≠ 10)]
      simp only [show vtx5 (initBit 5) 3 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 5) ((3 : Fin 5).succAbove q)) = 5 by decide, show vtx5 (initBit 10) 3 = true by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_5]
      ring
    have hL1_4 : L1 r e 4 = -(r 1 * r 3) := by
      rw [L1_sparse2 r (by decide : (5 : Fin 26) ≠ 10)]
      simp only [show vtx5 (initBit 5) 4 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 5) ((4 : Fin 5).succAbove q)) = 5 by decide, show vtx5 (initBit 10) 4 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 10) ((4 : Fin 5).succAbove q)) = 10 by decide, ↓reduceIte, segreGrad_5, segreGrad_10, hr0, hr2]
      ring
    have hz_1_0 : z1Val r e 0 (insertBit 1 0 true) = 0 := by
      rw [z1Val_at_some r e 1 0 3 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_3_0 : z1Val r e 0 (insertBit 3 0 true) = 0 := by
      rw [z1Val_at_some r e 3 0 7 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_9_0 : z1Val r e 0 (insertBit 9 0 true) = 0 := by
      rw [z1Val_at_some r e 9 0 18 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_11_0 : z1Val r e 0 (insertBit 11 0 true) = L1 r e 3 := z1Val_at_w4 r e 11 0 3 (by decide)
    have hz_4_0 : z1Val r e 0 (insertBit 4 0 true) = 0 := by
      rw [z1Val_at_some r e 4 0 9 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_6_0 : z1Val r e 0 (insertBit 6 0 true) = 0 := by
      rw [z1Val_at_some r e 6 0 13 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_12_0 : z1Val r e 0 (insertBit 12 0 true) = 0 := by
      rw [z1Val_at_some r e 12 0 23 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_14_0 : z1Val r e 0 (insertBit 14 0 true) = L1 r e 1 := z1Val_at_w4 r e 14 0 1 (by decide)
    have hz_5_0 : z1Val r e 0 (insertBit 5 0 true) = 0 := by
      rw [z1Val_at_some r e 5 0 11 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_7_0 : z1Val r e 0 (insertBit 7 0 true) = L1 r e 4 := z1Val_at_w4 r e 7 0 4 (by decide)
    have hz_13_0 : z1Val r e 0 (insertBit 13 0 true) = L1 r e 2 := z1Val_at_w4 r e 13 0 2 (by decide)
    have hz_1_1 : z1Val r e 0 (insertBit 1 1 true) = 0 := by
      rw [z1Val_at_some r e 1 1 3 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_3_1 : z1Val r e 0 (insertBit 3 1 true) = 0 := by
      rw [z1Val_at_some r e 3 1 7 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_9_1 : z1Val r e 0 (insertBit 9 1 true) = 0 := by
      rw [z1Val_at_some r e 9 1 18 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_11_1 : z1Val r e 0 (insertBit 11 1 true) = L1 r e 3 := z1Val_at_w4 r e 11 1 3 (by decide)
    have hz_4_1 : z1Val r e 0 (insertBit 4 1 true) = 1 := by
      rw [z1Val_at_some r e 4 1 10 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_6_1 : z1Val r e 0 (insertBit 6 1 true) = 0 := by
      rw [z1Val_at_some r e 6 1 14 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_12_1 : z1Val r e 0 (insertBit 12 1 true) = 0 := by
      rw [z1Val_at_some r e 12 1 24 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_14_1 : z1Val r e 0 (insertBit 14 1 true) = L1 r e 0 := z1Val_at_w4 r e 14 1 0 (by decide)
    have hz_5_1 : z1Val r e 0 (insertBit 5 1 true) = 0 := by
      rw [z1Val_at_some r e 5 1 11 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_7_1 : z1Val r e 0 (insertBit 7 1 true) = L1 r e 4 := z1Val_at_w4 r e 7 1 4 (by decide)
    have hz_13_1 : z1Val r e 0 (insertBit 13 1 true) = L1 r e 2 := z1Val_at_w4 r e 13 1 2 (by decide)
    have h := heval 0 (by decide) e
    simp only [Fin.sum_univ_four, uF, wF, baseF, scF, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      eval_X, eval_L_SZ_of_SZ hZ ({5, 7, 13} : Finset (Fin 16)) (by decide) (by decide)] at h
    repeat rw [Finset.sum_insert (by decide)] at h
    repeat rw [Finset.sum_singleton] at h
    simp only [vtxBit_vtx, show (0 : Fin 4).castSucc = 0 by decide, show (0 : Fin 4).succ = 1 by decide,
      hz_1_0, hz_3_0, hz_9_0, hz_11_0, hz_4_0, hz_6_0, hz_12_0, hz_14_0, hz_5_0, hz_7_0, hz_13_0, hz_1_1, hz_3_1, hz_9_1, hz_11_1, hz_4_1, hz_6_1, hz_12_1, hz_14_1, hz_5_1, hz_7_1, hz_13_1, hL1_0, hL1_1, hL1_2, hL1_3, hL1_4, segreGrad_5, segreGrad_7, segreGrad_13, hc0] at h
    simp only [zero_pow (by omega : n - 1 ≠ 0), mul_zero, zero_mul, add_zero, zero_add, mul_one] at h
    replace h := sub_eq_zero.mpr h
    ring_nf at h
    field_simp [hr1, hr3] at h
    simp [hr1, hr3] at h
    exact h
  -- Witness 3: `(2, 3)`, `{0: 1, 5: 1}` (with `b = c = 0`) kills `a`!
  have ha0 : a = 0 := by
    let e : Fin 26 → K := sparse2 0 5 (1) (1)
    have hL1_0 : L1 r e 0 = 0 := by
      rw [L1_sparse2 r (by decide : (0 : Fin 26) ≠ 5)]
      simp only [show vtx5 (initBit 0) 0 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 0) ((0 : Fin 5).succAbove q)) = 0 by decide, show vtx5 (initBit 5) 0 = true by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_0, hr0, hr2]
      ring
    have hL1_1 : L1 r e 1 = 0 := by
      rw [L1_sparse2 r (by decide : (0 : Fin 26) ≠ 5)]
      simp only [show vtx5 (initBit 0) 1 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 0) ((1 : Fin 5).succAbove q)) = 0 by decide, show vtx5 (initBit 5) 1 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 5) ((1 : Fin 5).succAbove q)) = 3 by decide, ↓reduceIte, segreGrad_0, segreGrad_3, hr0, hr2]
      ring
    have hL1_2 : L1 r e 2 = 0 := by
      rw [L1_sparse2 r (by decide : (0 : Fin 26) ≠ 5)]
      simp only [show vtx5 (initBit 0) 2 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 0) ((2 : Fin 5).succAbove q)) = 0 by decide, show vtx5 (initBit 5) 2 = true by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_0, hr0, hr2]
      ring
    have hL1_3 : L1 r e 3 = -(r 1 * r 3) := by
      rw [L1_sparse2 r (by decide : (0 : Fin 26) ≠ 5)]
      simp only [show vtx5 (initBit 0) 3 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 0) ((3 : Fin 5).succAbove q)) = 0 by decide, show vtx5 (initBit 5) 3 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 5) ((3 : Fin 5).succAbove q)) = 5 by decide, ↓reduceIte, segreGrad_0, segreGrad_5, hr0, hr2]
      ring
    have hL1_4 : L1 r e 4 = -(r 1 * r 3) := by
      rw [L1_sparse2 r (by decide : (0 : Fin 26) ≠ 5)]
      simp only [show vtx5 (initBit 0) 4 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 0) ((4 : Fin 5).succAbove q)) = 0 by decide, show vtx5 (initBit 5) 4 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 5) ((4 : Fin 5).succAbove q)) = 5 by decide, ↓reduceIte, segreGrad_0, segreGrad_5, hr0, hr2]
      ring
    have hz_1_2 : z1Val r e 0 (insertBit 1 2 true) = 1 := by
      rw [z1Val_at_some r e 1 2 5 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_3_2 : z1Val r e 0 (insertBit 3 2 true) = 0 := by
      rw [z1Val_at_some r e 3 2 7 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_9_2 : z1Val r e 0 (insertBit 9 2 true) = 0 := by
      rw [z1Val_at_some r e 9 2 20 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_11_2 : z1Val r e 0 (insertBit 11 2 true) = L1 r e 3 := z1Val_at_w4 r e 11 2 3 (by decide)
    have hz_4_2 : z1Val r e 0 (insertBit 4 2 true) = 0 := by
      rw [z1Val_at_some r e 4 2 12 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_6_2 : z1Val r e 0 (insertBit 6 2 true) = 0 := by
      rw [z1Val_at_some r e 6 2 14 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_12_2 : z1Val r e 0 (insertBit 12 2 true) = 0 := by
      rw [z1Val_at_some r e 12 2 25 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_14_2 : z1Val r e 0 (insertBit 14 2 true) = L1 r e 0 := z1Val_at_w4 r e 14 2 0 (by decide)
    have hz_5_2 : z1Val r e 0 (insertBit 5 2 true) = 0 := by
      rw [z1Val_at_some r e 5 2 13 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_7_2 : z1Val r e 0 (insertBit 7 2 true) = L1 r e 4 := z1Val_at_w4 r e 7 2 4 (by decide)
    have hz_13_2 : z1Val r e 0 (insertBit 13 2 true) = L1 r e 1 := z1Val_at_w4 r e 13 2 1 (by decide)
    have hz_1_3 : z1Val r e 0 (insertBit 1 3 true) = 0 := by
      rw [z1Val_at_some r e 1 3 9 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_3_3 : z1Val r e 0 (insertBit 3 3 true) = 0 := by
      rw [z1Val_at_some r e 3 3 11 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_9_3 : z1Val r e 0 (insertBit 9 3 true) = 0 := by
      rw [z1Val_at_some r e 9 3 23 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_11_3 : z1Val r e 0 (insertBit 11 3 true) = L1 r e 2 := z1Val_at_w4 r e 11 3 2 (by decide)
    have hz_4_3 : z1Val r e 0 (insertBit 4 3 true) = 0 := by
      rw [z1Val_at_some r e 4 3 12 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_6_3 : z1Val r e 0 (insertBit 6 3 true) = 0 := by
      rw [z1Val_at_some r e 6 3 14 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_12_3 : z1Val r e 0 (insertBit 12 3 true) = 0 := by
      rw [z1Val_at_some r e 12 3 25 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_14_3 : z1Val r e 0 (insertBit 14 3 true) = L1 r e 0 := z1Val_at_w4 r e 14 3 0 (by decide)
    have hz_5_3 : z1Val r e 0 (insertBit 5 3 true) = 0 := by
      rw [z1Val_at_some r e 5 3 13 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_7_3 : z1Val r e 0 (insertBit 7 3 true) = L1 r e 4 := z1Val_at_w4 r e 7 3 4 (by decide)
    have hz_13_3 : z1Val r e 0 (insertBit 13 3 true) = L1 r e 1 := z1Val_at_w4 r e 13 3 1 (by decide)
    have h := heval 2 (by decide) e
    simp only [Fin.sum_univ_four, uF, wF, baseF, scF, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      eval_X, eval_L_SZ_of_SZ hZ ({5, 7, 13} : Finset (Fin 16)) (by decide) (by decide)] at h
    repeat rw [Finset.sum_insert (by decide)] at h
    repeat rw [Finset.sum_singleton] at h
    simp only [vtxBit_vtx, show (2 : Fin 4).castSucc = 2 by decide, show (2 : Fin 4).succ = 3 by decide,
      hz_1_2, hz_3_2, hz_9_2, hz_11_2, hz_4_2, hz_6_2, hz_12_2, hz_14_2, hz_5_2, hz_7_2, hz_13_2, hz_1_3, hz_3_3, hz_9_3, hz_11_3, hz_4_3, hz_6_3, hz_12_3, hz_14_3, hz_5_3, hz_7_3, hz_13_3, hL1_0, hL1_1, hL1_2, hL1_3, hL1_4, segreGrad_5, segreGrad_7, segreGrad_13, hb0, hc0] at h
    simp only [zero_pow (by omega : n - 1 ≠ 0), mul_zero, zero_mul, add_zero, zero_add, mul_one] at h
    replace h := sub_eq_zero.mpr h
    ring_nf at h
    field_simp [hr1, hr3] at h
    simp [hr1, hr3] at h
    exact h
  rw [ha0, hb0, hc0] at hdecomp
  have hrem0 : remZ2 (0 : K) 0 0 n uF wF baseF scF = 0 := by unfold remZ2; simp
  rw [hrem0, add_zero] at hdecomp
  intro v hv; rw [hdecomp]; exact hSZ v hv

end OrbitZ02

/-! ## Orbit 5: `Z = {0, 3}` (`r 0 = r 3 = 0`, `r 1, r 2 ≠ 0`) -/

section OrbitZ03

variable {K : Type*} [Field K]

abbrev Z03 : Finset (Fin 4) := {0, 3}

set_option maxHeartbeats 1200000 in
theorem orbit_Z03_step [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0) {r : Fin 4 → K}
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    (hr0 : r 0 = 0) (hr1 : r 1 ≠ 0) (hr2 : r 2 ≠ 0) (hr3 : r 3 = 0)
    {n : ℕ} (hn2 : 2 ≤ n)
    (hIH : ∀ m, 1 ≤ m → m < n → ∀ v, ¬inSZ Z03 v → (phiPart P m).degreeOf v = 0) :
    ∀ v, ¬inSZ Z03 v → (phiPart P n).degreeOf v = 0 := by
  have hZ : ∀ k ∈ Z03, r k = 0 := fun k hk ↦ by
    rcases Finset.mem_insert.mp hk with rfl | h1
    · exact hr0
    · rw [Finset.mem_singleton.mp h1]; exact hr3
  set Phi := phiPart P n
  have hPhi_top : Phi.degreeOf top4V = 0 := degreeOf_top4V_phiPart (hP top4V) n
  have hPhi_ma : ∀ v, ¬inSZ Z03 v → Phi.degreeOf v ≤ 1 := fun v hv ↦
    degreeOf_phiPart_le_one_of_lt hP (fun m hm ↦ by
      rcases Nat.eq_zero_or_pos m with rfl | hm1
      · rw [phiPart_zero, degreeOf_zero]
      · exact hIH m hm1 hm v hv)
  -- Step 1: Kill `∂_0 = 0` via C4 (`p = 1, 2`, `idx = 0`) + Bloc (`k = 0`, `idx = 1`)!
  have hd0 : pderiv (vtx 0) Phi = 0 := by
    have hc4_1 := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 1) hr1 (idx := 0) (by decide) (by decide) (by decide)
    have hc4_2 := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 2) hr2 (idx := 0) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 0) ((1 : Fin 4).castSucc.succAbove q)) = vtx 0 by decide] at hc4_1
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 0) ((2 : Fin 4).castSucc.succAbove q)) = vtx 0 by decide] at hc4_2
    have hbl := ruleBloc_left hP hc h0 hg hZ (by omega) hIH (k := 0) (by decide) (idx := 1) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 1) ((0 : Fin 4).castSucc.succAbove q)) = vtx 0 by decide] at hbl
    refine eq_zero_of_eval₂_up1Poly_eq_zero_of_vars_subset (S := {vtx 1, vtx 8, vtx 9}) ?_ ?_ hbl
    · intro u hu
      by_cases h1 : u 1 = true
      · exact hc4_1 u h1
      · by_cases h2 : u 2 = true
        · exact hc4_2 u h2
        · have : ∀ b : Fin 16, vtx b 1 = false → vtx b 2 = false → b = 0 ∨ b = 1 ∨ b = 8 ∨ b = 9 := by decide
          rcases this (vtxBit u) (by rw [vtx_vtxBit]; exact Bool.eq_false_iff.mpr h1)
            (by rw [vtx_vtxBit]; exact Bool.eq_false_iff.mpr h2) with hb | hb | hb | hb
          · rw [← vtx_vtxBit u, hb]; exact degreeOf_pderiv_self_zero (hPhi_ma (vtx 0) (by decide))
          · exact absurd (by rw [← vtx_vtxBit u, hb]; simp) hu
          · exact absurd (by rw [← vtx_vtxBit u, hb]; simp) hu
          · exact absurd (by rw [← vtx_vtxBit u, hb]; simp) hu
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact ⟨3, by decide⟩
      · exact ⟨16, by decide⟩
      · exact ⟨18, by decide⟩
  -- Step 2: Propagate `∂_0 = 0` to `∂_2 = ∂_4 = ∂_6 = 0`!
  have hd2 : pderiv (vtx 2) Phi = 0 := by
    have hpb := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 1) hr1 (idx := 4) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 4) ((1 : Fin 4).castSucc.succAbove q)) = vtx 2 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 4) ((1 : Fin 4).succ.succAbove q)) = vtx 0 by decide,
        hd0, eval₂_zero, mul_zero] at hpb; exact hpb
  have hd4 : pderiv (vtx 4) Phi = 0 := by
    have hpb := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 2) hr2 (idx := 8) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 8) ((2 : Fin 4).castSucc.succAbove q)) = vtx 4 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 8) ((2 : Fin 4).succ.succAbove q)) = vtx 0 by decide,
        hd0, eval₂_zero, mul_zero] at hpb; exact hpb
  have hd6 : pderiv (vtx 6) Phi = 0 := by
    have hpb := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 1) hr1 (idx := 12) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 12) ((1 : Fin 4).castSucc.succAbove q)) = vtx 6 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 12) ((1 : Fin 4).succ.succAbove q)) = vtx 4 by decide,
        hd4, eval₂_zero, mul_zero] at hpb; exact hpb
  -- Step 3: C4 on `vtx 1` (`idx=1`) and `vtx 8` (`idx=15`, `w=16`) gives 3 scalars `a, b, c`!
  have hd1_indep : ∀ u, u ≠ vtx 9 → u ≠ vtx 8 → (pderiv (vtx 1) Phi).degreeOf u = 0 := by
    have hc4_1 := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 1) hr1 (idx := 1) (by decide) (by decide) (by decide)
    have hc4_2 := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 2) hr2 (idx := 1) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 1) ((1 : Fin 4).castSucc.succAbove q)) = vtx 1 by decide] at hc4_1
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 1) ((2 : Fin 4).castSucc.succAbove q)) = vtx 1 by decide] at hc4_2
    intro u hu9 hu8
    by_cases h1 : u 1 = true
    · exact hc4_1 u h1
    · by_cases h2 : u 2 = true
      · exact hc4_2 u h2
      · have : ∀ b : Fin 16, vtx b 1 = false → vtx b 2 = false → b = 0 ∨ b = 1 ∨ b = 8 ∨ b = 9 := by decide
        rcases this (vtxBit u) (by rw [vtx_vtxBit]; exact Bool.eq_false_iff.mpr h1)
          (by rw [vtx_vtxBit]; exact Bool.eq_false_iff.mpr h2) with hb | hb | hb | hb
        · rw [← vtx_vtxBit u, hb]; apply degreeOf_eq_zero_of_pderiv_eq_zero; rw [pderiv_comm_vtx, hd0, map_zero]
        · rw [← vtx_vtxBit u, hb]; exact degreeOf_pderiv_self_zero (hPhi_ma (vtx 1) (by decide))
        · exact absurd (by rw [← vtx_vtxBit u, hb]) hu8
        · exact absurd (by rw [← vtx_vtxBit u, hb]) hu9
  have hd8_indep : ∀ u, u ≠ vtx 9 → u ≠ vtx 1 → (pderiv (vtx 8) Phi).degreeOf u = 0 := by
    have hc4_1 := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 1) hr1 (idx := 15) (by decide) (by decide) (by decide)
    have hc4_2 := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 2) hr2 (idx := 15) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 15) ((1 : Fin 4).castSucc.succAbove q)) = vtx 8 by decide] at hc4_1
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 15) ((2 : Fin 4).castSucc.succAbove q)) = vtx 8 by decide] at hc4_2
    intro u hu9 hu1
    by_cases h1 : u 1 = true
    · exact hc4_1 u h1
    · by_cases h2 : u 2 = true
      · exact hc4_2 u h2
      · have : ∀ b : Fin 16, vtx b 1 = false → vtx b 2 = false → b = 0 ∨ b = 1 ∨ b = 8 ∨ b = 9 := by decide
        rcases this (vtxBit u) (by rw [vtx_vtxBit]; exact Bool.eq_false_iff.mpr h1)
          (by rw [vtx_vtxBit]; exact Bool.eq_false_iff.mpr h2) with hb | hb | hb | hb
        · rw [← vtx_vtxBit u, hb]; apply degreeOf_eq_zero_of_pderiv_eq_zero; rw [pderiv_comm_vtx, hd0, map_zero]
        · exact absurd (by rw [← vtx_vtxBit u, hb]) hu1
        · rw [← vtx_vtxBit u, hb]; exact degreeOf_pderiv_self_zero (hPhi_ma (vtx 8) (by decide))
        · exact absurd (by rw [← vtx_vtxBit u, hb]) hu9
  obtain ⟨a, b, hd1⟩ := eq_two_var_affine_of_hom (by omega)
    (isHomogeneous_pderiv_of_ge_one (by omega) (isHomogeneous_phiPart P n) (vtx 1))
    (by decide) ((degreeOf_pderiv_le _ _ _).trans (hPhi_ma (vtx 8) (by decide))) hd1_indep
  obtain ⟨c, b', hd8'⟩ := eq_two_var_affine_of_hom (by omega)
    (isHomogeneous_pderiv_of_ge_one (by omega) (isHomogeneous_phiPart P n) (vtx 8))
    (by decide) ((degreeOf_pderiv_le _ _ _).trans (hPhi_ma (vtx 1) (by decide))) hd8_indep
  rw [show n - 1 - 1 = n - 2 by omega] at hd1 hd8'
  have hbb' : b' = b := eq_mixed_coeff_of_two_var (by decide) (by decide) (by decide) hn2 hd1 hd8'
  rw [hbb'] at hd8'; have hd8 := hd8'
  -- Step 4: 6 pullback steps `(1->3 C1 p1 idx 5), (8->10 C1 p1 idx 19), (1->5 C2 p2 idx 5), (8->12 C1 p2 idx 22), (3->7 C2 p2 idx 7), (12->14 C1 p1 idx 25)`!
  have hd3 : pderiv (vtx 3) Phi = C (a * (r 1)⁻¹) * X (vtx 11) ^ (n - 1) + C (b * (r 1)⁻¹) * X (vtx 10) * X (vtx 11) ^ (n - 2) := by
    have hpb := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 1) hr1 (idx := 5) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 5) ((1 : Fin 4).castSucc.succAbove q)) = vtx 3 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 5) ((1 : Fin 4).succ.succAbove q)) = vtx 1 by decide,
        hd1, eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, eval₂_pow, eval₂_pow, eval₂_X, eval₂_X,
        pbMapC1_of_some r 1 9 11 20 (by decide) (by decide) (by decide),
        pbMapC1_of_some r 1 8 10 19 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, mul_add]; congr 1 <;> (simp only [← mul_assoc, ← map_mul]; congr 2; ring)
  have hd10 : pderiv (vtx 10) Phi = C (c * (r 1)⁻¹) * X (vtx 11) ^ (n - 1) + C (b * (r 1)⁻¹) * X (vtx 3) * X (vtx 11) ^ (n - 2) := by
    have hpb := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 1) hr1 (idx := 19) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 19) ((1 : Fin 4).castSucc.succAbove q)) = vtx 10 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 19) ((1 : Fin 4).succ.succAbove q)) = vtx 8 by decide,
        hd8, eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, eval₂_pow, eval₂_pow, eval₂_X, eval₂_X,
        pbMapC1_of_some r 1 9 11 20 (by decide) (by decide) (by decide),
        pbMapC1_of_some r 1 1 3 5 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, mul_add]; congr 1 <;> (simp only [← mul_assoc, ← map_mul]; congr 2; ring)
  have hd5 : pderiv (vtx 5) Phi = C (a * (r 2)⁻¹) * X (vtx 13) ^ (n - 1) + C (b * (r 2)⁻¹) * X (vtx 12) * X (vtx 13) ^ (n - 2) := by
    have hpb := pullback_C2 hP hc h0 hg hZ hn2 hIH (p := 2) hr2 (idx := 5) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 5) ((2 : Fin 4).succ.succAbove q)) = vtx 5 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 5) ((2 : Fin 4).castSucc.succAbove q)) = vtx 1 by decide,
        hd1, eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, eval₂_pow, eval₂_pow, eval₂_X, eval₂_X,
        pbMapC2_of_some r 2 9 13 20 (by decide) (by decide) (by decide),
        pbMapC2_of_some r 2 8 12 19 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, mul_add]; congr 1 <;> (simp only [← mul_assoc, ← map_mul]; congr 2; ring)
  have hd12 : pderiv (vtx 12) Phi = C (c * (r 2)⁻¹) * X (vtx 13) ^ (n - 1) + C (b * (r 2)⁻¹) * X (vtx 5) * X (vtx 13) ^ (n - 2) := by
    have hpb := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 2) hr2 (idx := 22) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 22) ((2 : Fin 4).castSucc.succAbove q)) = vtx 12 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 22) ((2 : Fin 4).succ.succAbove q)) = vtx 8 by decide,
        hd8, eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, eval₂_pow, eval₂_pow, eval₂_X, eval₂_X,
        pbMapC1_of_some r 2 9 13 23 (by decide) (by decide) (by decide),
        pbMapC1_of_some r 2 1 5 9 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, mul_add]; congr 1 <;> (simp only [← mul_assoc, ← map_mul]; congr 2; ring)
  have hd7 : pderiv (vtx 7) Phi = C (a * ((r 1)⁻¹ * (r 2)⁻¹)) * L_SZ r ^ (n - 1) + C (b * ((r 1)⁻¹ * (r 2)⁻¹)) * X (vtx 14) * L_SZ r ^ (n - 2) := by
    have hpb := pullback_C2 hP hc h0 hg hZ hn2 hIH (p := 2) hr2 (idx := 7) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 7) ((2 : Fin 4).succ.succAbove q)) = vtx 7 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 7) ((2 : Fin 4).castSucc.succAbove q)) = vtx 3 by decide,
        hd3, eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, eval₂_pow, eval₂_pow, eval₂_X, eval₂_X,
        show vtx 11 = lagW3 2 by decide, pbMapC2_lagW3,
        pbMapC2_of_some r 2 10 14 21 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, mul_add]; congr 1 <;> (simp only [← mul_assoc, ← map_mul]; congr 2; ring)
  have hd14 : pderiv (vtx 14) Phi = C (c * ((r 1)⁻¹ * (r 2)⁻¹)) * L_SZ r ^ (n - 1) + C (b * ((r 1)⁻¹ * (r 2)⁻¹)) * X (vtx 7) * L_SZ r ^ (n - 2) := by
    have hpb := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 1) hr1 (idx := 25) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 25) ((1 : Fin 4).castSucc.succAbove q)) = vtx 14 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 25) ((1 : Fin 4).succ.succAbove q)) = vtx 12 by decide,
        hd12, eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, eval₂_pow, eval₂_pow, eval₂_X, eval₂_X,
        show vtx 13 = lagW3 1 by decide, pbMapC1_lagW3,
        pbMapC1_of_some r 1 5 7 13 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, mul_add]; congr 1 <;> (simp only [← mul_assoc, ← map_mul]; congr 2; ring)
  let uF : Fin 4 → Vertex 4 := ![vtx 1, vtx 3, vtx 5, vtx 7]
  let wF : Fin 4 → Vertex 4 := ![vtx 8, vtx 10, vtx 12, vtx 14]
  let baseF : Fin 4 → MvPolynomial (Vertex 4) K := ![X (vtx 9), X (vtx 11), X (vtx 13), L_SZ r]
  let scF : Fin 4 → K := ![1, (r 1)⁻¹, (r 2)⁻¹, (r 1)⁻¹ * (r 2)⁻¹]
  have hbase_SZ : ∀ m v, ¬inSZ Z03 v → (baseF m).degreeOf v = 0 := by
    intro m v hv
    fin_cases m
    · change (X (vtx 9) : MvPolynomial (Vertex 4) K).degreeOf v = 0
      rw [degreeOf_X, ite_eq_right (fun (h : v = vtx 9) ↦ hv (h.symm ▸ (by decide : inSZ Z03 (vtx 9))))]
    · change (X (vtx 11) : MvPolynomial (Vertex 4) K).degreeOf v = 0
      rw [degreeOf_X, ite_eq_right (fun (h : v = vtx 11) ↦ hv (h.symm ▸ (by decide : inSZ Z03 (vtx 11))))]
    · change (X (vtx 13) : MvPolynomial (Vertex 4) K).degreeOf v = 0
      rw [degreeOf_X, ite_eq_right (fun (h : v = vtx 13) ↦ hv (h.symm ▸ (by decide : inSZ Z03 (vtx 13))))]
    · exact degreeOf_L_SZ_eq_zero_of_not_inSZ hZ hv
  obtain ⟨Phi_SZ, hSZ, hdecomp⟩ := decomp_Z2 (Z := Z03) hPhi_top uF wF
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun v hv hnu hnw ↦ by
      have : ∀ b : Fin 16, ¬inSZ Z03 (vtx b) →
          (∀ m, vtx b ≠ uF m) → (∀ m, vtx b ≠ wF m) → b = 0 ∨ b = 2 ∨ b = 4 ∨ b = 6 ∨ b = 15 := by decide
      rcases this (vtxBit v) (by rwa [vtx_vtxBit]) (fun m ↦ by rw [vtx_vtxBit]; exact hnu m)
        (fun m ↦ by rw [vtx_vtxBit]; exact hnw m) with hb | hb | hb | hb | hb
      · rw [← vtx_vtxBit v, hb]; exact degreeOf_eq_zero_of_pderiv_eq_zero hd0
      · rw [← vtx_vtxBit v, hb]; exact degreeOf_eq_zero_of_pderiv_eq_zero hd2
      · rw [← vtx_vtxBit v, hb]; exact degreeOf_eq_zero_of_pderiv_eq_zero hd4
      · rw [← vtx_vtxBit v, hb]; exact degreeOf_eq_zero_of_pderiv_eq_zero hd6
      · rw [← vtx_vtxBit v, hb, vtx_top]; exact hPhi_top)
    (fun m ↦ C (a * scF m) * baseF m ^ (n - 1) + C (b * scF m) * X (wF m) * baseF m ^ (n - 2))
    (fun m ↦ C (c * scF m) * baseF m ^ (n - 1) + C (b * scF m) * X (uF m) * baseF m ^ (n - 2))
    (fun m ↦ C (b * scF m) * baseF m ^ (n - 2))
    (fun m ↦ by
      fin_cases m
      · change pderiv (vtx 1) Phi = C (a * 1) * X (vtx 9) ^ (n - 1) + C (b * 1) * X (vtx 8) * X (vtx 9) ^ (n - 2)
        simp only [mul_one]; exact hd1
      · change pderiv _ Phi = _; exact hd3
      · change pderiv _ Phi = _; exact hd5
      · change pderiv _ Phi = _; exact hd7)
    (fun m ↦ by
      fin_cases m
      · change pderiv (vtx 8) Phi = C (c * 1) * X (vtx 9) ^ (n - 1) + C (b * 1) * X (vtx 1) * X (vtx 9) ^ (n - 2)
        simp only [mul_one]; exact hd8
      · change pderiv _ Phi = _; exact hd10
      · change pderiv _ Phi = _; exact hd12
      · change pderiv _ Phi = _; exact hd14)
    (fun m ↦ by
      have hpdB : pderiv (wF m) (baseF m) = 0 :=
        pderiv_eq_zero_of_notMem_vars (fun h ↦ (mem_vars_iff_degreeOf_ne_zero.mp h) (hbase_SZ m (wF m) (by fin_cases m <;> decide)))
      rw [map_add, pderiv_C_mul, pderiv_pow, hpdB, mul_assoc (C (b * scF m)), pderiv_C_mul, Derivation.leibniz,
          pderiv_X_self, pderiv_pow, hpdB]; simp only [smul_eq_mul]; ring)
    (fun m v hv hvw ↦ by
      apply Nat.eq_zero_of_le_zero; refine (degreeOf_add_le v _ _).trans (max_le ?_ ?_)
      · refine (degreeOf_mul_le v _ _).trans ?_; rw [degreeOf_C, zero_add]
        exact (degreeOf_pow_le v _ _).trans (by rw [hbase_SZ m v hv, mul_zero])
      · refine (degreeOf_mul_le v _ _).trans ?_
        have h1 : (C (b * scF m) * X (wF m)).degreeOf v = 0 :=
          Nat.eq_zero_of_le_zero ((degreeOf_mul_le v _ _).trans (by rw [degreeOf_C, zero_add, degreeOf_X, ite_eq_right hvw]))
        rw [h1, zero_add]; exact (degreeOf_pow_le v _ _).trans (by rw [hbase_SZ m v hv, mul_zero]))
    (fun m v hv hvu ↦ by
      apply Nat.eq_zero_of_le_zero; refine (degreeOf_add_le v _ _).trans (max_le ?_ ?_)
      · refine (degreeOf_mul_le v _ _).trans ?_; rw [degreeOf_C, zero_add]
        exact (degreeOf_pow_le v _ _).trans (by rw [hbase_SZ m v hv, mul_zero])
      · refine (degreeOf_mul_le v _ _).trans ?_
        have h1 : (C (b * scF m) * X (uF m)).degreeOf v = 0 :=
          Nat.eq_zero_of_le_zero ((degreeOf_mul_le v _ _).trans (by rw [degreeOf_C, zero_add, degreeOf_X, ite_eq_right hvu]))
        rw [h1, zero_add]; exact (degreeOf_pow_le v _ _).trans (by rw [hbase_SZ m v hv, mul_zero]))
    (fun m v hv ↦ by
      apply Nat.eq_zero_of_le_zero; refine (degreeOf_mul_le v _ _).trans ?_; rw [degreeOf_C, zero_add]
      exact (degreeOf_pow_le v _ _).trans (by rw [hbase_SZ m v hv, mul_zero]))
  change Phi = Phi_SZ + remZ2 a b c n uF wF baseF scF at hdecomp
  have heval : ∀ (k : Fin 4), k ∈ Z03 → ∀ (e : Fin 26 → K),
      (∑ m : Fin 4, scF m *
        (a * z1Val r e 0 (insertBit (vtxBit (uF m)) k.castSucc true) *
            (eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) k.castSucc true)) (baseF m)) ^ (n - 1) +
         c * z1Val r e 0 (insertBit (vtxBit (wF m)) k.castSucc true) *
            (eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) k.castSucc true)) (baseF m)) ^ (n - 1) +
         b * z1Val r e 0 (insertBit (vtxBit (uF m)) k.castSucc true) *
            z1Val r e 0 (insertBit (vtxBit (wF m)) k.castSucc true) *
            (eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) k.castSucc true)) (baseF m)) ^ (n - 2))) =
      (∑ m : Fin 4, scF m *
        (a * z1Val r e 0 (insertBit (vtxBit (uF m)) k.succ true) *
            (eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) k.succ true)) (baseF m)) ^ (n - 1) +
         c * z1Val r e 0 (insertBit (vtxBit (wF m)) k.succ true) *
            (eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) k.succ true)) (baseF m)) ^ (n - 1) +
         b * z1Val r e 0 (insertBit (vtxBit (uF m)) k.succ true) *
            z1Val r e 0 (insertBit (vtxBit (wF m)) k.succ true) *
            (eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) k.succ true)) (baseF m)) ^ (n - 2))) := by
    intro k hk e
    have h := eval_adj_remainder_eq hP hc h0 hg (by omega) hIH hk hSZ hdecomp e
    rwa [eval_remZ2, eval_remZ2] at h
  -- Witness 1: `(0, 1)`, `{18 (idx 17): 1, 21 (idx 20): 1, 22 (idx 21): 1}` kills `c`!
  have hc0 : c = 0 := by
    let e : Fin 26 → K := sparse3 17 20 21 (1) (1) (1)
    have hL1_0 : L1 r e 0 = -(r 1 * r 2 + r 2) := by
      rw [L1_sparse3 r (by decide : (17 : Fin 26) ≠ 20) (by decide : (17 : Fin 26) ≠ 21) (by decide : (20 : Fin 26) ≠ 21)]
      simp only [show vtx5 (initBit 17) 0 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 17) ((0 : Fin 5).succAbove q)) = 9 by decide, show vtx5 (initBit 20) 0 = true by decide, show vtx5 (initBit 21) 0 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 21) ((0 : Fin 5).succAbove q)) = 11 by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_9, segreGrad_11]
      ring
    have hL1_1 : L1 r e 1 = -(r 2) := by
      rw [L1_sparse3 r (by decide : (17 : Fin 26) ≠ 20) (by decide : (17 : Fin 26) ≠ 21) (by decide : (20 : Fin 26) ≠ 21)]
      simp only [show vtx5 (initBit 17) 1 = true by decide, show vtx5 (initBit 20) 1 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 20) ((1 : Fin 5).succAbove q)) = 11 by decide, show vtx5 (initBit 21) 1 = true by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_11]
      ring
    have hL1_2 : L1 r e 2 = 0 := by
      rw [L1_sparse3 r (by decide : (17 : Fin 26) ≠ 20) (by decide : (17 : Fin 26) ≠ 21) (by decide : (20 : Fin 26) ≠ 21)]
      simp only [show vtx5 (initBit 17) 2 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 17) ((2 : Fin 5).succAbove q)) = 10 by decide, show vtx5 (initBit 20) 2 = true by decide, show vtx5 (initBit 21) 2 = true by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_10, hr0]
      ring
    have hL1_3 : L1 r e 3 = -(r 1) := by
      rw [L1_sparse3 r (by decide : (17 : Fin 26) ≠ 20) (by decide : (17 : Fin 26) ≠ 21) (by decide : (20 : Fin 26) ≠ 21)]
      simp only [show vtx5 (initBit 17) 3 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 17) ((3 : Fin 5).succAbove q)) = 10 by decide, show vtx5 (initBit 20) 3 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 20) ((3 : Fin 5).succAbove q)) = 13 by decide, show vtx5 (initBit 21) 3 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 21) ((3 : Fin 5).succAbove q)) = 14 by decide, ↓reduceIte, segreGrad_10, segreGrad_13, segreGrad_14, hr0]
      ring
    have hL1_4 : L1 r e 4 = 0 := by
      rw [L1_sparse3 r (by decide : (17 : Fin 26) ≠ 20) (by decide : (17 : Fin 26) ≠ 21) (by decide : (20 : Fin 26) ≠ 21)]
      simp only [show vtx5 (initBit 17) 4 = true by decide, show vtx5 (initBit 20) 4 = true by decide, show vtx5 (initBit 21) 4 = true by decide, Bool.true_eq_false, ↓reduceIte]
      ring
    have hz_1_0 : z1Val r e 0 (insertBit 1 0 true) = 0 := by
      rw [z1Val_at_some r e 1 0 3 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_3_0 : z1Val r e 0 (insertBit 3 0 true) = 0 := by
      rw [z1Val_at_some r e 3 0 7 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_5_0 : z1Val r e 0 (insertBit 5 0 true) = 0 := by
      rw [z1Val_at_some r e 5 0 11 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_7_0 : z1Val r e 0 (insertBit 7 0 true) = L1 r e 4 := z1Val_at_w4 r e 7 0 4 (by decide)
    have hz_8_0 : z1Val r e 0 (insertBit 8 0 true) = 0 := by
      rw [z1Val_at_some r e 8 0 16 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_10_0 : z1Val r e 0 (insertBit 10 0 true) = 1 := by
      rw [z1Val_at_some r e 10 0 20 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_12_0 : z1Val r e 0 (insertBit 12 0 true) = 0 := by
      rw [z1Val_at_some r e 12 0 23 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_14_0 : z1Val r e 0 (insertBit 14 0 true) = L1 r e 1 := z1Val_at_w4 r e 14 0 1 (by decide)
    have hz_9_0 : z1Val r e 0 (insertBit 9 0 true) = 0 := by
      rw [z1Val_at_some r e 9 0 18 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_11_0 : z1Val r e 0 (insertBit 11 0 true) = L1 r e 3 := z1Val_at_w4 r e 11 0 3 (by decide)
    have hz_13_0 : z1Val r e 0 (insertBit 13 0 true) = L1 r e 2 := z1Val_at_w4 r e 13 0 2 (by decide)
    have hz_1_1 : z1Val r e 0 (insertBit 1 1 true) = 0 := by
      rw [z1Val_at_some r e 1 1 3 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_3_1 : z1Val r e 0 (insertBit 3 1 true) = 0 := by
      rw [z1Val_at_some r e 3 1 7 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_5_1 : z1Val r e 0 (insertBit 5 1 true) = 0 := by
      rw [z1Val_at_some r e 5 1 11 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_7_1 : z1Val r e 0 (insertBit 7 1 true) = L1 r e 4 := z1Val_at_w4 r e 7 1 4 (by decide)
    have hz_8_1 : z1Val r e 0 (insertBit 8 1 true) = 1 := by
      rw [z1Val_at_some r e 8 1 17 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_10_1 : z1Val r e 0 (insertBit 10 1 true) = 1 := by
      rw [z1Val_at_some r e 10 1 21 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_12_1 : z1Val r e 0 (insertBit 12 1 true) = 0 := by
      rw [z1Val_at_some r e 12 1 24 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_14_1 : z1Val r e 0 (insertBit 14 1 true) = L1 r e 0 := z1Val_at_w4 r e 14 1 0 (by decide)
    have hz_9_1 : z1Val r e 0 (insertBit 9 1 true) = 0 := by
      rw [z1Val_at_some r e 9 1 18 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_11_1 : z1Val r e 0 (insertBit 11 1 true) = L1 r e 3 := z1Val_at_w4 r e 11 1 3 (by decide)
    have hz_13_1 : z1Val r e 0 (insertBit 13 1 true) = L1 r e 2 := z1Val_at_w4 r e 13 1 2 (by decide)
    have h := heval 0 (by decide) e
    simp only [Fin.sum_univ_four, uF, wF, baseF, scF, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      eval_X, eval_L_SZ_of_SZ hZ ({9, 11, 13} : Finset (Fin 16)) (by decide) (by decide)] at h
    repeat rw [Finset.sum_insert (by decide)] at h
    repeat rw [Finset.sum_singleton] at h
    simp only [vtxBit_vtx, show (0 : Fin 4).castSucc = 0 by decide, show (0 : Fin 4).succ = 1 by decide,
      hz_1_0, hz_3_0, hz_5_0, hz_7_0, hz_8_0, hz_10_0, hz_12_0, hz_14_0, hz_9_0, hz_11_0, hz_13_0, hz_1_1, hz_3_1, hz_5_1, hz_7_1, hz_8_1, hz_10_1, hz_12_1, hz_14_1, hz_9_1, hz_11_1, hz_13_1, hL1_0, hL1_1, hL1_2, hL1_3, hL1_4, segreGrad_9, segreGrad_11, segreGrad_13] at h
    simp only [zero_pow (by omega : n - 1 ≠ 0), mul_zero, zero_mul, add_zero, zero_add, mul_one] at h
    replace h := sub_eq_zero.mpr h
    ring_nf at h
    field_simp [hr1, hr2] at h
    simp [hr1, hr2] at h
    exact h
  -- Witness 2: `(0, 1)`, `{7 (idx 7): 1, 21 (idx 20): 1}` (with `c = 0`) kills `b`!
  have hb0 : b = 0 := by
    let e : Fin 26 → K := sparse2 7 20 (1) (1)
    have hL1_0 : L1 r e 0 = 0 := by
      rw [L1_sparse2 r (by decide : (7 : Fin 26) ≠ 20)]
      simp only [show vtx5 (initBit 7) 0 = true by decide, show vtx5 (initBit 20) 0 = true by decide, Bool.true_eq_false, ↓reduceIte]
      ring
    have hL1_1 : L1 r e 1 = -(r 2) := by
      rw [L1_sparse2 r (by decide : (7 : Fin 26) ≠ 20)]
      simp only [show vtx5 (initBit 7) 1 = true by decide, show vtx5 (initBit 20) 1 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 20) ((1 : Fin 5).succAbove q)) = 11 by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_11]
      ring
    have hL1_2 : L1 r e 2 = 0 := by
      rw [L1_sparse2 r (by decide : (7 : Fin 26) ≠ 20)]
      simp only [show vtx5 (initBit 7) 2 = true by decide, show vtx5 (initBit 20) 2 = true by decide, Bool.true_eq_false, ↓reduceIte]
      ring
    have hL1_3 : L1 r e 3 = -(r 1) := by
      rw [L1_sparse2 r (by decide : (7 : Fin 26) ≠ 20)]
      simp only [show vtx5 (initBit 7) 3 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 7) ((3 : Fin 5).succAbove q)) = 7 by decide, show vtx5 (initBit 20) 3 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 20) ((3 : Fin 5).succAbove q)) = 13 by decide, ↓reduceIte, segreGrad_7, segreGrad_13, hr3]
      ring
    have hL1_4 : L1 r e 4 = 0 := by
      rw [L1_sparse2 r (by decide : (7 : Fin 26) ≠ 20)]
      simp only [show vtx5 (initBit 7) 4 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 7) ((4 : Fin 5).succAbove q)) = 7 by decide, show vtx5 (initBit 20) 4 = true by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_7, hr3]
      ring
    have hz_1_0 : z1Val r e 0 (insertBit 1 0 true) = 0 := by
      rw [z1Val_at_some r e 1 0 3 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_3_0 : z1Val r e 0 (insertBit 3 0 true) = 1 := by
      rw [z1Val_at_some r e 3 0 7 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_5_0 : z1Val r e 0 (insertBit 5 0 true) = 0 := by
      rw [z1Val_at_some r e 5 0 11 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_7_0 : z1Val r e 0 (insertBit 7 0 true) = L1 r e 4 := z1Val_at_w4 r e 7 0 4 (by decide)
    have hz_8_0 : z1Val r e 0 (insertBit 8 0 true) = 0 := by
      rw [z1Val_at_some r e 8 0 16 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_10_0 : z1Val r e 0 (insertBit 10 0 true) = 1 := by
      rw [z1Val_at_some r e 10 0 20 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_12_0 : z1Val r e 0 (insertBit 12 0 true) = 0 := by
      rw [z1Val_at_some r e 12 0 23 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_14_0 : z1Val r e 0 (insertBit 14 0 true) = L1 r e 1 := z1Val_at_w4 r e 14 0 1 (by decide)
    have hz_9_0 : z1Val r e 0 (insertBit 9 0 true) = 0 := by
      rw [z1Val_at_some r e 9 0 18 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_11_0 : z1Val r e 0 (insertBit 11 0 true) = L1 r e 3 := z1Val_at_w4 r e 11 0 3 (by decide)
    have hz_13_0 : z1Val r e 0 (insertBit 13 0 true) = L1 r e 2 := z1Val_at_w4 r e 13 0 2 (by decide)
    have hz_1_1 : z1Val r e 0 (insertBit 1 1 true) = 0 := by
      rw [z1Val_at_some r e 1 1 3 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_3_1 : z1Val r e 0 (insertBit 3 1 true) = 1 := by
      rw [z1Val_at_some r e 3 1 7 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_5_1 : z1Val r e 0 (insertBit 5 1 true) = 0 := by
      rw [z1Val_at_some r e 5 1 11 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_7_1 : z1Val r e 0 (insertBit 7 1 true) = L1 r e 4 := z1Val_at_w4 r e 7 1 4 (by decide)
    have hz_8_1 : z1Val r e 0 (insertBit 8 1 true) = 0 := by
      rw [z1Val_at_some r e 8 1 17 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_10_1 : z1Val r e 0 (insertBit 10 1 true) = 0 := by
      rw [z1Val_at_some r e 10 1 21 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_12_1 : z1Val r e 0 (insertBit 12 1 true) = 0 := by
      rw [z1Val_at_some r e 12 1 24 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_14_1 : z1Val r e 0 (insertBit 14 1 true) = L1 r e 0 := z1Val_at_w4 r e 14 1 0 (by decide)
    have hz_9_1 : z1Val r e 0 (insertBit 9 1 true) = 0 := by
      rw [z1Val_at_some r e 9 1 18 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_11_1 : z1Val r e 0 (insertBit 11 1 true) = L1 r e 3 := z1Val_at_w4 r e 11 1 3 (by decide)
    have hz_13_1 : z1Val r e 0 (insertBit 13 1 true) = L1 r e 2 := z1Val_at_w4 r e 13 1 2 (by decide)
    have h := heval 0 (by decide) e
    simp only [Fin.sum_univ_four, uF, wF, baseF, scF, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      eval_X, eval_L_SZ_of_SZ hZ ({9, 11, 13} : Finset (Fin 16)) (by decide) (by decide)] at h
    repeat rw [Finset.sum_insert (by decide)] at h
    repeat rw [Finset.sum_singleton] at h
    simp only [vtxBit_vtx, show (0 : Fin 4).castSucc = 0 by decide, show (0 : Fin 4).succ = 1 by decide,
      hz_1_0, hz_3_0, hz_5_0, hz_7_0, hz_8_0, hz_10_0, hz_12_0, hz_14_0, hz_9_0, hz_11_0, hz_13_0, hz_1_1, hz_3_1, hz_5_1, hz_7_1, hz_8_1, hz_10_1, hz_12_1, hz_14_1, hz_9_1, hz_11_1, hz_13_1, hL1_0, hL1_1, hL1_2, hL1_3, hL1_4, segreGrad_9, segreGrad_11, segreGrad_13, hc0] at h
    simp only [zero_pow (by omega : n - 1 ≠ 0), mul_zero, zero_mul, add_zero, zero_add, mul_one] at h
    replace h := sub_eq_zero.mpr h
    ring_nf at h
    field_simp [hr1, hr2] at h
    simp [hr1] at h
    exact h
  -- Witness 3: `(3, 4)`, `{9 (idx 9): 1, 11 (idx 11): 1, 19 (idx 18): 1}` (with `b = c = 0`) kills `a`!
  have ha0 : a = 0 := by
    let e : Fin 26 → K := sparse3 9 11 18 (1) (1) (1)
    have hL1_0 : L1 r e 0 = 0 := by
      rw [L1_sparse3 r (by decide : (9 : Fin 26) ≠ 11) (by decide : (9 : Fin 26) ≠ 18) (by decide : (11 : Fin 26) ≠ 18)]
      simp only [show vtx5 (initBit 9) 0 = true by decide, show vtx5 (initBit 11) 0 = true by decide, show vtx5 (initBit 18) 0 = true by decide, Bool.true_eq_false, ↓reduceIte]
      ring
    have hL1_1 : L1 r e 1 = 0 := by
      rw [L1_sparse3 r (by decide : (9 : Fin 26) ≠ 11) (by decide : (9 : Fin 26) ≠ 18) (by decide : (11 : Fin 26) ≠ 18)]
      simp only [show vtx5 (initBit 9) 1 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 9) ((1 : Fin 5).succAbove q)) = 5 by decide, show vtx5 (initBit 11) 1 = true by decide, show vtx5 (initBit 18) 1 = true by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_5, hr3]
      ring
    have hL1_2 : L1 r e 2 = -(r 2) := by
      rw [L1_sparse3 r (by decide : (9 : Fin 26) ≠ 11) (by decide : (9 : Fin 26) ≠ 18) (by decide : (11 : Fin 26) ≠ 18)]
      simp only [show vtx5 (initBit 9) 2 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 9) ((2 : Fin 5).succAbove q)) = 5 by decide, show vtx5 (initBit 11) 2 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 11) ((2 : Fin 5).succAbove q)) = 7 by decide, show vtx5 (initBit 18) 2 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 18) ((2 : Fin 5).succAbove q)) = 11 by decide, ↓reduceIte, segreGrad_5, segreGrad_7, segreGrad_11, hr3]
      ring
    have hL1_3 : L1 r e 3 = -(r 2) := by
      rw [L1_sparse3 r (by decide : (9 : Fin 26) ≠ 11) (by decide : (9 : Fin 26) ≠ 18) (by decide : (11 : Fin 26) ≠ 18)]
      simp only [show vtx5 (initBit 9) 3 = true by decide, show vtx5 (initBit 11) 3 = true by decide, show vtx5 (initBit 18) 3 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 18) ((3 : Fin 5).succAbove q)) = 11 by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_11]
      ring
    have hL1_4 : L1 r e 4 = -(r 1 * r 2 + r 2) := by
      rw [L1_sparse3 r (by decide : (9 : Fin 26) ≠ 11) (by decide : (9 : Fin 26) ≠ 18) (by decide : (11 : Fin 26) ≠ 18)]
      simp only [show vtx5 (initBit 9) 4 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 9) ((4 : Fin 5).succAbove q)) = 9 by decide, show vtx5 (initBit 11) 4 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 11) ((4 : Fin 5).succAbove q)) = 11 by decide, show vtx5 (initBit 18) 4 = true by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_9, segreGrad_11]
      ring
    have hz_1_3 : z1Val r e 0 (insertBit 1 3 true) = 1 := by
      rw [z1Val_at_some r e 1 3 9 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_3_3 : z1Val r e 0 (insertBit 3 3 true) = 1 := by
      rw [z1Val_at_some r e 3 3 11 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_5_3 : z1Val r e 0 (insertBit 5 3 true) = 0 := by
      rw [z1Val_at_some r e 5 3 13 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_7_3 : z1Val r e 0 (insertBit 7 3 true) = L1 r e 4 := z1Val_at_w4 r e 7 3 4 (by decide)
    have hz_8_3 : z1Val r e 0 (insertBit 8 3 true) = 0 := by
      rw [z1Val_at_some r e 8 3 22 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_10_3 : z1Val r e 0 (insertBit 10 3 true) = 0 := by
      rw [z1Val_at_some r e 10 3 24 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_12_3 : z1Val r e 0 (insertBit 12 3 true) = 0 := by
      rw [z1Val_at_some r e 12 3 25 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_14_3 : z1Val r e 0 (insertBit 14 3 true) = L1 r e 0 := z1Val_at_w4 r e 14 3 0 (by decide)
    have hz_9_3 : z1Val r e 0 (insertBit 9 3 true) = 0 := by
      rw [z1Val_at_some r e 9 3 23 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_11_3 : z1Val r e 0 (insertBit 11 3 true) = L1 r e 2 := z1Val_at_w4 r e 11 3 2 (by decide)
    have hz_13_3 : z1Val r e 0 (insertBit 13 3 true) = L1 r e 1 := z1Val_at_w4 r e 13 3 1 (by decide)
    have hz_1_4 : z1Val r e 0 (insertBit 1 4 true) = 0 := by
      rw [z1Val_at_some r e 1 4 16 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_3_4 : z1Val r e 0 (insertBit 3 4 true) = 1 := by
      rw [z1Val_at_some r e 3 4 18 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_5_4 : z1Val r e 0 (insertBit 5 4 true) = 0 := by
      rw [z1Val_at_some r e 5 4 20 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_7_4 : z1Val r e 0 (insertBit 7 4 true) = L1 r e 3 := z1Val_at_w4 r e 7 4 3 (by decide)
    have hz_8_4 : z1Val r e 0 (insertBit 8 4 true) = 0 := by
      rw [z1Val_at_some r e 8 4 22 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_10_4 : z1Val r e 0 (insertBit 10 4 true) = 0 := by
      rw [z1Val_at_some r e 10 4 24 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_12_4 : z1Val r e 0 (insertBit 12 4 true) = 0 := by
      rw [z1Val_at_some r e 12 4 25 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_14_4 : z1Val r e 0 (insertBit 14 4 true) = L1 r e 0 := z1Val_at_w4 r e 14 4 0 (by decide)
    have hz_9_4 : z1Val r e 0 (insertBit 9 4 true) = 0 := by
      rw [z1Val_at_some r e 9 4 23 (by decide)]; dsimp only [e, sparse3]; split_ifs <;> first | rfl | contradiction
    have hz_11_4 : z1Val r e 0 (insertBit 11 4 true) = L1 r e 2 := z1Val_at_w4 r e 11 4 2 (by decide)
    have hz_13_4 : z1Val r e 0 (insertBit 13 4 true) = L1 r e 1 := z1Val_at_w4 r e 13 4 1 (by decide)
    have h := heval 3 (by decide) e
    simp only [Fin.sum_univ_four, uF, wF, baseF, scF, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      eval_X, eval_L_SZ_of_SZ hZ ({9, 11, 13} : Finset (Fin 16)) (by decide) (by decide)] at h
    repeat rw [Finset.sum_insert (by decide)] at h
    repeat rw [Finset.sum_singleton] at h
    simp only [vtxBit_vtx, show (3 : Fin 4).castSucc = 3 by decide, show (3 : Fin 4).succ = 4 by decide,
      hz_1_3, hz_3_3, hz_5_3, hz_7_3, hz_8_3, hz_10_3, hz_12_3, hz_14_3, hz_9_3, hz_11_3, hz_13_3, hz_1_4, hz_3_4, hz_5_4, hz_7_4, hz_8_4, hz_10_4, hz_12_4, hz_14_4, hz_9_4, hz_11_4, hz_13_4, hL1_0, hL1_1, hL1_2, hL1_3, hL1_4, segreGrad_9, segreGrad_11, segreGrad_13, hb0, hc0] at h
    simp only [zero_pow (by omega : n - 1 ≠ 0), mul_zero, zero_mul, add_zero, zero_add, mul_one] at h
    replace h := sub_eq_zero.mpr h
    ring_nf at h
    field_simp [hr1, hr2] at h
    simp [hr2] at h
    exact h
  rw [ha0, hb0, hc0] at hdecomp
  have hrem0 : remZ2 (0 : K) 0 0 n uF wF baseF scF = 0 := by unfold remZ2; simp
  rw [hrem0, add_zero] at hdecomp
  intro v hv; rw [hdecomp]; exact hSZ v hv

end OrbitZ03

/-! ## Orbit 6: `Z = {1, 2}` (`r 1 = r 2 = 0`, `r 0, r 3 ≠ 0`) -/

section OrbitZ12

variable {K : Type*} [Field K]

abbrev Z12 : Finset (Fin 4) := {1, 2}

set_option maxHeartbeats 600000 in
theorem orbit_Z12_step [CharZero K] {P : MvPolynomial (Vertex 4) K}
    (hP : ∀ v, P.degreeOf v ≤ 1) (hc : Consistent5 (polyFn P))
    (h0 : eval 0 P = 0) {r : Fin 4 → K}
    (hg : ∀ v, eval 0 (pderiv v P) = segreGrad r (vtxBit v))
    (hr0 : r 0 ≠ 0) (hr1 : r 1 = 0) (hr2 : r 2 = 0) (hr3 : r 3 ≠ 0)
    {n : ℕ} (hn2 : 2 ≤ n)
    (hIH : ∀ m, 1 ≤ m → m < n → ∀ v, ¬inSZ Z12 v → (phiPart P m).degreeOf v = 0) :
    ∀ v, ¬inSZ Z12 v → (phiPart P n).degreeOf v = 0 := by
  have hZ : ∀ k ∈ Z12, r k = 0 := fun k hk ↦ by
    rcases Finset.mem_insert.mp hk with rfl | h1
    · exact hr1
    · rw [Finset.mem_singleton.mp h1]; exact hr2
  set Phi := phiPart P n
  have hPhi_top : Phi.degreeOf top4V = 0 := degreeOf_top4V_phiPart (hP top4V) n
  have hPhi_ma : ∀ v, ¬inSZ Z12 v → Phi.degreeOf v ≤ 1 := fun v hv ↦
    degreeOf_phiPart_le_one_of_lt hP (fun m hm ↦ by
      rcases Nat.eq_zero_or_pos m with rfl | hm1
      · rw [phiPart_zero, degreeOf_zero]
      · exact hIH m hm1 hm v hv)
  -- Step 1: Kill `∂_0 = 0` via C4 (`p = 0, 3`, `idx = 0`) + Bloc (`k = 1`, `idx = 2`)!
  have hd0 : pderiv (vtx 0) Phi = 0 := by
    have hc4_0 := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 0) hr0 (idx := 0) (by decide) (by decide) (by decide)
    have hc4_3 := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 0) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 0) ((0 : Fin 4).castSucc.succAbove q)) = vtx 0 by decide] at hc4_0
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 0) ((3 : Fin 4).castSucc.succAbove q)) = vtx 0 by decide] at hc4_3
    have hbl := ruleBloc_left hP hc h0 hg hZ (by omega) hIH (k := 1) (by decide) (idx := 2) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 2) ((1 : Fin 4).castSucc.succAbove q)) = vtx 0 by decide] at hbl
    refine eq_zero_of_eval₂_up1Poly_eq_zero_of_vars_subset (S := {vtx 2, vtx 4, vtx 6}) ?_ ?_ hbl
    · intro u hu
      by_cases h0' : u 0 = true
      · exact hc4_0 u h0'
      · by_cases h3 : u 3 = true
        · exact hc4_3 u h3
        · have : ∀ b : Fin 16, vtx b 0 = false → vtx b 3 = false → b = 0 ∨ b = 2 ∨ b = 4 ∨ b = 6 := by decide
          rcases this (vtxBit u) (by rw [vtx_vtxBit]; exact Bool.eq_false_iff.mpr h0')
            (by rw [vtx_vtxBit]; exact Bool.eq_false_iff.mpr h3) with hb | hb | hb | hb
          · rw [← vtx_vtxBit u, hb]; exact degreeOf_pderiv_self_zero (hPhi_ma (vtx 0) (by decide))
          · exact absurd (by rw [← vtx_vtxBit u, hb]; simp) hu
          · exact absurd (by rw [← vtx_vtxBit u, hb]; simp) hu
          · exact absurd (by rw [← vtx_vtxBit u, hb]; simp) hu
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact ⟨6, by decide⟩
      · exact ⟨10, by decide⟩
      · exact ⟨14, by decide⟩
  -- Step 2: Propagate `∂_0 = 0` to `∂_1 = ∂_8 = ∂_9 = 0`!
  have hd1 : pderiv (vtx 1) Phi = 0 := by
    have hpb := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 0) hr0 (idx := 2) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 2) ((0 : Fin 4).castSucc.succAbove q)) = vtx 1 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 2) ((0 : Fin 4).succ.succAbove q)) = vtx 0 by decide,
        hd0, eval₂_zero, mul_zero] at hpb; exact hpb
  have hd8 : pderiv (vtx 8) Phi = 0 := by
    have hpb := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 15) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 15) ((3 : Fin 4).castSucc.succAbove q)) = vtx 8 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 15) ((3 : Fin 4).succ.succAbove q)) = vtx 0 by decide,
        hd0, eval₂_zero, mul_zero] at hpb; exact hpb
  have hd9 : pderiv (vtx 9) Phi = 0 := by
    have hpb := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 16) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 16) ((3 : Fin 4).castSucc.succAbove q)) = vtx 9 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 16) ((3 : Fin 4).succ.succAbove q)) = vtx 1 by decide,
        hd1, eval₂_zero, mul_zero] at hpb; exact hpb
  -- Step 3: C4 on `vtx 2` (`idx=4` for `p=0`, `idx=2` for `p=3`) and `vtx 4` (`idx=8` for `p=0`, `idx=4` for `p=3`)!
  have hd2_indep : ∀ u, u ≠ vtx 6 → u ≠ vtx 4 → (pderiv (vtx 2) Phi).degreeOf u = 0 := by
    have hc4_0 := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 0) hr0 (idx := 4) (by decide) (by decide) (by decide)
    have hc4_3 := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 2) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 4) ((0 : Fin 4).castSucc.succAbove q)) = vtx 2 by decide] at hc4_0
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 2) ((3 : Fin 4).castSucc.succAbove q)) = vtx 2 by decide] at hc4_3
    intro u hu6 hu4
    by_cases h0' : u 0 = true
    · exact hc4_0 u h0'
    · by_cases h3 : u 3 = true
      · exact hc4_3 u h3
      · have : ∀ b : Fin 16, vtx b 0 = false → vtx b 3 = false → b = 0 ∨ b = 2 ∨ b = 4 ∨ b = 6 := by decide
        rcases this (vtxBit u) (by rw [vtx_vtxBit]; exact Bool.eq_false_iff.mpr h0')
          (by rw [vtx_vtxBit]; exact Bool.eq_false_iff.mpr h3) with hb | hb | hb | hb
        · rw [← vtx_vtxBit u, hb]; apply degreeOf_eq_zero_of_pderiv_eq_zero; rw [pderiv_comm_vtx, hd0, map_zero]
        · rw [← vtx_vtxBit u, hb]; exact degreeOf_pderiv_self_zero (hPhi_ma (vtx 2) (by decide))
        · exact absurd (by rw [← vtx_vtxBit u, hb]) hu4
        · exact absurd (by rw [← vtx_vtxBit u, hb]) hu6
  have hd4_indep : ∀ u, u ≠ vtx 6 → u ≠ vtx 2 → (pderiv (vtx 4) Phi).degreeOf u = 0 := by
    have hc4_0 := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 0) hr0 (idx := 8) (by decide) (by decide) (by decide)
    have hc4_3 := ruleC4 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 4) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 8) ((0 : Fin 4).castSucc.succAbove q)) = vtx 4 by decide] at hc4_0
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 4) ((3 : Fin 4).castSucc.succAbove q)) = vtx 4 by decide] at hc4_3
    intro u hu6 hu2
    by_cases h0' : u 0 = true
    · exact hc4_0 u h0'
    · by_cases h3 : u 3 = true
      · exact hc4_3 u h3
      · have : ∀ b : Fin 16, vtx b 0 = false → vtx b 3 = false → b = 0 ∨ b = 2 ∨ b = 4 ∨ b = 6 := by decide
        rcases this (vtxBit u) (by rw [vtx_vtxBit]; exact Bool.eq_false_iff.mpr h0')
          (by rw [vtx_vtxBit]; exact Bool.eq_false_iff.mpr h3) with hb | hb | hb | hb
        · rw [← vtx_vtxBit u, hb]; apply degreeOf_eq_zero_of_pderiv_eq_zero; rw [pderiv_comm_vtx, hd0, map_zero]
        · exact absurd (by rw [← vtx_vtxBit u, hb]) hu2
        · rw [← vtx_vtxBit u, hb]; exact degreeOf_pderiv_self_zero (hPhi_ma (vtx 4) (by decide))
        · exact absurd (by rw [← vtx_vtxBit u, hb]) hu6
  obtain ⟨a, b, hd2⟩ := eq_two_var_affine_of_hom (by omega)
    (isHomogeneous_pderiv_of_ge_one (by omega) (isHomogeneous_phiPart P n) (vtx 2))
    (by decide) ((degreeOf_pderiv_le _ _ _).trans (hPhi_ma (vtx 4) (by decide))) hd2_indep
  obtain ⟨c, b', hd4'⟩ := eq_two_var_affine_of_hom (by omega)
    (isHomogeneous_pderiv_of_ge_one (by omega) (isHomogeneous_phiPart P n) (vtx 4))
    (by decide) ((degreeOf_pderiv_le _ _ _).trans (hPhi_ma (vtx 2) (by decide))) hd4_indep
  rw [show n - 1 - 1 = n - 2 by omega] at hd2 hd4'
  have hbb' : b' = b := eq_mixed_coeff_of_two_var (by decide) (by decide) (by decide) hn2 hd2 hd4'
  rw [hbb'] at hd4'; have hd4 := hd4'
  -- Step 4: 6 pullback steps `(2->3 C2 p0 idx 5), (4->5 C2 p0 idx 9), (2->10 C1 p3 idx 17), (4->12 C1 p3 idx 19), (3->11 C1 p3 idx 18), (5->13 C1 p3 idx 20)`!
  have hd3 : pderiv (vtx 3) Phi = C (a * (r 0)⁻¹) * X (vtx 7) ^ (n - 1) + C (b * (r 0)⁻¹) * X (vtx 5) * X (vtx 7) ^ (n - 2) := by
    have hpb := pullback_C2 hP hc h0 hg hZ hn2 hIH (p := 0) hr0 (idx := 5) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 5) ((0 : Fin 4).succ.succAbove q)) = vtx 3 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 5) ((0 : Fin 4).castSucc.succAbove q)) = vtx 2 by decide,
        hd2, eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, eval₂_pow, eval₂_pow, eval₂_X, eval₂_X,
        pbMapC2_of_some r 0 6 7 13 (by decide) (by decide) (by decide),
        pbMapC2_of_some r 0 4 5 9 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, mul_add]; congr 1 <;> (simp only [← mul_assoc, ← map_mul]; congr 2; ring)
  have hd5 : pderiv (vtx 5) Phi = C (c * (r 0)⁻¹) * X (vtx 7) ^ (n - 1) + C (b * (r 0)⁻¹) * X (vtx 3) * X (vtx 7) ^ (n - 2) := by
    have hpb := pullback_C2 hP hc h0 hg hZ hn2 hIH (p := 0) hr0 (idx := 9) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 9) ((0 : Fin 4).succ.succAbove q)) = vtx 5 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 9) ((0 : Fin 4).castSucc.succAbove q)) = vtx 4 by decide,
        hd4, eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, eval₂_pow, eval₂_pow, eval₂_X, eval₂_X,
        pbMapC2_of_some r 0 6 7 13 (by decide) (by decide) (by decide),
        pbMapC2_of_some r 0 2 3 5 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, mul_add]; congr 1 <;> (simp only [← mul_assoc, ← map_mul]; congr 2; ring)
  have hd10 : pderiv (vtx 10) Phi = C (a * (r 3)⁻¹) * X (vtx 14) ^ (n - 1) + C (b * (r 3)⁻¹) * X (vtx 12) * X (vtx 14) ^ (n - 2) := by
    have hpb := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 17) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 17) ((3 : Fin 4).castSucc.succAbove q)) = vtx 10 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 17) ((3 : Fin 4).succ.succAbove q)) = vtx 2 by decide,
        hd2, eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, eval₂_pow, eval₂_pow, eval₂_X, eval₂_X,
        pbMapC1_of_some r 3 6 14 21 (by decide) (by decide) (by decide),
        pbMapC1_of_some r 3 4 12 19 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, mul_add]; congr 1 <;> (simp only [← mul_assoc, ← map_mul]; congr 2; ring)
  have hd12 : pderiv (vtx 12) Phi = C (c * (r 3)⁻¹) * X (vtx 14) ^ (n - 1) + C (b * (r 3)⁻¹) * X (vtx 10) * X (vtx 14) ^ (n - 2) := by
    have hpb := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 19) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 19) ((3 : Fin 4).castSucc.succAbove q)) = vtx 12 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 19) ((3 : Fin 4).succ.succAbove q)) = vtx 4 by decide,
        hd4, eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, eval₂_pow, eval₂_pow, eval₂_X, eval₂_X,
        pbMapC1_of_some r 3 6 14 21 (by decide) (by decide) (by decide),
        pbMapC1_of_some r 3 2 10 17 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, mul_add]; congr 1 <;> (simp only [← mul_assoc, ← map_mul]; congr 2; ring)
  have hd11 : pderiv (vtx 11) Phi = C (a * ((r 0)⁻¹ * (r 3)⁻¹)) * L_SZ r ^ (n - 1) + C (b * ((r 0)⁻¹ * (r 3)⁻¹)) * X (vtx 13) * L_SZ r ^ (n - 2) := by
    have hpb := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 18) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 18) ((3 : Fin 4).castSucc.succAbove q)) = vtx 11 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 18) ((3 : Fin 4).succ.succAbove q)) = vtx 3 by decide,
        hd3, eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, eval₂_pow, eval₂_pow, eval₂_X, eval₂_X,
        show vtx 7 = lagW3 3 by decide, pbMapC1_lagW3,
        pbMapC1_of_some r 3 5 13 20 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, mul_add]; congr 1 <;> (simp only [← mul_assoc, ← map_mul]; congr 2; ring)
  have hd13 : pderiv (vtx 13) Phi = C (c * ((r 0)⁻¹ * (r 3)⁻¹)) * L_SZ r ^ (n - 1) + C (b * ((r 0)⁻¹ * (r 3)⁻¹)) * X (vtx 11) * L_SZ r ^ (n - 2) := by
    have hpb := pullback_C1 hP hc h0 hg hZ hn2 hIH (p := 3) hr3 (idx := 20) (by decide) (by decide) (by decide)
    rw [show (fun q : Fin 4 ↦ vtx5 (initBit 20) ((3 : Fin 4).castSucc.succAbove q)) = vtx 13 by decide,
        show (fun q : Fin 4 ↦ vtx5 (initBit 20) ((3 : Fin 4).succ.succAbove q)) = vtx 5 by decide,
        hd5, eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul, eval₂_C, eval₂_C, eval₂_pow, eval₂_pow, eval₂_X, eval₂_X,
        show vtx 7 = lagW3 3 by decide, pbMapC1_lagW3,
        pbMapC1_of_some r 3 3 11 18 (by decide) (by decide) (by decide)] at hpb
    rw [hpb, mul_add]; congr 1 <;> (simp only [← mul_assoc, ← map_mul]; congr 2; ring)
  let uF : Fin 4 → Vertex 4 := ![vtx 2, vtx 3, vtx 10, vtx 11]
  let wF : Fin 4 → Vertex 4 := ![vtx 4, vtx 5, vtx 12, vtx 13]
  let baseF : Fin 4 → MvPolynomial (Vertex 4) K := ![X (vtx 6), X (vtx 7), X (vtx 14), L_SZ r]
  let scF : Fin 4 → K := ![1, (r 0)⁻¹, (r 3)⁻¹, (r 0)⁻¹ * (r 3)⁻¹]
  have hbase_SZ : ∀ m v, ¬inSZ Z12 v → (baseF m).degreeOf v = 0 := by
    intro m v hv
    fin_cases m
    · change (X (vtx 6) : MvPolynomial (Vertex 4) K).degreeOf v = 0
      rw [degreeOf_X, ite_eq_right (fun (h : v = vtx 6) ↦ hv (h.symm ▸ (by decide : inSZ Z12 (vtx 6))))]
    · change (X (vtx 7) : MvPolynomial (Vertex 4) K).degreeOf v = 0
      rw [degreeOf_X, ite_eq_right (fun (h : v = vtx 7) ↦ hv (h.symm ▸ (by decide : inSZ Z12 (vtx 7))))]
    · change (X (vtx 14) : MvPolynomial (Vertex 4) K).degreeOf v = 0
      rw [degreeOf_X, ite_eq_right (fun (h : v = vtx 14) ↦ hv (h.symm ▸ (by decide : inSZ Z12 (vtx 14))))]
    · exact degreeOf_L_SZ_eq_zero_of_not_inSZ hZ hv
  obtain ⟨Phi_SZ, hSZ, hdecomp⟩ := decomp_Z2 (Z := Z12) hPhi_top uF wF
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun v hv hnu hnw ↦ by
      have : ∀ b : Fin 16, ¬inSZ Z12 (vtx b) →
          (∀ m, vtx b ≠ uF m) → (∀ m, vtx b ≠ wF m) → b = 0 ∨ b = 1 ∨ b = 8 ∨ b = 9 ∨ b = 15 := by decide
      rcases this (vtxBit v) (by rwa [vtx_vtxBit]) (fun m ↦ by rw [vtx_vtxBit]; exact hnu m)
        (fun m ↦ by rw [vtx_vtxBit]; exact hnw m) with hb | hb | hb | hb | hb
      · rw [← vtx_vtxBit v, hb]; exact degreeOf_eq_zero_of_pderiv_eq_zero hd0
      · rw [← vtx_vtxBit v, hb]; exact degreeOf_eq_zero_of_pderiv_eq_zero hd1
      · rw [← vtx_vtxBit v, hb]; exact degreeOf_eq_zero_of_pderiv_eq_zero hd8
      · rw [← vtx_vtxBit v, hb]; exact degreeOf_eq_zero_of_pderiv_eq_zero hd9
      · rw [← vtx_vtxBit v, hb, vtx_top]; exact hPhi_top)
    (fun m ↦ C (a * scF m) * baseF m ^ (n - 1) + C (b * scF m) * X (wF m) * baseF m ^ (n - 2))
    (fun m ↦ C (c * scF m) * baseF m ^ (n - 1) + C (b * scF m) * X (uF m) * baseF m ^ (n - 2))
    (fun m ↦ C (b * scF m) * baseF m ^ (n - 2))
    (fun m ↦ by
      fin_cases m
      · change pderiv (vtx 2) Phi = C (a * 1) * X (vtx 6) ^ (n - 1) + C (b * 1) * X (vtx 4) * X (vtx 6) ^ (n - 2)
        simp only [mul_one]; exact hd2
      · change pderiv _ Phi = _; exact hd3
      · change pderiv _ Phi = _; exact hd10
      · change pderiv _ Phi = _; exact hd11)
    (fun m ↦ by
      fin_cases m
      · change pderiv (vtx 4) Phi = C (c * 1) * X (vtx 6) ^ (n - 1) + C (b * 1) * X (vtx 2) * X (vtx 6) ^ (n - 2)
        simp only [mul_one]; exact hd4
      · change pderiv _ Phi = _; exact hd5
      · change pderiv _ Phi = _; exact hd12
      · change pderiv _ Phi = _; exact hd13)
    (fun m ↦ by
      have hpdB : pderiv (wF m) (baseF m) = 0 :=
        pderiv_eq_zero_of_notMem_vars (fun h ↦ (mem_vars_iff_degreeOf_ne_zero.mp h) (hbase_SZ m (wF m) (by fin_cases m <;> decide)))
      rw [map_add, pderiv_C_mul, pderiv_pow, hpdB, mul_assoc (C (b * scF m)), pderiv_C_mul, Derivation.leibniz,
          pderiv_X_self, pderiv_pow, hpdB]; simp only [smul_eq_mul]; ring)
    (fun m v hv hvw ↦ by
      apply Nat.eq_zero_of_le_zero; refine (degreeOf_add_le v _ _).trans (max_le ?_ ?_)
      · refine (degreeOf_mul_le v _ _).trans ?_; rw [degreeOf_C, zero_add]
        exact (degreeOf_pow_le v _ _).trans (by rw [hbase_SZ m v hv, mul_zero])
      · refine (degreeOf_mul_le v _ _).trans ?_
        have h1 : (C (b * scF m) * X (wF m)).degreeOf v = 0 :=
          Nat.eq_zero_of_le_zero ((degreeOf_mul_le v _ _).trans (by rw [degreeOf_C, zero_add, degreeOf_X, ite_eq_right hvw]))
        rw [h1, zero_add]; exact (degreeOf_pow_le v _ _).trans (by rw [hbase_SZ m v hv, mul_zero]))
    (fun m v hv hvu ↦ by
      apply Nat.eq_zero_of_le_zero; refine (degreeOf_add_le v _ _).trans (max_le ?_ ?_)
      · refine (degreeOf_mul_le v _ _).trans ?_; rw [degreeOf_C, zero_add]
        exact (degreeOf_pow_le v _ _).trans (by rw [hbase_SZ m v hv, mul_zero])
      · refine (degreeOf_mul_le v _ _).trans ?_
        have h1 : (C (b * scF m) * X (uF m)).degreeOf v = 0 :=
          Nat.eq_zero_of_le_zero ((degreeOf_mul_le v _ _).trans (by rw [degreeOf_C, zero_add, degreeOf_X, ite_eq_right hvu]))
        rw [h1, zero_add]; exact (degreeOf_pow_le v _ _).trans (by rw [hbase_SZ m v hv, mul_zero]))
    (fun m v hv ↦ by
      apply Nat.eq_zero_of_le_zero; refine (degreeOf_mul_le v _ _).trans ?_; rw [degreeOf_C, zero_add]
      exact (degreeOf_pow_le v _ _).trans (by rw [hbase_SZ m v hv, mul_zero]))
  change Phi = Phi_SZ + remZ2 a b c n uF wF baseF scF at hdecomp
  have heval : ∀ (k : Fin 4), k ∈ Z12 → ∀ (e : Fin 26 → K),
      (∑ m : Fin 4, scF m *
        (a * z1Val r e 0 (insertBit (vtxBit (uF m)) k.castSucc true) *
            (eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) k.castSucc true)) (baseF m)) ^ (n - 1) +
         c * z1Val r e 0 (insertBit (vtxBit (wF m)) k.castSucc true) *
            (eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) k.castSucc true)) (baseF m)) ^ (n - 1) +
         b * z1Val r e 0 (insertBit (vtxBit (uF m)) k.castSucc true) *
            z1Val r e 0 (insertBit (vtxBit (wF m)) k.castSucc true) *
            (eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) k.castSucc true)) (baseF m)) ^ (n - 2))) =
      (∑ m : Fin 4, scF m *
        (a * z1Val r e 0 (insertBit (vtxBit (uF m)) k.succ true) *
            (eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) k.succ true)) (baseF m)) ^ (n - 1) +
         c * z1Val r e 0 (insertBit (vtxBit (wF m)) k.succ true) *
            (eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) k.succ true)) (baseF m)) ^ (n - 1) +
         b * z1Val r e 0 (insertBit (vtxBit (uF m)) k.succ true) *
            z1Val r e 0 (insertBit (vtxBit (wF m)) k.succ true) *
            (eval (fun v ↦ z1Val r e 0 (insertBit (vtxBit v) k.succ true)) (baseF m)) ^ (n - 2))) := by
    intro k hk e
    have h := eval_adj_remainder_eq hP hc h0 hg (by omega) hIH hk hSZ hdecomp e
    rwa [eval_remZ2, eval_remZ2] at h
  -- Witness 1: `(1, 2)`, `{0: 1, 12: 1}` kills `c`!
  have hc0 : c = 0 := by
    let e : Fin 26 → K := sparse2 0 12 (1) (1)
    have hL1_0 : L1 r e 0 = -(r 0 * r 3) := by
      rw [L1_sparse2 r (by decide : (0 : Fin 26) ≠ 12)]
      simp only [show vtx5 (initBit 0) 0 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 0) ((0 : Fin 5).succAbove q)) = 0 by decide, show vtx5 (initBit 12) 0 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 12) ((0 : Fin 5).succAbove q)) = 6 by decide, ↓reduceIte, segreGrad_0, segreGrad_6, hr1, hr2]
      ring
    have hL1_1 : L1 r e 1 = -(r 0 * r 3) := by
      rw [L1_sparse2 r (by decide : (0 : Fin 26) ≠ 12)]
      simp only [show vtx5 (initBit 0) 1 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 0) ((1 : Fin 5).succAbove q)) = 0 by decide, show vtx5 (initBit 12) 1 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 12) ((1 : Fin 5).succAbove q)) = 6 by decide, ↓reduceIte, segreGrad_0, segreGrad_6, hr1, hr2]
      ring
    have hL1_2 : L1 r e 2 = 0 := by
      rw [L1_sparse2 r (by decide : (0 : Fin 26) ≠ 12)]
      simp only [show vtx5 (initBit 0) 2 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 0) ((2 : Fin 5).succAbove q)) = 0 by decide, show vtx5 (initBit 12) 2 = true by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_0, hr1, hr2]
      ring
    have hL1_3 : L1 r e 3 = 0 := by
      rw [L1_sparse2 r (by decide : (0 : Fin 26) ≠ 12)]
      simp only [show vtx5 (initBit 0) 3 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 0) ((3 : Fin 5).succAbove q)) = 0 by decide, show vtx5 (initBit 12) 3 = true by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_0, hr1, hr2]
      ring
    have hL1_4 : L1 r e 4 = 0 := by
      rw [L1_sparse2 r (by decide : (0 : Fin 26) ≠ 12)]
      simp only [show vtx5 (initBit 0) 4 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 0) ((4 : Fin 5).succAbove q)) = 0 by decide, show vtx5 (initBit 12) 4 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 12) ((4 : Fin 5).succAbove q)) = 12 by decide, ↓reduceIte, segreGrad_0, segreGrad_12, hr1, hr2]
      ring
    have hz_2_1 : z1Val r e 0 (insertBit 2 1 true) = 0 := by
      rw [z1Val_at_some r e 2 1 6 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_3_1 : z1Val r e 0 (insertBit 3 1 true) = 0 := by
      rw [z1Val_at_some r e 3 1 7 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_10_1 : z1Val r e 0 (insertBit 10 1 true) = 0 := by
      rw [z1Val_at_some r e 10 1 21 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_11_1 : z1Val r e 0 (insertBit 11 1 true) = L1 r e 3 := z1Val_at_w4 r e 11 1 3 (by decide)
    have hz_4_1 : z1Val r e 0 (insertBit 4 1 true) = 0 := by
      rw [z1Val_at_some r e 4 1 10 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_5_1 : z1Val r e 0 (insertBit 5 1 true) = 0 := by
      rw [z1Val_at_some r e 5 1 11 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_12_1 : z1Val r e 0 (insertBit 12 1 true) = 0 := by
      rw [z1Val_at_some r e 12 1 24 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_13_1 : z1Val r e 0 (insertBit 13 1 true) = L1 r e 2 := z1Val_at_w4 r e 13 1 2 (by decide)
    have hz_6_1 : z1Val r e 0 (insertBit 6 1 true) = 0 := by
      rw [z1Val_at_some r e 6 1 14 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_7_1 : z1Val r e 0 (insertBit 7 1 true) = L1 r e 4 := z1Val_at_w4 r e 7 1 4 (by decide)
    have hz_14_1 : z1Val r e 0 (insertBit 14 1 true) = L1 r e 0 := z1Val_at_w4 r e 14 1 0 (by decide)
    have hz_2_2 : z1Val r e 0 (insertBit 2 2 true) = 0 := by
      rw [z1Val_at_some r e 2 2 6 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_3_2 : z1Val r e 0 (insertBit 3 2 true) = 0 := by
      rw [z1Val_at_some r e 3 2 7 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_10_2 : z1Val r e 0 (insertBit 10 2 true) = 0 := by
      rw [z1Val_at_some r e 10 2 21 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_11_2 : z1Val r e 0 (insertBit 11 2 true) = L1 r e 3 := z1Val_at_w4 r e 11 2 3 (by decide)
    have hz_4_2 : z1Val r e 0 (insertBit 4 2 true) = 1 := by
      rw [z1Val_at_some r e 4 2 12 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_5_2 : z1Val r e 0 (insertBit 5 2 true) = 0 := by
      rw [z1Val_at_some r e 5 2 13 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_12_2 : z1Val r e 0 (insertBit 12 2 true) = 0 := by
      rw [z1Val_at_some r e 12 2 25 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_13_2 : z1Val r e 0 (insertBit 13 2 true) = L1 r e 1 := z1Val_at_w4 r e 13 2 1 (by decide)
    have hz_6_2 : z1Val r e 0 (insertBit 6 2 true) = 0 := by
      rw [z1Val_at_some r e 6 2 14 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_7_2 : z1Val r e 0 (insertBit 7 2 true) = L1 r e 4 := z1Val_at_w4 r e 7 2 4 (by decide)
    have hz_14_2 : z1Val r e 0 (insertBit 14 2 true) = L1 r e 0 := z1Val_at_w4 r e 14 2 0 (by decide)
    have h := heval 1 (by decide) e
    simp only [Fin.sum_univ_four, uF, wF, baseF, scF, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      eval_X, eval_L_SZ_of_SZ hZ ({6, 7, 14} : Finset (Fin 16)) (by decide) (by decide)] at h
    repeat rw [Finset.sum_insert (by decide)] at h
    repeat rw [Finset.sum_singleton] at h
    simp only [vtxBit_vtx, show (1 : Fin 4).castSucc = 1 by decide, show (1 : Fin 4).succ = 2 by decide,
      hz_2_1, hz_3_1, hz_10_1, hz_11_1, hz_4_1, hz_5_1, hz_12_1, hz_13_1, hz_6_1, hz_7_1, hz_14_1, hz_2_2, hz_3_2, hz_10_2, hz_11_2, hz_4_2, hz_5_2, hz_12_2, hz_13_2, hz_6_2, hz_7_2, hz_14_2, hL1_0, hL1_1, hL1_2, hL1_3, hL1_4, segreGrad_6, segreGrad_7, segreGrad_14] at h
    simp only [zero_pow (by omega : n - 1 ≠ 0), mul_zero, zero_mul, add_zero, zero_add, mul_one] at h
    replace h := sub_eq_zero.mpr h
    ring_nf at h
    field_simp [hr0, hr3] at h
    simp [hr0, hr3] at h
    exact h
  -- Witness 2: `(1, 2)`, `{6: 1, 11: 1}` (with `c = 0`) kills `b`!
  have hb0 : b = 0 := by
    let e : Fin 26 → K := sparse2 6 11 (1) (1)
    have hL1_0 : L1 r e 0 = 0 := by
      rw [L1_sparse2 r (by decide : (6 : Fin 26) ≠ 11)]
      simp only [show vtx5 (initBit 6) 0 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 6) ((0 : Fin 5).succAbove q)) = 3 by decide, show vtx5 (initBit 11) 0 = true by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_3, hr2]
      ring
    have hL1_1 : L1 r e 1 = 0 := by
      rw [L1_sparse2 r (by decide : (6 : Fin 26) ≠ 11)]
      simp only [show vtx5 (initBit 6) 1 = true by decide, show vtx5 (initBit 11) 1 = true by decide, Bool.true_eq_false, ↓reduceIte]
      ring
    have hL1_2 : L1 r e 2 = -(r 3) := by
      rw [L1_sparse2 r (by decide : (6 : Fin 26) ≠ 11)]
      simp only [show vtx5 (initBit 6) 2 = true by decide, show vtx5 (initBit 11) 2 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 11) ((2 : Fin 5).succAbove q)) = 7 by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_7]
      ring
    have hL1_3 : L1 r e 3 = -(r 0 * r 3) := by
      rw [L1_sparse2 r (by decide : (6 : Fin 26) ≠ 11)]
      simp only [show vtx5 (initBit 6) 3 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 6) ((3 : Fin 5).succAbove q)) = 6 by decide, show vtx5 (initBit 11) 3 = true by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_6]
      ring
    have hL1_4 : L1 r e 4 = -(r 0 * r 3) := by
      rw [L1_sparse2 r (by decide : (6 : Fin 26) ≠ 11)]
      simp only [show vtx5 (initBit 6) 4 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 6) ((4 : Fin 5).succAbove q)) = 6 by decide, show vtx5 (initBit 11) 4 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 11) ((4 : Fin 5).succAbove q)) = 11 by decide, ↓reduceIte, segreGrad_6, segreGrad_11, hr2]
      ring
    have hz_2_1 : z1Val r e 0 (insertBit 2 1 true) = 1 := by
      rw [z1Val_at_some r e 2 1 6 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_3_1 : z1Val r e 0 (insertBit 3 1 true) = 0 := by
      rw [z1Val_at_some r e 3 1 7 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_10_1 : z1Val r e 0 (insertBit 10 1 true) = 0 := by
      rw [z1Val_at_some r e 10 1 21 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_11_1 : z1Val r e 0 (insertBit 11 1 true) = L1 r e 3 := z1Val_at_w4 r e 11 1 3 (by decide)
    have hz_4_1 : z1Val r e 0 (insertBit 4 1 true) = 0 := by
      rw [z1Val_at_some r e 4 1 10 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_5_1 : z1Val r e 0 (insertBit 5 1 true) = 1 := by
      rw [z1Val_at_some r e 5 1 11 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_12_1 : z1Val r e 0 (insertBit 12 1 true) = 0 := by
      rw [z1Val_at_some r e 12 1 24 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_13_1 : z1Val r e 0 (insertBit 13 1 true) = L1 r e 2 := z1Val_at_w4 r e 13 1 2 (by decide)
    have hz_6_1 : z1Val r e 0 (insertBit 6 1 true) = 0 := by
      rw [z1Val_at_some r e 6 1 14 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_7_1 : z1Val r e 0 (insertBit 7 1 true) = L1 r e 4 := z1Val_at_w4 r e 7 1 4 (by decide)
    have hz_14_1 : z1Val r e 0 (insertBit 14 1 true) = L1 r e 0 := z1Val_at_w4 r e 14 1 0 (by decide)
    have hz_2_2 : z1Val r e 0 (insertBit 2 2 true) = 1 := by
      rw [z1Val_at_some r e 2 2 6 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_3_2 : z1Val r e 0 (insertBit 3 2 true) = 0 := by
      rw [z1Val_at_some r e 3 2 7 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_10_2 : z1Val r e 0 (insertBit 10 2 true) = 0 := by
      rw [z1Val_at_some r e 10 2 21 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_11_2 : z1Val r e 0 (insertBit 11 2 true) = L1 r e 3 := z1Val_at_w4 r e 11 2 3 (by decide)
    have hz_4_2 : z1Val r e 0 (insertBit 4 2 true) = 0 := by
      rw [z1Val_at_some r e 4 2 12 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_5_2 : z1Val r e 0 (insertBit 5 2 true) = 0 := by
      rw [z1Val_at_some r e 5 2 13 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_12_2 : z1Val r e 0 (insertBit 12 2 true) = 0 := by
      rw [z1Val_at_some r e 12 2 25 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_13_2 : z1Val r e 0 (insertBit 13 2 true) = L1 r e 1 := z1Val_at_w4 r e 13 2 1 (by decide)
    have hz_6_2 : z1Val r e 0 (insertBit 6 2 true) = 0 := by
      rw [z1Val_at_some r e 6 2 14 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_7_2 : z1Val r e 0 (insertBit 7 2 true) = L1 r e 4 := z1Val_at_w4 r e 7 2 4 (by decide)
    have hz_14_2 : z1Val r e 0 (insertBit 14 2 true) = L1 r e 0 := z1Val_at_w4 r e 14 2 0 (by decide)
    have h := heval 1 (by decide) e
    simp only [Fin.sum_univ_four, uF, wF, baseF, scF, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      eval_X, eval_L_SZ_of_SZ hZ ({6, 7, 14} : Finset (Fin 16)) (by decide) (by decide)] at h
    repeat rw [Finset.sum_insert (by decide)] at h
    repeat rw [Finset.sum_singleton] at h
    simp only [vtxBit_vtx, show (1 : Fin 4).castSucc = 1 by decide, show (1 : Fin 4).succ = 2 by decide,
      hz_2_1, hz_3_1, hz_10_1, hz_11_1, hz_4_1, hz_5_1, hz_12_1, hz_13_1, hz_6_1, hz_7_1, hz_14_1, hz_2_2, hz_3_2, hz_10_2, hz_11_2, hz_4_2, hz_5_2, hz_12_2, hz_13_2, hz_6_2, hz_7_2, hz_14_2, hL1_0, hL1_1, hL1_2, hL1_3, hL1_4, segreGrad_6, segreGrad_7, segreGrad_14, hc0] at h
    simp only [zero_pow (by omega : n - 1 ≠ 0), mul_zero, zero_mul, add_zero, zero_add, mul_one] at h
    replace h := sub_eq_zero.mpr h
    ring_nf at h
    field_simp [hr0, hr3] at h
    simp [hr0, hr3] at h
    exact h
  -- Witness 3: `(2, 3)`, `{0: 1, 6: 1}` (with `b = c = 0`) kills `a`!
  have ha0 : a = 0 := by
    let e : Fin 26 → K := sparse2 0 6 (1) (1)
    have hL1_0 : L1 r e 0 = 0 := by
      rw [L1_sparse2 r (by decide : (0 : Fin 26) ≠ 6)]
      simp only [show vtx5 (initBit 0) 0 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 0) ((0 : Fin 5).succAbove q)) = 0 by decide, show vtx5 (initBit 6) 0 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 6) ((0 : Fin 5).succAbove q)) = 3 by decide, ↓reduceIte, segreGrad_0, segreGrad_3, hr1, hr2]
      ring
    have hL1_1 : L1 r e 1 = 0 := by
      rw [L1_sparse2 r (by decide : (0 : Fin 26) ≠ 6)]
      simp only [show vtx5 (initBit 0) 1 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 0) ((1 : Fin 5).succAbove q)) = 0 by decide, show vtx5 (initBit 6) 1 = true by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_0, hr1, hr2]
      ring
    have hL1_2 : L1 r e 2 = 0 := by
      rw [L1_sparse2 r (by decide : (0 : Fin 26) ≠ 6)]
      simp only [show vtx5 (initBit 0) 2 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 0) ((2 : Fin 5).succAbove q)) = 0 by decide, show vtx5 (initBit 6) 2 = true by decide, Bool.true_eq_false, ↓reduceIte, segreGrad_0, hr1, hr2]
      ring
    have hL1_3 : L1 r e 3 = -(r 0 * r 3) := by
      rw [L1_sparse2 r (by decide : (0 : Fin 26) ≠ 6)]
      simp only [show vtx5 (initBit 0) 3 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 0) ((3 : Fin 5).succAbove q)) = 0 by decide, show vtx5 (initBit 6) 3 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 6) ((3 : Fin 5).succAbove q)) = 6 by decide, ↓reduceIte, segreGrad_0, segreGrad_6, hr1, hr2]
      ring
    have hL1_4 : L1 r e 4 = -(r 0 * r 3) := by
      rw [L1_sparse2 r (by decide : (0 : Fin 26) ≠ 6)]
      simp only [show vtx5 (initBit 0) 4 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 0) ((4 : Fin 5).succAbove q)) = 0 by decide, show vtx5 (initBit 6) 4 = false by decide, show vtxBit (fun q : Fin 4 ↦ vtx5 (initBit 6) ((4 : Fin 5).succAbove q)) = 6 by decide, ↓reduceIte, segreGrad_0, segreGrad_6, hr1, hr2]
      ring
    have hz_2_2 : z1Val r e 0 (insertBit 2 2 true) = 1 := by
      rw [z1Val_at_some r e 2 2 6 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_3_2 : z1Val r e 0 (insertBit 3 2 true) = 0 := by
      rw [z1Val_at_some r e 3 2 7 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_10_2 : z1Val r e 0 (insertBit 10 2 true) = 0 := by
      rw [z1Val_at_some r e 10 2 21 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_11_2 : z1Val r e 0 (insertBit 11 2 true) = L1 r e 3 := z1Val_at_w4 r e 11 2 3 (by decide)
    have hz_4_2 : z1Val r e 0 (insertBit 4 2 true) = 0 := by
      rw [z1Val_at_some r e 4 2 12 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_5_2 : z1Val r e 0 (insertBit 5 2 true) = 0 := by
      rw [z1Val_at_some r e 5 2 13 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_12_2 : z1Val r e 0 (insertBit 12 2 true) = 0 := by
      rw [z1Val_at_some r e 12 2 25 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_13_2 : z1Val r e 0 (insertBit 13 2 true) = L1 r e 1 := z1Val_at_w4 r e 13 2 1 (by decide)
    have hz_6_2 : z1Val r e 0 (insertBit 6 2 true) = 0 := by
      rw [z1Val_at_some r e 6 2 14 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_7_2 : z1Val r e 0 (insertBit 7 2 true) = L1 r e 4 := z1Val_at_w4 r e 7 2 4 (by decide)
    have hz_14_2 : z1Val r e 0 (insertBit 14 2 true) = L1 r e 0 := z1Val_at_w4 r e 14 2 0 (by decide)
    have hz_2_3 : z1Val r e 0 (insertBit 2 3 true) = 0 := by
      rw [z1Val_at_some r e 2 3 10 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_3_3 : z1Val r e 0 (insertBit 3 3 true) = 0 := by
      rw [z1Val_at_some r e 3 3 11 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_10_3 : z1Val r e 0 (insertBit 10 3 true) = 0 := by
      rw [z1Val_at_some r e 10 3 24 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_11_3 : z1Val r e 0 (insertBit 11 3 true) = L1 r e 2 := z1Val_at_w4 r e 11 3 2 (by decide)
    have hz_4_3 : z1Val r e 0 (insertBit 4 3 true) = 0 := by
      rw [z1Val_at_some r e 4 3 12 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_5_3 : z1Val r e 0 (insertBit 5 3 true) = 0 := by
      rw [z1Val_at_some r e 5 3 13 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_12_3 : z1Val r e 0 (insertBit 12 3 true) = 0 := by
      rw [z1Val_at_some r e 12 3 25 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_13_3 : z1Val r e 0 (insertBit 13 3 true) = L1 r e 1 := z1Val_at_w4 r e 13 3 1 (by decide)
    have hz_6_3 : z1Val r e 0 (insertBit 6 3 true) = 0 := by
      rw [z1Val_at_some r e 6 3 14 (by decide)]; dsimp only [e, sparse2]; split_ifs <;> first | rfl | contradiction
    have hz_7_3 : z1Val r e 0 (insertBit 7 3 true) = L1 r e 4 := z1Val_at_w4 r e 7 3 4 (by decide)
    have hz_14_3 : z1Val r e 0 (insertBit 14 3 true) = L1 r e 0 := z1Val_at_w4 r e 14 3 0 (by decide)
    have h := heval 2 (by decide) e
    simp only [Fin.sum_univ_four, uF, wF, baseF, scF, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      eval_X, eval_L_SZ_of_SZ hZ ({6, 7, 14} : Finset (Fin 16)) (by decide) (by decide)] at h
    repeat rw [Finset.sum_insert (by decide)] at h
    repeat rw [Finset.sum_singleton] at h
    simp only [vtxBit_vtx, show (2 : Fin 4).castSucc = 2 by decide, show (2 : Fin 4).succ = 3 by decide,
      hz_2_2, hz_3_2, hz_10_2, hz_11_2, hz_4_2, hz_5_2, hz_12_2, hz_13_2, hz_6_2, hz_7_2, hz_14_2, hz_2_3, hz_3_3, hz_10_3, hz_11_3, hz_4_3, hz_5_3, hz_12_3, hz_13_3, hz_6_3, hz_7_3, hz_14_3, hL1_0, hL1_1, hL1_2, hL1_3, hL1_4, segreGrad_6, segreGrad_7, segreGrad_14, hb0, hc0] at h
    simp only [zero_pow (by omega : n - 1 ≠ 0), mul_zero, zero_mul, add_zero, zero_add, mul_one] at h
    replace h := sub_eq_zero.mpr h
    ring_nf at h
    field_simp [hr0, hr3] at h
    simp [hr0, hr3] at h
    exact h
  rw [ha0, hb0, hc0] at hdecomp
  have hrem0 : remZ2 (0 : K) 0 0 n uF wF baseF scF = 0 := by unfold remZ2; simp
  rw [hrem0, add_zero] at hdecomp
  intro v hv; rw [hdecomp]; exact hSZ v hv

end OrbitZ12

end IntegrableSystems.BHCC.ZeroGradAllDeg
