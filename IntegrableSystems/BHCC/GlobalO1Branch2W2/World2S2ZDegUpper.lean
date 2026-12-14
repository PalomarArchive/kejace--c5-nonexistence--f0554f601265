module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2VOffTransfer
public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2TCorMain

/-!
# World II, Subcase S2: transfer at degenerate upper faces (lane S2Z)

**Subcase S2 is OPEN.** This module discharges no open hypothesis. It proves Theorem S2Z of
`docs/conjectures/o1-s2-degenerate-upper-s2z.md`: take initial data `b` of the five-cube whose
five lower faces are regular, and whose five upper faces all sit at one point `U` that is a common
zero of the top pair `(∂_top Q, Q|_{top = 0})` (in S2 this is the layered data off the pole, with
`U = (x₁; x₂⁴; x₃⁶; φ⁴)`). If the first-order displacements `τ_i` of the upper faces satisfy

* (NP) some direction makes all five upper slopes `ℓ_i = ∇(∂_top Q)(U) · τ_i` nonzero,
* (SURJ) one `τ_{i₀}` reaches every direction at `U` (off the top),
* (SUM) the kernels of `τ_0, …, τ_4` span the directions,

then `Q(·, top = c) = 0` for some `c`, i.e. `Q = (X_top − c)·∂_top Q`.

* `transfer_core`: the linear-algebra step (pure algebra on a vector space).
* `lowestPart_degSlope`: the lowest coefficient of the cross identity when both `Q(·, top = c)`
  and the slope vanish at the base point.
* `tauUp`, `coeff_one_upSer`: the first-order displacement of upper face `i` along `b + ε η`.
* `topAt_eq_zero_of_degUpper`: the theorem.
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T
open IntegrableSystems.BHCC.GlobalO1LevelIdeal

variable {K : Type*} [Field K]

/-! ### The linear-algebra step -/

/-- **Transfer core.** Let `p i`, `ℓ i` (`i = 0..4`) be functions on a vector space with
`p a · ℓ b = p b · ℓ a`, `ℓ i` linear, `p j` and `ℓ j` invariant under the subspace `Z j`, the
`Z j` spanning, `p i` polynomial along lines, and one point where all `ℓ j` are nonzero. Then
`p i = ρ · ℓ i` for one constant `ρ`. -/
theorem transfer_core [Infinite K] (p ℓ : Fin 5 → (Vertex 5 → K) → K)
    (Z : Fin 5 → (Vertex 5 → K) → Prop)
    (hℓlin : ∀ j (x y : Vertex 5 → K) (s : K),
      ℓ j (fun S ↦ x S + s * y S) = ℓ j x + s * ℓ j y)
    (hid : ∀ a b x, p a x * ℓ b x = p b x * ℓ a x)
    (hinv : ∀ j (x y : Vertex 5 → K), Z j y →
      p j (fun S ↦ x S + y S) = p j x ∧ ℓ j (fun S ↦ x S + y S) = ℓ j x)
    (hZsmul : ∀ j (s : K) (y : Vertex 5 → K), Z j y → Z j (fun S ↦ s * y S))
    (hsum : ∀ x : Vertex 5 → K, ∃ μ : Fin 5 → Vertex 5 → K, (∀ j, Z j (μ j)) ∧
      ∀ S, ∑ j, μ j S = x S)
    (η₁ : Vertex 5 → K) (hgood : ∀ j, ℓ j η₁ ≠ 0)
    (hpoly : ∀ i (x y : Vertex 5 → K), ∃ g : Polynomial K, ∀ s : K,
      g.eval s = p i (fun S ↦ x S + s * y S)) :
    ∃ ρ : K, ∀ i x, p i x = ρ * ℓ i x := by
  classical
  set ρ : K := p 0 η₁ / ℓ 0 η₁ with hρ
  refine ⟨ρ, fun i x ↦ ?_⟩
  -- the modified functions vanish at `η₁`
  set p' : Fin 5 → (Vertex 5 → K) → K := fun a y ↦ p a y - ρ * ℓ a y with hp'
  have hid' : ∀ a b y, p' a y * ℓ b y = p' b y * ℓ a y := by
    intro a b y; simp only [hp']; linear_combination hid a b y
  have h1 : ∀ a, p' a η₁ = 0 := by
    intro a
    have h := hid a 0 η₁
    simp only [hp', hρ]
    field_simp [hgood 0]
    linear_combination h
  -- decompose `x − η₁`
  obtain ⟨μ, hμZ, hμsum⟩ := hsum (fun S ↦ x S - η₁ S)
  -- partial sums
  let part : ℕ → Vertex 5 → K := fun n S ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin 5 ↦ j.val < n), μ j S
  let pt : K → ℕ → Vertex 5 → K := fun s n S ↦ η₁ S + s * part n S
  have hpart_succ : ∀ (n : ℕ) (hn : n < 5) (S : Vertex 5),
      part (n + 1) S = part n S + μ ⟨n, hn⟩ S := by
    intro n hn S
    simp only [part]
    have hset : Finset.univ.filter (fun j : Fin 5 ↦ j.val < n + 1) =
        insert ⟨n, hn⟩ (Finset.univ.filter (fun j : Fin 5 ↦ j.val < n)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro h
        rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | h
        · exact Or.inr h
        · exact Or.inl (Fin.ext h)
      · rintro (h | h)
        · rw [h]; exact Nat.lt_succ_self n
        · exact Nat.lt_succ_of_lt h
    rw [hset, Finset.sum_insert (by simp), add_comm]
  have hpart5 : ∀ S, part 5 S = x S - η₁ S := by
    intro S
    simp only [part]
    rw [← hμsum S]
    congr 1
  have hpart0 : ∀ S, part 0 S = 0 := by
    intro S; simp [part]
  -- the step of the chain
  have hstep : ∀ (s : K) (n : ℕ) (hn : n < 5), (∀ a, p' a (pt s n) = 0) →
      ℓ ⟨n, hn⟩ (pt s n) ≠ 0 → ∀ a, p' a (pt s (n + 1)) = 0 := by
    intro s n hn hprev hℓ a
    have hshift : pt s (n + 1) = fun S ↦ pt s n S + s * μ ⟨n, hn⟩ S := by
      funext S; simp only [pt]; rw [hpart_succ n hn S]; ring
    have hZ := hZsmul ⟨n, hn⟩ s (μ ⟨n, hn⟩) (hμZ _)
    obtain ⟨hp_eq, hℓ_eq⟩ := hinv ⟨n, hn⟩ (pt s n) (fun S ↦ s * μ ⟨n, hn⟩ S) hZ
    have hJ : p' ⟨n, hn⟩ (pt s (n + 1)) = 0 := by
      rw [hshift]; simp only [hp']; rw [hp_eq, hℓ_eq]; exact hprev _
    have hℓJ : ℓ ⟨n, hn⟩ (pt s (n + 1)) ≠ 0 := by rw [hshift, hℓ_eq]; exact hℓ
    have h := hid' a ⟨n, hn⟩ (pt s (n + 1))
    rw [hJ, zero_mul] at h
    exact (mul_eq_zero.mp h).resolve_right hℓJ
  have hchain : ∀ s : K, (∀ (n : ℕ) (hn : n < 5), ℓ ⟨n, hn⟩ (pt s n) ≠ 0) →
      ∀ n ≤ 5, ∀ a, p' a (pt s n) = 0 := by
    intro s hgs n
    induction n with
    | zero =>
      intro _ a
      have : pt s 0 = η₁ := by funext S; simp [pt, hpart0]
      rw [this]; exact h1 a
    | succ n ih =>
      intro hn a
      exact hstep s n (by omega) (ih (by omega)) (hgs n (by omega)) a
  -- the bad parameters
  have hℓpt : ∀ (s : K) (n : ℕ) (j : Fin 5), ℓ j (pt s n) = ℓ j η₁ + s * ℓ j (part n) := by
    intro s n j; exact hℓlin j η₁ (part n) s
  let bad : Finset K := Finset.univ.image
    (fun j : Fin 5 ↦ -ℓ j η₁ / ℓ j (part j.val))
  have hgoods : ∀ s, s ∉ bad → ∀ (n : ℕ) (hn : n < 5), ℓ ⟨n, hn⟩ (pt s n) ≠ 0 := by
    intro s hs n hn h0
    rw [hℓpt] at h0
    by_cases hc : ℓ ⟨n, hn⟩ (part n) = 0
    · rw [hc, mul_zero, add_zero] at h0; exact hgood _ h0
    · apply hs
      refine Finset.mem_image.mpr ⟨⟨n, hn⟩, Finset.mem_univ _, ?_⟩
      show -ℓ ⟨n, hn⟩ η₁ / ℓ ⟨n, hn⟩ (part n) = s
      field_simp
      linear_combination -h0
  -- the polynomial along the line `η₁ + s (x − η₁)`
  obtain ⟨g, hg⟩ := hpoly i η₁ (fun S ↦ x S - η₁ S)
  set g' : Polynomial K := g - Polynomial.C ρ *
    (Polynomial.C (ℓ i η₁) + Polynomial.C (ℓ i (fun S ↦ x S - η₁ S)) * Polynomial.X) with hg'
  have hline : ∀ s : K, pt s 5 = fun S ↦ η₁ S + s * (x S - η₁ S) := by
    intro s; funext S; simp only [pt]; rw [hpart5]
  have hg'eval : ∀ s : K, g'.eval s = p' i (pt s 5) := by
    intro s
    rw [hline, hg', Polynomial.eval_sub, hg, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    simp only [hp']
    rw [hℓlin]
    ring
  have hroots : ∀ s, s ∉ bad → g'.IsRoot s := by
    intro s hs
    rw [Polynomial.IsRoot, hg'eval]
    exact hchain s (hgoods s hs) 5 le_rfl i
  have hg'0 : g' = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    exact ((Finset.finite_toSet bad).infinite_compl).mono
      (show (bad : Set K)ᶜ ⊆ {s | g'.IsRoot s} from fun s hs ↦ hroots s hs)
  have hfin := hg'eval 1
  rw [hg'0, Polynomial.eval_zero] at hfin
  have hx : pt 1 5 = x := by
    rw [hline]; funext S; ring
  rw [hx] at hfin
  simp only [hp'] at hfin
  linear_combination -hfin

/-! ### The lowest coefficient when the slope vanishes at the base point -/

private theorem coeff_one_mul_s2z (u w : PowerSeries K) : PowerSeries.coeff 1 (u * w) =
    PowerSeries.coeff 0 u * PowerSeries.coeff 1 w + PowerSeries.coeff 1 u * PowerSeries.coeff 0 w := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]

private theorem eval₂_eq_shift_s2z (F : MvPolynomial (Vertex 4) K) (U : Vertex 4 → K)
    (f : Vertex 4 → PowerSeries K) (hf0 : ∀ v, PowerSeries.coeff 0 (f v) = U v) :
    eval₂ PowerSeries.C f F =
      eval₂ PowerSeries.C (fun v ↦ f v - PowerSeries.C (U v)) (shiftPolyBT U F) := by
  rw [← eval₂_PS_eq_shiftPolyBT]
  congr 1
  funext v; ring

private theorem coeff_sub_C_s2z (f : PowerSeries K) (a : K) (n : ℕ) (hn : n ≠ 0) :
    PowerSeries.coeff n (f - PowerSeries.C a) = PowerSeries.coeff n f := by
  rw [map_sub, PowerSeries.coeff_C, if_neg hn, sub_zero]

/-- **Lowest coefficient at a degenerate base point.** Let two formal profiles with the same
constant term `U` satisfy the cross identity of the top pair. If `Q(·, top = c)` has no
homogeneous part of degree `< k` at `U` and the slope vanishes at `U`, then the degree-`k` part
of `Q(·, top = c)` and the linear part of the slope, evaluated at the first-order displacements,
satisfy the cross identity. -/
theorem lowestPart_degSlope (P : MvPolynomial (Vertex 4) K) (c : K) (U : Vertex 4 → K) (k : ℕ)
    (hk : ∀ m < k, homogPartBT m (shiftPolyBT U (topAt c P)) = 0)
    (hA : eval U (pderiv top4V P) = 0)
    (f g : Vertex 4 → PowerSeries K)
    (hf0 : ∀ v, PowerSeries.coeff 0 (f v) = U v) (hg0 : ∀ v, PowerSeries.coeff 0 (g v) = U v)
    (hcross : eval₂ PowerSeries.C f (killVarBT top4V P) * eval₂ PowerSeries.C g (pderiv top4V P) =
      eval₂ PowerSeries.C g (killVarBT top4V P) * eval₂ PowerSeries.C f (pderiv top4V P)) :
    eval (fun v ↦ PowerSeries.coeff 1 (f v)) (homogPartBT k (shiftPolyBT U (topAt c P))) *
        eval (fun v ↦ PowerSeries.coeff 1 (g v))
          (homogPartBT 1 (shiftPolyBT U (pderiv top4V P))) =
      eval (fun v ↦ PowerSeries.coeff 1 (g v)) (homogPartBT k (shiftPolyBT U (topAt c P))) *
        eval (fun v ↦ PowerSeries.coeff 1 (f v))
          (homogPartBT 1 (shiftPolyBT U (pderiv top4V P))) := by
  have hid : eval₂ PowerSeries.C f (topAt c P) * eval₂ PowerSeries.C g (pderiv top4V P) =
      eval₂ PowerSeries.C g (topAt c P) * eval₂ PowerSeries.C f (pderiv top4V P) := by
    simp only [topAt, eval₂_add, eval₂_mul, eval₂_C]
    linear_combination hcross
  have hA0 : ∀ m < 1, homogPartBT m (shiftPolyBT U (pderiv top4V P)) = 0 := by
    intro m hm
    obtain rfl : m = 0 := by omega
    exact homogPart_zero_shift_eq_zero _ U hA
  have hkey : ∀ (f g : Vertex 4 → PowerSeries K), (∀ v, PowerSeries.coeff 0 (f v) = U v) →
      (∀ v, PowerSeries.coeff 0 (g v) = U v) →
      PowerSeries.coeff (k + 1)
          (eval₂ PowerSeries.C f (topAt c P) * eval₂ PowerSeries.C g (pderiv top4V P)) =
        eval (fun v ↦ PowerSeries.coeff 1 (f v)) (homogPartBT k (shiftPolyBT U (topAt c P))) *
          eval (fun v ↦ PowerSeries.coeff 1 (g v))
            (homogPartBT 1 (shiftPolyBT U (pderiv top4V P))) := by
    intro f g hf0 hg0
    rw [eval₂_eq_shift_s2z _ U f hf0, eval₂_eq_shift_s2z _ U g hg0]
    have hd0 : ∀ (h : Vertex 4 → PowerSeries K), (∀ v, PowerSeries.coeff 0 (h v) = U v) →
        ∀ v, PowerSeries.coeff 0 (h v - PowerSeries.C (U v)) = 0 := by
      intro h hh v; rw [map_sub, PowerSeries.coeff_C, if_pos rfl, hh, sub_self]
    have hd1 : ∀ (h : Vertex 4 → PowerSeries K),
        (fun v ↦ PowerSeries.coeff 1 (h v - PowerSeries.C (U v))) =
          fun v ↦ PowerSeries.coeff 1 (h v) := by
      intro h; funext v; exact coeff_sub_C_s2z _ _ 1 one_ne_zero
    obtain ⟨hlowF, hkF⟩ := coeff_eval₂_PS_of_minOrder hk (hd0 f hf0)
    obtain ⟨hlowA, h1A⟩ := coeff_eval₂_PS_of_minOrder hA0 (hd0 g hg0)
    rw [hd1] at hkF h1A
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (k, 1)]
    · rw [hkF, h1A]
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij
      rcases Nat.lt_or_ge i k with hi | hi
      · rw [hlowF i hi, zero_mul]
      · have hj : j = 0 := by
          by_contra hj0
          apply hne
          simp only [Prod.mk.injEq]; omega
        rw [hj, hlowA 0 (by omega), mul_zero]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (by simp)) h
  have h1 := congrArg (PowerSeries.coeff (k + 1)) hid
  rw [hkey f g hf0 hg0, hkey g f hg0 hf0] at h1
  linear_combination h1

/-! ### Polynomial helpers -/

private theorem homogPartBT_add_s2z (k : ℕ) (p q : MvPolynomial (Vertex 4) K) :
    homogPartBT k (p + q) = homogPartBT k p + homogPartBT k q := by
  ext s
  simp only [coeff_homogPartBT, MvPolynomial.coeff_add]
  split_ifs <;> simp

private theorem homogPartBT_monomial_s2z (k : ℕ) (s : Vertex 4 →₀ ℕ) (c : K) :
    homogPartBT k (monomial s c) = if s.sum (fun _ e ↦ e) = k then monomial s c else 0 := by
  ext t
  rw [coeff_homogPartBT, coeff_monomial]
  by_cases hst : s = t
  · subst hst; split_ifs <;> simp_all
  · split_ifs <;> simp_all [coeff_monomial]

/-- A homogeneous part of degree `k` scales with the `k`-th power. -/
theorem eval_smul_homogPartBT (k : ℕ) (G : MvPolynomial (Vertex 4) K) (s : K)
    (w : Vertex 4 → K) :
    eval (fun v ↦ s * w v) (homogPartBT k G) = s ^ k * eval w (homogPartBT k G) := by
  induction G using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [homogPartBT_monomial_s2z]
    split_ifs with h
    · simp only [eval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      rw [← h]; simp only [Finsupp.sum]; ring
    · simp
  | add p q hp hq => rw [homogPartBT_add_s2z, map_add, map_add, hp, hq]; ring

private theorem homogPartBT_C_mul_s2z (k : ℕ) (c : K) (p : MvPolynomial (Vertex 4) K) :
    homogPartBT k (C c * p) = C c * homogPartBT k p := by
  ext s
  simp only [coeff_homogPartBT, coeff_C_mul]
  split_ifs <;> simp

/-- `Q(·, top = c)` at the base `U`: shift and homogeneous parts are affine in `c`. -/
theorem homogPart_topAt_eq (Q : MvPolynomial (Vertex 4) K) (U : Vertex 4 → K) (c : K) (k : ℕ) :
    homogPartBT k (shiftPolyBT U (topAt c Q)) =
      homogPartBT k (shiftPolyBT U (topAt 0 Q)) +
        C c * homogPartBT k (shiftPolyBT U (pderiv top4V Q)) := by
  have h : topAt c Q = topAt 0 Q + C c * pderiv top4V Q := by
    simp only [topAt, map_zero, zero_mul, add_zero]
  rw [h, ← homogPartBT_C_mul_s2z, ← homogPartBT_add_s2z]
  congr 1
  unfold shiftPolyBT
  rw [eval₂_add, eval₂_mul, eval₂_C]

/-- The degree-`k` parts of `Q(·, top = c)` at `U` do not see the top entry. -/
theorem eval_homogPart_topAt_update [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (c : K) (U w : Vertex 4 → K) (k : ℕ) :
    eval w (homogPartBT k (shiftPolyBT U (topAt c Q))) =
      eval (update w top4V 0) (homogPartBT k (shiftPolyBT U (topAt c Q))) := by
  have hpoly : path2R2 (topAt c Q) U w 0 =
      path2R2 (topAt c Q) (update U top4V 0) (update w top4V 0) 0 := by
    refine Polynomial.funext fun ε ↦ ?_
    rw [eval_path2R2, eval_path2R2]
    set P : Vertex 4 → K := fun v ↦ U v + ε * w v + ε ^ 2 * (0 : Vertex 4 → K) v with hP
    have h2 : (fun v ↦ update U top4V 0 v + ε * update w top4V 0 v +
        ε ^ 2 * (0 : Vertex 4 → K) v) = update P top4V 0 := by
      funext v
      by_cases hv : v = top4V
      · subst hv; simp
      · simp [hv, hP]
    rw [h2, ← eval_topAt_update_top hMA c P (P top4V), update_eq_self]
  calc eval w (homogPartBT k (shiftPolyBT U (topAt c Q)))
      = (path2R2 (topAt c Q) U w 0).coeff k := (coeff_path2R2_eq_eval_homogPartBT _ _ _ _).symm
    _ = (path2R2 (topAt c Q) (update U top4V 0) (update w top4V 0) 0).coeff k := by rw [hpoly]
    _ = eval (update w top4V 0) (homogPartBT k (shiftPolyBT (update U top4V 0) (topAt c Q))) :=
        coeff_path2R2_eq_eval_homogPartBT _ _ _ _
    _ = _ := by rw [shiftPolyBT_topAt_update_top hMA c U 0]

/-- A polynomial whose shifted homogeneous parts all vanish is zero. -/
theorem eq_zero_of_homogPart_shift (F : MvPolynomial (Vertex 4) K) (U : Vertex 4 → K)
    (h : ∀ k, homogPartBT k (shiftPolyBT U F) = 0) : F = 0 := by
  by_contra hF
  obtain ⟨d, hd⟩ := exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U hF)
  exact hd (h d)

/-- The linear part of a function vanishing at `U` is its gradient. -/
theorem eval_homogPart_one (F : MvPolynomial (Vertex 4) K) (U : Vertex 4 → K) (hF : eval U F = 0)
    (w : Vertex 4 → K) :
    eval w (homogPartBT 1 (shiftPolyBT U F)) = ∑ v, eval U (pderiv v F) * w v := by
  have hvan : ∀ m < 1, homogPartBT m (shiftPolyBT U F) = 0 := by
    intro m hm
    obtain rfl : m = 0 := by omega
    exact homogPart_zero_shift_eq_zero _ U hF
  rw [← (coeff_linSer_of_minOrder U w F hvan).2, coeff_one_linSer]

/-! ### The first-order displacement of the upper faces -/

/-- The first-order displacement of upper face `i` along `b + ε η` when all lower faces of `b`
are regular: `η` at the entries seen directly, the derivative
`−(M_m A_m − B_m N_m) / A_m²` of the lower solve at the weight-3 slot of lower face `m`. -/
def tauUp (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (η : Vertex 5 → K) (i : Fin 5)
    (v : Vertex 4) : K :=
  if Cube.weight (Fin.insertNth i true v) < 4 then η (Fin.insertNth i true v)
  else if Cube.weight (Fin.insertNth i true v) = 4 then
    -(offM Q b η (missCoord (Fin.insertNth i true v)) *
          eval (lower4 b (missCoord (Fin.insertNth i true v))) (pderiv top4V Q) -
        eval (lower4 b (missCoord (Fin.insertNth i true v))) (killVarBT top4V Q) *
          offN Q b η (missCoord (Fin.insertNth i true v))) /
      eval (lower4 b (missCoord (Fin.insertNth i true v))) (pderiv top4V Q) ^ 2
  else 0

theorem tauUp_lin (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (η Δ : Vertex 5 → K)
    (s : K) (i : Fin 5) (v : Vertex 4) :
    tauUp Q b (fun S ↦ η S + s * Δ S) i v = tauUp Q b η i v + s * tauUp Q b Δ i v := by
  unfold tauUp
  rw [offN_lin, offM_lin]
  split_ifs <;> ring

theorem tauUp_zero (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (i : Fin 5)
    (v : Vertex 4) : tauUp Q b (fun _ ↦ 0) i v = 0 := by
  have h := tauUp_lin Q b (fun _ ↦ 0) (fun _ ↦ 0) 1 i v
  simp only [mul_zero, add_zero, one_mul] at h
  linear_combination -h

theorem tauUp_smul (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (y : Vertex 5 → K)
    (s : K) (i : Fin 5) (v : Vertex 4) :
    tauUp Q b (fun S ↦ s * y S) i v = s * tauUp Q b y i v := by
  have h := tauUp_lin Q b (fun _ ↦ 0) y s i v
  simp only [zero_add] at h
  rw [h, tauUp_zero, zero_add]

theorem tauUp_top (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (η : Vertex 5 → K)
    (i : Fin 5) : tauUp Q b η i top4V = 0 := by
  have h5 : Cube.weight (Fin.insertNth i true top4V : Vertex 5) = 5 := by revert i; decide
  unfold tauUp
  rw [h5]
  simp

private theorem coeff_one_neg_mul_inv_s2z (a bb : PowerSeries K) (ha : PowerSeries.coeff 0 a ≠ 0) :
    PowerSeries.coeff 1 (-bb * a⁻¹) =
      -(PowerSeries.coeff 1 bb * PowerSeries.coeff 0 a -
          PowerSeries.coeff 0 bb * PowerSeries.coeff 1 a) / PowerSeries.coeff 0 a ^ 2 := by
  have hc : PowerSeries.constantCoeff a ≠ 0 := by
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hinv := PowerSeries.mul_inv_cancel a hc
  have h0 : PowerSeries.coeff 0 a⁻¹ = (PowerSeries.coeff 0 a)⁻¹ := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have h1 := congrArg (PowerSeries.coeff 1) hinv
  rw [coeff_one_mul_s2z, h0, PowerSeries.coeff_one, if_neg one_ne_zero] at h1
  rw [coeff_one_mul_s2z, h0, map_neg, map_neg]
  have hi1 : PowerSeries.coeff 1 a⁻¹ = -PowerSeries.coeff 1 a / PowerSeries.coeff 0 a ^ 2 := by
    field_simp
    field_simp at h1
    linear_combination h1
  rw [hi1]
  field_simp
  ring

/-- The `ε`-coefficient of the upper profile along `b + ε η` is `tauUp` when all lower faces of
`b` are regular. -/
theorem coeff_one_upSer (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (hreg : ∀ m, eval (lower4 b m) (pderiv top4V Q) ≠ 0) (η : Vertex 5 → K) (i : Fin 5)
    (v : Vertex 4) :
    PowerSeries.coeff 1 (poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i v) =
      tauUp Q b η i v := by
  by_cases h4 : Cube.weight (Fin.insertNth i true v : Vertex 5) = 4
  · unfold poleUpSer tauUp
    rw [dif_neg (by omega), if_pos h4, if_neg (by omega), if_pos h4]
    set m := missCoord (Fin.insertNth i true v)
    have hnot : ¬ offInd Q b m := hreg m
    have hA : offQA Q b η m = offSA Q b η m := by unfold offQA; rw [if_neg hnot]
    have hB : offQB Q b η m = offSB Q b η m := by unfold offQB; rw [if_neg hnot]
    rw [hA, hB, coeff_one_neg_mul_inv_s2z _ _ (by rw [offSA, coeff_zero_linSer]; exact hreg m)]
    rw [offSA, offSB, coeff_zero_linSer, coeff_zero_linSer, coeff_one_linSer, coeff_one_linSer]
    rfl
  · rw [coeff_one_offUpSer Q b η i v h4]
    unfold upVel tauUp
    split_ifs <;> rfl

/-- The value of the regular lower solve on face `m`. -/
def lowVal (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (m : Fin 5) : K :=
  -eval (lower4 b m) (killVarBT top4V Q) / eval (lower4 b m) (pderiv top4V Q)

/-! ### The theorem -/

/-- **Theorem S2Z (degenerate upper faces).** Let `Q` be multiaffine with all cross polynomials
zero, and `b` initial data of the five-cube whose lower faces are regular and whose upper faces
all sit at one common zero `U` of the top pair. Let `L` be the linear part of `∂_top Q` at `U`.
If (NP) some direction `η₁` has all five upper slopes `L(τ_i η₁)` nonzero, (SURJ) one
displacement map `τ_{i₀}` reaches every direction off the top, and (SUM) the kernels of the `τ_i`
span all directions, then `Q(·, top = c) = 0` for some `c`. -/
theorem topAt_eq_zero_of_degUpper [Infinite K] [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0)
    (b : InitialData 4 K) (hreg : ∀ m, eval (lower4 b m) (pderiv top4V Q) ≠ 0)
    (U : Vertex 4 → K) (hU : ∀ i, upLimB b (lowVal Q b) i = U)
    (hA : eval U (pderiv top4V Q) = 0) (hB : eval U (killVarBT top4V Q) = 0)
    (hNP : ∃ η₁ : Vertex 5 → K, ∀ i,
      eval (tauUp Q b η₁ i) (homogPartBT 1 (shiftPolyBT U (pderiv top4V Q))) ≠ 0)
    (hSURJ : ∃ i₀ : Fin 5, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q b η i₀ v = w v)
    (hSUM : ∀ x : Vertex 5 → K, ∃ μ : Fin 5 → Vertex 5 → K,
      (∀ j v, tauUp Q b (μ j) j v = 0) ∧ ∀ S, ∑ j, μ j S = x S) :
    ∃ c : K, topAt c Q = 0 := by
  classical
  obtain ⟨η₁, hη₁⟩ := hNP
  set L := homogPartBT 1 (shiftPolyBT U (pderiv top4V Q)) with hL
  set H : K → ℕ → MvPolynomial (Vertex 4) K := fun c k ↦ homogPartBT k (shiftPolyBT U (topAt c Q))
    with hH
  -- the upper profiles
  set f : (Vertex 5 → K) → Fin 5 → Vertex 4 → PowerSeries K :=
    fun η i ↦ poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i with hf
  have hlim : ∀ η, offLim Q b η = lowVal Q b := by
    intro η; funext m; unfold offLim lowVal; rw [if_neg (show ¬ offInd Q b m from hreg m)]
  have hf0 : ∀ η i v, PowerSeries.coeff 0 (f η i v) = U v := by
    intro η i v
    have h := congrFun (coeff_zero_offUpSer Q b η i) v
    simp only [hf] at h ⊢
    rw [h, hlim, hU]
  have hf1 : ∀ η i, (fun v ↦ PowerSeries.coeff 1 (f η i v)) = tauUp Q b η i := by
    intro η i; funext v; exact coeff_one_upSer Q b hreg η i v
  have hser : ∀ η i l, eval₂ PowerSeries.C (f η i) (killVarBT top4V Q) *
        eval₂ PowerSeries.C (f η l) (pderiv top4V Q) =
      eval₂ PowerSeries.C (f η l) (killVarBT top4V Q) *
        eval₂ PowerSeries.C (f η i) (pderiv top4V Q) := by
    intro η i l
    exact off_series_cross hMA hcross b (fun m hm ↦ absurd hm (hreg m)) η
      (fun m hm ↦ absurd hm (hreg m)) i l
  -- linearity of the slopes
  have hℓlin : ∀ j (x y : Vertex 5 → K) (s : K),
      eval (tauUp Q b (fun S ↦ x S + s * y S) j) L =
        eval (tauUp Q b x j) L + s * eval (tauUp Q b y j) L := by
    intro j x y s
    rw [hL, eval_homogPart_one _ U hA, eval_homogPart_one _ U hA, eval_homogPart_one _ U hA,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [tauUp_lin]; ring
  -- order 0
  have hH0 : ∀ c, H c 0 = 0 := by
    intro c
    apply homogPart_zero_shift_eq_zero
    simp only [topAt, map_add, map_mul, eval_C, hA, hB, mul_zero, add_zero]
  -- the transfer step at order `k`
  have hstep : ∀ c k, (∀ m < k, H c m = 0) →
      ∃ ρ : K, ∀ i η, eval (tauUp Q b η i) (H c k) = ρ * eval (tauUp Q b η i) L := by
    intro c k hk
    refine transfer_core (fun i η ↦ eval (tauUp Q b η i) (H c k))
      (fun i η ↦ eval (tauUp Q b η i) L) (fun j y ↦ ∀ v, tauUp Q b y j v = 0)
      hℓlin ?_ ?_ ?_ hSUM η₁ hη₁ ?_
    · intro a a' η
      have h := lowestPart_degSlope Q c U k hk hA (f η a) (f η a') (hf0 η a) (hf0 η a')
        (hser η a a')
      rw [hf1, hf1] at h
      exact h
    · intro j x y hy
      have hτ : tauUp Q b (fun S ↦ x S + y S) j = tauUp Q b x j := by
        funext v
        have h := tauUp_lin Q b x y 1 j v
        simp only [one_mul] at h
        rw [h, hy v, add_zero]
      exact ⟨by simp only [hτ], by simp only [hτ]⟩
    · intro j s y hy v
      rw [tauUp_smul, hy v, mul_zero]
    · intro i x y
      refine ⟨path2R2 (H c k) (tauUp Q b x i) (tauUp Q b y i) 0, fun s ↦ ?_⟩
      rw [eval_path2R2]
      exact congrArg (fun w ↦ eval w (H c k)) (funext fun v ↦ by rw [tauUp_lin]; simp)
  -- vanishing of a part that vanishes on every displacement
  obtain ⟨i₀, hSURJ₀⟩ := hSURJ
  have hvanish : ∀ c k, (∀ η, eval (tauUp Q b η i₀) (H c k) = 0) → H c k = 0 := by
    intro c k h
    refine MvPolynomial.funext fun w ↦ ?_
    rw [map_zero, hH]
    simp only
    rw [eval_homogPart_topAt_update hMA c U w k]
    obtain ⟨η, hη⟩ := hSURJ₀ (update w top4V 0)
    have heq : tauUp Q b η i₀ = update w top4V 0 := by
      funext v
      by_cases hv : v = top4V
      · subst hv; rw [tauUp_top, update_self]
      · exact hη v hv
    rw [← heq]
    exact h η
  -- order 1 fixes the constant
  obtain ⟨ρ, hρ⟩ := hstep 0 1 (fun m hm ↦ by obtain rfl : m = 0 := (by omega); exact hH0 0)
  set c' : K := -ρ with hc'
  have hH1 : H c' 1 = 0 := by
    apply hvanish
    intro η
    have h := hρ i₀ η
    simp only [hH] at h ⊢
    rw [homogPart_topAt_eq Q U c' 1, map_add, map_mul, eval_C, h, ← hL, hc']
    ring
  -- all higher orders
  have hall : ∀ k, ∀ m ≤ k, H c' m = 0 := by
    intro k
    induction k with
    | zero => intro m hm; obtain rfl : m = 0 := (by omega); exact hH0 c'
    | succ k ih =>
      intro m hm
      rcases Nat.lt_or_ge m (k + 1) with hlt | hge
      · exact ih m (by omega)
      have hmk : m = k + 1 := by omega
      subst hmk
      rcases Nat.eq_zero_or_pos k with hk0 | hkpos
      · subst hk0; exact hH1
      obtain ⟨ρ', hρ'⟩ := hstep c' (k + 1) (fun m hm ↦ ih m (by omega))
      -- homogeneity forces `ρ' = 0`
      have h2 : ∀ i, tauUp Q b (fun S ↦ 2 * η₁ S) i = fun v ↦ 2 * tauUp Q b η₁ i v := by
        intro i; funext v; exact tauUp_smul Q b η₁ 2 i v
      have hA2 := hρ' 0 (fun S ↦ 2 * η₁ S)
      rw [h2, eval_smul_homogPartBT, eval_smul_homogPartBT, hρ' 0 η₁] at hA2
      have hne : ((2 : K) ^ (k + 1) - 2) ≠ 0 := by
        have h4 : (2 : ℕ) ^ (k + 1) ≠ 2 := by
          have : 2 ^ 2 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        intro h0
        apply h4
        exact_mod_cast (sub_eq_zero.mp h0)
      have hρ0 : ρ' = 0 := by
        have h3 : ρ' * eval (tauUp Q b η₁ 0) L * ((2 : K) ^ (k + 1) - 2) = 0 := by
          rw [pow_one] at hA2; linear_combination hA2
        rcases mul_eq_zero.mp h3 with h | h
        · exact (mul_eq_zero.mp h).resolve_right (hη₁ 0)
        · exact absurd h hne
      apply hvanish
      intro η
      rw [hρ' i₀ η, hρ0, zero_mul]
  exact ⟨c', eq_zero_of_homogPart_shift _ U fun k ↦ hall k k le_rfl⟩

/-- `Q(·, top = c) = 0` is impossible for an all-degree candidate (irreducible, full support). -/
theorem false_of_topAt_eq_zero {Q : MvPolynomial (Vertex 4) K} (hC : AllDegCandidate Q) (c : K)
    (hFc : topAt c Q = 0) : False := by
  have hMA := hC.multiAffine
  have hdec := eq_killVarBT_add_X_mul_pderiv (hMA top4V)
  have hkill : killVarBT top4V Q = -(C c * pderiv top4V Q) := by
    unfold topAt at hFc; linear_combination hFc
  have hQ : Q = (X top4V - C c) * pderiv top4V Q := by
    calc Q = killVarBT top4V Q + X top4V * pderiv top4V Q := hdec
      _ = (X top4V - C c) * pderiv top4V Q := by rw [hkill]; ring
  rcases hC.irreducible.isUnit_or_isUnit hQ with hu | hu
  · obtain ⟨w, hw⟩ := hu.exists_right_inv
    have h := congrArg (MvPolynomial.eval (fun _ ↦ c)) hw
    simp at h
  · obtain ⟨r, -, hr⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced).mp hu
    have hdeg0 : Q.degreeOf bot4V = 0 := by
      rw [hQ, hr]
      have h1 := degreeOf_mul_le bot4V (X top4V - C c : MvPolynomial (Vertex 4) K) (C r)
      have h2 := degreeOf_sub_le bot4V (X top4V : MvPolynomial (Vertex 4) K) (C c)
      have h3 : (X top4V : MvPolynomial (Vertex 4) K).degreeOf bot4V = 0 :=
        MvPolynomial.degreeOf_X_of_ne (by decide)
      rw [h3, degreeOf_C] at h2
      rw [degreeOf_C] at h1
      omega
    exact (MvPolynomial.mem_vars_iff_degreeOf_ne_zero.mp (hC.fullSupport bot4V)) hdeg0

/-- **Theorem S2Z for a BHCC candidate.** For an all-degree candidate (irreducible, full support,
`Consistent5`) there is no five-cube datum with regular lower faces, upper faces at one common
zero of the top pair, and first-order data satisfying (NP), (SURJ), (SUM). -/
theorem false_of_degUpper [Infinite K] [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q)
    (b : InitialData 4 K) (hreg : ∀ m, eval (lower4 b m) (pderiv top4V Q) ≠ 0)
    (U : Vertex 4 → K) (hU : ∀ i, upLimB b (lowVal Q b) i = U)
    (hA : eval U (pderiv top4V Q) = 0) (hB : eval U (killVarBT top4V Q) = 0)
    (hNP : ∃ η₁ : Vertex 5 → K, ∀ i,
      eval (tauUp Q b η₁ i) (homogPartBT 1 (shiftPolyBT U (pderiv top4V Q))) ≠ 0)
    (hSURJ : ∃ i₀ : Fin 5, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q b η i₀ v = w v)
    (hSUM : ∀ x : Vertex 5 → K, ∃ μ : Fin 5 → Vertex 5 → K,
      (∀ j v, tauUp Q b (μ j) j v = 0) ∧ ∀ S, ∑ j, μ j S = x S) : False := by
  have hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0 := fun i l ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hC.multiAffine) hC.consistent i l
  obtain ⟨c, hc⟩ := topAt_eq_zero_of_degUpper hC.multiAffine hcross b hreg U hU hA hB hNP hSURJ hSUM
  exact false_of_topAt_eq_zero hC c hc

/-- **The conditions never hold together** (Corollary 5 of round
`o1-s2z-degenerate-upper-20261201`, draft 1). If (NP), (SURJ), (SUM) held, then
`Q = (X_top − c)·∂_top Q`, every lower solve would be the constant `c`, and the weight-3 entries of
every `τ_i` would vanish, contradicting (SURJ). No irreducibility is used: for every multiaffine `Q`
with all cross polynomials zero, the data of such a configuration lie in the failure set. -/
theorem not_degUpper_of_cross [Infinite K] [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0)
    (b : InitialData 4 K) (hreg : ∀ m, eval (lower4 b m) (pderiv top4V Q) ≠ 0)
    (U : Vertex 4 → K) (hU : ∀ i, upLimB b (lowVal Q b) i = U)
    (hA : eval U (pderiv top4V Q) = 0) (hB : eval U (killVarBT top4V Q) = 0) :
    ¬ ((∃ η₁ : Vertex 5 → K, ∀ i,
        eval (tauUp Q b η₁ i) (homogPartBT 1 (shiftPolyBT U (pderiv top4V Q))) ≠ 0) ∧
      (∃ i₀ : Fin 5, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
        ∀ v, v ≠ top4V → tauUp Q b η i₀ v = w v) ∧
      ∀ x : Vertex 5 → K, ∃ μ : Fin 5 → Vertex 5 → K,
        (∀ j v, tauUp Q b (μ j) j v = 0) ∧ ∀ S, ∑ j, μ j S = x S) := by
  rintro ⟨hNP, hSURJ, hSUM⟩
  obtain ⟨c, hc⟩ := topAt_eq_zero_of_degUpper hMA hcross b hreg U hU hA hB hNP hSURJ hSUM
  have hkill : killVarBT top4V Q = -(C c * pderiv top4V Q) := by
    unfold topAt at hc; linear_combination hc
  have hv3 : lagW3 (0 : Fin 4) ≠ top4V := by decide
  obtain ⟨i₀, hSURJ₀⟩ := hSURJ
  have hw4all : ∀ j : Fin 5,
      Cube.weight (Fin.insertNth j true (lagW3 (0 : Fin 4)) : Vertex 5) = 4 := by decide
  have hw4 := hw4all i₀
  obtain ⟨η, hη⟩ := hSURJ₀ (Pi.single (lagW3 0) 1)
  have h1 := hη (lagW3 0) hv3
  rw [Pi.single_eq_same] at h1
  set m := missCoord (Fin.insertNth i₀ true (lagW3 (0 : Fin 4)))
  have hM : offM Q b η m = -c * offN Q b η m := by
    unfold offM offN
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [hkill, map_neg, pderiv_C_mul, map_neg, map_mul, eval_C]
    ring
  have hB0 : eval (lower4 b m) (killVarBT top4V Q) = -c * eval (lower4 b m) (pderiv top4V Q) := by
    rw [hkill, map_neg, map_mul, eval_C]; ring
  unfold tauUp at h1
  rw [if_neg (by omega), if_pos hw4, hM, hB0] at h1
  have : (-(-c * offN Q b η m * eval (lower4 b m) (pderiv top4V Q) -
      -c * eval (lower4 b m) (pderiv top4V Q) * offN Q b η m) /
      eval (lower4 b m) (pderiv top4V Q) ^ 2 : K) = 0 := by
    rw [div_eq_zero_iff]; left; ring
  rw [this] at h1
  exact zero_ne_one h1

/-! ### Instantiation in S2: layered data off the pole -/

/-- The conditions (NP), (SURJ), (SUM) of Theorem S2Z at data `b` with upper base point `U`. -/
def DegUpperGen (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (U : Vertex 4 → K) : Prop :=
  (∃ η₁ : Vertex 5 → K, ∀ i,
      eval (tauUp Q b η₁ i) (homogPartBT 1 (shiftPolyBT U (pderiv top4V Q))) ≠ 0) ∧
    (∃ i₀ : Fin 5, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q b η i₀ v = w v) ∧
    ∀ x : Vertex 5 → K, ∃ μ : Fin 5 → Vertex 5 → K,
      (∀ j v, tauUp Q b (μ j) j v = 0) ∧ ∀ S, ∑ j, μ j S = x S

/-- The layered five-cube data `(x₀; x₁⁵; x₂¹⁰; x₃¹⁰)`. -/
def layB (x₀ x₁ x₂ x₃ : K) : InitialData 4 K := w3PerturbInit x₀ x₁ x₂ x₃ (0 : Edge5 → K) 0

/-- The degenerate diagonal point `(x₁; x₂⁴; x₃⁶; φ⁴)`, `φ = −β/α (x₁, x₂, x₃)`. -/
def layU (Q : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ x₃ : K) : Vertex 4 → K :=
  topProfile x₁ x₂ x₃ (fun _ ↦ x4Val Q ![x₀, x₁, x₂, x₃]) 0

private theorem lower4_top_s2z (σ : InitialData 4 K) (j : Fin 5) : lower4 σ j top4V = 0 := by
  have hw4 : Cube.weight (Fin.insertNth j false top4V : Vertex 5) = 4 := by revert j; decide
  simp [lower4, ext0, hw4]

private theorem lower4_layB (x₀ x₁ x₂ x₃ : K) (m : Fin 5) :
    lower4 (layB x₀ x₁ x₂ x₃) m = topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 := by
  funext v
  by_cases hv : v = top4V
  · subst hv; rw [lower4_top_s2z, topProfile_top4V]
  · rw [layB, lower4_w3PerturbInit_of_ne_top _ _ _ _ _ _ m hv]
    simp

private theorem eval_layer_A {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (a b c t : K) : eval (topProfile a b c (fun _ ↦ t) 0) (pderiv top4V Q) =
      eval ![a, b, c, t] (allDegA Q) := by
  rw [← eval_topA]; exact (eval_diag_topA_topB_eq_allDeg hMA a b c t).1

private theorem eval_layer_B {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (a b c t : K) : eval (topProfile a b c (fun _ ↦ t) 0) (killVarBT top4V Q) =
      eval ![a, b, c, t] (allDegB Q) := by
  rw [eval_killVarBT, topProfile_update_top4V, ← eval_topB]
  exact (eval_diag_topA_topB_eq_allDeg hMA a b c t).2

private theorem eval_allDegA_s2z (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegA P) =
      eval ![x₁, x₂, t] (allDegAlpha P) * x₀ + eval ![x₁, x₂, t] (allDegGamma P) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]
  rfl

private theorem eval_allDegB_s2z (P : MvPolynomial (Vertex 4) K) (x₀ x₁ x₂ t : K) :
    eval ![x₀, x₁, x₂, t] (allDegB P) =
      eval ![x₁, x₂, t] (allDegBeta P) * x₀ + eval ![x₁, x₂, t] (allDegDelta P) := by
  have hs : ((![x₀, x₁, x₂, t] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, t] := by
    funext i; fin_cases i <;> rfl
  simp only [allDegB, map_add, map_mul, eval_rename, eval_X, hs]
  rfl

private theorem wt_ins_true_s2z (k : Fin 5) (v : Vertex 4) :
    Cube.weight (Fin.insertNth k true v : Vertex 5) = Cube.weight v + 1 := by
  revert k v; decide

private theorem upLimB_layB (x₀ x₁ x₂ x₃ φ : K) (i : Fin 5) :
    upLimB (layB x₀ x₁ x₂ x₃) (fun _ ↦ φ) i = topProfile x₁ x₂ x₃ (fun _ ↦ φ) 0 := by
  funext v
  have hw := wt_ins_true_s2z i v
  have hle := Cube.CountingCompletion.weight_le v
  unfold upLimB topProfile
  rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 ∨
      Cube.weight v = 4 by omega) with h | h | h | h | h
  · rw [dif_pos (by omega)]; simp [layB, w3PerturbInit, hw, h]
  · rw [dif_pos (by omega)]; simp [layB, w3PerturbInit, hw, h]
  · rw [dif_pos (by omega)]; simp [layB, w3PerturbInit, hw, h]
  · rw [dif_neg (by omega), if_pos (by omega)]; simp [h]
  · rw [dif_neg (by omega), if_neg (by omega)]; simp [h]

/-- **S2 at layered data off the pole.** For an all-degree candidate in S2
(`clearedA1 = clearedB1 = 0`, `allDegDisc = 0`), at every `(x₀, x₁, x₂, x₃)` with
`α(x₁, x₂, x₃) ≠ 0` and lower slope `A(x₀, x₁, x₂, x₃) ≠ 0`, the first-order data at the layered
five-cube data violate (NP), (SURJ) or (SUM). -/
theorem not_degUpperGen_of_S2 [Infinite K] [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q) (hΔ : allDegDisc Q = 0) (hA1 : clearedA1 Q = 0)
    (hB1 : clearedB1 Q = 0) (x₀ x₁ x₂ x₃ : K) (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0) :
    ¬ DegUpperGen Q (layB x₀ x₁ x₂ x₃) (layU Q x₀ x₁ x₂ x₃) := by
  rintro ⟨hNP, hSURJ, hSUM⟩
  have hMA := hC.multiAffine
  set x : Fin 4 → K := ![x₀, x₁, x₂, x₃] with hx
  set φ := x4Val Q x with hφ
  have hreg : ∀ m, eval (lower4 (layB x₀ x₁ x₂ x₃) m) (pderiv top4V Q) ≠ 0 := by
    intro m; rw [lower4_layB, eval_layer_A hMA]; exact hN
  have hlow : lowVal Q (layB x₀ x₁ x₂ x₃) = fun _ ↦ φ := by
    funext m
    unfold lowVal
    rw [lower4_layB, eval_layer_A hMA, eval_layer_B hMA]
    have hN' := hN
    rw [eval_allDegA_s2z] at hN' ⊢
    rw [eval_allDegB_s2z, hφ, x4Val]
    have hd : eval ![x₁, x₂, x₃] (allDegDisc Q) = 0 := by rw [hΔ, map_zero]
    simp only [allDegDisc, map_sub, map_mul] at hd
    show _ = -eval ![x₁, x₂, x₃] (allDegBeta Q) / eval ![x₁, x₂, x₃] (allDegAlpha Q)
    rw [div_eq_div_iff hN' hα]
    linear_combination (-1 : K) * hd
  have hU : ∀ i, upLimB (layB x₀ x₁ x₂ x₃) (lowVal Q (layB x₀ x₁ x₂ x₃)) i =
      layU Q x₀ x₁ x₂ x₃ := by
    intro i; rw [hlow, upLimB_layB]; rfl
  have hmid : midTriple x = ![x₁, x₂, x₃] := by
    funext i; fin_cases i <;> rfl
  have hshift : shift4Val Q x = ![x₁, x₂, x₃, φ] := rfl
  have hαm : eval (midTriple x) (allDegAlpha Q) ≠ 0 := by rw [hmid]; exact hα
  have hAU : eval (layU Q x₀ x₁ x₂ x₃) (pderiv top4V Q) = 0 := by
    have h := eval_clearedA1 Q x hαm
    rw [hA1, map_zero, hshift] at h
    unfold layU
    rw [eval_layer_A hMA]
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hαm)
  have hBU : eval (layU Q x₀ x₁ x₂ x₃) (killVarBT top4V Q) = 0 := by
    have h := eval_clearedB1 Q x hαm
    rw [hB1, map_zero, hshift] at h
    unfold layU
    rw [eval_layer_B hMA]
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hαm)
  exact false_of_degUpper hC (layB x₀ x₁ x₂ x₃) hreg (layU Q x₀ x₁ x₂ x₃) hU hAU hBU hNP hSURJ
    hSUM

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
