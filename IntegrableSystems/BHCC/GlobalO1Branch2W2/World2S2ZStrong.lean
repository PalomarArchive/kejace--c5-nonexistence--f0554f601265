module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZDegUpper

/-!
# World II, Subcase S2: Strong degenerate-upper theorem (`S2Z-Strong`, no `(NP)`)

Eliminates hypothesis `(NP)` and the order-1 assumption `a = 1` from
`World2S2ZDegUpper.topAt_eq_zero_of_degUpper` / `not_degUpperGen_of_S2`, and proves an explicit
diagonal `(SURJ_all)` certificate at layered data:

* `transfer_core_poly`: generalizes `transfer_core` from linear `ℓ_j` to polynomial `ℓ_j` along
  lines (using finite polynomial root sets in place of single affine zeros).
* `lowestPart_degSlope_order`: generalizes `lowestPart_degSlope` from slope vanishing order `1`
  to arbitrary vanishing order `a ≥ 1`.
* `topAt_eq_zero_of_degUpper_noNP`, `false_of_degUpper_noNP`, `not_degUpper_noNP_of_cross`,
  `not_degUpperGen_noNP_of_S2`: if `∂_top Q ≠ 0`, `SURJ_all` holds at all five upper faces, and
  `(SUM)` holds, then `(NP)` at the minimal vanishing order `a ≥ 1` of `∂_top Q` at `U` is
  automatic over an infinite field, yielding `Q(·, top = c) = 0` and a contradiction — with **no
  `(NP)` hypothesis and no dependence on `∇(∂_top Q)(U)`**.
* `surjAll_of_w3_ne_zero`: at layered data `layB x₀ x₁ x₂ x₃`, if all four weight-3 entries of
  `G = ∇(topAt φ Q)(W_low)` are nonzero, then `SURJ_all` holds unconditionally (explicit diagonal
  solution on the 4 triple vertices missing `{i, m}`).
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

/-! ### 1. Polynomial-line `transfer_core_poly` and arbitrary-order `lowestPart_degSlope_order` -/

/-- **Transfer core for polynomial `ℓ_j`.** Same conclusion as `transfer_core`, requiring only
that each `ℓ_j` is polynomial along lines (not necessarily linear). -/
theorem transfer_core_poly [Infinite K] (p ℓ : Fin 5 → (Vertex 5 → K) → K)
    (Z : Fin 5 → (Vertex 5 → K) → Prop)
    (hid : ∀ a b x, p a x * ℓ b x = p b x * ℓ a x)
    (hinv : ∀ j (x y : Vertex 5 → K), Z j y →
      p j (fun S ↦ x S + y S) = p j x ∧ ℓ j (fun S ↦ x S + y S) = ℓ j x)
    (hZsmul : ∀ j (s : K) (y : Vertex 5 → K), Z j y → Z j (fun S ↦ s * y S))
    (hsum : ∀ x : Vertex 5 → K, ∃ μ : Fin 5 → Vertex 5 → K, (∀ j, Z j (μ j)) ∧
      ∀ S, ∑ j, μ j S = x S)
    (η₁ : Vertex 5 → K) (hgood : ∀ j, ℓ j η₁ ≠ 0)
    (hpoly : ∀ i (x y : Vertex 5 → K), ∃ g : Polynomial K, ∀ s : K,
      g.eval s = p i (fun S ↦ x S + s * y S))
    (hℓpoly : ∀ j (x y : Vertex 5 → K), ∃ q : Polynomial K, ∀ s : K,
      q.eval s = ℓ j (fun S ↦ x S + s * y S)) :
    ∃ ρ : K, ∀ i x, p i x = ρ * ℓ i x := by
  classical
  set ρ : K := p 0 η₁ / ℓ 0 η₁ with hρ
  refine ⟨ρ, fun i x ↦ ?_⟩
  set p' : Fin 5 → (Vertex 5 → K) → K := fun a y ↦ p a y - ρ * ℓ a y with hp'
  have hid' : ∀ a b y, p' a y * ℓ b y = p' b y * ℓ a y := by
    intro a b y; simp only [hp']; linear_combination hid a b y
  have h1 : ∀ a, p' a η₁ = 0 := by
    intro a
    have h := hid a 0 η₁
    simp only [hp', hρ]
    field_simp [hgood 0]
    linear_combination h
  obtain ⟨μ, hμZ, hμsum⟩ := hsum (fun S ↦ x S - η₁ S)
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
    intro S; simp only [part]; rw [← hμsum S]; congr 1
  have hpart0 : ∀ S, part 0 S = 0 := by intro S; simp [part]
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
  -- Finite bad set from the roots of the 5 univariate polynomials `s ↦ ℓ j (pt s j.val)`
  choose q_step hq_step using fun j : Fin 5 ↦ hℓpoly j η₁ (part j.val)
  have hq_ne : ∀ j : Fin 5, q_step j ≠ 0 := by
    intro j h0
    have hev := hq_step j 0
    rw [h0, Polynomial.eval_zero] at hev
    have hpt0 : (fun S ↦ η₁ S + 0 * part j.val S) = η₁ := by funext S; ring
    rw [hpt0] at hev
    exact hgood j hev.symm
  let bad : Finset K := Finset.univ.biUnion fun j : Fin 5 ↦ (q_step j).roots.toFinset
  have hgoods : ∀ s, s ∉ bad → ∀ (n : ℕ) (hn : n < 5), ℓ ⟨n, hn⟩ (pt s n) ≠ 0 := by
    intro s hs n hn h0
    apply hs
    refine Finset.mem_biUnion.mpr ⟨⟨n, hn⟩, Finset.mem_univ _, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hq_ne ⟨n, hn⟩), Polynomial.IsRoot,
      hq_step ⟨n, hn⟩ s]
    exact h0
  obtain ⟨g, hg⟩ := hpoly i η₁ (fun S ↦ x S - η₁ S)
  obtain ⟨q_i, hq_i⟩ := hℓpoly i η₁ (fun S ↦ x S - η₁ S)
  set g' : Polynomial K := g - Polynomial.C ρ * q_i with hg'
  have hline : ∀ s : K, pt s 5 = fun S ↦ η₁ S + s * (x S - η₁ S) := by
    intro s; funext S; simp only [pt]; rw [hpart5]
  have hg'eval : ∀ s : K, g'.eval s = p' i (pt s 5) := by
    intro s
    rw [hline, hg', Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hg, hq_i]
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
  have hx : pt 1 5 = x := by rw [hline]; funext S; ring
  rw [hx] at hfin
  simp only [hp'] at hfin
  linear_combination -hfin

/-- **Lowest coefficient at a degenerate base point of arbitrary slope order `a`.** -/
theorem lowestPart_degSlope_order (P : MvPolynomial (Vertex 4) K) (c : K) (U : Vertex 4 → K)
    (k a : ℕ)
    (hk : ∀ m < k, homogPartBT m (shiftPolyBT U (topAt c P)) = 0)
    (ha : ∀ m < a, homogPartBT m (shiftPolyBT U (pderiv top4V P)) = 0)
    (f g : Vertex 4 → PowerSeries K)
    (hf0 : ∀ v, PowerSeries.coeff 0 (f v) = U v) (hg0 : ∀ v, PowerSeries.coeff 0 (g v) = U v)
    (hcross : eval₂ PowerSeries.C f (killVarBT top4V P) * eval₂ PowerSeries.C g (pderiv top4V P) =
      eval₂ PowerSeries.C g (killVarBT top4V P) * eval₂ PowerSeries.C f (pderiv top4V P)) :
    eval (fun v ↦ PowerSeries.coeff 1 (f v)) (homogPartBT k (shiftPolyBT U (topAt c P))) *
        eval (fun v ↦ PowerSeries.coeff 1 (g v))
          (homogPartBT a (shiftPolyBT U (pderiv top4V P))) =
      eval (fun v ↦ PowerSeries.coeff 1 (g v)) (homogPartBT k (shiftPolyBT U (topAt c P))) *
        eval (fun v ↦ PowerSeries.coeff 1 (f v))
          (homogPartBT a (shiftPolyBT U (pderiv top4V P))) := by
  have hid : eval₂ PowerSeries.C f (topAt c P) * eval₂ PowerSeries.C g (pderiv top4V P) =
      eval₂ PowerSeries.C g (topAt c P) * eval₂ PowerSeries.C f (pderiv top4V P) := by
    simp only [topAt, eval₂_add, eval₂_mul, eval₂_C]
    linear_combination hcross
  have hkey : ∀ (f g : Vertex 4 → PowerSeries K), (∀ v, PowerSeries.coeff 0 (f v) = U v) →
      (∀ v, PowerSeries.coeff 0 (g v) = U v) →
      PowerSeries.coeff (k + a)
          (eval₂ PowerSeries.C f (topAt c P) * eval₂ PowerSeries.C g (pderiv top4V P)) =
        eval (fun v ↦ PowerSeries.coeff 1 (f v)) (homogPartBT k (shiftPolyBT U (topAt c P))) *
          eval (fun v ↦ PowerSeries.coeff 1 (g v))
            (homogPartBT a (shiftPolyBT U (pderiv top4V P))) := by
    intro f g hf0 hg0
    have hsh (F : MvPolynomial (Vertex 4) K) (h : Vertex 4 → PowerSeries K)
        (hh : ∀ v, PowerSeries.coeff 0 (h v) = U v) :
        eval₂ PowerSeries.C h F =
          eval₂ PowerSeries.C (fun v ↦ h v - PowerSeries.C (U v)) (shiftPolyBT U F) := by
      rw [← eval₂_PS_eq_shiftPolyBT]; congr 1; funext v; ring
    rw [hsh _ f hf0, hsh _ g hg0]
    have hd0 (h : Vertex 4 → PowerSeries K) (hh : ∀ v, PowerSeries.coeff 0 (h v) = U v) :
        ∀ v, PowerSeries.coeff 0 (h v - PowerSeries.C (U v)) = 0 := by
      intro v; rw [map_sub, PowerSeries.coeff_C, ite_eq_left rfl, hh, sub_self]
    have hd1 (h : Vertex 4 → PowerSeries K) :
        (fun v ↦ PowerSeries.coeff 1 (h v - PowerSeries.C (U v))) =
          fun v ↦ PowerSeries.coeff 1 (h v) := by
      funext v; rw [map_sub, PowerSeries.coeff_C, ite_eq_right one_ne_zero, sub_zero]
    obtain ⟨hlowF, hkF⟩ := coeff_eval₂_PS_of_minOrder hk (hd0 f hf0)
    obtain ⟨hlowA, haA⟩ := coeff_eval₂_PS_of_minOrder ha (hd0 g hg0)
    rw [hd1] at hkF haA
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (k, a)]
    · rw [hkF, haA]
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij
      rcases Nat.lt_or_ge i k with hi | hi
      · rw [hlowF i hi, zero_mul]
      · have hj : j < a := by
          by_contra hge
          apply hne
          simp only [Prod.mk.injEq]; omega
        rw [hlowA j hj, mul_zero]
    · intro h
      have hmem : (k, a) ∈ Finset.antidiagonal (k + a) := Finset.mem_antidiagonal.mpr rfl
      exact absurd hmem h
  have h1 := congrArg (PowerSeries.coeff (k + a)) hid
  rw [hkey f g hf0 hg0, hkey g f hg0 hf0] at h1
  linear_combination h1

/-! ### 2. Automatic `(NP)` from `SURJ_all` and `∂_top Q ≠ 0` -/

/-- `tauUp Q b · i v` expressed as a linear polynomial in `MvPolynomial (Vertex 5) K`. -/
def tauUpPoly (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (i : Fin 5) (v : Vertex 4) :
    MvPolynomial (Vertex 5) K :=
  ∑ S : Vertex 5, C (tauUp Q b (Pi.single S 1) i v) * X S

theorem eval_tauUpPoly (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (η : Vertex 5 → K) (i : Fin 5) (v : Vertex 4) :
    eval η (tauUpPoly Q b i v) = tauUp Q b η i v := by
  classical
  have hdecomp : η = fun T ↦ ∑ S : Vertex 5, η S * Pi.single (M := fun _ : Vertex 5 ↦ K) S 1 T := by
    funext T
    rw [Finset.sum_eq_single T]
    · simp
    · intro S _ hST; simp [Pi.single_eq_of_ne (Ne.symm hST)]
    · intro h; exact absurd (Finset.mem_univ T) h
  have hlin_sum : ∀ (s : Finset (Vertex 5)) (f : Vertex 5 → Vertex 5 → K),
      tauUp Q b (fun T ↦ ∑ S ∈ s, f S T) i v = ∑ S ∈ s, tauUp Q b (f S) i v := by
    intro s f
    induction s using Finset.induction with
    | empty => simp [tauUp_zero]
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have h1 := tauUp_lin Q b (f a) (fun T ↦ ∑ S ∈ s, f S T) 1 i v
      simp only [one_mul] at h1
      rw [h1, ih]
  unfold tauUpPoly
  rw [map_sum]
  conv_rhs => rw [hdecomp]
  rw [hlin_sum Finset.univ (fun S T ↦ η S * Pi.single (M := fun _ : Vertex 5 ↦ K) S 1 T)]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_mul, eval_C, eval_X, tauUp_smul]; ring

private theorem eval_homogPart_pderiv_top_update [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (U w : Vertex 4 → K) (a : ℕ) :
    eval w (homogPartBT a (shiftPolyBT U (pderiv top4V Q))) =
      eval (update w top4V 0) (homogPartBT a (shiftPolyBT U (pderiv top4V Q))) := by
  have h1 := eval_homogPart_topAt_update hMA 1 U w a
  have h0 := eval_homogPart_topAt_update hMA 0 U w a
  rw [homogPart_topAt_eq Q U 1 a, map_add, map_mul, eval_C, one_mul,
    map_add, map_mul, eval_C, one_mul] at h1
  linear_combination h1 - h0

/-- Over an infinite field, `SURJ_all` + `L ≠ 0` (independent of `top4V`) automatically gives a
direction `η₁` at which `L(τ_i η₁) ≠ 0` for all five faces `i`. -/
theorem exists_good_eta_of_surjAll [Infinite K] {Q : MvPolynomial (Vertex 4) K}
    (b : InitialData 4 K) {L : MvPolynomial (Vertex 4) K} (hL : L ≠ 0)
    (hLtop : ∀ w, eval w L = eval (update w top4V 0) L)
    (hSURJ_all : ∀ i : Fin 5, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q b η i v = w v) :
    ∃ η₁ : Vertex 5 → K, ∀ i : Fin 5, eval (tauUp Q b η₁ i) L ≠ 0 := by
  classical
  let P : Fin 5 → MvPolynomial (Vertex 5) K := fun i ↦ aeval (tauUpPoly Q b i) L
  have hP_eval (i : Fin 5) (η : Vertex 5 → K) : eval η (P i) = eval (tauUp Q b η i) L := by
    dsimp only [P]
    rw [eval_aeval_eq]
    exact congrArg (fun f ↦ eval f L) (funext fun v ↦ eval_tauUpPoly Q b η i v)
  have hP_ne (i : Fin 5) : P i ≠ 0 := by
    obtain ⟨w, hw⟩ := CubeType.exists_eval_ne_zero_iff.mpr hL
    obtain ⟨η, hη⟩ := hSURJ_all i (update w top4V 0)
    have hτ : tauUp Q b η i = update w top4V 0 := by
      funext v
      by_cases hv : v = top4V
      · subst hv; rw [tauUp_top, update_self]
      · exact hη v hv
    intro h0
    have hev := congrArg (MvPolynomial.eval η) h0
    rw [map_zero, hP_eval, hτ, ← hLtop w] at hev
    exact hw hev
  have hprod_ne : (∏ i : Fin 5, P i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hP_ne i
  obtain ⟨η₁, hη₁⟩ := CubeType.exists_eval_ne_zero_iff.mpr hprod_ne
  rw [map_prod] at hη₁
  refine ⟨η₁, fun i ↦ ?_⟩
  rw [← hP_eval]
  exact Finset.prod_ne_zero_iff.mp hη₁ i (Finset.mem_univ i)

/-! ### 3. Theorem S2Z-Strong (no `(NP)`, arbitrary slope vanishing order) -/

/-- **Theorem S2Z-Strong (no `(NP)`).** If `∂_top Q ≠ 0`, all five lower faces are regular, all
five upper faces land at a common zero `U` of `(∂_top Q, Q|_{top=0})`, `SURJ_all` holds at all
five faces, and `(SUM)` holds, then `Q(·, top = c) = 0` for some `c ∈ K`. -/
theorem topAt_eq_zero_of_degUpper_noNP [Infinite K] [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hMA : IsMultiAffine Q) (hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0)
    (hA_ne : pderiv top4V Q ≠ 0)
    (b : InitialData 4 K) (hreg : ∀ m, eval (lower4 b m) (pderiv top4V Q) ≠ 0)
    (U : Vertex 4 → K) (hU : ∀ i, upLimB b (lowVal Q b) i = U)
    (hA : eval U (pderiv top4V Q) = 0) (hB : eval U (killVarBT top4V Q) = 0)
    (hSURJ_all : ∀ i : Fin 5, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q b η i v = w v)
    (hSUM : ∀ x : Vertex 5 → K, ∃ μ : Fin 5 → Vertex 5 → K,
      (∀ j v, tauUp Q b (μ j) j v = 0) ∧ ∀ S, ∑ j, μ j S = x S) :
    ∃ c : K, topAt c Q = 0 := by
  classical
  have hexA : ∃ m : ℕ, homogPartBT m (shiftPolyBT U (pderiv top4V Q)) ≠ 0 :=
    exists_homogPartBT_ne_zero (shiftPolyBT_ne_zero U hA_ne)
  set a : ℕ := Nat.find hexA
  have hLa_ne : homogPartBT a (shiftPolyBT U (pderiv top4V Q)) ≠ 0 := Nat.find_spec hexA
  have hAmin : ∀ m < a, homogPartBT m (shiftPolyBT U (pderiv top4V Q)) = 0 := by
    intro m hm; by_contra hne; exact Nat.find_min hexA hm hne
  have ha_pos : 1 ≤ a := by
    by_contra h0
    have ha0 : a = 0 := by omega
    rw [ha0] at hLa_ne
    exact hLa_ne (homogPart_zero_shift_eq_zero _ U hA)
  set L := homogPartBT a (shiftPolyBT U (pderiv top4V Q)) with hL
  obtain ⟨η₁, hη₁⟩ := exists_good_eta_of_surjAll b hLa_ne
    (fun w ↦ eval_homogPart_pderiv_top_update hMA U w a) hSURJ_all
  set H : K → ℕ → MvPolynomial (Vertex 4) K := fun c k ↦ homogPartBT k (shiftPolyBT U (topAt c Q))
    with hH
  set f : (Vertex 5 → K) → Fin 5 → Vertex 4 → PowerSeries K :=
    fun η i ↦ poleUpSer (offPath b η) (offQA Q b η) (offQB Q b η) i with hf
  have hlim : ∀ η, offLim Q b η = lowVal Q b := by
    intro η; funext m; unfold offLim lowVal; rw [ite_eq_right (show ¬ offInd Q b m from hreg m)]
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
  have hH0 : ∀ c, H c 0 = 0 := by
    intro c
    apply homogPart_zero_shift_eq_zero
    simp only [topAt, map_add, map_mul, eval_C, hA, hB, mul_zero, add_zero]
  have hstep : ∀ c k, (∀ m < k, H c m = 0) →
      ∃ ρ : K, ∀ i η, eval (tauUp Q b η i) (H c k) = ρ * eval (tauUp Q b η i) L := by
    intro c k hk
    refine transfer_core_poly (fun i η ↦ eval (tauUp Q b η i) (H c k))
      (fun i η ↦ eval (tauUp Q b η i) L) (fun j y ↦ ∀ v, tauUp Q b y j v = 0)
      ?_ ?_ ?_ hSUM η₁ hη₁ ?_ ?_
    · intro i₁ i₂ η
      have h := lowestPart_degSlope_order Q c U k a hk hAmin (f η i₁) (f η i₂)
        (hf0 η i₁) (hf0 η i₂) (hser η i₁ i₂)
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
    · intro j x y
      refine ⟨path2R2 L (tauUp Q b x j) (tauUp Q b y j) 0, fun s ↦ ?_⟩
      rw [eval_path2R2]
      exact congrArg (fun w ↦ eval w L) (funext fun v ↦ by rw [tauUp_lin]; simp)
  have hvanish : ∀ c k, (∀ η, eval (tauUp Q b η 0) (H c k) = 0) → H c k = 0 := by
    intro c k h
    refine MvPolynomial.funext fun w ↦ ?_
    rw [map_zero, hH]
    simp only
    rw [eval_homogPart_topAt_update hMA c U w k]
    obtain ⟨η, hη⟩ := hSURJ_all 0 (update w top4V 0)
    have heq : tauUp Q b η 0 = update w top4V 0 := by
      funext v
      by_cases hv : v = top4V
      · subst hv; rw [tauUp_top, update_self]
      · exact hη v hv
    rw [← heq]
    exact h η
  -- Helper: whenever `k ≠ a` and `H c k = ρ · L` on `tauUp`, scaling `η₁ ↦ 2 η₁` kills `ρ`
  have hkill_ne (c : K) (k : ℕ) (hkne : k ≠ a) (hmin : ∀ m < k, H c m = 0) : H c k = 0 := by
    obtain ⟨ρ, hρ⟩ := hstep c k hmin
    have h2 : tauUp Q b (fun S ↦ 2 * η₁ S) 0 = fun v ↦ 2 * tauUp Q b η₁ 0 v := by
      funext v; exact tauUp_smul Q b η₁ 2 0 v
    have hA2 := hρ 0 (fun S ↦ 2 * η₁ S)
    rw [h2, hH, hL] at hA2
    rw [eval_smul_homogPartBT, eval_smul_homogPartBT] at hA2
    have hρ0' := hρ 0 η₁
    rw [hH, hL] at hρ0'
    rw [hρ0'] at hA2
    have hpow_ne : ((2 : K) ^ k - (2 : K) ^ a) ≠ 0 := by
      intro h0
      have heq_nat : (2 : ℕ) ^ k = (2 : ℕ) ^ a := by
        exact_mod_cast (sub_eq_zero.mp h0)
      exact hkne (Nat.pow_right_injective (by norm_num) heq_nat)
    have hρ0 : ρ = 0 := by
      have h3 : ρ * eval (tauUp Q b η₁ 0) L * ((2 : K) ^ k - (2 : K) ^ a) = 0 := by
        rw [hL]; linear_combination hA2
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hpow_ne)).resolve_right (hη₁ 0)
    apply hvanish
    intro η
    rw [hρ 0 η, hρ0, zero_mul]
  -- Phase 1: `H 0 m = 0` for all `m < a`
  have hbelow : ∀ m < a, H 0 m = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hma
      rcases Nat.eq_zero_or_pos m with rfl | hpos
      · exact hH0 0
      · exact hkill_ne 0 m (by omega) (fun r hr ↦ ih r hr (by omega))
  -- Phase 2: order `a` fixes `c' := -ρ`, killing `H c' m` for all `m ≤ a`
  obtain ⟨ρ, hρ⟩ := hstep 0 a hbelow
  set c' : K := -ρ with hc'
  have hHa : H c' a = 0 := by
    apply hvanish
    intro η
    have h := hρ 0 η
    simp only [hH] at h ⊢
    rw [homogPart_topAt_eq Q U c' a, map_add, map_mul, eval_C, h, ← hL, hc']
    ring
  have hle_a : ∀ m ≤ a, H c' m = 0 := by
    intro m hm
    rcases lt_or_eq_of_le hm with hlt | rfl
    · have hb := hbelow m hlt
      simp only [hH] at hb ⊢
      rw [homogPart_topAt_eq Q U c' m, hb, hAmin m hlt, mul_zero, add_zero]
    · exact hHa
  -- Phase 3: all orders `k > a`
  have hall : ∀ k, H c' k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases le_or_gt k a with hle | hgt
      · exact hle_a k hle
      · exact hkill_ne c' k (by omega) ih
  exact ⟨c', eq_zero_of_homogPart_shift _ U hall⟩

/-- **Theorem S2Z-Strong for an `AllDegCandidate` (no `(NP)`).** -/
theorem false_of_degUpper_noNP [Infinite K] [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q)
    (b : InitialData 4 K) (hreg : ∀ m, eval (lower4 b m) (pderiv top4V Q) ≠ 0)
    (U : Vertex 4 → K) (hU : ∀ i, upLimB b (lowVal Q b) i = U)
    (hA : eval U (pderiv top4V Q) = 0) (hB : eval U (killVarBT top4V Q) = 0)
    (hSURJ_all : ∀ i : Fin 5, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q b η i v = w v)
    (hSUM : ∀ x : Vertex 5 → K, ∃ μ : Fin 5 → Vertex 5 → K,
      (∀ j v, tauUp Q b (μ j) j v = 0) ∧ ∀ S, ∑ j, μ j S = x S) : False := by
  have hcross : ∀ i l : Fin 5, crossPoly4 (polyFn Q) i l = 0 := fun i l ↦
    crossPoly4_eq_zero_of_consistent5 (multiAffine4_polyFn hC.multiAffine) hC.consistent i l
  have hA_ne : pderiv top4V Q ≠ 0 := by
    intro h0
    have hmem : top4V ∈ Q.vars := hC.fullSupport top4V
    rw [MvPolynomial.mem_vars_iff_mem_support] at hmem
    obtain ⟨m, hm_supp, hm_pos⟩ := hmem
    have hm1 : m top4V = 1 :=
      le_antisymm (le_trans (MvPolynomial.monomial_le_degreeOf top4V hm_supp) (hC.multiAffine top4V))
        (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hm_pos))
    have hcoeff : (pderiv top4V Q).coeff (m - Finsupp.single top4V 1) = Q.coeff m := by
      rw [MvPolynomial.coeff_pderiv]
      have hadd : m - Finsupp.single top4V 1 + Finsupp.single top4V 1 = m := by
        ext v
        by_cases hv : v = top4V
        · subst hv; simp [hm1]
        · simp [hv]
      rw [hadd]
      simp [hm1]
    rw [h0] at hcoeff
    simp only [AddMonoidAlgebra.coeff_zero] at hcoeff
    exact (MvPolynomial.mem_support_iff.mp hm_supp) hcoeff.symm
  obtain ⟨c, hc⟩ := topAt_eq_zero_of_degUpper_noNP hC.multiAffine hcross hA_ne b hreg U hU hA hB
    hSURJ_all hSUM
  exact false_of_topAt_eq_zero hC c hc

/-- **S2 at layered data off the pole, without `(NP)`.** For every S2 `AllDegCandidate`, at every
`(x₀, x₁, x₂, x₃)` with `α(x₁, x₂, x₃) ≠ 0` and lower slope `A(x₀, x₁, x₂, x₃) ≠ 0`, `SURJ_all`
and `(SUM)` cannot both hold. -/
theorem not_degUpperGen_noNP_of_S2 [Infinite K] [CharZero K] {Q : MvPolynomial (Vertex 4) K}
    (hC : AllDegCandidate Q) (hΔ : allDegDisc Q = 0) (hA1 : clearedA1 Q = 0)
    (hB1 : clearedB1 Q = 0) (x₀ x₁ x₂ x₃ : K) (hα : eval ![x₁, x₂, x₃] (allDegAlpha Q) ≠ 0)
    (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0) :
    ¬ ((∀ i : Fin 5, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
          ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v) ∧
        ∀ x : Vertex 5 → K, ∃ μ : Fin 5 → Vertex 5 → K,
          (∀ j v, tauUp Q (layB x₀ x₁ x₂ x₃) (μ j) j v = 0) ∧ ∀ S, ∑ j, μ j S = x S) := by
  rintro ⟨hSURJ_all, hSUM⟩
  have hMA := hC.multiAffine
  set x : Fin 4 → K := ![x₀, x₁, x₂, x₃]
  set φ := x4Val Q x
  have hlow4 : ∀ m, lower4 (layB x₀ x₁ x₂ x₃) m = topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0 := by
    intro m; funext v
    by_cases hv : v = top4V
    · subst hv
      have hw4 : Cube.weight (Fin.insertNth m false top4V : Vertex 5) = 4 := by revert m; decide
      simp [lower4, ext0, hw4, topProfile_top4V]
    · rw [layB, lower4_w3PerturbInit_of_ne_top _ _ _ _ _ _ m hv]; simp
  have hA_lay (a b c t : K) : eval (topProfile a b c (fun _ ↦ t) 0) (pderiv top4V Q) =
      eval ![a, b, c, t] (allDegA Q) := by
    rw [← eval_topA]; exact (eval_diag_topA_topB_eq_allDeg hMA a b c t).1
  have hB_lay (a b c t : K) : eval (topProfile a b c (fun _ ↦ t) 0) (killVarBT top4V Q) =
      eval ![a, b, c, t] (allDegB Q) := by
    rw [eval_killVarBT, topProfile_update_top4V, ← eval_topB]
    exact (eval_diag_topA_topB_eq_allDeg hMA a b c t).2
  have hreg : ∀ m, eval (lower4 (layB x₀ x₁ x₂ x₃) m) (pderiv top4V Q) ≠ 0 := by
    intro m; rw [hlow4, hA_lay]; exact hN
  have hlow : lowVal Q (layB x₀ x₁ x₂ x₃) = fun _ ↦ φ := by
    funext m
    unfold lowVal
    rw [hlow4, hA_lay, hB_lay]
    have hA_eq : eval ![x₀, x₁, x₂, x₃] (allDegA Q) =
        eval ![x₁, x₂, x₃] (allDegAlpha Q) * x₀ + eval ![x₁, x₂, x₃] (allDegGamma Q) := by
      have hs : ((![x₀, x₁, x₂, x₃] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, x₃] := by
        funext i; fin_cases i <;> rfl
      simp only [allDegA, map_add, map_mul, eval_rename, eval_X, hs]; rfl
    have hB_eq : eval ![x₀, x₁, x₂, x₃] (allDegB Q) =
        eval ![x₁, x₂, x₃] (allDegBeta Q) * x₀ + eval ![x₁, x₂, x₃] (allDegDelta Q) := by
      have hs : ((![x₀, x₁, x₂, x₃] : Fin 4 → K) ∘ Fin.succ) = ![x₁, x₂, x₃] := by
        funext i; fin_cases i <;> rfl
      simp only [allDegB, map_add, map_mul, eval_rename, eval_X, hs]; rfl
    have hN' := hN
    rw [hA_eq] at hN' ⊢
    rw [hB_eq]
    have hd : eval ![x₁, x₂, x₃] (allDegDisc Q) = 0 := by rw [hΔ, map_zero]
    simp only [allDegDisc, map_sub, map_mul] at hd
    show _ = -eval ![x₁, x₂, x₃] (allDegBeta Q) / eval ![x₁, x₂, x₃] (allDegAlpha Q)
    rw [div_eq_div_iff hN' hα]
    linear_combination (-1 : K) * hd
  have hU : ∀ i, upLimB (layB x₀ x₁ x₂ x₃) (lowVal Q (layB x₀ x₁ x₂ x₃)) i =
      layU Q x₀ x₁ x₂ x₃ := by
    intro i; rw [hlow]; funext v
    have hw : Cube.weight (Fin.insertNth i true v : Vertex 5) = Cube.weight v + 1 := by
      revert i v; decide
    have hle := Cube.CountingCompletion.weight_le v
    unfold upLimB layU topProfile
    rcases (show Cube.weight v = 0 ∨ Cube.weight v = 1 ∨ Cube.weight v = 2 ∨ Cube.weight v = 3 ∨
        Cube.weight v = 4 by omega) with h | h | h | h | h
    · rw [dite_eq_left (by omega)]; simp [layB, w3PerturbInit, hw, h]
    · rw [dite_eq_left (by omega)]; simp [layB, w3PerturbInit, hw, h]
    · rw [dite_eq_left (by omega)]; simp [layB, w3PerturbInit, hw, h]
    · rw [dite_eq_right (by omega), ite_eq_left (by omega)]; simp [h, φ, x]
    · rw [dite_eq_right (by omega), ite_eq_right (by omega)]; simp [h]
  have hmid : midTriple x = ![x₁, x₂, x₃] := by funext i; fin_cases i <;> rfl
  have hαm : eval (midTriple x) (allDegAlpha Q) ≠ 0 := by rw [hmid]; exact hα
  have hAU : eval (layU Q x₀ x₁ x₂ x₃) (pderiv top4V Q) = 0 := by
    have h := eval_clearedA1 Q x hαm
    rw [hA1, map_zero] at h
    unfold layU; rw [hA_lay]
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hαm)
  have hBU : eval (layU Q x₀ x₁ x₂ x₃) (killVarBT top4V Q) = 0 := by
    have h := eval_clearedB1 Q x hαm
    rw [hB1, map_zero] at h
    unfold layU; rw [hB_lay]
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hαm)
  exact false_of_degUpper_noNP hC (layB x₀ x₁ x₂ x₃) hreg (layU Q x₀ x₁ x₂ x₃) hU hAU hBU
    hSURJ_all hSUM

/-! ### 4. Explicit diagonal `(SURJ_all)` certificate at layered data -/

/-- The weight-3 vertex of the 5-cube missing directions `i` and `m` (`i ≠ m`). -/
def tripleMiss (i m : Fin 5) : Vertex 5 := fun k ↦ decide (k ≠ i ∧ k ≠ m)

private theorem tripleMiss_ne_direct : ∀ (i m : Fin 5) (v : Vertex 4),
    Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 →
    Fin.insertNth i true v ≠ tripleMiss i m := by decide

private theorem tripleMiss_lower_iff : ∀ (i m m' : Fin 5) (v : Vertex 4),
    i ≠ m → m' ≠ i → v ≠ top4V →
    ((Fin.insertNth m' false v : Vertex 5) = tripleMiss i m ↔
      m' = m ∧ v = fun k : Fin 4 ↦ decide (Fin.succAbove m k ≠ i)) := by decide

private theorem tripleMiss_slot_wt3 : ∀ (i m : Fin 5), i ≠ m →
    Cube.weight (fun k : Fin 4 ↦ decide (Fin.succAbove m k ≠ i)) = 3 := by decide

private theorem tripleMiss_slot_ne_top : ∀ (i m : Fin 5), i ≠ m →
    (fun k : Fin 4 ↦ decide (Fin.succAbove m k ≠ i)) ≠ top4V := by decide

private theorem missCoord_w3_ne : ∀ (i : Fin 5) (v : Vertex 4),
    Cube.weight v = 3 → missCoord (Fin.insertNth i true v) ≠ i := by decide

private theorem wt_ins_true_eq : ∀ (i : Fin 5) (v : Vertex 4),
    Cube.weight (Fin.insertNth i true v : Vertex 5) = Cube.weight v + 1 := by decide

private theorem w3_eq_iff_missCoord : ∀ (i : Fin 5) (v₁ v₂ : Vertex 4),
    Cube.weight v₁ = 3 → Cube.weight v₂ = 3 →
    missCoord (Fin.insertNth i true v₁) = missCoord (Fin.insertNth i true v₂) → v₁ = v₂ := by
  decide

private theorem ins_true_removeNth : ∀ (i : Fin 5) (v : Vertex 4),
    Fin.removeNth i (Fin.insertNth i true v : Vertex 5) = v := by
  intro i v; funext k; revert i v k; decide

/-- **Explicit diagonal `(SURJ_all)` certificate at layered data.**
At layered data `b = layB x₀ x₁ x₂ x₃` with regular lower slope `A(W_low) ≠ 0` and solve
`φ = -B(W_low)/A(W_low)`, if all four weight-3 entries of `G = ∇(topAt φ Q)(W_low)` are nonzero,
then `tauUp Q b · i` is surjective onto `K¹⁵` (off `top4V`) for **all five** faces `i : Fin 5`. -/
theorem surjAll_of_w3_ne_zero {Q : MvPolynomial (Vertex 4) K} (hMA : IsMultiAffine Q)
    (x₀ x₁ x₂ x₃ : K) (hN : eval ![x₀, x₁, x₂, x₃] (allDegA Q) ≠ 0)
    (hG3 : ∀ v : Vertex 4, Cube.weight v = 3 →
      eval (topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0)
        (pderiv v (topAt (lowVal Q (layB x₀ x₁ x₂ x₃) 0) Q)) ≠ 0) :
    ∀ i : Fin 5, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q (layB x₀ x₁ x₂ x₃) η i v = w v := by
  classical
  set b := layB x₀ x₁ x₂ x₃
  set W := topProfile x₀ x₁ x₂ (fun _ ↦ x₃) 0
  have hlow4 (m : Fin 5) : lower4 b m = W := by
    funext v
    by_cases hv : v = top4V
    · subst hv
      have hw4 : Cube.weight (Fin.insertNth m false top4V : Vertex 5) = 4 := by revert m; decide
      simp [lower4, ext0, hw4, W, topProfile_top4V]
    · dsimp only [b]; rw [layB, lower4_w3PerturbInit_of_ne_top _ _ _ _ _ _ m hv]; simp [W]
  have hA_W : eval W (pderiv top4V Q) ≠ 0 := by
    rw [← eval_topA, (eval_diag_topA_topB_eq_allDeg hMA x₀ x₁ x₂ x₃).1]; exact hN
  set φ := lowVal Q b 0
  have hB_W : eval W (killVarBT top4V Q) = -φ * eval W (pderiv top4V Q) := by
    have h1 : φ = -eval W (killVarBT top4V Q) / eval W (pderiv top4V Q) := by
      simp only [φ, lowVal, hlow4 0]
    field_simp [hA_W] at h1
    linear_combination h1
  -- Evaluate `tauUp Q b (Pi.single (tripleMiss i m) 1) i v` for every `i ≠ m`
  have htau_single (i m : Fin 5) (him : i ≠ m) (v : Vertex 4) :
      tauUp Q b (Pi.single (tripleMiss i m) 1) i v =
        if Cube.weight v = 3 ∧ missCoord (Fin.insertNth i true v) = m then
          -eval W (pderiv (fun k : Fin 4 ↦ decide (Fin.succAbove m k ≠ i)) (topAt φ Q)) /
            eval W (pderiv top4V Q)
        else 0 := by
    unfold tauUp
    have hwt := wt_ins_true_eq i v
    by_cases hlt : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4
    · rw [ite_eq_left hlt, ite_eq_right (by omega), Pi.single_eq_of_ne (tripleMiss_ne_direct i m v hlt)]
    · by_cases heq4 : Cube.weight (Fin.insertNth i true v : Vertex 5) = 4
      · rw [ite_eq_right hlt, ite_eq_left heq4]
        have hv3 : Cube.weight v = 3 := by omega
        set m' := missCoord (Fin.insertNth i true v)
        have hm'i : m' ≠ i := missCoord_w3_ne i v hv3
        have hsum_eval (F : MvPolynomial (Vertex 4) K) :
            ∑ u : Vertex 4, eval (lower4 b m') (pderiv u F) *
              lowEta (Pi.single (tripleMiss i m) (1 : K)) m' u =
            if m' = m then
              eval W (pderiv (fun k : Fin 4 ↦ decide (Fin.succAbove m k ≠ i)) F)
            else 0 := by
          by_cases hm' : m' = m
          · rw [ite_eq_left hm']; subst hm'
            set u₀ : Vertex 4 := fun k : Fin 4 ↦ decide (Fin.succAbove m' k ≠ i)
            rw [Finset.sum_eq_single u₀]
            · have hu₀_ne : u₀ ≠ top4V := tripleMiss_slot_ne_top i m' him
              have hins : (Fin.insertNth m' false u₀ : Vertex 5) = tripleMiss i m' :=
                (tripleMiss_lower_iff i m' m' u₀ him hm'i hu₀_ne).mpr ⟨rfl, rfl⟩
              rw [hlow4 m']; unfold lowEta
              rw [ite_eq_right hu₀_ne, hins, Pi.single_eq_same, mul_one]
            · intro u _ hne
              unfold lowEta
              by_cases hu : u = top4V
              · rw [ite_eq_left hu, mul_zero]
              · rw [ite_eq_right hu, Pi.single_eq_of_ne]
                · ring
                · intro heq; exact hne ((tripleMiss_lower_iff i m' m' u him hm'i hu).mp heq).2
            · intro h; exact absurd (Finset.mem_univ u₀) h
          · rw [ite_eq_right hm']
            refine Finset.sum_eq_zero fun u _ ↦ ?_
            unfold lowEta
            by_cases hu : u = top4V
            · rw [ite_eq_left hu, mul_zero]
            · rw [ite_eq_right hu, Pi.single_eq_of_ne]
              · ring
              · intro heq; exact hm' ((tripleMiss_lower_iff i m m' u him hm'i hu).mp heq).1
        by_cases hm' : m' = m
        · rw [ite_eq_left ⟨hv3, hm'⟩]
          unfold offM offN
          rw [hsum_eval (killVarBT top4V Q), hsum_eval (pderiv top4V Q), ite_eq_left hm',
            ite_eq_left hm', hlow4 m', hB_W]
          have htop : eval W (pderiv (fun k : Fin 4 ↦ decide (Fin.succAbove m k ≠ i)) (topAt φ Q)) =
              eval W (pderiv (fun k : Fin 4 ↦ decide (Fin.succAbove m k ≠ i)) (killVarBT top4V Q)) +
              φ * eval W (pderiv (fun k : Fin 4 ↦ decide (Fin.succAbove m k ≠ i)) (pderiv top4V Q)) := by
            simp only [topAt, map_add, pderiv_C_mul, map_mul, eval_C]
          rw [htop]
          field_simp [hA_W]
          ring
        · rw [ite_eq_right (fun hc ↦ hm' hc.2)]
          unfold offM offN
          rw [hsum_eval (killVarBT top4V Q), hsum_eval (pderiv top4V Q), ite_eq_right hm',
            ite_eq_right hm']
          ring
      · rw [ite_eq_right hlt, ite_eq_right heq4, ite_eq_right (by omega)]
  -- Given `i` and `w`, explicitly build `η = η₀ + ∑ m ≠ i, c_m • Pi.single (tripleMiss i m) 1`
  intro i w
  let η₀ : Vertex 5 → K := fun S ↦
    if S i = true ∧ Cube.weight S < 4 then w (Fin.removeNth i S) else 0
  let diag (m : Fin 5) : K :=
    -eval W (pderiv (fun k : Fin 4 ↦ decide (Fin.succAbove m k ≠ i)) (topAt φ Q)) /
      eval W (pderiv top4V Q)
  have hdiag_ne (m : Fin 5) (hm : m ≠ i) : diag m ≠ 0 := by
    dsimp only [diag]
    exact div_ne_zero (neg_ne_zero.mpr (hG3 _ (tripleMiss_slot_wt3 i m hm.symm))) hA_W
  -- For each `m ≠ i`, pick the unique weight-3 vertex `v_m` with `missCoord (insertNth i true v_m) = m`
  let vOf (m : Fin 5) : Vertex 4 := fun k : Fin 4 ↦ decide (Fin.succAbove i k ≠ m)
  have hvOf_wt (m : Fin 5) (hm : m ≠ i) : Cube.weight (vOf m) = 3 :=
    tripleMiss_slot_wt3 m i hm
  have hvOf_miss (m : Fin 5) (hm : m ≠ i) :
      missCoord (Fin.insertNth i true (vOf m)) = m := by
    have h : ∀ a b : Fin 5, b ≠ a →
        missCoord (Fin.insertNth a true (fun k : Fin 4 ↦ decide (Fin.succAbove a k ≠ b))) = b := by
      decide
    exact h i m hm
  let c (m : Fin 5) : K := (w (vOf m) - tauUp Q b η₀ i (vOf m)) / diag m
  let η : Vertex 5 → K := fun S ↦
    η₀ S + ∑ m ∈ Finset.univ.erase i, c m * Pi.single (M := fun _ : Vertex 5 ↦ K) (tripleMiss i m) 1 S
  have htau_sum (v : Vertex 4) :
      tauUp Q b η i v = tauUp Q b η₀ i v +
        ∑ m ∈ Finset.univ.erase i, c m * tauUp Q b (Pi.single (tripleMiss i m) 1) i v := by
    have h1 := tauUp_lin Q b η₀
      (fun S ↦ ∑ m ∈ Finset.univ.erase i,
        c m * Pi.single (M := fun _ : Vertex 5 ↦ K) (tripleMiss i m) 1 S) 1 i v
    simp only [one_mul] at h1
    rw [show η = (fun S ↦ η₀ S + ∑ m ∈ Finset.univ.erase i,
      c m * Pi.single (M := fun _ : Vertex 5 ↦ K) (tripleMiss i m) 1 S) from rfl, h1]
    congr 1
    have hlin_sum : ∀ (s : Finset (Fin 5)),
        tauUp Q b (fun S ↦ ∑ m ∈ s,
            c m * Pi.single (M := fun _ : Vertex 5 ↦ K) (tripleMiss i m) 1 S) i v =
          ∑ m ∈ s, c m * tauUp Q b (Pi.single (tripleMiss i m) 1) i v := by
      intro s
      induction s using Finset.induction with
      | empty => simp [tauUp_zero]
      | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        have h2 := tauUp_lin Q b
          (fun S ↦ c a * Pi.single (M := fun _ : Vertex 5 ↦ K) (tripleMiss i a) 1 S)
          (fun S ↦ ∑ m ∈ s,
            c m * Pi.single (M := fun _ : Vertex 5 ↦ K) (tripleMiss i m) 1 S) 1 i v
        simp only [one_mul] at h2
        rw [h2, tauUp_smul, ih]
    exact hlin_sum (Finset.univ.erase i)
  refine ⟨η, fun v hv ↦ ?_⟩
  rw [htau_sum v]
  have hle := Cube.CountingCompletion.weight_le v
  have hne4 : Cube.weight v ≠ 4 := fun h4 ↦ hv (by revert v h4; decide)
  rcases lt_or_eq_of_le (show Cube.weight v ≤ 3 by omega) with hlt3 | hv3
  · -- Direct entry (`weight v < 3`)
    have hsum0 : ∑ m ∈ Finset.univ.erase i,
        c m * tauUp Q b (Pi.single (tripleMiss i m) 1) i v = 0 := by
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      rw [htau_single i m (Finset.mem_erase.mp hm).1.symm v, ite_eq_right (by omega), mul_zero]
    rw [hsum0, add_zero]
    unfold tauUp
    have hlt4 : Cube.weight (Fin.insertNth i true v : Vertex 5) < 4 := by
      rw [wt_ins_true_eq]; omega
    rw [ite_eq_left hlt4]
    simp only [η₀, Fin.insertNth_apply_same, hlt4, and_self, ↓reduceIte, ins_true_removeNth]
  · -- Weight-3 entry (`weight v = 3`)
    set m₀ := missCoord (Fin.insertNth i true v)
    have hm₀i : m₀ ≠ i := missCoord_w3_ne i v hv3
    have hv_eq : v = vOf m₀ :=
      w3_eq_iff_missCoord i v (vOf m₀) hv3 (hvOf_wt m₀ hm₀i) (hvOf_miss m₀ hm₀i).symm
    rw [Finset.sum_eq_single m₀]
    · rw [htau_single i m₀ hm₀i.symm v, ite_eq_left ⟨hv3, rfl⟩, hv_eq]
      change tauUp Q b η₀ i (vOf m₀) + (w (vOf m₀) - tauUp Q b η₀ i (vOf m₀)) / diag m₀ * diag m₀ =
        w (vOf m₀)
      rw [div_mul_cancel₀ _ (hdiag_ne m₀ hm₀i)]
      ring
    · intro m hm hne
      rw [htau_single i m (Finset.mem_erase.mp hm).1.symm v, ite_eq_right (fun hc ↦ hne hc.2.symm),
        mul_zero]
    · intro h; exact absurd (Finset.mem_erase.mpr ⟨hm₀i, Finset.mem_univ m₀⟩) h

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
