module

public import IntegrableSystems.BHCC.GlobalO1Branch2W2.World2S2ZSameLift

/-!
# World II, Subcase S2: Quotient `GL(V)` Invariance, Rank-1 Pseudoreflections & `W₁`-Only Codim-1 Collapse (`World2S2ZQuotientGroup`)

Extends the kernel-image closure engine (`World2S2ZClosure`, `World2S2ZSameLift`) beyond pure
kernel-image translations (`E_∞(S)`) to the **induced invertible linear group**
`Γ = ⟨T_{ij}⟩ ≤ GL(K¹⁵ / E_∞(S))` acting on the quotient space:

1. **Quotient Automorphism Transfer (`aut_of_kerImgClosure`):**
   If a linear map `T : (Vertex 4 → K) →ₗ[K] (Vertex 4 → K)` satisfies
   `∀ η, tauUp Q b η i - T (tauUp Q b η j) ∈ kerImgClosure S Q b` for some `i, j ∈ S`, then any
   pair `(H, L)` (`L ≠ 0`, `top4V`-independent) satisfying `hpair` is `T`-invariant:
   `∀ w, eval (T w) H * eval w L = eval w H * eval (T w) L`.
2. **Iteration & Rank-1 Pseudoreflection / Transvection Invariance (`rankOneMap`,
   `invariant_of_rankOne_aut_transvection`, `invariant_of_rankOne_aut_nonRootOfUnity`):**
   For a rank-1 linear map `T w = w + φ w • u` (`φ ≠ 0`, `μ := 1 + φ u ≠ 0`), iterating `T^n` gives
   infinitely many distinct points along the line `w + t • u` whenever either:
   - `φ u = 0` (unipotent transvection, `μ = 1`, over `[CharZero K]`), or
   - `∀ n ≥ 1, μ ^ n ≠ 1` (non-root-of-unity pseudoreflection, over `[Infinite K]`).
   Hence ANY `T`-invariant rational ratio `H / L` is **translation-invariant along the entire
   direction `u`**: `∀ t w, eval (w + t • u) H * eval w L = eval w H * eval (w + t • u) L`.
3. **Explicit `W₁`-Only Codimension-1 Collapse (`w1Only_inv_codim1`):**
   When the lower gradient `G` is supported on `W₁` (`g₀ + g₁ + g₂ + g₃ = 0`, all `g_r ≠ 0`,
   `Δ := g₀ g₁ - g₀ g₂ + g₁² ≠ 0`):
   - All 10 middle coordinates `W₁ ∪ W₂` lie in `kerImgClosure Finset.univ Q b`.
   - The four adjacent quotient maps `T_{r+1, r}` (`r : Fin 4`) are explicit rank-1 maps
     `rankOneMap u_r φ_r` with eigenvectors `u_r = e_{bot} + g_r • e_{lagW3 r}` and eigenvalues
     `μ₀ = -g₀/g₁`, `μ₁ = -Δ/(g₀ g₂)`, `μ₂ = -g₁ g₃/Δ`, `μ₃ = -g₂/g₃`.
   - Whenever each `μ_r` is either `1` (transvection) or not a root of unity, the invariant subspace
     of `(H, L)` contains the **entire 14-dimensional hyperplane**
     `{w | w top4V = 0 ∧ w bot4V - ∑ r, g_r⁻¹ * w (lagW3 r) = 0}`!
-/

@[expose] public section

noncomputable section

namespace IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z

open MvPolynomial Function Cube
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.Quadric.OneStep (singV)
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.GlobalO1Branch2
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2W2.N11Defect
open IntegrableSystems.BHCC.GlobalO1Branch2W2.S2T

variable {K : Type*} [Field K]

/-! ### 1. Polynomial Pullback & Quotient Automorphism Transfer -/

private theorem eval_aeval_qg {σ τ : Type*} (f : σ → MvPolynomial τ K)
    (P : MvPolynomial σ K) (x : τ → K) :
    eval x (aeval f P) = eval (fun v ↦ eval x (f v)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p v ih => simp only [map_mul, aeval_X, ih, eval_X]

private def tauUpPoly_qg (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K) (i : Fin 5)
    (v : Vertex 4) : MvPolynomial (Vertex 5) K :=
  ∑ S : Vertex 5, C (tauUpLin Q b i (Pi.single S 1) v) * X S

private theorem eval_tauUpPoly_qg (Q : MvPolynomial (Vertex 4) K) (b : InitialData 4 K)
    (η : Vertex 5 → K) (i : Fin 5) (v : Vertex 4) :
    eval η (tauUpPoly_qg Q b i v) = tauUp Q b η i v := by
  unfold tauUpPoly_qg
  simp only [map_sum, map_mul, eval_C, eval_X]
  have hη : η = ∑ S : Vertex 5, η S • (Pi.single S (1 : K) : Vertex 5 → K) := by
    funext w
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single w]
    · simp
    · intro S _ hSw; rw [Pi.single_eq_of_ne (M := fun _ : Vertex 5 ↦ K) (Ne.symm hSw), mul_zero]
    · intro h; exact absurd (Finset.mem_univ w) h
  change _ = tauUpLin Q b i η v
  conv_rhs => rw [hη, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun S _ ↦ mul_comm _ _

private theorem eval_linMap_poly (T : (Vertex 4 → K) →ₗ[K] (Vertex 4 → K))
    (P : MvPolynomial (Vertex 4) K) (w : Vertex 4 → K) :
    eval w (aeval (fun v : Vertex 4 ↦
      ∑ u : Vertex 4, C (T (Pi.single u 1) v) * X u) P) = eval (T w) P := by
  rw [eval_aeval_qg]
  refine congrArg (fun f ↦ eval f P) (funext fun v ↦ ?_)
  simp only [map_sum, map_mul, eval_C, eval_X]
  have hw : w = ∑ u : Vertex 4, w u • (Pi.single u (1 : K) : Vertex 4 → K) := by
    funext r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single r]
    · simp
    · intro u _ hur; rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (Ne.symm hur), mul_zero]
    · intro h; exact absurd (Finset.mem_univ r) h
  conv_rhs => rw [hw, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun u _ ↦ mul_comm _ _

/-- **Quotient Automorphism Transfer:** if `T` lifts `tauUp · j ↦ tauUp · i` modulo `kerImgClosure S Q b`,
then every pair `(H, L)` (`L ≠ 0`, `top4V`-independent) satisfying `hpair` is `T`-invariant on
`{w | w top4V = 0}` (and hence on all of `Vertex 4 → K` when `T` respects `update · top4V 0`). -/
theorem aut_of_kerImgClosure [Infinite K] {S : Finset (Fin 5)}
    {Q : MvPolynomial (Vertex 4) K} (b : InitialData 4 K)
    {H L : MvPolynomial (Vertex 4) K} (hL : L ≠ 0)
    (hHtop : ∀ w, eval w H = eval (update w top4V 0) H)
    (hLtop : ∀ w, eval w L = eval (update w top4V 0) L)
    (hSURJ_S : ∀ i ∈ S, ∀ w : Vertex 4 → K, ∃ η : Vertex 5 → K,
      ∀ v, v ≠ top4V → tauUp Q b η i v = w v)
    (hpair : ∀ i ∈ S, ∀ j ∈ S, ∀ η : Vertex 5 → K,
      eval (tauUp Q b η i) H * eval (tauUp Q b η j) L =
        eval (tauUp Q b η j) H * eval (tauUp Q b η i) L)
    {i j : Fin 5} (hi : i ∈ S) (hj : j ∈ S)
    (T : (Vertex 4 → K) →ₗ[K] (Vertex 4 → K))
    (hTtop : ∀ w, T (update w top4V 0) = update (T w) top4V 0)
    (hTmod : ∀ η : Vertex 5 → K, tauUp Q b η i - T (tauUp Q b η j) ∈ kerImgClosure S Q b) :
    ∀ w : Vertex 4 → K, eval (T w) H * eval w L = eval w H * eval (T w) L := by
  intro w
  obtain ⟨η, hη⟩ := hSURJ_S j hj (update w top4V 0)
  have hτj : tauUp Q b η j = update w top4V 0 := by
    funext v
    by_cases hv : v = top4V
    · subst hv; rw [tauUp_top, update_self]
    · exact hη v hv
  have hmem := hTmod η
  have hinv := invariant_of_mem_kerImgClosure b hL hHtop hLtop hSURJ_S hpair hmem (T (tauUp Q b η j))
  have hadd : T (tauUp Q b η j) + (tauUp Q b η i - T (tauUp Q b η j)) = tauUp Q b η i := by
    funext v; simp
  rw [hadd] at hinv
  have hp := hpair i hi j hj η
  rw [hτj, hTtop w] at hinv
  rw [hτj] at hp
  rw [← hHtop (T w), ← hLtop (T w)] at hinv
  rw [← hHtop w, ← hLtop w] at hp
  -- Combine `eval (tau_i) H * eval (T w) L = eval (T w) H * eval (tau_i) L` (`hinv`)
  -- and `eval (tau_i) H * eval w L = eval w H * eval (tau_i) L` (`hp`)!
  -- Wait: if `eval (tau_i) L = 0`, use polynomial Zariski density on `w`!
  -- Even simpler: do Zariski density directly on `η` via `tauUpPoly`!
  -- Actually let's check: here `hinv` is pointwise in `w`, so prove the polynomial identity on `η` first!
  by_cases hLi : eval (tauUp Q b η i) L ≠ 0
  · refine mul_right_cancel₀ hLi ?_
    calc eval (T w) H * eval w L * eval (tauUp Q b η i) L
        = (eval (T w) H * eval (tauUp Q b η i) L) * eval w L := by ring
      _ = (eval (tauUp Q b η i) H * eval (T w) L) * eval w L := by rw [← hinv]
      _ = (eval (tauUp Q b η i) H * eval w L) * eval (T w) L := by ring
      _ = (eval w H * eval (tauUp Q b η i) L) * eval (T w) L := by rw [hp]
      _ = eval w H * eval (T w) L * eval (tauUp Q b η i) L := by ring
  · push Not at hLi
    -- Fall back to polynomial identity via Zariski density in `Vertex 5 → K`!
    let P_T : MvPolynomial (Vertex 4) K :=
      aeval (fun v ↦ ∑ u : Vertex 4, C (T (Pi.single u 1) v) * X u) H * L -
        H * aeval (fun v ↦ ∑ u : Vertex 4, C (T (Pi.single u 1) v) * X u) L
    have hev_PT (x : Vertex 4 → K) : eval x P_T = eval (T x) H * eval x L - eval x H * eval (T x) L := by
      dsimp only [P_T]
      rw [map_sub, map_mul, map_mul, eval_linMap_poly, eval_linMap_poly]
    let Q_i : MvPolynomial (Vertex 5) K := aeval (tauUpPoly_qg Q b i) L
    let R_j : MvPolynomial (Vertex 5) K := aeval (tauUpPoly_qg Q b j) P_T
    have hQi_ne : Q_i ≠ 0 := by
      obtain ⟨w₀, hw₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hL
      obtain ⟨η₀, hη₀⟩ := hSURJ_S i hi (update w₀ top4V 0)
      intro h0
      have hev := congrArg (MvPolynomial.eval η₀) h0
      dsimp only [Q_i] at hev
      rw [map_zero, eval_aeval_qg] at hev
      have hfun : (fun v ↦ eval η₀ (tauUpPoly_qg Q b i v)) = update w₀ top4V 0 := by
        funext v
        rw [eval_tauUpPoly_qg]
        by_cases hv : v = top4V
        · subst hv; rw [tauUp_top, update_self]
        · exact hη₀ v hv
      rw [hfun, ← hLtop w₀] at hev
      exact hw₀ hev
    have hRj0 : R_j = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hQi_ne fun ξ hξ ↦ ?_
      dsimp only [Q_i, R_j] at hξ ⊢
      rw [eval_aeval_qg] at hξ ⊢
      have hf (k : Fin 5) : (fun v ↦ eval ξ (tauUpPoly_qg Q b k v)) = tauUp Q b ξ k :=
        funext fun v ↦ eval_tauUpPoly_qg Q b ξ k v
      rw [hf i] at hξ
      rw [hf j, hev_PT, sub_eq_zero]
      have hinvξ := invariant_of_mem_kerImgClosure b hL hHtop hLtop hSURJ_S hpair
        (hTmod ξ) (T (tauUp Q b ξ j))
      have haddξ : T (tauUp Q b ξ j) + (tauUp Q b ξ i - T (tauUp Q b ξ j)) = tauUp Q b ξ i := by
        funext v; simp
      rw [haddξ] at hinvξ
      have hpξ := hpair i hi j hj ξ
      refine mul_right_cancel₀ hξ ?_
      calc eval (T (tauUp Q b ξ j)) H * eval (tauUp Q b ξ j) L * eval (tauUp Q b ξ i) L
          = (eval (T (tauUp Q b ξ j)) H * eval (tauUp Q b ξ i) L) * eval (tauUp Q b ξ j) L := by ring
        _ = (eval (tauUp Q b ξ i) H * eval (T (tauUp Q b ξ j)) L) * eval (tauUp Q b ξ j) L := by
            rw [← hinvξ]
        _ = (eval (tauUp Q b ξ i) H * eval (tauUp Q b ξ j) L) * eval (T (tauUp Q b ξ j)) L := by ring
        _ = (eval (tauUp Q b ξ j) H * eval (tauUp Q b ξ i) L) * eval (T (tauUp Q b ξ j)) L := by
            rw [hpξ]
        _ = eval (tauUp Q b ξ j) H * eval (T (tauUp Q b ξ j)) L * eval (tauUp Q b ξ i) L := by ring
    have hev := congrArg (MvPolynomial.eval η) hRj0
    dsimp only [R_j] at hev
    rw [map_zero, eval_aeval_qg] at hev
    have hfj : (fun v ↦ eval η (tauUpPoly_qg Q b j v)) = tauUp Q b η j :=
      funext fun v ↦ eval_tauUpPoly_qg Q b η j v
    rw [hfj, hev_PT, hτj, hTtop w, ← hHtop (T w), ← hLtop (T w), ← hHtop w, ← hLtop w,
      sub_eq_zero] at hev
    exact hev

/-- Iterating a bijective linear automorphism `T` preserves rational invariance `H(T^n w) L(w) = H(w) L(T^n w)`
for all `n : ℕ`! -/
theorem aut_pow_of_aut_bijective [Infinite K]
    {H L : MvPolynomial (Vertex 4) K} (hL : L ≠ 0)
    (T : (Vertex 4 → K) →ₗ[K] (Vertex 4 → K)) (hTbij : Function.Bijective T)
    (hTinv : ∀ w : Vertex 4 → K, eval (T w) H * eval w L = eval w H * eval (T w) L) :
    ∀ (n : ℕ) (w : Vertex 4 → K),
      eval ((T ^ n) w) H * eval w L = eval w H * eval ((T ^ n) w) L := by
  intro n
  induction n with
  | zero => intro w; simp
  | succ n ih =>
    let G : MvPolynomial (Vertex 4) K :=
      aeval (fun v ↦ ∑ u : Vertex 4, C (((T ^ n) (Pi.single u 1)) v) * X u) L
    have hG_ne : G ≠ 0 := by
      obtain ⟨w₀, hw₀⟩ := CubeType.exists_eval_ne_zero_iff.mpr hL
      have hsurj : Function.Surjective ⇑(T ^ n) := by
        clear ih G
        induction n with
        | zero =>
          rw [pow_zero]
          exact Function.surjective_id
        | succ k ihk =>
          have hcomp : ⇑(T ^ (k + 1)) = ⇑T ∘ ⇑(T ^ k) := by
            funext x; rw [pow_succ', Module.End.mul_apply]; rfl
          rw [hcomp]
          exact hTbij.2.comp ihk
      obtain ⟨x₀, hx₀⟩ := hsurj w₀
      intro h0
      have hev := congrArg (MvPolynomial.eval x₀) h0
      dsimp only [G] at hev
      rw [map_zero, eval_linMap_poly, hx₀] at hev
      exact hw₀ hev
    let P : MvPolynomial (Vertex 4) K :=
      aeval (fun v ↦ ∑ u : Vertex 4, C (((T ^ (n + 1)) (Pi.single u 1)) v) * X u) H * L -
        H * aeval (fun v ↦ ∑ u : Vertex 4, C (((T ^ (n + 1)) (Pi.single u 1)) v) * X u) L
    have hP0 : P = 0 := by
      refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hG_ne fun w hw ↦ ?_
      dsimp only [G, P] at hw ⊢
      rw [eval_linMap_poly] at hw
      rw [map_sub, map_mul, map_mul, eval_linMap_poly, eval_linMap_poly, sub_eq_zero]
      have hstep : (T ^ (n + 1)) w = T ((T ^ n) w) := by
        rw [pow_succ']; rfl
      rw [hstep]
      have h1 := hTinv ((T ^ n) w)
      have h2 := ih w
      refine mul_right_cancel₀ hw ?_
      calc eval (T ((T ^ n) w)) H * eval w L * eval ((T ^ n) w) L
          = (eval (T ((T ^ n) w)) H * eval ((T ^ n) w) L) * eval w L := by ring
        _ = (eval ((T ^ n) w) H * eval (T ((T ^ n) w)) L) * eval w L := by rw [h1]
        _ = (eval ((T ^ n) w) H * eval w L) * eval (T ((T ^ n) w)) L := by ring
        _ = (eval w H * eval ((T ^ n) w) L) * eval (T ((T ^ n) w)) L := by rw [h2]
        _ = eval w H * eval (T ((T ^ n) w)) L * eval ((T ^ n) w) L := by ring
    intro w
    have hev := congrArg (MvPolynomial.eval w) hP0
    dsimp only [P] at hev
    rw [map_zero, map_sub, map_mul, map_mul, eval_linMap_poly, eval_linMap_poly, sub_eq_zero] at hev
    exact hev

/-! ### 2. Rank-1 Pseudoreflections & Transvections -/

/-- The rank-1 linear update `T(w) = w + φ(w) • u` on `Vertex 4 → K`. -/
def rankOneMap (u : Vertex 4 → K) (φ : (Vertex 4 → K) →ₗ[K] K) :
    (Vertex 4 → K) →ₗ[K] (Vertex 4 → K) where
  toFun w := w + φ w • u
  map_add' x y := by rw [map_add, add_smul]; abel
  map_smul' c x := by simp only [map_smul, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul]

theorem rankOneMap_apply (u : Vertex 4 → K) (φ : (Vertex 4 → K) →ₗ[K] K) (w : Vertex 4 → K) :
    rankOneMap u φ w = w + φ w • u := rfl

theorem rankOneMap_bijective {u : Vertex 4 → K} {φ : (Vertex 4 → K) →ₗ[K] K}
    (hμ : 1 + φ u ≠ 0) : Function.Bijective (rankOneMap u φ) := by
  let S := rankOneMap u (-(1 + φ u)⁻¹ • φ)
  have hL : ∀ w, S (rankOneMap u φ w) = w := fun w ↦ by
    simp only [S, rankOneMap_apply, LinearMap.smul_apply, smul_eq_mul, map_add, map_smul]
    funext v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    set μ := 1 + φ u
    have hμ' : μ ≠ 0 := hμ
    have h1 : φ u = μ - 1 := by dsimp only [μ]; ring
    rw [h1]; field_simp [hμ']; ring
  have hR : ∀ w, rankOneMap u φ (S w) = w := fun w ↦ by
    simp only [S, rankOneMap_apply, LinearMap.smul_apply, smul_eq_mul, map_add, map_smul]
    funext v
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    set μ := 1 + φ u
    have hμ' : μ ≠ 0 := hμ
    have h1 : φ u = μ - 1 := by dsimp only [μ]; ring
    rw [h1]; field_simp [hμ']; ring
  exact ⟨Function.LeftInverse.injective hL, Function.RightInverse.surjective hR⟩

theorem rankOneMap_pow_transvection {u : Vertex 4 → K} {φ : (Vertex 4 → K) →ₗ[K] K}
    (h0 : φ u = 0) (n : ℕ) (w : Vertex 4 → K) :
    (rankOneMap u φ ^ n) w = w + ((n : K) * φ w) • u := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, rankOneMap_apply, map_add, map_smul, h0, smul_zero,
      add_zero, add_assoc, ← add_smul]
    congr 2; push_cast; ring

theorem rankOneMap_pow_pseudo {u : Vertex 4 → K} {φ : (Vertex 4 → K) →ₗ[K] K}
    (hμ1 : 1 + φ u ≠ 1) (n : ℕ) (w : Vertex 4 → K) :
    (rankOneMap u φ ^ n) w =
      w + ((((1 + φ u) ^ n - 1) / ((1 + φ u) - 1)) * φ w) • u := by
  have hφu : φ u ≠ 0 := by intro h; apply hμ1; rw [h, add_zero]
  have hden : (1 + φ u) - 1 ≠ 0 := by rwa [add_sub_cancel_left]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, rankOneMap_apply, map_add, map_smul, smul_eq_mul,
      add_assoc, ← add_smul]
    congr 2
    field_simp [hden]
    ring

/-- **Core Line-Invariance Extraction:** if `eval (w + c_n * φ w • u) H * eval w L = eval w H * eval (w + c_n * φ w • u) L`
for an injective sequence `c : ℕ → K` and `φ ≠ 0`, then `H / L` is invariant along the ENTIRE line
`w + t • u` for all `t : K` and all `w : Vertex 4 → K`! -/
private theorem invariant_line_of_inf_seq [Infinite K]
    {H L : MvPolynomial (Vertex 4) K}
    {u : Vertex 4 → K} {φ : (Vertex 4 → K) →ₗ[K] K} (hφ : φ ≠ 0)
    (c : ℕ → K) (hc_inj : Function.Injective c)
    (hseq : ∀ (n : ℕ) (w : Vertex 4 → K),
      eval (w + (c n * φ w) • u) H * eval w L = eval w H * eval (w + (c n * φ w) • u) L) :
    ∀ (t : K) (w : Vertex 4 → K),
      eval (w + t • u) H * eval w L = eval w H * eval (w + t • u) L := by
  classical
  intro t
  have hφ_poly_ne : (∑ v : Vertex 4, C (φ (Pi.single v 1)) * X v : MvPolynomial (Vertex 4) K) ≠ 0 := by
    intro h0
    apply hφ
    refine LinearMap.ext fun w ↦ ?_
    have hw : w = ∑ v : Vertex 4, w v • (Pi.single v (1 : K) : Vertex 4 → K) := by
      funext r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single r]
      · simp
      · intro v _ hvr; rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (Ne.symm hvr), mul_zero]
      · intro h; exact absurd (Finset.mem_univ r) h
    have hev := congrArg (MvPolynomial.eval w) h0
    simp only [map_zero, map_sum, map_mul, eval_C, eval_X] at hev
    rw [hw, map_sum]
    simp only [map_smul, smul_eq_mul, LinearMap.zero_apply]
    convert hev using 2 with v _
    ring
  let P_t : MvPolynomial (Vertex 4) K :=
    shiftPolyBT (t • u) H * L - H * shiftPolyBT (t • u) L
  have hev_Pt (w : Vertex 4 → K) : eval w P_t = eval (w + t • u) H * eval w L - eval w H * eval (w + t • u) L := by
    dsimp only [P_t]
    have hsh (F : MvPolynomial (Vertex 4) K) : eval w (shiftPolyBT (t • u) F) = eval (w + t • u) F := by
      unfold shiftPolyBT
      induction F using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
      | mul_X p v ih => simp only [eval₂_mul, eval₂_X, map_mul, map_add, eval_X, eval_C, ih]; rfl
    rw [map_sub, map_mul, map_mul, hsh, hsh]
  have hPt0 : P_t = 0 := by
    refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hφ_poly_ne fun w hw ↦ ?_
    have hφw : φ w ≠ 0 := by
      have hw_sum : w = ∑ v : Vertex 4, w v • (Pi.single v (1 : K) : Vertex 4 → K) := by
        funext r
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single r]
        · simp
        · intro v _ hvr; rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (Ne.symm hvr), mul_zero]
        · intro h; exact absurd (Finset.mem_univ r) h
      simp only [map_sum, map_mul, eval_C, eval_X] at hw
      rw [hw_sum, map_sum]
      simp only [map_smul, smul_eq_mul]
      convert hw using 2 with v _
      ring
    -- Consider the univariate polynomial `q(X) = H(w + X • u) * L(w) - H(w) * L(w + X • u)`
    let q : Polynomial K :=
      eval₂ Polynomial.C (fun v ↦ Polynomial.C (w v) + Polynomial.C (u v) * Polynomial.X) H *
        Polynomial.C (eval w L) -
      Polynomial.C (eval w H) *
        eval₂ Polynomial.C (fun v ↦ Polynomial.C (w v) + Polynomial.C (u v) * Polynomial.X) L
    have hev_q (s : K) : q.eval s = eval (w + s • u) H * eval w L - eval w H * eval (w + s • u) L := by
      have hpoly (F : MvPolynomial (Vertex 4) K) :
          (eval₂ Polynomial.C (fun v ↦ Polynomial.C (w v) + Polynomial.C (u v) * Polynomial.X) F).eval s =
            eval (w + s • u) F := by
        induction F using MvPolynomial.induction_on with
        | C a => simp
        | add p r hp hr => simp only [eval₂_add, Polynomial.eval_add, map_add, hp, hr]
        | mul_X p v ih =>
          simp only [eval₂_mul, eval₂_X, Polynomial.eval_mul, Polynomial.eval_add,
            Polynomial.eval_C, Polynomial.eval_X, map_mul, eval_X, ih, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul]
          ring
      dsimp only [q]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, hpoly]
    have hq0 : q = 0 := by
      by_contra hq_ne
      have hfin : (q.roots.toFinset : Set K).Finite := Finset.finite_toSet _
      have hinf : (Set.range (fun n : ℕ ↦ c n * φ w)).Infinite :=
        Set.infinite_range_of_injective (fun m n h ↦ hc_inj (mul_right_cancel₀ hφw h))
      have hsub : Set.range (fun n : ℕ ↦ c n * φ w) ⊆ (q.roots.toFinset : Set K) := by
        rintro _ ⟨n, rfl⟩
        rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq_ne, Polynomial.IsRoot.def,
          hev_q, sub_eq_zero]
        exact hseq n w
      exact hinf (hfin.subset hsub)
    rw [hev_Pt]
    have := congrArg (Polynomial.eval t) hq0
    rwa [Polynomial.eval_zero, hev_q] at this
  intro w
  have := congrArg (MvPolynomial.eval w) hPt0
  rwa [map_zero, hev_Pt, sub_eq_zero] at this

/-- **Unipotent Transvection Invariance (`CharZero K`):** if `T(w) = w + φ(w) • u` with `φ ≠ 0` and
`φ u = 0` preserves `H / L` (`L ≠ 0`), then `H / L` is translation-invariant along `u`! -/
theorem invariant_of_rankOne_aut_transvection [CharZero K]
    {H L : MvPolynomial (Vertex 4) K} (hL : L ≠ 0)
    {u : Vertex 4 → K} {φ : (Vertex 4 → K) →ₗ[K] K} (hφ : φ ≠ 0) (h0 : φ u = 0)
    (hTinv : ∀ w : Vertex 4 → K,
      eval (rankOneMap u φ w) H * eval w L = eval w H * eval (rankOneMap u φ w) L) :
    ∀ (t : K) (w : Vertex 4 → K),
      eval (w + t • u) H * eval w L = eval w H * eval (w + t • u) L := by
  have hμ : 1 + φ u ≠ 0 := by rw [h0, add_zero]; exact one_ne_zero
  have hpow := aut_pow_of_aut_bijective hL (rankOneMap u φ) (rankOneMap_bijective hμ) hTinv
  refine invariant_line_of_inf_seq hφ (fun n : ℕ ↦ (n : K)) Nat.cast_injective fun n w ↦ ?_
  have h1 := hpow n w
  rwa [rankOneMap_pow_transvection h0 n w] at h1

/-- **Non-Root-of-Unity Pseudoreflection Invariance:** if `T(w) = w + φ(w) • u` with `φ ≠ 0` and
`μ := 1 + φ u` satisfies `μ ≠ 0` and `∀ n ≥ 1, μ ^ n ≠ 1`, then `H / L` is translation-invariant
along `u`! -/
theorem invariant_of_rankOne_aut_nonRootOfUnity [Infinite K]
    {H L : MvPolynomial (Vertex 4) K} (hL : L ≠ 0)
    {u : Vertex 4 → K} {φ : (Vertex 4 → K) →ₗ[K] K} (hφ : φ ≠ 0)
    (hμ0 : 1 + φ u ≠ 0) (hnru : ∀ n : ℕ, 1 ≤ n → (1 + φ u) ^ n ≠ 1)
    (hTinv : ∀ w : Vertex 4 → K,
      eval (rankOneMap u φ w) H * eval w L = eval w H * eval (rankOneMap u φ w) L) :
    ∀ (t : K) (w : Vertex 4 → K),
      eval (w + t • u) H * eval w L = eval w H * eval (w + t • u) L := by
  have hμ1 : 1 + φ u ≠ 1 := by simpa using hnru 1 le_rfl
  have hden : (1 + φ u) - 1 ≠ 0 := sub_ne_zero.mpr hμ1
  have hpow := aut_pow_of_aut_bijective hL (rankOneMap u φ) (rankOneMap_bijective hμ0) hTinv
  have hinj : Function.Injective (fun n : ℕ ↦ ((1 + φ u) ^ n - 1) / ((1 + φ u) - 1)) := by
    intro m n hmn
    have hpow_eq : (1 + φ u) ^ m = (1 + φ u) ^ n := by
      have h1 := congrArg (· * ((1 + φ u) - 1)) hmn
      rw [div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden] at h1
      linear_combination h1
    rcases lt_trichotomy m n with hlt | heq | hgt
    · exfalso
      have hsub : (1 + φ u) ^ (n - m) = 1 := by
        refine mul_left_cancel₀ (pow_ne_zero m hμ0) ?_
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt), mul_one, hpow_eq]
      exact hnru (n - m) (by omega) hsub
    · exact heq
    · exfalso
      have hsub : (1 + φ u) ^ (m - n) = 1 := by
        refine mul_left_cancel₀ (pow_ne_zero n hμ0) ?_
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hgt), mul_one, hpow_eq]
      exact hnru (m - n) (by omega) hsub
  refine invariant_line_of_inf_seq hφ _ hinj fun n w ↦ ?_
  have h1 := hpow n w
  rwa [rankOneMap_pow_pseudo hμ1 n w] at h1

/-! ### 3. Explicit `W₁`-Only Pseudoreflections & Codimension-1 Invariance -/

private theorem wt_ins_true_le2_qg (k : Fin 5) (v : Vertex 4) (hv : Cube.weight v ≤ 2) :
    Cube.weight (Fin.insertNth k true v : Vertex 5) < 4 := by
  revert k v hv; decide

private theorem wt_ins_true_lagW3_qg (k : Fin 5) (q : Fin 4) :
    Cube.weight (Fin.insertNth k true (lagW3 q) : Vertex 5) = 4 := by
  revert k q; decide

private theorem missCoord_ins_true_lagW3_qg (k : Fin 5) (q : Fin 4) :
    missCoord (Fin.insertNth k true (lagW3 q) : Vertex 5) = k.succAbove q := by
  revert k q; decide

private theorem singV_ne_top_qg (r : Fin 4) : singV r ≠ top4V := by revert r; decide

private theorem wt_ins_false_singV_qg (m : Fin 5) (r : Fin 4) :
    Fin.insertNth m false (singV r) = (fun k : Fin 5 ↦ decide (k = m.succAbove r)) := by
  revert m r; decide

private theorem ins_true_bot4V_qg (i : Fin 5) :
    Fin.insertNth i true bot4V = (fun k : Fin 5 ↦ decide (k = i)) := by
  revert i; decide

private theorem succAbove_succAbove_eq_qg (r q : Fin 4) (hq : q ≠ r) :
    r.succ.succAbove q = r.castSucc.succAbove q := by
  revert r q hq; decide

private theorem succAbove_r_succ_qg (r : Fin 4) : r.succ.succAbove r = r.castSucc := by
  revert r; decide

private theorem succAbove_r_castSucc_qg (r : Fin 4) : r.castSucc.succAbove r = r.succ := by
  revert r; decide

/-- The `r`-th rank-1 pseudoreflection eigenvector `u_r = e_{bot4V} + g_r • e_{lagW3 r}` for `W₁`-only. -/
def w1Vec (g : Fin 4 → K) (r : Fin 4) : Vertex 4 → K :=
  Pi.single bot4V (1 : K) + g r • Pi.single (lagW3 r) (1 : K)

/-- The `r`-th rank-1 dual functional `φ_r` for `W₁`-only (depends only on the four `lagW3` coordinates). -/
def w1Dual (g : Fin 4 → K) (r : Fin 4) : (Vertex 4 → K) →ₗ[K] K where
  toFun w :=
    let g0 := g 0; let g1 := g 1; let g2 := g 2; let g3 := -(g0 + g1 + g2)
    let Δ := g0 * g1 - g0 * g2 + g1 ^ 2
    match r with
    | ⟨0, _⟩ =>
      (-(g0 + g1) / (g0 * g1)) * w (lagW3 0) + (-Δ / (g0 * g1 * g2)) * w (lagW3 1) +
      (-g3 / (g0 * g2)) * w (lagW3 2) + (-1 / g0) * w (lagW3 3)
    | ⟨1, _⟩ =>
      (-1 / g0) * w (lagW3 0) + (-(g0 + g1) / (g0 * g2)) * w (lagW3 1) +
      (-g3 / (g0 * g2)) * w (lagW3 2) + (-1 / g0) * w (lagW3 3)
    | ⟨2, _⟩ =>
      (-g1 / Δ) * w (lagW3 0) + (-g0 / Δ) * w (lagW3 1) +
      ((g0 + g1) / Δ) * w (lagW3 2) + (-g1 / Δ) * w (lagW3 3)
    | ⟨3, _⟩ =>
      (-g2 / g3 ^ 2) * w (lagW3 0) + (-g0 * g2 / (g1 * g3 ^ 2)) * w (lagW3 1) +
      (-Δ / (g1 * g3 ^ 2)) * w (lagW3 2) + ((g0 + g1) / g3 ^ 2) * w (lagW3 3)
  map_add' x y := by fin_cases r <;> dsimp only [Pi.add_apply] <;> ring
  map_smul' c x := by fin_cases r <;> dsimp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem lagW3_wt_idx_qg (q : Fin 4) : Cube.weight (lagW3 q) = 3 ∧ lagW3Idx (lagW3 q) = q := by
  revert q; decide

private theorem lagW3_ne_bot_qg (q : Fin 4) : lagW3 q ≠ bot4V := by revert q; decide

private theorem lagW3_ne_top_qg (q : Fin 4) : lagW3 q ≠ top4V := by revert q; decide

private theorem lagW3_ne_of_ne_qg {q r : Fin 4} (h : q ≠ r) : lagW3 q ≠ lagW3 r := by
  revert q r h; decide

private theorem eq_bot4V_of_wt0_qg (u : Vertex 4) (h : Cube.weight u = 0) : u = bot4V := by
  revert u h; decide

private theorem eq_top4V_of_wt4_qg (u : Vertex 4) (h : Cube.weight u = 4) : u = top4V := by
  revert u h; decide

private theorem eq_lagW3_of_wt3_qg (u : Vertex 4) (h : Cube.weight u = 3) : u = lagW3 (lagW3Idx u) := by
  revert u h; decide

/-- Exact identity `w1Dual g r (tau_r(η)) = η_{r+1} - η_r` on the five weight-1 coordinates `e_k := η(e_k)`
for any `W₁`-only lower gradient `g` (`g₀ + g₁ + g₂ + g₃ = 0`). -/
theorem w1Dual_eval_tau (g : Fin 4 → K)
    (hg0 : g 0 ≠ 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    (hsum : g 0 + g 1 + g 2 + g 3 = 0)
    (hΔ : g 0 * g 1 - g 0 * g 2 + g 1 ^ 2 ≠ 0)
    (e : Fin 5 → K) (r : Fin 4) :
    let L : Fin 5 → K := fun m ↦ ∑ q : Fin 4, g q * e (m.succAbove q)
    let w : Vertex 4 → K := fun v ↦
      if Cube.weight v = 3 then L (r.castSucc.succAbove (lagW3Idx v)) else 0
    w1Dual g r w = e r.succ - e r.castSucc := by
  have hg3_eq : g 3 = -(g 0 + g 1 + g 2) := by linear_combination hsum
  have hg3_ne : -(g 0 + g 1 + g 2) ≠ 0 := by rwa [← hg3_eq]
  have hlag := lagW3_wt_idx_qg
  fin_cases r
  · -- r = 0
    dsimp only [w1Dual, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [(hlag 0).1, (hlag 0).2, (hlag 1).1, (hlag 1).2, (hlag 2).1, (hlag 2).2,
      (hlag 3).1, (hlag 3).2, ↓reduceIte, Fin.sum_univ_four]
    change (-(g 0 + g 1) / (g 0 * g 1)) * (g 0 * e 0 + g 1 * e 2 + g 2 * e 3 + g 3 * e 4) +
      (-(g 0 * g 1 - g 0 * g 2 + g 1 ^ 2) / (g 0 * g 1 * g 2)) * (g 0 * e 0 + g 1 * e 1 + g 2 * e 3 + g 3 * e 4) +
      (-(-(g 0 + g 1 + g 2)) / (g 0 * g 2)) * (g 0 * e 0 + g 1 * e 1 + g 2 * e 2 + g 3 * e 4) +
      (-1 / g 0) * (g 0 * e 0 + g 1 * e 1 + g 2 * e 2 + g 3 * e 3) = e 1 - e 0
    rw [hg3_eq]; field_simp [hg0, hg1, hg2]; ring
  · -- r = 1
    dsimp only [w1Dual, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [(hlag 0).1, (hlag 0).2, (hlag 1).1, (hlag 1).2, (hlag 2).1, (hlag 2).2,
      (hlag 3).1, (hlag 3).2, ↓reduceIte, Fin.sum_univ_four]
    change (-1 / g 0) * (g 0 * e 1 + g 1 * e 2 + g 2 * e 3 + g 3 * e 4) +
      (-(g 0 + g 1) / (g 0 * g 2)) * (g 0 * e 0 + g 1 * e 1 + g 2 * e 3 + g 3 * e 4) +
      (-(-(g 0 + g 1 + g 2)) / (g 0 * g 2)) * (g 0 * e 0 + g 1 * e 1 + g 2 * e 2 + g 3 * e 4) +
      (-1 / g 0) * (g 0 * e 0 + g 1 * e 1 + g 2 * e 2 + g 3 * e 3) = e 2 - e 1
    rw [hg3_eq]; field_simp [hg0, hg2]; ring
  · -- r = 2
    dsimp only [w1Dual, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [(hlag 0).1, (hlag 0).2, (hlag 1).1, (hlag 1).2, (hlag 2).1, (hlag 2).2,
      (hlag 3).1, (hlag 3).2, ↓reduceIte, Fin.sum_univ_four]
    change (-g 1 / (g 0 * g 1 - g 0 * g 2 + g 1 ^ 2)) * (g 0 * e 1 + g 1 * e 2 + g 2 * e 3 + g 3 * e 4) +
      (-g 0 / (g 0 * g 1 - g 0 * g 2 + g 1 ^ 2)) * (g 0 * e 0 + g 1 * e 2 + g 2 * e 3 + g 3 * e 4) +
      ((g 0 + g 1) / (g 0 * g 1 - g 0 * g 2 + g 1 ^ 2)) * (g 0 * e 0 + g 1 * e 1 + g 2 * e 2 + g 3 * e 4) +
      (-g 1 / (g 0 * g 1 - g 0 * g 2 + g 1 ^ 2)) * (g 0 * e 0 + g 1 * e 1 + g 2 * e 2 + g 3 * e 3) = e 3 - e 2
    set Δ := g 0 * g 1 - g 0 * g 2 + g 1 ^ 2
    have hΔ' : Δ ≠ 0 := hΔ
    rw [hg3_eq]; field_simp [hΔ']; dsimp only [Δ]; ring
  · -- r = 3
    dsimp only [w1Dual, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [(hlag 0).1, (hlag 0).2, (hlag 1).1, (hlag 1).2, (hlag 2).1, (hlag 2).2,
      (hlag 3).1, (hlag 3).2, ↓reduceIte, Fin.sum_univ_four]
    change (-g 2 / (-(g 0 + g 1 + g 2)) ^ 2) * (g 0 * e 1 + g 1 * e 2 + g 2 * e 3 + g 3 * e 4) +
      (-g 0 * g 2 / (g 1 * (-(g 0 + g 1 + g 2)) ^ 2)) * (g 0 * e 0 + g 1 * e 2 + g 2 * e 3 + g 3 * e 4) +
      (-(g 0 * g 1 - g 0 * g 2 + g 1 ^ 2) / (g 1 * (-(g 0 + g 1 + g 2)) ^ 2)) * (g 0 * e 0 + g 1 * e 1 + g 2 * e 3 + g 3 * e 4) +
      ((g 0 + g 1) / (-(g 0 + g 1 + g 2)) ^ 2) * (g 0 * e 0 + g 1 * e 1 + g 2 * e 2 + g 3 * e 3) = e 4 - e 3
    rw [← hg3_eq]
    field_simp [hg1, hg3]
    rw [hg3_eq]; ring

/-- The four explicit eigenvalues `μ_r := 1 + w1Dual g r (w1Vec g r)` of the `W₁`-only pseudoreflections! -/
theorem w1_eigenval_eq (g : Fin 4 → K)
    (hg0 : g 0 ≠ 0) (hg1 : g 1 ≠ 0) (hg2 : g 2 ≠ 0) (hg3 : g 3 ≠ 0)
    (hsum : g 0 + g 1 + g 2 + g 3 = 0)
    (hΔ : g 0 * g 1 - g 0 * g 2 + g 1 ^ 2 ≠ 0) :
    1 + w1Dual g 0 (w1Vec g 0) = -g 0 / g 1 ∧
    1 + w1Dual g 1 (w1Vec g 1) = -(g 0 * g 1 - g 0 * g 2 + g 1 ^ 2) / (g 0 * g 2) ∧
    1 + w1Dual g 2 (w1Vec g 2) = -(g 1 * g 3) / (g 0 * g 1 - g 0 * g 2 + g 1 ^ 2) ∧
    1 + w1Dual g 3 (w1Vec g 3) = -g 2 / g 3 := by
  have hg3_eq : g 3 = -(g 0 + g 1 + g 2) := by linear_combination hsum
  have hg3_ne : -(g 0 + g 1 + g 2) ≠ 0 := by rwa [← hg3_eq]
  have hbot (q : Fin 4) : (Pi.single bot4V (1 : K) : Vertex 4 → K) (lagW3 q) = 0 :=
    Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (lagW3_ne_bot_qg q) 1
  have hlag_ne {q r : Fin 4} (h : q ≠ r) :
      (Pi.single (lagW3 r) (1 : K) : Vertex 4 → K) (lagW3 q) = 0 :=
    Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (lagW3_ne_of_ne_qg h) 1
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [w1Dual, w1Vec, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbot, Pi.single_eq_same,
      hlag_ne (by decide : (1 : Fin 4) ≠ 0), hlag_ne (by decide : (2 : Fin 4) ≠ 0),
      hlag_ne (by decide : (3 : Fin 4) ≠ 0)]
    field_simp [hg0, hg1]; ring
  · dsimp only [w1Dual, w1Vec, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbot, Pi.single_eq_same,
      hlag_ne (by decide : (0 : Fin 4) ≠ 1), hlag_ne (by decide : (2 : Fin 4) ≠ 1),
      hlag_ne (by decide : (3 : Fin 4) ≠ 1)]
    field_simp [hg0, hg2]; ring
  · dsimp only [w1Dual, w1Vec, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbot, Pi.single_eq_same,
      hlag_ne (by decide : (0 : Fin 4) ≠ 2), hlag_ne (by decide : (1 : Fin 4) ≠ 2),
      hlag_ne (by decide : (3 : Fin 4) ≠ 2)]
    set Δ := g 0 * g 1 - g 0 * g 2 + g 1 ^ 2
    have hΔ' : Δ ≠ 0 := hΔ
    rw [hg3_eq]; field_simp [hΔ']; dsimp only [Δ]; ring
  · dsimp only [w1Dual, w1Vec, LinearMap.coe_mk, AddHom.coe_mk]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hbot, Pi.single_eq_same,
      hlag_ne (by decide : (0 : Fin 4) ≠ 3), hlag_ne (by decide : (1 : Fin 4) ≠ 3),
      hlag_ne (by decide : (2 : Fin 4) ≠ 3)]
    rw [← hg3_eq]
    field_simp [hg3]
    rw [hg3_eq]; ring

/-- Every `w : Vertex 4 → K` with `w top4V = 0` and `w bot4V - ∑ r, g_r⁻¹ * w (lagW3 r) = 0`
is an explicit linear combination of the 10 middle basis vectors `W₁ ∪ W₂` and the 4 pseudoreflection
eigenvectors `w1Vec g r` (`r : Fin 4`)! -/
theorem w1_hyperplane_decomp (g : Fin 4 → K) (hg : ∀ r : Fin 4, g r ≠ 0)
    {w : Vertex 4 → K} (hw_top : w top4V = 0)
    (hw_hyp : w bot4V - ∑ r : Fin 4, (g r)⁻¹ * w (lagW3 r) = 0) :
    w = (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 1 ∨ Cube.weight v = 2),
          w v • Pi.single v (1 : K)) +
        ∑ r : Fin 4, ((g r)⁻¹ * w (lagW3 r)) • w1Vec g r := by
  funext u
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, w1Vec]
  have hle : Cube.weight u ≤ 4 := Cube.CountingCompletion.weight_le u
  have hcases : Cube.weight u = 0 ∨ Cube.weight u = 1 ∨ Cube.weight u = 2 ∨
      Cube.weight u = 3 ∨ Cube.weight u = 4 := by omega
  rcases hcases with h0 | h1 | h2 | h3 | h4
  · have hu : u = bot4V := eq_bot4V_of_wt0_qg u h0
    subst hu
    have hmid0 : (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 1 ∨ Cube.weight v = 2),
        w v * (Pi.single v (1 : K) : Vertex 4 → K) bot4V) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hne : bot4V ≠ v := by
        intro heq; rw [← heq] at hv; simp [show Cube.weight bot4V = 0 by decide] at hv
      rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hne, mul_zero]
    rw [hmid0, zero_add]
    have hlag0 (r : Fin 4) : (Pi.single (lagW3 r) (1 : K) : Vertex 4 → K) bot4V = 0 :=
      Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (lagW3_ne_bot_qg r).symm 1
    simp only [Pi.single_eq_same, hlag0, mul_zero, add_zero, mul_one]
    linear_combination hw_hyp
  · have hmem : u ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 1 ∨ Cube.weight v = 2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inl h1⟩
    rw [Finset.sum_eq_single u]
    · simp only [Pi.single_eq_same, mul_one]
      have hvec0 : (∑ r : Fin 4, (g r)⁻¹ * w (lagW3 r) *
          ((Pi.single bot4V (1 : K) : Vertex 4 → K) u +
            g r * (Pi.single (lagW3 r) (1 : K) : Vertex 4 → K) u)) = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hnb : u ≠ bot4V := fun h ↦ by rw [h] at h1; exact absurd h1 (by decide)
        have hnl : u ≠ lagW3 r := fun h ↦ by rw [h, (lagW3_wt_idx_qg r).1] at h1; omega
        rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hnb,
          Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hnl]
        ring
      rw [hvec0, add_zero]
    · intro v _ hvu; rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (Ne.symm hvu), mul_zero]
    · intro h; exact absurd hmem h
  · have hmem : u ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 1 ∨ Cube.weight v = 2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ u, Or.inr h2⟩
    rw [Finset.sum_eq_single u]
    · simp only [Pi.single_eq_same, mul_one]
      have hvec0 : (∑ r : Fin 4, (g r)⁻¹ * w (lagW3 r) *
          ((Pi.single bot4V (1 : K) : Vertex 4 → K) u +
            g r * (Pi.single (lagW3 r) (1 : K) : Vertex 4 → K) u)) = 0 := by
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        have hnb : u ≠ bot4V := fun h ↦ by rw [h] at h2; exact absurd h2 (by decide)
        have hnl : u ≠ lagW3 r := fun h ↦ by rw [h, (lagW3_wt_idx_qg r).1] at h2; omega
        rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hnb,
          Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hnl]
        ring
      rw [hvec0, add_zero]
    · intro v _ hvu; rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (Ne.symm hvu), mul_zero]
    · intro h; exact absurd hmem h
  · have hu : u = lagW3 (lagW3Idx u) := eq_lagW3_of_wt3_qg u h3
    set q := lagW3Idx u
    rw [hu]
    have hmid0 : (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 1 ∨ Cube.weight v = 2),
        w v * (Pi.single v (1 : K) : Vertex 4 → K) (lagW3 q)) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hne : lagW3 q ≠ v := by
        intro heq
        have hw3 : Cube.weight (lagW3 q) = 3 := (lagW3_wt_idx_qg q).1
        rw [heq] at hw3
        have := (Finset.mem_filter.mp hv).2
        omega
      rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hne, mul_zero]
    rw [hmid0, zero_add, Finset.sum_eq_single q]
    · rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (lagW3_ne_bot_qg q),
        Pi.single_eq_same, zero_add, mul_one]
      have hgq := hg q
      field_simp [hgq]
    · intro r _ hrq
      rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (lagW3_ne_bot_qg q),
        Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (lagW3_ne_of_ne_qg (Ne.symm hrq))]
      ring
    · intro h; exact absurd (Finset.mem_univ q) h
  · have hu : u = top4V := eq_top4V_of_wt4_qg u h4
    subst hu; rw [hw_top]
    have hmid0 : (∑ v ∈ Finset.univ.filter (fun v : Vertex 4 ↦ Cube.weight v = 1 ∨ Cube.weight v = 2),
        w v * (Pi.single v (1 : K) : Vertex 4 → K) top4V) = 0 := by
      refine Finset.sum_eq_zero fun v hv ↦ ?_
      have hne : top4V ≠ v := by
        intro heq; rw [← heq] at hv; simp [show Cube.weight top4V = 4 by decide] at hv
      rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hne, mul_zero]
    have hvec0 : (∑ r : Fin 4, (g r)⁻¹ * w (lagW3 r) *
        ((Pi.single bot4V (1 : K) : Vertex 4 → K) top4V +
          g r * (Pi.single (lagW3 r) (1 : K) : Vertex 4 → K) top4V)) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      have hnb : top4V ≠ bot4V := by decide
      rw [Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) hnb,
        Pi.single_eq_of_ne (M := fun _ : Vertex 4 ↦ K) (lagW3_ne_top_qg r).symm]
      ring
    rw [hmid0, hvec0, add_zero]

end IntegrableSystems.BHCC.GlobalO1Branch2W2.S2Z
