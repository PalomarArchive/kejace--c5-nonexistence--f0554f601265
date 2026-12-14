module

public import IntegrableSystems.BHCC.GlobalO1LevelInf.C0Engines

/-!
# A sweep engine for parametrised profiles (`GraphPlacementEngine`, O1 lane L8w)

The engine `eval_zero_of_sweepN` (module `C0Engines`) handles profiles of collapsed data `a ∘ φ`.
The graph rule of Regime `I₁` (`docs/conjectures/o1-level-inf-l8t.md` §3.2) puts lower `0` at a
point of a graph locus, so the data are a rational function of free parameters. This module gives
the tools for that case. Nothing here depends on `P`.

* `eval_zero_of_paramSweep`: let `G x` be a point of `K^σ` that depends on parameters `x : ι → K`.
  Some coordinates of `G x` are parameters (`G x u = x (π u)`, `π` injective there), some are
  ignored, and the others (`sl m`, `m < n`) are swept: moving the parameter `v m` gives
  infinitely many values of `G x (sl m)` and does not change `G x (sl i)` for `i < m`. If `F`
  does not depend on the ignored coordinates and vanishes at `G x` on `{M ≠ 0}`, then `F = 0`.
* `exists_cleared`: clearing a common denominator in a substitution.
* `infinite_image_of_slice`: the infinitely-many-values hypothesis from a nonconstant univariate
  slice `-B/A`.
-/

@[expose] public section

namespace IntegrableSystems.BHCC.GlobalO1LevelInf

open Cube MvPolynomial Function
open IntegrableSystems.BHCC
open IntegrableSystems.BHCC.Quadric
open IntegrableSystems.BHCC.GlobalO1
open IntegrableSystems.BHCC.AllMinusAllDeg
open IntegrableSystems.BHCC.GlobalO1LevelIdeal
open IntegrableSystems.BHCC.GlobalO1Branch2

noncomputable section

section GraphPlacementEngine

variable {K : Type*} [Field K]

/-- **The parametrised sweep engine.** -/
theorem eval_zero_of_paramSweep [Infinite K] {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] {n : ℕ}
    (G : (ι → K) → σ → K) (M : MvPolynomial ι K) (hM : M ≠ 0)
    (sl : Fin n → σ) (hsl : Injective sl) (ign : Finset σ) (π : σ → ι)
    (hpure : ∀ x u, (∀ m, sl m ≠ u) → u ∉ ign → G x u = x (π u))
    (hπ : ∀ u u', (∀ m, sl m ≠ u) → u ∉ ign → (∀ m, sl m ≠ u') → u' ∉ ign → π u = π u' →
      u = u')
    (v : Fin n → ι)
    (hv : ∀ m u, (∀ m', sl m' ≠ u) → u ∉ ign → π u ≠ v m)
    (htri : ∀ i m : Fin n, i < m → ∀ x t, eval x M ≠ 0 → eval (update x (v m) t) M ≠ 0 →
      G (update x (v m) t) (sl i) = G x (sl i))
    (hinf : ∀ x, eval x M ≠ 0 → ∀ m,
      {y | ∃ t, eval (update x (v m) t) M ≠ 0 ∧ G (update x (v m) t) (sl m) = y}.Infinite)
    (F : MvPolynomial σ K)
    (hF : ∀ u ∈ ign, ∀ (g : σ → K) (c : K), eval (update g u c) F = eval g F)
    (hvan : ∀ x, eval x M ≠ 0 → eval (G x) F = 0) : F = 0 := by
  classical
  let T : ℕ → Prop := fun m ↦ ∀ x : ι → K, eval x M ≠ 0 → ∀ g : σ → K,
    (∀ u, (∀ m', sl m' ≠ u) → u ∉ ign → g u = x (π u)) →
    (∀ j : Fin n, j.val < m → g (sl j) = G x (sl j)) → eval g F = 0
  have hTn : T n := by
    intro x hx g hg hz
    rw [eval_eq_of_indep_finset F ign hF g (G x) ?_]
    · exact hvan x hx
    · intro u hu
      by_cases hc : ∃ m, sl m = u
      · obtain ⟨m, rfl⟩ := hc; exact hz m m.2
      · push Not at hc; rw [hg u hc hu, hpure x u hc hu]
  have hstep : ∀ m, (hm : m < n) → T (m + 1) → T m := by
    intro m hm hT x hx g hg hz
    let jm : Fin n := ⟨m, hm⟩
    have hp : uniSlice (sl jm) g F = 0 := by
      refine poly_eq_zero_of_eval_zero_on_infinite (hinf x hx jm) ?_
      rintro y ⟨t, hMt, rfl⟩
      rw [uniSlice_eval]
      refine hT (update x (v jm) t) hMt _ (fun u hu hu' ↦ ?_) (fun j hj ↦ ?_)
      · have hne : u ≠ sl jm := fun h ↦ hu jm h.symm
        rw [update_of_ne hne, hg u hu hu', update_of_ne (hv jm u hu hu')]
      · by_cases hjm : j = jm
        · subst hjm; rw [update_self]
        · have hjlt : j.val < m := by
            have : j.val ≠ m := fun h ↦ hjm (Fin.ext h)
            omega
          rw [update_of_ne (fun h ↦ hjm (hsl h)), hz j hjlt,
            htri j jm (Fin.lt_def.mpr hjlt) x t hx hMt]
    have h1 := congrArg (Polynomial.eval (g (sl jm))) hp
    rwa [uniSlice_eval, update_eq_self, Polynomial.eval_zero] at h1
  have hT0 : T 0 := by
    have key : ∀ d, T (n - d) := by
      intro d
      induction d with
      | zero => simpa using hTn
      | succ d ih =>
        by_cases hd : d < n
        · have he : n - d = (n - (d + 1)) + 1 := by omega
          rw [he] at ih; exact hstep _ (by omega) ih
        · have he : n - (d + 1) = n - d := by omega
          rw [he]; exact ih
    simpa using key n
  refine CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus
    (one_ne_zero : (1 : MvPolynomial σ K) ≠ 0) fun g0 _ ↦ ?_
  let pu : σ → Prop := fun u ↦ (∀ m', sl m' ≠ u) ∧ u ∉ ign
  let Fz : MvPolynomial ι K := aeval (fun u ↦ if pu u then X (π u) else C (g0 u)) F
  have hFz (x : ι → K) : eval x Fz = eval (fun u ↦ if pu u then x (π u) else g0 u) F := by
    dsimp only [Fz]; rw [eval_aeval_eq]
    refine congrArg (fun g ↦ MvPolynomial.eval g F) (funext fun u ↦ ?_)
    split_ifs <;> simp
  have hFz0 : Fz = 0 := CubeType.eq_zero_of_eval_eq_zero_on_nonzero_locus hM fun x hx ↦ by
    rw [hFz]
    exact hT0 x hx _ (fun u hu hu' ↦ by simp [pu, hu, hu'])
      (fun j hj ↦ absurd hj (Nat.not_lt_zero _))
  let x0 : ι → K := fun p ↦ if hex : ∃ u, pu u ∧ π u = p then g0 hex.choose else 0
  have hg : (fun u ↦ if pu u then x0 (π u) else g0 u) = g0 := by
    funext u
    split_ifs with hu
    · have hex : ∃ u', pu u' ∧ π u' = π u := ⟨u, hu, rfl⟩
      simp only [x0, hex, dite_true]
      congr 1
      exact hπ _ _ hex.choose_spec.1.1 hex.choose_spec.1.2 hu.1 hu.2 hex.choose_spec.2
    · rfl
  have h1 := congrArg (MvPolynomial.eval x0) hFz0
  rwa [map_zero, hFz, hg] at h1

/-- **Clearing a common denominator.** For a substitution `s ↦ N s / D`, every polynomial `G`
has a polynomial `H` with `H = D ^ n · G(N / D)` wherever `D ≠ 0`. -/
theorem exists_cleared {σ τ : Type*} (D : MvPolynomial τ K) (N : σ → MvPolynomial τ K)
    (G : MvPolynomial σ K) : ∃ (n : ℕ) (H : MvPolynomial τ K), ∀ x : τ → K, eval x D ≠ 0 →
      eval x H = eval x D ^ n * eval (fun s ↦ eval x (N s) / eval x D) G := by
  induction G using MvPolynomial.induction_on with
  | C c => exact ⟨0, C c, fun x _ ↦ by simp⟩
  | add p q ihp ihq =>
    obtain ⟨n₁, H₁, h₁⟩ := ihp
    obtain ⟨n₂, H₂, h₂⟩ := ihq
    refine ⟨n₁ + n₂, H₁ * D ^ n₂ + H₂ * D ^ n₁, fun x hx ↦ ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, h₁ x hx, h₂ x hx, map_add]
    ring
  | mul_X p s ih =>
    obtain ⟨n, H, hH⟩ := ih
    refine ⟨n + 1, H * N s, fun x hx ↦ ?_⟩
    rw [map_mul, hH x hx, map_mul, eval_X, pow_succ]
    field_simp

/-- **Infinitely many values from a univariate slice.** -/
theorem infinite_image_of_slice [Infinite K] {ι σ : Type*} [DecidableEq ι] [DecidableEq σ]
    (M : MvPolynomial ι K) (x : ι → K) (hM : eval x M ≠ 0) (v : ι) (f : (ι → K) → K)
    (d : σ → K) (w : σ) (A B : MvPolynomial σ K) (hA : eval d A ≠ 0)
    (hf : ∀ t, eval (update x v t) M ≠ 0 → eval (update d w t) A ≠ 0 →
      f (update x v t) = -eval (update d w t) B / eval (update d w t) A)
    (hnc : ∃ t₁ t₂ : K, eval (update d w t₁) B * eval (update d w t₂) A ≠
      eval (update d w t₂) B * eval (update d w t₁) A) :
    {y | ∃ t, eval (update x v t) M ≠ 0 ∧ f (update x v t) = y}.Infinite := by
  have hq : uniSlice w d A ≠ 0 := fun h0 ↦ hA (by
    have h1 := congrArg (Polynomial.eval (d w)) h0
    rwa [uniSlice_eval, update_eq_self, Polynomial.eval_zero] at h1)
  have hg : uniSlice v x M ≠ 0 := fun h0 ↦ hM (by
    have h1 := congrArg (Polynomial.eval (x v)) h0
    rwa [uniSlice_eval, update_eq_self, Polynomial.eval_zero] at h1)
  refine (rat_image_infinite (p := uniSlice w d B) hq hg ?_).mono ?_
  · obtain ⟨t₁, t₂, h⟩ := hnc
    exact ⟨t₁, t₂, by simpa only [uniSlice_eval] using h⟩
  · rintro z ⟨t, hqt, hgt, rfl⟩
    rw [uniSlice_eval] at hqt hgt
    exact ⟨t, hgt, by rw [hf t hgt hqt, uniSlice_eval, uniSlice_eval]⟩

end GraphPlacementEngine

end

end IntegrableSystems.BHCC.GlobalO1LevelInf
